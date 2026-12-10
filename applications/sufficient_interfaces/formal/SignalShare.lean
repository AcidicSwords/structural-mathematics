import Signal

/-!
The three suffix bins have equal cardinality. Their common background
cancels up to a residual smaller than one count unit. Integrality then
strengthens the general weight guarantee to a statement about the number
of successful suffixes themselves.
-/
namespace Joint.Exec

theorem three_max_share {u : Fin 3 → Nat} {t : Nat} (sum : t = u 0 + u 1 + u 2)
    {e : Fin 3 → Nat} (up : ∀ k, 24*u k ≤ t*e k+t)
    {j : Fin 3} (best : ∀ k, e k ≤ e j) (low : t*e j ≤ 24*u j+t) : 7*t ≤ 24*u j := by
  by_cases large : 8 ≤ e j
  · have h := Nat.mul_le_mul_left t large
    omega
  · have cap (k : Fin 3) : 24*u k ≤ 8*t := by
      have h := Nat.mul_le_mul_left t (show e k ≤ 7 by have := best k; omega)
      have := up k
      omega
    have x := cap 0
    have y := cap 1
    have z := cap 2
    have three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases three j with rfl | rfl | rfl <;> omega

theorem suffix_bin_size {r : Nat} (pos : 0 < r) (j : Fin 3) :
    3 * (suffixes r).countP (fun a => decide (a.head? = some j)) = 3^r := by
  cases r with
  | zero => contradiction
  | succ r =>
    have three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases three j with rfl | rfl | rfl <;>
      simp [suffixes,List.countP_map,Function.comp_def,List.countP_true,List.countP_false,
        Function.const,suffixes_length,Nat.pow_succ,Nat.mul_comm]

theorem sum_bins (ys : List Picks) (w : Picks → Nat)
    (ne : ∀ a ∈ ys, a ≠ []) :
    mass ys w = numerator ys w List.head? 0 + numerator ys w List.head? 1 +
      numerator ys w List.head? 2 := by
  unfold numerator
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    have h := ih (fun b hb => ne b (List.mem_cons_of_mem _ hb))
    cases a with
    | nil => exact (ne [] (by simp) rfl).elim
    | cons j l =>
      have three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases three j with rfl | rfl | rfl <;> simp [mass] <;> omega

theorem lift_bin_share {n b u v d : Nat} (eq : 3*b = n) (large : n < d)
    (h : 7*(n + d*u) ≤ 24*(b + d*v)) : 7*u ≤ 24*v := by
  apply Nat.le_of_not_gt
  intro bad
  have x := Nat.mul_le_mul_left d (show 24*v+1 ≤ 7*u by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm d 24, Nat.mul_left_comm d 7] at x
  omega

variable {I : Type} [DecidableEq I] {m : Nat}

def goodSuffixes (F : LitForm I m) (xs : Picks) :=
  (suffixes (m-xs.length)).countP (fun a => decide (GoodPlan F (xs ++ a)))

def goodBin (F : LitForm I m) (xs : Picks) (j : Fin 3) :=
  (suffixes (m-xs.length)).countP (fun a => decide (GoodPlan F (xs ++ a) ∧ a.head? = some j))

theorem signal_offsets (F : LitForm I m) (xs : Picks) (j : Fin 3) :
    let ys := suffixes (m-xs.length)
    let d := 8 * 3^(m-xs.length) - 1
    mass ys (signalWeight F xs) = 3^(m-xs.length) + d * goodSuffixes F xs ∧
    numerator ys (signalWeight F xs) List.head? j =
      ys.countP (fun a => decide (a.head? = some j)) + d * goodBin F xs j := by
  let d := 8 * 3^(m-xs.length) - 1
  have pos : 0 < 3^(m-xs.length) := Nat.pow_pos (by decide)
  have b (ys : List Picks) :
      mass ys (signalWeight F xs) = ys.length +
        d * ys.countP (fun a => decide (GoodPlan F (xs ++ a))) ∧
      numerator ys (signalWeight F xs) List.head? j =
        ys.countP (fun a => decide (a.head? = some j)) +
        d * ys.countP (fun a => decide (GoodPlan F (xs ++ a) ∧ a.head? = some j)) := by
    unfold numerator
    induction ys with
    | nil => simp [mass]
    | cons a ys ih =>
      obtain ⟨h,g⟩ := ih
      have e : d+1 = 8 * 3^(m-xs.length) := by unfold d; omega
      by_cases ok : GoodPlan F (xs ++ a) <;> by_cases hit : a.head? = some j <;>
        simp only [mass,h,g,List.length_cons,List.countP_cons,decide_eq_true_eq] <;>
        simp [ok,hit,signalWeight,Nat.mul_add] <;> omega
  have eq := b (suffixes (m-xs.length))
  rw [suffixes_length] at eq
  exact eq

theorem signal_share (F : LitForm I m) {est : Picks → Fin 3 → Nat} (h : SignalAccurate F est)
    {xs : Picks} (v : Viable (GoodPlan F) xs) (short : xs.length < m) :
    7 * goodSuffixes F xs ≤ 24 * goodBin F xs (signalStep est xs) := by
  have ne : ∀ a ∈ suffixes (m-xs.length), a ≠ [] := by
    rintro a ha rfl
    have l := (suffixes_mem _ _).mp ha
    simp only [List.length_nil] at l
    omega
  have close := h xs v short
  have share := three_max_share (sum_bins _ (signalWeight F xs) ne)
    (fun j => (close j).2) (argmax3_best (est xs)) (close (signalStep est xs)).1
  obtain ⟨tot,num⟩ := signal_offsets F xs (signalStep est xs)
  change 7 * mass (suffixes (m-xs.length)) (signalWeight F xs) ≤
    24 * numerator (suffixes (m-xs.length)) (signalWeight F xs) List.head? (signalStep est xs) at share
  rw [tot,num] at share
  have pos : 0 < 3^(m-xs.length) := Nat.pow_pos (by decide)
  exact lift_bin_share (suffix_bin_size (by omega) _) (by omega) share

theorem suffix_child (F : LitForm I m) {xs : Picks} (short : xs.length < m) (j : Fin 3) :
    goodBin F xs j = goodSuffixes F (xs ++ [j]) := by
  unfold goodBin goodSuffixes
  have e : m - xs.length = (m - (xs ++ [j]).length) + 1 := by simp; omega
  rw [e,suffixes]
  have three : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases three j with rfl | rfl | rfl <;>
    simp [List.countP_map,Function.comp_def,List.countP_false,Function.const]

theorem signal_retention (F : LitForm I m) {est : Picks → Fin 3 → Nat} (h : SignalAccurate F est)
    {xs : Picks} (v : Viable (GoodPlan F) xs) (short : xs.length < m) :
    7 * goodSuffixes F xs ≤ 24 * goodSuffixes F (xs ++ [signalStep est xs]) := by
  rw [←suffix_child F short]
  exact signal_share F h v short

end Joint.Exec
