import Space

/-!
Singleton pieces cost one, larger powers of two cost two. The cheapest way
to realize a total is charged by its actual binary expansion. The low bit
is handled separately, since two singleton pieces can merge without loss.
-/
namespace Joint

def onesCount (n : Nat) : Nat :=
  if n = 0 then 0 else n % 2 + onesCount (n/2)
termination_by n
decreasing_by omega

def bitPrice (n : Nat) := n % 2 + 2 * onesCount (n/2)

theorem ones_step (n : Nat) : onesCount n = n % 2 + onesCount (n/2) := by
  by_cases h : n = 0
  · subst n
    simp
  · rw [onesCount,if_neg h]

theorem ones_carry (n : Nat) : onesCount (n+1) ≤ onesCount n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ones_step (n+1),ones_step n]
    by_cases h : n % 2 = 0
    · rw [show (n+1)/2 = n/2 by omega]
      omega
    · have carry := ih (n/2) (by omega)
      rw [show (n+1)/2 = n/2+1 by omega]
      omega

theorem ones_add_power (n e : Nat) : onesCount (n+2^e) ≤ onesCount n + 1 := by
  induction e generalizing n with
  | zero => exact ones_carry n
  | succ e ih =>
    rw [ones_step (n+2^(e+1)),ones_step n,Nat.pow_succ]
    rw [show (n+2^e*2)/2 = n/2 + 2^e by omega]
    have step := ih (n/2)
    omega

theorem bit_price_add_power (n e : Nat) :
    bitPrice (n+2^e) ≤ bitPrice n + (if e = 0 then 1 else 2) := by
  unfold bitPrice
  cases e with
  | zero =>
    simp only [Nat.pow_zero,if_true]
    by_cases h : n % 2 = 0
    · rw [show (n+1)/2 = n/2 by omega]
      omega
    · have carry := ones_carry (n/2)
      rw [show (n+1)/2 = n/2+1 by omega]
      omega
  | succ e =>
    rw [if_neg (Nat.succ_ne_zero e),Nat.pow_succ]
    rw [show (n+2^e*2)/2 = n/2+2^e by omega]
    have step := ones_add_power (n/2) e
    omega

theorem ones_full (t : Nat) : onesCount (2^t - 1) = t := by
  induction t with
  | zero =>
    simp only [Nat.pow_zero,Nat.sub_self]
    rw [onesCount,if_pos rfl]
  | succ t ih =>
    have pos := Nat.two_pow_pos t
    rw [ones_step, Nat.pow_succ, show (2^t*2 - 1)/2 = 2^t-1 by omega, ih]
    omega

theorem full_price (t : Nat) : bitPrice (2^(t+1)-1) = 2*(t+1)-1 := by
  have pos := Nat.two_pow_pos t
  unfold bitPrice
  rw [Nat.pow_succ, show (2^t*2 - 1)/2 = 2^t-1 by omega, ones_full]
  omega

theorem bit_price_pieces (es : List Nat) :
    bitPrice (es.map (fun e => 2 ^ e)).sum ≤
      (es.map (fun e => if e = 0 then 1 else 2)).sum := by
  induction es with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    unfold bitPrice
    simp only [Nat.zero_div]
    rw [onesCount, if_pos rfl]
    decide
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Nat.add_comm (2^e),Nat.add_comm (if e = 0 then 1 else 2)]
    exact Nat.le_trans (bit_price_add_power _ _) (Nat.add_le_add_right ih _)

theorem bit_price_lower (es : List Nat) (t : Nat)
    (total : (es.map (fun e => 2 ^ e)).sum = 2 ^ (t+1) - 1) :
    2 * (t+1) - 1 ≤ (es.map (fun e => if e = 0 then 1 else 2)).sum := by
  have h := bit_price_pieces es
  rwa [total,full_price] at h

end Joint
