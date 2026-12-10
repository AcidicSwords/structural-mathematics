import Logic
namespace Joint.Exec
variable {I : Type} [DecidableEq I]
variable {allBits is : List I} {qs : List (Bit I)}

def constantOn (is : List I) (f : Bit I) (b : Bool) : Bool :=
  (sample is).all fun x => f x == b

def linearTest (allBits : List I) (f : Bit I) : Bool :=
  allBits.all fun j => allBits.all fun k => !(polar f (j,k))

def pivotTest (allBits : List I) (p : Bit I × I) : Bool :=
  (p.1 (unitBit p.2) ^^ p.1 (zero I)) && linearTest allBits p.1

def choices (is : List I) (qs : List (Bit I)) :=
  qs.flatMap (fun f => is.map (fun i => (f,i)))

inductive Step (I : Type) where
  | void
  | whole
  | pivot (f : Bit I) (i : I)
  | fork (i : I)

def choose (allBits is : List I) (qs : List (Bit I)) : Step I :=
  if qs.any (fun f => constantOn is f true) then .void
  else if qs.all (fun f => constantOn is f false) then .whole
  else match (choices is qs).find? (pivotTest allBits) with
  | some (f,i) => .pivot f i
  | none =>
    match is with
    | [] => .void
    | i::_ => .fork i

def Allowed (is : List I) (qs : List (Bit I)) : Step I → Prop
  | .void => ¬ ∃ x, Sol is qs x
  | .whole => ∀ f ∈ qs, ∀ x, Free is x → f x = false
  | .pivot f i => Forced is qs i f
  | .fork i => i ∈ is

theorem linear_iff (cov : Covers allBits) {f : Bit I} (q : QuadBit f) :
    linearTest allBits f = true ↔ AffBit f := by
  rw [←zero_polar_iff cov q]
  simp only [linearTest,List.all_eq_true,Bool.not_eq_true']
  exact ⟨fun h p => h p.1 (cov _) p.2 (cov _),fun h i _ j _ => h (i,j)⟩

theorem choice_forced (cov : Covers allBits) (q : Quadratic qs)
    {f : Bit I} {i : I} (h : (choices is qs).find? (pivotTest allBits) = some (f,i)) :
    Forced is qs i f := by
  obtain ⟨z,hz,hp⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some h)
  obtain ⟨y,hy,e⟩ := List.mem_map.mp hp
  have p := List.find?_some h
  cases e
  have test := Bool.and_eq_true _ _ |>.mp p
  exact ⟨hy,hz,(linear_iff cov (q _ hz)).mp test.2,test.1⟩

theorem shrink {i : I} (m : i ∈ is) :
    (is.filter (fun j => j != i)).length < is.length := by
  induction is with
  | nil => cases m
  | cons a l ih =>
    by_cases eq : a = i
    · subst a
      simp only [List.filter_cons,bne_self_eq_false,Bool.false_eq_true,if_false,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    have h := ih ((List.mem_cons.mp m).resolve_left (Ne.symm eq))
    simp [eq,h]
end Joint.Exec
