import ClusterCertificates

/-! A raw-CNF reader for the acquired cluster certificate operator. Positive
clauses and negative binary clauses are read from the actual source. Clause
reordering is justified by exact satisfaction equivalence. -/

namespace CompatibilityPush.ClusterMatching

open PvsNP.CNF UniversalPush.TransversalBlocking

variable {n : Nat}

def readPositive : Clause (Fin n) → Option (List (Fin n))
  | [] => some []
  | .pos v :: rest => (readPositive rest).map (List.cons v)
  | .neg _ :: _ => none

theorem readPositive_shape (c : Clause (Fin n)) (block : List (Fin n))
    (h : readPositive c = some block) : c = positive block := by
  induction c generalizing block with
  | nil => simpa [readPositive, positive] using h
  | cons l rest ih =>
      cases l with
      | neg v => simp [readPositive] at h
      | pos v =>
          cases hr : readPositive rest with
          | none => simp [readPositive, hr] at h
          | some tail =>
              have hb : v :: tail = block := by simpa [readPositive, hr] using h
              rw [← hb]
              change Literal.pos v :: rest = Literal.pos v :: positive tail
              exact congrArg (List.cons (Literal.pos v)) (ih tail hr)

def readClause (c : Clause (Fin n)) : Option (List (Fin n) ⊕ (Fin n × Fin n)) :=
  match readPositive c with
  | some block => some (.inl block)
  | none =>
      match c with
      | [.neg u, .neg v] => some (.inr (u, v))
      | _ => none

theorem readClause_positive (c : Clause (Fin n)) (block : List (Fin n))
    (h : readClause c = some (.inl block)) : c = positive block := by
  unfold readClause at h
  cases hp : readPositive c with
  | some bs =>
      simp only [hp] at h
      cases Option.some.inj h
      exact readPositive_shape c block hp
  | none =>
      simp only [hp] at h
      split at h <;> cases h

theorem readClause_edge (c : Clause (Fin n)) (e : Fin n × Fin n)
    (h : readClause c = some (.inr e)) : c = edgeClause e.1 e.2 := by
  unfold readClause at h
  cases hp : readPositive c with
  | some bs => simp [hp] at h
  | none =>
      simp only [hp] at h
      split at h
      · cases Option.some.inj h
        rfl
      · contradiction

structure Parsed (n : Nat) where
  blocks : List (List (Fin n))
  edges : List (Fin n × Fin n)

def readSource : Formula (Fin n) → Option (Parsed n)
  | [] => some ⟨[], []⟩
  | c :: rest => do
      let tag ← readClause c
      let tail ← readSource rest
      match tag with
      | .inl block => pure ⟨block :: tail.blocks, tail.edges⟩
      | .inr edge => pure ⟨tail.blocks, edge :: tail.edges⟩

theorem formula_cons_block (w : Fin n → Bool) (block : List (Fin n))
    (blocks : List (List (Fin n))) (edges : List (Fin n × Fin n)) :
    Sat w (formula (block :: blocks) edges) ↔
      Clause.Sat w (positive block) ∧ Sat w (formula blocks edges) := by
  simp [formula, choices, exclusions, sat_append]

theorem formula_cons_edge (w : Fin n → Bool) (blocks : List (List (Fin n)))
    (e : Fin n × Fin n) (edges : List (Fin n × Fin n)) :
    Sat w (formula blocks (e :: edges)) ↔
      Clause.Sat w (edgeClause e.1 e.2) ∧ Sat w (formula blocks edges) := by
  simp [formula, choices, exclusions, sat_append, and_left_comm]

theorem readSource_exact (F : Formula (Fin n)) (parsed : Parsed n)
    (h : readSource F = some parsed) (w : Fin n → Bool) :
    Sat w F ↔ Sat w (formula parsed.blocks parsed.edges) := by
  induction F generalizing parsed with
  | nil =>
      have hp : parsed = ⟨[], []⟩ := by simpa [readSource] using h.symm
      subst parsed
      simp [formula, choices, exclusions]
  | cons c rest ih =>
      cases hc : readClause c with
      | none => simp [readSource, hc] at h
      | some tag =>
          cases ht : readSource rest with
          | none => simp [readSource, hc, ht] at h
          | some tail =>
              cases tag with
              | inl block =>
                  have hp : parsed = ⟨block :: tail.blocks, tail.edges⟩ := by
                    simpa [readSource, hc, ht] using h.symm
                  subst parsed
                  rw [readClause_positive c block hc, sat_cons, formula_cons_block, ih tail ht]
              | inr edge =>
                  have hp : parsed = ⟨tail.blocks, edge :: tail.edges⟩ := by
                    simpa [readSource, hc, ht] using h.symm
                  subst parsed
                  rw [readClause_edge c edge hc, sat_cons, formula_cons_edge, ih tail ht]

def Parsed.blockFn (parsed : Parsed n) : Fin parsed.blocks.length → List (Fin n) :=
  parsed.blocks.get

theorem Parsed.blockFn_list (parsed : Parsed n) : List.ofFn parsed.blockFn = parsed.blocks := by
  simp [Parsed.blockFn]

theorem readSource_source_exact (F : Formula (Fin n)) (parsed : Parsed n)
    (h : readSource F = some parsed) (w : Fin n → Bool) :
    Sat w F ↔ Sat w (source parsed.blockFn parsed.edges) := by
  rw [source, Parsed.blockFn_list]
  exact readSource_exact F parsed h w

def readRawCertificate (F : Formula (Fin n))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length) : Outcome n :=
  match readSource F with
  | none => .unsupported
  | some parsed => readCertificate parsed.blockFn parsed.edges (supply parsed)

theorem readRawCertificate_sound (F : Formula (Fin n))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length) :
    Outcome.Sound F (readRawCertificate F supply) := by
  unfold readRawCertificate
  cases hr : readSource F with
  | none => trivial
  | some parsed =>
      dsimp only
      have hs := readCertificate_sound parsed.blockFn parsed.edges (supply parsed)
      have he := readSource_source_exact F parsed hr
      cases ho : readCertificate parsed.blockFn parsed.edges (supply parsed) with
      | unsupported => trivial
      | unsatisfiable =>
          change ¬ Satisfiable F
          rw [ho] at hs
          rintro ⟨w, hw⟩
          exact hs ⟨w, (he w).mp hw⟩
      | witness values =>
          rw [ho] at hs
          exact (he values.get).mpr hs

end CompatibilityPush.ClusterMatching
