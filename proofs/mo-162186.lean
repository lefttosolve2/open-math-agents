import OMAStatements.S_mo_162186
import Mathlib

/-!
Size: each symbol regex has at most 3 nodes, so a clause regex has at most 4 n + 1 nodes and the
DNF regex at most (length) * (4 n + 2) + 1, by induction. Language: a clause regex matches exactly
the words List.ofFn x of the assignments x satisfying the clause, and the DNF regex the union over
the clauses. Uniqueness of the assignment follows from injectivity of List.ofFn.
-/

open RegularExpression in
theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  have hS : ∀ b : Bool, OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.symbolRegex b) ≤ 3 := by
    intro b; cases b <;> decide
  have hN : ∀ (n : ℕ) (c : Fin n → Bool),
      OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.clauseRegex c) ≤ 4 * n + 1 := by
    intro n
    induction n with
    | zero =>
      intro c
      show OMA.S_mo_162186.regexNodes (1 : RegularExpression Bool) ≤ 4 * 0 + 1
      decide
    | succ k ih =>
      intro c
      show OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.symbolRegex (c 0)) +
        OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.clauseRegex fun i : Fin k => c i.succ) + 1
          ≤ 4 * (k + 1) + 1
      have h1 := hS (c 0)
      have h2 := ih (fun i : Fin k => c i.succ)
      omega
  have hD : ∀ (n : ℕ) (clauses : List (Fin n → Bool)),
      OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.dnfRegex clauses)
        ≤ clauses.length * (4 * n + 2) + 1 := by
    intro n clauses
    induction clauses with
    | nil =>
      show OMA.S_mo_162186.regexNodes (0 : RegularExpression Bool) ≤ 0 * (4 * n + 2) + 1
      rw [Nat.zero_mul]
      decide
    | cons c cs ih =>
      show OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.clauseRegex c) +
        OMA.S_mo_162186.regexNodes (OMA.S_mo_162186.dnfRegex cs) + 1
          ≤ (cs.length + 1) * (4 * n + 2) + 1
      have h1 := hN n c
      rw [Nat.succ_mul]
      omega
  have hsym : ∀ (b : Bool) (w : List Bool), w ∈ (OMA.S_mo_162186.symbolRegex b).matches' ↔
      ∃ c : Bool, w = [c] ∧ (b = true → c = true) := by
    intro b w
    cases b with
    | true =>
      show w ∈ (RegularExpression.char true).matches' ↔ _
      rw [matches'_char]
      show w = [true] ↔ _
      constructor
      · rintro rfl
        exact ⟨true, rfl, fun _ => rfl⟩
      · rintro ⟨c, rfl, hc⟩
        rw [hc rfl]
    | false =>
      show w ∈ (RegularExpression.char false + RegularExpression.char true).matches' ↔ _
      rw [matches'_add, Language.mem_add, matches'_char, matches'_char]
      show w = [false] ∨ w = [true] ↔ _
      constructor
      · rintro (rfl | rfl)
        · exact ⟨false, rfl, fun h => absurd h (by decide)⟩
        · exact ⟨true, rfl, fun _ => rfl⟩
      · rintro ⟨c, rfl, -⟩
        cases c
        · left; rfl
        · right; rfl
  have hcl : ∀ (n : ℕ) (c : Fin n → Bool) (w : List Bool),
      w ∈ (OMA.S_mo_162186.clauseRegex c).matches' ↔
        ∃ x : Fin n → Bool, w = List.ofFn x ∧ ∀ i, c i = true → x i = true := by
    intro n
    induction n with
    | zero =>
      intro c w
      show w ∈ (1 : RegularExpression Bool).matches' ↔ _
      rw [matches'_epsilon, Language.mem_one]
      constructor
      · rintro rfl
        exact ⟨Fin.elim0, by simp, fun i => i.elim0⟩
      · rintro ⟨x, rfl, -⟩
        simp
    | succ k ih =>
      intro c w
      show w ∈ (OMA.S_mo_162186.symbolRegex (c 0) *
        OMA.S_mo_162186.clauseRegex (fun i : Fin k => c i.succ)).matches' ↔ _
      rw [matches'_mul, Language.mem_mul]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        obtain ⟨d, rfl, hd⟩ := (hsym _ _).1 ha
        obtain ⟨x', rfl, hx'⟩ := (ih _ _).1 hb
        refine ⟨Fin.cons d x', ?_, ?_⟩
        · rw [List.ofFn_succ]
          simp
        · intro i
          cases i using Fin.cases with
          | zero => simpa using hd
          | succ j =>
            intro hj
            simpa using hx' j hj
      · rintro ⟨x, rfl, hx⟩
        refine ⟨[x 0], (hsym _ _).2 ⟨x 0, rfl, hx 0⟩, List.ofFn (fun i => x i.succ),
          (ih _ _).2 ⟨_, rfl, fun i hi => hx _ hi⟩, ?_⟩
        rw [List.ofFn_succ]
        rfl
  have hdnf : ∀ (n : ℕ) (clauses : List (Fin n → Bool)) (w : List Bool),
      w ∈ (OMA.S_mo_162186.dnfRegex clauses).matches' ↔
        ∃ x : Fin n → Bool, w = List.ofFn x ∧ ∃ c ∈ clauses, ∀ i, c i = true → x i = true := by
    intro n clauses
    induction clauses with
    | nil =>
      intro w
      show w ∈ (0 : RegularExpression Bool).matches' ↔ _
      rw [matches'_zero]
      constructor
      · intro h
        exact absurd h (Language.notMem_zero _)
      · rintro ⟨_, _, _, h, _⟩
        simp at h
    | cons c cs ih =>
      intro w
      show w ∈ (OMA.S_mo_162186.clauseRegex c + OMA.S_mo_162186.dnfRegex cs).matches' ↔ _
      rw [matches'_add, Language.mem_add, hcl, ih]
      constructor
      · rintro (⟨x, rfl, hx⟩ | ⟨x, rfl, d, hd, hx⟩)
        · exact ⟨x, rfl, c, by simp, hx⟩
        · exact ⟨x, rfl, d, List.mem_cons_of_mem _ hd, hx⟩
      · rintro ⟨x, rfl, d, hd, hx⟩
        rw [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact Or.inl ⟨x, rfl, hx⟩
        · exact Or.inr ⟨x, rfl, d, hd, hx⟩
  intro n clauses
  refine ⟨hD n clauses, fun w => ?_⟩
  rw [hdnf]
  constructor
  · rintro ⟨x, rfl, h⟩
    refine ⟨x, ⟨rfl, h⟩, ?_⟩
    rintro y ⟨hy, -⟩
    exact (List.ofFn_injective hy).symm
  · rintro ⟨x, ⟨hx, h⟩, -⟩
    exact ⟨x, hx, h⟩
