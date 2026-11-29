import OMAStatements.S_oeis_a328983

-- Problem: oeis-a328983
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a328983.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a328983

namespace A328983

noncomputable def earliest (n : ℕ) : ℕ :=
  sInf {v : ℕ | ∃ f : ℕ → ℕ, Valid f ∧ (∀ (i : ℕ) (_ : i < n), f i = earliest i) ∧ f n = v}
termination_by n
decreasing_by assumption

theorem earliest_spec : IsLexEarliest earliest := by
  intro n
  conv_lhs => rw [earliest]

def witness (i : ℕ) : ℕ :=
  if i < 3 then 2 * i + 1 else 2 * (i - 1)

theorem witness_valid : Valid witness := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold witness
    split_ifs <;> omega
  · intro i j hij
    unfold witness at hij
    split_ifs at hij <;> omega
  · intro i j
    unfold witness
    split_ifs <;> omega

theorem next_value {a : ℕ → ℕ} (ha : IsLexEarliest a) (n : ℕ)
    (agree : ∀ i < n, witness i = a i)
    (lower : ∀ f : ℕ → ℕ, Valid f → (∀ i < n, f i = witness i) → witness n ≤ f n) :
    a n = witness n := by
  rw [ha n]
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨witness, witness_valid, agree, rfl⟩
  · rintro v ⟨f, hf, he, rfl⟩
    exact lower f hf (fun i hi => (he i hi).trans (agree i hi).symm)

theorem first_four {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 5 ∧ a 3 = 4 := by
  have h0 : a 0 = witness 0 := by
    apply next_value ha 0 (by intro i hi; omega)
    intro f hf _
    exact hf.1 0
  have h1 : a 1 = witness 1 := by
    apply next_value ha 1
    · intro i hi
      interval_cases i
      exact h0.symm
    · intro f hf he
      have e0 : f 0 = 1 := he 0 (by decide)
      have hp := hf.1 1
      have hd : f 1 ≠ f 0 := hf.2.1.ne (by decide)
      have hx := hf.2.2 0 0
      change (f 0 : ℤ) ≠ (f 1 : ℤ) - f 0 at hx
      change 3 ≤ f 1
      omega
  have h2 : a 2 = witness 2 := by
    apply next_value ha 2
    · intro i hi
      interval_cases i <;> first | exact h0.symm | exact h1.symm
    · intro f hf he
      have e0 : f 0 = 1 := he 0 (by decide)
      have e1 : f 1 = 3 := he 1 (by decide)
      have hp := hf.1 2
      have hd0 : f 2 ≠ f 0 := hf.2.1.ne (by decide)
      have hd1 : f 2 ≠ f 1 := hf.2.1.ne (by decide)
      have hx := hf.2.2 0 2
      have hy := hf.2.2 1 0
      change (f 2 : ℤ) ≠ (f 1 : ℤ) - f 0 at hx
      change (f 0 : ℤ) ≠ (f 2 : ℤ) - f 1 at hy
      change 5 ≤ f 2
      omega
  have h3 : a 3 = witness 3 := by
    apply next_value ha 3
    · intro i hi
      interval_cases i <;> first | exact h0.symm | exact h1.symm | exact h2.symm
    · intro f hf he
      have e0 : f 0 = 1 := he 0 (by decide)
      have e1 : f 1 = 3 := he 1 (by decide)
      have hp := hf.1 3
      have hd0 : f 3 ≠ f 0 := hf.2.1.ne (by decide)
      have hd1 : f 3 ≠ f 1 := hf.2.1.ne (by decide)
      have hx := hf.2.2 0 3
      change (f 3 : ℤ) ≠ (f 1 : ℤ) - f 0 at hx
      change 4 ≤ f 3
      omega
  exact ⟨h0, h1, h2, h3⟩

theorem one_not_mem : ¬ InA328982 1 := by
  rintro (⟨m, hm⟩ | ⟨m, hm, he⟩)
  · omega
  · split_ifs at he <;> omega

end A328983

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328983.main) := by
  intro h
  obtain ⟨_, _, h2, h3⟩ := A328983.first_four A328983.earliest_spec
  have hd := (h A328983.earliest A328983.earliest_spec 1 (by decide)).mp A328983.one_not_mem 2
  change (A328983.earliest 3 : ℤ) - A328983.earliest 2 ≠ -1 at hd
  rw [h3, h2] at hd
  norm_num at hd
