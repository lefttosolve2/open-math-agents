import OMAStatements.S_mo_333323

-- Problem: Differential criterion for regular sequences
-- Upstream: formal-conjectures statements/mo-333323.lean:0 (declaration OMA.S_mo_333323.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MvPolynomial OMA.S_mo_333323

namespace OMA.P_mo_333323

def Good (e : Fin 2 →₀ ℕ) : Prop := (e 0 + e 1) % 4 = 0 ∧ ¬ (e 0 = 2 ∧ e 1 = 2)

lemma good_add {e f : Fin 2 →₀ ℕ} (he : Good e) (hf : Good f) : Good (e + f) := by
  unfold Good at *
  simp only [Finsupp.add_apply]
  omega

def P (p : MvPolynomial (Fin 2) ℂ) : Prop := ∀ e, ¬ Good e → p.coeff e = 0

lemma P_monomial (e : Fin 2 →₀ ℕ) (he : Good e) (c : ℂ) : P (monomial e c) := by
  intro f hf
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact hf he

lemma P_add {p q} (hp : P p) (hq : P q) : P (p + q) := by
  intro e he; rw [coeff_add, hp e he, hq e he, add_zero]

lemma P_mul {p q} (hp : P p) (hq : P q) : P (p * q) := by
  intro e he
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : Good x.1
  · by_cases h2 : Good x.2
    · exact absurd (hx ▸ good_add h1 h2) he
    · rw [hq _ h2, mul_zero]
  · rw [hp _ h1, zero_mul]

lemma mono_eq (a b : ℕ) : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℂ) =
    monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

lemma good_of (a b : ℕ) (h : (a + b) % 4 = 0) (h2 : ¬ (a = 2 ∧ b = 2)) :
    Good (Finsupp.single 0 a + Finsupp.single 1 b) := by
  unfold Good
  simp [Finsupp.add_apply]
  omega

lemma P_R {p} (hp : p ∈ R) : P p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [show (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) = X 0 ^ 4 * X 1 ^ 0 by rw [pow_zero, mul_one], mono_eq]; exact P_monomial _ (good_of 4 0 rfl (by omega)) 1
    · rw [show (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) = X 0 ^ 3 * X 1 ^ 1 by rw [pow_one], mono_eq]; exact P_monomial _ (good_of 3 1 rfl (by omega)) 1
    · rw [show (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) = X 0 ^ 1 * X 1 ^ 3 by rw [pow_one], mono_eq]; exact P_monomial _ (good_of 1 3 rfl (by omega)) 1
    · rw [show (X 1 ^ 4 : MvPolynomial (Fin 2) ℂ) = X 0 ^ 0 * X 1 ^ 4 by rw [pow_zero, one_mul], mono_eq]; exact P_monomial _ (good_of 0 4 rfl (by omega)) 1
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_eq, ← monomial_zero']
    exact P_monomial _ (by unfold Good; simp) r
  | add x y _ _ hx hy => exact P_add hx hy
  | mul x y _ _ hx hy => exact P_mul hx hy

end OMA.P_mo_333323

open OMA.P_mo_333323 in
theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  have hA : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ R :=
    Algebra.subset_adjoin (by simp)
  have hB : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ R :=
    Algebra.subset_adjoin (by simp)
  refine ⟨(X 0 ^ 3 * X 1) * (X 0 ^ 3 * X 1), R.mul_mem hA hA, ?_, ⟨(X 0 * X 1 ^ 3) * (X 0 * X 1 ^ 3), R.mul_mem hB hB, by ring⟩⟩
  rintro ⟨h, hh, heq⟩
  have h2 : h = X 0 ^ 2 * X 1 ^ 2 := by
    have hne : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
    apply mul_left_cancel₀ hne
    rw [← heq]; ring
  have := P_R hh (Finsupp.single 0 2 + Finsupp.single 1 2) (by
    unfold Good; simp [Finsupp.add_apply])
  rw [h2, mono_eq, coeff_monomial, if_pos rfl] at this
  exact one_ne_zero this
