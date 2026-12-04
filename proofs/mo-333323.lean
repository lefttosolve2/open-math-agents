import OMAStatements.S_mo_333323
import Mathlib

open MvPolynomial

def OMA.Good333 (m : Fin 2 →₀ ℕ) : Prop :=
  m = 0 ∨ (m 0 + m 1 = 4 ∧ (m 0 = 4 ∨ m 0 = 3 ∨ m 0 = 1 ∨ m 0 = 0)) ∨ 8 ≤ m 0 + m 1

lemma OMA.good333_add {a b : Fin 2 →₀ ℕ} (ha : OMA.Good333 a) (hb : OMA.Good333 b) :
    OMA.Good333 (a + b) := by
  rcases ha with rfl | ha
  · rw [zero_add]; exact hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right; right
  simp only [Finsupp.add_apply]
  omega

lemma OMA.good333_monomial {s : Fin 2 →₀ ℕ} (c : ℂ) (hs : OMA.Good333 s) :
    ∀ m ∈ (monomial s c).support, OMA.Good333 m := by
  intro m hm
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this
  subst this
  exact hs

lemma OMA.mem_R_good333 {p : MvPolynomial (Fin 2) ℂ} (hp : p ∈ OMA.S_mo_333323.R) :
    ∀ m ∈ p.support, OMA.Good333 m := by
  unfold OMA.S_mo_333323.R at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [X_pow_eq_monomial]
      apply OMA.good333_monomial
      right; left
      simp
    · rw [← pow_one (X 1 : MvPolynomial (Fin 2) ℂ), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul]
      apply OMA.good333_monomial
      right; left
      simp
    · rw [← pow_one (X 0 : MvPolynomial (Fin 2) ℂ), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul]
      apply OMA.good333_monomial
      right; left
      simp
    · rw [X_pow_eq_monomial]
      apply OMA.good333_monomial
      right; left
      simp
  | algebraMap r =>
    have h : (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) r) = monomial 0 r := rfl
    rw [h]
    exact OMA.good333_monomial _ (Or.inl rfl)
  | add x y hx hy ihx ihy =>
    intro m hm
    rcases Finset.mem_union.1 (support_add hm) with h | h
    · exact ihx m h
    · exact ihy m h
  | mul x y hx hy ihx ihy =>
    intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul x y hm)
    exact OMA.good333_add (ihx a ha) (ihy b hb)

theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  have hgen : ∀ q ∈ ({X 0 ^ 4, X 0 ^ 3 * X 1, X 0 * X 1 ^ 3, X 1 ^ 4} :
      Set (MvPolynomial (Fin 2) ℂ)), q ∈ OMA.S_mo_333323.R :=
    fun q hq => Algebra.subset_adjoin hq
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, Subalgebra.pow_mem _ (hgen _ (by simp)) 2, ?_,
    (X 0 * X 1 ^ 3) ^ 2, Subalgebra.pow_mem _ (hgen _ (by simp)) 2, by ring⟩
  rintro ⟨h, hh, heq⟩
  have h1 : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) * (X 0 ^ 2 * X 1 ^ 2) = X 0 ^ 4 * h := by
    rw [← heq]; ring
  have h2 : X 0 ^ 2 * X 1 ^ 2 = h :=
    mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero 0)) h1
  subst h2
  have h3 : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ)
      = monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, mul_one]
  have h4 := OMA.mem_R_good333 hh (Finsupp.single 0 2 + Finsupp.single 1 2)
    (by rw [h3, support_monomial]; simp)
  rcases h4 with h4 | h4 | h4
  · have := DFunLike.congr_fun h4 0
    simp at this
  · simp at h4
  · simp at h4
