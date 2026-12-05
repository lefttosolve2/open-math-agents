import OMAStatements.S_arxiv_2610_25035
import Mathlib

open Matrix

lemma OMA.bilin_aux (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (u v : Fin n → ℝ) :
    u ⬝ᵥ ((U * diagonal lam * Uᵀ) *ᵥ v) = ∑ i, lam i * ((Uᵀ *ᵥ u) i) * ((Uᵀ *ᵥ v) i) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma OMA.orth_aux (n : ℕ) (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (a b : Fin n → ℝ) :
    (U *ᵥ a) ⬝ᵥ (U *ᵥ b) = a ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

lemma OMA.lagrange (n : ℕ) (lam x y : Fin n → ℝ) :
    2 * ((∑ i, lam i * x i * x i) * (∑ i, lam i * y i * y i) - (∑ i, lam i * x i * y i) ^ 2)
      = ∑ i, ∑ j, lam i * lam j * (x i * y j - x j * y i) ^ 2 := by
  have h1 : (∑ i, lam i * x i * x i) * (∑ i, lam i * y i * y i)
      = ∑ i, ∑ j, (lam i * x i * x i) * (lam j * y j * y j) := Finset.sum_mul_sum _ _ _ _
  have h2 : (∑ i, lam i * x i * x i) * (∑ i, lam i * y i * y i)
      = ∑ i, ∑ j, (lam j * x j * x j) * (lam i * y i * y i) := by
    rw [h1, Finset.sum_comm]
  have h3 : (∑ i, lam i * x i * y i) ^ 2
      = ∑ i, ∑ j, (lam i * x i * y i) * (lam j * x j * y j) := by
    rw [sq, Finset.sum_mul_sum]
  have hS : ∑ i, ∑ j, lam i * lam j * (x i * y j - x j * y i) ^ 2
      = (∑ i, ∑ j, (lam i * x i * x i) * (lam j * y j * y j))
        + (∑ i, ∑ j, (lam j * x j * x j) * (lam i * y i * y i))
        - 2 * ∑ i, ∑ j, (lam i * x i * y i) * (lam j * x j * y j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  linear_combination h1 + h2 - 2 * h3 - hS

lemma OMA.abstract_main (n : ℕ) (A U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hU : Uᵀ * U = 1) (hA : A = U * diagonal lam * Uᵀ) :
    (∀ u v : Fin n → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ 0) ↔
    ((Finset.univ.filter fun i => 0 < lam i).card ≤ 1 ∧
      (Finset.univ.filter fun i => lam i < 0).card ≤ 1) := by
  subst hA
  constructor
  · intro h
    have hpair : ∀ i j, i ≠ j → lam i * lam j ≤ 0 := by
      intro i j hij
      have h1 := h (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single j 1)
        (by rw [OMA.orth_aux n U hU]; simp) (by rw [OMA.orth_aux n U hU]; simp)
        (by rw [OMA.orth_aux n U hU]; simp [hij])
      rw [OMA.bilin_aux, OMA.bilin_aux, OMA.bilin_aux] at h1
      have hi : Uᵀ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      have hj : Uᵀ *ᵥ (U *ᵥ Pi.single j 1) = Pi.single j 1 := by
        rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
      rw [hi, hj] at h1
      have e1 : ∑ k, lam k * (Pi.single i (1:ℝ) : Fin n → ℝ) k * (Pi.single i (1:ℝ) : Fin n → ℝ) k
          = lam i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          simp [Pi.single_apply, hb]
        · simp
      have e2 : ∑ k, lam k * (Pi.single j (1:ℝ) : Fin n → ℝ) k * (Pi.single j (1:ℝ) : Fin n → ℝ) k
          = lam j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Pi.single_apply, hb]
        · simp
      have e3 : ∑ k, lam k * (Pi.single i (1:ℝ) : Fin n → ℝ) k * (Pi.single j (1:ℝ) : Fin n → ℝ) k
          = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k = i
        · subst hk
          simp [Pi.single_apply, hij]
        · simp [Pi.single_apply, hk]
      rw [e1, e2, e3] at h1
      linarith
    constructor
    · by_contra hc
      rw [not_le] at hc
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := hpair i j hij
      have := mul_pos hi hj
      linarith
    · by_contra hc
      rw [not_le] at hc
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := hpair i j hij
      have := mul_pos_of_neg_of_neg hi hj
      linarith
  · rintro ⟨hp, hn⟩ u v _ _ _
    have hsign : ∀ i j, i ≠ j → lam i * lam j ≤ 0 := by
      intro i j hij
      rcases lt_trichotomy (lam i) 0 with hi | hi | hi
      · rcases lt_or_ge (lam j) 0 with hj | hj
        · exact absurd (Finset.card_le_one.mp hn i (by simp [hi]) j (by simp [hj])) hij
        · exact mul_nonpos_iff.mpr (Or.inr ⟨hi.le, hj⟩)
      · simp [hi]
      · rcases lt_or_ge 0 (lam j) with hj | hj
        · exact absurd (Finset.card_le_one.mp hp i (by simp [hi]) j (by simp [hj])) hij
        · exact mul_nonpos_iff.mpr (Or.inl ⟨hi.le, hj⟩)
    rw [OMA.bilin_aux, OMA.bilin_aux, OMA.bilin_aux]
    have hL := OMA.lagrange n lam (Uᵀ *ᵥ u) (Uᵀ *ᵥ v)
    have hnonpos : ∑ i, ∑ j, lam i * lam j *
        ((Uᵀ *ᵥ u) i * (Uᵀ *ᵥ v) j - (Uᵀ *ᵥ u) j * (Uᵀ *ᵥ v) i) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp
      · exact mul_nonpos_iff.mpr (Or.inr ⟨hsign i j hij, sq_nonneg _⟩)
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  have hUU : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
      * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hA' : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * diagonal hA.eigenvalues
      * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa using h
  exact OMA.abstract_main n A _ _ hUU hA'
