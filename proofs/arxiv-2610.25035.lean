import OMAStatements.S_arxiv_2610_25035
import Mathlib

-- (⇒) Two orthonormal eigenvectors e_i, e_j give λ_i λ_j ≤ 0. (⇐) Writing A = U D Uᵀ, the form is
-- ⟨Aa, b⟩ = ∑ λ_i x_i y_i with x = Uᵀa, y = Uᵀb; this is P - N with P, N positive semidefinite of
-- rank at most one (P(a,b)² = P(a,a) P(b,b), likewise N), and then
-- (P₁₁ - N₁₁)(P₂₂ - N₂₂) - (P₁₂ - N₁₂)² = 2 P₁₂N₁₂ - P₁₁N₂₂ - N₁₁P₂₂ ≤ 0.

namespace OMA.Proof_arxiv_2610_25035

open Matrix

theorem rank_one {ι : Type} (S : Finset ι) (hS : S.card ≤ 1) (c x y : ι → ℝ) :
    (∑ i ∈ S, c i * x i * y i) ^ 2 = (∑ i ∈ S, c i * x i * x i) * (∑ i ∈ S, c i * y i * y i) := by
  by_cases hs : S = ∅
  · subst hs; simp
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hs
    have : S = {p} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hp, fun q hq => Finset.card_le_one.1 hS q hq p hp⟩
    subst this
    simp only [Finset.sum_singleton]
    ring

theorem key (P11 P22 P12 N11 N22 N12 : ℝ) (h1 : 0 ≤ P11) (h2 : 0 ≤ P22) (h3 : 0 ≤ N11)
    (h4 : 0 ≤ N22) (hP : P12 ^ 2 = P11 * P22) (hN : N12 ^ 2 = N11 * N22) :
    (P11 - N11) * (P22 - N22) - (P12 - N12) ^ 2 ≤ 0 := by
  have hX : 0 ≤ P11 * N22 := mul_nonneg h1 h4
  have hY : 0 ≤ N11 * P22 := mul_nonneg h3 h2
  have hZ : (P12 * N12) ^ 2 = (P11 * N22) * (N11 * P22) := by
    rw [mul_pow, hP, hN]; ring
  have h2Z : 2 * (P12 * N12) ≤ P11 * N22 + N11 * P22 := by
    nlinarith [sq_nonneg (P11 * N22 - N11 * P22), sq_nonneg (P11 * N22 + N11 * P22 - 2 * (P12 * N12))]
  nlinarith [hP, hN]

theorem form (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∃ φ : (Fin n → ℝ) → (Fin n → ℝ), ∀ a b : Fin n → ℝ,
      a ⬝ᵥ (A *ᵥ b) = ∑ i, hA.eigenvalues i * φ a i * φ b i := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hAU : A * U = U * diagonal hA.eigenvalues := by
    ext i j
    have := congrFun (hA.mulVec_eigenvectorBasis j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [hU, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [this, mul_comm]
  have hA' : A = U * diagonal hA.eigenvalues * Uᵀ := by
    rw [← hAU, Matrix.mul_assoc, hUU, Matrix.mul_one]
  refine ⟨fun w => Uᵀ *ᵥ w, fun a b => ?_⟩
  have hb : A *ᵥ b = U *ᵥ (diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ b)) := by
    conv_lhs => rw [hA']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hb, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
  simp only [mulVec_diagonal]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem main_proof : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
    (∀ u v : Fin n → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
      (u ⬝ᵥ (A *ᵥ u)) * (v ⬝ᵥ (A *ᵥ v)) - (u ⬝ᵥ (A *ᵥ v)) ^ 2 ≤ 0) ↔
    ((Finset.univ.filter fun i => 0 < hA.eigenvalues i).card ≤ 1 ∧
      (Finset.univ.filter fun i => hA.eigenvalues i < 0).card ≤ 1) := by
  intro n A hA
  set e := hA.eigenvectorBasis
  have hdot : ∀ i j, (⇑(e i) : Fin n → ℝ) ⬝ᵥ ⇑(e j) = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.1 e.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct_comm] using this
  have hev : ∀ i j, (⇑(e i) : Fin n → ℝ) ⬝ᵥ (A *ᵥ ⇑(e j)) = hA.eigenvalues j * (if i = j then 1 else 0) := by
    intro i j
    rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hdot]
  constructor
  · intro H
    have pair : ∀ i j, i ≠ j → hA.eigenvalues i * hA.eigenvalues j ≤ 0 := by
      intro i j hij
      have := H (e i) (e j) (by rw [hdot]; simp) (by rw [hdot]; simp) (by rw [hdot, if_neg hij])
      rw [hev, hev, hev] at this
      simpa [hij] using this
    refine ⟨Finset.card_le_one.2 fun i hi j hj => ?_, Finset.card_le_one.2 fun i hi j hj => ?_⟩
    · by_contra hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := pair i j hij
      nlinarith
    · by_contra hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := pair i j hij
      nlinarith
  · rintro ⟨hpos, hneg⟩ u v _ _ _
    obtain ⟨φ, hφ⟩ := form n A hA
    set ev := hA.eigenvalues
    set Sp := Finset.univ.filter fun i => 0 < ev i
    set Sn := Finset.univ.filter fun i => ev i < 0
    have hsplit : ∀ a b : Fin n → ℝ, a ⬝ᵥ (A *ᵥ b) =
        (∑ i ∈ Sp, ev i * φ a i * φ b i) - (∑ i ∈ Sn, (-ev i) * φ a i * φ b i) := by
      intro a b
      rw [hφ]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < ev i)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => ¬ 0 < ev i)
        (fun i => ev i < 0)]
      have hz : ∑ i ∈ (Finset.univ.filter fun i => ¬ 0 < ev i).filter (fun i => ¬ ev i < 0),
          ev i * φ a i * φ b i = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have : ev i = 0 := by linarith [not_lt.1 hi.1, not_lt.1 hi.2]
        rw [this]; ring
      have hn : (Finset.univ.filter fun i => ¬ 0 < ev i).filter (fun i => ev i < 0) = Sn := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sn]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨not_lt.2 h.le, h⟩
      rw [hz, hn, add_zero]
      simp only [neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
      rfl
    rw [hsplit u u, hsplit v v, hsplit u v]
    apply key
    · exact Finset.sum_nonneg fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sp] at hi
        have := mul_self_nonneg (φ u i); nlinarith
    · exact Finset.sum_nonneg fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sp] at hi
        have := mul_self_nonneg (φ v i); nlinarith
    · exact Finset.sum_nonneg fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sn] at hi
        have := mul_self_nonneg (φ u i); nlinarith
    · exact Finset.sum_nonneg fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sn] at hi
        have := mul_self_nonneg (φ v i); nlinarith
    · exact rank_one Sp hpos ev (φ u) (φ v)
    · exact rank_one Sn hneg (fun i => -ev i) (φ u) (φ v)

end OMA.Proof_arxiv_2610_25035

open OMA.Proof_arxiv_2610_25035 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := main_proof
