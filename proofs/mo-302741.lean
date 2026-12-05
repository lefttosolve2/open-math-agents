import OMAStatements.S_mo_302741
open OMA.S_mo_302741
open scoped BigOperators
open Matrix Complex
namespace OMAAux_S_mo_302741
open scoped BigOperators
open Matrix Complex
theorem main_aux : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ A : Matrix (Fin n) (Fin n) ℂ,
    (∃ (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ),
      Uᴴ * U = 1 ∧ (∀ i, 0 ≤ d i) ∧
      U * A * Uᵀ = diagonal (fun i => (d i : ℂ))) ↔
    (∀ ζ : ℂ, ζ ^ k = 1 →
      ∃ (W : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (phase : ℂ),
        Wᴴ * W = 1 ∧ W.det = ζ ∧ (∀ i, 0 ≤ d i) ∧ ‖phase‖ = 1 ∧
        W * A * Wᵀ = phase • diagonal (fun i => (d i : ℂ)) ∧
        phase ^ n * (diagonal (fun i => (d i : ℂ))).det = ζ ^ 2 * A.det)  := by
  intro n k hn hk A
  have unorm : ∀ z : ℂ, star z * z = 1 → ‖z‖ = 1 := by
    intro z hz
    have := congrArg norm hz
    rw [norm_mul, norm_star, norm_one] at this
    nlinarith [norm_nonneg z]
  have us : ∀ z : ℂ, ‖z‖ = 1 → star z * z = 1 := by
    intro z hz
    rw [mul_comm]
    have := Complex.mul_conj z
    rw [Complex.normSq_eq_norm_sq, hz] at this
    simpa using this
  have scale : ∀ (c : ℂ) (U : Matrix (Fin n) (Fin n) ℂ), ‖c‖ = 1 → Uᴴ * U = 1 →
      (c • U)ᴴ * (c • U) = 1 ∧ (c • U) * A * (c • U)ᵀ = (c ^ 2) • (U * A * Uᵀ) := by
    intro c U hc hU
    constructor
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, us c hc, one_smul, hU]
    · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  constructor
  · rintro ⟨U, d, hU, hd, hA⟩ ζ hζ
    have detU : ‖U.det‖ = 1 := by
      refine unorm _ ?_
      have := congrArg Matrix.det hU
      rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
    have detU0 : U.det ≠ 0 := by
      intro h
      rw [h, norm_zero] at detU
      exact zero_ne_one detU
    have nz : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hk.ne'
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ζ / U.det) hn
    have nc : ‖c‖ = 1 := by
      have : ‖c‖ ^ n = 1 := by rw [← norm_pow, hc, norm_div, nz, detU, div_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) hn.ne').mp this
    obtain ⟨w1, w2⟩ := scale c U nc hU
    have dW : (c • U).det = ζ := by
      rw [Matrix.det_smul, Fintype.card_fin, hc, div_mul_cancel₀ _ detU0]
    refine ⟨c • U, d, c ^ 2, w1, dW, hd, by rw [norm_pow, nc, one_pow], by rw [w2, hA], ?_⟩
    have e : (diagonal (fun i => (d i : ℂ))).det = U.det ^ 2 * A.det := by
      rw [← hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    rw [e, ← pow_mul, mul_comm 2 n, pow_mul, hc, div_pow]
    field_simp
  · intro h
    obtain ⟨W, d, p, hW, _, hd, hp, hA, _⟩ := h 1 (one_pow k)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (p⁻¹) (show 0 < 2 by norm_num)
    have ns : ‖s‖ = 1 := by
      have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs, norm_inv, hp, inv_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).mp this
    have p0 : p ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hp
      exact zero_ne_one hp
    obtain ⟨w1, w2⟩ := scale s W ns hW
    refine ⟨s • W, d, w1, hd, ?_⟩
    rw [w2, hA, hs, smul_smul, inv_mul_cancel₀ p0, one_smul]
end OMAAux_S_mo_302741

theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by exact @OMAAux_S_mo_302741.main_aux
