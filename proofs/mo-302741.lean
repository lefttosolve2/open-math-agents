import OMAStatements.S_mo_302741
import Mathlib

open Matrix

theorem mo302741_root (z : ℂ) (hz : ‖z‖ = 1) (m : ℕ) (hm : 0 < m) :
    ∃ c : ℂ, c ^ m = z ∧ ‖c‖ = 1 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact zero_ne_one hz
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul : (m : ℂ) * (Complex.log z / m) = Complex.log z := by
    field_simp
  have hpow : Complex.exp (Complex.log z / m) ^ m = z := by
    rw [← Complex.exp_nat_mul, hmul, Complex.exp_log hz0]
  refine ⟨Complex.exp (Complex.log z / m), hpow, ?_⟩
  have h1 : ‖Complex.exp (Complex.log z / m)‖ ^ m = 1 := by
    rw [← norm_pow, hpow, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp h1

theorem mo302741_star_mul (c : ℂ) (hc : ‖c‖ = 1) : star c * c = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hc]
  simp

theorem mo302741_unitary {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    (c • U)ᴴ * (c • U) = 1 := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU,
    mo302741_star_mul c hc, one_smul]

theorem mo302741_congr {n : ℕ} (c : ℂ) (U A : Matrix (Fin n) (Fin n) ℂ) :
    (c • U) * A * (c • U)ᵀ = (c * c) • (U * A * Uᵀ) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem mo302741_det_norm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) :
    ‖U.det‖ = 1 := by
  have h : star U.det * U.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hU, Matrix.det_one]
  rw [Complex.star_def, Complex.conj_mul'] at h
  have h2 : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

theorem OMA.solution : type_of% @OMA.S_mo_302741.main := by
  intro n k hn hk A
  constructor
  · rintro ⟨U, d, hU, hd, hUA⟩ ζ hζ
    have hζn : ‖ζ‖ = 1 := by
      have h1 : ‖ζ‖ ^ k = 1 := by rw [← norm_pow, hζ, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').mp h1
    have hdet : ‖U.det‖ = 1 := mo302741_det_norm U hU
    have hdet0 : U.det ≠ 0 := by
      intro h
      rw [h, norm_zero] at hdet
      exact zero_ne_one hdet
    have hz : ‖ζ / U.det‖ = 1 := by rw [norm_div, hζn, hdet, div_one]
    obtain ⟨c, hc, hcn⟩ := mo302741_root (ζ / U.det) hz n hn
    refine ⟨c • U, d, c * c, mo302741_unitary c hcn U hU, ?_, hd, ?_, ?_, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hc]
      field_simp
    · rw [norm_mul, hcn, mul_one]
    · rw [mo302741_congr, hUA]
    · rw [← hUA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hcc : (c * c) ^ n = (c ^ n) ^ 2 := by ring
      rw [hcc, hc]
      field_simp
  · intro h
    obtain ⟨W, d, phase, hW, -, hd, hp, hWA, -⟩ := h 1 (one_pow k)
    have hp0 : phase ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hp
      exact zero_ne_one hp
    have hpi : ‖phase⁻¹‖ = 1 := by rw [norm_inv, hp, inv_one]
    obtain ⟨c, hc, hcn⟩ := mo302741_root phase⁻¹ hpi 2 two_pos
    refine ⟨c • W, d, mo302741_unitary c hcn W hW, hd, ?_⟩
    rw [mo302741_congr, hWA, smul_smul, ← pow_two, hc, inv_mul_cancel₀ hp0, one_smul]
