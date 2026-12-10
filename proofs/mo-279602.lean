import OMAStatements.S_mo_279602

open OMA.S_mo_279602

private lemma card_Icc_one (N : ℕ) : (Finset.Icc 1 N).card = N := by
  have h : Finset.Icc 1 N = (Finset.range N).image (fun x => x + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hy, hxy⟩
      omega
  have hinj : Function.Injective (fun x : ℕ => x + 1) := by
    intro a b hab
    exact Nat.add_right_cancel hab
  rw [h, Finset.card_image_of_injective (Finset.range N) hinj, Finset.card_range]

private lemma norm_cpow_ofReal_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) (r : ℝ) :
    ‖z ^ (r : ℂ)‖ = 1 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    norm_num at hz
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
  have hre : (Complex.log z * (r : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.log_re, hz]
  rw [hre, Real.exp_zero]

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    unfold S
    calc ‖∑ n ∈ Finset.Icc 1 N, z ^ (H n : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro n _
            exact norm_cpow_ofReal_of_norm_one hz _
      _ = (N : ℝ) := by
            rw [Finset.sum_const, card_Icc_one]
            simp
  · have hS : S N 1 = (N : ℂ) := by
      unfold S
      simp only [Complex.one_cpow]
      rw [Finset.sum_const, card_Icc_one]
      simp
    rw [hS, Complex.norm_natCast]
