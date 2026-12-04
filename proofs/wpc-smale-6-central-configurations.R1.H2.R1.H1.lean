import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1

/-! Normalize a collision-free configuration by total mass and the first two positions.
Credit: @brennanmceachran. The reduction and its normalization are due to @Oceanswave. -/

open OMA.S_wpc_smale_6_central_configurations

private theorem normalized_central {n : ℕ} (m : Fin n → ℝ) (q : Fin n → ℂ)
    (a b : ℂ) (ha : a ≠ 0) (hM : (∑ i, m i) ≠ 0) (hq : IsCentralConfiguration m q) :
    IsCentralConfiguration (fun i => (∑ j, m j)⁻¹ * m i) (fun i => a * (q i - b)) := by
  classical
  let M := ∑ i, m i
  have htotal : ∑ i, M⁻¹ * m i = 1 := by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hM
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hcentre : centreOfMass (fun i => M⁻¹ * m i) (fun i => a * (q i - b)) =
      a * (centreOfMass m q - b) := by
    unfold centreOfMass
    rw [htotal, inv_one, one_smul]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    calc
      _ = ∑ i, ((M : ℂ)⁻¹ * a * ((m i : ℂ) * q i) -
          (M : ℂ)⁻¹ * a * b * (m i : ℂ)) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
        change _ = a * ((M : ℂ)⁻¹ * _ - b)
        rw [show (∑ i, m i) = M from rfl]
        field_simp [hMC]
        <;> ring
  obtain ⟨hinj, l, hl⟩ := hq
  refine ⟨fun i j hij => hinj (sub_left_inj.mp (mul_left_cancel₀ ha hij)), ?_⟩
  let c := M⁻¹ / ‖a‖ ^ 3
  refine ⟨c * l, ?_⟩
  intro i
  have hd (j : Fin n) : a * (q j - b) - a * (q i - b) = a * (q j - q i) := by ring
  change ∑ j ∈ Finset.univ.erase i, (M⁻¹ * m j / _ ) • _ = _
  rw [hcentre]
  calc
    _ = ∑ j ∈ Finset.univ.erase i, ((c : ℂ) * a) *
        ((m j / ‖q j - q i‖ ^ 3) • (q j - q i)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [hd, norm_mul, mul_pow]
          simp only [c, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
            Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by
      rw [← Finset.mul_sum, hl]
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H1 := by
  classical
  intro h n m hm hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let M := ∑ i, m i
  have hM : 0 < M := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have htotal : ∑ i, M⁻¹ * m i = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hM.ne'
  obtain ⟨T, hT⟩ := h k (fun i => M⁻¹ * m i) (fun i => mul_pos (inv_pos.mpr hM) (hm i)) htotal
  refine ⟨T, ?_⟩
  intro q hq
  let d := q 1 - q 0
  have hindices : (1 : Fin (k + 3)) ≠ 0 := by simp
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun he => hindices (hq.1 he))
  let p := fun i => d⁻¹ * (q i - q 0)
  have hp := normalized_central m q d⁻¹ (q 0) (inv_ne_zero hd) hM.ne' hq
  refine ⟨p, hT p hp (by simp [p]) (by change d⁻¹ * d = 1; exact inv_mul_cancel₀ hd),
    d, q 0, hd, ?_⟩
  intro i
  simp [p, hd]
