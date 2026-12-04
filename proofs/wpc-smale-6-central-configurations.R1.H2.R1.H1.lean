import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1

open Finset OMA.S_wpc_smale_6_central_configurations

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H1 := by
  intro h n m hm hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let M : ℝ := ∑ i : Fin (k + 3), m i
  have hM : 0 < M := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have hM_ne : M ≠ 0 := hM.ne'
  let m' : Fin (k + 3) → ℝ := fun i => m i / M
  have hm' : ∀ i, 0 < m' i := fun i => div_pos (hm i) hM
  have hm'_sum : ∑ i, m' i = 1 := by
    simp only [m', ← Finset.sum_div]
    exact div_self hM_ne
  obtain ⟨T, hT⟩ := h k m' hm' hm'_sum
  refine ⟨T, fun q hq => ?_⟩
  rcases hq with ⟨hq_inj, l, hl⟩
  have h01_ne : (0 : Fin (k + 3)) ≠ 1 := by
    intro h01
    have hval := congrArg Fin.val h01
    simp [Nat.mod_eq_of_lt (show 1 < k + 3 by omega)] at hval
  let a : ℂ := q 1 - q 0
  let b : ℂ := q 0
  have ha : a ≠ 0 := sub_ne_zero.mpr (fun h10 => h01_ne (hq_inj h10.symm))
  let p : Fin (k + 3) → ℂ := fun i => a⁻¹ * (q i - b)
  have hp0 : p 0 = 0 := by
    simp [p, b]
  have hp1 : p 1 = 1 := by
    simp [p, a, b, inv_mul_cancel₀ ha]
  have hqp : ∀ i, q i = a * p i + b := by
    intro i
    simp [p, mul_inv_cancel_left₀ ha]
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply hq_inj
    rw [hqp i, hqp j, hij]
  have hcom : centreOfMass m' p = a⁻¹ * (centreOfMass m q - b) := by
    unfold centreOfMass
    rw [hm'_sum, inv_one, one_smul]
    have hsum_m' : ∑ j : Fin (k + 3), m' j • p j =
        a⁻¹ * ((∑ j : Fin (k + 3), m' j • q j) - (∑ j : Fin (k + 3), m' j • b)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [p, Complex.real_smul]
      ring
    rw [hsum_m']
    congr 1
    congr 1
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [m', M, div_eq_inv_mul, mul_smul]
    · rw [← Finset.sum_smul, hm'_sum, one_smul]
  have hp_cc : IsCentralConfiguration m' p := by
    refine ⟨hp_inj, (‖a‖ ^ 3 / M) * l, fun i => ?_⟩
    have hdiff : ∀ j, p j - p i = a⁻¹ * (q j - q i) := by
      intro j
      simp only [p]
      ring
    have hcom_diff : p i - centreOfMass m' p = a⁻¹ * (q i - centreOfMass m q) := by
      rw [hcom]
      simp only [p]
      ring
    have hlhs : ∑ j ∈ univ.erase i, (m' j / ‖p j - p i‖ ^ 3) • (p j - p i) =
        (‖a‖ ^ 3 / M) • (a⁻¹ * ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i)) := by
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdiff j, norm_mul, norm_inv, mul_pow, inv_pow]
      have hscalar : m' j / ((‖a‖ ^ 3)⁻¹ * ‖q j - q i‖ ^ 3) =
          (‖a‖ ^ 3 / M) * (m j / ‖q j - q i‖ ^ 3) := by
        simp only [m', div_mul_eq_div_div, div_inv_eq_mul]
        ring
      rw [hscalar, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rw [hlhs, hl i, hcom_diff]
    simp only [Complex.real_smul]
    push_cast
    ring
  exact ⟨p, hT p hp_cc hp0 hp1, a, b, ha, hqp⟩
