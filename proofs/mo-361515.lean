import OMAStatements.S_mo_361515
import Mathlib



open OMA.S_mo_361515

theorem OMA.solution : type_of% @OMA.S_mo_361515.main := by
  intro V hNorm hSpace hComplete φ
  constructor
  · intro h
    let S : ℕ × ℕ → Set V := fun p => {f | ∃ j : ℕ, (p.2 : ℝ) < |φ p.1 j f|}
    have hSopen : ∀ p, IsOpen (S p) := by
      rintro ⟨i, n⟩
      have hS_eq : S (i, n) = ⋃ j : ℕ, {f : V | (n : ℝ) < |φ i j f|} := by
        ext f
        simp [S]
      rw [hS_eq]
      apply isOpen_iUnion
      intro j
      have hcont : Continuous fun f : V => |φ i j f| := (φ i j).continuous.abs
      exact isOpen_lt continuous_const hcont
    have hSdense : ∀ p, Dense (S p) := by
      rintro ⟨i, n⟩
      rw [dense_iff_inter_open]
      intro U hU hUne
      rcases hUne with ⟨x, hxU⟩
      by_cases hx : x ∈ S (i, n)
      · exact ⟨x, ⟨hxU, hx⟩⟩
      · have hx_bound : ∀ j : ℕ, |φ i j x| ≤ (n : ℝ) := by
          intro j
          by_contra hle
          exact hx ⟨j, not_le.mp hle⟩
        rcases h i with ⟨f_i, hf_i⟩
        have hf_i_ne : f_i ≠ 0 := by
          intro h0
          rcases hf_i 0 with ⟨j, hj⟩
          rw [h0, map_zero, abs_zero] at hj
          norm_num at hj
        have hnorm_pos : 0 < ‖f_i‖ := norm_pos_iff.mpr hf_i_ne
        rcases Metric.isOpen_iff.mp hU x hxU with ⟨ε, hεpos, hball⟩
        let t : ℝ := ε / (2 * ‖f_i‖)
        have htpos : 0 < t := by
          dsimp [t]
          apply div_pos hεpos
          exact mul_pos (by norm_num) hnorm_pos
        have ht_norm : t * ‖f_i‖ = ε / 2 := by
          dsimp [t]
          have h2pos : 0 < 2 * ‖f_i‖ := mul_pos (by norm_num) hnorm_pos
          field_simp [h2pos.ne']
        rcases exists_nat_gt ((2 * (n : ℝ)) / t) with ⟨N, hN⟩
        rcases hf_i N with ⟨j, hj⟩
        have hlarge : (2 * (n : ℝ)) / t < |φ i j f_i| := lt_trans hN hj
        have h2 : (2 * (n : ℝ)) < t * |φ i j f_i| := by
          have h' := (div_lt_iff₀ htpos).mp hlarge
          simpa [mul_comm] using h'
        let y : V := x + t • f_i
        have hyU : y ∈ U := by
          apply hball
          rw [Metric.mem_ball]
          have hdist : dist y x = t * ‖f_i‖ := by
            dsimp [y]
            rw [dist_eq_norm]
            have hsub : x + t • f_i - x = t • f_i := by abel
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
          rw [hdist, ht_norm]
          linarith
        have hyS : y ∈ S (i, n) := by
          refine ⟨j, ?_⟩
          have hlin : φ i j y = φ i j x + t * φ i j f_i := by
            dsimp [y]
            simp [map_add, map_smul, smul_eq_mul]
          rw [hlin]
          have hA : |φ i j x| ≤ (n : ℝ) := hx_bound j
          have hB : |t * φ i j f_i| = t * |φ i j f_i| := by
            rw [abs_mul, abs_of_pos htpos]
          have htri : |t * φ i j f_i| - |φ i j x| ≤ |φ i j x + t * φ i j f_i| := by
            have h := abs_add_le (φ i j x + t * φ i j f_i) (-(φ i j x))
            have h1 : (φ i j x + t * φ i j f_i) + -(φ i j x) = t * φ i j f_i := by ring
            rw [h1, abs_neg] at h
            linarith
          have hgt : (n : ℝ) < |t * φ i j f_i| - |φ i j x| := by
            rw [hB]
            linarith
          exact lt_of_lt_of_le hgt htri
        exact ⟨y, ⟨hyU, hyS⟩⟩
    have hDense : Dense (⋂ p, S p) := dense_iInter_of_isOpen hSopen hSdense
    rcases hDense.nonempty with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro i n
    have hf' : f ∈ S (i, n) := Set.mem_iInter.mp hf (i, n)
    exact hf'
  · rintro ⟨f, hf⟩ i
    exact ⟨f, fun n => hf i n⟩
