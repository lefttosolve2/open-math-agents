import OMAStatements.S_arxiv_2109_14504

open scoped NNReal ENNReal

open OMA.S_arxiv_2109_14504

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  classical
  intro m n K N q CK CX hCK hCX hneg hadd _ hhom htriangle
  have qneg (x : V m) : q (-x) = q x := by
    simpa using hhom (-1 : ℝ) x
  constructor
  · have hCX₀ : (CX : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCX.ne'
    apply (ENNReal.inv_mul_le_iff hCX₀ ENNReal.coe_ne_top).mpr
    unfold recoveryError sectionRadius
    rw [ENNReal.mul_iInf_of_ne hCX₀ ENNReal.coe_ne_top]
    refine le_iInf fun φ => iSup_le fun x => iSup_le fun hx => ?_
    have hNx : N x = 0 := hx.2
    have ha : (q (x - φ 0) : ℝ≥0∞) ≤
        ⨆ (z : V m) (_ : z ∈ K), (q (z - φ (N z)) : ℝ≥0∞) := by
      have h := le_iSup₂_of_le (f := fun z (_ : z ∈ K) =>
        (q (z - φ (N z)) : ℝ≥0∞)) x hx.1 le_rfl
      simpa [hNx] using h
    have hb : (q (-x - φ 0) : ℝ≥0∞) ≤
        ⨆ (z : V m) (_ : z ∈ K), (q (z - φ (N z)) : ℝ≥0∞) := by
      have h := le_iSup₂_of_le (f := fun z (_ : z ∈ K) =>
        (q (z - φ (N z)) : ℝ≥0∞)) (-x) (hneg x hx.1) le_rfl
      simpa [hNx] using h
    have hsplit : (2 : ℝ) • x = (x - φ 0) + -(-x - φ 0) := by
      rw [two_smul]
      abel
    have htwo := htriangle (x - φ 0) (-(-x - φ 0))
    rw [← hsplit, hhom, qneg] at htwo
    have hn : ‖(2 : ℝ)‖₊ = 2 := NNReal.eq (by norm_num)
    rw [hn] at htwo
    have hbound : q x ≤ CX * max (q (x - φ 0)) (q (-x - φ 0)) := by
      have hsum := add_le_add (le_max_left (q (x - φ 0)) (q (-x - φ 0)))
        (le_max_right (q (x - φ 0)) (q (-x - φ 0)))
      have h := htwo.trans (mul_le_mul_right hsum CX)
      rw [← two_mul, mul_left_comm] at h
      exact le_of_mul_le_mul_left h (by norm_num)
    have hm : (↑(max (q (x - φ 0)) (q (-x - φ 0))) : ℝ≥0∞) ≤
        ⨆ (z : V m) (_ : z ∈ K), (q (z - φ (N z)) : ℝ≥0∞) := by
      rcases le_total (q (x - φ 0)) (q (-x - φ 0)) with h | h
      · simpa only [max_eq_right h] using hb
      · simpa only [max_eq_left h] using ha
    have hcoe := ENNReal.coe_le_coe.mpr hbound
    rw [ENNReal.coe_mul] at hcoe
    exact hcoe.trans (mul_le_mul_right hm _)
  · let φ (y : V n) : V m :=
      if h : ∃ x ∈ K, N x = y then h.choose else 0
    unfold recoveryError
    refine iInf_le_of_le φ (iSup_le fun x => iSup_le fun hx => ?_)
    have h : ∃ z ∈ K, N z = N x := ⟨x, hx, rfl⟩
    have hφ : φ (N x) ∈ K ∧ N (φ (N x)) = N x := by
      simpa only [φ, dif_pos h] using h.choose_spec
    obtain ⟨z, hz, he⟩ := hadd x hx (-φ (N x)) (hneg _ hφ.1)
    rw [← sub_eq_add_neg] at he
    have hCKpos : 0 < (CK : ℝ) := by exact_mod_cast (show 0 < CK by linarith)
    have hzN : N z = 0 := by
      have hh := congrArg N he
      simp only [map_sub, map_smul, hφ.2, sub_self] at hh
      exact (smul_eq_zero.mp hh.symm).resolve_left hCKpos.ne'
    have hnorm : ‖(CK : ℝ)‖₊ = CK := NNReal.eq (by simp)
    rw [he, hhom, hnorm, ENNReal.coe_mul]
    have hle : (q z : ℝ≥0∞) ≤ sectionRadius K N q :=
      le_iSup₂_of_le (f := fun y (_ : y ∈ K ∩ (N.ker : Set (V m))) =>
        (q y : ℝ≥0∞)) z ⟨hz, hzN⟩ le_rfl
    exact mul_le_mul_right hle _
