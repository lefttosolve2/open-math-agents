import OMAStatements.S_arxiv_2109_14504
import Mathlib

open scoped NNReal ENNReal
open OMA.S_arxiv_2109_14504

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  intro m n K N q CK CX hCK hCX hsym hadd hq0 hhom htri
  constructor
  · unfold recoveryError
    refine le_iInf fun φ => ?_
    set S : ℝ≥0∞ := ⨆ (x : V m) (_ : x ∈ K), (q (x - φ (N x)) : ℝ≥0∞) with hS
    have hmain : sectionRadius K N q ≤ (CX : ℝ≥0∞) * S := by
      unfold sectionRadius
      refine iSup₂_le fun x hx => ?_
      obtain ⟨hxK, hxker⟩ := hx
      have hNx : N x = 0 := LinearMap.mem_ker.mp hxker
      have ha : (q (x - φ 0) : ℝ≥0∞) ≤ S := by
        have h := le_iSup₂ (f := fun (x : V m) (_ : x ∈ K) => (q (x - φ (N x)) : ℝ≥0∞)) x hxK
        have h' : (q (x - φ (N x)) : ℝ≥0∞) ≤ S := h
        rw [hNx] at h'
        exact h'
      have hb : (q (-x - φ 0) : ℝ≥0∞) ≤ S := by
        have h := le_iSup₂ (f := fun (x : V m) (_ : x ∈ K) => (q (x - φ (N x)) : ℝ≥0∞)) (-x)
          (hsym x hxK)
        have h' : (q (-x - φ (N (-x))) : ℝ≥0∞) ≤ S := h
        rw [map_neg, hNx, neg_zero] at h'
        exact h'
      have key : q x ≤ CX * max (q (x - φ 0)) (q (-x - φ 0)) := by
        have h1 : q ((2:ℝ) • x) = 2 * q x := by
          rw [hhom, Real.nnnorm_two]
        have h2 : q (-x - φ 0) = q (x + φ 0) := by
          have h2' : -x - φ 0 = (-1:ℝ) • (x + φ 0) := by rw [neg_one_smul]; abel
          rw [h2', hhom]; simp
        have h3 : (2:ℝ) • x = (x - φ 0) + (x + φ 0) := by rw [two_smul]; abel
        have h4 := htri (x - φ 0) (x + φ 0)
        rw [← h3, h1, ← h2] at h4
        have h5 : q (x - φ 0) + q (-x - φ 0) ≤ 2 * max (q (x - φ 0)) (q (-x - φ 0)) := by
          rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
        have h6 : 2 * q x ≤ 2 * (CX * max (q (x - φ 0)) (q (-x - φ 0))) := by
          calc 2 * q x ≤ CX * (q (x - φ 0) + q (-x - φ 0)) := h4
            _ ≤ CX * (2 * max (q (x - φ 0)) (q (-x - φ 0))) := by gcongr
            _ = 2 * (CX * max (q (x - φ 0)) (q (-x - φ 0))) := by ring
        exact le_of_mul_le_mul_left h6 (by norm_num)
      calc (q x : ℝ≥0∞) ≤ ((CX * max (q (x - φ 0)) (q (-x - φ 0)) : ℝ≥0) : ℝ≥0∞) := by
            exact_mod_cast key
        _ = (CX : ℝ≥0∞) * max (q (x - φ 0) : ℝ≥0∞) (q (-x - φ 0) : ℝ≥0∞) := by
            rw [ENNReal.coe_mul, ENNReal.coe_max]
        _ ≤ (CX : ℝ≥0∞) * S := by gcongr; exact max_le ha hb
    calc (CX : ℝ≥0∞)⁻¹ * sectionRadius K N q ≤ (CX : ℝ≥0∞)⁻¹ * ((CX : ℝ≥0∞) * S) := by gcongr
      _ = S := ENNReal.inv_mul_cancel_left (by simpa using hCX.ne') ENNReal.coe_ne_top
  · classical
    unfold recoveryError
    let φ : V n → V m := fun y => if h : ∃ x ∈ K, N x = y then Classical.choose h else 0
    refine iInf_le_of_le φ ?_
    refine iSup₂_le fun x hxK => ?_
    have hex : ∃ x' ∈ K, N x' = N x := ⟨x, hxK, rfl⟩
    have hφ : φ (N x) = Classical.choose hex := dif_pos hex
    obtain ⟨hwK, hNw⟩ := Classical.choose_spec hex
    rw [hφ]
    obtain ⟨z, hzK, hz⟩ := hadd x hxK (-Classical.choose hex) (hsym _ hwK)
    have hCK0 : (CK : ℝ) ≠ 0 := by
      have h2 : (2:ℝ) ≤ CK := by exact_mod_cast hCK
      linarith
    have hNz : N z = 0 := by
      have h0 : N ((CK:ℝ) • z) = 0 := by rw [← hz]; simp [hNw]
      rw [map_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left hCK0
    have hqz : (q z : ℝ≥0∞) ≤ sectionRadius K N q := by
      unfold sectionRadius
      exact le_iSup₂ (f := fun (x : V m) (_ : x ∈ K ∩ (N.ker : Set (V m))) => (q x : ℝ≥0∞)) z
        ⟨hzK, LinearMap.mem_ker.mpr hNz⟩
    have hq : q (x - Classical.choose hex) = CK * q z := by
      rw [sub_eq_add_neg, hz, hhom, NNReal.nnnorm_eq]
    rw [hq, ENNReal.coe_mul]
    gcongr
