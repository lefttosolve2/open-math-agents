import OMAStatements.S_mo_243233
import Mathlib

open Filter Set OMA.S_mo_243233
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  have hF (r p : ℝ) : F r p = |p| + r - 1 := by
    unfold F
    by_cases hp : 0 ≤ p
    · have hm : IsLeast ((fun b : ℝ => b*p) '' Icc (-1) 1) (-p) := by
        refine ⟨⟨-1, ⟨le_rfl, by norm_num⟩, by ring⟩, ?_⟩
        rintro _ ⟨b,hb,rfl⟩
        simpa using mul_le_mul_of_nonneg_right hb.1 hp
      rw [hm.csInf_eq, abs_of_nonneg hp, neg_neg]
    · have hm : IsLeast ((fun b : ℝ => b*p) '' Icc (-1) 1) p := by
        refine ⟨⟨1, ⟨by norm_num, le_rfl⟩, one_mul p⟩, ?_⟩
        rintro _ ⟨b,hb,rfl⟩
        simpa using mul_le_mul_of_nonpos_right hb.2 (le_of_not_ge hp)
      rw [hm.csInf_eq, abs_of_nonpos (le_of_not_ge hp)]
  let uR (x : ℝ) := 1 - Real.exp (-1+x)
  let uL (x : ℝ) := 1 - Real.exp (-1-x)
  have hR (x : ℝ) : HasDerivAt uR (-Real.exp (-1+x)) x := by
    simpa [uR] using (((hasDerivAt_id x).const_add (-1 : ℝ)).exp.const_sub (1 : ℝ))
  have hL (x : ℝ) : HasDerivAt uL (Real.exp (-1-x)) x := by
    simpa [uL] using (((hasDerivAt_id x).const_sub (-1 : ℝ)).exp.const_sub (1 : ℝ))
  have hreg (x : ℝ) (hx : x ≠ 0) (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ x)
      (he : IsLocalExtr (fun y => u y - φ y) x) : F (u x) (deriv φ x) = 0 := by
    have hu : ∃ t, HasDerivAt u t x ∧ |t| = Real.exp (-1 + |x|) := by
      rcases lt_or_gt_of_ne hx with hx | hx
      · refine ⟨_, (hL x).congr_of_eventuallyEq ?_, ?_⟩
        · filter_upwards [gt_mem_nhds hx] with y hy
          simp [u, uL, abs_of_neg hy, sub_eq_add_neg]
        · simp [abs_of_pos (Real.exp_pos _), abs_of_neg hx, sub_eq_add_neg]
      · refine ⟨_, (hR x).congr_of_eventuallyEq ?_, ?_⟩
        · filter_upwards [lt_mem_nhds hx] with y hy
          simp [u, uR, abs_of_pos hy]
        · simp [abs_of_pos (Real.exp_pos _), abs_of_pos hx]
    obtain ⟨t,hd,ht⟩ := hu
    have heq : t - deriv φ x = 0 := he.hasDerivAt_eq_zero (hd.sub hφ.hasDerivAt)
    rw [hF, ← sub_eq_zero.mp heq, ht, u]
    ring
  have hRight (φ : ℝ → ℝ) :
      (fun y => u y - φ y) =ᶠ[𝓝[≥] 0] (fun y => uR y - φ y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [u, uR, abs_of_nonneg (show (0 : ℝ) ≤ y from hy)]
  have hLeft (φ : ℝ → ℝ) :
      (fun y => u y - φ y) =ᶠ[𝓝[≤] 0] (fun y => uL y - φ y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [u, uL, abs_of_nonpos (show y ≤ (0 : ℝ) from hy), sub_eq_add_neg]
  have hconeR : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (le_of_lt (show (0 : ℝ) < x from hx))
  have hconeL : (-1 : ℝ) ∈ posTangentConeAt (Iic (0 : ℝ)) 0 := by
    apply mem_posTangentConeAt_of_frequently_mem
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (le_of_lt (show (0 : ℝ) < x from hx))
  have hcont : Continuous u := by unfold u; fun_prop
  refine ⟨hcont.continuousOn, by norm_num [u], by norm_num [u], ?_, ?_⟩
  · intro x _ φ hφ he
    by_cases hx : x = 0
    · subst x
      have heR := (he.on (Ici (0 : ℝ))).congr (hRight φ) (by simp)
      have heL := (he.on (Iic (0 : ℝ))).congr (hLeft φ) (by simp)
      have hr := heR.hasFDerivWithinAt_nonpos
        (((hR 0).sub hφ.hasDerivAt).hasFDerivAt.hasFDerivWithinAt) hconeR
      have hl := heL.hasFDerivWithinAt_nonpos
        (((hL 0).sub hφ.hasDerivAt).hasFDerivAt.hasFDerivWithinAt) hconeL
      have hr' : -Real.exp (-1) ≤ deriv φ 0 := by simpa [sub_nonpos] using hr
      have hl' : deriv φ 0 ≤ Real.exp (-1) := by simpa [sub_nonneg] using hl
      have h := abs_le.mpr ⟨hr',hl'⟩
      rw [hF]
      simp only [u, abs_zero, add_zero]
      linarith
    · exact (hreg x hx φ hφ (Or.inr he)).le
  · intro x _ φ hφ he
    by_cases hx : x = 0
    · subst x
      have heR := (he.on (Ici (0 : ℝ))).congr (hRight φ) (by simp)
      have heL := (he.on (Iic (0 : ℝ))).congr (hLeft φ) (by simp)
      have hr := heR.hasFDerivWithinAt_nonneg
        (((hR 0).sub hφ.hasDerivAt).hasFDerivAt.hasFDerivWithinAt) hconeR
      have hl := heL.hasFDerivWithinAt_nonneg
        (((hL 0).sub hφ.hasDerivAt).hasFDerivAt.hasFDerivWithinAt) hconeL
      have hr' : deriv φ 0 ≤ -Real.exp (-1) := by simpa [sub_nonneg] using hr
      have hl' : Real.exp (-1) ≤ deriv φ 0 := by simpa [sub_nonpos] using hl
      linarith [Real.exp_pos (-1 : ℝ)]
    · exact (hreg x hx φ hφ (Or.inl he)).ge
