import OMAStatements.S_mo_294682
import Mathlib

open Bundle Set Filter
open scoped Topology InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_294682.main := by
  classical
  intro B F _ _ _ _ _ _ E _ _ _ _ _ _ S hS
  let N (z : TotalSpace F E) : ℝ := ‖z.2‖ ^ 2
  have hN : Continuous N := by
    have he : Continuous (fun z : TotalSpace F E => ⟪z.2, z.2⟫_ℝ) := by
      exact Continuous.inner_bundle (F := F) (b := fun z : TotalSpace F E => z.1)
        (v := fun z => z.2) (w := fun z => z.2) continuous_id continuous_id
    simpa [N, real_inner_self_eq_norm_sq] using he
  have hproper : IsProperMap N := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hN, fun K hK => ?_⟩
    obtain ⟨M, hM⟩ := hK.bddAbove
    let R := max M 1
    have hR : 1 ≤ R := le_max_right M 1
    let t (x : B) := trivializationAt F E x
    have hlocal (x : B) : ∃ C > 0, ∃ U : Set B, IsCompact U ∧ x ∈ interior U ∧
        ∀ y ∈ U, y ∈ (t x).baseSet ∧ ‖(t x).continuousLinearMapAt ℝ y‖ < C := by
      obtain ⟨C, hC, hnear⟩ := eventually_norm_trivializationAt_lt F E x
      have hbase : (t x).baseSet ∈ 𝓝 x :=
        (t x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
      obtain ⟨W, hW, hWo, hx⟩ := mem_nhds_iff.mp (inter_mem hbase hnear)
      obtain ⟨U, hUc, hxU, hUW⟩ := exists_compact_subset hWo hx
      exact ⟨C, hC, U, hUc, hxU, fun y hy => hW (hUW hy)⟩
    choose C hC U hUc hUi hUt using hlocal
    obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
      (fun i : B => interior (U i)) (fun _ => isOpen_interior)
        (fun b _ => mem_iUnion.mpr ⟨b, hUi b⟩)
    let Q (x : B) := U x ×ˢ Metric.closedBall (0 : F) (C x * R)
    let D (x : B) := (t x).toOpenPartialHomeomorph.symm '' Q x
    have hD (x : B) : IsCompact (D x) :=
      ((hUc x).prod (isCompact_closedBall _ _)).image_of_continuousOn
        ((t x).toOpenPartialHomeomorph.continuousOn_symm.mono (fun p hp =>
          (t x).mem_target.mpr (hUt x p.1 hp.1).1))
    refine (I.isCompact_biUnion (fun x _ => hD x)).of_isClosed_subset
      (hK.isClosed.preimage hN) ?_
    intro z hz
    obtain ⟨x, hxI, hzx⟩ := mem_iUnion₂.mp (hI (mem_univ z.1))
    have hzU := interior_subset hzx
    have hzbase := (hUt x z.1 hzU).1
    have hzR : ‖z.2‖ ≤ R := by
      have hzM := hM hz
      change ‖z.2‖ ^ 2 ≤ M at hzM
      have hzR' := hzM.trans (le_max_left M 1)
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < ‖z.2‖ + R by positivity)]
    have hchart : ‖(t x z).2‖ ≤ C x * R := by
      rw [← (t x).continuousLinearMapAt_apply_of_mem (R := ℝ) hzbase]
      calc
        _ ≤ ‖(t x).continuousLinearMapAt ℝ z.1‖ * ‖z.2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C x * R := mul_le_mul (hUt x z.1 hzU).2.le hzR (norm_nonneg _) (hC x).le
    apply mem_iUnion₂.mpr
    refine ⟨x, hxI, t x z, ?_, (t x).left_inv ((t x).mem_source.mpr hzbase)⟩
    exact ⟨(t x).coe_fst' hzbase ▸ hzU, by simpa [Metric.mem_closedBall, dist_zero_right] using hchart⟩
  exact hproper.comp hS.isClosedEmbedding_subtypeVal.isProperMap
