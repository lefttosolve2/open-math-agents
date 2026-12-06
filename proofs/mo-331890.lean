import OMAStatements.S_mo_331890

open Set OMA.S_mo_331890
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_331890.main := by
  intro ι E Q _ _ _ _ A p K hK q hq horbit hlevel
  classical
  have hr : Continuous (radii : (ι → ℂ) → ι → ℝ) := by
    exact continuous_pi fun i => (continuous_apply i).norm.pow 2
  let S : Set (ι → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ A u = p}
  have hSclosed : IsClosed S := by
    change IsClosed ({u : ι → ℝ | ∀ i, 0 ≤ u i} ∩ {u : ι → ℝ | A u = p})
    apply IsClosed.inter
    · rw [show {u : ι → ℝ | ∀ i, 0 ≤ u i} =
          ⋂ i, {u : ι → ℝ | 0 ≤ u i} by ext u; simp]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq A.continuous continuous_const
  have hSimage : range (fun z : Level A p => radii z.val) = S := by
    ext u
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨fun i => sq_nonneg _, z.property⟩
    · intro hu
      let z : ι → ℂ := fun i => (Real.sqrt (u i) : ℂ)
      have hz : radii z = u := by
        funext i
        simp [radii, z, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hu.1 i)]
      exact ⟨⟨z, hz ▸ hu.2⟩, hz⟩
  constructor
  · intro hcompact u hu hAu
    let _ : CompactSpace Q := hcompact
    have hsame : ∀ x y : Level A p, q x = q y → radii x.val = radii y.val := by
      intro x y he
      obtain ⟨k, hk⟩ := (horbit x y).mp he
      funext i
      simp [radii, hk i, hK k i]
    let qc : C(Level A p, Q) := ⟨q, hq.continuous⟩
    have hqc : Topology.IsQuotientMap qc := hq
    let rc : C(Level A p, ι → ℝ) := ⟨fun z => radii z.val, hr.comp continuous_subtype_val⟩
    have hf : Function.FactorsThrough rc qc := fun _ _ h => hsame _ _ h
    let r : C(Q, ι → ℝ) := hqc.lift rc hf
    have hrr (x : Level A p) : r (q x) = radii x.val :=
      DFunLike.congr_fun (hqc.lift_comp rc hf) x
    have hcompactS : IsCompact S := by
      rw [← hSimage, ← show range r = range (fun z : Level A p => radii z.val) by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          obtain ⟨z, rfl⟩ := hq.surjective x
          exact ⟨z, (hrr z).symm⟩
        · rintro ⟨z, rfl⟩
          exact ⟨q z, hrr z⟩]
      exact isCompact_range r.continuous
    by_contra hn
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra! hall
      exact hn (funext hall)
    have hpos : 0 < u i := lt_of_le_of_ne (hu i) (Ne.symm hi)
    let z := Classical.choice hlevel
    let v := radii z.val
    obtain ⟨m, hm, hmax⟩ :=
      hcompactS.exists_isMaxOn ⟨v, fun i => sq_nonneg _, z.property⟩ (continuous_apply i).continuousOn
    have hm' : m + u ∈ S := ⟨fun j => add_nonneg (hm.1 j) (hu j), by
      rw [map_add, hm.2, hAu, add_zero]⟩
    have h := hmax hm'
    change m i + u i ≤ m i at h
    linarith
  · intro hker
    have hb : Bornology.IsBounded S := by
      let T : Set (ι → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ‖v‖ = 1}
      have hTc : IsCompact T := by
        change IsCompact ({v : ι → ℝ | ∀ i, 0 ≤ v i} ∩ {v : ι → ℝ | ‖v‖ = 1})
        apply IsCompact.inter_left
        · simpa [Metric.sphere, dist_zero_right] using
            (isCompact_sphere (0 : ι → ℝ) 1)
        · rw [show {v : ι → ℝ | ∀ i, 0 ≤ v i} =
              ⋂ i, {v : ι → ℝ | 0 ≤ v i} by ext v; simp]
          exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      by_cases hT : T.Nonempty
      · obtain ⟨w, hw, hmin⟩ := hTc.exists_isMinOn hT A.continuous.norm.continuousOn
        have hw0 : 0 < ‖A w‖ := by
          by_contra! hn
          have hzero : A w = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
          have hz := hker w hw.1 hzero
          have hw1 := hw.2
          simp [hz] at hw1
        apply (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := ‖p‖ / ‖A w‖)).subset
        intro v hv
        rw [Metric.mem_closedBall, dist_zero_right]
        by_cases hz : v = 0
        · simp [hz, div_nonneg (norm_nonneg _) (norm_nonneg _)]
        · have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hz
          have hnmem : ‖v‖⁻¹ • v ∈ T := by
            exact ⟨fun i => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hv.1 i), by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                inv_mul_cancel₀ hv0.ne']⟩
          have hh := hmin hnmem
          change ‖A w‖ ≤ ‖A (‖v‖⁻¹ • v)‖ at hh
          rw [map_smul, hv.2, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            ← div_eq_inv_mul, le_div_iff₀ hv0] at hh
          exact (le_div_iff₀ hw0).2 (by simpa [mul_comm] using hh)
      · apply Bornology.isBounded_singleton.subset
        intro v hv
        have hz : v = 0 := by
          by_contra hn
          have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hn
          exact hT ⟨‖v‖⁻¹ • v, fun i => mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hv.1 i), by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ hv0.ne']⟩
        simpa using hz
    have hzClosed : IsClosed {z : ι → ℂ | A (radii z) = p} :=
      isClosed_eq (A.continuous.comp hr) continuous_const
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mp hb
    have hzBound : Bornology.IsBounded {z : ι → ℂ | A (radii z) = p} := by
      apply (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := max R 0 + 1)).subset
      intro z hz
      have hv : radii z ∈ S := ⟨fun i => sq_nonneg _, hz⟩
      have hh := hR hv
      rw [Metric.mem_closedBall, dist_zero_right] at hh ⊢
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      have hcoord : ‖radii z i‖ ≤ ‖radii z‖ := norm_le_pi_norm (radii z) i
      rw [Real.norm_of_nonneg (show 0 ≤ radii z i from sq_nonneg _)] at hcoord
      change ‖z i‖ ^ 2 ≤ ‖radii z‖ at hcoord
      nlinarith [le_max_left R (0 : ℝ), le_max_right R (0 : ℝ), sq_nonneg (‖z i‖ - 1)]
    let _ : CompactSpace (Level A p) :=
      isCompact_iff_compactSpace.mp (Metric.isCompact_iff_isClosed_bounded.2 ⟨hzClosed, hzBound⟩)
    exact ⟨by simpa [hq.surjective.range_eq] using isCompact_univ.image hq.continuous⟩
