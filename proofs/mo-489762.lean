import OMAStatements.S_mo_489762

open Set
open scoped unitInterval
open OMA.S_mo_489762

theorem OMA.solution : type_of% @OMA.S_mo_489762.main := by
  classical
  intro M P G _ _ _ _ _ _ _ _ π bundle U W hU hW hVW g hg hExt
  obtain ⟨a₀, ha₀, h₀⟩ := hExt 0
  obtain ⟨cut, hcut_one, _, hcut_support, hcut_range⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isClosed_closure.isCompact)
      hW hVW
  let timeAt (z : I × P) : I :=
    ⟨cut (π z.2) * z.1.val, unitInterval.mul_mem (hcut_range (π z.2)) z.1.property⟩
  have htime : Continuous timeAt :=
    ((cut.continuous.comp (bundle.continuous_proj.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  let within := {z : I × P | π z.2 ∈ W}
  let outside := {z : I × P | π z.2 ∉ tsupport cut}
  let a (z : I × P) : G :=
    if hz : π z.2 ∈ W then
      (a₀ z.2 * (g (0, ⟨z.2, hz⟩))⁻¹) * g (timeAt z, ⟨z.2, hz⟩)
    else a₀ z.2
  have hwithin : IsOpen within :=
    hW.preimage (bundle.continuous_proj.comp continuous_snd)
  have houtside : IsOpen outside :=
    isClosed_closure.isOpen_compl.preimage (bundle.continuous_proj.comp continuous_snd)
  have hform_within : ContinuousOn a within := by
    rw [continuousOn_iff_continuous_restrict]
    let point (z : within) : (π ⁻¹' W : Set P) := ⟨z.val.2, z.property⟩
    have hpoint : Continuous point :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hstart : Continuous (fun z : within => g (0, point z)) :=
      g.continuous.comp (continuous_const.prodMk hpoint)
    have hvalue : Continuous (fun z : within => g (timeAt z.val, point z)) :=
      g.continuous.comp ((htime.comp continuous_subtype_val).prodMk hpoint)
    have hc := ((a₀.continuous.comp (continuous_snd.comp continuous_subtype_val)).mul
      hstart.inv).mul hvalue
    convert hc using 1
    funext z
    exact dif_pos z.property
  have hagree_outside : EqOn a (fun z : I × P => a₀ z.2) outside := by
    intro z hz
    have hzero : cut (π z.2) = 0 := by
      by_contra hne
      exact hz (subset_closure (show π z.2 ∈ Function.support cut from hne))
    have ht0 : timeAt z = 0 := by
      apply Subtype.ext
      change cut (π z.2) * z.1.val = 0
      rw [hzero, zero_mul]
    by_cases hw : π z.2 ∈ W
    · simp [a, hw, ht0, mul_assoc]
    · simp [a, hw]
  have hform_outside : ContinuousOn a outside :=
    (a₀.continuous.comp continuous_snd).continuousOn.congr hagree_outside
  have hform : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ within
    · exact hform_within.continuousAt (hwithin.mem_nhds h)
    · have hz : z ∈ outside := fun hs => h (hcut_support hs)
      exact hform_outside.continuousAt (houtside.mem_nhds hz)
  refine ⟨⟨a, hform⟩, ?_, ?_⟩
  · intro t p k
    change a (t, MulOpposite.op k • p) = k⁻¹ * a (t, p) * k
    have hπ := bundle.proj_action p k
    have ht : timeAt (t, MulOpposite.op k • p) = timeAt (t, p) := by
      apply Subtype.ext
      change cut (π (MulOpposite.op k • p)) * t.val = cut (π p) * t.val
      rw [hπ]
    by_cases hp : π p ∈ W
    · have hp' : π (MulOpposite.op k • p) ∈ W := by rwa [hπ]
      simp only [a, dif_pos hp, dif_pos hp', ht]
      rw [ha₀ p k, hg 0 ⟨p, hp⟩ k, hg (timeAt (t, p)) ⟨p, hp⟩ k]
      group
    · have hp' : π (MulOpposite.op k • p) ∉ W := by rwa [hπ]
      simpa only [a, dif_neg hp, dif_neg hp'] using ha₀ p k
  · intro t p hp
    change a (t, p) = g (t, ⟨p, hVW hp⟩)
    have ht : timeAt (t, p) = t := by
      apply Subtype.ext
      change cut (π p) * t.val = t.val
      rw [show cut (π p) = 1 from hcut_one hp, one_mul]
    simp [a, hVW hp, ht, h₀ p hp]
