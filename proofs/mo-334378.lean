import OMAStatements.S_mo_334378

open OMA.S_mo_334378 Set Topology
open scoped InnerProductSpace

namespace OMA.X_mo_334378

lemma radial_scale {n} (r : ℝ) (x : Cols n) : radius (r • x) = |r| * radius x := by
  simp [radius, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Finset.mul_sum]

lemma orth_scale {n} {x : Cols n} (hx : orth x) (r : ℝ) : orth (r • x) := by
  intro i j h
  simp [Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, hx h]

lemma pos_radius {n} (x : X n) : 0 < radius x.val := by
  have hn : 0 ≤ radius x.val := Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply lt_of_le_of_ne hn
  intro he
  apply x.property.2
  funext i
  apply norm_eq_zero.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp he.symm i (Finset.mem_univ i)

lemma radius_cont {n} : Continuous (radius (n := n)) := by
  unfold radius
  fun_prop

noncomputable def polar {n} : X n ≃ₜ (Link n × Ioi (0:ℝ)) where
  toFun x := (⟨(radius x.val)⁻¹ • x.val, orth_scale x.property.1 _, by
    rw [radial_scale, abs_of_pos (inv_pos.mpr (pos_radius x)), inv_mul_cancel₀ (pos_radius x).ne']⟩,
    ⟨radius x.val, pos_radius x⟩)
  invFun p := ⟨p.2.val • p.1.val, orth_scale p.1.property.1 _, by
    intro h
    have eq := congrArg radius h
    rw [radial_scale, p.1.property.2, mul_one, abs_of_pos p.2.property] at eq
    have := p.2.property
    simpa [radius] using (eq ▸ this : 0 < radius (0 : Cols n))⟩
  left_inv x := Subtype.ext (smul_inv_smul₀ (pos_radius x).ne' _)
  right_inv p := by
    have h : radius (p.2.val • p.1.val) = p.2.val := by
      rw [radial_scale,p.1.property.2, mul_one, abs_of_pos p.2.property]
    exact Prod.ext (Subtype.ext (by change (radius (p.2.val • p.1.val))⁻¹ • (p.2.val • p.1.val) = _
                                    rw [h, inv_smul_smul₀ p.2.property.ne'])) (Subtype.ext h)
  continuous_toFun := by
    have hc : Continuous (fun x : X n => radius x.val) := radius_cont.comp continuous_subtype_val
    exact (((hc.inv₀ (fun x => (pos_radius x).ne')).smul continuous_subtype_val).subtype_mk _).prodMk
      (hc.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)

lemma weighted_norm {n} (p : Frame n × Delta n) (i : Fin n) :
    ‖weighted p i‖ = p.2.val i := by
  simp [weighted, norm_smul, Real.norm_eq_abs, abs_of_nonneg (p.2.property.1 i),
    norm_eq_of_mem_sphere (p.1.val i)]

noncomputable def assemble {n} (p : Frame n × Delta n) : Link n :=
  ⟨weighted p, fun i j h => by
     simp [weighted, real_inner_smul_left, real_inner_smul_right, p.1.property h],
   by simpa only [radius, weighted_norm] using p.2.property.2⟩

lemma onto {n} : Function.Surjective (assemble (n := n)) := by
  intro x
  let s : Set (Fin n) := {i | x.val i ≠ 0}
  let v (i : Fin n) := ‖x.val i‖⁻¹ • x.val i
  have ortho : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have nz : ‖x.val i.val‖ ≠ 0 := norm_ne_zero_iff.mpr i.property
      simp [Set.domRestrict, v, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), nz]
    · have h : i.val ≠ j.val := fun e => hij (Subtype.ext e)
      simp [Set.domRestrict, v, real_inner_smul_left, real_inner_smul_right, x.property.1 h]
  obtain ⟨b,hb⟩ := ortho.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  let frame : Frame n := ⟨fun i => ⟨b i, mem_sphere_zero_iff_norm.mpr (b.orthonormal.norm_eq_one i)⟩,
    b.orthonormal.2⟩
  let weights : Delta n := ⟨fun i => ‖x.val i‖, fun _ => norm_nonneg _, x.property.2⟩
  refine ⟨(frame,weights), Subtype.ext (funext (fun i => ?_))⟩
  change ‖x.val i‖ • b i = x.val i
  by_cases h : x.val i = 0
  · simp [h]
  · rw [hb i h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

lemma frame_closed {n} : IsClosed {u : Fin n → Metric.sphere (0 : E n) 1 |
    orth (fun i => (u i : E n))} := by
  have eq : {u : Fin n → Metric.sphere (0 : E n) 1 | orth (fun i => (u i : E n))} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {u | inner ℝ (u i : E n) (u j : E n) = 0} := by
    ext u; simp [orth, Pairwise]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

end OMA.X_mo_334378

open OMA.X_mo_334378 in
theorem OMA.solution : type_of% @OMA.S_mo_334378.main := by
  intro n
  refine ⟨⟨polar, fun x => rfl⟩, assemble, ?_, fun _ => rfl, ?_⟩
  · letI : CompactSpace (Frame n) := isCompact_iff_compactSpace.mp frame_closed.isCompact
    apply IsQuotientMap.of_surjective_continuous onto
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
  · intro a b
    constructor
    · intro he
      have eq (i : Fin n) : weighted a i = weighted b i := congrArg (fun x : Link n => x.val i) he
      have ht (i) : a.2.val i = b.2.val i := by simpa only [weighted_norm] using congrArg norm (eq i)
      refine ⟨Subtype.ext (funext ht), fun i hi => ?_⟩
      apply Subtype.ext
      exact smul_right_injective (M := E n) hi (by simpa only [weighted, ← ht] using eq i)
    · rintro ⟨h,k⟩
      apply Subtype.ext
      funext i
      by_cases hi : a.2.val i = 0
      · change a.2.val i • _ = b.2.val i • _
        rw [← h, hi, zero_smul, zero_smul]
      · change a.2.val i • _ = b.2.val i • _
        rw [← h,k i hi]
