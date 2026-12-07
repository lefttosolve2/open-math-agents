import OMAStatements.S_mo_291806

open OMA.S_mo_291806

theorem OMA.solution : type_of% @OMA.S_mo_291806.main := by
  intro F E _ _ _ f hf hd A B hA hB p hp
  have hpA : ‖(p:F)‖ ≤ 1 := (hA _).1 p.2
  have hpos : 0 < ‖(p:F)‖ := norm_pos_iff.2 hp
  have hfp : f (p:F) ≠ 0 := by rwa [← norm_ne_zero_iff, hf, norm_ne_zero_iff]
  let g : A →+* B := (f.comp A.subtype).codRestrict B (fun a => (hB _).2 (by
    show ‖f a‖ ≤ 1
    rw [hf]; exact (hA _).1 a.2))
  have hg : ∀ a : A, (g a : E) = f a := fun a => rfl
  let φ : A →+* B ⧸ Ideal.span {g p} := (Ideal.Quotient.mk _).comp g
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨x, hx⟩ := (Metric.denseRange_iff.1 hd) (b : E) ‖(p:F)‖ hpos
    rw [dist_eq_norm] at hx
    have hb : ‖(b:E)‖ ≤ 1 := (hB _).1 b.2
    have hxA : ‖x‖ ≤ 1 := by
      rw [← hf]
      have : f x = (b:E) + (f x - (b:E)) := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb ?_)
      rw [norm_sub_rev]; exact hx.le.trans hpA
    refine ⟨⟨x, (hA _).2 hxA⟩, ?_⟩
    show Ideal.Quotient.mk _ (g _) = _
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨⟨(f x - b) / f p, (hB _).2 ?_⟩, ?_⟩
    · rw [norm_div, hf, norm_sub_rev]; exact (div_le_one hpos).2 hx.le
    · apply Subtype.ext
      show f x - (b:E) = f (p:F) * ((f x - b) / f p)
      field_simp
  have hker : RingHom.ker φ = Ideal.span {p} := by
    ext a
    simp only [RingHom.mem_ker, φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      have hc' : f a = f p * c := congrArg Subtype.val hc
      refine ⟨⟨(a:F) / p, (hA _).2 ?_⟩, ?_⟩
      · rw [norm_div, div_le_one hpos, ← hf (a:F), ← hf (p:F), hc', norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) ((hB _).1 c.2)
      · apply Subtype.ext
        simp only [Subring.coe_mul]
        field_simp
    · rintro ⟨c, rfl⟩
      exact ⟨g c, map_mul g p c⟩
  refine ⟨g, (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj),
    hg, fun a => ?_⟩
  first
  | rfl
  | simp [φ, Ideal.quotEquivOfEq_mk]
