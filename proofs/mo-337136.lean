import OMAStatements.S_mo_337136

open OMA.S_mo_337136

namespace OMA.X_mo_337136

private lemma disjoint_principal {R : Type*} [CommRing R] {a b : R} :
    Disjoint (Ideal.span ({a} : Set R)) (Ideal.span {b}) ↔
      ∀ r t : R, r*a = t*b → r*a = 0 := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h r t hrt
    apply Ideal.mem_bot.mp
    apply h
    exact ⟨Ideal.mem_span_singleton'.mpr ⟨r,rfl⟩,
      Ideal.mem_span_singleton'.mpr ⟨t,hrt.symm⟩⟩
  · intro h x hx
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hx.1
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hx.2
    exact Ideal.mem_bot.mpr (hr ▸ h r t (hr.trans ht.symm))

private lemma torsion_iff_top {R : Type*} [CommRing R] (a b : R) :
    b ∈ torsionIdeal a ↔ ann a ⊔ ann b = ⊤ := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  constructor
  · rintro ⟨s, hs, hb⟩
    exact ⟨1-s, by change (1-s)*a = 0; rw [sub_mul, one_mul, hs, sub_self],
      s, hb, sub_add_cancel _ _⟩
  · rintro ⟨t, ht, s, hs, hts⟩
    change t*a = 0 at ht
    refine ⟨s, ?_, hs⟩
    linear_combination congrArg (fun x : R => x*a) hts - ht

private lemma disjoint_quotient {R : Type*} [CommRing R] (a b : R) :
    let f := Ideal.Quotient.mk (torsionIdeal a)
    Disjoint (Ideal.span ({f a} : Set (R ⧸ torsionIdeal a))) (Ideal.span {f b}) ↔
      Disjoint (Ideal.span ({a} : Set R)) (Ideal.span {b}) := by
  dsimp
  let f := Ideal.Quotient.mk (torsionIdeal a)
  change Disjoint (Ideal.span {f a}) (Ideal.span {f b}) ↔ _
  simp only [disjoint_principal]
  constructor
  · intro h r t hrt
    have hq : f r * f a = f t * f b := by simpa only [map_mul] using congrArg f hrt
    have e := h (f r) (f t) hq
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at e
    obtain ⟨s, hs, hsa⟩ := e
    calc
      r*a = s*(r*a) := by rw [mul_left_comm s r, hs]
      _ = 0 := hsa
  · intro h r t hrt
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [← map_mul, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hrt
    obtain ⟨s, hs, hz⟩ := hrt
    have he : r*a = (s*t)*b := by
      rw [mul_sub, mul_left_comm s r, hs, ← mul_assoc, sub_eq_zero] at hz
      exact hz
    rw [← map_mul, h r (s*t) he, map_zero]

end OMA.X_mo_337136

open OMA.X_mo_337136

theorem OMA.solution : type_of% @OMA.S_mo_337136.main := by
  intro R _ a
  let f := Ideal.Quotient.mk (torsionIdeal a)
  constructor
  · intro h J hJ hd
    have hx : ∃ x ∈ J, x ≠ 0 := by
      by_contra! hc
      exact hJ (le_antisymm (fun x hx => Ideal.mem_bot.mpr (hc x hx)) bot_le)
    obtain ⟨x, hx, hx0⟩ := hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hbd : Disjoint (Ideal.span {f b}) (Ideal.span {f a}) :=
      hd.mono_left ((Ideal.span_singleton_le_iff_mem J).mpr hx)
    have hb := h b ((disjoint_quotient a b).mp hbd.symm)
    exact hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr ((torsion_iff_top a b).mpr hb))
  · intro h b hb
    apply (torsion_iff_top a b).mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    by_contra hn
    have he : Ideal.span {f b} ≠ ⊥ := by
      intro he
      exact hn (Ideal.mem_bot.mp (he ▸ Ideal.mem_span_singleton_self (f b)))
    exact h _ he ((disjoint_quotient a b).mpr hb).symm
