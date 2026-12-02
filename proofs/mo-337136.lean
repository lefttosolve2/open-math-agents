import OMAStatements.S_mo_337136
import Mathlib

namespace D8Ann
open OMA.S_mo_337136
variable {R : Type*} [CommRing R]
lemma torsion_span {a x : R} (hx : x ∈ Ideal.span {a}) (ht : x ∈ torsionIdeal a) : x=0 := by
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨s,hs,hx⟩ := ht
  calc
    r*a=r*(s*a) := by rw [hs]
    _=s*(r*a) := by ring
    _=0 := hx
lemma ann_sup (a b : R) : ann a ⊔ ann b=⊤ ↔ b ∈ torsionIdeal a := by
  rw [Ideal.eq_top_iff_one,Submodule.mem_sup]
  constructor
  · rintro ⟨u,hu,s,hs,hus⟩
    change u*a=0 at hu
    change s*b=0 at hs
    refine ⟨s,?_,hs⟩
    have h := congrArg (fun r : R => r*a) hus
    simp only [add_mul,one_mul,hu,zero_add] at h
    exact h
  · rintro ⟨s,hs,hb⟩
    refine ⟨1-s,?_,s,hb,by ring⟩
    change (1-s)*a=0
    rw [sub_mul,one_mul,hs,sub_self]
lemma quotient_disjoint (a b : R) :
    Disjoint (Ideal.span {Ideal.Quotient.mk (torsionIdeal a) a})
      (Ideal.span {Ideal.Quotient.mk (torsionIdeal a) b}) ↔
    Disjoint (Ideal.span {a}) (Ideal.span {b}) := by
  let q := Ideal.Quotient.mk (torsionIdeal a)
  constructor
  · intro h
    apply Submodule.disjoint_def.mpr
    intro x hxa hxb
    have hm (c : R) (hc : x ∈ Ideal.span {c}) : q x ∈ Ideal.span {q c} := by
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hc
      exact Ideal.mem_span_singleton'.mpr ⟨q r,by rw [← map_mul,hr]⟩
    have hx : q x=0 := Submodule.disjoint_def.mp h _ (hm a hxa) (hm b hxb)
    exact torsion_span hxa (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  · intro h
    apply Submodule.disjoint_def.mpr
    intro v hva hvb
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hva
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton'.mp hvb
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
    have he : q (r*a-t*b)=0 := by rw [map_sub,map_mul,map_mul,hr,ht,sub_self]
    obtain ⟨s,hsa,hst⟩ := Ideal.Quotient.eq_zero_iff_mem.mp he
    have hst' : r*a=(s*t)*b := by
      have hh : s*(r*a)=r*a := by rw [mul_left_comm,hsa]
      calc
        r*a=s*(r*a) := hh.symm
        _=s*(t*b) := sub_eq_zero.mp (by simpa only [mul_sub] using hst)
        _=(s*t)*b := (mul_assoc s t b).symm
    have hz : r*a=0 := Submodule.disjoint_def.mp h _
      (Ideal.mem_span_singleton'.mpr ⟨r,rfl⟩)
      (Ideal.mem_span_singleton'.mpr ⟨s*t,hst'.symm⟩)
    rw [← hr,← map_mul,hz,map_zero]
lemma essential_principal {S : Type*} [CommRing S] (a : S) :
    (∀ J : Ideal S, J ≠ ⊥ → ¬ Disjoint J (Ideal.span {a})) ↔
    (∀ b : S, Disjoint (Ideal.span {a}) (Ideal.span {b}) → b=0) := by
  constructor
  · intro h b hb
    by_contra hb0
    exact h (Ideal.span {b}) (by simpa using hb0) hb.symm
  · intro h J hJ hd
    apply hJ
    apply le_antisymm
    · intro b hb
      have hle : Ideal.span {b} ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)
      have hz := h b (hd.symm.mono_right hle)
      simpa [hz]
    · exact bot_le
lemma full : type_of% @OMA.S_mo_337136.main := by
  intro R _ a
  rw [essential_principal]
  constructor
  · intro h v hv
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (ann_sup a b).mp
    exact h b ((quotient_disjoint a b).mp hv)
  · intro h b hb
    apply (ann_sup a b).mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact h (Ideal.Quotient.mk (torsionIdeal a) b) ((quotient_disjoint a b).mpr hb)
end D8Ann


theorem OMA.solution : type_of% @OMA.S_mo_337136.main := D8Ann.full
