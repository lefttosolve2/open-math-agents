import OMAStatements.S_mo_236941

namespace OMA.X_mo_236941

open OMA.S_mo_236941

private theorem projection_smul {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K)
    (g : G) (a : G ⧸ H) :
    Subgroup.quotientMapOfLE h (g • a) = g • Subgroup.quotientMapOfLE h a := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective a
  rfl

theorem result : type_of% @OMA.S_mo_236941.main := by
  intro G _ S H K h _ _
  let p := Subgroup.quotientMapOfLE h
  change Function.Surjective p ∧
    (∀ r a b, Reach S H r a b → Reach S K r (p a) (p b)) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro b
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨QuotientGroup.mk x,rfl⟩
  · rintro r a b ⟨w,hw,hm,he⟩
    exact ⟨w,hw,hm,(projection_smul h w.prod a).symm.trans (congrArg p he)⟩
  constructor
  · rintro ⟨A,B,_,hAB⟩
    refine ⟨B,?_⟩
    intro a b hpb
    have hz : Reach S K 0 (p a) (p b) := by
      exact ⟨[], by simp, by simp, by simpa using hpb⟩
    simpa using hAB 0 a b hz
  · rintro ⟨D,hD⟩
    refine ⟨1,D,le_rfl,?_⟩
    rintro r a b ⟨w,hw,hm,he⟩
    let c := w.prod • a
    have hc : p c = p b := (projection_smul h w.prod a).trans he
    obtain ⟨v,hv,hn,hbc⟩ := hD c b hc
    refine ⟨v++w, by simp only [List.length_append, one_mul]; omega, ?_, ?_⟩
    · intro s hs
      exact (List.mem_append.mp hs).elim (hn s) (hm s)
    · simpa [c, List.prod_append, mul_smul] using hbc

end OMA.X_mo_236941

theorem OMA.solution : type_of% @OMA.S_mo_236941.main := OMA.X_mo_236941.result
