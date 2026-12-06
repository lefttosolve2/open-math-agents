import OMAStatements.S_mo_291886
import Mathlib

open OMA.S_mo_291886 in
theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have part1 : ∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨⟨a0, b0, hab0, heq0⟩, hne, hcov⟩ := hf
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => quotientAdj G f x.val y.val
        symm := ⟨by
          rintro x y ⟨a, b, h, ha, hb⟩
          exact ⟨b, a, h.symm, hb, ha⟩⟩
        loopless := ⟨by
          rintro x ⟨a, b, h, ha, hb⟩
          exact hne a b h (ha.trans hb.symm)⟩ }
    refine ⟨C, fun x y => Iff.rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨y, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b h
      exact ⟨a, b, h, rfl, rfl⟩
    · intro a y hy
      obtain ⟨w, hw, hfw, huniq⟩ := hcov a y.val hy
      refine ⟨w, hw, Subtype.ext hfw, fun t ht hft => huniq t ht ?_⟩
      exact congrArg Subtype.val hft
    · intro hinj
      exact hab0 (hinj heq0)
  refine ⟨part1, ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨C, _, hC, hni⟩ := part1 f hf
    exact ⟨_, C, _, hC, fun h => hni (fun a b hab => h (Subtype.ext hab))⟩
  · rintro ⟨V, C, f, ⟨hsurj, hadj, hcov⟩, hni⟩
    classical
    have hni' := hni
    simp only [Function.Injective, not_forall] at hni'
    obtain ⟨a0, b0, heq0, hab0⟩ := hni'
    haveI : Nonempty (Fin n) := ⟨a0⟩
    let g : Fin n → Fin n := fun a => Function.invFun f (f a)
    have hfg : ∀ a, f (g a) = f a := fun a => Function.invFun_eq ⟨a, rfl⟩
    have hgeq : ∀ a b, g a = g b ↔ f a = f b := by
      intro a b
      constructor
      · intro h
        rw [← hfg a, ← hfg b, h]
      · intro h
        show Function.invFun f (f a) = Function.invFun f (f b)
        rw [h]
    refine ⟨g, ?_⟩
    simp only [coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨a0, b0, hab0, (hgeq _ _).mpr heq0⟩, ?_, ?_⟩
    · intro a b h hg
      exact (hadj a b h).ne ((hgeq a b).mp hg)
    · rintro a y ⟨a', b', h, ha', hb'⟩
      have hfa : f a' = f a := (hgeq _ _).mp ha'
      have hC : C.Adj (f a) (f b') := hfa ▸ hadj a' b' h
      obtain ⟨w, hw, hfw, huniq⟩ := hcov a (f b') hC
      refine ⟨w, hw, ?_, ?_⟩
      · rw [← hb']
        exact (hgeq _ _).mpr hfw
      · intro t ht hgt
        apply huniq t ht
        rw [← hb'] at hgt
        exact (hgeq _ _).mp hgt
