import OMAStatements.S_mo_291886
import Mathlib

open OMA.S_mo_291886

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have hpart1 : ∀ f ∈ coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ quotientAdj G f x.val y.val) ∧
        IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    rw [coveringLabelings, Finset.mem_filter] at hf
    rcases hf.2 with ⟨⟨a0, b0, hne0, heq0⟩, hproper, hlift⟩
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => quotientAdj G f x.val y.val
        symm := ⟨by
          intro x y hxy
          rcases hxy with ⟨a, b, hab, ha, hb⟩
          exact ⟨b, a, G.symm.symm a b hab, hb, ha⟩⟩
        loopless := ⟨by
          intro x hx
          rcases hx with ⟨a, b, hab, ha, hb⟩
          exact hproper a b hab (ha.trans hb.symm)⟩ }
    refine ⟨C, fun _ _ => Iff.rfl, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rintro ⟨y, a, rfl⟩
        exact ⟨a, rfl⟩
      · intro a b hab
        exact ⟨a, b, hab, rfl, rfl⟩
      · intro a y hy
        rcases hlift a y.val hy with ⟨w, haw, hfw, huniq⟩
        refine ⟨w, haw, Subtype.ext hfw, ?_⟩
        intro t hat ht
        exact huniq t hat (congrArg Subtype.val ht)
    · intro hinj
      exact hne0 (hinj heq0)
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨f, hf⟩
    rcases hpart1 f hf with ⟨C, _, hcov, hnoninj⟩
    refine ⟨Set.range f, C, fun a => ⟨f a, ⟨a, rfl⟩⟩, hcov, ?_⟩
    intro hinj
    apply hnoninj
    intro a b hab
    exact hinj (Subtype.ext hab)
  · rintro ⟨V, C, f, ⟨hsurj, hmap, hlift⟩, hnoninj⟩
    let s : V → Fin n := fun v => Classical.choose (hsurj v)
    have hs_inv : ∀ v : V, f (s v) = v := fun v => Classical.choose_spec (hsurj v)
    have hs_inj : Function.Injective s := by
      intro v1 v2 h
      rw [← hs_inv v1, ← hs_inv v2, h]
    let g : Fin n → Fin n := fun a => s (f a)
    have hg_eq : ∀ a b : Fin n, g a = g b ↔ f a = f b := fun a b =>
      ⟨fun h => hs_inj h, fun h => congrArg s h⟩
    refine ⟨g, ?_⟩
    rw [coveringLabelings, Finset.mem_filter]
    refine ⟨Finset.mem_univ g, ?_, ?_, ?_⟩
    · by_contra hall
      apply hnoninj
      intro a b hab
      by_contra hne
      exact hall ⟨a, b, hne, (hg_eq a b).mpr hab⟩
    · intro a b hab hgab
      exact C.ne_of_adj (hmap a b hab) ((hg_eq a b).mp hgab)
    · intro a y hy
      rcases hy with ⟨u, v, huv, hgu, hgv⟩
      have hfu : f u = f a := (hg_eq u a).mp hgu
      have hadj : C.Adj (f a) (f v) := by
        rw [← hfu]
        exact hmap u v huv
      rcases hlift a (f v) hadj with ⟨w, haw, hfw, huniq⟩
      refine ⟨w, haw, ?_, ?_⟩
      · calc g w = s (f w) := rfl
          _ = s (f v) := congrArg s hfw
          _ = y := hgv
      · intro t hat hgt
        have hft : f t = f v := (hg_eq t v).mp (hgt.trans hgv.symm)
        exact huniq t hat hft
