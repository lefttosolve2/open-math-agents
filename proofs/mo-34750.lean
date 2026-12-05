import OMAStatements.S_mo_34750

open OMA.S_mo_34750
open scoped BigOperators

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label _
  constructor
  · intro c hc ex
    choose l hl using ex
    refine ⟨l, fun j x => (hl x).1 ⟨j, rfl⟩, ?_⟩
    intro s ls hs
    have fac (j : J) (x : s.pt) : c.π.app j (hc.lift s x) = s.π.app j x :=
      congrArg (fun g : s.pt ⟶ X.obj j => g x) (hc.fac s j)
    refine ⟨hc.lift s, ⟨fac, ?_⟩, ?_⟩
    · intro x
      apply (hl _).2
      rintro _ ⟨j, rfl⟩
      change ls x ≤ label j (c.π.app j (hc.lift s x))
      rw [fac]
      exact hs j x
    · intro f hf
      have eq := hc.uniq s (TypeCat.ofHom f) (fun j =>
        TypeCat.homEquiv.injective (funext (hf.1 j)))
      exact congrArg (fun g : s.pt ⟶ c.pt => (g : s.pt → c.pt)) eq
  · intro c hc ex
    choose l hl using ex
    refine ⟨l, fun j y => (hl _).1 ⟨j, y, rfl, rfl⟩, ?_⟩
    intro s ls hs
    have fac (j : J) (y : X.obj j) : hc.desc s (c.ι.app j y) = s.ι.app j y :=
      congrArg (fun g : X.obj j ⟶ s.pt => g y) (hc.fac s j)
    refine ⟨hc.desc s, ⟨fac, ?_⟩, ?_⟩
    · intro x
      apply (hl x).2
      rintro a ⟨j, y, rfl, rfl⟩
      rw [fac]
      exact hs j y
    · intro f hf
      have eq := hc.uniq s (TypeCat.ofHom f) (fun j =>
        TypeCat.homEquiv.injective (funext (hf.1 j)))
      exact congrArg (fun g : c.pt ⟶ s.pt => (g : c.pt → s.pt)) eq
