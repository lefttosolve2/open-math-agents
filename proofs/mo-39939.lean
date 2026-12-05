import OMAStatements.S_mo_39939
import Mathlib

open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by
  intro X _ I U res
  have hDU : ∀ f : I, X.basicOpen (f : Γ(X, ⊤)) ≤ U := fun f =>
    le_iSup (fun f : I => X.basicOpen (f : Γ(X, ⊤))) f
  have hres : ∀ f : Γ(X, ⊤), f ∈ I → X.basicOpen (res.hom f) = X.basicOpen f := by
    intro f hf
    have h1 := X.basicOpen_res f (homOfLE (show U ≤ ⊤ from le_top)).op
    exact h1.trans (inf_eq_right.mpr (hDU ⟨f, hf⟩))
  constructor
  · intro hU
    show Ideal.span (res.hom '' (I : Set Γ(X, ⊤))) = ⊤
    rw [← hU.self_le_iSup_basicOpen_iff]
    refine iSup_le fun f => ?_
    rw [← hres f.1 f.2]
    exact le_iSup (fun g : (res.hom '' (I : Set Γ(X, ⊤))) => X.basicOpen g.1)
      ⟨res.hom f.1, f.1, f.2, rfl⟩
  · intro h
    refine isAffineOpen_of_isAffineOpen_basicOpen U (res.hom '' (I : Set Γ(X, ⊤))) h ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [hres f hf]
    exact (isAffineOpen_top X).basicOpen f
