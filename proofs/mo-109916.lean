import OMAStatements.S_mo_109916
import Mathlib

open CategoryTheory

noncomputable def M109916B (M : ℝ) (hM : 0 < M) : OMA.S_mo_109916.MBool where
  carrier := Bool
  μ := fun b => if b then M else 0
  additive := by
    intro x y h
    cases x <;> cases y <;> simp_all
  pos := by
    intro x hx
    cases x
    · exact absurd rfl hx
    · simpa using hM

theorem M109916key (C : OMA.S_mo_109916.MBool) (M : ℝ) (hM : 0 < M)
    (g : C ⟶ M109916B M hM) : M ≤ C.d ⊤ ⊥ := by
  have h := g.nonexp ⊤ ⊥
  rw [map_top, map_bot] at h
  have e : (M109916B M hM).d ⊤ ⊥ = M := by
    show (if symmDiff (⊤ : Bool) ⊥ then M else 0) = M
    rfl
  rw [e] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_109916.main := by
  constructor
  · rintro ⟨F, ⟨adj⟩⟩
    let A : BoolAlg.{0} := BoolAlg.of Bool
    have hpos : 0 < |(F.obj A).d ⊤ ⊥| + 1 := by positivity
    let f : A ⟶ OMA.S_mo_109916.forgetToBool.obj (M109916B _ hpos) :=
      BoolAlg.ofHom (BoundedLatticeHom.id Bool)
    have := M109916key (F.obj A) _ hpos ((adj.homEquiv A _).symm f)
    linarith [le_abs_self ((F.obj A).d ⊤ ⊥)]
  · rintro ⟨F, ⟨adj⟩⟩
    let X : OMA.S_mo_109916.MetSp := OMA.S_mo_109916.MetSp.mk PUnit
    have hpos : 0 < |(F.obj X).d ⊤ ⊥| + 1 := by positivity
    let f : X ⟶ OMA.S_mo_109916.forgetToMet.obj (M109916B _ hpos) :=
      ⟨fun _ => (false : Bool), LipschitzWith.const' _⟩
    have := M109916key (F.obj X) _ hpos ((adj.homEquiv X _).symm f)
    linarith [le_abs_self ((F.obj X).d ⊤ ⊥)]
