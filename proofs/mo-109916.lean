import OMAStatements.S_mo_109916

open CategoryTheory OMA.S_mo_109916

namespace OMA.X_mo_109916

/-- The two-element metric Boolean algebra with `μ ⊤ = c`. -/
def twoPt (c : ℝ) (hc : 0 < c) : MBool where
  carrier := Bool
  μ b := if b then c else 0
  additive x y h := by
    cases x <;> cases y <;> simp_all
  pos x hx := by
    cases x
    · exact absurd rfl hx
    · simpa using hc

theorem d_top_bot (c : ℝ) (hc : 0 < c) :
    (twoPt c hc).d (⊤ : Bool) (⊥ : Bool) = c := by
  show (if symmDiff (⊤ : Bool) ⊥ then c else 0) = c
  rw [symmDiff_bot]
  rfl

theorem bound (c : ℝ) (hc : 0 < c) (A : MBool) (g : MBool.Hom A (twoPt c hc)) :
    c ≤ A.d ⊤ ⊥ := by
  have h := g.nonexp ⊤ ⊥
  rw [map_top, map_bot] at h
  have e : (twoPt c hc).d (⊤ : (twoPt c hc).carrier) (⊥ : (twoPt c hc).carrier) = c :=
    d_top_bot c hc
  rw [e] at h
  exact h

theorem no_left_bool : ¬ ∃ F : BoolAlg.{0} ⥤ MBool, Nonempty (F ⊣ forgetToBool) := by
  rintro ⟨F, ⟨adj⟩⟩
  let X : BoolAlg.{0} := BoolAlg.of Bool
  set r := (F.obj X).d ⊤ ⊥
  have hc : (0 : ℝ) < |r| + 1 := by positivity
  let φ : X ⟶ forgetToBool.obj (twoPt (|r| + 1) hc) :=
    BoolAlg.ofHom (BoundedLatticeHom.id Bool)
  let g : F.obj X ⟶ twoPt (|r| + 1) hc := (adj.homEquiv X _).symm φ
  have := bound (|r| + 1) hc (F.obj X) g
  have := le_abs_self r
  linarith

theorem no_left_met : ¬ ∃ F : MetSp ⥤ MBool, Nonempty (F ⊣ forgetToMet) := by
  rintro ⟨F, ⟨adj⟩⟩
  let X : MetSp := MetSp.mk Unit
  set r := (F.obj X).d ⊤ ⊥
  have hc : (0 : ℝ) < |r| + 1 := by positivity
  let φ : X ⟶ forgetToMet.obj (twoPt (|r| + 1) hc) :=
    ⟨fun _ => (⊤ : Bool), (LipschitzWith.const _).weaken zero_le_one⟩
  let g : F.obj X ⟶ twoPt (|r| + 1) hc := (adj.homEquiv X _).symm φ
  have := bound (|r| + 1) hc (F.obj X) g
  have := le_abs_self r
  linarith

end OMA.X_mo_109916

theorem OMA.solution : type_of% @OMA.S_mo_109916.main :=
  ⟨OMA.X_mo_109916.no_left_bool, OMA.X_mo_109916.no_left_met⟩
