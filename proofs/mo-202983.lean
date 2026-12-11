import OMAStatements.S_mo_202983

open OMA.S_mo_202983
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_202983.main := by
  intro F X a b U hU hlocal hab
  rintro ⟨M, ⟨e⟩⟩
  let f : X ⟶ M := e.hom.app (op X) a
  let g : X ⟶ M := e.hom.app (op X) b
  have hfg : f = g := by
    ext x
    let i : TopCat.of (U x) ⟶ X :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    have hx := congrArg (e.hom.app (op (TopCat.of (U x)))) (hlocal x)
    simp only [e.hom.naturality_apply] at hx
    change i ≫ f = i ≫ g at hx
    have h := congrArg (fun k : TopCat.of (U x) ⟶ M => k ⟨x, hU x⟩) hx
    exact h
  apply hab
  have hinv : Function.LeftInverse (e.inv.app (op X)) (e.hom.app (op X)) := by
    intro c
    have h := congrArg (fun k : F.obj (op X) ⟶ F.obj (op X) => k c)
      (e.hom_inv_id_app (op X))
    exact h
  exact hinv.injective hfg
