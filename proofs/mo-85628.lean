import OMAStatements.S_mo_85628

open CategoryTheory

namespace OMA.X_mo_85628

private def bottom : PUnit.{1} ⥤ Bool := (monotone_const : Monotone (fun _ : PUnit.{1} => false)).functor

private def forget : Bool ⥤ PUnit.{1} := (monotone_const : Monotone (fun _ : Bool => PUnit.unit)).functor

private def top : PUnit.{1} ⥤ Bool := (monotone_const : Monotone (fun _ : PUnit.{1} => true)).functor

private def unitAdj : bottom ⊣ forget := Adjunction.mkOfHomEquiv {
  homEquiv := fun _ x => {
    toFun := fun _ => homOfLE (by trivial)
    invFun := fun _ => homOfLE (by change false ≤ x; cases x <;> decide)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
  homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private def rightAdj : forget ⊣ top := Adjunction.mkOfHomEquiv {
  homEquiv := fun x _ => {
    toFun := fun _ => homOfLE (by change x ≤ true; cases x <;> decide)
    invFun := fun _ => homOfLE (by trivial)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
  homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

end OMA.X_mo_85628

open OMA.X_mo_85628

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  have hL : bottom.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hR : forget.IsLeftAdjoint := ⟨⟨top,⟨rightAdj⟩⟩⟩
  obtain ⟨x,⟨e⟩⟩ := h _ _ bottom forget unitAdj hL hR true inferInstance
  have hn : ¬ (true ≤ false) := by decide
  exact hn (leOfHom e.inv)
