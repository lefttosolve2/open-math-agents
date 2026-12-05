import OMAStatements.S_mo_85628
import Mathlib

open CategoryTheory

private abbrev L : Unit ⥤ Bool := (Functor.const Unit).obj false
private abbrev R : Bool ⥤ Unit := (Functor.const Bool).obj ()
private abbrev T : Unit ⥤ Bool := (Functor.const Unit).obj true

private def adj₁ : L ⊣ R := Adjunction.mkOfHomEquiv {
  homEquiv := fun x y => {
    toFun := fun _ => homOfLE (by cases x; exact le_rfl)
    invFun := fun _ => homOfLE (by change false ≤ y; exact bot_le)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
  homEquiv_naturality_right := by intros; apply Subsingleton.elim }

private def adj₂ : R ⊣ T := Adjunction.mkOfHomEquiv {
  homEquiv := fun x y => {
    toFun := fun _ => homOfLE (by change x ≤ true; exact le_top)
    invFun := fun _ => homOfLE (by cases y; exact le_rfl)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => Subsingleton.elim _ _ }
  homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
  homEquiv_naturality_right := by intros; apply Subsingleton.elim }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  have hf : L.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hr : R.IsLeftAdjoint := ⟨T, ⟨adj₂⟩⟩
  obtain ⟨x, ⟨i⟩⟩ := h Unit Bool L R adj₁ hf hr true ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  have hn : true ≤ false := leOfHom i.inv
  exact (by decide : ¬ true ≤ false) hn
