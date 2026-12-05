import OMAStatements.S_mo_364072
import Mathlib
open CategoryTheory Limits
noncomputable section
universe u
variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
private def D (A : Sheaf J AddCommGrpCat.{u}) : SimplexCategory ⥤ Sheaf J AddCommGrpCat.{u} where
  obj n := ∏ᶜ (fun _ : n ⟶ SimplexCategory.mk 1 => A)
  map f := Pi.lift fun g => Pi.π _ (f ≫ g)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp
 theorem OMA.solution : type_of% @OMA.S_mo_364072.main := by
  intro C _ J A T x y h he
  let f := SimplexCategory.δ (0 : Fin 2)
  let g := SimplexCategory.δ (1 : Fin 2)
  obtain ⟨B, ⟨e⟩⟩ := he.mem_essImage (D A)
  have eq : (D A).map f = (D A).map g := by
    apply (cancel_epi (e.hom.app _)).1
    rw [← e.hom.naturality, ← e.hom.naturality]; rfl
  have q := congrArg (fun k => k ≫ Pi.π (fun _ : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 1 => A) (𝟙 _)) eq
  have fg : f ≠ g := by decide
  classical
  let s : A ⟶ (D A).obj (SimplexCategory.mk 0) := Pi.lift fun i => if i = f then 𝟙 A else 0
  have q' := congrArg (fun k => s ≫ k) q
  have z : 𝟙 A = 0 := by simpa [D, s, Ne.symm fg] using q'
  have zz (v : A.obj.obj (Opposite.op T)) := congrArg (fun (k : A ⟶ A) => k.hom.app (Opposite.op T) v) z
  exact h ((zz x).trans (zz y).symm)
