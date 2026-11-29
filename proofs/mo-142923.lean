import OMAStatements.S_mo_142923
import Mathlib

open OMA.S_mo_142923

/-!
Counterexample: pointed sets, realized as the under category `Under PUnit` of `Type`. It is
complete, cocomplete and well-powered, and `PUnit` (with its point) is a zero object. Take
`f : (Option Bool, none) ⟶ (Option Unit, none)`, `f = Option.map (fun _ => ())`. Only the base
point goes to the base point, so `kernel.ι f = 0`, hence `coimage.π f` is an isomorphism and
`factorThruCoimage f` is mono only if `f` is; but `f` identifies `some true` and `some false`.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_142923


abbrev PS := Under (PUnit.{1} : Type)

instance : WellPowered.{0} PS :=
  inferInstanceAs (WellPowered.{0} (StructuredArrow (PUnit.{1} : Type) (𝟭 Type)))

def Z0 : PS := Under.mk (𝟙 (PUnit.{1} : Type))

def toZ (W : PS) : W ⟶ Z0 := Under.homMk (↾fun _ => PUnit.unit) (by ext x; rfl)

def fromZ (V : PS) : Z0 ⟶ V := Under.homMk V.hom (by rfl)

lemma hZ0 : IsZero Z0 :=
  ⟨fun Y => ⟨⟨⟨fromZ Y⟩, fun g => by
      ext x
      have := types_congr_hom (Under.w g) x
      exact this⟩⟩,
   fun Y => ⟨⟨⟨toZ Y⟩, fun g => by ext x; rfl⟩⟩⟩

instance : HasZeroObject PS := ⟨⟨Z0, hZ0⟩⟩

noncomputable instance : HasZeroMorphisms PS := HasZeroObject.zeroMorphismsOfZeroObject

lemma zero_right (W V : PS) (w : W.right) : (0 : W ⟶ V).right w = V.hom PUnit.unit := by
  have h : toZ W ≫ fromZ V = 0 := by rw [hZ0.eq_zero_of_src (fromZ V), comp_zero]
  rw [← h]
  rfl

def A : PS := Under.mk (↾fun _ : PUnit.{1} => (none : Option Bool))
def B : PS := Under.mk (↾fun _ : PUnit.{1} => (none : Option Unit))

def f : A ⟶ B := Under.homMk (↾(Option.map fun _ => ())) (by ext x; rfl)

lemma reflects_zero (W : PS) (g : W ⟶ A) (hg : g ≫ f = 0) : g = 0 := by
  ext w
  have h1 := congrArg (fun φ => φ.right w) hg
  simp only [zero_right] at h1
  change Option.map (fun _ => ()) (g.right w) = none at h1
  have key : ∀ o : Option Bool, Option.map (fun _ => ()) o = none → o = none :=
    fun o h => Option.map_eq_none_iff.mp h
  have h3 : (g.right w : Option Bool) = none := key _ h1
  have h2 : g.right w = (0 : W ⟶ A).right w := by
    rw [zero_right]
    exact h3
  exact h2

lemma not_mono_f : ¬ Mono f := by
  intro hm
  let u : B ⟶ A := Under.homMk (↾(Option.map fun _ => true)) (by ext x; rfl)
  let v : B ⟶ A := Under.homMk (↾(Option.map fun _ => false)) (by ext x; rfl)
  have huv : u ≫ f = v ≫ f := by
    ext x
    cases x <;> rfl
  have := congrArg (fun φ => φ.right (some ())) ((cancel_mono f).mp huv)
  change some true = some false at this
  simp at this

end OMA.P_mo_142923

open OMA.P_mo_142923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142923.main) := by
  intro h
  have hk : kernel.ι f = 0 := reflects_zero _ _ (kernel.condition f)
  have : IsIso (Abelian.coimage.π f) := cokernel.π_of_zero hk
  have := h PS f
  apply not_mono_f
  rw [← Abelian.coimage.fac f]
  infer_instance
