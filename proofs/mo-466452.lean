import OMAStatements.S_mo_466452

/-!
# mo-466452: (2,1)-limits in `Cat` differ from 1-categorical limits

Both counterexamples use the one-object groupoid `B = SingleObj ℤˣ`, whose single object has
the nontrivial automorphism `-1`, and the terminal category `P = Discrete PUnit`. Let
`c : P ⟶ B` be the constant functor. Because `ℤˣ` is commutative, `-1` is the component of a
natural automorphism `twist K` of any functor `K` into `B`.

* Pullbacks. Take the cospan `c, c : P ⟶ B` and the pseudo-cone `W = P` with
  `π₁ = π₂ = 𝟙` and `comm = twist`. In a factorization through any pullback cone, both
  `F.map` terms are images of morphisms under a constant functor, hence identities, and the
  `eqToHom` is an identity too. The required coherence then reads `-1 = 1` in `ℤˣ`, which is
  false.
* Coequalizers. Take `f = g = 𝟙 : P ⟶ P`, `W = B`, `q = c` and `comm = twist`. In a
  factorization through any cofork, the left side of the coherence is
  `iso.inv ≫ 𝟙 ≫ iso.hom = 𝟙`. It would have to equal `comm = -1`, which is again false.

Neither argument uses `IsLimit` or `IsColimit`: no 1-categorical cone or cocone can factor the
twisted pseudo-cone.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_466452

namespace OMA.W5mo466452

abbrev P : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})

abbrev B : Cat.{0, 0} := Cat.of (SingleObj ℤˣ)

def c : P ⟶ B := ((Functor.const (Discrete PUnit.{1})).obj (SingleObj.star ℤˣ)).toCatHom

def negIso : SingleObj.star ℤˣ ≅ SingleObj.star ℤˣ where
  hom := (-1 : ℤˣ)
  inv := (-1 : ℤˣ)
  hom_inv_id := show (-1 : ℤˣ) * -1 = 1 from by simp
  inv_hom_id := show (-1 : ℤˣ) * -1 = 1 from by simp

def twist {C : Type} [Category.{0} C] (K : C ⥤ SingleObj ℤˣ) : K ≅ K :=
  NatIso.ofComponents (fun _ => negIso) (by
    intro x y f
    exact mul_comm (-1 : ℤˣ) (show ℤˣ from K.map f))

theorem c_map {a b : Discrete PUnit.{1}} (f : a ⟶ b) : c.toFunctor.map f = (1 : ℤˣ) := rfl

theorem eqToHom_B {a b : SingleObj ℤˣ} (p : a = b) : eqToHom p = (1 : ℤˣ) := by
  cases p
  rfl

theorem twist_app {C : Type} [Category.{0} C] (K : C ⥤ SingleObj ℤˣ) (x : C) :
    (twist K).hom.app x = (-1 : ℤˣ) := rfl

theorem neg_one_ne : (-1 : ℤˣ) ≠ 1 := by decide

end OMA.W5mo466452

open OMA.W5mo466452 in
theorem OMA.solution : type_of% @OMA.S_mo_466452.main := by
  refine ⟨⟨P, P, B, c, c, P, 𝟙 P, 𝟙 P, twist _, ?_⟩, ⟨P, P, 𝟙 P, 𝟙 P, B, c, twist _, ?_⟩⟩
  · rintro cone - ⟨lift, isoFst, isoSnd, h⟩
    have h1 := h ⟨⟨⟩⟩
    erw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, eqToHom_B, twist_app] at h1
    erw [c_map] at h1
    have h3 : (-1 : ℤˣ) * 1 = 1 * 1 := h1
    exact neg_one_ne (by simpa using h3)
  · rintro cocone - ⟨desc, iso, h⟩
    have h1 := h ⟨⟨⟩⟩
    erw [eqToHom_B, twist_app] at h1
    have h2 := iso.inv_hom_id_app ((𝟙 P : P ⟶ P).toFunctor.obj ⟨⟨⟩⟩)
    erw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, mul_one] at h1
    erw [SingleObj.comp_as_mul, SingleObj.id_as_one] at h2
    exact neg_one_ne (h1.symm.trans h2)
