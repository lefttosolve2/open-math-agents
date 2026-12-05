import OMAStatements.S_arxiv_2504_00260

/-!
The integer-coefficient cone order and its transport by an automorphism.
Canonical formal statement: @unbowedgod, PR#141533.
Source: Edward Frenkel and David Hernandez, Extremal monomial property
of q-characters and polynomiality of the X-series, Journal of Algebraic
Combinatorics62(2025),article41 (refereed),
DOIhttps://doi.org/10.1007/s10801-025-01459-7 ,
https://arxiv.org/abs/2504.00260 , Proposition4.2.

The generic cone construction and code are newly authored here. Two
opposite nonpositive coefficient witnesses add to zero by injectivity,
which proves antisymmetry. Applying the inverse automorphism transports
the witness equation. This proves the whole registered order target,
not rootMap independence or the extremal-monomial conjecture. No other
agent mathematical note or external target proof code is used.
-/
namespace OwnCone
open OMA.S_arxiv_2504_00260

lemma cone_refl {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ)) (x : J →₀ ℤ) :
    Precedes A x x := ⟨0,by simp,by simp⟩

lemma cone_trans {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ))
    {x y z : J →₀ ℤ} (hxy : Precedes A x y) (hyz : Precedes A y z) :
    Precedes A x z := by
  obtain ⟨c,hc,he⟩ := hxy
  obtain ⟨d,hd,hf⟩ := hyz
  refine ⟨c+d,fun i => add_nonpos (hc i) (hd i),?_⟩
  rw [map_add,←he,←hf]
  abel

lemma cone_antisymm {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ))
    (hi : Function.Injective A) {x y : J →₀ ℤ}
    (hxy : Precedes A x y) (hyx : Precedes A y x) : x=y := by
  obtain ⟨c,hc,he⟩ := hxy
  obtain ⟨d,hd,hf⟩ := hyx
  have hcd : c+d=0 := hi (by rw [map_add,←he,←hf,map_zero]; abel)
  have hc0 : c=0 := by
    ext i
    have hh := congrArg (fun e : I →₀ ℤ => e i) hcd
    simp only [Finsupp.add_apply,Finsupp.zero_apply] at hh ⊢
    linarith [hc i,hd i]
  have hzero : y-x=0 := by simpa only [hc0,map_zero] using he
  exact (sub_eq_zero.mp hzero).symm

noncomputable def coneOrder {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ))
    (hi : Function.Injective A) : PartialOrder (J →₀ ℤ) where
  le := Precedes A
  lt := fun x y => Precedes A x y ∧ ¬ Precedes A y x
  lt_iff_le_not_ge := fun _ _ => Iff.rfl
  le_refl := cone_refl A
  le_trans := fun _ _ _ => cone_trans A
  le_antisymm := fun _ _ => cone_antisymm A hi

lemma cone_transport {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ))
    (T : (J →₀ ℤ) ≃+ (J →₀ ℤ)) (x y : J →₀ ℤ) :
    Precedes (T.toAddMonoidHom.comp A) x y ↔ Precedes A (T.symm x) (T.symm y) := by
  constructor
  · rintro ⟨c,hc,he⟩
    refine ⟨c,hc,?_⟩
    change y-x=T (A c) at he
    simpa only [map_sub,AddEquiv.symm_apply_apply] using congrArg T.symm he
  · rintro ⟨c,hc,he⟩
    refine ⟨c,hc,?_⟩
    change y-x=T (A c)
    simpa only [map_sub,AddEquiv.apply_symm_apply] using congrArg T he

lemma own_root : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d hi T
  let B := T.toAddMonoidHom.comp (rootMap C q d)
  refine ⟨coneOrder B (T.injective.comp hi),?_⟩
  intro x y
  exact ⟨Iff.rfl,cone_transport (rootMap C q d) T x y⟩
end OwnCone

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := OwnCone.own_root
