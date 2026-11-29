import OMAStatements.S_mo_232760
import Mathlib

/-!
mo-232760: uniform elimination of imaginaries implies the uniform quotient
principle (every definable family phi(x,y) has a definable parameter set Z and
a formula theta(x,z) with a unique canonical parameter z in Z for each y).

AI-assisted (Claude). Credit @timlantin.
Source: MathOverflow question 232760 and its answer.

Proof: the kernel relation E y1 y2 := forall x, phi x y1 <-> phi x y2 is a
definable equivalence relation, so uniform EI gives a definable f with
E a b <-> f a = f b. Take Z := range f and theta x z := exists y, f y = z and
phi x y. For a given y the parameter f y works since phi is E-invariant, and
any other parameter f y' doing the job satisfies E y' y, hence f y' = f y.
-/
namespace OMA.P232760

theorem kernel_equivalence {X Y : Type} (φ : X → Y → Prop) :
    Equivalence (fun y₁ y₂ : Y => ∀ x, φ x y₁ ↔ φ x y₂) :=
  ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩

end OMA.P232760

theorem OMA.solution : type_of% @OMA.S_mo_232760.main := by
  intro D hEI X Y φ hφ
  obtain ⟨Z, f, hf, hker⟩ :=
    hEI _ (OMA.P232760.kernel_equivalence φ) (D.definable_kernel φ hφ)
  refine ⟨Z, Set.range f, fun x z => ∃ y, f y = z ∧ φ x y, D.definable_range f hf,
    D.definable_exists_preimage f φ hf hφ, ?_⟩
  intro y
  refine ⟨f y, ⟨⟨y, rfl⟩, fun x => ⟨fun h => ⟨y, rfl, h⟩, ?_⟩⟩, ?_⟩
  · rintro ⟨y', hy', h⟩
    exact ((hker y' y).mpr hy' x).mp h
  · rintro z ⟨⟨y', rfl⟩, h⟩
    refine (hker y' y).mp fun x => ⟨fun hx => (h x).mpr ⟨y', rfl, hx⟩, fun hx => ?_⟩
    obtain ⟨y'', e, hx''⟩ := (h x).mp hx
    exact ((hker y'' y').mpr e x).mp hx''
