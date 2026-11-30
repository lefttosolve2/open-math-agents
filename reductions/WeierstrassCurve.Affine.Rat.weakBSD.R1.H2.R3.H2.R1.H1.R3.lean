import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1

/-!
# Finiteness of the 2-primary Tate–Shafarevich subgroup via finite 2-torsion and bounded exponent

Splits finiteness of the 2-primary component `Ш(E_K)[2^∞]` into:
- `H1`: finiteness of the 2-torsion subgroup `Ш(E_K)[2]` (from 2-descent / finite 2-Selmer group), and
- `H2`: existence of a uniform exponent bound `2^N` annihilating `Ш(E_K)[2^∞]` (no unbounded 2-power chains).

In any additive commutative group with finite 2-torsion, induction on `N` via the fibers of
multiplication by `2` shows that every `2^N`-torsion subgroup is finite.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R3

private lemma finite_two_fiber {A : Type*} [AddCommGroup A]
    (h2 : {y : A | (2 : ℕ) • y = 0}.Finite) (z : A) :
    {y : A | (2 : ℕ) • y = z}.Finite := by
  rcases Set.eq_empty_or_nonempty {y : A | (2 : ℕ) • y = z} with hne | ⟨y₀, hy₀⟩
  · rw [hne]
    exact Set.finite_empty
  · change (2 : ℕ) • y₀ = z at hy₀
    refine (h2.image (fun w => w + y₀)).subset ?_
    intro y hy
    change (2 : ℕ) • y = z at hy
    refine ⟨y - y₀, ?_, sub_add_cancel y y₀⟩
    change (2 : ℕ) • (y - y₀) = 0
    rw [nsmul_sub, hy, hy₀, sub_self]

private lemma finite_pow_two_torsion {A : Type*} [AddCommGroup A]
    (h2 : {y : A | (2 : ℕ) • y = 0}.Finite) :
    ∀ N : ℕ, {y : A | (2 ^ N : ℕ) • y = 0}.Finite
  | 0 => by
    refine (Set.finite_singleton (0 : A)).subset ?_
    intro y hy
    change (2 ^ 0 : ℕ) • y = 0 at hy
    simpa using hy
  | N + 1 => by
    have ih := finite_pow_two_torsion h2 N
    refine (ih.«biUnion» fun z _ => finite_two_fiber h2 z).subset ?_
    intro y hy
    change (2 ^ (N + 1) : ℕ) • y = 0 at hy
    refine Set.mem_iUnion₂.mpr ⟨(2 : ℕ) • y, ?_, rfl⟩
    change (2 ^ N : ℕ) • ((2 : ℕ) • y) = 0
    rw [← mul_smul, ← pow_succ]
    exact hy

/-- The 2-torsion subgroup of `Ш(E_K)` is finite. -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.«baseChange» K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      {y : (E.«baseChange» K).tateShafarevich | (2 : ℕ) • y = 0}.Finite

/-- The 2-primary subgroup of `Ш(E_K)` has a uniform 2-power exponent bound. -/
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.«baseChange» K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      ∃ N : ℕ, ∀ y : (E.«baseChange» K).tateShafarevich,
        (∃ n : ℕ, (2 ^ n : ℕ) • y = 0) → (2 ^ N : ℕ) • y = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1.H1 := by
  intro h2 hexp K _ hdeg E _ hpt
  obtain ⟨N, hN⟩ := hexp K hdeg E hpt
  exact (finite_pow_two_torsion (h2 K hdeg E hpt) N).subset fun y hy => hN y hy

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R3
