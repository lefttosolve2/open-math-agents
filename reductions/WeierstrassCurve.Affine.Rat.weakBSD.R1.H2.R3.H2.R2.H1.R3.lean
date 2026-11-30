import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2

/-!
# Bounded two-primary Sha from finite layers and uniform layer cardinality bound

Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1.R3 of step
WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1.

Splits the uniform two-power exponent for `Ш(E/ℚ)[2^∞]` into:
* `H1`: every individual `2^k`-torsion layer `Ш(E/ℚ)[2^k]` is finite (known from `2^k`-descent
  and implied inductively by merged `Ш[2]` finiteness).
* `H2`: the cardinalities of the `2^k`-torsion layers are uniformly bounded above.

When the layer cardinalities are bounded above, the monotone chain of finite layers attains a
maximum cardinality at some `e : ℕ`, forcing every higher layer `Ш[2^m]` (`m ≥ e`) to coincide
with `Ш[2^e]` by pigeonhole surjectivity.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R3

/-- Every `2^k`-torsion layer of `Ш(E/ℚ)` is finite. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (k : ℕ),
    Finite {x : E.tateShafarevich // (2 ^ k : ℕ) • x = 0}

/-- The cardinalities of the `2^k`-torsion layers of `Ш(E/ℚ)` are uniformly bounded. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ B : ℕ, ∀ k : ℕ, Nat.card {x : E.tateShafarevich // (2 ^ k : ℕ) • x = 0} ≤ B

lemma layer_mono {A : Type*} [AddCommMonoid A] {e m : ℕ} (h : e ≤ m) {x : A}
    (hx : (2 ^ e : ℕ) • x = 0) : (2 ^ m : ℕ) • x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, hx, smul_zero]

lemma exists_max_of_bdd (f : ℕ → ℕ) (B : ℕ) (hB : ∀ k, f k ≤ B) :
    ∃ e : ℕ, ∀ m : ℕ, f m ≤ f e := by
  induction B generalizing f with
  | zero =>
    exact ⟨0, fun m => by have := hB m; omega⟩
  | succ B ih =>
    by_cases h : ∃ e : ℕ, f e = B + 1
    · obtain ⟨e, he⟩ := h
      exact ⟨e, fun m => by have := hB m; omega⟩
    · exact ih f (fun k => by
        have hk := hB k
        have hne : f k ≠ B + 1 := fun heq => h ⟨k, heq⟩
        omega)

lemma bounded_of_finite_layers {A : Type*} [AddCommMonoid A]
    (hfin : ∀ k : ℕ, Finite {x : A // (2 ^ k : ℕ) • x = 0})
    (hbdd : ∃ B : ℕ, ∀ k : ℕ, Nat.card {x : A // (2 ^ k : ℕ) • x = 0} ≤ B) :
    ∃ e : ℕ, Finite {x : A // (2 ^ e : ℕ) • x = 0} ∧
      ∀ (x : A) (m : ℕ), (2 ^ m : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0 := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨e, he⟩ := exists_max_of_bdd (fun k => Nat.card {x : A // (2 ^ k : ℕ) • x = 0}) B hB
  refine ⟨e, hfin e, fun x m hx => ?_⟩
  by_cases hme : m ≤ e
  · exact layer_mono hme hx
  · have hem : e ≤ m := by omega
    let Se := {y : A // (2 ^ e : ℕ) • y = 0}
    let Sm := {y : A // (2 ^ m : ℕ) • y = 0}
    haveI : Finite Se := hfin e
    haveI : Finite Sm := hfin m
    letI : Fintype Se := Fintype.«ofFinite» Se
    letI : Fintype Sm := Fintype.«ofFinite» Sm
    let ι : Se → Sm := fun y => ⟨y.val, layer_mono hem y.«property»⟩
    have hinj : Function.Injective ι := fun a b hab =>
      Subtype.ext (congrArg Subtype.val hab)
    have hle : Fintype.card Se ≤ Fintype.card Sm :=
      Fintype.card_le_of_injective ι hinj
    have hge : Fintype.card Sm ≤ Fintype.card Se := by
      simpa only [Nat.card_eq_fintype_card] using he m
    have hbij : Function.Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr ⟨hinj, le_antisymm hle hge⟩
    obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
    have heq : y = x := congrArg Subtype.val hyx
    exact heq ▸ hy

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H1 := by
  intro hfin hbdd E _
  exact bounded_of_finite_layers (hfin E) (hbdd E)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R3
