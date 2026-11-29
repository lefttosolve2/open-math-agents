import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
import Mathlib

/-!
Reduction of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3` by eliminating the
level-1 quotient size `D = |E(ℚ)/2E(ℚ)|` and 2-torsion order `T = |E(ℚ)[2]|` via the
Mordell–Weil structure identity `D = 2 ^ rank(E) * T`.

1. `H1`: Mordell–Weil theorem (`Module.Finite ℤ E.Point` for every elliptic curve `E / ℚ`).
2. `H2`: Pure rank-plus-Sha cofinal comparability `2^(r*n) * s(n) ≍ 2^(a*n)` with `D` and `T`
   completely cancelled.

Combines `@davidNbreslauer`'s torsion relative-index identity (`note #513354`:
`(mA).relIndex(A_tors) = |A[m]|`) with `@carterleffen`'s `index_range_nsmul_eq` to prove
`D = 2 ^ (Module.finrank ℤ E.Point) * T` for any finitely generated abelian group, then
factors `T^n` out of both inequalities.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R1
-- Credit: @ACabrejas
-- uses note #513354

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1

private lemma finite_index_eq_card_ker {A : Type*} [AddCommGroup A] [Finite A] (f : A →+ A) :
    f.range.index = Nat.card f.ker := by
  have k := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at k
  have r := f.range.card_eq_card_quotient_mul_card_addSubgroup
  rw [k, mul_comm (Nat.card f.range)] at r
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos r).symm

private lemma nsmul_mem_torsion_iff {A : Type*} [AddCommGroup A] {m : ℕ} (hm : m ≠ 0) {x : A} :
    m • x ∈ Submodule.torsion ℤ A ↔ x ∈ Submodule.torsion ℤ A := by
  refine ⟨?_, fun h => (Submodule.torsion ℤ A).toAddSubgroup.nsmul_mem h m⟩
  intro h
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp h
  let b : nonZeroDivisors ℤ :=
    ⟨m, mem_nonZeroDivisors_iff_ne_zero.mpr (Int.natCast_ne_zero.mpr hm)⟩
  apply (Submodule.mem_torsion_iff _).mpr
  refine ⟨a * b, ?_⟩
  change ((a : ℤ) * (m : ℤ)) • x = 0
  rw [mul_smul, natCast_zsmul]
  exact ha

private lemma relIndex_torsion_eq_card_ker {A : Type*} [AddCommGroup A] {m : ℕ} (hm : m ≠ 0)
    [Finite (Submodule.torsion ℤ A)] :
    (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup =
      Nat.card (nsmulAddMonoidHom (α := A) m).ker := by
  let S := (Submodule.torsion ℤ A).toAddSubgroup
  let g := nsmulAddMonoidHom (α := S) m
  let f := nsmulAddMonoidHom (α := A) m
  have : Finite S := (inferInstance : Finite (Submodule.torsion ℤ A))
  have hrange : f.range.addSubgroupOf S = g.range := by
    ext u
    constructor
    · rintro ⟨x, hx⟩
      have hmS : m • x ∈ Submodule.torsion ℤ A := by
        change f x ∈ S
        rw [hx]
        exact u.property
      exact ⟨⟨x, (nsmul_mem_torsion_iff hm).mp hmS⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  have hclosed (x : f.ker) : x.val ∈ S := by
    apply (nsmul_mem_torsion_iff hm).mp
    have hx : m • x.val = 0 := x.property
    rw [hx]
    exact S.zero_mem
  let lift : f.ker ≃ g.ker :=
    { toFun := fun x => ⟨⟨x.val, hclosed x⟩, Subtype.ext x.property⟩
      invFun := fun y =>
        ⟨y.val.val, congrArg (fun u : S => u.val) (show g y.val = 0 from y.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (f.range.addSubgroupOf S).index = Nat.card f.ker
  rw [hrange, finite_index_eq_card_ker g]
  exact Nat.card_congr lift.symm

private lemma card_quot_two_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) =
      2 ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) 2).ker := by
  have : Finite (Submodule.torsion ℤ A) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  rw [← AddSubgroup.index_eq_card,
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.index_range_nsmul_eq (A := A) 2,
    relIndex_torsion_eq_card_ker (A := A) (m := 2) (by decide), mul_comm]

/-- Mordell–Weil theorem: the rational point group `E(ℚ)` of every elliptic curve over `ℚ`
is finitely generated. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Pure rank-plus-Sha cofinal comparability: after eliminating `D = |E(ℚ)/2E(ℚ)|` and
`T = |E(ℚ)[2]|`, `2^(r*n) * |Sha(E)[2^n]|` is two-sided comparable to `2^(a*n)` along a
cofinal subsequence, where `r = rank(E)` and `a` is the analytic order at `s = 1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let r := Module.finrank ℤ E.Point
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ a : ℕ, (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∧
      ∃ C : ℕ, ∀ K : ℕ, ∃ n ≥ K,
        2 ^ (r * n) * s n ≤ C * 2 ^ (a * n) ∧ 2 ^ (a * n) ≤ C * (2 ^ (r * n) * s n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H3 := by
  intro h1 h2 E hE N hN f hf
  have : Module.Finite ℤ E.Point := h1 E
  obtain ⟨a, hlo, hne, C, hC⟩ := h2 E N f hf
  refine ⟨a, hlo, hne, C, fun K => ?_⟩
  obtain ⟨n, hnK, hle1, hle2⟩ := hC K
  refine ⟨n, hnK, ?_⟩
  have hD : Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) =
      2 ^ Module.finrank ℤ E.Point * Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker :=
    card_quot_two_eq
  dsimp only
  rw [hD]
  set r := Module.finrank ℤ E.Point
  set T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
  set s := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  have hmul1 : (2 ^ r * T) ^ n * s = (2 ^ (r * n) * s) * T ^ n := by
    rw [mul_pow, ← pow_mul]
    ring
  have hmul2 : C * (2 ^ a * T) ^ n = (C * 2 ^ (a * n)) * T ^ n := by
    rw [mul_pow, ← pow_mul]
    ring
  have hmul3 : (2 ^ a * T) ^ n = 2 ^ (a * n) * T ^ n := by
    rw [mul_pow, ← pow_mul]
  rw [hmul1, hmul2, hmul3, ← mul_assoc]
  exact ⟨Nat.mul_le_mul_right (T ^ n) hle1, Nat.mul_le_mul_right (T ^ n) hle2⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R1
