import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3
import Mathlib

open Filter
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H2_R1

-- two-primary:Lemma 2.1; Kummer corank identity
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 = analyticOrderNatAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 % 2

-- standard: structure theorem and finite Selmer descent
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    0 < T ∧ D = 2 ^ Module.finrank ℤ E.Point * T ∧ (∀ n, 0 < s n) ∧ ∃ N, ∀ n ≥ N, s (n+1) = Nat.card V * s n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3.H2 := by
  intro hpar hrate E _ N _ f hc
  dsimp only
  intro a r c m hlo hne ht hd hs
  obtain ⟨_,hD,_,n0,hg⟩ := hrate E
  have hr := Nat.pow_right_injective (by decide : 1 < 2) (Nat.eq_of_mul_eq_mul_right ht (hd.symm.trans hD))
  let n := max m n0
  have hh := hs n (le_max_left m n0)
  have hV := Nat.eq_of_mul_eq_mul_right hh.1 (hh.2.symm.trans (hg n (le_max_right m n0)))
  have hlog := congrArg (Nat.log 2) hV
  rw [Nat.log_pow (by decide : 1 < 2)] at hlog
  have hF := (CuspForm.differentiable_L (two_pos : (0:ℤ)<2) f).analyticAt (1:ℂ)
  have ha := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).2 ⟨hlo,hne⟩
  simpa only [hr, hlog, analyticOrderNatAt, ha, ENat.toNat_coe] using (hpar E N f hc)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R3_H2_R1
