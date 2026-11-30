import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1
import Mathlib

open Filter
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H1_R1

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

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1.H1 := by
  intro hpar hrate E _ N _ f hc
  dsimp only
  intro _
  obtain ⟨ht,hD,hpos,n0,hg⟩ := hrate E
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_ge_atTop n0] with n hn
  let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓ ⨅ j : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^j)).range
  have hVpos : 0 < Nat.card V := by
    have hh := hpos (n+1)
    rw [hg n hn] at hh
    exact Nat.pos_of_mul_pos_right hh
  have hlog (j : ℕ) : Nat.log 2 (2^j * Nat.card V) = j + Nat.log 2 (Nat.card V) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2^(j+1)*Nat.card V=(2^j*Nat.card V)*2 by ring, Nat.log_mul_base (by decide) (by positivity), ih]
      omega
  have hstep : Nat.card {x : E.tateShafarevich // (2^(n+1) : ℕ) • x = 0} = Nat.card V * Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} := hg n hn
  rw [hD, hstep, show ∀ a b c d : ℕ, a*b*(c*d) = (a*c)*(b*d) by intros; ring,
    Nat.mul_div_cancel _ (Nat.mul_pos ht (hpos n)), hlog]
  exact hpar E N f hc

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H4_R1_H1_R1
