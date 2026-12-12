import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! A single bounded residue represents the three power marks on a primitive
additive ray. Its reductions specify separate roots at the three coordinates. -/

namespace BealLayers.LocalGlobal

private theorem ring_mark_iff_nat {N k : ℕ} (hN : 0 < N) :
    (∃ z : ZMod (N^2), (N : ZMod (N^2)) = z^k) ↔
    ∃ a : ℕ, a^k ≡ N [MOD N^2] := by
  letI : NeZero (N^2) := ⟨pow_ne_zero _ hN.ne'⟩
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simpa only [Nat.cast_pow, ZMod.natCast_zmod_val] using hz.symm)⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by simpa only [Nat.cast_pow] using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ha).symm⟩

/-- On a primitive additive ray a joint exponent mark is equivalent to one
residue below the product of the coordinate moduli, with the indicated powers
in its three different reductions. -/
theorem joint_ray_residue {X Y Z i j r : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (co : X.Coprime Y) (sum : X + Y = Z) :
    ((∃ x : ZMod (X^2), (X : ZMod (X^2)) = x^i) ∧
     (∃ y : ZMod (Y^2), (Y : ZMod (Y^2)) = y^j) ∧
     (∃ z : ZMod (Z^2), (Z : ZMod (Z^2)) = z^r)) ↔
    ∃ t : ℕ, t < (X*Y*Z)^2 ∧ t^i ≡ X [MOD X^2] ∧
       t^j ≡ Y [MOD Y^2] ∧ t^r ≡ Z [MOD Z^2] := by
  have hz : 0 < Z := sum ▸ add_pos hx hy
  rw [ring_mark_iff_nat hx, ring_mark_iff_nat hy, ring_mark_iff_nat hz]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    have cxz : X.Coprime Z := by simpa [←sum] using co
    have cyz : Y.Coprime Z := by simpa [←sum, add_comm X Y] using co.symm
    have copxy : (X^2).Coprime (Y^2) := (co.pow_left _).pow_right _
    have cop : (X^2*Y^2).Coprime (Z^2) :=
      ((cxz.pow_left _).pow_right _).mul_left ((cyz.pow_left _).pow_right _)
    let u := Nat.chineseRemainder copxy a b
    let t := Nat.chineseRemainder cop u.val c
    have htx : t.val ≡ u.val [MOD X^2] := t.prop.1.of_dvd (dvd_mul_right _ _)
    have hty : t.val ≡ u.val [MOD Y^2] := t.prop.1.of_dvd (dvd_mul_left _ _)
    have lt : t.val < (X^2*Y^2)*Z^2 := Nat.chineseRemainder_lt_mul cop _ _
      (mul_ne_zero (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne')) (pow_ne_zero _ hz.ne')
    exact ⟨t, by simpa only [mul_pow] using lt,
      ((htx.trans u.prop.1).pow _).trans ha, ((hty.trans u.prop.2).pow _).trans hb,
      (t.prop.2.pow _).trans hc⟩
  · rintro ⟨t, _, htx, hty, htz⟩
    exact ⟨⟨t,htx⟩, ⟨t,hty⟩, ⟨t,htz⟩⟩

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro X Y Z hx hy co sum i j r
  exact BealLayers.LocalGlobal.joint_ray_residue hx hy co sum
