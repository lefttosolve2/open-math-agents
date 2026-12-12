import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R1.H2.lean (via LTS Wiki)
-- This step has word for word the same statement as step EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R1.H2,
-- and that step has a shorter proof on main. The proof below is that proof, with only the target name changed.

/-! Finiteness at bounded naive height follows by bounding the integral
coefficients of the reduced Weierstrass model separately. -/
open EllipticCurveRank

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2.H2 := by
  intro H
  let coeff (E : RatEllipticCurve) := (E.A,E.B)
  have hinj : Function.Injective coeff := by
    rintro ⟨a,b,_,_⟩ ⟨c,d,_,_⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  let I := Set.Icc (-(H:ℤ)) (H:ℤ)
  apply ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).preimage hinj.injOn |>.subset
  intro E hE
  change max (4*E.A.natAbs^3) (27*E.B.natAbs^2) ≤ H at hE
  obtain ⟨hA,hB⟩ := max_le_iff.mp hE
  have bound {x : ℤ} (hx : x.natAbs ≤ H) : x ∈ I := by
    have : |x| ≤ (H:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hx
    exact abs_le.mp this
  exact ⟨bound (by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) E.A.natAbs]),
    bound (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) E.B.natAbs])⟩
