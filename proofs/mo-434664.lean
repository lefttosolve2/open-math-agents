import OMAStatements.S_mo_434664
import Mathlib

open OMA.S_mo_434664

namespace OMA.P_mo_434664

theorem sum_const (n : ℕ) (a : ℚ) : finSumQ n (fun _ => a) = (n : ℚ) * a := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    rw [finSumQ, ih, Nat.cast_succ]
    ring

theorem sum_scale (n : ℕ) (a : ℚ) (f : Fin n → ℚ) :
    finSumQ n (fun i => a * f i) = a * finSumQ n f := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    simp only [finSumQ, ih, mul_add]

end OMA.P_mo_434664

open OMA.P_mo_434664

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_434664.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G mul one inv σ assoc ol or il ir smul sinv s2
    have hs : σ one = mul (σ one) (σ one) :=
      (congrArg σ (ol one)).symm.trans (smul one one)
    have sone : σ one = one := by
      symm
      calc
        one = mul (inv (σ one)) (σ one) := (il _).symm
        _ = mul (inv (σ one)) (mul (σ one) (σ one)) := congrArg (mul (inv (σ one))) hs
        _ = σ one := by rw [← assoc, il, ol]
    have ione : inv one = one := (or (inv one)).symm.trans (il one)
    have base (h : G) : geoSym mul inv σ one h = σ h := by
      simp only [geoSym, ione, ol]
    refine ⟨base, ?_, ?_, ?_, ?_⟩
    · intro g
      rw [geoSym, il, sone, or]
    · intro g h
      simp only [geoSym, ← assoc, il, ir, ol, s2]
    · intro g h
      rw [base]
      simp only [geoSym, smul, sinv, s2, assoc]
    · intro g g' h
      simp only [geoSym, smul, sinv, s2, assoc]
  · intro G H mulG mulH π q d Kbar Klift barPhi hq hd hmul hlift x y
    simp only [hmul, hlift, sum_const, sum_scale, Nat.cast_mul]
    have hq' : (q : ℚ) ≠ 0 := by positivity
    have hd' : (d : ℚ) ≠ 0 := by positivity
    field_simp
  · decide +kernel
