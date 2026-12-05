import OMAStatements.S_mo_243472
import Mathlib
open OMA.S_mo_243472 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by
  intro h
  have hi : IsSVD (0 : Mat 1 1) 1 0 1 := by simp [IsSVD]
  obtain ⟨u,d,v,hu,hd,hv,hs,tu,td,tv⟩ := h 1 1 0 1 1 0 1 hi
  obtain ⟨a,b,ha,_⟩ := td 0 0
  have he : (fun t : ℝ => d t 0 0) =ᶠ[nhds 0] (fun t => |t|) := by
    filter_upwards [hs] with t ht
    obtain ⟨h1,h2,_,hn,h3⟩ := ht
    have e1 := congrArg (fun M : Mat 1 1 => M 0 0) h1
    have e2 := congrArg (fun M : Mat 1 1 => M 0 0) h2
    have e3 := congrArg (fun M : Mat 1 1 => M 0 0) h3
    simp [Matrix.mul_apply] at e1 e2 e3
    have h4 : |u t 0 0| = 1 := by
      have hh : u t 0 0 ^ 2 = 1 := by nlinarith
      simpa [hh] using (Real.sqrt_sq_eq_abs (u t 0 0)).symm
    have h5 : |v t 0 0| = 1 := by
      have hh : v t 0 0 ^ 2 = 1 := by nlinarith
      simpa [hh] using (Real.sqrt_sq_eq_abs (v t 0 0)).symm
    calc
      d t 0 0 = |d t 0 0| := (abs_of_nonneg (hn 0 0)).symm
      _ = |u t 0 0 * d t 0 0 * v t 0 0| := by simp [abs_mul, h4, h5]
      _ = |t| := congrArg abs e3.symm
  exact not_differentiableAt_abs_zero (he.hasDerivAt_iff.mp ha).differentiableAt
