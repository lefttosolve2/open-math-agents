import OMAStatements.S_mo_355256
import Mathlib

/-!
Proof of mo-355256:
Direct differentiation and boundary evaluation of `x ↦ sin (k * x)` and `x ↦ cos (k * x)`
for `k = π / L`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL
  dsimp only
  set k : ℝ := Real.pi / L
  have hu' : deriv (fun x => Real.sin (k * x)) = fun x => k * Real.cos (k * x) := by
    funext x
    have hk : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    exact ((Real.hasDerivAt_sin (k * x)).comp x hk).deriv.trans (mul_comm _ _)
  have hv' : deriv (fun x => Real.cos (k * x)) = fun x => -k * Real.sin (k * x) := by
    funext x
    have hk : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    exact ((Real.hasDerivAt_cos (k * x)).comp x hk).deriv.trans (by ring)
  have hkL : k * L = Real.pi := div_mul_cancel₀ Real.pi hL.ne'
  have hkL2 : k * (L / 2) = Real.pi / 2 := by
    calc k * (L / 2) = (k * L) / 2 := by ring
      _ = Real.pi / 2 := by rw [hkL]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [hkL]
  · simp [hkL2]
  · rw [hv']; simp
  · rw [hv']; simp [hkL]
  · simp
  · intro x
    rw [hu']
    have hk : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h := ((Real.hasDerivAt_cos (k * x)).comp x hk).const_mul k
    exact h.deriv.trans (by ring)
  · intro x
    rw [hv']
    have hk : HasDerivAt (fun t : ℝ => k * t) k x := by
      simpa using (hasDerivAt_id x).const_mul k
    have h := ((Real.hasDerivAt_sin (k * x)).comp x hk).const_mul (-k)
    exact h.deriv.trans (by ring)
