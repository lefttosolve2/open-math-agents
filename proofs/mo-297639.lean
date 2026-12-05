import OMAStatements.S_mo_297639
import Mathlib
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E inst1 inst2 inst3 R center r
  dsimp
  intro h
  let P : E →L[ℂ] E := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral R center r
  let S : ℝ → E →L[ℂ] E := fun t => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      circleIntegral (fun z => Complex.exp ((t : ℂ) * z) • R z) center r
  have hzero : S 0 = P := by
    dsimp [S, P]
    congr 2
    funext z
    simp
  have hleft (t : ℝ) (ht : 0 ≤ t) : S t = P.comp (S t) := by
    have q := h 0 t (by norm_num) ht
    convert q using 1 <;> simp [S, P, hzero]
  have hh : P.comp P = P := by
    have q := h 0 0 (by norm_num) (by norm_num)
    convert q.symm using 1 <;> simp [S, P, hzero]
  have hrange (t : ℝ) (ht : 0 ≤ t) (x : E) : S t x ∈ Set.range P := by
    rw [hleft t ht]
    exact ⟨S t x, rfl⟩
  have hid : ∀ x ∈ Set.range P, S 0 x = x := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    rw [hzero]
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun f : E →L[ℂ] E => f y) hh
  refine ⟨hzero, hrange, hid, ?_⟩
  constructor
  · intro heq y
    have he : P y = y := by
      rw [← hzero]
      simpa [S] using congrArg (fun f : E →L[ℂ] E => f y) heq
    exact ⟨y, he⟩
  · intro hs
    apply ContinuousLinearMap.ext
    intro x
    apply hid x
    obtain ⟨y, hy⟩ := hs x
    exact ⟨y, hy⟩
