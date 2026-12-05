import OMAStatements.S_mo_297639

namespace OMA.P_mo_297639

open OMA.S_mo_297639

theorem solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r
  dsimp only
  intro hsemi
  let P : E →L[ℂ] E := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral R center r
  let S : ℝ → E →L[ℂ] E := fun t =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      circleIntegral (fun z => Complex.exp ((t : ℂ) * z) • R z) center r
  have hS0 : S 0 = P := by
    dsimp only [S, P]
    congr 1
    have hfun : (fun z : ℂ => Complex.exp (((0 : ℝ) : ℂ) * z) • R z) = R := by
      funext z
      simp
    rw [hfun]
  have hsemi' : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s) := hsemi
  refine ⟨hS0, ?_, ?_, ?_⟩
  · intro t ht x
    have hcomp : S t = P.comp (S t) := by
      have h := hsemi' 0 t le_rfl ht
      rw [zero_add, hS0] at h
      exact h
    refine ⟨S t x, ?_⟩
    exact (ContinuousLinearMap.ext_iff.mp hcomp x).symm
  · rintro x ⟨y, rfl⟩
    have hP2 : P.comp P = P := by
      have h := hsemi' 0 0 le_rfl le_rfl
      rw [add_zero, hS0] at h
      exact h.symm
    change S 0 (P y) = P y
    rw [hS0]
    exact ContinuousLinearMap.ext_iff.mp hP2 y
  · change S 0 = ContinuousLinearMap.id ℂ E ↔ Function.Surjective P
    constructor
    · intro hid x
      refine ⟨x, ?_⟩
      rw [← hS0, hid]
      rfl
    · intro hsurj
      ext x
      obtain ⟨y, rfl⟩ := hsurj x
      have hP2 : P.comp P = P := by
        have h := hsemi' 0 0 le_rfl le_rfl
        rw [add_zero, hS0] at h
        exact h.symm
      rw [hS0]
      exact ContinuousLinearMap.ext_iff.mp hP2 y

end OMA.P_mo_297639

theorem OMA.solution : type_of% @OMA.S_mo_297639.main :=
  OMA.P_mo_297639.solution
