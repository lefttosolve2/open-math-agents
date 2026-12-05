import OMAStatements.S_mo_297639
open OMA.S_mo_297639
open scoped Topology
namespace OMAAux_S_mo_297639

theorem main_aux : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (R : ℂ → E →L[ℂ] E) (center : ℂ) (r : ℝ),
    let P := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral R center r
    let S := fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      circleIntegral (fun z => Complex.exp ((t : ℂ) * z) • R z) center r
    (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)) →
    S 0 = P ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : E, S t x ∈ Set.range P) ∧
    (∀ x ∈ Set.range P, S 0 x = x) ∧
    (S 0 = ContinuousLinearMap.id ℂ E ↔ Function.Surjective P)  := by
  intro E _ _ _ R center r P S h
  have h0 : S 0 = P := by
    simp only [S, P, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have idem : ∀ y, S 0 (S 0 y) = S 0 y := by
    intro y
    have := DFunLike.congr_fun (h 0 0 le_rfl le_rfl) y
    rw [add_zero] at this
    exact this.symm
  refine ⟨h0, fun t ht x => ⟨S t x, ?_⟩, ?_, ?_⟩
  · have := DFunLike.congr_fun (h 0 t le_rfl ht) x
    rw [zero_add] at this
    rw [← h0]
    exact this.symm
  · rintro x ⟨y, rfl⟩
    rw [← h0]
    exact idem y
  · rw [h0]
    constructor
    · intro e x
      exact ⟨x, by rw [e]; rfl⟩
    · intro hs
      ext x
      obtain ⟨y, rfl⟩ := hs x
      have := idem y
      rw [h0] at this
      simpa using this
end OMAAux_S_mo_297639

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by exact @OMAAux_S_mo_297639.main_aux
