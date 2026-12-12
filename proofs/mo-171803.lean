import OMAStatements.S_mo_171803
import Mathlib

open OMA.S_mo_171803

private lemma bound_of_sq_lt_one (t : ℝ) (ht : t ^ 2 < 1) : -1 < t ∧ t < 1 := by
  constructor
  · by_contra! h
    have hmul := mul_nonneg (show 0 ≤ -1 - t by linarith)
      (show 0 ≤ 1 - t by linarith)
    nlinarith
  · by_contra! h
    have hmul := mul_nonneg (show 0 ≤ t - 1 by linarith)
      (show 0 ≤ t + 1 by linarith)
    nlinarith

private lemma cone_coord_bound (i j : Fin 3) (b : Bool) (x : Point)
    (h : cone i b x) : -1 < x j ∧ x j < 1 := by
  rcases h with ⟨hpos, hlt, hsum⟩
  have hheight : (height i b x)^2 < 1 := by
    nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
  by_cases hij : j = i
  · subst j
    have heq : (x i)^2 = (height i b x)^2 := by
      cases b <;> simp [height]
    exact bound_of_sq_lt_one (x i) (by linarith)
  · have hmem : j ∈ (Finset.univ : Finset (Fin 3)).erase i := by simp [hij]
    have hle : (x j)^2 ≤ ∑ k ∈ Finset.univ.erase i, (x k)^2 :=
      Finset.single_le_sum (fun k hk => sq_nonneg (x k)) hmem
    exact bound_of_sq_lt_one (x j) (by linarith)

private lemma cone_sq_dom (i j : Fin 3) (b : Bool) (x : Point)
    (h : cone i b x) (hij : j ≠ i) : (x j)^2 < (x i)^2 := by
  have hmem : j ∈ (Finset.univ : Finset (Fin 3)).erase i := by simp [hij]
  have hle : (x j)^2 ≤ ∑ k ∈ Finset.univ.erase i, (x k)^2 :=
    Finset.single_le_sum (fun k hk => sq_nonneg (x k)) hmem
  have heq : (x i)^2 = (height i b x)^2 := by
    cases b <;> simp [height]
  exact lt_of_le_of_lt hle (by simpa [heq] using h.2.2)

private lemma density :
  6 * (∫ t in (0 : ℝ)..1, Real.pi*t^2) / 8 = Real.pi / 4 := by
  rw [show (∫ t in (0 : ℝ)..1, Real.pi*t^2) =
          Real.pi * (∫ t in (0 : ℝ)..1, t^2) from
          intervalIntegral.integral_const_mul Real.pi (fun t : ℝ => t^2)]
  rw [integral_pow]
  ring
private lemma no_overlap (c d : Label) (hcd : c ≠ d) (x : Point) :
    ¬ (translated c x ∧ translated d x) := by
  intro ⟨hc, hd⟩
  rcases c with ⟨cell, ⟨i, b⟩⟩
  rcases d with ⟨cell', ⟨j, b'⟩⟩
  change cone i b (fun k => x k - 2 * (cell k : ℝ)) at hc
  change cone j b' (fun k => x k - 2 * (cell' k : ℝ)) at hd
  by_cases hcell : cell = cell'
  · subst cell'
    by_cases hij : i = j
    · subst j
      by_cases hb : b = b'
      · subst b'
        exact hcd rfl
      · have h₁ := hc.1
        have h₂ := hd.1
        cases b <;> cases b' <;> simp [height] at h₁ h₂ hb <;> linarith
    · have h₁ := cone_sq_dom i j b (fun k => x k - 2 * (cell k : ℝ)) hc (Ne.symm hij)
      have h₂ := cone_sq_dom j i b' (fun k => x k - 2 * (cell k : ℝ)) hd hij
      nlinarith
  · have hdiffer : ∃ k : Fin 3, cell k ≠ cell' k := by
      by_contra h
      push Not at h
      apply hcell
      funext k
      exact h k
    rcases hdiffer with ⟨k, hk⟩
    have h₁ := cone_coord_bound i k b (fun l => x l - 2 * (cell l : ℝ)) hc
    have h₂ := cone_coord_bound j k b' (fun l => x l - 2 * (cell' l : ℝ)) hd
    have hsep : cell k + 1 ≤ cell' k ∨ cell' k + 1 ≤ cell k := by omega
    rcases hsep with ha | hb
    · have hcast : (cell k : ℝ) + 1 ≤ (cell' k : ℝ) := by exact_mod_cast ha
      linarith
    · have hcast : (cell' k : ℝ) + 1 ≤ (cell k : ℝ) := by exact_mod_cast hb
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  constructor
  · intro c d hcd x
    exact no_overlap c d hcd x
  · exact density
