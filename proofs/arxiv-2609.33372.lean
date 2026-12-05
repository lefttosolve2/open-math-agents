import OMAStatements.S_arxiv_2609_33372
import Mathlib

/-!
The second-order recurrence follows by substituting the two first-order recursions. It is
symmetric in r and s, and both mean sequences start with 0, 0, so they agree by induction.
The third claim is the second one with r = 0.2 and s = 0.4.
-/

private lemma rec2_aux (r s c : ℝ) (u z m : ℕ → ℝ)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k) :
    ∀ k, m (k + 2) = (r + s) * m (k + 1) - r * s * m k + c * u k := by
  intro k
  have h1 : m (k + 2) = s * m (k + 1) + c * z (k + 1) := hm (k + 1)
  have h2 := hz k
  have h3 := hm k
  linear_combination h1 + c * h2 - r * h3

private lemma swap_aux (r s c : ℝ) (u z m z' m' : ℕ → ℝ) (hz0 : z 0 = 0) (hm0 : m 0 = 0)
    (hz0' : z' 0 = 0) (hm0' : m' 0 = 0)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k)
    (hz' : ∀ k, z' (k + 1) = s * z' k + u k) (hm' : ∀ k, m' (k + 1) = r * m' k + c * z' k) :
    ∀ k, m' k = m k := by
  have h1 : m (0 + 1) = 0 := by
    rw [hm 0, hm0, hz0]
    ring
  have h1' : m' (0 + 1) = 0 := by
    rw [hm' 0, hm0', hz0']
    ring
  have key : ∀ k, m' k = m k ∧ m' (k + 1) = m (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hm0'.trans hm0.symm, h1'.trans h1.symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e1 := rec2_aux r s c u z m hz hm k
      have e2 := rec2_aux s r c u z' m' hz' hm' k
      show m' (k + 2) = m (k + 2)
      linear_combination e2 - e1 + (s + r) * ih.2 - s * r * ih.1
  exact fun k => (key k).1

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372.main := by
  refine ⟨fun r s c u z m _ _ hz hm => rec2_aux r s c u z m hz hm, swap_aux, ?_⟩
  intro c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
  refine swap_aux 0.2 0.4 c u z m z' m' hz0 hm0 hz0' hm0' ?_ ?_ ?_ ?_
  · intro k
    linear_combination hz k
  · intro k
    linear_combination hm k
  · intro k
    linear_combination hz' k
  · intro k
    linear_combination hm' k
