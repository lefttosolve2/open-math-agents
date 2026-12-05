import OMAStatements.S_arxiv_2609_33372
import Mathlib

open OMA.S_arxiv_2609_33372

namespace OMA.P_arxiv_2609_33372

lemma elim (r s c : ℝ) (u z m : ℕ → ℝ)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k) :
    ∀ k, m (k + 2) = (r + s) * m (k + 1) - r * s * m k + c * u k := by
  intro k
  rw [hm (k + 1), hz k]
  linear_combination (-r) * hm k

lemma swap (r s c : ℝ) (u z m z' m' : ℕ → ℝ) (hz0 : z 0 = 0) (hm0 : m 0 = 0)
    (hz0' : z' 0 = 0) (hm0' : m' 0 = 0)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k)
    (hz' : ∀ k, z' (k + 1) = s * z' k + u k) (hm' : ∀ k, m' (k + 1) = r * m' k + c * z' k) :
    ∀ k, m' k = m k := by
  have e := elim r s c u z m hz hm
  have e' := elim s r c u z' m' hz' hm'
  have h : ∀ k, m' k = m k ∧ m' (k + 1) = m (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [hm0, hm0'], by rw [hm 0, hm' 0, hm0, hm0', hz0, hz0']; ring⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [e' n, e n, ih.1, ih.2]; ring
  exact fun k => (h k).1

end OMA.P_arxiv_2609_33372

open OMA.P_arxiv_2609_33372 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372.main := by
  refine ⟨fun r s c u z m _ _ hz hm => elim r s c u z m hz hm,
    fun r s c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm' =>
      swap r s c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm', ?_⟩
  intro c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
  have e1 : (-(-0.4 : ℝ)) = 1 + (-0.6 : ℝ) := by norm_num
  have e2 : (1 + (-0.8 : ℝ)) = -(-0.2 : ℝ) := by norm_num
  rw [e1] at hz'
  rw [e2] at hm'
  exact swap _ _ c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
