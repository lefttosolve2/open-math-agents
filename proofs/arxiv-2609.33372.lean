import OMAStatements.S_arxiv_2609_33372

namespace OMA.X_arxiv_2609_33372

theorem rec2 (r s c : ℝ) (u z m : ℕ → ℝ)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k) :
    ∀ k, m (k + 2) = (r + s) * m (k + 1) - r * s * m k + c * u k := by
  intro k
  rw [hm (k + 1), hz k]
  have := hm k
  linear_combination (-r) * this

theorem swap (r s c : ℝ) (u z m z' m' : ℕ → ℝ) (hz0 : z 0 = 0) (hm0 : m 0 = 0)
    (hz0' : z' 0 = 0) (hm0' : m' 0 = 0)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k)
    (hz' : ∀ k, z' (k + 1) = s * z' k + u k) (hm' : ∀ k, m' (k + 1) = r * m' k + c * z' k) :
    ∀ k, m' k = m k := by
  have R := rec2 r s c u z m hz hm
  have R' := rec2 s r c u z' m' hz' hm'
  have key : ∀ k, m' k = m k ∧ m' (k + 1) = m (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [hm0, hm0'], ?_⟩
      rw [hm 0, hm' 0, hm0, hm0', hz0, hz0']
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [R' k, R k, ih.1, ih.2]
      ring
  exact fun k => (key k).1

end OMA.X_arxiv_2609_33372

open OMA.X_arxiv_2609_33372 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372.main := by
  refine ⟨fun r s c u z m _ _ hz hm => rec2 r s c u z m hz hm,
    fun r s c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm' =>
      swap r s c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm', ?_⟩
  intro c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
  apply swap (2 / 10) (4 / 10) c u z m z' m' hz0 hm0 hz0' hm0'
  · intro k; rw [hz k]; norm_num
  · intro k; rw [hm k]; norm_num
  · intro k; rw [hz' k]; norm_num
  · intro k; rw [hm' k]; norm_num
