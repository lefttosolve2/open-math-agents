import OMAStatements.S_arxiv_2609_33372

private lemma rec2 (r s c : ℝ) (u z m : ℕ → ℝ)
    (hz : ∀ k, z (k + 1) = r * z k + u k)
    (hm : ∀ k, m (k + 1) = s * m k + c * z k) (k : ℕ) :
    m (k + 2) = (r + s) * m (k + 1) - r * s * m k + c * u k := by
  have h1 := hm (k + 1)
  have h2 := hz k
  have h3 := hm k
  linear_combination h1 + c * h2 - r * h3

private lemma swap_eq (r s c : ℝ) (u z m z' m' : ℕ → ℝ)
    (hz0 : z 0 = 0) (hm0 : m 0 = 0) (hz0' : z' 0 = 0) (hm0' : m' 0 = 0)
    (hz : ∀ k, z (k + 1) = r * z k + u k) (hm : ∀ k, m (k + 1) = s * m k + c * z k)
    (hz' : ∀ k, z' (k + 1) = s * z' k + u k) (hm' : ∀ k, m' (k + 1) = r * m' k + c * z' k) :
    ∀ k, m' k = m k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [hm0', hm0]
    | 1 => rw [hm' 0, hm 0, hm0', hm0, hz0', hz0]; ring
    | k + 2 =>
      rw [rec2 s r c u z' m' hz' hm' k, rec2 r s c u z m hz hm k,
        ih (k + 1) (by omega), ih k (by omega)]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372.main := by
  refine ⟨fun r s c u z m _ _ hz hm k => rec2 r s c u z m hz hm k, swap_eq, ?_⟩
  intro c u z m z' m' hz0 hm0 hz0' hm0' hz hm hz' hm'
  refine swap_eq (0.2 : ℝ) (0.4 : ℝ) c u z m z' m' hz0 hm0 hz0' hm0' ?_ ?_ ?_ ?_
  · intro k; rw [hz k]; ring
  · intro k; rw [hm k]; ring
  · intro k; rw [hz' k]; ring
  · intro k; rw [hm' k]; ring
