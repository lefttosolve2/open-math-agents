import OMAStatements.S_arxiv_2207_11200

open OMA.S_arxiv_2207_11200

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11200.main := by
  intro R _ _ a
  have singular (m r : ℕ) (h : Recurs a m r) : (hankel a m r).det = 0 := by
    classical
    obtain ⟨c, hc⟩ := h
    let v : Fin (r + 1) → R := Fin.lastCases (-1) c
    have kernel : (hankel a m r).mulVec v = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, hankel, Pi.zero_apply, Fin.sum_univ_castSucc,
        v, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last, mul_neg,
        mul_one]
      rw [hc (m + i.val) (by omega)]
      simp only [mul_comm, add_neg_cancel]
    by_contra hdet
    have zero := Matrix.eq_zero_of_mulVec_eq_zero hdet kernel
    have atLast := congrFun zero (Fin.last r)
    simp [v] at atLast
  refine ⟨singular, fun hn ⟨r, hr⟩ => ?_⟩
  by_cases large : 2 ≤ r
  · exact hn r large (singular 2 r hr)
  · have enlarged : Recurs a 2 2 := by
      obtain ⟨c, hc⟩ := hr
      have cases : r = 0 ∨ r = 1 := by omega
      rcases cases with rfl | rfl
      · refine ⟨fun _ => 0, fun t ht => ?_⟩
        simpa using hc (t + 2) (by omega)
      · refine ⟨![0, c 0], fun t ht => ?_⟩
        have h := hc (t + 1) (by omega)
        simpa [Fin.sum_univ_two, Nat.add_assoc] using h
    exact hn 2 le_rfl (singular 2 2 enlarged)
