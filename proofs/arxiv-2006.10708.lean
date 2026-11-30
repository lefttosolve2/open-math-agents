import OMAStatements.S_arxiv_2006_10708

open OMA.S_arxiv_2006_10708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10708.main := by
  intro m x hx hsym t ht0 ht1
  -- single-point formula: f (t - a) = 1[a ≤ t] - 1/2 - t + a for a in [0, 1]
  have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      f (t - a) = (if a ≤ t then (1 : ℝ) else 0) - 1 / 2 - t + a := by
    intro a ha0 ha1
    unfold f
    split_ifs with h
    · have : Int.fract (t - a) = t - a := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [this]; ring
    · rw [not_le] at h
      have : Int.fract (t - a) = t - a + 1 := by
        have h1 : Int.fract (t - a + 1) = t - a + 1 :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [← h1, Int.fract_add_one]
      rw [this]; ring
  rw [Finset.card_filter]
  push_cast
  induction m with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ,
      ih (fun i hi => hx i (by omega)) (fun k hk => hsym k (by omega))]
    have h0 := hx (2 * n) (by omega)
    have h1 := hx (2 * n + 1) (by omega)
    rw [key _ h0.1 h0.2, key _ h1.1 h1.2]
    have hs := hsym n (by omega)
    rw [hs]
    push_cast
    ring
