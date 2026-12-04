import OMAStatements.S_arxiv_2310_20245

open OMA.S_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hsum, hF⟩
    choose F hFne _ hFdeg using hF
    refine ⟨d, F, hFne, fun v => ?_⟩
    simpa only [hFdeg] using hsum v
  · rintro ⟨d, F, hFne, hsum⟩
    have hdeg_le : ∀ k v, degree (incident k) (F k) v ≤ b v := by
      intro k v
      have h1 : degree (incident k) (F k) v ≤ ∑ k' : K, degree (incident k') (F k') v :=
        Finset.single_le_sum (f := fun k' : K => degree (incident k') (F k') v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h2 := hsum v
      omega
    let star : (k : K) → {v : V // inside k v = true} → Finset (Fin t) := fun k v =>
      Finset.univ.filter (fun j : Fin t => (j : ℕ) < degree (incident k) (F k) v.1)
    have hstar_card : ∀ k v, starDegree (inside k) (star k) v = degree (incident k) (F k) v := by
      intro k v
      unfold starDegree
      split_ifs with hv
      · dsimp [star]
        have hle : degree (incident k) (F k) v ≤ t := le_trans (hdeg_le k v) (bounded v)
        have hbij : (Finset.univ.filter (fun j : Fin t => (j : ℕ) < degree (incident k) (F k) v)).card =
            (Finset.range (degree (incident k) (F k) v)).card := by
          refine Finset.card_bij (fun (j : Fin t) _ => (j : ℕ)) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ heq; exact Fin.ext heq
          · intro m hm
            rw [Finset.mem_range] at hm
            refine ⟨⟨m, lt_of_lt_of_le hm hle⟩, ?_, rfl⟩
            simp [hm]
        rw [hbij, Finset.card_range]
      · symm
        unfold degree
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ hinc
        exact hv (supported k e v hinc)
    refine ⟨d, star, fun v => ?_, fun k => ⟨F k, hFne k, hdeg_le k, fun v => (hstar_card k v).symm⟩⟩
    simpa only [hstar_card] using hsum v
