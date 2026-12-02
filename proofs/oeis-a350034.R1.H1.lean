import OMAReductions.R_oeis_a350034_R1

private def reachesOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | fuel + 1, n => if n == 1 then true else reachesOne fuel (OMA.S_oeis_a350034.a n)

private lemma reachesOne_sound :
    ∀ fuel n : ℕ, reachesOne fuel n = true → ∃ k : ℕ, OMA.S_oeis_a350034.a^[k] n = 1
  | 0, n, h => by
    simp only [reachesOne, beq_iff_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, n, h => by
    simp only [reachesOne] at h
    split_ifs at h with hn
    · simp only [beq_iff_eq] at hn
      exact ⟨0, hn⟩
    · obtain ⟨k, hk⟩ := reachesOne_sound fuel (OMA.S_oeis_a350034.a n) h
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

private lemma check_100 :
    (List.range 101).all (fun n => n == 0 || reachesOne 50 n) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a350034_R1.H1 := by
  intro n hn100 hn1
  have hc := List.all_eq_true.mp check_100 n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with h0 | hok
  · omega
  · exact reachesOne_sound 50 n hok
