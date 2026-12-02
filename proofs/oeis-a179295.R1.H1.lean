import OMAReductions.R_oeis_a179295_R1

/-!
A finite check: every prime `p ≤ 400` has a prime `q ≤ 29` with `p + q + 1` prime,
verified at the kernel by a bounded search.
-/

private def pd (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || n % d != 0)

private lemma pd_sound {n : ℕ} (h : pd n = true) : n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [pd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne] at h
  refine ⟨h.1, fun m hm hmn hd => ?_⟩
  rcases h.2 m (List.mem_range.mpr hmn) with hlt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hd)

private lemma pd_complete {n : ℕ} (h : n.Prime) : pd n = true := by
  rw [pd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.two_le, fun d hd => ?_⟩
  rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases h2 : d < 2
  · exact Or.inl h2
  · have hdn : d < n := List.mem_range.mp hd
    exact Or.inr fun hmod =>
      (Nat.prime_def_lt'.mp h).2 d (by omega) hdn (Nat.dvd_of_mod_eq_zero hmod)

private lemma cert :
    (List.range 401).all
      (fun p => !pd p || (List.range 30).any (fun q => pd q && pd (p + q + 1))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a179295_R1.H1 := by
  intro p hp hprime
  have hc := List.all_eq_true.mp cert p (List.mem_range.mpr (by omega))
  simp only [pd_complete hprime, Bool.not_true, Bool.false_or] at hc
  obtain ⟨q, -, hq⟩ := List.any_eq_true.mp hc
  rw [Bool.and_eq_true] at hq
  exact ⟨q, pd_sound hq.1, pd_sound hq.2⟩
