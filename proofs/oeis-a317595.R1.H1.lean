import OMAReductions.R_oeis_a317595_R1

def pr (p : ℕ) : Bool := 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

theorem pr_prime {p : ℕ} (h : pr p = true) : p.Prime := by
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine Nat.prime_def_lt.2 ⟨h.1, fun m hm hd => ?_⟩
  rcases h.2 m hm with h2 | h2
  · interval_cases m <;> simp_all
  · exact absurd (Nat.mod_eq_zero_of_dvd hd) h2

theorem OMA.solution : OMA.R_oeis_a317595_R1.H1 := by
  have h : ∀ n < 301, 2 ≤ n → ∃ p < 2 * n, pr p = true ∧ pr (2 * n - p) = true := by decide +kernel
  intro n hn h2
  obtain ⟨p, hl, hp, hq⟩ := h n (by omega) h2
  exact ⟨p, 2 * n - p, pr_prime hp, pr_prime hq, by omega⟩
