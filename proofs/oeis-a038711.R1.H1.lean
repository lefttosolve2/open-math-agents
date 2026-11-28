import OMAReductions.R_oeis_a038711_R1

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: if m is neither 1 nor prime, q = minFac m is a prime with q^2 ≤ m. If q were below
-- p_(n+1) = nth Prime n, then q = nth Prime (count Prime q) with count Prime q < n, so q divides
-- the primorial and hence the prime primorial + m, forcing primorial + m = q ≤ q^2 ≤ m, absurd.
-- So q ≥ nth Prime n and m ≥ q^2 ≥ (nth Prime n)^2.

open OMA.S_oeis_a038711

theorem OMA.solution : OMA.R_oeis_a038711_R1.H1 := by
  intro n m hn ⟨hm1, hpr, _⟩
  by_cases h1 : m = 1
  · exact Or.inl h1
  by_cases hmp : m.Prime
  · exact Or.inr (Or.inl hmp)
  right; right
  have hq : m.minFac.Prime := Nat.minFac_prime h1
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hmp
  have hge : Nat.nth Nat.Prime n ≤ m.minFac := by
    by_contra hlt
    push Not at hlt
    have hcount : Nat.count Nat.Prime m.minFac < n := by
      by_contra hc
      push Not at hc
      have h3 : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime m.minFac) :=
        (Nat.nth_le_nth Nat.infinite_setOf_prime).mpr hc
      rw [Nat.nth_count hq] at h3
      omega
    have hdvd : m.minFac ∣ OMA.S_oeis_a038711.primorial n := by
      unfold OMA.S_oeis_a038711.primorial
      have := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime i)
        (Finset.mem_range.mpr hcount)
      rwa [Nat.nth_count hq] at this
    have hd2 : m.minFac ∣ OMA.S_oeis_a038711.primorial n + m := dvd_add hdvd (Nat.minFac_dvd m)
    rcases Nat.Prime.eq_one_or_self_of_dvd hpr _ hd2 with h | h
    · exact hq.one_lt.ne' h
    · have h2 : m.minFac * 2 ≤ m.minFac ^ 2 := by nlinarith [hq.two_le]
      omega
  calc Nat.nth Nat.Prime n ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    _ ≤ m := hsq
