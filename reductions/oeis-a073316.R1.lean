import OMAStatements.S_oeis_a073316

-- Reduction oeis-a073316.R1 of A073316: a(n) = Max d(j), j=1..n-1, where d(j) is the smallest positive number such that 2j+d(j) and 2n+d(j) are both prime. A generalizati
-- Credit: @hafidh561
--
-- The finite range n <= 250 is verified inside Lean by kernel computation: a
-- trial-division primality test (pr) and a bounded search (find) are evaluated
-- by `decide`.  The residual conjecture for n > 250 is split by the parity of n.
-- This is a reduction, not a proof: the two hypotheses below remain open.

namespace OMA.R_oeis_a073316_R1

private def pr (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range 36).all
    (fun k => decide ((k + 2) * (k + 2) ≤ m → m % (k + 2) ≠ 0))

private lemma pr_sound {m : ℕ} (hm : m < 1369) (h : pr m = true) : m.Prime := by
  rw [pr, Bool.and_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  have hm2 : 2 ≤ m := of_decide_eq_true h2
  by_contra hnp
  have hm0 : 0 < m := by omega
  obtain ⟨p, hpP, hpdvd, hpsq⟩ : ∃ p, p.Prime ∧ p ∣ m ∧ p ^ 2 ≤ m :=
    ⟨Nat.minFac m, Nat.minFac_prime (by omega), Nat.minFac_dvd m, Nat.minFac_sq_le_self hm0 hnp⟩
  have hp37 : p ≤ 37 := by
    have h1 : p ^ 2 ≤ 1368 := by omega
    nlinarith [hpP.two_le]
  have hp2 : 2 ≤ p := hpP.two_le
  have hk : p - 2 < 36 := by omega
  have hpk : p - 2 + 2 = p := by omega
  have h := List.all_eq_true.mp hall (p - 2) (List.mem_range.mpr hk)
  have h3 : m % p ≠ 0 := by
    have h4 := of_decide_eq_true h
    rw [hpk] at h4
    exact h4 (by simpa [pow_two] using hpsq)
  exact h3 (Nat.dvd_iff_mod_eq_zero.mp hpdvd)

private def find (n j : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d => (pr (2 * j + d) && pr (2 * n + d)) || find n j k (d + 1)

private lemma find_spec {n j k d : ℕ} (h : find n j k d = true) :
    ∃ e, d ≤ e ∧ e < d + k ∧ pr (2 * j + e) = true ∧ pr (2 * n + e) = true := by
  induction k generalizing d with
  | zero => simp [find] at h
  | succ k ih =>
    have step : find n j (k + 1) d =
        ((pr (2 * j + d) && pr (2 * n + d)) || find n j k (d + 1)) := rfl
    rw [step] at h
    have h' : (pr (2 * j + d) && pr (2 * n + d)) = true ∨ find n j k (d + 1) = true := by
      simpa using h
    rcases h' with hc | hr
    · have hc' : pr (2 * j + d) = true ∧ pr (2 * n + d) = true := by simpa using hc
      exact ⟨d, le_rfl, by omega, hc'.1, hc'.2⟩
    · obtain ⟨e, he1, he2, hp1, hp2⟩ := ih hr
      exact ⟨e, by omega, by omega, hp1, hp2⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 4000000 in
private lemma check :
    (List.range 249).all (fun t =>
      (List.range (t + 1)).all (fun s =>
        find (t + 2) (s + 1) (2 * (t + 2) - 1) 1)) = true := by
  decide
end

private lemma check_spec {n j : ℕ} (hn2 : 2 ≤ n) (hnN : n ≤ 250) (hj1 : 1 ≤ j) (hjn : j < n) :
    ∃ d, 0 < d ∧ d < 2 * n ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime := by
  have hmemn : n - 2 ∈ List.range 249 := by
    rw [List.mem_range]; omega
  have h1 := List.all_eq_true.mp check (n - 2) hmemn
  have hmemj : j - 1 ∈ List.range (n - 2 + 1) := by
    rw [List.mem_range]; omega
  have h2 := List.all_eq_true.mp h1 (j - 1) hmemj
  have hn' : n - 2 + 2 = n := by omega
  have hj' : j - 1 + 1 = j := by omega
  rw [hn', hj'] at h2
  obtain ⟨e, he1, he2, hp1, hp2⟩ := find_spec h2
  have h4n : 4 * n ≤ 1000 := by omega
  exact ⟨e, by omega, by omega, pr_sound (by omega) hp1, pr_sound (by omega) hp2⟩

/-- The finite range 2 <= n <= 250 is already verified in this file; this is the
even part of the remaining conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 250 < n → Even n → ∀ j : ℕ, 1 ≤ j → j < n →
    ∃ d : ℕ, 0 < d ∧ d < 2 * n ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime

/-- The finite range 2 <= n <= 250 is already verified in this file; this is the
odd part of the remaining conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 250 < n → Odd n → ∀ j : ℕ, 1 ≤ j → j < n →
    ∃ d : ℕ, 0 < d ∧ d < 2 * n ∧ (2 * j + d).Prime ∧ (2 * n + d).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073316.main := by
  intro h1 h2 n hn2 j hj1 hjn
  by_cases hnN : n ≤ 250
  · exact check_spec hn2 hnN hj1 hjn
  · have hn : 250 < n := by omega
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n hn he j hj1 hjn
    · exact h2 n hn ho j hj1 hjn

end OMA.R_oeis_a073316_R1
