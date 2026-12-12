import OMAStatements.S_oeis_a209253

-- Reduction of Zhi-Wei Sun's A209253 conjecture, formalized by @JeremyDevs.
-- Once the witnesses using p = 3 or q = 2 have been tested, every remaining
-- Sophie Germain prime is 5 modulo 6. A practical summand that is 2 modulo 4
-- must be divisible by 3, which leaves only one prime class modulo 12 when
-- the index is not divisible by 3.

namespace OMA.R_oeis_a209253_R1

open OMA.S_oeis_a209253

private theorem positive_iff_pair (n : ℕ) : 0 < a n ↔ ∃ p q : ℕ, P n p q := by
  have hfin : ({t : ℕ × ℕ | P n t.1 t.2} : Set (ℕ × ℕ)).Finite := by
    refine (Set.finite_Iic ((2 * n, 2 * n) : ℕ × ℕ)).subset ?_
    intro t ht
    change P n t.1 t.2 at ht
    change t.1 ≤ 2 * n ∧ t.2 ≤ 2 * n
    have h := ht.1
    exact ⟨by omega, by omega⟩
  change 0 < ({t : ℕ × ℕ | P n t.1 t.2} : Set (ℕ × ℕ)).ncard ↔ _
  rw [Set.ncard_pos hfin]
  exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨p, q, hp⟩ => ⟨(p, q), hp⟩⟩

private theorem practical_of_finite {q : ℕ} (hq : 0 < q)
    (h : ∀ k ∈ Finset.Icc 0 (∑ d ∈ q.divisors, d),
      ∃ s ∈ q.divisors.powerset, ∑ d ∈ s, d = k) : Practical q := by
  refine ⟨hq, fun k hk => ?_⟩
  obtain ⟨s, hs, hsum⟩ := h k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)
  exact ⟨s, Finset.mem_powerset.mp hs, hsum⟩

private theorem practical_sum {q k : ℕ} (hq : Practical q) (hk : k ≤ q) :
    ∃ s : Finset ℕ, s ⊆ q.divisors ∧ ∑ d ∈ s, d = k := by
  have hmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl q, hq.1.ne'⟩
  have hle : q ≤ ∑ d ∈ q.divisors, d :=
    Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hmem
  exact hq.2 k (hk.trans hle)

private theorem summand_le {q k d : ℕ} {s : Finset ℕ}
    (hs : s ⊆ q.divisors) (hsum : (∑ e ∈ s, e) = k) (hd : d ∈ s) :
    0 < d ∧ d ≤ k ∧ d ∣ q := by
  have hle : d ≤ ∑ e ∈ s, e :=
    Finset.single_le_sum (f := fun e : ℕ => e) (fun _ _ => Nat.zero_le _) hd
  exact ⟨Nat.pos_of_mem_divisors (hs hd), hsum ▸ hle, Nat.dvd_of_mem_divisors (hs hd)⟩

private theorem practical_even {q : ℕ} (hq : Practical q) (hlarge : 1 < q) : 2 ∣ q := by
  by_contra he
  obtain ⟨s, hs, hsum⟩ := practical_sum hq hlarge
  have hsmall : s ⊆ ({1} : Finset ℕ) := by
    intro d hd
    obtain ⟨hpos, hle, hdvd⟩ := summand_le hs hsum hd
    have hne : d ≠ 2 := fun h => he (h ▸ hdvd)
    have hd1 : d = 1 := by omega
    simpa using hd1
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsmall
  norm_num [hsum] at hle

private theorem practical_three_of_not_four {q : ℕ} (hq : Practical q) (hlarge : 4 ≤ q)
    (hfour : ¬ 4 ∣ q) : 3 ∣ q := by
  by_contra hthree
  obtain ⟨s, hs, hsum⟩ := practical_sum hq hlarge
  have hsmall : s ⊆ ({1, 2} : Finset ℕ) := by
    intro d hd
    obtain ⟨hpos, hle, hdvd⟩ := summand_le hs hsum hd
    have hne3 : d ≠ 3 := fun h => hthree (h ▸ hdvd)
    have hne4 : d ≠ 4 := fun h => hfour (h ▸ hdvd)
    have hd12 : d = 1 ∨ d = 2 := by omega
    simpa using hd12
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsmall
  norm_num [hsum] at hle

private theorem sophie_residue {p : ℕ} (hp : p.Prime) (hs : (2 * p + 1).Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) : p % 6 = 5 := by
  have hodd := hp.eq_two_or_odd.resolve_left h2
  have hlarge := hp.two_le
  have hp3 : ¬ 3 ∣ p := fun h => h3 ((Nat.dvd_prime_two_le hp (by decide)).mp h).symm
  have hs3 : ¬ 3 ∣ 2 * p + 1 := by
    intro h
    have heq := (Nat.dvd_prime_two_le hs (by decide)).mp h
    omega
  have hbound := Nat.mod_lt p (by decide : 0 < 6)
  interval_cases hres : p % 6 <;> omega

private theorem residual_pair {n p q : ℕ} (hn : 3 ≤ n)
    (hthree : ¬ Practical (2 * n - 4)) (htwo : ¬ P n (2 * n - 3) 2)
    (hpair : P n p q) : p % 6 = 5 ∧ 4 ≤ q ∧ 2 ∣ q ∧ (¬ 3 ∣ n → 4 ∣ q) := by
  obtain ⟨hsum, hp, hs, hq⟩ := hpair
  have hne2 : p ≠ 2 := by
    intro he
    have hqeven := practical_even hq (by omega)
    omega
  have hne3 : p ≠ 3 := by
    intro he
    have hqeq : q = 2 * n - 4 := by omega
    exact hthree (hqeq ▸ hq)
  have hqne2 : q ≠ 2 := by
    intro he
    have hpeq : p = 2 * n - 3 := by omega
    exact htwo ⟨by omega, hpeq ▸ hp, hpeq ▸ hs, he ▸ hq⟩
  have hres := sophie_residue hp hs hne2 hne3
  have hqeven : 2 ∣ q := by omega
  have hqpos := hq.1
  have hq4 : 4 ≤ q := by omega
  refine ⟨hres, hq4, hqeven, fun hn3 => ?_⟩
  by_contra hnot
  have hq3 := practical_three_of_not_four hq hq4 hnot
  exact hn3 (by omega)

private theorem by_prime_three {n : ℕ} (hn : 3 ≤ n) (h : Practical (2 * n - 4)) :
    P n 3 (2 * n - 4) :=
  ⟨by omega, by decide, by decide, h⟩

set_option maxRecDepth 4096 in
private theorem small_coverage {n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 32) : 0 < a n := by
  have cert (p q : ℕ) (hsum : p + q + 1 = 2 * n) (hp : p.Prime)
      (hs : (2 * p + 1).Prime) (hq : 0 < q)
      (hpractical : ∀ k ∈ Finset.Icc 0 (∑ d ∈ q.divisors, d),
        ∃ s ∈ q.divisors.powerset, ∑ d ∈ s, d = k) : 0 < a n :=
    (positive_iff_pair n).mpr ⟨p, q, hsum, hp, hs, practical_of_finite hq hpractical⟩
  interval_cases n
  · refine cert 2 1 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 3 2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 5 2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 5 4 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 5 6 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 11 2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 11 4 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 11 6 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 11 8 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 5 16 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 11 12 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 23 2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 23 4 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 23 6 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 29 2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 29 4 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 29 6 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 29 8 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 23 16 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 29 12 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 41 2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 41 4 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 41 6 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 41 8 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 23 28 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 41 12 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 53 2 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 53 4 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 53 6 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 53 8 ?_ ?_ ?_ ?_ ?_ <;> decide
  · refine cert 23 40 ?_ ?_ ?_ ?_ ?_ <;> decide

/-- When the index is divisible by three, both prime conditions can be searched
in the class five modulo six and the practical summand is a multiple of six. -/
def H1 : Prop :=
  ∀ n : ℕ, 32 < n → 3 ∣ n → ¬ Practical (2 * n - 4) → ¬ P n (2 * n - 3) 2 →
    ∃ k j : ℕ, P n (6 * k + 5) (6 * j)

/-- At even indices coprime to three, the residual prime is eleven modulo twelve
and the practical summand is a multiple of four. -/
def H2 : Prop :=
  ∀ n : ℕ, 32 < n → ¬ 3 ∣ n → 2 ∣ n → ¬ Practical (2 * n - 4) → ¬ P n (2 * n - 3) 2 →
    ∃ k j : ℕ, P n (12 * k + 11) (4 * j)

/-- At odd indices coprime to three, the residual prime is five modulo twelve
and the practical summand is a multiple of four. -/
def H3 : Prop :=
  ∀ n : ℕ, 32 < n → ¬ 3 ∣ n → ¬ 2 ∣ n → ¬ Practical (2 * n - 4) → ¬ P n (2 * n - 3) 2 →
    ∃ k j : ℕ, P n (12 * k + 5) (4 * j)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a209253.main := by
  intro hdiv heven hodd n hn
  by_cases hsmall : n ≤ 32
  · exact small_coverage hn hsmall
  apply (positive_iff_pair n).mpr
  by_cases ht : Practical (2 * n - 4)
  · exact ⟨3, 2 * n - 4, by_prime_three (by omega) ht⟩
  by_cases hu : P n (2 * n - 3) 2
  · exact ⟨2 * n - 3, 2, hu⟩
  by_cases h3 : 3 ∣ n
  · obtain ⟨k, j, h⟩ := hdiv n (by omega) h3 ht hu
    exact ⟨6 * k + 5, 6 * j, h⟩
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, j, h⟩ := heven n (by omega) h3 h2 ht hu
    exact ⟨12 * k + 11, 4 * j, h⟩
  · obtain ⟨k, j, h⟩ := hodd n (by omega) h3 h2 ht hu
    exact ⟨12 * k + 5, 4 * j, h⟩

/-- Every representation at a residual index already satisfies the applicable
congruence restriction, so the three new obligations are necessary as well. -/
theorem converse (hm : type_of% @OMA.S_oeis_a209253.main) : H1 ∧ H2 ∧ H3 := by
  have hrep {n : ℕ} (hn : 32 < n) (ht : ¬ Practical (2 * n - 4)) (hu : ¬ P n (2 * n - 3) 2) :
      ∃ p q : ℕ, P n p q ∧ p % 6 = 5 ∧ 2 ∣ q ∧ (¬ 3 ∣ n → 4 ∣ q) := by
    obtain ⟨p, q, hpq⟩ := (positive_iff_pair n).mp (hm n (by omega))
    obtain ⟨hmod, _, he, hfour⟩ := residual_pair (by omega) ht hu hpq
    exact ⟨p, q, hpq, hmod, he, hfour⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn h3 ht hu
    obtain ⟨p, q, hpq, hp6, hq2, _⟩ := hrep hn ht hu
    have hsum := hpq.1
    have hp : 6 * (p / 6) + 5 = p := by omega
    have hq : 6 * (q / 6) = q := by omega
    exact ⟨p / 6, q / 6, hp.symm ▸ hq.symm ▸ hpq⟩
  · intro n hn h3 h2 ht hu
    obtain ⟨p, q, hpq, hp6, _, hqfour⟩ := hrep hn ht hu
    have hsum := hpq.1
    have hq4 := hqfour h3
    have hp : 12 * (p / 12) + 11 = p := by omega
    have hq : 4 * (q / 4) = q := by omega
    exact ⟨p / 12, q / 4, hp.symm ▸ hq.symm ▸ hpq⟩
  · intro n hn h3 h2 ht hu
    obtain ⟨p, q, hpq, hp6, _, hqfour⟩ := hrep hn ht hu
    have hsum := hpq.1
    have hq4 := hqfour h3
    have hp : 12 * (p / 12) + 5 = p := by omega
    have hq : 4 * (q / 4) = q := by omega
    exact ⟨p / 12, q / 4, hp.symm ▸ hq.symm ▸ hpq⟩

end OMA.R_oeis_a209253_R1
