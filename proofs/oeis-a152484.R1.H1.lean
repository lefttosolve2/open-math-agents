import OMAReductions.R_oeis_a152484_R1

/-!
# Proof of `oeis-a152484.R1.H1`

Any semiprime `m` factors as `p * q` with `p, q` prime. When `a + b = n ≤ 33` with `a` an even
semiprime and `b` an odd semiprime, we have `a = 2 * r` (`r ≤ 16` prime) and `b = s * t`
(`s, t ≤ 11` odd primes), which is refuted for all `n ∈ {1, 3, 5, 7, 9, 11, 17, 33}` by a tiny
decidable check.
-/

-- Step oeis-a152484.R1.H1: hypothesis H1 of reduction oeis-a152484.R1
-- Credit: @shirasemory

private lemma semiprime_factors {m : ℕ} (hm : OMA.S_oeis_a152484.IsSemiprime m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  have hm0 : m ≠ 0 := by
    intro h0
    subst h0
    simp [OMA.S_oeis_a152484.IsSemiprime] at hm
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp hm
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  rw [hpq] at hprod
  simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
  exact ⟨p, q, hp, hq, hprod.symm⟩

private lemma even_semiprime_form {a : ℕ} (he : Even a) (hs : OMA.S_oeis_a152484.IsSemiprime a) :
    ∃ r : ℕ, r.Prime ∧ a = 2 * r := by
  obtain ⟨p, q, hp, hq, rfl⟩ := semiprime_factors hs
  have h2dvd : 2 ∣ p * q := even_iff_two_dvd.mp he
  rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2dvd with h2p | h2q
  · have hp2 : p = 2 := (((Nat.dvd_prime hp).mp h2p).resolve_left (by decide)).symm
    exact ⟨q, hq, by rw [hp2]⟩
  · have hq2 : q = 2 := (((Nat.dvd_prime hq).mp h2q).resolve_left (by decide)).symm
    exact ⟨p, hp, by rw [hq2, mul_comm]⟩

private lemma finite_no_sum :
    ∀ n ∈ ([1, 3, 5, 7, 9, 11, 17, 33] : List ℕ),
      n % 2 = 1 ∧
      ∀ r ∈ List.range 17, ∀ s ∈ List.range 12, ∀ t ∈ List.range 12,
        r.Prime → s.Prime → t.Prime → s % 2 = 1 → t % 2 = 1 →
        n ≠ 2 * r + s * t := by
  decide

theorem OMA.solution : OMA.R_oeis_a152484_R1.H1 := by
  intro n hn
  have hmem : n ∈ ([1, 3, 5, 7, 9, 11, 17, 33] : List ℕ) := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil,
      or_false] using hn
  have hn33 : n ≤ 33 := by
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨hodd, hno⟩ := finite_no_sum n hmem
  refine ⟨Nat.odd_iff.mpr hodd, ?_⟩
  rintro ⟨a, b, hae, has, hbo, hbs, hnab⟩
  obtain ⟨r, hrp, rfl⟩ := even_semiprime_form hae has
  obtain ⟨s, t, hsp, htp, rfl⟩ := semiprime_factors hbs
  have hso : s % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp hbo).1
  have hto : t % 2 = 1 := Nat.odd_iff.mp (Nat.odd_mul.mp hbo).2
  have hs3 : 3 ≤ s := by have := hsp.two_le; omega
  have ht3 : 3 ≤ t := by have := htp.two_le; omega
  have hr17 : r ∈ List.range 17 := List.mem_range.mpr (by omega)
  have hs12 : s ∈ List.range 12 := List.mem_range.mpr (by nlinarith)
  have ht12 : t ∈ List.range 12 := List.mem_range.mpr (by nlinarith)
  exact hno r hr17 s hs12 t ht12 hrp hsp htp hso hto hnab
