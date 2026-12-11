import OMAStatements.S_oeis_a198472

-- Reduction of Zhi-Wei Sun's practical-number iteration in A198472.
-- The formal statement is credited to Sudharsan Rajendiran.
-- Starts at or above four enter the even states. The rising branch lands at
-- a practical number congruent to 6 modulo 12. A halving step decreases its
-- start unless the least pair uses 2 as its smaller summand at an even start.

namespace OMA.R_oeis_a198472_R1

open OMA.S_oeis_a198472

private def admissible (n x : ℕ) : Prop :=
  n < x ∧ x < 2 * (n + 1) ∧ IsPractical x ∧ IsPractical (2 * (n + 1) - x)

private theorem admissible_of_pair {n x y : ℕ} (hx : IsPractical x)
    (hy : IsPractical y) (hxy : y ≤ x) (hsum : x + y = 2 * (n + 1)) :
    admissible n x := by
  have hsub : 2 * (n + 1) - x = y := by omega
  exact ⟨by omega, by have := hy.1; omega, hx, hsub ▸ hy⟩

private theorem q_spec {n : ℕ} (h : ∃ x, admissible n x) : admissible n (q n) :=
  Nat.sInf_mem h

private theorem q_le {n x : ℕ} (h : admissible n x) : q n ≤ x :=
  Nat.sInf_le h

private theorem q_eq_zero {n : ℕ} (h : ¬ ∃ x, admissible n x) : q n = 0 := by
  have hempty : {x | admissible n x} = ∅ := by
    ext x
    exact iff_false_intro (fun hx => h ⟨x, hx⟩)
  change sInf {x | admissible n x} = 0
  rw [hempty, Nat.sInf_empty]

private theorem practical_of_finite (n : ℕ)
    (h : ∀ k ∈ Finset.Icc 1 n, ∃ s ∈ n.divisors.powerset, ∑ d ∈ s, d = k)
    (hn : 0 < n) : IsPractical n := by
  refine ⟨hn, fun k hk hkn => ?_⟩
  obtain ⟨s, hs, hsum⟩ := h k (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
  exact ⟨s, Finset.mem_powerset.mp hs, hsum⟩

private theorem practical_one : IsPractical 1 := practical_of_finite 1 (by decide) (by decide)
private theorem practical_two : IsPractical 2 := practical_of_finite 2 (by decide) (by decide)
private theorem practical_four : IsPractical 4 := practical_of_finite 4 (by decide) (by decide)
private theorem practical_six : IsPractical 6 := practical_of_finite 6 (by decide) (by decide)

private theorem practical_double {n : ℕ} (hp : IsPractical n) : IsPractical (2 * n) := by
  have hn := hp.1
  refine ⟨by omega, fun k _ hk => ?_⟩
  obtain ⟨s, hs, hsum⟩ : ∃ s ⊆ n.divisors, ∑ d ∈ s, d = k / 2 := by
    by_cases hz : k / 2 = 0
    · exact ⟨∅, by simp, by simp [hz]⟩
    · exact hp.2 (k / 2) (by omega) (by omega)
  let dbl : ℕ ↪ ℕ := ⟨fun d => 2 * d, by
    intro x y h
    change 2 * x = 2 * y at h
    omega⟩
  have hmap : s.map dbl ⊆ (2 * n).divisors := by
    intro i hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (hs hd)), by omega⟩
  have hmap_sum : (∑ d ∈ s.map dbl, d) = 2 * (k / 2) := by
    rw [Finset.sum_map]
    change (∑ d ∈ s, 2 * d) = 2 * (k / 2)
    rw [← Finset.mul_sum, hsum]
  by_cases he : 2 ∣ k
  · exact ⟨s.map dbl, hmap, by omega⟩
  · have hnot : 1 ∉ s.map dbl := by
      rintro hi
      obtain ⟨d, _, hd⟩ := Finset.mem_map.mp hi
      change 2 * d = 1 at hd
      omega
    have h1 : 1 ∈ (2 * n).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    exact ⟨insert 1 (s.map dbl), Finset.insert_subset_iff.mpr ⟨h1, hmap⟩,
      by rw [Finset.sum_insert hnot, hmap_sum]; omega⟩

private theorem practical_even {n : ℕ} (hn : 1 < n) (hp : IsPractical n) : 2 ∣ n := by
  by_contra h
  obtain ⟨s, hs, hsum⟩ := hp.2 2 (by decide) hn
  have hsmall : s ⊆ {1} := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors (hs hd)
    have hdpos := Nat.pos_of_mem_divisors (hs hd)
    have hdle : d ≤ ∑ i ∈ s, i :=
      Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    have hnot : d ≠ 2 := fun he => h (he ▸ hdvd)
    have hd1 : d = 1 := by omega
    simpa using hd1
  have hle : (∑ d ∈ s, d) ≤ ∑ d ∈ ({1} : Finset ℕ), d :=
    Finset.sum_le_sum_of_subset hsmall
  simp [hsum] at hle

private theorem practical_rise_residue {n : ℕ} (hn : 4 ≤ n) (hp : IsPractical n)
    (h4 : ¬ 4 ∣ n) : n % 12 = 6 := by
  have h2 := practical_even (by omega) hp
  have h3 : 3 ∣ n := by
    by_contra hnot
    obtain ⟨s, hs, hsum⟩ := hp.2 4 (by decide) hn
    have hsmall : s ⊆ {1, 2} := by
      intro d hd
      have hdvd := Nat.dvd_of_mem_divisors (hs hd)
      have hdpos := Nat.pos_of_mem_divisors (hs hd)
      have hdle : d ≤ ∑ i ∈ s, i :=
        Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
      have hd3 : d ≠ 3 := fun he => hnot (he ▸ hdvd)
      have hd4 : d ≠ 4 := fun he => h4 (he ▸ hdvd)
      have hcases : d = 1 ∨ d = 2 := by omega
      simpa using hcases
    have hle : (∑ d ∈ s, d) ≤ ∑ d ∈ ({1, 2} : Finset ℕ), d :=
      Finset.sum_le_sum_of_subset hsmall
    norm_num [hsum] at hle
  omega

private theorem q_small : q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 4 := by
  have c0 : admissible 0 1 := admissible_of_pair practical_one practical_one (by decide) rfl
  have c1 : admissible 1 2 := admissible_of_pair practical_two practical_two (by decide) rfl
  have c2 : admissible 2 4 := admissible_of_pair practical_four practical_two (by decide) rfl
  have h0 := (q_spec ⟨1, c0⟩).1
  have h1 := (q_spec ⟨2, c1⟩).1
  have h2 := q_spec ⟨4, c2⟩
  have h2low := h2.1
  have e2 := practical_even (n := q 2) (by omega) h2.2.2.1
  have l0 := q_le c0
  have l1 := q_le c1
  have l2 := q_le c2
  omega

private theorem small_trap {n : ℕ} (hn : n ≤ 2) : a n ≤ 2 := by
  obtain ⟨h0, h1, h2⟩ := q_small
  interval_cases n <;> norm_num [a, h0, h1, h2]

private theorem iterate_small (k : ℕ) {n : ℕ} (hn : n ≤ 2) : a^[k] n ≤ 2 := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact small_trap ih

private theorem step_even_ge_four {n : ℕ} (hn : 4 ≤ n) (h : admissible n (q n)) :
    4 ≤ a n ∧ 2 ∣ a n := by
  have hlo := h.1
  have he := practical_even (n := q n) (by omega) h.2.2.1
  by_cases h4 : 4 ∣ q n
  · rw [a, if_pos h4]
    omega
  · rw [a, if_neg h4]
    omega

private theorem interior_pair {n : ℕ} (hn : 4 < n)
    (h : admissible n (q n)) (hlt : q n < 2 * n) :
    ∃ u v : ℕ, 4 ≤ u ∧ 4 ≤ v ∧ IsPractical u ∧ IsPractical v ∧ u + v = 2 * (n + 1) := by
  have hqe := practical_even (n := q n) (by have := h.1; omega) h.2.2.1
  refine ⟨q n, 2 * (n + 1) - q n, (hn.trans h.1).le, by omega,
    h.2.2.1, h.2.2.2, ?_⟩
  have := h.2.1
  omega

private theorem q_lt_of_interior_pair {n u v : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v)
    (hup : IsPractical u) (hvp : IsPractical v) (hs : u + v = 2 * (n + 1)) :
    q n < 2 * n := by
  rcases le_total u v with huv | hvu
  · have hq := q_le (admissible_of_pair (n := n) hvp hup huv (by omega))
    omega
  · have hq := q_le (admissible_of_pair hup hvp hvu hs)
    omega

private theorem even_total_pair
    (hinterior : ∀ n : ℕ, 4 < n → 2 ∣ n → ∃ x y : ℕ,
      4 ≤ x ∧ 4 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * (n + 1))
    (t : ℕ) (ht : 0 < t) : ∃ x y : ℕ, IsPractical x ∧ IsPractical y ∧ x + y = 2 * t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : 2 ∣ t
    · obtain ⟨x, y, hx, hy, hxy⟩ := ih (t / 2) (by omega) (by omega)
      exact ⟨2 * x, 2 * y, practical_double hx, practical_double hy, by omega⟩
    · by_cases hsmall : t ≤ 5
      · have ht' : t = 1 ∨ t = 3 ∨ t = 5 := by omega
        rcases ht' with rfl | rfl | rfl
        · exact ⟨1, 1, practical_one, practical_one, rfl⟩
        · exact ⟨4, 2, practical_four, practical_two, rfl⟩
        · exact ⟨6, 4, practical_six, practical_four, rfl⟩
      · obtain ⟨x, y, _, _, hx, hy, hxy⟩ := hinterior (t - 1) (by omega) (by omega)
        exact ⟨x, y, hx, hy, by omega⟩

/-- At an even start above four, a practical pair exists with both terms at least four.
This rules out the halving fixed point that arises when the least pair uses two.
It also yields a practical pair for every positive even total by doubling a
pair for twice the total's odd part. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → 2 ∣ n → ∃ x y : ℕ,
    4 ≤ x ∧ 4 ≤ y ∧ IsPractical x ∧ IsPractical y ∧ x + y = 2 * (n + 1)

/-- If an even start rises to its least practical summand, in the residue class six
modulo twelve, that summand's orbit eventually falls below the original start. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 2 ∣ n → q n % 12 = 6 → ∃ j : ℕ, a^[j] (q n) < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198472.main := by
  intro hinterior hrise
  have hq (n : ℕ) : admissible n (q n) := by
    apply q_spec
    obtain ⟨x, y, hx, hy, hxy⟩ := even_total_pair hinterior (n + 1) (by omega)
    rcases le_total x y with h | h
    · exact ⟨y, admissible_of_pair hy hx h (by omega)⟩
    · exact ⟨x, admissible_of_pair hx hy h hxy⟩
  have hstep : ∀ n, 4 ≤ n → 4 ≤ a n ∧ 2 ∣ a n :=
    fun n hn => step_even_ge_four hn (hq n)
  have hclosed (k : ℕ) {n : ℕ} (hn : 4 ≤ n ∧ 2 ∣ n) :
      4 ≤ a^[k] n ∧ 2 ∣ a^[k] n := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih.1
  have heven : ∀ n, 4 ≤ n → 2 ∣ n → ∃ k, a^[k] n = 4 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn he
      obtain rfl | hn := eq_or_lt_of_le hn
      · exact ⟨0, rfl⟩
      have hdesc : ∃ k, a^[k] n < n := by
        by_cases h4 : 4 ∣ q n
        · obtain ⟨x, y, hx, hy, hxp, hyp, hxy⟩ := hinterior n hn he
          have hlt := q_lt_of_interior_pair hx hy hxp hyp hxy
          exact ⟨1, by simpa [a, h4] using (show q n / 2 < n by omega)⟩
        · have hres := practical_rise_residue (n := q n)
            (by have := (hq n).1; omega) (hq n).2.2.1 h4
          obtain ⟨k, hk⟩ := hrise n hn he hres
          exact ⟨k + 1, by simpa [Function.iterate_succ_apply, a, h4] using hk⟩
      obtain ⟨k, hk⟩ := hdesc
      obtain ⟨hklo, hke⟩ := hclosed k ⟨hn.le, he⟩
      obtain ⟨j, hj⟩ := ih (a^[k] n) hk hklo hke
      exact ⟨j + k, by simpa [Function.iterate_add_apply] using hj⟩
  intro n hn
  obtain ⟨hlo, hpar⟩ := hstep n hn
  obtain ⟨k, hk⟩ := heven (a n) hlo hpar
  exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

/-- The hypotheses are also necessary for the stated convergence conjecture. -/
theorem converse (hm : type_of% @OMA.S_oeis_a198472.main) : H1 ∧ H2 := by
  have hnonempty : ∀ n, 4 < n → ∃ x, admissible n x := by
    intro n hn
    by_contra h
    have hz := q_eq_zero h
    have ha : a n = 0 := by simp [a, hz]
    obtain ⟨k, hk⟩ := hm n hn.le
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      rw [Function.iterate_succ_apply, ha] at hk
      have hsmall := iterate_small k (n := 0) (by decide)
      omega
  constructor
  · intro n hn he
    have hq := q_spec (hnonempty n hn)
    have hqe := practical_even (n := q n) (by have := hq.1; omega) hq.2.2.1
    have hbound := hq.2.1
    apply interior_pair hn hq
    by_contra h
    have hz : q n = 2 * n := by omega
    have hd : 4 ∣ q n := by omega
    have ha : a n = n := by rw [a, if_pos hd, hz]; omega
    obtain ⟨k, hk⟩ := hm n hn.le
    have hfix (k : ℕ) : a^[k] n = n := by
      induction k with
      | zero => rfl
      | succ k ih => rwa [Function.iterate_succ_apply', ih]
    rw [hfix] at hk
    omega
  · intro n hn _ hmod
    have hn4 : ¬ 4 ∣ q n := by omega
    obtain ⟨k, hk⟩ := hm n hn.le
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      rw [Function.iterate_succ_apply, a, if_neg hn4] at hk
      exact ⟨k, hk.trans_lt hn⟩

end OMA.R_oeis_a198472_R1
