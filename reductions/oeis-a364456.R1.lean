import OMAStatements.S_oeis_a364456

-- Reduction oeis-a364456.R1 of A364456: Lexicographically earliest sequence of distinct primes such that a(1)*a(2)*...*a(n-1) - a(n) is prime for n>=1 with a(1)=5.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: the second conjecture (f(n) - a(n) is the largest prime below f(n) - 1) follows
-- from H1 and the growth bound H2. H1 makes every term well defined (if some greedy step had no
-- candidate, all later terms would be 0 and only finitely many primes could occur). For a prime
-- q with f(n) - a(n) < q < f(n) - 1 put d = f(n) - q, so 2 <= d < a(n): a prime d contradicts the
-- minimality of a(n) (or forces f(n) = 10); a composite d coprime to f(n) has least prime factor
-- l unused, so d >= l^2 >= a(n) by H2; a composite d sharing a factor with f(n) forces q | f(n),
-- hence 3d >= 2 f(n), and Bertrand's postulate together with a(1..4) = 5, 2, 3, 7 gives an unused
-- prime r with 3 r^2 <= 2 f(n), so d >= r^2 >= a(n) by H2.

namespace OMA.R_oeis_a364456_R1

open Finset OMA.S_oeis_a364456

theorem terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

theorem terms_getD_stable (k : ℕ) : ∀ m, ∀ i ≤ k, (terms (k + m)).getD i 0 = (terms k).getD i 0 := by
  intro m
  induction m with
  | zero => intro i _; rfl
  | succ m ih =>
    intro i hi
    rw [← add_assoc, terms, List.getD_append _ _ _ _ (by rw [terms_length]; omega)]
    exact ih i hi

theorem getD_eq_a (k i : ℕ) (hi : i ≤ k) : (terms k).getD i 0 = a (i + 1) := by
  unfold a
  simp only [Nat.add_sub_cancel]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h1 := terms_getD_stable i m i le_rfl
  have h2 := terms_getD_stable i 1 i le_rfl
  rw [h1, h2]

theorem terms_eq (k : ℕ) : terms k = (List.range (k + 1)).map (fun i => a (i + 1)) := by
  apply List.ext_getElem
  · simp [terms_length]
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range, ← getD_eq_a k i (by rw [terms_length] at h1; omega)]
    rw [List.getD_eq_getElem]

theorem a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := by
  rw [← getD_eq_a (k + 1) (k + 1) le_rfl, terms,
    List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

theorem prod_terms (k : ℕ) : (terms k).prod = f (k + 2) := by
  rw [terms_eq, f]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih,
      show k + 1 + 2 = (k + 2) + 1 by omega, Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 2)]
    simp

theorem mem_terms (k p : ℕ) : p ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i < k + 2 ∧ a i = p := by
  rw [terms_eq, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨i - 1, List.mem_range.2 (by omega), by congr 1; omega⟩


theorem sInf_eq_of {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hlt : ∀ p < v, p ∉ S) : sInf S = v :=
  le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ fun p hp => not_lt.1 fun h => hlt p h hp)

theorem a_one : a 1 = 5 := by simp [a, terms]

theorem next0 : next [5] = 2 := by
  unfold next
  apply sInf_eq_of
  · exact ⟨Nat.prime_two, by simp, by norm_num⟩
  · rintro p hp ⟨h1, _, _⟩
    interval_cases p <;> norm_num at h1

theorem terms1 : terms 1 = [5, 2] := by simp [terms, next0]

theorem next1 : next [5, 2] = 3 := by
  unfold next
  apply sInf_eq_of
  · exact ⟨Nat.prime_three, by simp, by norm_num⟩
  · rintro p hp ⟨h1, h2, _⟩
    interval_cases p
    · norm_num at h1
    · norm_num at h1
    · simp at h2

theorem terms2 : terms 2 = [5, 2, 3] := by
  rw [terms, terms1, next1]; rfl

theorem next2 : next [5, 2, 3] = 7 := by
  unfold next
  apply sInf_eq_of
  · exact ⟨by norm_num, by simp, by norm_num⟩
  · rintro p hp ⟨h1, h2, _⟩
    interval_cases p <;> first | (norm_num at h1; done) | (simp at h2; done)

theorem a2 : a 2 = 2 := by rw [a_succ_succ 0]; simp [terms, next0]

theorem a3 : a 3 = 3 := by rw [a_succ_succ 1, terms1, next1]

theorem a4 : a 4 = 7 := by rw [a_succ_succ 2, terms2, next2]

theorem a_eq_zero_of (k : ℕ) (h : next (terms k) = 0) : ∀ m, k + 2 ≤ m → a m = 0 := by
  intro m hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rcases j with _ | j
  · simpa [a_succ_succ] using h
  · rw [show k + 2 + (j + 1) = (k + j + 1) + 2 by omega, a_succ_succ]
    have hf : (terms (k + j + 1)).prod = 0 := by
      rw [prod_terms]; unfold f
      apply Finset.prod_eq_zero (i := k + 2) (by simp only [Finset.mem_Ico]; omega)
      rw [a_succ_succ, h]
    unfold next
    rw [hf]
    convert Nat.sInf_empty
    ext p
    simp only [Set.mem_setOf_eq, Nat.zero_sub, Set.mem_empty_iff_false, iff_false]
    exact fun h => Nat.not_prime_zero h.2.2

theorem next_mem (H1 : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p) (k : ℕ) :
    next (terms k) ∈ {p : ℕ | p.Prime ∧ p ∉ terms k ∧ ((terms k).prod - p).Prime} := by
  apply Nat.sInf_mem
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h0 : next (terms k) = 0 := by unfold next; rw [hne]; exact Nat.sInf_empty
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((∑ i ∈ Finset.range (k + 2), a i) + 1)
  obtain ⟨n, hn1, hn2⟩ := H1 p hp2
  by_cases hn : k + 2 ≤ n
  · rw [a_eq_zero_of k h0 n hn] at hn2
    exact hp2.ne_zero hn2.symm
  · have : a n ≤ ∑ i ∈ Finset.range (k + 2), a i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    omega

theorem coprime_thirty {p : ℕ} (hp : p.Prime) (h6 : 6 ≤ p) : Nat.Coprime 30 p := by
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd hp).2
  intro hd
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases p <;> (revert hp hd; norm_num)

theorem big (k : ℕ) (hk : 3 ≤ k) (hF : 0 < (terms k).prod) :
    ∃ r, r.Prime ∧ r ∉ terms k ∧ 3 * r ^ 2 ≤ 2 * (terms k).prod := by
  classical
  have hex : ∃ r, r.Prime ∧ r ∉ terms k := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes ((terms k).sum + 1)
    refine ⟨p, hp2, fun hm => ?_⟩
    have := List.le_sum_of_mem hm
    omega
  obtain ⟨r, ⟨hP, hN⟩, hmin⟩ : ∃ r, (r.Prime ∧ r ∉ terms k) ∧
      ∀ p, p.Prime → p < r → p ∈ terms k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun p hp hpr => by
      by_contra h; exact Nat.find_min hex hpr ⟨hp, h⟩⟩
  refine ⟨r, hP, hN, ?_⟩
  have hmem : ∀ i, 1 ≤ i → i < k + 2 → a i ∈ terms k :=
    fun i h1 h2 => (mem_terms k _).2 ⟨i, h1, h2, rfl⟩
  have h5 : 5 ∈ terms k := a_one ▸ hmem 1 le_rfl (by omega)
  have h2 : 2 ∈ terms k := a2 ▸ hmem 2 (by omega) (by omega)
  have h3 : 3 ∈ terms k := a3 ▸ hmem 3 (by omega) (by omega)
  have h7 : 7 ∈ terms k := a4 ▸ hmem 4 (by omega) (by omega)
  have hr11 : 11 ≤ r := by
    by_contra h
    push_neg at h
    interval_cases r
    all_goals first
      | (norm_num at hP; done)
      | (exact absurd h2 hN)
      | (exact absurd h3 hN)
      | (exact absurd h5 hN)
      | (exact absurd h7 hN)
  set F := (terms k).prod with hFdef
  have d2 : 2 ∣ F := List.dvd_prod h2
  have d3 : 3 ∣ F := List.dvd_prod h3
  have d5 : 5 ∣ F := List.dvd_prod h5
  have d7 : 7 ∣ F := List.dvd_prod h7
  have d30 : 30 ∣ F :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 6 5)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) d2 d3) d5
  have d210 : 210 ∣ F := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 30 7) d30 d7
  rcases (show r ≤ 20 ∨ 21 ≤ r by omega) with hr | hr
  · rcases (show r = 11 ∨ 12 ≤ r by omega) with h11 | h12
    · subst h11
      have := Nat.le_of_dvd hF d210
      omega
    · have d11 : 11 ∣ F := List.dvd_prod (hmin 11 (by norm_num) (by omega))
      have d2310 : 2310 ∣ F :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 210 11) d210 d11
      have := Nat.le_of_dvd hF d2310
      have : r ^ 2 ≤ 400 := by nlinarith
      omega
  · obtain ⟨p1, hp1, hm1, hp1le⟩ := Nat.exists_prime_lt_and_le_two_mul ((r - 1) / 2) (by omega)
    obtain ⟨p2, hp2, hm2, hp2le⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((r - 1) / 2 / 2) (by omega)
    have e1 : r ≤ 2 * p1 := by omega
    have e2 : r ≤ 4 * p2 := by omega
    have d1 : p1 ∣ F := List.dvd_prod (hmin p1 hp1 (by omega))
    have d2' : p2 ∣ F := List.dvd_prod (hmin p2 hp2 (by omega))
    have hne : p2 ≠ p1 := by omega
    have c1 : Nat.Coprime (30 * p2) p1 :=
      Nat.Coprime.mul (coprime_thirty hp1 (by omega)) ((Nat.coprime_primes hp2 hp1).2 hne)
    have dall : 30 * p2 * p1 ∣ F :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd c1
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_thirty hp2 (by omega)) d30 d2') d1
    have hle := Nat.le_of_dvd hF dall
    have hrr : r * r ≤ 2 * p1 * (4 * p2) := Nat.mul_le_mul e1 e2
    nlinarith

/-- Every prime occurs in A364456 (first conjecture of the entry). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- Growth bound: a(n) is at most the square of every prime not among a(1), ..., a(n-1). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ, r.Prime → (∀ i, 1 ≤ i → i < n → a i ≠ r) → a n ≤ r ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364456.main := by
  intro h1 h2
  refine ⟨h1, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hm := next_mem h1 k
  have hmin : ∀ p, p.Prime → p ∉ terms k → (f (k + 2) - p).Prime → a (k + 2) ≤ p :=
    fun p hp1 hp2 hp3 => by
      rw [a_succ_succ]
      exact Nat.sInf_le (show p ∈ {p : ℕ | p.Prime ∧ p ∉ terms k ∧ ((terms k).prod - p).Prime}
        from ⟨hp1, hp2, by rwa [prod_terms]⟩)
  rw [← a_succ_succ, prod_terms] at hm
  obtain ⟨hA, hAn, hFA⟩ := hm
  have hdvdF : ∀ p ∈ terms k, p ∣ f (k + 2) := fun p hp => prod_terms k ▸ List.dvd_prod hp
  have hunused : ∀ r, r ∉ terms k → ∀ i, 1 ≤ i → i < k + 2 → a i ≠ r :=
    fun r hr i hi1 hi2 he => hr ((mem_terms k r).2 ⟨i, hi1, hi2, he⟩)
  generalize hAdef : a (k + 2) = A at *
  generalize hFdef : f (k + 2) = F at *
  have hA2 := hA.two_le
  have hFA2 := hFA.two_le
  refine ⟨⟨hFA, by omega⟩, ?_⟩
  rintro q ⟨hq, hqF⟩
  by_contra hlt
  push_neg at hlt
  have hd2 : 2 ≤ F - q := by omega
  have hdA : F - q < A := by omega
  have hFd : F - (F - q) = q := by omega
  by_cases hdp : (F - q).Prime
  · by_cases hdt : (F - q) ∈ terms k
    · have h1' : (F - q) ∣ q := by
        have := Nat.dvd_sub (hdvdF _ hdt) (dvd_refl (F - q)); rwa [hFd] at this
      have hdq : F - q = q := (Nat.prime_dvd_prime_iff_eq hdp hq).1 h1'
      have h5 : 5 ∣ F := hdvdF 5 ((mem_terms k 5).2 ⟨1, le_rfl, by omega, a_one⟩)
      have hF2 : F = 2 * q := by omega
      have hd5 : q = 5 := by
        rw [hF2] at h5
        rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).1 h5 with h | h
        · norm_num at h
        · exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 h).symm
      have h3t : 3 ∉ terms k := fun h3 => by
        have := hdvdF 3 h3; rw [hF2, hd5] at this; norm_num at this
      have := hmin 3 Nat.prime_three h3t (by rw [hF2, hd5]; norm_num)
      omega
    · have := hmin _ hdp hdt (by rw [hFd]; exact hq)
      omega
  · have hl := Nat.minFac_prime (show F - q ≠ 1 by omega)
    have hlsq := Nat.minFac_sq_le_self (by omega : 0 < F - q) hdp
    by_cases hlt' : (F - q).minFac ∈ terms k
    · have hlq : (F - q).minFac ∣ q := by
        have := Nat.dvd_sub (hdvdF _ hlt') (Nat.minFac_dvd (F - q)); rwa [hFd] at this
      have hlq' : (F - q).minFac = q := (Nat.prime_dvd_prime_iff_eq hl hq).1 hlq
      have hqF' : q ∣ F := hlq' ▸ hdvdF _ hlt'
      obtain ⟨m, hm⟩ := hqF'
      have hm3 : 3 ≤ m := by
        rcases m with _ | _ | _ | m
        · simp at hm; omega
        · simp at hm; omega
        · exfalso; apply hdp
          rw [hm, show q * (0 + 1 + 1) - q = q by ring_nf; omega]
          exact hq
        · omega
      have h3d : 2 * F ≤ 3 * (F - q) := by
        have : q * 3 ≤ q * m := Nat.mul_le_mul_left q hm3
        rw [hm]
        have : q ≤ q * m := by nlinarith
        zify [this]
        push_cast
        nlinarith
      rcases (show k ≤ 2 ∨ 3 ≤ k by omega) with hk | hk
      · interval_cases k
        · rw [← prod_terms] at hFdef
          simp [terms] at hFdef
          rw [a2] at hAdef
          omega
        · rw [← prod_terms, terms1] at hFdef
          simp at hFdef
          rw [a3] at hAdef
          subst hFdef hAdef
          interval_cases q; norm_num at hq
        · rw [← prod_terms, terms2] at hFdef
          simp at hFdef
          rw [a4] at hAdef
          subst hFdef hAdef
          interval_cases q <;> norm_num at hq
      · obtain ⟨r, hr, hrt, hrF⟩ := big k hk (by rw [prod_terms, hFdef]; omega)
        have := h2 (k + 2) (by omega) r hr (hunused r hrt)
        rw [hAdef] at this
        rw [prod_terms, hFdef] at hrF
        omega
    · have := h2 (k + 2) (by omega) _ hl (hunused _ hlt')
      rw [hAdef] at this
      omega

end OMA.R_oeis_a364456_R1
