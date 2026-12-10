import OMAReductions.R_oeis_a309200_R1

-- Step oeis-a309200.R1.H2: hypothesis H2 of reduction oeis-a309200.R1
-- Credit: @moopmopper
-- H2 := Set.range a = {m | 0 < m}, where a n = sInf (candidates n (used n)) is the least positive
-- divisor of catalan (n + 1) that is not among a 0, ..., a (n - 1).
-- Basic facts: used n = {a i | i < n}; every element of used n is < catalan (n + 1) (two-term
-- recurrence (k + 3) * catalan (k + 2) = (4 k + 6) * catalan (k + 1)), so catalan (n + 1) is a
-- candidate and a n is a positive divisor of catalan (n + 1) outside used n.
-- Key lemma: for m > 0 and any N there is n ≥ N with m ∣ catalan n. Take n + 2 = m ^ (m + 1) * (N + 2).
-- For a prime p ∣ m and 2 ≤ i ≤ m + 1 we have p ^ i ∣ n + 2 and p ^ i ≥ 4, hence n % p ^ i = p ^ i - 2
-- and p ^ i ≤ 2 * (n % p ^ i): by Kummer's theorem (padicValNat_choose) the central binomial
-- coefficient choose (2 n) n has p-adic valuation at least m. As p ∤ n + 1 and
-- (n + 1) * catalan n = centralBinom n, the valuation of catalan n is at least m > padicValNat p m.
-- Surjectivity onto the positive integers: by induction on m there is N such that every 0 < j ≤ m
-- is a i for some i < N. Step: choose n ≥ N with m + 1 ∣ catalan (n + 1); if m + 1 is not yet used
-- at stage n it is a candidate, so a n ≤ m + 1, while a n ≤ m is impossible (those values are used).

namespace OMA.P_oeis_a309200_R1_H2

open OMA.S_oeis_a309200

theorem catalan_pos' (n : ℕ) : 0 < catalan n := by
  rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
  · have h := succ_mul_catalan_eq_centralBinom n
    rw [h0, Nat.mul_zero] at h
    exact absurd h.symm (Nat.centralBinom_ne_zero n)
  · exact h0

theorem catalan_step (k : ℕ) : catalan (k + 1) < catalan (k + 2) := by
  have e1 : (k + 2) * catalan (k + 1) = Nat.centralBinom (k + 1) :=
    succ_mul_catalan_eq_centralBinom (k + 1)
  have e2 : (k + 3) * catalan (k + 2) = Nat.centralBinom (k + 2) :=
    succ_mul_catalan_eq_centralBinom (k + 2)
  have e3 : (k + 2) * Nat.centralBinom (k + 2)
      = 2 * (2 * (k + 1) + 1) * Nat.centralBinom (k + 1) :=
    Nat.succ_mul_centralBinom_succ (k + 1)
  have hpos := catalan_pos' (k + 1)
  have h4 : (k + 2) * ((k + 3) * catalan (k + 2))
      = (k + 2) * ((4 * k + 6) * catalan (k + 1)) := by
    rw [e2, e3, ← e1]
    ring
  have h5 : (k + 3) * catalan (k + 2) = (4 * k + 6) * catalan (k + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega) h4
  by_contra hle
  rw [not_lt] at hle
  have h6 : (k + 3) * catalan (k + 2) ≤ (k + 3) * catalan (k + 1) :=
    Nat.mul_le_mul_left _ hle
  nlinarith [h5, h6, hpos, Nat.zero_le (k * catalan (k + 1))]

theorem mem_candidates (n : ℕ) (s : Set ℕ) (x : ℕ) :
    x ∈ candidates n s ↔ 0 < x ∧ x ∣ catalan (n + 1) ∧ x ∉ s := Iff.rfl

theorem used_succ (n : ℕ) : used (n + 1) = insert (a n) (used n) := rfl

theorem mem_used (n x : ℕ) : x ∈ used n ↔ ∃ i, i < n ∧ a i = x := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [used_succ, Set.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i n with h | h
      · exact Or.inr ⟨i, h, rfl⟩
      · have hin : i = n := by omega
        exact Or.inl (by rw [hin])

theorem used_lt (n : ℕ) : ∀ x, x ∈ used n → x < catalan (n + 1) := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨i, hi, -⟩ := (mem_used 0 x).mp hx
    omega
  | succ n ih =>
    intro x hx
    have hc : catalan (n + 1) ∈ candidates n (used n) :=
      (mem_candidates _ _ _).mpr ⟨catalan_pos' _, dvd_rfl, fun h => lt_irrefl _ (ih _ h)⟩
    have ha : a n ∈ candidates n (used n) := Nat.sInf_mem ⟨_, hc⟩
    obtain ⟨-, hdvd, -⟩ := (mem_candidates _ _ _).mp ha
    rw [used_succ, Set.mem_insert_iff] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact lt_of_le_of_lt (Nat.le_of_dvd (catalan_pos' _) hdvd) (catalan_step n)
    · exact lt_trans (ih x hx) (catalan_step n)

theorem a_mem (n : ℕ) : 0 < a n ∧ a n ∣ catalan (n + 1) ∧ a n ∉ used n := by
  have hc : catalan (n + 1) ∈ candidates n (used n) :=
    (mem_candidates _ _ _).mpr ⟨catalan_pos' _, dvd_rfl, fun h => lt_irrefl _ (used_lt n _ h)⟩
  have ha : a n ∈ candidates n (used n) := Nat.sInf_mem ⟨_, hc⟩
  exact (mem_candidates _ _ _).mp ha

theorem a_le (n x : ℕ) (hx : x ∈ candidates n (used n)) : a n ≤ x := Nat.sInf_le hx

-- Kummer: if p ^ i ∣ n + 2 for all i ≤ m + 1 then p ^ m ∣ catalan n (valuation form).
theorem val_ge (p m n : ℕ) (hp : p.Prime) (hn : ∀ i, i ≤ m + 1 → p ^ i ∣ n + 2) :
    m ≤ padicValNat p (catalan n) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : 2 ≤ p := hp.two_le
  have hcb : m ≤ padicValNat p (Nat.centralBinom n) := by
    have hk : n ≤ 2 * n := by omega
    have hb : Nat.log p (2 * n) < 2 * n + m + 2 :=
      lt_of_le_of_lt (Nat.log_le_self p (2 * n)) (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose, padicValNat_choose hk hb]
    refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := Finset.Icc 2 (m + 1)) ?_)
    · rw [Nat.card_Icc]
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have e : 2 * n - n = n := by omega
      rw [e]
      have hq : 4 ≤ p ^ i := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left h2 2
          _ ≤ p ^ i := Nat.pow_le_pow_right (by omega) hi.1
      have hdvd := hn i hi.2
      have hr : (n % p ^ i + 2) % p ^ i = 0 := by
        have h0 := Nat.mod_eq_zero_of_dvd hdvd
        rwa [Nat.add_mod, Nat.mod_eq_of_lt (show 2 < p ^ i by omega)] at h0
      by_contra hlt
      have hlt' : n % p ^ i + 2 < p ^ i := by omega
      rw [Nat.mod_eq_of_lt hlt'] at hr
      exact Nat.succ_ne_zero _ hr
  have hnd : ¬ p ∣ n + 1 := by
    intro h
    have h1 : p ∣ n + 2 := by
      have h1' := hn 1 (by omega)
      rwa [pow_one] at h1'
    have h3 : p ∣ n + 2 - (n + 1) := Nat.dvd_sub h1 h
    have e : n + 2 - (n + 1) = 1 := by omega
    rw [e] at h3
    exact hp.not_dvd_one h3
  have hmul := succ_mul_catalan_eq_centralBinom n
  have hcat : catalan n ≠ 0 := (catalan_pos' n).ne'
  rw [← hmul, padicValNat.mul (show n + 1 ≠ 0 by omega) hcat,
    padicValNat.eq_zero_of_not_dvd hnd] at hcb
  omega

-- Every positive m divides catalan n for arbitrarily large n.
theorem key (m N : ℕ) (hm : 0 < m) : ∃ n, N ≤ n ∧ m ∣ catalan n := by
  have hpos : 0 < m ^ (m + 1) := pow_pos hm _
  have hle : N + 2 ≤ m ^ (m + 1) * (N + 2) := Nat.le_mul_of_pos_left _ hpos
  obtain ⟨n, hn⟩ : ∃ n, n + 2 = m ^ (m + 1) * (N + 2) :=
    ⟨m ^ (m + 1) * (N + 2) - 2, by omega⟩
  refine ⟨n, by omega, ?_⟩
  have hcat : catalan n ≠ 0 := (catalan_pos' n).ne'
  rw [← Nat.factorization_prime_le_iff_dvd hm.ne' hcat]
  intro p hp
  by_cases hpm : p ∣ m
  · have h1 : m.factorization p < m := Nat.factorization_lt p hm.ne'
    have h2 : m ≤ padicValNat p (catalan n) := by
      apply val_ge p m n hp
      intro i hi
      rw [hn]
      exact Dvd.dvd.mul_right ((pow_dvd_pow_of_dvd hpm i).trans (pow_dvd_pow m hi)) _
    rw [Nat.factorization_def (catalan n) hp]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
    exact Nat.zero_le _

theorem eventually_used (m : ℕ) : ∃ N, ∀ j, 0 < j → j ≤ m → ∃ i, i < N ∧ a i = j := by
  induction m with
  | zero => exact ⟨0, fun j h0 h1 => by omega⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨n', hn', hdvd⟩ := key (m + 1) (N + 1) (Nat.succ_pos m)
    obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
    have hnew : ∃ i, i < n + 1 ∧ a i = m + 1 := by
      by_cases hu : m + 1 ∈ used n
      · obtain ⟨i, hi, hai⟩ := (mem_used n (m + 1)).mp hu
        exact ⟨i, by omega, hai⟩
      · have hc : m + 1 ∈ candidates n (used n) :=
          (mem_candidates _ _ _).mpr ⟨Nat.succ_pos m, hdvd, hu⟩
        have hle : a n ≤ m + 1 := a_le n _ hc
        obtain ⟨hpos, -, hnot⟩ := a_mem n
        have hgt : m < a n := by
          by_contra hcon
          rw [not_lt] at hcon
          obtain ⟨i, hi, hai⟩ := hN (a n) hpos hcon
          exact hnot ((mem_used n (a n)).mpr ⟨i, by omega, hai⟩)
        exact ⟨n, Nat.lt_succ_self n, by omega⟩
    refine ⟨n + 1, fun j h0 h1 => ?_⟩
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · obtain ⟨i, hi, hai⟩ := hN j h0 (by omega)
      exact ⟨i, by omega, hai⟩
    · have hj : j = m + 1 := by omega
      rw [hj]
      exact hnew

theorem range_eq : Set.range a = {m | 0 < m} := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    exact (a_mem n).1
  · intro hm
    have hm' : 0 < m := hm
    obtain ⟨N, hN⟩ := eventually_used m
    obtain ⟨i, -, hi⟩ := hN m hm' le_rfl
    exact ⟨i, hi⟩

end OMA.P_oeis_a309200_R1_H2

theorem OMA.solution : OMA.R_oeis_a309200_R1.H2 := by
  exact OMA.P_oeis_a309200_R1_H2.range_eq
