import OMAStatements.S_arxiv_2210_11354
import Mathlib

-- Theorem 1.1 (label ample) of arXiv:2210.11354, the arithmetic of its proof. Sylvester facts by
-- induction: s_n - 1 = s_0 ... s_{n-1}, sum of (s_n - 1)/s_i = s_n - 2, s_n = 7 or 3 mod 8. Then a_{n+1}
-- is odd with 4 a_{n+1} = s_n (s_n - 1) + 2 or s_n (s_n - 3) + 4, which makes a_{n+1} prime to s_n - 1
-- and to s_n, hence to x; a_n is prime to x by (s_n - 1) a_n = (s_n - 2) x + 1 and to s_n - 1 via a_{n+1}.

namespace OMA.Proof_arxiv_2210_11354

open Finset OMA.S_arxiv_2210_11354

lemma s_succ (k : ℕ) : s (k + 1) = s k * (s k - 1) + 1 := rfl

lemma two_le_s : ∀ n, 2 ≤ s n := by
  intro n
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [s_succ]
    have h1 : 1 ≤ s n - 1 := by omega
    have := Nat.mul_le_mul ih h1
    omega

lemma seven_le_s : ∀ n, 2 ≤ n → 7 ≤ s n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [s_succ]
    have h1 : 6 ≤ s n - 1 := by omega
    have := Nat.mul_le_mul ih h1
    omega

lemma prod_s : ∀ n, ∏ i ∈ range n, s i = s n - 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, ih, s_succ, Nat.add_sub_cancel, mul_comm]

lemma dvd_s (n i : ℕ) (hi : i < n) : s i ∣ s n - 1 :=
  prod_s n ▸ dvd_prod_of_mem _ (mem_range.2 hi)

lemma sum_s : ∀ n, ∑ i ∈ range n, (s n - 1) / s i = s n - 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ]
    have hS : s (n + 1) - 1 = s n * (s n - 1) := by rw [s_succ, Nat.add_sub_cancel]
    rw [hS]
    have h1 : ∀ i ∈ range n, s n * (s n - 1) / s i = s n * ((s n - 1) / s i) :=
      fun i hi => Nat.mul_div_assoc _ (dvd_s n i (mem_range.1 hi))
    rw [sum_congr rfl h1, ← mul_sum, ih, Nat.mul_div_cancel_left _ (by have := two_le_s n; omega),
      s_succ]
    obtain ⟨t, ht⟩ : ∃ t, s n = t + 2 := ⟨s n - 2, by have := two_le_s n; omega⟩
    rw [ht]
    have e : (t + 2) * (t + 2 - 1) = (t + 2) * (t + 2 - 2) + (t + 2 - 1) + 1 := by
      simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega]; ring
    omega

lemma mod_step7 (k : ℕ) (h : s k % 8 = 7) : s (k + 1) % 8 = 3 := by
  obtain ⟨q, hq⟩ : ∃ q, s k = 8 * q + 7 := ⟨s k / 8, by omega⟩
  rw [s_succ, hq, show 8 * q + 7 - 1 = 8 * q + 6 by omega,
    show (8 * q + 7) * (8 * q + 6) + 1 = 8 * (8 * q ^ 2 + 13 * q + 5) + 3 by ring]
  omega

lemma mod_step3 (k : ℕ) (h : s k % 8 = 3) : s (k + 1) % 8 = 7 := by
  obtain ⟨q, hq⟩ : ∃ q, s k = 8 * q + 3 := ⟨s k / 8, by omega⟩
  rw [s_succ, hq, show 8 * q + 3 - 1 = 8 * q + 2 by omega,
    show (8 * q + 3) * (8 * q + 2) + 1 = 8 * (8 * q ^ 2 + 5 * q) + 7 by ring]
  omega

lemma mod8 : ∀ j, s (2 * j + 1) % 8 = 3 ∧ s (2 * j + 2) % 8 = 7 := by
  intro j
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    have h1 : s (2 * (j + 1) + 1) % 8 = 3 := mod_step7 _ ih.2
    exact ⟨h1, mod_step3 _ h1⟩

lemma key {A b q r g : ℕ} (hA : Odd A) (h : 4 * A = q * b + r) (hr : r ∣ 4) (h1 : g ∣ A)
    (h2 : g ∣ b) : g = 1 := by
  have h3 : g ∣ r :=
    (Nat.dvd_add_right (Dvd.dvd.mul_left h2 q)).1 (h ▸ Dvd.dvd.mul_left h1 4)
  have h4 : g ∣ 4 := h3.trans hr
  have hg : g % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat hA h1)
  have : g ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  interval_cases g <;> simp_all

theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    (Even n → 4 ∣ s n ^ 2 - s n + 2) ∧ (¬ Even n → 4 ∣ s n ^ 2 - 3 * s n + 4) ∧
    (∀ i < n, s i ∣ d n) ∧
    (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n ∧
    (Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + a n n +
      (s n ^ 2 - 2 * s n + 7) / 2 * a n (n + 1)) ∧
    (¬ Even n → d n = ∑ i ∈ Finset.Ico 1 n, a n i + 2 * a n n +
      (s n ^ 2 - 4 * s n + 11) / 2 * a n (n + 1)) := by
  intro n hn
  have h7 := seven_le_s n hn
  have hpos : ∀ i, 0 < s i := fun i => by have := two_le_s i; omega
  -- parity data
  have hpar : (Even n → s n % 8 = 7) ∧ (¬ Even n → s n % 8 = 3) := by
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
      rw [show n = 2 * j + 2 by omega]; exact (mod8 j).2
    · intro he
      obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 he
      rw [hj]; exact (mod8 j).1
  have hnA : n ≠ n + 1 := by omega
  have ha_n : a n n = an n := by simp [a]
  have ha_t : a n (n + 1) = top n := by simp [a]
  have hai : ∀ i < n, a n i = (s n - 1) / s i * x n := by
    intro i hi
    simp only [a, if_pos hi, d]
    rw [Nat.div_mul_right_comm (dvd_s n i hi)]
  have hsum : ∑ i ∈ range n, a n i = (s n - 2) * x n := by
    rw [sum_congr rfl (fun i hi => hai i (mem_range.1 hi)), ← sum_mul, sum_s]
  have hdvd : ∀ i < n, s i ∣ d n := fun i hi => Dvd.dvd.mul_right (dvd_s n i hi) _
  -- the odd number A = top n
  have hA : Odd (top n) ∧ (4 * top n = s n * (s n - 1) + 2 ∨ 4 * top n = s n * (s n - 3) + 4) := by
    by_cases he : Even n
    · obtain ⟨k, hk⟩ : ∃ k, s n = 8 * k + 7 := ⟨s n / 8, by have := hpar.1 he; omega⟩
      have hnum : s n ^ 2 - s n + 2 = 4 * (16 * k ^ 2 + 26 * k + 11) := by
        rw [hk, show (8 * k + 7) ^ 2 = (8 * k + 7) + (64 * k ^ 2 + 104 * k + 42) by ring,
          Nat.add_sub_cancel_left]; ring
      have : top n = 16 * k ^ 2 + 26 * k + 11 := by
        simp only [top, if_pos he, hnum]; omega
      rw [this]
      refine ⟨⟨8 * k ^ 2 + 13 * k + 5, by ring⟩, Or.inl ?_⟩
      rw [hk, show 8 * k + 7 - 1 = 8 * k + 6 by omega]; ring
    · obtain ⟨k, hk⟩ : ∃ k, s n = 8 * k + 3 := ⟨s n / 8, by have := hpar.2 he; omega⟩
      have hnum : s n ^ 2 - 3 * s n + 4 = 4 * (16 * k ^ 2 + 6 * k + 1) := by
        rw [hk, show (8 * k + 3) ^ 2 = 3 * (8 * k + 3) + (64 * k ^ 2 + 24 * k) by ring,
          Nat.add_sub_cancel_left]; ring
      have : top n = 16 * k ^ 2 + 6 * k + 1 := by
        simp only [top, if_neg he, hnum]; omega
      rw [this]
      refine ⟨⟨8 * k ^ 2 + 3 * k, by ring⟩, Or.inr ?_⟩
      rw [hk, show 8 * k + 3 - 3 = 8 * k by omega]; ring
  obtain ⟨t, ht⟩ : ∃ t, s n = t + 2 := ⟨s n - 2, by omega⟩
  have hm : s n - 1 = t + 1 := by omega
  have hm2 : s n - 2 = t := by omega
  have han : an n = t * top n + (t + 1) := by simp only [an, hm, hm2]
  have hx : x n = 1 + an n + top n := rfl
  have hd : d n = (t + 1) * x n := by simp only [d, hm]
  -- coprimality
  have kAm : ∀ g, g ∣ top n → g ∣ t + 1 → g = 1 := by
    intro g h1 h2
    rcases hA.2 with h | h
    · exact key (q := s n) hA.1 (by rw [h, hm]) (by norm_num) h1 h2
    · refine key (q := t) (r := 2) hA.1 ?_ (by norm_num) h1 h2
      obtain ⟨u, hu⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      rw [h, ht, hu, show u + 1 + 2 - 3 = u by omega]; ring
  have kAs : ∀ g, g ∣ top n → g ∣ s n → g = 1 := by
    intro g h1 h2
    rcases hA.2 with h | h
    · exact key (q := s n - 1) (r := 2) hA.1 (by rw [h]; ring) (by norm_num) h1 h2
    · exact key (q := s n - 3) (r := 4) hA.1 (by rw [h]; ring) (by norm_num) h1 h2
  have hxe : x n = (t + 1) * top n + s n := by rw [hx, han, ht]; ring
  have kAx : ∀ g, g ∣ top n → g ∣ x n → g = 1 := by
    intro g h1 h2
    rw [hxe] at h2
    exact kAs g h1 ((Nat.dvd_add_right (Dvd.dvd.mul_left h1 _)).1 h2)
  have kNx : ∀ g, g ∣ an n → g ∣ x n → g = 1 := by
    intro g h1 h2
    have e : (t + 1) * an n = t * x n + 1 := by rw [hx, han]; ring
    have := Dvd.dvd.mul_left h1 (t + 1)
    rw [e] at this
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (Dvd.dvd.mul_left h2 t)).1 this)
  have kNm : ∀ g, g ∣ an n → g ∣ t + 1 → g = 1 := by
    intro g h1 h2
    rw [han] at h1
    have h3 : g ∣ t * top n := (Nat.dvd_add_left h2).1 h1
    have hc : Nat.Coprime g t := by
      apply Nat.Coprime.symm
      rw [Nat.coprime_comm, Nat.Coprime]
      apply Nat.eq_one_of_dvd_one
      have := Nat.dvd_gcd_iff.mpr ⟨Nat.dvd_refl _, h2⟩
      exact (Nat.dvd_add_right (Nat.gcd_dvd_right g t)).1 (Nat.dvd_trans (Nat.gcd_dvd_left g t) h2)
    exact kAm g (hc.dvd_of_dvd_mul_left h3) h2
  have ceq : ∀ {u v g : ℕ}, Nat.Coprime u v → g ∣ u → g ∣ v → g = 1 :=
    fun H h1 h2 => Nat.eq_one_of_dvd_one (Nat.Coprime.gcd_eq_one H ▸ Nat.dvd_gcd h1 h2)
  have cop : ∀ u v, (∀ g, g ∣ u → g ∣ v → g = 1) → Nat.Coprime u v :=
    fun u v h => h _ (Nat.gcd_dvd_left u v) (Nat.gcd_dvd_right u v)
  have hA0 : 0 < top n := hA.1.pos
  have hx0 : 0 < x n := by rw [hx]; omega
  have h0 : a n 0 = d n / 2 := by simp [a, show 0 < n by omega]; rfl
  have hd0 : ∀ g, g ∣ a n 0 → g ∣ d n := fun g h =>
    h.trans (h0 ▸ Nat.div_dvd_of_dvd (hdvd 0 (by omega)))
  refine ⟨?_, ?_, hdvd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    obtain ⟨k, hk⟩ : ∃ k, s n = 8 * k + 7 := ⟨s n / 8, by have := hpar.1 he; omega⟩
    rw [hk, show (8 * k + 7) ^ 2 = (8 * k + 7) + (64 * k ^ 2 + 104 * k + 42) by ring,
      Nat.add_sub_cancel_left]
    exact ⟨16 * k ^ 2 + 26 * k + 11, by ring⟩
  · intro he
    obtain ⟨j, hk⟩ : ∃ j, s n = 8 * j + 11 := ⟨s n / 8 - 1, by have := hpar.2 he; omega⟩
    rw [hk, show (8 * j + 11) ^ 2 = 3 * (8 * j + 11) + (64 * j ^ 2 + 152 * j + 88) by ring,
      Nat.add_sub_cancel_left]
    exact ⟨16 * j ^ 2 + 38 * j + 23, by ring⟩
  · intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · rw [hai i h]
      exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by omega) (dvd_s n i h)) (hpos i)) hx0
    · rcases Nat.eq_or_lt_of_le h with h | h
      · subst h; rw [ha_n, han]; omega
      · rw [show i = n + 1 by omega, ha_t]; exact hA0
  · intro j hj g hg
    rcases Nat.lt_or_ge j n with h | h
    · have h1 := hg (n + 1) le_rfl (by omega)
      have h2 := hg n (by omega) (by omega)
      rw [ha_t] at h1; rw [ha_n, han] at h2
      exact kAm g h1 ((Nat.dvd_add_right (Dvd.dvd.mul_left h1 _)).1 h2)
    · have h0' := hd0 g (hg 0 (by omega) (by omega))
      rw [hd] at h0'
      rcases Nat.eq_or_lt_of_le h with h | h
      · subst h
        have h1 := hg (n + 1) le_rfl (by omega)
        rw [ha_t] at h1
        exact ceq
          (Nat.Coprime.mul_right (cop _ _ kAm) (cop _ _ kAx)) h1 h0'
      · have h2 := hg n (by omega) (by omega)
        rw [ha_n] at h2
        exact ceq
          (Nat.Coprime.mul_right (cop _ _ kNm) (cop _ _ kNx)) h2 h0'
  · rw [ha_n, ha_t, hd, hx, han, ht]; ring
  · rw [hsum, hd, hm2, add_mul, one_mul, Nat.add_sub_cancel_left]
  · intro he
    obtain ⟨k, hk⟩ : ∃ k, s n = 8 * k + 7 := ⟨s n / 8, by have := hpar.1 he; omega⟩
    have hnum : s n ^ 2 - s n + 2 = 4 * (16 * k ^ 2 + 26 * k + 11) := by
      rw [hk, show (8 * k + 7) ^ 2 = (8 * k + 7) + (64 * k ^ 2 + 104 * k + 42) by ring,
        Nat.add_sub_cancel_left]; ring
    have hA' : top n = 16 * k ^ 2 + 26 * k + 11 := by
      simp only [top, if_pos he, hnum]; omega
    have hb : (s n ^ 2 - 2 * s n + 7) / 2 = 32 * k ^ 2 + 48 * k + 21 := by
      rw [hk, show (8 * k + 7) ^ 2 = 2 * (8 * k + 7) + (64 * k ^ 2 + 96 * k + 35) by ring,
        Nat.add_sub_cancel_left,
        show 64 * k ^ 2 + 96 * k + 35 + 7 = 2 * (32 * k ^ 2 + 48 * k + 21) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hsplit := sum_range_eq_add_Ico (a n) (show 0 < n by omega)
    rw [hsum, hai 0 (by omega)] at hsplit
    have h2 : (s n - 1) / s 0 = 4 * k + 3 := by show (s n - 1) / 2 = _; omega
    have ht' : t = 8 * k + 5 := by omega
    rw [h2, hm2] at hsplit
    rw [hd, ha_n, ha_t, hb]
    rw [hx, han, ht', hA'] at hsplit ⊢
    zify at hsplit ⊢
    linear_combination hsplit
  · intro he
    obtain ⟨j, hk⟩ : ∃ j, s n = 8 * j + 11 := ⟨s n / 8 - 1, by have := hpar.2 he; omega⟩
    have hnum : s n ^ 2 - 3 * s n + 4 = 4 * (16 * j ^ 2 + 38 * j + 23) := by
      rw [hk, show (8 * j + 11) ^ 2 = 3 * (8 * j + 11) + (64 * j ^ 2 + 152 * j + 88) by ring,
        Nat.add_sub_cancel_left]; ring
    have hA' : top n = 16 * j ^ 2 + 38 * j + 23 := by
      simp only [top, if_neg he, hnum]; omega
    have hb : (s n ^ 2 - 4 * s n + 11) / 2 = 32 * j ^ 2 + 72 * j + 44 := by
      rw [hk, show (8 * j + 11) ^ 2 = 4 * (8 * j + 11) + (64 * j ^ 2 + 144 * j + 77) by ring,
        Nat.add_sub_cancel_left,
        show 64 * j ^ 2 + 144 * j + 77 + 11 = 2 * (32 * j ^ 2 + 72 * j + 44) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have hsplit := sum_range_eq_add_Ico (a n) (show 0 < n by omega)
    rw [hsum, hai 0 (by omega)] at hsplit
    have h2 : (s n - 1) / s 0 = 4 * j + 5 := by show (s n - 1) / 2 = _; omega
    have ht' : t = 8 * j + 9 := by omega
    rw [h2, hm2] at hsplit
    rw [hd, ha_n, ha_t, hb]
    rw [hx, han, ht', hA'] at hsplit ⊢
    zify at hsplit ⊢
    linear_combination hsplit

end OMA.Proof_arxiv_2210_11354

open OMA.Proof_arxiv_2210_11354 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main := main_proof
