import OMAStatements.S_arxiv_2210_11354
import Mathlib

namespace OMA.P11354
open OMA.S_arxiv_2210_11354

theorem s_succ (k : ℕ) : s (k+1) = s k * (s k - 1) + 1 := rfl

theorem s_ge (k : ℕ) : 2 ≤ s k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [s_succ]
    have h1 : 1 ≤ s k - 1 := by omega
    have := Nat.mul_le_mul ih h1
    omega

def P (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, s i

theorem P_succ (n : ℕ) : P (n+1) = P n * s n := by simp [P, Finset.prod_range_succ]

theorem s_eq (n : ℕ) : s n = P n + 1 := by
  induction n with
  | zero => simp [P, s]
  | succ n ih =>
    rw [s_succ, P_succ, ih, Nat.add_sub_cancel]
    ring

theorem dvdP {i n : ℕ} (h : i < n) : s i ∣ P n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)

theorem P_eq {i n : ℕ} (h : i < n) : P n = s i * (P n / s i) :=
  (Nat.mul_div_cancel' (dvdP h)).symm

theorem sumP (n : ℕ) : ∑ i ∈ Finset.range n, P n / s i + 1 = P n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have e1 : ∀ i ∈ Finset.range n, P (n+1) / s i = P n / s i * s n := by
      intro i hi
      have hpos : 0 < s i := by have := s_ge i; omega
      obtain ⟨c, hc⟩ := dvdP (Finset.mem_range.1 hi)
      rw [P_succ, hc, mul_assoc, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
    have hpn : 0 < s n := by have := s_ge n; omega
    rw [Finset.sum_range_succ, Finset.sum_congr rfl e1, ← Finset.sum_mul, P_succ,
      Nat.mul_div_cancel _ hpn, s_eq n]
    have h := ih
    generalize (∑ i ∈ Finset.range n, P n / s i) = S at h ⊢
    rw [← h]
    ring

theorem d_eq (n : ℕ) : d n = P n * x n := by
  rw [d, s_eq, Nat.add_sub_cancel]

theorem a_lt {n i : ℕ} (h : i < n) : a n i = P n / s i * x n := by
  have hpos : 0 < s i := by have := s_ge i; omega
  obtain ⟨c, hc⟩ := dvdP h
  rw [a, if_pos h, d_eq, hc, mul_assoc, Nat.mul_div_cancel_left _ hpos,
    Nat.mul_div_cancel_left _ hpos]

theorem s_mod (n : ℕ) (h : 1 ≤ n) : (Even n → s n % 8 = 7) ∧ (¬ Even n → s n % 8 = 3) := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h2 := s_ge n
    rw [s_succ, Nat.even_add_one]
    by_cases he : Even n
    · have h7 := ih.1 he
      have h6 : (s n - 1) % 8 = 6 := by omega
      refine ⟨fun h => absurd he h, fun _ => ?_⟩
      rw [Nat.add_mod, Nat.mul_mod, h7, h6]
    · have h3 := ih.2 he
      have h6 : (s n - 1) % 8 = 2 := by omega
      refine ⟨fun _ => ?_, fun h => absurd he h⟩
      rw [Nat.add_mod, Nat.mul_mod, h3, h6]

theorem copA (s T k c : ℤ) (hT : T = 2*k+1) (h4 : 4*T = c*(s-1)+2) :
    IsCoprime ((s-2)*T + (s-1)) T :=
  ⟨k*c, (1-4*k) - k*c*(s-2), by linear_combination (-k) * h4 + hT⟩

theorem copB (s T : ℤ) : IsCoprime (1 + ((s-2)*T + (s-1)) + T) ((s-2)*T + (s-1)) :=
  ⟨-(s-2), s-1, by ring⟩

theorem copC1 (s T k : ℤ) (hT : T = 2*k+1) (h4 : 4*T = s*(s-1)+2) :
    IsCoprime (1 + ((s-2)*T + (s-1)) + T) T :=
  ⟨k*(s-1), 1 - 4*k - k*(s-1)^2, by linear_combination (-k) * h4 + hT⟩

theorem copC2 (s T k : ℤ) (hT : T = 2*k+1) (h4 : 4*T = (s-2)*(s-1)+2) :
    IsCoprime (1 + ((s-2)*T + (s-1)) + T) T :=
  ⟨(k^2+k)*(s-3), T - (k^2+k)*(4 + (s-3)*(s-1)),
    by linear_combination (-(k^2+k)) * h4 + (T+2*k+1) * hT⟩

theorem cast_an (n : ℕ) : (an n : ℤ) = ((s n : ℤ)-2)*(top n) + ((s n : ℤ)-1) := by
  have := s_ge n
  rw [an]
  push_cast [Nat.cast_sub this, Nat.cast_sub (show 1 ≤ s n by omega)]
  ring

theorem cast_x (n : ℕ) : (x n : ℤ) = 1 + (((s n : ℤ)-2)*(top n) + ((s n : ℤ)-1)) + top n := by
  rw [x]
  push_cast [cast_an]
  ring

/-- the arithmetic core, given the value of s n and the coprimality facts -/
theorem core (n : ℕ) (hn : 2 ≤ n) (C : ℕ) (hC : Nat.Coprime (an n) (top n))
    (hXA : Nat.Coprime (x n) (an n)) (hXT : Nat.Coprime (x n) (top n))
    (ht : 0 < top n) :
    (∀ i < n, s i ∣ d n) ∧
    (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n := by
  have hs2 := s_ge n
  have ha_n : a n n = an n := by simp [a]
  have ha_n1 : a n (n+1) = top n := by simp [a]
  have hq : ∀ g, (∀ i < n, g ∣ P n / s i) → g = 1 := by
    intro g hg
    have h1 : g ∣ ∑ i ∈ Finset.range n, P n / s i :=
      Finset.dvd_sum (fun i hi => hg i (Finset.mem_range.1 hi))
    have h2 : g ∣ P n := (hg 0 (by omega)).trans (Dvd.intro_left (s 0) (P_eq (by omega)).symm)
    rw [← sumP n] at h2
    exact Nat.dvd_one.1 ((Nat.dvd_add_right h1).1 h2)
  have hxpos : 0 < x n := by rw [x]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [d_eq]
    exact Dvd.dvd.mul_right (dvdP hi) _
  · intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · rw [a_lt h]
      have hp : 0 < P n := by rw [s_eq] at hs2; omega
      have : 0 < P n / s i := by
        rcases Nat.eq_zero_or_pos (P n / s i) with h0 | h0
        · have := P_eq h; rw [h0] at this; omega
        · exact h0
      positivity
    · rcases Nat.lt_or_ge i (n+1) with h' | h'
      · have : i = n := by omega
        subst this
        rw [ha_n, an]
        omega
      · have : i = n + 1 := by omega
        subst this
        rw [ha_n1]
        exact ht
  · intro j hj g hg
    by_cases hjn : j < n
    · have h1 := hg n (by omega) (by omega)
      have h2 := hg (n+1) le_rfl (by omega)
      rw [ha_n] at h1
      rw [ha_n1] at h2
      exact Nat.dvd_one.1 (hC.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
    · have hqi : ∀ i < n, g ∣ P n / s i * x n := fun i hi => by
        have := hg i (by omega) (by omega)
        rwa [a_lt hi] at this
      by_cases hj' : j = n
      · have h2 := hg (n+1) le_rfl (by omega)
        rw [ha_n1] at h2
        have hgx : Nat.Coprime g (x n) := Nat.Coprime.coprime_dvd_left h2 hXT.symm
        exact hq g (fun i hi => hgx.dvd_of_dvd_mul_right (hqi i hi))
      · have h1 := hg n (by omega) (by omega)
        rw [ha_n] at h1
        have hgx : Nat.Coprime g (x n) := Nat.Coprime.coprime_dvd_left h1 hXA.symm
        exact hq g (fun i hi => hgx.dvd_of_dvd_mul_right (hqi i hi))
  · rw [ha_n, ha_n1, d, x, an]
    obtain ⟨t, ht⟩ : ∃ t, s n = t + 2 := ⟨s n - 2, by omega⟩
    rw [ht, show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega]
    ring
  · rw [Finset.sum_congr rfl (fun i hi => a_lt (Finset.mem_range.1 hi)), ← Finset.sum_mul, d_eq]
    have := sumP n
    obtain ⟨S, hS⟩ : ∃ S, ∑ i ∈ Finset.range n, P n / s i = S := ⟨_, rfl⟩
    rw [hS] at this ⊢
    rw [← this, add_mul, one_mul]
    omega

theorem sumIco (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Ico 1 n, a n i + (P n / 2) * x n + x n = P n * x n := by
  have h0 : a n 0 = P n / 2 * x n := a_lt (by omega)
  have hr : ∑ i ∈ Finset.range n, a n i = a n 0 + ∑ i ∈ Finset.Ico 1 n, a n i := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hs : ∑ i ∈ Finset.range n, a n i = (∑ i ∈ Finset.range n, P n / s i) * x n := by
    rw [Finset.sum_congr rfl (fun i hi => a_lt (Finset.mem_range.1 hi)), ← Finset.sum_mul]
  have := sumP n
  rw [hr, h0] at hs
  generalize (∑ i ∈ Finset.range n, P n / s i) = S at this hs
  rw [show P n * x n = (S + 1) * x n by rw [this], add_mul, one_mul, ← hs]
  ring

end OMA.P11354

open OMA.P11354 OMA.S_arxiv_2210_11354 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main := by
  intro n hn
  have hs2 := s_ge n
  have hmod := s_mod n (by omega)
  have hP : P n = s n - 1 := by rw [s_eq]; simp
  have hIco := sumIco n (by omega)
  by_cases he : Even n
  · have h7 := hmod.1 he
    obtain ⟨m, hm⟩ : ∃ m, s n = 8*m+7 := ⟨s n / 8, by omega⟩
    have hT : top n = 16*m^2+26*m+11 := by
      rw [top, if_pos he, hm, show (8*m+7)^2 = (8*m+7) + (64*m^2+104*m+42) by ring,
        Nat.add_sub_cancel_left, show 64*m^2+104*m+42+2 = 4*(16*m^2+26*m+11) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have h4z : 4*((top n : ℕ) : ℤ) = (s n : ℤ)*((s n : ℤ)-1)+2 := by
      rw [hT, hm]; push_cast; ring
    have hTk : ((top n : ℕ) : ℤ) = 2*((8*m^2+13*m+5 : ℕ) : ℤ)+1 := by rw [hT]; push_cast; ring
    have hC : Nat.Coprime (an n) (top n) := by
      rw [← Nat.isCoprime_iff_coprime, cast_an]
      exact copA _ _ _ _ hTk h4z
    have hXA : Nat.Coprime (x n) (an n) := by
      rw [← Nat.isCoprime_iff_coprime, cast_an, cast_x]
      exact copB _ _
    have hXT : Nat.Coprime (x n) (top n) := by
      rw [← Nat.isCoprime_iff_coprime, cast_x]
      exact copC1 _ _ _ hTk h4z
    obtain ⟨c1, c2, c3, c4, c5⟩ := core n hn 0 hC hXA hXT (by rw [hT]; positivity)
    refine ⟨fun _ => ?_, fun h => absurd he h, c1, c2, c3, c4, c5, fun _ => ?_, fun h => absurd he h⟩
    · rw [hm, show (8*m+7)^2 = (8*m+7) + (64*m^2+104*m+42) by ring, Nat.add_sub_cancel_left]
      exact ⟨16*m^2+26*m+11, by ring⟩
    · have hC2 : (s n ^ 2 - 2 * s n + 7) / 2 = 32*m^2+48*m+21 := by
        rw [hm, show (8*m+7)^2 = 2*(8*m+7) + (64*m^2+96*m+35) by ring,
          Nat.add_sub_cancel_left, show 64*m^2+96*m+35+7 = 2*(32*m^2+48*m+21) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      have hP2 : P n / 2 = 4*m+3 := by omega
      have hPn : P n = 8*m+6 := by omega
      have han : an n = (8*m+5)*(16*m^2+26*m+11) + (8*m+6) := by
        rw [an, hT, hm, show 8*m+7-2 = 8*m+5 by omega, show 8*m+7-1 = 8*m+6 by omega]
      have hx : x n = 1 + an n + top n := rfl
      have ha_n : a n n = an n := by simp [a]
      have ha_n1 : a n (n+1) = top n := by simp [a]
      rw [hC2, ha_n, ha_n1, d_eq]
      rw [hP2, hPn] at hIco
      rw [hPn]
      rw [hx] at hIco ⊢
      rw [han, hT] at hIco ⊢
      zify at hIco ⊢
      linear_combination (-1 : ℤ) * hIco
  · have h3 := hmod.2 he
    have hn3 : 3 ≤ n := by
      rcases Nat.lt_or_ge n 3 with h | h
      · exact absurd (show Even n by interval_cases n; decide) he
      · exact h
    have hprev : s n ≥ 43 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hk7 := (s_mod k (by omega)).1 (by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd (by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 h) he)
      have hk2 := s_ge k
      have hk : 7 ≤ s k := by omega
      rw [s_succ]
      have : 6 ≤ s k - 1 := by omega
      have := Nat.mul_le_mul hk this
      omega
    obtain ⟨m, hm⟩ : ∃ m, s n = 8*m+11 := ⟨s n / 8 - 1, by omega⟩
    have hT : top n = 16*m^2+38*m+23 := by
      rw [top, if_neg he, hm, show (8*m+11)^2 = 3*(8*m+11) + (64*m^2+152*m+88) by ring,
        Nat.add_sub_cancel_left, show 64*m^2+152*m+88+4 = 4*(16*m^2+38*m+23) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    have h4z : 4*((top n : ℕ) : ℤ) = ((s n : ℤ)-2)*((s n : ℤ)-1)+2 := by
      rw [hT, hm]; push_cast; ring
    have hTk : ((top n : ℕ) : ℤ) = 2*((8*m^2+19*m+11 : ℕ) : ℤ)+1 := by rw [hT]; push_cast; ring
    have hC : Nat.Coprime (an n) (top n) := by
      rw [← Nat.isCoprime_iff_coprime, cast_an]
      exact copA _ _ _ _ hTk h4z
    have hXA : Nat.Coprime (x n) (an n) := by
      rw [← Nat.isCoprime_iff_coprime, cast_an, cast_x]
      exact copB _ _
    have hXT : Nat.Coprime (x n) (top n) := by
      rw [← Nat.isCoprime_iff_coprime, cast_x]
      exact copC2 _ _ _ hTk h4z
    obtain ⟨c1, c2, c3, c4, c5⟩ := core n hn 0 hC hXA hXT (by rw [hT]; positivity)
    refine ⟨fun h => absurd h he, fun _ => ?_, c1, c2, c3, c4, c5, fun h => absurd h he, fun _ => ?_⟩
    · rw [hm, show (8*m+11)^2 = 3*(8*m+11) + (64*m^2+152*m+88) by ring, Nat.add_sub_cancel_left]
      exact ⟨16*m^2+38*m+23, by ring⟩
    · have hC2 : (s n ^ 2 - 4 * s n + 11) / 2 = 32*m^2+72*m+44 := by
        rw [hm, show (8*m+11)^2 = 4*(8*m+11) + (64*m^2+144*m+77) by ring,
          Nat.add_sub_cancel_left, show 64*m^2+144*m+77+11 = 2*(32*m^2+72*m+44) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      have hP2 : P n / 2 = 4*m+5 := by omega
      have hPn : P n = 8*m+10 := by omega
      have han : an n = (8*m+9)*(16*m^2+38*m+23) + (8*m+10) := by
        rw [an, hT, hm, show 8*m+11-2 = 8*m+9 by omega, show 8*m+11-1 = 8*m+10 by omega]
      have hx : x n = 1 + an n + top n := rfl
      have ha_n : a n n = an n := by simp [a]
      have ha_n1 : a n (n+1) = top n := by simp [a]
      rw [hC2, ha_n, ha_n1, d_eq]
      rw [hP2, hPn] at hIco
      rw [hPn]
      rw [hx] at hIco ⊢
      rw [han, hT] at hIco ⊢
      zify at hIco ⊢
      linear_combination (-1 : ℤ) * hIco
