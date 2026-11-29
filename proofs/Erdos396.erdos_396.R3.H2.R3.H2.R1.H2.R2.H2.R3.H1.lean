import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3

open Finset

namespace OMATplA6de


theorem mod_of_dvd_succ {P n : ℕ} (hP : 0 < P) (hd : P ∣ n + 1) : n % P = P - 1 := by
  have h0 := Nat.mod_eq_zero_of_dvd hd
  have hdm := Nat.mod_add_div n P
  have hr := Nat.mod_lt n hP
  by_contra hne
  have hlt : n % P + 1 < P := by omega
  have heq : n + 1 = P * (n / P) + (n % P + 1) := by omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at h0
  omega

theorem f2 : ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  intro p a n hp hn hd
  calc a = (Icc 1 a).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hpj : 2 ≤ p ^ j :=
        le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hj1)
      have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hmod := mod_of_dvd_succ (by omega) hdj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, by omega⟩

theorem f4 : ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card := by
  intro p a n hp hn hd
  calc a = (Icc 1 a).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hdj : p ^ (t + 1) ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hq : 0 < p ^ t := pow_pos hp.pos t
      have hP : 0 < p ^ (t + 1) := pow_pos hp.pos _
      have hmod := mod_of_dvd_succ hP hdj
      have hle : p ^ (t + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hpt : p ^ t * 2 ≤ p ^ (t + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_left _ hp.two_le
      have hlog : t ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by omega)
      have hdigit : n / p ^ t % p = p - 1 := by
        rw [← Nat.mod_mul_right_div_self, ← pow_succ, hmod]
        have e : p * p ^ t = p ^ (t + 1) := by ring
        apply Nat.div_eq_of_lt_le
        · rw [Nat.sub_one_mul]
          omega
        · rw [Nat.sub_add_cancel hp.one_le]
          omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have h' : p ≤ 2 * (n / p ^ t % p) := by
        rw [hdigit]
        have := hp.two_le
        omega
      simpa only [Nat.succ_sub_one, Nat.add_sub_cancel] using h'

theorem f1 : ∀ p a n : ℕ, p.Prime → p ^ a ∣ n + 1 → a ≤ (Nat.centralBinom n).factorization p := by
  intro p a n hp hd
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : p ^ a ≤ 1 := Nat.le_of_dvd one_pos (by simpa using hd)
    have : a = 0 := by
      by_contra h
      have := Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr h)
      have := hp.two_le
      simp at *; omega
    omega
  · rw [Nat.factorization_def _ hp, Nat.centralBinom,
      padicValNat_choose (p := p) (n := 2 * n) (k := n) (b := Nat.log p (2 * n) + 1) (by omega)
        (by omega), show 2 * n - n = n by omega]
    refine (f2 p a n hp hn hd).trans (Finset.card_le_card ?_)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    exact ⟨⟨hj.1.1, by omega⟩, by omega⟩

theorem f3 : ∀ p a n : ℕ, p.Prime → 0 < n → p ^ a ∣ n + 1 →
    a ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  intro p a n hp hn hd
  calc a = ∑ j ∈ Icc 1 a, 1 := by simp
    _ ≤ ∑ j ∈ Icc 1 a, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hpj : 2 ≤ p ^ j :=
        le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos hj1)
      have hmod := mod_of_dvd_succ (by omega) hdj
      have hdm := Nat.mod_add_div n (p ^ j)
      have h3 : (2 * n) / p ^ j = 2 * (n / p ^ j) + 1 := by
        apply Nat.div_eq_of_lt_le
        · have : (2 * (n / p ^ j) + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + p ^ j := by ring
          omega
        · have : (2 * (n / p ^ j) + 1 + 1) * p ^ j = 2 * (p ^ j * (n / p ^ j)) + 2 * p ^ j := by ring
          omega
      omega
    _ ≤ ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      apply Finset.sum_le_sum_of_subset
      intro j hj
      obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hd
      have hle : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdj
      have hjp : j < p ^ j := Nat.lt_pow_self hp.one_lt
      exact Finset.mem_Ico.mpr ⟨hj1, by omega⟩

theorem sumVal (p L : ℕ) [Fact p.Prime] :
    ∑ i ∈ range L, padicValNat p (i + 1) = padicValNat p L.factorial := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero L) (Nat.factorial_ne_zero L), add_comm]

theorem padicValNat_sub_le_of_dvd_succ {p n i L : ℕ} (hp : p.Prime) (hi : i < n)
    (hdvd : p ^ L ∣ n + 1) (hlt : padicValNat p (i + 1) < L) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (i + 1)
  by_contra hgt
  have hv1 : v + 1 ≤ padicValNat p (n - i) := by omega
  have hdvd_sub : p ^ (v + 1) ∣ n - i := by
    rw [padicValNat_dvd_iff_le (by omega : n - i ≠ 0)]
    exact hv1
  have hdvd_n1 : p ^ (v + 1) ∣ n + 1 :=
    (Nat.pow_dvd_pow p (by omega : v + 1 ≤ L)).trans hdvd
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_i1 : p ^ (v + 1) ∣ i + 1 :=
    (Nat.dvd_add_right hdvd_sub).mp (hsum.symm ▸ hdvd_n1)
  have hle : v + 1 ≤ padicValNat p (i + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero i)).mp hdvd_i1
  omega

theorem f5 : ∀ p k n : ℕ, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ k + 1 := by
  intro p k n hp hkn hd
  have : Fact p.Prime := ⟨hp⟩
  have hterm : ∀ i ∈ range (k + 1), padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hlt : padicValNat p (i + 1) < k + 1 := by
      have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 :=
        Nat.le_of_dvd (Nat.succ_pos i) pow_padicValNat_dvd
      have h2 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
      by_contra hc
      push_neg at hc
      have := Nat.pow_le_pow_right hp.pos hc
      omega
    exact padicValNat_sub_le_of_dvd_succ hp (by omega) hd hlt
  calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ range (k + 1), padicValNat p (i + 1) := sum_le_sum hterm
    _ = padicValNat p (k + 1).factorial := sumVal p (k + 1)
    _ ≤ k + 1 := by
      have h := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
        Nat.le_mul_of_pos_left _ hp1
      omega


end OMATplA6de

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R3.H1 := OMATplA6de.f5
