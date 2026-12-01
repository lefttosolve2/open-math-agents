import OMAStatements.S_oeis_a306971
import Mathlib

namespace OMA.S_oeis_a306971

theorem sq_ne_three (a : ℕ) : ∀ s : ℕ, s ^ 2 = 3 * a ^ 2 → a = 0 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro s hs
    have h3s : 3 ∣ s := Nat.prime_three.dvd_of_dvd_pow (n := 2) ⟨a ^ 2, hs⟩
    obtain ⟨t, rfl⟩ := h3s
    have ha2 : a ^ 2 = 3 * t ^ 2 := by nlinarith
    have h3a : 3 ∣ a := Nat.prime_three.dvd_of_dvd_pow (n := 2) ⟨t ^ 2, ha2⟩
    obtain ⟨c, rfl⟩ := h3a
    have htc : t ^ 2 = 3 * c ^ 2 := by nlinarith
    by_contra hne
    have hc : c < 3 * c := by omega
    have := ih c hc t htc
    omega

theorem grow_ge (n : ℕ) : n ≤ grow n := by
  unfold grow
  rw [Nat.le_sqrt']
  nlinarith

theorem grow_lt_succ (n : ℕ) : grow n < grow (n + 1) := by
  unfold grow
  rw [Nat.lt_iff_add_one_le, Nat.le_sqrt']
  have h1 := Nat.sqrt_le' (3 * n ^ 2)
  have h2 : Nat.sqrt (3 * n ^ 2) ≤ 3 * n + 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith

theorem grow_strictMono : StrictMono grow := strictMono_nat_of_lt_succ grow_lt_succ

theorem grow_grow (a : ℕ) (ha : 1 ≤ a) :
    3 * a ≤ grow (grow a) + 2 ∧ grow (grow a) + 1 ≤ 3 * a := by
  unfold grow
  set s := Nat.sqrt (3 * a ^ 2) with hsdef
  have h1 : s ^ 2 ≤ 3 * a ^ 2 := Nat.sqrt_le' _
  have h2 : 3 * a ^ 2 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h3 : s ^ 2 ≠ 3 * a ^ 2 := fun h => by have := sq_ne_three a s h; omega
  have h4 : s ^ 2 < 3 * a ^ 2 := lt_of_le_of_ne h1 h3
  have h5 : s < 2 * a := by nlinarith
  constructor
  · by_contra hc
    push Not at hc
    have : Nat.sqrt (3 * s ^ 2) + 2 + 1 ≤ 3 * a := by omega
    have h6 := Nat.lt_succ_sqrt' (3 * s ^ 2)
    have h7 : (Nat.sqrt (3 * s ^ 2) + 1) ^ 2 ≤ (3 * a - 2) ^ 2 := by
      apply Nat.pow_le_pow_left; omega
    have h8 : 3 * s ^ 2 < (3 * a - 2) ^ 2 := lt_of_lt_of_le h6 h7
    have h9 : ((3 * a - 2 : ℕ) : ℤ) = 3 * (a : ℤ) - 2 := by omega
    have h8' : (3 * (s : ℤ) ^ 2) < (3 * (a : ℤ) - 2) ^ 2 := by
      rw [← h9]; exact_mod_cast h8
    have h2' : 3 * (a : ℤ) ^ 2 < ((s : ℤ) + 1) ^ 2 := by exact_mod_cast h2
    have h5' : (s : ℤ) < 2 * a := by exact_mod_cast h5
    nlinarith
  · have h6 := Nat.sqrt_le' (3 * s ^ 2)
    by_contra hc
    push Not at hc
    have : (3 * a) ^ 2 ≤ (Nat.sqrt (3 * s ^ 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

theorem not_dvd_grow_grow (a : ℕ) (ha : 1 ≤ a) : ¬ 3 ∣ grow (grow a) := by
  have := grow_grow a ha
  omega

theorem step_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : step n = grow n := by
  simp [step, h]

theorem diverge (a : ℕ) (ha : 2 ≤ a) (h1 : ¬ 3 ∣ a) (h2 : ¬ 3 ∣ grow a) :
    Filter.Tendsto (fun t : ℕ => (step^[t]) a) Filter.atTop Filter.atTop := by
  have Q : ∀ t : ℕ, 2 ≤ (step^[t]) a ∧ ¬ 3 ∣ (step^[t]) a ∧ ¬ 3 ∣ grow ((step^[t]) a) := by
    intro t
    induction t with
    | zero => exact ⟨ha, h1, h2⟩
    | succ t ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [Function.iterate_succ_apply', step_of_not_dvd i2]
      exact ⟨le_trans i1 (grow_ge _), i3, not_dvd_grow_grow _ (by omega)⟩
  have mono : ∀ t, (step^[t]) a ≤ (step^[t + 1]) a := by
    intro t
    rw [Function.iterate_succ_apply', step_of_not_dvd (Q t).2.1]
    exact grow_ge _
  have two : ∀ t, (step^[t]) a + 1 ≤ (step^[t + 2]) a := by
    intro t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      step_of_not_dvd (Q t).2.1, step_of_not_dvd (Q t).2.2]
    have := grow_grow ((step^[t]) a) (by have := (Q t).1; omega)
    have := (Q t).1
    omega
  have even : ∀ t, t ≤ (step^[2 * t]) a := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have := two (2 * t)
      rw [show 2 * (t + 1) = 2 * t + 2 by ring]
      omega
  have hm : Monotone (fun t => (step^[t]) a) := monotone_nat_of_le_succ mono
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨2 * b, fun t ht => ?_⟩
  exact le_trans (even b) (hm ht)

theorem shift (n : ℕ) :
    Filter.Tendsto (fun t : ℕ => (step^[t]) n) Filter.atTop Filter.atTop ↔
    Filter.Tendsto (fun t : ℕ => (step^[t]) (step n)) Filter.atTop Filter.atTop := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simp only [Function.iterate_succ_apply]

theorem mem_nd {N n : ℕ} : n ∈ nondivergent N ↔
    (1 ≤ n ∧ n ≤ N) ∧ ¬ Filter.Tendsto (fun t : ℕ => (step^[t]) n) Filter.atTop Filter.atTop := by
  classical
  unfold nondivergent
  simp only [Finset.mem_filter, Finset.mem_Icc]

theorem card_rec (N : ℕ) :
    (nondivergent N).card ≤ (nondivergent (N / 3)).card + (nondivergent (3 * N / 5)).card + 1 := by
  classical
  set S := nondivergent N
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun n => 3 ∣ n)
  have hA : (S.filter fun n => 3 ∣ n).card ≤ (nondivergent (N / 3)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / 3)
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter] at hn
      obtain ⟨hn1, hn2⟩ := hn
      rw [Finset.mem_coe]
      show n / 3 ∈ nondivergent (N / 3)
      rw [mem_nd] at hn1 ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · rw [shift] at h3
        simpa [step, hn2] using h3
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      simp only at hxy
      omega
  have hB0 : (S.filter fun n => ¬ 3 ∣ n) ⊆
      insert 1 ((S.filter fun n => ¬ 3 ∣ n).filter fun n => n ≠ 1) := by
    intro x hx
    by_cases h : x = 1
    · simp [h]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, h⟩)
  have hB : ((S.filter fun n => ¬ 3 ∣ n).filter fun n => n ≠ 1).card ≤
      (nondivergent (3 * N / 5)).card := by
    apply Finset.card_le_card_of_injOn (fun n => grow n / 3)
    · intro n hn
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hn
      obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
      rw [Finset.mem_coe]
      show grow n / 3 ∈ nondivergent (3 * N / 5)
      rw [mem_nd] at hn1 ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn1
      have hg : 3 ∣ grow n := by
        by_contra hc
        exact h3 (diverge n (by omega) hn2 hc)
      have hgn := grow_ge n
      have hgN : grow n ≤ grow N := grow_strictMono.monotone h2
      have hgN2 : 5 * grow N ≤ 9 * N := by
        have := Nat.sqrt_le' (3 * N ^ 2)
        unfold grow
        nlinarith
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · rw [Nat.le_div_iff_mul_le (by norm_num)]
        omega
      · rw [shift, step_of_not_dvd hn2, shift] at h3
        simpa [step, hg] using h3
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx hy
      simp only at hxy
      have hx3 : 3 ∣ grow x := by
        by_contra hc
        exact (mem_nd.1 hx.1.1).2 (diverge x (by have := (mem_nd.1 hx.1.1).1.1; omega) hx.1.2 hc)
      have hy3 : 3 ∣ grow y := by
        by_contra hc
        exact (mem_nd.1 hy.1.1).2 (diverge y (by have := (mem_nd.1 hy.1.1).1.1; omega) hy.1.2 hc)
      have : grow x = grow y := by omega
      exact grow_strictMono.injective this
  have hB1 := le_trans (Finset.card_le_card hB0) (Finset.card_insert_le _ _)
  omega

theorem card_le (N : ℕ) : (nondivergent N).card ≤ N := by
  have : nondivergent N ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [mem_nd] at hx
    exact Finset.mem_Icc.2 hx.1
  simpa using Finset.card_le_card this

theorem bound (k : ℕ) : ∀ N : ℕ,
    ((nondivergent N).card : ℝ) ≤ (14 / 15 : ℝ) ^ k * N + (2 ^ k - 1) := by
  induction k with
  | zero =>
    intro N
    have := card_le N
    simp only [pow_zero, one_mul, sub_self, add_zero]
    exact_mod_cast this
  | succ k ih =>
    intro N
    have h := card_rec N
    have h1 := ih (N / 3)
    have h2 := ih (3 * N / 5)
    have c1 : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := 3)
      simpa using this
    have c2 : ((3 * N / 5 : ℕ) : ℝ) ≤ 3 * (N : ℝ) / 5 := by
      have := Nat.cast_div_le (α := ℝ) (m := 3 * N) (n := 5)
      simpa using this
    have hc : (0 : ℝ) ≤ (14 / 15 : ℝ) ^ k := by positivity
    have hcast : ((nondivergent N).card : ℝ) ≤ ((nondivergent (N / 3)).card : ℝ) +
        ((nondivergent (3 * N / 5)).card : ℝ) + 1 := by exact_mod_cast h
    have e1 := mul_le_mul_of_nonneg_left c1 hc
    have e2 := mul_le_mul_of_nonneg_left c2 hc
    rw [pow_succ, pow_succ]
    nlinarith

end OMA.S_oeis_a306971

open OMA.S_oeis_a306971 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306971.main := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (14 / 15 : ℝ) < 1 by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * 2 ^ k / ε)
  refine ⟨M + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℕ) ≤ N := by omega
    exact_mod_cast this
  have hMN : (M : ℝ) + 1 ≤ N := by exact_mod_cast hN
  have hb := bound k N
  have h0 : (0 : ℝ) ≤ ((nondivergent N).card : ℝ) / N := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0, div_lt_iff₀ hNpos]
  have h2k : (2 : ℝ) ^ k < ε / 2 * N := by
    rw [div_lt_iff₀ hε] at hM
    nlinarith
  nlinarith
