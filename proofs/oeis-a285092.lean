import OMAStatements.S_oeis_a285092
import Mathlib

/-!
# Proof of A285092 (gaps in {1, 2, 3} and density 9/5)

We prove `OMA.S_oeis_a285092.main` in two parts:
1. Using the Thue-Morse parity identities `tm (2 * m) = tm m` and `tm (2 * m + 1) = 1 - tm m`,
   no three consecutive entries of `tm` can be `0`, so no three consecutive entries of `w` can be
   `0`. This yields both infinitude of `{k | w k = 1}` and the gap bound `a n - a (n - 1) ∈ {1, 2, 3}`.
2. Occurrences of `1100` in `tm` are non-overlapping and satisfy `C1100 (4 * M) = E M`, where
   `E M` counts `k < M` with `tm k = tm (k + 1)`. From the exact recurrence `E (2 * M) + E M = M`
   and `E (2 * M + 1) = E (2 * M)`, we obtain `|3 * E M - M| ≤ Nat.log 2 M + 1`, hence
   `C1100 N / N → 1 / 12`. Combined with `pos K = K + 3 * C1100 (pos K)` and
   `onesW K + C1100 (pos K) = onesTM (pos K)`, we deduce `onesW K / K → 5 / 9` and
   `(a n : ℝ) / n → 9 / 5`.
-/

namespace OMA.A285092Proof

open OMA.S_oeis_a285092 Filter Topology

private lemma tm_zero : tm 0 = 0 := by
  simp [tm]

private lemma tm_lt_two (n : ℕ) : tm n < 2 :=
  Nat.mod_lt _ (by omega)

private lemma tm_zero_or_one (n : ℕ) : tm n = 0 ∨ tm n = 1 := by
  have := tm_lt_two n
  omega

private lemma tm_two_mul (m : ℕ) : tm (2 * m) = tm m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [tm]
  · unfold tm
    have h : Nat.digits 2 (2 * m) = 0 :: Nat.digits 2 m := by
      simpa using Nat.digits_add 2 (by omega) 0 m (by omega) (Or.inr hm)
    rw [h, List.count_cons]
    simp

private lemma tm_two_mul_add_one (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm
  have h : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
    simpa [Nat.add_comm] using Nat.digits_add 2 (by omega) 1 m (by omega) (Or.inl (by omega))
  rw [h, List.count_cons]
  simp
  omega

private lemma tm_pair_sum (m : ℕ) : tm (2 * m) + tm (2 * m + 1) = 1 := by
  rw [tm_two_mul, tm_two_mul_add_one]
  have := tm_lt_two m
  omega

private lemma tm_pair_ne (m : ℕ) : tm (2 * m) ≠ tm (2 * m + 1) := by
  have h := tm_pair_sum m
  omega

private def is1100 (p : ℕ) : Prop :=
  tm p = 1 ∧ tm (p + 1) = 1 ∧ tm (p + 2) = 0 ∧ tm (p + 3) = 0

private instance : DecidablePred is1100 := fun _ => by
  unfold is1100
  infer_instance

private lemma pos_succ (k : ℕ) :
    pos (k + 1) = if is1100 (pos k) then pos k + 4 else pos k + 1 := rfl

private lemma w_def (k : ℕ) :
    w k = if is1100 (pos k) then 1 else tm (pos k) := rfl

private lemma w_zero_or_one (k : ℕ) : w k = 0 ∨ w k = 1 := by
  rw [w_def]
  split_ifs
  · exact Or.inr rfl
  · exact tm_zero_or_one (pos k)

private lemma not_is1100_succ_of_is1100 {p : ℕ} (h : is1100 p) :
    ¬ is1100 (p + 1) ∧ ¬ is1100 (p + 2) ∧ ¬ is1100 (p + 3) := by
  rcases h with ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, h', _, _⟩
    rw [show p + 1 + 1 = p + 2 by omega] at h'
    omega
  · rintro ⟨h', _, _, _⟩; omega
  · rintro ⟨h', _, _, _⟩; omega

private lemma not_is1100_even (m : ℕ) : ¬ is1100 (2 * m) := by
  rintro ⟨h0, h1, _, _⟩
  have := tm_pair_sum m
  omega

private lemma is1100_four_mul_add_one (j : ℕ) :
    is1100 (4 * j + 1) ↔ tm j = 0 ∧ tm (j + 1) = 0 := by
  unfold is1100
  have h0 : tm (4 * j + 1) = 1 - tm j := by
    rw [show 4 * j + 1 = 2 * (2 * j) + 1 by omega, tm_two_mul_add_one, tm_two_mul]
  have h1 : tm (4 * j + 1 + 1) = 1 - tm j := by
    rw [show 4 * j + 1 + 1 = 2 * (2 * j + 1) by omega, tm_two_mul, tm_two_mul_add_one]
  have h2 : tm (4 * j + 1 + 2) = tm j := by
    rw [show 4 * j + 1 + 2 = 2 * (2 * j + 1) + 1 by omega, tm_two_mul_add_one,
      tm_two_mul_add_one]
    have := tm_lt_two j; omega
  have h3 : tm (4 * j + 1 + 3) = tm (j + 1) := by
    rw [show 4 * j + 1 + 3 = 2 * (2 * (j + 1)) by omega, tm_two_mul, tm_two_mul]
  have hj := tm_lt_two j
  have hj1 := tm_lt_two (j + 1)
  omega

private lemma is1100_four_mul_add_three (j : ℕ) :
    is1100 (4 * j + 3) ↔ tm j = 1 ∧ tm (j + 1) = 1 := by
  unfold is1100
  have h0 : tm (4 * j + 3) = tm j := by
    rw [show 4 * j + 3 = 2 * (2 * j + 1) + 1 by omega, tm_two_mul_add_one, tm_two_mul_add_one]
    have := tm_lt_two j; omega
  have h1 : tm (4 * j + 3 + 1) = tm (j + 1) := by
    rw [show 4 * j + 3 + 1 = 2 * (2 * (j + 1)) by omega, tm_two_mul, tm_two_mul]
  have h2 : tm (4 * j + 3 + 2) = 1 - tm (j + 1) := by
    rw [show 4 * j + 3 + 2 = 2 * (2 * (j + 1)) + 1 by omega, tm_two_mul_add_one, tm_two_mul]
  have h3 : tm (4 * j + 3 + 3) = 1 - tm (j + 1) := by
    rw [show 4 * j + 3 + 3 = 2 * (2 * (j + 1) + 1) by omega, tm_two_mul, tm_two_mul_add_one]
  have hj := tm_lt_two j
  have hj1 := tm_lt_two (j + 1)
  omega

/-! ### Part 1: Gap bound `a n - a (n - 1) ∈ {1, 2, 3}` -/

private lemma no_three_zeros_tm (p : ℕ) :
    ¬ (tm p = 0 ∧ tm (p + 1) = 0 ∧ tm (p + 2) = 0) := by
  rcases Nat.even_or_odd p with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h := tm_pair_sum m
    rw [show m + m = 2 * m by omega]
    omega
  · have h := tm_pair_sum (m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
    omega

private lemma exists_one_in_three (k : ℕ) :
    w k = 1 ∨ w (k + 1) = 1 ∨ w (k + 2) = 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  have hw0 : w k = 0 := (w_zero_or_one k).resolve_right h0
  have hw1 : w (k + 1) = 0 := (w_zero_or_one (k + 1)).resolve_right h1
  have hw2 : w (k + 2) = 0 := (w_zero_or_one (k + 2)).resolve_right h2
  have hn0 : ¬ is1100 (pos k) := by
    intro hc; rw [w_def, if_pos hc] at hw0; omega
  have hn1 : ¬ is1100 (pos (k + 1)) := by
    intro hc; rw [w_def, if_pos hc] at hw1; omega
  have hn2 : ¬ is1100 (pos (k + 2)) := by
    intro hc; rw [w_def, if_pos hc] at hw2; omega
  have ht0 : tm (pos k) = 0 := by rw [w_def, if_neg hn0] at hw0; exact hw0
  have hp1 : pos (k + 1) = pos k + 1 := by rw [pos_succ, if_neg hn0]
  have ht1 : tm (pos k + 1) = 0 := by rw [w_def, if_neg hn1, hp1] at hw1; exact hw1
  have hp2 : pos (k + 2) = pos k + 2 := by rw [pos_succ, if_neg hn1, hp1]
  have ht2 : tm (pos k + 2) = 0 := by rw [w_def, if_neg hn2, hp2] at hw2; exact hw2
  exact no_three_zeros_tm (pos k) ⟨ht0, ht1, ht2⟩

private lemma infinite_w_one : Set.Infinite {k : ℕ | w k = 1} := by
  refine Set.infinite_of_forall_exists_gt fun m => ?_
  rcases exists_one_in_three (m + 1) with h | h | h
  · exact ⟨m + 1, h, by omega⟩
  · exact ⟨m + 2, h, by omega⟩
  · exact ⟨m + 3, h, by omega⟩

private lemma part1 (n : ℕ) (hn : 2 ≤ n) :
    a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 := by
  let p : ℕ → Prop := fun k => w k = 1
  have hinf : Set.Infinite {k | p k} := infinite_w_one
  set m := n - 2
  have hm1 : n - 1 = m + 1 := by omega
  have hm2 : n - 1 - 1 = m := by omega
  have ha1 : a n = Nat.nth p (m + 1) + 1 := by simp [a, p, hm1]
  have ha0 : a (n - 1) = Nat.nth p m + 1 := by simp [a, p, hm2]
  set x := Nat.nth p m
  set y := Nat.nth p (m + 1)
  have hxy : x < y := Nat.nth_strictMono hinf (Nat.lt_succ_self m)
  have hpx : p x := Nat.nth_mem_of_infinite hinf m
  have hex : ∃ z, x < z ∧ z ≤ x + 3 ∧ p z := by
    rcases exists_one_in_three (x + 1) with h | h | h
    · exact ⟨x + 1, by omega, by omega, h⟩
    · exact ⟨x + 2, by omega, by omega, h⟩
    · exact ⟨x + 3, by omega, by omega, h⟩
  rcases hex with ⟨z, hxz, hzle, hpz⟩
  have hcm : Nat.count p x = m := Nat.count_nth_of_infinite hinf m
  have hcz : m < Nat.count p z := by
    rw [← hcm]
    exact Nat.count_strict_mono hpx hxz
  have hyz : y ≤ z := by
    have h1 : y ≤ Nat.nth p (Nat.count p z) :=
      Nat.nth_monotone hinf (Nat.succ_le_of_lt hcz)
    rwa [Nat.nth_count hpz] at h1
  rw [ha1, ha0]
  omega

/-! ### Part 2: Exact counting identities and density `a n / n → 9 / 5` -/

private def C1100 (N : ℕ) : ℕ := ((Finset.range N).filter is1100).card

private def onesTM (N : ℕ) : ℕ := ((Finset.range N).filter (fun p => tm p = 1)).card

private def onesW (K : ℕ) : ℕ := ((Finset.range K).filter (fun j => w j = 1)).card

private def E (M : ℕ) : ℕ := ((Finset.range M).filter (fun k => tm k = tm (k + 1))).card

private lemma card_filter_range_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range (n + 1)).filter P).card =
      ((Finset.range n).filter P).card + if P n then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

private lemma C1100_succ (n : ℕ) :
    C1100 (n + 1) = C1100 n + if is1100 n then 1 else 0 :=
  card_filter_range_succ is1100 n

private lemma onesTM_succ (n : ℕ) :
    onesTM (n + 1) = onesTM n + if tm n = 1 then 1 else 0 :=
  card_filter_range_succ (fun p => tm p = 1) n

private lemma onesW_succ (n : ℕ) :
    onesW (n + 1) = onesW n + if w n = 1 then 1 else 0 :=
  card_filter_range_succ (fun j => w j = 1) n

private lemma E_succ (n : ℕ) :
    E (n + 1) = E n + if tm n = tm (n + 1) then 1 else 0 :=
  card_filter_range_succ (fun k => tm k = tm (k + 1)) n

private lemma pos_eq_add_three_C1100 (k : ℕ) :
    pos k = k + 3 * C1100 (pos k) := by
  induction k with
  | zero => simp [pos, C1100]
  | succ k ih =>
    rw [pos_succ]
    split_ifs with h
    · have ⟨h1, h2, h3⟩ := not_is1100_succ_of_is1100 h
      have hc : C1100 (pos k + 4) = C1100 (pos k) + 1 := by
        simp only [show pos k + 4 = pos k + 3 + 1 by omega, C1100_succ,
          show pos k + 3 = pos k + 2 + 1 by omega,
          show pos k + 2 = pos k + 1 + 1 by omega]
        simp [h, h1, h2, h3]
      omega
    · have hc : C1100 (pos k + 1) = C1100 (pos k) := by
        rw [C1100_succ, if_neg h]; omega
      omega

private lemma onesW_add_C1100 (k : ℕ) :
    onesW k + C1100 (pos k) = onesTM (pos k) := by
  induction k with
  | zero => simp [onesW, C1100, onesTM, pos]
  | succ k ih =>
    rw [onesW_succ, pos_succ, w_def]
    by_cases h : is1100 (pos k)
    · simp only [h, ↓reduceIte]
      have ⟨h1, h2, h3⟩ := not_is1100_succ_of_is1100 h
      have hc : C1100 (pos k + 4) = C1100 (pos k) + 1 := by
        simp only [show pos k + 4 = pos k + 3 + 1 by omega, C1100_succ,
          show pos k + 3 = pos k + 2 + 1 by omega,
          show pos k + 2 = pos k + 1 + 1 by omega]
        simp [h, h1, h2, h3]
      rcases h with ⟨ht0, ht1, ht2, ht3⟩
      have ho : onesTM (pos k + 4) = onesTM (pos k) + 2 := by
        simp only [show pos k + 4 = pos k + 3 + 1 by omega, onesTM_succ,
          show pos k + 3 = pos k + 2 + 1 by omega,
          show pos k + 2 = pos k + 1 + 1 by omega]
        simp [ht0, ht1, ht2, ht3]
      omega
    · simp only [h, ↓reduceIte]
      have hc : C1100 (pos k + 1) = C1100 (pos k) := by
        rw [C1100_succ, if_neg h]; omega
      rw [onesTM_succ, hc]
      omega

private lemma C1100_four_mul (M : ℕ) : C1100 (4 * M) = E M := by
  induction M with
  | zero => simp [C1100, E]
  | succ M ih =>
    rw [show 4 * (M + 1) = 4 * M + 3 + 1 by omega, C1100_succ,
        show 4 * M + 3 = 4 * M + 2 + 1 by omega, C1100_succ,
        show 4 * M + 2 = 4 * M + 1 + 1 by omega, C1100_succ,
        C1100_succ, E_succ, ih]
    have h0 : ¬ is1100 (4 * M) := by
      rw [show 4 * M = 2 * (2 * M) by omega]; exact not_is1100_even _
    have h2 : ¬ is1100 (4 * M + 2) := by
      rw [show 4 * M + 2 = 2 * (2 * M + 1) by omega]; exact not_is1100_even _
    have h1 : is1100 (4 * M + 1) ↔ tm M = 0 ∧ tm (M + 1) = 0 := is1100_four_mul_add_one M
    have h3 : is1100 (4 * M + 3) ↔ tm M = 1 ∧ tm (M + 1) = 1 := is1100_four_mul_add_three M
    have hm := tm_zero_or_one M
    have hm1 := tm_zero_or_one (M + 1)
    simp only [h0, h2, h1, h3, ↓reduceIte]
    rcases hm with hM | hM <;> rcases hm1 with hM1 | hM1 <;> simp [hM, hM1]

private lemma E_two_mul_add_one (M : ℕ) : E (2 * M + 1) = E (2 * M) := by
  rw [E_succ, if_neg (tm_pair_ne M)]
  omega

private lemma E_two_mul_add_E (M : ℕ) : E (2 * M) + E M = M := by
  induction M with
  | zero => simp [E]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, E_succ, E_two_mul_add_one, E_succ]
    have h : tm (2 * M + 1) = tm (2 * M + 1 + 1) ↔ tm M ≠ tm (M + 1) := by
      rw [tm_two_mul_add_one, show 2 * M + 1 + 1 = 2 * (M + 1) by omega, tm_two_mul]
      have hm := tm_lt_two M
      have hm1 := tm_lt_two (M + 1)
      omega
    simp only [h]
    split_ifs <;> omega

private lemma E_error_bound (M : ℕ) :
    |3 * (E M : ℤ) - (M : ℤ)| ≤ (Nat.log 2 M : ℤ) + 1 := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases eq_or_ne M 0 with rfl | hM
    · simp [E]
    · rcases Nat.even_or_odd' M with ⟨k, rfl | rfl⟩
      · have hkpos : 0 < k := by omega
        have hih := ih k (by omega)
        have hlog : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
          rw [Nat.log_of_one_lt_of_le (by omega) (by omega : 2 ≤ 2 * k),
              Nat.mul_div_cancel_left k (by omega)]
        have hE : (E (2 * k) : ℤ) = (k : ℤ) - (E k : ℤ) := by
          have := E_two_mul_add_E k; omega
        have hd : 3 * (E (2 * k) : ℤ) - ((2 * k : ℕ) : ℤ) = -(3 * (E k : ℤ) - (k : ℤ)) := by
          push_cast; omega
        rw [hd, abs_neg, hlog]
        push_cast
        omega
      · rcases eq_or_ne k 0 with rfl | hk0
        · rw [E_two_mul_add_one]; simp [E]
        · have hih := ih k (by omega)
          have hlog : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
            rw [Nat.log_of_one_lt_of_le (by omega) (by omega : 2 ≤ 2 * k + 1),
                show (2 * k + 1) / 2 = k by omega]
          have hE1 : E (2 * k + 1) = E (2 * k) := E_two_mul_add_one k
          have hE : (E (2 * k) : ℤ) = (k : ℤ) - (E k : ℤ) := by
            have := E_two_mul_add_E k; omega
          have hd : 3 * (E (2 * k + 1) : ℤ) - ((2 * k + 1 : ℕ) : ℤ) =
              -(3 * (E k : ℤ) - (k : ℤ)) - 1 := by
            rw [hE1]; push_cast; omega
          have htri : |-(3 * (E k : ℤ) - (k : ℤ)) - 1| ≤ |3 * (E k : ℤ) - (k : ℤ)| + 1 := by
            have := abs_add_le (-(3 * (E k : ℤ) - (k : ℤ))) (-1)
            rw [abs_neg] at this
            simpa [sub_eq_add_neg] using this
          rw [hd, hlog]
          push_cast
          omega

private lemma onesTM_two_mul (M : ℕ) : onesTM (2 * M) = M := by
  induction M with
  | zero => simp [onesTM]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, onesTM_succ, onesTM_succ, ih]
    have hsum := tm_pair_sum M
    have h0 := tm_zero_or_one (2 * M)
    have h1 := tm_zero_or_one (2 * M + 1)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h0, h1] at hsum ⊢

private lemma onesTM_error_bound (N : ℕ) :
    |2 * (onesTM N : ℤ) - (N : ℤ)| ≤ 1 := by
  rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
  · rw [onesTM_two_mul]; push_cast; norm_num
  · rw [onesTM_succ, onesTM_two_mul]
    split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> omega

private lemma C1100_error_bound (N : ℕ) :
    |12 * (C1100 N : ℤ) - (N : ℤ)| ≤ 4 * (Nat.log 2 N : ℤ) + 43 := by
  set M := N / 4
  have hle : 4 * M ≤ N := Nat.mul_div_le N 4
  have hlt : N ≤ 4 * M + 3 := by omega
  have hstep : ∀ n, C1100 n ≤ C1100 (n + 1) ∧ C1100 (n + 1) ≤ C1100 n + 1 := by
    intro n; rw [C1100_succ]; split_ifs <;> omega
  have hmono : ∀ a b, a ≤ b → C1100 a ≤ C1100 b ∧ C1100 b ≤ C1100 a + (b - a) := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; omega
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt'
      · omega
      · have ⟨h1, h2⟩ := ih (by omega)
        have ⟨h3, h4⟩ := hstep b
        omega
  have ⟨hc1, hc2⟩ := hmono (4 * M) N hle
  rw [C1100_four_mul] at hc1 hc2
  have hE := E_error_bound M
  have hlog : Nat.log 2 M ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
  rw [abs_le] at hE ⊢
  constructor <;> omega

private lemma sq_le_two_mul_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    match k with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num
    | k + 3 =>
      have h1 : (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := by ring_nf; nlinarith
      calc (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := h1
        _ ≤ 2 * (2 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 2 * 2 ^ (k + 3 + 1) := by ring

private lemma tendsto_log2_div_self :
    Tendsto (fun N : ℕ => (Nat.log 2 N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (2 / (N : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h0.sqrt
  refine squeeze_zero_norm' ?_ hsqrt
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
  have h1 : (Nat.log 2 N) ^ 2 ≤ 2 * N := by
    calc (Nat.log 2 N) ^ 2 ≤ 2 * 2 ^ (Nat.log 2 N) := sq_le_two_mul_pow _
      _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : ((Nat.log 2 N : ℝ) / (N : ℝ)) ^ 2 ≤ 2 / (N : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
    have h1' : ((Nat.log 2 N : ℝ) ^ 2) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
    nlinarith
  calc (Nat.log 2 N : ℝ) / (N : ℝ)
      = Real.sqrt (((Nat.log 2 N : ℝ) / (N : ℝ)) ^ 2) :=
        (Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) hNpos.le)).symm
    _ ≤ Real.sqrt (2 / (N : ℝ)) := Real.sqrt_le_sqrt h2

private lemma tendsto_C1100_div :
    Tendsto (fun N : ℕ => (C1100 N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 12)) := by
  have hbound : Tendsto (fun N : ℕ => (4 * ((Nat.log 2 N : ℝ) / (N : ℝ)) + 43 / (N : ℝ)) / 12)
      atTop (𝓝 0) := by
    have h1 := tendsto_log2_div_self
    have h2 : Tendsto (fun N : ℕ => (43 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have := ((h1.const_mul 4).add h2).div_const 12
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [norm_norm, Real.norm_eq_abs]
  have hC : |12 * (C1100 N : ℝ) - (N : ℝ)| ≤ 4 * (Nat.log 2 N : ℝ) + 43 := by
    exact_mod_cast C1100_error_bound N
  have hrew : (C1100 N : ℝ) / (N : ℝ) - 1 / 12 = (12 * (C1100 N : ℝ) - (N : ℝ)) / (12 * (N : ℝ)) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * (N : ℝ))]
  calc |12 * (C1100 N : ℝ) - (N : ℝ)| / (12 * (N : ℝ))
      ≤ (4 * (Nat.log 2 N : ℝ) + 43) / (12 * (N : ℝ)) :=
        div_le_div_of_nonneg_right hC (by positivity)
    _ = (4 * ((Nat.log 2 N : ℝ) / (N : ℝ)) + 43 / (N : ℝ)) / 12 := by
        field_simp

private lemma tendsto_onesTM_div :
    Tendsto (fun N : ℕ => (onesTM N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hbound : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) / 2) atTop (𝓝 (0 / 2)) := h1.div_const 2
    rw [zero_div] at h2
    exact h2.congr fun N => by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [norm_norm, Real.norm_eq_abs]
  have hO : |2 * (onesTM N : ℝ) - (N : ℝ)| ≤ 1 := by
    exact_mod_cast onesTM_error_bound N
  have hrew : (onesTM N : ℝ) / (N : ℝ) - 1 / 2 = (2 * (onesTM N : ℝ) - (N : ℝ)) / (2 * (N : ℝ)) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  exact div_le_div_of_nonneg_right hO (by positivity)

private lemma tendsto_pos_atTop : Tendsto pos atTop atTop :=
  tendsto_atTop_mono (fun k => by dsimp; have := pos_eq_add_three_C1100 k; omega) tendsto_id

private lemma tendsto_onesW_div :
    Tendsto (fun K : ℕ => (onesW K : ℝ) / (K : ℝ)) atTop (𝓝 (5 / 9)) := by
  have hC : Tendsto (fun K : ℕ => (C1100 (pos K) : ℝ) / (pos K : ℝ)) atTop (𝓝 (1 / 12)) :=
    tendsto_C1100_div.comp tendsto_pos_atTop
  have hO : Tendsto (fun K : ℕ => (onesTM (pos K) : ℝ) / (pos K : ℝ)) atTop (𝓝 (1 / 2)) :=
    tendsto_onesTM_div.comp tendsto_pos_atTop
  have hKdiv : Tendsto (fun K : ℕ => (K : ℝ) / (pos K : ℝ)) atTop (𝓝 (3 / 4)) := by
    have h1 : Tendsto (fun K : ℕ => 1 - 3 * ((C1100 (pos K) : ℝ) / (pos K : ℝ)))
        atTop (𝓝 (1 - 3 * (1 / 12))) :=
      tendsto_const_nhds.sub (hC.const_mul 3)
    rw [show (1 : ℝ) - 3 * (1 / 12) = 3 / 4 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hp : (pos K : ℝ) ≠ 0 := by
      have := pos_eq_add_three_C1100 K
      exact_mod_cast (by omega : pos K ≠ 0)
    have hpeq : (pos K : ℝ) = (K : ℝ) + 3 * (C1100 (pos K) : ℝ) := by
      exact_mod_cast pos_eq_add_three_C1100 K
    field_simp [hp]
    linarith
  have hWdiv : Tendsto (fun K : ℕ => (onesW K : ℝ) / (pos K : ℝ)) atTop (𝓝 (5 / 12)) := by
    have h1 : Tendsto (fun K : ℕ => (onesTM (pos K) : ℝ) / (pos K : ℝ) -
        (C1100 (pos K) : ℝ) / (pos K : ℝ)) atTop (𝓝 (1 / 2 - 1 / 12)) :=
      hO.sub hC
    rw [show (1 : ℝ) / 2 - 1 / 12 = 5 / 12 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hp : (pos K : ℝ) ≠ 0 := by
      have := pos_eq_add_three_C1100 K
      exact_mod_cast (by omega : pos K ≠ 0)
    have hweq : (onesW K : ℝ) + (C1100 (pos K) : ℝ) = (onesTM (pos K) : ℝ) := by
      exact_mod_cast onesW_add_C1100 K
    field_simp [hp]
    linarith
  have hquot := hWdiv.div hKdiv (by norm_num : (3 : ℝ) / 4 ≠ 0)
  rw [show (5 : ℝ) / 12 / (3 / 4) = 5 / 9 by norm_num] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hp : (pos K : ℝ) ≠ 0 := by
    have := pos_eq_add_three_C1100 K
    exact_mod_cast (by omega : pos K ≠ 0)
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  dsimp only [Pi.div_apply]
  field_simp [hp, hK0]

private lemma part2 : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 5)) := by
  let p : ℕ → Prop := fun k => w k = 1
  have hinf : Set.Infinite {k | p k} := infinite_w_one
  have hnth_ge : ∀ m, m ≤ Nat.nth p m := (Nat.nth_strictMono hinf).id_le
  have ha_sub_atTop : Tendsto (fun n : ℕ => a n - 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b =>
      Filter.eventually_atTop.mpr ⟨b + 1, fun n hn => by
        simp only [a, Nat.add_sub_cancel]
        change b ≤ Nat.nth p (n - 1)
        have := hnth_ge (n - 1)
        omega⟩
  have hcomp : Tendsto (fun n : ℕ => (onesW (a n - 1) : ℝ) / ((a n - 1 : ℕ) : ℝ))
      atTop (𝓝 (5 / 9)) :=
    tendsto_onesW_div.comp ha_sub_atTop
  have hones_eq : ∀ n, onesW (a n - 1) = n - 1 := by
    intro n
    simp only [a, Nat.add_sub_cancel, onesW]
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite hinf (n - 1)
  have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / ((a n - 1 : ℕ) : ℝ))
      atTop (𝓝 (5 / 9)) := by
    simpa [hones_eq] using hcomp
  have hinv : Tendsto (fun n : ℕ => ((a n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))
      atTop (𝓝 (9 / 5)) := by
    have := hratio.inv₀ (by norm_num : (5 : ℝ) / 9 ≠ 0)
    simpa [inv_div] using this
  have hinv_n : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hfactor : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv_n
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn0]
  have hlim := (hinv.mul hfactor).add hinv_n
  rw [mul_one, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have ha_ge : 1 ≤ a n := by simp [a]
  have ha_cast : (a n : ℝ) = ((a n - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub ha_ge, Nat.cast_one]; ring
  rw [ha_cast]
  field_simp [hn1, hn0]

end OMA.A285092Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285092.main :=
  ⟨OMA.A285092Proof.part1, OMA.A285092Proof.part2⟩
