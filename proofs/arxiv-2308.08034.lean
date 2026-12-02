import OMAStatements.S_arxiv_2308_08034
import Mathlib

open OMA.S_arxiv_2308_08034

namespace OMA.P_arxiv_2308_08034

/-! ### Lemma 3.1 -/

/-- Sum of the nonempty prefix products. -/
def P : List ℤ → ℤ
  | [] => 0
  | x :: c => x * (1 + P c)

/-- Sum of the products over nonempty contiguous blocks. -/
def T : List ℤ → ℤ
  | [] => 0
  | x :: c => T c + x * (1 + P c)

theorem P_append (c : List ℤ) (x : ℤ) : P (c ++ [x]) = P c + c.prod * x := by
  induction c with
  | nil => simp [P]
  | cons y c ih => simp only [List.cons_append, P, ih, List.prod_cons]; ring

theorem T_append (c : List ℤ) (x : ℤ) : T (c ++ [x]) = T c + x * (1 + P c.reverse) := by
  induction c with
  | nil => simp [T, P]
  | cons y c ih =>
    simp only [List.cons_append, T, ih, List.reverse_cons, P_append, P_append, List.prod_reverse]
    ring

theorem T_reverse (c : List ℤ) : T c.reverse = T c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [List.reverse_cons, T_append, ih, List.reverse_reverse]
    rfl

theorem altB_cons (b : ℤ) (l : List ℤ) : altB (b :: l) = b * altB l + (-1) ^ (l.length + 1) := by
  unfold altB
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.take_succ_cons, List.prod_cons, List.take_zero, List.prod_nil, mul_one,
    Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have : l.length + 1 - (m + 1) = l.length - m := by omega
  rw [this]; ring

theorem altSum_cons (b : ℤ) (l : List ℤ) : altSum (b :: l) = altB (b :: l) - altSum l := by
  unfold altSum
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.drop_succ_cons, List.drop_zero, pow_zero, one_mul, pow_succ, Finset.sum_neg_distrib]
  rw [show ∑ i ∈ Finset.range l.length, (-1) ^ i * (-1) * altB (List.drop i l) =
    -∑ i ∈ Finset.range l.length, (-1) ^ i * altB (List.drop i l) by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring]
  ring

theorem altB_eq (l : List ℤ) : altB l = (-1) ^ l.length * (1 + P (l.map (fun b => -b))) := by
  induction l with
  | nil => simp [altB, P]
  | cons b l ih =>
    rw [altB_cons, ih, List.map_cons, P, List.length_cons]
    ring

theorem altSum_eq (l : List ℤ) :
    altSum l = (-1) ^ l.length * (l.length + T (l.map (fun b => -b))) := by
  induction l with
  | nil => simp [altSum, T]
  | cons b l ih =>
    rw [altSum_cons, altB_eq, ih, List.map_cons, T, P, List.length_cons]
    push_cast
    ring

theorem altSum_reverse (l : List ℤ) : altSum l = altSum l.reverse := by
  rw [altSum_eq, altSum_eq, List.length_reverse, List.map_reverse, T_reverse]


/-! ### Sylvester's sequence -/

theorem syl_succ (j : ℕ) : sylvester (j + 1) = sylvester j * (sylvester j - 1) + 1 := rfl

theorem syl_ge (j : ℕ) : 2 ≤ sylvester j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [syl_succ]
    have : 1 ≤ sylvester j - 1 := by omega
    nlinarith

/-- `D n = s_0 ⋯ s_n`. -/
def D (n : ℕ) : ℕ := ∏ i ∈ Finset.range (n + 1), sylvester i

theorem syl_prod (n : ℕ) : sylvester (n + 1) = D n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hD : D (n + 1) = D n * sylvester (n + 1) := Finset.prod_range_succ _ _
    rw [syl_succ, hD, ih]
    simp only [Nat.add_sub_cancel]
    ring

theorem degree_eq (n : ℕ) : degree n = D n := by
  rw [degree, syl_prod]; simp

theorem D_pos (n : ℕ) : 0 < D n := Finset.prod_pos fun i _ => by have := syl_ge i; omega

theorem dvd_D (n i : ℕ) (hi : i ≤ n) : sylvester i ∣ D n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))

theorem D_div (n i : ℕ) (hi : i ≤ n) :
    D n / sylvester i = ∏ k ∈ (Finset.range (n + 1)).erase i, sylvester k := by
  show (∏ k ∈ Finset.range (n + 1), sylvester k) / sylvester i = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (by omega : i < n + 1))]
  have := syl_ge i
  rw [Nat.mul_div_cancel_left _ (by omega)]

theorem syl_coprime (i j : ℕ) (hij : i < j) : Nat.Coprime (sylvester i) (sylvester j) := by
  have h1 : sylvester i ∣ D (j - 1) := dvd_D _ _ (by omega)
  have h2 : sylvester j = D (j - 1) + 1 := by
    have := syl_prod (j - 1); rwa [show j - 1 + 1 = j by omega] at this
  rw [h2]
  rcases h1 with ⟨m, hm⟩
  rw [hm, Nat.Coprime, Nat.gcd_comm, Nat.gcd_mul_left_add_left]
  simp

theorem syl_coprime' (i j : ℕ) (hij : i ≠ j) : Nat.Coprime (sylvester i) (sylvester j) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact syl_coprime i j h
  · exact (syl_coprime j i h).symm

theorem mod8 (j : ℕ) : sylvester (2 * j + 1) % 8 = 3 ∧ sylvester (2 * j + 2) % 8 = 7 := by
  have step3 : ∀ s : ℕ, s % 8 = 3 → (s * (s - 1) + 1) % 8 = 7 := by
    intro s hs
    obtain ⟨q, rfl⟩ : ∃ q, s = 8 * q + 3 := ⟨s / 8, by omega⟩
    rw [show 8 * q + 3 - 1 = 8 * q + 2 by omega,
      show (8 * q + 3) * (8 * q + 2) + 1 = 7 + 8 * (8 * q * q + 5 * q) by ring,
      Nat.add_mul_mod_self_left]
  have step7 : ∀ s : ℕ, s % 8 = 7 → (s * (s - 1) + 1) % 8 = 3 := by
    intro s hs
    obtain ⟨q, rfl⟩ : ∃ q, s = 8 * q + 7 := ⟨s / 8, by omega⟩
    rw [show 8 * q + 7 - 1 = 8 * q + 6 by omega,
      show (8 * q + 7) * (8 * q + 6) + 1 = 3 + 8 * (8 * q * q + 13 * q + 5) by ring,
      Nat.add_mul_mod_self_left]
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    have a : sylvester (2 * (j + 1) + 1) % 8 = 3 := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring, syl_succ]; exact step7 _ ih.2
    refine ⟨a, ?_⟩
    rw [show 2 * (j + 1) + 2 = 2 * (j + 1) + 1 + 1 by ring, syl_succ]; exact step3 _ a

theorem syl_mono {a b : ℕ} (h : a ≤ b) : sylvester a ≤ sylvester b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rw [syl_succ]
    have := syl_ge m
    have : 1 ≤ sylvester m - 1 := by omega
    nlinarith

/-- Closed form of the last weight. -/
theorem lw_form (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : ℕ, (Even n ∧ sylvester n = 8 * t + 7 ∧ lastWeight n = 16 * t * t + 26 * t + 11) ∨
      (¬ Even n ∧ sylvester n = 8 * t + 3 ∧ lastWeight n = 16 * t * t + 6 * t + 1 ∧ 1 ≤ t) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h7 := (mod8 k').2
    rw [show 2 * k' + 2 = n by omega] at h7
    refine ⟨sylvester n / 8, Or.inl ⟨⟨k' + 1, hk⟩, by omega, ?_⟩⟩
    have hs : sylvester n = 8 * (sylvester n / 8) + 7 := by omega
    set t := sylvester n / 8
    rw [lastWeight, if_pos ⟨k' + 1, hk⟩, hs,
      show (8 * t + 7) ^ 2 = (8 * t + 7) + (64 * t * t + 104 * t + 42) by ring,
      Nat.add_sub_cancel_left,
      show 64 * t * t + 104 * t + 42 + 2 = 4 * (16 * t * t + 26 * t + 11) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h3 := (mod8 (k' + 1)).1
    rw [show 2 * (k' + 1) + 1 = n by omega] at h3
    have hne : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨k' + 1, hk⟩
    have hge : 43 ≤ sylvester n := by
      have := syl_mono (show 3 ≤ n by omega)
      have h3' : sylvester 3 = 43 := by decide
      omega
    refine ⟨sylvester n / 8, Or.inr ⟨hne, by omega, ?_, by omega⟩⟩
    have hs : sylvester n = 8 * (sylvester n / 8) + 3 := by omega
    set t := sylvester n / 8
    rw [lastWeight, if_neg hne, hs,
      show (8 * t + 3) ^ 2 = 3 * (8 * t + 3) + (64 * t * t + 24 * t) by ring,
      Nat.add_sub_cancel_left,
      show 64 * t * t + 24 * t + 4 = 4 * (16 * t * t + 6 * t + 1) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]

theorem recip (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / sylvester i = 1 - 1 / D n := by
  induction n with
  | zero => simp [D]; norm_num [show sylvester 0 = 2 from rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, syl_prod n, show D (n + 1) = D n * sylvester (n + 1) from
      Finset.prod_range_succ _ _, syl_prod n]
    have : (0 : ℚ) < D n := by exact_mod_cast D_pos n
    push_cast
    field_simp
    ring

theorem D_ge (n : ℕ) : 2 ^ 2 ^ n ≤ D n := by
  induction n with
  | zero => simp [D]; decide
  | succ n ih =>
    rw [show D (n + 1) = D n * sylvester (n + 1) from Finset.prod_range_succ _ _, syl_prod n,
      pow_succ, pow_mul, sq]
    calc 2 ^ 2 ^ n * 2 ^ 2 ^ n ≤ D n * D n := Nat.mul_le_mul ih ih
      _ ≤ D n * (D n + 1) := Nat.mul_le_mul_left _ (by omega)

theorem coprime_lw (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n) :
    Nat.Coprime (sylvester k) (lastWeight n) := by
  obtain ⟨t, ht⟩ := lw_form n hn
  have hsub : k < n → sylvester k ∣ sylvester n - 1 := by
    intro hkn
    have := syl_prod (n - 1)
    rw [show n - 1 + 1 = n by omega] at this
    rw [this, Nat.add_sub_cancel]
    exact dvd_D _ _ (by omega)
  set g := Nat.gcd (sylvester k) (lastWeight n) with hg
  have g1 : g ∣ lastWeight n := Nat.gcd_dvd_right _ _
  have g2 : g ∣ sylvester k := Nat.gcd_dvd_left _ _
  have hodd : Odd (lastWeight n) := by
    rcases ht with ⟨-, -, hl⟩ | ⟨-, -, hl, -⟩
    · exact ⟨8 * t * t + 13 * t + 5, by rw [hl]; ring⟩
    · exact ⟨8 * t * t + 3 * t, by rw [hl]; ring⟩
  have g4 : g ∣ 4 := by
    have g4l : g ∣ 4 * lastWeight n := Dvd.dvd.mul_left g1 4
    rcases ht with ⟨-, hs, hl⟩ | ⟨-, hs, hl, -⟩
    · have e : 4 * lastWeight n = (8 * t + 7) * (8 * t + 6) + 2 := by rw [hl]; ring
      have hM : g ∣ (8 * t + 7) * (8 * t + 6) := by
        rcases lt_or_eq_of_le hk with hkn | rfl
        · have := hsub hkn; rw [hs, show 8 * t + 7 - 1 = 8 * t + 6 by omega] at this
          exact Dvd.dvd.mul_left (g2.trans this) _
        · rw [hs] at g2; exact Dvd.dvd.mul_right g2 _
      rw [e] at g4l
      exact (Nat.dvd_add_right hM).mp g4l |>.trans (by norm_num)
    · rcases lt_or_eq_of_le hk with hkn | rfl
      · have e : 4 * lastWeight n = (8 * t + 2) * (8 * t + 1) + 2 := by rw [hl]; ring
        have := hsub hkn; rw [hs, show 8 * t + 3 - 1 = 8 * t + 2 by omega] at this
        have hM : g ∣ (8 * t + 2) * (8 * t + 1) := Dvd.dvd.mul_right (g2.trans this) _
        rw [e] at g4l
        exact (Nat.dvd_add_right hM).mp g4l |>.trans (by norm_num)
      · have e : 4 * lastWeight k = (8 * t + 3) * (8 * t) + 4 := by rw [hl]; ring
        rw [hs] at g2
        have hM : g ∣ (8 * t + 3) * (8 * t) := Dvd.dvd.mul_right g2 _
        rw [e] at g4l
        exact (Nat.dvd_add_right hM).mp g4l
  have godd : Odd g := Odd.of_dvd_nat hodd g1
  have hle : g ≤ 4 := Nat.le_of_dvd (by norm_num) g4
  have hpos : 0 < g := Nat.pos_of_dvd_of_pos g4 (by norm_num)
  show g = 1
  interval_cases g
  · rfl
  · exact absurd godd (by decide)
  · exact absurd g4 (by decide)
  · exact absurd godd (by decide)

end OMA.P_arxiv_2308_08034

open OMA.P_arxiv_2308_08034 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08034.main := by
  refine ⟨fun n hn => ?_, altSum_reverse⟩
  have hdeg := degree_eq n
  obtain ⟨t, ht⟩ := lw_form n hn
  have hw : ∀ i ≤ n, weight n i = D n / sylvester i := fun i hi => by
    rw [weight, if_pos hi, hdeg]
  have hwl : weight n (n + 1) = lastWeight n := by rw [weight, if_neg (by omega)]
  have hDq : (0 : ℚ) < D n := by exact_mod_cast D_pos n
  have hwq : ∀ i ≤ n, (weight n i : ℚ) = (D n : ℚ) / sylvester i := fun i hi => by
    rw [hw i hi, Nat.cast_div (dvd_D n i hi) (by have := syl_ge i; positivity)]
  have hsum : ∑ i ∈ Finset.range (n + 1), (weight n i : ℚ) = D n - 1 := by
    rw [Finset.sum_congr rfl fun i hi => hwq i (by simp at hi; omega)]
    have := recip n
    rw [show ∑ i ∈ Finset.range (n + 1), (D n : ℚ) / sylvester i =
      D n * ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / sylvester i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, this]
    field_simp
  have hprod : ∏ i ∈ Finset.range (n + 1), (weight n i : ℚ) = (D n : ℚ) ^ n := by
    rw [Finset.prod_congr rfl fun i hi => hwq i (by simp at hi; omega), Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_range]
    have : ∏ i ∈ Finset.range (n + 1), (sylvester i : ℚ) = D n := by rw [D]; push_cast; rfl
    rw [this, pow_succ]
    field_simp
  have hlw2 : 2 ≤ lastWeight n := by
    rcases ht with ⟨-, -, hl⟩ | ⟨-, -, hl, h1⟩
    · rw [hl]; omega
    · rw [hl]; nlinarith
  refine ⟨fun i hi => hdeg ▸ dvd_D n i hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases ht with ⟨he, hs, hl⟩ | ⟨he, hs, hl, -⟩
    · rw [if_pos he, hl, hs]; push_cast; ring
    · rw [if_neg he, hl, hs]; push_cast; ring
  · rcases ht with ⟨-, -, hl⟩ | ⟨-, -, hl, -⟩
    · exact ⟨8 * t * t + 13 * t + 5, by rw [hl]; ring⟩
    · exact ⟨8 * t * t + 3 * t, by rw [hl]; ring⟩
  · intro j hj
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro p hp hpg
    have hdvd : ∀ i ∈ (Finset.range (n + 2)).erase j, p ∣ weight n i :=
      fun i hi => hpg.trans (Finset.gcd_dvd hi)
    have hwp : ∀ i ≤ n, p ∣ weight n i → ∃ k ≤ n, k ≠ i ∧ p ∣ sylvester k := by
      intro i hi h
      rw [hw i hi, D_div n i hi] at h
      obtain ⟨k, hk, hpk⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
      rw [Finset.mem_erase, Finset.mem_range] at hk
      exact ⟨k, by omega, hk.1, hpk⟩
    by_cases hjn : j = n + 1
    · obtain ⟨k, hk, hk0, hpk⟩ := hwp 0 (by omega) (hdvd 0 (by simp; omega))
      obtain ⟨m, -, hmk, hpm⟩ := hwp k hk (hdvd k (by simp; omega))
      have hg := Nat.dvd_gcd hpm hpk
      rw [Nat.Coprime.gcd_eq_one (syl_coprime' m k hmk)] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
    · have hl := hdvd (n + 1) (by simp; omega)
      rw [hwl] at hl
      have hi : (if j = 0 then 1 else 0) ≤ n ∧ (if j = 0 then 1 else 0) ≠ j := by
        split_ifs <;> omega
      obtain ⟨k, hk, -, hpk⟩ := hwp _ hi.1 (hdvd _ (by simp; omega))
      have hg := Nat.dvd_gcd hpk hl
      rw [Nat.Coprime.gcd_eq_one (coprime_lw n hn k hk)] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
  · apply Int.cast_injective (α := ℚ)
    push_cast
    rw [Finset.sum_range_succ, hsum, hwl, hdeg]
    ring
  · rw [Finset.prod_range_succ, hprod, hwl, hdeg]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    have : (0 : ℚ) < lastWeight (m + 1) := by exact_mod_cast (by omega : 0 < lastWeight (m + 1))
    field_simp
  · rw [hdeg]
    apply one_div_lt_one_div_of_lt (by positivity)
    have h1 : D n ≤ D n ^ (n - 1) := Nat.le_self_pow (by omega) _
    have h2 := D_ge n
    have h3 : 2 ^ 2 ^ n < D n ^ (n - 1) * lastWeight n := by
      have := D_pos n
      nlinarith
    exact_mod_cast h3
