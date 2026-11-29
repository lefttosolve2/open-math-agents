import OMAStatements.S_oeis_a136774

namespace OMA.S_oeis_a136774

open Filter Topology Classical
open scoped BigOperators

/-! ### Part 1: Binary popcount, 2-adic valuation, and exact Legendre formula -/

private def pop : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + pop ((n + 1) / 2)
termination_by n => n

private def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0
termination_by n => n

private lemma pop_zero : pop 0 = 0 := by simp [pop]

private lemma pop_two_mul (n : ℕ) : pop (2 * n) = pop n := by
  cases n with
  | zero => simp [pop]
  | succ n =>
    have hsucc : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hsucc]
    conv_lhs => unfold pop
    have h1 : (2 * n + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [h1, h2, zero_add]

private lemma pop_two_mul_add_one (n : ℕ) : pop (2 * n + 1) = 1 + pop n := by
  conv_lhs => unfold pop
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]

private lemma pop_le (n : ℕ) : pop n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pop]
    | succ n =>
      conv_lhs => unfold pop
      have := ih ((n + 1) / 2) (by omega)
      omega

private lemma two_pow_pop_le (n : ℕ) : 2 ^ pop n ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [pop]
    | succ n =>
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h1 : n + 1 = 2 * m := by omega
        rw [h1, pop_two_mul]
        have hm_lt : m < n + 1 := by omega
        have := ih m hm_lt
        omega
      · rw [hm, pop_two_mul_add_one, add_comm 1, pow_succ']
        have hm_lt : m < n + 1 := by omega
        have := ih m hm_lt
        omega

private lemma v2_two_mul {n : ℕ} (hn : 0 < n) : v2 (2 * n) = 1 + v2 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsucc : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [hsucc]
  conv_lhs => unfold v2
  have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
  have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [if_pos h1, h2]

private lemma v2_two_mul_add_one (n : ℕ) : v2 (2 * n + 1) = 0 := by
  conv_lhs => unfold v2
  have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
  rw [if_neg h1]

private lemma v2_pow_two_mul_odd (m t : ℕ) : v2 (2 ^ m * (2 * t + 1)) = m := by
  induction m with
  | zero => simp [v2_two_mul_add_one]
  | succ m ih =>
    rw [pow_succ', mul_assoc, v2_two_mul (by positivity), ih]
    omega

private lemma pop_pow_two_mul_add (m t : ℕ) :
    pop (2 ^ m * (2 * t) + (2 ^ m - 1)) = pop t + m := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul, Nat.sub_self, add_zero, pop_two_mul]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) * (2 * t) + (2 ^ (m + 1) - 1) =
        2 * (2 ^ m * (2 * t) + (2 ^ m - 1)) + 1 := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ', mul_assoc]
      omega
    rw [h1, pop_two_mul_add_one, ih]
    omega

private lemma pop_add_v2_succ (k : ℕ) : pop (k + 1) + v2 (k + 1) = pop k + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk : k = 2 * m := by omega
      rw [hk, pop_two_mul, pop_two_mul_add_one, v2_two_mul_add_one]
      omega
    · rw [hm, pop_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        pop_two_mul, v2_two_mul (by omega)]
      have hrec := ih m (by omega)
      omega

private lemma v2_spec {n : ℕ} (hn : 0 < n) :
    ∃ u : ℕ, u % 2 = 1 ∧ n = 2 ^ v2 n * u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h1 : n = 2 * m := by omega
      have hm_pos : 0 < m := by omega
      rcases ih m (by omega) hm_pos with ⟨u, hu, hmu⟩
      refine ⟨u, hu, ?_⟩
      rw [h1, v2_two_mul hm_pos, add_comm 1, pow_succ', mul_assoc, ← hmu]
    · refine ⟨n, by omega, ?_⟩
      rw [hm, v2_two_mul_add_one, pow_zero, one_mul]

private lemma fact_two_part (k : ℕ) :
    ∃ u : ℕ, u % 2 = 1 ∧ k.factorial = 2 ^ (k - pop k) * u := by
  induction k with
  | zero => exact ⟨1, rfl, by simp [pop]⟩
  | succ k ih =>
    rcases ih with ⟨u1, hu1, hfact⟩
    rcases v2_spec (show 0 < k + 1 by omega) with ⟨u2, hu2, hk1⟩
    refine ⟨u1 * u2, by rw [Nat.mul_mod, hu1, hu2], ?_⟩
    have hsub : k + 1 - pop (k + 1) = (k - pop k) + v2 (k + 1) := by
      have h1 := pop_add_v2_succ k
      have h2 := pop_le k
      have h3 := pop_le (k + 1)
      omega
    rw [Nat.factorial_succ, hfact, hsub, pow_add]
    calc (k + 1) * (2 ^ (k - pop k) * u1)
        = (2 ^ v2 (k + 1) * u2) * (2 ^ (k - pop k) * u1) := by rw [← hk1]
      _ = 2 ^ (k - pop k) * 2 ^ v2 (k + 1) * (u1 * u2) := by ring

private lemma dvd_two_pow_mul_odd_iff {a b u : ℕ} (hu : u % 2 = 1) :
    2 ^ a ∣ 2 ^ b * u ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : 2 ^ (b + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    have h2 : 2 ^ (b + 1) ∣ 2 ^ b * u := dvd_trans h1 h
    rw [pow_succ] at h2
    have h3 : 2 ∣ u := (mul_dvd_mul_iff_left (pow_ne_zero b (by norm_num))).mp h2
    omega
  · intro hle
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hle) u

private def qFn (k : ℕ) : ℕ := (k - pop k) / 4

private lemma qFn_zero : qFn 0 = 0 := by unfold qFn; simp [pop_zero]

private lemma sub_pop_succ (k : ℕ) : (k + 1) - pop (k + 1) = (k - pop k) + v2 (k + 1) := by
  have h1 := pop_add_v2_succ k
  have h2 := pop_le k
  have h3 := pop_le (k + 1)
  omega

private lemma sub_pop_mono : Monotone (fun k => k - pop k) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [sub_pop_succ]; omega

private lemma qFn_mono : Monotone qFn := fun _ _ h => Nat.div_le_div_right (sub_pop_mono h)

private lemma missed_iff_forall_qFn_ne (m : ℕ) : Missed m ↔ ∀ k : ℕ, qFn k ≠ m := by
  unfold Missed
  have hiff : ∀ k : ℕ,
      (16 ^ m ∣ k.factorial ∧ ¬ 16 ^ (m + 1) ∣ k.factorial) ↔ qFn k = m := by
    intro k
    rcases fact_two_part k with ⟨u, hu, hfact⟩
    have h16 : ∀ r : ℕ, (16 : ℕ) ^ r = 2 ^ (4 * r) := fun r => by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [hfact, h16 m, h16 (m + 1), dvd_two_pow_mul_odd_iff hu, dvd_two_pow_mul_odd_iff hu]
    unfold qFn
    omega
  simp only [hiff, not_exists]

/-! ### Part 2: Exact counting of missed integers below `qFn N` -/

private lemma card_missed_lt_qFn (N : ℕ) :
    ((Finset.range (qFn N)).filter Missed).card =
      ∑ k ∈ Finset.range N, (qFn (k + 1) - qFn k - 1) := by
  have hbi :
      (Finset.range (qFn N)).filter Missed =
        (Finset.range N).biUnion fun k => Finset.Ioo (qFn k) (qFn (k + 1)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ioo,
      missed_iff_forall_qFn_ne]
    constructor
    · rintro ⟨hm_lt, hall⟩
      let S := (Finset.range N).filter fun k => qFn k < m
      have h0_mem : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, qFn_zero]
        have hm0 : m ≠ 0 := by have := (hall 0).symm; rwa [qFn_zero] at this
        have hN0 : N ≠ 0 := by intro h; subst h; simp [qFn_zero] at hm_lt
        omega
      have hne : S.Nonempty := ⟨0, h0_mem⟩
      set k := S.max' hne
      have hk_mem : k ∈ S := Finset.max'_mem S hne
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk_mem
      refine ⟨k, hk_mem.1, hk_mem.2, ?_⟩
      by_cases hk1 : k + 1 < N
      · have hnot : k + 1 ∉ S := fun h => by
          have := Finset.le_max' S (k + 1) h; omega
        simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hnot
        have hge : m ≤ qFn (k + 1) := hnot hk1
        have hne' : qFn (k + 1) ≠ m := hall (k + 1)
        omega
      · have hkN : k + 1 = N := by omega
        rw [hkN]; exact hm_lt
    · rintro ⟨k, hk, hlo, hhi⟩
      refine ⟨lt_of_lt_of_le hhi (qFn_mono (by omega)), fun j => ?_⟩
      intro heq
      by_cases hjk : j ≤ k
      · have := qFn_mono hjk; omega
      · have := qFn_mono (show k + 1 ≤ j by omega); omega
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => by rw [Nat.card_Ioo]
  · intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Ioo] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := qFn_mono (show k1 + 1 ≤ k2 by omega); omega
    · have := qFn_mono (show k2 + 1 ≤ k1 by omega); omega

/-! ### Part 3: Equidistribution of `pop t % 4` via `ℤ` 2-norm identity -/

private def popCnt (c T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => pop t % 4 = c).card

private lemma pop_pow_two_add (L t : ℕ) (ht : t < 2 ^ L) : pop (2 ^ L + t) = 1 + pop t := by
  induction L generalizing t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0
    have h1 : pop 1 = 1 := by
      have := pop_two_mul_add_one 0
      simpa [pop_zero] using this
    simp [h1, pop_zero]
  | succ L ih =>
    rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
    · have ht2 : t = 2 * m := by omega
      rw [ht2, pow_succ', ← mul_add, pop_two_mul, pop_two_mul]
      exact ih m (by rw [pow_succ'] at ht; omega)
    · rw [hm, pow_succ', show 2 * 2 ^ L + (2 * m + 1) = 2 * (2 ^ L + m) + 1 by omega,
        pop_two_mul_add_one, pop_two_mul_add_one, ih m (by rw [pow_succ'] at ht; omega)]

private lemma popCnt_one (c : ℕ) : popCnt c 1 = if c = 0 then 1 else 0 := by
  unfold popCnt
  rw [Finset.range_one, Finset.filter_singleton]
  have hp0 : pop 0 % 4 = 0 := by rw [pop_zero]
  rw [hp0]
  by_cases hc : c = 0
  · subst hc; simp
  · simp [hc, Ne.symm hc]

private lemma popCnt_pow_two_ident (L : ℕ) :
    (1 ≤ L →
      popCnt 0 (2 ^ L) + popCnt 2 (2 ^ L) = 2 ^ (L - 1) ∧
      popCnt 1 (2 ^ L) + popCnt 3 (2 ^ L) = 2 ^ (L - 1)) ∧
    (((popCnt 0 (2 ^ L) : ℤ) - (popCnt 2 (2 ^ L) : ℤ)) ^ 2 +
      ((popCnt 1 (2 ^ L) : ℤ) - (popCnt 3 (2 ^ L) : ℤ)) ^ 2 = (2 : ℤ) ^ L) := by
  have hstep : ∀ (L c : ℕ), c < 4 →
      popCnt c (2 ^ (L + 1)) = popCnt c (2 ^ L) + popCnt ((c + 3) % 4) (2 ^ L) := by
    intro L c hc
    unfold popCnt
    have hsplit : Finset.range (2 ^ (L + 1)) =
        Finset.range (2 ^ L) ∪ (Finset.range (2 ^ L)).image (fun t => 2 ^ L + t) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      rw [pow_succ']
      constructor
      · intro hx
        by_cases h : x < 2 ^ L
        · exact Or.inl h
        · exact Or.inr ⟨x - 2 ^ L, by omega, by omega⟩
      · rintro (h | ⟨t, ht, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (2 ^ L)).filter fun t => pop t % 4 = c)
        (((Finset.range (2 ^ L)).image (fun t => 2 ^ L + t)).filter fun t => pop t % 4 = c) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
      rcases hx2.1 with ⟨t, _, rfl⟩
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    congr 1
    refine Finset.card_bij (fun x _ => x - 2 ^ L) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx ⊢
      rcases hx.1 with ⟨t, ht, rfl⟩
      rw [Nat.add_sub_cancel_left]
      refine ⟨ht, ?_⟩
      have hp := pop_pow_two_add L t ht
      rw [hp] at hx
      omega
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_filter, Finset.mem_image] at hx1 hx2
      rcases hx1.1 with ⟨t1, _, rfl⟩
      rcases hx2.1 with ⟨t2, _, rfl⟩
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨2 ^ L + t, ?_, Nat.add_sub_cancel_left _ _⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      refine ⟨⟨t, ht.1, rfl⟩, ?_⟩
      rw [pop_pow_two_add L t ht.1]
      omega
  induction L with
  | zero =>
    refine ⟨fun h => by omega, ?_⟩
    simp [popCnt_one]
  | succ L ih =>
    have s0 : popCnt 0 (2 ^ (L + 1)) = popCnt 0 (2 ^ L) + popCnt 3 (2 ^ L) := hstep L 0 (by omega)
    have s1 : popCnt 1 (2 ^ (L + 1)) = popCnt 1 (2 ^ L) + popCnt 0 (2 ^ L) := hstep L 1 (by omega)
    have s2 : popCnt 2 (2 ^ (L + 1)) = popCnt 2 (2 ^ L) + popCnt 1 (2 ^ L) := hstep L 2 (by omega)
    have s3 : popCnt 3 (2 ^ (L + 1)) = popCnt 3 (2 ^ L) + popCnt 2 (2 ^ L) := hstep L 3 (by omega)
    constructor
    · intro _
      cases L with
      | zero =>
        simp only [pow_zero] at s0 s1 s2 s3
        simp only [Nat.add_sub_cancel, pow_zero]
        rw [s0, s1, s2, s3, popCnt_one, popCnt_one, popCnt_one, popCnt_one]
        decide
      | succ L =>
        have hprev := ih.1 (by omega)
        simp only [Nat.add_sub_cancel] at hprev ⊢
        have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := pow_succ' 2 L
        constructor
        · rw [s0, s2]; omega
        · rw [s1, s3]; omega
    · have hsq := ih.2
      rw [s0, s1, s2, s3]
      push_cast
      rw [show (2 : ℤ) ^ (L + 1) = 2 * (2 : ℤ) ^ L by ring]
      linarith [hsq]

private lemma popCnt_pow_two_err (L c : ℕ) (hL : 1 ≤ L) (hc : c < 4) :
    |4 * (popCnt c (2 ^ L) : ℝ) - (2 ^ L : ℝ)| ≤ 2 * Real.sqrt (2 ^ L : ℝ) := by
  cases L with
  | zero => omega
  | succ L =>
    have hident := popCnt_pow_two_ident (L + 1)
    obtain ⟨hsum02, hsum13⟩ := hident.1 (by omega)
    have hsq : ((popCnt 0 (2 ^ (L + 1)) : ℝ) - (popCnt 2 (2 ^ (L + 1)) : ℝ)) ^ 2 +
        ((popCnt 1 (2 ^ (L + 1)) : ℝ) - (popCnt 3 (2 ^ (L + 1)) : ℝ)) ^ 2 = (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast hident.2
    have hsum02' : (popCnt 0 (2 ^ (L + 1)) : ℝ) + (popCnt 2 (2 ^ (L + 1)) : ℝ) = (2 : ℝ) ^ L := by
      simpa using (show ((popCnt 0 (2 ^ (L + 1)) + popCnt 2 (2 ^ (L + 1)) : ℕ) : ℝ) =
        ((2 ^ L : ℕ) : ℝ) by exact_mod_cast hsum02)
    have hsum13' : (popCnt 1 (2 ^ (L + 1)) : ℝ) + (popCnt 3 (2 ^ (L + 1)) : ℝ) = (2 : ℝ) ^ L := by
      simpa using (show ((popCnt 1 (2 ^ (L + 1)) + popCnt 3 (2 ^ (L + 1)) : ℕ) : ℝ) =
        ((2 ^ L : ℕ) : ℝ) by exact_mod_cast hsum13)
    have hdiff_sq : (4 * (popCnt c (2 ^ (L + 1)) : ℝ) - (2 : ℝ) ^ (L + 1)) ^ 2 ≤
        4 * (2 : ℝ) ^ (L + 1) := by
      have h2L : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by ring
      interval_cases c
      · have heq : 4 * (popCnt 0 (2 ^ (L + 1)) : ℝ) - (2 : ℝ) ^ (L + 1) =
            2 * ((popCnt 0 (2 ^ (L + 1)) : ℝ) - (popCnt 2 (2 ^ (L + 1)) : ℝ)) := by linarith
        rw [heq]; nlinarith [sq_nonneg ((popCnt 1 (2 ^ (L + 1)) : ℝ) - (popCnt 3 (2 ^ (L + 1)) : ℝ))]
      · have heq : 4 * (popCnt 1 (2 ^ (L + 1)) : ℝ) - (2 : ℝ) ^ (L + 1) =
            2 * ((popCnt 1 (2 ^ (L + 1)) : ℝ) - (popCnt 3 (2 ^ (L + 1)) : ℝ)) := by linarith
        rw [heq]; nlinarith [sq_nonneg ((popCnt 0 (2 ^ (L + 1)) : ℝ) - (popCnt 2 (2 ^ (L + 1)) : ℝ))]
      · have heq : 4 * (popCnt 2 (2 ^ (L + 1)) : ℝ) - (2 : ℝ) ^ (L + 1) =
            -2 * ((popCnt 0 (2 ^ (L + 1)) : ℝ) - (popCnt 2 (2 ^ (L + 1)) : ℝ)) := by linarith
        rw [heq]; nlinarith [sq_nonneg ((popCnt 1 (2 ^ (L + 1)) : ℝ) - (popCnt 3 (2 ^ (L + 1)) : ℝ))]
      · have heq : 4 * (popCnt 3 (2 ^ (L + 1)) : ℝ) - (2 : ℝ) ^ (L + 1) =
            -2 * ((popCnt 1 (2 ^ (L + 1)) : ℝ) - (popCnt 3 (2 ^ (L + 1)) : ℝ)) := by linarith
        rw [heq]; nlinarith [sq_nonneg ((popCnt 0 (2 ^ (L + 1)) : ℝ) - (popCnt 2 (2 ^ (L + 1)) : ℝ))]
    have hsqrt : |4 * (popCnt c (2 ^ (L + 1)) : ℝ) - (2 : ℝ) ^ (L + 1)| ≤
        Real.sqrt (4 * (2 : ℝ) ^ (L + 1)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hdiff_sq
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt
    exact hsqrt

private lemma popCnt_err (T c : ℕ) (hc : c < 4) :
    |4 * (popCnt c T : ℝ) - (T : ℝ)| ≤ 10 * Real.sqrt (T : ℝ) := by
  induction T using Nat.strong_induction_on generalizing c with
  | h T ih =>
    by_cases hT2 : T < 2
    · interval_cases T
      · simp [popCnt]
      · interval_cases c <;> (simp [popCnt_one]; try norm_num)
    · set L := Nat.log 2 T
      have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
      have hT_lt : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
      set T' := T - 2 ^ L
      have hT'_lt : T' < 2 ^ L := by rw [pow_succ'] at hT_lt; omega
      have h2T'_lt : 2 * T' < T := by rw [pow_succ'] at hT_lt; omega
      have hsplit_cnt : popCnt c T = popCnt c (2 ^ L) + popCnt ((c + 3) % 4) T' := by
        unfold popCnt
        have hsplit : Finset.range T =
            Finset.range (2 ^ L) ∪ (Finset.range T').image (fun t => 2 ^ L + t) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
          constructor
          · intro hx
            by_cases h : x < 2 ^ L
            · exact Or.inl h
            · exact Or.inr ⟨x - 2 ^ L, by omega, by omega⟩
          · rintro (h | ⟨t, ht, rfl⟩) <;> omega
        have hdisj : Disjoint ((Finset.range (2 ^ L)).filter fun t => pop t % 4 = c)
            (((Finset.range T').image (fun t => 2 ^ L + t)).filter fun t => pop t % 4 = c) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hx1 hx2
          rcases hx2.1 with ⟨t, _, rfl⟩
          omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
        congr 1
        refine Finset.card_bij (fun x _ => x - 2 ^ L) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hx ⊢
          rcases hx.1 with ⟨t, ht, rfl⟩
          rw [Nat.add_sub_cancel_left]
          refine ⟨ht, ?_⟩
          have hp := pop_pow_two_add L t (lt_trans ht hT'_lt)
          rw [hp] at hx
          omega
        · intro x1 hx1 x2 hx2 heq
          simp only [Finset.mem_filter, Finset.mem_image] at hx1 hx2
          rcases hx1.1 with ⟨t1, _, rfl⟩
          rcases hx2.1 with ⟨t2, _, rfl⟩
          omega
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          refine ⟨2 ^ L + t, ?_, Nat.add_sub_cancel_left _ _⟩
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
          refine ⟨⟨t, ht.1, rfl⟩, ?_⟩
          rw [pop_pow_two_add L t (lt_trans ht.1 hT'_lt)]
          omega
      have h1 := popCnt_pow_two_err L c hL1 hc
      have h2 := ih T' (by omega) ((c + 3) % 4) (Nat.mod_lt _ (by norm_num))
      have hT_eq : (T : ℝ) = (2 ^ L : ℝ) + (T' : ℝ) := by
        exact_mod_cast (show T = 2 ^ L + T' by omega)
      have hsqrt1 : Real.sqrt (2 ^ L : ℝ) ≤ Real.sqrt (T : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast h2L_le)
      have hsqrt2 : 10 * Real.sqrt (T' : ℝ) ≤ 8 * Real.sqrt (T : ℝ) := by
        have hle : (T' : ℝ) ≤ (T : ℝ) / 2 := by
          have : (2 : ℝ) * (T' : ℝ) ≤ (T : ℝ) := by exact_mod_cast (le_of_lt h2T'_lt)
          linarith
        have hsq1 : (10 * Real.sqrt (T' : ℝ)) ^ 2 ≤ (8 * Real.sqrt (T : ℝ)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          linarith
        nlinarith [Real.sqrt_nonneg (T' : ℝ), Real.sqrt_nonneg (T : ℝ)]
      have htri : |4 * (popCnt c T : ℝ) - (T : ℝ)| ≤
          |4 * (popCnt c (2 ^ L) : ℝ) - (2 ^ L : ℝ)| +
          |4 * (popCnt ((c + 3) % 4) T' : ℝ) - (T' : ℝ)| := by
        rw [hsplit_cnt, Nat.cast_add, hT_eq]
        have : 4 * ((popCnt c (2 ^ L) : ℝ) + (popCnt ((c + 3) % 4) T' : ℝ)) -
            ((2 ^ L : ℝ) + (T' : ℝ)) =
            (4 * (popCnt c (2 ^ L) : ℝ) - (2 ^ L : ℝ)) +
            (4 * (popCnt ((c + 3) % 4) T' : ℝ) - (T' : ℝ)) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith

/-! ### Part 4: Summing skips over `m ≥ 5` to prove `countMissed (qFn N) = N / 64 + O(√N)` -/

private lemma sum_j_div_two_pow (K : ℕ) :
    ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j =
      4 - (2 * (K : ℝ) + 4) / (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    push_cast
    ring

private lemma sum_j_mul_three_quarters_le (K : ℕ) :
    ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ j ≤ 16 := by
  have heq : ∀ K : ℕ,
      ∑ j ∈ Finset.range K, ((j + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ j =
        16 - (4 * (K : ℝ) + 16) * (3 / 4 : ℝ) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [heq K]
  have : (0 : ℝ) ≤ (4 * (K : ℝ) + 16) * (3 / 4 : ℝ) ^ K := by positivity
  linarith

private lemma pow_four_le_const_two_pow (L : ℕ) : (L : ℝ) ^ 4 ≤ 625 * (2 : ℝ) ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
    by_cases hL : L < 6
    · interval_cases L <;> norm_num
    · have hL6 : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 6 ≤ L by omega)
      have h2L : ((L : ℝ) + 1) ^ 4 ≤ 2 * (L : ℝ) ^ 4 := by
        have hdiff : 2 * (L : ℝ) ^ 4 - ((L : ℝ) + 1) ^ 4 =
            ((L : ℝ) - 6) * ((L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 2 + 6 * (L : ℝ) + 32) + 191 := by ring
        have hpos : 0 ≤ ((L : ℝ) - 6) * ((L : ℝ) ^ 3 + 2 * (L : ℝ) ^ 2 + 6 * (L : ℝ) + 32) := by
          have : 0 ≤ (L : ℝ) - 6 := by linarith
          positivity
        linarith
      push_cast
      rw [show (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L by ring]
      linarith

private lemma tm_err (N m : ℕ) :
    |(((N / 2 ^ m + 1) / 2 : ℕ) : ℝ) / 4 - (N : ℝ) / (2 : ℝ) ^ (m + 3)| ≤ 1 := by
  set Tm := (N / 2 ^ m + 1) / 2
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hq_le : ((N / 2 ^ m : ℕ) : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ m := by
    rw [le_div_iff₀ h2m_pos]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N (2 ^ m))
  have hq_ge : (N : ℝ) / (2 : ℝ) ^ m - 1 ≤ ((N / 2 ^ m : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ h2m_pos]
    have h1 : N ≤ (N / 2 ^ m + 1) * 2 ^ m := by
      have := Nat.lt_div_mul_add (a := N) (b := 2 ^ m) (by positivity)
      have : N / 2 ^ m * 2 ^ m + 2 ^ m = (N / 2 ^ m + 1) * 2 ^ m := by ring
      omega
    exact_mod_cast h1
  have hTm_lo : (((N / 2 ^ m : ℕ) : ℝ)) / 2 ≤ (Tm : ℝ) := by
    have h2 : N / 2 ^ m ≤ 2 * Tm := by dsimp only [Tm]; omega
    have h2' : ((N / 2 ^ m : ℕ) : ℝ) ≤ 2 * (Tm : ℝ) := by exact_mod_cast h2
    linarith
  have hTm_hi : (Tm : ℝ) ≤ (((N / 2 ^ m : ℕ) : ℝ) + 1) / 2 := by
    have h2 : 2 * Tm ≤ N / 2 ^ m + 1 := by dsimp only [Tm]; omega
    have h2' : 2 * (Tm : ℝ) ≤ ((N / 2 ^ m : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    linarith
  have hpow : (2 : ℝ) ^ (m + 3) = (2 : ℝ) ^ m * 8 := by ring
  have hdiv8 : (N : ℝ) / (2 : ℝ) ^ (m + 3) = ((N : ℝ) / (2 : ℝ) ^ m) / 8 := by
    rw [hpow, div_div]
  rw [hdiv8, abs_le]
  constructor <;> linarith only [hq_le, hq_ge, hTm_lo, hTm_hi]

private lemma inner_sum_err (N L m : ℕ) (h2L_le : 2 ^ L ≤ N) (hm : m ∈ Finset.Icc 5 L) :
    |(∑ t ∈ Finset.range ((N / 2 ^ m + 1) / 2),
        (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) : ℕ) -
      ((m - 4 : ℕ) : ℝ) * (N : ℝ) / (2 : ℝ) ^ (m + 3)| ≤
    ((m - 4 : ℕ) : ℝ) * (1 + 10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m) := by
  rw [Finset.mem_Icc] at hm
  set Tm := (N / 2 ^ m + 1) / 2
  let val (c : ℕ) : ℕ := ((4 - (m + 1 + c) % 4) % 4 + m) / 4 - 1
  have hgroup :
      ∑ t ∈ Finset.range Tm, (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) =
      ∑ c ∈ Finset.range 4, popCnt c Tm * val c := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.range Tm) (t := Finset.range 4)
      (g := fun t => pop t % 4)
      (fun t _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
      (f := fun t => ((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1)
    rw [← hfib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have heq : ∀ t ∈ (Finset.range Tm).filter (fun t => pop t % 4 = c),
        ((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1 = val c := by
      intro t ht
      have hc := (Finset.mem_filter.mp ht).2
      dsimp only [val]
      have hmod : (m + 1 + pop t) % 4 = (m + 1 + c) % 4 := by omega
      rw [hmod]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
    rfl
  have hval_sum : ∑ c ∈ Finset.range 4, val c = m - 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, val]
    omega
  rw [hgroup, Nat.cast_sum]
  have hsum_val_R : ∑ c ∈ Finset.range 4, (val c : ℝ) = ((m - 4 : ℕ) : ℝ) := by
    exact_mod_cast hval_sum
  have hmain_split :
      (∑ c ∈ Finset.range 4, ((popCnt c Tm * val c : ℕ) : ℝ)) -
        ((m - 4 : ℕ) : ℝ) * (N : ℝ) / (2 : ℝ) ^ (m + 3) =
      (∑ c ∈ Finset.range 4,
        (4 * (popCnt c Tm : ℝ) - (Tm : ℝ)) * ((val c : ℝ) / 4)) +
      ((m - 4 : ℕ) : ℝ) * ((Tm : ℝ) / 4 - (N : ℝ) / (2 : ℝ) ^ (m + 3)) := by
    have h1 :
        ∑ c ∈ Finset.range 4,
          (4 * (popCnt c Tm : ℝ) - (Tm : ℝ)) * ((val c : ℝ) / 4) =
        (∑ c ∈ Finset.range 4, ((popCnt c Tm * val c : ℕ) : ℝ)) -
        ((m - 4 : ℕ) : ℝ) * ((Tm : ℝ) / 4) := by
      have hterm : ∀ c ∈ Finset.range 4,
          (4 * (popCnt c Tm : ℝ) - (Tm : ℝ)) * ((val c : ℝ) / 4) =
          ((popCnt c Tm * val c : ℕ) : ℝ) - (val c : ℝ) * ((Tm : ℝ) / 4) := by
        intro c _; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_val_R]
    have h2 : ((m - 4 : ℕ) : ℝ) * (N : ℝ) / (2 : ℝ) ^ (m + 3) =
        ((m - 4 : ℕ) : ℝ) * ((N : ℝ) / (2 : ℝ) ^ (m + 3)) := by ring
    linarith
  rw [hmain_split]
  have hT_err : |(Tm : ℝ) / 4 - (N : ℝ) / (2 : ℝ) ^ (m + 3)| ≤ 1 := tm_err N m
  have hTm_le : (Tm : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ m := by
    have h1 : Tm ≤ N / 2 ^ m := by
      have : 1 ≤ N / 2 ^ m := Nat.div_pos (le_trans (Nat.pow_le_pow_right (by norm_num) hm.2) h2L_le) (by positivity)
      dsimp only [Tm]; omega
    calc (Tm : ℝ) ≤ ((N / 2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ (N : ℝ) / (2 : ℝ) ^ m := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N (2 ^ m))
  have hsqrt_Tm : Real.sqrt (Tm : ℝ) ≤ Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m := by
    have h1 : Real.sqrt (Tm : ℝ) ≤ Real.sqrt ((N : ℝ) / (2 : ℝ) ^ m) :=
      Real.sqrt_le_sqrt hTm_le
    have hsqrt2m : Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
      rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) m), ← pow_mul, mul_comm m 2,
        pow_mul, Real.sq_sqrt (by norm_num)]
    rw [Real.sqrt_div (Nat.cast_nonneg _), hsqrt2m] at h1
    have hsq2 : 1 / Real.sqrt 2 ≤ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have h : (1 : ℝ) ^ 2 ≤ ((3 / 4 : ℝ) * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    calc Real.sqrt (Tm : ℝ)
        ≤ Real.sqrt (N : ℝ) / (Real.sqrt 2) ^ m := h1
      _ = Real.sqrt (N : ℝ) * (1 / Real.sqrt 2) ^ m := by rw [div_pow, one_pow]; ring
      _ ≤ Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m := by
          gcongr
  have hpart1 :
      |∑ c ∈ Finset.range 4, (4 * (popCnt c Tm : ℝ) - (Tm : ℝ)) * ((val c : ℝ) / 4)| ≤
      ((m - 4 : ℕ) : ℝ) * (10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m) := by
    calc |∑ c ∈ Finset.range 4, (4 * (popCnt c Tm : ℝ) - (Tm : ℝ)) * ((val c : ℝ) / 4)|
        ≤ ∑ c ∈ Finset.range 4,
            |(4 * (popCnt c Tm : ℝ) - (Tm : ℝ)) * ((val c : ℝ) / 4)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ Finset.range 4, (10 * Real.sqrt (Tm : ℝ)) * ((val c : ℝ) / 4) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [Finset.mem_range] at hc
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (val c : ℝ) / 4)]
          exact mul_le_mul_of_nonneg_right (popCnt_err Tm c hc) (by positivity)
      _ = ((m - 4 : ℕ) : ℝ) * (10 * Real.sqrt (Tm : ℝ) / 4) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, hsum_val_R]; ring
      _ ≤ ((m - 4 : ℕ) : ℝ) * (10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m) := by
          gcongr
          have hnn : (0 : ℝ) ≤ Real.sqrt (Tm : ℝ) := Real.sqrt_nonneg _
          linarith only [hsqrt_Tm, hnn]
  have hpart2 :
      |((m - 4 : ℕ) : ℝ) * ((Tm : ℝ) / 4 - (N : ℝ) / (2 : ℝ) ^ (m + 3))| ≤
      ((m - 4 : ℕ) : ℝ) * 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hT_err (Nat.cast_nonneg _)
  refine (abs_add_le _ _).trans ?_
  linarith only [hpart1, hpart2]

private lemma skips_decomp (N : ℕ) :
    ∑ k ∈ Finset.range N, (qFn (k + 1) - qFn k - 1) =
    ∑ m ∈ Finset.Icc 5 (Nat.log 2 N),
      ∑ t ∈ Finset.range ((N / 2 ^ m + 1) / 2),
        (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) := by
  set L := Nat.log 2 N
  let Tm (m : ℕ) : ℕ := (N / 2 ^ m + 1) / 2
  have hskip_val : ∀ k : ℕ,
      qFn (k + 1) - qFn k - 1 = ((k - pop k) % 4 + v2 (k + 1)) / 4 - 1 := by
    intro k
    unfold qFn
    rw [sub_pop_succ]
    omega
  have hskip_zero_of_le4 : ∀ k : ℕ, v2 (k + 1) ≤ 4 → qFn (k + 1) - qFn k - 1 = 0 := by
    intro k hv
    rw [hskip_val]
    omega
  have hfilt :
      ∑ k ∈ Finset.range N, (qFn (k + 1) - qFn k - 1) =
      ∑ k ∈ (Finset.range N).filter (fun k => 5 ≤ v2 (k + 1)), (qFn (k + 1) - qFn k - 1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, not_and, not_le] at hk
    have hv : v2 (k + 1) ≤ 4 := by
      by_contra h; exact absurd (hk (by assumption)) (by omega)
    exact hskip_zero_of_le4 k hv
  rw [hfilt]
  rw [Finset.sum_sigma' (Finset.Icc 5 L) (fun m => Finset.range (Tm m))
    (fun m t => ((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1)]
  refine Finset.sum_nbij'
    (fun k => ⟨v2 (k + 1), ((k + 1) / 2 ^ v2 (k + 1)) / 2⟩)
    (fun s => 2 ^ s.1 * (2 * s.2 + 1) - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    rcases v2_spec (show 0 < k + 1 by omega) with ⟨u, hu, heq⟩
    set m := v2 (k + 1)
    have hv_le : m ≤ L := by
      have hpow_le : 2 ^ m ≤ N := by
        have hu1 : 1 ≤ u := by omega
        have : 2 ^ m ≤ k + 1 := by rw [heq]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact Nat.le_log_of_pow_le (by norm_num) hpow_le
    refine ⟨⟨hk.2, hv_le⟩, ?_⟩
    dsimp only [Tm]
    have hdiv : (k + 1) / 2 ^ m = u := by
      rw [heq, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hdiv]
    have hu_le : u ≤ N / 2 ^ m := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, ← heq]
      omega
    omega
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases s with ⟨m, t⟩
    dsimp only [Tm] at hs ⊢
    have hpos : 1 ≤ 2 ^ m * (2 * t + 1) := Nat.mul_pos (by positivity) (by omega)
    have hleN : 2 ^ m * (2 * t + 1) ≤ N := by
      have h2t1 : 2 * t + 1 ≤ N / 2 ^ m := by omega
      calc 2 ^ m * (2 * t + 1) ≤ 2 ^ m * (N / 2 ^ m) := Nat.mul_le_mul_left _ h2t1
        _ ≤ N := Nat.mul_div_le N (2 ^ m)
    refine ⟨by omega, ?_⟩
    rw [show 2 ^ m * (2 * t + 1) - 1 + 1 = 2 ^ m * (2 * t + 1) by omega, v2_pow_two_mul_odd]
    exact hs.1.1
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rcases v2_spec (show 0 < k + 1 by omega) with ⟨u, hu, heq⟩
    set m := v2 (k + 1)
    have hdiv : (k + 1) / 2 ^ m = u := by
      rw [heq, Nat.mul_div_cancel_left _ (by positivity)]
    dsimp only
    rw [hdiv, show 2 * (u / 2) + 1 = u by omega, ← heq]
    omega
  · intro s hs
    rcases s with ⟨m, t⟩
    dsimp only
    have hpos : 1 ≤ 2 ^ m * (2 * t + 1) := Nat.mul_pos (by positivity) (by omega)
    have hadd : 2 ^ m * (2 * t + 1) - 1 + 1 = 2 ^ m * (2 * t + 1) := by omega
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · dsimp; rw [hadd, v2_pow_two_mul_odd]
    · dsimp; rw [hadd, v2_pow_two_mul_odd, Nat.mul_div_cancel_left _ (by positivity)]; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rcases v2_spec (show 0 < k + 1 by omega) with ⟨u, hu, heq⟩
    set m := v2 (k + 1)
    set t := u / 2
    have hu_eq : u = 2 * t + 1 := by omega
    have hdiv : (k + 1) / 2 ^ m = 2 * t + 1 := by
      rw [heq, Nat.mul_div_cancel_left _ (by positivity), hu_eq]
    have hk_eq : k = 2 ^ m * (2 * t) + (2 ^ m - 1) := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : k + 1 = 2 ^ m * (2 * t) + 2 ^ m := by
        rw [heq, hu_eq]; ring
      omega
    have hpop_k : pop k = pop t + m := by rw [hk_eq, pop_pow_two_mul_add]
    have hmod4 : (k - pop k) % 4 = (4 - (m + 1 + pop t) % 4) % 4 := by
      have h4dvd : 4 ∣ 2 ^ m := by
        have : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
        simpa using this
      rcases h4dvd with ⟨q, hq⟩
      have hkle : pop k ≤ k := pop_le k
      have h4 : (k + 1) % 4 = 0 := by
        have hsum_k : k + 1 = 4 * (q * (2 * t + 1)) := by rw [heq, hu_eq, hq]; ring
        omega
      omega
    rw [hskip_val, hmod4]
    dsimp only
    rw [hdiv, show (2 * t + 1) / 2 = t by omega]

private lemma sum_skips_main_bound (N : ℕ) (hN : 32 ≤ N) :
    |(∑ k ∈ Finset.range N, (qFn (k + 1) - qFn k - 1) : ℕ) - (N : ℝ) / 64| ≤
      200 * Real.sqrt (N : ℝ) := by
  set L := Nat.log 2 N
  have hL5 : 5 ≤ L := by
    have : 2 ^ 5 ≤ N := by norm_num; exact hN
    exact Nat.le_log_of_pow_le (by norm_num) this
  have h2L_le : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  let Tm (m : ℕ) : ℕ := (N / 2 ^ m + 1) / 2
  have hdecomp :
      ∑ k ∈ Finset.range N, (qFn (k + 1) - qFn k - 1) =
      ∑ m ∈ Finset.Icc 5 L,
        ∑ t ∈ Finset.range (Tm m),
          (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) := skips_decomp N
  have hinner_err : ∀ m ∈ Finset.Icc 5 L,
      |(∑ t ∈ Finset.range (Tm m),
          (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) : ℕ) -
        ((m - 4 : ℕ) : ℝ) * (N : ℝ) / (2 : ℝ) ^ (m + 3)| ≤
      ((m - 4 : ℕ) : ℝ) * (1 + 10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m) :=
    fun m hm => inner_sum_err N L m h2L_le hm
  -- Now sum over m ∈ Icc 5 L!
  rw [hdecomp, Nat.cast_sum]
  have hmain_sum :
      ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (N : ℝ) / (2 : ℝ) ^ (m + 3) =
      (N : ℝ) / 64 - (N : ℝ) * (2 * ((L - 4 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ (L + 4) := by
    have hshift :
        ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (N : ℝ) / (2 : ℝ) ^ (m + 3) =
        ((N : ℝ) / 256) * ∑ j ∈ Finset.range (L - 4), ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun m => m - 5) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
      · intro m1 hm1 m2 hm2 h
        dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 5, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        rw [show m - 5 + 1 = m - 4 by omega, show m + 3 = (m - 5) + 8 by omega, pow_add]
        norm_num; ring
    rw [hshift, sum_j_div_two_pow]
    have hpow : (2 : ℝ) ^ (L + 4) = 256 * (2 : ℝ) ^ (L - 4) := by
      rw [show L + 4 = (L - 4) + 8 by omega, pow_add]; norm_num; ring
    rw [hpow]; ring
  have htri :
      |(∑ m ∈ Finset.Icc 5 L,
          ((∑ t ∈ Finset.range (Tm m), (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) : ℕ) : ℝ)) -
        (N : ℝ) / 64| ≤
      (∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (1 + 10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m)) +
      (N : ℝ) * (2 * ((L - 4 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ (L + 4) := by
    have hrew :
        (∑ m ∈ Finset.Icc 5 L,
          ((∑ t ∈ Finset.range (Tm m), (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) : ℕ) : ℝ)) -
        (N : ℝ) / 64 =
        (∑ m ∈ Finset.Icc 5 L,
          (((∑ t ∈ Finset.range (Tm m), (((4 - (m + 1 + pop t) % 4) % 4 + m) / 4 - 1) : ℕ) : ℝ) -
            ((m - 4 : ℕ) : ℝ) * (N : ℝ) / (2 : ℝ) ^ (m + 3))) -
        (N : ℝ) * (2 * ((L - 4 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ (L + 4) := by
      rw [Finset.sum_sub_distrib, hmain_sum]; ring
    rw [hrew]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hinner_err)
    · rw [abs_of_nonneg (by positivity)]
  -- Bound the 3 simple pieces by multiples of √N!
  have hL2_le : (L : ℝ) ^ 2 ≤ 25 * Real.sqrt (N : ℝ) := by
    have h4 := pow_four_le_const_two_pow L
    have h2LN : (2 : ℝ) ^ L ≤ (N : ℝ) := by exact_mod_cast h2L_le
    have hsq : ((L : ℝ) ^ 2) ^ 2 ≤ (25 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith
    nlinarith [sq_nonneg (L : ℝ), Real.sqrt_nonneg (N : ℝ)]
  have hL_le_sqrt : (L : ℝ) ≤ 25 * Real.sqrt (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  have hB1 : ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) ≤ (L : ℝ) ^ 2 := by
    calc ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ)
        ≤ ∑ _m ∈ Finset.Icc 5 L, (L : ℝ) := Finset.sum_le_sum fun m hm => by
          rw [Finset.mem_Icc] at hm; exact_mod_cast (show m - 4 ≤ L by omega)
      _ = ((Finset.Icc 5 L).card : ℝ) * (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (L : ℝ) := by
          gcongr; rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - 5 ≤ L by omega)
      _ = (L : ℝ) ^ 2 := by ring
  have hB2 : ∑ m ∈ Finset.Icc 5 L,
      ((m - 4 : ℕ) : ℝ) * (10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m) ≤
      160 * Real.sqrt (N : ℝ) := by
    have hshift :
        ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m ≤ 16 := by
      have h1 : ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m ≤
          ∑ j ∈ Finset.range (L - 4), ((j + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ j := by
        have heq : ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m =
            (3 / 4 : ℝ) ^ 5 * ∑ j ∈ Finset.range (L - 4), ((j + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun m => m - 5) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
          · intro m1 hm1 m2 hm2 h
            dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_range] at hj
            exact ⟨j + 5, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
          · intro m hm
            rw [Finset.mem_Icc] at hm
            have hm_pow : (3 / 4 : ℝ) ^ m = (3 / 4 : ℝ) ^ 5 * (3 / 4 : ℝ) ^ (m - 5) := by
              rw [← pow_add, Nat.add_sub_cancel' hm.1]
            rw [show m - 5 + 1 = m - 4 by omega, hm_pow]; ring
        rw [heq]
        have hnn : 0 ≤ ∑ j ∈ Finset.range (L - 4), ((j + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ j :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hle1 : (3 / 4 : ℝ) ^ 5 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact mul_le_of_le_one_left hnn hle1
      exact h1.trans (sum_j_mul_three_quarters_le (L - 4))
    have hfac : ∑ m ∈ Finset.Icc 5 L,
        ((m - 4 : ℕ) : ℝ) * (10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m) =
        (10 * Real.sqrt (N : ℝ)) *
          ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_left hshift (by positivity : (0 : ℝ) ≤ 10 * Real.sqrt (N : ℝ))
    linarith only [hmul]
  have hB3 : (N : ℝ) * (2 * ((L - 4 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ (L + 4) ≤
      15 * Real.sqrt (N : ℝ) := by
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast (le_of_lt hN_lt)
    have hpow : (2 : ℝ) ^ (L + 4) = 8 * (2 : ℝ) ^ (L + 1) := by ring
    have hrat : (N : ℝ) / (2 : ℝ) ^ (L + 4) ≤ 1 / 8 := by
      rw [hpow, div_le_iff₀ (by positivity)]
      linarith only [hN_le]
    have hL4 : ((L - 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 4
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ N by omega))
    have h1 : (N : ℝ) * (2 * ((L - 4 : ℕ) : ℝ) + 4) / (2 : ℝ) ^ (L + 4) =
        ((N : ℝ) / (2 : ℝ) ^ (L + 4)) * (2 * ((L - 4 : ℕ) : ℝ) + 4) := by ring
    rw [h1]
    have hmul := mul_le_mul_of_nonneg_right hrat (by positivity : (0 : ℝ) ≤ 2 * ((L - 4 : ℕ) : ℝ) + 4)
    linarith only [hmul, hL4, hL_le_sqrt, hsqrt1]
  have hsum_split :
      ∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (1 + 10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m) =
      (∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ)) +
      (∑ m ∈ Finset.Icc 5 L, ((m - 4 : ℕ) : ℝ) * (10 * Real.sqrt (N : ℝ) * (3 / 4 : ℝ) ^ m)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  linarith only [htri, hB1, hB2, hB3, hL2_le, hsum_split]

/-! ### Part 5: Counting missed integers below `M` and inverting to `a n ~ 16 n` -/

private lemma pop_le_log_add_one (n : ℕ) : pop n ≤ Nat.log 2 n + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [pop]
  · have h1 := two_pow_pop_le n
    have h2 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h3 : 2 ^ pop n ≤ 2 ^ (Nat.log 2 n + 1) := le_trans h1 h2
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3

private lemma count_missed_bound (M : ℕ) (hM : 16 ≤ M) :
    |(((Finset.range M).filter Missed).card : ℝ) - (M : ℝ) / 16| ≤
      450 * Real.sqrt (M : ℝ) := by
  set N := 4 * M
  have hN32 : 32 ≤ N := by omega
  have hpopN : pop N ≤ Nat.log 2 N + 1 := pop_le_log_add_one N
  have hqN_le : qFn N ≤ M := by
    unfold qFn; omega
  have hM_sub_qN : M - qFn N ≤ Nat.log 2 N + 2 := by
    unfold qFn; omega
  have hdiff_card :
      ((Finset.range M).filter Missed).card - ((Finset.range (qFn N)).filter Missed).card ≤
        M - qFn N := by
    have hsub : (Finset.range (qFn N)).filter Missed ⊆ (Finset.range M).filter Missed :=
      Finset.filter_subset_filter _ (Finset.range_mono hqN_le)
    have hsdiff :
        ((Finset.range M).filter Missed \ (Finset.range (qFn N)).filter Missed).card ≤
          (Finset.range M \ Finset.range (qFn N)).card := by
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_sdiff, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, fun h => hx.2 ⟨h, hx.1.2⟩⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub] at hsdiff
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.range_mono hqN_le),
      Finset.card_range, Finset.card_range] at hsdiff
    exact hsdiff
  have hcard_le : ((Finset.range (qFn N)).filter Missed).card ≤
      ((Finset.range M).filter Missed).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hqN_le))
  have h1 := sum_skips_main_bound N hN32
  rw [← card_missed_lt_qFn N] at h1
  have hN64 : (N : ℝ) / 64 = (M : ℝ) / 16 := by
    dsimp only [N]; push_cast; ring
  rw [hN64] at h1
  have hsqrtN : Real.sqrt (N : ℝ) = 2 * Real.sqrt (M : ℝ) := by
    dsimp only [N]; push_cast
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hlog_le : ((Nat.log 2 N : ℝ) + 2) ≤ 50 * Real.sqrt (M : ℝ) := by
    have h4 := pow_four_le_const_two_pow (Nat.log 2 N)
    have h2L : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hsqrtM4 : (4 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hM)
    have hL_le10 : (Nat.log 2 N : ℝ) ≤ 10 * Real.sqrt (M : ℝ) := by
      have hsqM : (Nat.log 2 N : ℝ) ^ 4 ≤ 2500 * (M : ℝ) := by
        have hN_eq : (N : ℝ) = 4 * (M : ℝ) := by dsimp only [N]; push_cast; ring
        nlinarith
      have hsq2 : (Nat.log 2 N : ℝ) ^ 4 ≤ (10 * Real.sqrt (M : ℝ)) ^ 4 := by
        have hM16 : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hpow4 : (10 * Real.sqrt (M : ℝ)) ^ 4 = 10000 * (M : ℝ) ^ 2 := by
          have : (Real.sqrt (M : ℝ)) ^ 4 = ((Real.sqrt (M : ℝ)) ^ 2) ^ 2 := by ring
          rw [mul_pow, this, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
        rw [hpow4]
        nlinarith
      by_contra hgt
      push Not at hgt
      have hgt4 : (10 * Real.sqrt (M : ℝ)) ^ 4 < (Nat.log 2 N : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      linarith
    linarith
  have hgap : (((Finset.range M).filter Missed).card : ℝ) -
      (((Finset.range (qFn N)).filter Missed).card : ℝ) ≤ (Nat.log 2 N : ℝ) + 2 := by
    have h1' : ((Finset.range M).filter Missed).card -
        ((Finset.range (qFn N)).filter Missed).card ≤ Nat.log 2 N + 2 :=
      le_trans hdiff_card hM_sub_qN
    have h2' : (((Finset.range M).filter Missed).card : ℝ) -
        (((Finset.range (qFn N)).filter Missed).card : ℝ) =
        ((((Finset.range M).filter Missed).card -
          ((Finset.range (qFn N)).filter Missed).card : ℕ) : ℝ) := by
      rw [Nat.cast_sub hcard_le]
    rw [h2']
    exact_mod_cast h1'
  have hgap_nn : (0 : ℝ) ≤ (((Finset.range M).filter Missed).card : ℝ) -
      (((Finset.range (qFn N)).filter Missed).card : ℝ) := by
    have : (((Finset.range (qFn N)).filter Missed).card : ℝ) ≤
        (((Finset.range M).filter Missed).card : ℝ) := by exact_mod_cast hcard_le
    linarith
  rw [abs_le] at h1 ⊢
  rw [hsqrtN] at h1
  constructor <;> linarith

private lemma infinite_missed : Set.Infinite {m : ℕ | Missed m} := by
  classical
  rw [Set.infinite_iff_exists_gt]
  intro K
  let M := max (32 * (K + 2)) (1000000000 : ℕ)
  have hM16 : 16 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  have h1 := count_missed_bound M hM16
  rw [abs_le] at h1
  have hM_big : (1000000000 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (le_max_right (32 * (K + 2)) 1000000000)
  have hsqrt : 450 * Real.sqrt (M : ℝ) < (M : ℝ) / 32 := by
    have hsq : (450 * Real.sqrt (M : ℝ)) ^ 2 < ((M : ℝ) / 32) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith
    nlinarith [Real.sqrt_nonneg (M : ℝ)]
  have hcard_gt : ((K + 1 : ℕ) : ℝ) < (((Finset.range M).filter Missed).card : ℝ) := by
    have hK_le : (32 * (K + 2) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (le_max_left (32 * (K + 2)) 1000000000)
    push_cast at hK_le ⊢
    linarith
  have hcard_nat : (Finset.range (K + 1)).card < ((Finset.range M).filter Missed).card := by
    rw [Finset.card_range]
    exact_mod_cast hcard_gt
  obtain ⟨m, hm_in, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_nat
  rw [Finset.mem_filter] at hm_in
  rw [Finset.mem_range, not_lt] at hm_not
  exact ⟨m, hm_in.2, by omega⟩

private theorem main_proof :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 16 * (n : ℝ)) := by
  classical
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => by positivity⟩)]
  have hstrict : StrictMono (Nat.nth Missed) := Nat.nth_strictMono infinite_missed
  have hle_a : ∀ n : ℕ, n - 1 ≤ a n := fun n => hstrict.id_le (n - 1)
  have hcount_a : ∀ n : ℕ, ((Finset.range (a n)).filter Missed).card = n - 1 := by
    intro n
    have h1 : Nat.count Missed (a n) = n - 1 :=
      Nat.count_nth_of_infinite infinite_missed (n - 1)
    rw [Nat.count_eq_card_filter_range] at h1
    convert h1 using 2
  have herr_div :
      ∀ n : ℕ, 17 ≤ n →
        |((n - 1 : ℕ) : ℝ) / (a n : ℝ) - 1 / 16| ≤ 450 / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    intro n hn
    have han16 : 16 ≤ a n := le_trans (by omega) (hle_a n)
    have han_pos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast (show 0 < a n by omega)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (a n : ℝ) := Real.sqrt_pos.mpr han_pos
    have hbound := count_missed_bound (a n) han16
    rw [hcount_a n] at hbound
    have hdiv_eq :
        |((n - 1 : ℕ) : ℝ) / (a n : ℝ) - 1 / 16| =
        |((n - 1 : ℕ) : ℝ) - (a n : ℝ) / 16| / (a n : ℝ) := by
      have hsub : ((n - 1 : ℕ) : ℝ) / (a n : ℝ) - 1 / 16 =
          (((n - 1 : ℕ) : ℝ) - (a n : ℝ) / 16) / (a n : ℝ) := by
        field_simp [ne_of_gt han_pos]
      rw [hsub, abs_div, abs_of_pos han_pos]
    rw [hdiv_eq]
    have h1 : |((n - 1 : ℕ) : ℝ) - (a n : ℝ) / 16| / (a n : ℝ) ≤
        (450 * Real.sqrt (a n : ℝ)) / (a n : ℝ) :=
      div_le_div_of_nonneg_right hbound (le_of_lt han_pos)
    have h2 : (450 * Real.sqrt (a n : ℝ)) / (a n : ℝ) = 450 / Real.sqrt (a n : ℝ) := by
      have hsq : Real.sqrt (a n : ℝ) * Real.sqrt (a n : ℝ) = (a n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt han_pos)
      field_simp [ne_of_gt hsqrt_pos, ne_of_gt han_pos]
      linarith
    have h3 : 450 / Real.sqrt (a n : ℝ) ≤ 450 / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
      gcongr
      · exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n - 1 by omega))
      · exact_mod_cast hle_a n
    linarith
  have htend_inv_sqrt :
      Tendsto (fun n : ℕ => 450 / Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt b
      refine ⟨N + 1, fun n hn => ?_⟩
      have : (N : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ n - 1 by omega)
      linarith
    have hsq : Tendsto (fun n : ℕ => Real.sqrt ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hnat
    simpa using tendsto_const_nhds.div_atTop hsq
  have htend_sub1 :
      Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (a n : ℝ)) atTop (𝓝 (1 / 16)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htend_inv_sqrt) ε hε
    refine ⟨max N1 17, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := herr_div n (le_trans (le_max_right _ _) hn)
    have h2 := hN1 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    linarith
  have htend_inv_a : Tendsto (fun n : ℕ => (1 : ℝ) / (a n : ℝ)) atTop (𝓝 0) := by
    have ha_top : Tendsto (fun n : ℕ => (a n : ℝ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt b
      refine ⟨N + 1, fun n hn => ?_⟩
      have : (N : ℝ) ≤ (a n : ℝ) := by exact_mod_cast (le_trans (show N ≤ n - 1 by omega) (hle_a n))
      linarith
    exact tendsto_const_nhds.div_atTop ha_top
  have htend_ratio_inv :
      Tendsto (fun n : ℕ => (16 * (n : ℝ)) / (a n : ℝ)) atTop (𝓝 1) := by
    have hsum : Tendsto (fun n : ℕ =>
        16 * (((n - 1 : ℕ) : ℝ) / (a n : ℝ) + 1 / (a n : ℝ))) atTop (𝓝 (16 * (1 / 16 + 0))) :=
      (htend_sub1.add htend_inv_a).const_mul 16
    have heq : ∀ᶠ n : ℕ in atTop,
        16 * (((n - 1 : ℕ) : ℝ) / (a n : ℝ) + 1 / (a n : ℝ)) = (16 * (n : ℝ)) / (a n : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      rw [← add_div, hsub]; ring
    have h1 := hsum.congr' heq
    simpa using h1
  have htend_final : Tendsto (fun n : ℕ => (a n : ℝ) / (16 * (n : ℝ))) atTop (𝓝 1) := by
    have hinv := htend_ratio_inv.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    have heq : ∀ᶠ n : ℕ in atTop,
        ((16 * (n : ℝ)) / (a n : ℝ))⁻¹ = (a n : ℝ) / (16 * (n : ℝ)) :=
      Filter.eventually_atTop.mpr ⟨1, fun n _ => inv_div _ _⟩
    simpa using hinv.congr' heq
  simpa [Pi.div_def] using htend_final

end OMA.S_oeis_a136774

theorem OMA.solution : type_of% @OMA.S_oeis_a136774.main := OMA.S_oeis_a136774.main_proof
