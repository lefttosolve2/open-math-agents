import OMAStatements.S_mo_297608

namespace OMA.P_mo_297608

private def convEul (M n l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (l + 1),
    (-1 : ℝ) ^ k * (M.choose k : ℝ) * ((l + 1 - k : ℕ) : ℝ) ^ n

private def eul (n l : ℕ) : ℝ := convEul (n + 1) n l

private lemma eul_zero_arg (n : ℕ) : eul n 0 = 1 := by
  simp [eul, convEul]

private lemma eul_zero_of_pos {l : ℕ} (hl : 0 < l) : eul 0 l = 0 := by
  unfold eul convEul
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have hsub : ∀ k ∈ Finset.range (m + 2),
      (-1 : ℝ) ^ k * ((1 : ℕ).choose k : ℝ) * ((m + 2 - k : ℕ) : ℝ) ^ 0 =
      if k = 0 then (1 : ℝ) else if k = 1 then -1 else 0 := by
    intro k _
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp [Nat.choose_eq_zero_of_lt]
  rw [Finset.sum_congr rfl hsub]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp

private lemma succ_mul_choose_eq' : ∀ n k : ℕ, (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k <;> simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hc1 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
      have hc2 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc
        (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
              rw [hc1]; ring
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 2) * (k + 2) +
              (n + 1).choose (k + 1) := by rw [h1, h2]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) * (k + 2) := by ring
        _ = (n + 1 + 1).choose (k + 1 + 1) * (k + 1 + 1) := by rw [← hc2]

private lemma choose_mul_sub_identity (n m k : ℕ) :
    ((m + 2 : ℝ) - (k : ℝ)) * ((n + 2).choose k : ℝ) =
      (m + 2 : ℝ) * ((n + 1).choose k : ℝ) -
      ((n : ℝ) - (m : ℝ)) * (if k = 0 then 0 else ((n + 1).choose (k - 1) : ℝ)) := by
  cases k with
  | zero => simp
  | succ j =>
    have h1 : (n + 2).choose (j + 1) = (n + 1).choose j + (n + 1).choose (j + 1) := by
      rw [Nat.choose_succ_succ]
    have h2 : (j + 1) * (n + 2).choose (j + 1) = (n + 2) * (n + 1).choose j := by
      have := succ_mul_choose_eq' (n + 1) j
      linarith
    have h1r : ((n + 2).choose (j + 1) : ℝ) = ((n + 1).choose j : ℝ) + ((n + 1).choose (j + 1) : ℝ) := by
      exact_mod_cast h1
    have h2r : ((j : ℝ) + 1) * ((n + 2).choose (j + 1) : ℝ) =
        ((n : ℝ) + 2) * ((n + 1).choose j : ℝ) := by
      exact_mod_cast h2
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ]
    nlinarith

private lemma eul_succ (n m : ℕ) :
    eul (n + 1) (m + 1) =
      ((m + 2 : ℕ) : ℝ) * eul n (m + 1) + ((n : ℝ) - (m : ℝ)) * eul n m := by
  unfold eul convEul
  have hterm : ∀ k ∈ Finset.range (m + 2),
      (-1 : ℝ) ^ k * ((n + 2).choose k : ℝ) * ((m + 2 - k : ℕ) : ℝ) ^ (n + 1) =
      ((m + 2 : ℕ) : ℝ) * ((-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) * ((m + 2 - k : ℕ) : ℝ) ^ n) -
      ((n : ℝ) - (m : ℝ)) *
        (if k = 0 then 0 else (-1 : ℝ) ^ k * ((n + 1).choose (k - 1) : ℝ) * ((m + 2 - k : ℕ) : ℝ) ^ n) := by
    intro k hk
    have hk_le : k ≤ m + 2 := Nat.le_of_lt (Finset.mem_range.mp hk)
    have hsub : ((m + 2 - k : ℕ) : ℝ) = (m + 2 : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hk_le]
      push_cast
      ring
    have hid := choose_mul_sub_identity n m k
    rw [pow_succ, hsub]
    have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
        sub_zero, mul_zero, Nat.sub_zero]
      push_cast
      ring
    · simp only [hk0, ↓reduceIte]
      rw [← hsub] at *
      have h1 : (-1 : ℝ) ^ k * ((n + 2).choose k : ℝ) * (((m + 2 - k : ℕ) : ℝ) ^ n * ((m + 2 - k : ℕ) : ℝ)) =
          (-1 : ℝ) ^ k * (((m + 2 - k : ℕ) : ℝ) * ((n + 2).choose k : ℝ)) * ((m + 2 - k : ℕ) : ℝ) ^ n := by ring
      rw [h1, hsub, hid]
      simp only [hk0, ↓reduceIte]
      rw [← hsub]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hshift :
      ∑ k ∈ Finset.range (m + 2),
        (if k = 0 then (0 : ℝ)
         else (-1 : ℝ) ^ k * ((n + 1).choose (k - 1) : ℝ) * ((m + 2 - k : ℕ) : ℝ) ^ n) =
      - ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * ((m + 1 - j : ℕ) : ℝ) ^ n := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
      Nat.reduceSubDiff]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hpow : (-1 : ℝ) ^ (j + 1) = - ((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
    rw [hpow]
    ring
  rw [hshift]
  ring

private lemma eul_eq_zero_of_lt : ∀ n l : ℕ, n < l → eul n l = 0 := by
  intro n
  induction n with
  | zero =>
    intro l hl
    exact eul_zero_of_pos hl
  | succ n ih =>
    intro l hl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [eul_succ]
    have hm1 : n < m + 1 := by omega
    have hm0 : n < m := by omega
    rw [ih (m + 1) hm1, ih m hm0]
    ring

private lemma eul_nonneg : ∀ n l : ℕ, 0 ≤ eul n l := by
  intro n
  induction n with
  | zero =>
    intro l
    cases l with
    | zero => simp [eul_zero_arg]
    | succ m => rw [eul_zero_of_pos (Nat.succ_pos m)]
  | succ n ih =>
    intro l
    cases l with
    | zero => simp [eul_zero_arg]
    | succ m =>
      by_cases hlt : n < m
      · rw [eul_eq_zero_of_lt (n + 1) (m + 1) (by omega)]
      · push_neg at hlt
        rw [eul_succ]
        have h1 : 0 ≤ ((m + 2 : ℕ) : ℝ) * eul n (m + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (ih (m + 1))
        have h2 : 0 ≤ ((n : ℝ) - (m : ℝ)) * eul n m :=
          mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt)) (ih m)
        linarith

private lemma sum_eul (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), eul n l = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [eul_zero_arg]
  | succ n ih =>
    rw [Finset.sum_range_succ', eul_zero_arg]
    have hcongr :
        ∑ m ∈ Finset.range (n + 1), eul (n + 1) (m + 1) =
        ∑ m ∈ Finset.range (n + 1),
          (((m + 2 : ℕ) : ℝ) * eul n (m + 1) + ((n : ℝ) - (m : ℝ)) * eul n m) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      exact eul_succ n m
    rw [hcongr, Finset.sum_add_distrib]
    have hshift :
        1 + ∑ m ∈ Finset.range (n + 1), ((m + 2 : ℕ) : ℝ) * eul n (m + 1) =
        ∑ m ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℝ) * eul n m := by
      have h1 : ∑ m ∈ Finset.range (n + 2), ((m + 1 : ℕ) : ℝ) * eul n m =
          ∑ m ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℝ) * eul n m := by
        rw [Finset.sum_range_succ, eul_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]
        ring
      rw [← h1]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, eul_zero_arg, mul_one]
      rw [add_comm]
    have hcomb :
        (∑ m ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℝ) * eul n m) +
        (∑ m ∈ Finset.range (n + 1), ((n : ℝ) - (m : ℝ)) * eul n m) =
        ((n + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n + 1), eul n m := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      push_cast
      ring
    calc
      (∑ m ∈ Finset.range (n + 1), ((m + 2 : ℕ) : ℝ) * eul n (m + 1)) +
          (∑ m ∈ Finset.range (n + 1), ((n : ℝ) - (m : ℝ)) * eul n m) + 1
        = (1 + ∑ m ∈ Finset.range (n + 1), ((m + 2 : ℕ) : ℝ) * eul n (m + 1)) +
          (∑ m ∈ Finset.range (n + 1), ((n : ℝ) - (m : ℝ)) * eul n m) := by ring
      _ = ((n + 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n + 1), eul n m := by
          rw [hshift, hcomb]
      _ = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by rw [ih]
      _ = ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring

private lemma convEul_succ_zero (M n : ℕ) :
    convEul (M + 1) n 0 = convEul M n 0 := by
  simp [convEul]

private lemma convEul_succ_succ (M n l : ℕ) :
    convEul (M + 1) n (l + 1) = convEul M n (l + 1) - convEul M n l := by
  unfold convEul
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
  have hsplit :
      ∑ k ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (k + 1) * ((M + 1).choose (k + 1) : ℝ) * ((l + 1 + 1 - (k + 1) : ℕ) : ℝ) ^ n =
      (∑ k ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ (k + 1) * (M.choose (k + 1) : ℝ) * ((l + 1 + 1 - (k + 1) : ℕ) : ℝ) ^ n) -
      (∑ k ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ k * (M.choose k : ℝ) * ((l + 1 - k : ℕ) : ℝ) ^ n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hc : ((M + 1).choose (k + 1) : ℝ) = (M.choose k : ℝ) + (M.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ M k
    have hpow : (-1 : ℝ) ^ (k + 1) = - ((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
    have hdiff : l + 1 + 1 - (k + 1) = l + 1 - k := by omega
    rw [hc, hdiff, hpow]
    ring
  rw [hsplit]
  ring

private lemma sum_abs_convEul_le (t n N : ℕ) :
    ∑ l ∈ Finset.range N, |convEul (n + 1 + t) n l| ≤ (2 : ℝ) ^ t * (n.factorial : ℝ) := by
  induction t generalizing N with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    have habs : ∀ l ∈ Finset.range N, |convEul (n + 1) n l| = eul n l := fun l _ =>
      abs_of_nonneg (eul_nonneg n l)
    rw [Finset.sum_congr rfl habs]
    by_cases hle : N ≤ n + 1
    · calc
        ∑ l ∈ Finset.range N, eul n l
          ≤ ∑ l ∈ Finset.range (n + 1), eul n l :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
              (fun l _ _ => eul_nonneg n l)
        _ = (n.factorial : ℝ) := sum_eul n
    · push_neg at hle
      have heq : ∑ l ∈ Finset.range N, eul n l = ∑ l ∈ Finset.range (n + 1), eul n l := by
        symm
        refine Finset.sum_subset (Finset.range_mono (Nat.le_of_lt hle)) ?_
        intro l _ hl
        rw [Finset.mem_range, not_lt] at hl
        exact eul_eq_zero_of_lt n l (by omega)
      rw [heq, sum_eul n]
  | succ t ih =>
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      positivity
    | succ N' =>
      have hM : n + 1 + (t + 1) = (n + 1 + t) + 1 := by omega
      rw [hM, Finset.sum_range_succ', convEul_succ_zero]
      have hstep :
          ∑ l ∈ Finset.range N', |convEul (n + 1 + t + 1) n (l + 1)| ≤
          (∑ l ∈ Finset.range N', |convEul (n + 1 + t) n (l + 1)|) +
          (∑ l ∈ Finset.range N', |convEul (n + 1 + t) n l|) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum ?_
        intro l _
        rw [convEul_succ_succ]
        exact abs_sub _ _
      have htot :
          |convEul (n + 1 + t) n 0| + ∑ l ∈ Finset.range N', |convEul (n + 1 + t) n (l + 1)| =
          ∑ l ∈ Finset.range (N' + 1), |convEul (n + 1 + t) n l| := by
        rw [Finset.sum_range_succ']
        ring
      have h1 := ih (N' + 1)
      have h2 := ih N'
      rw [pow_succ]
      linarith

private lemma rising_prod_expand (d : ℕ) :
    ∃ c : ℕ → ℝ, (∀ s, 0 ≤ c s) ∧
      ∀ x : ℝ, (∏ t ∈ Finset.range d, (x + ((t + 1 : ℕ) : ℝ))) =
        ∑ s ∈ Finset.range (d + 1), c s * x ^ s := by
  induction d with
  | zero =>
    refine ⟨fun s => if s = 0 then 1 else 0, ?_, ?_⟩
    · intro s; dsimp; split_ifs <;> norm_num
    · intro x; simp
  | succ d ih =>
    rcases ih with ⟨c, hc_nonneg, hc_eq⟩
    let c' : ℕ → ℝ := fun s =>
      (if s = 0 then 0 else if s ≤ d + 1 then c (s - 1) else 0) +
      (if s ≤ d then ((d + 1 : ℕ) : ℝ) * c s else 0)
    refine ⟨c', ?_, ?_⟩
    · intro s
      dsimp [c']
      apply add_nonneg
      · split_ifs
        · exact le_rfl
        · exact hc_nonneg _
        · exact le_rfl
      · split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) (hc_nonneg _)
        · exact le_rfl
    · intro x
      rw [Finset.prod_range_succ, hc_eq x]
      have hlhs :
          (∑ s ∈ Finset.range (d + 1), c s * x ^ s) * (x + ((d + 1 : ℕ) : ℝ)) =
          (∑ s ∈ Finset.range (d + 1), c s * x ^ (s + 1)) +
          (∑ s ∈ Finset.range (d + 1), ((d + 1 : ℕ) : ℝ) * c s * x ^ s) := by
        rw [mul_add, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [pow_succ]
          ring
        · refine Finset.sum_congr rfl fun s _ => by ring
      rw [hlhs]
      have hpart1 :
          ∑ s ∈ Finset.range (d + 2),
            (if s = 0 then (0 : ℝ) else if s ≤ d + 1 then c (s - 1) else 0) * x ^ s =
          ∑ s ∈ Finset.range (d + 1), c s * x ^ (s + 1) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl ?_
        intro s hs
        have hle : s + 1 ≤ d + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
        simp [hle]
      have hpart2 :
          ∑ s ∈ Finset.range (d + 2),
            (if s ≤ d then ((d + 1 : ℕ) : ℝ) * c s else 0) * x ^ s =
          ∑ s ∈ Finset.range (d + 1), ((d + 1 : ℕ) : ℝ) * c s * x ^ s := by
        rw [Finset.sum_range_succ]
        have hnot : ¬ (d + 1 ≤ d) := by omega
        simp only [hnot, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl ?_
        intro s hs
        have hle : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp [hle]
      have hsplit :
          ∑ s ∈ Finset.range (d + 2), c' s * x ^ s =
          (∑ s ∈ Finset.range (d + 2),
            (if s = 0 then (0 : ℝ) else if s ≤ d + 1 then c (s - 1) else 0) * x ^ s) +
          (∑ s ∈ Finset.range (d + 2),
            (if s ≤ d then ((d + 1 : ℕ) : ℝ) * c s else 0) * x ^ s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro s _
        dsimp [c']
        ring
      rw [hsplit, hpart1, hpart2]

private lemma choose_mul_factorial_eq_prod (d m : ℕ) :
    ((d + m + 1).choose d : ℝ) * (d.factorial : ℝ) =
      ∏ t ∈ Finset.range d, (((m + 1 : ℕ) : ℝ) + ((t + 1 : ℕ) : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hnat : (d + 1 + m + 1).choose (d + 1) * (d + 1) =
        (d + 1 + m + 1) * (d + m + 1).choose d := by
      have h := succ_mul_choose_eq' (d + m + 1) d
      have h1 : d + m + 1 + 1 = d + 1 + m + 1 := by omega
      rw [h1] at h
      linarith
    have hr : ((d + 1 + m + 1).choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) =
        ((d + 1 + m + 1 : ℕ) : ℝ) * ((d + m + 1).choose d : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.factorial_succ]
    push_cast
    have hcast : ((d + 1 + m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 + ((d : ℝ) + 1) := by push_cast; ring
    have hr2 : ((d + 1 + m + 1).choose (d + 1) : ℝ) * ((d : ℝ) + 1) =
        ((m : ℝ) + 1 + ((d : ℝ) + 1)) * ((d + m + 1).choose d : ℝ) := by
      simpa [hcast] using hr
    calc
      ((d + 1 + m + 1).choose (d + 1) : ℝ) * (((d : ℝ) + 1) * (d.factorial : ℝ))
        = (((d + 1 + m + 1).choose (d + 1) : ℝ) * ((d : ℝ) + 1)) * (d.factorial : ℝ) := by ring
      _ = (((m : ℝ) + 1 + ((d : ℝ) + 1)) * ((d + m + 1).choose d : ℝ)) * (d.factorial : ℝ) := by
          rw [hr2]
      _ = ((d + m + 1).choose d : ℝ) * (d.factorial : ℝ) * ((m : ℝ) + 1 + ((d : ℝ) + 1)) := by
          ring

private lemma choose_poly_expand (d : ℕ) :
    ∃ a : ℕ → ℝ, (∀ s, 0 ≤ a s) ∧
      ∀ m : ℕ, ((d + m + 1).choose d : ℝ) =
        ∑ s ∈ Finset.range (d + 1), a s * ((m + 1 : ℕ) : ℝ) ^ s := by
  rcases rising_prod_expand d with ⟨c, hc_nonneg, hc_eq⟩
  refine ⟨fun s => c s / (d.factorial : ℝ), ?_, ?_⟩
  · intro s
    exact div_nonneg (hc_nonneg s) (Nat.cast_nonneg _)
  · intro m
    dsimp
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have h1 := choose_mul_factorial_eq_prod d m
    rw [hc_eq ((m + 1 : ℕ) : ℝ)] at h1
    apply mul_right_cancel₀ (ne_of_gt hfac_pos)
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp [ne_of_gt hfac_pos]

private lemma factorial_ratio_le (d i r s : ℕ) (hr : r ≤ i) (hs : s ≤ d) :
    (i.choose r : ℝ) * ((r + s).factorial : ℝ) / ((d + i + 1).factorial : ℝ) ≤
      1 / (((i - r).factorial : ℝ) * ((d + i + 1 : ℕ) : ℝ)) := by
  have hfac_pos1 : (0 : ℝ) < ((d + i + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_pos2 : (0 : ℝ) < ((i - r).factorial : ℝ) * ((d + i + 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity)
  rw [div_le_div_iff₀ hfac_pos1 hfac_pos2, one_mul]
  suffices hnat : i.choose r * (r + s).factorial * (i - r).factorial * (d + i + 1) ≤
      (d + i + 1).factorial by
    have hr' : ((i.choose r * (r + s).factorial * (i - r).factorial * (d + i + 1) : ℕ) : ℝ) ≤
        ((d + i + 1).factorial : ℝ) := by exact_mod_cast hnat
    push_cast at hr'
    simpa [mul_assoc] using hr'
  have hch : i.choose r * r.factorial * (i - r).factorial = i.factorial :=
    Nat.choose_mul_factorial_mul_factorial hr
  have hstep : ∀ t : ℕ, r.factorial * (i + t).factorial ≥ i.factorial * (r + t).factorial := by
    intro t
    induction t with
    | zero => simp [Nat.mul_comm]
    | succ t iht =>
      have hle : r + t + 1 ≤ i + t + 1 := by omega
      calc
        r.factorial * (i + (t + 1)).factorial
          = (i + t + 1) * (r.factorial * (i + t).factorial) := by
              rw [show i + (t + 1) = (i + t) + 1 by omega, Nat.factorial_succ]; ring
        _ ≥ (r + t + 1) * (i.factorial * (r + t).factorial) :=
              Nat.mul_le_mul hle iht
        _ = i.factorial * (r + (t + 1)).factorial := by
              rw [show r + (t + 1) = (r + t) + 1 by omega, Nat.factorial_succ]; ring
  have hmain : r.factorial * (i.choose r * (r + s).factorial * (i - r).factorial) ≤
      r.factorial * (d + i).factorial := by
    calc
      r.factorial * (i.choose r * (r + s).factorial * (i - r).factorial)
        = (i.choose r * r.factorial * (i - r).factorial) * (r + s).factorial := by ring
      _ = i.factorial * (r + s).factorial := by rw [hch]
      _ ≤ r.factorial * (i + s).factorial := hstep s
      _ ≤ r.factorial * (d + i).factorial :=
          Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
  have hcancel : i.choose r * (r + s).factorial * (i - r).factorial ≤ (d + i).factorial :=
    Nat.le_of_mul_le_mul_left hmain (Nat.factorial_pos r)
  calc
    i.choose r * (r + s).factorial * (i - r).factorial * (d + i + 1)
      ≤ (d + i).factorial * (d + i + 1) := Nat.mul_le_mul_right _ hcancel
    _ = (d + i + 1).factorial := by rw [Nat.factorial_succ]; ring

private lemma main_proof : ∀ p q : ℕ,
    Filter.Tendsto
      (fun i : ℕ => ∑ l ∈ Finset.range i,
        |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((p + q + i + 2).choose k : ℝ) *
            ((p + q + (l - k) + 1).choose (p + q) : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((p + q + i + 1).factorial : ℝ)|)
      Filter.atTop (nhds 0) := by
  intro p q
  set d : ℕ := p + q
  rcases choose_poly_expand d with ⟨a, ha_nonneg, ha_eq⟩
  let C : ℝ := (∑ s ∈ Finset.range (d + 1), a s * (2 : ℝ) ^ (d - s + 1)) * Real.exp (2 * (p : ℝ))
  have hbound : ∀ i : ℕ,
      ∑ l ∈ Finset.range i,
        |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((d + i + 2).choose k : ℝ) *
            ((d + (l - k) + 1).choose d : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((d + i + 1).factorial : ℝ)| ≤
      C / ((d + i + 1 : ℕ) : ℝ) := by
    intro i
    have hinner : ∀ l ∈ Finset.range i,
        |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((d + i + 2).choose k : ℝ) *
            ((d + (l - k) + 1).choose d : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((d + i + 1).factorial : ℝ)| ≤
        ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
          a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
            |convEul (d + i + 2) (r + s) l| / ((d + i + 1).factorial : ℝ) := by
      intro l _
      have hexpand :
          ∑ k ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ (k + 1) *
              ((d + i + 2).choose k : ℝ) *
              ((d + (l - k) + 1).choose d : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
              ((d + i + 1).factorial : ℝ) =
          - ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
              a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
                convEul (d + i + 2) (r + s) l / ((d + i + 1).factorial : ℝ) := by
        have hterm : ∀ k ∈ Finset.range (l + 1),
            (-1 : ℝ) ^ (k + 1) *
              ((d + i + 2).choose k : ℝ) *
              ((d + (l - k) + 1).choose d : ℝ) *
              ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
              ((d + i + 1).factorial : ℝ) =
            - ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
                a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
                  ((-1 : ℝ) ^ k * ((d + i + 2).choose k : ℝ) *
                    ((l + 1 - k : ℕ) : ℝ) ^ (r + s)) / ((d + i + 1).factorial : ℝ) := by
          intro k hk
          have hk_le : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hlk : l - k + 1 = l + 1 - k := by omega
          have hbin : ((p + 1 + (l - k) : ℕ) : ℝ) ^ i =
              ∑ r ∈ Finset.range (i + 1),
                (i.choose r : ℝ) * (p : ℝ) ^ (i - r) * ((l + 1 - k : ℕ) : ℝ) ^ r := by
            have hadd : ((p + 1 + (l - k) : ℕ) : ℝ) = ((l + 1 - k : ℕ) : ℝ) + (p : ℝ) := by
              have : p + 1 + (l - k) = (l + 1 - k) + p := by omega
              exact_mod_cast this
            rw [hadd, add_pow]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [ha_eq (l - k), hbin]
          have hpow1 : (-1 : ℝ) ^ (k + 1) = - ((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
          rw [hpow1]
          simp only [hlk, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, neg_mul,
            ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold convEul
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hexpand, abs_neg]
      calc
        |∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
            a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
              convEul (d + i + 2) (r + s) l / ((d + i + 1).factorial : ℝ)|
          ≤ ∑ s ∈ Finset.range (d + 1),
              |∑ r ∈ Finset.range (i + 1),
                a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
                  convEul (d + i + 2) (r + s) l / ((d + i + 1).factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
              |a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
                convEul (d + i + 2) (r + s) l / ((d + i + 1).factorial : ℝ)| :=
            Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
              a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
                |convEul (d + i + 2) (r + s) l| / ((d + i + 1).factorial : ℝ) := by
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
            have h1 : 0 ≤ a s := ha_nonneg s
            have h2 : 0 ≤ (i.choose r : ℝ) := Nat.cast_nonneg _
            have h3 : 0 ≤ (p : ℝ) ^ (i - r) := pow_nonneg (Nat.cast_nonneg _) _
            have h4 : 0 ≤ ((d + i + 1).factorial : ℝ) := Nat.cast_nonneg _
            rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2,
              abs_of_nonneg h3, abs_of_nonneg h4]
    calc
      ∑ l ∈ Finset.range i,
        |∑ k ∈ Finset.range (l + 1),
          (-1 : ℝ) ^ (k + 1) *
            ((d + i + 2).choose k : ℝ) *
            ((d + (l - k) + 1).choose d : ℝ) *
            ((p + 1 + (l - k) : ℕ) : ℝ) ^ i /
            ((d + i + 1).factorial : ℝ)|
        ≤ ∑ l ∈ Finset.range i, ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
            a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) *
              |convEul (d + i + 2) (r + s) l| / ((d + i + 1).factorial : ℝ) :=
          Finset.sum_le_sum hinner
      _ = ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
            a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) / ((d + i + 1).factorial : ℝ) *
              ∑ l ∈ Finset.range i, |convEul (d + i + 2) (r + s) l| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ s ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (i + 1),
            a s * (2 : ℝ) ^ (d - s + 1) *
              ((2 * (p : ℝ)) ^ (i - r) / ((i - r).factorial : ℝ)) / ((d + i + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun r hr => ?_
          have hs_le : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          have hr_le : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hM : d + i + 2 = (r + s) + 1 + ((d - s + 1) + (i - r)) := by omega
          have hce := sum_abs_convEul_le ((d - s + 1) + (i - r)) (r + s) i
          rw [← hM] at hce
          have hfac := factorial_ratio_le d i r s hr_le hs_le
          have hpre_nonneg :
              0 ≤ a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) / ((d + i + 1).factorial : ℝ) := by
            have := ha_nonneg s
            positivity
          calc
            a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) / ((d + i + 1).factorial : ℝ) *
                ∑ l ∈ Finset.range i, |convEul (d + i + 2) (r + s) l|
              ≤ a s * (i.choose r : ℝ) * (p : ℝ) ^ (i - r) / ((d + i + 1).factorial : ℝ) *
                  ((2 : ℝ) ^ ((d - s + 1) + (i - r)) * ((r + s).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hce hpre_nonneg
            _ = a s * (2 : ℝ) ^ (d - s + 1) * (2 * (p : ℝ)) ^ (i - r) *
                  ((i.choose r : ℝ) * ((r + s).factorial : ℝ) / ((d + i + 1).factorial : ℝ)) := by
                rw [pow_add, mul_pow]
                ring
            _ ≤ a s * (2 : ℝ) ^ (d - s + 1) * (2 * (p : ℝ)) ^ (i - r) *
                  (1 / (((i - r).factorial : ℝ) * ((d + i + 1 : ℕ) : ℝ))) := by
                apply mul_le_mul_of_nonneg_left hfac
                have := ha_nonneg s
                positivity
            _ = a s * (2 : ℝ) ^ (d - s + 1) *
                  ((2 * (p : ℝ)) ^ (i - r) / ((i - r).factorial : ℝ)) / ((d + i + 1 : ℕ) : ℝ) := by
                ring
      _ = (∑ s ∈ Finset.range (d + 1), a s * (2 : ℝ) ^ (d - s + 1)) *
            (∑ r ∈ Finset.range (i + 1), (2 * (p : ℝ)) ^ (i - r) / ((i - r).factorial : ℝ)) /
            ((d + i + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ (∑ s ∈ Finset.range (d + 1), a s * (2 : ℝ) ^ (d - s + 1)) *
            Real.exp (2 * (p : ℝ)) / ((d + i + 1 : ℕ) : ℝ) := by
          have hexp_sum :
              ∑ r ∈ Finset.range (i + 1), (2 * (p : ℝ)) ^ (i - r) / ((i - r).factorial : ℝ) =
              ∑ k ∈ Finset.range (i + 1), (2 * (p : ℝ)) ^ k / (k.factorial : ℝ) := by
            rw [← Finset.sum_range_reflect (fun k => (2 * (p : ℝ)) ^ k / (k.factorial : ℝ)) (i + 1)]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsub : i + 1 - 1 - r = i - r := by omega
            rw [hsub]
          rw [hexp_sum]
          have hle_exp :
              ∑ k ∈ Finset.range (i + 1), (2 * (p : ℝ)) ^ k / (k.factorial : ℝ) ≤
                Real.exp (2 * (p : ℝ)) :=
            Real.sum_le_exp_of_nonneg (by positivity) (i + 1)
          have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.range (d + 1), a s * (2 : ℝ) ^ (d - s + 1) :=
            Finset.sum_nonneg fun s _ => mul_nonneg (ha_nonneg s) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle_exp hsum_nonneg) (Nat.cast_nonneg _)
  refine squeeze_zero ?_ hbound ?_
  · intro i
    exact Finset.sum_nonneg fun l _ => abs_nonneg _
  · have h1 : Filter.Tendsto (fun i : ℕ => ((d + i + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have : (fun i : ℕ => ((d + i + 1 : ℕ) : ℝ)) = fun i : ℕ => (i : ℝ) + ((d + 1 : ℕ) : ℝ) := by
        ext i; push_cast; ring
      rw [this]
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun i : ℕ => C / ((d + i + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop h1
    exact h2

end OMA.P_mo_297608

theorem OMA.solution : type_of% @OMA.S_mo_297608.main := OMA.P_mo_297608.main_proof
