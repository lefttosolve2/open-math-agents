import OMAStatements.S_oeis_a168260
-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a168260

open OMA.S_oeis_a168260 Filter

private lemma etab_length (m : ℕ) : (etab m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [etab, ih]

private lemma etab_getD_of_le {m k : ℕ} (hk : k ≤ m) :
    (etab m).getD k 0 = e k := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · rw [etab]
      have hlen : k < (etab m).length := by rw [etab_length]; omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hlen]
      simpa [List.getD_eq_getElem?_getD] using ih hkm
    · obtain rfl : k = m + 1 := by omega
      rfl

private lemma e_succ (m : ℕ) :
    e (m + 1) = ∑ k ∈ Finset.range (m + 1), M m k * e k := by
  unfold e
  rw [etab]
  have hlen : (etab m).length = m + 1 := etab_length m
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [← List.getD_eq_getElem?_getD]
  rw [etab_getD_of_le (by omega)]
  rfl

private lemma S_eq_e_succ (n : ℕ) : S n = e (n + 1) := by
  rw [S, e_succ]
  rfl

private lemma M_formula (i j : ℕ) :
    M i j = i + 1 - max j ((i + 1) / 2) := by
  unfold M B
  have hsub : (Finset.Icc j i).filter (fun k => (i + 1) / 2 ≤ k ∧ k ≤ i) =
      Finset.Icc (max j ((i + 1) / 2)) i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]
    omega
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
    hsub, Nat.card_Icc]

private lemma e_diff_even (m : ℕ) :
    e (2 * m + 2) = e (2 * m + 1) + ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1), e k := by
  rw [e_succ (2 * m + 1), e_succ (2 * m)]
  rw [Finset.sum_range_succ]
  have hlast : M (2 * m + 1) (2 * m + 1) * e (2 * m + 1) = e (2 * m + 1) := by
    rw [M_formula]
    have : 2 * m + 1 + 1 - max (2 * m + 1) ((2 * m + 1 + 1) / 2) = 1 := by omega
    rw [this, one_mul]
  have hsplit : ∑ k ∈ Finset.range (2 * m + 1), M (2 * m + 1) k * e k =
      ∑ k ∈ Finset.range (2 * m + 1), M (2 * m) k * e k +
      ∑ k ∈ Finset.range (2 * m + 1), (if m + 1 ≤ k then e k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [M_formula (2 * m + 1) k, M_formula (2 * m) k]
    split_ifs with hmk
    · have : (2 * m + 1 + 1 - max k ((2 * m + 1 + 1) / 2)) =
          (2 * m + 1 - max k ((2 * m + 1) / 2)) + 1 := by omega
      rw [this]; ring
    · have : (2 * m + 1 + 1 - max k ((2 * m + 1 + 1) / 2)) =
          (2 * m + 1 - max k ((2 * m + 1) / 2)) := by omega
      rw [this]; ring
  have hfilt : ∑ k ∈ Finset.range (2 * m + 1), (if m + 1 ≤ k then e k else 0) +
      e (2 * m + 1) = ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1), e k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hset : (Finset.range (2 * m + 1)).filter (fun k => m + 1 ≤ k) =
        Finset.Icc (m + 1) (2 * m) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hset]
    have hIcc : Finset.Icc (m + 1) (2 * m + 1) =
        insert (2 * m + 1) (Finset.Icc (m + 1) (2 * m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rw [hsplit, hlast, add_assoc, hfilt]

private lemma e_diff_odd (m : ℕ) (hm : 1 ≤ m) :
    e (2 * m + 1) = e (2 * m) + ∑ k ∈ Finset.range (2 * m + 1), e k := by
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  rw [e_succ (2 * m), h2m, e_succ (2 * m - 1), ← h2m]
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f := e)]
  have hlast : M (2 * m) (2 * m) * e (2 * m) = e (2 * m) := by
    rw [M_formula]
    have : 2 * m + 1 - max (2 * m) ((2 * m + 1) / 2) = 1 := by omega
    rw [this, one_mul]
  have hstep : ∑ k ∈ Finset.range (2 * m), M (2 * m) k * e k =
      ∑ k ∈ Finset.range (2 * m), M (2 * m - 1) k * e k +
      ∑ k ∈ Finset.range (2 * m), e k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [M_formula (2 * m) k, M_formula (2 * m - 1) k]
    have : (2 * m + 1 - max k ((2 * m + 1) / 2)) =
        (2 * m - 1 + 1 - max k ((2 * m - 1 + 1) / 2)) + 1 := by omega
    rw [this]; ring
  rw [hstep, hlast]
  ring

private lemma e_recurrence_abs (n : ℕ) (hn : 1 ≤ n) :
    |(e (n + 2) : ℝ) - 3 * (e (n + 1) : ℝ) + (e n : ℝ)| =
      ∑ k ∈ Finset.range (n / 2 + 1), (e k : ℝ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h2 : m + m = 2 * m := by omega
    rw [h2]
    have hd1 := e_diff_even m
    have hd2 := e_diff_odd m hm
    have hsplit : ∑ k ∈ Finset.range (2 * m + 1), e k =
        ∑ k ∈ Finset.range (m + 1), e k + ∑ k ∈ Finset.Icc (m + 1) (2 * m), e k := by
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
    have hIcc : ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1), e k =
        ∑ k ∈ Finset.Icc (m + 1) (2 * m), e k + e (2 * m + 1) := by
      have : Finset.Icc (m + 1) (2 * m + 1) =
          insert (2 * m + 1) (Finset.Icc (m + 1) (2 * m)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    have hnat : e (2 * m + 2) + ∑ k ∈ Finset.range (m + 1), e k + e (2 * m) =
        3 * e (2 * m + 1) := by
      omega
    have hreal : (e (2 * m + 2) : ℝ) - 3 * (e (2 * m + 1) : ℝ) + (e (2 * m) : ℝ) =
        -(∑ k ∈ Finset.range (m + 1), (e k : ℝ)) := by
      have hcast : ((e (2 * m + 2) + ∑ k ∈ Finset.range (m + 1), e k + e (2 * m) : ℕ) : ℝ) =
          ((3 * e (2 * m + 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
      push_cast at hcast
      linarith
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv, hreal, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  · have hd1 := e_diff_odd (m + 1) (by omega)
    have hd2 := e_diff_even m
    have hsplit : ∑ k ∈ Finset.range (2 * (m + 1) + 1), e k =
        ∑ k ∈ Finset.range (m + 1), e k +
        ∑ k ∈ Finset.Icc (m + 1) (2 * m + 1), e k + e (2 * m + 2) := by
      have h1 : Finset.range (2 * (m + 1) + 1) =
          insert (2 * m + 2) (Finset.range (2 * m + 2)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_range]; omega), add_comm]
      congr 1
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      · rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
    have h2m3 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
    have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hnat : e (2 * (m + 1) + 1) + e (2 * m + 1) =
        3 * e (2 * m + 2) + ∑ k ∈ Finset.range (m + 1), e k := by
      rw [hsplit] at hd1
      have h2m2' : 2 * (m + 1) = 2 * m + 2 := by omega
      have h1 : e (2 * (m + 1)) = e (2 * m + 2) := congrArg e h2m2'
      omega
    have hreal : (e (2 * m + 1 + 2) : ℝ) - 3 * (e (2 * m + 1 + 1) : ℝ) + (e (2 * m + 1) : ℝ) =
        ∑ k ∈ Finset.range (m + 1), (e k : ℝ) := by
      rw [h2m3, h2m2]
      have hcast : ((e (2 * (m + 1) + 1) + e (2 * m + 1) : ℕ) : ℝ) =
          ((3 * e (2 * m + 2) + ∑ k ∈ Finset.range (m + 1), e k : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      push_cast at hcast
      have h2m2' : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m2'] at hcast ⊢
      linarith
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, hreal, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]

private lemma e_double (k : ℕ) (hk : 1 ≤ k) : 2 * e k ≤ e (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h2 : m + m = 2 * m := by omega
    rw [h2, e_diff_odd m hm]
    have hmem : 2 * m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
    have hle : e (2 * m) ≤ ∑ j ∈ Finset.range (2 * m + 1), e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega
  · have h2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [h2, e_diff_even m]
    have hmem : 2 * m + 1 ∈ Finset.Icc (m + 1) (2 * m + 1) := Finset.mem_Icc.mpr (by omega)
    have hle : e (2 * m + 1) ≤ ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1), e j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega

private lemma e_pos (k : ℕ) : 0 < e k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have := e_double k (by omega); omega

private lemma e_pow_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    e m * 2 ^ (n - m) ≤ e n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; simp
    · have hmn' : m ≤ n := by omega
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      rw [hsub, pow_succ]
      have h1 := ih hmn'
      have h2 := e_double n (by omega)
      nlinarith

private lemma sum_e_le (m : ℕ) : ∑ k ∈ Finset.range (m + 1), e k ≤ 2 * e m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hm : m = 0
    · subst hm; decide
    · have h2 := e_double m (by omega)
      omega

private lemma tail_ratio_le (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.range (n / 2 + 1), (e k : ℝ)) / (e (n + 1) : ℝ) ≤
      2 * ((4 : ℝ) / 5) ^ n := by
  have hsum : (∑ k ∈ Finset.range (n / 2 + 1), (e k : ℝ)) ≤ 2 * (e (n / 2) : ℝ) := by
    exact_mod_cast sum_e_le (n / 2)
  have hpow : (e (n / 2) : ℝ) * (2 : ℝ) ^ (n + 1 - n / 2) ≤ (e (n + 1) : ℝ) := by
    exact_mod_cast e_pow_le (m := n / 2) (n := n + 1) (by omega) (by omega)
  have hepos : (0 : ℝ) < (e (n + 1) : ℝ) := by exact_mod_cast e_pos (n + 1)
  have hempos : (0 : ℝ) < (e (n / 2) : ℝ) := by exact_mod_cast e_pos (n / 2)
  have hstep1 : (∑ k ∈ Finset.range (n / 2 + 1), (e k : ℝ)) / (e (n + 1) : ℝ) ≤
      2 / (2 : ℝ) ^ (n + 1 - n / 2) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1 - n / 2) := by positivity
    rw [div_le_div_iff₀ hepos h2pos]
    nlinarith [hsum, hpow, h2pos]
  have hstep2 : (2 : ℝ) / (2 : ℝ) ^ (n + 1 - n / 2) ≤ 2 * ((4 : ℝ) / 5) ^ n := by
    have hexp : n / 2 + 1 ≤ n + 1 - n / 2 := by omega
    have h2ge : (2 : ℝ) ^ (n / 2 + 1) ≤ (2 : ℝ) ^ (n + 1 - n / 2) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ (n + 1 - n / 2) ≤ (1 / 2 : ℝ) ^ (n / 2) := by
      rw [one_div, inv_pow, div_le_iff₀ (by positivity), inv_mul_eq_div,
        le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (n / 2 + 1) = (2 : ℝ) ^ (n / 2) * 2 := by rw [pow_succ]
      linarith
    have hcmp : (1 / 2 : ℝ) ^ (n / 2) ≤ 2 * ((4 : ℝ) / 5) ^ n := by
      have hsq : (1 / 2 : ℝ) ≤ ((4 : ℝ) / 5) ^ 2 := by norm_num
      have h1 : (1 / 2 : ℝ) ^ (n / 2) ≤ (((4 : ℝ) / 5) ^ 2) ^ (n / 2) :=
        pow_le_pow_left₀ (by norm_num) hsq (n / 2)
      rw [← pow_mul] at h1
      have h2 : ((4 : ℝ) / 5) ^ (2 * (n / 2)) ≤ 2 * ((4 : ℝ) / 5) ^ n := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have : 2 * ((k + k) / 2) = k + k := by omega
          rw [this]
          have : (0 : ℝ) ≤ ((4 : ℝ) / 5) ^ (k + k) := by positivity
          linarith
        · have : 2 * ((2 * k + 1) / 2) = 2 * k := by omega
          rw [this, pow_succ]
          have : (0 : ℝ) ≤ ((4 : ℝ) / 5) ^ (2 * k) := by positivity
          linarith
      exact h1.trans h2
    exact hdiv.trans hcmp
  exact hstep1.trans hstep2

end OMA.P_oeis_a168260

theorem OMA.solution : type_of% @OMA.S_oeis_a168260.main := by
  set α : ℝ := ((1 + Real.sqrt 5) / 2) ^ 2
  set β : ℝ := ((1 - Real.sqrt 5) / 2) ^ 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsum : α + β = 3 := by
    dsimp only [α, β]; nlinarith [hsq5]
  have hprod : α * β = 1 := by
    dsimp only [α, β]; nlinarith [hsq5]
  have hβ0 : 0 ≤ β := by dsimp only [β]; positivity
  have hβ_lt : β < 1 / 2 := by
    have hgt : (2 : ℝ) < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [β]
    nlinarith [hsq5]
  set δ : ℕ → ℝ := fun n => |(OMA.S_oeis_a168260.e (n + 1) : ℝ) /
    (OMA.S_oeis_a168260.e n : ℝ) - α|
  have hδ_step : ∀ n : ℕ, 2 ≤ n →
      δ (n + 1) ≤ (1 / 4 : ℝ) * δ n + 2 * ((4 : ℝ) / 5) ^ n := by
    intro n hn
    have he0 : (0 : ℝ) < (OMA.S_oeis_a168260.e n : ℝ) := by
      exact_mod_cast OMA.P_oeis_a168260.e_pos n
    have he1 : (0 : ℝ) < (OMA.S_oeis_a168260.e (n + 1) : ℝ) := by
      exact_mod_cast OMA.P_oeis_a168260.e_pos (n + 1)
    have h2e : 2 * (OMA.S_oeis_a168260.e n : ℝ) ≤ (OMA.S_oeis_a168260.e (n + 1) : ℝ) := by
      exact_mod_cast OMA.P_oeis_a168260.e_double n (by omega)
    set d : ℕ → ℝ := fun k => (OMA.S_oeis_a168260.e (k + 1) : ℝ) - α * (OMA.S_oeis_a168260.e k : ℝ)
    have hδ_eq : ∀ k : ℕ, δ k = |d k| / (OMA.S_oeis_a168260.e k : ℝ) := by
      intro k
      have hkpos : (0 : ℝ) < (OMA.S_oeis_a168260.e k : ℝ) := by
        exact_mod_cast OMA.P_oeis_a168260.e_pos k
      calc δ k = |d k / (OMA.S_oeis_a168260.e k : ℝ)| := by
            dsimp only [δ, d]
            rw [sub_div, mul_div_cancel_right₀ _ hkpos.ne']
        _ = |d k| / (OMA.S_oeis_a168260.e k : ℝ) := by
            rw [abs_div, abs_of_pos hkpos]
    have hdiff : d (n + 1) - β * d n =
        (OMA.S_oeis_a168260.e (n + 2) : ℝ) - 3 * (OMA.S_oeis_a168260.e (n + 1) : ℝ) +
        (OMA.S_oeis_a168260.e n : ℝ) := by
      dsimp only [d]
      nlinarith [hsum, hprod]
    have htri : |d (n + 1)| ≤ β * |d n| +
        |(OMA.S_oeis_a168260.e (n + 2) : ℝ) - 3 * (OMA.S_oeis_a168260.e (n + 1) : ℝ) +
          (OMA.S_oeis_a168260.e n : ℝ)| := by
      have : d (n + 1) = β * d n + (d (n + 1) - β * d n) := by ring
      rw [this, hdiff]
      calc |β * d n + ((OMA.S_oeis_a168260.e (n + 2) : ℝ) - 3 * (OMA.S_oeis_a168260.e (n + 1) : ℝ) +
              (OMA.S_oeis_a168260.e n : ℝ))|
          ≤ |β * d n| + |(OMA.S_oeis_a168260.e (n + 2) : ℝ) - 3 * (OMA.S_oeis_a168260.e (n + 1) : ℝ) +
              (OMA.S_oeis_a168260.e n : ℝ)| := abs_add_le _ _
        _ = β * |d n| + _ := by rw [abs_mul, abs_of_nonneg hβ0]
    rw [OMA.P_oeis_a168260.e_recurrence_abs n (by omega)] at htri
    rw [hδ_eq (n + 1), hδ_eq n]
    have hdiv : |d (n + 1)| / (OMA.S_oeis_a168260.e (n + 1) : ℝ) ≤
        (β * |d n|) / (OMA.S_oeis_a168260.e (n + 1) : ℝ) +
        (∑ k ∈ Finset.range (n / 2 + 1), (OMA.S_oeis_a168260.e k : ℝ)) /
          (OMA.S_oeis_a168260.e (n + 1) : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri he1.le
    have hfirst : (β * |d n|) / (OMA.S_oeis_a168260.e (n + 1) : ℝ) ≤
        (1 / 4 : ℝ) * (|d n| / (OMA.S_oeis_a168260.e n : ℝ)) := by
      have h1 : (β * |d n|) / (OMA.S_oeis_a168260.e (n + 1) : ℝ) ≤
          (β * |d n|) / (2 * (OMA.S_oeis_a168260.e n : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg hβ0 (abs_nonneg _)) (by linarith) h2e
      have h2 : (β * |d n|) / (2 * (OMA.S_oeis_a168260.e n : ℝ)) =
          (β / 2) * (|d n| / (OMA.S_oeis_a168260.e n : ℝ)) := by ring
      rw [h2] at h1
      have h3 : (β / 2) * (|d n| / (OMA.S_oeis_a168260.e n : ℝ)) ≤
          (1 / 4 : ℝ) * (|d n| / (OMA.S_oeis_a168260.e n : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (abs_nonneg _) he0.le)
      exact h1.trans h3
    exact hdiv.trans (add_le_add hfirst (OMA.P_oeis_a168260.tail_ratio_le n hn))
  set C : ℝ := max (δ 2 / ((4 : ℝ) / 5) ^ 2) 4
  have hC4 : 4 ≤ C := le_max_right _ _
  have hδ_bound : ∀ n : ℕ, 2 ≤ n → δ n ≤ C * ((4 : ℝ) / 5) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h2 : n = 1
      · subst h2
        have hpos : (0 : ℝ) < ((4 : ℝ) / 5) ^ 2 := by norm_num
        have hle : δ 2 / ((4 : ℝ) / 5) ^ 2 ≤ C := le_max_left _ _
        exact (div_le_iff₀ hpos).mp hle
      · have hn2 : 2 ≤ n := by omega
        have hstep := hδ_step n hn2
        have hih := ih hn2
        have hpow_pos : (0 : ℝ) ≤ ((4 : ℝ) / 5) ^ n := by positivity
        calc δ (n + 1) ≤ (1 / 4 : ℝ) * δ n + 2 * ((4 : ℝ) / 5) ^ n := hstep
          _ ≤ (1 / 4 : ℝ) * (C * ((4 : ℝ) / 5) ^ n) + 2 * ((4 : ℝ) / 5) ^ n := by linarith
          _ = (C / 4 + 2) * ((4 : ℝ) / 5) ^ n := by ring
          _ ≤ (C * (4 / 5)) * ((4 : ℝ) / 5) ^ n := by
                exact mul_le_mul_of_nonneg_right (by linarith) hpow_pos
          _ = C * ((4 : ℝ) / 5) ^ (n + 1) := by rw [pow_succ]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend0 : Filter.Tendsto (fun n : ℕ => C * ((4 : ℝ) / 5) ^ (n + 1)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((4 : ℝ) / 5) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Filter.Tendsto (fun n : ℕ => ((4 : ℝ) / 5) ^ (n + 1)) Filter.atTop (nhds 0) :=
      h1.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using h2.const_mul C
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend0.eventually (Iio_mem_nhds hε))
  refine ⟨max N 2, fun n hn => ?_⟩
  rw [Real.dist_eq, OMA.P_oeis_a168260.S_eq_e_succ (n + 1), OMA.P_oeis_a168260.S_eq_e_succ n]
  exact (hδ_bound (n + 1) (by omega)).trans_lt (hN n (le_trans (le_max_left _ _) hn))
