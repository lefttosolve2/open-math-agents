import OMAStatements.S_oeis_a292306

open Filter Finset Asymptotics Real
open scoped Topology BigOperators

namespace OMA.S_oeis_a292306

private lemma card_sq (s : Finset ℕ) (h : 0 ∉ s) : s.card ^ 2 ≤ 2 * ∑ i ∈ s, i := by
  induction s using induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have h₀ : 0 ∉ s := fun hx => h (mem_insert_of_mem hx)
    have hs : s ⊆ Ico 1 a := fun x hx => mem_Ico.mpr ⟨by
      by_contra! hz
      exact h₀ (by simpa [show x = 0 by omega] using hx), ha x hx⟩
    have hc := card_le_card hs
    simp at hc
    have : a ≠ 0 := fun e => h (e ▸ mem_insert_self a s)
    have hm : a ∉ s := fun hx => (ha a hx).false
    rw [card_insert_of_notMem hm, sum_insert hm]
    nlinarith [ih h₀, show s.card < a by omega]

private lemma exists_partition {n k : ℕ} (hk : (k + 1) * (k + 2) ≤ 2 * n) :
    ∃ p : Nat.Partition n, p.parts.Nodup ∧ p.parts.card = k + 1 := by
  let s := Ioc 0 k
  let t := ∑ i ∈ s, i
  have ht := sum_range_id_mul_two (k + 1)
  rw [Nat.range_succ_eq_Icc_zero, ← Ioc_insert_left (Nat.zero_le k), sum_insert (by simp)] at ht
  simp at ht
  have ht' : t * 2 = (k + 1) * k := ht
  let m := n - t
  have hnt : t + k + 1 ≤ n := by nlinarith
  have hm : k < m := by dsimp [m]; omega
  have hx : m ∉ s := fun h => hm.not_ge (mem_Ioc.mp h).2
  let S := insert m s
  have hsum : ∑ i ∈ S, i = n := by
    rw [sum_insert hx]
    change n - t + t = n
    omega
  rw [sum_eq_multiset_sum] at hsum
  refine ⟨⟨S.val, fun {i} hi => ?_, by simpa only [Multiset.map_id'] using hsum⟩, S.nodup, ?_⟩
  · change i ∈ insert m s at hi
    rcases mem_insert.mp hi with rfl | h
    · omega
    · exact (mem_Ioc.mp h).1
  · change (insert m s).card = _
    simp [hx, s, Nat.card_Ioc]

private lemma bounds {n : ℕ} (hn : 2 ≤ n) :
    (n ^ n) ^ ((2 * n).sqrt - 1) ≤ a n ∧ a n ≤ 2 ^ n * (n ^ n) ^ (2 * n).sqrt := by
  let r := (2 * n).sqrt
  have hr : 2 ≤ r := Nat.le_sqrt.2 (by omega)
  have hsq : r * r ≤ 2 * n := Nat.sqrt_le _
  obtain ⟨p, hp, hc⟩ := exists_partition (k := r - 2) (n := n) (by
    rw [show r - 2 + 2 = r by omega]
    exact (Nat.mul_le_mul_right _ (by omega)).trans hsq)
  let s := univ.filter fun q : Nat.Partition n => q.parts.Nodup
  constructor
  · change (n ^ n) ^ (r - 1) ≤ _
    rw [show r - 1 = p.parts.card by omega]
    exact single_le_sum (f := fun q : Nat.Partition n => (n ^ n) ^ q.parts.card)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ p, hp⟩)
  · calc
      a n ≤ s.card * (n ^ n) ^ r := s.sum_le_card_nsmul _ _ fun q hq => by
        apply Nat.pow_le_pow_right (by positivity)
        apply Nat.le_sqrt'.2
        let t : Finset ℕ := ⟨q.parts, (mem_filter.mp hq).2⟩
        have h := card_sq t fun hz => (q.parts_pos hz).false
        simpa [sum_eq_multiset_sum, t, q.parts_sum] using h
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        refine s.card_le_univ.trans ((Fintype.card_le_of_surjective _
          (Nat.Partition.ofComposition_surj (n := n))).trans ?_)
        rw [composition_card]
        exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma log_bounds {n : ℕ} (hn : 2 ≤ n) :
    (√(2 * (n : ℝ)) - 2) * (n * log n) ≤ log (a n) ∧
      log (a n) ≤ (√(2 * (n : ℝ)) + 1) * (n * log n) := by
  obtain ⟨hl, hu⟩ := bounds hn
  let r := (2 * n).sqrt
  have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hlog := log_pos (show (1 : ℝ) < n by linarith)
  have hr : 1 ≤ r := Nat.le_sqrt.2 (by omega)
  have h₁ := nat_sqrt_le_real_sqrt (a := 2 * n)
  have h₂' := real_sqrt_le_nat_sqrt_succ (a := 2 * n)
  push_cast at h₁ h₂'
  have hl' : ((n : ℝ) ^ n) ^ (r - 1) ≤ a n := by exact_mod_cast hl
  have hu' : (a n : ℝ) ≤ (2 : ℝ) ^ n * ((n : ℝ) ^ n) ^ r := by exact_mod_cast hu
  have hL := log_le_log (by positivity) hl'
  have hU := log_le_log ((by positivity : 0 < ((n : ℝ) ^ n) ^ (r - 1)).trans_le hl') hu'
  simp [log_mul, log_pow, Nat.cast_sub hr, hn₀.ne'] at hL hU
  constructor
  · refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans hL
    dsimp [r]
    linarith
  · refine hU.trans ?_
    rw [add_comm _ 1, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) h₂) hn₀.le)
      (mul_le_mul_of_nonneg_right h₁ (by positivity))

end OMA.S_oeis_a292306

open OMA.S_oeis_a292306

theorem OMA.solution : type_of% @OMA.S_oeis_a292306.main := by
  let s (n : ℕ) := √(2 * (n : ℝ))
  let w (n : ℕ) := (n : ℝ) * log n
  let b (c : ℝ) (n : ℕ) := (s n + c) * w n
  have hs : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have he (c : ℝ) : IsEquivalent atTop (b c) (s * w) :=
    (IsEquivalent.refl (u := s) |>.add_const_of_norm_tendsto_atTop
      (tendsto_norm_atTop_atTop.comp hs)).mul IsEquivalent.refl
  have hp : ∀ᶠ n in atTop, 0 < (s * w) n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have := log_pos h
    dsimp [s, w]
    positivity
  have ht c := (isEquivalent_iff_tendsto_one (hp.mono fun _ h => h.ne')).mp (he c)
  have hb := (eventually_ge_atTop (2 : ℕ)).mono fun n hn => log_bounds hn
  refine (isEquivalent_of_tendsto_one ((ht (-2)).squeeze' (ht 1) ?_ ?_)).trans
    ((he (-1 / 2)).symm.congr_right ?_)
  · filter_upwards [hb, hp] with n h hpos
    exact div_le_div_of_nonneg_right (by simpa [b, s, w, sub_eq_add_neg] using h.1) hpos.le
  · filter_upwards [hb, hp] with n h hpos
    exact div_le_div_of_nonneg_right h.2 hpos.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [b, s, w]
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, rpow_add h, rpow_one, ← sqrt_eq_rpow,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
