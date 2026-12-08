import OMAStatements.S_oeis_a284934

namespace OMA.S_oeis_a284934
open Filter Topology

lemma tm_even (m : ℕ) : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · rfl
  · unfold tm; rw [Nat.digits_def' (by decide) (by omega)]; simp

lemma tm_odd (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  unfold tm; rw [Nat.digits_def' (by decide) (by omega), show (2 * m + 1) % 2 = 1 by omega,
    show (2 * m + 1) / 2 = m by omega, List.count_cons_self]; omega

lemma tm_le (n : ℕ) : tm n ≤ 1 := by unfold tm; omega

def ch (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0
lemma ch_succ (n : ℕ) : ch (n + 1) = ch n + if tm n ≠ tm (n + 1) then 1 else 0 := Finset.sum_range_succ _ _

lemma ch_le (n : ℕ) : ch n ≤ n := by induction n with | zero => simp [ch] | succ n ih => rw [ch_succ]; split_ifs <;> omega

lemma ch_two (m : ℕ) : (ch (2 * m) : ℤ) = 2 * m - ch m := by
  induction m with
  | zero => simp [ch]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ch_succ, ch_succ, ch_succ m, tm_even, tm_odd,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, tm_even]
    have := tm_le m; have := tm_le (m + 1); push_cast; split_ifs <;> omega

lemma ch_odd (m : ℕ) : (ch (2 * m + 1) : ℤ) = 2 * m + 1 - ch m := by
  rw [ch_succ, tm_even, tm_odd]; have := tm_le m; push_cast; rw [ch_two]; split_ifs <;> omega

lemma E_bound (n : ℕ) : |3 * (ch n : ℤ) - 2 * n| ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    if h : n < 2 then interval_cases n <;> simp [ch, tm] else
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · have hl : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by rw [Nat.log_of_one_lt_of_le (by decide) (by omega), show 2 * m / 2 = m by omega]
      have := ih m (by omega); rw [ch_two, hl]; push_cast at this ⊢; rw [abs_le] at this ⊢; omega
    · have hl : Nat.log 2 (2 * m + 1) = Nat.log 2 m + 1 := by rw [Nat.log_of_one_lt_of_le (by decide) (by omega), show (2 * m + 1) / 2 = m by omega]
      have := ih m (by omega); rw [ch_odd, hl]; push_cast at this ⊢; rw [abs_le] at this ⊢; omega

def c10 (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if tm j = 1 ∧ tm (j + 1) = 0 then 1 else 0
lemma c10_succ (n : ℕ) : c10 (n + 1) = c10 n + if tm n = 1 ∧ tm (n + 1) = 0 then 1 else 0 := Finset.sum_range_succ _ _

lemma c10_bound (m : ℕ) : |6 * (c10 m : ℤ) - 2 * m| ≤ Nat.log 2 m + 4 ∧ 2 * c10 m ≤ m := by
  have h2 : 2 * c10 m + tm m = ch m := by
    induction m with | zero => simp [c10, ch, tm] | succ k ih => rw [c10_succ, ch_succ]; have := tm_le k; have := tm_le (k + 1); split_ifs <;> omega
  have hE := E_bound m; have := tm_le m; have := ch_le m; rw [abs_le] at hE ⊢; omega

lemma match_even (i : ℕ) :
    (tm (2 * i) = 1 ∧ tm (2 * i + 1) = 0 ∧ tm (2 * i + 2) = 0 ∧ tm (2 * i + 3) = 1) ↔ (tm i = 1 ∧ tm (i + 1) = 0) := by
  rw [tm_even, tm_odd, show 2 * i + 2 = 2 * (i + 1) by ring, tm_even, show 2 * i + 3 = 2 * (i + 1) + 1 by ring, tm_odd]
  have := tm_le i; have := tm_le (i + 1); omega

noncomputable def Z (k : ℕ) : ℕ := Nat.count (fun j => w j = 1) k

lemma inv (k : ℕ) : ∃ i,
    (pos k = 2 * i ∧ (k : ℤ) = 2 * i - 3 * c10 i ∧ (Z k : ℤ) = i - c10 i) ∨
    (pos k = 2 * i + 1 ∧ (k : ℤ) = 2 * i + 1 - 3 * c10 i ∧ (Z k : ℤ) = i + tm i - c10 i ∧ ¬ (tm i = 1 ∧ tm (i + 1) = 0)) := by
  induction k with
  | zero => exact ⟨0, .inl ⟨rfl, by simp [c10], by simp [Z, c10]⟩⟩
  | succ k ih =>
    obtain ⟨i, ⟨hp, hk, hz⟩ | ⟨hp, hk, hz, hn⟩⟩ := ih
    · by_cases hP : tm i = 1 ∧ tm (i + 1) = 0
      · have hm : tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1 := by rw [hp]; exact (match_even i).2 hP
        have hc : c10 (i + 2) = c10 i + 1 := by rw [c10_succ, c10_succ, if_pos hP, if_neg (by omega)]
        refine ⟨i + 2, .inl ⟨by change (if _ then _ else _) = _; rw [if_pos hm, hp]; ring, by rw [hc]; push_cast; omega, ?_⟩⟩
        rw [Z, Nat.count_succ, ← Z, show w k = 1 by unfold w; rw [if_pos hm], if_pos rfl, hc]; push_cast; omega
      · have hm : ¬ (tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1) := by rw [hp]; exact fun h => hP ((match_even i).1 h)
        refine ⟨i, .inr ⟨by change (if _ then _ else _) = _; rw [if_neg hm, hp], by push_cast; omega, ?_, hP⟩⟩
        rw [Z, Nat.count_succ, ← Z, show w k = tm i by unfold w; rw [if_neg hm, hp, tm_even]]
        have := tm_le i; split_ifs <;> (push_cast; omega)
    · have hm : ¬ (tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1) := by
        rw [hp, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring]
        simp only [tm_even, tm_odd]; have := tm_le (i + 1); omega
      have hc : c10 (i + 1) = c10 i := by rw [c10_succ, if_neg hn, add_zero]
      refine ⟨i + 1, .inl ⟨by change (if _ then _ else _) = _; rw [if_neg hm, hp]; ring, by rw [hc]; push_cast; omega, ?_⟩⟩
      rw [Z, Nat.count_succ, show w k = 1 - tm i by unfold w; rw [if_neg hm, hp, tm_odd], hc]
      change ((Z k + if 1 - tm i = 1 then 1 else 0 : ℕ) : ℤ) = _
      have := tm_le i; split_ifs <;> (push_cast at hz ⊢; omega)

lemma Z_bound (k : ℕ) : |6 * (Z k : ℤ) - 4 * k| ≤ Nat.log 2 (2 * k + 8) + 10 ∧ k ≤ 2 * Z k + 1 := by
  obtain ⟨i, ⟨_, hk, hz⟩ | ⟨_, hk, hz, _⟩⟩ := inv k <;>
  · obtain ⟨hb, h2⟩ := c10_bound i; have := tm_le i
    have hl : Nat.log 2 i ≤ Nat.log 2 (2 * k + 8) := Nat.log_mono_right (by omega)
    rw [abs_le] at hb ⊢; omega

lemma ones_inf : ({k | w k = 1}).Infinite := fun hfin => by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hc : Z (2 * B + 4) ≤ B + 1 := by
    rw [Z, Nat.count_eq_card_filter_range]
    exact (Finset.card_le_card fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (hB (show w j = 1 from (Finset.mem_filter.1 hj).2)))).trans (by simp)
  have := (Z_bound (2 * B + 4)).2; omega

def fac (p L : ℕ) : List ℕ := (List.range L).map fun i => tm (p + i)
lemma fac_succ (p L : ℕ) : fac p (L + 1) = fac p L ++ [tm (p + L)] := by simp [fac, List.range_succ]
lemma fac_take (p L m : ℕ) (h : m ≤ L) : (fac p L).take m = fac p m := List.ext_getElem (by simp [fac, h]) (by simp [fac])
lemma fac_drop (p L m : ℕ) : (fac p L).drop m = fac (p + m) (L - m) := List.ext_getElem (by simp [fac]) (fun _ _ _ => by simp [fac, add_assoc])
def mu (g : List ℕ) : List ℕ := g.flatMap fun x => [x, 1 - x]

lemma mu_fac (q m : ℕ) : mu (fac q m) = fac (2 * q) (2 * m) := by
  induction m with
  | zero => simp [mu, fac]
  | succ m ih =>
    rw [fac_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, fac_succ, fac_succ]
    unfold mu at ih ⊢; rw [List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.singleton_append,
      show 2 * q + 2 * m = 2 * (q + m) by ring, show 2 * q + (2 * m + 1) = 2 * (q + m) + 1 by ring, tm_even, tm_odd]

def facts : ℕ → List (List ℕ)
  | 0 => [[]] | 1 => [[0], [1]] | 2 => [[0, 0], [0, 1], [1, 0], [1, 1]]
  | L + 3 => (facts ((L + 3) / 2 + 1)).flatMap fun g => [(mu g).take (L + 3), ((mu g).drop 1).take (L + 3)]
termination_by L => L
decreasing_by omega

lemma fac_mem : ∀ L p, fac p L ∈ facts L := fun L => by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p
    match L, ih with
    | 0, _ => simp [fac, facts]
    | 1, _ => have := tm_le p; simp [fac, facts]; omega
    | 2, _ =>
      have := tm_le p; have := tm_le (p + 1)
      rw [show fac p 2 = [tm p, tm (p + 1)] by simp [fac, List.range_succ]]; simp only [facts]
      rcases (show tm p = 0 ∨ tm p = 1 by omega) with h | h <;> rcases (show tm (p + 1) = 0 ∨ tm (p + 1) = 1 by omega) with h' | h' <;> simp [h, h']
    | L + 3, ih =>
      rw [facts, List.mem_flatMap]; refine ⟨fac (p / 2) ((L + 3) / 2 + 1), ih _ (by omega) _, ?_⟩
      rw [mu_fac]; rcases Nat.mod_two_eq_zero_or_one p with hp | hp
      · exact List.mem_cons.2 (.inl (by rw [fac_take _ _ _ (by omega), show 2 * (p / 2) = p by omega]))
      · exact List.mem_cons.2 (.inr (List.mem_singleton.2 (by rw [fac_drop, fac_take _ _ _ (by omega), show 2 * (p / 2) + 1 = p by omega])))

def run : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | r + 1, l => if l.take 4 = [1, 0, 0, 1] then 1 :: run r (l.drop 4) else l.headD 0 :: run r l.tail

lemma run_eq : ∀ r k L, 4 * r ≤ L → run r (fac (pos k) L) = (List.range r).map fun j => w (k + j)
  | 0, _, _, _ => rfl
  | r + 1, k, L, hL => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, run, fac_take _ _ _ (by omega)]
    have miff : (tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1) ↔ fac (pos k) 4 = [1, 0, 0, 1] := by
      simp [fac, List.range_succ]
    by_cases hm : tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1
    · rw [if_pos (miff.1 hm), add_zero, show w k = 1 by unfold w; rw [if_pos hm], fac_drop,
        show pos k + 4 = pos (k + 1) by change _ = if _ then _ else _; rw [if_pos hm], run_eq r (k + 1) (L - 4) (by omega)]
      congr 1; exact List.map_congr_left fun j _ => by simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; ring
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [if_neg (fun h => hm (miff.2 h)), add_zero, show w k = tm (pos k) by unfold w; rw [if_neg hm],
        show (fac (pos k) (L' + 1)).headD 0 = tm (pos k) by simp [fac, List.range_succ_eq_map],
        ← List.drop_one, fac_drop, Nat.add_sub_cancel, show pos k + 1 = pos (k + 1) by change _ = if _ then _ else _; rw [if_neg hm],
        run_eq r (k + 1) L' (by omega)]
      congr 1; exact List.map_congr_left fun j _ => by simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; ring

lemma gap_check : ∀ f ∈ facts 12, ¬ (f.getD 0 9 = 0 ∧ f.getD 1 9 = 0) →
    (run 3 f).getD 0 9 = 1 → ((run 3 f).getD 1 9 = 1 ∨ (run 3 f).getD 2 9 = 1) := by decide +kernel

theorem conjecture : (∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (3 / 2)) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · classical
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let p := fun k => w k = 1; let k1 := Nat.nth p m; let k2 := Nat.nth p (m + 1)
    have hp1 : p k1 := Nat.nth_mem_of_infinite ones_inf m
    have hc1 : Nat.count p k1 = m := Nat.count_nth_of_infinite ones_inf m
    have hlt : k1 < k2 := Nat.nth_strictMono ones_inf (by omega)
    have hsync : ¬ (tm (pos k1) = 0 ∧ tm (pos k1 + 1) = 0) := by
      obtain ⟨i, ⟨hp, _, _⟩ | ⟨hp, _, _, hn⟩⟩ := inv k1
      · rw [hp, tm_even, tm_odd]; omega
      · rw [hp, tm_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, tm_even]; have := tm_le i; omega
    have hgap : w (k1 + 1) = 1 ∨ w (k1 + 2) = 1 := by
      have h := gap_check (fac (pos k1) 12) (fac_mem 12 (pos k1)) (by simpa [fac] using hsync)
      rw [run_eq 3 k1 12 (by decide)] at h; simpa using h hp1
    obtain ⟨d, hd1, hd2, hpd⟩ : ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ p (k1 + d) := by rcases hgap with h | h; exacts [⟨1, by omega, by omega, h⟩, ⟨2, by omega, by omega, h⟩]
    have hcnt : m + 1 < Nat.count p (k1 + 3) := by
      have e1 : Nat.count p (k1 + 1) = m + 1 := by rw [Nat.count_succ, hc1, if_pos hp1]
      have e2 : Nat.count p (k1 + d + 1) = Nat.count p (k1 + d) + 1 := by rw [Nat.count_succ, if_pos hpd]
      have := Nat.count_monotone p (show k1 + 1 ≤ k1 + d by omega)
      have := Nat.count_monotone p (show k1 + d + 1 ≤ k1 + 3 by omega); omega
    have hk2 : k2 < k1 + 3 := Nat.nth_lt_of_lt_count hcnt
    have ha1 : a (m + 2 - 1) = k1 + 1 := by change Nat.nth p (m + 2 - 1 - 1) + 1 = _; rw [show m + 2 - 1 - 1 = m by omega]
    have ha2 : a (m + 2) = k2 + 1 := by change Nat.nth p (m + 2 - 1) + 1 = _; rw [show m + 2 - 1 = m + 1 by omega]
    rw [ha1, ha2]; omega
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ᶠ n : ℕ in atTop, ‖(a n : ℝ) / n - 3 / 2‖ ≤ (1 / 4) * ((Real.logb 2 (8 * n + 8) + 12) / n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      set k := Nat.nth (fun k => w k = 1) (n - 1)
      have hZ : Z k = n - 1 := Nat.count_nth_of_infinite ones_inf (n - 1)
      obtain ⟨h1, h2⟩ := Z_bound k; rw [hZ] at h1 h2
      have hlog : (Nat.log 2 (2 * k + 8) : ℝ) ≤ Real.logb 2 (8 * n + 8) :=
        (Real.natLog_le_logb _ _).trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast (by omega : 2 * k + 8 ≤ 8 * n + 8)))
      rw [abs_le] at h1; rw [show ((n - 1 : ℕ) : ℤ) = n - 1 by omega] at h1
      have h1a : -((Nat.log 2 (2 * k + 8) : ℝ) + 10) ≤ 6 * ((n : ℝ) - 1) - 4 * k := by exact_mod_cast h1.1
      have h1b : 6 * ((n : ℝ) - 1) - 4 * k ≤ Nat.log 2 (2 * k + 8) + 10 := by exact_mod_cast h1.2
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, show (a n : ℝ) / n - 3 / 2 = (4 * ((k : ℝ) + 1) - 6 * n) / (4 * n) by
          rw [show a n = k + 1 by unfold a; rfl]; push_cast; field_simp; ring,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * n), div_le_iff₀ (by positivity),
        show (1 / 4 : ℝ) * ((Real.logb 2 (8 * n + 8) + 12) / n) * (4 * n) = Real.logb 2 (8 * n + 8) + 12 by field_simp, abs_le]
      constructor <;> linarith
    have hlog0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) := hlog0.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have h3 : Tendsto (fun n : ℕ => Real.log (1 + 1 / (n : ℝ)) / Real.log 2) atTop (𝓝 (Real.log (1 + 0) / Real.log 2)) :=
      ((tendsto_const_nhds.add h2).log (by norm_num)).div_const _
    have hlim : Tendsto (fun n : ℕ => (1 / 4 : ℝ) * ((Real.logb 2 (8 * n + 8) + 12) / n)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n : ℕ => (1 / Real.log 2) * (Real.log (n : ℝ) / n) + (Real.log 8 / Real.log 2 + 12) * (1 / n) +
          (Real.log (1 + 1 / (n : ℝ)) / Real.log 2) * (1 / n)) atTop (𝓝 0) := by
        simpa using ((h1.const_mul _).add (h2.const_mul _)).add (h3.mul h2)
      have hsum' : Tendsto (fun n : ℕ => (1 / 4 : ℝ) * ((1 / Real.log 2) * (Real.log (n : ℝ) / n) + (Real.log 8 / Real.log 2 + 12) * (1 / n) +
          (Real.log (1 + 1 / (n : ℝ)) / Real.log 2) * (1 / n))) atTop (𝓝 0) := by simpa using hsum.const_mul (1 / 4 : ℝ)
      refine hsum'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hs : Real.log (8 * (n : ℝ) + 8) = Real.log 8 + Real.log n + Real.log (1 + 1 / n) := by
        rw [← Real.log_mul (by norm_num) hnp.ne', ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      unfold Real.logb; rw [hs]; field_simp; ring
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb hlim

end OMA.S_oeis_a284934

theorem OMA.solution : type_of% @OMA.S_oeis_a284934.main := OMA.S_oeis_a284934.conjecture
