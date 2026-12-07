import OMAStatements.S_oeis_a284933

namespace OMA.S_oeis_a284933
open Filter Topology

lemma tm_ev m : tm (2 * m) = tm m := by
  rcases Nat.eq_zero_or_pos m with rfl | _; · rfl
  unfold tm; rw [Nat.digits_def' (by norm_num) (by omega)]; simp

lemma tm_od m : tm (2 * m + 1) = 1 - tm m := by
  unfold tm; rw [Nat.digits_def' (by norm_num) (by omega), show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega, List.count_cons_self]; omega

lemma tm_le n : tm n ≤ 1 := by unfold tm; omega

def ch n := ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0
lemma ch_s n : ch (n + 1) = ch n + if tm n ≠ tm (n + 1) then 1 else 0 := Finset.sum_range_succ ..
lemma ch_le n : ch n ≤ n := by induction n with | zero => simp [ch] | succ n ih => rw [ch_s]; split_ifs <;> omega

lemma ch_2m m : (ch (2 * m) : ℤ) = 2 * m - ch m := by
  induction m with
  | zero => simp [ch]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ch_s, ch_s, ch_s m, tm_ev, tm_od, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, tm_ev]
    have := tm_le m; have := tm_le (m + 1); push_cast; split_ifs <;> omega

lemma ch_2m1 m : (ch (2 * m + 1) : ℤ) = 2 * m + 1 - ch m := by
  rw [ch_s, tm_ev, tm_od]; have := tm_le m; push_cast; rw [ch_2m]; split_ifs <;> omega

def E (n : ℕ) : ℤ := 3 * (ch n : ℤ) - 2 * n
lemma E_bd n : |E n| ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp [E, ch, tm]
    · obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hlog : Nat.log 2 n = Nat.log 2 m + 1 := by rw [Nat.log_of_one_lt_of_le (by norm_num) h, show n / 2 = m by omega]
        have hE : E n = -E m := by unfold E; rw [hm, ch_2m]; push_cast; ring
        rw [hE, abs_neg, hlog]; have := ih m (by omega); push_cast; linarith
      · have hlog : Nat.log 2 n = Nat.log 2 m + 1 := by rw [Nat.log_of_one_lt_of_le (by norm_num) h, show n / 2 = m by omega]
        have hE : E n = 1 - E m := by unfold E; rw [hm, ch_2m1]; push_cast; ring
        rw [hE, hlog]; have := ih m (by omega); push_cast; have := abs_sub (1 : ℤ) (E m); norm_num at this; linarith

def c10 n := ∑ j ∈ Finset.range n, if tm j = 1 ∧ tm (j + 1) = 0 then 1 else 0
lemma c10_s n : c10 (n + 1) = c10 n + if tm n = 1 ∧ tm (n + 1) = 0 then 1 else 0 := Finset.sum_range_succ ..

lemma c10_bd m : |6 * (c10 m : ℤ) - 2 * m| ≤ Nat.log 2 m + 4 ∧ 2 * c10 m ≤ m := by
  have h2 : 2 * c10 m + tm m = ch m := by
    induction m with | zero => simp [c10, ch, tm] | succ n ih => rw [c10_s, ch_s]; have := tm_le n; have := tm_le (n + 1); split_ifs <;> omega
  have hE := E_bd m; have := tm_le m; have := ch_le m; unfold E at hE; rw [abs_le] at hE ⊢; exact ⟨⟨by omega, by omega⟩, by omega⟩

lemma m_ev i : (tm (2 * i) = 1 ∧ tm (2 * i + 1) = 0 ∧ tm (2 * i + 2) = 0 ∧ tm (2 * i + 3) = 1) ↔ (tm i = 1 ∧ tm (i + 1) = 0) := by
  rw [tm_ev, tm_od, show 2 * i + 2 = 2 * (i + 1) by ring, tm_ev, show 2 * i + 3 = 2 * (i + 1) + 1 by ring, tm_od]
  have := tm_le i; have := tm_le (i + 1); omega

lemma nm_od i : ¬ (tm (2 * i + 1) = 1 ∧ tm (2 * i + 1 + 1) = 0 ∧ tm (2 * i + 1 + 2) = 0 ∧ tm (2 * i + 1 + 3) = 1) := by
  rintro ⟨_, h1, h2, _⟩; rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, tm_ev] at h1
  rw [show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by ring, tm_od] at h2; have := tm_le (i + 1); omega

noncomputable def Z k := Nat.count (w · = 0) k

lemma inv k : ∃ i, (pos k = 2 * i ∧ (k : ℤ) = 2 * i - 3 * c10 i ∧ (Z k : ℤ) = i - 2 * c10 i) ∨
    (pos k = 2 * i + 1 ∧ (k : ℤ) = 2 * i + 1 - 3 * c10 i ∧ (Z k : ℤ) = i + ((if tm i = 0 then 1 else 0 : ℕ) : ℤ) - 2 * c10 i ∧ ¬ (tm i = 1 ∧ tm (i + 1) = 0)) := by
  induction k with
  | zero => exact ⟨0, .inl ⟨rfl, by simp [c10], by simp [Z, c10]⟩⟩
  | succ k ih =>
    obtain ⟨i, ⟨hp, hk, hz⟩ | ⟨hp, hk, hz, hn⟩⟩ := ih
    · by_cases hP : tm i = 1 ∧ tm (i + 1) = 0
      · have hm : tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1 := hp ▸ (m_ev i).2 hP
        have hc : c10 (i + 2) = c10 i + 1 := by rw [c10_s, c10_s, if_pos hP, if_neg (by omega)]
        refine ⟨i + 2, .inl ⟨by change (if _ then _ else _) = _; rw [if_pos hm, hp]; ring, by rw [hc]; push_cast; linarith, ?_⟩⟩
        rw [Z, Nat.count_succ, show w k = 1 by unfold w; rw [if_pos hm], if_neg one_ne_zero, add_zero, hc]; change (Z k : ℤ) = _; push_cast; linarith
      · have hm : ¬ (tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1) := fun h => hP ((m_ev i).1 (hp ▸ h))
        refine ⟨i, .inr ⟨by change (if _ then _ else _) = _; rw [if_neg hm, hp], by push_cast; linarith, ?_, hP⟩⟩
        rw [Z, Nat.count_succ, show w k = tm i by unfold w; rw [if_neg hm, hp, tm_ev]]; change ((Z k + if tm i = 0 then 1 else 0 : ℕ) : ℤ) = _; push_cast; linarith
    · have hm : ¬ (tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1) := hp ▸ nm_od i
      have hc : c10 (i + 1) = c10 i := by rw [c10_s, if_neg hn, add_zero]
      refine ⟨i + 1, .inl ⟨by change (if _ then _ else _) = _; rw [if_neg hm, hp]; ring, by rw [hc]; push_cast; linarith, ?_⟩⟩
      rw [Z, Nat.count_succ, show w k = 1 - tm i by unfold w; rw [if_neg hm, hp, tm_od], hc]
      change ((Z k + if 1 - tm i = 0 then 1 else 0 : ℕ) : ℤ) = _
      have := tm_le i; rcases (show tm i = 0 ∨ tm i = 1 by omega) with h | h <;> rw [h] at hz ⊢ <;> norm_num at hz ⊢ <;> linarith

def fac p L := (List.range L).map fun i => tm (p + i)
lemma fac_s p L : fac p (L + 1) = fac p L ++ [tm (p + L)] := by simp [fac, List.range_succ]
lemma fac_tk p L m (h : m ≤ L) : (fac p L).take m = fac p m := List.ext_getElem (by simp [fac, h]) fun _ _ _ => by simp [fac]
lemma fac_dr p L m : (fac p L).drop m = fac (p + m) (L - m) := List.ext_getElem (by simp [fac]) fun _ _ _ => by simp [fac]; ring_nf

def mu (g : List ℕ) := g.flatMap fun x => [x, 1 - x]
lemma mu_fac q m : mu (fac q m) = fac (2 * q) (2 * m) := by
  induction m with
  | zero => simp [mu, fac]
  | succ m ih =>
    rw [fac_s, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, fac_s, fac_s]; unfold mu at ih ⊢
    rw [List.flatMap_append, ih, show tm (2 * q + 2 * m) = tm (q + m) by rw [show 2 * q + 2 * m = 2 * (q + m) by ring, tm_ev],
      show tm (2 * q + (2 * m + 1)) = 1 - tm (q + m) by rw [show 2 * q + (2 * m + 1) = 2 * (q + m) + 1 by ring, tm_od]]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.singleton_append]

def facts : ℕ → List (List ℕ)
  | 0 => [[]] | 1 => [[0], [1]] | 2 => [[0, 0], [0, 1], [1, 0], [1, 1]]
  | L + 3 => (facts ((L + 3) / 2 + 1)).flatMap fun g => [(mu g).take (L + 3), ((mu g).drop 1).take (L + 3)]
termination_by L => L
decreasing_by omega

lemma fac_mem : ∀ L p, fac p L ∈ facts L := fun L => by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro p; match L, ih with
    | 0, _ => simp [fac, facts]
    | 1, _ => have := tm_le p; simp [fac, facts]; omega
    | 2, _ =>
      have := tm_le p; have := tm_le (p + 1); rw [show fac p 2 = [tm p, tm (p + 1)] by simp [fac, List.range_succ]]; simp only [facts]
      rcases (show tm p = 0 ∨ tm p = 1 by omega) with h | h <;> rcases (show tm (p + 1) = 0 ∨ tm (p + 1) = 1 by omega) with h' | h' <;> simp [h, h']
    | L + 3, ih =>
      rw [facts, List.mem_flatMap]; refine ⟨fac (p / 2) ((L + 3) / 2 + 1), ih _ (by omega) _, ?_⟩; rw [mu_fac]
      rcases Nat.mod_two_eq_zero_or_one p with hp | hp
      · exact List.mem_cons.2 (.inl (by rw [fac_tk _ _ _ (by omega), show 2 * (p / 2) = p by omega]))
      · exact List.mem_cons.2 (.inr (List.mem_singleton.2 (by rw [fac_dr, fac_tk _ _ _ (by omega), show 2 * (p / 2) + 1 = p by omega])))

def run : ℕ → List ℕ → List ℕ
  | 0, _ => [] | r + 1, l => if l.take 4 = [1, 0, 0, 1] then 1 :: run r (l.drop 4) else l.headD 0 :: run r l.tail

lemma run_eq : ∀ r k L, 4 * r ≤ L → run r (fac (pos k) L) = (List.range r).map fun j => w (k + j)
  | 0, _, _, _ => rfl
  | r + 1, k, L, hL => by
    have miff p : (tm p = 1 ∧ tm (p + 1) = 0 ∧ tm (p + 2) = 0 ∧ tm (p + 3) = 1) ↔ fac p 4 = [1, 0, 0, 1] := by simp [fac, List.range_succ]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, run, fac_tk _ _ _ (by omega)]
    by_cases hm : tm (pos k) = 1 ∧ tm (pos k + 1) = 0 ∧ tm (pos k + 2) = 0 ∧ tm (pos k + 3) = 1
    · rw [if_pos ((miff _).1 hm), add_zero, show w k = 1 by unfold w; rw [if_pos hm], fac_dr,
        show pos k + 4 = pos (k + 1) by change _ = if _ then _ else _; rw [if_pos hm], run_eq r (k + 1) (L - 4) (by omega)]
      exact congrArg (1 :: ·) (List.map_congr_left fun j _ => by simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; ring)
    · have hh : (fac (pos k) L).headD 0 = tm (pos k) := by obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩; simp [fac, List.range_succ_eq_map]
      rw [if_neg (fun h => hm ((miff _).2 h)), add_zero, show w k = tm (pos k) by unfold w; rw [if_neg hm], hh, ← List.drop_one, fac_dr,
        show pos k + 1 = pos (k + 1) by change _ = if _ then _ else _; rw [if_neg hm], run_eq r (k + 1) (L - 1) (by omega)]
      exact congrArg (tm (pos k) :: ·) (List.map_congr_left fun j _ => by simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; ring)

lemma gap_chk : ∀ f ∈ facts 20, ¬ (f.getD 0 9 = 0 ∧ f.getD 1 9 = 0) → (run 5 f).getD 0 9 = 0 →
    (run 5 f).getD 1 9 = 1 ∧ ((run 5 f).getD 2 9 = 0 ∨ (run 5 f).getD 3 9 = 0 ∨ (run 5 f).getD 4 9 = 0) := by decide +kernel

lemma gap k (hk : w k = 0) : w (k + 1) = 1 ∧ ∃ d, 2 ≤ d ∧ d ≤ 4 ∧ w (k + d) = 0 := by
  have sy : ¬ (tm (pos k) = 0 ∧ tm (pos k + 1) = 0) := by
    obtain ⟨i, ⟨hp, -, -⟩ | ⟨hp, -, -, hn⟩⟩ := inv k
    · rw [hp, tm_ev, tm_od]; omega
    · rw [hp, tm_od, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, tm_ev]; have := tm_le i; omega
  have h := gap_chk (fac (pos k) 20) (fac_mem 20 (pos k)) (by simpa [fac] using sy)
  rw [run_eq 5 k 20 (by norm_num)] at h; simp at h
  obtain ⟨h1, h | h | h⟩ := h hk
  · exact ⟨h1, 2, by decide, by decide, h⟩
  · exact ⟨h1, 3, by decide, by decide, h⟩
  · exact ⟨h1, 4, by decide, by decide, h⟩

lemma w0 : w 0 = 0 := by decide

lemma z_inf : (setOf (w · = 0)).Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
  have hall : ∀ m, ∃ k, m ≤ k ∧ w k = 0 := fun m => by
    induction m with | zero => exact ⟨0, le_rfl, w0⟩ | succ m ih => obtain ⟨k, _, hk2⟩ := ih; obtain ⟨-, d, _, _, hd⟩ := gap k hk2; exact ⟨k + d, by omega, hd⟩
  obtain ⟨k, _, hk2⟩ := hall (B + 1); have := hB hk2; omega

lemma nxt_lt k1 (hp1 : w k1 = 0) {m} (hc1 : Nat.count (w · = 0) k1 = m) : Nat.nth (w · = 0) (m + 1) < k1 + 5 := by
  obtain ⟨-, d, _, _, hpd⟩ := gap k1 hp1
  apply Nat.nth_lt_of_lt_count
  have := Nat.count_succ (w · = 0) k1; rw [hc1, if_pos hp1] at this
  have := Nat.count_succ (w · = 0) (k1 + d); rw [if_pos hpd] at this
  have := Nat.count_monotone (w · = 0) (show k1 + 1 ≤ k1 + d by omega)
  have := Nat.count_monotone (w · = 0) (show k1 + d + 1 ≤ k1 + 5 by omega); omega

theorem conjecture : (∀ n : ℕ, 2 ≤ n → a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 ∨ a n - a (n - 1) = 4) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 3) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · classical obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set k1 := Nat.nth (w · = 0) m; set k2 := Nat.nth (w · = 0) (m + 1)
    have hp1 := Nat.nth_mem_of_infinite z_inf m; have hp2 := Nat.nth_mem_of_infinite z_inf (m + 1)
    have hlt := Nat.nth_strictMono z_inf (show m < m + 1 by omega)
    have hne : k2 ≠ k1 + 1 := fun h => by have := (gap k1 hp1).1; rw [← h] at this; change w k2 = 0 at hp2; omega
    have hk2lt := nxt_lt k1 hp1 (Nat.count_nth_of_infinite z_inf m)
    have ha1 : a (m + 2 - 1) = k1 + 1 := by change Nat.nth (w · = 0) (m + 2 - 1 - 1) + 1 = _; rw [show m + 2 - 1 - 1 = m by omega]
    have ha2 : a (m + 2) = k2 + 1 := by change Nat.nth (w · = 0) (m + 2 - 1) + 1 = _; rw [show m + 2 - 1 = m + 1 by omega]
    rw [ha1, ha2]; omega
  · have nth_le m : Nat.nth (w · = 0) m ≤ 4 * m := by
      induction m with
      | zero => rw [Nat.nth_zero]; exact Nat.sInf_le w0
      | succ m ih => have := nxt_lt _ (Nat.nth_mem_of_infinite z_inf m) (Nat.count_nth_of_infinite z_inf m); omega
    have zbd k : |6 * (Z k : ℤ) - 2 * k| ≤ Nat.log 2 (2 * k + 8) + 10 := by
      obtain ⟨i, ⟨_, hk, hz⟩ | ⟨_, hk, hz, -⟩⟩ := inv k
      · obtain ⟨hb, _⟩ := c10_bd i; have := Nat.log_mono_right (b := 2) (show i ≤ 2 * k + 8 by omega); rw [abs_le] at hb ⊢; exact ⟨by omega, by omega⟩
      · obtain ⟨hb, _⟩ := c10_bd i; have := Nat.log_mono_right (b := 2) (show i ≤ 2 * k + 8 by omega)
        have hind : (if tm i = 0 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
        generalize (if tm i = 0 then 1 else 0 : ℕ) = e at hz hind; rw [abs_le] at hb ⊢; exact ⟨by omega, by omega⟩
    have abd n (hn : 1 ≤ n) : |2 * (a n : ℝ) - 6 * n| ≤ Real.logb 2 (8 * n + 8) + 14 := by
      set k := Nat.nth (w · = 0) (n - 1)
      have h1 := zbd k; rw [show Z k = n - 1 from Nat.count_nth_of_infinite z_inf (n - 1)] at h1
      have hk2 : k ≤ 4 * n := by have := nth_le (n - 1); omega
      have hlog : (Nat.log 2 (2 * k + 8) : ℝ) ≤ Real.logb 2 (8 * n + 8) :=
        (Real.natLog_le_logb _ _).trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast (show 2 * k + 8 ≤ 8 * n + 8 by omega)))
      rw [abs_le] at h1; rw [show ((n - 1 : ℕ) : ℤ) = n - 1 by omega] at h1; rw [abs_le, show a n = k + 1 from rfl]; push_cast
      have h1a : -(Nat.log 2 (2 * k + 8) + 10 : ℝ) ≤ 6 * ((n : ℤ) - 1) - 2 * k := by exact_mod_cast h1.1
      have h1b : (6 * ((n : ℤ) - 1) - 2 * k : ℝ) ≤ Nat.log 2 (2 * k + 8) + 10 := by exact_mod_cast h1.2
      push_cast at h1a h1b; exact ⟨by linarith, by linarith⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ᶠ n : ℕ in atTop, ‖(a n : ℝ) / n - 3‖ ≤ (1 / 2) * ((Real.logb 2 (8 * n + 8) + 14) / n) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, show (a n : ℝ) / n - 3 = (2 * a n - 6 * n) / (2 * n) by field_simp; ring,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n), div_le_iff₀ (by positivity)]
      calc |2 * (a n : ℝ) - 6 * n| ≤ Real.logb 2 (8 * n + 8) + 14 := abd n hn
        _ = 1 / 2 * ((Real.logb 2 (8 * n + 8) + 14) / n) * (2 * n) := by field_simp
    have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
    have h3 : Tendsto (fun n : ℕ => Real.log (1 + 1 / (n : ℝ)) / Real.log 2) atTop (𝓝 (Real.log (1 + 0) / Real.log 2)) :=
      ((tendsto_const_nhds.add h2).log (by norm_num)).div_const _
    have hsum : Tendsto (fun n : ℕ => 1 / Real.log 2 * (Real.log (n : ℝ) / n) + (Real.log 8 / Real.log 2 + 14) * (1 / n) + Real.log (1 + 1 / (n : ℝ)) / Real.log 2 * (1 / n)) atTop (𝓝 0) := by
      simpa using ((h1.const_mul (1 / Real.log 2)).add (h2.const_mul (Real.log 8 / Real.log 2 + 14))).add (h3.mul h2)
    have hlim : Tendsto (fun n : ℕ => (Real.logb 2 (8 * n + 8) + 14) / (n : ℝ)) atTop (𝓝 0) :=
      hsum.congr' <| by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnp : (0 : ℝ) < n := by exact_mod_cast hn
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hsp : Real.log (8 * n + 8) = Real.log 8 + Real.log n + Real.log (1 + 1 / n) := by
          rw [← Real.log_mul (by norm_num) hnp.ne', ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
        unfold Real.logb; rw [hsp]; field_simp; ring
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb (by simpa only [mul_zero] using hlim.const_mul (1 / 2))

end OMA.S_oeis_a284933

theorem OMA.solution : type_of% @OMA.S_oeis_a284933.main := OMA.S_oeis_a284933.conjecture
