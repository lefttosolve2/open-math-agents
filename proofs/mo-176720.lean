import OMAStatements.S_mo_176720

open MeasureTheory intervalIntegral
open OMA.S_mo_176720

lemma bmo_integral_sub_avg (u : ℝ → ℝ) (a b c : ℝ) (h : a < b)
    (hu : IntervalIntegrable u volume a b) :
    (∫ x in a..b, u x - c) = (b-a) * (avg u a b - c) := by
  rw [intervalIntegral.integral_sub hu intervalIntegrable_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, avg]
  field_simp [ne_of_gt (sub_pos.mpr h)]

lemma bmo_avg_le (u : ℝ → ℝ) (a b c : ℝ) (h : a < b)
    (hu : IntervalIntegrable u volume a b) :
    (b-a) * |avg u a b - c| ≤ ∫ x in a..b, |u x - c| := by
  have hh := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun x => u x - c) h.le
  rw [bmo_integral_sub_avg u a b c h hu, abs_mul, abs_of_pos (sub_pos.mpr h)] at hh
  exact hh

lemma bmo_int_le_local (u : ℝ → ℝ) (a b M : ℝ) (h : a < b) (hm : osc u a b ≤ M) :
    (∫ x in a..b, |u x - avg u a b|) ≤ (b-a) * M := by
  unfold osc at hm
  have he : 0 < b-a := sub_pos.mpr h
  rw [← div_eq_inv_mul] at hm
  exact (div_le_iff₀ he).mp hm |>.trans_eq (mul_comm _ _)

lemma bmo_change_center (u : ℝ → ℝ) (a b c d : ℝ) (h : a ≤ b)
    (hu : IntervalIntegrable u volume a b) :
    (∫ x in a..b, |u x - d|) ≤ (∫ x in a..b, |u x - c|) + (b-a) * |c-d| := by
  have hc : IntervalIntegrable (fun x => |u x - c|) volume a b :=
    (hu.sub intervalIntegrable_const).abs
  have hd : IntervalIntegrable (fun x => |u x - d|) volume a b :=
    (hu.sub intervalIntegrable_const).abs
  rw [← smul_eq_mul, ← intervalIntegral.integral_const, ← intervalIntegral.integral_add hc intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on h hd (hc.add intervalIntegrable_const)
  intro x _
  rw [show u x - d = (u x - c) + (c-d) by ring]
  exact abs_add_le _ _

lemma bmo_adj (u : ℝ → ℝ) (a b c M : ℝ) (hab : a < b) (hbc : b < c)
    (hL : b-a = c-b) (hM : osc u a c ≤ M)
    (hint : ∀ a b, IntervalIntegrable u volume a b) :
    |avg u b c - avg u a b| ≤ 2*M := by
  set m := avg u a c
  have h₁ := bmo_avg_le u a b m hab (hint _ _)
  have h₂ := bmo_avg_le u b c m hbc (hint _ _)
  have hi (v w : ℝ) : IntervalIntegrable (fun x => |u x - m|) volume v w :=
    ((hint v w).sub intervalIntegrable_const).abs
  have h := add_le_add h₁ h₂
  rw [intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)] at h
  have hh := h.trans (bmo_int_le_local u a c M (hab.trans hbc) hM)
  have hh' : (b-a) * (|avg u b c - m| + |avg u a b - m|) ≤ (b-a) * (2*M) := by
    rw [hL] at hh ⊢
    have he : c-a = 2*(c-b) := by linarith
    rw [he] at hh
    rw [mul_add]
    linarith only [hh]
  apply (abs_sub_le _ _ _).trans
  rw [abs_sub_comm m (avg u a b)]
  exact le_of_mul_le_mul_left hh' (sub_pos.mpr hab)

theorem OMA.solution : type_of% @OMA.S_mo_176720.main := by
  intro u hint r M hr hm hlocal a b hab hlength
  let N : ℕ := ⌈2*(b-a)/r⌉₊ + 1
  have hn : 0 < N := by simp [N]
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  let s : ℝ := (b-a)/N
  have hs : 0 < s := div_pos (sub_pos.mpr hab) hN
  have hsN : s*N = b-a := div_mul_cancel₀ _ hN.ne'
  have hrs : 2*s ≤ r := by
    have h := Nat.le_ceil (2*(b-a)/r)
    have h' : 2*(b-a)/r ≤ (N : ℝ) := h.trans (by dsimp [N]; push_cast; linarith)
    have h'' := (div_le_iff₀ hr).mp h'
    dsimp [s]
    rw [← mul_div_assoc, div_le_iff₀ hN]
    simpa [mul_comm] using h''
  have hNb : (N : ℝ) ≤ 2/r + 2 := by
    have h : 2*(b-a)/r ≤ 2/r := by gcongr; linarith
    have hpos : 0 ≤ 2*(b-a)/r := by positivity
    have h' := Nat.ceil_lt_add_one hpos
    dsimp [N]
    push_cast
    linarith
  let t (j : ℕ) : ℝ := a + s*j
  let A (j : ℕ) : ℝ := avg u (t j) (t (j+1))
  have ht (j : ℕ) : t (j+1) - t j = s := by dsimp [t]; push_cast; ring
  have hlt (j : ℕ) : t j < t (j+1) := by linarith [ht j]
  have ht₂ (j : ℕ) : t (j+2) - t j = 2*s := by dsimp [t]; push_cast; ring
  have hA (j : ℕ) : |A (j+1) - A j| ≤ 2*M := by
    apply bmo_adj u _ _ _ M (hlt j) (hlt (j+1)) (by rw [ht j, ht (j+1)]) _ hint
    exact hlocal _ _ ((hlt j).trans (hlt (j+1))) ((ht₂ j).trans_le hrs)
  have hA0 (j : ℕ) : |A j - A 0| ≤ 2*M*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      apply (abs_sub_le _ (A j) _).trans
      push_cast
      linarith [hA j]
  let K : ℝ := (1+2*N)*M
  have hsmall (j : ℕ) (hj : j < N) :
      (∫ x in t j..t (j+1), |u x - A 0|) ≤ s*K := by
    apply (bmo_change_center u _ _ (A j) (A 0) (hlt j).le (hint _ _)).trans
    rw [ht j]
    have hb : (∫ x in t j..t (j+1), |u x - A j|) ≤ s*M := by
      simpa only [ht j] using bmo_int_le_local u _ _ M (hlt j)
        (hlocal _ _ (hlt j) ((ht j).trans_le (by linarith)))
    have hh : |A j - A 0| ≤ 2*M*N := (hA0 j).trans (by gcongr)
    have hs' := mul_le_mul_of_nonneg_left hh hs.le
    dsimp [K]
    linarith only [hb, hs']
  have hf (v w : ℝ) : IntervalIntegrable (fun x => |u x - A 0|) volume v w :=
    ((hint _ _).sub intervalIntegrable_const).abs
  have hsum (j : ℕ) (hj : j ≤ N) :
      (∫ x in t 0..t j, |u x - A 0|) ≤ (s*j)*K := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals (hf (t 0) (t j)) (hf (t j) (t (j+1)))]
      have h := add_le_add (ih (by omega)) (hsmall j (by omega))
      push_cast
      linarith only [h]
  have ha : t 0 = a := by simp [t]
  have hb : t N = b := by dsimp [t]; linarith
  have hT := hsum N le_rfl
  rw [ha, hb, hsN] at hT
  have hmean := bmo_avg_le u a b (A 0) hab (hint _ _)
  have hU := bmo_change_center u a b (A 0) (avg u a b) hab.le (hint _ _)
  rw [abs_sub_comm (A 0) (avg u a b)] at hU
  have hL : (∫ x in a..b, |u x - avg u a b|) ≤ (b-a)*(2*K) := by
    linarith only [hU, hT, hmean]
  have hK : 2*K ≤ (10+16/r)*M := by
    dsimp [K]
    calc
      2 * ((1 + 2*(N : ℝ))*M) = (2 + 4*N)*M := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hm
        have he : (16 : ℝ)/r = 8*(2/r) := by ring
        rw [he]
        linarith only [hNb, (show 0 ≤ (2 : ℝ)/r by positivity)]
  unfold osc
  rw [← div_eq_inv_mul, div_le_iff₀ (sub_pos.mpr hab)]
  rw [mul_comm ((10 + 16 / r)*M)]
  exact hL.trans (mul_le_mul_of_nonneg_left hK (sub_nonneg.mpr hab.le))

