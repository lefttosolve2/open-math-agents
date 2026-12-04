import OMAStatements.S_mo_358204

open OMA.S_mo_358204

lemma mo358204_initial (N : ℕ) (g : ℕ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ N, |g i| ≤ B := by
  refine ⟨∑ j ∈ Finset.range (N + 1), |g j|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro i hi
  exact Finset.single_le_sum (fun j _ => abs_nonneg (g j))
    (Finset.mem_range.mpr (by omega))

lemma mo358204_coeff {τ M x y : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    τ / (1 + M^2) ≤ τ / (1 + ((y - x)/2)^2) ∧
    τ / (1 + ((y - x)/2)^2) ≤ 1 / 2 := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hd : ((y - x)/2)^2 ≤ M^2 := by
    have hl : 0 ≤ M - (y-x)/2 := by linarith [hx'.1, hy'.2]
    have hr : 0 ≤ M + (y-x)/2 := by linarith [hx'.2, hy'.1]
    nlinarith [mul_nonneg hl hr]
  have hp : 0 < 1 + ((y - x)/2)^2 := by positivity
  have hp' : 0 < 1 + M^2 := by positivity
  constructor
  · apply (div_le_div_iff₀ hp' hp).2
    exact mul_le_mul_of_nonneg_left (by linarith) hτ.le
  · refine le_trans ((div_le_iff₀ hp).2 ?_) hτ'
    have hh := mul_nonneg hτ.le (sq_nonneg ((y-x)/2))
    nlinarith

lemma mo358204_average {a x y z X Y Z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |a*x + (1-2*a)*y + a*z| ≤ a*X + (1-2*a)*Y + a*Z := by
  have hb : 0 ≤ 1 - 2*a := by linarith
  calc
    |a*x + (1-2*a)*y + a*z| ≤ |a*x + (1-2*a)*y| + |a*z| := abs_add_le _ _
    _ ≤ (|a*x| + |(1-2*a)*y|) + |a*z| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = a*|x| + (1-2*a)*|y| + a*|z| := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a*X + (1-2*a)*Y + a*Z :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)) (mul_le_mul_of_nonneg_left hz ha)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_358204.main := by
  intro N hN τ hτ hτ' f
  let u := iterate N τ f
  change (∀ k, u k 0 = f 0 ∧ u k N = f N) ∧ _
  have hedge (k i : ℕ) (hi : ¬ (0 < i ∧ i < N)) : u k i = f i := by
    cases k with
    | zero => rfl
    | succ k => simp [u, iterate, hi]
  have hend (k : ℕ) : u k 0 = f 0 ∧ u k N = f N :=
    ⟨hedge k 0 (by omega), hedge k N (by omega)⟩
  refine ⟨hend, ?_⟩
  let a (k i : ℕ) := τ / (1 + ((u k (i+1) - u k (i-1))/2)^2)
  have hstep (k i : ℕ) (hi : 0 < i ∧ i < N) :
      u (k+1) i = a k i * u k (i-1) + (1-2*a k i) * u k i + a k i * u k (i+1) := by
    have he : u (k+1) i =
        u k i + a k i * (u k (i-1) - 2 * u k i + u k (i+1)) := by
      simp only [u, iterate, if_pos hi, a]
    rw [he]
    ring
  obtain ⟨M, hM, hf⟩ := mo358204_initial N f
  let m := τ / (1 + M^2)
  have hm : 0 < m := by dsimp [m]; positivity
  have hcoef (k i : ℕ) (hl : |u k (i-1)| ≤ M) (hr : |u k (i+1)| ≤ M) :
      m ≤ a k i ∧ a k i ≤ 1 / 2 := mo358204_coeff hτ hτ' hl hr
  have hu (k i : ℕ) (hi : i ≤ N) : |u k i| ≤ M := by
    induction k generalizing i with
    | zero => exact hf i hi
    | succ k ih =>
      by_cases hj : 0 < i ∧ i < N
      · have hl := ih (i-1) (by omega)
        have hr := ih (i+1) (by omega)
        obtain ⟨hlo, hup⟩ := hcoef k i hl hr
        rw [hstep k i hj]
        calc
          _ ≤ a k i * M + (1-2*a k i)*M + a k i*M :=
            mo358204_average (hm.le.trans hlo) hup hl (ih i hi) hr
          _ = M := by ring
      · rw [hedge _ _ hj]
        exact hf i hi
  let L (i : ℕ) := f 0 + (i : ℝ) * ((f N - f 0) / N)
  have hL0 : L 0 = f 0 := by simp [L]
  have hLN : L N = f N := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
    dsimp [L]
    field_simp
    <;> ring
  have hcast (i : ℕ) (hi : 0 < i) : ((i-1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  let e (k i : ℕ) := u k i - L i
  have he_step (k i : ℕ) (hi : 0 < i ∧ i < N) :
      e (k+1) i = a k i * e k (i-1) + (1-2*a k i) * e k i + a k i * e k (i+1) := by
    have hline : L (i-1) + L (i+1) = 2 * L i := by
      simp only [L, hcast i hi.1, Nat.cast_add, Nat.cast_one]
      ring
    simp only [e, hstep k i hi]
    linear_combination a k i * hline
  let w (i : ℕ) : ℝ := (i : ℝ) * ((N : ℝ) - i) + 1
  let W : ℝ := (N : ℝ)^2 + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hw (i : ℕ) (hi : i ≤ N) : 1 ≤ w i ∧ w i ≤ W := by
    have hc : (i : ℝ) ≤ N := by exact_mod_cast hi
    have hp : 0 ≤ (i : ℝ) := by positivity
    have hprod := mul_nonneg hp (sub_nonneg.mpr hc)
    have hprod' := mul_nonneg (show 0 ≤ (N : ℝ) by positivity) (sub_nonneg.mpr hc)
    dsimp [w, W]
    constructor <;> nlinarith [sq_nonneg (i : ℝ)]
  have hwline (i : ℕ) (hi : 0 < i) : w (i-1) + w (i+1) = 2*w i - 2 := by
    simp only [w, hcast i hi, Nat.cast_add, Nat.cast_one]
    ring
  let q := 1 - m / W
  have hm' : m ≤ 1 / 2 := by
    obtain ⟨h₁, h₂⟩ := mo358204_coeff (x := 0) (y := 0) hτ hτ'
      (by simpa using hM) (by simpa using hM)
    exact h₁.trans h₂
  have hq₀ : 0 ≤ q := by
    dsimp [q]
    have h : m / W ≤ 1 := (div_le_iff₀ hW).2 (by dsimp [W]; nlinarith [sq_nonneg (N : ℝ)])
    linarith
  have hq₁ : q < 1 := by
    dsimp [q]
    linarith [div_pos hm hW]
  obtain ⟨C, hC, hinit⟩ := mo358204_initial N (fun i => f i - L i)
  have herr (k i : ℕ) (hi : i ≤ N) : |e k i| ≤ (C * q^k) * w i := by
    induction k generalizing i with
    | zero =>
      calc
        _ ≤ C := hinit i hi
        _ ≤ (C * q^0) * w i := by
          simpa using mul_le_mul_of_nonneg_left (hw i hi).1 hC
    | succ k ih =>
      have hB : 0 ≤ C * q^k := mul_nonneg hC (pow_nonneg hq₀ _)
      by_cases hj : 0 < i ∧ i < N
      · obtain ⟨hlo, hup⟩ := hcoef k i (hu k _ (by omega)) (hu k _ (by omega))
        have hmul : (m / W) * w i ≤ m := by
          calc
            _ ≤ (m / W) * W :=
              mul_le_mul_of_nonneg_left (hw i hi).2 (div_nonneg hm.le hW.le)
            _ = m := div_mul_cancel₀ _ hW.ne'
        have hdecay : w i - 2*a k i ≤ q * w i := by
          dsimp [q]
          nlinarith [hm.le]
        rw [he_step k i hj]
        calc
          _ ≤ a k i * ((C * q^k) * w (i-1)) +
                (1-2*a k i) * ((C * q^k) * w i) +
                a k i * ((C * q^k) * w (i+1)) :=
            mo358204_average (hm.le.trans hlo) hup (ih _ (by omega)) (ih i hi)
              (ih _ (by omega))
          _ = (C * q^k) * (w i - 2*a k i) := by
            linear_combination (C*q^k*a k i) * hwline i hj.1
          _ ≤ (C * q^k) * (q * w i) := mul_le_mul_of_nonneg_left hdecay hB
          _ = (C * q^(k+1)) * w i := by rw [pow_succ]; ring
      · have hz : e (k+1) i = 0 := by
          have hb : i = 0 ∨ i = N := by omega
          rcases hb with rfl | rfl
          · simp [e, (hend (k+1)).1, hL0]
          · simp [e, (hend (k+1)).2, hLN]
        rw [hz, abs_zero]
        exact mul_nonneg (mul_nonneg hC (pow_nonneg hq₀ _)) (by linarith [(hw i hi).1])
  intro i hi
  change Filter.Tendsto (fun k => u k i) Filter.atTop (nhds (L i))
  have hq_lim : Filter.Tendsto (fun k : ℕ => q^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁
  have hlim : Filter.Tendsto (fun k : ℕ => (C * q^k) * w i) Filter.atTop (nhds 0) := by
    have hC_lim : Filter.Tendsto (fun _ : ℕ => C) Filter.atTop (nhds C) :=
      tendsto_const_nhds
    have hw_lim : Filter.Tendsto (fun _ : ℕ => w i) Filter.atTop (nhds (w i)) :=
      tendsto_const_nhds
    simpa using (hC_lim.mul hq_lim).mul hw_lim
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hlim ε hε
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (herr k i hi)
  have hh := hK k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hh
  · exact hh
  · exact mul_nonneg (mul_nonneg hC (pow_nonneg hq₀ _)) (by linarith [(hw i hi).1])
