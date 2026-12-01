import OMAStatements.S_oeis_a181547

namespace OMA.P_oeis_a181547

open scoped Classical
open OMA.S_oeis_a181547 Filter Topology Finset

abbrev c (n k : ℕ) : ℝ := (n - k).choose k

lemma target_eq (L : ℕ) :
    ((Nat.fib L : ℝ) * Real.sqrt 5 + lucas L) / 2 = Real.goldenRatio ^ L := by
  induction L using Nat.strong_induction_on with | h L ih =>
  match L with
  | 0 => simp [lucas]
  | 1 => simp [lucas, Real.goldenRatio]; ring
  | k + 2 =>
    have h1 := ih k (by omega)
    have h2 := ih (k + 1) (by omega)
    have hf1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    have hphi : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ k + Real.goldenRatio ^ (k + 1) := by
      linear_combination Real.goldenRatio ^ k * Real.goldenRatio_sq
    rw [hphi, ← h1, ← h2]
    unfold lucas; push_cast [hf1, hf2]; ring

lemma tendsto_L_zero : Tendsto (fun n : ℕ => (F (n + 1) 0 : ℝ) / F n 0) atTop (𝓝 1) := by
  have hF (n : ℕ) : F n 0 = n / 2 + 1 := by simp [F]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by
      have : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using this)
    (by
      filter_upwards [eventually_ge_atTop 2] with n _
      simp only [hF]; rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by omega : n / 2 + 1 ≤ (n + 1) / 2 + 1))
    (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      simp only [hF]
      have hpos : (0 : ℝ) < (n / 2 + 1 : ℕ) := by positivity
      have hn0 : (0 : ℝ) < n := by positivity
      rw [div_le_iff₀ hpos]
      have h1 : (((n + 1) / 2 + 1 : ℕ) : ℝ) ≤ (n / 2 + 1 : ℕ) + 1 := mod_cast (by omega : (n + 1) / 2 + 1 ≤ n / 2 + 1 + 1)
      have h2 : (n : ℝ) ≤ 2 * (n / 2 + 1 : ℕ) := mod_cast (by omega : n ≤ 2 * (n / 2 + 1))
      have h3 : (1 : ℝ) ≤ 2 / (n : ℝ) * (n / 2 + 1 : ℕ) := by rw [div_mul_eq_mul_div, le_div_iff₀ hn0]; linarith
      linarith)

lemma choose_step_n {n k : ℕ} (hk : 2 * k ≤ n) :
    ((n + 1 - 2 * k : ℕ) : ℝ) * c (n + 1) k = (n + 1 - k : ℕ) * c n k := by
  suffices (n + 1 - 2 * k) * (n + 1 - k).choose k = (n + 1 - k) * (n - k).choose k from mod_cast this
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k + 1)
  rw [show n + 1 - k = n - k + 1 by omega, show n + 1 - 2 * k = n - k - k + 1 by omega]
  rw [show n - k + 1 - k = n - k - k + 1 by omega, Nat.factorial_succ (n - k - k), Nat.factorial_succ (n - k), ← h1] at h2
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k.factorial * (n - k - k).factorial) <| calc
    ((n - k - k + 1) * (n - k + 1).choose k) * (k.factorial * (n - k - k).factorial)
        = (n - k + 1).choose k * k.factorial * ((n - k - k + 1) * (n - k - k).factorial) := by ring
      _ = (n - k + 1) * ((n - k).choose k * k.factorial * (n - k - k).factorial) := h2
      _ = ((n - k + 1) * (n - k).choose k) * (k.factorial * (n - k - k).factorial) := by ring

lemma choose_step_k {n k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    (((k + 1 : ℕ) : ℝ) * (n - k : ℕ)) * c n (k + 1) =
      ((n - 2 * k : ℕ) * (n - 2 * k - 1 : ℕ)) * c n k := by
  suffices ((k + 1) * (n - k)) * (n - (k + 1)).choose (k + 1) =
      ((n - 2 * k) * (n - 2 * k - 1)) * (n - k).choose k from mod_cast this
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n - (k + 1))
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k)
  set d := n - (k + 1) - (k + 1)
  rw [Nat.factorial_succ k] at h1
  rw [show n - k - k = d + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
    show n - k = n - (k + 1) + 1 by omega, Nat.factorial_succ (n - (k + 1)), ← h1] at h2
  rw [show n - k = n - (k + 1) + 1 by omega, show n - 2 * k - 1 = d + 1 by omega,
    show n - 2 * k = d + 1 + 1 by omega]
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < k.factorial * d.factorial) <| calc
    ((k + 1) * (n - (k + 1) + 1) * (n - (k + 1)).choose (k + 1)) * (k.factorial * d.factorial)
        = (n - (k + 1) + 1) * ((n - (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * d.factorial) := by ring
      _ = (n - (k + 1) + 1).choose k * k.factorial * ((d + 1 + 1) * ((d + 1) * d.factorial)) := h2.symm
      _ = ((d + 1 + 1) * (d + 1) * (n - (k + 1) + 1).choose k) * (k.factorial * d.factorial) := by ring

noncomputable def alpha : ℝ := (5 - Real.sqrt 5) / 10

lemma sqrt5_bounds : (22 : ℝ) / 10 < Real.sqrt 5 ∧ Real.sqrt 5 < (23 : ℝ) / 10 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

lemma alpha_bounds : (27 : ℝ) / 100 < alpha ∧ alpha < (28 : ℝ) / 100 := by
  unfold alpha; have ⟨h1, h2⟩ := sqrt5_bounds; constructor <;> linarith

lemma alpha_sq : 5 * alpha ^ 2 - 5 * alpha + 1 = 0 := by
  unfold alpha; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

lemma alpha_ratio : (1 - alpha) / (1 - 2 * alpha) = Real.goldenRatio := by
  unfold alpha Real.goldenRatio
  rw [div_eq_iff (by linarith [sqrt5_bounds.1])]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

lemma step_down_left {n k a : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hka : k ≤ a)
    (hstep : ∀ j, k ≤ j → j < a → c n j ≤ r * c n (j + 1)) :
    c n k ≤ r ^ (a - k) * c n a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hka
  rw [Nat.add_sub_cancel_left]
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = k + 1 + m by omega, pow_succ', mul_assoc]
    exact (hstep k le_rfl (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih (by omega) fun j h1 h2 => hstep j (by omega) (by omega)) hr0)

lemma step_down_right {n a k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hak : a ≤ k)
    (hstep : ∀ j, a ≤ j → j < k → c n (j + 1) ≤ r * c n j) :
    c n k ≤ r ^ (k - a) * c n a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hak
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a + (m + 1) = a + m + 1 by omega, pow_succ', mul_assoc]
    exact (hstep (a + m) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih (by omega) fun j h1 h2 => hstep j h1 (by omega)) hr0)

lemma left_ratio_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, (j : ℝ) ≤ (alpha - δ / 2) * n →
      c n j ≤ (1 / (1 + δ / 2)) * c n (j + 1) := by
  have ⟨ha1, ha2⟩ := alpha_bounds
  refine ⟨Nat.ceil (100 / δ) + 20, fun n hn j hj => ?_⟩
  have hn20 : (20 : ℝ) ≤ n := mod_cast (by omega : 20 ≤ n)
  have hdn : 100 ≤ δ * n := by
    have : 100 / δ ≤ n := le_trans (Nat.le_ceil (100 / δ)) (by linarith only [show (Nat.ceil (100 / δ) : ℝ) + 20 ≤ n from mod_cast hn])
    linarith only [(div_le_iff₀ hδ0).1 this]
  have hn_pos : (0 : ℝ) < n := by linarith only [hn20]
  have h2j : 2 * (j + 1) ≤ n := by exact_mod_cast (show 2 * ((j : ℝ) + 1) ≤ n by nlinarith only [hj, ha2, hδ0, hn20])
  have hstep := choose_step_k h2j
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hstep
  push_cast at hstep
  let x : ℝ := j / n
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ alpha - δ / 2 := (div_le_iff₀ hn_pos).2 hj
  have hq : δ ≤ 5 * x ^ 2 - 5 * x + 1 := by
    have hf : 5 * x ^ 2 - 5 * x + 1 = 5 * (alpha - x) * (1 - alpha - x) := by linarith only [alpha_sq]
    rw [hf]
    have : 5 * (δ / 2) * (44 / 100) ≤ 5 * (alpha - x) * (1 - alpha - x) := by gcongr <;> linarith only [hx_le, ha1, ha2, hδ0]
    linarith only [this, hδ0]
  have hmain : 7 * δ / 8 ≤ (1 - 2 * x) ^ 2 - (1 + δ / 2) * (x * (1 - x)) := by
    have hx1 : x * (1 - x) ≤ 1 / 4 := by nlinarith only [sq_nonneg (x - 1 / 2)]
    nlinarith only [hq, hx1, hδ0]
  have hpoly : (1 + δ / 2) * ((j + 1) * (n - j : ℝ)) ≤ (n - 2 * j) * (n - 2 * j - 1) := by
    have hj_eq : (j : ℝ) = x * n := (div_mul_cancel₀ _ hn_pos.ne').symm
    rw [hj_eq]
    have hd : (n - 2 * (x * n)) * (n - 2 * (x * n) - 1) - (1 + δ / 2) * ((x * n + 1) * (n - x * n)) =
        ((1 - 2 * x) ^ 2 - (1 + δ / 2) * (x * (1 - x))) * n ^ 2 - (1 - 2 * x + (1 + δ / 2) * (1 - x)) * n := by ring
    have hlin : 1 - 2 * x + (1 + δ / 2) * (1 - x) ≤ 3 := by nlinarith only [hx0, hδ0, hδ1]
    nlinarith only [hd, hmain, hdn, hn_pos, hlin]
  have hpf : 0 < ((j : ℝ) + 1) * (n - j) := by
    have : (j : ℝ) < n := by nlinarith only [hj, ha2, hδ0, hn_pos]
    positivity
  have hle : (1 + δ / 2) * c n j ≤ c n (j + 1) :=
    le_of_mul_le_mul_left (by rw [hstep]; linarith only [mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ c n j)]) hpf
  rwa [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]

lemma right_ratio_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, (alpha + δ / 2) * n ≤ j → 2 * (j + 1) ≤ n →
      c n (j + 1) ≤ (1 - δ / 4) * c n j := by
  have ⟨ha1, ha2⟩ := alpha_bounds
  refine ⟨20, fun n hn j hj h2j => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hstep := choose_step_k h2j
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hstep
  push_cast at hstep
  let x : ℝ := j / n
  have hx_ge : alpha + δ / 2 ≤ x := (le_div_iff₀ hn_pos).2 hj
  have hx_le : x ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]; linarith only [show 2 * (j : ℝ) ≤ n from mod_cast (by omega : 2 * j ≤ n)]
  have hq : 5 * x ^ 2 - 5 * x + 1 ≤ -δ / 2 := by
    have hf : 5 * x ^ 2 - 5 * x + 1 = -(5 * (x - alpha) * (1 - alpha - x)) := by linarith only [alpha_sq]
    rw [hf]
    have : 5 * (δ / 2) * (22 / 100) ≤ 5 * (x - alpha) * (1 - alpha - x) := by gcongr <;> linarith only [hx_ge, hx_le, ha1, ha2, hδ0]
    linarith only [this, hδ0]
  have hmain : (1 - 2 * x) ^ 2 ≤ (1 - δ / 4) * (x * (1 - x)) := by
    have hx1 : x * (1 - x) ≤ 1 / 4 := by nlinarith only [sq_nonneg (x - 1 / 2)]
    nlinarith only [hq, hx1, hδ0]
  have hpoly : ((n : ℝ) - 2 * j) * (n - 2 * j - 1) ≤ (1 - δ / 4) * ((j + 1) * (n - j)) := by
    have hj_eq : (j : ℝ) = x * n := (div_mul_cancel₀ _ hn_pos.ne').symm
    rw [hj_eq]
    have h1 : (n - 2 * (x * n)) * (n - 2 * (x * n) - 1) ≤ (1 - 2 * x) ^ 2 * n ^ 2 := by
      nlinarith only [show 0 ≤ n - 2 * (x * n) by nlinarith only [hx_le, hn_pos]]
    have h2 : (1 - δ / 4) * (x * (1 - x)) * n ^ 2 ≤ (1 - δ / 4) * ((x * n + 1) * (n - x * n)) := by
      have hp : 0 ≤ (1 - δ / 4) * (n - x * n) := mul_nonneg (by linarith only [hδ1]) (by nlinarith only [hx_le, hn_pos])
      nlinarith only [hp]
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hmain (sq_nonneg (n : ℝ))]
  have hpf : 0 < ((j : ℝ) + 1) * (n - j) := by
    have : (j : ℝ) < n := by linarith only [show 2 * ((j : ℝ) + 1) ≤ n from mod_cast h2j]
    positivity
  exact le_of_mul_le_mul_left (by rw [hstep]; linarith only [mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ c n j)]) hpf

noncomputable def midSet (n : ℕ) (δ : ℝ) : Finset ℕ :=
  (range (n / 2 + 1)).filter fun k : ℕ => |(k : ℝ) - alpha * n| ≤ δ * n

noncomputable def tailSet (n : ℕ) (δ : ℝ) : Finset ℕ :=
  (range (n / 2 + 1)).filter fun k : ℕ => ¬|(k : ℝ) - alpha * n| ≤ δ * n

lemma mid_mem_and_pos {n L : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hdn : 10 ≤ δ * n) :
    (∀ k : ℕ, |(k : ℝ) - alpha * n| ≤ δ * n → k ∈ midSet n δ ∧ 0 < c n k ^ L) ∧
    0 < ∑ k ∈ midSet n δ, c n k ^ L := by
  have ⟨ha1, ha2⟩ := alpha_bounds
  have hn0 : (0 : ℝ) < n := by nlinarith only [hδ0, hdn]
  have hmem : ∀ k : ℕ, |(k : ℝ) - alpha * n| ≤ δ * n → k ∈ midSet n δ ∧ 0 < c n k ^ L := fun k hk => by
    have hk2 : 2 * k < n := by
      rw [abs_le] at hk; exact_mod_cast (show (2 * k : ℝ) < n by nlinarith only [hk, ha2, hδ1, hn0])
    refine ⟨mem_filter.2 ⟨mem_range.2 (by omega), hk⟩, ?_⟩
    have : 0 < (n - k).choose k := Nat.choose_pos (by omega)
    positivity
  refine ⟨hmem, ?_⟩
  let k0 := Nat.floor (alpha * n)
  have hk0 : |(k0 : ℝ) - alpha * n| ≤ δ * n := by
    rw [abs_le]
    exact ⟨by linarith only [Nat.lt_floor_add_one (alpha * n), hdn], by linarith only [Nat.floor_le (by positivity : 0 ≤ alpha * n), hdn]⟩
  exact (hmem k0 hk0).2.trans_le (single_le_sum (f := fun k => c n k ^ L) (fun _ _ => by positivity) (hmem k0 hk0).1)

lemma tail_ratio_small {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    Tendsto (fun n : ℕ => (∑ k ∈ tailSet n δ, c n k ^ L) / ∑ k ∈ midSet n δ, c n k ^ L) atTop (𝓝 0) := by
  obtain ⟨N1, hN1⟩ := left_ratio_bound hδ0 hδ1
  obtain ⟨N2, hN2⟩ := right_ratio_bound hδ0 hδ1
  have ⟨ha1, ha2⟩ := alpha_bounds
  let r : ℝ := max (1 / (1 + δ / 2)) (1 - δ / 4)
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hr_lt1 : r < 1 := max_lt (by rw [div_lt_one (by linarith)]; linarith) (by linarith)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ tailSet n δ, c n k ^ L) / (∑ k ∈ midSet n δ, c n k ^ L) ≤
        ((n : ℝ) + 1) * r ^ Nat.floor (δ * n / 4) := by
    filter_upwards [eventually_ge_atTop (max (max N1 N2) (Nat.ceil (20 / δ) + 20))] with n hn
    have hn1 : N1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hn2 : N2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hdn : 20 ≤ δ * n := by
      have : 20 / δ ≤ n := (Nat.le_ceil (20 / δ)).trans
        (by linarith only [show (Nat.ceil (20 / δ) : ℝ) + 20 ≤ n from mod_cast (le_max_right _ _).trans hn])
      linarith only [(div_le_iff₀ hδ0).1 this]
    have ⟨hmem, hM_pos⟩ := mid_mem_and_pos (n := n) (L := L) hδ0 hδ1 (by linarith only [hdn])
    rw [div_le_iff₀ hM_pos]
    set m := Nat.floor (δ * n / 4)
    let k0 := Nat.floor ((alpha - δ / 2) * n)
    let k1 := Nat.ceil ((alpha + δ / 2) * n)
    have hn_pos : (0 : ℝ) < n := by nlinarith only [hδ0, hdn]
    have hk0_le : (k0 : ℝ) ≤ (alpha - δ / 2) * n := Nat.floor_le (by nlinarith only [ha1, hδ1, hn_pos])
    have hk0_gt : (alpha - δ / 2) * n - 1 < k0 := by linarith only [Nat.lt_floor_add_one ((alpha - δ / 2) * n)]
    have hk1_ge : (alpha + δ / 2) * n ≤ k1 := Nat.le_ceil _
    have hk1_lt : (k1 : ℝ) < (alpha + δ / 2) * n + 1 := Nat.ceil_lt_add_one (by nlinarith only [ha1, hδ0, hn_pos])
    have hk0_M : k0 ∈ midSet n δ := (hmem k0 (by rw [abs_le]; constructor <;> linarith only [hk0_le, hk0_gt, hdn])).1
    have hk1_M : k1 ∈ midSet n δ := (hmem k1 (by rw [abs_le]; constructor <;> linarith only [hk1_ge, hk1_lt, hdn])).1
    have hfin (k j d : ℕ) (hj : j ∈ midSet n δ) (hd : m ≤ d) (hs : c n k ≤ r ^ d * c n j) :
        c n k ^ L ≤ r ^ m * ∑ i ∈ midSet n δ, c n i ^ L := by
      have hb : c n k ≤ r ^ m * c n j :=
        hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_pos.le hr_lt1.le hd) (by positivity))
      have hpL : (r ^ m) ^ L ≤ r ^ m :=
        (pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hr_pos.le hr_lt1.le) hL).trans_eq (pow_one _)
      calc c n k ^ L ≤ (r ^ m * c n j) ^ L := pow_le_pow_left₀ (by positivity) hb L
        _ = (r ^ m) ^ L * c n j ^ L := mul_pow _ _ _
        _ ≤ r ^ m * c n j ^ L := mul_le_mul_of_nonneg_right hpL (by positivity)
        _ ≤ r ^ m * ∑ i ∈ midSet n δ, c n i ^ L :=
            mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => c n i ^ L) (fun _ _ => by positivity) hj) (by positivity)
    have hterm : ∀ k ∈ tailSet n δ, c n k ^ L ≤ r ^ m * ∑ i ∈ midSet n δ, c n i ^ L := fun k hk => by
      simp only [tailSet, mem_filter, mem_range, abs_le, not_and_or, not_le] at hk
      have hm_le : (m : ℝ) ≤ δ * n / 4 := Nat.floor_le (by positivity)
      rcases hk.2 with hlo | hhi
      · have hle : k ≤ k0 := by exact_mod_cast (show (k : ℝ) ≤ k0 by linarith only [hlo, hk0_gt, hdn])
        have hd : m ≤ k0 - k := by
          have : m + k ≤ k0 := by exact_mod_cast (show (m : ℝ) + k ≤ k0 by linarith only [hm_le, hlo, hk0_gt, hdn])
          omega
        exact hfin k k0 (k0 - k) hk0_M hd <| step_down_left hr_pos.le hle fun j _ hj =>
          (hN1 n hn1 j ((show (j : ℝ) ≤ k0 from mod_cast hj.le).trans hk0_le)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hge : k1 ≤ k := by exact_mod_cast (show (k1 : ℝ) ≤ k by linarith only [hhi, hk1_lt, hdn])
        have hd : m ≤ k - k1 := by
          have : m + k1 ≤ k := by exact_mod_cast (show (m : ℝ) + k1 ≤ k by linarith only [hm_le, hhi, hk1_lt, hdn])
          omega
        exact hfin k k1 (k - k1) hk1_M hd <| step_down_right hr_pos.le hge fun j hj1 hj2 =>
          (hN2 n hn2 j (hk1_ge.trans (mod_cast hj1)) (by omega)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hcard : ((tailSet n δ).card : ℝ) ≤ n + 1 :=
      mod_cast (card_filter_le _ _).trans (by rw [card_range]; omega)
    calc ∑ k ∈ tailSet n δ, c n k ^ L
        ≤ ∑ _k ∈ tailSet n δ, (r ^ m * ∑ i ∈ midSet n δ, c n i ^ L) := sum_le_sum hterm
      _ = (tailSet n δ).card * (r ^ m * ∑ i ∈ midSet n δ, c n i ^ L) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) * r ^ m * ∑ i ∈ midSet n δ, c n i ^ L := by rw [mul_assoc]; gcongr
  let b : ℝ := r⁻¹ - 1
  have hb : 0 < b := by linarith only [one_lt_inv_iff₀.2 ⟨hr_pos, hr_lt1⟩]
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r ^ Nat.floor (δ * n / 4)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (show Tendsto (fun n : ℕ => 256 / (δ ^ 2 * b ^ 2) / (n : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (Nat.ceil (20 / δ) + 20)] with n hn
    have hdn : 20 ≤ δ * n := by
      have : 20 / δ ≤ n := (Nat.le_ceil (20 / δ)).trans
        (by linarith only [show (Nat.ceil (20 / δ) : ℝ) + 20 ≤ n from mod_cast hn])
      linarith only [(div_le_iff₀ hδ0).1 this]
    have hn20 : (20 : ℝ) ≤ n := mod_cast (Nat.le_add_left 20 _).trans hn
    let m := Nat.floor (δ * n / 4)
    have hm_gt : δ * n / 4 - 1 < m := by linarith only [Nat.lt_floor_add_one (δ * n / 4)]
    have hm2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ m by linarith only [hm_gt, hdn])
    have hbin : (m : ℝ) * (m - 1) / 2 * b ^ 2 ≤ (r ^ m)⁻¹ := by
      have h1 : (m.choose 2 : ℝ) * b ^ 2 ≤ (b + 1) ^ m := by
        rw [add_pow]
        simpa [mul_comm] using single_le_sum (f := fun i => b ^ i * 1 ^ (m - i) * m.choose i)
          (fun _ _ => by positivity) (mem_range.2 (by omega : 2 < m + 1))
      have h2 : (m.choose 2 : ℝ) = m * (m - 1) / 2 := by
        rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self m).two_dvd (by norm_num),
          Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; norm_num
      rwa [h2, show b + 1 = r⁻¹ by simp [b], inv_pow] at h1
    have hrm : r ^ m ≤ 2 / ((m : ℝ) * (m - 1) * b ^ 2) := by
      have hm_pos : 0 < (m : ℝ) * (m - 1) * b ^ 2 := mul_pos (mul_pos (by linarith only [hm_gt, hdn]) (by linarith only [hm_gt, hdn])) (by positivity)
      rw [le_div_iff₀ hm_pos]
      have hrp : 0 < r ^ m := pow_pos hr_pos m
      have hmul := mul_le_mul_of_nonneg_right hbin hrp.le
      rw [inv_mul_cancel₀ hrp.ne'] at hmul; linarith only [hmul]
    have h1 : r ^ m ≤ 128 / (δ ^ 2 * b ^ 2 * n ^ 2) :=
      hrm.trans <| (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hm_gt, hdn]) (by linarith only [hm_gt, hdn])
          (by linarith only [hdn]) (by linarith only [hm_gt, hdn]))
          (sq_nonneg b) : δ * n / 8 * (δ * n / 8) * b ^ 2 ≤ m * (m - 1) * b ^ 2)).trans_eq
        (by field_simp; ring)
    calc ((n : ℝ) + 1) * r ^ m ≤ 2 * n * (128 / (δ ^ 2 * b ^ 2 * n ^ 2)) := by gcongr; linarith only [hn20]
      _ = 256 / (δ ^ 2 * b ^ 2) / n := by field_simp; ring
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hbound hzero

lemma main_proof :
    ∀ L : ℕ, Tendsto (fun n : ℕ => (F (n + 1) L : ℝ) / F n L) atTop
      (𝓝 (((Nat.fib L : ℝ) * Real.sqrt 5 + lucas L) / 2)) := by
  intro L; rw [target_eq L]
  rcases eq_or_ne L 0 with rfl | hL0
  · simpa using tendsto_L_zero
  have hL : 1 ≤ L := Nat.pos_of_ne_zero hL0
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcont : ContinuousAt (fun x : ℝ => ((1 - x) / (1 - 2 * x)) ^ L) alpha :=
    ((continuousAt_const.sub continuousAt_id).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by dsimp; linarith only [alpha_bounds.2])).pow L
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by linarith only [hε])
  let δ : ℝ := min (δ0 / 3) (1 / 20)
  have hδ_pos : 0 < δ := by positivity
  have hδ_20 : δ ≤ 1 / 20 := min_le_right _ _
  have hδ_le : δ ≤ 1 / 10 := hδ_20.trans (by norm_num)
  have hphi_pos : 0 < Real.goldenRatio ^ L := pow_pos Real.goldenRatio_pos L
  let η : ℝ := min (1 / 2) (ε / (4 * (Real.goldenRatio ^ L + ε + 1)))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (tail_ratio_small hL hδ_pos hδ_le) η hη_pos
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (tail_ratio_small hL (half_pos hδ_pos) (by linarith only [hδ_le])) η hη_pos
  refine ⟨max (max N1 N2) (Nat.ceil (20 / δ) + 20), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N2 ≤ n + 1 := by have := (le_max_right _ _).trans ((le_max_left _ _).trans hn); omega
  have hdn : 20 ≤ δ * n := by
    have : 20 / δ ≤ n := (Nat.le_ceil (20 / δ)).trans
      (by linarith only [show (Nat.ceil (20 / δ) : ℝ) + 20 ≤ n from mod_cast (le_max_right _ _).trans hn])
    linarith only [(div_le_iff₀ hδ_pos).1 this]
  have hn_pos : (0 : ℝ) < n := by nlinarith only [hδ_pos, hdn]
  have ⟨ha1, ha2⟩ := alpha_bounds
  let M := midSet n δ; let T := tailSet n δ
  let M' := midSet (n + 1) (δ / 2); let T' := tailSet (n + 1) (δ / 2)
  have hsub : M' ⊆ M := fun k hk => by
    simp only [M', M, midSet, mem_filter, mem_range, abs_le] at hk ⊢
    push_cast at hk
    have habs : - (δ * n) ≤ k - alpha * n ∧ k - alpha * n ≤ δ * n :=
      ⟨by linarith only [hk.2.1, ha1, hδ_20, hdn], by linarith only [hk.2.2, ha2, hδ_20, hdn]⟩
    have : 2 * k < n := by
      exact_mod_cast (show ((2 * k : ℕ) : ℝ) < n by push_cast; nlinarith only [habs.2, ha2, hδ_20, hn_pos])
    exact ⟨by omega, habs⟩
  let Smid := ∑ k ∈ M, c n k ^ L
  let Stail := ∑ k ∈ T, c n k ^ L
  let Smid1 := ∑ k ∈ M, c (n + 1) k ^ L
  let S'mid := ∑ k ∈ M', c (n + 1) k ^ L
  let S'tail := ∑ k ∈ T', c (n + 1) k ^ L
  have hFn : (F n L : ℝ) = Smid + Stail := by
    unfold F; push_cast; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hFn1 : (F (n + 1) L : ℝ) = S'mid + S'tail := by
    unfold F; push_cast; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hSmid_pos : 0 < Smid := (mid_mem_and_pos hδ_pos hδ_le (by linarith only [hdn])).2
  have hS'mid_pos : 0 < S'mid := (mid_mem_and_pos (half_pos hδ_pos) (by linarith only [hδ_le]) (by push_cast; linarith only [hdn, hδ_pos])).2
  have hS'mid_le : S'mid ≤ Smid1 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hSmid1_le : Smid1 ≤ F (n + 1) L := by
    unfold F; push_cast
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => by simp only [M, midSet, mem_filter, mem_range] at hk ⊢; omega)
      fun _ _ _ => by positivity
  have hratio : ∀ k ∈ M, (Real.goldenRatio ^ L - ε / 4) * c n k ^ L ≤ c (n + 1) k ^ L ∧
      c (n + 1) k ^ L ≤ (Real.goldenRatio ^ L + ε / 4) * c n k ^ L := fun k hk => by
    simp only [M, midSet, mem_filter, mem_range] at hk
    have hstep := choose_step_n (by omega : 2 * k ≤ n)
    have hden : (0 : ℝ) < (n + 1 - 2 * k : ℕ) := mod_cast (by omega : 0 < n + 1 - 2 * k)
    have hrat : c (n + 1) k = ((n + 1 - k : ℕ) / (n + 1 - 2 * k : ℕ)) * c n k := by
      rw [div_mul_eq_mul_div, eq_div_iff hden.ne', mul_comm]; exact hstep
    rw [hrat, mul_pow]
    let x : ℝ := k / (n + 1)
    have hn1_pos : (0 : ℝ) < n + 1 := by positivity
    have hfrac : ((n + 1 - k : ℕ) : ℝ) / (n + 1 - 2 * k : ℕ) = (1 - x) / (1 - 2 * x) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; dsimp [x]
      have hne : (n : ℝ) + 1 - 2 * k ≠ 0 := by
        linarith only [show (2 * k : ℝ) ≤ n from mod_cast (by omega : 2 * k ≤ n)]
      field_simp
    rw [hfrac]
    have hxd : dist x alpha < δ0 := by
      rw [Real.dist_eq, show x - alpha = (k - alpha * n - alpha) / (n + 1) by dsimp [x]; field_simp; ring,
        abs_div, abs_of_pos hn1_pos, div_lt_iff₀ hn1_pos, abs_lt]
      have hk2 := hk.2; rw [abs_le] at hk2
      have hδ3 : δ ≤ δ0 / 3 := min_le_left _ _
      constructor <;> nlinarith only [hk2, ha1, ha2, hδ3, hdn, hδ_pos]
    have hnear := hδ0 hxd
    rw [alpha_ratio, Real.dist_eq, abs_lt] at hnear
    constructor <;> gcongr <;> linarith only [hnear]
  have hlo1 : (Real.goldenRatio ^ L - ε / 4) * Smid ≤ Smid1 := by
    rw [mul_sum]; exact sum_le_sum fun k hk => (hratio k hk).1
  have hhi1 : Smid1 ≤ (Real.goldenRatio ^ L + ε / 4) * Smid := by
    rw [mul_sum]; exact sum_le_sum fun k hk => (hratio k hk).2
  have hStail : Stail ≤ η * Smid := by
    have h1 := hN1 n hn1; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact (div_le_iff₀ hSmid_pos).1 h1.le
  have hS'tail : S'tail ≤ η * S'mid := by
    have h1 := hN2 (n + 1) hn2; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact (div_le_iff₀ hS'mid_pos).1 h1.le
  have hSt0 : 0 ≤ Stail := sum_nonneg fun _ _ => by positivity
  have hFn_pos : 0 < (F n L : ℝ) := by linarith only [hFn, hSmid_pos, hSt0]
  have hFn_le : (F n L : ℝ) ≤ (1 + η) * Smid := by linarith only [hFn, hStail]
  have hFn_ge : Smid ≤ F n L := by linarith only [hFn, hSt0]
  have hFn1_le : (F (n + 1) L : ℝ) ≤ (1 + η) * Smid1 := by nlinarith only [hFn1, hS'tail, hS'mid_le, hη_pos]
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η * (Real.goldenRatio ^ L + ε + 1) ≤ ε / 4 := by
    have h4 := (le_div_iff₀ (by positivity : 0 < 4 * (Real.goldenRatio ^ L + ε + 1))).1
      (min_le_right (1 / 2) _ : η ≤ _)
    linarith only [h4]
  rw [Real.dist_eq, abs_lt]
  constructor
  · suffices Real.goldenRatio ^ L - ε < (F (n + 1) L : ℝ) / F n L by linarith only [this]
    rw [lt_div_iff₀ hFn_pos]
    by_cases hneg : Real.goldenRatio ^ L - ε ≤ 0
    · have hFn1_pos : 0 < (F (n + 1) L : ℝ) := by
        have hSt' : 0 ≤ S'tail := sum_nonneg fun _ _ => by positivity
        linarith only [hFn1, hS'mid_pos, hSt']
      nlinarith only [hneg, hFn_pos, hFn1_pos]
    · have hneg : 0 < Real.goldenRatio ^ L - ε := lt_of_not_ge hneg
      have h1 : (Real.goldenRatio ^ L - ε) * (1 + η) < Real.goldenRatio ^ L - ε / 4 := by
        nlinarith only [hη_pos, hη1, hη2, hε, hphi_pos]
      calc (Real.goldenRatio ^ L - ε) * F n L
          ≤ (Real.goldenRatio ^ L - ε) * ((1 + η) * Smid) := mul_le_mul_of_nonneg_left hFn_le hneg.le
        _ = (Real.goldenRatio ^ L - ε) * (1 + η) * Smid := by ring
        _ < (Real.goldenRatio ^ L - ε / 4) * Smid := mul_lt_mul_of_pos_right h1 hSmid_pos
        _ ≤ F (n + 1) L := hlo1.trans hSmid1_le
  · suffices (F (n + 1) L : ℝ) / F n L < Real.goldenRatio ^ L + ε by linarith only [this]
    rw [div_lt_iff₀ hFn_pos]
    have h1 : (1 + η) * (Real.goldenRatio ^ L + ε / 4) < Real.goldenRatio ^ L + ε := by
      nlinarith only [hη_pos, hη1, hη2, hε, hphi_pos]
    calc (F (n + 1) L : ℝ)
        ≤ (1 + η) * ((Real.goldenRatio ^ L + ε / 4) * Smid) :=
          hFn1_le.trans (mul_le_mul_of_nonneg_left hhi1 (by linarith only [hη_pos]))
      _ = (1 + η) * (Real.goldenRatio ^ L + ε / 4) * Smid := by ring
      _ < (Real.goldenRatio ^ L + ε) * Smid := mul_lt_mul_of_pos_right h1 hSmid_pos
      _ ≤ (Real.goldenRatio ^ L + ε) * F n L := mul_le_mul_of_nonneg_left hFn_ge (by positivity)

end OMA.P_oeis_a181547

theorem OMA.solution : type_of% @OMA.S_oeis_a181547.main := OMA.P_oeis_a181547.main_proof
