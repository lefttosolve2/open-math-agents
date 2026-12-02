import OMAStatements.S_mo_450626
import Mathlib

namespace W266_450

open Filter Topology Finset

noncomputable def sc (Y : ℕ → ℝ) (s : ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 0 (fun i a =>
    a + (if Y i ≤ s + a then (1 : ℝ) / (n : ℝ) else 0)) k

lemma sc_zero (Y : ℕ → ℝ) (s : ℝ) (n : ℕ) : sc Y s n 0 = 0 := rfl

lemma sc_succ (Y : ℕ → ℝ) (s : ℝ) (n k : ℕ) :
    sc Y s n (k + 1) = sc Y s n k + (if Y k ≤ s + sc Y s n k then (1 : ℝ) / (n : ℝ) else 0) := rfl

noncomputable def cnt (Y : ℕ → ℝ) (x : ℝ) (lo hi : ℕ) : ℝ :=
  ∑ i ∈ Ico lo hi, (if Y i ≤ x then (1 : ℝ) else 0)

lemma cnt_succ (Y : ℕ → ℝ) (x : ℝ) (lo d : ℕ) :
    cnt Y x lo (lo + d + 1) = cnt Y x lo (lo + d) + (if Y (lo + d) ≤ x then (1 : ℝ) else 0) := by
  unfold cnt
  rw [Finset.sum_Ico_succ_top (by omega)]

lemma sc_le (Y : ℕ → ℝ) (s : ℝ) (n lo : ℕ) : ∀ d : ℕ,
    sc Y s n lo ≤ sc Y s n (lo + d) ∧ sc Y s n (lo + d) ≤ sc Y s n lo + d / n := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, sc_succ]
    have h1 : (0 : ℝ) ≤ 1 / n := by positivity
    constructor
    · split_ifs <;> linarith [ih.1]
    · have : ((d + 1 : ℕ) : ℝ) / n = d / n + 1 / n := by push_cast; ring
      rw [this]
      split_ifs <;> linarith [ih.2]

lemma sc_nonneg (Y : ℕ → ℝ) (s : ℝ) (n k : ℕ) : 0 ≤ sc Y s n k := by
  have := (sc_le Y s n 0 k).1
  simpa [sc_zero] using this

lemma sc_le_one (Y : ℕ → ℝ) (s : ℝ) (n k : ℕ) (hk : k ≤ n) : sc Y s n k ≤ 1 := by
  have := (sc_le Y s n 0 k).2
  simp only [sc_zero, zero_add] at this
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp at this; linarith
  · have : (k : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast hk
    linarith

lemma blk_upper (Y : ℕ → ℝ) (s : ℝ) (n lo : ℕ) (x : ℝ) : ∀ d : ℕ,
    s + sc Y s n lo + d / n ≤ x → sc Y s n (lo + d) - sc Y s n lo ≤ cnt Y x lo (lo + d) / n := by
  intro d
  induction d with
  | zero => intro _; simp [cnt]
  | succ d ih =>
    intro hx
    have h1 : (0 : ℝ) ≤ 1 / n := by positivity
    have hd : ((d + 1 : ℕ) : ℝ) / n = d / n + 1 / n := by push_cast; ring
    rw [hd] at hx
    have ih' := ih (by linarith)
    rw [← add_assoc, sc_succ, cnt_succ, add_div]
    have hb := (sc_le Y s n lo d).2
    split_ifs with h2 h3 <;> first
      | (simp only [one_div, zero_div] at *; linarith)


lemma blk_lower (Y : ℕ → ℝ) (s : ℝ) (n lo : ℕ) (x : ℝ) (hx : x ≤ s + sc Y s n lo) : ∀ d : ℕ,
    cnt Y x lo (lo + d) / n ≤ sc Y s n (lo + d) - sc Y s n lo := by
  intro d
  induction d with
  | zero => simp [cnt]
  | succ d ih =>
    rw [← add_assoc, sc_succ, cnt_succ, add_div]
    have hb := (sc_le Y s n lo d).1
    have h1 : (0 : ℝ) ≤ 1 / n := by positivity
    split_ifs with h2 h3 <;> first
      | (simp only [one_div, zero_div] at *; linarith)


end W266_450

namespace W266_450

open Filter Topology Finset

noncomputable def g (s y : ℝ) : ℝ := 1 - Real.exp (-(s + y))

lemma g_mono (s : ℝ) {y y' : ℝ} (h : y' ≤ y) : g s y' ≤ g s y := by
  unfold g
  have := Real.exp_le_exp.mpr (show -(s + y) ≤ -(s + y') by linarith)
  linarith

lemma g_lip {s y y' : ℝ} (hs : 0 ≤ s) (hy' : 0 ≤ y') (h : y' ≤ y) : g s y - g s y' ≤ y - y' := by
  unfold g
  have e1 : Real.exp (-(s + y)) = Real.exp (-(s + y')) * Real.exp (-(y - y')) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(s + y')) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e3 : 0 < Real.exp (-(s + y')) := Real.exp_pos _
  have e4 : 1 - (y - y') ≤ Real.exp (-(y - y')) := by
    have := Real.add_one_le_exp (-(y - y')); linarith
  have e5 : 1 - Real.exp (-(y - y')) ≥ 0 := by
    have := Real.exp_le_one_iff.mpr (show -(y - y') ≤ 0 by linarith); linarith
  rw [e1]
  nlinarith

lemma blk_len (n K j : ℕ) (hK : 0 < K) (hn : K ≤ n) :
    (((j + 1) * n / K - j * n / K : ℕ) : ℝ) / n ≤ 2 / K := by
  have h1 : (j + 1) * n / K * K ≤ (j + 1) * n := Nat.div_mul_le_self _ _
  have h2 : j * n < (j * n / K + 1) * K := by
    have := Nat.lt_div_mul_add (a := j * n) hK
    linarith
  have h3 : ((j + 1) * n / K - j * n / K) * K ≤ 2 * n := by
    rw [Nat.sub_mul]
    have : (j + 1) * n = j * n + n := by ring
    rw [add_mul, one_mul] at h2
    omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hK hn)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_div_iff₀ hn0 hK0]
  have : ((((j + 1) * n / K - j * n / K) * K : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at this
  linarith

lemma blk_step (Y : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (n K lo hi : ℕ) (hK : 0 < K) (hle : lo ≤ hi)
    (hlen : ((hi - lo : ℕ) : ℝ) / n ≤ 2 / K) (hA1 : sc Y s n lo ≤ 1)
    (hc : ∀ m : ℕ, m ≤ K + 3 →
      |cnt Y (s + m / K) lo hi / n - g s (m / K) / K| ≤ 1 / K ^ 2) :
    |sc Y s n hi - sc Y s n lo - g s (sc Y s n lo) / K| ≤ 4 / K ^ 2 := by
  set A := sc Y s n lo with hA
  have hA0 : 0 ≤ A := sc_nonneg Y s n lo
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hhi : hi = lo + (hi - lo) := by omega
  rw [abs_le]
  constructor
  · -- lower bound
    set m := ⌊(K : ℝ) * A⌋₊ with hm
    have hm1 : (m : ℝ) ≤ K * A := Nat.floor_le (by positivity)
    have hm2 : (K : ℝ) * A < m + 1 := Nat.lt_floor_add_one _
    have hmK : m ≤ K + 3 := by
      have : (m : ℝ) ≤ K := by nlinarith
      have : m ≤ K := by exact_mod_cast this
      omega
    have hx : s + (m : ℝ) / K ≤ s + A := by
      have : (m : ℝ) / K ≤ A := by rw [div_le_iff₀ hK0]; linarith
      linarith
    have hl := blk_lower Y s n lo (s + m / K) hx (hi - lo)
    rw [← hhi, ← hA] at hl
    have hcm := (abs_le.mp (hc m hmK)).1
    have hmA : A - (m : ℝ) / K ≤ 1 / K := by
      have h' : A ≤ ((m : ℝ) + 1) / K := by rw [le_div_iff₀ hK0]; linarith
      rw [add_div] at h'; linarith
    have hg := g_lip hs (show (0 : ℝ) ≤ m / K by positivity)
      (show (m : ℝ) / K ≤ A by rw [div_le_iff₀ hK0]; linarith)
    have : (g s A - g s (m / K)) / K ≤ (1 / K) / K := by
      apply div_le_div_of_nonneg_right _ hK0.le; linarith
    have e : (4 : ℝ) / K ^ 2 = 4 * ((1 / K) / K) := by field_simp
    have e2 : (1 : ℝ) / K ^ 2 = (1 / K) / K := by field_simp
    rw [e]; rw [e2] at hcm
    rw [sub_div] at this
    have hu0 : (0 : ℝ) ≤ 1 / K / K := by positivity
    linarith
  · -- upper bound
    set m := ⌈(K : ℝ) * A⌉₊ + 2 with hm
    have hm1 : (K : ℝ) * A ≤ ⌈(K : ℝ) * A⌉₊ := Nat.le_ceil _
    have hm2 : (⌈(K : ℝ) * A⌉₊ : ℝ) < K * A + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmK : m ≤ K + 3 := by
      have : (⌈(K : ℝ) * A⌉₊ : ℝ) < K + 1 := by nlinarith
      have : ⌈(K : ℝ) * A⌉₊ < K + 1 := by exact_mod_cast this
      omega
    have hmr : (m : ℝ) = ⌈(K : ℝ) * A⌉₊ + 2 := by rw [hm]; push_cast; ring
    have hx : s + A + ((hi - lo : ℕ) : ℝ) / n ≤ s + (m : ℝ) / K := by
      have : A + 2 / K ≤ (m : ℝ) / K := by
        rw [hmr, add_div]
        have : A ≤ (⌈(K : ℝ) * A⌉₊ : ℝ) / K := by rw [le_div_iff₀ hK0]; linarith
        linarith
      linarith
    have hu := blk_upper Y s n lo (s + m / K) (hi - lo) hx
    rw [← hhi, ← hA] at hu
    have hcm := (abs_le.mp (hc m hmK)).2
    have hmA : (m : ℝ) / K - A ≤ 3 / K := by
      rw [sub_le_iff_le_add, div_le_iff₀ hK0, add_mul, div_mul_cancel₀ _ hK0.ne', hmr]; linarith
    have hg := g_lip hs hA0
      (show A ≤ (m : ℝ) / K by rw [le_div_iff₀ hK0, hmr]; linarith)
    have : (g s (m / K) - g s A) / K ≤ (3 / K) / K := by
      apply div_le_div_of_nonneg_right _ hK0.le; linarith
    have e : (4 : ℝ) / K ^ 2 = 4 * ((1 / K) / K) := by field_simp
    have e2 : (1 : ℝ) / K ^ 2 = (1 / K) / K := by field_simp
    have e3 : (3 / (K : ℝ)) / K = 3 * ((1 / K) / K) := by ring
    rw [e]; rw [e2] at hcm; rw [e3] at this
    rw [sub_div] at this
    have hu0 : (0 : ℝ) ≤ 1 / K / K := by positivity
    linarith

end W266_450

namespace W266_450

open Filter Topology Finset

lemma stab (s : ℝ) (hs : 0 ≤ s) (K : ℕ) (hK : 0 < K) (c : ℝ) (A B : ℕ → ℝ)
    (hA0 : ∀ j, 0 ≤ A j) (hB0 : ∀ j, 0 ≤ B j) (h0 : A 0 = B 0)
    (hA : ∀ j < K, |A (j + 1) - A j - g s (A j) / K| ≤ c)
    (hB : ∀ j < K, |B (j + 1) - B j - g s (B j) / K| ≤ c) :
    ∀ j ≤ K, |A j - B j| ≤ 2 * c * j * (1 + 1 / K) ^ j := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  intro j
  induction j with
  | zero => intro _; simp [h0]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have h1 := hA j (by omega)
    have h2 := hB j (by omega)
    have hc0 : 0 ≤ c := le_trans (abs_nonneg _) h1
    have hg : |g s (A j) - g s (B j)| ≤ |A j - B j| := by
      rcases le_total (B j) (A j) with h | h
      · have := g_lip hs (hB0 j) h
        have := g_mono s h
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · have := g_lip hs (hA0 j) h
        have := g_mono s h
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have key : |A (j + 1) - B (j + 1)| ≤ |A j - B j| * (1 + 1 / K) + 2 * c := by
      have e : A (j + 1) - B (j + 1) = (A (j + 1) - A j - g s (A j) / K)
          - (B (j + 1) - B j - g s (B j) / K) + (A j - B j) + (g s (A j) - g s (B j)) / K := by
        ring
      rw [e]
      have t1 := abs_add_le ((A (j + 1) - A j - g s (A j) / K)
          - (B (j + 1) - B j - g s (B j) / K) + (A j - B j)) ((g s (A j) - g s (B j)) / K)
      have t2 := abs_add_le ((A (j + 1) - A j - g s (A j) / K)
          - (B (j + 1) - B j - g s (B j) / K)) (A j - B j)
      have t3 := abs_sub (A (j + 1) - A j - g s (A j) / K) (B (j + 1) - B j - g s (B j) / K)
      have t4 : |(g s (A j) - g s (B j)) / K| ≤ |A j - B j| / K := by
        rw [abs_div, abs_of_pos hK0]
        exact div_le_div_of_nonneg_right hg hK0.le
      have : |A j - B j| / K = |A j - B j| * (1 / K) := by ring
      nlinarith
    have hq : (1 : ℝ) ≤ 1 + 1 / K := by have : (0 : ℝ) ≤ 1 / K := by positivity
                                        linarith
    have hpow : (1 : ℝ) ≤ (1 + 1 / K) ^ j := one_le_pow₀ hq
    calc |A (j + 1) - B (j + 1)| ≤ |A j - B j| * (1 + 1 / K) + 2 * c := key
      _ ≤ 2 * c * j * (1 + 1 / K) ^ j * (1 + 1 / K) + 2 * c * (1 + 1 / K) ^ (j + 1) := by
        rw [pow_succ]
        have : 2 * c ≤ 2 * c * ((1 + 1 / K) ^ j * (1 + 1 / K)) := by
          have : 1 ≤ (1 + 1 / (K : ℝ)) ^ j * (1 + 1 / K) := one_le_mul_of_one_le_of_one_le hpow hq
          nlinarith
        have := mul_le_mul_of_nonneg_right ih' (by linarith : (0 : ℝ) ≤ 1 + 1 / K)
        linarith
      _ = 2 * c * ((j + 1 : ℕ) : ℝ) * (1 + 1 / K) ^ (j + 1) := by push_cast; ring

lemma pow_le_three (K : ℕ) (hK : 0 < K) : (1 + 1 / (K : ℝ)) ^ K ≤ 3 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : 1 + 1 / (K : ℝ) ≤ Real.exp (1 / K) := by
    have := Real.add_one_le_exp (1 / (K : ℝ)); linarith
  have h2 : (1 + 1 / (K : ℝ)) ^ K ≤ Real.exp (1 / K) ^ K :=
    pow_le_pow_left₀ (by positivity) h1 K
  rw [← Real.exp_nat_mul, mul_one_div_cancel hK0.ne'] at h2
  have := Real.exp_one_lt_d9
  linarith

lemma div_tend (f : ℕ → ℝ) (hf0 : f 0 = 0) (L : ℝ) (hf : Tendsto (fun N => f N / N) atTop (𝓝 L))
    (K j : ℕ) (hK : 0 < K) :
    Tendsto (fun n : ℕ => f (j * n / K) / n) atTop (𝓝 ((j : ℝ) / K * L)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; simp [hf0]
  have hb : Tendsto (fun n : ℕ => j * n / K) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M; refine ⟨M * K, fun n hn => ?_⟩
    rw [Nat.le_div_iff_mul_le hK]
    nlinarith
  have hr : Tendsto (fun n : ℕ => ((j * n / K : ℕ) : ℝ) / n) atTop (𝓝 ((j : ℝ) / K)) := by
    have hlow : Tendsto (fun n : ℕ => (j : ℝ) / K - 1 / n) atTop (𝓝 ((j : ℝ) / K)) := by
      simpa using (tendsto_const_nhds (x := (j : ℝ) / K)).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : j * n < (j * n / K + 1) * K := by
        have := Nat.lt_div_mul_add (a := j * n) hK
        linarith
      have h2' : ((j * n : ℕ) : ℝ) < (((j * n / K : ℕ) : ℝ) + 1) * K := by exact_mod_cast h2
      push_cast at h2'
      rw [sub_le_iff_le_add, div_le_iff₀ hK0]
      have : ((j * n / K : ℕ) : ℝ) / n + 1 / n = (((j * n / K : ℕ) : ℝ) + 1) / n := by ring
      rw [this, div_mul_eq_mul_div, le_div_iff₀ hn0]
      nlinarith
    · refine Eventually.of_forall fun n => ?_
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp; positivity
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : j * n / K * K ≤ j * n := Nat.div_mul_le_self _ _
      have h1' : (((j * n / K : ℕ) : ℝ)) * K ≤ ((j * n : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1'
      rw [div_le_div_iff₀ hn0 hK0]
      nlinarith
  have := (hf.comp hb).mul hr
  rw [mul_comm] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp]
  by_cases hb0 : (j * n / K : ℕ) = 0
  · rw [hb0]; simp [hf0]
  · have : ((j * n / K : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hb0
    field_simp

end W266_450

namespace W266_450

open Filter Topology Finset

lemma cnt_split (Y : ℕ → ℝ) (x : ℝ) (lo hi : ℕ) (h : lo ≤ hi) :
    cnt Y x lo hi = cnt Y x 0 hi - cnt Y x 0 lo := by
  unfold cnt
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le lo) h]; ring

lemma lo_le_hi (j n K : ℕ) : j * n / K ≤ (j + 1) * n / K :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))

theorem det (Y : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hP : ∀ m K : ℕ, Tendsto (fun N : ℕ => cnt Y (s + m / K) 0 N / N) atTop
      (𝓝 (g s (m / K)))) :
    ∃ l, Tendsto (fun n => sc Y s n n) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (24 / ε)
  have hKpos : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  have hK1 : 0 < K := by exact_mod_cast hKpos
  have hKε : 24 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hKpos]; rw [div_lt_iff₀ hε] at hK; linarith
  have hblk : ∀ j m : ℕ, ∀ᶠ n : ℕ in atTop,
      |cnt Y (s + m / K) (j * n / K) ((j + 1) * n / K) / n - g s (m / K) / K| < 1 / K ^ 2 := by
    intro j m
    have h1 := div_tend (fun N => cnt Y (s + m / K) 0 N) (by simp [cnt]) _ (hP m K) K j hK1
    have h2 := div_tend (fun N => cnt Y (s + m / K) 0 N) (by simp [cnt]) _ (hP m K) K (j + 1) hK1
    have h3 := h2.sub h1
    have e : ((j + 1 : ℕ) : ℝ) / K * g s (m / K) - (j : ℝ) / K * g s (m / K) = g s (m / K) / K := by
      push_cast; ring
    rw [e] at h3
    have h4 := (Metric.tendsto_nhds.mp h3) (1 / K ^ 2) (by positivity)
    filter_upwards [h4] with n hn
    rw [Real.dist_eq] at hn
    rw [cnt_split _ _ _ _ (lo_le_hi j n K), sub_div]
    exact hn
  have hall : ∀ᶠ n : ℕ in atTop, K ≤ n ∧ ∀ j : Fin K, ∀ m : Fin (K + 4),
      |cnt Y (s + (m : ℕ) / K) (j * n / K) ((j + 1) * n / K) / n - g s ((m : ℕ) / K) / K|
        < 1 / K ^ 2 := by
    refine (eventually_ge_atTop K).and ?_
    rw [eventually_all]; intro j
    rw [eventually_all]; intro m
    exact hblk j m
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨N, fun n hn => ?_⟩
  have hrec : ∀ n', N ≤ n' → ∀ j < K,
      |sc Y s n' ((j + 1) * n' / K) - sc Y s n' (j * n' / K)
        - g s (sc Y s n' (j * n' / K)) / K| ≤ 4 / K ^ 2 := by
    intro n' hn' j hj
    obtain ⟨hKn, hc⟩ := hN n' hn'
    apply blk_step Y s hs n' K _ _ hK1 (lo_le_hi j n' K) (blk_len n' K j hK1 hKn)
    · apply sc_le_one
      calc j * n' / K ≤ K * n' / K := Nat.div_le_div_right (Nat.mul_le_mul_right _ hj.le)
        _ = n' := Nat.mul_div_cancel_left n' hK1
    · intro m hm
      exact (hc ⟨j, hj⟩ ⟨m, by omega⟩).le
  have hst := stab s hs K hK1 (4 / K ^ 2) (fun j => sc Y s n (j * n / K))
    (fun j => sc Y s N (j * N / K)) (fun j => sc_nonneg _ _ _ _) (fun j => sc_nonneg _ _ _ _)
    (by simp [sc_zero]) (hrec n hn) (hrec N le_rfl) K le_rfl
  simp only [Nat.mul_div_cancel_left _ hK1] at hst
  rw [Real.dist_eq]
  have h3 := pow_le_three K hK1
  have : 2 * (4 / (K : ℝ) ^ 2) * K * (1 + 1 / K) ^ K ≤ 24 / K := by
    have e : 2 * (4 / (K : ℝ) ^ 2) * K = 8 / K := by field_simp; ring
    rw [e]
    have : (8 : ℝ) / K * (1 + 1 / K) ^ K ≤ 8 / K * 3 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have e2 : (8 : ℝ) / K * 3 = 24 / K := by ring
    linarith
  linarith

end W266_450

namespace W266_450

open Filter Topology Finset MeasureTheory ProbabilityTheory

lemma prob_part {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hind : iIndepFun X μ)
    (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hexp : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (μ {ω | x < X k ω}).toReal = Real.exp (-x))
    (x : ℝ) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => cnt (fun i => X i ω) x 0 N / N) atTop
      (𝓝 (1 - Real.exp (-x))) := by
  set φ : ℝ → ℝ := fun y => if y ≤ x then 1 else 0 with hφdef
  have hφ : Measurable φ := Measurable.ite measurableSet_Iic measurable_const measurable_const
  set Z : ℕ → Ω → ℝ := fun i => φ ∘ X i with hZ
  have hZind : iIndepFun Z μ := hind.comp (fun _ => φ) (fun _ => hφ)
  have hZid : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := fun i => (hid i).comp hφ
  have hZint : Integrable (Z 0) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hφ.comp (hm 0)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    simp only [hZ, Function.comp, hφdef]
    split_ifs <;> simp
  have hE : μ[Z 0] = 1 - Real.exp (-x) := by
    have e : Z 0 = (X 0 ⁻¹' Set.Iic x).indicator 1 := by
      funext ω
      simp only [hZ, hφdef, Function.comp, Set.indicator, Set.mem_preimage, Set.mem_Iic,
        Pi.one_apply]
    rw [e, integral_indicator_one (hm 0 measurableSet_Iic)]
    have hc : (X 0 ⁻¹' Set.Iic x) = {ω | x < X 0 ω}ᶜ := by
      ext ω; simp
    rw [hc, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (hm 0))]
    rw [measureReal_def, hexp 0 x hx]
  have hS := strong_law_ae_real Z hZint (fun i j hij => hZind.indepFun hij) hZid
  rw [hE] at hS
  filter_upwards [hS] with ω hω
  refine hω.congr (fun N => ?_)
  simp only [cnt, hZ, hφdef, Function.comp, Finset.range_eq_Ico]

end W266_450

open Filter MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω _ μ _ X hm hind hid hexp s hs
  have hall : ∀ᵐ ω ∂μ, ∀ q : ℕ × ℕ, Tendsto (fun N : ℕ =>
      W266_450.cnt (fun i => X i ω) (s + (q.1 : ℝ) / q.2) 0 N / N) atTop
      (nhds (1 - Real.exp (-(s + (q.1 : ℝ) / q.2)))) := by
    rw [ae_all_iff]
    intro q
    exact W266_450.prob_part μ X hm hind hid hexp _ (by positivity)
  filter_upwards [hall] with ω hω
  exact W266_450.det (fun i => X i ω) s hs (fun m K => hω (m, K))
