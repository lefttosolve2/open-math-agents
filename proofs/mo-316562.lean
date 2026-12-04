import OMAStatements.S_mo_316562
import Mathlib

namespace OMA.MO316562

open Filter Topology

noncomputable section

def T (c : ℕ) (x : ℝ) : ℝ :=
  if c = 0 ∨ c = 4 then x / 2 else if c = 1 ∨ c = 5 then (1 + x) / 2
  else if c = 2 then 1 - x / 2 else (1 - x) / 2

lemma T_sub (c : ℕ) (x y : ℝ) : |T c x - T c y| = |x - y| / 2 := by
  have : T c x - T c y = (x - y) / 2 ∨ T c x - T c y = -((x - y) / 2) := by
    unfold T; split_ifs
    all_goals first | (left; ring1) | (right; ring1)
  rcases this with h | h <;> rw [h] <;> simp [abs_div]

lemma T_range (c : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ T c x ∧ T c x ≤ 1 := by
  unfold T; split_ifs <;> constructor <;> linarith

lemma T_cont (c : ℕ) : Continuous (T c) := by
  unfold T; split_ifs <;> fun_prop

def cell (t : ℝ) : ℕ := min ⌊6 * t⌋₊ 5

def Ψ (f : ℝ → ℝ) (t : ℝ) : ℝ := T (cell t) (f (6 * t - cell t))

def a : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n + 1 => Ψ (a n)

lemma a_range (n : ℕ) : ∀ t, 0 ≤ a n t ∧ a n t ≤ 1 := by
  induction n with
  | zero => intro t; simp [a]
  | succ n ih => intro t; exact T_range _ _ (ih _).1 (ih _).2

lemma a_step (n : ℕ) : ∀ t, |a (n + 1) t - a n t| ≤ (1 / 2) ^ n := by
  induction n with
  | zero =>
    intro t
    have := T_range (cell t) 0 le_rfl zero_le_one
    simp only [a, Ψ, pow_zero, sub_zero]
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    intro t
    show |Ψ (a (n + 1)) t - Ψ (a n) t| ≤ _
    unfold Ψ
    rw [T_sub, pow_succ]
    have := ih (6 * t - cell t)
    linarith

lemma a_cauchy (t : ℝ) : CauchySeq (fun n => a n t) := by
  refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) (fun n => ?_)
  rw [Real.dist_eq, abs_sub_comm, one_mul]
  exact a_step n t

def X (t : ℝ) : ℝ := limUnder atTop (fun n => a n t)

lemma X_tendsto (t : ℝ) : Tendsto (fun n => a n t) atTop (𝓝 (X t)) :=
  (a_cauchy t).tendsto_limUnder

lemma X_range (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 :=
  ⟨ge_of_tendsto' (X_tendsto t) (fun n => (a_range n t).1),
    le_of_tendsto' (X_tendsto t) (fun n => (a_range n t).2)⟩

lemma X_fe (t : ℝ) : X t = T (cell t) (X (6 * t - cell t)) := by
  have h1 : Tendsto (fun n => a (n + 1) t) atTop (𝓝 (X t)) :=
    (X_tendsto t).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => T (cell t) (a n (6 * t - cell t))) atTop
      (𝓝 (T (cell t) (X (6 * t - cell t)))) :=
    ((T_cont _).tendsto _).comp (X_tendsto _)
  exact tendsto_nhds_unique h1 h2

lemma X0 : X 0 = 0 := by
  have := X_fe 0
  norm_num [cell, T] at this
  linarith

lemma X1 : X 1 = 1 := by
  have := X_fe 1
  norm_num [cell, T] at this
  linarith

lemma X_fe' (c : ℕ) (hc : c < 6) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    X ((c + s) / 6) = T c (X s) := by
  rcases hs1.lt_or_eq with hs | rfl
  · have hcell : cell ((c + s) / 6) = c := by
      unfold cell
      have : ⌊6 * ((c + s) / 6)⌋₊ = c := by
        rw [show 6 * ((c + s) / 6) = (c : ℝ) + s by ring]
        rw [Nat.floor_eq_iff (by positivity)]
        constructor <;> linarith
      rw [this]; omega
    rw [X_fe, hcell]
    congr 2
    ring
  · by_cases h5 : c = 5
    · subst h5
      norm_num [X1, T]
    · have hcell : cell ((c + 1) / 6) = c + 1 := by
        unfold cell
        have : ⌊6 * ((c + 1) / 6 : ℝ)⌋₊ = c + 1 := by
          rw [show 6 * ((c + 1) / 6 : ℝ) = ((c + 1 : ℕ) : ℝ) by push_cast; ring]
          exact Nat.floor_natCast _
        rw [this]; omega
      rw [X_fe, hcell, show 6 * (((c : ℝ) + 1) / 6) - ((c + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
        X0, X1]
      interval_cases c <;> first | exact absurd rfl h5 | norm_num [T]

lemma block (j i : ℕ) (hi : i < 6 ^ (j + 1)) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    X ((i + θ) / 6 ^ (j + 1)) = T (i / 6 ^ j) (X (((i % 6 ^ j : ℕ) + θ) / 6 ^ j)) := by
  have hpos : (0 : ℝ) < 6 ^ j := by positivity
  have hc : i / 6 ^ j < 6 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at hi; linarith
  have hr : i % 6 ^ j < 6 ^ j := Nat.mod_lt _ (by positivity)
  have hr' : ((i % 6 ^ j : ℕ) : ℝ) + 1 ≤ 6 ^ j := by
    have : i % 6 ^ j + 1 ≤ 6 ^ j := hr
    exact_mod_cast this
  have key : ((i : ℝ) + θ) / 6 ^ (j + 1) =
      (((i / 6 ^ j : ℕ) : ℝ) + (((i % 6 ^ j : ℕ) : ℝ) + θ) / 6 ^ j) / 6 := by
    have hi' : (i : ℝ) = ((i / 6 ^ j : ℕ) : ℝ) * 6 ^ j + ((i % 6 ^ j : ℕ) : ℝ) := by
      have := Nat.div_add_mod i (6 ^ j)
      exact_mod_cast (by linarith [this] : i = i / 6 ^ j * 6 ^ j + i % 6 ^ j)
    rw [hi']
    field_simp
    ring
  rw [key]
  apply X_fe' _ hc
  · positivity
  · rw [div_le_one hpos]; linarith

lemma respect (j : ℕ) : ∀ i : ℕ, i < 6 ^ j →
    X (i / 6 ^ j) = X ((i + 2 / 3) / 6 ^ j) ∧ X ((i + 1 / 3) / 6 ^ j) = X ((i + 1) / 6 ^ j) := by
  induction j with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have e1 := X_fe' 3 (by norm_num) 1 (by norm_num) le_rfl
    have e2 := X_fe' 1 (by norm_num) 1 (by norm_num) le_rfl
    norm_num at e1 e2 ⊢
    rw [X1] at e1 e2
    norm_num [T] at e1 e2
    rw [X0, X1, e1, e2]
    simp
  | succ j ih =>
    intro i hi
    have h := ih (i % 6 ^ j) (Nat.mod_lt _ (by positivity))
    have b0 := block j i hi 0 le_rfl zero_le_one
    have b1 := block j i hi (2 / 3) (by norm_num) (by norm_num)
    have b2 := block j i hi (1 / 3) (by norm_num) (by norm_num)
    have b3 := block j i hi 1 zero_le_one le_rfl
    rw [add_zero] at b0
    rw [b0, b1, b2, b3, add_zero, h.1, h.2]
    exact ⟨rfl, rfl⟩

lemma osc (j : ℕ) : ∀ i : ℕ, i < 6 ^ j → ∀ θ θ' : ℝ, 0 ≤ θ → θ ≤ 1 → 0 ≤ θ' → θ' ≤ 1 →
    |X ((i + θ) / 6 ^ j) - X ((i + θ') / 6 ^ j)| ≤ (1 / 2) ^ j := by
  induction j with
  | zero =>
    intro i _ θ θ' _ _ _ _
    have h1 := X_range ((i + θ) / 6 ^ 0)
    have h2 := X_range ((i + θ') / 6 ^ 0)
    rw [pow_zero, abs_le]; constructor <;> linarith
  | succ j ih =>
    intro i hi θ θ' h0 h1 h0' h1'
    rw [block j i hi θ h0 h1, block j i hi θ' h0' h1', T_sub, pow_succ]
    have := ih (i % 6 ^ j) (Nat.mod_lt _ (by positivity)) θ θ' h0 h1 h0' h1'
    linarith

lemma decomp (j : ℕ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    ∃ i : ℕ, i < 6 ^ j ∧ ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ u = (i + θ) / 6 ^ j := by
  have hpos : (0 : ℝ) < 6 ^ j := by positivity
  have h6 : (1 : ℕ) ≤ 6 ^ j := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨min ⌊6 ^ j * u⌋₊ (6 ^ j - 1), by omega, 6 ^ j * u - (min ⌊6 ^ j * u⌋₊ (6 ^ j - 1) : ℕ),
    ?_, ?_, ?_⟩
  · rcases le_total ⌊6 ^ j * u⌋₊ (6 ^ j - 1) with h | h
    · rw [min_eq_left h]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 6 ^ j * u)]
    · rw [min_eq_right h]
      have : ((6 ^ j - 1 : ℕ) : ℝ) ≤ 6 ^ j * u := by
        calc ((6 ^ j - 1 : ℕ) : ℝ) ≤ (⌊6 ^ j * u⌋₊ : ℝ) := by exact_mod_cast h
          _ ≤ _ := Nat.floor_le (by positivity)
      linarith
  · rcases le_total ⌊6 ^ j * u⌋₊ (6 ^ j - 1) with h | h
    · rw [min_eq_left h]; linarith [Nat.lt_floor_add_one (6 ^ j * u)]
    · rw [min_eq_right h]
      have : ((6 ^ j - 1 : ℕ) : ℝ) = 6 ^ j - 1 := by
        rw [Nat.cast_sub h6]; push_cast; ring
      rw [this]
      nlinarith
  · field_simp
    ring

lemma X_close (j : ℕ) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hst : |s - t| < 1 / 6 ^ j) : |X s - X t| ≤ 2 * (1 / 2) ^ j := by
  have hpos : (0 : ℝ) < 6 ^ j := by positivity
  obtain ⟨i, hi, θ, h0, h1, rfl⟩ := decomp j s hs0 hs1
  obtain ⟨i', hi', θ', h0', h1', rfl⟩ := decomp j t ht0 ht1
  have hd : |((i : ℝ) + θ) - (i' + θ')| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hpos, div_lt_div_iff_of_pos_right hpos] at hst
    exact hst
  rw [abs_lt] at hd
  have hii : i ≤ i' + 1 ∧ i' ≤ i + 1 := by
    constructor
    · by_contra hc; push_neg at hc
      have : (i' : ℝ) + 2 ≤ i := by exact_mod_cast hc
      linarith
    · by_contra hc; push_neg at hc
      have : (i : ℝ) + 2 ≤ i' := by exact_mod_cast hc
      linarith
  have hhalf : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
  rcases (by omega : i = i' ∨ i = i' + 1 ∨ i' = i + 1) with h | h | h
  · subst h
    have := osc j i hi θ θ' h0 h1 h0' h1'
    linarith
  · subst h
    have e1 := osc j (i' + 1) hi θ 0 h0 h1 le_rfl zero_le_one
    have e2 := osc j i' hi' 1 θ' zero_le_one le_rfl h0' h1'
    push_cast at e1 e2 ⊢
    rw [add_zero] at e1
    calc |X ((↑i' + 1 + θ) / 6 ^ j) - X ((↑i' + θ') / 6 ^ j)|
        ≤ |X ((↑i' + 1 + θ) / 6 ^ j) - X ((↑i' + 1) / 6 ^ j)|
          + |X ((↑i' + 1) / 6 ^ j) - X ((↑i' + θ') / 6 ^ j)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · subst h
    have e1 := osc j i hi θ 1 h0 h1 zero_le_one le_rfl
    have e2 := osc j (i + 1) hi' 0 θ' le_rfl zero_le_one h0' h1'
    push_cast at e1 e2 ⊢
    rw [add_zero] at e2
    calc |X ((↑i + θ) / 6 ^ j) - X ((↑i + 1 + θ') / 6 ^ j)|
        ≤ |X ((↑i + θ) / 6 ^ j) - X ((↑i + 1) / 6 ^ j)|
          + |X ((↑i + 1) / 6 ^ j) - X ((↑i + 1 + θ') / 6 ^ j)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

lemma X_cont : ContinuousOn X (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨1 / 6 ^ j, by positivity, fun x hx hxb => ?_⟩
  rw [Real.dist_eq] at hxb ⊢
  have := X_close j x b hx.1 hx.2 hb.1 hb.2 hxb
  linarith

def G (s : ℝ) : ℝ := ⌊s⌋ + X (Int.fract s)

lemma G_bounds (s : ℝ) : s - 1 < G s ∧ G s ≤ s + 1 := by
  have h := X_range (Int.fract s)
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  unfold G
  constructor <;> linarith

lemma G_cont : Continuous G := by
  have hP : ContinuousOn (fun u => X u - u) (Set.Icc 0 1) := X_cont.sub continuousOn_id
  have h := hP.comp_fract'' (by simp [X0, X1])
  have : G = fun s => s + ((fun u => X u - u) ∘ Int.fract) s := by
    funext s; simp only [G, Function.comp, Int.fract]; ring
  rw [this]; exact continuous_id.add h

lemma G_block (n : ℤ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : G (n + u) = n + X u := by
  unfold G
  rw [Int.floor_intCast_add, Int.fract_intCast_add]
  rcases h1.lt_or_eq with h | rfl
  · rw [Int.floor_eq_zero_iff.mpr ⟨h0, h⟩, Int.fract_eq_self.mpr ⟨h0, h⟩]; simp
  · simp [X0, X1]

def Xk (k : ℕ) (t : ℝ) : ℝ := G (6 ^ k * t)

lemma Xk_eval (k m i : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Xk k ((i + θ) / 6 ^ (k + m)) = ((i / 6 ^ m : ℕ) : ℝ) + X (((i % 6 ^ m : ℕ) + θ) / 6 ^ m) := by
  have hpos : (0 : ℝ) < 6 ^ m := by positivity
  have hr : i % 6 ^ m < 6 ^ m := Nat.mod_lt _ (by positivity)
  have hr' : ((i % 6 ^ m : ℕ) : ℝ) + 1 ≤ 6 ^ m := by
    have : i % 6 ^ m + 1 ≤ 6 ^ m := hr
    exact_mod_cast this
  have key : (6 : ℝ) ^ k * ((i + θ) / 6 ^ (k + m)) =
      ((i / 6 ^ m : ℕ) : ℝ) + (((i % 6 ^ m : ℕ) : ℝ) + θ) / 6 ^ m := by
    have hi' : (i : ℝ) = ((i / 6 ^ m : ℕ) : ℝ) * 6 ^ m + ((i % 6 ^ m : ℕ) : ℝ) := by
      have := Nat.div_add_mod i (6 ^ m)
      exact_mod_cast (by linarith [this] : i = i / 6 ^ m * 6 ^ m + i % 6 ^ m)
    rw [hi', pow_add]
    field_simp
    ring
  unfold Xk
  rw [key, show ((i / 6 ^ m : ℕ) : ℝ) = (((i / 6 ^ m : ℕ) : ℤ) : ℝ) from (Int.cast_natCast _).symm,
    G_block, Int.cast_natCast]
  · positivity
  · rw [div_le_one hpos]; linarith

lemma Xk_respect (k n : ℕ) (hkn : k ≤ n) (i : ℕ) (hi : i < 6 ^ n) :
    Xk k (i / 6 ^ n) = Xk k ((i + 2 / 3) / 6 ^ n) ∧
      Xk k ((i + 1 / 3) / 6 ^ n) = Xk k ((i + 1) / 6 ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  have h := respect m (i % 6 ^ m) (Nat.mod_lt _ (by positivity))
  have e0 := Xk_eval k m i 0 le_rfl zero_le_one
  have e1 := Xk_eval k m i (2 / 3) (by norm_num) (by norm_num)
  have e2 := Xk_eval k m i (1 / 3) (by norm_num) (by norm_num)
  have e3 := Xk_eval k m i 1 zero_le_one le_rfl
  rw [add_zero, add_zero] at e0
  rw [e0, e1, e2, e3, h.1, h.2]
  exact ⟨rfl, rfl⟩

lemma Xk_diff_le (k : ℕ) (s t : ℝ) : |Xk k s - Xk k t| ≤ 6 ^ k * |s - t| + 2 := by
  have h1 := G_bounds (6 ^ k * s)
  have h2 := G_bounds (6 ^ k * t)
  have : 6 ^ k * |s - t| = |6 ^ k * s - 6 ^ k * t| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 ^ k)]
  rw [this]
  unfold Xk
  rw [abs_le]
  constructor <;> cases abs_cases (6 ^ k * s - 6 ^ k * t) <;> linarith

lemma Xk_diff_ge (k : ℕ) (s t : ℝ) : 6 ^ k * |s - t| - 2 ≤ |Xk k s - Xk k t| := by
  have h1 := G_bounds (6 ^ k * s)
  have h2 := G_bounds (6 ^ k * t)
  have : 6 ^ k * |s - t| = |6 ^ k * s - 6 ^ k * t| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 ^ k)]
  rw [this]
  unfold Xk
  cases abs_cases (6 ^ k * s - 6 ^ k * t) <;> cases abs_cases (G (6 ^ k * s) - G (6 ^ k * t)) <;>
    linarith

def D (s t : ℝ) : ℝ := ∑' k : ℕ, (1 / 12 : ℝ) ^ k * |Xk k s - Xk k t|

lemma term_bound (k : ℕ) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 12 : ℝ) ^ k * |Xk k s - Xk k t| ≤ 3 * (1 / 2) ^ k := by
  have h := Xk_diff_le k s t
  have hst : |s - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h6 : (1 : ℝ) ≤ 6 ^ k := one_le_pow₀ (by norm_num)
  have hb : |Xk k s - Xk k t| ≤ 3 * 6 ^ k := by nlinarith [abs_nonneg (s - t)]
  have : (1 / 12 : ℝ) ^ k * 6 ^ k = (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  calc (1 / 12 : ℝ) ^ k * |Xk k s - Xk k t| ≤ (1 / 12) ^ k * (3 * 6 ^ k) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 3 * (1 / 2) ^ k := by rw [← this]; ring

lemma summ (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Summable (fun k : ℕ => (1 / 12 : ℝ) ^ k * |Xk k s - Xk k t|) :=
  Summable.of_nonneg_of_le (fun k => by positivity) (fun k => term_bound k s t hs0 hs1 ht0 ht1)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3)

lemma D_ge (k : ℕ) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 12 : ℝ) ^ k * (6 ^ k * |s - t| - 2) ≤ D s t := by
  calc (1 / 12 : ℝ) ^ k * (6 ^ k * |s - t| - 2) ≤ (1 / 12 : ℝ) ^ k * |Xk k s - Xk k t| :=
        mul_le_mul_of_nonneg_left (Xk_diff_ge k s t) (by positivity)
    _ ≤ D s t := (summ s t hs0 hs1 ht0 ht1).le_tsum k (fun j _ => by positivity)

lemma tail_term (n k : ℕ) (s t : ℝ) (hst : |s - t| ≤ 1 / 6 ^ n) :
    (1 / 12 : ℝ) ^ (k + (n + 1)) * |Xk (k + (n + 1)) s - Xk (k + (n + 1)) t| ≤
      (3 / 6 ^ n * (1 / 2) ^ (n + 1)) * (1 / 2) ^ k := by
  have h := Xk_diff_le (k + (n + 1)) s t
  have e : (6 : ℝ) ^ (k + (n + 1)) * |s - t| ≤ 6 ^ (k + 1) := by
    have e0 : (6 : ℝ) ^ (k + (n + 1)) = 6 ^ (k + 1) * 6 ^ n := by
      rw [← pow_add]; congr 1; ring
    rw [e0, mul_assoc]
    have h6n : (0 : ℝ) < 6 ^ n := by positivity
    have : 6 ^ n * |s - t| ≤ 1 := by
      calc 6 ^ n * |s - t| ≤ 6 ^ n * (1 / 6 ^ n) := mul_le_mul_of_nonneg_left hst h6n.le
        _ = 1 := by field_simp
    calc (6 : ℝ) ^ (k + 1) * (6 ^ n * |s - t|) ≤ 6 ^ (k + 1) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 6 ^ (k + 1) := mul_one _
  have h6 : (1 : ℝ) ≤ 6 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hb : |Xk (k + (n + 1)) s - Xk (k + (n + 1)) t| ≤ 3 * 6 ^ (k + 1) := by linarith
  have h12 : ∀ j : ℕ, (1 / 12 : ℝ) ^ j = (1 / 6) ^ j * (1 / 2) ^ j := fun j => by
    rw [← mul_pow]; norm_num
  have h66 : (1 / 6 : ℝ) ^ (k + 1) * 6 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  have h3 : (3 : ℝ) / 6 ^ n = 3 * (1 / 6) ^ n := by rw [one_div_pow]; ring
  have heq : (1 / 12 : ℝ) ^ (k + (n + 1)) * (3 * 6 ^ (k + 1)) =
      (3 / 6 ^ n * (1 / 2) ^ (n + 1)) * (1 / 2) ^ k := by
    rw [h12, h3]
    linear_combination (3 * (1 / 6 : ℝ) ^ n * (1 / 2) ^ (k + (n + 1))) * h66
  rw [← heq]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma tail_bound (n : ℕ) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hst : |s - t| ≤ 1 / 6 ^ n) (hvan : ∀ k ≤ n, Xk k s = Xk k t) :
    D s t ≤ 3 / 6 ^ n * (1 / 2) ^ n := by
  set f : ℕ → ℝ := fun k => (1 / 12 : ℝ) ^ k * |Xk k s - Xk k t| with hf
  have hS : Summable f := summ s t hs0 hs1 ht0 ht1
  have hD : D s t = ∑' k, f k := rfl
  have key := hS.sum_add_tsum_nat_add (n + 1)
  have hfin : ∑ i ∈ Finset.range (n + 1), f i = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hf]
    rw [hvan k hk', sub_self, abs_zero, mul_zero]
  rw [hfin, zero_add] at key
  rw [hD, ← key]
  have hg : Summable (fun k : ℕ => (3 / 6 ^ n * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hS' : Summable (fun k : ℕ => f (k + (n + 1))) := (summable_nat_add_iff (n + 1)).mpr hS
  have hle : ∑' k : ℕ, f (k + (n + 1)) ≤
      ∑' k : ℕ, (3 / 6 ^ n * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2) ^ k :=
    Summable.tsum_le_tsum (fun k => tail_term n k s t hst) hS' hg
  have heq : ∑' k : ℕ, (3 / 6 ^ n * (1 / 2 : ℝ) ^ (n + 1)) * (1 / 2) ^ k =
      3 / 6 ^ n * (1 / 2) ^ n := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
    ring
  linarith

lemma D_self (s : ℝ) : D s s = 0 := by simp [D]

lemma D_symm (s t : ℝ) : D s t = D t s := by
  unfold D; congr 1; funext k; rw [abs_sub_comm]

lemma D_tri (s t u : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : D s u ≤ D s t + D t u := by
  have h1 := summ s t hs0 hs1 ht0 ht1
  have h2 := summ t u ht0 ht1 hu0 hu1
  have h3 := summ s u hs0 hs1 hu0 hu1
  unfold D
  rw [← h1.tsum_add h2]
  refine Summable.tsum_le_tsum (fun k => ?_) h3 (h1.add h2)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)

lemma D_big (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ε : ℝ)
    (hε : 0 < ε) (hst : ε ≤ |s - t|) : ∃ k : ℕ, (1 / 12 : ℝ) ^ k ≤ D s t := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (3 / ε) (by norm_num : (1 : ℝ) < 6)
  refine ⟨k, le_trans ?_ (D_ge k s t hs0 hs1 ht0 ht1)⟩
  have h3 : 3 ≤ 6 ^ k * |s - t| := by
    rw [div_lt_iff₀ hε] at hk
    nlinarith [abs_nonneg (s - t)]
  have : (1 : ℝ) ≤ 6 ^ k * |s - t| - 2 := by linarith
  calc (1 / 12 : ℝ) ^ k = (1 / 12) ^ k * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

lemma Xk_cont (k : ℕ) : Continuous (Xk k) := G_cont.comp (continuous_const.mul continuous_id)

lemma D_cont (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ContinuousOn (fun y => D x y) (Set.Icc 0 1) := by
  unfold D
  refine continuousOn_tsum (u := fun k => 3 * (1 / 2 : ℝ) ^ k) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 3) (fun k y hy => ?_)
  · exact (continuous_const.mul ((continuous_const.sub (Xk_cont k)).abs)).continuousOn
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact term_bound k x y hx0 hx1 hy.1 hy.2

end

end OMA.MO316562

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316562.main) := by
  open OMA.MO316562 in
  intro H
  have hzero : ∀ x y : unitInterval, D x y = 0 ↔ x = y := by
    intro x y
    constructor
    · intro h
      by_contra hne
      have hne' : (x : ℝ) ≠ y := fun e => hne (Subtype.ext e)
      have hpos : 0 < |(x : ℝ) - y| := abs_pos.mpr (sub_ne_zero.mpr hne')
      obtain ⟨k, hk⟩ := D_big x y x.2.1 x.2.2 y.2.1 y.2.2 _ hpos le_rfl
      have : (0 : ℝ) < (1 / 12) ^ k := by positivity
      linarith
    · rintro rfl; exact D_self _
  have hc1 : ∀ x : unitInterval, ∀ ε > 0, ∃ δ > 0, ∀ y : unitInterval,
      |(x : ℝ) - y| < δ → D x y < ε := by
    intro x ε hε
    have hc := D_cont x x.2.1 x.2.2
    rw [Metric.continuousOn_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc x x.2 ε hε
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have := hδ' y y.2 (by rw [Real.dist_eq, abs_sub_comm]; exact hy)
    rw [Real.dist_eq, D_self, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hc2 : ∀ x : unitInterval, ∀ ε > 0, ∃ δ > 0, ∀ y : unitInterval,
      D x y < δ → |(x : ℝ) - y| < ε := by
    intro x ε hε
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (3 / ε) (by norm_num : (1 : ℝ) < 6)
    refine ⟨(1 / 12) ^ k, by positivity, fun y hy => ?_⟩
    by_contra hcon
    push_neg at hcon
    have h3 : 3 ≤ 6 ^ k * |(x : ℝ) - y| := by
      rw [div_lt_iff₀ hε] at hk
      nlinarith
    have hD := D_ge k x y x.2.1 x.2.2 y.2.1 y.2.2
    have : (1 / 12 : ℝ) ^ k * 1 ≤ (1 / 12) ^ k * (6 ^ k * |(x : ℝ) - y| - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨h, C, hC, hCd⟩ := H (fun x y => D x y) hzero (fun x y => D_symm x y)
    (fun x y z => D_tri x y z x.2.1 x.2.2 y.2.1 y.2.2 z.2.1 z.2.2) hc1 hc2
  set f : unitInterval → ℝ := fun x => (h x : ℝ) with hfdef
  have fc : Continuous f := continuous_subtype_val.comp h.continuous
  have fi : Function.Injective f := fun a b hab => h.injective (Subtype.ext hab)
  have hmono := fc.strictMono_of_inj fi
  have quad : ∀ p0 p1 p2 p3 : unitInterval, p0 ≤ p1 → p1 ≤ p2 → p2 ≤ p3 →
      |f p3 - f p0| ≤ |f p2 - f p0| + |f p3 - f p1| := by
    intro p0 p1 p2 p3 h01 h12 h23
    rcases hmono with hm | hm
    · have a1 := hm.monotone h01
      have a2 := hm.monotone h12
      have a3 := hm.monotone h23
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have a1 := hm.antitone h01
      have a2 := hm.antitone h12
      have a3 := hm.antitone h23
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  let pt : ℕ → ℕ → ℝ → unitInterval := fun n i θ => Set.projIcc 0 1 zero_le_one ((i + θ) / 6 ^ n)
  have pt_val : ∀ n i θ, i < 6 ^ n → 0 ≤ θ → θ ≤ 1 → ((pt n i θ : unitInterval) : ℝ) = (i + θ) / 6 ^ n := by
    intro n i θ hi h0 h1
    have hpos : (0 : ℝ) < 6 ^ n := by positivity
    have hi' : (i : ℝ) + 1 ≤ 6 ^ n := by exact_mod_cast hi
    simp only [pt]
    rw [Set.projIcc_of_mem]
    constructor
    · positivity
    · rw [div_le_one hpos]; linarith
  have hb : ∀ n i, i < 6 ^ n → |f (pt n i 1) - f (pt n i 0)| ≤ C * (6 / 6 ^ n * (1 / 2) ^ n) := by
    intro n i hi
    have hpos : (0 : ℝ) < 6 ^ n := by positivity
    have v0 := pt_val n i 0 hi le_rfl zero_le_one
    have v1 := pt_val n i (1 / 3) hi (by norm_num) (by norm_num)
    have v2 := pt_val n i (2 / 3) hi (by norm_num) (by norm_num)
    have v3 := pt_val n i 1 hi zero_le_one le_rfl
    have le01 : pt n i 0 ≤ pt n i (1 / 3) := by
      rw [← Subtype.coe_le_coe, v0, v1]; gcongr; norm_num
    have le12 : pt n i (1 / 3) ≤ pt n i (2 / 3) := by
      rw [← Subtype.coe_le_coe, v1, v2]; gcongr; norm_num
    have le23 : pt n i (2 / 3) ≤ pt n i 1 := by
      rw [← Subtype.coe_le_coe, v2, v3]; gcongr; norm_num
    have q := quad _ _ _ _ le01 le12 le23
    have r := Xk_respect
    have d1 : D (pt n i (2 / 3)) (pt n i 0) ≤ 3 / 6 ^ n * (1 / 2) ^ n := by
      rw [v0, v2]
      apply tail_bound n _ _ (by positivity) (by rw [← v2]; exact (pt n i _).2.2) (by positivity)
        (by rw [← v0]; exact (pt n i _).2.2)
      · rw [← sub_div, abs_div, abs_of_pos hpos]
        gcongr
        rw [abs_le]; constructor <;> linarith
      · intro k hk
        rw [add_zero]
        exact ((Xk_respect k n hk i hi).1).symm
    have d2 : D (pt n i 1) (pt n i (1 / 3)) ≤ 3 / 6 ^ n * (1 / 2) ^ n := by
      rw [v1, v3]
      apply tail_bound n _ _ (by positivity) (by rw [← v3]; exact (pt n i _).2.2) (by positivity)
        (by rw [← v1]; exact (pt n i _).2.2)
      · rw [← sub_div, abs_div, abs_of_pos hpos]
        gcongr
        rw [abs_le]; constructor <;> linarith
      · intro k hk
        exact ((Xk_respect k n hk i hi).2).symm
    have e1 := hCd (pt n i (2 / 3)) (pt n i 0)
    have e2 := hCd (pt n i 1) (pt n i (1 / 3))
    have : C * D (pt n i (2 / 3)) (pt n i 0) + C * D (pt n i 1) (pt n i (1 / 3)) ≤
        C * (6 / 6 ^ n * (1 / 2) ^ n) := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ hC.le
      have : 6 / 6 ^ n * (1 / 2 : ℝ) ^ n = 3 / 6 ^ n * (1 / 2) ^ n + 3 / 6 ^ n * (1 / 2) ^ n := by ring
      rw [this]; linarith
    simp only [hfdef] at q ⊢
    linarith
  have ht : ∀ n, |f 1 - f 0| ≤ 6 * C * (1 / 2) ^ n := by
    intro n
    have hpos : (0 : ℝ) < 6 ^ n := by positivity
    have hstep : ∀ i, pt n i 1 = pt n (i + 1) 0 := by
      intro i; simp only [pt]; congr 1; push_cast; ring
    have hend : pt n (6 ^ n) 0 = 1 := by
      apply Subtype.ext; simp only [pt]; rw [Set.projIcc_of_mem]
      · push_cast; field_simp; ring
      · push_cast; rw [add_zero, div_self hpos.ne']; exact ⟨zero_le_one, le_rfl⟩
    have hstart : pt n 0 0 = 0 := by
      apply Subtype.ext; simp only [pt]; rw [Set.projIcc_of_mem]
      · simp
      · simp
    have tel : ∑ i ∈ Finset.range (6 ^ n), (f (pt n (i + 1) 0) - f (pt n i 0)) = f 1 - f 0 := by
      rw [Finset.sum_range_sub (fun i => f (pt n i 0)), hend, hstart]
    calc |f 1 - f 0| = |∑ i ∈ Finset.range (6 ^ n), (f (pt n (i + 1) 0) - f (pt n i 0))| := by rw [tel]
      _ ≤ ∑ i ∈ Finset.range (6 ^ n), |f (pt n (i + 1) 0) - f (pt n i 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (6 ^ n), C * (6 / 6 ^ n * (1 / 2) ^ n) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← hstep]
          exact hb n i (Finset.mem_range.mp hi)
      _ = 6 * C * (1 / 2) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  have hne : f 1 ≠ f 0 := fun e => absurd (fi e) (by
    intro h10; have := congrArg Subtype.val h10; simp at this)
  have hpos : 0 < |f 1 - f 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < |f 1 - f 0| / (6 * C))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have := ht n
  rw [lt_div_iff₀ (by positivity)] at hn
  linarith
