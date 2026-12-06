import OMAStatements.S_mo_462057
import Mathlib

/-!
# Disproof of Gaussian standardization limit for H_3(Z/nZ)

We refute `OMA.S_mo_462057.main` by showing that `sampleDistance n` converges
uniformly to `min u (1 - u) + min v (1 - v)` on `[0, 1]^3`, whose mean is `1/2`
and variance is `1/24`. Consequently `|standardized n s| < 3` everywhere for all
sufficiently large `n`, whereas `gaussianReal 0 1 (Set.Ioi 3) > 0`, contradicting
`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`.
-/

namespace OMA.P_mo_462057

open OMA.S_mo_462057 Filter MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

def dZ {n : ℕ} (a : ZMod n) : ℕ := min a.val (n - a.val)

lemma dZ_zero (n : ℕ) : dZ (0 : ZMod n) = 0 := by
  simp [dZ]

lemma dZ_add_sign_le {n : ℕ} (hn : 0 < n) (a : ZMod n) (u : Bool) :
    dZ (sign u + a) ≤ dZ a + 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hval : a.val < n := ZMod.val_lt a
  have hval_sign : (sign u + a : ZMod n).val = (a + sign u : ZMod n).val := by
    rw [add_comm]
  dsimp only [dZ]
  rw [hval_sign]
  cases u
  · simp only [sign, Bool.false_eq_true, ↓reduceIte]
    by_cases ha0 : a.val = 0
    · have ha : a = 0 := by
        apply ZMod.val_injective n
        simpa using ha0
      subst ha
      cases n with
      | zero => omega
      | succ m =>
        have hm : ((-1 : ZMod m.succ)).val = m := ZMod.val_neg_one m
        rw [zero_add, hm]
        omega
    · have hpos : 0 < a.val := Nat.pos_of_ne_zero ha0
      have hsub : a + (-1 : ZMod n) = a - 1 := (sub_eq_add_neg a 1).symm
      rw [hsub]
      have h1 : (1 : ZMod n).val ≤ a.val := by
        rcases eq_or_ne n 1 with rfl | hn1
        · omega
        · have : Fact (1 < n) := ⟨by omega⟩
          rw [ZMod.val_one]
          exact hpos
      have hsub_val : (a - 1 : ZMod n).val = a.val - 1 := by
        rw [ZMod.val_sub h1]
        rcases eq_or_ne n 1 with rfl | hn1
        · omega
        · have : Fact (1 < n) := ⟨by omega⟩
          rw [ZMod.val_one]
      rw [hsub_val]
      omega
  · simp only [sign, ↓reduceIte]
    by_cases ha_top : a.val + 1 = n
    · have h0 : a + (1 : ZMod n) = 0 := by
        apply ZMod.val_injective n
        rw [ZMod.val_add, ZMod.val_zero]
        rcases eq_or_ne n 1 with rfl | hn1
        · omega
        · have : Fact (1 < n) := ⟨by omega⟩
          rw [ZMod.val_one, ha_top, Nat.mod_self]
      rw [h0, ZMod.val_zero]
      omega
    · have hn1 : n ≠ 1 := by omega
      have : Fact (1 < n) := ⟨by omega⟩
      have hadd_val : (a + 1 : ZMod n).val = a.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
      rw [hadd_val]
      omega

def countX : List Letter → ℕ
  | [] => 0
  | .x _ :: w => countX w + 1
  | .y _ :: w => countX w

def countY : List Letter → ℕ
  | [] => 0
  | .x _ :: w => countY w
  | .y _ :: w => countY w + 1

lemma countX_add_countY (w : List Letter) : countX w + countY w = w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l <;> simp [countX, countY] <;> omega

lemma dZ_endpoint_le {n : ℕ} (hn : 0 < n) (w : List Letter) :
    dZ (endpoint (n := n) w).x ≤ countX w ∧ dZ (endpoint (n := n) w).y ≤ countY w := by
  induction w with
  | nil =>
    simp [endpoint, dZ_zero, countX, countY]
  | cons l w ih =>
    cases l with
    | x u =>
      simp only [endpoint, step, countX, countY]
      refine ⟨le_trans (dZ_add_sign_le hn _ u) (by omega), ih.2⟩
    | y v =>
      simp only [endpoint, step, countX, countY]
      refine ⟨ih.1, le_trans (dZ_add_sign_le hn _ v) (by omega)⟩

lemma dZ_add_le_distance {n : ℕ} (hn : 0 < n) (p : Point n)
    (hne : ({k | ∃ w : List Letter, endpoint w = p ∧ w.length = k} : Set ℕ).Nonempty) :
    dZ p.x + dZ p.y ≤ distance p := by
  rw [distance]
  refine le_csInf hne ?_
  rintro k ⟨w, rfl, rfl⟩
  have h := dZ_endpoint_le hn w
  have hl := countX_add_countY w
  omega

lemma endpoint_append_rep_y {n : ℕ} (v : Bool) (k : ℕ) (w : List Letter) :
    endpoint (List.replicate k (.y v) ++ w) =
      ⟨(endpoint w).x, (k : ZMod n) * sign v + (endpoint w).y, (endpoint w).z⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, endpoint, ih, step]
    congr 1
    · push_cast; ring

lemma endpoint_append_rep_x {n : ℕ} (u : Bool) (k : ℕ) (w : List Letter) :
    endpoint (List.replicate k (.x u) ++ w) =
      ⟨(k : ZMod n) * sign u + (endpoint w).x, (endpoint w).y,
        (k : ZMod n) * sign u * (endpoint w).y + (endpoint w).z⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, endpoint, ih, step]
    congr 1
    · push_cast; ring
    · push_cast; ring

lemma exists_word_reaching {n : ℕ} (hn : 0 < n) (p : Point n) :
    ∃ w : List Letter, endpoint w = p ∧
      w.length ≤ dZ p.x + dZ p.y + 6 * (Nat.sqrt n + 1) := by
  have : NeZero n := ⟨hn.ne'⟩
  set M : ℕ := Nat.sqrt n + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM2 : n < M * M := by
    rw [← pow_two]
    exact Nat.lt_succ_sqrt' n
  set r : ℕ := p.z.val
  have hr_lt : r < n := ZMod.val_lt p.z
  set q : ℕ := r / M
  set s : ℕ := r % M
  have hq_lt : q < M := by
    rw [Nat.div_lt_iff_lt_mul hM_pos]
    exact lt_trans hr_lt hM2
  have hs_lt : s < M := Nat.mod_lt r hM_pos
  have hr_eq : q * M + s = r := by
    change (r / M) * M + r % M = r
    rw [mul_comm]
    exact Nat.div_add_mod r M
  let w1 : List Letter := List.replicate M (.y true)
  let w2 : List Letter := List.replicate q (.x true) ++ w1
  let w3 : List Letter := List.replicate (M - 1) (.y false) ++ w2
  let w4 : List Letter := List.replicate s (.x true) ++ w3
  let w5 : List Letter := [.y false] ++ w4
  let w6 : List Letter := List.replicate (q + s) (.x false) ++ w5
  have hw1 : endpoint w1 = (⟨0, (M : ZMod n), 0⟩ : Point n) := by
    dsimp only [w1]
    have hnil : List.replicate M (Letter.y true) = List.replicate M (Letter.y true) ++ [] :=
      (List.append_nil _).symm
    rw [hnil, endpoint_append_rep_y]
    simp [endpoint, sign]
  have hw2 : endpoint w2 = (⟨(q : ZMod n), (M : ZMod n), (q * M : ℕ)⟩ : Point n) := by
    dsimp only [w2]
    rw [endpoint_append_rep_x, hw1]
    simp [sign]
  have hw3 : endpoint w3 = (⟨(q : ZMod n), 1, (q * M : ℕ)⟩ : Point n) := by
    dsimp only [w3]
    rw [endpoint_append_rep_y, hw2]
    congr 1
    simp only [sign, Bool.false_eq_true, ↓reduceIte]
    have hM1 : (M - 1 : ℕ) + 1 = M := Nat.sub_add_cancel hM_pos
    have hcast : ((M - 1 : ℕ) : ZMod n) * (-1) + (M : ZMod n) = 1 := by
      have : (M : ZMod n) = ((M - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) := by
        rw [← Nat.cast_add, hM1]
      rw [Nat.cast_one] at this
      rw [this]
      ring
    exact hcast
  have hw4 : endpoint w4 = (⟨(q + s : ZMod n), 1, p.z⟩ : Point n) := by
    dsimp only [w4]
    rw [endpoint_append_rep_x, hw3]
    congr 1
    · simp [sign]; ring
    · simp [sign]
      have hz : ((q * M + s : ℕ) : ZMod n) = p.z := by
        rw [hr_eq]
        exact ZMod.natCast_zmod_val p.z
      rw [← hz]
      push_cast
      ring
  have hw5 : endpoint w5 = (⟨(q + s : ZMod n), 0, p.z⟩ : Point n) := by
    dsimp only [w5]
    rw [List.singleton_append, endpoint, hw4, step]
    simp [sign]
  have hw6 : endpoint w6 = (⟨0, 0, p.z⟩ : Point n) := by
    dsimp only [w6]
    rw [endpoint_append_rep_x, hw5]
    simp [sign]
  have hw6_len : w6.length ≤ 6 * M := by
    dsimp only [w6, w5, w4, w3, w2, w1]
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  let bx : Bool := decide (p.x.val ≤ n - p.x.val)
  let dx : ℕ := dZ p.x
  let by_ : Bool := decide (p.y.val ≤ n - p.y.val)
  let dy : ℕ := dZ p.y
  have hdx_eq : (dx : ZMod n) * sign bx = p.x := by
    dsimp only [dx, dZ, bx, sign]
    by_cases hx : p.x.val ≤ n - p.x.val
    · simp only [hx, decide_true, ↓reduceIte, min_eq_left hx, mul_one, ZMod.natCast_zmod_val]
    · have hlt : n - p.x.val ≤ p.x.val := by omega
      simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, min_eq_right hlt,
        mul_neg, mul_one, neg_eq_iff_add_eq_zero]
      have hsum : (n - p.x.val) + p.x.val = n := Nat.sub_add_cancel (le_of_lt (ZMod.val_lt p.x))
      have : ((n - p.x.val + p.x.val : ℕ) : ZMod n) = (n : ZMod n) := congrArg Nat.cast hsum
      simpa [ZMod.natCast_self, ZMod.natCast_zmod_val] using this
  have hdy_eq : (dy : ZMod n) * sign by_ = p.y := by
    dsimp only [dy, dZ, by_, sign]
    by_cases hy : p.y.val ≤ n - p.y.val
    · simp only [hy, decide_true, ↓reduceIte, min_eq_left hy, mul_one, ZMod.natCast_zmod_val]
    · have hlt : n - p.y.val ≤ p.y.val := by omega
      simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, min_eq_right hlt,
        mul_neg, mul_one, neg_eq_iff_add_eq_zero]
      have hsum : (n - p.y.val) + p.y.val = n := Nat.sub_add_cancel (le_of_lt (ZMod.val_lt p.y))
      have : ((n - p.y.val + p.y.val : ℕ) : ZMod n) = (n : ZMod n) := congrArg Nat.cast hsum
      simpa [ZMod.natCast_self, ZMod.natCast_zmod_val] using this
  let w7 : List Letter := List.replicate dx (.x bx) ++ w6
  let w8 : List Letter := List.replicate dy (.y by_) ++ w7
  refine ⟨w8, ?_, ?_⟩
  · dsimp only [w8, w7]
    rw [endpoint_append_rep_y, endpoint_append_rep_x, hw6]
    simp [hdx_eq, hdy_eq]
  · dsimp only [w8, w7]
    simp only [List.length_append, List.length_replicate]
    omega

lemma distance_bounds {n : ℕ} (hn : 0 < n) (p : Point n) :
    dZ p.x + dZ p.y ≤ distance p ∧ distance p ≤ dZ p.x + dZ p.y + 6 * (Nat.sqrt n + 1) := by
  obtain ⟨w, hw_ep, hw_len⟩ := exists_word_reaching hn p
  have hne : ({k | ∃ w : List Letter, endpoint w = p ∧ w.length = k} : Set ℕ).Nonempty :=
    ⟨w.length, w, hw_ep, rfl⟩
  refine ⟨dZ_add_le_distance hn p hne, ?_⟩
  have hle : distance p ≤ w.length := Nat.sInf_le ⟨w, hw_ep, rfl⟩
  exact le_trans hle hw_len

lemma dZ_residue_approx {n : ℕ} (hn : 0 < n) (u : I) :
    |(dZ (residue n u) : ℝ) / n - min (u : ℝ) (1 - u)| ≤ 1 / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le u.2.2 with hu1 | hu_lt
  · have hval1 : (u : ℝ) = 1 := hu1
    have hfl : ⌊(n : ℝ) * (u : ℝ)⌋₊ = n := by
      rw [hval1, mul_one, Nat.floor_natCast]
    have hres : residue n u = 0 := by
      simp [residue, hfl]
    rw [hres, dZ_zero, hval1]
    simp only [Nat.cast_zero, zero_div, sub_self, min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      abs_zero]
    positivity
  · set k : ℕ := ⌊(n : ℝ) * (u : ℝ)⌋₊
    have hk_lt : k < n := by
      rw [Nat.floor_lt (mul_nonneg hn_pos.le u.2.1)]
      nlinarith
    have hk_le : (k : ℝ) ≤ (n : ℝ) * u := Nat.floor_le (mul_nonneg hn_pos.le u.2.1)
    have hlt_k : (n : ℝ) * u < k + 1 := Nat.lt_floor_add_one _
    have hval : (residue n u).val = k := by
      simp only [residue]
      exact ZMod.val_natCast_of_lt hk_lt
    have hdZ : (dZ (residue n u) : ℝ) / n = min ((k : ℝ) / n) (1 - (k : ℝ) / n) := by
      rw [dZ, hval, Nat.cast_min, Nat.cast_sub hk_lt.le]
      have hsub : (1 : ℝ) - (k : ℝ) / n = ((n : ℝ) - k) / n := by
        field_simp [hn_pos.ne']
      rw [hsub, ← min_div_div_right hn_pos.le]
    rw [hdZ]
    have h1 : |(k : ℝ) / n - u| ≤ 1 / n := by
      have hdiv : (k : ℝ) / n - u = ((k : ℝ) - n * u) / n := by
        field_simp [hn_pos.ne']
      rw [hdiv, abs_div, abs_of_pos hn_pos, div_le_div_iff_of_pos_right hn_pos, abs_le]
      constructor <;> linarith
    have h2 : |(1 - (k : ℝ) / n) - (1 - u)| ≤ 1 / n := by
      simpa [abs_sub_comm] using h1
    rw [abs_le]
    have ha := abs_le.mp h1
    have hb := abs_le.mp h2
    constructor
    · rw [le_sub_iff_add_le]
      exact le_min (by linarith [min_le_left (u : ℝ) (1 - u)])
        (by linarith [min_le_right (u : ℝ) (1 - u)])
    · rw [sub_le_iff_le_add]
      by_cases hu_half : (u : ℝ) ≤ 1 - u
      · rw [min_eq_left hu_half]
        by_cases hmin : (k : ℝ) / n ≤ 1 - (k : ℝ) / n
        · rw [min_eq_left hmin]; linarith
        · rw [min_eq_right (le_of_not_ge hmin)]; linarith
      · have hu_half' : 1 - (u : ℝ) ≤ u := le_of_not_ge hu_half
        rw [min_eq_right hu_half']
        by_cases hmin : (k : ℝ) / n ≤ 1 - (k : ℝ) / n
        · rw [min_eq_left hmin]; linarith
        · rw [min_eq_right (le_of_not_ge hmin)]; linarith

noncomputable def tent (u : ℝ) : ℝ := min u (1 - u)

noncomputable def gFun (s : Cube) : ℝ := tent s.1 + tent s.2.1

lemma sampleDistance_approx {n : ℕ} (hn : 0 < n) (s : Cube) :
    |sampleDistance n s - gFun s| ≤ (6 * (Nat.sqrt n + 1 : ℝ) + 2) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let p : Point n := ⟨residue n s.1, residue n s.2.1, residue n s.2.2⟩
  have hdb := distance_bounds hn p
  have hs1 := dZ_residue_approx hn s.1
  have hs2 := dZ_residue_approx hn s.2.1
  have hsd : sampleDistance n s = (distance p : ℝ) / n := rfl
  have hlo : (dZ p.x : ℝ) / n + (dZ p.y : ℝ) / n ≤ sampleDistance n s := by
    rw [hsd, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdb.1) hn_pos.le
  have hhi : sampleDistance n s ≤
      (dZ p.x : ℝ) / n + (dZ p.y : ℝ) / n + (6 * (Nat.sqrt n + 1 : ℝ)) / n := by
    rw [hsd, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    exact_mod_cast hdb.2
  have habs1 := abs_le.mp hs1
  have habs2 := abs_le.mp hs2
  change -(1 / (n : ℝ)) ≤ (dZ p.x : ℝ) / n - min (s.1 : ℝ) (1 - s.1) ∧
      (dZ p.x : ℝ) / n - min (s.1 : ℝ) (1 - s.1) ≤ 1 / n at habs1
  change -(1 / (n : ℝ)) ≤ (dZ p.y : ℝ) / n - min (s.2.1 : ℝ) (1 - s.2.1) ∧
      (dZ p.y : ℝ) / n - min (s.2.1 : ℝ) (1 - s.2.1) ≤ 1 / n at habs2
  have h2div : -(2 : ℝ) / n = -(1 / (n : ℝ)) + -(1 / (n : ℝ)) := by ring
  have h6div : (6 * (Nat.sqrt n + 1 : ℝ) + 2) / n =
      (6 * (Nat.sqrt n + 1 : ℝ)) / n + 1 / n + 1 / n := by ring
  have h6neg : -((6 * (Nat.sqrt n + 1 : ℝ) + 2) / n) ≤ -(2 / (n : ℝ)) := by
    have hnn : (0 : ℝ) ≤ 6 * (Nat.sqrt n + 1 : ℝ) / n := by positivity
    linarith [show (2 : ℝ) / n + (6 * (Nat.sqrt n + 1 : ℝ)) / n = (6 * (Nat.sqrt n + 1 : ℝ) + 2) / n by ring]
  rw [abs_le]
  constructor
  · dsimp only [gFun, tent]
    linarith
  · dsimp only [gFun, tent]
    linarith

lemma eps_tendsto_zero :
    Tendsto (fun n : ℕ => (6 * (Nat.sqrt n + 1 : ℝ) + 2) / n) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (10 / δ)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < 10 / δ := by positivity
    exact_mod_cast lt_trans this hK
  refine ⟨(10 * K + 10) ^ 2, fun n hn => ?_⟩
  have hm : 10 * K + 10 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [pow_two] using hn)
  have hm2 : (Nat.sqrt n : ℝ) ^ 2 ≤ n := by
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le n
  have hm_real : (10 : ℝ) * K + 10 ≤ Nat.sqrt n := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < Nat.sqrt n := by linarith
  have hn_pos : (0 : ℝ) < n := by nlinarith
  have hnum_le : (6 * (Nat.sqrt n + 1 : ℝ) + 2) * K ≤ (Nat.sqrt n : ℝ) ^ 2 := by
    have hK_real : (1 : ℝ) ≤ K := by exact_mod_cast hK_pos
    nlinarith
  have hdiv : (6 * (Nat.sqrt n + 1 : ℝ) + 2) / n ≤ 1 / K := by
    rw [div_le_div_iff₀ hn_pos (by positivity : (0 : ℝ) < K)]
    nlinarith
  have hK_lt : 1 / (K : ℝ) < δ / 10 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < K)]
    have := hK
    rw [div_lt_iff₀ hδ] at this
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

lemma integral_tent_I : ∫ u : I, tent (u : ℝ) = 1 / 4 := by
  have hsub : ∫ u : I, tent (u : ℝ) = ∫ x in Set.Icc (0 : ℝ) 1, tent x := by
    simpa using (MeasureTheory.integral_subtype (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) tent)
  rw [hsub, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hi1 : IntervalIntegrable tent volume 0 (1 / 2) :=
    ((continuous_id.min (continuous_const.sub continuous_id)).intervalIntegrable 0 (1 / 2))
  have hi2 : IntervalIntegrable tent volume (1 / 2) 1 :=
    ((continuous_id.min (continuous_const.sub continuous_id)).intervalIntegrable (1 / 2) 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ x in (0 : ℝ)..(1 / 2), tent x = ∫ x in (0 : ℝ)..(1 / 2), x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    exact min_eq_left (by linarith [hx.1, hx.2])
  have hright : ∫ x in (1 / 2 : ℝ)..1, tent x = ∫ x in (1 / 2 : ℝ)..1, (1 - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    exact min_eq_right (by linarith [hx.1, hx.2])
  rw [hleft, hright]
  have hid1 : ∫ x in (0 : ℝ)..(1 / 2), x = 1 / 8 := by
    rw [integral_id]
    norm_num
  have hid2 : ∫ x in (1 / 2 : ℝ)..1, (1 - x) = 1 / 8 := by
    have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
      intro x _
      exact ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [hid1, hid2]
  norm_num

lemma integral_tent_sq_I : ∫ u : I, (tent (u : ℝ)) ^ 2 = 1 / 12 := by
  have hsub : ∫ u : I, (tent (u : ℝ)) ^ 2 = ∫ x in Set.Icc (0 : ℝ) 1, (tent x) ^ 2 := by
    simpa using (MeasureTheory.integral_subtype (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (fun x => (tent x) ^ 2))
  rw [hsub, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (fun x : ℝ => (tent x) ^ 2) :=
    ((continuous_id.min (continuous_const.sub continuous_id)).pow 2)
  have hi1 : IntervalIntegrable (fun x => (tent x) ^ 2) volume 0 (1 / 2) :=
    hcont.intervalIntegrable 0 (1 / 2)
  have hi2 : IntervalIntegrable (fun x => (tent x) ^ 2) volume (1 / 2) 1 :=
    hcont.intervalIntegrable (1 / 2) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ x in (0 : ℝ)..(1 / 2), (tent x) ^ 2 = ∫ x in (0 : ℝ)..(1 / 2), x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [tent, min_eq_left (by linarith [hx.1, hx.2])]
  have hright : ∫ x in (1 / 2 : ℝ)..1, (tent x) ^ 2 = ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    rw [tent, min_eq_right (by linarith [hx.1, hx.2])]
  rw [hleft, hright]
  have hid1 : ∫ x in (0 : ℝ)..(1 / 2), x ^ 2 = 1 / 24 := by
    rw [integral_pow]
    norm_num
  have hid2 : ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ 2 = 1 / 24 := by
    have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(1 - t) ^ 3 / 3) ((1 - x) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (3 * (1 - x) ^ 2 * (-1)) x :=
        h1.pow 3
      exact ((h3.neg).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).pow 2).intervalIntegrable _ _)]
    norm_num
  rw [hid1, hid2]
  norm_num

lemma integrable_tent_I : Integrable (fun u : I => tent (u : ℝ)) volume :=
  ((continuous_id.min (continuous_const.sub continuous_id)).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma integrable_tent_sq_I : Integrable (fun u : I => (tent (u : ℝ)) ^ 2) volume :=
  (((continuous_id.min (continuous_const.sub continuous_id)).pow 2).comp
    continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma gFun_integrals :
    Integrable gFun volume ∧
    Integrable (fun s : Cube => (gFun s) ^ 2) volume ∧
    ∫ s : Cube, gFun s = 1 / 2 ∧
    ∫ s : Cube, (gFun s) ^ 2 = 7 / 24 := by
  have hc1 : Continuous (fun s : Cube => tent (s.1 : ℝ)) :=
    (continuous_id.min (continuous_const.sub continuous_id)).comp
      (continuous_subtype_val.comp continuous_fst)
  have hc2 : Continuous (fun s : Cube => tent (s.2.1 : ℝ)) :=
    (continuous_id.min (continuous_const.sub continuous_id)).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hg_cont : Continuous gFun := hc1.add hc2
  have hg_int : Integrable gFun volume :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2_int : Integrable (fun s : Cube => (gFun s) ^ 2) volume :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun s : Cube => tent (s.1 : ℝ)) volume :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun s : Cube => tent (s.2.1 : ℝ)) volume :=
    hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfst : ∫ s : Cube, tent (s.1 : ℝ) = 1 / 4 := by
    have hi : Integrable (fun s : I × (I × I) => tent (s.1 : ℝ)) (volume.prod volume) := h1
    change ∫ s : I × (I × I), tent (s.1 : ℝ) ∂(volume.prod volume) = 1 / 4
    rw [MeasureTheory.integral_prod _ hi]
    simp [integral_tent_I]
  have hsnd : ∫ s : Cube, tent (s.2.1 : ℝ) = 1 / 4 := by
    have hi : Integrable (fun s : I × (I × I) => tent (s.2.1 : ℝ)) (volume.prod volume) := h2
    change ∫ s : I × (I × I), tent (s.2.1 : ℝ) ∂(volume.prod volume) = 1 / 4
    rw [MeasureTheory.integral_prod _ hi]
    dsimp only
    have hinner : ∫ p : I × I, tent (p.1 : ℝ) = 1 / 4 := by
      have hc' : Continuous (fun p : I × I => tent (p.1 : ℝ)) :=
        (continuous_id.min (continuous_const.sub continuous_id)).comp
          (continuous_subtype_val.comp continuous_fst)
      have hi' : Integrable (fun p : I × I => tent (p.1 : ℝ)) (volume.prod volume) :=
        hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ p : I × I, tent (p.1 : ℝ) ∂(volume.prod volume) = 1 / 4
      rw [MeasureTheory.integral_prod _ hi']
      simp [integral_tent_I]
    simp_rw [hinner]
    simp
  have hg_val : ∫ s : Cube, gFun s = 1 / 2 := by
    show ∫ s : Cube, (tent (s.1 : ℝ) + tent (s.2.1 : ℝ)) = 1 / 2
    rw [integral_add h1 h2, hfst, hsnd]
    norm_num
  have h1sq_int : Integrable (fun s : Cube => (tent (s.1 : ℝ)) ^ 2) volume :=
    (hc1.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2sq_int : Integrable (fun s : Cube => (tent (s.2.1 : ℝ)) ^ 2) volume :=
    (hc2.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq1 : ∫ s : Cube, (tent (s.1 : ℝ)) ^ 2 = 1 / 12 := by
    have hi : Integrable (fun s : I × (I × I) => (tent (s.1 : ℝ)) ^ 2) (volume.prod volume) := h1sq_int
    change ∫ s : I × (I × I), (tent (s.1 : ℝ)) ^ 2 ∂(volume.prod volume) = 1 / 12
    rw [MeasureTheory.integral_prod _ hi]
    simp [integral_tent_sq_I]
  have hsq2 : ∫ s : Cube, (tent (s.2.1 : ℝ)) ^ 2 = 1 / 12 := by
    have hi : Integrable (fun s : I × (I × I) => (tent (s.2.1 : ℝ)) ^ 2) (volume.prod volume) := h2sq_int
    change ∫ s : I × (I × I), (tent (s.2.1 : ℝ)) ^ 2 ∂(volume.prod volume) = 1 / 12
    rw [MeasureTheory.integral_prod _ hi]
    dsimp only
    have hinner : ∫ p : I × I, (tent (p.1 : ℝ)) ^ 2 = 1 / 12 := by
      have hc' : Continuous (fun p : I × I => (tent (p.1 : ℝ)) ^ 2) :=
        ((continuous_id.min (continuous_const.sub continuous_id)).pow 2).comp
          (continuous_subtype_val.comp continuous_fst)
      have hi' : Integrable (fun p : I × I => (tent (p.1 : ℝ)) ^ 2) (volume.prod volume) :=
        hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ p : I × I, (tent (p.1 : ℝ)) ^ 2 ∂(volume.prod volume) = 1 / 12
      rw [MeasureTheory.integral_prod _ hi']
      simp [integral_tent_sq_I]
    simp_rw [hinner]
    simp
  have hprod_int : Integrable (fun s : Cube => tent (s.1 : ℝ) * tent (s.2.1 : ℝ)) volume :=
    (hc1.mul hc2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcross : ∫ s : Cube, tent (s.1 : ℝ) * tent (s.2.1 : ℝ) = 1 / 16 := by
    have hi : Integrable (fun s : I × (I × I) => tent (s.1 : ℝ) * tent (s.2.1 : ℝ))
        (volume.prod volume) := hprod_int
    change ∫ s : I × (I × I), tent (s.1 : ℝ) * tent (s.2.1 : ℝ) ∂(volume.prod volume) = 1 / 16
    rw [MeasureTheory.integral_prod _ hi]
    dsimp only
    have hinner : ∫ p : I × I, tent (p.1 : ℝ) = 1 / 4 := by
      have hc' : Continuous (fun p : I × I => tent (p.1 : ℝ)) :=
        (continuous_id.min (continuous_const.sub continuous_id)).comp
          (continuous_subtype_val.comp continuous_fst)
      have hi' : Integrable (fun p : I × I => tent (p.1 : ℝ)) (volume.prod volume) :=
        hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ p : I × I, tent (p.1 : ℝ) ∂(volume.prod volume) = 1 / 4
      rw [MeasureTheory.integral_prod _ hi']
      simp [integral_tent_I]
    have hconst : ∀ x : I, ∫ y : I × I, tent (x : ℝ) * tent (y.1 : ℝ) = tent (x : ℝ) * (1 / 4) := by
      intro x
      rw [integral_const_mul, hinner]
    simp_rw [hconst]
    rw [integral_mul_const, integral_tent_I]
    norm_num
  have hcross_int : Integrable (fun s : Cube => 2 * (tent (s.1 : ℝ) * tent (s.2.1 : ℝ))) volume :=
    ((hc1.mul hc2).const_mul 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2_val : ∫ s : Cube, (gFun s) ^ 2 = 7 / 24 := by
    have hexp : (fun s : Cube => (gFun s) ^ 2) =
        fun s => ((tent (s.1 : ℝ)) ^ 2 + 2 * (tent (s.1 : ℝ) * tent (s.2.1 : ℝ))) +
          (tent (s.2.1 : ℝ)) ^ 2 := by
      ext s
      dsimp only [gFun]
      ring
    calc ∫ s : Cube, (gFun s) ^ 2
        = ∫ s : Cube, ((tent (s.1 : ℝ)) ^ 2 + 2 * (tent (s.1 : ℝ) * tent (s.2.1 : ℝ))) +
            (tent (s.2.1 : ℝ)) ^ 2 := by rw [hexp]
      _ = (∫ s : Cube, (tent (s.1 : ℝ)) ^ 2 + 2 * (tent (s.1 : ℝ) * tent (s.2.1 : ℝ))) +
            ∫ s : Cube, (tent (s.2.1 : ℝ)) ^ 2 :=
          integral_add (h1sq_int.add hcross_int) h2sq_int
      _ = ((∫ s : Cube, (tent (s.1 : ℝ)) ^ 2) +
            ∫ s : Cube, 2 * (tent (s.1 : ℝ) * tent (s.2.1 : ℝ))) +
            ∫ s : Cube, (tent (s.2.1 : ℝ)) ^ 2 := by
          rw [integral_add h1sq_int hcross_int]
      _ = 7 / 24 := by rw [integral_const_mul, hsq1, hsq2, hcross]; norm_num
  exact ⟨hg_int, hg2_int, hg_val, hg2_val⟩

noncomputable def evalNat (n : ℕ) (p : ℕ × ℕ × ℕ) : ℝ :=
  (distance (⟨(p.1 : ZMod n), (p.2.1 : ZMod n), (p.2.2 : ZMod n)⟩ : Point n) : ℝ) / n

lemma measurable_sampleDistance (n : ℕ) : Measurable (sampleDistance n) := by
  have hm_fl : ∀ f : Cube → I, Measurable f → Measurable (fun s : Cube => ⌊(n : ℝ) * (f s : ℝ)⌋₊) :=
    fun f hf => Nat.measurable_floor.comp (measurable_const.mul (measurable_subtype_coe.comp hf))
  have hm1 : Measurable (fun s : Cube => ⌊(n : ℝ) * (s.1 : ℝ)⌋₊) :=
    hm_fl (fun s => s.1) measurable_fst
  have hm2 : Measurable (fun s : Cube => ⌊(n : ℝ) * (s.2.1 : ℝ)⌋₊) :=
    hm_fl (fun s => s.2.1) (measurable_fst.comp measurable_snd)
  have hm3 : Measurable (fun s : Cube => ⌊(n : ℝ) * (s.2.2 : ℝ)⌋₊) :=
    hm_fl (fun s => s.2.2) (measurable_snd.comp measurable_snd)
  have heval : Measurable (evalNat n) := measurable_of_countable (evalNat n)
  have hfun : sampleDistance n =
      fun s : Cube => evalNat n (⌊(n : ℝ) * (s.1 : ℝ)⌋₊, ⌊(n : ℝ) * (s.2.1 : ℝ)⌋₊, ⌊(n : ℝ) * (s.2.2 : ℝ)⌋₊) := by
    ext s
    rfl
  rw [hfun]
  exact heval.comp (hm1.prodMk (hm2.prodMk hm3))

lemma gFun_bounds (s : Cube) : 0 ≤ gFun s ∧ gFun s ≤ 1 := by
  have h01 : ∀ u : I, 0 ≤ tent (u : ℝ) ∧ tent (u : ℝ) ≤ 1 / 2 := by
    intro u
    refine ⟨le_min u.2.1 (by linarith [u.2.2]), ?_⟩
    by_cases h : (u : ℝ) ≤ 1 / 2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  have a := h01 s.1
  have b := h01 s.2.1
  dsimp only [gFun]
  constructor <;> linarith

lemma eventually_standardized_lt_four :
    ∀ᶠ n in atTop, ∀ s : Cube, |standardized n s| < 4 := by
  obtain ⟨hg_int, hg2_int, hg_mean, hg_m2⟩ := gFun_integrals
  have h1 : ∀ᶠ n in atTop, 1 ≤ n ∧
      (6 * (Nat.sqrt n + 1 : ℝ) + 2) / n < 1 / 400 := by
    refine (eventually_ge_atTop 1).and ?_
    exact eps_tendsto_zero.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [h1] with n ⟨hn1, heps⟩
  set ε : ℝ := (6 * (Nat.sqrt n + 1 : ℝ) + 2) / n
  have happrox : ∀ s : Cube, |sampleDistance n s - gFun s| ≤ ε := sampleDistance_approx hn1
  have hm_sd : Measurable (sampleDistance n) := measurable_sampleDistance n
  have hbd_sd : ∀ s : Cube, ‖sampleDistance n s‖ ≤ 1 + ε := by
    intro s
    rw [Real.norm_eq_abs]
    have ha := abs_le.mp (happrox s)
    have hgb := gFun_bounds s
    rw [abs_le]
    constructor
    · have : 0 ≤ ε := by positivity
      linarith
    · linarith
  have hmem2 : MemLp (sampleDistance n) 2 volume :=
    MemLp.of_bound hm_sd.aestronglyMeasurable (1 + ε) (ae_of_all _ hbd_sd)
  have hint_sd : Integrable (sampleDistance n) volume :=
    hmem2.integrable (by norm_num)
  have hint_sd2 : Integrable (fun s : Cube => (sampleDistance n s) ^ 2) volume := by
    have hmem2' : MemLp (sampleDistance n) 2 volume := hmem2
    exact hmem2'.integrable_sq
  have hmean_diff : |(∫ s : Cube, sampleDistance n s) - 1 / 2| ≤ ε := by
    rw [← hg_mean, ← integral_sub hint_sd hg_int, ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    calc ∫ s : Cube, ‖sampleDistance n s - gFun s‖
        ≤ ∫ _ : Cube, ε := by
          refine integral_mono (hint_sd.sub hg_int).norm (integrable_const ε) ?_
          intro s
          dsimp only
          rw [Real.norm_eq_abs]
          exact happrox s
      _ = ε := by simp
  have hsq_diff_bound : ∀ s : Cube, |(sampleDistance n s) ^ 2 - (gFun s) ^ 2| ≤ 3 * ε := by
    intro s
    have hgb := gFun_bounds s
    have hnb := hbd_sd s
    rw [Real.norm_eq_abs] at hnb
    have hsum_abs : |sampleDistance n s + gFun s| ≤ 3 := by
      have : |sampleDistance n s| + |gFun s| ≤ (1 + ε) + 1 := add_le_add hnb (by
        rw [abs_of_nonneg hgb.1]; exact hgb.2)
      have := le_trans (abs_add_le (sampleDistance n s) (gFun s)) this
      linarith
    calc |(sampleDistance n s) ^ 2 - (gFun s) ^ 2|
        = |sampleDistance n s - gFun s| * |sampleDistance n s + gFun s| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ ε * 3 := mul_le_mul (happrox s) hsum_abs (abs_nonneg _) (by positivity)
      _ = 3 * ε := by ring
  have hm2_diff : |(∫ s : Cube, (sampleDistance n s) ^ 2) - 7 / 24| ≤ 3 * ε := by
    rw [← hg_m2, ← integral_sub hint_sd2 hg2_int, ← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    calc ∫ s : Cube, ‖(sampleDistance n s) ^ 2 - (gFun s) ^ 2‖
        ≤ ∫ _ : Cube, 3 * ε := by
          refine integral_mono (hint_sd2.sub hg2_int).norm (integrable_const (3 * ε)) ?_
          intro s
          dsimp only
          rw [Real.norm_eq_abs]
          exact hsq_diff_bound s
      _ = 3 * ε := by simp
  have hvar_eq : variance (sampleDistance n) volume =
      (∫ s : Cube, (sampleDistance n s) ^ 2) - (∫ s : Cube, sampleDistance n s) ^ 2 := by
    simpa [Pi.pow_apply] using ProbabilityTheory.variance_eq_sub hmem2
  have hvar_gt : 1 / 36 < variance (sampleDistance n) volume := by
    rw [hvar_eq]
    have hm1 := abs_le.mp hmean_diff
    have hm2 := abs_le.mp hm2_diff
    have hmean_upper : ∫ s : Cube, sampleDistance n s < 201 / 400 := by linarith
    have hmean_lower : 199 / 400 < ∫ s : Cube, sampleDistance n s := by linarith
    have hmean_sq : (∫ s : Cube, sampleDistance n s) ^ 2 < (201 / 400 : ℝ) ^ 2 := by nlinarith
    have hm2_lower : 7 / 24 - 3 * (1 / 400 : ℝ) < ∫ s : Cube, (sampleDistance n s) ^ 2 := by
      linarith
    linarith
  have hsqrt_gt : 1 / 6 < Real.sqrt (variance (sampleDistance n) volume) := by
    rw [show (1 / 6 : ℝ) = Real.sqrt (1 / 36) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) hvar_gt
  have hsqrt_pos : 0 < Real.sqrt (variance (sampleDistance n) volume) := by linarith
  intro s
  have hsd_diff : |sampleDistance n s - ∫ x : Cube, sampleDistance n x| < 3 / 5 := by
    have hg := gFun_bounds s
    have hga : |gFun s - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hs1 := abs_le.mp (happrox s)
    have hs2 := abs_le.mp hmean_diff
    rw [abs_lt]
    constructor <;> linarith
  rw [standardized, abs_div, abs_of_pos hsqrt_pos, div_lt_iff₀ hsqrt_pos]
  nlinarith

lemma gaussianReal_Ioi_pos : 0 < (gaussianReal 0 1) (Set.Ioi 4) := by
  rw [gaussianReal_apply 0 one_ne_zero (Set.Ioi 4)]
  by_contra h0
  have hle : ∫⁻ x in Set.Ioi (4 : ℝ), gaussianPDF 0 1 x = 0 :=
    le_antisymm (not_lt.mp h0) bot_le
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi (4 : ℝ))), gaussianPDF 0 1 x = 0 :=
    (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp hle
  have hne : ∀ᵐ x ∂(volume.restrict (Set.Ioi (4 : ℝ))), gaussianPDF 0 1 x ≠ 0 := by
    refine ae_of_all _ fun x => (gaussianPDF_pos 0 one_ne_zero x).ne'
  have hfalse : ∀ᵐ x ∂(volume.restrict (Set.Ioi (4 : ℝ))), False := by
    filter_upwards [hae, hne] with x hx1 hx2
    exact hx2 hx1
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true] at hfalse
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioi] at hfalse
  exact ENNReal.top_ne_zero hfalse

lemma disproof : ¬ type_of% @OMA.S_mo_462057.main := by
  intro h
  have hlim : (gaussianReal 0 1) (Set.Ioi 4) ≤
      liminf (fun n => (Measure.map (standardized n) (volume : Measure Cube)) (Set.Ioi 4)) atTop := by
    have ht := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto
      (isOpen_Ioi (a := (4 : ℝ)))
    simpa [Measure.map_id] using ht
  have hev : ∀ᶠ n in atTop,
      (Measure.map (standardized n) (volume : Measure Cube)) (Set.Ioi 4) = 0 := by
    filter_upwards [eventually_standardized_lt_four] with n hn
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Ioi]
    have hempty : standardized n ⁻¹' Set.Ioi 4 = ∅ := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_of_lt (abs_lt.mp (hn s)).2
    rw [hempty, measure_empty]
  have hlim0 : liminf (fun n => (Measure.map (standardized n) (volume : Measure Cube)) (Set.Ioi 4)) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    exact Filter.liminf_le_of_frequently_le (hev.frequently.mono fun n hn => hn.le)
  rw [hlim0] at hlim
  exact absurd (lt_of_lt_of_le gaussianReal_Ioi_pos hlim) (lt_irrefl _)

end OMA.P_mo_462057

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462057.main) :=
  OMA.P_mo_462057.disproof
