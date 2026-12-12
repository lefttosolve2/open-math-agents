import OMAStatements.S_mo_396285
import Mathlib.Tactic

open OMA.S_mo_396285

namespace OMA.P_mo_396285

theorem dot_zero (x : ℕ → ℤ) (n : ℕ) : dotN x (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dotN, ih]

theorem dot_self (x : ℕ → ℤ) (n : ℕ) : dotN x x n = sumSq x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dotN, sumSq, ih, pow_two]

theorem dot_basis (x : ℕ → ℤ) (i n : ℕ) :
    dotN x (fun j => if j = i then 1 else 0) n = if i < n then x i else 0 := by
  induction n with
  | zero => simp [dotN]
  | succ n ih =>
    by_cases h : n = i
    · subst n
      simp [dotN, ih]
    · have hn : i < n + 1 ↔ i < n := by omega
      simp [dotN, ih, h, hn]

theorem sq_basis (i n : ℕ) (h : i < n) :
    sumSq (fun j => if j = i then 1 else 0) n = 1 := by
  rw [← dot_self, dot_basis]
  simp [h]

theorem dot_even (x u : ℕ → ℤ) (n : ℕ)
    (h : ∀ i, i < n → ∃ m : ℤ, x i = 2 * m + 1) :
    2 ∣ dotN x u n - sumSq u n := by
  induction n with
  | zero => simp [dotN, sumSq]
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨m, hm⟩ := h n (by omega)
    have hu : ∃ b : ℤ, u n = 2 * (u n / 2) + b ∧ (b = 0 ∨ b = 1) :=
      ⟨u n % 2, by omega, Int.emod_two_eq_zero_or_one _⟩
    obtain ⟨b, hb, rfl | rfl⟩ := hu
    · refine ⟨a + m * u n + (u n / 2) * (1 - u n), ?_⟩
      simp only [dotN, sumSq]
      linear_combination ha + (1 - u n) * hb + u n * hm
    · refine ⟨a + m * u n - (u n / 2) * u n, ?_⟩
      simp only [dotN, sumSq]
      linear_combination ha - u n * hb + u n * hm

theorem characteristic (bp bm : ℕ) (x y : ℕ → ℤ) :
    isCharacteristic bp bm x y ↔ allOdd bp bm x y := by
  constructor
  · intro h
    have hz (n : ℕ) : sumSq (fun _ => 0) n = 0 := by rw [← dot_self, dot_zero]
    constructor
    · intro i hi
      have hd : 2 ∣ x i - 1 := by
        simpa [interPair, interSq, dot_basis, hi, dot_zero, hz, sq_basis i bp hi]
          using h (fun j => if j = i then 1 else 0) (fun _ => 0)
      obtain ⟨m, hm⟩ := hd
      exact ⟨m, by omega⟩
    · intro i hi
      have hd : 2 ∣ -y i - (-1) := by
        simpa [interPair, interSq, dot_basis, hi, dot_zero, hz, sq_basis i bm hi]
          using h (fun _ => 0) (fun j => if j = i then 1 else 0)
      obtain ⟨m, hm⟩ := hd
      exact ⟨-m, by omega⟩
  · rintro ⟨hx, hy⟩ u w
    obtain ⟨a, ha⟩ := dot_even x u bp hx
    obtain ⟨b, hb⟩ := dot_even y w bm hy
    refine ⟨a - b, ?_⟩
    unfold interPair interSq
    omega

theorem sq_nonneg_prefix (x : ℕ → ℤ) (n : ℕ) : 0 ≤ sumSq x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg ih (sq_nonneg _)

theorem coord_box (x : ℕ → ℤ) (n : ℕ) (B : ℤ) (h : sumSq x n ≤ B)
    (i : ℕ) (hi : i < n) : x i ^ 2 ≤ B ∧ -B ≤ x i ∧ x i ≤ B := by
  have hs : x i ^ 2 ≤ sumSq x n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn : i = n
      · subst i
        simpa only [sumSq, le_add_iff_nonneg_left] using sq_nonneg_prefix x n
      · have hi' : i < n := by omega
        have hp := sq_nonneg (x n)
        simp only [sumSq]
        have hh : sumSq x n ≤ B := by
          simp only [sumSq] at h
          omega
        have := ih hh hi'
        omega
  have hb := hs.trans h
  refine ⟨hb, ?_, ?_⟩
  · by_cases hx : 0 ≤ x i
    · have := sq_nonneg (x i)
      omega
    · have hp := mul_nonneg (show 0 ≤ -x i by omega) (show 0 ≤ -x i - 1 by omega)
      nlinarith
  · by_cases hx : x i ≤ 0
    · have := sq_nonneg (x i)
      omega
    · have hp := mul_nonneg (show 0 ≤ x i by omega) (show 0 ≤ x i - 1 by omega)
      nlinarith

theorem sq_delta (v w : ℕ → ℤ) (m n : ℕ) (hm : m ≤ n)
    (h : ∀ i, m ≤ i → v i = w i) :
    sumSq v n - sumSq w n = sumSq v m - sumSq w m := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp only [sumSq, h n hn]; omega

theorem dot_delta (u v w : ℕ → ℤ) (m n : ℕ) (hm : m ≤ n)
    (h : ∀ i, m ≤ i → v i = w i) :
    dotN u v n - dotN u w n = dotN u v m - dotN u w m := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp only [dotN, h n hn]; omega

theorem below (a b T q : ℤ) (hq : 0 ≤ q) :
    ∃ k : ℤ, b - 4 * k * a - (4 + q) * k ^ 2 < T := by
  let k := max 0 (-a) + max 0 (b - T) + 1
  have ha := le_max_right 0 (-a)
  have hb := le_max_right 0 (b - T)
  have hza := le_max_left 0 (-a)
  have hzb := le_max_left 0 (b - T)
  have hp := mul_nonneg (show 0 ≤ k by dsimp [k]; omega)
    (show 0 ≤ k + a - 1 by dsimp [k]; omega)
  have hqk := mul_nonneg hq (sq_nonneg k)
  have hk : b - T < k := by dsimp [k]; omega
  have hk0 : 0 ≤ k := by dsimp [k]; omega
  exact ⟨k, by nlinarith⟩

theorem shift_square (bp bm : ℕ) (hm : 1 ≤ bm) (x y : ℕ → ℤ) (k : ℤ) :
    interSq bp bm x (shiftASD0 y k) = interSq bp bm x y - 4 * k * y 0 - 4 * k ^ 2 := by
  have hd := sq_delta (shiftASD0 y k) y 1 bm hm (fun i hi => if_neg (by omega))
  norm_num [sumSq, shiftASD0] at hd
  unfold interSq
  linear_combination -hd

theorem twist_square (bp bm : ℕ) (hm : 2 ≤ bm) (x y : ℕ → ℤ) (k : ℤ) :
    interSq bp bm x (kahlerTwistASD y k) =
      interSq bp bm x y - 4 * k * (y 0 - y 1) - 8 * k ^ 2 := by
  have hd := sq_delta (kahlerTwistASD y k) y 2 bm hm (fun i hi => by
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [kahlerTwistASD, h0, h1])
  norm_num [sumSq, kahlerTwistASD] at hd
  unfold interSq
  linear_combination -hd

end OMA.P_mo_396285

open OMA.P_mo_396285

theorem OMA.solution : type_of% @OMA.S_mo_396285.main := by
  refine ⟨characteristic, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro bp bm x y B D hx hd C
    unfold swVirtDim4 interSq at hd
    have hy : sumSq y bm ≤ B - C := by dsimp [C]; omega
    refine ⟨hy, ?_, coord_box x bp B hx, coord_box y bm (B - C) hy⟩
    unfold totalEnergy
    omega
  · intro bp x y B hx
    exact ⟨rfl, coord_box x bp B hx⟩
  · intro bp bm hm x y B hc _
    obtain ⟨hx, hy⟩ := (characteristic bp bm x y).mp hc
    refine ⟨?_, ?_, shift_square bp bm hm x y, ?_⟩
    · intro k
      apply (characteristic bp bm x _).mpr
      refine ⟨hx, fun j hj => ?_⟩
      obtain ⟨m, hm'⟩ := hy j hj
      by_cases h0 : j = 0
      · subst j
        exact ⟨m + k, by simp [shiftASD0]; omega⟩
      · exact ⟨m, by simpa [shiftASD0, h0] using hm'⟩
    · intro k l h
      have he := congrFun h 0
      simp [shiftASD0] at he
      omega
    · intro T
      obtain ⟨k, hk⟩ := below (y 0) (swVirtDim4 bp bm x y) T 0 le_rfl
      refine ⟨k, ?_⟩
      unfold swVirtDim4 at hk ⊢
      rw [shift_square bp bm hm x y k]
      norm_num at hk
      linarith
  · intro bp bm _ hm x y wp wm α hc
    obtain ⟨hx, hy⟩ := (characteristic bp bm x y).mp hc
    refine ⟨?_, ?_, ?_, twist_square bp bm hm x y, ?_⟩
    · intro k
      apply (characteristic bp bm x _).mpr
      refine ⟨hx, fun j hj => ?_⟩
      obtain ⟨m, hm'⟩ := hy j hj
      by_cases h0 : j = 0
      · subst j
        exact ⟨m + k, by simp [kahlerTwistASD]; omega⟩
      · by_cases h1 : j = 1
        · subst j
          exact ⟨m - k, by simp [kahlerTwistASD]; omega⟩
        · exact ⟨m, by simpa [kahlerTwistASD, h0, h1] using hm'⟩
    · intro k l h
      have he := congrFun h 0
      simp [kahlerTwistASD] at he
      omega
    · intro k
      have hd := dot_delta wm (kahlerTwistASD y k) y 2 bm hm (fun i hi => by
        have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        simp [kahlerTwistASD, h0, h1])
      norm_num [dotN, kahlerTwistASD] at hd
      simp only [kahlerPairingEqualArea, if_pos hm]
      norm_num [kahlerTwistASD]
      linear_combination hd
    · intro T
      obtain ⟨k, hk⟩ := below (y 0 - y 1) (swVirtDim4 bp bm x y) T 4 (by norm_num)
      refine ⟨k, ?_⟩
      unfold swVirtDim4 at hk ⊢
      rw [twist_square bp bm hm x y k]
      norm_num at hk
      linarith
