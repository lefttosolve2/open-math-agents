import OMAStatements.S_mo_396285
import Mathlib

/-!
Elementary lattice arithmetic.  Helper facts about the recursive sums `sumSq` and `dotN`:
nonnegativity, each square is bounded by the sum, and the effect of changing one coordinate.
Characteristic iff all odd: test against indicator vectors one way, and use that
`x * u - u ^ 2` is even for odd `x` the other way.  The virtual dimension along the twisted
families is a downward parabola in `k`, so it drops below any threshold.
-/

open OMA.S_mo_396285 in
theorem OMA.solution : type_of% @OMA.S_mo_396285.main := by
  have sS : ∀ (v : ℕ → ℤ) (n : ℕ), sumSq v (n + 1) = sumSq v n + v n ^ 2 := fun _ _ => rfl
  have dS : ∀ (u v : ℕ → ℤ) (n : ℕ), dotN u v (n + 1) = dotN u v n + u n * v n :=
    fun _ _ _ => rfl
  have s0 : ∀ v : ℕ → ℤ, sumSq v 0 = 0 := fun _ => rfl
  have d0 : ∀ u v : ℕ → ℤ, dotN u v 0 = 0 := fun _ _ => rfl
  have sq0 : ∀ n : ℕ, sumSq (fun _ => 0) n = 0 := by
    intro n
    induction n with
    | zero => exact s0 _
    | succ k ih => simp [sS, ih]
  have dz : ∀ (x : ℕ → ℤ) (n : ℕ), dotN x (fun _ => 0) n = 0 := by
    intro x n
    induction n with
    | zero => exact d0 _ _
    | succ k ih => simp [dS, ih]
  have nn : ∀ (v : ℕ → ℤ) (n : ℕ), 0 ≤ sumSq v n := by
    intro v n
    induction n with
    | zero => exact le_of_eq (s0 v).symm
    | succ k ih =>
      rw [sS]
      exact add_nonneg ih (sq_nonneg _)
  have leS : ∀ (v : ℕ → ℤ) (n i : ℕ), i < n → v i ^ 2 ≤ sumSq v n := by
    intro v n
    induction n with
    | zero =>
      intro i hi
      omega
    | succ k ih =>
      intro i hi
      rw [sS]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · linarith [ih i h, sq_nonneg (v k)]
      · rw [h]
        linarith [nn v k]
  have chg : ∀ (y y' : ℕ → ℤ) (j : ℕ) (d : ℤ), (∀ i, i ≠ j → y' i = y i) →
      y' j = y j + d → ∀ n : ℕ, (n ≤ j → sumSq y' n = sumSq y n) ∧
        (j < n → sumSq y' n = sumSq y n + 2 * d * y j + d ^ 2) := by
    intro y y' j d ho hj n
    induction n with
    | zero => exact ⟨fun _ => by rw [s0, s0], fun h => by omega⟩
    | succ k ih =>
      constructor
      · intro h
        rw [sS, sS, ih.1 (by omega), ho k (by omega)]
      · intro h
        rw [sS, sS]
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
        · rw [ih.2 h', ho k (by omega)]
          ring
        · rw [ih.1 (by omega), ← h', hj]
          ring
  have dchg : ∀ (ω y y' : ℕ → ℤ) (j : ℕ) (d : ℤ), (∀ i, i ≠ j → y' i = y i) →
      y' j = y j + d → ∀ n : ℕ, (n ≤ j → dotN ω y' n = dotN ω y n) ∧
        (j < n → dotN ω y' n = dotN ω y n + ω j * d) := by
    intro ω y y' j d ho hj n
    induction n with
    | zero => exact ⟨fun _ => by rw [d0, d0], fun h => by omega⟩
    | succ k ih =>
      constructor
      · intro h
        rw [dS, dS, ih.1 (by omega), ho k (by omega)]
      · intro h
        rw [dS, dS]
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
        · rw [ih.2 h', ho k (by omega)]
          ring
        · rw [ih.1 (by omega), ← h', hj]
          ring
  have Z : ∀ z B : ℤ, z ^ 2 ≤ B → -B ≤ z ∧ z ≤ B := by
    intro z B h
    have h1 := Int.le_self_sq z
    have h2 := Int.le_self_sq (-z)
    rw [neg_sq] at h2
    exact ⟨by linarith, by linarith⟩
  have E : ∀ (x u : ℕ → ℤ) (n : ℕ), (∀ i, i < n → ∃ m : ℤ, x i = 2 * m + 1) →
      (2 : ℤ) ∣ dotN x u n - sumSq u n := by
    intro x u n
    induction n with
    | zero =>
      intro _
      rw [d0, s0]
      exact ⟨0, by norm_num⟩
    | succ k ih =>
      intro h
      obtain ⟨m, hm⟩ := h k (by omega)
      have i1 := ih (fun i hi => h i (by omega))
      rw [dS, sS, hm]
      have i2 : (2 : ℤ) ∣ (2 * m + 1) * u k - u k ^ 2 := by
        rcases Int.even_or_odd (u k) with ⟨t, ht⟩ | ⟨t, ht⟩
        · rw [ht]
          exact ⟨(2 * m + 1) * t - 2 * t * t, by ring⟩
        · rw [ht]
          exact ⟨(2 * t + 1) * (m - t), by ring⟩
      have e : dotN x u k + (2 * m + 1) * u k - (sumSq u k + u k ^ 2) =
          (dotN x u k - sumSq u k) + ((2 * m + 1) * u k - u k ^ 2) := by ring
      rw [e]
      exact dvd_add i1 i2
  have indS : ∀ i n : ℕ, i < n → sumSq (fun j => if j = i then (1 : ℤ) else 0) n = 1 := by
    intro i n hi
    have h := (chg (fun _ => 0) (fun j => if j = i then (1 : ℤ) else 0) i 1
      (fun t ht => by simp [ht]) (by simp) n).2 hi
    rw [h, sq0]
    norm_num
  have indD : ∀ (x : ℕ → ℤ) (i n : ℕ), i < n →
      dotN x (fun j => if j = i then (1 : ℤ) else 0) n = x i := by
    intro x i n hi
    have h := (dchg x (fun _ => 0) (fun j => if j = i then (1 : ℤ) else 0) i 1
      (fun t ht => by simp [ht]) (by simp) n).2 hi
    rw [h, dz]
    ring
  have P1 : ∀ (bp bm : ℕ) (x y : ℕ → ℤ),
      isCharacteristic bp bm x y ↔ allOdd bp bm x y := by
    intro bp bm x y
    constructor
    · intro h
      unfold allOdd
      constructor
      · intro i hi
        have h1 := h (fun j => if j = i then 1 else 0) (fun _ => 0)
        unfold interPair interSq at h1
        rw [indD x i bp hi, dz, indS i bp hi, sq0] at h1
        obtain ⟨m, hm⟩ := h1
        exact ⟨m, by linarith⟩
      · intro j hj
        have h1 := h (fun _ => 0) (fun t => if t = j then 1 else 0)
        unfold interPair interSq at h1
        rw [dz, indD y j bm hj, sq0, indS j bm hj] at h1
        obtain ⟨m, hm⟩ := h1
        exact ⟨-m, by linarith⟩
    · intro h
      obtain ⟨hx, hy⟩ := h
      unfold isCharacteristic
      intro u w
      unfold interPair interSq
      have e : dotN x u bp - dotN y w bm - (sumSq u bp - sumSq w bm) =
          (dotN x u bp - sumSq u bp) - (dotN y w bm - sumSq w bm) := by ring
      rw [e]
      exact dvd_sub (E x u bp hx) (E y w bm hy)
  have G : ∀ V T z : ℤ, ∃ k : ℤ, V - 4 * k * z - 4 * k ^ 2 < T ∧
      V - 4 * k * z - 8 * k ^ 2 < T := by
    intro V T z
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = |V - T| + |z| + 1 := ⟨_, rfl⟩
    refine ⟨N, ?_⟩
    have a1 := abs_nonneg (V - T)
    have a2 := le_abs_self (V - T)
    have a3 : -z ≤ |z| := by
      have h := le_abs_self (-z)
      rwa [abs_neg] at h
    have a4 := abs_nonneg z
    have n1 : 1 ≤ N := by linarith
    have n2 : |V - T| + 1 ≤ N + z := by linarith
    have n3 : N * (|V - T| + 1) ≤ N * (N + z) :=
      mul_le_mul_of_nonneg_left n2 (by linarith)
    have n4 : |V - T| + 1 ≤ N * (|V - T| + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr n1) (add_nonneg a1 zero_le_one)]
    have n5 : 0 ≤ N ^ 2 := sq_nonneg N
    constructor
    · linarith
    · linarith
  have E0 : ∀ (y : ℕ → ℤ) (k : ℤ), shiftASD0 y k 0 = y 0 + 2 * k := by
    intro y k
    simp [shiftASD0]
  have E1 : ∀ (y : ℕ → ℤ) (k : ℤ) (j : ℕ), j ≠ 0 → shiftASD0 y k j = y j := by
    intro y k j hj
    simp [shiftASD0, hj]
  refine ⟨P1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro bp bm x y B D hB hD C
    have hC : C = 4 + 5 * (bp : ℤ) - (bm : ℤ) + D := rfl
    unfold swVirtDim4 interSq at hD
    have hy : sumSq y bm ≤ B - C := by linarith
    refine ⟨hy, ?_, ?_, ?_⟩
    · unfold totalEnergy
      linarith
    · intro i hi
      have h1 : x i ^ 2 ≤ B := le_trans (leS x bp i hi) hB
      exact ⟨h1, Z _ _ h1⟩
    · intro j hj
      have h1 : y j ^ 2 ≤ B - C := le_trans (leS y bm j hj) hy
      exact ⟨h1, Z _ _ h1⟩
  · intro bp x y B hB
    refine ⟨s0 y, ?_⟩
    intro i hi
    have h1 : x i ^ 2 ≤ B := le_trans (leS x bp i hi) hB
    exact ⟨h1, Z _ _ h1⟩
  · intro bp bm hbm x₀ y₀ B hchar _
    have hodd := (P1 bp bm x₀ y₀).mp hchar
    have hS : ∀ k : ℤ, sumSq (shiftASD0 y₀ k) bm =
        sumSq y₀ bm + 2 * (2 * k) * y₀ 0 + (2 * k) ^ 2 := fun k =>
      (chg y₀ (shiftASD0 y₀ k) 0 (2 * k) (E1 y₀ k) (E0 y₀ k) bm).2 (by omega)
    have hI : ∀ k : ℤ, interSq bp bm x₀ (shiftASD0 y₀ k) =
        interSq bp bm x₀ y₀ - 4 * k * y₀ 0 - 4 * k ^ 2 := by
      intro k
      unfold interSq
      rw [hS k]
      ring
    refine ⟨?_, ?_, hI, ?_⟩
    · intro k
      apply (P1 _ _ _ _).mpr
      obtain ⟨hx, hy⟩ := hodd
      unfold allOdd
      refine ⟨hx, ?_⟩
      intro j hj
      by_cases h0 : j = 0
      · obtain ⟨m, hm⟩ := hy 0 (by omega)
        exact ⟨m + k, by rw [h0, E0, hm]; ring⟩
      · obtain ⟨m, hm⟩ := hy j hj
        exact ⟨m, by rw [E1 y₀ k j h0]; exact hm⟩
    · intro k₁ k₂ h
      have h' := congrFun h 0
      rw [E0, E0] at h'
      omega
    · intro T
      obtain ⟨k, hk, _⟩ := G (swVirtDim4 bp bm x₀ y₀) T (y₀ 0)
      refine ⟨k, ?_⟩
      unfold swVirtDim4 at hk ⊢
      rw [hI k]
      linarith
  · intro bp bm _ hbm x₀ y₀ ωp ωm α hchar
    have hodd := (P1 bp bm x₀ y₀).mp hchar
    have f0 : ∀ k : ℤ, kahlerTwistASD y₀ k 0 = y₀ 0 + 2 * k := by
      intro k
      simp [kahlerTwistASD]
    have f1 : ∀ k : ℤ, kahlerTwistASD y₀ k 1 = y₀ 1 - 2 * k := by
      intro k
      simp [kahlerTwistASD]
    have fo : ∀ (k : ℤ) (j : ℕ), j ≠ 0 → j ≠ 1 → kahlerTwistASD y₀ k j = y₀ j := by
      intro k j h0 h1
      simp [kahlerTwistASD, h0, h1]
    have g1 : ∀ (k : ℤ) (i : ℕ), i ≠ 1 → kahlerTwistASD y₀ k i = shiftASD0 y₀ k i := by
      intro k i hi
      by_cases h0 : i = 0
      · rw [h0, f0, E0]
      · rw [fo k i h0 hi, E1 y₀ k i h0]
    have g2 : ∀ k : ℤ, kahlerTwistASD y₀ k 1 = shiftASD0 y₀ k 1 + (-(2 * k)) := by
      intro k
      rw [f1, E1 y₀ k 1 (by omega)]
      ring
    have hS2 : ∀ k : ℤ, sumSq (kahlerTwistASD y₀ k) bm =
        sumSq y₀ bm + 4 * k * y₀ 0 - 4 * k * y₀ 1 + 8 * k ^ 2 := by
      intro k
      have h := (chg (shiftASD0 y₀ k) (kahlerTwistASD y₀ k) 1 (-(2 * k)) (g1 k) (g2 k) bm).2
        (by omega)
      have h' := (chg y₀ (shiftASD0 y₀ k) 0 (2 * k) (E1 y₀ k) (E0 y₀ k) bm).2 (by omega)
      rw [E1 y₀ k 1 (by omega)] at h
      linarith
    have hD2 : ∀ k : ℤ, dotN ωm (kahlerTwistASD y₀ k) bm =
        dotN ωm y₀ bm + ωm 0 * (2 * k) + ωm 1 * (-(2 * k)) := by
      intro k
      have h := (dchg ωm (shiftASD0 y₀ k) (kahlerTwistASD y₀ k) 1 (-(2 * k)) (g1 k) (g2 k)
        bm).2 (by omega)
      have h' := (dchg ωm y₀ (shiftASD0 y₀ k) 0 (2 * k) (E1 y₀ k) (E0 y₀ k) bm).2 (by omega)
      linarith
    have hI2 : ∀ k : ℤ, interSq bp bm x₀ (kahlerTwistASD y₀ k) =
        interSq bp bm x₀ y₀ - 4 * k * (y₀ 0 - y₀ 1) - 8 * k ^ 2 := by
      intro k
      unfold interSq
      rw [hS2 k]
      ring
    refine ⟨?_, ?_, ?_, hI2, ?_⟩
    · intro k
      apply (P1 _ _ _ _).mpr
      obtain ⟨hx, hy⟩ := hodd
      unfold allOdd
      refine ⟨hx, ?_⟩
      intro j hj
      by_cases h0 : j = 0
      · obtain ⟨m, hm⟩ := hy 0 (by omega)
        exact ⟨m + k, by rw [h0, f0, hm]; ring⟩
      · by_cases h1 : j = 1
        · obtain ⟨m, hm⟩ := hy 1 (by omega)
          exact ⟨m - k, by rw [h1, f1, hm]; ring⟩
        · obtain ⟨m, hm⟩ := hy j hj
          exact ⟨m, by rw [fo k j h0 h1]; exact hm⟩
    · intro k₁ k₂ h
      have h' := congrFun h 0
      rw [f0, f0] at h'
      omega
    · intro k
      simp only [kahlerPairingEqualArea, if_pos hbm, hD2 k, f0, f1]
      ring
    · intro T
      obtain ⟨k, _, hk⟩ := G (swVirtDim4 bp bm x₀ y₀) T (y₀ 0 - y₀ 1)
      refine ⟨k, ?_⟩
      unfold swVirtDim4 at hk ⊢
      rw [hI2 k]
      linarith
