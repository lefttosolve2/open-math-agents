-- Upstream: statements/mo-396285.lean (declaration OMA.S_mo_396285.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_396285
import Mathlib

open OMA.S_mo_396285

theorem OMA.solution : type_of% @OMA.S_mo_396285.main := by
  have zd : ∀ (v : ℕ → ℤ) (n : ℕ), dotN v (fun _ => 0) n = 0 := by
    intro v n; induction n with
    | zero => rfl
    | succ n ih => simp [dotN, ih]
  have zs : ∀ n : ℕ, sumSq (fun _ => 0) n = 0 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [sumSq, ih]
  have indL : ∀ (x : ℕ → ℤ) (i n : ℕ),
      dotN x (fun k => if k = i then 1 else 0) n - sumSq (fun k => if k = i then 1 else 0) n =
        if i < n then x i - 1 else 0 := by
    intro x i n
    induction n with
    | zero => simp [dotN, sumSq]
    | succ n ih =>
      have e : dotN x (fun k => if k = i then 1 else 0) (n + 1) -
          sumSq (fun k => if k = i then 1 else 0) (n + 1) =
          (dotN x (fun k => if k = i then 1 else 0) n - sumSq (fun k => if k = i then 1 else 0) n) +
          (x n * (if n = i then 1 else 0) - (if n = i then 1 else 0) ^ 2) := by
        simp only [dotN, sumSq]; ring
      rw [e, ih]
      rcases lt_trichotomy i n with h | h | h
      · simp [h, show i < n + 1 by omega, show n ≠ i by omega]
      · subst h; simp
      · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, show n ≠ i by omega]
  have L1 : ∀ (n : ℕ) (x u : ℕ → ℤ), (∀ i, i < n → ∃ m : ℤ, x i = 2 * m + 1) →
      2 ∣ dotN x u n - sumSq u n := by
    intro n x u h
    induction n with
    | zero => simp [dotN, sumSq]
    | succ n ih =>
      have e : dotN x u (n + 1) - sumSq u (n + 1) =
          (dotN x u n - sumSq u n) + (x n * u n - u n ^ 2) := by simp only [dotN, sumSq]; ring
      rw [e]
      obtain ⟨m, hm⟩ := h n (by omega)
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self (u n - 1)
      have h2 : 2 ∣ x n * u n - u n ^ 2 := ⟨m * u n - k, by rw [hm]; linear_combination (-1 : ℤ) * hk⟩
      exact dvd_add (ih (fun i hi => h i (by omega))) h2
  have P1 : ∀ (bp bm : ℕ) (x y : ℕ → ℤ), isCharacteristic bp bm x y ↔ allOdd bp bm x y := by
    intro bp bm x y
    constructor
    · intro hc
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have h := hc (fun k => if k = i then 1 else 0) (fun _ => 0)
        simp only [interPair, interSq, zd, zs] at h
        have e := indL x i bp
        rw [if_pos hi] at e
        have h2 : (2 : ℤ) ∣ x i - 1 := by omega
        obtain ⟨c, hc'⟩ := h2
        exact ⟨c, by linarith⟩
      · have h := hc (fun _ => 0) (fun k => if k = j then 1 else 0)
        simp only [interPair, interSq, zd, zs] at h
        have e := indL y j bm
        rw [if_pos hj] at e
        have h2 : (2 : ℤ) ∣ y j - 1 := by omega
        obtain ⟨c, hc'⟩ := h2
        exact ⟨c, by linarith⟩
    · rintro ⟨hx, hy⟩ u w
      simp only [interPair, interSq]
      have a := L1 bp x u hx
      have b := L1 bm y w hy
      omega
  have sqnn : ∀ (v : ℕ → ℤ) (n : ℕ), 0 ≤ sumSq v n := by
    intro v n; induction n with
    | zero => simp [sumSq]
    | succ n ih => simp only [sumSq]; nlinarith [sq_nonneg (v n)]
  have termLe : ∀ (v : ℕ → ℤ) (n i : ℕ), i < n → v i ^ 2 ≤ sumSq v n := by
    intro v n i hi
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [sumSq]
      by_cases h : i < n
      · nlinarith [ih h, sq_nonneg (v n)]
      · have : i = n := by omega
        subst this
        nlinarith [sqnn v i]
  have L4 : ∀ n, 1 ≤ n → ∀ v v' : ℕ → ℤ, (∀ j, j ≠ 0 → v' j = v j) →
      sumSq v' n = sumSq v n + (v' 0 ^ 2 - v 0 ^ 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro v v' _; simp [sumSq]
    | succ n hn ih => intro v v' h; simp only [sumSq]; rw [ih v v' h, h n (by omega)]; ring
  have L6 : ∀ n, 2 ≤ n → ∀ v v' : ℕ → ℤ, (∀ j, j ≠ 0 → j ≠ 1 → v' j = v j) →
      sumSq v' n = sumSq v n + (v' 0 ^ 2 - v 0 ^ 2) + (v' 1 ^ 2 - v 1 ^ 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro v v' _; simp [sumSq]; ring
    | succ n hn ih =>
      intro v v' h; simp only [sumSq]; rw [ih v v' h, h n (by omega) (by omega)]; ring
  have L5 : ∀ n, 2 ≤ n → ∀ w v v' : ℕ → ℤ, (∀ j, j ≠ 0 → j ≠ 1 → v' j = v j) →
      dotN w v' n = dotN w v n + w 0 * (v' 0 - v 0) + w 1 * (v' 1 - v 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro w v v' _; simp [dotN]; ring
    | succ n hn ih =>
      intro w v v' h; simp only [dotN]; rw [ih w v v' h, h n (by omega) (by omega)]; ring
  have bnd : ∀ (z B : ℤ), z ^ 2 ≤ B → z ^ 2 ≤ B ∧ -B ≤ z ∧ z ≤ B := fun z B h =>
    ⟨h, by nlinarith [Int.le_self_sq (-z)], by nlinarith [Int.le_self_sq z]⟩
  refine ⟨P1, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro bp bm x y B D hB hD
    dsimp only
    simp only [swVirtDim4, interSq] at hD
    refine ⟨by linarith, by simp only [totalEnergy]; linarith, fun i hi => ?_, fun j hj => ?_⟩
    · exact bnd _ _ (le_trans (termLe x bp i hi) hB)
    · exact bnd _ _ (by linarith [termLe y bm j hj])
  · intro bp x y B hB
    exact ⟨rfl, fun i hi => bnd _ _ (le_trans (termLe x bp i hi) hB)⟩
  · intro bp bm hbm x₀ y₀ B hc hB
    have hodd := (P1 bp bm x₀ y₀).mp hc
    have e0 : ∀ k, shiftASD0 y₀ k 0 = y₀ 0 + 2 * k := fun k => if_pos rfl
    have eo : ∀ k j, j ≠ 0 → shiftASD0 y₀ k j = y₀ j := fun k j hj => if_neg hj
    have hform : ∀ k : ℤ, interSq bp bm x₀ (shiftASD0 y₀ k) =
        interSq bp bm x₀ y₀ - 4 * k * y₀ 0 - 4 * k ^ 2 := by
      intro k; simp only [interSq]; rw [L4 bm hbm y₀ _ (eo k), e0]; ring
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, hform, fun T => ?_⟩
    · refine (P1 bp bm x₀ _).mpr ⟨hodd.1, fun j hj => ?_⟩
      obtain ⟨m, hm⟩ := hodd.2 j hj
      by_cases h0 : j = 0
      · subst h0; exact ⟨m + k, by rw [e0, hm]; ring⟩
      · exact ⟨m, by rw [eo k j h0, hm]⟩
    · have h0 := congrFun h 0
      rw [e0, e0] at h0
      linarith
    · refine ⟨|y₀ 0| + |interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T| + 1, ?_⟩
      rw [swVirtDim4, hform]
      have h1 : 0 ≤ (y₀ 0 + |y₀ 0|) *
          (|y₀ 0| + |interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T| + 1) :=
        mul_nonneg (by linarith [neg_abs_le (y₀ 0)]) (by positivity)
      have h2 : 0 ≤ (|y₀ 0| + |interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T|) *
          (|interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T| + 1) :=
        mul_nonneg (by positivity) (by positivity)
      have h3 := le_abs_self (interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T)
      have h5 := abs_nonneg (interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T)
      nlinarith
  · intro bp bm hbp hbm x₀ y₀ ωp ωm α hc
    have hodd := (P1 bp bm x₀ y₀).mp hc
    have e0 : ∀ k, kahlerTwistASD y₀ k 0 = y₀ 0 + 2 * k := fun k => if_pos rfl
    have e1 : ∀ k, kahlerTwistASD y₀ k 1 = y₀ 1 - 2 * k := fun k => by simp [kahlerTwistASD]
    have eo : ∀ k j, j ≠ 0 → j ≠ 1 → kahlerTwistASD y₀ k j = y₀ j := fun k j h0 h1 => by
      simp [kahlerTwistASD, h0, h1]
    have hform : ∀ k : ℤ, interSq bp bm x₀ (kahlerTwistASD y₀ k) =
        interSq bp bm x₀ y₀ - 4 * k * (y₀ 0 - y₀ 1) - 8 * k ^ 2 := by
      intro k; simp only [interSq]; rw [L6 bm hbm y₀ _ (eo k), e0, e1]; ring
    refine ⟨fun k => ?_, fun k₁ k₂ h => ?_, fun k => ?_, hform, fun T => ?_⟩
    · refine (P1 bp bm x₀ _).mpr ⟨hodd.1, fun j hj => ?_⟩
      obtain ⟨m, hm⟩ := hodd.2 j hj
      by_cases h0 : j = 0
      · subst h0; exact ⟨m + k, by rw [e0, hm]; ring⟩
      · by_cases h1 : j = 1
        · subst h1; exact ⟨m - k, by rw [e1, hm]; ring⟩
        · exact ⟨m, by rw [eo k j h0 h1, hm]⟩
    · have h0 := congrFun h 0
      rw [e0, e0] at h0
      linarith
    · simp only [kahlerPairingEqualArea, if_pos hbm]
      rw [L5 bm hbm ωm y₀ _ (eo k), e0, e1]
      ring
    · refine ⟨|y₀ 0 - y₀ 1| + |interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T| + 1, ?_⟩
      rw [swVirtDim4, hform]
      have h1 : 0 ≤ (y₀ 0 - y₀ 1 + |y₀ 0 - y₀ 1|) *
          (|y₀ 0 - y₀ 1| + |interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T| + 1) :=
        mul_nonneg (by linarith [neg_abs_le (y₀ 0 - y₀ 1)]) (by positivity)
      have h2 : 0 ≤ (|y₀ 0 - y₀ 1| + |interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T|) *
          (|interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T| + 1) :=
        mul_nonneg (by positivity) (by positivity)
      have h3 := le_abs_self (interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T)
      have h5 := abs_nonneg (interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T)
      have h4 := sq_nonneg (|y₀ 0 - y₀ 1| + |interSq bp bm x₀ y₀ - (4 + 5 * (bp : ℤ) - (bm : ℤ)) - T| + 1)
      nlinarith
