import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1
import Mathlib

/-!
# Integer prime matchings bound Beurling prime counting at real cutoffs

Given an injective map `f` from `{i | a i < N + 1}` into `Nat.primesLE N` for all sufficiently
large `N`, setting `N = ⌊x⌋₊` for large `x : ℝ` gives `{i | a i ≤ x} ⊆ {i | a i < N + 1}`,
whence `{i | a i ≤ x}.ncard ≤ (Nat.primesLE N).card = π ⌊x⌋₊`.
-/

open Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R1_H2_R1.H1 := by
  intro hmatch a ha
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hmatch a ha)
  filter_upwards [eventually_ge_atTop (N₀ : ℝ)] with x hx
  have hfl : N₀ ≤ ⌊x⌋₊ := Nat.le_floor hx
  obtain ⟨f, hf_mem, hf_inj⟩ := hN₀ ⌊x⌋₊ hfl
  have hsub : {i : ℕ | a i ≤ x} ⊆ {i : ℕ | a i < (⌊x⌋₊ : ℝ) + 1} := fun i hi =>
    lt_of_le_of_lt hi (Nat.lt_floor_add_one x)
  have hcard_le : {i : ℕ | a i ≤ x}.ncard ≤ ((Nat.primesLE ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard :=
    Set.ncard_le_ncard_of_injOn f (fun i hi => hf_mem i (hsub hi)) (hf_inj.mono hsub)
      (Finset.finite_toSet _)
  have hprimes : ((Nat.primesLE ⌊x⌋₊ : Finset ℕ) : Set ℕ).ncard = π ⌊x⌋₊ := by
    rw [Set.ncard_coe_finset]
    exact Nat.primesLE_card_eq_primeCounting ⌊x⌋₊
  exact hprimes ▸ hcard_le
