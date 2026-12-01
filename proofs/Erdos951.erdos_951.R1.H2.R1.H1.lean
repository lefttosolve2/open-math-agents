import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos951.erdos_951.R1.H2.R1.H1`
-/

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R1_H2_R1.H1 := by
  intro hMatch a ha
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hMatch a ha)
  refine Filter.eventually_atTop.mpr ⟨(N₀ : ℝ), fun x hx => ?_⟩
  let N : ℕ := ⌊x⌋₊
  obtain ⟨f, hmem, hinj⟩ := hN₀ N (Nat.le_floor hx)
  have hsub : {i : ℕ | a i ≤ x} ⊆ {i : ℕ | a i < (N : ℝ) + 1} :=
    fun _ hi => hi.trans_lt (Nat.lt_floor_add_one x)
  calc
    {i : ℕ | a i ≤ x}.ncard
      ≤ (Nat.primesLE N : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn f
          (fun i hi => Finset.mem_coe.mpr (hmem i (hsub hi)))
          (hinj.mono hsub)
          (Nat.primesLE N).finite_toSet
    _ = (Nat.primesLE N).card := Set.ncard_coe_finset (Nat.primesLE N)
    _ = Nat.primeCounting N := Nat.primesLE_card_eq_primeCounting N
