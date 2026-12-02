import OMAReductions.R_Erdos951_erdos_951_R1_H2_R1

open Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos951_erdos_951_R1_H2_R1.H1 := by
  intro h a ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h a ha)
  apply eventually_atTop.2
  refine ⟨(N : ℝ), ?_⟩
  intro x hx
  have hfloor : N ≤ ⌊x⌋₊ := Nat.le_floor hx
  obtain ⟨f, hf, hinj⟩ := hN _ hfloor
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  let P := Nat.primesLE ⌊x⌋₊
  calc
    _ ≤ (P : Set ℕ).ncard := Set.ncard_le_ncard_of_injOn f
      (fun i hi => hf i ((show a i ≤ x from hi).trans_lt hlt))
      (hinj.mono (fun i hi => (show a i ≤ x from hi).trans_lt hlt)) P.finite_toSet
    _ = _ := by simpa [P] using Nat.primesLE_card_eq_primeCounting ⌊x⌋₊
