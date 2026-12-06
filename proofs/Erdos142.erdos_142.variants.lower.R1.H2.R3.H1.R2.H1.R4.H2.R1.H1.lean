import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H1 := by
  intro L q f hq hf
  classical
  by_cases hzero : L.card = 0
  · refine ⟨0, by omega, ?_⟩
    rw [hzero]
    exact Nat.zero_le _
  · have hmpos : 0 < L.card := Nat.pos_of_ne_zero hzero
    let z := (L.card - 1) / q
    have hqpos : 0 < q := by omega
    have hdiv : q * z + (L.card - 1) % q = L.card - 1 := Nat.div_add_mod _ _
    have hqz : q * z < L.card := by omega
    have hmaps : ∀ x ∈ L, f x ∈ Finset.range q := by
      intro x hx
      exact Finset.mem_range.mpr (hf x hx)
    have hb : (Finset.range q).card * z < L.card := by simpa using hqz
    obtain ⟨col, hcol, hbig⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := L) (t := Finset.range q) (f := f) hmaps hb
    have hfib : z + 1 ≤ (L.filter fun x => f x = col).card := Nat.succ_le_of_lt hbig
    refine ⟨col, Finset.mem_range.mp hcol, ?_⟩
    have hmod : (L.card - 1) % q < q := Nat.mod_lt _ hqpos
    calc
      L.card = (L.card - 1) + 1 := by omega
      _ = q * z + (L.card - 1) % q + 1 := by omega
      _ ≤ q * z + q := by omega
      _ = q * (z + 1) := by ring
      _ ≤ q * (L.filter fun x => f x = col).card := Nat.mul_le_mul_left q hfib
