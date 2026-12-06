import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q hpFact g hg hfree
  classical
  have hpprime : p.Prime := Fact.out
  have hone : (1 : ZMod p) ≠ 0 := by
    intro hz
    have hzcast : ((1 : ℕ) : ZMod p) = 0 := by simpa using hz
    have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp hzcast
    have hp1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    have hp2 : 2 ≤ p := hpprime.two_le
    omega
  have hq2 : 2 ≤ q := by
    by_cases hq0 : q = 0
    · subst q
      have hbad := hg 0
      omega
    by_cases hq1 : q = 1
    · subst q
      exfalso
      apply hfree
      refine ⟨0, 1, hone, ?_⟩
      intro i hi
      have h0 : g 0 = 0 := by
        have := hg 0
        omega
      have hx : g ((0 : ZMod p) + (i : ZMod p) * (1 : ZMod p)) = 0 := by
        have := hg ((0 : ZMod p) + (i : ZMod p) * (1 : ZMod p))
        omega
      rw [hx, h0]
    omega
  refine ⟨hq2, ?_⟩
  let L : Finset (ZMod p) := Finset.univ
  have hmpos : 0 < L.card := by
    rw [Finset.card_univ, ZMod.card]
    exact hpprime.pos
  let z := (L.card - 1) / q
  have hqpos : 0 < q := by omega
  have hdiv : q * z + (L.card - 1) % q = L.card - 1 := Nat.div_add_mod _ _
  have hqz : q * z < L.card := by omega
  have hmaps : ∀ x ∈ L, g x ∈ Finset.range q := by
    intro x hx
    exact Finset.mem_range.mpr (hg x)
  have hb : (Finset.range q).card * z < L.card := by simpa using hqz
  obtain ⟨col, hcol, hbig⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := L) (t := Finset.range q) (f := g) hmaps hb
  have hfib : z + 1 ≤ (L.filter fun x => g x = col).card := Nat.succ_le_of_lt hbig
  refine ⟨col, Finset.mem_range.mp hcol, ?_⟩
  have hmod : (L.card - 1) % q < q := Nat.mod_lt _ hqpos
  calc
    p = L.card := by
      rw [Finset.card_univ, ZMod.card]
    _ = (L.card - 1) + 1 := by omega
    _ = q * z + (L.card - 1) % q + 1 := by omega
    _ ≤ q * z + q := by omega
    _ = q * (z + 1) := by ring
    _ ≤ q * (L.filter fun x => g x = col).card := Nat.mul_le_mul_left q hfib
