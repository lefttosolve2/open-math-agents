import OMAStatements.S_mo_514107
import Mathlib
open OMA.S_mo_514107

theorem OMA.solution : type_of% @OMA.S_mo_514107.main := by
  intro r q _ _ hq _ hn hc
  classical
  letI := Fintype.ofFinite (generated r q)
  let D := divisorClasses r q
  let n : generated r q := ⟨-1, hn⟩
  let f := (Equiv.mulLeft n).toEmbedding
  have h1 := Finset.card_union_add_card_inter D (D.map f)
  have h2 := Finset.card_le_univ (D ∪ D.map f)
  rw [Finset.card_map] at h1
  rw [Nat.card_eq_fintype_card] at hc
  change Fintype.card (generated r q) < 2 * D.card at hc
  have hp : 0 < (D ∩ D.map f).card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
  obtain ⟨hxd, hxm⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hyd, rfl⟩ := Finset.mem_map.mp hxm
  obtain ⟨a, ha, ea⟩ := (Finset.mem_filter.mp hxd).2
  obtain ⟨b, hb, eb⟩ := (Finset.mem_filter.mp hyd).2
  change (a : ZMod r) = ((-1 : (ZMod r)ˣ) : ZMod r) * (y.val : ZMod r) at ea
  simp only [Units.val_neg, Units.val_one, neg_one_mul] at ea
  rw [← eb] at ea
  have hbd := (Nat.mem_divisors.mp hb).1
  apply Finset.card_pos.mpr
  refine ⟨a * (q / b), Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩⟩
  · rw [pow_two]
    exact mul_dvd_mul (Nat.mem_divisors.mp ha).1 (Nat.div_dvd_of_dvd hbd)
  · rw [Nat.cast_mul, ea, neg_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hbd]