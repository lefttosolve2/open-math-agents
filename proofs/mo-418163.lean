import OMAStatements.S_mo_418163
import Mathlib

namespace OMA.P418163

open OMA.S_mo_418163

lemma H_small (k n : ℕ) (hn : n ^ 2 < 2 ^ k) : H k n = 0 := by
  unfold H
  rw [Nat.div_eq_of_lt hn]; simp

end OMA.P418163

open OMA.S_mo_418163 in
theorem OMA.solution : type_of% @OMA.S_mo_418163.main := by
  intro k hk
  set N := 2 ^ (2 * k) with hN
  have hk8 : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hNk : 4 ≤ N := by
    have : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h1 : OMA.S_mo_418163.H k 1 = 0 := OMA.P418163.H_small k 1 (by omega)
  have h2 : OMA.S_mo_418163.H k 2 = 0 := OMA.P418163.H_small k 2 (by omega)
  have h0 : OMA.S_mo_418163.H k 0 = 0 := OMA.P418163.H_small k 0 (by simp)
  set S := (Finset.range N).image (OMA.S_mo_418163.H k) with hS
  set A := ((Finset.range N).erase 1).erase 2 with hA
  have hSsub : S ⊆ A.image (OMA.S_mo_418163.H k) := by
    intro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    rw [Finset.mem_image]
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hA]; omega, by rw [hn1, h1, h0]⟩
    by_cases hn2 : n = 2
    · exact ⟨0, by simp [hA]; omega, by rw [hn2, h2, h0]⟩
    exact ⟨n, by simp only [hA, Finset.mem_erase, Finset.mem_range]; exact ⟨hn2, hn1, Finset.mem_range.1 hn⟩, rfl⟩
  have hAcard : A.card = N - 2 := by
    rw [hA, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range]
    · omega
    · simp; omega
    · simp; omega
  have hScard : S.card ≤ N - 2 :=
    (Finset.card_le_card hSsub).trans ((Finset.card_image_le).trans hAcard.le)
  have hSsub2 : S ⊆ Finset.range N := by
    intro y hy
    rw [hS, Finset.mem_image] at hy
    obtain ⟨n, -, rfl⟩ := hy
    simp only [Finset.mem_range]
    exact Nat.mod_lt _ (by positivity)
  have hT : 1 < (Finset.range N \ S).card := by
    rw [Finset.card_sdiff_of_subset hSsub2, Finset.card_range]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hT
  rw [Finset.mem_sdiff, Finset.mem_range] at ha hb
  refine ⟨a, b, ha.1, hb.1, hab, fun n hn => ⟨?_, ?_⟩⟩
  · intro h; exact ha.2 (by rw [hS]; exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, h⟩)
  · intro h; exact hb.2 (by rw [hS]; exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 hn, h⟩)
