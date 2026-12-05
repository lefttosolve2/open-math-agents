import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R4

-- Proof of Erdos1191.erdos_1191.parts.ii.R4.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos1191.erdos_1191.parts.ii.R4.H1`

Proves that any strictly increasing positive sequence `a : ℕ → ℕ` with distinct positive
differences and polylogarithmic growth `a k ≤ C * (k + 1)^2 * (Nat.log 2 (k + 2))^d` generates
an infinite Sidon set `A = Set.range a` with explicit counting witnesses at every `x ≥ a 0`.
-/

namespace OMA.P_Erdos1191_erdos_1191_parts_ii_R4_H1

open Set Finset

lemma isSidon_range_of_diff {a : ℕ → ℕ} (hmono : StrictMono a)
    (hdiff : ∀ i₁ j₁ i₂ j₂ : ℕ, i₁ < j₁ → i₂ < j₂ →
      a j₁ - a i₁ = a j₂ - a i₂ → i₁ = i₂ ∧ j₁ = j₂) :
    IsSidon (Set.range a) := by
  intro x hx z hz y hy w hw hsum
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨l, rfl⟩ := hw
  rcases lt_trichotomy i k with hik | rfl | hki
  · have hlj : l < j := by
      by_contra hjl
      push_neg at hjl
      have h1 : a i < a k := hmono hik
      have h2 : a j ≤ a l := hmono.monotone hjl
      omega
    have heq : a j - a l = a k - a i := by
      have h1 : a l ≤ a j := (hmono hlj).le
      have h2 : a i ≤ a k := (hmono hik).le
      omega
    have ⟨hli, hjk⟩ := hdiff l j i k hlj hik heq
    right
    exact ⟨congrArg a hli.symm, congrArg a hjk⟩
  · left
    exact ⟨rfl, by omega⟩
  · have hjl : j < l := by
      by_contra hlj
      push_neg at hlj
      have h1 : a k < a i := hmono hki
      have h2 : a l ≤ a j := hmono.monotone hlj
      omega
    have heq : a i - a k = a l - a j := by
      have h1 : a k ≤ a i := (hmono hki).le
      have h2 : a j ≤ a l := (hmono hjl).le
      omega
    have ⟨hkj, hil⟩ := hdiff k i j l hki hjl heq
    right
    exact ⟨congrArg a hil, congrArg a hkj.symm⟩

lemma counting_witness {a : ℕ → ℕ} {d C : ℕ}
    (ha0 : 1 ≤ a 0) (hmono : StrictMono a)
    (hgrow : ∀ k : ℕ, a k ≤ C * (k + 1) ^ 2 * (Nat.log 2 (k + 2)) ^ d)
    (x : ℕ) (hx : a 0 ≤ x) :
    ∃ k : ℕ,
      k + 1 ≤ (Set.range a ∩ Set.Icc 1 x).ncard ∧
      x < C * (k + 2) ^ 2 * (Nat.log 2 (k + 3)) ^ d := by
  have hex : ∃ m : ℕ, x < a m := by
    refine ⟨x + 1, ?_⟩
    have : x + 1 ≤ a (x + 1) := hmono.id_le (x + 1)
    omega
  let m : ℕ := Nat.find hex
  have hm_gt : x < a m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq] at hm_gt
    omega
  let k : ℕ := m - 1
  have hk_succ : k + 1 = m := by omega
  have hsub : (((Finset.range m).image a : Finset ℕ) : Set ℕ) ⊆ Set.range a ∩ Set.Icc 1 x := by
    intro y hy
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨j, hjm, rfl⟩ := hy
    have haj_le : a j ≤ x := not_lt.mp (Nat.find_min hex hjm)
    have haj_ge1 : 1 ≤ a j := ha0.trans (hmono.monotone (Nat.zero_le j))
    exact ⟨⟨j, rfl⟩, haj_ge1, haj_le⟩
  have hcard : m ≤ (Set.range a ∩ Set.Icc 1 x).ncard := by
    calc m = ((Finset.range m).image a).card := by
            rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
      _ = ((((Finset.range m).image a : Finset ℕ) : Set ℕ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (Set.range a ∩ Set.Icc 1 x).ncard :=
            Set.ncard_le_ncard hsub ((Set.finite_Icc 1 x).subset Set.inter_subset_right)
  refine ⟨k, by omega, ?_⟩
  have hgrow_m := hgrow m
  have hm1 : m + 1 = k + 2 := by omega
  have hm2 : m + 2 = k + 3 := by omega
  rw [hm1, hm2] at hgrow_m
  exact lt_of_lt_of_le hm_gt hgrow_m

end OMA.P_Erdos1191_erdos_1191_parts_ii_R4_H1

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R4.H1 := by
  intro a d C _ _ ha0 hmono hdiff hgrow
  exact ⟨Set.infinite_range_of_injective hmono.injective,
    OMA.P_Erdos1191_erdos_1191_parts_ii_R4_H1.isSidon_range_of_diff hmono hdiff,
    OMA.P_Erdos1191_erdos_1191_parts_ii_R4_H1.counting_witness ha0 hmono hgrow⟩
