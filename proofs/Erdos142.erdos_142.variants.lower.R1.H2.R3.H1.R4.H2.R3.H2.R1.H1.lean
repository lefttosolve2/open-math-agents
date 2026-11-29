import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1
-- Credit: @joffewilliam
-- Translate S so that its least element becomes 1. Among any k consecutive integers one is
-- missing, so each block of length k holds at most k - 1 elements.

open Finset

namespace OMA.ScoutShift

/-- A set without progressions of length `k` misses one of any `k` consecutive integers. -/
lemma gap {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hA : A.IsAPOfLengthFree k) (a : ℕ) :
    ∃ i < k, a + i ∉ A := by
  by_contra hcon
  have h : ∀ i < k, a + i ∈ A := fun i hi => by
    by_contra hn
    exact hcon ⟨i, hi, hn⟩
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  have hcard : ENat.card ((fun i : ℕ => a + i) '' Set.Iio k) = (k : ℕ∞) := by
    have e : (fun i : ℕ => a + i) '' Set.Iio k
        = (((Finset.range k).image fun i => a + i : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_image, Finset.coe_range]
    rw [e]
    simp [Finset.card_image_of_injective _ (add_right_injective a)]
  have hsub : (fun i : ℕ => a + i) '' Set.Iio k ⊆ A := by
    rintro _ ⟨i, hi, rfl⟩
    exact h i hi
  refine hk'.not_ge (hA _ hsub ⟨a, 1, hcard, ?_⟩)
  ext x
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by exact_mod_cast (show i < k from hi), by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, show i < k by exact_mod_cast hi, by simp⟩

lemma apfree_shift {A B : Set ℕ} {k : ℕ∞} {s : ℕ} (hA : A.IsAPOfLengthFree k)
    (h : ∀ j ∈ B, s + j ∈ A) : B.IsAPOfLengthFree k := by
  intro T hT hAP
  obtain ⟨a, d, hcard, hterms⟩ := hAP
  have hinj : Function.Injective (fun j : ℕ => s + j) := add_right_injective s
  have himg : (fun j : ℕ => s + j) '' T = {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < k, (s + a) + n • d = x} := by
    rw [hterms]
    ext x
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, by rw [add_assoc]⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, by rw [add_assoc]⟩
  have hc : ENat.card ((fun j : ℕ => s + j) '' T) = k := by
    rw [← hcard]
    exact ENat.card_congr (Equiv.Set.image _ T hinj).symm
  have hsub : (fun j : ℕ => s + j) '' T ⊆ A := by
    rintro _ ⟨j, hj, rfl⟩
    exact h j (hT hj)
  exact hA _ hsub ⟨s + a, d, hc, himg⟩

lemma blocks {k : ℕ} (hk : 1 < k) (S : Finset ℕ) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ∀ q : ℕ, (S.filter (fun x => x ∈ Finset.Ico 1 (q * k + 1))).card ≤ q * (k - 1) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨i, hi, hmiss⟩ := gap hk hfree (q * k + 1)
    have hmiss' : q * k + 1 + i ∉ S := fun h => hmiss (Finset.mem_coe.2 h)
    have hsucc : (q + 1) * k = q * k + k := by ring
    have hsub : S.filter (fun x => x ∈ Finset.Ico 1 ((q + 1) * k + 1))
        ⊆ S.filter (fun x => x ∈ Finset.Ico 1 (q * k + 1))
          ∪ (Finset.Ico (q * k + 1) (q * k + 1 + k)).erase (q * k + 1 + i) := by
      intro x hx
      obtain ⟨hxS, hx⟩ := Finset.mem_filter.1 hx
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hx
      rcases Nat.lt_or_ge x (q * k + 1) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, Finset.mem_Ico.2 ⟨h1, h⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.2
          ⟨fun e => hmiss' (e ▸ hxS), Finset.mem_Ico.2 ⟨h, by omega⟩⟩)
    have hblock : ((Finset.Ico (q * k + 1) (q * k + 1 + k)).erase (q * k + 1 + i)).card
        = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_Ico.2 ⟨by omega, by omega⟩), Nat.card_Ico]
      omega
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hblock] at h
    have e : (q + 1) * (k - 1) = q * (k - 1) + (k - 1) := by ring
    omega

end OMA.ScoutShift

open OMA.ScoutShift in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1.H1 := by
  intro k N S hk _ hS hfree hpos
  have hne : S.Nonempty := Finset.card_pos.1 hpos
  obtain ⟨m, hm⟩ : ∃ m, m = S.min' hne := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = S.max' hne := ⟨_, rfl⟩
  have hmS : m ∈ S := hm ▸ S.min'_mem hne
  have hMS : M ∈ S := hM ▸ S.max'_mem hne
  have hle : ∀ x ∈ S, m ≤ x ∧ x ≤ M := fun x hx =>
    ⟨hm ▸ S.min'_le x hx, hM ▸ S.le_max' x hx⟩
  have hm1 := Finset.mem_Icc.1 (hS hmS)
  have hM1 := Finset.mem_Icc.1 (hS hMS)
  have hmM := (hle M hMS).1
  refine ⟨m - 1, M - m + 1, by omega, by omega, ?_, ?_⟩
  · intro j hj
    have := Finset.mem_Icc.1 hj
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  intro S'
  have hmem : ∀ j, j ∈ S' ↔ (1 ≤ j ∧ j ≤ M - m + 1) ∧ m - 1 + j ∈ S := by
    intro j
    simp only [S', Finset.mem_filter, Finset.mem_Icc]
  have himg : S'.image (fun j => m - 1 + j) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact ((hmem j).1 hj).2
    · intro hx
      have := hle x hx
      have e : m - 1 + (x - (m - 1)) = x := by omega
      refine Finset.mem_image.2 ⟨x - (m - 1), (hmem _).2 ⟨⟨by omega, by omega⟩, ?_⟩, e⟩
      rw [e]
      exact hx
  have hcard : S'.card = S.card := by
    conv_rhs => rw [← himg]
    exact (Finset.card_image_of_injective _ (add_right_injective (m - 1))).symm
  have hfree' : (S' : Set ℕ).IsAPOfLengthFree k :=
    apfree_shift (s := m - 1) hfree (fun j hj => Finset.mem_coe.2 ((hmem j).1 hj).2)
  refine ⟨hcard, (hmem 1).2 ⟨⟨le_rfl, by omega⟩, ?_⟩,
    (hmem _).2 ⟨⟨by omega, le_rfl⟩, ?_⟩, hfree', ?_⟩
  · have e : m - 1 + 1 = m := by omega
    rw [e]
    exact hmS
  · have e : m - 1 + (M - m + 1) = M := by omega
    rw [e]
    exact hMS
  · obtain ⟨q, hq⟩ : ∃ q, q = (M - m + 1 + (k - 1)) / k := ⟨_, rfl⟩
    have hk0 : 0 < k := by omega
    have hdm := Nat.div_add_mod (M - m + 1 + (k - 1)) k
    have hmod := Nat.mod_lt (M - m + 1 + (k - 1)) hk0
    rw [← hq] at hdm
    have hqk : q * k = k * q := Nat.mul_comm _ _
    have hcover : S'.filter (fun x => x ∈ Finset.Ico 1 (q * k + 1)) = S' := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      have := ((hmem x).1 hx).1
      exact Finset.mem_Ico.2 ⟨this.1, by omega⟩
    have hb := blocks (by omega : 1 < k) S' hfree' q
    rw [hcover] at hb
    have hup : k * q ≤ M - m + 1 + k - 1 := by omega
    calc k * S'.card ≤ k * (q * (k - 1)) := Nat.mul_le_mul_left _ hb
      _ = (k - 1) * (k * q) := by ring
      _ ≤ (k - 1) * (M - m + 1 + k - 1) := Nat.mul_le_mul_left _ hup
