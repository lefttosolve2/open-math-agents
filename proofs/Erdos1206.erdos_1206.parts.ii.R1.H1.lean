import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1
import Mathlib

open Filter
open scoped Classical

lemma ncard_Iio_eq_1206 (b : ℕ) : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
  have h : ((Set.univ : Set ℕ) ∩ Set.Iio b) = ((Finset.range b : Finset ℕ) : Set ℕ) := by
    ext y
    simp
  rw [h, Set.ncard_coe_finset, Finset.card_range]

lemma ncard_filter_range_eq_1206 (S : Set ℕ) [DecidablePred (· ∈ S)] (x : ℕ) :
    ((S ∩ Set.univ) ∩ Set.Iio x).ncard = ((Finset.range x).filter (· ∈ S)).card := by
  have h : ((S ∩ Set.univ) ∩ Set.Iio x) =
      (((Finset.range x).filter (· ∈ S) : Finset ℕ) : Set ℕ) := by
    ext y
    simp
    tauto
  rw [h, Set.ncard_coe_finset]

lemma infinite_of_linear_count_1206 (A : Set ℕ) [DecidablePred (· ∈ A)]
    {K N0 : ℕ} (hK : 1 ≤ K)
    (hcount : ∀ N : ℕ, N0 ≤ N → N ≤ K * ((Finset.range N).filter (· ∈ A)).card) :
    A.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro x
  let N := K * (x + 2) + N0
  have hN0 : N0 ≤ N := Nat.le_add_left N0 _
  have hc := hcount N hN0
  have hcnt1 : x + 2 ≤ ((Finset.range N).filter (· ∈ A)).card := by
    have hm : K * (x + 2) ≤ K * ((Finset.range N).filter (· ∈ A)).card :=
      (Nat.le_add_right _ _).trans hc
    exact Nat.le_of_mul_le_mul_left hm hK
  by_contra hnone
  push_neg at hnone
  have hsub : (Finset.range N).filter (· ∈ A) ⊆ Finset.range (x + 1) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hnone y hy.2)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  omega

lemma positive_lowerDensity_of_linear_count_1206 (A : Set ℕ) [DecidablePred (· ∈ A)]
    {K N0 : ℕ} (hK : 1 ≤ K)
    (hcount : ∀ N : ℕ, N0 ≤ N → N ≤ K * ((Finset.range N).filter (· ∈ A)).card) :
    0 < A.lowerDensity := by
  let c : ℝ := 1 / (K + 1)
  have hcpos : 0 < c := by positivity
  have hle : c ≤ A.lowerDensity := by
    rw [Set.lowerDensity]
    refine le_liminf_of_le ⟨1, fun a h => ?_⟩ ?_
    · rw [eventually_map] at h
      have hle : ∀ᶠ n : ℕ in atTop, A.partialDensity Set.univ n ≤ 1 :=
        Eventually.of_forall fun n => Set.partialDensity_le_one A Set.univ n
      obtain ⟨n, hn⟩ := (h.and hle).exists
      exact le_trans hn.1 hn.2
    · filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
      have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hcnt := hcount N hN0
      have hnum : ((A ∩ Set.univ) ∩ Set.Iio N).ncard =
          ((Finset.range N).filter (· ∈ A)).card := ncard_filter_range_eq_1206 A N
      have hden : ((Set.univ : Set ℕ) ∩ Set.Iio N).ncard = N := ncard_Iio_eq_1206 N
      unfold Set.partialDensity
      rw [hnum, hden]
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
      have hKR : (0 : ℝ) < K := by exact_mod_cast hK
      have hcntR : (N : ℝ) ≤ K * (((Finset.range N).filter (· ∈ A)).card : ℝ) := by
        exact_mod_cast hcnt
      rw [le_div_iff₀ hNr, div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity : (0:ℝ) < K + 1)]
      nlinarith
  exact lt_of_lt_of_le hcpos hle

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1.H1 := by
  classical
  rintro ⟨A, hsid, K, N0, hK, hcount⟩
  refine ⟨A, infinite_of_linear_count_1206 A hK hcount,
    positive_lowerDensity_of_linear_count_1206 A hK hcount, ?_⟩
  intro x hx y hy z hz w hw hsum
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨c, hc, rfl⟩ := hz
  obtain ⟨d, hd, rfl⟩ := hw
  rcases hsid a ha c hc b hb d hd hsum with h | h
  · exact Or.inl ⟨congrArg (· ^ 3) h.1, congrArg (· ^ 3) h.2⟩
  · exact Or.inr ⟨congrArg (· ^ 3) h.1, congrArg (· ^ 3) h.2⟩
