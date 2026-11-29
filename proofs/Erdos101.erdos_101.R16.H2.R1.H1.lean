import OMAReductions.R_Erdos101_erdos_101_R16_H2_R1
import Mathlib
namespace OMAProof84405H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R16_H2_R1.H1 := by
  intro α β hα hβ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = α ^ 2 * β ^ 2 / 3 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  refine ⟨ρ, hρpos, ⌈1 / ρ⌉₊ + 1, ?_⟩
  intro S H hN hHS hH adj hadj
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hN hH hadj ⊢
  have hnR : ((⌈1 / ρ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
  push_cast at hnR
  have hceil : 1 / ρ ≤ (⌈1 / ρ⌉₊ : ℝ) := Nat.le_ceil _
  have hnpos : (0 : ℝ) < n := by linarith [show (0 : ℝ) ≤ ⌈1 / ρ⌉₊ from Nat.cast_nonneg _, show 0 < 1 / ρ by positivity]
  have hρn : 1 ≤ ρ * n := by
    have : 1 / ρ ≤ n := by linarith
    rwa [div_le_iff₀ hρpos, mul_comm] at this
  -- degrees
  let d : ℝ² → ℕ := fun x => (H.filter (fun b => x ∈ adj b)).card
  have hadjS : ∀ b ∈ H, S.filter (fun x => x ∈ adj b) = adj b := by
    intro b hb
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(hadj b hb).1 h, h⟩⟩
  have hid1 : ∑ b ∈ H, (adj b).card = ∑ x ∈ S, d x := by
    calc ∑ b ∈ H, (adj b).card
        = ∑ b ∈ H, ∑ x ∈ S, (if x ∈ adj b then 1 else 0) := by
          apply Finset.sum_congr rfl; intro b hb
          rw [← Finset.card_filter, hadjS b hb]
      _ = ∑ x ∈ S, ∑ b ∈ H, (if x ∈ adj b then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ S, d x := by
          apply Finset.sum_congr rfl; intro x _
          rw [← Finset.card_filter]
  have hid2 : ∑ p ∈ H ×ˢ H, (adj p.1 ∩ adj p.2).card = ∑ x ∈ S, d x ^ 2 := by
    calc ∑ p ∈ H ×ˢ H, (adj p.1 ∩ adj p.2).card
        = ∑ p ∈ H ×ˢ H, ∑ x ∈ S, ((if x ∈ adj p.1 then 1 else 0) * (if x ∈ adj p.2 then 1 else 0)) := by
          apply Finset.sum_congr rfl; intro p hp
          obtain ⟨hp1, -⟩ := Finset.mem_product.mp hp
          simp_rw [ite_zero_mul_ite_zero, mul_one]
          rw [← Finset.card_filter]
          congr 1
          ext x; simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun h => ⟨(hadj p.1 hp1).1 h.1, h⟩, fun h => h.2⟩
      _ = ∑ x ∈ S, ∑ p ∈ H ×ˢ H, ((if x ∈ adj p.1 then 1 else 0) * (if x ∈ adj p.2 then 1 else 0)) :=
          Finset.sum_comm
      _ = ∑ x ∈ S, d x ^ 2 := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_product, sq]
          simp only [d, Finset.card_filter, Finset.sum_mul_sum]
  -- real-valued bounds
  set Dsum : ℝ := ((∑ x ∈ S, d x : ℕ) : ℝ) with hDsum
  set Q : ℝ := ((∑ x ∈ S, d x ^ 2 : ℕ) : ℝ) with hQ
  have hHn : (H.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast Finset.card_le_card hHS
  have hD : α * β * (n : ℝ) ^ 2 ≤ Dsum := by
    rw [hDsum, ← hid1]
    push_cast
    have h1 : ∑ b ∈ H, (α * (n : ℝ)) ≤ ∑ b ∈ H, ((adj b).card : ℝ) :=
      Finset.sum_le_sum (fun b hb => (hadj b hb).2)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hH (by positivity : 0 ≤ α * (n : ℝ))
    nlinarith
  have hCS : Dsum ^ 2 ≤ n * Q := by
    have := sq_sum_le_card_mul_sum_sq (s := S) (f := d)
    rw [hDsum, hQ, hn]
    exact_mod_cast this
  have hQ1 : 3 * ρ * (n : ℝ) ^ 3 ≤ Q := by
    have h0 : 0 ≤ α * β * (n : ℝ) ^ 2 := by positivity
    have h1 : (α * β * (n : ℝ) ^ 2) ^ 2 ≤ Dsum ^ 2 := pow_le_pow_left₀ h0 hD 2
    have h2 : (n : ℝ) * (3 * ρ * (n : ℝ) ^ 3) ≤ n * Q := by
      rw [hρ]; nlinarith
    exact le_of_mul_le_mul_left h2 hnpos
  -- split the pair sum
  let good : ℝ² × ℝ² → Prop := fun p => p.1 ≠ p.2 ∧ ρ * (n : ℝ) ≤ ((adj p.1 ∩ adj p.2).card : ℝ)
  let F : ℝ² × ℝ² → ℝ := fun p => ((adj p.1 ∩ adj p.2).card : ℝ)
  have hFle : ∀ p ∈ H ×ˢ H, F p ≤ n := by
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_product.mp hp
    have : (adj p.1 ∩ adj p.2).card ≤ n := by
      rw [hn]; exact Finset.card_le_card (Finset.inter_subset_left.trans (hadj p.1 hp1).1)
    show ((adj p.1 ∩ adj p.2).card : ℝ) ≤ n
    exact_mod_cast this
  have hQF : Q = ∑ p ∈ H ×ˢ H, F p := by
    rw [hQ, ← hid2]; push_cast; rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not (H ×ˢ H) good F
  have hgood : ∑ p ∈ (H ×ˢ H).filter good, F p ≤ ((H ×ˢ H).filter good).card * n := by
    have := Finset.sum_le_card_nsmul ((H ×ˢ H).filter good) F n
      (fun p hp => hFle p (Finset.mem_filter.mp hp).1)
    rwa [nsmul_eq_mul] at this
  have hbad : ∑ p ∈ (H ×ˢ H).filter (fun p => ¬ good p), F p ≤
      ∑ p ∈ H ×ˢ H, (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) := by
    calc ∑ p ∈ (H ×ˢ H).filter (fun p => ¬ good p), F p
        ≤ ∑ p ∈ (H ×ˢ H).filter (fun p => ¬ good p), (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpH, hpg⟩ := Finset.mem_filter.mp hp
          by_cases he : p.1 = p.2
          · rw [if_pos he]; have := hFle p hpH; nlinarith
          · rw [if_neg he]
            have : ¬ (ρ * (n : ℝ) ≤ F p) := fun h => hpg ⟨he, h⟩
            linarith
      _ ≤ ∑ p ∈ H ×ˢ H, (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          have : 0 ≤ (if p.1 = p.2 then (n : ℝ) else 0) := by split_ifs <;> linarith
          positivity
  have hdiag : ∑ p ∈ H ×ˢ H, (ρ * n + (if p.1 = p.2 then (n : ℝ) else 0)) =
      (H.card : ℝ) ^ 2 * (ρ * n) + H.card * n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
      Finset.sum_product]
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    push_cast; ring
  set G : ℝ := (((H ×ˢ H).filter good).card : ℝ) with hG
  have hQ2 : Q ≤ G * n + ρ * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 := by
    have hh2 : (H.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hHn 2
    have e1 : (H.card : ℝ) ^ 2 * (ρ * n) ≤ (n : ℝ) ^ 2 * (ρ * n) :=
      mul_le_mul_of_nonneg_right hh2 (by positivity)
    have e2 : (H.card : ℝ) * n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_right hHn hnpos.le
    rw [hQF, ← hsplit]
    nlinarith
  have hfin : (n : ℝ) * (ρ * (n : ℝ) ^ 2) ≤ n * G := by
    have : (n : ℝ) ^ 2 ≤ ρ * (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  exact le_of_mul_le_mul_left hfin hnpos

end OMAProof84405H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R1.H1 := OMAProof84405H1.main
