import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! An affine density increment and a fixed-density terminal bound for four-term progressions. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R4

open Filter Asymptotics Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R40

/--
Sparse density increment for four terms. For density α, retain the quantity
α (1 + log N)² on an affine restriction which at least doubles the density.
The 1 permits a singleton restriction when the original quantity is at most 1.

For larger values, put p = log (2 / α). Then log log N is at least
p / 2 - O(1). In the amplified patch increment of Quasipolynomial Bounds
for Arithmetic Progressions, the gain in log density is at least c p^ν,
whereas the loss in log log length is O(log p) for the uniform source.
Thus at small enough α the gain pays twice the length loss.
-/
def H1 : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ (N : ℕ) (S : Finset ℕ),
    0 < N → S ⊆ Finset.Icc 1 N → 0 < S.card → (S : Set ℕ).IsAPOfLengthFree 4 →
    let α := (S.card : ℝ) / N
    α ≤ η →
    ∃ a q M : ℕ, 0 < q ∧ 0 < M ∧
      (∀ i < M, a + i * q ∈ Finset.Icc 1 N) ∧
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
      let β := (U.card : ℝ) / M
      2 * α ≤ β ∧ α * (1 + Real.log N) ^ 2 ≤ β * (1 + Real.log M) ^ 2

/-- The finite fixed-density four-term Szemerédi theorem. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ L : ℕ, ∀ N ≥ L, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    η * N ≤ (S.card : ℝ) → ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S

lemma restriction_free {S : Finset ℕ} {a q M : ℕ} (hq : 0 < q)
    (hf : (S : Set ℕ).IsAPOfLengthFree 4) :
    (((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)) : Set ℕ).IsAPOfLengthFree 4 := by
  have hno := (apFree_iff (k := 4) (by decide)).mp hf
  apply (apFree_iff (k := 4) (by decide)).mpr
  rintro ⟨b, d, hd, h⟩
  have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp (h 0 (by decide))).1).1
  simp only [zero_mul, add_zero] at hb
  refine hno ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi => ?_⟩
  have hm := (Finset.mem_filter.mp (h i hi)).2
  rw [show b + i * d - 1 = b - 1 + i * d by omega] at hm
  change a + (b - 1) * q + i * (d * q) ∈ S
  simpa only [add_mul, Nat.add_assoc, Nat.mul_assoc] using hm

lemma restriction_card {S : Finset ℕ} {a q M : ℕ} (hq : 0 < q) :
    ((Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (fun i => a + (i - 1) * q)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi j hj he
    have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
    have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have he' := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he)
    omega

lemma score_bound (hs : H1) (ht : H2) :
    ∃ C : ℝ, ∀ (N : ℕ) (S : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 →
      (S.card : ℝ) / N * (1 + Real.log N) ^ 2 ≤ C := by
  obtain ⟨η, hη, _, step⟩ := hs
  obtain ⟨L, terminal⟩ := ht η hη
  refine ⟨(1 + Real.log (L + 1 : ℕ)) ^ 2, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S hN hS hf
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    by_cases hz : S.card = 0
    · simp [hz, sq_nonneg]
    by_cases hsparse : (S.card : ℝ) / N ≤ η
    · obtain ⟨a, q, M, hq, hM, _, hdouble, hpay⟩ :=
        step N S hN hS (Nat.pos_of_ne_zero hz) hf hsparse
      let U := (Finset.Icc 1 M).filter (fun i => a + (i - 1) * q ∈ S)
      have hsm : (U.card : ℝ) ≤ S.card := by exact_mod_cast restriction_card (S := S) (a := a) (M := M) hq
      have hpos : (0 : ℝ) < (S.card : ℝ) / N := by positivity
      have hshort : M < N := by
        by_contra! hnM
        have hβ : (U.card : ℝ) / M ≤ (S.card : ℝ) / N :=
          div_le_div₀ (by positivity) hsm hn (by exact_mod_cast hnM)
        change 2 * ((S.card : ℝ) / N) ≤ (U.card : ℝ) / M at hdouble
        linarith
      exact hpay.trans (ih M hshort U hM (Finset.filter_subset _ _) (restriction_free hq hf))
    · have hNL : N < L := by
        by_contra! hlarge
        exact (apFree_iff (by decide)).mp hf (terminal N hlarge S hS
          (le_div_iff₀ hn |>.mp (le_of_lt (lt_of_not_ge hsparse))))
      have hc : (S.card : ℝ) / N ≤ 1 := by
        rw [div_le_one hn]
        exact_mod_cast (show S.card ≤ N by simpa using Finset.card_le_card hS)
      have hlog' : Real.log (N : ℝ) ≤ Real.log (L + 1 : ℕ) :=
        Real.log_le_log hn (by exact_mod_cast (show N ≤ L + 1 by omega))
      calc
        _ ≤ 1 * (1 + Real.log N) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ ≤ _ := by rw [one_mul]; gcongr

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H2 := by
  intro hs ht
  obtain ⟨C, hC⟩ := score_bound hs ht
  apply isLittleO_iff.mpr
  intro ε hε
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1 : ℕ),
    hlog.eventually (eventually_ge_atTop (C / ε))] with N hN hlarge
  have hn : (0 : ℝ) < N := by positivity
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (by decide : 1 < 4) N
  have hscore := hC N S (by omega) hS hf
  change C / ε ≤ Real.log (N : ℝ) at hlarge
  have hc := (div_le_iff₀ hε).mp hlarge
  have hsmall : (S.card : ℝ) / N * Real.log N ≤ ε := by
    apply (mul_le_mul_iff_left₀ hl).mp
    calc
      (S.card : ℝ) / N * Real.log N * Real.log N ≤
          (S.card : ℝ) / N * (1 + Real.log N) ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ C := hscore
      _ ≤ ε * Real.log N := by linarith
  change ‖(r 4 N : ℝ)‖ ≤ ε * ‖(N : ℝ) / Real.log N‖
  rw [he, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = ((S.card : ℝ) / N * Real.log N) * N := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall hn.le

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R4
