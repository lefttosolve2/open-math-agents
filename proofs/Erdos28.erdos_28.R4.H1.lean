import OMAReductions.R_Erdos28_erdos_28_R4
import Mathlib

/-!
# Proof of Erdos28.erdos_28.R4.H1

Proves the exact-basis normalization and Dirac–Newman generating-function identity
for `Erdos28.erdos_28.R4`:
1. Given an asymptotic basis `A : Set ℕ` with `(A + A)ᶜ.Finite` and `∀ n, sumRep A n ≤ M`,
   let `F = (A + A)ᶜ.toFinset` and set `B = (insert 0 F : Set ℕ) ∪ A`.
   - Every `n : ℕ` lies either in `A + A` (so `1 ≤ sumRep A n ≤ sumRep B n`) or in `F`
     (so `0, n ∈ B` gives `(0, n)` contributing `1 ≤ sumRep B n`).
   - Adding a finite set `G = insert 0 F` increases `sumRep` by at most `2 * G.card`
     at every `n`, so `sumRep B n ≤ M + 2 * G.card` for all `n`.
2. For every `x ∈ Set.Ioo (-1 : ℝ) 1`, `‖x‖ = |x| < 1`, so `fun a => ‖1_B(a) * x^a‖`
   is dominated by `|x|^a` (hence summable by `summable_geometric_of_lt_one`).
   By `tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`,
   `(∑' a, 1_B(a) x^a)^2 = ∑' n, (∑ p ∈ antidiagonal n, 1_B(p.1) 1_B(p.2) x^(p.1 + p.2))
                         = ∑' n, (sumRep B n : ℝ) * x^n`.
3. On `(0, 1)`, termwise comparison `1 * x^n ≤ r_B(n) * x^n ≤ K * x^n` with the
   geometric series `∑' n, x^n = (1 - x)⁻¹` yields the two-sided sandwich, and
   evaluating `(∑' a, 1_B(a) (-x)^a)^2 ≥ 0` yields Newman's alternating-sign inequality
   `0 ≤ ∑' n, (-1)^n * r_B(n) * x^n`.
-/

open Filter Set AdditiveCombinatorics Finset
open scoped Classical Pointwise

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R4.H1 := by
  classical
  unfold OMA.R_Erdos28_erdos_28_R4.H1
  intro A M hfin hM
  -- Step 1: Extend `A` by `G = insert 0 (A + A)ᶜ.toFinset` to obtain an exact basis `B`.
  let G : Finset ℕ := insert 0 hfin.toFinset
  let B : Set ℕ := (G : Set ℕ) ∪ A
  let K : ℕ := M + 2 * G.card
  have hsumRep_mono : ∀ {X Y : Set ℕ}, X ⊆ Y → ∀ n : ℕ, sumRep X n ≤ sumRep Y n := by
    intro X Y hXY n
    simp only [sumRep_def]
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hXY hp.2.1, hXY hp.2.2⟩
  have hsumRep_insert : ∀ (X : Set ℕ) (a n : ℕ), sumRep (insert a X) n ≤ sumRep X n + 2 := by
    intro X a n
    simp only [sumRep_def]
    let S₁ := (_root_.Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ∈ X ∧ p.2 ∈ X)
    let S₂ := (_root_.Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ∈ insert a X ∧ p.2 ∈ insert a X)
    have hsub : S₂ ⊆ S₁ ∪ ({(a, n - a), (n - a, a)} : Finset (ℕ × ℕ)) := by
      intro p hp
      simp only [S₂, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_insert_iff] at hp
      rcases hp with ⟨hsum, h1 | h1, h2 | h2⟩
      · refine Finset.mem_union_right _ ?_
        have hp2 : p.2 = n - a := by omega
        have hpeq : p = (a, n - a) := Prod.ext h1 hp2
        simp [hpeq]
      · refine Finset.mem_union_right _ ?_
        have hp2 : p.2 = n - a := by omega
        have hpeq : p = (a, n - a) := Prod.ext h1 hp2
        simp [hpeq]
      · refine Finset.mem_union_right _ ?_
        have hp1 : p.1 = n - a := by omega
        have hpeq : p = (n - a, a) := Prod.ext hp1 h2
        simp [hpeq]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum, h1, h2⟩)
    have hle : S₂.card ≤ S₁.card + 2 := by
      calc S₂.card ≤ (S₁ ∪ ({(a, n - a), (n - a, a)} : Finset (ℕ × ℕ))).card := Finset.card_le_card hsub
        _ ≤ S₁.card + ({(a, n - a), (n - a, a)} : Finset (ℕ × ℕ)).card := Finset.card_union_le _ _
        _ ≤ S₁.card + 2 := Nat.add_le_add_left Finset.card_le_two _
    convert hle using 1
    congr 1; ext p; simp [S₂]
  have hsumRep_union : ∀ (F : Finset ℕ) (X : Set ℕ) (n : ℕ),
      sumRep ((F : Set ℕ) ∪ X) n ≤ sumRep X n + 2 * F.card := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro X n; simp
    | @insert a s ha ih =>
      intro X n
      rw [Finset.coe_insert, Set.insert_union, Finset.card_insert_of_notMem ha]
      have h1 := hsumRep_insert ((s : Set ℕ) ∪ X) a n
      have h2 := ih X n
      omega
  have hB_bounds : ∀ n : ℕ, 1 ≤ sumRep B n ∧ sumRep B n ≤ K := by
    intro n
    constructor
    · by_cases hn : n ∈ A + A
      · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hn
        simp only [sumRep_def]
        exact Finset.card_pos.mpr ⟨(a, b), by simp [Finset.HasAntidiagonal.mem_antidiagonal, hab, B, ha, hb]⟩
      · have hnG : n ∈ G := Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hn)
        have h0G : 0 ∈ G := Finset.mem_insert_self 0 _
        simp only [sumRep_def]
        exact Finset.card_pos.mpr ⟨(0, n), by simp [Finset.HasAntidiagonal.mem_antidiagonal, B, h0G, hnG]⟩
    · exact (hsumRep_union G A n).trans (by have := hM n; omega)
  -- Step 2: Generating-function identity on `(-1, 1)` via Cauchy product.
  have hgen : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      Summable (fun a : ℕ => @ite ℝ (a ∈ B) (Classical.propDecidable _) (x ^ a) 0) ∧
      Summable (fun n : ℕ => (sumRep B n : ℝ) * x ^ n) ∧
      (∑' a : ℕ, @ite ℝ (a ∈ B) (Classical.propDecidable _) (x ^ a) 0) ^ 2 =
        ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n := by
    intro x hx
    have habs : |x| < 1 := abs_lt.mpr hx
    have hgeom : Summable (fun n : ℕ => |x| ^ n) :=
      summable_geometric_of_lt_one (abs_nonneg x) habs
    let f : ℕ → ℝ := fun a => @ite ℝ (a ∈ B) (Classical.propDecidable _) (x ^ a) 0
    have hf_norm : Summable (fun a : ℕ => ‖f a‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) hgeom
      dsimp only [f]
      split_ifs
      · rw [Real.norm_eq_abs, abs_pow]
      · simp only [norm_zero]; exact pow_nonneg (abs_nonneg x) a
    have hf_sum : Summable f := hf_norm.of_norm
    have hr_norm : Summable (fun n : ℕ => ‖(sumRep B n : ℝ) * x ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left (K : ℝ))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hB_bounds n).2) (pow_nonneg (abs_nonneg x) n)
    have hr_sum : Summable (fun n : ℕ => (sumRep B n : ℝ) * x ^ n) := hr_norm.of_norm
    have hterm : ∀ n : ℕ,
        (∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal n, f p.1 * f p.2) =
          (sumRep B n : ℝ) * x ^ n := by
      intro n
      have hcongr : (∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal n, f p.1 * f p.2) =
          ∑ p ∈ _root_.Finset.HasAntidiagonal.antidiagonal n, if p.1 ∈ B ∧ p.2 ∈ B then x ^ n else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hadd : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        dsimp only [f]
        by_cases h1 : p.1 ∈ B <;> by_cases h2 : p.2 ∈ B
        · simp [h1, h2, ← pow_add, hadd]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      simp only [sumRep_def]
      norm_cast
      congr 1
      ext p
      simp
    have hprod : (∑' a : ℕ, f a) ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * x ^ n := by
      rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hf_norm]
      exact tsum_congr hterm
    exact ⟨hf_sum, hr_sum, hprod⟩
  -- Step 3: Positive-axis sandwich and alternating-sign positivity on `(0, 1)`.
  refine ⟨B, K, hB_bounds, hgen, ?_, ?_⟩
  · intro x hx
    have hgeom : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one hx.1.le hx.2
    have hr_sum := (hgen x ⟨by linarith [hx.1], hx.2⟩).2.1
    constructor
    · rw [← tsum_geometric_of_lt_one hx.1.le hx.2]
      refine Summable.tsum_le_tsum (fun n => ?_) hgeom hr_sum
      have h1 : (1 : ℝ) ≤ (sumRep B n : ℝ) := by exact_mod_cast (hB_bounds n).1
      calc x ^ n = 1 * x ^ n := (one_mul _).symm
        _ ≤ (sumRep B n : ℝ) * x ^ n := mul_le_mul_of_nonneg_right h1 (pow_nonneg hx.1.le n)
    · rw [← tsum_geometric_of_lt_one hx.1.le hx.2, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n => ?_) hr_sum (hgeom.mul_left (K : ℝ))
      have hK : (sumRep B n : ℝ) ≤ (K : ℝ) := by exact_mod_cast (hB_bounds n).2
      exact mul_le_mul_of_nonneg_right hK (pow_nonneg hx.1.le n)
  · intro x hx
    have hneg_mem : -x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hneg_eq := (hgen (-x) hneg_mem).2.2
    have hcongr : (∑' n : ℕ, (sumRep B n : ℝ) * (-x) ^ n) =
        ∑' n : ℕ, ((-1 : ℝ) ^ n * (sumRep B n : ℝ)) * x ^ n := by
      refine tsum_congr fun n => ?_
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    rw [← hcongr, ← hneg_eq]
    exact sq_nonneg _
