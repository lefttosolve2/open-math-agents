import OMAReductions.R_Erdos1020_erdos_1020_R2_H1_R2

-- Credit: @jaredsaintaubin
/-!
# Uniform clique stability

The estimate holds for all ranks and matching sizes. It uses no prior
instance of the matching conjecture. First we bound the least degree
of a shifted family on a perfect host in terms of the missing fraction.
We then restrict away from a puncture and keep a smaller dense clique
by dropping a least degree point. Where this fails, association bounds
the conditional contribution of all shorter traces on average.
The last step uses a centered disjointness estimate with changed weights.

The ambient shifting and partition results come from @aptimass's R2
reduction, which credits @Mapika for its permutation argument. The
density and spectral estimates are shared with our star stability proof.
-/

namespace Erdos1020.CompletedResiduals.Kneser

open Finset

/-- The unnormalized disjoint-set operator takes a containment indicator
to a constant multiple of an avoidance indicator. -/
theorem neighbors_containing {α : Type*} [DecidableEq α]
    (B X T : Finset α) (r : ℕ) (inside : X ⊆ B) (test : T ⊆ B) (small : T.card ≤ r) :
    (((B \ X).powersetCard r).filter (T ⊆ ·)).card =
      if Disjoint T X then (B.card-X.card-T.card).choose (r-T.card) else 0 := by
  classical
  by_cases dis : Disjoint T X
  · rw [if_pos dis]
    have sub : T ⊆ B \ X := fun x hx => mem_sdiff.mpr ⟨test hx,fun h => disjoint_left.mp dis hx h⟩
    rw [card_filter_powersetCard_subset T _ r sub small, card_sdiff_of_subset inside]
  · rw [if_neg dis,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro Y hy
    obtain ⟨hY,hT⟩ := mem_filter.mp hy
    exact dis (disjoint_left.mpr fun x hx hX =>
      (mem_sdiff.mp ((mem_powersetCard.mp hY).1 (hT hx))).2 hX)

/-- Inclusion-exclusion expands an avoidance indicator in containment indicators. -/
theorem avoidance {α R : Type*} [DecidableEq α] [CommRing R] (T X : Finset α) :
    (if Disjoint T X then (1:R) else 0) =
      ∑ D ∈ T.powerset, if D ⊆ X then (-1 : R)^D.card else 0 := by
  classical
  have keep : T.powerset.filter (· ⊆ X) = (T ∩ X).powerset := by
    ext D
    simp only [mem_filter,mem_powerset,Finset.subset_inter_iff]
  rw [← sum_filter,keep]
  by_cases h : Disjoint T X
  · simp [h,disjoint_iff_inter_eq_empty.mp h]
  · have ne : T ∩ X ≠ ∅ := fun e => h (disjoint_iff_inter_eq_empty.mpr e)
    rw [if_neg h]
    have expanded := Finset.prod_add (fun _ : α => (-1:R)) (fun _ => (1:R)) (T ∩ X)
    simpa [ne] using expanded

end Erdos1020.CompletedResiduals.Kneser

namespace Erdos1020.Neon.StarSpectralLean

open Finset Matrix
open Erdos1020.CompletedResiduals.Kneser (neighbors_containing avoidance)

section RationalDefs

variable {α : Type*} [DecidableEq α]

/-- Uniform expectation over `m`-subsets of `Y`. -/
def expect (Y : Finset α) (m : ℕ) (f : Finset α → ℚ) : ℚ :=
  (∑ T ∈ Y.powersetCard m, f T) / (Y.card.choose m : ℚ)

/-- Normalized bipartite disjointness operator from `k`-subsets to `r`-subsets of `Y`. -/
def bipartiteOp (Y : Finset α) (k r : ℕ) (f : Finset α → ℚ) (E : Finset α) : ℚ :=
  (∑ T ∈ Y.powersetCard k, if Disjoint E T then f T else 0) / ((Y.card - r).choose k : ℚ)

/-- Level-1 Fourier coefficient `a_i` of `f` on `k`-subsets of `Y`. -/
def level1Coeff (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) (i : α) : ℚ :=
  ((∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) -
    (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T)) /
  ((Y.card - 2).choose (k - 1) : ℚ)

/-- Exact Johnson level-1 projection `f^{=1}(T) = ∑_{i ∈ T} a_i`. -/
def proj1 (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) (T : Finset α) : ℚ :=
  ∑ i ∈ T, level1Coeff Y k f i

/-- Higher-level component `f^{≥2}(T) = f(T) - E[f] - f^{=1}(T)`. -/
def projGe2 (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) (T : Finset α) : ℚ :=
  f T - expect Y k f - proj1 Y k f T

/-- First squared singular value of the bipartite disjointness operator `B`. -/
def sigma1Sq (y k r : ℕ) : ℚ :=
  ((r * k : ℕ) : ℚ) / (((y - r) * (y - k) : ℕ) : ℚ)

/-- Second squared singular value of the bipartite disjointness operator `B`. -/
def sigma2Sq (y k r : ℕ) : ℚ :=
  ((r * (r - 1) * k * (k - 1) : ℕ) : ℚ) /
    (((y - r) * (y - r - 1) * (y - k) * (y - k - 1) : ℕ) : ℚ)

lemma sigma1Sq_nonneg (y k r : ℕ) : 0 ≤ sigma1Sq y k r := by
  unfold sigma1Sq; positivity

lemma sigma2Sq_nonneg (y k r : ℕ) : 0 ≤ sigma2Sq y k r := by
  unfold sigma2Sq; positivity

lemma sigma2Sq_div_sigma1Sq (y k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hy : k + r + 1 ≤ y) :
    sigma2Sq y k r = sigma1Sq y k r *
      (((r - 1) * (k - 1) : ℕ) : ℚ) / (((y - r - 1) * (y - k - 1) : ℕ) : ℚ) := by
  unfold sigma1Sq sigma2Sq
  have h1 : ((y - r : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - r ≠ 0 by omega)
  have h2 : ((y - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - k ≠ 0 by omega)
  have h3 : ((y - r - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - r - 1 ≠ 0 by omega)
  have h4 : ((y - k - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show y - k - 1 ≠ 0 by omega)
  push_cast
  field_simp [h1, h2, h3, h4]

end RationalDefs

section CombinatorialHelpers

variable {α : Type*} [DecidableEq α]

lemma choose_sub_le_choose (n m d : ℕ) (hd : d ≤ m) (hm : m ≤ n) :
    (n - d).choose (m - d) ≤ n.choose m := by
  induction d generalizing n m with
  | zero => simp
  | succ d ih =>
    have h1 : (n - (d + 1)).choose (m - (d + 1)) ≤ (n - d).choose (m - d) := by
      have hnd : n - d = (n - (d + 1)) + 1 := by omega
      have hmd : m - d = (m - (d + 1)) + 1 := by omega
      rw [hnd, hmd, Nat.choose_succ_succ]
      omega
    exact h1.trans (ih n m (by omega) hm)

lemma choose_mul_choose_comm (y k r : ℕ) (h : k + r ≤ y) :
    y.choose k * (y - k).choose r = y.choose r * (y - r).choose k := by
  have h1 := Nat.choose_mul (n := y) (k := y - r) (s := k) (by omega)
  rw [Nat.choose_symm (by omega : r ≤ y)] at h1
  have h2 : y - k - (y - r - k) = r := by omega
  rw [← Nat.choose_symm (n := y - k) (k := y - r - k) (by omega), h2] at h1
  exact h1.symm

lemma choose_pred_eq_mul_div {R : Type*} [Field R] [CharZero R]
    (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) :
    ((a - 1).choose (b - 1) : R) / (a.choose b : R) = (b : R) / (a : R) := by
  have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at h
  have hR : (a : R) * ((a - 1).choose (b - 1) : R) = (a.choose b : R) * (b : R) := by
    exact_mod_cast h
  have ha : (a : R) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hc : (a.choose b : R) ≠ 0 := by exact_mod_cast (Nat.choose_pos hab).ne'
  rw [div_eq_div_iff hc ha]
  linear_combination hR

lemma choose_pred2_eq_mul_div {R : Type*} [Field R] [CharZero R]
    (a b : ℕ) (hb : 2 ≤ b) (hab : b ≤ a) :
    ((a - 2).choose (b - 2) : R) / (a.choose b : R) =
      ((b * (b - 1) : ℕ) : R) / ((a * (a - 1) : ℕ) : R) := by
  have h1 := choose_pred_eq_mul_div (R := R) a b (by omega) hab
  have h2 := choose_pred_eq_mul_div (R := R) (a - 1) (b - 1) (by omega) (by omega)
  rw [show a - 1 - 1 = a - 2 by omega, show b - 1 - 1 = b - 2 by omega] at h2
  have hc1 : ((a - 1).choose (b - 1) : R) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b - 1 ≤ a - 1)).ne'
  calc ((a - 2).choose (b - 2) : R) / (a.choose b : R)
      = (((a - 2).choose (b - 2) : R) / ((a - 1).choose (b - 1) : R)) *
          (((a - 1).choose (b - 1) : R) / (a.choose b : R)) := by
        field_simp [hc1]
    _ = ((b - 1 : ℕ) : R) / ((a - 1 : ℕ) : R) * ((b : R) / (a : R)) := by rw [h2, h1]
    _ = ((b * (b - 1) : ℕ) : R) / ((a * (a - 1) : ℕ) : R) := by push_cast; ring

lemma card_filter_mem_powersetCard (Y : Finset α) (k : ℕ) (i : α) (hi : i ∈ Y) (hk : 1 ≤ k) :
    ((Y.powersetCard k).filter (i ∈ ·)).card = (Y.card - 1).choose (k - 1) := by
  have h := Finset.card_filter_powersetCard_subset ({i} : Finset α) Y k
    (singleton_subset_iff.mpr hi) (by simpa using hk)
  simpa using h

lemma card_filter_mem_pair_powersetCard (Y : Finset α) (k : ℕ) (i j : α)
    (hi : i ∈ Y) (hj : j ∈ Y) (hne : i ≠ j) :
    ((Y.powersetCard k).filter (fun T => i ∈ T ∧ j ∈ T)).card =
      if k < 2 then 0 else (Y.card - 2).choose (k - 2) := by
  split_ifs with hk
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTc, hiT, hjT⟩ := mem_filter.mp hT
    have hcard := (mem_powersetCard.mp hTc).2
    have hsub : ({i, j} : Finset α) ⊆ T := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hiT
      · rwa [mem_singleton.mp hx]
    have h2 : 2 ≤ T.card := by
      calc 2 = ({i, j} : Finset α).card := (card_pair hne).symm
        _ ≤ T.card := card_le_card hsub
    omega
  · have h := Finset.card_filter_powersetCard_subset ({i, j} : Finset α) Y k
      (by intro x hx; rcases mem_insert.mp hx with rfl | hx
          · exact hi
          · rwa [mem_singleton.mp hx])
      (by rw [card_pair hne]; omega)
    rw [card_pair hne] at h
    convert h using 2
    ext T
    simp only [mem_filter, insert_subset_iff, singleton_subset_iff]

lemma sum_mem_linear {R : Type*} [CommRing R] (Y : Finset α) (k : ℕ)
    (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (a : α → R) (hsum : ∑ j ∈ Y, a j = 0) (i : α) (hi : i ∈ Y) :
    (∑ T ∈ Y.powersetCard k, if i ∈ T then ∑ j ∈ T, a j else 0) =
      ((Y.card - 2).choose (k - 1) : R) * a i := by
  have step1 : (∑ T ∈ Y.powersetCard k, if i ∈ T then ∑ j ∈ T, a j else 0) =
      ∑ j ∈ Y, a j * (((Y.powersetCard k).filter (fun T => i ∈ T ∧ j ∈ T)).card : R) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, if i ∈ T then ∑ j ∈ T, a j else 0) =
        ∑ T ∈ Y.powersetCard k, ∑ j ∈ Y, if i ∈ T ∧ j ∈ T then a j else 0 := by
      apply sum_congr rfl
      intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      by_cases hiT : i ∈ T
      · simp only [hiT, true_and, if_true]
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
      · simp [hiT]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [step1]
  rw [← add_sum_erase Y _ hi]
  have hdiag : ((Y.powersetCard k).filter (fun T => i ∈ T ∧ i ∈ T)).card =
      (Y.card - 1).choose (k - 1) := by
    have : (Y.powersetCard k).filter (fun T => i ∈ T ∧ i ∈ T) =
        (Y.powersetCard k).filter (i ∈ ·) := by ext T; simp
    rw [this, card_filter_mem_powersetCard Y k i hi hk]
  rw [hdiag]
  let off : ℕ := if k < 2 then 0 else (Y.card - 2).choose (k - 2)
  have hoff : ∑ j ∈ Y.erase i, a j * (((Y.powersetCard k).filter (fun T => i ∈ T ∧ j ∈ T)).card : R) =
      (off : R) * ∑ j ∈ Y.erase i, a j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hne : i ≠ j := (mem_erase.mp hj).1.symm
    have hjY : j ∈ Y := (mem_erase.mp hj).2
    rw [card_filter_mem_pair_powersetCard Y k i j hi hjY hne]
    dsimp [off]
    ring
  rw [hoff]
  have herase : ∑ j ∈ Y.erase i, a j = -a i := by
    have h := add_sum_erase Y a hi
    rw [hsum] at h
    linear_combination h
  rw [herase]
  have hpascal : ((Y.card - 1).choose (k - 1) : R) - (off : R) =
      ((Y.card - 2).choose (k - 1) : R) := by
    dsimp [off]
    split_ifs with hk2
    · have hk1 : k = 1 := by omega
      subst hk1; simp
    · have hnat : (Y.card - 1).choose (k - 1) =
          (Y.card - 2).choose (k - 2) + (Y.card - 2).choose (k - 1) := by
        have h1 : Y.card - 1 = (Y.card - 2) + 1 := by omega
        have h2 : k - 1 = (k - 2) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ]
      have hR : ((Y.card - 1).choose (k - 1) : R) =
          ((Y.card - 2).choose (k - 2) : R) + ((Y.card - 2).choose (k - 1) : R) := by
        rw [← Nat.cast_add, hnat]
      linear_combination hR
  linear_combination a i * hpascal

lemma sum_linear_eq_zero {R : Type*} [CommRing R] (Y : Finset α) (k : ℕ)
    (hk : 1 ≤ k) (a : α → R) (hsum : ∑ i ∈ Y, a i = 0) :
    (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) = 0 := by
  have step : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) =
      ∑ i ∈ Y, a i * (((Y.powersetCard k).filter (i ∈ ·)).card : R) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, if i ∈ T then a i else 0 := by
      apply sum_congr rfl
      intro T hT
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hT).1]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [step]
  have hconst : ∑ i ∈ Y, a i * (((Y.powersetCard k).filter (i ∈ ·)).card : R) =
      ((Y.card - 1).choose (k - 1) : R) * ∑ i ∈ Y, a i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [card_filter_mem_powersetCard Y k i hi hk, mul_comm]
  rw [hconst, hsum, mul_zero]

end CombinatorialHelpers

section ProjectionProps

variable {α : Type*} [DecidableEq α]

lemma sum_degSum (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) :
    (∑ i ∈ Y, ∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) =
      (k : ℚ) * ∑ T ∈ Y.powersetCard k, f T := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro T hT
  have hTY := (mem_powersetCard.mp hT).1
  have hTc := (mem_powersetCard.mp hT).2
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY, sum_const, nsmul_eq_mul, hTc]

lemma sum_level1Coeff_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ i ∈ Y, level1Coeff Y k f i = 0 := by
  unfold level1Coeff
  rw [← sum_div, sum_sub_distrib, sum_degSum, sum_const, nsmul_eq_mul]
  have hy0 : (Y.card : ℚ) ≠ 0 := by exact_mod_cast (show Y.card ≠ 0 by omega)
  have hnum : (k : ℚ) * (∑ T ∈ Y.powersetCard k, f T) -
      (Y.card : ℚ) * ((k : ℚ) / (Y.card : ℚ) * ∑ T ∈ Y.powersetCard k, f T) = 0 := by
    field_simp [hy0]; ring
  rw [hnum, zero_div]

lemma sum_proj1_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ T ∈ Y.powersetCard k, proj1 Y k f T = 0 :=
  sum_linear_eq_zero Y k hk (level1Coeff Y k f) (sum_level1Coeff_eq_zero Y k hk hy f)

lemma expect_proj1_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y k (proj1 Y k f) = 0 := by
  unfold expect
  rw [sum_proj1_eq_zero Y k hk hy f, zero_div]

lemma sum_mem_proj1 (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) (i : α) (hi : i ∈ Y) :
    (∑ T ∈ Y.powersetCard k, if i ∈ T then proj1 Y k f T else 0) =
      (∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) -
        (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T) := by
  unfold proj1
  rw [sum_mem_linear Y k hk hy (level1Coeff Y k f) (sum_level1Coeff_eq_zero Y k hk hy f) i hi]
  unfold level1Coeff
  have hc : ((Y.card - 2).choose (k - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - 1 ≤ Y.card - 2)).ne'
  field_simp [hc]

lemma sum_projGe2_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ T ∈ Y.powersetCard k, projGe2 Y k f T = 0 := by
  unfold projGe2
  simp only [sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul,
    sum_proj1_eq_zero Y k hk hy f, sub_zero]
  unfold expect
  have hc : (Y.card.choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ Y.card)).ne'
  field_simp [hc]
  ring

lemma sum_mem_projGe2_eq_zero (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) (i : α) (hi : i ∈ Y) :
    (∑ T ∈ Y.powersetCard k, if i ∈ T then projGe2 Y k f T else 0) = 0 := by
  have hsplit : (∑ T ∈ Y.powersetCard k, if i ∈ T then projGe2 Y k f T else 0) =
      (∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0) -
      (∑ T ∈ Y.powersetCard k, if i ∈ T then expect Y k f else 0) -
      (∑ T ∈ Y.powersetCard k, if i ∈ T then proj1 Y k f T else 0) := by
    simp only [projGe2, ← sum_sub_distrib]
    apply sum_congr rfl
    intro T _; split_ifs <;> ring
  rw [hsplit, sum_mem_proj1 Y k hk hy f i hi]
  have hconst : (∑ T ∈ Y.powersetCard k, if i ∈ T then expect Y k f else 0) =
      (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_mem_powersetCard Y k i hi hk]
    unfold expect
    have hrat := choose_pred_eq_mul_div (R := ℚ) Y.card k hk (by omega)
    calc ((Y.card - 1).choose (k - 1) : ℚ) * ((∑ T ∈ Y.powersetCard k, f T) / (Y.card.choose k : ℚ))
        = (((Y.card - 1).choose (k - 1) : ℚ) / (Y.card.choose k : ℚ)) *
            (∑ T ∈ Y.powersetCard k, f T) := by ring
      _ = (k : ℚ) / (Y.card : ℚ) * (∑ T ∈ Y.powersetCard k, f T) := by rw [hrat]
  rw [hconst]
  ring

lemma sum_proj1_mul_projGe2 (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    ∑ T ∈ Y.powersetCard k, proj1 Y k f T * projGe2 Y k f T = 0 := by
  have step : (∑ T ∈ Y.powersetCard k, proj1 Y k f T * projGe2 Y k f T) =
      ∑ i ∈ Y, level1Coeff Y k f i *
        (∑ T ∈ Y.powersetCard k, if i ∈ T then projGe2 Y k f T else 0) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, proj1 Y k f T * projGe2 Y k f T) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y,
          if i ∈ T then level1Coeff Y k f i * projGe2 Y k f T else 0 := by
      apply sum_congr rfl
      intro T hT
      unfold proj1
      rw [sum_mul, ← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powersetCard.mp hT).1]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro T _; split_ifs <;> ring
  rw [step]
  apply sum_eq_zero
  intro i hi
  rw [sum_mem_projGe2_eq_zero Y k hk hy f i hi, mul_zero]

lemma expect_mul_proj1 (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y k (fun T => f T * proj1 Y k f T) =
      expect Y k (fun T => (proj1 Y k f T) ^ 2) := by
  unfold expect
  congr 1
  have hdiff : ∑ T ∈ Y.powersetCard k, (f T * proj1 Y k f T - (proj1 Y k f T) ^ 2) = 0 := by
    have hrw : ∀ T, f T * proj1 Y k f T - (proj1 Y k f T) ^ 2 =
        expect Y k f * proj1 Y k f T + proj1 Y k f T * projGe2 Y k f T := by
      intro T; unfold projGe2; ring
    simp_rw [hrw, sum_add_distrib, ← mul_sum, sum_proj1_eq_zero Y k hk hy f,
      sum_proj1_mul_projGe2 Y k hk hy f]
    ring
  rw [sum_sub_distrib] at hdiff
  linarith

lemma expect_sub_mean_sq_eq (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y k (fun T => (f T - expect Y k f) ^ 2) =
      expect Y k (fun T => (proj1 Y k f T) ^ 2) +
      expect Y k (fun T => (projGe2 Y k f T) ^ 2) := by
  unfold expect
  rw [← add_div]
  congr 1
  have hexp : ∀ T, (f T - expect Y k f) ^ 2 =
      (proj1 Y k f T) ^ 2 + (projGe2 Y k f T) ^ 2 + 2 * (proj1 Y k f T * projGe2 Y k f T) := by
    intro T; unfold projGe2; ring
  have hsum : (∑ T ∈ Y.powersetCard k, (f T - expect Y k f) ^ 2) =
      (∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2) +
      (∑ T ∈ Y.powersetCard k, (projGe2 Y k f T) ^ 2) := by
    simp_rw [hexp, sum_add_distrib, ← mul_sum, sum_proj1_mul_projGe2 Y k hk hy f]
    ring
  exact hsum

lemma expect_projGe2_sq_le_expect (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k + 1 ≤ Y.card)
    (f : Finset α → ℚ) (hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ f T)
    (hhi : ∀ T ∈ Y.powersetCard k, f T ≤ 1) :
    expect Y k (fun T => (projGe2 Y k f T) ^ 2) ≤ expect Y k f := by
  have hpyth := expect_sub_mean_sq_eq Y k hk hy f
  have h1nonneg : 0 ≤ expect Y k (fun T => (proj1 Y k f T) ^ 2) := by
    unfold expect
    apply div_nonneg (sum_nonneg fun T _ => sq_nonneg _) (by positivity)
  have hvar : expect Y k (fun T => (f T - expect Y k f) ^ 2) =
      expect Y k (fun T => (f T) ^ 2) - (expect Y k f) ^ 2 := by
    unfold expect
    have hc : (Y.card.choose k : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k ≤ Y.card)).ne'
    have hsum : ∑ T ∈ Y.powersetCard k, (f T - (∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) ^ 2 =
        (∑ T ∈ Y.powersetCard k, (f T) ^ 2) -
          (∑ U ∈ Y.powersetCard k, f U) ^ 2 / (Y.card.choose k : ℚ) := by
      have hexp : ∀ T, (f T - (∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) ^ 2 =
          (f T) ^ 2 - 2 * ((∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) * f T +
          ((∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ)) ^ 2 := fun T => by ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        card_powersetCard, nsmul_eq_mul]
      field_simp [hc]; ring
    rw [hsum]
    field_simp [hc]
  have hsq : expect Y k (fun T => (f T) ^ 2) ≤ expect Y k f := by
    unfold expect
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro T hT
    have h0 := hlo T hT
    have h1 := hhi T hT
    nlinarith
  have hmu2 : 0 ≤ (expect Y k f) ^ 2 := sq_nonneg _
  linarith

end ProjectionProps

/- ## Private Real Spectral Proof via Containment Moments and `PosSemidef` -/

section RealSpectral

variable {α : Type*} [DecidableEq α]

private abbrev Row (Y : Finset α) (k : ℕ) := ↥(Y.powersetCard k)

private noncomputable def neighborsR (Y : Finset α) (k : ℕ) (f : Finset α → ℝ) (E : Finset α) : ℝ :=
  ∑ T ∈ Y.powersetCard k, if Disjoint E T then f T else 0

private noncomputable def momentR (Y : Finset α) (m : ℕ) (f : Finset α → ℝ) (D : Finset α) : ℝ :=
  ∑ X ∈ Y.powersetCard m, if D ⊆ X then f X else 0

private lemma count_pivot_rect (Y T D : Finset α) (r : ℕ)
    (hT : T ⊆ Y) (hD : D ⊆ Y) (hle : D.card ≤ r) (w : ℝ) :
    (∑ E ∈ Y.powersetCard r, if D ⊆ E then (if Disjoint E T then w else 0) else 0) =
      ((Y.card - T.card - D.card).choose (r - D.card) : ℝ) *
        (if Disjoint D T then 1 else 0) * w := by
  classical
  let P := (Y.powersetCard r).filter (fun E => D ⊆ E ∧ Disjoint E T)
  have eq : P = ((Y \ T).powersetCard r).filter (D ⊆ ·) := by
    ext E
    simp only [P, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨eb, ec⟩, de, dis⟩
      exact ⟨⟨fun x hx => mem_sdiff.mpr ⟨eb hx, fun ht => disjoint_left.mp dis hx ht⟩, ec⟩, de⟩
    · rintro ⟨⟨eb, ec⟩, de⟩
      exact ⟨⟨eb.trans sdiff_subset, ec⟩, de,
        disjoint_left.mpr fun x hx => (mem_sdiff.mp (eb hx)).2⟩
  have id (E : Finset α) : (if D ⊆ E then (if Disjoint E T then w else 0) else 0) =
      if D ⊆ E ∧ Disjoint E T then w else 0 := by split_ifs <;> tauto
  simp_rw [id]
  rw [← sum_filter]
  change (∑ _E ∈ P, w) = _
  rw [sum_const, nsmul_eq_mul, eq, neighbors_containing Y T D r hT hD hle]
  by_cases h : Disjoint D T <;> simp [h]

private lemma moment_neighbors_rect (Y D : Finset α) (k r : ℕ) (f : Finset α → ℝ)
    (hD : D ⊆ Y) (hle : D.card ≤ r) :
    momentR Y r (neighborsR Y k f) D =
      ((Y.card - k - D.card).choose (r - D.card) : ℝ) *
        ∑ A ∈ D.powerset, (-1 : ℝ) ^ A.card * momentR Y k f A := by
  classical
  have expand (T : Finset α) :
      (if Disjoint D T then (1 : ℝ) else 0) =
      ∑ A ∈ D.powerset, if A ⊆ T then (-1 : ℝ) ^ A.card else 0 :=
    avoidance D T
  unfold momentR neighborsR
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  have step : ∀ T ∈ Y.powersetCard k,
      (∑ E ∈ Y.powersetCard r, if D ⊆ E then if Disjoint E T then f T else 0 else 0) =
      ((Y.card - k - D.card).choose (r - D.card) : ℝ) *
        (if Disjoint D T then 1 else 0) * f T := by
    intro T hT
    have h := count_pivot_rect Y T D r (mem_powersetCard.mp hT).1 hD hle (f T)
    rwa [(mem_powersetCard.mp hT).2] at h
  rw [sum_congr rfl step]
  simp_rw [mul_assoc, ← mul_sum, expand, sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases h : A ⊆ T <;> simp [h]

private lemma eigenvalue_of_zero_deg1 (Y : Finset α) (k r : ℕ) (hkr : k ≤ r)
    (f : Finset α → ℝ) (lam : ℝ)
    (nonzero : ∃ X ∈ Y.powersetCard k, f X ≠ 0)
    (m0 : momentR Y k f ∅ = 0)
    (m1 : ∀ i ∈ Y, momentR Y k f {i} = 0)
    (eigen : ∀ X ∈ Y.powersetCard k,
      neighborsR Y r (neighborsR Y k f) X = lam * f X) :
    2 ≤ k ∧ ∃ j, 2 ≤ j ∧ j ≤ k ∧
      lam = ((Y.card - r - j).choose (k - j) : ℝ) * ((Y.card - k - j).choose (r - j) : ℝ) := by
  classical
  let P (j : ℕ) := ∃ D ∈ Y.powersetCard j, momentR Y k f D ≠ 0
  have top : P k := by
    obtain ⟨X, hX, hf⟩ := nonzero
    refine ⟨X, hX, ?_⟩
    have eq : momentR Y k f X = f X := by
      unfold momentR
      rw [sum_eq_single X]
      · simp
      · intro U hU hne
        have : ¬ X ⊆ U := fun h => hne (eq_of_subset_of_card_le h
          (by rw [(mem_powersetCard.mp hX).2, (mem_powersetCard.mp hU).2])).symm
        simp [this]
      · simp [hX]
    rwa [eq]
  have ex : ∃ j, P j := ⟨k, top⟩
  let j := Nat.find ex
  obtain ⟨D, hD, live⟩ := Nat.find_spec ex
  have cardD : D.card = j := (mem_powersetCard.mp hD).2
  have subD : D ⊆ Y := (mem_powersetCard.mp hD).1
  have jlek : j ≤ k := Nat.find_min' ex top
  have jge2 : 2 ≤ j := by
    by_contra! hlt
    have h01 : j = 0 ∨ j = 1 := by omega
    rcases h01 with h0 | h1
    · have hDe : D = ∅ := card_eq_zero.mp (by omega)
      exact live (hDe ▸ m0)
    · obtain ⟨i, hi⟩ := card_eq_one.mp (by omega : D.card = 1)
      have hiY : i ∈ Y := subD (hi ▸ mem_singleton_self i)
      exact live (hi ▸ m1 i hiY)
  have hzero_lt : ∀ A ⊆ Y, A.card < j → momentR Y k f A = 0 := by
    intro A hAY hlt
    by_contra hne
    exact Nat.find_min ex hlt ⟨A, mem_powersetCard.mpr ⟨hAY, rfl⟩, hne⟩
  have hmid_lt : ∀ A ⊆ D, A.card < j → momentR Y r (neighborsR Y k f) A = 0 := by
    intro A hAD hlt
    rw [moment_neighbors_rect Y A k r f (hAD.trans subD) (by omega)]
    have hsum0 : ∑ C ∈ A.powerset, (-1 : ℝ) ^ C.card * momentR Y k f C = 0 := by
      apply sum_eq_zero
      intro C hC
      have hCA := mem_powerset.mp hC
      have hCcard : C.card < j := lt_of_le_of_lt (card_le_card hCA) hlt
      rw [hzero_lt C (hCA.trans (hAD.trans subD)) hCcard, mul_zero]
    rw [hsum0, mul_zero]
  have hmid_D : momentR Y r (neighborsR Y k f) D =
      ((Y.card - k - j).choose (r - j) : ℝ) * (-1 : ℝ) ^ j * momentR Y k f D := by
    rw [moment_neighbors_rect Y D k r f subD (by omega), cardD]
    have hcol : ∑ C ∈ D.powerset, (-1 : ℝ) ^ C.card * momentR Y k f C =
        (-1 : ℝ) ^ j * momentR Y k f D := by
      rw [sum_eq_single D]
      · rw [cardD]
      · intro C hC hne
        have hCD := mem_powerset.mp hC
        have hlt : C.card < j := cardD ▸ card_lt_card (ssubset_of_subset_of_ne hCD hne)
        rw [hzero_lt C (hCD.trans subD) hlt, mul_zero]
      · simp
    rw [hcol]; ring
  have houter := moment_neighbors_rect Y D r k (neighborsR Y k f) subD (by omega)
  have hscale : momentR Y k (neighborsR Y r (neighborsR Y k f)) D = lam * momentR Y k f D := by
    unfold momentR
    rw [mul_sum]
    exact sum_congr rfl fun X hX => by by_cases h : D ⊆ X <;> simp [h, eigen X hX]
  have hcol2 : ∑ A ∈ D.powerset, (-1 : ℝ) ^ A.card * momentR Y r (neighborsR Y k f) A =
      (-1 : ℝ) ^ j * momentR Y r (neighborsR Y k f) D := by
    rw [sum_eq_single D]
    · rw [cardD]
    · intro A hA hne
      have hAD := mem_powerset.mp hA
      have hlt : A.card < j := cardD ▸ card_lt_card (ssubset_of_subset_of_ne hAD hne)
      rw [hmid_lt A hAD hlt, mul_zero]
    · simp
  rw [hscale, hcol2, hmid_D, cardD] at houter
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  have hlam : lam * momentR Y k f D =
      ((Y.card - r - j).choose (k - j) : ℝ) * ((Y.card - k - j).choose (r - j) : ℝ) *
        momentR Y k f D := by
    calc lam * momentR Y k f D
        = ((Y.card - r - j).choose (k - j) : ℝ) *
            (((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              ((Y.card - k - j).choose (r - j) : ℝ) * momentR Y k f D) := by
          linear_combination houter
      _ = _ := by rw [hsign]; ring
  exact ⟨by omega, j, jge2, jlek, mul_right_cancel₀ live hlam⟩

private noncomputable def twoStep (Y : Finset α) (k r : ℕ) (T U : Row Y k) : ℝ :=
  ∑ E ∈ Y.powersetCard r, if Disjoint T.val E ∧ Disjoint E U.val then (1 : ℝ) else 0

private lemma twoStep_mulVec (Y : Finset α) (k r : ℕ) (v : Row Y k → ℝ) (T : Row Y k) :
    (∑ U : Row Y k, twoStep Y k r T U * v U) =
      neighborsR Y r (neighborsR Y k
        (fun X => if hX : X ∈ Y.powersetCard k then v ⟨X, hX⟩ else 0)) T.val := by
  classical
  unfold twoStep neighborsR
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  rw [← sum_coe_sort (Y.powersetCard k)]
  by_cases hTE : Disjoint T.val E
  · simp only [hTE, true_and, if_true]
    apply sum_congr rfl
    intro U _
    simp only [U.property, dif_pos]
    by_cases hEU : Disjoint E U.val <;> simp [hEU]
  · simp only [hTE, false_and, if_false, zero_mul, sum_const_zero]

private lemma twoStep_quad (Y : Finset α) (k r : ℕ) (v : Row Y k → ℝ) :
    (∑ T : Row Y k, v T * ∑ U : Row Y k, twoStep Y k r T U * v U) =
      ∑ E ∈ Y.powersetCard r,
        (∑ T : Row Y k, if Disjoint E T.val then v T else 0) ^ 2 := by
  classical
  unfold twoStep
  have h1 : ∀ T : Row Y k, v T * ∑ U : Row Y k,
      (∑ E ∈ Y.powersetCard r, if Disjoint T.val E ∧ Disjoint E U.val then (1 : ℝ) else 0) * v U =
      ∑ E ∈ Y.powersetCard r,
        (if Disjoint E T.val then v T else 0) *
          (∑ U : Row Y k, if Disjoint E U.val then v U else 0) := by
    intro T
    simp_rw [sum_mul]
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro E _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro U _
    have hc : Disjoint T.val E ↔ Disjoint E T.val := disjoint_comm
    by_cases h1 : Disjoint E T.val <;> by_cases h2 : Disjoint E U.val <;>
      simp [h1, h2, hc]
  simp_rw [h1]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  rw [← sum_mul, sq]

private noncomputable def gapMat (Y : Finset α) (k r : ℕ) : Matrix (Row Y k) (Row Y k) ℝ :=
  fun T U =>
    let s1 : ℝ := (sigma1Sq Y.card k r : ℝ)
    let s2 : ℝ := (sigma2Sq Y.card k r : ℝ)
    let N : ℝ := (Y.card.choose k : ℝ)
    let C2 : ℝ := ((Y.card - 2).choose (k - 1) : ℝ)
    let D1 : ℝ := ((Y.card - r).choose k : ℝ)
    let D2 : ℝ := ((Y.card - k).choose r : ℝ)
    (if T = U then s2 else 0) +
    (1 - s2) / N +
    (s1 - s2) / C2 * (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) -
    twoStep Y k r T U / (D1 * D2)

private lemma gapMat_isHermitian (Y : Finset α) (k r : ℕ) :
    (gapMat Y k r).IsHermitian := by
  ext T U
  simp only [Matrix.conjTranspose_apply, star_trivial, gapMat, twoStep]
  have h1 : (U = T) ↔ (T = U) := eq_comm
  have h2 : U.val ∩ T.val = T.val ∩ U.val := inter_comm _ _
  have h3 : (∑ E ∈ Y.powersetCard r, if Disjoint U.val E ∧ Disjoint E T.val then (1 : ℝ) else 0) =
      ∑ E ∈ Y.powersetCard r, if Disjoint T.val E ∧ Disjoint E U.val then (1 : ℝ) else 0 := by
    apply sum_congr rfl
    intro E _
    have h1' : Disjoint U.val E ↔ Disjoint E U.val := disjoint_comm
    have h2' : Disjoint E T.val ↔ Disjoint T.val E := disjoint_comm
    simp only [h1', h2', and_comm]
  simp [h1, h2, h3]

private lemma sum_card_inter_mul (Y : Finset α) (k : ℕ) (v : Row Y k → ℝ) (T : Row Y k) :
    (∑ U : Row Y k, (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) * v U) =
      ∑ i ∈ T.val,
        ((∑ U : Row Y k, if i ∈ U.val then v U else 0) -
          (k : ℝ) / (Y.card : ℝ) * ∑ U : Row Y k, v U) := by
  have hTc : (T.val.card : ℝ) = (k : ℝ) := by exact_mod_cast (mem_powersetCard.mp T.property).2
  have h1 : ∀ U : Row Y k, ((T.val ∩ U.val).card : ℝ) * v U =
      ∑ i ∈ T.val, if i ∈ U.val then v U else 0 := by
    intro U
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter]
  simp_rw [sub_mul, sum_sub_distrib, h1]
  rw [sum_comm, ← mul_sum, sum_const, nsmul_eq_mul, hTc]
  ring

private lemma gapMat_posSemidef (Y : Finset α) (k r : ℕ)
    (hk : 1 ≤ k) (hkr : k ≤ r) (hy : k + r + 1 ≤ Y.card) :
    (gapMat Y k r).PosSemidef := by
  classical
  have sym := gapMat_isHermitian Y k r
  apply sym.posSemidef_iff_eigenvalues_nonneg.mpr
  intro idx
  let mu := sym.eigenvalues idx
  let v : Row Y k → ℝ := ⇑(sym.eigenvectorBasis idx)
  have vne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (sym.eigenvectorBasis.orthonormal.ne_zero idx)
  let s1 : ℝ := (sigma1Sq Y.card k r : ℝ)
  let s2 : ℝ := (sigma2Sq Y.card k r : ℝ)
  let N : ℝ := (Y.card.choose k : ℝ)
  let C2 : ℝ := ((Y.card - 2).choose (k - 1) : ℝ)
  let D1 : ℝ := ((Y.card - r).choose k : ℝ)
  let D2 : ℝ := ((Y.card - k).choose r : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast Nat.choose_pos (by omega : k ≤ Y.card)
  have hC2pos : 0 < C2 := by dsimp only [C2]; exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ Y.card - 2)
  have hD1pos : 0 < D1 := by dsimp only [D1]; exact_mod_cast Nat.choose_pos (by omega : k ≤ Y.card - r)
  have hD2pos : 0 < D2 := by dsimp only [D2]; exact_mod_cast Nat.choose_pos (by omega : r ≤ Y.card - k)
  have hypos : (0 : ℝ) < Y.card := by exact_mod_cast (show 0 < Y.card by omega)
  let f : Finset α → ℝ := fun X => if hX : X ∈ Y.powersetCard k then v ⟨X, hX⟩ else 0
  have hf_val (X : Row Y k) : f X.val = v X := by simp only [f, dif_pos X.property]
  let a : α → ℝ := fun i =>
    ((∑ U : Row Y k, if i ∈ U.val then v U else 0) -
      (k : ℝ) / (Y.card : ℝ) * ∑ U : Row Y k, v U) / C2
  have ha_sum : ∑ i ∈ Y, a i = 0 := by
    unfold a
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hdeg : (∑ i ∈ Y, ∑ U : Row Y k, if i ∈ U.val then v U else 0) =
        (k : ℝ) * ∑ U : Row Y k, v U := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro U _
      rw [← sum_filter, filter_mem_eq_inter,
        inter_eq_right.mpr (mem_powersetCard.mp U.property).1, sum_const, nsmul_eq_mul,
        (mem_powersetCard.mp U.property).2]
    rw [hdeg]
    have hyne : (Y.card : ℝ) ≠ 0 := hypos.ne'
    have : (k : ℝ) * (∑ U : Row Y k, v U) -
        (Y.card : ℝ) * ((k : ℝ) / (Y.card : ℝ) * ∑ U : Row Y k, v U) = 0 := by
      field_simp [hyne]; ring
    rw [this, zero_div]
  have eigen (T : Row Y k) :
      s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
      (s1 - s2) * (∑ i ∈ T.val, a i) -
      neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) = mu * v T := by
    have h := congrFun (sym.mulVec_eigenvectorBasis idx) T
    change (∑ U : Row Y k, gapMat Y k r T U * v U) = mu * v T at h
    have expand : (∑ U : Row Y k, gapMat Y k r T U * v U) =
        s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
        (s1 - s2) * (∑ i ∈ T.val, a i) -
        neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) := by
      unfold gapMat
      simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul]
      have h1 : (∑ U : Row Y k, if T = U then s2 * v U else 0) = s2 * v T := by simp
      have h2 : (∑ U : Row Y k, (1 - s2) / N * v U) = (1 - s2) / N * ∑ U : Row Y k, v U := by
        rw [← mul_sum]
      have h3 : (∑ U : Row Y k,
          (s1 - s2) / C2 * (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) * v U) =
          (s1 - s2) * ∑ i ∈ T.val, a i := by
        simp_rw [mul_assoc, ← mul_sum, sum_card_inter_mul]
        unfold a
        rw [← sum_div]; ring
      have h4 : (∑ U : Row Y k, twoStep Y k r T U / (D1 * D2) * v U) =
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) := by
        simp_rw [div_mul_eq_mul_div, ← sum_div]
        rw [twoStep_mulVec]
      dsimp only [s1, s2, N, C2, D1, D2] at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]; ring
    linarith
  by_contra! hneg
  change mu < 0 at hneg
  -- Step 1: Sum eigen over all T to show ∑ v = 0
  have hsum_all := sum_congr (s₁ := (univ : Finset (Row Y k))) rfl (fun T _ => eigen T)
  have hcardRow : ((univ : Finset (Row Y k)).card : ℝ) = N := by
    simp only [card_univ, Fintype.card_coe, card_powersetCard, N]
  have hsum_lin : (∑ T : Row Y k, ∑ i ∈ T.val, a i) = 0 := by
    rw [sum_coe_sort (Y.powersetCard k) (fun T => ∑ i ∈ T, a i)]
    exact sum_linear_eq_zero Y k hk a ha_sum
  have hsum_two : (∑ T : Row Y k, neighborsR Y r (neighborsR Y k f) T.val) =
      D1 * D2 * ∑ U : Row Y k, v U := by
    rw [sum_coe_sort (Y.powersetCard k) (fun T => neighborsR Y r (neighborsR Y k f) T)]
    have hm := moment_neighbors_rect Y ∅ r k (neighborsR Y k f) (empty_subset Y) (by simp)
    have hm1 := moment_neighbors_rect Y ∅ k r f (empty_subset Y) (by simp)
    simp only [momentR, empty_subset, if_true, card_empty, Nat.sub_zero, powerset_empty,
      sum_singleton, pow_zero, one_mul] at hm hm1
    rw [hm, hm1]
    have hvsum : ∑ X ∈ Y.powersetCard k, f X = ∑ U : Row Y k, v U := by
      rw [← sum_coe_sort]; exact sum_congr rfl fun U _ => hf_val U
    rw [hvsum]
    dsimp [D1, D2]; ring
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    hcardRow, hsum_lin, ← sum_div, hsum_two] at hsum_all
  have hD12ne : D1 * D2 ≠ 0 := (mul_pos hD1pos hD2pos).ne'
  have hNne : N ≠ 0 := hNpos.ne'
  have hmu_sum : mu * (∑ T : Row Y k, v T) = 0 := by
    have hlhs : s2 * (∑ T : Row Y k, v T) + N * ((1 - s2) / N * ∑ U : Row Y k, v U) +
        (s1 - s2) * 0 - D1 * D2 * (∑ U : Row Y k, v U) / (D1 * D2) = 0 := by
      field_simp [hNne, hD12ne]; ring
    linarith
  have hsum0 : ∑ T : Row Y k, v T = 0 :=
    (mul_eq_zero.mp hmu_sum).resolve_left hneg.ne
  have hm0 : momentR Y k f ∅ = 0 := by
    unfold momentR
    simp only [empty_subset, if_true]
    rw [← sum_coe_sort]
    simpa only [hf_val] using hsum0
  -- Step 2: Sum eigen over T ∋ i for each i ∈ Y to show m_i = 0
  have hm1 : ∀ i ∈ Y, momentR Y k f {i} = 0 := by
    intro i hi
    have hsi := sum_congr (s₁ := (univ : Finset (Row Y k))) rfl
      (fun T _ => show (if i ∈ T.val then
          s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
          (s1 - s2) * (∑ j ∈ T.val, a j) -
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
          (if i ∈ T.val then mu * v T else 0) by rw [eigen T])
    have hmi_eq : (∑ T : Row Y k, if i ∈ T.val then v T else 0) = momentR Y k f {i} := by
      unfold momentR
      have hrew : (∑ T : Row Y k, if i ∈ T.val then v T else 0) =
          ∑ T : Row Y k, if ({i} : Finset α) ⊆ T.val then f T.val else 0 := by
        apply sum_congr rfl; intro T _; simp only [singleton_subset_iff, hf_val]
      rw [hrew, sum_coe_sort (Y.powersetCard k) (fun X => if ({i} : Finset α) ⊆ X then f X else 0)]
    have h1 : (∑ T : Row Y k, if i ∈ T.val then s2 * v T else 0) = s2 * momentR Y k f {i} := by
      rw [← hmi_eq, mul_sum]; apply sum_congr rfl; intro T _; split_ifs <;> ring
    have h2 : (∑ T : Row Y k, if i ∈ T.val then (s1 - s2) * (∑ j ∈ T.val, a j) else 0) =
        (s1 - s2) * momentR Y k f {i} := by
      have hlin := sum_mem_linear Y k hk (by omega) a ha_sum i hi
      rw [← sum_coe_sort] at hlin
      have hC2ne : C2 ≠ 0 := hC2pos.ne'
      have ha_eq : C2 * a i = momentR Y k f {i} := by
        dsimp only [a]; rw [hsum0, mul_zero, sub_zero, hmi_eq]; field_simp [hC2ne]
      calc (∑ T : Row Y k, if i ∈ T.val then (s1 - s2) * (∑ j ∈ T.val, a j) else 0)
          = (s1 - s2) * (∑ T : Row Y k, if i ∈ T.val then ∑ j ∈ T.val, a j else 0) := by
            rw [mul_sum]; apply sum_congr rfl; intro T _; split_ifs <;> ring
        _ = (s1 - s2) * (C2 * a i) := by rw [hlin]
        _ = (s1 - s2) * momentR Y k f {i} := by rw [ha_eq]
    have h3 : (∑ T : Row Y k, if i ∈ T.val then
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
        s1 * momentR Y k f {i} := by
      have hsub : (∑ T : Row Y k, if i ∈ T.val then
            neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
          momentR Y k (neighborsR Y r (neighborsR Y k f)) {i} / (D1 * D2) := by
        unfold momentR
        rw [sum_div]
        have hrew : (∑ T : Row Y k, if i ∈ T.val then
              neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
            ∑ T : Row Y k, (if ({i} : Finset α) ⊆ T.val then
              neighborsR Y r (neighborsR Y k f) T.val else 0) / (D1 * D2) := by
          apply sum_congr rfl; intro T _; simp only [singleton_subset_iff]; split_ifs <;> simp
        rw [hrew, sum_coe_sort (Y.powersetCard k)
          (fun X => (if ({i} : Finset α) ⊆ X then neighborsR Y r (neighborsR Y k f) X else 0) / (D1 * D2))]
      rw [hsub]
      have houter := moment_neighbors_rect Y {i} r k (neighborsR Y k f)
        (singleton_subset_iff.mpr hi) (by simpa using hk)
      have hinner0 := moment_neighbors_rect Y ∅ k r f (empty_subset Y) (by simp)
      have hinner1 := moment_neighbors_rect Y {i} k r f
        (singleton_subset_iff.mpr hi) (by simp; omega)
      simp only [card_empty, Nat.sub_zero, powerset_empty, sum_singleton, pow_zero,
        hm0, mul_zero] at hinner0
      have hpow : ({i} : Finset α).powerset = {∅, {i}} := by
        ext A; simp only [mem_powerset, subset_singleton_iff, mem_insert, mem_singleton]
      rw [hpow, sum_pair (singleton_ne_empty i).symm] at houter hinner1
      simp only [card_empty, pow_zero, card_singleton, pow_one,
        hm0, hinner0, mul_zero, zero_add] at houter hinner1
      rw [houter, hinner1]
      have hrat1 := choose_pred_eq_mul_div (R := ℝ) (Y.card - r) k hk (by omega)
      have hrat2 := choose_pred_eq_mul_div (R := ℝ) (Y.card - k) r (by omega) (by omega)
      have hs1_eq : (((Y.card - r - 1).choose (k - 1) : ℝ) *
          ((Y.card - k - 1).choose (r - 1) : ℝ)) / (D1 * D2) = s1 := by
        calc (((Y.card - r - 1).choose (k - 1) : ℝ) * ((Y.card - k - 1).choose (r - 1) : ℝ)) /
              (D1 * D2)
            = (((Y.card - r - 1).choose (k - 1) : ℝ) / D1) *
              (((Y.card - k - 1).choose (r - 1) : ℝ) / D2) := by ring
          _ = ((k : ℝ) / ((Y.card - r : ℕ) : ℝ)) * ((r : ℝ) / ((Y.card - k : ℕ) : ℝ)) := by
              dsimp [D1, D2]; rw [hrat1, hrat2]
          _ = s1 := by dsimp [s1, sigma1Sq]; push_cast; ring
      calc ((Y.card - r - 1).choose (k - 1) : ℝ) *
            ((-1 : ℝ) * (((Y.card - k - 1).choose (r - 1) : ℝ) *
              ((-1 : ℝ) * momentR Y k f {i}))) / (D1 * D2)
          = ((((Y.card - r - 1).choose (k - 1) : ℝ) *
              ((Y.card - k - 1).choose (r - 1) : ℝ)) / (D1 * D2)) * momentR Y k f {i} := by ring
        _ = s1 * momentR Y k f {i} := by rw [hs1_eq]
    have h4 : (∑ T : Row Y k, if i ∈ T.val then mu * v T else 0) = mu * momentR Y k f {i} := by
      rw [← hmi_eq, mul_sum]; apply sum_congr rfl; intro T _; split_ifs <;> ring
    have hlhs : (∑ T : Row Y k, if i ∈ T.val then
          s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
          (s1 - s2) * (∑ j ∈ T.val, a j) -
          neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
        s2 * momentR Y k f {i} + (s1 - s2) * momentR Y k f {i} - s1 * momentR Y k f {i} := by
      have hsplit : ∀ T : Row Y k, (if i ∈ T.val then
            s2 * v T + (1 - s2) / N * (∑ U : Row Y k, v U) +
            (s1 - s2) * (∑ j ∈ T.val, a j) -
            neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) =
          (if i ∈ T.val then s2 * v T else 0) +
          (if i ∈ T.val then (s1 - s2) * (∑ j ∈ T.val, a j) else 0) -
          (if i ∈ T.val then neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) else 0) := by
        intro T; rw [hsum0]; split_ifs <;> ring
      simp_rw [hsplit, sum_sub_distrib, sum_add_distrib]
      rw [h1, h2, h3]
    rw [hlhs, h4] at hsi
    have hmu1 : mu * momentR Y k f {i} = 0 := by linarith
    exact (mul_eq_zero.mp hmu1).resolve_left hneg.ne
  -- Step 3: Now a = 0 and ∑ v = 0, so f is an eigenfunction of K_mat with eigenvalue (s2 - mu) * D1 * D2
  have ha0 : ∀ i ∈ Y, a i = 0 := by
    intro i hi
    unfold a
    have hmi : (∑ U : Row Y k, if i ∈ U.val then v U else 0) = 0 := by
      have := hm1 i hi
      unfold momentR at this
      rw [← sum_coe_sort] at this
      simpa only [singleton_subset_iff, hf_val] using this
    rw [hmi, hsum0]; simp
  have heig : ∀ X ∈ Y.powersetCard k,
      neighborsR Y r (neighborsR Y k f) X = ((s2 - mu) * (D1 * D2)) * f X := by
    intro X hX
    let T : Row Y k := ⟨X, hX⟩
    have hT := eigen T
    have hlin0 : ∑ i ∈ T.val, a i = 0 :=
      sum_eq_zero fun i hi => ha0 i ((mem_powersetCard.mp hX).1 hi)
    rw [hsum0, mul_zero, add_zero, hlin0, mul_zero, add_zero] at hT
    have hfv : f X = v T := hf_val T
    rw [hfv]
    have : neighborsR Y r (neighborsR Y k f) X / (D1 * D2) = (s2 - mu) * v T := by
      change neighborsR Y r (neighborsR Y k f) T.val / (D1 * D2) = _
      linarith
    field_simp [hD12ne] at this ⊢
    linarith
  have hnz : ∃ X ∈ Y.powersetCard k, f X ≠ 0 := by
    obtain ⟨T, hT⟩ := Function.ne_iff.mp vne
    exact ⟨T.val, T.property, (hf_val T).symm ▸ hT⟩
  obtain ⟨hk2, j, hj2, hjk, hlam⟩ :=
    eigenvalue_of_zero_deg1 Y k r hkr f ((s2 - mu) * (D1 * D2)) hnz hm0 hm1 heig
  have hle1 : (Y.card - r - j).choose (k - j) ≤ (Y.card - r - 2).choose (k - 2) := by
    have h := choose_sub_le_choose (Y.card - r - 2) (k - 2) (j - 2) (by omega) (by omega)
    rwa [show Y.card - r - 2 - (j - 2) = Y.card - r - j by omega,
      show k - 2 - (j - 2) = k - j by omega] at h
  have hle2 : (Y.card - k - j).choose (r - j) ≤ (Y.card - k - 2).choose (r - 2) := by
    have h := choose_sub_le_choose (Y.card - k - 2) (r - 2) (j - 2) (by omega) (by omega)
    rwa [show Y.card - k - 2 - (j - 2) = Y.card - k - j by omega,
      show r - 2 - (j - 2) = r - j by omega] at h
  have hprod : ((Y.card - r - j).choose (k - j) : ℝ) * ((Y.card - k - j).choose (r - j) : ℝ) ≤
      ((Y.card - r - 2).choose (k - 2) : ℝ) * ((Y.card - k - 2).choose (r - 2) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul hle1 hle2
  have hs2_eq : (((Y.card - r - 2).choose (k - 2) : ℝ) *
      ((Y.card - k - 2).choose (r - 2) : ℝ)) = s2 * (D1 * D2) := by
    have hr1 := choose_pred2_eq_mul_div (R := ℝ) (Y.card - r) k hk2 (by omega)
    have hr2 := choose_pred2_eq_mul_div (R := ℝ) (Y.card - k) r (by omega) (by omega)
    have hrat : (((Y.card - r - 2).choose (k - 2) : ℝ) *
        ((Y.card - k - 2).choose (r - 2) : ℝ)) / (D1 * D2) = s2 := by
      calc (((Y.card - r - 2).choose (k - 2) : ℝ) * ((Y.card - k - 2).choose (r - 2) : ℝ)) /
            (D1 * D2)
          = (((Y.card - r - 2).choose (k - 2) : ℝ) / D1) *
            (((Y.card - k - 2).choose (r - 2) : ℝ) / D2) := by ring
        _ = (((k * (k - 1) : ℕ) : ℝ) / (((Y.card - r) * (Y.card - r - 1) : ℕ) : ℝ)) *
            (((r * (r - 1) : ℕ) : ℝ) / (((Y.card - k) * (Y.card - k - 1) : ℕ) : ℝ)) := by
            dsimp [D1, D2]; rw [hr1, hr2]
        _ = s2 := by dsimp [s2, sigma2Sq]; push_cast; ring
    field_simp [hD12ne] at hrat ⊢
    linarith
  have hbound : (s2 - mu) * (D1 * D2) ≤ s2 * (D1 * D2) := by
    linarith [hlam, hprod, hs2_eq]
  have hD12pos : 0 < D1 * D2 := mul_pos hD1pos hD2pos
  nlinarith

/-- Main bipartite singular-value inequality over `ℚ`:
for any `f : Finset α → ℚ` on `Y.powersetCard k`,
`E_r[(B (f - μ))^2] ≤ σ₁² E_k[(f^{=1})^2] + σ₂² E_k[(f^{≥2})^2]`. -/
theorem bipartite_spectral_bound (Y : Finset α) (k r : ℕ)
    (hk : 1 ≤ k) (hkr : k ≤ r) (hy : k + r + 1 ≤ Y.card)
    (f : Finset α → ℚ) :
    expect Y r (fun E => (bipartiteOp Y k r (fun T => f T - expect Y k f) E) ^ 2) ≤
      sigma1Sq Y.card k r * expect Y k (fun T => (proj1 Y k f T) ^ 2) +
      sigma2Sq Y.card k r * expect Y k (fun T => (projGe2 Y k f T) ^ 2) := by
  classical
  let g : Finset α → ℚ := fun T => f T - expect Y k f
  have hNposNat : 0 < Y.card.choose k := Nat.choose_pos (by omega : k ≤ Y.card)
  have hMposNat : 0 < Y.card.choose r := Nat.choose_pos (by omega : r ≤ Y.card)
  have hC2posNat : 0 < (Y.card - 2).choose (k - 1) := Nat.choose_pos (by omega : k - 1 ≤ Y.card - 2)
  have hD1posNat : 0 < (Y.card - r).choose k := Nat.choose_pos (by omega : k ≤ Y.card - r)
  have hD2posNat : 0 < (Y.card - k).choose r := Nat.choose_pos (by omega : r ≤ Y.card - k)
  have hsum_g : ∑ T ∈ Y.powersetCard k, g T = 0 := by
    dsimp [g]
    rw [sum_sub_distrib, sum_const, card_powersetCard, nsmul_eq_mul]
    unfold expect
    have hc : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast hNposNat.ne'
    field_simp [hc]; ring
  have hcoeff_g : ∀ i ∈ Y,
      (∑ U ∈ Y.powersetCard k, if i ∈ U then g U else 0) =
      ((Y.card - 2).choose (k - 1) : ℚ) * level1Coeff Y k f i := by
    intro i hi
    unfold level1Coeff
    have hC2ne : ((Y.card - 2).choose (k - 1) : ℚ) ≠ 0 := by exact_mod_cast hC2posNat.ne'
    have hconst : (∑ U ∈ Y.powersetCard k, if i ∈ U then expect Y k f else 0) =
        (k : ℚ) / (Y.card : ℚ) * ∑ U ∈ Y.powersetCard k, f U := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_mem_powersetCard Y k i hi hk]
      unfold expect
      have hrat := choose_pred_eq_mul_div (R := ℚ) Y.card k hk (by omega)
      calc ((Y.card - 1).choose (k - 1) : ℚ) *
            ((∑ U ∈ Y.powersetCard k, f U) / (Y.card.choose k : ℚ))
          = (((Y.card - 1).choose (k - 1) : ℚ) / (Y.card.choose k : ℚ)) *
              (∑ U ∈ Y.powersetCard k, f U) := by ring
        _ = (k : ℚ) / (Y.card : ℚ) * (∑ U ∈ Y.powersetCard k, f U) := by rw [hrat]
    have hsplit : (∑ U ∈ Y.powersetCard k, if i ∈ U then g U else 0) =
        (∑ U ∈ Y.powersetCard k, if i ∈ U then f U else 0) -
        (∑ U ∈ Y.powersetCard k, if i ∈ U then expect Y k f else 0) := by
      dsimp [g]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro U _; split_ifs <;> ring
    rw [hsplit, hconst]
    field_simp [hC2ne]
  let v : Row Y k → ℝ := fun T => (g T.val : ℝ)
  have hpsd := (gapMat_posSemidef Y k r hk hkr hy).dotProduct_mulVec_nonneg v
  have hvsum : ∑ U : Row Y k, v U = 0 := by
    dsimp only [v]
    rw [sum_coe_sort (Y.powersetCard k) (fun T => (g T : ℝ)), ← Rat.cast_sum, hsum_g, Rat.cast_zero]
  let s1 : ℝ := (sigma1Sq Y.card k r : ℝ)
  let s2 : ℝ := (sigma2Sq Y.card k r : ℝ)
  let N : ℝ := (Y.card.choose k : ℝ)
  let M : ℝ := (Y.card.choose r : ℝ)
  let C2 : ℝ := ((Y.card - 2).choose (k - 1) : ℝ)
  let D1 : ℝ := ((Y.card - r).choose k : ℝ)
  let D2 : ℝ := ((Y.card - k).choose r : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast hNposNat
  have hMpos : 0 < M := by dsimp only [M]; exact_mod_cast hMposNat
  have hC2ne : C2 ≠ 0 := by dsimp only [C2]; exact_mod_cast hC2posNat.ne'
  have hD1ne : D1 ≠ 0 := by dsimp only [D1]; exact_mod_cast hD1posNat.ne'
  have hD2ne : D2 ≠ 0 := by dsimp only [D2]; exact_mod_cast hD2posNat.ne'
  have hmulVec (T : Row Y k) :
      (gapMat Y k r *ᵥ v) T =
      s2 * v T + (s1 - s2) * (proj1 Y k f T.val : ℝ) -
      (∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2) := by
    change (∑ U : Row Y k, gapMat Y k r T U * v U) = _
    unfold gapMat
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul]
    have h1 : (∑ U : Row Y k, if T = U then s2 * v U else 0) = s2 * v T := by simp
    have h2 : (∑ U : Row Y k, (1 - s2) / N * v U) = 0 := by
      rw [← mul_sum, hvsum, mul_zero]
    have h3 : (∑ U : Row Y k,
        (s1 - s2) / C2 * (((T.val ∩ U.val).card : ℝ) - (k : ℝ) ^ 2 / (Y.card : ℝ)) * v U) =
        (s1 - s2) * (proj1 Y k f T.val : ℝ) := by
      simp_rw [mul_assoc, ← mul_sum, sum_card_inter_mul, hvsum, mul_zero, sub_zero]
      have hproj : (∑ i ∈ T.val, ∑ U : Row Y k, if i ∈ U.val then v U else 0) =
          C2 * (proj1 Y k f T.val : ℝ) := by
        unfold proj1
        rw [Rat.cast_sum, mul_sum]
        apply sum_congr rfl
        intro i hi
        have hiY : i ∈ Y := (mem_powersetCard.mp T.property).1 hi
        have hmi : (∑ U : Row Y k, if i ∈ U.val then v U else 0) =
            ((∑ U ∈ Y.powersetCard k, if i ∈ U then g U else 0 : ℚ) : ℝ) := by
          dsimp only [v]
          rw [sum_coe_sort (Y.powersetCard k) (fun U => if i ∈ U then (g U : ℝ) else 0),
            Rat.cast_sum]
          apply sum_congr rfl; intro U _; split_ifs <;> simp
        rw [hmi, hcoeff_g i hiY, Rat.cast_mul]
        push_cast; rfl
      rw [hproj]
      field_simp [hC2ne]
    have h4 : (∑ U : Row Y k, twoStep Y k r T U / (D1 * D2) * v U) =
        (∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2) := by
      simp_rw [div_mul_eq_mul_div, ← sum_div]
    dsimp only [s1, s2, N, C2, D1, D2] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4]; ring
  have hquad : star v ⬝ᵥ (gapMat Y k r *ᵥ v) =
      s2 * (∑ T : Row Y k, (v T) ^ 2) +
      (s1 - s2) * (∑ T : Row Y k, v T * (proj1 Y k f T.val : ℝ)) -
      (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) := by
    change (∑ T : Row Y k, (star v) T * (gapMat Y k r *ᵥ v) T) = _
    simp only [Pi.star_apply, star_trivial, hmulVec]
    have hterm : ∀ T : Row Y k,
        v T * (s2 * v T + (s1 - s2) * (proj1 Y k f T.val : ℝ) -
          (∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2)) =
        s2 * (v T) ^ 2 + (s1 - s2) * (v T * (proj1 Y k f T.val : ℝ)) -
        (v T * ∑ U : Row Y k, twoStep Y k r T U * v U) / (D1 * D2) := fun T => by ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div]
    congr 1
    rw [twoStep_quad]
    have hB : ∀ E ∈ Y.powersetCard r,
        (∑ T : Row Y k, if Disjoint E T.val then v T else 0) ^ 2 =
        D1 ^ 2 * (bipartiteOp Y k r g E : ℝ) ^ 2 := by
      intro E _
      have hsumE : (∑ T : Row Y k, if Disjoint E T.val then v T else 0) =
          D1 * (bipartiteOp Y k r g E : ℝ) := by
        unfold bipartiteOp
        rw [Rat.cast_div, Rat.cast_sum]
        have hsum_eq : (∑ T : Row Y k, if Disjoint E T.val then v T else 0) =
            ∑ T ∈ Y.powersetCard k, ((if Disjoint E T then g T else 0 : ℚ) : ℝ) := by
          dsimp only [v]
          rw [sum_coe_sort (Y.powersetCard k) (fun T => if Disjoint E T then (g T : ℝ) else 0)]
          apply sum_congr rfl; intro T _; split_ifs <;> simp
        rw [hsum_eq]
        have hD1_eq : (((Y.card - r).choose k : ℚ) : ℝ) = D1 := by dsimp [D1]; push_cast; rfl
        rw [hD1_eq]
        field_simp [hD1ne]
      rw [hsumE]; ring
    rw [sum_congr rfl hB, ← mul_sum]
    field_simp [hD1ne, hD2ne]
  rw [hquad] at hpsd
  have hv_p1 : (∑ T : Row Y k, v T * (proj1 Y k f T.val : ℝ)) =
      ∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ) := by
    have hq : ∑ T ∈ Y.powersetCard k, g T * proj1 Y k f T =
        ∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2 := by
      have hm := expect_mul_proj1 Y k hk (by omega) f
      unfold expect at hm
      have hNneQ : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast hNposNat.ne'
      have hfq : ∑ T ∈ Y.powersetCard k, f T * proj1 Y k f T =
          ∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2 := by
        exact (div_left_inj' hNneQ).mp hm
      have hdiff : ∑ T ∈ Y.powersetCard k, g T * proj1 Y k f T =
          (∑ T ∈ Y.powersetCard k, f T * proj1 Y k f T) -
          expect Y k f * ∑ T ∈ Y.powersetCard k, proj1 Y k f T := by
        dsimp [g]; simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum]
      rw [hdiff, sum_proj1_eq_zero Y k hk (by omega) f, mul_zero, sub_zero, hfq]
    dsimp only [v]
    rw [sum_coe_sort (Y.powersetCard k) (fun T => (g T : ℝ) * (proj1 Y k f T : ℝ))]
    have h1 : (∑ T ∈ Y.powersetCard k, (g T : ℝ) * (proj1 Y k f T : ℝ)) =
        ((∑ T ∈ Y.powersetCard k, g T * proj1 Y k f T : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; apply sum_congr rfl; intro T _; push_cast; rfl
    rw [h1, hq, Rat.cast_sum]
    apply sum_congr rfl; intro T _; push_cast; rfl
  have hv_sq : (∑ T : Row Y k, (v T) ^ 2) =
      (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ)) +
      (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ)) := by
    have hpyth := expect_sub_mean_sq_eq Y k hk (by omega) f
    unfold expect at hpyth
    have hNneQ : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast hNposNat.ne'
    have hq : ∑ T ∈ Y.powersetCard k, (g T) ^ 2 =
        (∑ T ∈ Y.powersetCard k, (proj1 Y k f T) ^ 2) +
        (∑ T ∈ Y.powersetCard k, (projGe2 Y k f T) ^ 2) := by
      rw [← add_div] at hpyth
      exact (div_left_inj' hNneQ).mp hpyth
    dsimp only [v]
    rw [sum_coe_sort (Y.powersetCard k) (fun T => (g T : ℝ) ^ 2)]
    have h1 : (∑ T ∈ Y.powersetCard k, (g T : ℝ) ^ 2) =
        ((∑ T ∈ Y.powersetCard k, (g T) ^ 2 : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; apply sum_congr rfl; intro T _; push_cast; rfl
    rw [h1, hq, Rat.cast_add, Rat.cast_sum, Rat.cast_sum]
    congr 1 <;> (apply sum_congr rfl; intro T _; push_cast; rfl)
  rw [hv_p1, hv_sq] at hpsd
  have hreal_sum :
      (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) ≤
      s1 * (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ)) +
      s2 * (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ)) := by
    linarith
  have hdivN := div_le_div_of_nonneg_right hreal_sum hNpos.le
  have hcomm : N * D2 = M * D1 := by
    dsimp [N, M, D1, D2]
    exact_mod_cast choose_mul_choose_comm Y.card k r (by omega)
  have hlhs_eq :
      (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) / N =
      (expect Y r (fun E => (bipartiteOp Y k r g E) ^ 2) : ℝ) := by
    unfold expect
    rw [Rat.cast_div, Rat.cast_sum]
    have hM_eq : ((Y.card.choose r : ℚ) : ℝ) = M := by dsimp [M]; push_cast; rfl
    rw [hM_eq]
    have hsum_eq : (∑ E ∈ Y.powersetCard r, ((bipartiteOp Y k r g E ^ 2 : ℚ) : ℝ)) =
        ∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2 := by
      apply sum_congr rfl; intro E _; push_cast; rfl
    rw [hsum_eq]
    have hNne : N ≠ 0 := hNpos.ne'
    have hMne : M ≠ 0 := hMpos.ne'
    have hratio : (D1 / D2) / N = 1 / M := by
      field_simp [hD2ne, hNne, hMne]
      linarith [hcomm]
    calc (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (D1 / D2) / N
        = (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * ((D1 / D2) / N) := by ring
      _ = (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) * (1 / M) := by rw [hratio]
      _ = (∑ E ∈ Y.powersetCard r, (bipartiteOp Y k r g E : ℝ) ^ 2) / M := by ring
  have hrhs_eq :
      (s1 * (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ)) +
       s2 * (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ))) / N =
      ((sigma1Sq Y.card k r * expect Y k (fun T => (proj1 Y k f T) ^ 2) +
        sigma2Sq Y.card k r * expect Y k (fun T => (projGe2 Y k f T) ^ 2) : ℚ) : ℝ) := by
    unfold expect
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_div, Rat.cast_div,
      Rat.cast_sum, Rat.cast_sum]
    have hN_eq : ((Y.card.choose k : ℚ) : ℝ) = N := by dsimp [N]; push_cast; rfl
    rw [hN_eq]
    have hs1 : (∑ T ∈ Y.powersetCard k, ((proj1 Y k f T ^ 2 : ℚ) : ℝ)) =
        ∑ T ∈ Y.powersetCard k, ((proj1 Y k f T) ^ 2 : ℝ) := by
      apply sum_congr rfl; intro T _; push_cast; rfl
    have hs2 : (∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T ^ 2 : ℚ) : ℝ)) =
        ∑ T ∈ Y.powersetCard k, ((projGe2 Y k f T) ^ 2 : ℝ) := by
      apply sum_congr rfl; intro T _; push_cast; rfl
    rw [hs1, hs2]
    dsimp [s1, s2]; ring
  rw [hlhs_eq, hrhs_eq] at hdivN
  exact_mod_cast hdivN

end RealSpectral

end Erdos1020.Neon.StarSpectralLean

namespace Erdos1020.Neon.StarSpectralLean

open Finset

section FallingRatios

/-- Falling-factorial expectation probabilities `q_j = (k)_j / (y)_j` for `j = 1, 2, 3, 4`. -/
def q1 (y k : ℕ) : ℚ := (k : ℚ) / (y : ℚ)

def q2 (y k : ℕ) : ℚ :=
  ((k * (k - 1) : ℕ) : ℚ) / ((y * (y - 1) : ℕ) : ℚ)

def q3 (y k : ℕ) : ℚ :=
  ((k * (k - 1) * (k - 2) : ℕ) : ℚ) / ((y * (y - 1) * (y - 2) : ℕ) : ℚ)

def q4 (y k : ℕ) : ℚ :=
  ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℚ) /
    ((y * (y - 1) * (y - 2) * (y - 3) : ℕ) : ℚ)

lemma q1_nonneg (y k : ℕ) : 0 ≤ q1 y k := by unfold q1; positivity
lemma q2_nonneg (y k : ℕ) : 0 ≤ q2 y k := by unfold q2; positivity
lemma q3_nonneg (y k : ℕ) : 0 ≤ q3 y k := by unfold q3; positivity
lemma q4_nonneg (y k : ℕ) : 0 ≤ q4 y k := by unfold q4; positivity

lemma q1_le_one_third (y k : ℕ) (hy : 3 * k ≤ y) : q1 y k ≤ 1 / 3 := by
  unfold q1
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hypos : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
    rw [div_le_div_iff₀ hypos (by norm_num : (0 : ℚ) < 3)]
    have hq : (3 : ℚ) * (k : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy
    linarith

lemma q2_le_mul_q1 (y k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ y) :
    q2 y k ≤ q1 y k * q1 y k := by
  unfold q2 q1
  have hy0 : (0 : ℚ) < y := by exact_mod_cast (show 0 < y by omega)
  have hden : (0 : ℚ) < ((y * (y - 1) : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [div_mul_div_comm, div_le_div_iff₀ hden (mul_pos hy0 hy0)]
  have hnat : k * (k - 1) * (y * y) ≤ k * k * (y * (y - 1)) := by
    have h1 : (k - 1) * y ≤ k * (y - 1) := by
      zify [show 1 ≤ k by omega, show 1 ≤ y by omega]
      nlinarith
    calc k * (k - 1) * (y * y) = (k * y) * ((k - 1) * y) := by ring
      _ ≤ (k * y) * (k * (y - 1)) := Nat.mul_le_mul_left _ h1
      _ = k * k * (y * (y - 1)) := by ring
  exact_mod_cast hnat

lemma q3_le_mul_q2 (y k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ y) :
    q3 y k ≤ q1 y k * q2 y k := by
  by_cases hk2 : k < 2
  · have hk1 : k = 1 := by omega
    subst hk1; unfold q3 q2; simp
  · unfold q3 q2 q1
    have hden3 : (0 : ℚ) < ((y * (y - 1) * (y - 2) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hden2 : (0 : ℚ) < (y : ℚ) * ((y * (y - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    rw [div_mul_div_comm, div_le_div_iff₀ hden3 hden2]
    have hnat : k * (k - 1) * (k - 2) * (y * (y * (y - 1))) ≤
        k * (k * (k - 1)) * (y * (y - 1) * (y - 2)) := by
      have h1 : (k - 2) * y ≤ k * (y - 2) := by
        zify [show 2 ≤ k by omega, show 2 ≤ y by omega]
        nlinarith
      calc k * (k - 1) * (k - 2) * (y * (y * (y - 1)))
          = (k * (k - 1) * y * (y - 1)) * ((k - 2) * y) := by ring
        _ ≤ (k * (k - 1) * y * (y - 1)) * (k * (y - 2)) := Nat.mul_le_mul_left _ h1
        _ = k * (k * (k - 1)) * (y * (y - 1) * (y - 2)) := by ring
    exact_mod_cast hnat

lemma q4_le_mul_q3 (y k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ y) :
    q4 y k ≤ q1 y k * q3 y k := by
  by_cases hk3 : k < 3
  · have : k - 2 = 0 := by omega
    unfold q4 q3; simp [this]
  · unfold q4 q3 q1
    have hden4 : (0 : ℚ) < ((y * (y - 1) * (y - 2) * (y - 3) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hden3 : (0 : ℚ) < (y : ℚ) * ((y * (y - 1) * (y - 2) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (by omega)
        (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    rw [div_mul_div_comm, div_le_div_iff₀ hden4 hden3]
    have hnat : k * (k - 1) * (k - 2) * (k - 3) * (y * (y * (y - 1) * (y - 2))) ≤
        k * (k * (k - 1) * (k - 2)) * (y * (y - 1) * (y - 2) * (y - 3)) := by
      have h1 : (k - 3) * y ≤ k * (y - 3) := by
        zify [show 3 ≤ k by omega, show 3 ≤ y by omega]
        nlinarith
      calc k * (k - 1) * (k - 2) * (k - 3) * (y * (y * (y - 1) * (y - 2)))
          = (k * (k - 1) * (k - 2) * y * (y - 1) * (y - 2)) * ((k - 3) * y) := by ring
        _ ≤ (k * (k - 1) * (k - 2) * y * (y - 1) * (y - 2)) * (k * (y - 3)) :=
            Nat.mul_le_mul_left _ h1
        _ = k * (k * (k - 1) * (k - 2)) * (y * (y - 1) * (y - 2) * (y - 3)) := by ring
    exact_mod_cast hnat

lemma choose_pred3_eq_mul_div (a b : ℕ) (hb : 3 ≤ b) (hab : b ≤ a) :
    ((a - 3).choose (b - 3) : ℚ) / (a.choose b : ℚ) =
      ((b * (b - 1) * (b - 2) : ℕ) : ℚ) / ((a * (a - 1) * (a - 2) : ℕ) : ℚ) := by
  have h1 := choose_pred2_eq_mul_div (R := ℚ) a b (by omega) hab
  have h2 := choose_pred_eq_mul_div (R := ℚ) (a - 2) (b - 2) (by omega) (by omega)
  rw [show a - 2 - 1 = a - 3 by omega, show b - 2 - 1 = b - 3 by omega] at h2
  have hc2 : ((a - 2).choose (b - 2) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b - 2 ≤ a - 2)).ne'
  calc ((a - 3).choose (b - 3) : ℚ) / (a.choose b : ℚ)
      = (((a - 3).choose (b - 3) : ℚ) / ((a - 2).choose (b - 2) : ℚ)) *
          (((a - 2).choose (b - 2) : ℚ) / (a.choose b : ℚ)) := by
        field_simp [hc2]
    _ = ((b - 2 : ℕ) : ℚ) / ((a - 2 : ℕ) : ℚ) *
          (((b * (b - 1) : ℕ) : ℚ) / ((a * (a - 1) : ℕ) : ℚ)) := by rw [h2, h1]
    _ = ((b * (b - 1) * (b - 2) : ℕ) : ℚ) / ((a * (a - 1) * (a - 2) : ℕ) : ℚ) := by
        push_cast; ring

lemma choose_pred4_eq_mul_div (a b : ℕ) (hb : 4 ≤ b) (hab : b ≤ a) :
    ((a - 4).choose (b - 4) : ℚ) / (a.choose b : ℚ) =
      ((b * (b - 1) * (b - 2) * (b - 3) : ℕ) : ℚ) /
        ((a * (a - 1) * (a - 2) * (a - 3) : ℕ) : ℚ) := by
  have h1 := choose_pred3_eq_mul_div a b (by omega) hab
  have h2 := choose_pred_eq_mul_div (R := ℚ) (a - 3) (b - 3) (by omega) (by omega)
  rw [show a - 3 - 1 = a - 4 by omega, show b - 3 - 1 = b - 4 by omega] at h2
  have hc3 : ((a - 3).choose (b - 3) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : b - 3 ≤ a - 3)).ne'
  calc ((a - 4).choose (b - 4) : ℚ) / (a.choose b : ℚ)
      = (((a - 4).choose (b - 4) : ℚ) / ((a - 3).choose (b - 3) : ℚ)) *
          (((a - 3).choose (b - 3) : ℚ) / (a.choose b : ℚ)) := by
        field_simp [hc3]
    _ = ((b - 3 : ℕ) : ℚ) / ((a - 3 : ℕ) : ℚ) *
          (((b * (b - 1) * (b - 2) : ℕ) : ℚ) / ((a * (a - 1) * (a - 2) : ℕ) : ℚ)) := by
        rw [h2, h1]
    _ = ((b * (b - 1) * (b - 2) * (b - 3) : ℕ) : ℚ) /
          ((a * (a - 1) * (a - 2) * (a - 3) : ℕ) : ℚ) := by
        push_cast; ring

end FallingRatios

section DistinctTupleIdentities

variable {α : Type*} [DecidableEq α]

private def psum (a : α → ℚ) (m : ℕ) (S : Finset α) : ℚ := ∑ i ∈ S, (a i) ^ m

private def D11 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, a i * a j

private def D21 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * a j

private def D31 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 3 * a j

private def D22 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * (a j) ^ 2

private def D111 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l

private def D211 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l

private def D1111 (a : α → ℚ) (S : Finset α) : ℚ :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
    ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m

private lemma sum_erase_eq (S : Finset α) (f : α → ℚ) {i : α} (hi : i ∈ S) :
    ∑ j ∈ S.erase i, f j = (∑ j ∈ S, f j) - f i := by
  have h := add_sum_erase S f hi
  linarith

private lemma D11_eq (a : α → ℚ) (S : Finset α) :
    D11 a S = (psum a 1 S) ^ 2 - psum a 2 S := by
  unfold D11 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, a i * a j = a i * ((∑ j ∈ S, a j) - a i) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S a hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, a i * ((∑ j ∈ S, a j) - a i) = a i * (∑ j ∈ S, a j) - (a i) ^ 2 := fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, pow_one, sq]

private lemma D21_eq (a : α → ℚ) (S : Finset α) :
    D21 a S = psum a 2 S * psum a 1 S - psum a 3 S := by
  unfold D21 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * a j = (a i) ^ 2 * ((∑ j ∈ S, a j) - a i) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S a hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, (a i) ^ 2 * ((∑ j ∈ S, a j) - a i) = (a i) ^ 2 * (∑ j ∈ S, a j) - (a i) ^ 3 :=
    fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, pow_one]

private lemma D31_eq (a : α → ℚ) (S : Finset α) :
    D31 a S = psum a 3 S * psum a 1 S - psum a 4 S := by
  unfold D31 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 3 * a j = (a i) ^ 3 * ((∑ j ∈ S, a j) - a i) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S a hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, (a i) ^ 3 * ((∑ j ∈ S, a j) - a i) = (a i) ^ 3 * (∑ j ∈ S, a j) - (a i) ^ 4 :=
    fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, pow_one]

private lemma D22_eq (a : α → ℚ) (S : Finset α) :
    D22 a S = (psum a 2 S) ^ 2 - psum a 4 S := by
  unfold D22 psum
  have h1 : ∀ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * (a j) ^ 2 =
      (a i) ^ 2 * ((∑ j ∈ S, (a j) ^ 2) - (a i) ^ 2) := by
    intro i hi; rw [← mul_sum, sum_erase_eq S (fun j => (a j) ^ 2) hi]
  rw [sum_congr rfl h1]
  have h2 : ∀ i, (a i) ^ 2 * ((∑ j ∈ S, (a j) ^ 2) - (a i) ^ 2) =
      (a i) ^ 2 * (∑ j ∈ S, (a j) ^ 2) - (a i) ^ 4 := fun i => by ring
  simp_rw [h2, sum_sub_distrib, ← sum_mul, sq]

private lemma D111_eq (a : α → ℚ) (S : Finset α) :
    D111 a S = (psum a 1 S) ^ 3 - 3 * psum a 2 S * psum a 1 S + 2 * psum a 3 S := by
  unfold D111
  have hinner : ∀ i ∈ S, ∀ j ∈ S.erase i,
      ∑ l ∈ (S.erase i).erase j, a i * a j * a l =
      a i * a j * (psum a 1 S - a i - a j) := by
    intro i hi j hj
    rw [← mul_sum, sum_erase_eq (S.erase i) a hj, sum_erase_eq S a hi]
    unfold psum; simp only [pow_one]
  have h1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l) =
      psum a 1 S * D11 a S - D21 a S - (∑ i ∈ S, ∑ j ∈ S.erase i, a i * (a j) ^ 2) := by
    have hrw : ∀ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l =
        psum a 1 S * (∑ j ∈ S.erase i, a i * a j) - (∑ j ∈ S.erase i, (a i) ^ 2 * a j) -
        (∑ j ∈ S.erase i, a i * (a j) ^ 2) := by
      intro i hi
      rw [sum_congr rfl (hinner i hi)]
      have hterm : ∀ j, a i * a j * (psum a 1 S - a i - a j) =
          psum a 1 S * (a i * a j) - (a i) ^ 2 * a j - a i * (a j) ^ 2 := fun j => by ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum]
    rw [sum_congr rfl hrw, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  have hsym : (∑ i ∈ S, ∑ j ∈ S.erase i, a i * (a j) ^ 2) = D21 a S := by
    unfold D21
    have hswap : (∑ i ∈ S, ∑ j ∈ S.erase i, a i * (a j) ^ 2) =
        ∑ i ∈ S, ∑ j ∈ S, if j ≠ i then a i * (a j) ^ 2 else 0 := by
      apply sum_congr rfl; intro i _; rw [← sum_filter, filter_ne']
    have hswap2 : (∑ i ∈ S, ∑ j ∈ S.erase i, (a i) ^ 2 * a j) =
        ∑ i ∈ S, ∑ j ∈ S, if j ≠ i then (a i) ^ 2 * a j else 0 := by
      apply sum_congr rfl; intro i _; rw [← sum_filter, filter_ne']
    rw [hswap, hswap2, sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    have hc : j ≠ i ↔ i ≠ j := ne_comm
    by_cases h : i ≠ j <;> simp [h, hc, mul_comm]
  rw [h1, hsym, D11_eq, D21_eq]
  ring

private lemma D211_eq (a : α → ℚ) (S : Finset α) :
    D211 a S = psum a 2 S * (psum a 1 S) ^ 2 - (psum a 2 S) ^ 2 -
      2 * psum a 3 S * psum a 1 S + 2 * psum a 4 S := by
  unfold D211
  have hinner : ∀ i ∈ S, ∀ j ∈ S.erase i,
      ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l =
      (a i) ^ 2 * a j * (psum a 1 S - a i - a j) := by
    intro i hi j hj
    rw [← mul_sum, sum_erase_eq (S.erase i) a hj, sum_erase_eq S a hi]
    unfold psum; simp only [pow_one]
  have h1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l) =
      psum a 1 S * D21 a S - D31 a S - D22 a S := by
    have hrw : ∀ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l =
        psum a 1 S * (∑ j ∈ S.erase i, (a i) ^ 2 * a j) - (∑ j ∈ S.erase i, (a i) ^ 3 * a j) -
        (∑ j ∈ S.erase i, (a i) ^ 2 * (a j) ^ 2) := by
      intro i hi
      rw [sum_congr rfl (hinner i hi)]
      have hterm : ∀ j, (a i) ^ 2 * a j * (psum a 1 S - a i - a j) =
          psum a 1 S * ((a i) ^ 2 * a j) - (a i) ^ 3 * a j - (a i) ^ 2 * (a j) ^ 2 :=
        fun j => by ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum]
    rw [sum_congr rfl hrw, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  rw [h1, D21_eq, D31_eq, D22_eq]
  ring

private lemma triple_swap_symm (S : Finset α) (f : α → α → α → ℚ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, f i j l) =
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then f i j l else 0 := by
  apply sum_congr rfl; intro i _
  have h1 : ∀ j ∈ S.erase i,
      (∑ l ∈ (S.erase i).erase j, f i j l) =
      ∑ l ∈ S, if i ≠ l ∧ j ≠ l then f i j l else 0 := by
    intro j _
    rw [← sum_filter]
    congr 1; ext l
    simp only [mem_erase, mem_filter]
    tauto
  rw [sum_congr rfl h1]
  rw [← filter_ne' S i, sum_filter]
  apply sum_congr rfl; intro j _
  by_cases hji : j ≠ i
  · rw [if_pos hji]
    apply sum_congr rfl; intro l _
    have hij : i ≠ j := hji.symm
    by_cases h : i ≠ l ∧ j ≠ l
    · rw [if_pos h, if_pos ⟨hij, h⟩]
    · rw [if_neg h, if_neg (fun ⟨_, h'⟩ => h h')]
  · rw [if_neg hji]
    symm
    apply sum_eq_zero; intro l _
    rw [if_neg (fun ⟨hij, _⟩ => hji hij.symm)]

private lemma D1111_eq (a : α → ℚ) (S : Finset α) :
    D1111 a S = (psum a 1 S) ^ 4 - 6 * psum a 2 S * (psum a 1 S) ^ 2 +
      8 * psum a 3 S * psum a 1 S + 3 * (psum a 2 S) ^ 2 - 6 * psum a 4 S := by
  unfold D1111
  have hinner : ∀ i ∈ S, ∀ j ∈ S.erase i, ∀ l ∈ (S.erase i).erase j,
      ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m =
      a i * a j * a l * (psum a 1 S - a i - a j - a l) := by
    intro i hi j hj l hl
    rw [← mul_sum, sum_erase_eq ((S.erase i).erase j) a hl,
      sum_erase_eq (S.erase i) a hj, sum_erase_eq S a hi]
    unfold psum; simp only [pow_one]
  have h1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
        ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m) =
      psum a 1 S * D111 a S - D211 a S -
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) -
      (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) := by
    have hrw : ∀ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
          ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m =
        psum a 1 S * (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * a l) -
        (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l) -
        (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) -
        (∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) := by
      intro i hi
      have hrw2 : ∀ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j,
            ∑ m ∈ ((S.erase i).erase j).erase l, a i * a j * a l * a m =
          psum a 1 S * (∑ l ∈ (S.erase i).erase j, a i * a j * a l) -
          (∑ l ∈ (S.erase i).erase j, (a i) ^ 2 * a j * a l) -
          (∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) -
          (∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) := by
        intro j hj
        rw [sum_congr rfl (hinner i hi j hj)]
        have hterm : ∀ l, a i * a j * a l * (psum a 1 S - a i - a j - a l) =
            psum a 1 S * (a i * a j * a l) - (a i) ^ 2 * a j * a l -
            a i * (a j) ^ 2 * a l - a i * a j * (a l) ^ 2 := fun l => by ring
        simp_rw [hterm, sum_sub_distrib, ← mul_sum]
      rw [sum_congr rfl hrw2, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rw [sum_congr rfl hrw, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  have hsym1 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * (a j) ^ 2 * a l) =
      D211 a S := by
    unfold D211
    rw [triple_swap_symm, triple_swap_symm, sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro l _
    by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩]; ring
    · rw [if_neg h, if_neg (fun ⟨a, b, c⟩ => h ⟨a.symm, c, b⟩)]
  have hsym2 : (∑ i ∈ S, ∑ j ∈ S.erase i, ∑ l ∈ (S.erase i).erase j, a i * a j * (a l) ^ 2) =
      D211 a S := by
    unfold D211
    rw [triple_swap_symm, triple_swap_symm]
    calc (∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then a i * a j * (a l) ^ 2 else 0)
        = ∑ i ∈ S, ∑ l ∈ S, ∑ j ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then a i * a j * (a l) ^ 2 else 0 := by
          apply sum_congr rfl; intro i _; exact sum_comm
      _ = ∑ l ∈ S, ∑ i ∈ S, ∑ j ∈ S, if i ≠ j ∧ i ≠ l ∧ j ≠ l then a i * a j * (a l) ^ 2 else 0 :=
          sum_comm
      _ = ∑ l ∈ S, ∑ i ∈ S, ∑ j ∈ S, if l ≠ i ∧ l ≠ j ∧ i ≠ j then (a l) ^ 2 * a i * a j else 0 := by
          apply sum_congr rfl; intro l _
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro j _
          by_cases h : i ≠ j ∧ i ≠ l ∧ j ≠ l
          · rw [if_pos h, if_pos ⟨h.2.1.symm, h.2.2.symm, h.1⟩]; ring
          · rw [if_neg h, if_neg (fun ⟨a, b, c⟩ => h ⟨c, a.symm, b.symm⟩)]
  rw [h1, hsym1, hsym2, D111_eq, D211_eq]
  ring

private lemma pow4_decomp (a : α → ℚ) (S : Finset α) :
    (psum a 1 S) ^ 4 =
      psum a 4 S + 4 * D31 a S + 3 * D22 a S + 6 * D211 a S + D1111 a S := by
  rw [D31_eq, D22_eq, D211_eq, D1111_eq]
  ring

private lemma pow2_decomp (a : α → ℚ) (S : Finset α) :
    (psum a 1 S) ^ 2 = psum a 2 S + D11 a S := by
  rw [D11_eq]; ring

end DistinctTupleIdentities

section Moments

variable {α : Type*} [DecidableEq α]

private lemma card_filter_subset_powersetCard (Y U : Finset α) (k : ℕ) (hUY : U ⊆ Y) :
    ((Y.powersetCard k).filter (U ⊆ ·)).card =
      if k < U.card then 0 else (Y.card - U.card).choose (k - U.card) := by
  split_ifs with hlt
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro T hT
    obtain ⟨hTc, hUT⟩ := mem_filter.mp hT
    have hcard := card_le_card hUT
    rw [(mem_powersetCard.mp hTc).2] at hcard
    omega
  · exact Finset.card_filter_powersetCard_subset U Y k hUY (by omega)

private lemma expect_indicator_subset (Y U : Finset α) (k : ℕ) (hUY : U ⊆ Y)
    (hk : 1 ≤ k) (hy : k ≤ Y.card) :
    ((Y.powersetCard k).filter (U ⊆ ·)).card / (Y.card.choose k : ℚ) =
      if U.card = 1 then q1 Y.card k
      else if U.card = 2 then q2 Y.card k
      else if U.card = 3 then q3 Y.card k
      else if U.card = 4 then q4 Y.card k
      else ((Y.powersetCard k).filter (U ⊆ ·)).card / (Y.card.choose k : ℚ) := by
  split_ifs with h1 h2 h3 h4
  · rw [card_filter_subset_powersetCard Y U k hUY, h1, if_neg (by omega : ¬ k < 1)]
    exact choose_pred_eq_mul_div (R := ℚ) Y.card k hk hy
  · rw [card_filter_subset_powersetCard Y U k hUY, h2]
    by_cases hk2 : k < 2
    · rw [if_pos hk2, Nat.cast_zero, zero_div]
      have hk1 : k = 1 := by omega
      subst hk1; unfold q2; simp
    · rw [if_neg hk2]
      exact choose_pred2_eq_mul_div (R := ℚ) Y.card k (by omega) hy
  · rw [card_filter_subset_powersetCard Y U k hUY, h3]
    by_cases hk3 : k < 3
    · rw [if_pos hk3, Nat.cast_zero, zero_div]
      have : k - 2 = 0 := by omega
      unfold q3; simp [this]
    · rw [if_neg hk3]
      exact choose_pred3_eq_mul_div Y.card k (by omega) hy
  · rw [card_filter_subset_powersetCard Y U k hUY, h4]
    by_cases hk4 : k < 4
    · rw [if_pos hk4, Nat.cast_zero, zero_div]
      have : k - 3 = 0 := by omega
      unfold q4; simp [this]
    · rw [if_neg hk4]
      exact choose_pred4_eq_mul_div Y.card k (by omega) hy
  · rfl

private lemma expect_single_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, f i) = q1 Y.card k * ∑ i ∈ Y, f i := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, f i) =
      ∑ i ∈ Y, f i * (((Y.powersetCard k).filter (({i} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, f i) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, if ({i} : Finset α) ⊆ T then f i else 0 := by
      apply sum_congr rfl; intro T hT
      simp only [singleton_subset_iff]
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hT).1]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  have he := expect_indicator_subset Y {i} k (singleton_subset_iff.mpr hi) hk hy
  simp only [card_singleton, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

private lemma expect_pair_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, ∑ j ∈ T.erase i, f i j) =
      q2 Y.card k * ∑ i ∈ Y, ∑ j ∈ Y.erase i, f i j := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i, f i j) =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i,
        f i j * (((Y.powersetCard k).filter (({i, j} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i, f i j) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, ∑ j ∈ Y.erase i,
          if ({i, j} : Finset α) ⊆ T then f i j else 0 := by
      apply sum_congr rfl; intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      have hinner : ∀ i ∈ Y,
          (∑ j ∈ Y.erase i, if ({i, j} : Finset α) ⊆ T then f i j else 0) =
          if i ∈ T then ∑ j ∈ T.erase i, f i j else 0 := by
        intro i _
        by_cases hiT : i ∈ T
        · simp only [hiT, if_true, insert_subset_iff, singleton_subset_iff, true_and]
          rw [← sum_filter]
          congr 1; ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hjT⟩ => ⟨hne, hjT⟩, fun ⟨hne, hjT⟩ => ⟨⟨hne, hTY hjT⟩, hjT⟩⟩
        · simp only [hiT, if_false, insert_subset_iff, false_and, sum_const_zero]
      rw [sum_congr rfl hinner, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro j hj
  have hne : i ≠ j := (mem_erase.mp hj).1.symm
  have hjY : j ∈ Y := (mem_erase.mp hj).2
  have hsub : ({i, j} : Finset α) ⊆ Y := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact hi
    · rwa [mem_singleton.mp hx]
  have he := expect_indicator_subset Y {i, j} k hsub hk hy
  rw [card_pair hne] at he
  simp only [show (2 : ℕ) ≠ 1 by decide, if_false, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

private lemma expect_triple_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → α → α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j, f i j l) =
      q3 Y.card k * ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j, f i j l := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
        ∑ l ∈ (T.erase i).erase j, f i j l) =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
        f i j l * (((Y.powersetCard k).filter (({i, j, l} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
          ∑ l ∈ (T.erase i).erase j, f i j l) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
          if ({i, j, l} : Finset α) ⊆ T then f i j l else 0 := by
      apply sum_congr rfl; intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      have hmid : ∀ i ∈ Y,
          (∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
            if ({i, j, l} : Finset α) ⊆ T then f i j l else 0) =
          if i ∈ T then ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j, f i j l else 0 := by
        intro i _
        by_cases hiT : i ∈ T
        · simp only [hiT, if_true]
          have hin : ∀ j ∈ Y.erase i,
              (∑ l ∈ (Y.erase i).erase j, if ({i, j, l} : Finset α) ⊆ T then f i j l else 0) =
              if j ∈ T then ∑ l ∈ (T.erase i).erase j, f i j l else 0 := by
            intro j _
            by_cases hjT : j ∈ T
            · simp only [hjT, if_true, insert_subset_iff, singleton_subset_iff, hiT, true_and]
              rw [← sum_filter]
              congr 1; ext l
              simp only [mem_filter, mem_erase]
              exact ⟨fun ⟨⟨h1, h2, _⟩, hlT⟩ => ⟨h1, h2, hlT⟩,
                fun ⟨h1, h2, hlT⟩ => ⟨⟨h1, h2, hTY hlT⟩, hlT⟩⟩
            · simp only [hjT, if_false, insert_subset_iff, hiT, true_and, false_and, sum_const_zero]
          rw [sum_congr rfl hin, ← sum_filter]
          congr 1; ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hjT⟩ => ⟨hne, hjT⟩, fun ⟨hne, hjT⟩ => ⟨⟨hne, hTY hjT⟩, hjT⟩⟩
        · simp only [hiT, if_false, insert_subset_iff, false_and, sum_const_zero]
      rw [sum_congr rfl hmid, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro j hj
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro l hl
  have hji : j ≠ i := (mem_erase.mp hj).1
  have hjY : j ∈ Y := (mem_erase.mp hj).2
  have hlj : l ≠ j := (mem_erase.mp hl).1
  have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
  have hlY : l ∈ Y := (mem_erase.mp (mem_erase.mp hl).2).2
  have hsub : ({i, j, l} : Finset α) ⊆ Y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({i, j, l} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_pair hlj.symm]
    simp [hji.symm, hli.symm]
  have he := expect_indicator_subset Y {i, j, l} k hsub hk hy
  rw [hcard] at he
  simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, if_false, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

private lemma expect_quad_sum (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (f : α → α → α → α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j,
        ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m) =
      q4 Y.card k * ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
        ∑ m ∈ ((Y.erase i).erase j).erase l, f i j l m := by
  unfold expect
  have h1 : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
        ∑ l ∈ (T.erase i).erase j, ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m) =
      ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
        ∑ m ∈ ((Y.erase i).erase j).erase l,
        f i j l m * (((Y.powersetCard k).filter (({i, j, l, m} : Finset α) ⊆ ·)).card : ℚ) := by
    have lhs_rw : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, ∑ j ∈ T.erase i,
          ∑ l ∈ (T.erase i).erase j, ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m) =
        ∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, ∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
          ∑ m ∈ ((Y.erase i).erase j).erase l,
          if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0 := by
      apply sum_congr rfl; intro T hT
      have hTY := (mem_powersetCard.mp hT).1
      have h1' : ∀ i ∈ Y,
          (∑ j ∈ Y.erase i, ∑ l ∈ (Y.erase i).erase j,
            ∑ m ∈ ((Y.erase i).erase j).erase l,
            if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0) =
          if i ∈ T then ∑ j ∈ T.erase i, ∑ l ∈ (T.erase i).erase j,
            ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m else 0 := by
        intro i _
        by_cases hiT : i ∈ T
        · simp only [hiT, if_true]
          have h2' : ∀ j ∈ Y.erase i,
              (∑ l ∈ (Y.erase i).erase j, ∑ m ∈ ((Y.erase i).erase j).erase l,
                if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0) =
              if j ∈ T then ∑ l ∈ (T.erase i).erase j,
                ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m else 0 := by
            intro j _
            by_cases hjT : j ∈ T
            · simp only [hjT, if_true]
              have h3' : ∀ l ∈ (Y.erase i).erase j,
                  (∑ m ∈ ((Y.erase i).erase j).erase l,
                    if ({i, j, l, m} : Finset α) ⊆ T then f i j l m else 0) =
                  if l ∈ T then ∑ m ∈ ((T.erase i).erase j).erase l, f i j l m else 0 := by
                intro l _
                by_cases hlT : l ∈ T
                · simp only [hlT, if_true, insert_subset_iff, singleton_subset_iff,
                    hiT, hjT, true_and]
                  rw [← sum_filter]
                  congr 1; ext m
                  simp only [mem_filter, mem_erase]
                  exact ⟨fun ⟨⟨a1, a2, a3, _⟩, hmT⟩ => ⟨a1, a2, a3, hmT⟩,
                    fun ⟨a1, a2, a3, hmT⟩ => ⟨⟨a1, a2, a3, hTY hmT⟩, hmT⟩⟩
                · simp only [hlT, if_false, insert_subset_iff, hiT, hjT, true_and,
                    false_and, sum_const_zero]
              rw [sum_congr rfl h3', ← sum_filter]
              congr 1; ext l
              simp only [mem_filter, mem_erase]
              exact ⟨fun ⟨⟨a1, a2, _⟩, hlT⟩ => ⟨a1, a2, hlT⟩,
                fun ⟨a1, a2, hlT⟩ => ⟨⟨a1, a2, hTY hlT⟩, hlT⟩⟩
            · simp only [hjT, if_false, insert_subset_iff, hiT, true_and, false_and,
                sum_const_zero]
          rw [sum_congr rfl h2', ← sum_filter]
          congr 1; ext j
          simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨⟨hne, _⟩, hjT⟩ => ⟨hne, hjT⟩, fun ⟨hne, hjT⟩ => ⟨⟨hne, hTY hjT⟩, hjT⟩⟩
        · simp only [hiT, if_false, insert_subset_iff, false_and, sum_const_zero]
      rw [sum_congr rfl h1', ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hTY]
    rw [lhs_rw, sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [sum_comm]
    apply sum_congr rfl; intro l _
    rw [sum_comm]
    apply sum_congr rfl; intro m _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, sum_div, mul_sum]
  apply sum_congr rfl; intro i hi
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro j hj
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro l hl
  rw [sum_div, mul_sum]
  apply sum_congr rfl; intro m hm
  have hji : j ≠ i := (mem_erase.mp hj).1
  have hjY : j ∈ Y := (mem_erase.mp hj).2
  have hlj : l ≠ j := (mem_erase.mp hl).1
  have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
  have hlY : l ∈ Y := (mem_erase.mp (mem_erase.mp hl).2).2
  have hml : m ≠ l := (mem_erase.mp hm).1
  have hmj : m ≠ j := (mem_erase.mp (mem_erase.mp hm).2).1
  have hmi : m ≠ i := (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).1
  have hmY : m ∈ Y := (mem_erase.mp (mem_erase.mp (mem_erase.mp hm).2).2).2
  have hsub : ({i, j, l, m} : Finset α) ⊆ Y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({i, j, l, m} : Finset α).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hml.symm]
    · simp [hlj.symm, hmj.symm]
    · simp [hji.symm, hli.symm, hmi.symm]
  have he := expect_indicator_subset Y {i, j, l, m} k hsub hk hy
  rw [hcard] at he
  simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
    show (4 : ℕ) ≠ 3 by decide, if_false, if_true] at he
  rw [mul_div_assoc, he, mul_comm]

/-- Exact second moment of a mean-zero level-1 function `L(T) = ∑_{i ∈ T} a_i`. -/
theorem level1_second_moment (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    expect Y k (fun T => (∑ i ∈ T, a i) ^ 2) =
      (q1 Y.card k - q2 Y.card k) * (∑ i ∈ Y, (a i) ^ 2) := by
  have hdecomp : ∀ T, (∑ i ∈ T, a i) ^ 2 = psum a 2 T + D11 a T := by
    intro T
    have h := pow2_decomp a T
    simpa only [psum, pow_one] using h
  simp_rw [hdecomp]
  have hadd : expect Y k (fun T => psum a 2 T + D11 a T) =
      expect Y k (psum a 2) + expect Y k (D11 a) := by
    unfold expect; rw [sum_add_distrib, add_div]
  rw [hadd]
  have h1 : expect Y k (psum a 2) = q1 Y.card k * psum a 2 Y :=
    expect_single_sum Y k hk hy (fun i => (a i) ^ 2)
  have h2 : expect Y k (D11 a) = q2 Y.card k * D11 a Y :=
    expect_pair_sum Y k hk hy (fun i j => a i * a j)
  rw [h1, h2, D11_eq]
  have hp1 : psum a 1 Y = 0 := by unfold psum; simpa only [pow_one] using hsum
  rw [hp1]
  unfold psum; ring

/-- Second-moment lower bound: `p * (1 - p) * A₂ ≤ E[L^2]`. -/
theorem level1_second_moment_ge (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    q1 Y.card k * (1 - q1 Y.card k) * (∑ i ∈ Y, (a i) ^ 2) ≤
      expect Y k (fun T => (∑ i ∈ T, a i) ^ 2) := by
  rw [level1_second_moment Y k hk (by omega) a hsum]
  have hq2 := q2_le_mul_q1 Y.card k hk hy
  have hA2 : 0 ≤ ∑ i ∈ Y, (a i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- Exact fourth moment of a mean-zero level-1 function `L(T) = ∑_{i ∈ T} a_i`. -/
theorem level1_fourth_moment (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    expect Y k (fun T => (∑ i ∈ T, a i) ^ 4) =
      (q1 Y.card k - 7 * q2 Y.card k + 12 * q3 Y.card k - 6 * q4 Y.card k) *
        (∑ i ∈ Y, (a i) ^ 4) +
      3 * (q2 Y.card k - 2 * q3 Y.card k + q4 Y.card k) *
        (∑ i ∈ Y, (a i) ^ 2) ^ 2 := by
  have hdecomp : ∀ T, (∑ i ∈ T, a i) ^ 4 =
      psum a 4 T + 4 * D31 a T + 3 * D22 a T + 6 * D211 a T + D1111 a T := by
    intro T
    have h := pow4_decomp a T
    simpa only [psum, pow_one] using h
  simp_rw [hdecomp]
  have hlin : expect Y k (fun T => psum a 4 T + 4 * D31 a T + 3 * D22 a T + 6 * D211 a T + D1111 a T) =
      expect Y k (psum a 4) + 4 * expect Y k (D31 a) + 3 * expect Y k (D22 a) +
      6 * expect Y k (D211 a) + expect Y k (D1111 a) := by
    unfold expect
    simp only [sum_add_distrib, ← mul_sum, add_div, mul_div_assoc]
  rw [hlin]
  have h1 : expect Y k (psum a 4) = q1 Y.card k * psum a 4 Y :=
    expect_single_sum Y k hk hy (fun i => (a i) ^ 4)
  have h2 : expect Y k (D31 a) = q2 Y.card k * D31 a Y :=
    expect_pair_sum Y k hk hy (fun i j => (a i) ^ 3 * a j)
  have h3 : expect Y k (D22 a) = q2 Y.card k * D22 a Y :=
    expect_pair_sum Y k hk hy (fun i j => (a i) ^ 2 * (a j) ^ 2)
  have h4 : expect Y k (D211 a) = q3 Y.card k * D211 a Y :=
    expect_triple_sum Y k hk hy (fun i j l => (a i) ^ 2 * a j * a l)
  have h5 : expect Y k (D1111 a) = q4 Y.card k * D1111 a Y :=
    expect_quad_sum Y k hk hy (fun i j l m => a i * a j * a l * a m)
  rw [h1, h2, h3, h4, h5, D31_eq, D22_eq, D211_eq, D1111_eq]
  have hp1 : psum a 1 Y = 0 := by unfold psum; simpa only [pow_one] using hsum
  rw [hp1]
  unfold psum; ring

/-- Universal fourth-moment bound: `E[L^4] ≤ p * A₂^2` whenever `p = k / y ≤ 1/3`. -/
theorem level1_fourth_moment_le (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    expect Y k (fun T => (∑ i ∈ T, a i) ^ 4) ≤
      q1 Y.card k * (∑ i ∈ Y, (a i) ^ 2) ^ 2 := by
  rw [level1_fourth_moment Y k hk (by omega) a hsum]
  set p := q1 Y.card k
  set r2 := q2 Y.card k
  set r3 := q3 Y.card k
  set r4 := q4 Y.card k
  set A2 := ∑ i ∈ Y, (a i) ^ 2
  set A4 := ∑ i ∈ Y, (a i) ^ 4
  have hp0 : 0 ≤ p := q1_nonneg Y.card k
  have hp3 : p ≤ 1 / 3 := q1_le_one_third Y.card k hy
  have hr20 : 0 ≤ r2 := q2_nonneg Y.card k
  have hr30 : 0 ≤ r3 := q3_nonneg Y.card k
  have hr40 : 0 ≤ r4 := q4_nonneg Y.card k
  have hr2 : r2 ≤ p * p := q2_le_mul_q1 Y.card k hk hy
  have hr3 : r3 ≤ p * r2 := q3_le_mul_q2 Y.card k hk hy
  have hr4 : r4 ≤ p * r3 := q4_le_mul_q3 Y.card k hk hy
  have hA4_nonneg : 0 ≤ A4 := sum_nonneg fun i _ => by positivity
  have hA2_nonneg : 0 ≤ A2 := sum_nonneg fun i _ => sq_nonneg _
  have hA4_le : A4 ≤ A2 ^ 2 := by
    have hD22 := D22_eq a Y
    have hD22_nonneg : 0 ≤ D22 a Y :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
    change A4 ≤ A2 ^ 2
    have : D22 a Y = A2 ^ 2 - A4 := hD22
    linarith
  by_cases hc : 0 ≤ p - 7 * r2 + 12 * r3 - 6 * r4
  · have hstep : (p - 7 * r2 + 12 * r3 - 6 * r4) * A4 + 3 * (r2 - 2 * r3 + r4) * A2 ^ 2 ≤
        (p - 4 * r2 + 6 * r3 - 3 * r4) * A2 ^ 2 := by
      nlinarith
    have hcoef : p - 4 * r2 + 6 * r3 - 3 * r4 ≤ p := by
      have : 3 * r3 ≤ r2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg A2]
  · push Not at hc
    have hstep : (p - 7 * r2 + 12 * r3 - 6 * r4) * A4 + 3 * (r2 - 2 * r3 + r4) * A2 ^ 2 ≤
        3 * (r2 - 2 * r3 + r4) * A2 ^ 2 := by
      nlinarith
    have hcoef : 3 * (r2 - 2 * r3 + r4) ≤ p := by
      have h43 : r4 ≤ r3 := by nlinarith
      have h3p : 3 * r2 ≤ p := by nlinarith
      nlinarith
    nlinarith [sq_nonneg A2]

omit [DecidableEq α] in
/-- Purely rational weighted Cauchy–Schwarz inequality:
`E[g * L]^2 ≤ E[g] * E[g * L^2]` for any nonnegative `g` on `Y.powersetCard k`. -/
lemma expect_weighted_cs (Y : Finset α) (k : ℕ)
    (g L : Finset α → ℚ) (hg : ∀ T ∈ Y.powersetCard k, 0 ≤ g T) :
    (expect Y k (fun T => g T * L T)) ^ 2 ≤
      expect Y k g * expect Y k (fun T => g T * (L T) ^ 2) := by
  unfold expect
  have hsum : (∑ T ∈ Y.powersetCard k, g T * L T) ^ 2 ≤
      (∑ T ∈ Y.powersetCard k, g T) * (∑ T ∈ Y.powersetCard k, g T * (L T) ^ 2) := by
    have h0 : 0 ≤ ∑ T ∈ Y.powersetCard k, ∑ U ∈ Y.powersetCard k,
        g T * g U * (L T - L U) ^ 2 :=
      sum_nonneg fun T hT => sum_nonneg fun U hU =>
        mul_nonneg (mul_nonneg (hg T hT) (hg U hU)) (sq_nonneg _)
    have hexp : (∑ T ∈ Y.powersetCard k, ∑ U ∈ Y.powersetCard k,
          g T * g U * (L T - L U) ^ 2) =
        2 * (∑ T ∈ Y.powersetCard k, g T) * (∑ T ∈ Y.powersetCard k, g T * (L T) ^ 2) -
        2 * (∑ T ∈ Y.powersetCard k, g T * L T) ^ 2 := by
      have hterm : ∀ T U, g T * g U * (L T - L U) ^ 2 =
          (g T * (L T) ^ 2) * g U + g T * (g U * (L U) ^ 2) -
          2 * ((g T * L T) * (g U * L U)) := fun T U => by ring
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    linarith
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hsum (sq_nonneg _)

omit [DecidableEq α] in
/-- Purely rational unweighted Cauchy–Schwarz inequality on `expect Y k`. -/
lemma expect_cs (Y : Finset α) (k : ℕ) (u v : Finset α → ℚ) :
    (expect Y k (fun T => u T * v T)) ^ 2 ≤
      expect Y k (fun T => (u T) ^ 2) * expect Y k (fun T => (v T) ^ 2) := by
  unfold expect
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact Finset.sum_mul_sq_le_sq_mul_sq (Y.powersetCard k) u v

/-- Fourth-moment level-1 bound (pure rational squared form):
for any `g : Finset α → ℚ` with `0 ≤ g ≤ 1` on `Y.powersetCard k`, `d = E[g]`,
and `p = k / y ≤ 1/3`:
`(E[(g^{=1})^2])^2 * p * (1 - p)^2 ≤ d^3`. -/
theorem level1_fourth_moment_bound (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (g : Finset α → ℚ) (hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ g T)
    (hhi : ∀ T ∈ Y.powersetCard k, g T ≤ 1) :
    (expect Y k (fun T => (proj1 Y k g T) ^ 2)) ^ 2 *
      q1 Y.card k * (1 - q1 Y.card k) ^ 2 ≤ (expect Y k g) ^ 3 := by
  set L := proj1 Y k g
  set E2 := expect Y k (fun T => (L T) ^ 2)
  set d := expect Y k g
  set p := q1 Y.card k
  set A2 := ∑ i ∈ Y, (level1Coeff Y k g i) ^ 2
  have hd0 : 0 ≤ d := by
    unfold d expect
    exact div_nonneg (sum_nonneg hlo) (by positivity)
  have hE2_0 : 0 ≤ E2 := by
    unfold E2 expect
    exact div_nonneg (sum_nonneg fun T _ => sq_nonneg _) (by positivity)
  by_cases hE2z : E2 = 0
  · rw [hE2z]; simp [pow_nonneg hd0]
  · have hE2pos : 0 < E2 := lt_of_le_of_ne hE2_0 (Ne.symm hE2z)
    have hsum_a : ∑ i ∈ Y, level1Coeff Y k g i = 0 :=
      sum_level1Coeff_eq_zero Y k hk (by omega) g
    have h2ge : p * (1 - p) * A2 ≤ E2 :=
      level1_second_moment_ge Y k hk hy (level1Coeff Y k g) hsum_a
    have h4le : expect Y k (fun T => (L T) ^ 4) ≤ p * A2 ^ 2 :=
      level1_fourth_moment_le Y k hk hy (level1Coeff Y k g) hsum_a
    have horth : expect Y k (fun T => g T * L T) = E2 :=
      expect_mul_proj1 Y k hk (by omega) g
    have hcs1 : E2 ^ 2 ≤ d * expect Y k (fun T => g T * (L T) ^ 2) := by
      have h := expect_weighted_cs Y k g L hlo
      rwa [horth] at h
    have hcs2 : (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 ≤
        expect Y k (fun T => (g T) ^ 2) * expect Y k (fun T => (L T) ^ 4) := by
      have h := expect_cs Y k g (fun T => (L T) ^ 2)
      have h4 : (fun T => ((L T) ^ 2) ^ 2) = (fun T => (L T) ^ 4) := by
        ext T; ring
      rwa [h4] at h
    have hgsq : expect Y k (fun T => (g T) ^ 2) ≤ d := by
      unfold d expect
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      intro T hT
      have h0 := hlo T hT
      have h1 := hhi T hT
      nlinarith
    have hL4_nonneg : 0 ≤ expect Y k (fun T => (L T) ^ 4) := by
      unfold expect
      exact div_nonneg (sum_nonneg fun T _ => by positivity) (by positivity)
    have hcs2' : (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 ≤ d * (p * A2 ^ 2) := by
      calc (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2
          ≤ expect Y k (fun T => (g T) ^ 2) * expect Y k (fun T => (L T) ^ 4) := hcs2
        _ ≤ d * expect Y k (fun T => (L T) ^ 4) :=
            mul_le_mul_of_nonneg_right hgsq hL4_nonneg
        _ ≤ d * (p * A2 ^ 2) := mul_le_mul_of_nonneg_left h4le hd0
    have hE4 : E2 ^ 4 ≤ d ^ 3 * p * A2 ^ 2 := by
      have hsq1 : (E2 ^ 2) ^ 2 ≤ (d * expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg E2) hcs1 2
      have hmul : d ^ 2 * (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 ≤
          d ^ 2 * (d * (p * A2 ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs2' (sq_nonneg d)
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (d * expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 := hsq1
        _ = d ^ 2 * (expect Y k (fun T => g T * (L T) ^ 2)) ^ 2 := by ring
        _ ≤ d ^ 2 * (d * (p * A2 ^ 2)) := hmul
        _ = d ^ 3 * p * A2 ^ 2 := by ring
    have hp0 : 0 ≤ p := q1_nonneg Y.card k
    have hp1 : 0 ≤ 1 - p := by linarith [q1_le_one_third Y.card k hy]
    have hA2_0 : 0 ≤ A2 := sum_nonneg fun i _ => sq_nonneg _
    have h2sq : (p * (1 - p) * A2) ^ 2 ≤ E2 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hp0 hp1) hA2_0) h2ge 2
    have hmul_p : E2 ^ 2 * (E2 ^ 2 * p * (1 - p) ^ 2) ≤ E2 ^ 2 * d ^ 3 := by
      calc E2 ^ 2 * (E2 ^ 2 * p * (1 - p) ^ 2)
          = E2 ^ 4 * (p * (1 - p) ^ 2) := by ring
        _ ≤ (d ^ 3 * p * A2 ^ 2) * (p * (1 - p) ^ 2) :=
            mul_le_mul_of_nonneg_right hE4 (mul_nonneg hp0 (sq_nonneg _))
        _ = d ^ 3 * (p * (1 - p) * A2) ^ 2 := by ring
        _ ≤ d ^ 3 * E2 ^ 2 := mul_le_mul_of_nonneg_left h2sq (pow_nonneg hd0 3)
        _ = E2 ^ 2 * d ^ 3 := by ring
    have hE2sq_pos : 0 < E2 ^ 2 := pow_pos hE2pos 2
    nlinarith

end Moments

end Erdos1020.Neon.StarSpectralLean

namespace Erdos1020.Neon.StarSpectralLean
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
lemma bipartiteOp_sub_const (Y : Finset α) (k r : ℕ) (hy : k + r ≤ Y.card)
    (f : Finset α → ℚ) (c : ℚ) (E : Finset α) (hE : E ∈ Y.powersetCard r) :
    bipartiteOp Y k r (fun T => f T - c) E = bipartiteOp Y k r f E - c := by
  classical
  unfold bipartiteOp
  have hsplit : (∑ T ∈ Y.powersetCard k, if Disjoint E T then f T - c else 0) =
      (∑ T ∈ Y.powersetCard k, if Disjoint E T then f T else 0) -
      (∑ T ∈ Y.powersetCard k, if Disjoint E T then c else 0) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro T _; split_ifs <;> ring
  rw [hsplit, sub_div]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : ((Y.powersetCard k).filter (Disjoint E)).card = (Y.card - r).choose k := by
    have heq : (Y.powersetCard k).filter (Disjoint E) = (Y \ E).powersetCard k := by
      ext T; simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]; tauto
    rw [heq, card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp hE).1,
      (mem_powersetCard.mp hE).2]
  rw [hcard]
  have hDne : ((Y.card - r).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ Y.card - r)).ne'
  field_simp [hDne]

end
end Erdos1020.Neon.StarSpectralLean

namespace Erdos1020.Uniform
open Finset

variable {α : Type*} [LinearOrder α]

/-- Monotonicity under moving a single entry to the right. -/
def MovesRight (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) : Prop :=
  ∀ T ⊆ Y, T.card + 1 = k → ∀ i ∈ Y, ∀ j ∈ Y, i < j → i ∉ T → j ∉ T →
    f (insert i T) ≤ f (insert j T)

private lemma split_sum (Y : Finset α) (a : α) (ha : a ∉ Y) (k : ℕ)
    (f : Finset α → ℚ) :
    ∑ T ∈ (insert a Y).powersetCard (k+1), f T =
      (∑ T ∈ Y.powersetCard (k+1), f T) + ∑ T ∈ Y.powersetCard k, f (insert a T) := by
  have hd : Disjoint (Y.powersetCard (k+1)) ((Y.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro T hT hTa
    obtain ⟨S, _, rfl⟩ := mem_image.mp hTa
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self _ _))
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image]
  intro U hU V hV he
  have hua : a ∉ U := fun h => ha ((mem_powersetCard.mp hU).1 h)
  have hva : a ∉ V := fun h => ha ((mem_powersetCard.mp hV).1 h)
  simpa only [erase_insert hua, erase_insert hva] using congrArg (fun S : Finset α => S.erase a) he

private lemma adjoining_largest (Y : Finset α) (a : α) (ha : ∀ x ∈ Y, x < a) (k : ℕ)
    (f : Finset α → ℚ) (hf : MovesRight (insert a Y) (k+1) f) :
    (Y.card.choose k : ℚ) * ∑ T ∈ Y.powersetCard (k+1), f T ≤
      (Y.card.choose (k+1) : ℚ) * ∑ U ∈ Y.powersetCard k, f (insert a U) := by
  have hna : a ∉ Y := fun h => lt_irrefl _ (ha a h)
  have hle : ∀ T ∈ Y.powersetCard (k+1), ∀ U ∈ Y.powersetCard k, U ⊆ T →
      f T ≤ f (insert a U) := by
    intro T hT U hU hUT
    obtain ⟨hTy,hTk⟩ := mem_powersetCard.mp hT
    obtain ⟨hUy,hUk⟩ := mem_powersetCard.mp hU
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (T \ U).card = 1 by
      rw [card_sdiff_of_subset hUT, hTk, hUk, Nat.add_sub_cancel_left])
    obtain ⟨hiT,hiU⟩ := mem_sdiff.mp (show i ∈ T \ U by rw [hi]; exact mem_singleton_self i)
    have hiY := hTy hiT
    have eq : insert i U = T := by
      apply eq_of_subset_of_card_le (insert_subset hiT hUT)
      rw [card_insert_of_notMem hiU, hUk, hTk]
    have h := hf U (hUy.trans (subset_insert _ _)) (by rw [hUk])
      i (mem_insert_of_mem hiY) a (mem_insert_self _ _) (ha i hiY) hiU (fun h => hna (hUy h))
    rwa [eq] at h
  have hmain :
      ((k+1 : ℕ) : ℚ) * (∑ T ∈ Y.powersetCard (k+1), f T) ≤
      ((Y.card - k : ℕ) : ℚ) * ∑ U ∈ Y.powersetCard k, f (insert a U) := by
    calc
      _ = ∑ T ∈ Y.powersetCard (k+1), ∑ U ∈ Y.powersetCard k,
            if U ⊆ T then f T else 0 := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro T hT
        obtain ⟨hTy,hTk⟩ := mem_powersetCard.mp hT
        have eq : (Y.powersetCard k).filter (· ⊆ T) = T.powersetCard k := by
          ext U
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hTy,h.2⟩,h.1⟩⟩
        rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_powersetCard, hTk,
          Nat.choose_succ_self_right]
      _ ≤ ∑ T ∈ Y.powersetCard (k+1), ∑ U ∈ Y.powersetCard k,
            if U ⊆ T then f (insert a U) else 0 := by
        refine sum_le_sum fun T hT => sum_le_sum fun U hU => ?_
        split
        · exact hle T hT U hU ‹_›
        · exact le_rfl
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl ?_
        intro U hU
        obtain ⟨hUy,hUk⟩ := mem_powersetCard.mp hU
        rw [← sum_filter, sum_const, nsmul_eq_mul,
          card_filter_powersetCard_subset U Y _ hUy (by omega), hUk,
          Nat.add_sub_cancel_left, Nat.choose_one_right]
  have eq : (Y.card.choose k : ℚ) * ((Y.card - k : ℕ) : ℚ) =
      (Y.card.choose (k+1) : ℚ) * ((k+1 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.choose_succ_right_eq Y.card k).symm
  apply le_of_mul_le_mul_left _ (show 0 < ((k+1 : ℕ) : ℚ) by positivity)
  rw [mul_left_comm, mul_left_comm _ (Y.card.choose (k+1) : ℚ)]
  refine (mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (Y.card.choose k : ℚ))).trans ?_
  rw [← mul_assoc, eq, mul_assoc]

private lemma mix {a b x y z X Y Z : ℚ} (ha : 0 < a) (hb : 0 < b)
    (h : x*y ≤ a*z) (h' : X*Y ≤ b*Z) (hX : b*x ≤ a*X) (hY : b*y ≤ a*Y) :
    (x+X)*(y+Y) ≤ (a+b)*(z+Z) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ b*(a+b) by positivity),
    mul_le_mul_of_nonneg_left h' (show 0 ≤ a*(a+b) by positivity),
    mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]

lemma MovesRight.small {Y : Finset α} {a : α} {k : ℕ} {f : Finset α → ℚ}
    (hf : MovesRight (insert a Y) k f) : MovesRight Y k f := by
  intro T hT ht i hi j hj
  exact hf T (hT.trans (subset_insert _ _)) ht i (mem_insert_of_mem hi)
    j (mem_insert_of_mem hj)

lemma MovesRight.big {Y : Finset α} {a : α} {k : ℕ} {f : Finset α → ℚ}
    (hf : MovesRight (insert a Y) (k+1) f) (ha : a ∉ Y) :
    MovesRight Y k (fun T => f (insert a T)) := by
  intro T hT ht i hi j hj hij hiT hjT
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have hja : j ≠ a := fun h => ha (h ▸ hj)
  have h := hf (insert a T) (insert_subset_insert a hT)
    (by rw [card_insert_of_notMem (show a ∉ T from fun h => ha (hT h)),ht])
    i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    (by simp only [mem_insert, hia, hiT, or_self, not_false_eq_true])
    (by simp only [mem_insert, hja, hjT, or_self, not_false_eq_true])
  simpa only [insert_comm i a, insert_comm j a] using h

/-- Positive association on a uniform layer under the sorted order. -/
theorem layer_association (Y : Finset α) (k : ℕ) (hk : k ≤ Y.card)
    (f g : Finset α → ℚ) (hf : MovesRight Y k f) (hg : MovesRight Y k g) :
    (∑ T ∈ Y.powersetCard k, f T) * (∑ T ∈ Y.powersetCard k, g T) ≤
    (Y.card.choose k : ℚ) * ∑ T ∈ Y.powersetCard k, f T * g T := by
  induction Y using Finset.induction_on_max generalizing k f g with
  | empty =>
    have : k = 0 := by simpa using hk
    simp [this]
  | insert a S ha ih =>
    have hna : a ∉ S := fun h => lt_irrefl _ (ha a h)
    by_cases heq : k = (insert a S).card
    · rw [heq, powersetCard_self, Nat.choose_self]
      simp
    cases k with
    | zero => simp
    | succ k =>
      rw [card_insert_of_notMem hna] at hk heq
      have hk' : k+1 ≤ S.card := by omega
      have ha' : 0 < (S.card.choose (k+1) : ℚ) := by exact_mod_cast Nat.choose_pos hk'
      have hb' : 0 < (S.card.choose k : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ S.card)
      rw [split_sum S a hna, split_sum S a hna, split_sum S a hna,
        card_insert_of_notMem hna, Nat.choose_succ_succ, Nat.cast_add, add_comm (S.card.choose k : ℚ)]
      exact mix ha' hb' (ih (k+1) hk' f g hf.small hg.small)
        (ih k (by omega) _ _ (hf.big hna) (hg.big hna))
        (adjoining_largest S a ha k f hf) (adjoining_largest S a ha k g hg)

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*}

theorem mean_nonneg {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    (hf : ∀ T ∈ Y.powersetCard k, 0 ≤ f T) : 0 ≤ expect Y k f := by
  exact div_nonneg (sum_nonneg hf) (by positivity)

theorem mean_mono {Y : Finset α} {k : ℕ} {f g : Finset α → ℚ}
    (h : ∀ T ∈ Y.powersetCard k, f T ≤ g T) : expect Y k f ≤ expect Y k g := by
  exact div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma mean_add (Y : Finset α) (k : ℕ) (f g : Finset α → ℚ) :
    expect Y k (fun T => f T + g T) = expect Y k f + expect Y k g := by
  unfold expect
  rw [sum_add_distrib, add_div]

lemma mean_sub (Y : Finset α) (k : ℕ) (f g : Finset α → ℚ) :
    expect Y k (fun T => f T - g T) = expect Y k f - expect Y k g := by
  unfold expect
  rw [sum_sub_distrib, sub_div]

lemma mean_mul (Y : Finset α) (k : ℕ) (c : ℚ) (f : Finset α → ℚ) :
    expect Y k (fun T => c * f T) = c * expect Y k f := by
  unfold expect
  rw [← mul_sum, mul_div_assoc]

lemma mean_const (Y : Finset α) (k : ℕ) (hy : k ≤ Y.card) (c : ℚ) :
    expect Y k (fun _ => c) = c := by
  have hp : (Y.card.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hy).ne'
  unfold expect
  rw [sum_const, nsmul_eq_mul, card_powersetCard, mul_comm, mul_div_cancel_right₀ _ hp]

lemma mean_eq {Y : Finset α} {k : ℕ} {f g : Finset α → ℚ}
    (h : ∀ T ∈ Y.powersetCard k, f T = g T) : expect Y k f = expect Y k g := by
  unfold expect
  rw [sum_congr rfl h]

lemma mean_sq_nonneg (Y : Finset α) (k : ℕ) (f : Finset α → ℚ) :
    0 ≤ expect Y k (fun T => f T ^ 2) :=
  mean_nonneg fun _ _ => sq_nonneg _

lemma level1_cost (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) :
    q1 Y.card k * (∑ i ∈ Y, (a i)^2) ≤
      2 * expect Y k (fun T => (∑ i ∈ T, a i)^2) := by
  classical
  have h := level1_second_moment_ge Y k hk hy a hsum
  have h' : 0 ≤ q1 Y.card k * (∑ i ∈ Y, (a i)^2) :=
    mul_nonneg (q1_nonneg _ _) (sum_nonneg fun i _ => sq_nonneg _)
  linarith only [h, mul_nonneg h' (show 0 ≤ 1 - 2*q1 Y.card k by
    linarith only [q1_le_one_third Y.card k hy])]

private lemma bound_fourth (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3 * k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) {t : ℚ}
    (hb : ∀ i ∈ Y, (a i)^2 ≤ 16 * t^2)
    (hv : expect Y k (fun T => (∑ i ∈ T, a i)^2) ≤ t^2) :
    expect Y k (fun T => (∑ i ∈ T, a i)^4) ≤
      44 * t^2 * expect Y k (fun T => (∑ i ∈ T, a i)^2) := by
  classical
  have hc := level1_cost Y k hk hy a hsum
  rw [level1_fourth_moment Y k hk (by omega) a hsum]
  set v := expect Y k (fun T => (∑ i ∈ T, a i)^2)
  set p := q1 Y.card k
  set u := q2 Y.card k
  set w := q3 Y.card k
  set z := q4 Y.card k
  set b := ∑ i ∈ Y, (a i)^2
  set c := ∑ i ∈ Y, (a i)^4
  have hp : 0 ≤ p := q1_nonneg _ _
  have hu : 0 ≤ u := q2_nonneg _ _
  have hw : 0 ≤ w := q3_nonneg _ _
  have hz : 0 ≤ z := q4_nonneg _ _
  have hp3 : p ≤ 1/3 := q1_le_one_third _ _ hy
  have hu' : u ≤ p*p := q2_le_mul_q1 _ _ hk hy
  have hw' : w ≤ p*u := q3_le_mul_q2 _ _ hk hy
  have hz' : z ≤ p*w := q4_le_mul_q3 _ _ hk hy
  have h1 : p - 7*u + 12*w - 6*z ≤ p := by nlinarith
  have h2 : u - 2*w + z ≤ p^2 := by nlinarith
  have hb0 : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  have hc0 : 0 ≤ c := sum_nonneg fun _ _ => by positivity
  have hc' : c ≤ 16*t^2*b := by
    unfold b c
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    nlinarith only [mul_le_mul_of_nonneg_right (hb i hi) (sq_nonneg (a i))]
  have hv0 : 0 ≤ v := mean_sq_nonneg _ _ _
  have h3 : p*c ≤ 32*t^2*v := by
    linarith only [mul_le_mul_of_nonneg_left hc' hp,
      mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
  have h4 : p^2*b^2 ≤ 4*t^2*v := by
    linarith only [mul_le_mul hc hc (mul_nonneg hp hb0) (by positivity),
      mul_le_mul_of_nonneg_left hv hv0]
  linarith only [h3, h4, mul_le_mul_of_nonneg_right h1 hc0,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg b)]

private lemma reverse_l1 (Y : Finset α) (k : ℕ) (L : Finset α → ℚ) {t : ℚ} (ht : 0 ≤ t)
    (h4 : expect Y k (fun T => L T ^ 4) ≤
      44 * t^2 * expect Y k (fun T => L T ^ 2)) :
    expect Y k (fun T => L T ^ 2) ≤ 7 * t * expect Y k (fun T => |L T|) := by
  have h1 := expect_weighted_cs Y k (fun T => |L T|) (fun T => |L T|)
    (fun _ _ => abs_nonneg _)
  simp only [← sq, sq_abs] at h1
  have h2 := expect_cs Y k (fun T => |L T|) (fun T => L T ^ 2)
  simp only [sq_abs, ← pow_mul] at h2
  set v := expect Y k (fun T => L T ^ 2)
  set u := expect Y k (fun T => |L T|)
  set c := expect Y k (fun T => |L T| * L T ^ 2)
  have hv : 0 ≤ v := mean_sq_nonneg Y k L
  have hu : 0 ≤ u := mean_nonneg fun _ _ => abs_nonneg _
  have hc : c ≤ 7*t*v := by
    by_contra! h
    have hsq := mul_self_lt_mul_self (by positivity) h
    linarith only [hsq,h2,mul_le_mul_of_nonneg_left h4 hv,
      mul_nonneg (sq_nonneg t) (sq_nonneg v)]
  rcases hv.eq_or_lt with h|h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  linarith only [h1, mul_le_mul_of_nonneg_left hc hu]

/-- A variance bound linear in the average absolute deviation. -/
theorem variance_le_abs (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3*k ≤ Y.card)
    (a : α → ℚ) (hsum : ∑ i ∈ Y, a i = 0) {t : ℚ} (ht : 0 ≤ t)
    (hb : ∀ i ∈ Y, (a i)^2 ≤ 16*t^2)
    (hv : expect Y k (fun T => (∑ i ∈ T, a i)^2) ≤ t^2) :
    expect Y k (fun T => (∑ i ∈ T, a i)^2) ≤
      7*t * expect Y k (fun T => |∑ i ∈ T, a i|) :=
  reverse_l1 Y k _ ht (bound_fourth Y k hk hy a hsum hb hv)

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [LinearOrder α]

private lemma degree_diff_swap (Y : Finset α) (k : ℕ) (f : Finset α → ℚ)
    {i j : α} (hi : i ∈ Y) (hj : j ∈ Y) (hij : i ≠ j) :
    (∑ T ∈ Y.powersetCard k with i ∈ T, f T) =
      (∑ T ∈ Y.powersetCard k with j ∈ T, if i ∈ T then f T else f (insert i (T.erase j))) := by
  let swap (a b : α) (T : Finset α) := if b ∈ T then T else insert b (T.erase a)
  have hswap : ∀ (a b : α), b ∈ Y → ∀ T ∈ (Y.powersetCard k).filter (a ∈ ·),
      swap a b T ∈ (Y.powersetCard k).filter (b ∈ ·) := by
    intro a b hb T hT
    obtain ⟨hT',ha⟩ := mem_filter.mp hT
    obtain ⟨ht,hk⟩ := mem_powersetCard.mp hT'
    unfold swap
    by_cases hbT : b ∈ T
    · rw [if_pos hbT]
      exact mem_filter.mpr ⟨hT',hbT⟩
    rw [if_neg hbT]
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hb ((erase_subset _ _).trans ht),?_⟩,
      mem_insert_self _ _⟩
    rw [card_insert_of_notMem (fun h => hbT (mem_of_mem_erase h)),card_erase_of_mem ha]
    have := card_pos.mpr (show T.Nonempty from ⟨a,ha⟩)
    omega
  have inv : ∀ (a b : α), a ≠ b → ∀ T ∈ (Y.powersetCard k).filter (a ∈ ·),
      swap b a (swap a b T) = T := by
    intro a b hab T hT
    have ha := (mem_filter.mp hT).2
    by_cases hb : b ∈ T
    · simp only [swap, if_pos ha, if_pos hb]
    have hb' : b ∉ T.erase a := fun h => hb (mem_of_mem_erase h)
    have ha' : a ∉ insert b (T.erase a) := by simp [hab]
    simp only [swap, if_neg hb, if_neg ha', erase_insert hb', insert_erase ha]
  symm
  exact sum_bij' (fun T _ => swap j i T) (fun T _ => swap i j T)
    (hswap j i hi) (hswap i j hj) (inv j i hij.symm) (inv i j hij) (fun T _ => by
      dsimp [swap]
      split <;> rfl)

lemma coeff_compare {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    {i j : α} (hi : i ∈ Y) (hj : j ∈ Y)
    (hf : ∀ T ⊆ Y, T.card + 1 = k → i ∉ T → j ∉ T → f (insert i T) ≤ f (insert j T)) :
    level1Coeff Y k f i ≤ level1Coeff Y k f j := by
  by_cases hij : i = j
  · rw [hij]
  unfold level1Coeff
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by positivity)
  rw [← sum_filter, ← sum_filter, degree_diff_swap Y k f hi hj hij]
  apply sum_le_sum
  intro T hT
  obtain ⟨ht,hjT⟩ := mem_filter.mp hT
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  split
  · exact le_rfl
  rename_i hiT
  have hp := card_pos.mpr (show T.Nonempty from ⟨j,hjT⟩)
  have h := hf (T.erase j) ((erase_subset _ _).trans hs) (by rw [card_erase_of_mem hjT]; omega)
    (fun h => hiT (mem_of_mem_erase h)) (notMem_erase _ _)
  rwa [insert_erase hjT] at h

lemma MovesRight.coeff {Y : Finset α} {k : ℕ} {f : Finset α → ℚ} (hf : MovesRight Y k f)
    {i j : α} (hi : i ∈ Y) (hj : j ∈ Y) (hij : i < j) :
    level1Coeff Y k f i ≤ level1Coeff Y k f j :=
  coeff_compare hi hj (fun T hT ht => hf T hT ht i hi j hj hij)

lemma MovesRight.projection {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    (hf : MovesRight Y k f) : MovesRight Y k (proj1 Y k f) := by
  intro T _ _ i hi j hj hij hiT hjT
  unfold proj1
  rw [sum_insert hiT, sum_insert hjT]
  exact add_le_add (hf.coeff hi hj hij) le_rfl

lemma associated (Y : Finset α) (k : ℕ) (hy : k ≤ Y.card)
    (f g : Finset α → ℚ) (hf : MovesRight Y k f) (hg : MovesRight Y k g) :
    expect Y k f * expect Y k g ≤ expect Y k (fun T => f T * g T) := by
  have h := layer_association Y k hy f g hf hg
  have hp : 0 < (Y.card.choose k : ℚ) := by exact_mod_cast Nat.choose_pos hy
  unfold expect
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hp hp) hp]
  linarith only [mul_le_mul_of_nonneg_right h hp.le]

/-- The positive projection mass on a shifted set costs at most the variance
plus its share under independence. -/
theorem positive_projection (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k+1 ≤ Y.card)
    (f : Finset α → ℚ) (hf : MovesRight Y k f) :
    expect Y k (fun T => f T * max (proj1 Y k f T) 0) ≤
      expect Y k (fun T => (proj1 Y k f T)^2) +
      expect Y k f * expect Y k (fun T => max (proj1 Y k f T) 0) := by
  let L := proj1 Y k f
  have hmono : MovesRight Y k (fun T => L T - max (L T) 0) := by
    intro T hT ht i hi j hj hij hiT hjT
    have h : L (insert i T) ≤ L (insert j T) := hf.projection T hT ht i hi j hj hij hiT hjT
    dsimp only
    simp only [max_def]
    split_ifs <;> linarith
  have h := associated Y k (by omega) f _ hf hmono
  simp only [mul_sub, mean_sub] at h
  unfold L at h
  rw [expect_proj1_eq_zero Y k hk hy f,expect_mul_proj1 Y k hk hy f] at h
  linarith only [h]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

def ratio (n k : ℕ) : ℚ := (k : ℚ) / ((n-k : ℕ) : ℚ)

lemma op_eq_complement {Y E : Finset α} {k : ℕ} (hE : E ∈ Y.powersetCard k)
    (f : Finset α → ℚ) : bipartiteOp Y k k f E = expect (Y \ E) k f := by
  have heq : (Y.powersetCard k).filter (Disjoint E) = (Y \ E).powersetCard k := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]
    tauto
  unfold bipartiteOp expect
  rw [← sum_filter, heq, card_sdiff_of_subset (mem_powersetCard.mp hE).1,
    (mem_powersetCard.mp hE).2]

lemma avg_linear (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k ≤ Y.card) (a : α → ℚ) :
    expect Y k (fun T => ∑ i ∈ T, a i) = ((k : ℚ) / Y.card) * ∑ i ∈ Y, a i := by
  unfold expect
  have e : (∑ T ∈ Y.powersetCard k, ∑ i ∈ T, a i) =
      (∑ T ∈ Y.powersetCard k, ∑ i ∈ Y, if i ∈ T then a i else 0) := by
    refine sum_congr rfl ?_
    intro T hT
    have : Y.filter (· ∈ T) = T := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_powersetCard.mp hT).1 h,h⟩⟩
    rw [← sum_filter, this]
  rw [e, sum_comm, sum_div, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_mem_powersetCard Y k i hi hk,
    mul_div_right_comm, choose_pred_eq_mul_div _ _ hk hy]

lemma op_linear (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k ≤ Y.card)
    (f : Finset α → ℚ) (E : Finset α) (hE : E ∈ Y.powersetCard k) :
    bipartiteOp Y k k (proj1 Y k f) E = -(ratio Y.card k * proj1 Y k f E) := by
  rw [op_eq_complement hE]
  obtain ⟨hEY,hEk⟩ := mem_powersetCard.mp hE
  have hcard : (Y \ E).card = Y.card - k := by rw [card_sdiff_of_subset hEY, hEk]
  have hsum := sum_sdiff hEY (f := level1Coeff Y k f)
  rw [sum_level1Coeff_eq_zero Y k hk (by omega) f] at hsum
  unfold proj1 ratio
  rw [avg_linear (Y \ E) k hk (by omega), hcard, eq_neg_of_add_eq_zero_left hsum, mul_neg]

lemma op_selfAdjoint (Y : Finset α) (k : ℕ) (f g : Finset α → ℚ) :
    expect Y k (fun T => f T * bipartiteOp Y k k g T) =
    expect Y k (fun T => g T * bipartiteOp Y k k f T) := by
  unfold expect bipartiteOp
  congr 1
  simp only [← mul_div_assoc, ← sum_div, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun E _ => ?_
  by_cases h : Disjoint E T
  · rw [if_pos h, if_pos h.symm, mul_comm]
  · rw [if_neg h, if_neg (fun h' : Disjoint T E => h h'.symm),mul_zero,mul_zero]

lemma mean_op (Y : Finset α) (k : ℕ) (hy : 2*k ≤ Y.card) (f : Finset α → ℚ) :
    expect Y k (bipartiteOp Y k k f) = expect Y k f := by
  have h := op_selfAdjoint Y k (fun _ => 1) f
  simp only [one_mul] at h
  rw [h]
  refine mean_eq fun E hE => ?_
  obtain ⟨hEY,hEk⟩ := mem_powersetCard.mp hE
  rw [op_eq_complement hE, mean_const (Y \ E) k
    (by rw [card_sdiff_of_subset hEY,hEk]; omega), mul_one]

lemma op_remainder (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k ≤ Y.card)
    (f : Finset α → ℚ) (E : Finset α) (hE : E ∈ Y.powersetCard k) :
    bipartiteOp Y k k (projGe2 Y k f) E =
      bipartiteOp Y k k f E - expect Y k f + ratio Y.card k * proj1 Y k f E := by
  rw [← neg_neg (ratio Y.card k * proj1 Y k f E), ← op_linear Y k hk hy f E hE,
    ← sub_eq_add_neg]
  have hsub : k ≤ (Y \ E).card := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hE).1, (mem_powersetCard.mp hE).2]
    omega
  rw [op_eq_complement hE, op_eq_complement hE, op_eq_complement hE]
  unfold projGe2
  rw [mean_sub, mean_sub, mean_const _ _ hsub]

lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k := by unfold ratio; positivity

lemma sigma2_bound (n k : ℕ) (hk : 1 ≤ k) (hy : 2*k+1 ≤ n) :
    sigma2Sq n k k ≤ ratio n k ^ 4 := by
  let d := n - k
  have hd : k < d := by unfold d; omega
  have h0 : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have h1 : (0 : ℚ) < ((d-1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d-1)
  have hs : ((k-1 : ℕ) : ℚ) / ((d-1 : ℕ) : ℚ) ≤ (k : ℚ) / (d : ℚ) := by
    rw [div_le_div_iff₀ h1 h0]
    have : (k-1)*d ≤ k*(d-1) := by
      rw [Nat.sub_mul k 1 d, Nat.mul_sub k d 1, one_mul, mul_one]
      omega
    exact_mod_cast this
  have e : sigma2Sq n k k =
      ((k : ℚ) / d)^2 * (((k-1 : ℕ) : ℚ) / ((d-1 : ℕ) : ℚ))^2 := by
    unfold sigma2Sq
    change (((k*(k-1)*k*(k-1) : ℕ) : ℚ) / ((d*(d-1)*d*(d-1) : ℕ) : ℚ)) = _
    simp only [Nat.cast_mul, div_pow, div_mul_div_comm]
    ring
  rw [e]
  change _ ≤ ((k : ℚ) / d)^4
  rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, sq (((k : ℚ) / d)^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (sq_nonneg _)

/-- Spectral estimate after subtracting both the mean and the linear part. -/
theorem remainder_sq (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k+1 ≤ Y.card)
    (f : Finset α → ℚ) (hlo : ∀ T ∈ Y.powersetCard k, 0 ≤ f T)
    (hhi : ∀ T ∈ Y.powersetCard k, f T ≤ 1) :
    expect Y k (fun T => (bipartiteOp Y k k (projGe2 Y k f) T)^2) ≤
      ratio Y.card k ^ 4 * expect Y k f := by
  let g := projGe2 Y k f
  have hg : expect Y k g = 0 := by
    unfold expect g
    rw [sum_projGe2_eq_zero _ _ hk (by omega), zero_div]
  have hzero : expect Y k (fun T => (proj1 Y k g T)^2) = 0 := by
    have h : ∀ T ∈ Y.powersetCard k, proj1 Y k g T = 0 := by
      intro T hT
      apply sum_eq_zero
      intro i hi
      unfold g level1Coeff
      rw [sum_mem_projGe2_eq_zero Y k hk (by omega) f i ((mem_powersetCard.mp hT).1 hi),
        sum_projGe2_eq_zero Y k hk (by omega), mul_zero, sub_zero, zero_div]
    unfold expect
    rw [sum_eq_zero (fun T hT => by rw [h T hT]; norm_num), zero_div]
  have he := expect_sub_mean_sq_eq Y k hk (by omega) g
  have h := bipartite_spectral_bound Y k k hk le_rfl (by omega) g
  simp only [hg, sub_zero, hzero, mul_zero, zero_add] at he h
  rw [← he] at h
  exact h.trans (mul_le_mul (sigma2_bound _ _ hk hy)
    (expect_projGe2_sq_le_expect Y k hk (by omega) f hlo hhi)
    (mean_sq_nonneg Y k g) (by positivity))

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [LinearOrder α]

omit [LinearOrder α] in
private lemma indicator_sq {Y : Finset α} {k : ℕ} {f : Finset α → ℚ}
    (h : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1) :
    expect Y k (fun T => f T ^ 2) = expect Y k f := by
  apply mean_eq
  intro T hT
  rcases h T hT with he | he <;> rw [he] <;> norm_num

lemma variance_le_mean (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : k+1 ≤ Y.card)
    (f : Finset α → ℚ) (hi : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1) :
    expect Y k (fun T => (proj1 Y k f T)^2) ≤ expect Y k f := by
  have h := expect_cs Y k f (proj1 Y k f)
  rw [expect_mul_proj1 Y k hk hy f, indicator_sq hi] at h
  have hn := mean_sq_nonneg Y k (proj1 Y k f)
  have hy0 : 0 ≤ expect Y k f := (indicator_sq hi) ▸ mean_sq_nonneg Y k f
  nlinarith only [hn,hy0,h]

omit [LinearOrder α] in
private lemma mean_abs_bound (Y : Finset α) (k : ℕ) (hy : k ≤ Y.card)
    (g : Finset α → ℚ) {c : ℚ} (hc : 0 ≤ c)
    (hg : expect Y k (fun T => g T^2) ≤ c^2) :
    expect Y k (fun T => |g T|) ≤ c := by
  have h := expect_cs Y k (fun T => |g T|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, mean_const Y k hy] at h
  nlinarith only [h,hg,hc]

omit [LinearOrder α] in
private lemma twice_positive (Y : Finset α) (k : ℕ) (L : Finset α → ℚ)
    (h : expect Y k L = 0) :
    expect Y k (fun T => |L T|) = 2 * expect Y k (fun T => max (L T) 0) := by
  have e : (fun T => |L T|) = fun T => 2 * max (L T) 0 - L T := by
    funext T
    rw [abs_eq_max_neg, max_def, max_def]
    split_ifs <;> linarith
  rw [e,mean_sub,mean_mul,h,sub_zero]

/-- If every present set raises the disjoint hole density by at least δ,
then there is a uniform upper bound on δ. -/
theorem density_gap (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3*k ≤ Y.card)
    (f : Finset α → ℚ) (hs : MovesRight Y k f)
    (hi : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1)
    {t δ : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) (hδ : 0 ≤ δ)
    (hsparse : expect Y k f ≤ t^2)
    (hb : ∀ i ∈ Y, (level1Coeff Y k f i)^2 ≤ 16*t^2)
    (hinc : ∀ T ∈ Y.powersetCard k, f T = 0 →
      expect Y k f + δ ≤ bipartiteOp Y k k f T) :
    (1 - expect Y k f) * δ ≤ 17 * ratio Y.card k ^ 2 * t^2 := by
  have hy' : k+1 ≤ Y.card := by omega
  have hf : ∀ T ∈ Y.powersetCard k, 0 ≤ f T := by
    intro T hT
    rcases hi T hT with he|he <;> norm_num [he]
  have hf' : ∀ T ∈ Y.powersetCard k, f T ≤ 1 := by
    intro T hT
    rcases hi T hT with he|he <;> norm_num [he]
  let L := proj1 Y k f
  let R := bipartiteOp Y k k (projGe2 Y k f)
  let P := fun T => max (L T) 0
  let D := ratio Y.card k
  let v := expect Y k (fun T => (L T)^2)
  let u := expect Y k P
  let y := expect Y k f
  have hD : 0 < D := by
    unfold D ratio
    exact div_pos (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast (show 0 < Y.card-k by omega))
  have hu : 0 ≤ u := mean_nonneg fun _ _ => le_max_right _ _
  have hv : 0 ≤ v := mean_sq_nonneg _ _ _
  have hy0 : 0 ≤ y := mean_nonneg hf
  have hvs : v ≤ t^2 := (variance_le_mean Y k hk hy' f hi).trans hsparse
  have hL0 : expect Y k L = 0 := expect_proj1_eq_zero _ _ hk hy' _
  have hR0 : expect Y k R = 0 := by
    unfold R
    rw [mean_op Y k (by omega)]
    unfold expect
    rw [sum_projGe2_eq_zero Y k hk hy',zero_div]
  have hR : expect Y k (fun T => R T ^ 2) ≤ D^4 * t^2 :=
    (remainder_sq Y k hk (by omega) f hf hf').trans
      (mul_le_mul_of_nonneg_left hsparse (by positivity))
  have hrabs : expect Y k (fun T => |R T|) ≤ D^2*t := by
    apply mean_abs_bound Y k (by omega) R (by positivity)
    exact hR.trans (by apply le_of_eq; ring)
  have hrh : -(D^2*t^2) ≤ expect Y k (fun T => f T * R T) := by
    have hc := expect_cs Y k f R
    rw [indicator_sq hi] at hc
    have hbb := mul_le_mul hsparse hR (mean_sq_nonneg Y k R) (sq_nonneg t)
    nlinarith only [hc,hbb, mul_nonneg (sq_nonneg D) (sq_nonneg t)]
  have htest : ∀ T ∈ Y.powersetCard k, f T = 0 → δ + D * L T ≤ R T := by
    intro T hT h0
    unfold R L D
    rw [op_remainder Y k hk (by omega) f T hT]
    linarith only [hinc T hT h0]
  have hU : u ≤ D*t + v + y*u := by
    have hm : expect Y k (fun T => D * P T) ≤
        expect Y k (fun T => |R T| + D * (f T * P T)) := by
      apply mean_mono
      intro T hT
      rcases hi T hT with he|he
      · rw [he, zero_mul, mul_zero,add_zero]
        unfold P
        rcases max_choice (L T) 0 with e|e
        · rw [e]
          exact le_trans (by linarith only [htest T hT he, hδ] : D*L T ≤ R T) (le_abs_self _)
        · rw [e, mul_zero]
          exact abs_nonneg _
      · rw [he,one_mul]
        exact le_add_of_nonneg_left (abs_nonneg _)
    rw [mean_mul, mean_add,mean_mul] at hm
    have hp : expect Y k (fun T => f T * P T) ≤ v + y*u := positive_projection Y k hk hy' f hs
    apply le_of_mul_le_mul_left _ hD
    unfold u at *
    linarith only [hm, hrabs, mul_le_mul_of_nonneg_left hp hD.le]
  have hV : v ≤ 16*D*t^2 := by
    have h : v ≤ 7*t*expect Y k (fun T => |L T|) :=
      variance_le_abs Y k hk hy (level1Coeff Y k f) (sum_level1Coeff_eq_zero Y k hk hy' f)
        ht hb hvs
    rw [twice_positive Y k L hL0] at h
    have h' : v ≤ 14*t*u := by unfold u P; linarith only [h]
    have hyv : y ≤ 1/1000 := hsparse.trans (by nlinarith only [ht,ht'])
    have hu' : u ≤ 8/7 * (D*t) := by
      linarith only [hU, h', mul_le_mul_of_nonneg_right ht' hu,
        mul_le_mul_of_nonneg_right hyv hu,hu]
    linarith only [h',mul_le_mul_of_nonneg_left hu' ht]
  have hall : expect Y k (fun _ => δ) - δ * y ≤
      (expect Y k R - expect Y k (fun T => f T * R T)) -
      D * (expect Y k L - expect Y k (fun T => f T * L T)) := by
    unfold y
    rw [← mean_mul, ← mean_sub, ← mean_sub, ← mean_sub, ← mean_mul, ← mean_sub]
    apply mean_mono
    intro T hT
    rcases hi T hT with he|he
    · rw [he, mul_zero, zero_mul, zero_mul]
      linarith only [htest T hT he]
    · rw [he, mul_one, one_mul, one_mul]
      ring_nf
      exact le_rfl
  rw [mean_const Y k (by omega),hR0,hL0] at hall
  have hEL : expect Y k (fun T => f T * L T) = v := expect_mul_proj1 Y k hk hy' f
  rw [hEL] at hall
  change (1-y) * δ ≤ 17*D^2*t^2
  linarith only [hall,hrh,mul_le_mul_of_nonneg_left hV hD.le]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [LinearOrder α]

private lemma choose_half (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ((n-1).choose (k-1) : ℚ) ≤ 2 * ((n-2).choose (k-1) : ℚ) := by
  have h := Nat.choose_mul_succ_eq (n-2) (k-1)
  rw [show n-2+1=n-1 by omega, show n-1-(k-1)=n-k by omega] at h
  have h' : (n-1).choose (k-1)*(n-k) ≤ 2*(n-2).choose (k-1)*(n-k) := by
    rw [← h, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hc := Nat.le_of_mul_le_mul_right h' (by omega : 0 < n-k)
  exact_mod_cast hc

lemma coeff_lower (Y : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 2*k ≤ Y.card)
    (f : Finset α → ℚ) (hf : ∀ T ∈ Y.powersetCard k, 0 ≤ f T) (i : α) :
    -(2 * expect Y k f) ≤ level1Coeff Y k f i := by
  have hden : 0 < ((Y.card-2).choose (k-1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k-1 ≤ Y.card-2)
  have hsum : 0 ≤ ∑ T ∈ Y.powersetCard k, if i ∈ T then f T else 0 :=
    sum_nonneg fun T hT => ite_nonneg (hf T hT) le_rfl
  have he : (k : ℚ) / Y.card * (∑ T ∈ Y.powersetCard k, f T) =
      ((Y.card-1).choose (k-1) : ℚ) * expect Y k f := by
    rw [← choose_pred_eq_mul_div _ _ hk (by omega : k ≤ Y.card)]
    unfold expect
    ring
  unfold level1Coeff
  rw [le_div_iff₀ hden, he]
  linarith only [hsum, mul_le_mul_of_nonneg_right (choose_half _ _ hk hy) (mean_nonneg hf)]

/-- A family with a common tail of maximal degree has all coefficients
bounded by four times the square root of the hole density. -/
theorem repeated_max_bound (Y Z : Finset α) (k : ℕ) (hk : 1 ≤ k) (hy : 3*k ≤ Y.card)
    (hz : Z ⊆ Y) (hz' : Y.card ≤ 5*k*Z.card)
    (f : Finset α → ℚ) (hi : ∀ T ∈ Y.powersetCard k, f T = 0 ∨ f T = 1)
    (hm : ∀ i ∈ Y, ∀ j ∈ Z, level1Coeff Y k f i ≤ level1Coeff Y k f j)
    {t : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : expect Y k f ≤ t^2) :
    ∀ i ∈ Y, (level1Coeff Y k f i)^2 ≤ 16*t^2 := by
  let b := level1Coeff Y k f
  have hb := sum_level1Coeff_eq_zero Y k hk (by omega) f
  have hv := (variance_le_mean Y k hk (by omega) f hi).trans h
  have hq : q1 Y.card k * (∑ j ∈ Y, (b j)^2) ≤ 2*t^2 :=
    (level1_cost Y k hk hy b hb).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hy0 : (0 : ℚ) < Y.card := by exact_mod_cast (show 0 < Y.card by omega)
  have hc : 1 ≤ 5 * q1 Y.card k * (Z.card : ℚ) := by
    have h' : (Y.card : ℚ) ≤ 5 * k * (Z.card : ℚ) := by exact_mod_cast hz'
    unfold q1
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hy0, one_mul]
    exact h'
  intro i hiY
  change (b i)^2 ≤ 16*t^2
  by_cases hp : 0 ≤ b i
  · have hl : (Z.card : ℚ) * (b i)^2 ≤ ∑ j ∈ Y, (b j)^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact le_trans (sum_le_sum fun j hj => pow_le_pow_left₀ hp (hm i hiY j hj) 2)
        (sum_le_sum_of_subset_of_nonneg hz (fun j _ _ => sq_nonneg (b j)))
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (b i)),
      mul_le_mul_of_nonneg_left hl (q1_nonneg Y.card k), hq, sq_nonneg t]
  have hh : ∀ T ∈ Y.powersetCard k, 0 ≤ f T := by
    intro T hT
    rcases hi T hT with e|e <;> norm_num [e]
  have hm' : -(2*expect Y k f) ≤ b i := coeff_lower Y k hk (by omega) f hh i
  have hl : -2*t ≤ b i := by nlinarith only [hm',h,ht,ht']
  nlinarith only [hl,hp,sq_nonneg t]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset OMA.R_Erdos1020_erdos_1020_R2

variable {α : Type*} [DecidableEq α]

/-- Extend disjoint edges by a single nonempty edge. -/
lemma extend_edges {F M : Finset (Finset α)} {A : Finset α} {s : ℕ}
    (hA : A ∈ F) (hne : A.Nonempty) (hM : M ⊆ F) (hc : M.card = s)
    (hpair : (M : Set (Finset α)).Pairwise Disjoint)
    (hd : ∀ B ∈ M, Disjoint A B) : F.HasHypergraphMatching (s+1) := by
  have ha : A ∉ M := fun h => hne.ne_empty ((disjoint_self_iff_empty A).mp (hd A h))
  refine ⟨insert A M, insert_subset hA hM, by rw [card_insert_of_notMem ha,hc], ?_⟩
  rw [coe_insert, Set.pairwise_insert_of_symm]
  exact ⟨hpair,fun B hB _ => hd B hB⟩

/-- Removing one chosen edge reduces the forbidden matching size by one. -/
theorem complement_free {F : Finset (Finset α)} {A : Finset α} {s : ℕ}
    (hf : ¬ F.HasHypergraphMatching (s+1)) (hA : A ∈ F) (hne : A.Nonempty)
    (Y : Finset α) (k : ℕ) :
    ¬ (((Y \ A).powersetCard k).filter (· ∈ F)).HasHypergraphMatching s := by
  rintro ⟨M,hM,hc,hpair⟩
  apply hf
  apply extend_edges hA hne (M := M) (fun B hB => (mem_filter.mp (hM hB)).2) hc hpair
  intro B hB
  have hs := (mem_powersetCard.mp (mem_filter.mp (hM hB)).1).1
  exact (subset_sdiff.mp hs).2.symm

lemma fin_copy (Y : Finset α) (F : Finset (Finset α)) (r k : ℕ)
    (h : ¬ ((Y.powersetCard r).filter (· ∈ F)).HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin Y.card)), (∀ A ∈ G, A.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ G.card = ((Y.powersetCard r).filter (· ∈ F)).card := by
  classical
  let e : Fin Y.card ↪ α := Y.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ Y))
  have he : univ.map e = Y := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact (Y.equivFin.symm j).property
    · intro hi
      refine ⟨Y.equivFin ⟨i,hi⟩, mem_univ _, ?_⟩
      change (Y.equivFin.symm (Y.equivFin ⟨i,hi⟩)).val = i
      rw [Equiv.symm_apply_apply]
  let G := ((univ : Finset (Fin Y.card)).powersetCard r).filter (fun T => T.map e ∈ F)
  have heq : (Y.powersetCard r).filter (· ∈ F) = G.map (mapEmbedding e).toEmbedding := by
    conv => lhs; arg 2; rw [← he]
    rw [powersetCard_map, filter_map]
    rfl
  refine ⟨G, fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2, ?_, ?_⟩
  · rintro ⟨M,hM,hc,hpair⟩
    apply h
    rw [heq]
    refine ⟨M.map (mapEmbedding e).toEmbedding, map_subset_map.mpr hM,
      by rw [card_map,hc], ?_⟩
    intro A hA B hB hab
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_map.mp hB
    exact (disjoint_map e).mpr (hpair hU hV (fun eq => hab (by rw [eq])))
  · rw [heq,card_map]

variable {n r s : ℕ}

/-- Maximum size, plus the usual shifting property. -/
structure Saturated (n r s : ℕ) (G : Finset (Finset (Fin n))) : Prop where
  uniform : ∀ E ∈ G, E.card = r
  free : ¬ G.HasHypergraphMatching (s+1)
  maximum : ∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
    ¬ H.HasHypergraphMatching (s+1) → H.card ≤ G.card
  shift : ∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
    insert j T ∈ G → insert i T ∈ G

theorem exists_saturated (F : Finset (Finset (Fin n)))
    (hF : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    ∃ G, Saturated n r s G ∧ F.card ≤ G.card := by
  classical
  let C := (univ : Finset (Finset (Finset (Fin n)))).filter fun H =>
    (∀ E ∈ H, E.card = r) ∧ ¬ H.HasHypergraphMatching (s+1)
  have hFC : F ∈ C := mem_filter.mpr ⟨mem_univ _,hF,hf⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image C card ⟨F,hFC⟩
  obtain ⟨_,hu,hn⟩ := mem_filter.mp hH
  obtain ⟨G,hc,hg,hgf,hs⟩ := Shifting.exists_shifted r (s+1) H hu hn
  refine ⟨G, ⟨hg,hgf,?_,?_⟩,hc.symm ▸ hmax F hFC⟩
  · intro K hk hnk
    rw [hc]
    exact hmax K (mem_filter.mpr ⟨mem_univ _,hk,hnk⟩)
  · intro T i j hij hi hj h
    have hh := Shifting.shifted_mem G hs (insert j T) h i j hij
      (by simp [hij.ne,hi]) (mem_insert_self _ _)
    have eq : (insert j T ∪ {i}) \ {j} = insert i T := by
      ext x
      by_cases he : x = j
      · subst x
        simp [hij.ne',hj]
      · simp [he]
    rwa [eq] at hh

variable {G : Finset (Finset (Fin n))}

lemma Saturated.blocker (h : Saturated n r s G) (A : Finset (Fin n)) (ha : A.card = r)
    (hA : A ∉ G) :
    ∃ M ⊆ G, M.card = s ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ E ∈ M, Disjoint A E := by
  have hm : (insert A G).HasHypergraphMatching (s+1) := by
    by_contra hf
    have hh := h.maximum (insert A G) (by
      intro E hE
      rcases mem_insert.mp hE with rfl|hE
      · exact ha
      · exact h.uniform _ hE) hf
    rw [card_insert_of_notMem hA] at hh
    omega
  obtain ⟨M,hM,hc,hd⟩ := hm
  have hAM : A ∈ M := by
    by_contra hn
    apply h.free
    refine ⟨M, ?_,hc,hd⟩
    intro E he
    exact (mem_insert.mp (hM he)).resolve_left fun eq => hn (eq ▸ he)
  refine ⟨M.erase A, ?_, by rw [card_erase_of_mem hAM,hc]; omega, ?_, ?_⟩
  · intro E hE
    exact (mem_insert.mp (hM (mem_of_mem_erase hE))).resolve_left (mem_erase.mp hE).1
  · intro E he B hb
    exact hd (mem_of_mem_erase he) (mem_of_mem_erase hb)
  · intro E he
    exact hd hAM (mem_of_mem_erase he) (mem_erase.mp he).1.symm

/-- Edges containing a tail label can use any other label instead. -/
theorem Saturated.exchange (h : Saturated n r s G) (hr : 1 ≤ r)
    (T : Finset (Fin n)) (ht : T.card + 1 = r) (i j : Fin n) (hi : i ∉ T) (hj : j ∉ T)
    (hlate : r*(s+1)-1 ≤ j.val) (hT : insert j T ∈ G) : insert i T ∈ G := by
  by_contra hn
  obtain ⟨M,hM,hc,hpair,hd⟩ := h.blocker (insert i T) (by rw [card_insert_of_notMem hi,ht]) hn
  let U := M.biUnion id ∪ T
  have hu : U.card ≤ s*r + T.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    calc
      (M.biUnion id).card ≤ ∑ E ∈ M, E.card := card_biUnion_le
      _ = ∑ _ ∈ M, r := sum_congr rfl fun E he => h.uniform E (hM he)
      _ = s*r := by rw [sum_const,hc,smul_eq_mul]
  have hroom : U.card < ((univ : Finset (Fin n)).filter (fun x => x.val < j.val+1)).card := by
    rw [Shifting.card_lt _ (by omega)]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm r s] at hlate
    omega
  obtain ⟨x,hx,hxU⟩ := exists_mem_notMem_of_card_lt_card hroom
  have hxT : x ∉ T := fun hh => hxU (mem_union_right _ hh)
  have he : insert x T ∈ G := by
    have hle : x ≤ j := Nat.le_of_lt_succ (mem_filter.mp hx).2
    rcases hle.eq_or_lt with h'|h'
    · rwa [h']
    exact h.shift T x j h' hxT hj hT
  apply h.free
  apply extend_edges he (by exact ⟨x,mem_insert_self _ _⟩) hM hc hpair
  intro E hE
  rw [disjoint_insert_left]
  refine ⟨fun hxe => hxU (mem_union_left _ (mem_biUnion.mpr ⟨E,hE,hxe⟩)), ?_⟩
  exact (hd E hE).mono_left (subset_insert _ _)

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean
open OMA.R_Erdos1020_erdos_1020_R2

variable {α : Type*} [DecidableEq α]

def holes (G : Finset (Finset α)) (T : Finset α) : ℚ :=
  if T ∈ G then 0 else 1

lemma holes_values (G : Finset (Finset α)) (T : Finset α) :
    holes G T = 0 ∨ holes G T = 1 := by
  unfold holes
  split <;> simp

lemma holes_mono (G : Finset (Finset α)) {T U : Finset α}
    (h : U ∈ G → T ∈ G) : holes G T ≤ holes G U := by
  unfold holes
  split_ifs with ht hu hu
  · exact le_rfl
  · exact zero_le_one
  · exact (ht (h hu)).elim
  · exact le_rfl

lemma hole_density (Y : Finset α) (r : ℕ) (hr : r ≤ Y.card) (F : Finset (Finset α)) :
    expect Y r (holes F) = 1 -
      (((Y.powersetCard r).filter (· ∈ F)).card : ℚ) / (Y.card.choose r : ℚ) := by
  have eq : holes F = fun T => 1 - if T ∈ F then (1 : ℚ) else 0 := by
    funext T
    unfold holes
    split <;> norm_num
  rw [eq,mean_sub,mean_const Y r hr]
  unfold expect
  rw [sum_boole]

variable {n r s : ℕ} {G : Finset (Finset (Fin n))}

lemma full_hole_density (hr : r ≤ n) (hg : ∀ E ∈ G, E.card = r) :
    expect univ r (holes G) = 1 - (G.card : ℚ) / (n.choose r : ℚ) := by
  have e : ((univ : Finset (Fin n)).powersetCard r).filter (· ∈ G) = G := by
    ext E
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
    exact ⟨fun h => h.2, fun h => ⟨hg _ h,h⟩⟩
  rw [hole_density _ r (by simpa using hr), e, card_univ, Fintype.card_fin]

lemma Saturated.ordered_holes (h : Saturated n r s G) :
    MovesRight univ r (holes G) := by
  intro T _ _ i _ j _ hij hi hj
  exact holes_mono G (h.shift T i j hij hi hj)

lemma Saturated.bound_coeff (h : Saturated n r s G) (hr : 1 ≤ r)
    (hn : 4*(r*(s+1))+s ≤ 4*n) (hn' : 3*r ≤ n)
    {t : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsp : expect univ r (holes G) ≤ t^2) :
    ∀ i ∈ (univ : Finset (Fin n)), (level1Coeff univ r (holes G) i)^2 ≤ 16*t^2 := by
  let Z := (univ : Finset (Fin n)).filter fun x => r*(s+1)-1 ≤ x.val ∧ x.val < n
  have hc : Z.card = n - (r*(s+1)-1) := Shifting.card_Ico _ _ (by omega) le_rfl
  have hpos : 1 ≤ r*(s+1) := Nat.mul_pos hr (Nat.succ_pos _)
  have hq : s+1 ≤ 4*Z.card := by omega
  have hq' : n ≤ 5*r*Z.card := by
    have h1 := Nat.mul_le_mul_left r hq
    have h2 := Nat.mul_le_mul_right Z.card hr
    nlinarith only [h1,h2,show n ≤ r*(s+1)+Z.card by omega]
  apply repeated_max_bound univ Z r hr (by simpa using hn') (subset_univ _)
    (by simpa using hq') (holes G) (fun T _ => holes_values G T) _ ht ht' hsp
  intro i hi j hj
  apply coeff_compare hi (mem_univ j)
  intro T _ htT hiT hjT
  exact holes_mono G (h.exchange hr T htT i j hiT hjT (mem_filter.mp hj).2.1)

lemma Saturated.gap (h : Saturated n r s G) (hr : 1 ≤ r)
    (hn : 4*(r*(s+1))+s ≤ 4*n) (hn' : 3*r ≤ n)
    {t δ : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) (hδ : 0 ≤ δ)
    (hsp : expect univ r (holes G) ≤ t^2)
    (hinc : ∀ E ∈ G, expect univ r (holes G) + δ ≤ expect (univ \ E) r (holes G)) :
    (1 - expect univ r (holes G)) * δ ≤ 17 * ratio n r ^ 2 * t^2 := by
  have hi : ∀ E ∈ (univ : Finset (Fin n)).powersetCard r, holes G E = 0 →
      expect univ r (holes G) + δ ≤ bipartiteOp univ r r (holes G) E := by
    intro E he he0
    rw [op_eq_complement he]
    apply hinc
    by_contra hh
    simp [holes, hh] at he0
  simpa only [card_univ,Fintype.card_fin] using
    density_gap univ r hr (by simpa using hn') (holes G) h.ordered_holes
      (fun T _ => holes_values G T) ht ht' hδ hsp
      (h.bound_coeff hr hn hn' ht (by linarith) hsp) hi

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean
open OMA.R_Erdos1020_erdos_1020_R2

def loss (s : ℕ) : ℚ := (1 + 200 / (s : ℚ)) / 100000000

def gain (s : ℕ) : ℚ := 1 / (500000 * (s : ℚ)^2)

lemma gain_pos (s : ℕ) (hs : 1 ≤ s) : 0 < gain s := by
  have h : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
  unfold gain
  positivity

private lemma loss_small (s : ℕ) (hs : 1 ≤ s) (hs' : s ≤ 1000) :
    loss s ≤ 1 / ((s : ℚ)+1) := by
  have h : (1:ℚ) ≤ s := by exact_mod_cast hs
  have h' : (s : ℚ) ≤ 1000 := by exact_mod_cast hs'
  have h1 : (200:ℚ) / s ≤ 200 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h2 : (1:ℚ)/1001 ≤ 1 / ((s : ℚ)+1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  unfold loss
  linarith

private lemma loss_large (s : ℕ) (hs : 1000 < s) : loss s ≤ (1/5000)^2 := by
  have h : (1000:ℚ) < s := by exact_mod_cast hs
  have h1 : (200:ℚ) / s ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  unfold loss
  linarith

private lemma loss_step (s : ℕ) (hs : 1000 < s) :
    loss s + gain s ≤ loss (s-1) := by
  have h : (1000:ℚ) < s := by exact_mod_cast hs
  have h0 : (0:ℚ) < s := by linarith
  have h1 : (0:ℚ) < (s:ℚ)-1 := by linarith
  unfold loss gain
  rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
  field_simp
  linarith

private lemma ratio_upper (n r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r*(s+1) ≤ n) :
    ratio n r ≤ 1 / (s : ℚ) := by
  rw [Nat.mul_add, Nat.mul_one] at hn
  have hp : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
  have hrs : 1 ≤ r*s := Nat.mul_pos hr hs
  have hd : (0:ℚ) < ((n-r:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < n-r)
  unfold ratio
  rw [div_le_div_iff₀ hd hp, one_mul]
  exact_mod_cast (show r*s ≤ n-r by omega)

private lemma violates_gap (n r s : ℕ) (hr : 1 ≤ r) (hs : 1000 < s)
    (hn : r*(s+1) ≤ n) {y : ℚ} (hy : y ≤ (1/5000)^2) :
    17 * ratio n r ^ 2 * (1/5000)^2 < (1-y)*gain s := by
  have h := pow_le_pow_left₀ (ratio_nonneg n r) (ratio_upper n r s hr (by omega) hn) 2
  have h0 : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 17)) (by positivity))
  unfold gain
  field_simp
  linarith

private lemma base_loss {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hs' : s ≤ 1000)
    (hn : r*(s+1) ≤ n) (G : Finset (Finset (Fin n)))
    (hg : ∀ E ∈ G, E.card = r) (hf : ¬ G.HasHypergraphMatching (s+1)) :
    loss s ≤ 1 - (G.card : ℚ) / n.choose r := by
  have hrn : r ≤ n := (Nat.le_mul_of_pos_right r (by omega : 0 < s+1)).trans hn
  have hc : 0 < (n.choose r : ℚ) := by exact_mod_cast Nat.choose_pos hrn
  have hp := packing_density n r (s+1) hr (by omega) (by rwa [Nat.mul_comm]) G hg hf
  rw [Nat.add_sub_cancel] at hp
  have hp' : ((s : ℚ)+1)*G.card ≤ (s : ℚ)*n.choose r := by exact_mod_cast hp
  apply (loss_small s hs hs').trans
  field_simp
  linarith

/-- An explicit deficit for every forbidden matching size and rank. -/
theorem dense_loss (r : ℕ) (hr : 1 ≤ r) (s : ℕ) (hs : 1 ≤ s) (n : ℕ)
    (hn : 4*(r*(s+1)) + s ≤ 4*n) (F : Finset (Finset (Fin n)))
    (hu : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    loss s ≤ 1 - (F.card : ℚ) / n.choose r := by
  induction s using Nat.strong_induction_on generalizing n with
  | h s ih =>
    have hroom : r*(s+1) ≤ n := by omega
    have hrn := (Nat.le_mul_of_pos_right r (by omega : 0 < s+1)).trans hroom
    by_cases hsmall : s ≤ 1000
    · exact base_loss hr hs hsmall hroom F hu hf
    have hbig : 1000 < s := by omega
    have h3 : 3*r ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left r (by omega : 3 ≤ s+1)).trans hroom
    obtain ⟨G,hg,hc⟩ := exists_saturated F hu hf
    suffices h : loss s ≤ expect univ r (holes G) by
      rw [full_hole_density hrn hg.uniform] at h
      exact h.trans (sub_le_sub_left (div_le_div_of_nonneg_right
        (by exact_mod_cast hc : (F.card : ℚ) ≤ G.card) (by positivity)) _)
    by_contra! hbad
    have hsp : expect univ r (holes G) ≤ (1/5000)^2 :=
      hbad.le.trans (loss_large _ hbig)
    apply (not_lt_of_ge (hg.gap hr hn h3 (by norm_num : (0:ℚ) ≤ 1/5000) (by norm_num)
      (gain_pos s hs).le hsp ?_)) (violates_gap n r s hr hbig hroom hsp)
    intro E he
    have hEc := hg.uniform E he
    have hne : E.Nonempty := card_pos.mp (by omega)
    let Y := (univ : Finset (Fin n)) \ E
    have hY : Y.card = n-r := by
      unfold Y
      rw [card_sdiff_of_subset (subset_univ E),card_univ,Fintype.card_fin,hEc]
    have hfree := complement_free hg.free he hne univ r
    obtain ⟨H,huH,hfH,hcard⟩ := fin_copy Y G r s hfree
    have hs' : s-1+1 = s := by omega
    have hroom' : 4*(r*(s-1+1))+(s-1) ≤ 4*Y.card := by
      rw [hs',hY]
      rw [Nat.mul_add,Nat.mul_one] at hn
      omega
    have hi := ih (s-1) (by omega) (by omega) Y.card hroom' H huH (by rwa [hs'])
    rw [hcard] at hi
    change _ ≤ expect Y r (holes G)
    rw [hole_density Y r (by omega)]
    exact (add_le_add hbad.le le_rfl).trans ((loss_step s hbig).trans hi)

/-- Rank-independent dense matching theorem on an arbitrary finite host. -/
theorem dense_matching {α : Type*} [DecidableEq α] (Y : Finset α)
    (r : ℕ) (hr : 1 ≤ r) (s : ℕ) (hs : 1 ≤ s)
    (hn : 4*(r*(s+1)) + s ≤ 4*Y.card) (F : Finset (Finset α))
    (hd : 100000000 * (Y.card.choose r - ((Y.powersetCard r).filter (· ∈ F)).card)
      < Y.card.choose r) :
    ((Y.powersetCard r).filter (· ∈ F)).HasHypergraphMatching (s+1) := by
  by_contra hf
  obtain ⟨G,hu,hg,hc⟩ := fin_copy Y F r (s+1) hf
  have h := dense_loss r hr s hs Y.card hn G hu hg
  have hle : G.card ≤ Y.card.choose r := by
    rw [hc, ← card_powersetCard]
    exact card_filter_le _ _
  rw [← hc] at hd
  have hd' : (100000000 : ℚ) * ((Y.card.choose r : ℚ)-G.card) < Y.card.choose r := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hd
  have hrn : r ≤ Y.card := (Nat.le_mul_of_pos_right r (by omega : 0 < s+1)).trans (by omega)
  have hc' : 0 < (Y.card.choose r : ℚ) := by exact_mod_cast Nat.choose_pos hrn
  have hlo : (1:ℚ)/100000000 ≤ loss s := by
    unfold loss
    linarith only [show 0 ≤ (200:ℚ)/s by positivity]
  have hbound := hlo.trans h
  field_simp at hbound
  linarith only [hbound,hd']

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

/-- Basic tolerance used in the proof. -/
def tol : ℚ := 1 / 1000000000000

lemma tol_pos : 0 < tol := by norm_num [tol]

variable {α : Type*} [DecidableEq α]

/-- Evaluation of an indicator on a uniform layer. -/
def ind (A : Finset (Finset α)) (E : Finset α) : ℚ := if E ∈ A then 1 else 0

def dens (U : Finset α) (k : ℕ) (A : Finset (Finset α)) := expect U k (ind A)

lemma ind_nonneg (A : Finset (Finset α)) (E : Finset α) : 0 ≤ ind A E := by
  unfold ind
  split <;> norm_num

lemma ind_le_one (A : Finset (Finset α)) (E : Finset α) : ind A E ≤ 1 := by
  unfold ind
  split <;> norm_num

lemma dens_nonneg (U : Finset α) (k : ℕ) (A : Finset (Finset α)) :
    0 ≤ dens U k A := mean_nonneg fun E _ => ind_nonneg A E

lemma dens_le_one (U : Finset α) (k : ℕ) (hk : k ≤ U.card) (A : Finset (Finset α)) :
    dens U k A ≤ 1 := by
  have h := mean_mono (Y := U) (k := k) (f := ind A) (g := fun _ => 1)
    (fun E _ => ind_le_one A E)
  rwa [mean_const _ _ hk] at h

lemma dens_card (U : Finset α) (k : ℕ) (A : Finset (Finset α)) :
    dens U k A = (((U.powersetCard k).filter (· ∈ A)).card : ℚ) / (U.card.choose k : ℚ) := by
  unfold dens expect ind
  rw [sum_boole]

lemma missing_dens (U : Finset α) (k : ℕ) (hk : k ≤ U.card) (A : Finset (Finset α)) :
    expect U k (holes A) = 1 - dens U k A := by
  rw [hole_density U k hk, dens_card]

lemma ind_sq (U : Finset α) (k : ℕ) (A : Finset (Finset α)) :
    expect U k (fun E => ind A E ^ 2) = dens U k A := by
  refine mean_eq fun E _ => ?_
  unfold ind
  split <;> norm_num

lemma pythagoras (U : Finset α) (k : ℕ) (hk : 1 ≤ k) (hU : k+1 ≤ U.card)
    (F : Finset (Finset α)) :
    expect U k (fun T => proj1 U k (ind F) T ^ 2) +
    expect U k (fun T => projGe2 U k (ind F) T ^ 2) =
    dens U k F - dens U k F ^ 2 := by
  rw [← expect_sub_mean_sq_eq U k hk hU]
  have e : ∀ T, (ind F T - expect U k (ind F)) ^ 2 =
      (ind F T)^2 - 2*dens U k F * ind F T + dens U k F ^ 2 := by
    intro T
    unfold dens
    ring
  simp_rw [e]
  rw [mean_add,mean_sub,mean_mul,ind_sq,mean_const U k (by omega)]
  unfold dens
  ring

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

lemma op_on_smaller {U E : Finset α} {r : ℕ} (hE : E ∈ U.powersetCard r)
    (k : ℕ) (f : Finset α → ℚ) : bipartiteOp U k r f E = expect (U \ E) k f := by
  have heq : (U.powersetCard k).filter (Disjoint E) = (U \ E).powersetCard k := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm]
    tauto
  unfold bipartiteOp expect
  rw [← sum_filter, heq, card_sdiff_of_subset (mem_powersetCard.mp hE).1,
    (mem_powersetCard.mp hE).2]

lemma sigma1_le (n k r : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r) (hy : 3*r ≤ n) :
    sigma1Sq n k r ≤ ratio n r ^ 2 := by
  have h1 : (0:ℚ) < ((n-r:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < n-r)
  have hx : (k : ℚ) / ((n-k:ℕ):ℚ) ≤ (r : ℚ) / ((n-r:ℕ):ℚ) :=
    div_le_div₀ (by positivity) (by exact_mod_cast hkr) h1
      (by exact_mod_cast (show n-r ≤ n-k by omega))
  have he : sigma1Sq n k r = ratio n r * ((k : ℚ) / ((n-k:ℕ):ℚ)) := by
    unfold sigma1Sq ratio
    rw [div_mul_div_comm, Nat.cast_mul, Nat.cast_mul]
  rw [he,sq]
  exact mul_le_mul_of_nonneg_left hx (ratio_nonneg _ _)

lemma sigma2_le_first (n k r : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r) (hy : 3*r ≤ n) :
    sigma2Sq n k r ≤ sigma1Sq n k r := by
  rw [sigma2Sq_div_sigma1Sq n k r hk (hk.trans hkr) (by omega)]
  have hp : 0 < (((n-r-1)*(n-k-1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < n-r-1) (by omega : 0 < n-k-1)
  rw [div_le_iff₀ hp]
  apply mul_le_mul_of_nonneg_left _ (sigma1Sq_nonneg _ _ _)
  exact_mod_cast Nat.mul_le_mul (by omega : r-1 ≤ n-r-1) (by omega : k-1 ≤ n-k-1)

def changeSq (U : Finset α) (k : ℕ) (F : Finset (Finset α)) (E : Finset α) : ℚ :=
  (dens (U \ E) k F - dens U k F)^2

lemma changeSq_nonneg (U : Finset α) (k : ℕ) (F : Finset (Finset α)) (E : Finset α) :
    0 ≤ changeSq U k F E := sq_nonneg _

lemma changeSq_spectral (U : Finset α) (k r : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r)
    (hU : 3*r ≤ U.card) (F : Finset (Finset α)) :
    expect U r (changeSq U k F) ≤
      sigma1Sq U.card k r * expect U k (fun T => (proj1 U k (ind F) T) ^ 2) +
      sigma2Sq U.card k r * expect U k (fun T => (projGe2 U k (ind F) T) ^ 2) := by
  apply le_trans _ (bipartite_spectral_bound U k r hk hkr (by omega) (ind F))
  apply le_of_eq
  apply mean_eq
  intro E hE
  unfold changeSq dens
  rw [bipartiteOp_sub_const U k r (by omega) (ind F) _ E hE, op_on_smaller hE]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {α : Type*} [DecidableEq α]

theorem augment (C : Finset α) (F M K : Finset (Finset α))
    (hm : M ⊆ F) (hc : C.card = K.card)
    (hM : (M : Set (Finset α)).Pairwise Disjoint)
    (hK : (K : Set (Finset α)).Pairwise Disjoint)
    (hmk : ∀ E ∈ M, ∀ T ∈ K, Disjoint E T)
    (hcm : ∀ c ∈ C, ∀ E ∈ M, c ∉ E)
    (hck : ∀ c ∈ C, ∀ T ∈ K, c ∉ T)
    (hjoin : ∀ c ∈ C, ∀ T ∈ K, insert c T ∈ F) :
    F.HasHypergraphMatching (M.card + C.card) := by
  induction C using Finset.induction_on generalizing M K with
  | empty => exact ⟨M,hm,by simp,hM⟩
  | @insert x C hx ih =>
    rw [card_insert_of_notMem hx] at hc ⊢
    obtain ⟨T,hT⟩ := card_pos.mp (by omega : 0 < K.card)
    let E := insert x T
    have hxm : ∀ B ∈ M, x ∉ B := hcm x (mem_insert_self _ _)
    have hne : E ∉ M := fun h => hxm _ h (mem_insert_self _ _)
    have hrest : F.HasHypergraphMatching ((insert E M).card + C.card) := by
      refine ih (insert E M) (K.erase T) (insert_subset (hjoin x (mem_insert_self _ _) T hT) hm)
        (by rw [card_erase_of_mem hT]; omega) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [coe_insert,Set.pairwise_insert_of_symm]
        exact ⟨hM, fun B hB _ => disjoint_insert_left.mpr
          ⟨hxm B hB,(hmk B hB T hT).symm⟩⟩
      · intro U hU V hV
        exact hK (mem_of_mem_erase hU) (mem_of_mem_erase hV)
      · intro B hB U hU
        obtain ⟨hne',hU'⟩ := mem_erase.mp hU
        rcases mem_insert.mp hB with rfl|hB
        · exact disjoint_insert_left.mpr ⟨hck x (mem_insert_self _ _) U hU',hK hT hU' hne'.symm⟩
        exact hmk B hB U hU'
      · intro c hcc A hA
        have hcc' : c ∈ insert x C := mem_insert_of_mem hcc
        rcases mem_insert.mp hA with rfl|hA
        · have hcne : c ≠ x := fun h => hx (h ▸ hcc)
          exact fun h => (mem_insert.mp h).elim hcne (hck c hcc' T hT)
        exact hcm c hcc' A hA
      · intro c hcc U hU
        exact hck c (mem_insert_of_mem hcc) U (mem_of_mem_erase hU)
      · intro c hcc U hU
        exact hjoin c (mem_insert_of_mem hcc) U (mem_of_mem_erase hU)
    rw [card_insert_of_notMem hne] at hrest
    rwa [show M.card+(C.card+1) = M.card+1+C.card by omega]

theorem dense_of_dens (U : Finset α) (p g : ℕ) (hp : 1 ≤ p) (hg : 2 ≤ g)
    (hU : 4*(p*g) + (g-1) ≤ 4*U.card) (L : Finset (Finset α))
    (hd : 1 - 1/100000000 < dens U p L) :
    ((U.powersetCard p).filter (· ∈ L)).HasHypergraphMatching g := by
  have he : g-1+1 = g := by omega
  have hr : p ≤ U.card := (Nat.le_mul_of_pos_right p (by omega : 0 < g)).trans (by omega)
  have hden : 0 < (U.card.choose p : ℚ) := by exact_mod_cast Nat.choose_pos hr
  have hbb : ((U.powersetCard p).filter (· ∈ L)).card ≤ U.card.choose p := by
    rw [← card_powersetCard]
    exact card_filter_le _ _
  have hnum : 100000000 * (U.card.choose p - ((U.powersetCard p).filter (· ∈ L)).card)
      < U.card.choose p := by
    rw [dens_card,lt_div_iff₀ hden] at hd
    have h' : (100000000:ℚ) *
        ((U.card.choose p:ℚ) - ((U.powersetCard p).filter (· ∈ L)).card) < U.card.choose p := by
      linarith only [hd]
    rw [← Nat.cast_sub hbb] at h'
    exact_mod_cast h'
  have h := dense_matching U p hp (g-1) (by omega) (by rwa [he]) L hnum
  rwa [he] at h

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean

variable {n r s : ℕ} {S : Finset (Fin n)} {F : Finset (Finset (Fin n))}

def linkAt (F : Finset (Finset (Fin n))) (i : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun T => insert i T ∈ F

lemma mem_linkAt {T : Finset (Fin n)} {i : Fin n} : T ∈ linkAt F i ↔ insert i T ∈ F := by
  simp [linkAt]

end Erdos1020.Uniform

namespace Erdos1020.Uniform
open Finset hiding expect
open Erdos1020.Neon.StarSpectralLean
variable {n r s b : ℕ} {S C : Finset (Fin n)} {F : Finset (Finset (Fin n))}

/-- The usual left shifting condition. -/
def LeftClosed (F : Finset (Finset (Fin n))) : Prop :=
  ∀ T : Finset (Fin n), ∀ i j : Fin n, i < j → i ∉ T → j ∉ T →
    insert j T ∈ F → insert i T ∈ F

end Erdos1020.Uniform

namespace Erdos1020.Noise
open Finset
noncomputable section

variable {α : Type*}

abbrev Test (α : Type*) := Finset α → ℝ

structure Slice (α : Type*) where
  Y : Finset α
  r : ℕ

namespace Slice
variable (w : Slice α)

def Ω := w.Y.powersetCard w.r
def n : ℝ := w.Y.card
def b : ℝ := ((w.Y.card-2).choose (w.r-1) : ℝ) / w.Y.card.choose w.r
def p : ℝ := (w.r : ℝ)/w.n
def ev (f : Test α) : ℝ := (∑ S ∈ w.Ω, f S) / w.Y.card.choose w.r
def ip (f g : Test α) := w.ev (fun S => f S*g S)
def V (f : Test α) := w.ip f f
def M (f : Test α) := w.ev (fun S => |f S|)
def mix (e : α → α → ℝ) := w.b / (2*w.n) * ∑ i ∈ w.Y, ∑ j ∈ w.Y, e i j

lemma card : w.Ω.card = w.Y.card.choose w.r := card_powersetCard _ _

lemma n0 : 0 ≤ w.n := Nat.cast_nonneg _
lemma b0 : 0 ≤ w.b := by unfold b; positivity

lemma npos (h : 0 < w.Y.card) : 0 < w.n := Nat.cast_pos.mpr h

lemma ev_congr {f g : Test α} (h : ∀ S ∈ w.Ω, f S = g S) : w.ev f = w.ev g := by
  rw [ev,ev,sum_congr rfl h]

lemma ev_mono {f g : Test α} (h : ∀ S ∈ w.Ω, f S ≤ g S) : w.ev f ≤ w.ev g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

lemma ev_nonneg {f : Test α} (h : ∀ S ∈ w.Ω, 0 ≤ f S) : 0 ≤ w.ev f :=
  div_nonneg (sum_nonneg h) (by positivity)

lemma ev_const (hr : w.r ≤ w.Y.card) (a : ℝ) : w.ev (fun _ => a) = a := by
  have h : 0 < (w.Y.card.choose w.r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  rw [ev,sum_const,nsmul_eq_mul,w.card,mul_div_cancel_left₀ _ h.ne']

lemma ev_add (f g : Test α) : w.ev (fun S => f S+g S) = w.ev f+w.ev g := by
  rw [ev,sum_add_distrib,add_div,ev,ev]

lemma ev_sub (f g : Test α) : w.ev (fun S => f S-g S) = w.ev f-w.ev g := by
  rw [ev,sum_sub_distrib,sub_div,ev,ev]

lemma ev_mul (a : ℝ) (f : Test α) : w.ev (fun S => a*f S) = a*w.ev f := by
  rw [ev,← mul_sum,mul_div_assoc,ev]

lemma ev_div (a : ℝ) (f : Test α) : w.ev (fun S => f S/a) = w.ev f/a := by
  simp only [div_eq_inv_mul,ev_mul]

lemma ev_sum {β : Type*} (T : Finset β) (f : β → Test α) :
    w.ev (fun S => ∑ i ∈ T, f i S) = ∑ i ∈ T, w.ev (f i) := by
  simp only [ev,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

end Slice
end
end Erdos1020.Noise

namespace Erdos1020.Noise.Slice
open Finset
noncomputable section

variable {α : Type*} (w : Slice α)
lemma mem_Ω {S : Finset α} : S ∈ w.Ω ↔ S ⊆ w.Y ∧ S.card = w.r := mem_powersetCard

end
end Erdos1020.Noise.Slice

namespace Erdos1020.Noise
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]

namespace Slice
variable (w : Slice α)

def atRank (t : ℕ) : Slice α := ⟨w.Y,t⟩
def outside (t : ℕ) (S : Finset α) : Slice α := ⟨w.Y \ S,t-w.r⟩
def lift (f : Test α) : Test α := fun U => (Slice.mk U w.r).ev f
def back (t : ℕ) (g : Test α) : Test α := fun S =>
  (w.outside t S).ev (fun C => g (S ∪ C))

lemma outside_card {S : Finset α} (hS : S ∈ w.Ω) (t : ℕ) :
    (w.outside t S).Y.card = w.Y.card-w.r := by
  obtain ⟨hs,hc⟩ := w.mem_Ω.mp hS
  exact (card_sdiff_of_subset hs).trans (by rw [hc])

lemma extend_set {t : ℕ} (ht : w.r ≤ t) {S C : Finset α} (hS : S ∈ w.Ω)
    (hC : C ∈ (w.outside t S).Ω) : S ∪ C ∈ (w.atRank t).Ω := by
  obtain ⟨hs,hc⟩ := w.mem_Ω.mp hS
  obtain ⟨he,hk⟩ := (w.outside t S).mem_Ω.mp hC
  obtain ⟨he,hd⟩ := subset_sdiff.mp he
  refine (w.atRank t).mem_Ω.mpr ⟨union_subset hs he,?_⟩
  rw [card_union_of_disjoint hd.symm,hc,hk]
  exact Nat.add_sub_of_le ht

lemma outside_sum {t : ℕ} (ht : w.r ≤ t) {S : Finset α} (hS : S ∈ w.Ω) (g : Test α) :
    (∑ C ∈ (w.outside t S).Ω, g (S ∪ C)) =
    ∑ U ∈ (w.atRank t).Ω, if S ⊆ U then g U else 0 := by
  rw [← sum_filter]
  refine sum_bij' (fun C _ => S ∪ C) (fun U _ => U \ S) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hC => mem_filter.mpr ⟨w.extend_set ht hS hC,subset_union_left⟩
  · intro U hU
    obtain ⟨hu,hs⟩ := mem_filter.mp hU
    obtain ⟨he,hc⟩ := (w.atRank t).mem_Ω.mp hu
    exact (w.outside t S).mem_Ω.mpr ⟨sdiff_subset_sdiff he le_rfl,
      by rw [card_sdiff_of_subset hs,hc,(w.mem_Ω.mp hS).2]; rfl⟩
  · intro C hC
    exact union_sdiff_cancel_left (subset_sdiff.mp ((w.outside t S).mem_Ω.mp hC).1).2.symm
  · intro U hU
    exact union_sdiff_of_subset (mem_filter.mp hU).2
  · intro _ _
    rfl

lemma inside_sum {t : ℕ} {U : Finset α} (hU : U ∈ (w.atRank t).Ω) (f : Test α) :
    (∑ S ∈ U.powersetCard w.r, f S) =
    ∑ S ∈ w.Ω, if S ⊆ U then f S else 0 := by
  rw [← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext S
  simp only [mem_filter,mem_Ω,mem_powersetCard]
  exact ⟨fun h => ⟨⟨h.1.trans ((w.atRank t).mem_Ω.mp hU).1,h.2⟩,h.1⟩,
    fun h => ⟨h.2,h.1.2⟩⟩

lemma outside_ip {t : ℕ} (ht : w.r ≤ t) (f g : Test α) :
    w.ip f (w.back t g) =
      (∑ S ∈ w.Ω, ∑ U ∈ (w.atRank t).Ω, if S ⊆ U then f S * g U else 0) /
        ((w.Y.card.choose w.r : ℝ)*(w.Y.card-w.r).choose (t-w.r)) := by
  rw [ip,ev,mul_comm (w.Y.card.choose w.r : ℝ),← div_div]
  congr 1
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [back,ev,w.outside_card hS,w.outside_sum ht hS]
  simp only [outside,div_eq_mul_inv,← mul_assoc,mul_sum,mul_ite,mul_zero]

lemma inside_ip (t : ℕ) (f g : Test α) :
    (w.atRank t).ip (w.lift f) g =
      (∑ S ∈ w.Ω, ∑ U ∈ (w.atRank t).Ω, if S ⊆ U then f S * g U else 0) /
        ((w.Y.card.choose t : ℝ)*t.choose w.r) := by
  rw [ip,ev,mul_comm (w.Y.card.choose t : ℝ),← div_div,sum_comm (s := w.Ω)]
  congr 1
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun U hU => ?_
  have hc : U.card = t := ((w.atRank t).mem_Ω.mp hU).2
  change ((∑ S ∈ U.powersetCard w.r, f S) / (U.card.choose w.r : ℝ))*g U = _
  rw [hc,w.inside_sum hU,div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,sum_mul,ite_mul,zero_mul]

theorem adjoint {t : ℕ} (ht : w.r ≤ t) (f g : Test α) :
    w.ip f (w.back t g) = (w.atRank t).ip (w.lift f) g := by
  rw [outside_ip w ht,inside_ip]
  congr 1
  exact_mod_cast (Nat.choose_mul (n := w.Y.card) ht).symm

end Slice
end
end Erdos1020.Noise

namespace Erdos1020.Noise
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
def hit (F : Finset (Finset α)) : Test α := fun S => if S ∈ F then 1 else 0

namespace Slice
variable (w : Slice α)
lemma hit_count (F : Finset (Finset α)) :
    w.ev (hit F) = ((w.Ω.filter (· ∈ F)).card:ℝ)/w.Y.card.choose w.r := by
  simp only [ev,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
lemma lift_mean {t : ℕ} (ht : w.r ≤ t) (hn : t ≤ w.Y.card) (f : Test α) :
    (w.atRank t).ev (w.lift f) = w.ev f := by
  have h := w.adjoint ht f (fun _ => 1)
  simp only [ip,mul_one] at h
  rw [← h]
  refine w.ev_congr fun S hS => ?_
  have hz : (w.outside t S).r ≤ (w.outside t S).Y.card := by
    rw [w.outside_card hS]; exact Nat.sub_le_sub_right hn _
  simp [back,ev_const _ hz]

end Slice
variable {n : ℕ}
def Exchange (F : Finset (Finset (Fin n))) (i : Fin n) : Prop :=
  ∀ T : Finset (Fin n), ∀ j : Fin n, j ∉ T → i ∉ T → insert i T ∈ F → insert j T ∈ F

end
end Erdos1020.Noise

namespace Erdos1020.Caps
open Finset
noncomputable section
variable {n r s : ℕ}

def avoidRate (n r s : ℕ) : ℝ := ((n-s).choose r : ℝ)/n.choose r

lemma avoid_nonneg (n r s : ℕ) : 0 ≤ avoidRate n r s := by unfold avoidRate; positivity

lemma avoid_zero (h : r ≤ n) : avoidRate n r 0 = 1 := by
  have hp : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos h
  rw [avoidRate,Nat.sub_zero,div_self hp.ne']

lemma avoid_comm (h : r+s ≤ n) : avoidRate n r s = avoidRate n s r := by
  have hp : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  have hq : (0:ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos (by omega : s ≤ n)
  rw [avoidRate,avoidRate,div_eq_div_iff hp.ne' hq.ne']
  have e1 := Nat.choose_mul (n := n) (k := r+s) (s := r) (by omega)
  have e2 := Nat.choose_mul (n := n) (k := r+s) (s := s) (by omega)
  rw [Nat.add_sub_cancel_left] at e1
  rw [Nat.add_sub_cancel] at e2
  rw [← Nat.choose_symm (show r ≤ r+s by omega), Nat.add_sub_cancel_left] at e1
  rw [mul_comm ((n-s).choose r : ℝ),mul_comm ((n-r).choose s : ℝ)]
  exact_mod_cast e2.symm.trans e1

lemma avoid_step (h : r+(s+1) ≤ n) :
    avoidRate n r (s+1) = avoidRate n r s * (1-(r:ℝ)/(n-s:ℕ)) := by
  have hh : 0 < ((n-s:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-s)
  have hp : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ n)
  have eq : (n-(s+1)).choose r * (n-s) = (n-s).choose r * (n-s-r) := by
    simpa only [show n-(s+1)+1=n-s by omega] using Nat.choose_mul_succ_eq (n-(s+1)) r
  have he := congrArg (Nat.cast : ℕ → ℝ) eq
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : r ≤ n-s)] at he
  rw [avoidRate,avoidRate]
  field_simp
  linarith only [he]

theorem avoid_le_power (h : r+s ≤ n) :
    avoidRate n r s ≤ (1-(r:ℝ)/n)^s := by
  induction s with
  | zero => rw [avoid_zero (by omega),pow_zero]
  | succ s ih =>
    rw [avoid_step (by omega),pow_succ]
    have hh : 0 < ((n-s:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-s)
    have hq : 0 ≤ 1-(r:ℝ)/n := sub_nonneg.mpr ((div_le_one (by
      exact_mod_cast (by omega : 0 < n) : 0 < (n:ℝ))).mpr (by exact_mod_cast (by omega : r ≤ n)))
    exact mul_le_mul (ih (by omega))
      (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hh
        (by exact_mod_cast Nat.sub_le n s)) _)
      (sub_nonneg.mpr ((div_le_one hh).mpr (by exact_mod_cast (by omega : r ≤ n-s))))
      (pow_nonneg hq _)

variable {F : Finset (Finset (Fin n))}
lemma layer_filter (hu : ∀ E ∈ F, E.card = r) :
    ((univ : Finset (Fin n)).powersetCard r).filter (· ∈ F) = F := by
  ext E
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨hu E h,h⟩⟩

end
end Erdos1020.Caps

namespace Erdos1020.Packing
open Finset
noncomputable section

variable {n r j s : ℕ} {F : Finset (Finset (Fin n))}
def best (r s n : ℕ) : ℕ :=
  max ((r*(s+1)-1).choose r) (n.choose r-(n-s).choose r)
def uniformAt (G : Finset (Finset (Fin n))) (t : ℕ) := ∀ E ∈ G, E.card = t
def contains (F : Finset (Finset (Fin n))) (j : ℕ) (W : Finset (Fin n)) :=
  ∃ M ⊆ F, M.card = j ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧ ∀ E ∈ M, E ⊆ W
def options (F : Finset (Finset (Fin n))) (r : ℕ) (E : Finset (Fin n)) :=
  ((univ \ E).powersetCard r).filter (· ∈ F)
lemma outside_free (hr : 1 ≤ r) (hs : j ≤ s) (hf : uniformAt F r)
    (hfree : ¬ F.HasHypergraphMatching (s+1))
    {W : Finset (Fin n)} (hw : contains F j W) :
    ¬ (options F r W).HasHypergraphMatching (s-j+1) := by
  obtain ⟨M,hm,hc,hp,hsu⟩ := hw
  rintro ⟨L,hL,hl,hp'⟩
  have hcross : ∀ E ∈ M, ∀ T ∈ L, Disjoint E T := by
    intro E hE T hT
    have ha := (mem_powersetCard.mp (mem_filter.mp (hL hT)).1).1
    exact ((subset_sdiff.mp ha).2.symm).mono_left (hsu E hE)
  have hdis : Disjoint M L := by
    refine disjoint_left.mpr fun E hE hT => ?_
    have hz := (disjoint_self_iff_empty E).mp (hcross E hE E hT)
    have hr' := hf E (hm hE)
    rw [hz,card_empty] at hr'
    omega
  apply hfree
  refine ⟨M ∪ L,union_subset hm (fun _ h => (mem_filter.mp (hL h)).2),?_,?_⟩
  · rw [card_union_of_disjoint hdis,hc,hl]
    omega
  rw [coe_union,Set.pairwise_union_of_symm]
  exact ⟨hp,hp',fun E hE T hT _ => hcross E hE T hT⟩

end
end Erdos1020.Packing

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

variable {m n r q s : ℕ}

def divC (n m r : ℕ) := (n.choose r:ℝ)/m.choose r

lemma divC_prod (n m r : ℕ) :
    divC n m r = ∏ i ∈ range r, ((n-i:ℕ):ℝ)/(m-i:ℕ) := by
  have he (b : ℕ) : ((r.factorial:ℝ) * (b.choose r:ℝ)) =
      ∏ i ∈ range r, ((b-i:ℕ):ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose b r).symm.trans
      (Nat.descFactorial_eq_prod_range b r)
  rw [divC,prod_div_distrib,← he n,← he m,mul_div_mul_left _ _
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]

lemma posC (h : r ≤ m) : 0 < (m.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)

lemma row_plus (hm : 1 ≤ m) (h : m+q = n) :
    (n:ℝ)/m = 1+(q:ℝ)/m := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [← h,Nat.cast_add,add_div,div_self hp.ne']

lemma row_minus (hm : 1 ≤ m) (h : n+q = m) :
    (n:ℝ)/m = 1-(q:ℝ)/m := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he : (n:ℝ)+q = m := by exact_mod_cast h
  field_simp
  linarith

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
noncomputable section

def core (r s : ℕ) := r*(s+1)-1
def initial (n r s : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val < core r s)

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

variable {n m r s q : ℕ}

lemma prod_gap {ι : Type*} (S : Finset ι) {a b A B : ι → ℝ}
    (h : ∀ i ∈ S, 0 ≤ b i ∧ b i ≤ a i ∧ b i ≤ B i ∧ a i-b i ≤ A i-B i) :
    (∏ i ∈ S, a i) - (∏ i ∈ S, b i) ≤ (∏ i ∈ S, A i) - (∏ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨h0,h1,h2,h3⟩ := h i (mem_insert_self _ _)
    have ht : ∀ j ∈ S, 0 ≤ b j ∧ b j ≤ a j ∧ b j ≤ B j ∧ a j-b j ≤ A j-B j :=
      fun j hj => h j (mem_insert_of_mem hj)
    have h4 := prod_le_prod (f := b) (g := a) (fun j hj => (ht j hj).1)
      (fun j hj => (ht j hj).2.1)
    have h5 : (∏ j ∈ S, a j) ≤ (∏ j ∈ S, A j) := by
      refine prod_le_prod (fun j hj => (ht j hj).1.trans (ht j hj).2.1) ?_
      intro j hj
      linarith only [(ht j hj).2.2.1,(ht j hj).2.2.2]
    have h6 := mul_le_mul h3 h5
      (prod_nonneg fun j hj => (ht j hj).1.trans (ht j hj).2.1)
      ((sub_nonneg.mpr h1).trans h3)
    have h7 := mul_le_mul h2 (ih ht) (sub_nonneg.mpr h4) (h0.trans h2)
    simp only [prod_insert hi]
    linarith only [h6,h7]

lemma factor_gap (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : m+1 = r*(s+1)) (hq : m+q = n)
    (hql : 1 ≤ q) (hqu : q ≤ s) {i : ℕ} (hi : i < r) :
    let a := ((n-r-1-i:ℕ):ℝ)/(m-r-i:ℕ)
    let b := ((n-r-1-(s-1)-i:ℕ):ℝ)/(m-r-i:ℕ)
    let A := ((n-i:ℕ):ℝ)/(m-i:ℕ)
    let B := ((n-s-i:ℕ):ℝ)/(m-i:ℕ)
    0 ≤ b ∧ b ≤ a ∧ b ≤ B ∧ a-b ≤ A-B := by
  dsimp only
  have h1 := Nat.mul_le_mul_right s hr
  have h2 := Nat.mul_le_mul_left r hs
  rw [Nat.mul_succ] at hm
  have hp : 0 < ((m-i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp' : 0 < ((m-r-i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity,div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp'.le,?_,?_⟩
  · rw [row_minus (by omega : 1 ≤ m-r-i) (by omega : n-r-1-(s-1)-i+(s-q)=m-r-i),
      row_minus (by omega : 1 ≤ m-i) (by omega : n-s-i+(s-q)=m-i)]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hp'
      (Nat.cast_le.mpr (by omega))) _
  have h3 : r*s ≤ m-i := by omega
  have h4 : s*(m-r-i)+s*r=s*(m-i) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have h5 : (s-1)*(m-i) ≤ s*(m-r-i) := by
    rw [Nat.sub_mul,one_mul,Nat.sub_le_iff_le_add]
    rw [Nat.mul_comm s r] at h4
    omega
  rw [← sub_div,← sub_div,← Nat.cast_sub (by omega : n-r-1-(s-1)-i ≤ n-r-1-i),
    ← Nat.cast_sub (by omega : n-s-i ≤ n-i),show n-r-1-i-(n-r-1-(s-1)-i)=s-1 by omega,
    show n-i-(n-s-i)=s by omega,div_le_div_iff₀ hp' hp]
  exact_mod_cast h5

lemma best_ratio (hr : r ≤ m) (he : m = core r s) :
    (best r s n:ℝ)/m.choose r = max 1 (divC n m r-divC (n-s) m r) := by
  have hm : r*(s+1)-1 = m := he.symm
  rw [best,hm,Nat.cast_max,Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le n s)),
    ← max_div_div_right (posC hr).le,div_self (posC hr).ne',sub_div,divC,divC]

lemma smaller_best (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : m+1 = r*(s+1)) (hq : m+q = n)
    (hql : 1 ≤ q) (hqu : q ≤ s) :
    (best r (s-1) (n-r-1):ℝ)/(m-r).choose r ≤ (best r s n:ℝ)/m.choose r := by
  have hm' : m = core r s := by unfold core; omega
  have hmm : m-r = core r (s-1) := by
    unfold core
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    rw [Nat.mul_succ] at hm
    omega
  have h1 := Nat.mul_le_mul_left r hs
  rw [Nat.mul_succ] at hm
  rw [best_ratio (by omega : r ≤ m-r) hmm,best_ratio (by omega : r ≤ m) hm']
  apply max_le_max le_rfl
  simp only [divC_prod]
  rw [← Nat.mul_succ] at hm
  exact prod_gap (range r) fun i hi => factor_gap hr hs hm hq hql hqu (mem_range.mp hi)

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

open Erdos1020.Noise
variable {n r s : ℕ} {Y U T W : Finset (Fin n)} {F : Finset (Finset (Fin n))}

def seeds (F : Finset (Finset (Fin n))) (r : ℕ) :=
  (univ : Finset (Finset (Fin n))).filter
    (fun T => ∀ W : Finset (Fin n), W.card = r → T ⊆ W → W ∈ F)

lemma mem_seeds :
    T ∈ seeds F r ↔ ∀ W : Finset (Fin n), W.card = r → T ⊆ W → W ∈ F := by
  simp only [seeds,mem_filter,mem_univ,true_and]

lemma seeds_mono (h : T ⊆ W) (ht : T ∈ seeds F r) : W ∈ seeds F r :=
  mem_seeds.mpr fun V hv h' => mem_seeds.mp ht V hv (h.trans h')

lemma trace_exchange {T : Finset (Fin n)} (hu : ∀ i ∈ Yᶜ, Exchange F i) (hw : W.card = r)
    (hc : T.card = r) (ht : T ∈ F) (h : T ∩ Y ⊆ W) : W ∈ F := by
  by_cases hh : T ⊆ W
  · rwa [← eq_of_subset_of_card_le hh (by omega)]
  obtain ⟨i,hi,hni⟩ := not_subset.mp hh
  have hiy : i ∈ Yᶜ := mem_compl.mpr fun h' => hni (h (mem_inter.mpr ⟨hi,h'⟩))
  have hn : ¬ W ⊆ T := fun he => hh (eq_of_subset_of_card_le he (by omega)).ge
  obtain ⟨j,hj,hnj⟩ := not_subset.mp hn
  have ha := hu i hiy (T.erase i) j (fun h' => hnj (mem_of_mem_erase h')) (notMem_erase _ _)
    (by rwa [insert_erase hi])
  have hcard : (insert j (T.erase i)).card = r := by
    rw [card_insert_of_notMem (fun h' => hnj (mem_of_mem_erase h')),card_erase_of_mem hi]
    have hpos := card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    omega
  refine trace_exchange hu hw hcard ha ?_
  intro x hx
  obtain ⟨he,hy⟩ := mem_inter.mp hx
  rcases mem_insert.mp he with rfl|he
  · exact hj
  exact h (mem_inter.mpr ⟨mem_of_mem_erase he,hy⟩)
termination_by (T \ W).card
decreasing_by
  apply card_lt_card
  refine ⟨?_,fun hx => ?_⟩
  · intro a h'
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h'
    rcases mem_insert.mp h1 with rfl | h1
    · exact (h2 hj).elim
    exact mem_sdiff.mpr ⟨mem_of_mem_erase h1,h2⟩
  have hx' := (mem_sdiff.mp (hx (mem_sdiff.mpr ⟨hi,hni⟩))).1
  rcases mem_insert.mp hx' with he|he
  · exact hni (he ▸ hj)
  exact notMem_erase _ _ he

lemma trace_seed (hu : ∀ i ∈ Yᶜ, Exchange F i) (hw : W.card = r) :
    W ∈ F ↔ W ∩ Y ∈ seeds F r := by
  refine ⟨fun hm => mem_seeds.mpr fun T ht hs => trace_exchange hu ht hw hm hs,?_⟩
  exact fun h => mem_seeds.mp h W hw inter_subset_left

def layerFamily (Y : Finset (Fin n)) (k : ℕ) (K : Finset (Finset (Fin n))) :=
  (Y.powersetCard k).filter (· ∈ K)

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

variable {m n r s q j : ℕ}

def wt (m q r j : ℕ) := (q.choose j:ℝ)*m.choose (r-j)/m.choose r

lemma wt0 (m q r j : ℕ) : 0 ≤ wt m q r j := by unfold wt; positivity

lemma wt_zero (hm : r ≤ m) (q : ℕ) : wt m q r 0 = 1 := by
  rw [wt,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,div_self (posC hm).ne']

lemma wt_succ (hm : r ≤ m) (q : ℕ) (hj : j < r) :
    wt m q r (j+1) = wt m q r j *
       (((q-j:ℕ):ℝ)/(m-r+j+1:ℕ))*(((r-j:ℕ):ℝ)/(j+1:ℕ)) := by
  have h1 := Nat.choose_succ_right_eq q j
  have h2 := Nat.choose_succ_right_eq m (r-(j+1))
  rw [show r-(j+1)+1=r-j by omega,show m-(r-(j+1))=m-r+j+1 by omega] at h2
  have ht : 0 < (↑(m-r+j+1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < (↑(j+1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := posC hm
  have h1' : (q.choose (j+1):ℝ)*(↑(j+1:ℕ):ℝ) = (q.choose j:ℝ)*(↑(q-j:ℕ):ℝ) := by
    exact_mod_cast h1
  have h2' : (m.choose (r-j):ℝ)*(↑(r-j:ℕ):ℝ) =
      (m.choose (r-(j+1)):ℝ)*(↑(m-r+j+1:ℕ):ℝ) := by exact_mod_cast h2
  rw [wt,wt]
  field_simp
  linarith only [congrArg (fun x : ℝ => x * m.choose (r-(j+1)) * (↑(m-r+j+1:ℕ):ℝ)) h1',
    congrArg (fun x : ℝ => x * q.choose j * (↑(q-j:ℕ):ℝ)) h2']

lemma wt_sum (m q r : ℕ) :
    (∑ j ∈ range (r+1), wt m q r j) = divC (m+q) m r := by
  rw [divC,Nat.add_comm m q,Nat.add_choose_eq,Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => q.choose i * m.choose j)]
  simp only [wt,← sum_div,Nat.cast_sum,Nat.cast_mul]

lemma wt_compare (hr : 1 ≤ r) (hs : 2 ≤ s)
    (hm : m+1 = r*(s+1)) (hq : q ≤ s) (hj : j ≤ r) :
    wt (m-r+1) (q-2) r j ≤ wt m q r j := by
  have h1 := Nat.mul_le_mul_left r hs
  have h2 := Nat.mul_le_mul_left r hq
  rw [Nat.mul_succ] at hm
  have h3 : r ≤ m-r+1 := by omega
  have h4 : r ≤ m := by omega
  induction j with
  | zero => rw [wt_zero h3,wt_zero h4]
  | succ j ih =>
    rw [wt_succ h3 _ hj,wt_succ h4 _ hj]
    refine mul_le_mul_of_nonneg_right (mul_le_mul (ih (by omega)) ?_ (by positivity)
      (wt0 _ _ _ _)) (by positivity)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
    by_cases hh : q ≤ j+2
    · rw [show q-2-j = 0 by omega,Nat.cast_zero,zero_mul]
      positivity
    have hx : (q-2-j)*(m-r+j+1) ≤ (q-j)*(m-r+1-r+j+1) := by
      let X := m-r+1-r+j+1
      have hx : X+(r-1)=m-r+j+1 := by unfold X; omega
      have hy : q-j=q-2-j+2 := by omega
      have ht : (q-2-j)*(r-1) ≤ r*s := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      rw [← hx,hy,Nat.mul_add,Nat.add_mul]
      unfold X
      omega
    exact_mod_cast hx

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

open Erdos1020.Noise
variable {n r j : ℕ} {Y X U W : Finset (Fin n)} {F : Finset (Finset (Fin n))}

lemma mem_layer :
    W ∈ layerFamily Y r F ↔ W ⊆ Y ∧ W.card = r ∧ W ∈ F := by
  simp only [layerFamily,mem_filter,mem_powersetCard,and_assoc]

lemma break_union {A B : Finset (Fin n)} (hA : A ⊆ U) (hB : B ⊆ X)
    (hX : X ⊆ Y) (hd : Disjoint U Y) :
    (A ∪ B) ∩ U = A ∧ (A ∪ B) ∩ Y = B := by
  have h1 : U ∩ B = ∅ := disjoint_iff_inter_eq_empty.mp (hd.mono_right (hB.trans hX))
  have h2 : Y ∩ A = ∅ := disjoint_iff_inter_eq_empty.mp (hd.symm.mono_right hA)
  constructor
  · rw [inter_comm,inter_union_distrib_left,inter_eq_right.mpr hA,h1,union_empty]
  rw [inter_comm,inter_union_distrib_left,inter_eq_right.mpr (hB.trans hX),h2,empty_union]

lemma rejoin (hw : W ⊆ X ∪ U) (hX : X ⊆ Y) (hd : Disjoint U Y) :
    (W ∩ U) ∪ (W ∩ Y) = W ∧ W ∩ Y ⊆ X := by
  have ht : W ⊆ U ∪ Y := by
    rw [union_comm]
    exact hw.trans (union_subset_union hX le_rfl)
  refine ⟨by rw [← inter_union_distrib_left,inter_eq_left.mpr ht],?_⟩
  intro x hx
  obtain ⟨h,h'⟩ := mem_inter.mp hx
  exact (mem_union.mp (hw h)).resolve_right (fun he => disjoint_left.mp hd he h')

lemma trace_fiber (hu : ∀ i ∈ Yᶜ, Exchange F i) (hX : X ⊆ Y) (hd : Disjoint U Y)
    (hj : j ≤ r) :
    ((layerFamily (X ∪ U) r F).filter (fun E => (E ∩ U).card = j)).card =
      U.card.choose j * (layerFamily X (r-j) (seeds F r)).card := by
  rw [← card_powersetCard j U,← card_product]
  refine card_bij' (fun E _ => (E ∩ U,E ∩ Y)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro E he
    obtain ⟨hf,hc⟩ := mem_filter.mp he
    obtain ⟨hsub,hr,heF⟩ := mem_layer.mp hf
    obtain ⟨he,hx⟩ := rejoin hsub hX hd
    have hcs := congrArg card he
    rw [card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right),hr,hc] at hcs
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hc⟩,
      mem_layer.mpr ⟨hx,by change (E ∩ Y).card = r-j; omega,(trace_seed hu hr).mp heF⟩⟩
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨hA,hc⟩ := mem_powersetCard.mp ha
    obtain ⟨hB,he,hF⟩ := mem_layer.mp hb
    obtain ⟨hi,_⟩ := break_union hA hB hX hd
    have hcard : (A ∪ B).card = r := by
      rw [card_union_of_disjoint (hd.mono hA (hB.trans hX)),hc,he,Nat.add_sub_of_le hj]
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨?_,hcard,
      mem_seeds.mp hF _ hcard subset_union_right⟩,?_⟩
    · exact union_subset (hA.trans subset_union_right) (hB.trans subset_union_left)
    exact (congrArg card hi).trans hc
  · intro E he
    exact (rejoin (mem_layer.mp (mem_filter.mp he).1).1 hX hd).1
  rintro ⟨A,B⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  obtain ⟨hi,hj⟩ := break_union (mem_powersetCard.mp ha).1 (mem_layer.mp hb).1 hX hd
  exact Prod.ext hi hj

lemma trace_sum (hu : ∀ i ∈ Yᶜ, Exchange F i) (hX : X ⊆ Y) (hd : Disjoint U Y) (r : ℕ) :
    (layerFamily (X ∪ U) r F).card =
      ∑ j ∈ range (r+1), U.card.choose j * (layerFamily X (r-j) (seeds F r)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun E => (E ∩ U).card) (t := range (r+1)) ?hm]
  · exact sum_congr rfl fun j hj => trace_fiber hu hX hd (Nat.le_of_lt_succ (mem_range.mp hj))
  · intro E he
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq
      (mem_layer.mp he).2.1))

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

open Erdos1020.Noise
variable {n r s q j m k t : ℕ} {Y X U E : Finset (Fin n)} {F K : Finset (Finset (Fin n))}

def level (K : Finset (Finset (Fin n))) (k : ℕ) (X : Finset (Fin n)) :=
  (Slice.mk X k).ev (hit K)

def score (K : Finset (Finset (Fin n))) (r m q : ℕ) (E : Finset (Fin n)) :=
  ∑ j ∈ range (r+1), wt m q r j * level K (r-j) E

lemma level_eq (K : Finset (Finset (Fin n))) (X : Finset (Fin n)) (k : ℕ) :
    level K k X = ((layerFamily X k K).card:ℝ)/X.card.choose k :=
  Slice.hit_count _ _

lemma level0 (K : Finset (Finset (Fin n))) (X : Finset (Fin n)) (k : ℕ) :
    0 ≤ level K k X := by rw [level_eq]; positivity

lemma level1 (K : Finset (Finset (Fin n))) (hk : k ≤ X.card) :
    level K k X ≤ 1 := by
  rw [level_eq,div_le_one (posC hk),Nat.cast_le]
  exact (card_filter_le _ _).trans_eq (card_powersetCard _ _)

lemma level_mean (K : Finset (Finset (Fin n))) (hk : k ≤ t) (ht : t ≤ X.card) :
    (Slice.mk X t).ev (level K k) = level K k X :=
  (Slice.mk X k).lift_mean (t := t) hk ht (hit K)

lemma level_mono (h : j ≤ k) (h1 : k ≤ X.card) (F : Finset (Finset (Fin n))) (r : ℕ) :
    level (seeds F r) j X ≤ level (seeds F r) k X := by
  rw [← level_mean _ h h1]
  refine (Slice.mk X k).ev_mono fun E hE => ?_
  have he : E.card = k := (mem_powersetCard.mp hE).2
  by_cases hm : E ∈ seeds F r
  · rw [show hit (seeds F r) E = 1 by simp [hit,hm]]
    exact level1 _ (by omega : j ≤ E.card)
  rw [show hit (seeds F r) E = 0 by simp [hit,hm]]
  apply Slice.ev_mono (g := fun _ => (0:ℝ)) _ _ |>.trans_eq
  · exact (Slice.mk E j).ev_const (by change j ≤ E.card; omega) 0
  intro T hT
  have hT' : T ∉ seeds F r := fun ht => hm (seeds_mono (mem_powersetCard.mp hT).1 ht)
  simp [hit,hT']

lemma score_mean (K : Finset (Finset (Fin n))) (hr : r ≤ X.card) (m q : ℕ) :
    (Slice.mk X r).ev (score K r m q) = score K r m q X := by
  unfold score
  rw [Slice.ev_sum]
  exact sum_congr rfl fun j _ => by rw [Slice.ev_mul,level_mean _ (Nat.sub_le r j) hr]

lemma score_count (hu : ∀ i ∈ Yᶜ, Exchange F i) (hX : X ⊆ Y) (hd : Disjoint U Y)
    (hr : r ≤ X.card) :
    score (seeds F r) r X.card U.card X =
      ((layerFamily (X ∪ U) r F).card:ℝ)/X.card.choose r := by
  rw [trace_sum hu hX hd,Nat.cast_sum,sum_div,score]
  refine sum_congr rfl fun j _ => ?_
  have hp := posC (by omega : r-j ≤ X.card)
  rw [wt,level_eq,Nat.cast_mul]
  field_simp

lemma total_score (hu : ∀ i ∈ Yᶜ, Exchange F i) (hr : r ≤ Y.card)
    (hf : uniformAt F r) :
    score (seeds F r) r Y.card (Yᶜ).card Y = (F.card:ℝ)/Y.card.choose r := by
  rw [score_count hu le_rfl disjoint_compl_left hr,union_compl,
    show layerFamily univ r F = F from Caps.layer_filter hf]

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

open Erdos1020.Noise

variable {n r k : ℕ} {Y E : Finset (Fin n)}

def restrictMean (Y : Finset (Fin n)) (k : ℕ) (h : Test (Fin n)) (E : Finset (Fin n)) :=
  (Slice.mk (Y \ E) k).ev h

lemma one_restrict (he : E ∈ Y.powersetCard r) (k : ℕ) (h : Test (Fin n)) :
    restrictMean Y k h E =
    (∑ T ∈ Y.powersetCard k, if Disjoint E T then h T else 0)/((Y.card-r).choose k:ℝ) := by
  have heq : (Y.powersetCard k).filter (Disjoint E) = (Y \ E).powersetCard k := by
    ext T
    simp only [mem_filter,mem_powersetCard,subset_sdiff,disjoint_comm]
    tauto
  unfold restrictMean Slice.ev
  simp only [Slice.Ω,← sum_filter,heq,card_sdiff_of_subset (mem_powersetCard.mp he).1,
    (mem_powersetCard.mp he).2]

lemma joint_sum (Y : Finset (Fin n)) (r k : ℕ) (f g : Test (Fin n)) :
    (Slice.mk Y r).ip f (restrictMean Y k g) =
      (∑ E ∈ Y.powersetCard r, ∑ T ∈ Y.powersetCard k,
        if Disjoint E T then f E * g T else 0) /
        ((Y.card.choose r:ℝ)*(Y.card-r).choose k) := by
  rw [Slice.ip,Slice.ev,mul_comm (Y.card.choose r:ℝ),← div_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun E he => ?_
  rw [one_restrict (r := r) he,← mul_div_assoc,mul_sum]
  simp only [mul_ite,mul_zero]

lemma joint (Y : Finset (Fin n)) (r k : ℕ) (f g : Test (Fin n)) :
    (Slice.mk Y r).ip f (restrictMean Y k g) =
      (Slice.mk Y k).ip g (restrictMean Y r f) := by
  rw [joint_sum,joint_sum,sum_comm]
  congr 1
  · exact sum_congr rfl fun T _ => sum_congr rfl fun E _ => by
      by_cases hd : Disjoint E T
      · rw [if_pos hd,if_pos hd.symm,mul_comm]
      rw [if_neg hd,if_neg (fun h' : Disjoint T E => hd h'.symm)]
  have h1 := Nat.choose_mul (n := Y.card) (k := r+k) (s := r) (by omega)
  have h2 := Nat.choose_mul (n := Y.card) (k := r+k) (s := k) (by omega)
  rw [Nat.add_sub_cancel_left] at h1
  rw [Nat.add_sub_cancel] at h2
  rw [← Nat.choose_symm (by omega : r ≤ r+k),Nat.add_sub_cancel_left] at h1
  exact_mod_cast h1.symm.trans h2

lemma joint_bound (Y : Finset (Fin n)) (r k : ℕ) (f : Test (Fin n)) (K : Finset (Finset (Fin n)))
    {x : ℝ} (h : ∀ T ∈ Y.powersetCard k, T ∈ K → restrictMean Y r f T ≤ x) :
    (Slice.mk Y r).ip f (restrictMean Y k (hit K)) ≤ x * level K k Y := by
  rw [joint,Slice.ip,level,← Slice.ev_mul]
  apply Slice.ev_mono
  intro T ht
  unfold hit
  by_cases hT : T ∈ K
  · simpa [hT] using h T ht hT
  simp [hT]

lemma joint_mean (hr : r+k ≤ Y.card) (K : Finset (Finset (Fin n))) :
    (Slice.mk Y r).ev (restrictMean Y k (hit K)) = level K k Y := by
  have h := joint Y r k (fun _ => 1) (hit K)
  simp only [Slice.ip,one_mul] at h
  rw [h]
  refine (Slice.mk Y k).ev_congr fun E he => ?_
  have hs : E ⊆ Y := (mem_powersetCard.mp he).1
  have hc : E.card = k := (mem_powersetCard.mp he).2
  have hx : r ≤ (Y \ E).card := by rw [card_sdiff_of_subset hs,hc]; omega
  rw [restrictMean,Slice.ev_const _ hx,mul_one]

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

open Erdos1020.Noise Erdos1020.Uniform Erdos1020.Neon.StarSpectralLean

variable {n r s k : ℕ} {Y : Finset (Fin n)}

lemma cast_density (Y : Finset (Fin n)) (k : ℕ) (K : Finset (Finset (Fin n))) :
    (Erdos1020.Uniform.dens Y k K : ℝ) = level K k Y := by
  rw [dens_card,level_eq,layerFamily,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]

lemma centered_change (hk : 1 ≤ k) (hr : k ≤ r) (hy : 3*r ≤ Y.card)
    (K : Finset (Finset (Fin n))) :
    let x := level K k Y
    (Slice.mk Y r).ev (fun E => (x - restrictMean Y k (hit K) E)^2) ≤
      ((r:ℝ)/(Y.card-r:ℕ))^2 * (x-x^2) := by
  have h1 := changeSq_spectral Y k r hk hr hy K
  have h2 := sigma2_le_first _ _ _ hk hr hy
  have h3 := sigma1_le _ _ _ hk hr hy
  have h4 := h1.trans (add_le_add (mul_le_mul_of_nonneg_right h3
    (mean_sq_nonneg _ _ _)) (mul_le_mul_of_nonneg_right (h2.trans h3) (mean_sq_nonneg _ _ _)))
  rw [← mul_add,pythagoras _ _ hk (by omega)] at h4
  have h5 := (Rat.cast_le (K := ℝ)).mpr h4
  simp only [Erdos1020.Neon.StarSpectralLean.expect,changeSq,ratio,
    Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Rat.cast_pow,
    Rat.cast_sum,cast_density] at h5
  dsimp only
  refine le_trans ?_ h5
  apply le_of_eq
  change (∑ E ∈ Y.powersetCard r, (level K k Y - restrictMean Y k (hit K) E)^2) /
    (Y.card.choose r:ℝ) = _
  congr 1
  refine sum_congr rfl fun E _ => ?_
  rw [sub_sq_comm]
  rfl

lemma scale_small (hr : 1 ≤ r) (hs : 10^8 ≤ s) (hy : Y.card+1 = r*(s+1)) :
    (s:ℝ)*((r:ℝ)/(Y.card-r:ℕ)) ≤ 100001/100000 := by
  rw [Nat.mul_succ] at hy
  have hh : 10^8 ≤ r*s := hs.trans (Nat.le_mul_of_pos_left _ hr)
  have h0 : 0 < ((Y.card-r:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_div_assoc,div_le_div_iff₀ h0 (by norm_num)]
  have h1 : s*r*100000 ≤ 100001*(Y.card-r) := by rw [Nat.mul_comm s r]; omega
  exact_mod_cast h1

lemma variance (hr : 2 ≤ r) (hs : 10^8 ≤ s) (hy : Y.card+1 = r*(s+1))
    (K : Finset (Finset (Fin n))) :
    let x := level K (r-1) Y
    (s:ℝ)^2*(Slice.mk Y r).ev (fun E => (x - restrictMean Y (r-1) (hit K) E)^2) ≤
      (10001/10000)*(x-x^2) := by
  have hy' : 3*r ≤ Y.card := by
    have := Nat.mul_le_mul_left r hs
    rw [Nat.mul_succ] at hy
    omega
  let x := level K (r-1) Y
  have hx : 0 ≤ x := level0 _ _ _
  have hx' : x ≤ 1 := level1 _ (by omega)
  have h0 : 0 ≤ x-x^2 := by nlinarith
  have h1 := centered_change (by omega : 1 ≤ r-1) (Nat.sub_le _ _) hy' K
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg (s:ℝ))).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity)
    (scale_small (by omega) hs hy) 2).trans (by norm_num)) h0

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

open Erdos1020.Noise
variable {n m r s q t b : ℕ} {X : Finset (Fin n)} {F : Finset (Finset (Fin n))}

lemma lower_layers (hr : r ≤ X.card) (F : Finset (Finset (Fin n)))
    (w : ℕ → ℝ) (hw : ∀ j ≤ r, 0 ≤ w j) :
    ∑ j ∈ range (r+1), w j * level (seeds F r) (r-j) X ≤
    w 0 * level (seeds F r) r X +
    ((∑ j ∈ range (r+1), w j) - w 0) * level (seeds F r) (r-1) X := by
  have h0 : 0 ∈ range (r+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ h0,Nat.sub_zero,← add_sum_erase _ w h0,add_sub_cancel_left,sum_mul]
  apply add_le_add le_rfl
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have := mem_range.mp hj
  exact mul_le_mul_of_nonneg_left (level_mono (by omega) (by omega) F r) (hw j (by omega))

lemma tilt_loss (hr : r ≤ X.card) (F : Finset (Finset (Fin n)))
    (hm : r ≤ m) (ht : r ≤ t) (hw : ∀ j ≤ r, wt t b r j ≤ wt m q r j) :
    score (seeds F r) r m q X - score (seeds F r) r t b X ≤
    (divC (m+q) m r - divC (t+b) t r) * level (seeds F r) (r-1) X := by
  have h := lower_layers hr F (fun j => wt m q r j - wt t b r j)
    (fun j hj => sub_nonneg.mpr (hw j hj))
  simp only [wt_zero hm,wt_zero ht,sub_self,zero_mul,zero_add,sub_zero,
    sub_mul,sum_sub_distrib,wt_sum] at h
  rw [sub_mul]
  exact h

lemma score_minor (hm : r ≤ m) (F : Finset (Finset (Fin n))) (q : ℕ) (X : Finset (Fin n)) :
    score (seeds F r) r m q X - level (seeds F r) r X ≥ 0 := by
  rw [ge_iff_le,sub_nonneg,score]
  have h0 : 0 ∈ range (r+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ h0,wt_zero hm,one_mul,Nat.sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (wt0 _ _ _ _) (level0 _ _ _))

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

variable {n m r s : ℕ} {F : Finset (Finset (Fin n))} {A ε : ℝ}

lemma one_down (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : m+1 = r*(s+1)) :
    ((m-r).choose r:ℝ)/(m-r+1).choose r = 1-1/(s:ℝ) := by
  have h0 := Nat.le_mul_of_pos_right r hs
  rw [Nat.mul_succ] at hm
  have h1 : m-r+1 = r*s := by omega
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hx := Nat.choose_mul_succ_eq (m-r) r
  have he : ((m-r).choose r:ℝ)*(r*s) = ((m-r+1).choose r:ℝ)*((r:ℝ)*s-r) := by
    rw [← Nat.cast_mul,← Nat.cast_sub h0]
    rw [← h1]
    exact_mod_cast hx
  have hc := posC (by omega : r ≤ m-r+1)
  field_simp
  apply mul_right_cancel₀ hp.ne'
  linarith only [he]

end
end Erdos1020.Cross

namespace Erdos1020.Cross
open Finset
open Erdos1020.Packing
noncomputable section

open Erdos1020.Noise
variable {n m q r s : ℕ} {F : Finset (Finset (Fin n))} {A ε : ℝ}
    {Y T D : Finset (Fin n)}

lemma complement_host (ht : T ⊆ Y) (hd : D ⊆ Yᶜ) :
    (Y \ T) ∪ (Yᶜ \ D) = univ \ (T ∪ D) := by
  ext i
  have h1 : i ∈ T → i ∈ Y := fun h => ht h
  have h2 : i ∈ D → i ∉ Y := fun h => mem_compl.mp (hd h)
  simp only [mem_union,mem_sdiff,mem_compl,mem_univ,true_and]
  tauto

lemma contains_sparse (hr : 1 ≤ r) (hT : T ∈ Y.powersetCard (r-1)) (ht : T ∈ seeds F r)
    (hd : D ⊆ Yᶜ) (hc : D.card = 2) :
    (T ∪ D).card = r+1 ∧ contains F 1 (T ∪ D) := by
  obtain ⟨hsub,he⟩ := mem_powersetCard.mp hT
  have hdis : Disjoint T D := disjoint_compl_right.mono hsub hd
  refine ⟨by rw [card_union_of_disjoint hdis,he,hc]; omega,?_⟩
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < D.card)
  have hn : i ∉ T := fun h => disjoint_left.mp hdis h hi
  have hm : insert i T ∈ F := mem_seeds.mp ht _
    (by rw [card_insert_of_notMem hn,he,Nat.sub_add_cancel hr]) (subset_insert _ _)
  refine ⟨{insert i T},singleton_subset_iff.mpr hm,card_singleton _,by simp,?_⟩
  intro E hE
  rw [mem_singleton.mp hE]
  exact insert_subset (mem_union_right _ hi) subset_union_left

end
end Erdos1020.Cross

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r k : ℕ} {Y : Finset (Fin n)} {K F : Finset (Finset (Fin n))}
  {f g : Test (Fin n)} {a b : ℝ}

def mass (Y : Finset (Fin n)) (k : ℕ) (K : Finset (Finset (Fin n))) (f : Test (Fin n)) :=
  (Slice.mk Y k).ip (hit K) f

lemma mass_const (Y : Finset (Fin n)) (k : ℕ) (K : Finset (Finset (Fin n))) (a : ℝ) :
    mass Y k K (fun _ => a) = a*level K k Y := by
  simp only [mass,Slice.ip,mul_comm _ a,Slice.ev_mul,level]

lemma mass_mul (Y : Finset (Fin n)) (k : ℕ) (K : Finset (Finset (Fin n)))
    (a : ℝ) (f : Test (Fin n)) :
    mass Y k K (fun T => a*f T) = a*mass Y k K f := by
  rw [mass,Slice.ip,mass,Slice.ip,← Slice.ev_mul]
  exact Slice.ev_congr _ fun _ _ => by ring

lemma mass_add (Y : Finset (Fin n)) (k : ℕ) (K : Finset (Finset (Fin n)))
    (f g : Test (Fin n)) :
    mass Y k K (fun T => f T+g T) = mass Y k K f + mass Y k K g := by
  simp only [mass,Slice.ip,mul_add,Slice.ev_add]

lemma mass_sub (Y : Finset (Fin n)) (k : ℕ) (K : Finset (Finset (Fin n)))
    (f g : Test (Fin n)) :
    mass Y k K (fun T => f T-g T) = mass Y k K f - mass Y k K g := by
  simp only [mass,Slice.ip,mul_sub,Slice.ev_sub]

lemma mass_mono (h : ∀ T ∈ Y.powersetCard k, T ∈ K → f T ≤ g T) :
    mass Y k K f ≤ mass Y k K g := by
  refine Slice.ev_mono _ fun T ht => ?_
  by_cases hT : T ∈ K
  · simpa only [hit,hT,if_true,one_mul] using h T ht hT
  simp [hit,hT]

lemma mass_lower (h : ∀ T ∈ Y.powersetCard k, T ∈ K → a ≤ f T) :
    a*level K k Y ≤ mass Y k K f := by
  rw [← mass_const]
  exact mass_mono h

lemma mass_upper (h : ∀ T ∈ Y.powersetCard k, T ∈ K → f T ≤ a) :
    mass Y k K f ≤ a*level K k Y := by
  rw [← mass_const]
  exact mass_mono h

def miss (F : Finset (Finset (Fin n))) (r : ℕ) (Y : Finset (Fin n)) := 1-level F r Y

lemma miss_nonneg (F : Finset (Finset (Fin n))) (h : r ≤ Y.card) : 0 ≤ miss F r Y :=
  sub_nonneg.mpr (level1 _ h)

lemma between (w : Slice (Fin n)) (f g : Test (Fin n)) (a d x b : ℝ)
    (hr : w.r ≤ w.Y.card) (h : w.ev g = x) :
    2*a*d*(x*w.ev f-w.ip f g) ≤
      a^2*w.ev (fun E => (f E-b)^2) + d^2*w.ev (fun E => (x-g E)^2) := by
  have h0 (E : Finset (Fin n)) :
      2*a*d*((x*f E-f E*g E)-b*(x-g E)) ≤
        a^2*(f E-b)^2 + d^2*(x-g E)^2 := by
    linarith only [sq_nonneg (a*(f E-b)-d*(x-g E))]
  have hh := w.ev_mono (fun E _ => h0 E)
  rw [Slice.ev_mul,Slice.ev_sub,Slice.ev_sub,Slice.ev_mul,Slice.ev_mul,Slice.ev_sub,
    Slice.ev_const w hr,h,sub_self,mul_zero,sub_zero,Slice.ev_add,Slice.ev_mul,Slice.ev_mul] at hh
  exact hh

lemma sq_hit (hr : r ≤ Y.card) (F : Finset (Finset (Fin n))) :
    (Slice.mk Y r).ev (fun T => (hit F T-1)^2) = miss F r Y := by
  rw [miss,level,← Slice.ev_const (Slice.mk Y r) hr 1,← Slice.ev_sub]
  refine Slice.ev_congr _ fun E _ => ?_
  by_cases h : E ∈ F <;> simp [hit,h,Slice.ev_const,hr]

lemma sq_hit_zero (Y : Finset (Fin n)) (r : ℕ) (F : Finset (Finset (Fin n))) :
    (Slice.mk Y r).ev (fun T => (hit F T-0)^2) = level F r Y := by
  refine Slice.ev_congr _ fun E _ => ?_
  by_cases h : E ∈ F <;> simp [hit,h]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r k s : ℕ} {Y : Finset (Fin n)} {K F : Finset (Finset (Fin n))}

def forward (Y : Finset (Fin n)) (k r : ℕ) (K F : Finset (Finset (Fin n))) :=
  mass Y k K fun T => level F r (Y \ T)

def missing (Y : Finset (Fin n)) (k r : ℕ) (K F : Finset (Finset (Fin n))) :=
  mass Y k K fun T => miss F r (Y \ T)

lemma missing_eq (Y : Finset (Fin n)) (k r : ℕ) (K F : Finset (Finset (Fin n))) :
    missing Y k r K F = level K k Y - forward Y k r K F := by
  rw [missing,miss_fun,mass_sub,mass_const,one_mul,forward]
where
  miss_fun : (fun T => miss F r (Y \ T)) = (fun T => 1 - level F r (Y \ T)) := rfl

lemma missing_total (h : k+r ≤ Y.card) (K F : Finset (Finset (Fin n))) :
    missing Y k r K F ≤ miss F r Y := by
  have hh : (Slice.mk Y k).ev (fun T => miss F r (Y \ T)) = miss F r Y := by
    unfold miss level
    rw [Slice.ev_sub,Slice.ev_const _ (by change k ≤ Y.card; omega)]
    congr 1
    exact joint_mean h F
  rw [← hh]
  refine Slice.ev_mono _ fun T hT => ?_
  change T ∈ Y.powersetCard k at hT
  refine mul_le_of_le_one_left (miss_nonneg _ ?_) ?_
  · rw [card_sdiff_of_subset (mem_powersetCard.mp hT).1,(mem_powersetCard.mp hT).2]
    omega
  unfold hit
  split <;> norm_num

lemma between_levels (hk : 1 ≤ k) (hr : k ≤ r) (hy : 3*r ≤ Y.card)
    (K F : Finset (Finset (Fin n))) (a b : ℝ) (d : ℕ) {c : ℝ}
    (hc : d*((r:ℝ)/(Y.card-r:ℕ)) ≤ c) :
    2*a*d*(level K k Y*level F r Y-forward Y k r K F) ≤
      a^2*(Slice.mk Y r).ev (fun E => (hit F E-b)^2) + c^2 * level K k Y := by
  let w := Slice.mk Y r
  let x := level K k Y
  let g := restrictMean Y k (hit K)
  have hh := between w (hit F) g a d x b (by change r ≤ Y.card; omega)
    (joint_mean (by omega) K)
  have h0 : w.ip (hit F) g = forward Y k r K F := joint Y r k (hit F) (hit K)
  rw [h0] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have h1 := centered_change hk hr hy K
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg (d:ℝ))).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (sub_le_self x (sq_nonneg x)) (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) (level0 _ _ _))

lemma missing_up (hk : 1 ≤ k) (hr : k ≤ r) (hy : 3*r ≤ Y.card)
    (K F : Finset (Finset (Fin n))) (a : ℝ) (d : ℕ) {c : ℝ}
    (hc : d*((r:ℝ)/(Y.card-r:ℕ)) ≤ c) :
    2*a*d*(missing Y k r K F-level K k Y*miss F r Y) ≤
      a^2*miss F r Y + c^2 * level K k Y := by
  have h := between_levels hk hr hy K F a 1 d hc
  rw [sq_hit (by omega)] at h
  rw [missing_eq]
  unfold miss at *
  linarith only [h]

lemma same_low (hk : 1 ≤ k) (hy : 3*k ≤ Y.card)
    (K : Finset (Finset (Fin n))) (d : ℕ)
    (hc : d*((k:ℝ)/(Y.card-k:ℕ)) ≤ 2) :
    (d:ℝ)*(level K k Y^2-forward Y k k K K) ≤ 3*level K k Y := by
  have h := between_levels hk le_rfl hy K K 2 0 d hc
  rw [sq_hit_zero] at h
  linarith only [h,level0 K Y k]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r k s : ℕ} {X Y : Finset (Fin n)} {v : Fin n}
  {K F : Finset (Finset (Fin n))}

lemma link_count (hv : v ∉ Y) (F : Finset (Finset (Fin n))) (k : ℕ) :
    (layerFamily (insert v Y) (k+1) F).card =
      (layerFamily Y (k+1) F).card + (layerFamily Y k (linkAt F v)).card := by
  have h : layerFamily (insert v Y) (k+1) F =
      layerFamily Y (k+1) F ∪ (layerFamily Y k (linkAt F v)).image (insert v) := by
    ext E
    simp only [layerFamily,mem_filter,powersetCard_succ_insert hv,
      mem_union,mem_image,mem_linkAt]
    constructor
    · rintro ⟨h|⟨T,hT,rfl⟩,hE⟩
      · exact Or.inl ⟨h,hE⟩
      exact Or.inr ⟨T,⟨hT,hE⟩,rfl⟩
    · rintro (⟨h,hE⟩|⟨T,⟨hT,hE⟩,rfl⟩)
      · exact ⟨Or.inl h,hE⟩
      exact ⟨Or.inr ⟨T,hT,rfl⟩,hE⟩
  have h0 : ∀ T ∈ layerFamily Y k (linkAt F v), v ∉ T :=
    fun T ht h => hv ((mem_powersetCard.mp (mem_filter.mp ht).1).1 h)
  rw [h,card_union_of_disjoint,card_image_of_injOn]
  · intro T hT U hU hh
    have hh' := congrArg (fun D : Finset (Fin n) => D.erase v) hh
    simpa [h0 T hT,h0 U hU] using hh'
  refine disjoint_left.mpr ?_
  intro E hE h
  obtain ⟨T,hT,rfl⟩ := mem_image.mp h
  exact hv ((mem_powersetCard.mp (mem_filter.mp hE).1).1 (mem_insert_self _ _))

lemma split_level (hv : v ∈ X) (hk : 1 ≤ k) (hk' : k < X.card)
    (F : Finset (Finset (Fin n))) :
    (X.card:ℝ)*level F k X = (X.card-(k:ℝ))*level F k (X.erase v) +
      (k:ℝ)*level (linkAt F v) (k-1) (X.erase v) := by
  let Y := X.erase v
  have hy : Y.card+1 = X.card := by
    unfold Y
    rw [card_erase_of_mem hv]
    have := card_pos.mpr (show X.Nonempty from ⟨v,hv⟩)
    omega
  have he : (layerFamily X k F).card =
      (layerFamily Y k F).card + (layerFamily Y (k-1) (linkAt F v)).card := by
    simpa only [Y,Nat.sub_add_cancel hk,insert_erase hv] using
      link_count (notMem_erase v X) F (k-1)
  have h1 := Nat.choose_mul_succ_eq Y.card k
  rw [hy] at h1
  have h2 : (X.card.choose k)*k = X.card*(Y.card.choose (k-1)) := by
    simpa only [Nat.choose_one_right,
      show X.card-1 = Y.card by omega] using Nat.choose_mul (n:=X.card) hk
  have hu : (X.card.choose k:ℝ)*(X.card-(k:ℝ)) = (Y.card.choose k:ℝ)*X.card := by
    rw [← Nat.cast_sub hk'.le]
    exact_mod_cast h1.symm
  have hw : (X.card.choose k:ℝ)*k = (X.card:ℝ)*Y.card.choose (k-1) := by exact_mod_cast h2
  rw [level_eq,level_eq,level_eq,he,Nat.cast_add]
  change _ = _ * (_ / (Y.card.choose k:ℝ)) + _ * (_ / (Y.card.choose (k-1):ℝ))
  have h0 := posC hk'.le
  have hp := posC (by omega : k ≤ Y.card)
  have hm := posC (by omega : k-1 ≤ Y.card)
  apply mul_left_cancel₀ h0.ne'
  rw [mul_add (X.card.choose k:ℝ) (_ * _),← mul_assoc (X.card.choose k:ℝ) (X.card-(k:ℝ)),hu,← mul_assoc (X.card.choose k:ℝ) (k:ℝ),hw]
  field_simp
  ring

lemma perfect_split (hv : v ∈ X) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (h : X.card = r*s) (F : Finset (Finset (Fin n))) :
    ((s:ℝ)-1)*miss F r (X.erase v) =
      s*miss F r X - 1 + level (linkAt F v) (r-1) (X.erase v) := by
  have hh := split_level hv hr (by have := Nat.mul_le_mul_left r hs; omega) F
  rw [h,Nat.cast_mul] at hh
  unfold miss
  apply mul_left_cancel₀ (Nat.cast_pos.mpr (by omega : 0 < r) : 0 < (r:ℝ)).ne'
  linarith only [hh]

lemma erase_level (hv : v ∈ X) (hk : 1 ≤ k) (hk' : k ≤ r) (hr : r < X.card)
    (h : X.card = r*s) (F : Finset (Finset (Fin n))) :
    (s:ℝ)*level F k X ≤ s*level F k (X.erase v)+1 := by
  have hh := split_level hv hk (by omega) F
  rw [h,Nat.cast_mul] at hh
  have ht := level1 (linkAt F v) (by rw [card_erase_of_mem hv];omega : k-1 ≤ (X.erase v).card)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < r) : 0 < (r:ℝ))
  have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hh,h1,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (level0 F (X.erase v) k),
    (Nat.cast_le.mpr hk' : (k:ℝ) ≤ r)]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r s : ℕ} {X T : Finset (Fin n)} {v : Fin n}
  {F : Finset (Finset (Fin n))}

lemma perfect_holes (hr : 1 ≤ r) (hs : 1 ≤ s) (h : X.card = r*s)
    (hfree : ¬ (layerFamily X r F).HasHypergraphMatching s) :
    1 ≤ (s:ℝ)*miss F r X := by
  obtain ⟨G,hu,hg,hcard⟩ := fin_copy X F r s hfree
  have hX : r ≤ X.card := h.symm ▸ Nat.le_mul_of_pos_right r hs
  have hb := OMA.R_Erdos1020_erdos_1020_R2.le_f (r := r) G
    (fun E hE => mem_powersetCard.mpr ⟨subset_univ _,hu E hE⟩) hg
  rw [hcard,h] at hb
  have hc := hb.trans (OMA.R_Erdos1020_erdos_1020_R2.perfect_upper r s hr hs)
  have hc' : (layerFamily X r F).card ≤ (X.card-1).choose r := by
    rw [h]
    exact hc
  have he := Nat.choose_mul_succ_eq (X.card-1) r
  rw [Nat.sub_add_cancel (by omega : 1 ≤ X.card)] at he
  have hh : (X.card.choose r:ℝ)*((X.card:ℝ)-r) = ((X.card-1).choose r:ℝ)*X.card := by
    rw [← Nat.cast_sub hX]
    exact_mod_cast he.symm
  have hu' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (Nat.cast_nonneg (α:=ℝ) X.card)
  have hp := posC hX
  rw [miss,level_eq]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hr : 0 < (r:ℝ))
  rw [← mul_assoc,← Nat.cast_mul r s,← h]
  linarith only [hh,hu']

lemma top_extend (hc : LeftClosed F) (hmax : ∀ i ∈ X, i ≤ v)
    (ht : T ⊆ X.erase v) (hT : T ∈ linkAt F v)
    (i : Fin n) (hi : i ∈ X) (hiT : i ∉ T) : insert i T ∈ F := by
  rcases (hmax i hi).eq_or_lt with he|hl
  · rw [he]
    exact mem_linkAt.mp hT
  exact hc T i v hl hiT (fun h => notMem_erase _ _ (ht h)) (mem_linkAt.mp hT)

lemma top_free (hr : 2 ≤ r) (h : X.card = r*s) (hc : LeftClosed F)
    (hmax : ∀ i ∈ X, i ≤ v) (hfree : ¬ (layerFamily X r F).HasHypergraphMatching s) :
    ¬ (layerFamily (X.erase v) (r-1) (linkAt F v)).HasHypergraphMatching s := by
  rintro ⟨M,hm,hcount,hdis⟩
  have hM (T) (ht : T ∈ M) := mem_powersetCard.mp (mem_filter.mp (hm ht)).1
  have hb : (M.biUnion id).card ≤ (r-1)*s := calc
    _ ≤ ∑ E ∈ M, E.card := card_biUnion_le
    _ = ∑ _ ∈ M, (r-1) := sum_congr rfl (fun E he => (hM E he).2)
    _ = _ := by rw [sum_const,hcount,smul_eq_mul,mul_comm]
  have hroom : s ≤ (X \ M.biUnion id).card := by
    have h1 := le_card_sdiff (M.biUnion id) X
    have h2 := congrArg (fun b => b*s) (Nat.sub_add_cancel (by omega : 1 ≤ r))
    rw [Nat.add_mul,one_mul] at h2
    omega
  obtain ⟨C,hsub,hC⟩ := exists_subset_card_eq hroom
  have hct (c) (hc' : c ∈ C) (T) (ht : T ∈ M) : c ∉ T :=
    fun hmem => (mem_sdiff.mp (hsub hc')).2 (mem_biUnion.mpr ⟨T,ht,hmem⟩)
  have h0 := augment C (layerFamily X r F) ∅ M (empty_subset _) (hC.trans hcount.symm)
    (by simp) hdis (by simp) (by simp) hct (by
      intro c hcc T ht
      have hcX := (mem_sdiff.mp (hsub hcc)).1
      refine mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hcX ((hM T ht).1.trans (erase_subset _ _)),?_⟩,
        top_extend hc hmax (hM T ht).1 (mem_filter.mp (hm ht)).2 c hcX (hct c hcc _ ht)⟩
      rw [card_insert_of_notMem (hct c hcc _ ht),(hM T ht).2,Nat.sub_add_cancel (by omega : 1 ≤ r)])
  rw [card_empty,zero_add,hC] at h0
  exact hfree h0

lemma top_loss (hr : 2 ≤ r) (hs : 2 ≤ s) (h : X.card = r*s) (hc : LeftClosed F)
    (hv : v ∈ X) (hmax : ∀ i ∈ X, i ≤ v)
    (hfree : ¬ (layerFamily X r F).HasHypergraphMatching s) :
    level (linkAt F v) (r-1) (X.erase v) ≤ 1-1/10^8 := by
  by_contra! bad
  have hsize : 4*((r-1)*s)+(s-1) ≤ 4*(X.erase v).card := by
    rw [card_erase_of_mem hv,h,Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right s hr
    omega
  apply top_free hr h hc hmax hfree
  apply dense_of_dens _ _ _ (by omega) hs hsize
  rw [← cast_density] at bad
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  norm_num at bad ⊢
  exact bad

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r s : ℕ} {X Y : Finset (Fin n)} {v : Fin n}
  {F K : Finset (Finset (Fin n))}

def Attaches (X : Finset (Fin n)) (r : ℕ) (K F : Finset (Finset (Fin n))) :=
  ∀ T ∈ X.powersetCard (r-1), T ∈ K → ∀ i ∈ X, i ∉ T → insert i T ∈ F

def Thin (X : Finset (Fin n)) (r : ℕ) (F : Finset (Finset (Fin n))) :=
  ∀ v ∈ X, (∀ i ∈ X, i ≤ v) → level (linkAt F v) (r-1) (X.erase v) ≤ 10^24*miss F r X

lemma attach_bound (hr : 2 ≤ r) (hs : 2 ≤ s) (h : X.card = r*s)
    (ht : Thin X r F) (ha : Attaches X r K F) :
    (s:ℝ)*level K (r-1) X ≤ s*(10^24*miss F r X) + 1 := by
  have hX : r < X.card := by have := Nat.mul_le_mul_left r hs; omega
  obtain ⟨v,hv,hmax⟩ := exists_max_image X id (card_pos.mp (by omega))
  have h1 : level K (r-1) (X.erase v) ≤ level (linkAt F v) (r-1) (X.erase v) := by
    rw [level_eq,level_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
    intro T hT
    obtain ⟨hp,hk⟩ := mem_filter.mp hT
    have htx := (mem_powersetCard.mp hp).1
    exact mem_filter.mpr ⟨hp,mem_linkAt.mpr (ha T
      (powersetCard_mono (erase_subset v X) hp) hk v hv (fun h => notMem_erase _ _ (htx h)))⟩
  exact (erase_level hv (by omega : 1 ≤ r-1) (Nat.sub_le _ _) hX h K).trans
    (add_le_add (mul_le_mul_of_nonneg_left (h1.trans (ht v hv hmax)) (by positivity)) le_rfl)

lemma link_residual (hr : 1 ≤ r) (hv : v ∈ X)
    (hfree : ¬ (layerFamily X r F).HasHypergraphMatching (s+1))
    {T : Finset (Fin n)} (ht : T ∈ (X.erase v).powersetCard (r-1))
    (hT : T ∈ linkAt F v) :
    ¬ (layerFamily (X.erase v \ T) r F).HasHypergraphMatching s := by
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp ht
  have h1 : insert v T ∈ layerFamily X r F := by
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hv
      (hsub.trans (erase_subset _ _)),?_⟩,mem_linkAt.mp hT⟩
    rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hsub h)),hc,Nat.sub_add_cancel hr]
  rintro ⟨M,hm,hk,hp⟩
  have hs : M ⊆ layerFamily X r F := by
    intro E he
    obtain ⟨he',hf⟩ := mem_filter.mp (hm he)
    exact mem_filter.mpr ⟨powersetCard_mono
      (sdiff_subset.trans (erase_subset v X)) he',hf⟩
  apply hfree
  apply extend_edges h1 (insert_nonempty _ _) hs hk hp
  intro E hE
  obtain ⟨he,hdis⟩ := subset_sdiff.mp (mem_powersetCard.mp (mem_filter.mp (hm hE)).1).1
  exact disjoint_insert_left.mpr ⟨fun h => notMem_erase _ _ (he h),hdis.symm⟩

lemma attached_average (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h : Y.card = r*s+(r-1))
    (ha : ∀ T ∈ Y.powersetCard (r-1), T ∈ K → Thin (Y \ T) r F ∧ Attaches (Y \ T) r K F) :
    (s:ℝ)*forward Y (r-1) (r-1) K K ≤
      s*(10^24*missing Y (r-1) r K F) + level K (r-1) Y := by
  have h1 : mass Y (r-1) K (fun T => (s:ℝ) * level K (r-1) (Y \ T)) ≤
      mass Y (r-1) K (fun T => s*(10^24*miss F r (Y \ T)) + 1) := by
    refine mass_mono fun T ht hT => ?_
    have hc : (Y \ T).card = r*s := by
      rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2]
      omega
    exact attach_bound hr hs hc (ha T ht hT).1 (ha T ht hT).2
  rw [mass_mul,mass_add,mass_mul,mass_mul,mass_const,one_mul] at h1
  exact h1

lemma short_ratio (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Y.card = r*s+(r-1)) :
    s*(((r-1:ℕ):ℝ)/(Y.card-(r-1):ℕ)) ≤ 2 := by
  have hh : Y.card-(r-1) = r*s := by omega
  have h1 : 0 < r*s := Nat.mul_pos (by omega) (by omega)
  rw [hh,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr h1)]
  have h2 := Nat.mul_le_mul_left s (Nat.sub_le r 1)
  rw [Nat.mul_comm s r] at h2
  exact_mod_cast (by omega : s*(r-1) ≤ 2*(r*s))

lemma attached_drift (hr : 2 ≤ r) (hs : 3 ≤ s)
    (h : Y.card = r*s+(r-1))
    (ha : ∀ T ∈ Y.powersetCard (r-1), T ∈ K → Thin (Y \ T) r F ∧ Attaches (Y \ T) r K F) :
    (s:ℝ)*level K (r-1) Y^2 ≤
      s*(10^24*missing Y (r-1) r K F) + 4*level K (r-1) Y := by
  have he := attached_average hr (by omega) h ha
  have hy : 3*(r-1) ≤ Y.card := by have := Nat.mul_le_mul_left r hs; omega
  have hl := same_low (by omega : 1 ≤ r-1) hy K s (short_ratio hr (by omega) h)
  linarith only [he,hl]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r s : ℕ} {X Y : Finset (Fin n)} {v : Fin n}
  {F K : Finset (Finset (Fin n))}

lemma perfect_algebra {x y u d M : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hx : 10^24*y < x) (ht : x ≤ 1-1/10^8) (he : d*u = (d+1)*y-1+x)
    (hm : 2*10^12*d*(M-x*u) ≤ (10^12)^2*u+2^2*x)
    (hb : d*x^2 ≤ d*(10^24*M)+4*x) : False := by
  have h0 : 0 < x := by linarith only [hx,hy]
  have hgap : d*u ≤ d*y-1/10^9 := by linarith only [he,hx,ht]
  have hu : u ≤ y := le_of_mul_le_mul_left (by linarith only [hgap]) hd
  have hl : d*(10^24*M) ≤ d*(10^24*(x*u))+3*10^12*x := by
    linarith only [hm,hx,hu,h0]
  have hg := mul_le_mul_of_nonneg_left hgap h0.le
  have hk := mul_lt_mul_of_pos_left hx (mul_pos hd h0)
  linarith only [hb,hl,hg,hk,h0]

lemma long_ratio (hr : 2 ≤ r) (hs : 3 ≤ s) (h : Y.card = r*s+(r-1)) :
    s*((r:ℝ)/(Y.card-r:ℕ)) ≤ 2 := by
  have hp := Nat.mul_le_mul_left r hs
  have h1 : 0 < Y.card-r := by omega
  rw [← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr h1)]
  rw [mul_comm (s:ℝ)]
  exact_mod_cast (by omega : r*s ≤ 2*(Y.card-r))

theorem perfect_link (hr : 2 ≤ r) (hs : 1 ≤ s)
    (h : X.card = r*s) (hc : LeftClosed F)
    (hfree : ¬ (layerFamily X r F).HasHypergraphMatching s) : Thin X r F := by
  induction s generalizing X with
  | zero => omega
  | succ s ih =>
    intro v hv hmax
    let Y := X.erase v
    let K := linkAt F v
    let z := level K (r-1) Y
    let y := miss F r X
    have hy : 0 ≤ y := miss_nonneg _ (by
      rw [h]; exact Nat.le_mul_of_pos_right r hs)
    have hz : z ≤ 1 := level1 _ (by
      rw [show Y = X.erase v by rfl,card_erase_of_mem hv,h,Nat.mul_succ]
      omega)
    by_contra! hbad
    change 10^24*y < z at hbad
    have hs' : 3 ≤ s := by
      by_contra! hs0
      have h0 := perfect_holes (by omega) hs h hfree
      rw [Nat.cast_add,Nat.cast_one] at h0
      have ht' : (s:ℝ) ≤ 2 := by exact_mod_cast (by omega : s ≤ 2)
      change 1 ≤ ((s:ℝ)+1)*y at h0
      linarith only [h0,hbad,hz,hy,mul_le_mul_of_nonneg_right ht' hy]
    have hY : Y.card = r*s+(r-1) := by
      unfold Y
      rw [card_erase_of_mem hv,h,Nat.mul_succ]
      omega
    have hb : ∀ T ∈ Y.powersetCard (r-1), T ∈ K →
        Thin (Y \ T) r F ∧ Attaches (Y \ T) r K F := by
      intro T ht hT
      have he : (Y \ T).card = r*s := by
        rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2,hY]
        omega
      refine ⟨ih (by omega) he (link_residual (by omega) hv hfree ht hT),?_⟩
      intro U hU hu i hi hiU
      exact top_extend hc hmax ((mem_powersetCard.mp hU).1.trans sdiff_subset) hu i
        (mem_of_mem_erase (mem_sdiff.mp hi).1) hiU
    have hmix := missing_up (by omega : 1 ≤ r-1) (Nat.sub_le _ _)
      (by have := Nat.mul_le_mul_left r hs'; omega : 3*r ≤ Y.card) K F (10^12) s
      (long_ratio hr hs' hY)
    have hsep := perfect_split hv (by omega) (by omega) h F
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hsep
    exact perfect_algebra (Nat.cast_pos.mpr (by omega : 0 < s)) hy hbad
      (top_loss hr (by omega) h hc hv hmax hfree) hsep hmix (attached_drift hr hs' hY hb)

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m r s : ℕ} {Y T : Finset (Fin n)} {F : Finset (Finset (Fin n))}

lemma omitted_label (hr : 1 ≤ r) (hn : Y.card < n)
    (hf : ¬ F.HasHypergraphMatching (s+1))
    (ht : T ∈ Y.powersetCard (r-1)) (hT : T ∈ seeds F r) :
    ¬ (layerFamily (Y \ T) r F).HasHypergraphMatching s := by
  have hU : Y.card < (univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hU
  obtain ⟨hst,hct⟩ := mem_powersetCard.mp ht
  have hne : i ∉ T := fun h => hi (hst h)
  have hh := mem_seeds.mp hT (insert i T)
    (by rw [card_insert_of_notMem hne,hct,Nat.sub_add_cancel hr]) (subset_insert _ _)
  rintro ⟨M,hm,hk,hp⟩
  apply hf
  apply extend_edges hh (insert_nonempty _ _) (M := M) (fun E hE =>
    (mem_filter.mp (hm hE)).2) hk hp
  intro E hE
  obtain ⟨he,hd⟩ := subset_sdiff.mp (mem_powersetCard.mp (mem_filter.mp (hm hE)).1).1
  exact disjoint_insert_left.mpr ⟨fun h => hi (he h),hd.symm⟩

lemma offset_card (hr : 1 ≤ r) (h : Y.card+1 = r*(s+1)) :
    Y.card = r*s+(r-1) := by rw [Nat.mul_succ] at h; omega

lemma rest_card (hr : 1 ≤ r) (h : Y.card+1 = r*(s+1))
    (ht : T ∈ Y.powersetCard (r-1)) : (Y \ T).card = r*s := by
  rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2,
    offset_card hr h,Nat.add_sub_cancel]

lemma hole_count (hr : 2 ≤ r) (hs : 1 ≤ s) (h : Y.card+1 = r*(s+1))
    (hn : Y.card < n) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    level (seeds F r) (r-1) Y ≤ s*missing Y (r-1) r (seeds F r) F := by
  rw [missing,← mass_mul]
  have h1 := mass_lower (Y:=Y) (k:=r-1) (K:=seeds F r) (a:=1)
    (f:=fun T => (s:ℝ)*miss F r (Y \ T)) (fun T ht hT =>
      perfect_holes (by omega) hs (rest_card (by omega) h ht)
        (omitted_label (by omega) hn hf ht hT))
  rwa [one_mul] at h1

lemma seed_attach (X : Finset (Fin n)) (r : ℕ) (F : Finset (Finset (Fin n))) (hr : 1 ≤ r) :
    Attaches X r (seeds F r) F := by
  intro T ht hT i _ hiT
  exact mem_seeds.mp hT _ (by rw [card_insert_of_notMem hiT,(mem_powersetCard.mp ht).2,
    Nat.sub_add_cancel hr]) (subset_insert i _)

lemma core_rare (hr : 2 ≤ r) (hs : 3 ≤ s) (h : Y.card+1 = r*(s+1))
    (hn : Y.card < n) (hc : LeftClosed F) (hf : ¬ F.HasHypergraphMatching (s+1)) :
    s*level (seeds F r) (r-1) Y^2 ≤
      s*(10^24*miss F r Y) + 4*level (seeds F r) (r-1) Y := by
  have he := offset_card (by omega) h
  have h0 := attached_drift (F:=F) (K:=seeds F r) hr hs he (fun T ht hT =>
    ⟨perfect_link hr (by omega) (rest_card (by omega) h ht) hc
      (omitted_label (by omega) hn hf ht hT),seed_attach _ _ _ (by omega)⟩)
  exact h0.trans (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (missing_total (by have := Nat.mul_le_mul_left r hs; omega) _ _) (by positivity))
      (by positivity)) le_rfl)

lemma core_scale (hr : 3 ≤ r) (hs : 4 ≤ s) (h : Y.card+1 = r*(s+1)) :
    s*((r:ℝ)/(Y.card-r:ℕ)) ≤ 12/11 := by
  have hp : 12 ≤ r*s := Nat.mul_le_mul hr hs
  rw [Nat.mul_succ] at h
  rw [← mul_div_assoc,div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num),
    mul_comm (s:ℝ)]
  exact_mod_cast (by omega : r*s*11 ≤ 12*(Y.card-r))

lemma large_s (hr : 3 ≤ r) (hs : 4 ≤ s) (h : Y.card+1 = r*(s+1))
    (hn : Y.card < n) (hf : ¬ F.HasHypergraphMatching (s+1))
    (hy : miss F r Y ≤ 1/10^60)
    (hv : miss F r Y < 7/10*level (seeds F r) (r-1) Y) :
    10^50 ≤ s := by
  have hy3 : 3*r ≤ Y.card := by
    have := offset_card (by omega) h
    have := Nat.mul_le_mul_left r hs
    omega
  have hmix := missing_up (by omega : 1 ≤ r-1) (Nat.sub_le _ _) hy3 (seeds F r) F 1 s
    (core_scale hr hs h)
  have h1 := hole_count (by omega) (by omega) h hn hf
  have hx := level0 (seeds F r) Y (r-1)
  by_contra! hb
  have ht : (s:ℝ) ≤ 10^50 := by exact_mod_cast hb.le
  have ht' : s*miss F r Y ≤ (1:ℝ)/20 :=
    (mul_le_mul ht hy (miss_nonneg _ (by omega)) (by norm_num)).trans (by norm_num)
  linarith only [hmix,hv,h1,hx,mul_le_mul_of_nonneg_right ht' hx]

lemma tiny (hr : 2 ≤ r) (hs : 10^50 ≤ s) (h : Y.card+1 = r*(s+1))
    (hn : Y.card < n) (hc : LeftClosed F) (hf : ¬ F.HasHypergraphMatching (s+1))
    (hy : miss F r Y ≤ 1/10^60) : level (seeds F r) (r-1) Y ≤ 1/1000 := by
  have he := offset_card (by omega) h
  have h1 := core_rare hr (by omega) h hn hc hf
  have h2 := level1 (seeds F r) (by omega : r-1 ≤ Y.card)
  have hl : (10:ℝ)^50 ≤ s := by exact_mod_cast hs
  by_contra! hb
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hb.le 2)
    (Nat.cast_nonneg (α:=ℝ) s)
  linarith only [ht,h1,h2,hl,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) s)]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m r s q : ℕ}

lemma half_exp : Real.exp (-(1/2)) ≤ 607/1000 := by
  have h0 := Real.exp_pos 1
  have h1 : Real.exp (-1) ≤ (607/1000)^2 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ h0]
    linarith only [Real.exp_one_gt_d9]
  have he : Real.exp (-(1/2))^2 = Real.exp (-1) := by
    rw [sq,← Real.exp_add]
    norm_num
  by_contra! hb
  have ht := pow_lt_pow_left₀ hb (by norm_num : (0:ℝ) ≤ 607/1000) (by decide : 2 ≠ 0)
  linarith only [he,h1,ht]

lemma exp_estimate {a b x : ℝ} (ha : 0 < 1-a) (hb : 607/1000 ≤ b*(1-a))
    (hx : x ≤ -(1/2)+a) : Real.exp x ≤ b := by
  apply (Real.exp_le_exp.mpr hx).trans
  rw [Real.exp_add,show Real.exp a = (Real.exp (-a))⁻¹ by rw [Real.exp_neg,inv_inv],
    ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hb' : 0 ≤ b := nonneg_of_mul_nonneg_left (by linarith only [hb]) ha
  exact half_exp.trans (hb.trans (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg a) hb'))

lemma clique_volume (hr : 3 ≤ r) (hs : 4 ≤ s) (hm : m+1 = r*(s+1))
    (hn : m+q = n) (hq : 2*q ≤ s)
    (hd : n.choose r - (n-s).choose r ≤ m.choose r) :
    divC n m r ≤ 1+7/10 ∧ (10^8 ≤ s → divC n m r ≤ 1+61/100) := by
  have h0 := Nat.le_mul_of_pos_left s (by omega : 0 < r)
  have he := Nat.mul_le_mul_right s hr
  have h1 := offset_card (Y := (univ : Finset (Fin m))) (by omega : 1 ≤ r)
    (by simpa using hm)
  rw [card_univ,Fintype.card_fin] at h1
  have hfit : r+(s-q) ≤ m := by omega
  have hfm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have h : divC n m r ≤ 1+divC (n-s) m r := by
    have hp := posC (by omega : r ≤ m)
    rw [divC,divC,div_le_iff₀ hp,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    exact_mod_cast (by omega : n.choose r ≤ m.choose r+(n-s).choose r)
  let x := ((s-q:ℕ):ℝ) * -((r:ℝ)/m)
  have hx : divC (n-s) m r ≤ Real.exp x := by
    have hb := Caps.avoid_le_power hfit
    unfold Caps.avoidRate at hb
    rw [show m-(s-q) = n-s by omega] at hb
    rw [show Real.exp x = Real.exp (-((r:ℝ)/m))^(s-q) from Real.exp_nat_mul _ _]
    refine hb.trans (pow_le_pow_left₀ ?_ (Real.one_sub_le_exp_neg _) _)
    exact sub_nonneg.mpr ((div_le_one hfm).mpr (Nat.cast_le.mpr (by omega)))
  have hm' : (m:ℝ)+1 = (r:ℝ)*(s+1) := by exact_mod_cast hm
  have hqr : (s:ℝ) ≤ 2*((s-q:ℕ):ℝ) := by
    exact_mod_cast (by omega : s ≤ 2*(s-q))
  have hw : 2*x*m ≤ -(s:ℝ)*r := by
    unfold x
    field_simp
    linarith only [hqr]
  have hg := h.trans (add_le_add le_rfl hx)
  constructor
  · refine hg.trans (add_le_add le_rfl (exp_estimate (a:=1/10) (by norm_num)
      (by norm_num) ?_))
    apply le_of_mul_le_mul_right _ hfm
    have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
    linarith only [hm',hw,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α:=ℝ) r)]
  intro hs0
  refine hg.trans (add_le_add le_rfl (exp_estimate (a:=1/1000) (by norm_num) (by norm_num) ?_))
  apply le_of_mul_le_mul_right _ hfm
  have hs' : (10:ℝ)^8 ≤ s := by exact_mod_cast hs0
  linarith only [hm',hw,mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α:=ℝ) r)]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m r s q i : ℕ}

lemma factor_cost (hr : 2 ≤ r) (hs : 4 ≤ s) (hm : m+1 = r*(s+1))
    (hq : 2 ≤ q) (hi : i < r) :
    (1-2/((r:ℝ)*s))*(((m+q-i:ℕ):ℝ)/(m-i:ℕ)) ≤
      ((m-r+1+(q-2)-i:ℕ):ℝ)/(m-r+1-i:ℕ) := by
  have h0 := Nat.mul_le_mul_left r hs
  rw [Nat.mul_succ] at hm
  rw [row_plus (by omega : 1 ≤ m-i) (by omega : m-i+q=m+q-i),
    row_plus (by omega : 1 ≤ m-r+1-i) (by omega : m-r+1-i+(q-2)=m-r+1+(q-2)-i)]
  have hp : 0 < ((m-i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : 2/((m-i:ℕ):ℝ) ≤ 2/((r:ℝ)*s) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast (by omega : r*s ≤ m-i))
  have hd : ((q-2:ℕ):ℝ)/(m-i:ℕ) ≤ ((q-2:ℕ):ℝ)/(m-r+1-i:ℕ) :=
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (by omega))
  rw [Nat.cast_sub hq,Nat.cast_ofNat,sub_div] at hd
  rw [Nat.cast_sub hq,Nat.cast_ofNat]
  linarith only [hh,hd,show 0 ≤ 2/((r:ℝ)*s)*(q/(m-i:ℕ):ℝ) by positivity]

lemma volume_loss (hr : 2 ≤ r) (hs : 4 ≤ s) (hm : m+1 = r*(s+1))
    (hq : 2 ≤ q) (hv : divC (m+q) m r ≤ 1+61/100) :
    (s:ℝ)*(divC (m+q) m r-divC (m-r+1+(q-2)) (m-r+1) r) ≤ 4 := by
  let a := 2/((r:ℝ)*s)
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : a ≤ 1 := (div_le_one (by positivity : 0 < (r:ℝ)*s)).mpr
    (by exact_mod_cast (by have := Nat.mul_le_mul_left r hs; omega : 2 ≤ r*s))
  have hh := prod_le_prod (s:=range r)
    (fun i _ => mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ ((m+q-i:ℕ):ℝ)/(m-i:ℕ) by positivity))
    (fun i hi => factor_cost hr hs hm hq (mem_range.mp hi))
  change (∏ i ∈ range r, (1-a)*(((m+q-i:ℕ):ℝ)/(m-i:ℕ))) ≤ _ at hh
  rw [prod_mul_distrib,prod_const,card_range,← divC_prod,← divC_prod] at hh
  have hb := one_add_mul_le_pow (a := -a) (by linarith) r
  rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg] at hb
  have h1 := (mul_le_mul_of_nonneg_right hb
    (by unfold divC; positivity : 0 ≤ divC (m+q) m r)).trans hh
  have h2 : (s:ℝ)*((r:ℝ)*a) = 2 := by unfold a; field_simp
  linarith only [mul_le_mul_of_nonneg_left h1 ht.le,
    congrArg (fun x : ℝ => x*divC (m+q) m r) h2,hv]

lemma inherit_clique (hr : 2 ≤ r) (hs : 2 ≤ s) (hm : m+1 = r*(s+1)) (hn : m+q=n)
    (hq : 2 ≤ q) (hqu : q ≤ s) (hd : n.choose r - (n-s).choose r ≤ m.choose r) :
    (n-r-1).choose r - (n-r-1-(s-1)).choose r ≤ (m-r).choose r := by
  have h := smaller_best hr hs hm hn (by omega) hqu
  have he : best r s n = m.choose r := by
    rw [best,show r*(s+1)-1=m by omega,max_eq_left hd]
  have hf := Nat.mul_le_mul_left r hs
  rw [Nat.mul_succ] at hm
  rw [he,div_self (posC (by omega : r ≤ m)).ne',div_le_one (posC (by omega)),
    Nat.cast_le] at h
  exact (le_max_right _ _).trans h

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

-- Real-valued version of our rational proof in UniformLean/Slice.lean.
variable {α : Type*} [LinearOrder α]

/-- Monotonicity under moving a single entry to the right. -/
def Rightward (Y : Finset α) (k : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ T ⊆ Y, T.card + 1 = k → ∀ i ∈ Y, ∀ j ∈ Y, i < j → i ∉ T → j ∉ T →
    f (insert i T) ≤ f (insert j T)

private lemma split_sum (Y : Finset α) (a : α) (ha : a ∉ Y) (k : ℕ)
    (f : Finset α → ℝ) :
    ∑ T ∈ (insert a Y).powersetCard (k+1), f T =
      (∑ T ∈ Y.powersetCard (k+1), f T) + ∑ T ∈ Y.powersetCard k, f (insert a T) := by
  have hd : Disjoint (Y.powersetCard (k+1)) ((Y.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro T hT hTa
    obtain ⟨S, _, rfl⟩ := mem_image.mp hTa
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self _ _))
  rw [powersetCard_succ_insert ha, sum_union hd, sum_image]
  intro U hU V hV he
  have hua : a ∉ U := fun h => ha ((mem_powersetCard.mp hU).1 h)
  have hva : a ∉ V := fun h => ha ((mem_powersetCard.mp hV).1 h)
  simpa only [erase_insert hua, erase_insert hva] using congrArg (fun S : Finset α => S.erase a) he

private lemma adjoining_largest (Y : Finset α) (a : α) (ha : ∀ x ∈ Y, x < a) (k : ℕ)
    (f : Finset α → ℝ) (hf : Rightward (insert a Y) (k+1) f) :
    (Y.card.choose k : ℝ) * ∑ T ∈ Y.powersetCard (k+1), f T ≤
      (Y.card.choose (k+1) : ℝ) * ∑ U ∈ Y.powersetCard k, f (insert a U) := by
  have hna : a ∉ Y := fun h => lt_irrefl _ (ha a h)
  have hle : ∀ T ∈ Y.powersetCard (k+1), ∀ U ∈ Y.powersetCard k, U ⊆ T →
      f T ≤ f (insert a U) := by
    intro T hT U hU hUT
    obtain ⟨hTy,hTk⟩ := mem_powersetCard.mp hT
    obtain ⟨hUy,hUk⟩ := mem_powersetCard.mp hU
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (T \ U).card = 1 by
      rw [card_sdiff_of_subset hUT, hTk, hUk, Nat.add_sub_cancel_left])
    obtain ⟨hiT,hiU⟩ := mem_sdiff.mp (show i ∈ T \ U by rw [hi]; exact mem_singleton_self i)
    have hiY := hTy hiT
    have eq : insert i U = T := by
      apply eq_of_subset_of_card_le (insert_subset hiT hUT)
      rw [card_insert_of_notMem hiU, hUk, hTk]
    have h := hf U (hUy.trans (subset_insert _ _)) (by rw [hUk])
      i (mem_insert_of_mem hiY) a (mem_insert_self _ _) (ha i hiY) hiU (fun h => hna (hUy h))
    rwa [eq] at h
  have hmain :
      ((k+1 : ℕ) : ℝ) * (∑ T ∈ Y.powersetCard (k+1), f T) ≤
      ((Y.card - k : ℕ) : ℝ) * ∑ U ∈ Y.powersetCard k, f (insert a U) := by
    calc
      _ = ∑ T ∈ Y.powersetCard (k+1), ∑ U ∈ Y.powersetCard k,
            if U ⊆ T then f T else 0 := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro T hT
        obtain ⟨hTy,hTk⟩ := mem_powersetCard.mp hT
        have eq : (Y.powersetCard k).filter (· ⊆ T) = T.powersetCard k := by
          ext U
          simp only [mem_filter, mem_powersetCard]
          exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans hTy,h.2⟩,h.1⟩⟩
        rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_powersetCard, hTk,
          Nat.choose_succ_self_right]
      _ ≤ ∑ T ∈ Y.powersetCard (k+1), ∑ U ∈ Y.powersetCard k,
            if U ⊆ T then f (insert a U) else 0 := by
        refine sum_le_sum fun T hT => sum_le_sum fun U hU => ?_
        split
        · exact hle T hT U hU ‹_›
        · exact le_rfl
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl ?_
        intro U hU
        obtain ⟨hUy,hUk⟩ := mem_powersetCard.mp hU
        rw [← sum_filter, sum_const, nsmul_eq_mul,
          card_filter_powersetCard_subset U Y _ hUy (by omega), hUk,
          Nat.add_sub_cancel_left, Nat.choose_one_right]
  have eq : (Y.card.choose k : ℝ) * ((Y.card - k : ℕ) : ℝ) =
      (Y.card.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_succ_right_eq Y.card k).symm
  apply le_of_mul_le_mul_left _ (show 0 < ((k+1 : ℕ) : ℝ) by positivity)
  rw [mul_left_comm, mul_left_comm _ (Y.card.choose (k+1) : ℝ)]
  refine (mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (Y.card.choose k : ℝ))).trans ?_
  rw [← mul_assoc, eq, mul_assoc]

private lemma mix {a b x y z X Y Z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : x*y ≤ a*z) (h' : X*Y ≤ b*Z) (hX : b*x ≤ a*X) (hY : b*y ≤ a*Y) :
    (x+X)*(y+Y) ≤ (a+b)*(z+Z) := by
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ b*(a+b) by positivity),
    mul_le_mul_of_nonneg_left h' (show 0 ≤ a*(a+b) by positivity),
    mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)]

lemma Rightward.small {Y : Finset α} {a : α} {k : ℕ} {f : Finset α → ℝ}
    (hf : Rightward (insert a Y) k f) : Rightward Y k f := by
  intro T hT ht i hi j hj
  exact hf T (hT.trans (subset_insert _ _)) ht i (mem_insert_of_mem hi)
    j (mem_insert_of_mem hj)

lemma Rightward.big {Y : Finset α} {a : α} {k : ℕ} {f : Finset α → ℝ}
    (hf : Rightward (insert a Y) (k+1) f) (ha : a ∉ Y) :
    Rightward Y k (fun T => f (insert a T)) := by
  intro T hT ht i hi j hj hij hiT hjT
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have hja : j ≠ a := fun h => ha (h ▸ hj)
  have h := hf (insert a T) (insert_subset_insert a hT)
    (by rw [card_insert_of_notMem (show a ∉ T from fun h => ha (hT h)),ht])
    i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    (by simp only [mem_insert, hia, hiT, or_self, not_false_eq_true])
    (by simp only [mem_insert, hja, hjT, or_self, not_false_eq_true])
  simpa only [insert_comm i a, insert_comm j a] using h

/-- Positive association on a uniform layer under the sorted order. -/
theorem associated (Y : Finset α) (k : ℕ) (hk : k ≤ Y.card)
    (f g : Finset α → ℝ) (hf : Rightward Y k f) (hg : Rightward Y k g) :
    (∑ T ∈ Y.powersetCard k, f T) * (∑ T ∈ Y.powersetCard k, g T) ≤
    (Y.card.choose k : ℝ) * ∑ T ∈ Y.powersetCard k, f T * g T := by
  induction Y using Finset.induction_on_max generalizing k f g with
  | empty =>
    have : k = 0 := by simpa using hk
    simp [this]
  | insert a S ha ih =>
    have hna : a ∉ S := fun h => lt_irrefl _ (ha a h)
    by_cases heq : k = (insert a S).card
    · rw [heq, powersetCard_self, Nat.choose_self]
      simp
    cases k with
    | zero => simp
    | succ k =>
      rw [card_insert_of_notMem hna] at hk heq
      have hk' : k+1 ≤ S.card := by omega
      have ha' : 0 < (S.card.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos hk'
      have hb' : 0 < (S.card.choose k : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : k ≤ S.card)
      rw [split_sum S a hna, split_sum S a hna, split_sum S a hna,
        card_insert_of_notMem hna, Nat.choose_succ_succ, Nat.cast_add, add_comm (S.card.choose k : ℝ)]
      exact mix ha' hb' (ih (k+1) hk' f g hf.small hg.small)
        (ih k (by omega) _ _ (hf.big hna) (hg.big hna))
        (adjoining_largest S a ha k f hf) (adjoining_largest S a ha k g hg)

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r k s : ℕ} {X Y T : Finset (Fin n)} {i j : Fin n}
  {F K : Finset (Finset (Fin n))}

lemma seeds_shift (hc : LeftClosed F) (r : ℕ) : LeftClosed (seeds F r) := by
  intro T i j hij hi hj hT
  refine mem_seeds.mpr ?_
  intro W hw ht
  obtain ⟨hiw,hTw⟩ := insert_subset_iff.mp ht
  by_cases hjw : j ∈ W
  · exact mem_seeds.mp hT _ hw (insert_subset hjw hTw)
  have hne : j ∉ W.erase i := fun h => hjw (mem_of_mem_erase h)
  have hcard : (insert j (W.erase i)).card = r := by
    rw [card_insert_of_notMem hne,card_erase_of_mem hiw,hw]
    have := card_pos.mpr (show W.Nonempty from ⟨i,hiw⟩)
    omega
  have h : T ⊆ W.erase i := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hi (he ▸ hx),hTw hx⟩
  have := hc (W.erase i) i j hij (notMem_erase _ _) hne
    (mem_seeds.mp hT _ hcard (insert_subset_insert j h))
  rwa [insert_erase hiw] at this

lemma seeds_top (F : Finset (Finset (Fin n))) (r : ℕ) (Y : Finset (Fin n)) :
    level (seeds F r) r Y = level F r Y := by
  refine Slice.ev_congr _ fun E hE => ?_
  have he : E.card = r := (mem_powersetCard.mp hE).2
  have h : E ∈ seeds F r ↔ E ∈ F := by
    refine ⟨fun h => mem_seeds.mp h _ he le_rfl,?_⟩
    intro hf
    refine mem_seeds.mpr fun W hw hew => ?_
    rwa [← eq_of_subset_of_card_le hew (by omega)]
  simp only [hit,h]

lemma early_insert (hc : LeftClosed F) (hi : i ∉ X) (hj : j ∉ X)
    (hij : i < j) (r : ℕ) : level F r (insert j X) ≤ level F r (insert i X) := by
  rw [level_eq,level_eq,card_insert_of_notMem hi,card_insert_of_notMem hj]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  cases r with
  | zero => simp [layerFamily]
  | succ r =>
    rw [link_count hi,link_count hj]
    refine Nat.add_le_add_left (card_le_card ?_) _
    intro E he
    obtain ⟨ht,hv⟩ := mem_filter.mp he
    have hs := (mem_powersetCard.mp ht).1
    exact mem_filter.mpr ⟨ht,mem_linkAt.mpr (hc E i j hij (fun h => hi (hs h))
      (fun h => hj (hs h)) (mem_linkAt.mp hv))⟩

lemma complement_right (hc : LeftClosed F) (Y : Finset (Fin n)) (r k : ℕ) :
    Rightward Y k (fun T => level F r (Y \ T)) := by
  intro T _ _ i hi j hj hij hiT hjT
  let X := (Y \ T).erase i |>.erase j
  have he : Y \ insert i T = insert j X := by
    ext u
    by_cases h1 : u = i
    · subst u
      simp [X,hij.ne]
    by_cases h2 : u = j
    · subst u
      simp [X,hij.ne',hj,hjT]
    simp [X,h1,h2]
  have he' : Y \ insert j T = insert i X := by
    ext u
    by_cases h1 : u = i
    · subst u
      simp [X,hij.ne,hi,hiT]
    by_cases h2 : u = j
    · subst u
      simp [X,hij.ne']
    simp [X,h1,h2]
  dsimp only
  rw [he,he']
  exact early_insert hc (by simp) (notMem_erase _ _) hij r

lemma right_mass {f : Test (Fin n)} (hk : k ≤ Y.card) (hf : Rightward Y k f)
    (hK : ∀ T ⊆ Y, T.card+1=k → ∀ i ∈ Y, ∀ j ∈ Y, i < j → i ∉ T → j ∉ T →
        insert j T ∈ K → insert i T ∈ K) :
    mass Y k K f ≤ level K k Y * (Slice.mk Y k).ev f := by
  have h : Rightward Y k (fun T => -hit K T) := by
    intro T hT ht i hiY j hjY hij hi hj
    by_cases hh : insert j T ∈ K
    · simp [hit,hh,hK T hT ht i hiY j hjY hij hi hj hh]
    by_cases ht : insert i T ∈ K <;> norm_num [hit,hh,ht]
  have ht := associated Y k hk _ _ h hf
  simp only [sum_neg_distrib,neg_mul] at ht
  rw [mass,Slice.ip,level,Slice.ev,Slice.ev,Slice.ev]
  unfold Slice.Ω
  have hp := posC hk
  field_simp
  linarith only [ht]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m q r k s : ℕ} {X Y T : Finset (Fin n)}
  {F K : Finset (Finset (Fin n))}

def price (F : Finset (Finset (Fin n))) (r m q : ℕ) :=
  score (seeds F r) r m q

def premium (F : Finset (Finset (Fin n))) (r m q : ℕ) (Y : Finset (Fin n)) :=
  price F r m q Y - level F r Y

lemma price_mean (F : Finset (Finset (Fin n))) (hr : r ≤ Y.card) (m q : ℕ) :
    (Slice.mk Y r).ev (price F r m q) = price F r m q Y := score_mean _ hr _ _

lemma premium_sum (F : Finset (Finset (Fin n))) (hm : r ≤ m)
    (q : ℕ) (X : Finset (Fin n)) :
    premium F r m q X =
      ∑ j ∈ (range (r+1)).erase 0, wt m q r j * level (seeds F r) (r-j) X := by
  unfold premium price score
  rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < r+1)),wt_zero hm,
      one_mul,Nat.sub_zero,seeds_top,add_sub_cancel_left]

lemma premium_right (hc : LeftClosed F) (hm : r ≤ m) (q k : ℕ) (Y : Finset (Fin n)) :
    Rightward Y k (fun T => premium F r m q (Y \ T)) := by
  intro T ht hT i hi j hj hij hin hjn
  dsimp only
  rw [premium_sum _ hm,premium_sum _ hm]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (complement_right (seeds_shift hc r) Y (r-b) k T ht hT i hi j hj hij hin hjn) (wt0 _ _ _ _)

lemma mean_restrict (h : k+r ≤ Y.card) (f : Test (Fin n)) :
    (Slice.mk Y k).ev (restrictMean Y r f) = (Slice.mk Y r).ev f := by
  have h1 := joint Y k r (fun _ => 1) f
  simp only [Slice.ip,one_mul] at h1
  rw [h1]
  refine Slice.ev_congr _ fun T ht => ?_
  change T ∈ Y.powersetCard r at ht
  rw [restrictMean,Slice.ev_const _ ?_,mul_one]
  change k ≤ (Y \ T).card
  rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2]
  omega

lemma premium_mean (h : k+r ≤ Y.card) (F : Finset (Finset (Fin n))) (m q : ℕ) :
    (Slice.mk Y k).ev (fun T => premium F r m q (Y \ T)) = premium F r m q Y := by
  unfold premium
  rw [Slice.ev_sub]
  have h1 : (Slice.mk Y k).ev (fun T => price F r m q (Y \ T)) =
      (Slice.mk Y k).ev (restrictMean Y r (price F r m q)) := by
    refine Slice.ev_congr _ fun T ht => ?_
    change T ∈ Y.powersetCard k at ht
    refine (price_mean _ ?_ _ _).symm
    rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2]
    omega
  rw [h1,mean_restrict h,price_mean _ (by omega)]
  exact congrArg (_ - ·) (mean_restrict h (hit F))

def unusual (Y : Finset (Fin n)) (F : Finset (Finset (Fin n))) (r s : ℕ) :=
  (seeds F r).filter fun T => (999:ℝ)/1000 ≤ s*(miss F r (Y \ T)-miss F r Y)

lemma unusual_mass (hr : r-1+r ≤ Y.card) (hc : LeftClosed F) (hm : r ≤ m) (s q : ℕ) :
    mass Y (r-1) (unusual Y F r s) (fun T => premium F r m q (Y \ T)) ≤
      level (unusual Y F r s) (r-1) Y * premium F r m q Y := by
  rw [← premium_mean hr]
  apply right_mass (by omega) (premium_right hc hm q _ _)
  intro T ht hT i hi j hj hij hin hjn hjK
  obtain ⟨hu,hv⟩ := mem_filter.mp hjK
  refine mem_filter.mpr ⟨seeds_shift hc r T i j hij hin hjn hu,hv.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub (sub_le_sub_left
    (complement_right hc Y r (r-1) T ht hT i hi j hj hij hin hjn) _) le_rfl) (by positivity)

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m q r s : ℕ} {Y : Finset (Fin n)}
  {F : Finset (Finset (Fin n))}

def Ordinary (Y : Finset (Fin n)) (F : Finset (Finset (Fin n))) (r s m q : ℕ) :=
  ∀ T ∈ Y.powersetCard (r-1), T ∈ seeds F r →
    (s:ℝ)*(miss F r (Y \ T)-miss F r Y) < 999/1000 →
    (s:ℝ)*price F r m q (Y \ T) ≤ (s:ℝ)-1

lemma charge_one {v : ℝ} (hv : 1 ≤ v) (hp : price F r m q Y ≤ v)
    (h : Ordinary Y F r s m q) {T : Finset (Fin n)} (ht : T ∈ Y.powersetCard (r-1)) :
    999/1000*hit (seeds F r) T ≤
      (s:ℝ)*(v*hit (seeds F r) T-hit (seeds F r) T*price F r m q (Y \ T)) +
      s*(hit (unusual Y F r s) T*premium F r m q (Y \ T) -
        premium F r m q Y * hit (unusual Y F r s) T) := by
  by_cases hT : T ∈ seeds F r
  · by_cases hb : T ∈ unusual Y F r s
    · have h1 := (mem_filter.mp hb).2
      simp only [hit,hT,hb,if_true,one_mul,mul_one,premium]
      unfold miss at h1
      linarith only [h1,mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) s)]
    · have hg : (s:ℝ)*(miss F r (Y \ T)-miss F r Y) < 999/1000 :=
        lt_of_not_ge fun hx => hb (mem_filter.mpr ⟨hT,hx⟩)
      simp only [hit,hT,hb,if_true,if_false,one_mul,mul_one,zero_mul,mul_zero,
        sub_zero,add_zero]
      linarith only [h T ht hT hg,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) s)]
  have hn : T ∉ unusual Y F r s := fun hh => hT (mem_filter.mp hh).1
  simp [hit,hT,hn]

lemma charge_all {v : ℝ} (hv : 1 ≤ v) (hp : price F r m q Y ≤ v)
    (h : Ordinary Y F r s m q) (hr : r-1+r ≤ Y.card) (hc : LeftClosed F) (hm : r ≤ m) :
    999/1000*level (seeds F r) (r-1) Y ≤
      (s:ℝ)*(v*level (seeds F r) (r-1) Y -
        (Slice.mk Y r).ip (price F r m q) (restrictMean Y (r-1) (hit (seeds F r)))) := by
  let K := seeds F r
  let B := unusual Y F r s
  let w := Slice.mk Y (r-1)
  have h1 := w.ev_mono fun _ ht => charge_one hv hp h ht
  rw [Slice.ev_mul,Slice.ev_add,Slice.ev_mul,Slice.ev_sub,Slice.ev_mul,Slice.ev_mul,
    Slice.ev_sub,Slice.ev_mul] at h1
  have hs := unusual_mass hr hc hm s q
  rw [mul_comm (level B _ _) _] at hs
  have hsmall : (s:ℝ) * (mass Y (r-1) B (fun T => premium F r m q (Y \ T)) -
      premium F r m q Y * level B (r-1) Y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hs)
  have he : (Slice.mk Y r).ip (price F r m q) (restrictMean Y (r-1) (hit K)) =
      mass Y (r-1) K (fun T => price F r m q (Y \ T)) := by
    rw [joint]
    refine Slice.ev_congr _ fun T ht => ?_
    change T ∈ Y.powersetCard (r-1) at ht
    have ht' : r ≤ (Y \ T).card := by
      rw [card_sdiff_of_subset (mem_powersetCard.mp ht).1,(mem_powersetCard.mp ht).2]
      omega
    rw [restrictMean,price_mean _ ht']
  rw [he]
  exact h1.trans (add_le_of_nonpos_right hsmall)

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m q r s : ℕ} {Y : Finset (Fin n)}
  {F : Finset (Finset (Fin n))} {c : ℝ}

lemma price_extra (hr : r ≤ Y.card) (F : Finset (Finset (Fin n))) (hm : r ≤ m)
    (hv : divC (m+q) m r ≤ 1+c) :
    price F r m q Y - level F r Y ≤ c*level (seeds F r) (r-1) Y := by
  have h := lower_layers hr F (wt m q r) (fun j _ => wt0 _ _ _ _)
  rw [wt_zero hm,one_mul,wt_sum,seeds_top] at h
  unfold price score
  linarith only [h,mul_le_mul_of_nonneg_right hv (level0 (seeds F r) Y (r-1))]

lemma price_le (hr : r ≤ Y.card) (F : Finset (Finset (Fin n))) (hv : divC (m+q) m r ≤ 1+c) :
    price F r m q Y ≤ 1+c := by
  unfold price score
  rw [← wt_sum] at hv
  refine le_trans (sum_le_sum ?_) hv
  intro j _
  exact mul_le_of_le_one_right (wt0 _ _ _ _) (level1 _ (by omega : r-j ≤ Y.card))

lemma price_square (hr : r ≤ Y.card) (F : Finset (Finset (Fin n))) (hm : r ≤ m)
    (hv : divC (m+q) m r ≤ 1+61/100) :
    let f := price F r m q Y
    (f-1)^2 ≤ 9821/10000*level (seeds F r) (r-1) Y + 1-f := by
  have h1 := price_le hr F hv
  have h2 := price_extra hr F hm hv
  have h3 := score_minor hm F q Y
  rw [seeds_top] at h3
  change 0 ≤ price F r m q Y-level F r Y at h3
  have h4 := level1 F hr
  have h5 : 0 ≤ price F r m q Y := le_trans (level0 _ _ _) (sub_nonneg.mp h3)
  dsimp only
  linarith only [mul_le_mul h1 h2 h3 (by norm_num),mul_le_mul_of_nonneg_left h4 h5]

lemma second (hr : r ≤ Y.card) (F : Finset (Finset (Fin n))) (hm : r ≤ m)
    (hv : divC (m+q) m r ≤ 1+61/100)
    (h : 1-price F r m q Y ≤ 1/10000*level (seeds F r) (r-1) Y) :
    (Slice.mk Y r).ev (fun E => (price F r m q E-1)^2) ≤
      983/1000*level (seeds F r) (r-1) Y := by
  let w := Slice.mk Y r
  have h2 := w.ev_mono fun E hE =>
    price_square (by rw [(w.mem_Ω.mp hE).2] : r ≤ E.card) F hm hv
  rw [Slice.ev_sub,Slice.ev_add,Slice.ev_mul,Slice.ev_const w hr] at h2
  have h3 := level_mean (seeds F r) (Nat.sub_le r 1) hr
  change w.ev _ = _ at h3
  rw [h3] at h2
  have h4 : w.ev (price F r m q) = price F r m q Y := price_mean _ hr _ _
  rw [h4] at h2
  change w.ev _ ≤ _
  linarith only [h2,h,level0 (seeds F r) Y (r-1)]

lemma monotone_tilt (hr : 1 ≤ r) (hs : 2 ≤ s) (hm : m+1 = r*(s+1)) (hq : q ≤ s)
    (F : Finset (Finset (Fin n))) (Y : Finset (Fin n)) :
    divC (m-r+1+(q-2)) (m-r+1) r ≤ divC (m+q) m r ∧
    price F r (m-r+1) (q-2) Y ≤ price F r m q Y := by
  have hw := fun j hj => wt_compare hr hs hm hq (Nat.le_of_lt_succ (mem_range.mp hj : j < r+1))
  constructor
  · rw [← wt_sum,← wt_sum]
    exact sum_le_sum hw
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hw j hj) (level0 _ _ _)

lemma cost (hr : 2 ≤ r) (hs : 4 ≤ s) (hm : m+1 = r*(s+1))
    (hY : Y.card = m) (hql : 2 ≤ q) (hq : q ≤ s)
    (hv : divC (m+q) m r ≤ 1+61/100) (F : Finset (Finset (Fin n))) :
    (s:ℝ)*(price F r m q Y-price F r (m-r+1) (q-2) Y) ≤
      4*level (seeds F r) (r-1) Y := by
  have hh : 2*r ≤ m := by
    have := Nat.mul_le_mul_left r hs
    rw [Nat.mul_succ] at hm
    omega
  have h1 := tilt_loss (by omega : r ≤ Y.card) F (by omega : r ≤ m) (by omega : r ≤ m-r+1)
    (fun j h => wt_compare (by omega) (by omega) hm hq h)
  refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) s)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (volume_loss hr hs hm hql hv) (level0 _ _ _)

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m q r s : ℕ} {Y : Finset (Fin n)}
  {F : Finset (Finset (Fin n))}

lemma reject {x v d e u : ℝ} (hx : 0 < x) (hx' : x ≤ 1/1000)
    (hc : d*(v-e) ≤ 4*x) (ha : 999/1000*x ≤ d*(v*x-u))
    (hb : 2*d*(x*e-u) ≤ 983/1000*x + 10001/10000*(x-x^2)) : False := by
  linarith only [hx,mul_le_mul_of_nonneg_left hx' hx.le,mul_le_mul_of_nonneg_right hc hx.le,ha,hb]

lemma no_large (hr : 3 ≤ r) (hs : 10^50 ≤ s) (hm : m+1 = r*(s+1))
    (hY : Y.card = m) (hql : 2 ≤ q) (hq : q ≤ s) (hn : Y.card < n)
    (hc : LeftClosed F) (hf : ¬ F.HasHypergraphMatching (s+1))
    (hy : miss F r Y ≤ 1/10^60)
    (hv : divC (m+q) m r ≤ 1+61/100) (hb : 1 < price F r m q Y)
    (ho : Ordinary Y F r s (m-r+1) (q-2)) : False := by
  let K := seeds F r
  let x := level K (r-1) Y
  let w := Slice.mk Y r
  let f := price F r (m-r+1) (q-2)
  let g := restrictMean Y (r-1) (hit K)
  have hcore : Y.card+1 = r*(s+1) := by omega
  have h2 : 2*r ≤ m := by
    have := Nat.mul_le_mul_left r hs
    rw [Nat.mul_succ] at hm
    omega
  have hfit : r ≤ Y.card := by omega
  have hx : 0 < x := by
    have h1 := price_extra hfit F (by omega : r ≤ m) hv
    change _ ≤ 61/100*x at h1
    linarith only [h1,hb,level1 F hfit]
  have hx' : x ≤ 1/1000 := tiny (by omega) hs hcore hn hc hf hy
  have hcost := cost (by omega) (by omega) hm hY hql hq hv F
  have h1 : 1-price F r (m-r+1) (q-2) Y ≤ 1/10000*x := by
    have hs' : (10:ℝ)^50 ≤ s := by exact_mod_cast hs
    change _ ≤ 4*x at hcost
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < s) : 0 < (s:ℝ))
    linarith only [hcost,mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_right hs' hx.le,hx]
  obtain ⟨hd,hp⟩ := monotone_tilt (by omega) (by omega) hm hq F Y
  have hsq := second hfit F (by omega) (hd.trans hv) h1
  have hcharge := charge_all hb.le hp ho (by omega) hc (by omega)
  have hg : w.ev g = x := joint_mean (by omega) K
  have hh := between w f g 1 s x 1 hfit hg
  rw [one_pow,one_mul,mul_one] at hh
  have hvar := variance (by omega : 2 ≤ r) (by omega) hcore K
  have hm' : w.ev f = price F r (m-r+1) (q-2) Y := price_mean _ hfit _ _
  rw [hm'] at hh
  exact reject hx hx' hcost hcharge (hh.trans (add_le_add hsq hvar))

theorem dense_obstruction (hr : 3 ≤ r) (hs : 4 ≤ s) (hm : m+1 = r*(s+1))
    (hY : Y.card = m) (hn : m+q = n) (hql : 2 ≤ q) (hq : 2*q ≤ s)
    (hd : n.choose r - (n-s).choose r ≤ m.choose r)
    (hc : LeftClosed F) (hf : ¬ F.HasHypergraphMatching (s+1))
    (hy : miss F r Y ≤ 1/10^60) (hb : 1 < price F r m q Y) :
    10^50 ≤ s ∧ ¬ Ordinary Y F r s (m-r+1) (q-2) := by
  have hh := Nat.mul_le_mul_left r hs
  have hfit : r ≤ Y.card := by rw [Nat.mul_succ] at hm; omega
  have h0 : Y.card+1 = r*(s+1) := by omega
  have hv := clique_volume hr hs hm (rfl : m+q=m+q) hq (by rwa [hn])
  have h1 := price_extra hfit F (by omega) hv.1
  have ht := large_s hr hs h0 (by omega) hf hy (by unfold miss;linarith only [h1,hb])
  exact ⟨ht,no_large hr ht hm hY hql (by omega) (by omega) hc hf hy (hv.2 (by omega)) hb⟩

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n m q r s : ℕ} {X Y Z T : Finset (Fin n)}
  {F : Finset (Finset (Fin n))}

def Stable (r s : ℕ) :=
  ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)), ∀ X Y : Finset (Fin n), Y ⊆ X →
    Y.card+1 = r*(s+1) → 2*(X.card-Y.card) ≤ s →
    X.card.choose r - (X.card-s).choose r ≤ Y.card.choose r →
    ¬ (layerFamily X r F).HasHypergraphMatching (s+1) →
    miss F r Y ≤ 1/10^60 → (layerFamily X r F).card ≤ Y.card.choose r

lemma keep_bound {y w u z d : ℝ} (hd : 10^50 ≤ d) (hy : y ≤ 1/10^60)
    (hg : d*(w-y) < 999/1000)
    (hz : z ≤ 10^24*w) (hu : (d-1)*u = d*w-1+z) : u ≤ y := by
  have hw : w ≤ 1/10^49 := by
    by_contra! hw'
    have h1 : 1/10^50 < w-y := by linarith only [hw',hy]
    have := mul_le_mul hd h1.le (by linarith only [h1]) (by linarith only [hd])
    linarith only [this,hg]
  apply le_of_mul_le_mul_left _ (by linarith only [hd] : 0 < d-1)
  linarith only [hu,hz,hg,hw,hy]

lemma keep_core (hr : 3 ≤ r) (hs : 10^50 ≤ s) (h : Y.card+1 = r*(s+1))
    (hn : Y.card < n) (hc : LeftClosed F) (hf : ¬ F.HasHypergraphMatching (s+1))
    (hy : miss F r Y ≤ 1/10^60) (ht : T ∈ Y.powersetCard (r-1)) (hT : T ∈ seeds F r)
    (hg : (s:ℝ)*(miss F r (Y \ T)-miss F r Y) < 999/1000) :
    ∃ v ∈ Y \ T, miss F r ((Y \ T).erase v) ≤ 1/10^60 := by
  have he := rest_card (by omega) h ht
  have ht' := perfect_link (by omega) (by omega) he hc (omitted_label (by omega) hn hf ht hT)
  have hp : 0 < (Y \ T).card := he.symm ▸ Nat.mul_pos (by omega) (by omega)
  obtain ⟨v,hv,hmax⟩ := exists_max_image (Y \ T) id (card_pos.mp hp)
  refine ⟨v,hv,le_trans (keep_bound ?_ hy hg (ht' v hv hmax)
      (perfect_split hv (by omega) (by omega) he F)) hy⟩
  exact_mod_cast hs

lemma restricted (hr : 3 ≤ r) (hs : 10^50 ≤ s) (h : Y.card+1 = r*(s+1))
    (hn : Y.card+q = n) (hql : 2 ≤ q) (hq : 2*q ≤ s)
    (hd : n.choose r - (n-s).choose r ≤ Y.card.choose r)
    (hc : LeftClosed F) (hf : ¬ F.HasHypergraphMatching (s+1))
    (hy : miss F r Y ≤ 1/10^60) (hu : ∀ i ∈ Yᶜ, Exchange F i) (hF : uniformAt F r)
    (ih : Stable r (s-1)) : Ordinary Y F r s (Y.card-r+1) (q-2) := by
  intro T ht hT hg
  obtain ⟨v,hv,hgood⟩ := keep_core hr hs h (by omega) hc hf hy ht hT hg
  have hq' : (Yᶜ).card = q := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨D,hD⟩ := powersetCard_nonempty.mpr (by omega : 2 ≤ (Yᶜ).card)
  obtain ⟨hd',hc'⟩ := mem_powersetCard.mp hD
  obtain ⟨hW,hw⟩ := contains_sparse (by omega) ht hT hd' hc'
  have hn' : ((univ : Finset (Fin n)) \ (T ∪ D)).card = n-r-1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hW,Nat.sub_sub]
  have he : (Y \ T).card = r*s := rest_card (by omega) h ht
  have hp := Nat.mul_le_mul_left r hs
  have he' : (Y \ T).card = Y.card-r+1 := by rw [Nat.mul_succ] at h;omega
  have hsub : (Y \ T).erase v ⊆ univ \ (T ∪ D) := by
    rw [← complement_host (mem_powersetCard.mp ht).1 hd']
    exact (erase_subset _ _).trans subset_union_left
  have hnew : ((Y \ T).erase v).card = Y.card-r := by
    rw [card_erase_of_mem hv,he',Nat.add_sub_cancel]
  have hf' := outside_free (by omega) (by omega) hF hf hw
  have hl := ih _ F _ _ hsub (by
    rw [hnew,Nat.sub_add_cancel (by omega : 1 ≤ s)]; omega) (by
    rw [hn',hnew];omega) (by
    rw [hn',hnew]
    exact inherit_clique (by omega) (by omega) h hn hql (by omega) hd) hf' hgood
  rw [hnew] at hl
  have hcount := score_count hu (sdiff_subset (s:=Y) (t:=T))
    (disjoint_compl_left.mono_left (sdiff_subset (s:=Yᶜ) (t:=D))) (by omega : r ≤ (Y \ T).card)
  have hh : (Yᶜ \ D).card = q-2 := by rw [card_sdiff_of_subset hd',hq',hc']
  rw [he',hh,complement_host (mem_powersetCard.mp ht).1 hd'] at hcount
  have h1 : price F r (Y.card-r+1) (q-2) (Y \ T) ≤ 1-1/(s:ℝ) := by
    rw [price,hcount,← one_down (by omega) (by omega) h]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)
  have hsp : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  refine (mul_le_mul_of_nonneg_left h1 hsp.le).trans ?_
  rw [mul_sub,mul_one,mul_one_div,div_self hsp.ne']

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

open UV FinsetFamily OMA.R_Erdos1020_erdos_1020_R2
variable {n r s : ℕ} {S : Finset (Fin n)} {F : Finset (Finset (Fin n))}

def inside (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) := F.filter (· ⊆ S)

lemma as_layer (hu : uniformAt F r) (S : Finset (Fin n)) :
    inside F S = layerFamily S r F := by
  ext E
  rw [inside,mem_filter,mem_layer]
  exact ⟨fun h => ⟨h.2,hu E h.1,h.1⟩,fun h => ⟨h.2.2,h.1⟩⟩

lemma inside_shift (hS : ∀ i ∈ S, ∀ j ∉ S, i < j) {i j : Fin n} (hij : i < j)
    (F : Finset (Finset (Fin n))) :
    (inside F S).card ≤ (inside (𝓒 {i} {j} F) S).card := by
  have hsub : 𝓒 {i} {j} (inside F S) ⊆ inside (𝓒 {i} {j} F) S := by
    intro E hE
    rcases mem_compression.mp hE with ⟨he,hc⟩|⟨_,D,hD,rfl⟩
    · obtain ⟨hf,hh⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_compression.mpr (Or.inl ⟨hf,(mem_filter.mp hc).1⟩),hh⟩
    obtain ⟨hf,hh⟩ := mem_filter.mp hD
    refine mem_filter.mpr ⟨compress_mem_compression hf,?_⟩
    unfold compress
    split
    · rename_i hd
      have hj : j ∈ D := by
        simp only [singleton_subset_iff] at hd
        tauto
      have hi : i ∈ S := by
        by_contra hi'
        exact (hS j (hh hj) i hi').not_ge hij.le
      exact sdiff_subset.trans (union_subset hh (singleton_subset_iff.mpr hi))
    exact hh
  simpa only [card_compression] using card_le_card hsub

/-- Refined form of OMA R2's Shifting.exists_shifted_aux. -/
lemma shift_inside (hS : ∀ i ∈ S, ∀ j ∉ S, i < j)
    (r k : ℕ) (F : Finset (Finset (Fin n))) (hu : ∀ e ∈ F, e.card = r)
    (hf : ¬ F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ LeftClosed G ∧
      (inside F S).card ≤ (inside G S).card := by
  generalize hw : ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) = w
  induction w using Nat.strong_induction_on generalizing F with
  | h w ih =>
    by_cases hs : ∀ i j : Fin n, i < j → 𝓒 {i} {j} F = F
    · refine ⟨F,rfl,hu,hf,?_,le_rfl⟩
      intro T i j hij hi hj h
      have hh := Shifting.shifted_mem F hs (insert j T) h i j hij
        (by simp [hij.ne,hi]) (mem_insert_self _ _)
      have eq : (insert j T ∪ {i}) \ {j} = insert i T := by
        ext x
        by_cases he : x = j
        · subst x
          simp [hij.ne',hj]
        · simp [he]
      rwa [eq] at hh
    push Not at hs
    obtain ⟨i,j,hij,hne⟩ := hs
    have hlt := Shifting.weight_lt i j hij F hne
    have hun : ∀ e ∈ 𝓒 {i} {j} F, e.card = r := by
      have hsz : (F : Set (Finset (Fin n))).Sized r := fun e he => hu e he
      have := hsz.uvCompression (u := {i}) (v := {j}) (by simp)
      exact fun e he => this he
    obtain ⟨G,hc,hg,hn,hl,he⟩ := ih _ (hw ▸ hlt) (𝓒 {i} {j} F) hun
      (Shifting.nomatch_compression i j hij.ne F k hf) rfl
    exact ⟨G,by rwa [card_compression] at hc,hg,hn,hl,(inside_shift hS hij F).trans he⟩

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

open OMA.R_Erdos1020_erdos_1020_R2
variable {n r s : ℕ} {X Y : Finset (Fin n)} {F : Finset (Finset (Fin n))}

lemma labeled_copy (h : Y ⊆ X) {B : Finset (Fin X.card)} (hc : B.card = Y.card) :
    ∃ e : Fin X.card ↪ Fin n, univ.map e = X ∧ B.map e = Y := by
  let e : Fin X.card ↪ Fin n :=
    X.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ X))
  have he : univ.map e = X := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact (X.equivFin.symm j).property
    · intro hi
      refine ⟨X.equivFin ⟨i,hi⟩, mem_univ _, ?_⟩
      change (X.equivFin.symm (X.equivFin ⟨i,hi⟩)).val = i
      rw [Equiv.symm_apply_apply]
  let Z := univ.filter fun x => e x ∈ Y
  have hz : Z.map e = Y := by
    let P : Fin n → Prop := fun x => x ∈ Y
    let _ : DecidablePred P := fun x => inferInstanceAs (Decidable (x ∈ Y))
    change (univ.filter (P ∘ e)).map e = Y
    rw [← filter_map,he]
    ext i
    exact mem_filter.trans ⟨fun hx => hx.2, fun hx => ⟨h hx,hx⟩⟩
  have hcard := congrArg Finset.card hz
  rw [card_map] at hcard
  obtain ⟨σ,hσ⟩ := D_exists_perm B Z (hc.trans hcard.symm)
  exact ⟨σ.toEmbedding.trans e,by rw [← map_map,map_univ_equiv,he],by rw [← map_map,hσ,hz]⟩

lemma copy_core (h : Y ⊆ X) {B : Finset (Fin X.card)} (hc : B.card = Y.card)
    (hf : ¬ (layerFamily X r F).HasHypergraphMatching (s+1)) :
    ∃ G : Finset (Finset (Fin X.card)), uniformAt G r ∧ ¬ G.HasHypergraphMatching (s+1) ∧
      G.card = (layerFamily X r F).card ∧ miss G r B = miss F r Y := by
  obtain ⟨e,he,hB⟩ := labeled_copy h hc
  let G := (univ.powersetCard r).filter (fun T => T.map e ∈ F)
  have heq : layerFamily X r F = G.map (mapEmbedding e).toEmbedding := by
    unfold layerFamily
    conv => lhs; arg 2; rw [← he]
    rw [powersetCard_map,filter_map]
    rfl
  have hcore : layerFamily Y r F = (layerFamily B r G).map (mapEmbedding e).toEmbedding := by
    have hG : layerFamily B r G = (B.powersetCard r).filter (fun T => T.map e ∈ F) := by
      ext T
      simp only [layerFamily,mem_filter,G]
      exact ⟨fun ht => ⟨ht.1,ht.2.2⟩,fun ht =>
        ⟨ht.1,powersetCard_mono (subset_univ B) ht.1,ht.2⟩⟩
    rw [hG,← hB,layerFamily,powersetCard_map,filter_map]
    rfl
  refine ⟨G, fun A hA => (mem_powersetCard.mp (mem_filter.mp hA).1).2, ?_, ?_, ?_⟩
  · rintro ⟨M,hM,hc',hpair⟩
    apply hf
    rw [heq]
    refine ⟨M.map (mapEmbedding e).toEmbedding, map_subset_map.mpr hM,
      by rw [card_map,hc'], ?_⟩
    intro A hA D hD hab
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_map.mp hD
    exact (disjoint_map e).mpr (hpair hU hV (fun eq => hab (by rw [eq])))
  · rw [heq,card_map]
  rw [miss,miss,level_eq,level_eq,hcore,card_map,hc]

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

open OMA.R_Erdos1020_erdos_1020_R2
variable {n r s : ℕ} {S : Finset (Fin n)} {F G : Finset (Finset (Fin n))}

structure LocalMax (n r s : ℕ) (G : Finset (Finset (Fin n))) : Prop where
  uniform : ∀ E ∈ G, E.card = r
  free : ¬ G.HasHypergraphMatching (s+1)
  maximum : ∀ H : Finset (Finset (Fin n)), (∀ E ∈ H, E.card = r) →
    ¬ H.HasHypergraphMatching (s+1) → G ⊆ H → H.card ≤ G.card
  shift : LeftClosed G

lemma miss_inside (hF : uniformAt F r) (hG : uniformAt G r)
    (h : (inside F S).card ≤ (inside G S).card) : miss G r S ≤ miss F r S := by
  rw [miss,miss,level_eq,level_eq,← as_layer hF,← as_layer hG]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _

lemma saturated (hS : ∀ i ∈ S, ∀ j ∉ S, i < j) (hu : uniformAt F r)
    (hf : ¬ F.HasHypergraphMatching (s+1)) :
    ∃ G, LocalMax n r s G ∧ F.card ≤ G.card ∧ miss G r S ≤ miss F r S := by
  classical
  let C := (univ : Finset (Finset (Finset (Fin n)))).filter fun H =>
    uniformAt H r ∧ ¬ H.HasHypergraphMatching (s+1) ∧
      (inside F S).card ≤ (inside H S).card
  have hFC : F ∈ C := mem_filter.mpr ⟨mem_univ _,hu,hf,le_rfl⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image C card ⟨F,hFC⟩
  obtain ⟨_,hU,hfree,hcount⟩ := mem_filter.mp hH
  obtain ⟨G,hc,hg,hgf,hs,hins⟩ := shift_inside hS r (s+1) H hU hfree
  have hi := hcount.trans hins
  refine ⟨G, ⟨hg,hgf,?_,hs⟩,hc.symm ▸ hmax F hFC,miss_inside hu hg hi⟩
  intro K hk hnk hGK
  rw [hc]
  exact hmax K (mem_filter.mpr ⟨mem_univ _,hk,hnk,
    hi.trans (card_le_card (filter_subset_filter _ hGK))⟩)

lemma LocalMax.blocker (h : LocalMax n r s G) (A : Finset (Fin n)) (ha : A.card = r)
    (hA : A ∉ G) :
    ∃ M ⊆ G, M.card = s ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ E ∈ M, Disjoint A E := by
  have hm : (insert A G).HasHypergraphMatching (s+1) := by
    by_contra hf
    have hh := h.maximum (insert A G) (by
      intro E hE
      rcases mem_insert.mp hE with rfl|hE
      · exact ha
      · exact h.uniform _ hE) hf (subset_insert _ _)
    rw [card_insert_of_notMem hA] at hh
    omega
  obtain ⟨M,hM,hc,hd⟩ := hm
  have hAM : A ∈ M := by
    by_contra hn
    apply h.free
    refine ⟨M, ?_,hc,hd⟩
    intro E he
    exact (mem_insert.mp (hM he)).resolve_left fun eq => hn (eq ▸ he)
  refine ⟨M.erase A, ?_, by rw [card_erase_of_mem hAM,hc]; omega, ?_, ?_⟩
  · intro E hE
    exact (mem_insert.mp (hM (mem_of_mem_erase hE))).resolve_left (mem_erase.mp hE).1
  · intro E he B hb
    exact hd (mem_of_mem_erase he) (mem_of_mem_erase hb)
  · intro E he
    exact hd hAM (mem_of_mem_erase he) (mem_erase.mp he).1.symm

/-- Edges containing a tail label can use any other label instead. -/
theorem LocalMax.exchange (h : LocalMax n r s G) (hr : 1 ≤ r)
    (T : Finset (Fin n)) (ht : T.card + 1 = r) (i j : Fin n) (hi : i ∉ T) (hj : j ∉ T)
    (hlate : r*(s+1)-1 ≤ j.val) (hT : insert j T ∈ G) : insert i T ∈ G := by
  by_contra hn
  obtain ⟨M,hM,hc,hpair,hd⟩ := h.blocker (insert i T) (by rw [card_insert_of_notMem hi,ht]) hn
  let U := M.biUnion id ∪ T
  have hu : U.card ≤ s*r + T.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    calc
      (M.biUnion id).card ≤ ∑ E ∈ M, E.card := card_biUnion_le
      _ = ∑ _ ∈ M, r := sum_congr rfl fun E he => h.uniform E (hM he)
      _ = s*r := by rw [sum_const,hc,smul_eq_mul]
  have hroom : U.card < ((univ : Finset (Fin n)).filter (fun x => x.val < j.val+1)).card := by
    rw [Shifting.card_lt _ (by omega)]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm r s] at hlate
    omega
  obtain ⟨x,hx,hxU⟩ := exists_mem_notMem_of_card_lt_card hroom
  have hxT : x ∉ T := fun hh => hxU (mem_union_right _ hh)
  have he : insert x T ∈ G := by
    have hle : x ≤ j := Nat.le_of_lt_succ (mem_filter.mp hx).2
    rcases hle.eq_or_lt with h'|h'
    · rwa [h']
    exact h.shift T x j h' hxT hj hT
  apply h.free
  apply extend_edges he (by exact ⟨x,mem_insert_self _ _⟩) hM hc hpair
  intro E hE
  rw [disjoint_insert_left]
  refine ⟨fun hxe => hxU (mem_union_left _ (mem_biUnion.mpr ⟨E,hE,hxe⟩)), ?_⟩
  exact (hd E hE).mono_left (subset_insert _ _)

theorem LocalMax.terminal (h : LocalMax n r s G) (hr : 1 ≤ r) :
    ∀ i ∈ (initial n r s)ᶜ, Exchange G i := by
  intro i hi T j hj hiT ht
  have hd : r*(s+1)-1 ≤ i.val := le_of_not_gt fun h0 =>
    mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h0⟩)
  have he := h.uniform _ ht
  rw [card_insert_of_notMem hiT] at he
  exact h.exchange hr T he j i hj hiT hd ht

end
end Erdos1020.NearClique

namespace Erdos1020.NearClique
open Finset
open Erdos1020.Packing Erdos1020.Cross Erdos1020.Noise Erdos1020.Uniform
open OMA.R_Erdos1020_erdos_1020_R2.Shifting
noncomputable section

variable {n r s : ℕ} {F : Finset (Finset (Fin n))} {X Y : Finset (Fin n)}

lemma small_tail (hr : 3 ≤ r) (h : Y.card+1 = r*(s+1))
    (hXY : Y ⊆ X) (hq : X.card-Y.card ≤ 1)
    (hf : ¬ (layerFamily X r F).HasHypergraphMatching (s+1)) :
    (layerFamily X r F).card ≤ Y.card.choose r := by
  obtain ⟨G,hu,hg,hc⟩ := fin_copy X F r (s+1) hf
  have hu' := OMA.R_Erdos1020_erdos_1020_R2.le_f (r := r) G
    (fun E hE => mem_powersetCard.mpr ⟨subset_univ _,hu E hE⟩) hg
  have hh := card_le_card hXY
  have hm := OMA.R_Erdos1020_erdos_1020_R2.monotone_ground X.card (r*(s+1)) r (s+1) (by omega)
  have hp := OMA.R_Erdos1020_erdos_1020_R2.perfect_upper r (s+1) (by omega) (by omega)
  rw [hc] at hu'
  rw [show Y.card = r*(s+1)-1 by omega]
  exact hu'.trans (hm.trans hp)

theorem stable (r : ℕ) (hr : 3 ≤ r) (s : ℕ) : Stable r s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n F X Y hXY h hq hd hf hy
    by_cases hsmall : X.card-Y.card ≤ 1
    · exact small_tail hr h hXY hsmall hf
    have hs : 4 ≤ s := by omega
    have hYX := card_le_card hXY
    let B := initial X.card r s
    have hb : B.card = Y.card := by
      have he : core r s = Y.card := by unfold core; omega
      unfold B initial
      rw [card_lt (core r s) (by omega),he]
    have hinit : ∀ i ∈ B, ∀ j ∉ B, i < j := by
      intro i hi j hj
      have h0 := (mem_filter.mp hi).2
      have h1 : core r s ≤ j.val := le_of_not_gt fun hh =>
        hj (mem_filter.mpr ⟨mem_univ _,hh⟩)
      exact show i.val < j.val from lt_of_lt_of_le h0 h1
    obtain ⟨G,hG,hg,hc,he⟩ := copy_core hXY hb hf
    obtain ⟨H,hH,hmax,hh⟩ := saturated hinit hG hg
    have hdense : miss H r B ≤ 1/10^60 := hh.trans (he.le.trans hy)
    have ht := hH.terminal (by omega : 1 ≤ r)
    have huni : uniformAt H r := hH.uniform
    have hfit : r ≤ B.card := by
      have := Nat.mul_le_mul_left r hs
      rw [Nat.mul_succ] at h
      omega
    by_contra! hbad
    let q := X.card-Y.card
    have htq : (Bᶜ).card = q := by rw [card_compl,Fintype.card_fin,hb]
    have hhi : 1 < price H r Y.card q B := by
      have ht' := total_score ht hfit huni
      change score _ _ B.card (Bᶜ).card B = _ at ht'
      rw [htq,hb] at ht'
      rw [price,ht',one_lt_div (posC (by omega : r ≤ Y.card)),Nat.cast_lt]
      omega
    have hn : Y.card+q=X.card := Nat.add_sub_of_le hYX
    have hl : 2 ≤ q := by unfold q;omega
    obtain ⟨hlarge,hno⟩ := dense_obstruction hr hs h hb hn hl hq hd
      hH.shift hH.free hdense hhi
    rw [← hb] at hno
    exact hno (restricted hr hlarge (by omega) (by omega) hl hq (by rwa [hb])
      hH.shift hH.free hdense ht huni (ih (s-1) (by omega)))

/-- One absolute tolerance, independent of rank, matching size and host. -/
theorem clique_stability (hr : 3 ≤ r) (hm : Y.card+1 = r*(s+1))
    (hq : 2*(n-Y.card) ≤ s)
    (hd : n.choose r-(n-s).choose r ≤ Y.card.choose r)
    (hu : ∀ E ∈ F, E.card = r) (hf : ¬ F.HasHypergraphMatching (s+1))
    (hclose : 10^60*(Y.card.choose r - (F.filter (· ⊆ Y)).card) ≤ Y.card.choose r) :
    F.card ≤ Y.card.choose r := by
  by_cases h0 : s = 0
  · by_contra! hb
    obtain ⟨E,he⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hb)
    exact hf ⟨{E},singleton_subset_iff.mpr he,by simp [h0],by simp⟩
  have hr' : r ≤ Y.card := by
    have h1 := Nat.le_mul_of_pos_right r (by omega : 0 < s)
    rw [Nat.mul_succ] at hm
    omega
  have hin : inside F Y = layerFamily Y r F := as_layer hu _
  change 10^60*(Y.card.choose r - (inside F Y).card) ≤ _ at hclose
  rw [hin] at hclose
  have hh : ((10:ℝ)^60)*((Y.card.choose r:ℝ)-(layerFamily Y r F).card) ≤ Y.card.choose r := by
    have hl : (layerFamily Y r F).card ≤ Y.card.choose r :=
      (card_filter_le _ _).trans_eq (card_powersetCard _ _)
    rw [← Nat.cast_sub hl]
    exact_mod_cast hclose
  have hy : miss F r Y ≤ 1/10^60 := by
    rw [miss,level_eq]
    have hp := posC hr'
    field_simp
    linarith only [hh]
  have hall : layerFamily univ r F = F := Erdos1020.Caps.layer_filter hu
  have h := stable r hr s n F univ Y (subset_univ _) hm (by simpa only [card_univ,Fintype.card_fin] using hq)
    (by simpa only [card_univ,Fintype.card_fin] using hd) (by rwa [hall]) hy
  rwa [hall] at h

end
end Erdos1020.NearClique

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R2_H1_R2.H1 := by
  intro r s n hr G hu hf Y hm hq hd hclose
  exact Erdos1020.NearClique.clique_stability hr hm hq hd hu hf hclose
