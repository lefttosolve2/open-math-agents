import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2
-- Credit: @jktcv2kz4f-cyber

/-!
# Gowers U^(k-1) prime-cyclic reduction for polylogarithmic k-AP density bounds (k >= 5)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R1

open Erdos142 Filter Real
open scoped Topology

/-- General Gowers `U^s` generalized von Neumann inequality on `ZMod p`. -/
def H1 : Prop :=
  ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
    ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
    ∀ (f : Fin (s + 1) → ZMod p → ℝ),
      (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0)

/-- For every k >= 5, every subset of `ZMod p` of density at least `1 / (4 * (⌈log p⌉₊ + 1)^4)`
whose balanced function has large Gowers `U^(k-1)` cube sum contains a nontrivial k-AP in `ZMod p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ S : Finset (ZMod p),
      let α : ℝ := (S.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
      (p : ℝ) / (4 * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) ≤ (S.card : ℝ) →
      (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
          ∏ ω : Fin (k - 1) → Bool,
            f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) →
      ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

lemma eliminate_descent {X : Type} (p : X → ℝ) (P : X → Prop)
    (hp : ∀ x, 0 ≤ p x)
    (decrease : ∀ x, P x → ∃ y, P y ∧ p y + 1 ≤ p x) :
    ∀ x, ¬ P x := by
  suffices H : ∀ n : ℕ, ∀ x, P x → ⌊p x⌋₊ = n → False from
    fun x hx ↦ H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx he
    obtain ⟨y, hy, hdrop⟩ := decrease x hx
    have hlt : ⌊p y⌋₊ < ⌊p x⌋₊ := (Nat.floor_lt (hp y)).mpr (by
      linarith [Nat.lt_floor_add_one (p x)])
    exact ih _ (by simpa only [he] using hlt) y hy rfl

lemma progression_preimage_free {k a q M : ℕ} {S : Finset ℕ}
    (hk : 4 ≤ k) (hq : 0 < q)
    (hfree : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S) :
    ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S) := by
  rintro ⟨b, d, hd, hmem⟩
  apply hfree
  have hb1 : 1 ≤ b := by simpa using (Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem 0 (by omega))).1).1
  refine ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi ↦ ?_⟩
  have hmi := (Finset.mem_filter.mp (hmem i hi)).2
  have heq : a + (b + i * d - 1) * q = a + (b - 1) * q + i * (d * q) := by
    have : b + i * d - 1 = (b - 1) + i * d := by omega
    rw [this]; ring
  simpa only [heq] using hmi

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h

lemma nat_lt_of_loglog_lt {M N : ℕ} (hM : 3 ≤ M) (hN : 2 ≤ N)
    (h : Real.log (Real.log (M : ℝ)) < Real.log (Real.log (N : ℝ))) : M < N := by
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogM : 1 < Real.log (M : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hM3)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hloglt : Real.log (M : ℝ) < Real.log (N : ℝ) :=
    (Real.log_lt_log_iff (by linarith) hlogN).mp h
  have hlt : (M : ℝ) < (N : ℝ) :=
    (Real.log_lt_log_iff (by linarith) (by linarith)).mp hloglt
  exact_mod_cast hlt

lemma lift_zmod_ap {k N p : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N)
    (hmod : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ S.image (Nat.cast : ℕ → ZMod p)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  classical
  obtain ⟨a, d, hd, hAP⟩ := hmod
  have hmem : ∀ i : ℕ, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hAP i hi)
    exact ⟨x, hx, he⟩
  choose! x hxS hxmod using hmem
  have hxbd : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have h0 := hxmod 0 (by omega)
    have h1 := hxmod 1 (by omega)
    rw [heq] at h0
    have : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
    exact hd (by linear_combination -this)
  have hmid : ∀ i, i + 2 < k → 2 * x (i + 1) = x i + x (i + 2) := by
    intro i hi
    have h0 := hxmod i (by omega)
    have h1 := hxmod (i + 1) (by omega)
    have h2 := hxmod (i + 2) hi
    have hcong : ((2 * x (i + 1) : ℕ) : ZMod p) = ((x i + x (i + 2) : ℕ) : ZMod p) := by
      push_cast
      rw [h0, h1, h2]
      push_cast
      ring
    have hmod' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcong
    have b0 := hxbd i (by omega)
    have b1 := hxbd (i + 1) (by omega)
    have b2 := hxbd (i + 2) hi
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
    exact hmod'
  rcases lt_or_gt_of_ne hx01 with hlt | hgt
  · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j = x 0 + j * (x 1 - x 0) by
      rw [← hform i hi]; exact hxS i hi
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 1 - x 0) = m * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
        have : (m + 1) * (x 1 - x 0) = m * (x 1 - x 0) + (x 1 - x 0) := by ring
        omega
  · refine ⟨x (k - 1), x 0 - x 1, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j + j * (x 0 - x 1) = x 0 by
      have h1 := hform (k - 1 - i) (by omega)
      have h2 := hform (k - 1) (by omega)
      have heq : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
        have hmul : (k - 1 - i) * (x 0 - x 1) + i * (x 0 - x 1) = (k - 1) * (x 0 - x 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [heq]; exact hxS (k - 1 - i) (by omega)
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 0 - x 1) = m * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
        have : (m + 1) * (x 0 - x 1) = m * (x 0 - x 1) + (x 0 - x 1) := by ring
        omega

lemma embed_card_eq {N p : ℕ} (hp : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (Nat.cast : ℕ → ZMod p)).card = S.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hxN : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hx)).2 (by omega)
  have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hy)).2 (by omega)
  have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
  rw [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hmod
  exact hmod

lemma prod_sub_prod_eq_sum : ∀ (k : ℕ) (u v : Fin k → ℝ),
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
    ∑ m : Fin k, ∏ i : Fin k,
      if i < m then v i else if i = m then u i - v i else u i := by
  intro k
  induction k with
  | zero => intro u v; simp
  | succ k ih =>
    intro u v
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin k, u i.castSucc) * u (Fin.last k) -
        (∏ i : Fin k, v i.castSucc) * v (Fin.last k) =
        ((∏ i : Fin k, u i.castSucc) - (∏ i : Fin k, v i.castSucc)) * u (Fin.last k) +
        (∏ i : Fin k, v i.castSucc) * (u (Fin.last k) - v (Fin.last k)) := by ring
    rw [hsplit, ih (fun i => u i.castSucc) (fun i => v i.castSucc), Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last k < m.castSucc) := not_lt.mpr (Fin.le_last _)
      have hlast2 : Fin.last k ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
      simp only [hlast1, hlast2, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last k < Fin.last k) := lt_irrefl _
      simp only [hlast1, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_last i]

lemma ap_count_no_nontriv {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (S : Finset (ZMod p))
    (hfree : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0) :
    (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k,
      (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
  classical
  have hinner : ∀ x : ZMod p,
      (∑ d : ZMod p, ∏ i : Fin k, (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) =
      if x ∈ S then (1 : ℝ) else 0 := by
    intro x
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · by_cases hx : x ∈ S
      · simp [hx]
      · simp only [mul_zero, add_zero, hx, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) rfl
    · intro d _ hd0
      have hnot : ¬ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S := fun h => hd0 (hfree x d h)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    · intro h; exact (h (Finset.mem_univ 0)).elim
  simp_rw [hinner]
  simp

lemma large_u_norm_of_free {k p : ℕ} [Fact p.Prime] (hk : 5 ≤ k) (hkp : k < p)
    (hvn : ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
      ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
      ∀ (f : Fin (s + 1) → ZMod p → ℝ),
        (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
        (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0))
    (S : Finset (ZMod p))
    (hfree : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0)
    (hdense : (2 : ℝ) ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (k - 1)) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) := by
  classical
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hp_pos]
    have hc : S.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S
    rw [ZMod.card] at hc
    exact_mod_cast hc
  let indS : ZMod p → ℝ := fun x => if x ∈ S then 1 else 0
  let g : Fin k → Fin k → ZMod p → ℝ := fun m i y =>
    if i < m then α else if i = m then f y else indS y
  have hcount : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, indS (x + (i.val : ZMod p) * d)) =
      (S.card : ℝ) := ap_count_no_nontriv (by omega) S hfree
  have hconst : (∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin k, α) = (p : ℝ) ^ 2 * α ^ k := by
    simp [ZMod.card, sq, mul_assoc]
  have htele : (S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k =
      ∑ m : Fin k, ∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    rw [← hcount, ← hconst, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, prod_sub_prod_eq_sum]
    trans ∑ x : ZMod p, ∑ m : Fin k, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)
    · apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hcard_le : (S.card : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
    have hS_eq : (S.card : ℝ) = (p : ℝ) * α := by dsimp [α]; field_simp
    have hpow : α ^ k = α * α ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    rw [hS_eq, hpow]
    have hmul := mul_le_mul_of_nonneg_left hdense (mul_nonneg hp_pos.le hα0)
    linarith
  have hdisc : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤
      ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    have h1 : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤ |(S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (htele ▸ Finset.abs_sum_le_sum_abs _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hex_m : ∃ m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) ≤
      |∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    by_contra hno
    push Not at hno
    have hsum_lt : ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| <
        ∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro m _; exact hno m
    have hrhs : (∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) =
        (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
      simp [Fintype.card_fin]; field_simp
    linarith
  obtain ⟨m, hm⟩ := hex_m
  let s : ℕ := k - 1
  have hsk : s + 1 = k := by omega
  let e : Fin (s + 1) ≃ Fin k := finCongr hsk
  let σ : Fin (s + 1) ≃ Fin (s + 1) := Equiv.swap (e.symm m) (Fin.last s)
  let c' : Fin (s + 1) → ZMod p := fun i => ((e (σ i)).val : ZMod p)
  have hc'_inj : Function.Injective c' := by
    intro i j hij
    have hi : (e (σ i)).val < p := lt_trans (e (σ i)).isLt hkp
    have hj : (e (σ j)).val < p := lt_trans (e (σ j)).isLt hkp
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact σ.injective (e.injective (Fin.ext hval))
  let f' : Fin (s + 1) → ZMod p → ℝ := fun i y => g m (e (σ i)) y
  have hf'_bdd : ∀ i : Fin s, ∀ y : ZMod p, |f' i.castSucc y| ≤ 1 := by
    intro i y
    have hne : e (σ i.castSucc) ≠ m := by
      intro heq
      have h1 : σ i.castSucc = e.symm m := by rw [← heq, Equiv.symm_apply_apply]
      have h2 : i.castSucc = Fin.last s := by
        apply σ.injective; rw [h1, Equiv.swap_apply_right]
      exact (Fin.castSucc_lt_last i).ne h2
    dsimp [f', g]
    by_cases hlt : e (σ i.castSucc) < m
    · rw [if_pos hlt, abs_of_nonneg hα0]; exact hα1
    · rw [if_neg hlt, if_neg hne]; dsimp [indS]; split_ifs <;> norm_num
  have hf'_last : f' (Fin.last s) = f := by
    ext y
    have heq : e (σ (Fin.last s)) = m := by
      dsimp [σ]; rw [Equiv.swap_apply_right, Equiv.apply_symm_apply]
    dsimp [f', g]; rw [heq, if_neg (lt_irrefl _), if_pos rfl]
  have hsum_eq : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f' i (x + c' i * d)) =
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    exact Fintype.prod_equiv (σ.trans e) _ _ (fun _ => rfl)
  have hvn_app := hvn s p (by omega) c' hc'_inj f' hf'_bdd
  rw [hf'_last, hsum_eq] at hvn_app
  have heven : Even (2 ^ s) := by
    rw [show s = (s - 1) + 1 by omega, pow_succ']; exact even_two_mul _
  have hnn_lhs : 0 ≤ (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hα0 k)) (mul_nonneg (by norm_num) hk_pos.le)
  have hpow_le : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) ≤
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)) ^ (2 ^ s) := by
    calc ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)
        ≤ |∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| ^ (2 ^ s) :=
          pow_le_pow_left₀ hnn_lhs hm (2 ^ s)
      _ = (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)) ^ (2 ^ s) :=
          heven.pow_abs _
  have hcomb := hpow_le.trans hvn_app
  have hexp_eq : 2 * (2 ^ s) = (2 ^ (s + 1) - s - 1) + k := by
    have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
    have hge : s + 1 ≤ 2 ^ (s + 1) := by
      have : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      omega
    omega
  have hlhs_rewrite : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) =
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) * ((p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)) := by
    rw [mul_div_assoc, mul_pow, ← pow_mul, hexp_eq, pow_add, mul_assoc]
  rw [hlhs_rewrite] at hcomb
  exact le_of_mul_le_mul_left hcomb (pow_pos hp_pos _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1.H2 := by
  intro hvn hinv k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hinv k hk)
  let m : ℕ := 4 * (k - 1)
  have htend : Tendsto (fun y : ℝ => y ^ m * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 htend).2 (1 / (2 * (4 : ℝ) ^ (k - 1) * (2 : ℝ) ^ m)) (by positivity))
  have hlog_top : Tendsto (fun N : ℕ => Real.log ((2 * N : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id))
  filter_upwards [eventually_ge_atTop (max (k + 2) P₀), hlog_top.eventually_ge_atTop (max 2 Y₀)] with N hN hlogN
  by_contra hge
  push Not at hge
  obtain ⟨S₀, hS₀sub, hS₀free, hS₀card⟩ := extremizer (by omega : 1 < k) N
  have hnok : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S₀ :=
    no_positive_step (by omega : 1 < k) hS₀free
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := S₀.image (Nat.cast : ℕ → ZMod p)
  have hScard : S.card = r k N := by rw [embed_card_eq hlo hS₀sub, hS₀card]
  have hfree_mod : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0 := by
    intro a d hAP
    by_contra hd
    exact hnok (lift_zmod_ap (by omega : 2 ≤ k) hlo hS₀sub ⟨a, d, hd, fun i hi => hAP ⟨i, hi⟩⟩)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hN_le_p : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : N ≤ p)
  have hp_le_4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : p ≤ 4 * N)
  have hlog_mono : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le_p
  have hceil_mono : (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ≤
      (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by
    have hc : ⌈Real.log (N : ℝ)⌉₊ ≤ ⌈Real.log (p : ℝ)⌉₊ := Nat.ceil_mono hlog_mono
    exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) 4
  have hdenN_pos : (0 : ℝ) < (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by positivity
  have hS_dense : (p : ℝ) / (4 * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) ≤ (S.card : ℝ) := by
    rw [hScard]
    calc (p : ℝ) / (4 * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ))
        ≤ (4 * (N : ℝ)) / (4 * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hp_le_4N (by positivity)
      _ = (N : ℝ) / (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by field_simp
      _ ≤ (N : ℝ) / (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N) hdenN_pos hceil_mono
      _ ≤ (r k N : ℝ) := hge
  have hlogp_ge : max 2 Y₀ ≤ Real.log (p : ℝ) := by
    have h2Np : ((2 * N : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo.le
    exact hlogN.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * N)) h2Np)
  have hlogp2 : 2 ≤ Real.log (p : ℝ) := (le_max_left 2 Y₀).trans hlogp_ge
  have hlogpY : Y₀ ≤ Real.log (p : ℝ) := (le_max_right 2 Y₀).trans hlogp_ge
  have hceil_le : ((⌈Real.log (p : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    push_cast
    have hcl := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.log (p : ℝ) by linarith)
    linarith
  have hpowm : (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ m * Real.log (p : ℝ) ^ m := by
    have h1 : (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ^ (k - 1) =
        ((⌈Real.log (p : ℝ)⌉₊ + 1 : ℕ) : ℝ) ^ m := by
      push_cast; rw [← pow_mul]
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hceil_le m
  have hexp_bd : Real.log (p : ℝ) ^ m * (p : ℝ)⁻¹ ≤ 1 / (2 * (4 : ℝ) ^ (k - 1) * (2 : ℝ) ^ m) := by
    have h1 := (hY₀ (Real.log (p : ℝ)) hlogpY).le
    rw [Real.exp_neg, Real.exp_log hp_pos] at h1
    exact h1
  have hpoly_le_p : 2 * (4 : ℝ) ^ (k - 1) * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ^ (k - 1) ≤ (p : ℝ) := by
    have h1 : Real.log (p : ℝ) ^ m ≤ (p : ℝ) / (2 * (4 : ℝ) ^ (k - 1) * (2 : ℝ) ^ m) := by
      have := mul_le_mul_of_nonneg_right hexp_bd hp_pos.le
      rw [mul_assoc, inv_mul_cancel₀ hp_pos.ne', mul_one] at this
      calc Real.log (p : ℝ) ^ m ≤ 1 / (2 * (4 : ℝ) ^ (k - 1) * (2 : ℝ) ^ m) * (p : ℝ) := this
        _ = (p : ℝ) / (2 * (4 : ℝ) ^ (k - 1) * (2 : ℝ) ^ m) := by ring
    have h2 : (2 : ℝ) ^ m * Real.log (p : ℝ) ^ m ≤ (p : ℝ) / (2 * (4 : ℝ) ^ (k - 1)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
      calc (2 : ℝ) ^ m * Real.log (p : ℝ) ^ m
          ≤ (2 : ℝ) ^ m * ((p : ℝ) / (2 * (4 : ℝ) ^ (k - 1) * (2 : ℝ) ^ m)) := this
        _ = (p : ℝ) / (2 * (4 : ℝ) ^ (k - 1)) := by field_simp
    have h3 : (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ^ (k - 1) ≤ (p : ℝ) / (2 * (4 : ℝ) ^ (k - 1)) :=
      hpowm.trans h2
    have h4 := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * (4 : ℝ) ^ (k - 1))).mp h3
    linarith
  have hα_lb : 1 / (4 * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) ≤ (S.card : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ hp_pos]
    calc 1 / (4 * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) * (p : ℝ)
        = (p : ℝ) / (4 * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ)) := by ring
      _ ≤ (S.card : ℝ) := hS_dense
  have hα2 : (2 : ℝ) ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (k - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) hα_lb (k - 1)
    have hmul := mul_le_mul_of_nonneg_left hpow hp_pos.le
    refine le_trans ?_ hmul
    rw [div_pow, one_pow, mul_pow]
    rw [show (p : ℝ) * (1 / ((4 : ℝ) ^ (k - 1) * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ^ (k - 1))) =
      (p : ℝ) / ((4 : ℝ) ^ (k - 1) * (((⌈Real.log (p : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ^ (k - 1)) by ring]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hus := large_u_norm_of_free hk (by omega : k < p) hvn S hfree_mod hα2
  have hp_ge_P₀ : P₀ ≤ p := le_trans (le_max_right (k + 2) P₀) (by omega)
  obtain ⟨x, d, hd, hAP⟩ := hP₀ p hp_ge_P₀ S hS_dense hus
  exact hd (hfree_mod x d hAP)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R1
