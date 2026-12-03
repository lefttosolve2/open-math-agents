import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace IntervalEmbedding183

lemma sequence_linear {k : ℕ} (f : ℕ → ℕ)
    (hs : ∀ i, i + 2 < k → f i + f (i + 2) = 2 * f (i + 1)) :
    ∀ i, i < k → (f i : ℤ) = (f 0 : ℤ) + (i : ℤ) * ((f 1 : ℤ) - f 0) := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro hi; simp
  | one => intro hi; push_cast; ring
  | more i ih0 ih1 =>
      intro hi
      have h0 := ih0 (by omega)
      have h1 := ih1 (by omega)
      have he : (f i : ℤ) + f (i + 2) = 2 * f (i + 1) := by
        exact_mod_cast hs i hi
      push_cast at h1 ⊢
      linear_combination he - h0 + 2 * h1

lemma sequence_contains_ap {k : ℕ} {S : Finset ℕ} (hk : 2 ≤ k)
    (f : ℕ → ℕ) (hm : ∀ i < k, f i ∈ S) (hne : f 0 ≠ f 1)
    (hs : ∀ i, i + 2 < k → f i + f (i + 2) = 2 * f (i + 1)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  have hl := sequence_linear f hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let d := f 1 - f 0
    have hd : 0 < d := by dsimp [d]; omega
    have hdZ : (d : ℤ) = (f 1 : ℤ) - f 0 := by
      dsimp [d]
      exact Int.natCast_sub (by omega)
    refine ⟨f 0, d, hd, ?_⟩
    intro i hi
    have he := hl i hi
    rw [← hdZ] at he
    have hn : f 0 + i * d = f i := by exact_mod_cast he.symm
    rw [hn]
    exact hm i hi
  · let d := f 0 - f 1
    have hd : 0 < d := by dsimp [d]; omega
    have hdZ : (d : ℤ) = (f 0 : ℤ) - f 1 := by
      dsimp [d]
      exact Int.natCast_sub (by omega)
    refine ⟨f (k - 1), d, hd, ?_⟩
    intro i hi
    let j := k - 1 - i
    have hj : j < k := by dsimp [j]; omega
    have hlast := hl (k - 1) (by omega)
    have hfirst := hl j hj
    have hind : (j : ℤ) + i = ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast (show j + i = k - 1 by dsimp [j]; omega)
    have hz : (f (k - 1) : ℤ) + (i : ℤ) * (d : ℤ) = f j := by
      linear_combination hlast - hfirst - ((f 1 : ℤ) - f 0) * hind + (i : ℤ) * hdZ
    have hn : f (k - 1) + i * d = f j := by exact_mod_cast hz
    rw [hn]
    exact hm j hj

lemma image_short_interval (k N p : ℕ) (hk : 2 ≤ k) (hNp : 2 * N < p)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  classical
  have hp : 0 < p := by omega
  haveI : NeZero p := ⟨by omega⟩
  let E := S.image (fun x : ℕ => (x : ZMod p))
  have hcard : E.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have he := congrArg ZMod.val hxy
    rw [ZMod.val_natCast_of_lt (show x < p by omega),
      ZMod.val_natCast_of_lt (show y < p by omega)] at he
    exact he
  refine ⟨hcard, ?_⟩
  rintro ⟨a, d, hd, hap⟩
  let f : ℕ → ℕ := fun i => (a + (i : ZMod p) * d).val
  have hm : ∀ i < k, f i ∈ S := by
    intro i hi
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hap i hi)
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    change (a + (i : ZMod p) * d).val ∈ S
    rw [← he, ZMod.val_natCast_of_lt (show x < p by omega)]
    exact hx
  have hb : ∀ i < k, f i ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hm i hi))).2
  have hne : f 0 ≠ f 1 := by
    intro he
    have hc := congrArg (fun x : ℕ => (x : ZMod p)) he
    have heq : a = a + d := by simpa [f] using hc
    apply hd
    have heq' : a + 0 = a + d := by simpa using heq
    exact (add_left_cancel heq').symm
  have hs : ∀ i, i + 2 < k → f i + f (i + 2) = 2 * f (i + 1) := by
    intro i hi
    have h0 := hb i (by omega)
    have h1 := hb (i + 1) (by omega)
    have h2 := hb (i + 2) hi
    have hc : ((f i + f (i + 2) : ℕ) : ZMod p) = ((2 * f (i + 1) : ℕ) : ZMod p) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [f]
      simp only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      ring
    have he := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (show f i + f (i + 2) < p by omega),
      ZMod.val_natCast_of_lt (show 2 * f (i + 1) < p by omega)] at he
    exact he
  exact hfree (sequence_contains_ap hk f hm hne hs)

end IntervalEmbedding183


namespace EnergyEmbedding149

open Finset
open scoped Pointwise

lemma no_four_progression (A : Finset ℕ) (hfree : (A : Set ℕ).IsAPOfLengthFree 4) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hm⟩
  let T := (range 4).image (fun i => a + i * d)
  have hf : Function.Injective (fun i : ℕ => a + i * d) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : T.card = 4 := by simp [T, card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hm i (mem_range.mp hi)
  have hshape : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (4 : ℕ∞))} := by
    ext x
    simp [T]
  have hbad := hfree (T : Set ℕ) hsub ⟨a, d, by simp [hcard], hshape⟩
  norm_num at hbad


end EnergyEmbedding149

namespace BlockEmbedding136

open Finset

lemma block_card_bound : ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) →
    4 * S.card ≤ 3 * (N + 3) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      intro S hS hno
      by_cases hsmall : N < 4
      · have hc : S.card ≤ N := by simpa using card_le_card hS
        omega
      · have hN : 4 ≤ N := by omega
        let L := S.filter (fun x => x ≤ N - 4)
        let R := S.filter (fun x => N - 4 < x)
        have hLsub : L ⊆ Icc 1 (N - 4) := by
          intro x hx
          obtain ⟨hxS, hx⟩ := mem_filter.mp hx
          exact mem_Icc.mpr ⟨(mem_Icc.mp (hS hxS)).1, hx⟩
        have hLno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ L := by
          rintro ⟨a, d, hd, hm⟩
          exact hno ⟨a, d, hd, fun i hi => (mem_filter.mp (hm i hi)).1⟩
        have hL := ih (N - 4) (by omega) L hLsub hLno
        have hRsub : R ⊆ Icc (N - 3) N := by
          intro x hx
          obtain ⟨hxS, hx⟩ := mem_filter.mp hx
          have hbound := mem_Icc.mp (hS hxS)
          apply mem_Icc.mpr
          omega
        have hblock : (Icc (N - 3) N).card = 4 := by
          rw [Nat.card_Icc]
          omega
        have hR : R.card ≤ 3 := by
          by_contra hn
          have hfour : 4 ≤ R.card := by omega
          have heq : R = Icc (N - 3) N :=
            eq_of_subset_of_card_le hRsub (by omega)
          apply hno
          refine ⟨N - 3, 1, by omega, ?_⟩
          intro i hi
          have hm : N - 3 + i * 1 ∈ Icc (N - 3) N := by
            apply mem_Icc.mpr
            omega
          have hmR : N - 3 + i * 1 ∈ R := by rwa [heq]
          exact (mem_filter.mp hmR).1
        have hpart : L.card + R.card = S.card := by
          simpa only [L, R, not_le] using
            (card_filter_add_card_filter_not (s := S) (fun x => x ≤ N - 4))
        omega

lemma full_target :
    ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 →
      4 * S.card ≤ 3 * (N + 3) ∧
      ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
        (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
        ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
          a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  intro N hN S hS hfree
  have hno := EnergyEmbedding149.no_four_progression S hfree
  refine ⟨block_card_bound N S hS hno, ?_⟩
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨hcard, hcyclic⟩ := IntervalEmbedding183.image_short_interval 4 N p (by omega) hgt S hS hno
  exact ⟨p, hp, hgt, by omega, hcard, hcyclic⟩

end BlockEmbedding136


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R3_H2_R1_H1_R1.H1 := by
  exact BlockEmbedding136.full_target
