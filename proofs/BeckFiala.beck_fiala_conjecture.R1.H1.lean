import OMAReductions.R_BeckFiala_beck_fiala_conjecture_R1
import Mathlib

-- Proof of BeckFiala.beck_fiala_conjecture.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `BeckFiala.beck_fiala_conjecture.R1.H1`

1. Proves the alternating rank-sum identity $\sum_{j \in A} (-1)^{|\{j' \in A : j' < j\}|} \in \{0, 1\}$
   by strong induction on $|A|$ removing `A.max'`.
2. Solves $t = 0$ (all sets empty) and $t = 1$ (pairwise disjoint sets colored independently by
   alternating rank signs, achieving discrepancy $\le 1$).
3. For $t \ge 2$, filters out sets with $|S_i| \le 1$, applies the reduced hypothesis to the
   remaining family, and bounds the dropped sets trivially by $|S_i| \le 1 \le C \sqrt{t}$.
-/

namespace OMA.P_BeckFiala_beck_fiala_conjecture_R1_H1

open BeckFiala

private lemma alternating_rank_sum {n : ℕ} (A : Finset (Fin n)) :
    ∑ j ∈ A, ((-1 : ℝ) ^ ((A.filter (· < j)).card)) = if Even A.card then 0 else 1 := by
  induction hk : A.card using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · subst hk; simp
    · set x := A.max' hne
      set B := A.erase x
      have hxA : x ∈ A := Finset.max'_mem A hne
      have hBcard : B.card + 1 = k := by
        rw [← hk, Finset.card_erase_add_one hxA]
      have hlt : B.card < k := by omega
      have hsum_split :
          ∑ j ∈ A, ((-1 : ℝ) ^ ((A.filter (· < j)).card)) =
          (∑ j ∈ B, ((-1 : ℝ) ^ ((A.filter (· < j)).card))) +
          (-1 : ℝ) ^ ((A.filter (· < x)).card) := by
        rw [← Finset.sum_erase_add _ _ hxA]
      have hfilter_B : ∀ j ∈ B, A.filter (· < j) = B.filter (· < j) := by
        intro j hj
        have hjA : j ∈ A := Finset.mem_of_mem_erase hj
        have hjx : j ≠ x := (Finset.mem_erase.mp hj).1
        have hjlt : j < x := lt_of_le_of_ne (Finset.le_max' A j hjA) hjx
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hyA, hyj⟩
          have hyx : y ≠ x := ne_of_lt (lt_trans hyj hjlt)
          exact ⟨⟨hyx, hyA⟩, hyj⟩
        · rintro ⟨⟨_, hyA⟩, hyj⟩
          exact ⟨hyA, hyj⟩
      have hfilter_x : A.filter (· < x) = B := by
        ext y
        simp only [B, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hyA, hyx⟩
          exact ⟨ne_of_lt hyx, hyA⟩
        · rintro ⟨hyx, hyA⟩
          exact ⟨hyA, lt_of_le_of_ne (Finset.le_max' A y hyA) hyx⟩
      rw [hsum_split, Finset.sum_congr rfl (fun j hj => by rw [hfilter_B j hj]),
        hfilter_x, ih B.card hlt B rfl]
      have hpar : Even k ↔ ¬ Even B.card := by
        rw [← hBcard]
        exact Nat.even_add_one
      by_cases hBeven : Even B.card
      · have hkodd : ¬ Even k := fun h => (hpar.mp h) hBeven
        rw [if_pos hBeven, if_neg hkodd, Even.neg_one_pow hBeven]
        ring
      · have hkeven : Even k := hpar.mpr hBeven
        have hBodd : Odd B.card := Nat.not_even_iff_odd.mp hBeven
        rw [if_neg hBeven, if_pos hkeven, Odd.neg_one_pow hBodd]
        ring

private lemma degree_one_coloring {n m : ℕ} (S : Fin m → Finset (Fin n))
    (hdeg : ∀ j, (Finset.univ.filter fun i => j ∈ S i).card ≤ 1) :
    ∃ χ : Fin n → ℝ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i, |∑ j ∈ S i, χ j| ≤ 1 := by
  classical
  let χ : Fin n → ℝ := fun j =>
    if h : ∃ i, j ∈ S i then (-1 : ℝ) ^ (((S h.choose).filter (· < j)).card) else 1
  refine ⟨χ, ?_, ?_⟩
  · intro j
    simp only [χ]
    split_ifs with h
    · rcases Nat.even_or_odd (((S h.choose).filter (· < j)).card) with he | ho
      · left; exact Even.neg_one_pow he
      · right; exact Odd.neg_one_pow ho
    · left; rfl
  · intro i
    have huniq : ∀ j ∈ S i, ∀ i', j ∈ S i' → i' = i := by
      intro j hji i' hji'
      by_contra hne
      have hsub : ({i, i'} : Finset (Fin m)) ⊆ Finset.univ.filter (fun k => j ∈ S k) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne)] at hcard
      have := hdeg j
      omega
    have hsum : ∑ j ∈ S i, χ j = ∑ j ∈ S i, ((-1 : ℝ) ^ (((S i).filter (· < j)).card)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hex : ∃ k, j ∈ S k := ⟨i, hj⟩
      simp only [χ, dif_pos hex]
      have heq : hex.choose = i := huniq j hj hex.choose hex.choose_spec
      rw [heq]
    rw [hsum, alternating_rank_sum (S i)]
    split_ifs <;> norm_num

theorem proof : OMA.R_BeckFiala_beck_fiala_conjecture_R1.H1 := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨max C 1, le_max_right C 1, fun n m t _ S _ hdeg => ?_⟩
    obtain ⟨χ, hχ, hbound⟩ := h n m t S hdeg
    refine ⟨χ, hχ, fun i => (hbound i).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _)
  · rintro ⟨C, hC, h⟩
    refine ⟨C, by linarith, fun n m t S hdeg => ?_⟩
    rcases Nat.lt_or_ge t 2 with htlt | htge
    · interval_cases t
      · refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
        have hempty : S i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have hpos : 0 < (Finset.univ.filter fun k => j ∈ S k).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          have := hdeg j
          omega
        simp [hempty]
      · obtain ⟨χ, hχ, hbound⟩ := degree_one_coloring S hdeg
        refine ⟨χ, hχ, fun i => ?_⟩
        calc |∑ j ∈ S i, χ j| ≤ 1 := hbound i
          _ ≤ C * Real.sqrt (1 : ℕ) := by simp [hC]
    · set I := Finset.univ.filter (fun i : Fin m => 2 ≤ (S i).card)
      let e : Fin I.card ≃ {i : Fin m // i ∈ I} := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
      let S' : Fin I.card → Finset (Fin n) := fun k => S (e k).1
      have hcard' : ∀ k, 2 ≤ (S' k).card := fun k => (Finset.mem_filter.mp (e k).2).2
      have hdeg' : ∀ j, (Finset.univ.filter fun k => j ∈ S' k).card ≤ t := by
        intro j
        have hinj : Function.Injective (fun k : Fin I.card => (e k).1) :=
          Subtype.val_injective.comp e.injective
        have hsub : (Finset.univ.filter fun k => j ∈ S' k).image (fun k => (e k).1) ⊆
            Finset.univ.filter (fun i => j ∈ S i) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨k, hk, rfl⟩ := hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        calc (Finset.univ.filter fun k => j ∈ S' k).card
            = ((Finset.univ.filter fun k => j ∈ S' k).image (fun k => (e k).1)).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.filter fun i => j ∈ S i).card := Finset.card_le_card hsub
          _ ≤ t := hdeg j
      obtain ⟨χ, hχ, hbound⟩ := h n I.card t htge S' hcard' hdeg'
      refine ⟨χ, hχ, fun i => ?_⟩
      by_cases hi : 2 ≤ (S i).card
      · have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have := hbound (e.symm ⟨i, hiI⟩)
        simpa [S'] using this
      · have hle1 : (S i).card ≤ 1 := by omega
        have habs_le : |∑ j ∈ S i, χ j| ≤ 1 := by
          calc |∑ j ∈ S i, χ j|
              ≤ ∑ j ∈ S i, |χ j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ _j ∈ S i, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rcases hχ j with h1 | h1 <;> simp [h1]
            _ = ((S i).card : ℝ) := by simp
            _ ≤ 1 := by exact_mod_cast hle1
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ t))
        calc |∑ j ∈ S i, χ j| ≤ 1 := habs_le
          _ = 1 * 1 := by ring
          _ ≤ C * Real.sqrt (t : ℝ) := mul_le_mul hC hsqrt (by norm_num) (by linarith)

end OMA.P_BeckFiala_beck_fiala_conjecture_R1_H1

theorem OMA.solution : OMA.R_BeckFiala_beck_fiala_conjecture_R1.H1 :=
  OMA.P_BeckFiala_beck_fiala_conjecture_R1_H1.proof
