import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib


namespace OMA.LC
open Finset

/-- one lattice point: the bump sum lies in [0,1] -/
theorem tsum_unit (d : ℕ) (P : (i : Fin d) → (Fin i.val → ℤ) → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hsupp : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) :
    0 ≤ (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - P i (fun j => z (j.castLE i.isLt.le)))) ∧
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) - P i (fun j => z (j.castLE i.isLt.le)))) ≤ 1 := by
  set F : (Fin d → ℤ) → ℝ :=
    fun z => φ (fun i => (z i : ℝ) - P i (fun j => z (j.castLE i.isLt.le))) with hF
  have key : ∀ z z' : Fin d → ℤ, F z ≠ 0 → F z' ≠ 0 → z = z' := by
    intro z z' hz hz'
    have h1 := hsupp _ hz
    have h2 := hsupp _ hz'
    have main : ∀ n (i : Fin d), i.val = n → z i = z' i := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro i hi
        have e : (fun j : Fin i.val => z (j.castLE i.isLt.le)) =
            fun j : Fin i.val => z' (j.castLE i.isLt.le) := by
          funext j
          exact ih j.val (by omega) _ rfl
        have a := h1 i
        have b := h2 i
        rw [e] at a
        rw [abs_le] at a b
        have h3 : |((z i - z' i : ℤ) : ℝ)| < 1 := by
          push_cast
          rw [abs_lt]
          constructor <;> linarith [a.1, a.2, b.1, b.2]
        have h4 : |z i - z' i| < 1 := by exact_mod_cast h3
        have := Int.abs_lt_one_iff.mp h4
        omega
    funext i
    exact main i.val i rfl
  by_cases hex : ∃ z0, F z0 ≠ 0
  · obtain ⟨z0, hz0⟩ := hex
    have : ∑' z, F z = F z0 := by
      apply tsum_eq_single z0
      intro z hz
      by_contra hne
      exact hz (key z z0 hne hz0)
    rw [this]
    exact hφ _
  · have hz : ∀ z, F z = 0 := by
      intro z
      by_contra hne
      exact hex ⟨z, hne⟩
    have : ∑' z, F z = 0 := by simp [hz]
    rw [this]
    simp

/-- finite layer cake: a weighted sum is at most one of its superlevel sums -/
theorem layer {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∀ n : ℕ, ∀ g : ι → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
      (Finset.univ.filter (fun i => 0 < g i)).card = n →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∑ i, a i * g i ≤ ∑ i, if t ≤ g i then a i else 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg hcard
    by_cases hpos : ∃ i, 0 < g i
    · -- the smallest positive value
      set J := Finset.univ.filter (fun i => 0 < g i) with hJ
      have hJne : J.Nonempty := by
        obtain ⟨i, hi⟩ := hpos
        exact ⟨i, by simp [hJ, hi]⟩
      obtain ⟨i0, hi0J, hmin⟩ := Finset.exists_min_image J g hJne
      set s := g i0 with hs
      have hs0 : 0 < s := (Finset.mem_filter.mp hi0J).2
      have hs1 : s ≤ 1 := (hg i0).2
      have hJs : ∀ i, 0 < g i → s ≤ g i := fun i hi => hmin i (by simp [hJ, hi])
      rcases eq_or_lt_of_le hs1 with h1 | hlt
      · refine ⟨1, one_pos, le_refl _, ?_⟩
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : 0 < g i
        · have : g i = 1 := le_antisymm (hg i).2 (h1 ▸ hJs i hi)
          simp [this]
        · have : g i = 0 := le_antisymm (not_lt.mp hi) (hg i).1
          rw [this]; norm_num
      · have h1s : 0 < 1 - s := by linarith
        set g' : ι → ℝ := fun i => if 0 < g i then (g i - s) / (1 - s) else 0 with hg'
        have hg'b : ∀ i, 0 ≤ g' i ∧ g' i ≤ 1 := by
          intro i
          simp only [hg']
          split_ifs with hi
          · constructor
            · exact div_nonneg (by linarith [hJs i hi]) h1s.le
            · rw [div_le_one h1s]; linarith [(hg i).2]
          · exact ⟨le_refl _, zero_le_one⟩
        have hsub : Finset.univ.filter (fun i => 0 < g' i) ⊂ J := by
          refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i0, hi0J, ?_⟩
          · intro i hi
            have hi' : 0 < g' i := (Finset.mem_filter.mp hi).2
            simp only [hg'] at hi'
            by_contra hn
            have : ¬ 0 < g i := by simpa [hJ] using hn
            simp [this] at hi'
          · intro hmem
            have hi' : 0 < g' i0 := (Finset.mem_filter.mp hmem).2
            simp only [hg', hs0, if_true, ← hs] at hi'
            simp at hi'
        have hlt' : (Finset.univ.filter (fun i => 0 < g' i)).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hsub
        obtain ⟨t', ht'0, ht'1, hle⟩ := ih _ hlt' g' hg'b rfl
        have hdecomp : ∀ i, g i = s * (if 0 < g i then 1 else 0) + (1 - s) * g' i := by
          intro i
          simp only [hg']
          split_ifs with hi
          · field_simp; ring
          · have : g i = 0 := le_antisymm (not_lt.mp hi) (hg i).1
            simp [this]
        have hA : ∑ i, a i * g i =
            s * (∑ i, if s ≤ g i then a i else 0) + (1 - s) * ∑ i, a i * g' i := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : (s ≤ g i) ↔ (0 < g i) := ⟨fun h => lt_of_lt_of_le hs0 h, hJs i⟩
          conv_lhs => rw [hdecomp i]
          by_cases hi : 0 < g i
          · simp [hi, hiff.mpr hi]; ring
          · have hn : ¬ s ≤ g i := fun h => hi (hiff.mp h)
            simp [hi, hn]; ring
        set t2 := s + t' * (1 - s) with ht2
        have ht2pos : 0 < t2 := by positivity
        have ht2le : t2 ≤ 1 := by nlinarith
        have hB : (∑ i, if t' ≤ g' i then a i else 0) = ∑ i, if t2 ≤ g i then a i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : (t' ≤ g' i) ↔ (t2 ≤ g i) := by
            simp only [hg']
            by_cases hi : 0 < g i
            · simp only [hi, if_true]
              rw [le_div_iff₀ h1s]
              constructor <;> intro h <;> linarith
            · have h0 : g i = 0 := le_antisymm (not_lt.mp hi) (hg i).1
              rw [h0]
              simp only [lt_irrefl, if_false]
              constructor <;> intro h <;> linarith
          simp [hiff]
        rw [hB] at hle
        set A1 := ∑ i, if s ≤ g i then a i else 0 with hA1
        set A2 := ∑ i, if t2 ≤ g i then a i else 0 with hA2
        rcases le_total A1 A2 with h | h
        · refine ⟨t2, ht2pos, ht2le, ?_⟩
          rw [hA]
          nlinarith
        · refine ⟨s, hs0, hs1, ?_⟩
          rw [hA]
          nlinarith
    · refine ⟨1, one_pos, le_refl _, ?_⟩
      refine Finset.sum_le_sum fun i _ => ?_
      have : g i = 0 := le_antisymm (not_lt.mp (fun h => hpos ⟨i, h⟩)) (hg i).1
      rw [this]; norm_num

end OMA.LC


open Real MvPolynomial Set in
open scoped NNReal in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hk patch r U g hg N f hN hf μ c
  obtain ⟨w, P, φ, L, hmono, hw, hP, hφ, hsupp, hLip, hLexp, hgdef⟩ := hg
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : ∀ F : Fin N → ℝ, Finset.univ.expect F = (∑ i, F i) / N := fun F => by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hμ : μ = (∑ i : Fin N, f i.val) / N := hE _
  have hc : c = (∑ i : Fin N, (f i.val - μ) * g i.val) / N := hE _
  have hgr : ∀ t : ℕ, 0 ≤ g t ∧ g t ≤ 1 := by
    intro t
    rw [hgdef t]
    exact OMA.LC.tsum_unit r (fun i zz => aeval
      (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (zz j : ℝ))) (P i)) φ hφ hsupp
  obtain ⟨t, ht0, ht1, hle⟩ := OMA.LC.layer (fun i : Fin N => f i.val - μ) _
    (fun i : Fin N => g i.val) (fun i => hgr i.val) rfl
  have hsum0 : ∑ i : Fin N, (f i.val - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hμ]
    field_simp
    ring
  have hfb : ∀ i : Fin N, 0 ≤ f i.val ∧ f i.val ≤ 1 := fun i => hf i.val i.isLt
  have h2 : (∑ i : Fin N, if t ≤ g i.val then f i.val - μ else 0) ≤
      (1 - μ) * ∑ i : Fin N, (if t ≤ g i.val then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · linarith [(hfb i).2]
    · simp
  have h3 : (∑ i : Fin N, if t ≤ g i.val then f i.val - μ else 0) ≤
      μ * ∑ i : Fin N, (if t ≤ g i.val then (0 : ℝ) else 1) := by
    have e : (∑ i : Fin N, if t ≤ g i.val then f i.val - μ else 0) =
        ∑ i : Fin N, (if t ≤ g i.val then (0 : ℝ) else -(f i.val - μ)) := by
      have : (∑ i : Fin N, if t ≤ g i.val then f i.val - μ else 0) -
          ∑ i : Fin N, (if t ≤ g i.val then (0 : ℝ) else -(f i.val - μ)) =
          ∑ i : Fin N, (f i.val - μ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      linarith
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · simp
    · linarith [(hfb i).1]
  refine ⟨t, ⟨ht0, ht1⟩, ?_, ?_, ?_⟩
  · rw [hc, hE]
    exact div_le_div_of_nonneg_right hle hNR.le
  · rw [hc, hE]
    calc (∑ i : Fin N, (f i.val - μ) * g i.val) / N
        ≤ ((1 - μ) * ∑ i : Fin N, (if t ≤ g i.val then (1 : ℝ) else 0)) / N :=
          div_le_div_of_nonneg_right (hle.trans h2) hNR.le
      _ = _ := by ring
  · rw [hc, hE]
    calc (∑ i : Fin N, (f i.val - μ) * g i.val) / N
        ≤ (μ * ∑ i : Fin N, (if t ≤ g i.val then (0 : ℝ) else 1)) / N :=
          div_le_div_of_nonneg_right (hle.trans h3) hNR.le
      _ = _ := by ring
