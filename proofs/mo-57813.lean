import OMAStatements.S_mo_57813
import Mathlib

open OMA.S_mo_57813
open scoped Topology ENNReal

namespace MO57813Proof

/-! ### Part 1: Counterexample for countably convex sets in `E = ℝ → ℝ` -/

private def U1 : Set (ℝ → ℝ) :=
  {f | (∀ r, 0 ≤ f r) ∧ HasSum f 1}

private lemma countablyConvex_U1 : CountablyConvex U1 := by
  intro x c hx hc_nn hc_sum
  have hx_le : ∀ i r, x i r ≤ 1 := fun i r =>
    le_hasSum (hx i).2 r (fun j _ => (hx i).1 j)
  have hsum_r : ∀ r : ℝ, Summable (fun i : ℕ => c i * x i r) := by
    intro r
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hc_nn i) ((hx i).1 r))
      (fun i => ?_) hc_sum.summable
    calc c i * x i r ≤ c i * 1 := mul_le_mul_of_nonneg_left (hx_le i r) (hc_nn i)
      _ = c i := mul_one _
  let y : ℝ → ℝ := fun r => ∑' i : ℕ, c i * x i r
  have hy_nn : ∀ r, 0 ≤ y r := fun r =>
    tsum_nonneg fun i => mul_nonneg (hc_nn i) ((hx i).1 r)
  have hy_enn : (∑' r : ℝ, ENNReal.ofReal (y r)) = 1 := by
    have hstep1 : ∀ r : ℝ, ENNReal.ofReal (y r) = ∑' i : ℕ, ENNReal.ofReal (c i * x i r) := by
      intro r
      exact ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hc_nn i) ((hx i).1 r)) (hsum_r r)
    simp_rw [hstep1]
    rw [ENNReal.tsum_comm]
    have hstep2 : ∀ i : ℕ, (∑' r : ℝ, ENNReal.ofReal (c i * x i r)) = ENNReal.ofReal (c i) := by
      intro i
      simp_rw [ENNReal.ofReal_mul (hc_nn i)]
      rw [ENNReal.tsum_mul_left]
      have hx1 : (∑' r : ℝ, ENNReal.ofReal (x i r)) = 1 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (hx i).1 (hx i).2.summable, (hx i).2.tsum_eq,
          ENNReal.ofReal_one]
      rw [hx1, mul_one]
    simp_rw [hstep2]
    rw [← ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum.summable, hc_sum.tsum_eq, ENNReal.ofReal_one]
  have hy_summable : Summable y := by
    refine summable_of_sum_le (c := 1) hy_nn fun s => ?_
    have hle : ENNReal.ofReal (∑ r ∈ s, y r) ≤ 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => hy_nn r), ← hy_enn]
      exact ENNReal.sum_le_tsum s
    have hle' := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun r _ => hy_nn r), ENNReal.toReal_one] at hle'
  have hy_hasSum : HasSum y 1 := by
    rw [hy_summable.hasSum_iff]
    have h1 := ENNReal.ofReal_tsum_of_nonneg hy_nn hy_summable
    rw [hy_enn] at h1
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (tsum_nonneg hy_nn), ENNReal.toReal_one] at h2
    exact h2
  refine ⟨y, ⟨hy_nn, hy_hasSum⟩, ?_⟩
  rw [HasSum, tendsto_pi_nhds]
  intro r
  simpa only [HasSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hsum_r r).hasSum

private lemma part1_counterexample :
    ¬ ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
        [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] (U : Set E) (γ : ℝ → E) (y : E),
        CountablyConvex U → HasRInt γ y → (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U) → y ∈ U := by
  intro hall
  let γ : ℝ → (ℝ → ℝ) := fun t => Pi.single t (1 : ℝ)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U1 := by
    intro t _
    refine ⟨fun r => ?_, ?_⟩
    · simp only [γ, Pi.single_apply]; split_ifs <;> norm_num
    · simpa [γ, Pi.single_eq_same] using
        hasSum_single (f := γ t) t fun r hr => by simp [γ, Pi.single_apply, hr]
  have hγ_int : HasRInt γ (0 : ℝ → ℝ) := by
    intro V hV
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨I, W, hW, hIW⟩ := hV
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ I, Metric.ball (0 : ℝ) ε ⊆ W r := by
      have hW' : ∀ r : I, ∃ ε > 0, Metric.ball (0 : ℝ) ε ⊆ W r.val := fun r =>
        Metric.mem_nhds_iff.mp (hW r.val)
      choose ε hε_pos hε_sub using hW'
      by_cases hI : I.Nonempty
      · let S : Finset ℝ := I.attach.image ε
        have hS : S.Nonempty := by
          obtain ⟨r, hr⟩ := hI
          exact ⟨ε ⟨r, hr⟩, Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩⟩
        refine ⟨S.min' hS, ?_, ?_⟩
        · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
          rw [← hr]; exact hε_pos r
        · intro r hr
          refine (Metric.ball_subset_ball ?_).trans (hε_sub ⟨r, hr⟩)
          exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hI
        exact ⟨1, zero_lt_one, by simp [hI]⟩
    obtain ⟨ε, hε_pos, hε_sub⟩ := hε
    refine ⟨ε / 3, by linarith, fun k t s _ _ hts => ?_⟩
    apply hIW
    intro x hxI
    apply hε_sub x hxI
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have hmono : ∀ a b, a ≤ b → b ≤ k → t a ≤ t b := by
      intro a b hab hbk
      induction b with
      | zero =>
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha; exact le_rfl
      | succ b ih =>
        by_cases h : a ≤ b
        · exact le_trans (ih h (Nat.le_of_succ_le hbk))
            (le_trans (hts b hbk).1 (hts b hbk).2.1)
        · have ha : a = b + 1 := by omega
          subst ha; exact le_rfl
    have heval : (∑ i ∈ Finset.range k, (t (i + 1) - t i) • γ (s i)) x =
        ∑ i ∈ (Finset.range k).filter (fun i => s i = x ∧ t i < t (i + 1)),
          (t (i + 1) - t i) := by
      rw [Finset.sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hle : t i ≤ t (i + 1) := le_trans (hts i hik).1 (hts i hik).2.1
      simp only [Pi.smul_apply, smul_eq_mul, γ, Pi.single_apply]
      by_cases hsx : s i = x
      · subst hsx
        simp only [ite_true, mul_one, true_and]
        split_ifs with hlt
        · rfl
        · linarith
      · have hne : x ≠ s i := Ne.symm hsx
        simp [hsx, hne]
    rw [heval]
    set A := (Finset.range k).filter (fun i => s i = x ∧ t i < t (i + 1))
    have hnn : 0 ≤ ∑ i ∈ A, (t (i + 1) - t i) :=
      Finset.sum_nonneg fun i hi => by
        have hlt := (Finset.mem_filter.mp hi).2.2
        linarith
    rw [abs_of_nonneg hnn]
    have hcard : A.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have h3 : 3 ≤ A.card := hgt
      have hne1 : A.Nonempty := Finset.card_pos.mp (by omega)
      let i1 := A.min' hne1
      have hi1 : i1 ∈ A := Finset.min'_mem A hne1
      let A1 := A.erase i1
      have hne2 : A1.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi1]; omega)
      let i2 := A1.min' hne2
      have hi2A1 : i2 ∈ A1 := Finset.min'_mem A1 hne2
      have hi2 : i2 ∈ A := Finset.mem_of_mem_erase hi2A1
      have hi12 : i1 < i2 := lt_of_le_of_ne (Finset.min'_le A i2 hi2)
        (Ne.symm (Finset.ne_of_mem_erase hi2A1))
      let A2 := A1.erase i2
      have hne3 : A2.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hi2A1, Finset.card_erase_of_mem hi1]; omega)
      let i3 := A2.min' hne3
      have hi3A2 : i3 ∈ A2 := Finset.min'_mem A2 hne3
      have hi3A1 : i3 ∈ A1 := Finset.mem_of_mem_erase hi3A2
      have hi3 : i3 ∈ A := Finset.mem_of_mem_erase hi3A1
      have hi23 : i2 < i3 := lt_of_le_of_ne (Finset.min'_le A1 i3 hi3A1)
        (Ne.symm (Finset.ne_of_mem_erase hi3A2))
      have h1 := Finset.mem_filter.mp hi1
      have h2 := Finset.mem_filter.mp hi2
      have h3m := Finset.mem_filter.mp hi3
      have hi1k : i1 < k := Finset.mem_range.mp h1.1
      have hi2k : i2 < k := Finset.mem_range.mp h2.1
      have hi3k : i3 < k := Finset.mem_range.mp h3m.1
      have hstep1 : x ≤ t (i1 + 1) := by rw [← h1.2.1]; exact (hts i1 hi1k).2.1
      have hstep2 : t (i1 + 1) ≤ t i2 := hmono (i1 + 1) i2 (by omega) (by omega)
      have hstep3 : t (i2 + 1) ≤ t i3 := hmono (i2 + 1) i3 (by omega) (by omega)
      have hstep4 : t i3 ≤ x := by rw [← h3m.2.1]; exact (hts i3 hi3k).1
      linarith [h2.2.2]
    have hsum_le : ∑ i ∈ A, (t (i + 1) - t i) ≤ (A.card : ℝ) * (ε / 3) := by
      calc ∑ i ∈ A, (t (i + 1) - t i)
          ≤ ∑ _i ∈ A, (ε / 3) := Finset.sum_le_sum fun i hi =>
            le_of_lt (hts i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).2.2
        _ = (A.card : ℝ) * (ε / 3) := by simp
    have hcard_r : (A.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    nlinarith
  have h0 : (0 : ℝ → ℝ) ∈ U1 := hall (ℝ → ℝ) U1 γ 0 countablyConvex_U1 hγ_int hγ_mem
  have h01 : (0 : ℝ) = 1 := hasSum_zero.unique h0.2
  norm_num at h01

/-! ### Part 2: No Riemann integrable path in `U2` with integral `0` -/

private lemma coord_hasRInt {γ : ℝ → (ℕ → ℝ)} (hInt : HasRInt γ 0) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (t s : ℕ → ℝ), t 0 = 0 → t k = 1 →
      (∀ i < k, t i ≤ s i ∧ s i ≤ t (i + 1) ∧ t (i + 1) - t i < δ) →
      |∑ i ∈ Finset.range k, (t (i + 1) - t i) * γ (s i) j| < ε := by
  let V : Set (ℕ → ℝ) := {f | |f j| < ε}
  have hV : V ∈ nhds (0 : ℕ → ℝ) := by
    have hcont : Continuous (fun f : ℕ → ℝ => f j) := continuous_apply j
    have hpre : V = (fun f : ℕ → ℝ => f j) ⁻¹' Metric.ball (0 : ℝ) ε := by
      ext f; simp [V, Metric.mem_ball, Real.dist_eq]
    rw [hpre]
    exact hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds 0 hε)
  obtain ⟨δ, hδ, h⟩ := hInt V hV
  refine ⟨δ, hδ, fun k t s ht0 htk hts => ?_⟩
  have hmem := h k t s ht0 htk hts
  simp only [V, Set.mem_setOf_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hmem
  exact hmem

private lemma no_positive_dense_interval {γ : ℝ → (ℕ → ℝ)} (hInt : HasRInt γ 0)
    (j : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hc : 0 < c)
    (hpos : ∀ u v, a ≤ u → u < v → v ≤ b → ∃ t ∈ Set.Icc u v, c ≤ γ t j)
    (hnn : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ Set.Icc u v, 0 ≤ γ t j) : False := by
  obtain ⟨δ, hδ, hR⟩ := coord_hasRInt hInt j (ε := (b - a) * c / 4) (by positivity)
  obtain ⟨k1, hk1⟩ := exists_nat_gt (1 / δ)
  obtain ⟨k2, hk2⟩ := exists_nat_gt (4 / (b - a))
  let k : ℕ := max (max k1 k2) 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 1 ≤ k := le_max_right _ _
    exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hk_δ : 1 / (k : ℝ) < δ := by
    have h1 : (k1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
    rw [div_lt_iff₀ hk_pos]
    have h2 := (div_lt_iff₀ hδ).mp hk1
    nlinarith
  have hk_ba : 4 / (k : ℝ) < b - a := by
    have h1 : (k2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
    rw [div_lt_iff₀ hk_pos]
    have h2 := (div_lt_iff₀ (by linarith : 0 < b - a)).mp hk2
    nlinarith
  let t : ℕ → ℝ := fun i => (i : ℝ) / (k : ℝ)
  have ht_step : ∀ i, t (i + 1) - t i = 1 / (k : ℝ) := by
    intro i; simp only [t, Nat.cast_add, Nat.cast_one]; ring
  have hpick : ∀ i : ℕ, ∃ x : ℝ,
      (i < k → t i ≤ x ∧ x ≤ t (i + 1) ∧
        (if a ≤ t i ∧ t (i + 1) ≤ b then c ≤ γ x j else 0 ≤ γ x j)) := by
    intro i
    by_cases hik : i < k
    · have hti0 : 0 ≤ t i := div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos)
      have hti1 : t (i + 1) ≤ 1 := by
        rw [div_le_one hk_pos]
        exact_mod_cast Nat.succ_le_of_lt hik
      have hlt : t i < t (i + 1) := by linarith [ht_step i, show (0 : ℝ) < 1 / (k : ℝ) by positivity]
      by_cases hin : a ≤ t i ∧ t (i + 1) ≤ b
      · obtain ⟨x, hx, hcx⟩ := hpos (t i) (t (i + 1)) hin.1 hlt hin.2
        exact ⟨x, fun _ => ⟨hx.1, hx.2, by rw [if_pos hin]; exact hcx⟩⟩
      · obtain ⟨x, hx, h0x⟩ := hnn (t i) (t (i + 1)) hti0 hlt hti1
        exact ⟨x, fun _ => ⟨hx.1, hx.2, by rw [if_neg hin]; exact h0x⟩⟩
    · exact ⟨0, fun h => absurd h hik⟩
  choose s hs using hpick
  have hsum_lt := hR k t s (by simp [t]) (by simp [t, ne_of_gt hk_pos]) fun i hik => by
    refine ⟨(hs i hik).1, (hs i hik).2.1, ?_⟩
    rw [ht_step i]; exact hk_δ
  let S : Finset ℕ := (Finset.range k).filter (fun i => a ≤ t i ∧ t (i + 1) ≤ b)
  have hsum_ge : (S.card : ℝ) * (1 / (k : ℝ) * c) ≤
      ∑ i ∈ Finset.range k, (t (i + 1) - t i) * γ (s i) j := by
    calc (S.card : ℝ) * (1 / (k : ℝ) * c)
        = ∑ _i ∈ S, (1 / (k : ℝ) * c) := by simp
      _ ≤ ∑ i ∈ S, (t (i + 1) - t i) * γ (s i) j := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hmf := Finset.mem_filter.mp hi
          have hik := Finset.mem_range.mp hmf.1
          have hγ := (hs i hik).2.2
          rw [if_pos hmf.2] at hγ
          rw [ht_step i]
          exact mul_le_mul_of_nonneg_left hγ (by positivity)
      _ ≤ ∑ i ∈ Finset.range k, (t (i + 1) - t i) * γ (s i) j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => ?_
          have hik := Finset.mem_range.mp hi
          rw [ht_step i]
          have hγ := (hs i hik).2.2
          have h0 : 0 ≤ γ (s i) j := by
            split_ifs at hγ
            · linarith
            · exact hγ
          exact mul_nonneg (by positivity) h0
  let L : ℕ := ⌈a * (k : ℝ)⌉₊
  let R : ℕ := ⌊b * (k : ℝ)⌋₊
  have hsub : Finset.Ico L R ⊆ S := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hRle : R ≤ k := by
      have : b * (k : ℝ) ≤ (k : ℝ) := by nlinarith
      exact Nat.floor_le_of_le (by exact_mod_cast this)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_lt_of_le hi.2 hRle, ?_, ?_⟩
    · rw [le_div_iff₀ hk_pos]
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hi.1)
    · rw [div_le_iff₀ hk_pos]
      have h1 : (i + 1 : ℕ) ≤ R := Nat.succ_le_of_lt hi.2
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (mul_nonneg (by linarith) (le_of_lt hk_pos)))
  have hcard_ge : (b - a) * (k : ℝ) - 2 ≤ (S.card : ℝ) := by
    have hL_lt : (L : ℝ) < a * (k : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg ha (le_of_lt hk_pos))
    have hR_gt : b * (k : ℝ) - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
    have hLR : L ≤ R := by
      by_contra hlt
      push Not at hlt
      have hRL : (R : ℝ) < (L : ℝ) := by exact_mod_cast hlt
      have h4 : 4 < (b - a) * (k : ℝ) := (div_lt_iff₀ hk_pos).mp hk_ba
      linarith
    have hle1 : R - L ≤ S.card := by
      rw [← Nat.card_Ico L R]
      exact Finset.card_le_card hsub
    have hle2 : ((R - L : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hle1
    rw [Nat.cast_sub hLR] at hle2
    linarith
  have hge_final : (b - a) * c / 2 ≤ ∑ i ∈ Finset.range k, (t (i + 1) - t i) * γ (s i) j := by
    have h2 : (b - a) / 2 ≤ (S.card : ℝ) * (1 / (k : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hk_pos]
      have h4 : 4 < (b - a) * (k : ℝ) := (div_lt_iff₀ hk_pos).mp hk_ba
      linarith
    calc (b - a) * c / 2 = (b - a) / 2 * c := by ring
      _ ≤ (S.card : ℝ) * (1 / (k : ℝ)) * c := mul_le_mul_of_nonneg_right h2 (le_of_lt hc)
      _ = (S.card : ℝ) * (1 / (k : ℝ) * c) := by ring
      _ ≤ ∑ i ∈ Finset.range k, (t (i + 1) - t i) * γ (s i) j := hsum_ge
  have habs_ge : (b - a) * c / 2 ≤ |∑ i ∈ Finset.range k, (t (i + 1) - t i) * γ (s i) j| :=
    le_trans hge_final (le_abs_self _)
  nlinarith

private lemma interior_eq_empty_of_no_dense {γ : ℝ → (ℕ → ℝ)} (hInt : HasRInt γ 0)
    (j : ℕ) {c : ℝ} (hc : 0 < c)
    (hnn : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ Set.Icc u v, 0 ≤ γ t j) :
    interior (closure {t ∈ Set.Icc (0 : ℝ) 1 | c ≤ γ t j}) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsub_Icc : closure {t ∈ Set.Icc (0 : ℝ) 1 | c ≤ γ t j} ⊆ Set.Icc (0 : ℝ) 1 :=
    closure_minimal (fun t ht => ht.1) isClosed_Icc
  have hball_clos : Metric.ball x r ⊆ closure {t ∈ Set.Icc (0 : ℝ) 1 | c ≤ γ t j} :=
    hball.trans interior_subset
  let a := x - r / 2
  let b := x + r / 2
  have ha_mem : a ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : a - x = -(r / 2) := by simp [a]
    rw [this, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hb_mem : b ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]
    have : b - x = r / 2 := by simp [b]
    rw [this, abs_of_pos (by linarith)]
    linarith
  have ha0 : 0 ≤ a := (hsub_Icc (hball_clos ha_mem)).1
  have hb1 : b ≤ 1 := (hsub_Icc (hball_clos hb_mem)).2
  have hab : a < b := by simp [a, b]; linarith
  refine no_positive_dense_interval hInt j ha0 hab hb1 hc (fun u v hau huv hvb => ?_) hnn
  let mid := (u + v) / 2
  have hmid_mem : mid ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> simp only [mid, a, b] at * <;> linarith
  have hmid_clos := hball_clos hmid_mem
  have hIoo_nhds : Set.Ioo u v ∈ nhds mid :=
    isOpen_Ioo.mem_nhds ⟨by simp [mid]; linarith, by simp [mid]; linarith⟩
  obtain ⟨t, ht_Ioo, ht_set⟩ := mem_closure_iff_nhds.mp hmid_clos (Set.Ioo u v) hIoo_nhds
  exact ⟨t, ⟨le_of_lt ht_Ioo.1, le_of_lt ht_Ioo.2⟩, ht_set.2⟩

private lemma part2_impossible :
    ¬ ∃ γ : ℝ → (ℕ → ℝ), (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U2) ∧ HasRInt γ 0 := by
  rintro ⟨γ, hU, hInt⟩
  have hcoord_nn : ∀ (j : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ γ t (j + 1) := by
    intro j t ht
    obtain ⟨s, hs, _, _, _, _, hsucc⟩ := hU t ht
    rw [hsucc j]
    exact (hs (j + 1)).1
  let F : ℕ × ℕ → Set ℝ := fun p =>
    closure {t ∈ Set.Icc (0 : ℝ) 1 | (1 : ℝ) / (p.2 + 1 : ℝ) ≤ γ t (p.1 + 1)}
  have hF_open_dense : ∀ p : ℕ × ℕ, IsOpen (F p)ᶜ ∧ Dense (F p)ᶜ := by
    intro p
    refine ⟨isClosed_closure.isOpen_compl, ?_⟩
    rw [dense_iff_closure_eq, closure_compl]
    have hempty : interior (F p) = ∅ :=
      interior_eq_empty_of_no_dense hInt (p.1 + 1) (by positivity) fun u v hu huv hv =>
        ⟨u, ⟨le_rfl, le_of_lt huv⟩, hcoord_nn p.1 u ⟨hu, le_trans (le_of_lt huv) hv⟩⟩
    rw [hempty, Set.compl_empty]
  have hG0_dense : Dense (⋂ p : ℕ × ℕ, (F p)ᶜ) :=
    dense_iInter_of_isOpen (fun p => (hF_open_dense p).1) (fun p => (hF_open_dense p).2)
  have hG0_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ (⋂ p : ℕ × ℕ, (F p)ᶜ) → 0 < γ t 0 := by
    intro t ht hG
    obtain ⟨s, hs, hsum, hpos, _, h0, hsucc⟩ := hU t ht
    have hzero : ∀ j : ℕ, s (j + 1) = 0 := by
      intro j
      by_contra hne
      have hgt : 0 < s (j + 1) := lt_of_le_of_ne (hs (j + 1)).1 (Ne.symm hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hgt
      have hmem : t ∈ F (j, m) := subset_closure ⟨ht, by rw [hsucc j]; exact le_of_lt hm⟩
      exact (Set.mem_iInter.mp hG (j, m)) hmem
    have htsum_tail : (∑' i : ℕ, s (i + 1)) = 0 := by simp [hzero]
    have htsum_split : (∑' i : ℕ, s i) = s 0 + ∑' i : ℕ, s (i + 1) := hsum.tsum_eq_zero_add
    linarith
  have h0_nn_dense : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → ∃ t ∈ Set.Icc u v, 0 ≤ γ t 0 := by
    intro u v hu huv hv
    obtain ⟨t, ht_Ioo, ht_G⟩ := hG0_dense.inter_open_nonempty (Set.Ioo u v) isOpen_Ioo ⟨(u + v) / 2, by linarith, by linarith⟩
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
    exact ⟨t, ⟨le_of_lt ht_Ioo.1, le_of_lt ht_Ioo.2⟩, le_of_lt (hG0_pos t ht_Icc ht_G)⟩
  let H : ℕ → Set ℝ := fun m =>
    closure {t ∈ Set.Icc (0 : ℝ) 1 | (1 : ℝ) / (m + 1 : ℝ) ≤ γ t 0}
  have hH_open_dense : ∀ m : ℕ, IsOpen (H m)ᶜ ∧ Dense (H m)ᶜ := by
    intro m
    refine ⟨isClosed_closure.isOpen_compl, ?_⟩
    rw [dense_iff_closure_eq, closure_compl]
    have hempty : interior (H m) = ∅ :=
      interior_eq_empty_of_no_dense hInt 0 (by positivity) h0_nn_dense
    rw [hempty, Set.compl_empty]
  let All : ℕ ⊕ (ℕ × ℕ) → Set ℝ := Sum.elim (fun m => (H m)ᶜ) (fun p => (F p)ᶜ)
  have hAll_dense : Dense (⋂ q, All q) :=
    dense_iInter_of_isOpen
      (fun q => by cases q with | inl m => exact (hH_open_dense m).1 | inr p => exact (hF_open_dense p).1)
      (fun q => by cases q with | inl m => exact (hH_open_dense m).2 | inr p => exact (hF_open_dense p).2)
  obtain ⟨t, ht_Ioo, ht_All⟩ :=
    hAll_dense.inter_open_nonempty (Set.Ioo (0 : ℝ) 1) isOpen_Ioo ⟨1 / 2, by norm_num, by norm_num⟩
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht_Ioo.1, le_of_lt ht_Ioo.2⟩
  have ht_G0 : t ∈ ⋂ p : ℕ × ℕ, (F p)ᶜ := Set.mem_iInter.mpr fun p => Set.mem_iInter.mp ht_All (Sum.inr p)
  have ht_pos : 0 < γ t 0 := hG0_pos t ht_Icc ht_G0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht_pos
  have hmem : t ∈ H m := subset_closure ⟨ht_Icc, le_of_lt hm⟩
  exact (Set.mem_iInter.mp ht_All (Sum.inl m)) hmem

end MO57813Proof

theorem OMA.solution : type_of% @OMA.S_mo_57813.main :=
  ⟨MO57813Proof.part1_counterexample, MO57813Proof.part2_impossible⟩
