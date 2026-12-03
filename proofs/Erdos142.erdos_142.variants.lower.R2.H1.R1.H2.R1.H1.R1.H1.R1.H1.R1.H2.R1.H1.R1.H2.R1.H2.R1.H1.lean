import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators
open MvPolynomial

namespace PatchMeanU1

noncomputable def residual {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (t : ℕ) (z : Fin d → ℤ) (i : Fin d) : ℝ :=
  (z i : ℝ) - aeval
    (Sum.elim (fun _ => (t : ℝ))
      (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)

set_option maxHeartbeats 1000000 in
lemma residual_unique {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (t : ℕ) (z w : Fin d → ℤ)
    (hz : ∀ i, |residual P t z i| ≤ 1 / 4)
    (hw : ∀ i, |residual P t w i| ≤ 1 / 4) : z = w := by
  have step : ∀ j : ℕ, ∀ i : Fin d, i.val < j → z i = w i := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      by_cases hij : i.val < j
      · exact ih i hij
      have he : i.val = j := by omega
      have hev :
          aeval (Sum.elim (fun _ => (t : ℝ))
            (fun l : Fin i.val => (z (l.castLE i.isLt.le) : ℝ))) (P i) =
          aeval (Sum.elim (fun _ => (t : ℝ))
            (fun l : Fin i.val => (w (l.castLE i.isLt.le) : ℝ))) (P i) := by
        apply congrArg (fun v : Unit ⊕ Fin i.val → ℝ => aeval v (P i))
        funext l
        cases l with
        | inl u => rfl
        | inr l =>
          simp only [Sum.elim_inr]
          rw [ih (l.castLE i.isLt.le) (by simpa only [Fin.val_castLE, he] using l.isLt)]
      have hzz := abs_le.mp (hz i)
      have hww := abs_le.mp (hw i)
      dsimp only [residual] at hzz hww
      rw [hev] at hzz
      have hd : |((z i - w i : ℤ) : ℝ)| < 1 := by
        rw [Int.cast_sub, abs_lt]
        constructor <;> linarith
      have hdi : |z i - w i| < 1 := by exact_mod_cast hd
      have hab := abs_lt.mp hdi
      omega
  funext i
  exact step d i i.isLt

set_option maxHeartbeats 1000000 in
lemma periodization_bound {d : ℕ}
    (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
    (φ : (Fin d → ℝ) → ℝ)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hsup : ∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) (t : ℕ) :
    0 ≤ (∑' z : Fin d → ℤ, φ (residual P t z)) ∧
    (∑' z : Fin d → ℤ, φ (residual P t z)) ≤ 1 := by
  classical
  by_cases hex : ∃ z : Fin d → ℤ, φ (residual P t z) ≠ 0
  · obtain ⟨z, hz⟩ := hex
    have hzero : ∀ w : Fin d → ℤ, w ≠ z → φ (residual P t w) = 0 := by
      intro w hw
      by_contra hn
      exact hw (residual_unique P t w z (hsup _ hn) (hsup _ hz))
    rw [tsum_eq_single z hzero]
    exact hφ _
  · have hzero : ∀ z : Fin d → ℤ, φ (residual P t z) = 0 := by
      simpa only [not_exists, not_not] using hex
    simp only [hzero, tsum_zero, le_refl, zero_le_one, and_self]


end PatchMeanU1

open scoped BigOperators

namespace PatchMeanU1

set_option maxHeartbeats 1200000 in
lemma finite_threshold {ι : Type*} (s : Finset ι) (a g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∑ i ∈ s, a i * g i) ≤ ∑ i ∈ s, if t ≤ g i then a i else 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    by_cases hex : (s.filter (fun i => 0 < g i)).Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ g hex
      have hjs := (Finset.mem_filter.mp hj).1
      have hu : 0 < g j := (Finset.mem_filter.mp hj).2
      let u := g j
      have hu0 : 0 < u := hu
      have hu1 : u ≤ 1 := (hg j hjs).2
      have hm : ∀ i ∈ s, 0 < g i → u ≤ g i := by
        intro i hi hpos
        exact hmin i (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      by_cases he : u = 1
      · refine ⟨1, by norm_num, le_rfl, le_of_eq ?_⟩
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hp : 0 < g i
        · have hgi : g i = 1 := le_antisymm (hg i hi).2 (by simpa only [he] using hm i hi hp)
          norm_num [hgi]
        · have hgi : g i = 0 := le_antisymm (le_of_not_gt hp) (hg i hi).1
          norm_num [hgi]
      have hden : 0 < 1 - u := by
        have hul : u < 1 := (lt_or_eq_of_le hu1).resolve_right he
        exact sub_pos.mpr hul
      let small := s.filter (fun i => u < g i)
      have hsmall : small ⊂ s := by
        apply Finset.filter_ssubset.mpr
        exact ⟨j, hjs, by simp only [u, lt_self_iff_false, not_false_eq_true]⟩
      let h := fun i => (g i - u) / (1 - u)
      have hh : ∀ i ∈ small, 0 ≤ h i ∧ h i ≤ 1 := by
        intro i hi
        have his := (Finset.mem_filter.mp hi).1
        have hip := (Finset.mem_filter.mp hi).2
        dsimp only [h]
        refine ⟨div_nonneg (by linarith) hden.le, ?_⟩
        apply (div_le_iff₀ hden).mpr
        linarith [(hg i his).2]
      obtain ⟨t, ht0, ht1, ht⟩ := ih small hsmall h hh
      have hrep : (∑ i ∈ s, a i * g i) =
          u * (∑ i ∈ s, if u ≤ g i then a i else 0) +
            (1 - u) * (∑ i ∈ small, a i * h i) := by
        dsimp only [small]
        rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hp : 0 < g i
        · rw [if_pos (hm i hi hp)]
          by_cases hstrict : u < g i
          · rw [if_pos hstrict]
            dsimp only [h]
            field_simp [ne_of_gt hden]
            <;> ring
          · rw [if_neg hstrict]
            have hgi : g i = u := le_antisymm (le_of_not_gt hstrict) (hm i hi hp)
            rw [hgi]
            ring
        · have hgi : g i = 0 := le_antisymm (le_of_not_gt hp) (hg i hi).1
          simp only [hgi, mul_zero, not_le.mpr hu0, not_lt.mpr hu0.le,
            if_false, mul_zero, add_zero]
      let v := u + (1 - u) * t
      have huv : u < v := by dsimp only [v]; nlinarith [mul_pos hden ht0]
      have hv0 : 0 < v := hu0.trans huv
      have hv1 : v ≤ 1 := by
        dsimp only [v]
        nlinarith [mul_nonneg hden.le (sub_nonneg.mpr ht1)]
      have htail : (∑ i ∈ small, if t ≤ h i then a i else 0) =
          ∑ i ∈ s, if v ≤ g i then a i else 0 := by
        dsimp only [small]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hip : u < g i
        · rw [if_pos hip]
          have heq : t ≤ h i ↔ v ≤ g i := by
            dsimp only [h, v]
            rw [le_div_iff₀ hden]
            constructor <;> intro hh <;> nlinarith
          simp only [heq]
        · have hno : ¬ v ≤ g i := by linarith
          simp only [hip, hno, if_false]
      have hbound : (∑ i ∈ s, a i * g i) ≤
          u * (∑ i ∈ s, if u ≤ g i then a i else 0) +
            (1 - u) * (∑ i ∈ s, if v ≤ g i then a i else 0) := by
        rw [hrep]
        have hstep := mul_le_mul_of_nonneg_left (ht.trans_eq htail) hden.le
        linarith
      by_cases hfirst : (∑ i ∈ s, a i * g i) ≤
          ∑ i ∈ s, if u ≤ g i then a i else 0
      · exact ⟨u, hu0, hu1, hfirst⟩
      · refine ⟨v, hv0, hv1, ?_⟩
        by_contra hn
        have hp := mul_nonneg hu0.le (sub_nonneg.mpr (le_of_lt (lt_of_not_ge hfirst)))
        have hq := mul_pos hden (sub_pos.mpr (lt_of_not_ge hn))
        nlinarith
    · refine ⟨1, by norm_num, le_rfl, ?_⟩
      apply Finset.sum_le_sum
      intro i hi
      have hp : ¬ 0 < g i := by
        intro hpos
        exact hex ⟨i, Finset.mem_filter.mpr ⟨hi, hpos⟩⟩
      have hgi : g i = 0 := le_antisymm (le_of_not_gt hp) (hg i hi).1
      norm_num [hgi]

end PatchMeanU1


namespace PatchMeanU1

set_option maxHeartbeats 1200000 in
lemma threshold_bounds (N : ℕ) (f g : ℕ → ℝ) (hN : 0 < N)
    (hf : ∀ i < N, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    let μ := 𝔼 i : Fin N, f i.val
    let c := 𝔼 i : Fin N, (f i.val - μ) * g i.val
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      c ≤ (𝔼 i : Fin N, if t ≤ g i.val then f i.val - μ else 0) ∧
      c ≤ (1 - μ) * (𝔼 i : Fin N, if t ≤ g i.val then (1 : ℝ) else 0) ∧
      c ≤ μ * (𝔼 i : Fin N, if t ≤ g i.val then (0 : ℝ) else 1) := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let μ := 𝔼 i : Fin N, f i.val
  let c := 𝔼 i : Fin N, (f i.val - μ) * g i.val
  obtain ⟨t, ht0, ht1, hs⟩ := finite_threshold Finset.univ
    (fun i : Fin N => f i.val - μ) (fun i : Fin N => g i.val)
    (fun i _ => hg i.val)
  have hfirst : c ≤ 𝔼 i : Fin N, if t ≤ g i.val then f i.val - μ else 0 := by
    dsimp only [c]
    simpa only [Fintype.expect_eq_sum_div_card, Fintype.card_fin] using
      (div_le_div_of_nonneg_right hs (Nat.cast_nonneg N))
  have hzero : (𝔼 i : Fin N, (f i.val - μ)) = 0 := by
    rw [Finset.expect_sub_distrib]
    simp only [Fintype.expect_const]
    dsimp only [μ]
    ring
  have hin : (𝔼 i : Fin N, if t ≤ g i.val then f i.val - μ else 0) ≤
      (1 - μ) * (𝔼 i : Fin N, if t ≤ g i.val then (1 : ℝ) else 0) := by
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro i _
    by_cases hi : t ≤ g i.val
    · simp only [if_pos hi, mul_one]
      linarith [(hf i.val i.isLt).2]
    · simp only [if_neg hi, mul_zero, le_refl]
  have hout : (𝔼 i : Fin N, if t ≤ g i.val then f i.val - μ else 0) ≤
      μ * (𝔼 i : Fin N, if t ≤ g i.val then (0 : ℝ) else 1) := by
    calc
      _ ≤ 𝔼 i : Fin N,
          ((f i.val - μ) + μ * (if t ≤ g i.val then (0 : ℝ) else 1)) := by
        apply Finset.expect_le_expect
        intro i _
        by_cases hi : t ≤ g i.val
        · simp only [if_pos hi, mul_zero, add_zero, le_refl]
        · simp only [if_neg hi, mul_one]
          linarith [(hf i.val i.isLt).1]
      _ = (𝔼 i : Fin N, (f i.val - μ)) +
          μ * (𝔼 i : Fin N, if t ≤ g i.val then (0 : ℝ) else 1) := by
        rw [Finset.expect_add_distrib, ← Finset.mul_expect]
      _ = _ := by rw [hzero, zero_add]
  exact ⟨t, ⟨ht0, ht1⟩, hfirst, hfirst.trans hin, hfirst.trans hout⟩

end PatchMeanU1


set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hk
  dsimp only
  intro r U g hpatch N f hN hf
  obtain ⟨w, P, φ, L, hw, hwi, hP, hφ, hsup, hLip, hL, hg⟩ := hpatch
  have hgb : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := by
    intro t
    rw [hg t]
    exact PatchMeanU1.periodization_bound P φ hφ hsup t
  exact PatchMeanU1.threshold_bounds N f g hN hf hgb
