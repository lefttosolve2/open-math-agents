import OMAStatements.S_mo_200668
import Mathlib

namespace OMA.Aux_mo200668
open scoped Pointwise

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (n : ℕ) : Set (E n) := {x | ∀ i, |x i| ≤ 1}

lemma cube_convex (n : ℕ) : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr <;> [exact hx i; exact hy i]
    _ = 1 := by rw [← add_mul, hab]; ring

lemma cube_symm (n : ℕ) : ∀ x ∈ cube n, -x ∈ cube n := by
  intro x hx i; simpa using hx i

lemma cube_compact (n : ℕ) : IsCompact (cube n) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : cube n = ⋂ i, {x : E n | |x i| ≤ 1} := by
      ext x; simp [cube]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := Real.sqrt n)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro i _
          have := hx i; rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x i)]
      _ = n := by simp

lemma cube_interior (n : ℕ) : (interior (cube n)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, by simp⟩⟩
  intro x hx i
  rw [Metric.mem_ball, dist_zero_right] at hx
  have := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at this
  linarith

lemma sign_lemma {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Finset ι)
    [DecidableEq ι] (a : ι → V) :
    ∃ ε : ι → ℝ, (∀ j, |ε j| = 1) ∧ ∑ j ∈ s, ‖a j‖ ^ 2 ≤ ‖∑ j ∈ s, ε j • a j‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨ε, hε, hs⟩ := ih
    set v := ∑ k ∈ s, ε k • a k with hv
    have key : ‖v + a j‖ ^ 2 + ‖v - a j‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖a j‖ ^ 2 :=
      parallelogram_law_with_norm ℝ v (a j) |>.symm ▸ by ring
    have hcase : ‖v‖ ^ 2 + ‖a j‖ ^ 2 ≤ ‖v + a j‖ ^ 2 ∨ ‖v‖ ^ 2 + ‖a j‖ ^ 2 ≤ ‖v - a j‖ ^ 2 := by
      by_contra hc
      have hc' := not_or.mp hc
      simp only [not_le] at hc'
      linarith [hc'.1, hc'.2]
    rcases hcase with h | h
    · refine ⟨Function.update ε j 1, fun k => ?_, ?_⟩
      · by_cases hk : k = j <;> simp [hk, hε]
      · rw [Finset.sum_insert hj, Finset.sum_insert hj]
        have : ∑ k ∈ s, Function.update ε j 1 k • a k = v := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have : k ≠ j := fun h => hj (h ▸ hk)
          simp [Function.update_of_ne this]
        rw [this]; simp only [Function.update_self, one_smul]
        rw [add_comm (a j) v]; linarith
    · refine ⟨Function.update ε j (-1), fun k => ?_, ?_⟩
      · by_cases hk : k = j <;> simp [hk, hε]
      · rw [Finset.sum_insert hj, Finset.sum_insert hj]
        have : ∑ k ∈ s, Function.update ε j (-1) k • a k = v := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have : k ≠ j := fun h => hj (h ▸ hk)
          simp [Function.update_of_ne this]
        rw [this]; simp only [Function.update_self, neg_smul, one_smul]
        rw [← sub_eq_neg_add]; linarith

end OMA.Aux_mo200668

theorem OMA.solution : type_of% @OMA.S_mo_200668.main := by
  classical
  intro n
  refine ⟨OMA.Aux_mo200668.cube n, OMA.Aux_mo200668.cube_convex n, OMA.Aux_mo200668.cube_symm n,
    OMA.Aux_mo200668.cube_compact n, OMA.Aux_mo200668.cube_interior n, ?_⟩
  intro S T c hc h1 h2
  set K := OMA.Aux_mo200668.cube n with hK
  -- fact 1
  have f1 : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 → ∀ i, |T.symm (S y) i| ≤ 1 := by
    intro y hy i
    have : S y ∈ T '' K := h1 ⟨y, by simpa using hy, rfl⟩
    obtain ⟨k, hk, hkS⟩ := this
    have : T.symm (S y) = k := by rw [← hkS]; simp
    rw [this]; exact hk i
  -- fact 2
  have f2 : ∀ x ∈ K, ‖S.symm (T x)‖ ≤ c := by
    intro x hx
    obtain ⟨z, ⟨b, hb, rfl⟩, hz⟩ := h2 ⟨x, hx, rfl⟩
    have : S.symm (T x) = c • b := by
      rw [← hz]; simp
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    have : ‖b‖ ≤ 1 := by simpa using hb
    nlinarith
  set a : Fin n → EuclideanSpace ℝ (Fin n) := fun i => S.symm (T (EuclideanSpace.single i 1)) with ha
  have hone : ∀ i, 1 ≤ ‖a i‖ := by
    intro i
    have hTa : T.symm (S (a i)) = EuclideanSpace.single i 1 := by simp [ha]
    have hne : a i ≠ 0 := by
      intro h0
      rw [h0] at hTa
      have := congrArg (fun v => v i) hTa
      simp at this
    have hpos : 0 < ‖a i‖ := norm_pos_iff.mpr hne
    have := f1 ((‖a i‖)⁻¹ • a i) (by rw [norm_smul]; simp [hpos.ne']) i
    rw [map_smul, map_smul, hTa] at this
    simp only [PiLp.smul_apply, EuclideanSpace.single_apply, if_true, smul_eq_mul, mul_one,
      norm_inv, norm_norm, abs_inv, abs_norm] at this
    rw [inv_le_one_iff₀] at this
    rcases this with h | h
    · linarith
    · exact h
  obtain ⟨ε, hε, hsum⟩ := OMA.Aux_mo200668.sign_lemma Finset.univ a
  have hx : (∑ j, ε j • (EuclideanSpace.single j (1:ℝ) : EuclideanSpace ℝ (Fin n))) ∈ K := by
    intro i
    have e : (∑ j, ε j • (EuclideanSpace.single j (1:ℝ) : EuclideanSpace ℝ (Fin n))) i = ε i := by
      simp [Pi.single_apply]
    rw [e, hε i]
  have hU : S.symm (T (∑ j, ε j • (EuclideanSpace.single j (1:ℝ) : EuclideanSpace ℝ (Fin n)))) =
      ∑ j, ε j • a j := by
    simp [map_sum, map_smul, ha]
  have hb := f2 _ hx
  rw [hU] at hb
  have hn : (n : ℝ) ≤ ∑ j, ‖a j‖ ^ 2 := by
    calc (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ j, ‖a j‖ ^ 2 := Finset.sum_le_sum fun j _ => by nlinarith [hone j]
  have hcc : (n : ℝ) ≤ c ^ 2 := by
    have : ‖∑ j, ε j • a j‖ ^ 2 ≤ c ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) hb
    linarith
  calc Real.sqrt n ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hcc
    _ = c := Real.sqrt_sq hc
