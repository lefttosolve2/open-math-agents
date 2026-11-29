import OMAStatements.S_mo_86614
import Mathlib

/-!
# Proof of mo-86614

We prove the theorem of the alternative characterizing when a real `m × n` matrix `A` admits a
strictly positive vector `x` such that `A *ᵥ x` is strictly positive: this holds if and only if
there is no nonzero nonnegative vector `y` with `Aᵀ *ᵥ y ≤ 0`.

The forward direction follows by evaluating `y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x`.
The backward direction separates the compact convex image of the standard simplex under `Aᵀ`
from the closed convex nonpositive orthant via the geometric Hahn-Banach theorem, and then adds
a small positive perturbation to make all coordinates of `x` strictly positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_86614.main := by
  intro m n A
  constructor
  · rintro ⟨x, hx, hAx⟩ y hy hATy
    have hsum_eq : ∑ i, y i * A.mulVec x i = ∑ j, A.transpose.mulVec y j * x j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    have hle : ∑ i, y i * A.mulVec x i ≤ 0 := by
      rw [hsum_eq]
      exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hATy j) (hx j).le
    have hge : 0 ≤ ∑ i, y i * A.mulVec x i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (hAx i).le
    have hzero : ∑ i, y i * A.mulVec x i = 0 := le_antisymm hle hge
    ext i
    have hterm : y i * A.mulVec x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hy k) (hAx k).le).mp
        hzero i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm).resolve_right (hAx i).ne'
  · intro h
    by_cases hm : m = 0
    · subst hm
      exact ⟨fun _ => 1, fun _ => zero_lt_one, fun i => Fin.elim0 i⟩
    · let Δ : Set (Fin m → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
      let T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin A.transpose
      let K : Set (Fin n → ℝ) := T '' Δ
      let C : Set (Fin n → ℝ) := {z | ∀ j, z j ≤ 0}
      have hΔ_convex : Convex ℝ Δ := by
        intro y₁ hy₁ y₂ hy₂ a b ha hb hab
        refine ⟨fun i => add_nonneg (mul_nonneg ha (hy₁.1 i)) (mul_nonneg hb (hy₂.1 i)), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy₁.2, hy₂.2, mul_one, hab]
      have hΔ_closed : IsClosed Δ := by
        have h1 : IsClosed {y : Fin m → ℝ | ∀ i, 0 ≤ y i} := by
          simpa only [Set.ofPred_forall] using
            isClosed_iInter fun i : Fin m => isClosed_le continuous_const (continuous_apply i)
        have h2 : IsClosed {y : Fin m → ℝ | ∑ i, y i = 1} :=
          isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
        exact h1.inter h2
      have hΔ_sub : Δ ⊆ Set.Icc (0 : Fin m → ℝ) (fun _ => 1) := by
        intro y hy
        refine ⟨hy.1, fun i => ?_⟩
        rw [← hy.2]
        exact Finset.single_le_sum (fun k _ => hy.1 k) (Finset.mem_univ i)
      have hΔ_compact : IsCompact Δ := isCompact_Icc.of_isClosed_subset hΔ_closed hΔ_sub
      have hK_convex : Convex ℝ K := hΔ_convex.linear_image T
      have hK_compact : IsCompact K := hΔ_compact.image T.continuous_of_finiteDimensional
      have hC_convex : Convex ℝ C := by
        intro z₁ hz₁ z₂ hz₂ a b ha hb _ j
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hz₁ j))
          (mul_nonpos_of_nonneg_of_nonpos hb (hz₂ j))
      have hC_closed : IsClosed C := by
        show IsClosed {z : Fin n → ℝ | ∀ j, z j ≤ 0}
        simpa only [Set.ofPred_forall] using
          isClosed_iInter fun j : Fin n => isClosed_le (continuous_apply j) continuous_const
      have hDisj : Disjoint K C := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ hzC
        have hy0 : y = 0 := h y hy.1 hzC
        have hsum0 : ∑ i, y i = 0 := by simp [hy0]
        linarith [hy.2]
      obtain ⟨f, u, v, hfK, huv, hfC⟩ :=
        geometric_hahn_banach_compact_closed hK_convex hK_compact hC_convex hC_closed hDisj
      have hv_neg : v < 0 := by
        have h0C : (0 : Fin n → ℝ) ∈ C := fun _ => le_rfl
        simpa using hfC 0 h0C
      have hu_neg : u < 0 := lt_trans huv hv_neg
      let x : Fin n → ℝ := fun j => -f (Pi.single j 1)
      have hfx : ∀ z : Fin n → ℝ, -f z = ∑ j, z j * x j := by
        intro z
        have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℝ) := by
          ext k
          simp [Pi.single_apply]
        conv_lhs => rw [hz]
        simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_neg_distrib, mul_neg, x]
      have hx_nonneg : ∀ j, 0 ≤ x j := by
        intro j
        by_contra hxj
        push Not at hxj
        let t : ℝ := (|v| + 1) / (-x j)
        have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hxj)
        let z : Fin n → ℝ := (-t) • Pi.single j (1 : ℝ)
        have hzC : z ∈ C := by
          intro k
          simp only [z, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs
          · linarith
          · simp
        have hfz : v < f z := hfC z hzC
        have hfz_eq : f z = t * x j := by
          simp only [z, map_smul, smul_eq_mul, x]
          ring
        have htx : t * x j = -(|v| + 1) := by
          dsimp only [t]
          have hne : x j ≠ 0 := hxj.ne
          field_simp
        have hle : -(|v| + 1) ≤ v := by linarith [neg_abs_le v]
        linarith
      have hAx_gt : ∀ i, -u < A.mulVec x i := by
        intro i
        let ei : Fin m → ℝ := Pi.single i 1
        have heiΔ : ei ∈ Δ := by
          refine ⟨fun k => ?_, ?_⟩
          · simp only [ei, Pi.single_apply]
            split_ifs <;> norm_num
          · simp [ei]
        have hTeiK : T ei ∈ K := ⟨ei, heiΔ, rfl⟩
        have hlt : f (T ei) < u := hfK (T ei) hTeiK
        have hval : -f (T ei) = A.mulVec x i := by
          rw [hfx (T ei)]
          simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            ei, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        linarith
      let M : ℝ := 1 + ∑ i : Fin m, ∑ j : Fin n, |A i j|
      have hM_pos : 0 < M := by
        have hsum_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith
      let ε : ℝ := (-u) / (2 * M)
      have hε_pos : 0 < ε := div_pos (neg_pos.mpr hu_neg) (by positivity)
      refine ⟨fun j => x j + ε, fun j => by linarith [hx_nonneg j], fun i => ?_⟩
      have hrow : A.mulVec (fun j => x j + ε) i = A.mulVec x i + ε * ∑ j, A i j := by
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have habs_le : |∑ j, A i j| ≤ M := by
        have h1 : |∑ j, A i j| ≤ ∑ j, |A i j| := Finset.abs_sum_le_sum_abs _ _
        have h2 : ∑ j, |A i j| ≤ ∑ k : Fin m, ∑ j : Fin n, |A k j| :=
          Finset.single_le_sum (f := fun k => ∑ j : Fin n, |A k j|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
        linarith
      have hpert : -(ε * ∑ j, A i j) ≤ (-u) / 2 := by
        have h1 : -(ε * ∑ j, A i j) ≤ ε * |∑ j, A i j| := by
          have := neg_le_abs (∑ j, A i j)
          nlinarith
        have h2 : ε * |∑ j, A i j| ≤ ε * M := mul_le_mul_of_nonneg_left habs_le hε_pos.le
        have h3 : ε * M = (-u) / 2 := by
          dsimp only [ε]
          field_simp
        linarith
      linarith [hAx_gt i]
