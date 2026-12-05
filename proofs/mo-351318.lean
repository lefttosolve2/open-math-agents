import OMAStatements.S_mo_351318
import Mathlib

/-!
Expand the objective along a line: f(x + t v) = f(x) + t L + t^2 S with S >= 0. A feasible
minimiser therefore has zero linear change in every admissible direction (it is a candidate).
Two candidates with the same zero pattern are equal (strict convexity), so there are finitely
many candidates. A feasible minimiser exists by compactness of a sublevel set, which gives
the existence of a candidate and the equivalence of the two minimality notions.
-/

open OMA.S_mo_351318 in
theorem OMA.solution : type_of% @OMA.S_mo_351318.main := by
  intro m n E f a b ha hfeas
  -- (A) expansion along a line
  have hA : ∀ x v : Fin n → ℝ, ∀ t : ℝ, objective a b (x + t • v) =
      objective a b x + t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i) ^ 2 := by
    intro x v t
    unfold objective linearChange
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- (B) a feasible minimiser is a candidate
  have hB : ∀ x, Feasible E f x → (∀ y, Feasible E f y → objective a b x ≤ objective a b y) →
      Candidate E f a b x := by
    intro x hx hmin
    refine ⟨hx, fun v hv hz => ?_⟩
    have heps : ∀ s : Finset (Fin n), ∃ ε > 0, ∀ i ∈ s, ∀ t : ℝ, |t| ≤ ε → 0 ≤ x i + t * v i := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert j s _ ih =>
        obtain ⟨ε, hε, h⟩ := ih
        have hj : ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → 0 ≤ x j + t * v j := by
          rcases (hx.2 j).eq_or_lt with h0 | h0
          · refine ⟨1, one_pos, fun t _ => ?_⟩
            rw [hz j h0.symm, mul_zero]
            linarith
          · refine ⟨x j / (|v j| + 1), by positivity, fun t ht => ?_⟩
            have h1 : |t * v j| ≤ x j := by
              rw [abs_mul]
              calc |t| * |v j| ≤ x j / (|v j| + 1) * |v j| := by gcongr
                _ ≤ x j := by
                  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                  nlinarith [abs_nonneg (v j)]
            linarith [neg_abs_le (t * v j)]
        obtain ⟨δ, hδ, hj⟩ := hj
        refine ⟨min ε δ, lt_min hε hδ, fun i hi t ht => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hj t (ht.trans (min_le_right _ _))
        · exact h i hi t (ht.trans (min_le_left _ _))
    obtain ⟨ε, hε, hεx⟩ := heps Finset.univ
    have hfe : ∀ t : ℝ, |t| ≤ ε → Feasible E f (x + t • v) := by
      intro t ht
      refine ⟨?_, fun i => ?_⟩
      · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv, smul_zero, add_zero, hx.1]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hεx i (Finset.mem_univ i) t ht
    have hS0 : 0 ≤ ∑ i, a i * (v i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
    have key : ∀ t : ℝ, |t| ≤ ε →
        0 ≤ t * linearChange a b x v + t ^ 2 * ∑ i, a i * (v i) ^ 2 := by
      intro t ht
      have h1 := hmin _ (hfe t ht)
      rw [hA] at h1
      linarith
    generalize linearChange a b x v = L at key ⊢
    generalize ∑ i, a i * (v i) ^ 2 = S at key hS0
    by_contra hL0
    obtain ⟨s, hs⟩ : ∃ s, s = min (ε / (|L| + 1)) (1 / (S + 1)) := ⟨_, rfl⟩
    have hs0 : 0 < s := hs ▸ lt_min (by positivity) (by positivity)
    have hs1 : s ≤ ε / (|L| + 1) := hs ▸ min_le_left _ _
    have hs2 : s ≤ 1 / (S + 1) := hs ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hs1 hs2
    have ht : |(-(s * L))| ≤ ε := by
      rw [abs_neg, abs_mul, abs_of_pos hs0]
      nlinarith [abs_nonneg L]
    have h2 := key _ ht
    have hL2 : 0 < L ^ 2 := lt_of_le_of_ne (sq_nonneg L) (Ne.symm (pow_ne_zero 2 hL0))
    nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_pos hs0 hL2).le, mul_pos (mul_pos hs0 hL2) hs0]
  -- (C) uniqueness of a candidate with a given zero pattern
  have hC : ∀ x y, Candidate E f a b x → Candidate E f a b y → (∀ i, x i = 0 ↔ y i = 0) →
      x = y := by
    intro x y hx hy hxy
    have hv : E.mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hx.1.1, hy.1.1, sub_self]
    have h1 := hx.2 (x - y) hv (fun i hi => by simp [hi, (hxy i).1 hi])
    have h2 := hy.2 (x - y) hv (fun i hi => by simp [hi, (hxy i).2 hi])
    unfold linearChange at h1 h2
    have h3 : ∑ i, 2 * a i * (x i - y i) ^ 2 = 0 := by
      have : ∑ i, 2 * a i * (x i - y i) ^ 2 = ∑ i, 2 * (a i * x i - b i) * (x - y) i -
          ∑ i, 2 * (a i * y i - b i) * (x - y) i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.sub_apply]
        ring
      rw [this, h1, h2, sub_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (by linarith [ha i]) (sq_nonneg _))] at h3
    funext i
    have h4 := h3 i (Finset.mem_univ i)
    have h5 : (x i - y i) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · have := ha i
        linarith
      · exact h
    exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5)
  -- finiteness
  have hfin : {x | Candidate E f a b x}.Finite := by
    have hinj : Set.InjOn (fun x : Fin n → ℝ => Finset.univ.filter fun i => x i ≠ 0)
        {x | Candidate E f a b x} := by
      intro x hx y hy hxy
      refine hC x y hx hy fun i => ?_
      have := Finset.ext_iff.1 hxy i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact not_iff_not.1 this
    exact Set.Finite.of_finite_image (Set.toFinite _) hinj
  -- (D) existence of a feasible minimiser
  have hD : ∃ x, Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y := by
    obtain ⟨x0, hx0⟩ := hfeas
    obtain ⟨M, hM⟩ : ∃ M, M = objective a b x0 + ∑ i, (b i) ^ 2 / a i := ⟨_, rfl⟩
    have hsq : ∀ x : Fin n → ℝ, objective a b x =
        ∑ i, (a i * (x i - b i / a i) ^ 2 - (b i) ^ 2 / a i) := by
      intro x
      unfold objective
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (ha i).ne'
      linear_combination (2 * x i * b i - b i ^ 2 / a i) * (mul_inv_cancel₀ this)
    have hcont : Continuous (fun x : Fin n → ℝ => objective a b x) := by
      unfold objective
      fun_prop
    let K := {x : Fin n → ℝ | Feasible E f x ∧ objective a b x ≤ objective a b x0}
    have hclosed : IsClosed K := by
      have h1 : IsClosed {x : Fin n → ℝ | E.mulVec x = f} :=
        isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_const
      have h2 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
        have : {x : Fin n → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by
          ext x
          simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h3 : IsClosed {x : Fin n → ℝ | objective a b x ≤ objective a b x0} :=
        isClosed_le hcont continuous_const
      exact (h1.inter h2).inter h3
    have hbox : K ⊆ Set.univ.pi (fun i => Set.Icc (b i / a i - Real.sqrt (M / a i))
        (b i / a i + Real.sqrt (M / a i))) := by
      intro x hx i _
      have hx' : Feasible E f x ∧ objective a b x ≤ objective a b x0 := hx
      have h1 : a i * (x i - b i / a i) ^ 2 ≤ ∑ j, a j * (x j - b j / a j) ^ 2 :=
        Finset.single_le_sum (f := fun j => a j * (x j - b j / a j) ^ 2)
          (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (Finset.mem_univ i)
      have h2 := hsq x
      rw [Finset.sum_sub_distrib] at h2
      have h3 := hx'.2
      have hj' : (x i - b i / a i) ^ 2 ≤ M / a i := by
        rw [le_div_iff₀ (ha i)]
        linarith
      have := Real.abs_le_sqrt hj'
      rw [abs_le] at this
      constructor <;> linarith [this.1, this.2]
    have hK : IsCompact K :=
      (isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset hclosed hbox
    obtain ⟨xs, hxs, hmin⟩ := hK.exists_isMinOn
      ⟨x0, (⟨hx0, le_rfl⟩ : Feasible E f x0 ∧ objective a b x0 ≤ objective a b x0)⟩
      hcont.continuousOn
    have hxs' : Feasible E f xs ∧ objective a b xs ≤ objective a b x0 := hxs
    refine ⟨xs, hxs'.1, fun y hy => ?_⟩
    rcases le_or_gt (objective a b y) (objective a b x0) with h | h
    · exact isMinOn_iff.1 hmin y (⟨hy, h⟩ : Feasible E f y ∧ objective a b y ≤ objective a b x0)
    · exact hxs'.2.trans h.le
  obtain ⟨xs, hxs, hxmin⟩ := hD
  refine ⟨⟨xs, hB xs hxs hxmin⟩, hfin, fun x => ⟨fun ⟨hx, hmx⟩ =>
    ⟨hB x hx hmx, fun y hy => hmx y hy.1⟩, fun ⟨hx, hmx⟩ =>
    ⟨hx.1, fun y hy => (hmx xs (hB xs hxs hxmin)).trans (hxmin y hy)⟩⟩⟩
