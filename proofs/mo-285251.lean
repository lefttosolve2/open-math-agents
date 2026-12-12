import OMAStatements.S_mo_285251

namespace OMA.P_mo_285251

open OMA.S_mo_285251

private lemma part1 :
    ∀ (x0 a b t w : ℝ),
      HasDerivAt (fun w' => gbmCoord x0 a b t w') (b * gbmCoord x0 a b t w) w ∧
      HasDerivAt (fun w' => b * gbmCoord x0 a b t w') (b ^ 2 * gbmCoord x0 a b t w) w ∧
      HasDerivAt (fun t' => gbmCoord x0 a b t' w) ((a - b ^ 2 / 2) * gbmCoord x0 a b t w) t ∧
      (a - b ^ 2 / 2) * gbmCoord x0 a b t w + (1 / 2 : ℝ) * (b ^ 2 * gbmCoord x0 a b t w) =
        a * gbmCoord x0 a b t w := by
  intro x0 a b t w
  have hw_arg : HasDerivAt (fun w' => (a - b ^ 2 / 2) * t + b * w') b w := by
    have h1 : HasDerivAt (fun w' => b * w') (b * 1) w := (hasDerivAt_id w).const_mul b
    have h2 : HasDerivAt (fun w' => (a - b ^ 2 / 2) * t + b * w') (b * 1) w :=
      h1.const_add ((a - b ^ 2 / 2) * t)
    simpa [mul_one] using h2
  have hw_exp : HasDerivAt (fun w' => Real.exp ((a - b ^ 2 / 2) * t + b * w'))
      (Real.exp ((a - b ^ 2 / 2) * t + b * w) * b) w :=
    hw_arg.exp
  have hw1 : HasDerivAt (fun w' => gbmCoord x0 a b t w') (b * gbmCoord x0 a b t w) w := by
    have h := hw_exp.const_mul x0
    have heq : x0 * (Real.exp ((a - b ^ 2 / 2) * t + b * w) * b) = b * gbmCoord x0 a b t w := by
      unfold gbmCoord; ring
    rw [← heq]
    exact h
  have hw2 : HasDerivAt (fun w' => b * gbmCoord x0 a b t w') (b ^ 2 * gbmCoord x0 a b t w) w := by
    have h := hw1.const_mul b
    have heq : b * (b * gbmCoord x0 a b t w) = b ^ 2 * gbmCoord x0 a b t w := by ring
    rw [← heq]
    exact h
  have ht_arg : HasDerivAt (fun t' => (a - b ^ 2 / 2) * t' + b * w) (a - b ^ 2 / 2) t := by
    have h1 : HasDerivAt (fun t' => (a - b ^ 2 / 2) * t') ((a - b ^ 2 / 2) * 1) t :=
      (hasDerivAt_id t).const_mul (a - b ^ 2 / 2)
    have h2 : HasDerivAt (fun t' => (a - b ^ 2 / 2) * t' + b * w) ((a - b ^ 2 / 2) * 1) t :=
      h1.add_const (b * w)
    simpa [mul_one] using h2
  have ht1 : HasDerivAt (fun t' => gbmCoord x0 a b t' w)
      ((a - b ^ 2 / 2) * gbmCoord x0 a b t w) t := by
    have h := (ht_arg.exp).const_mul x0
    have heq : x0 * (Real.exp ((a - b ^ 2 / 2) * t + b * w) * (a - b ^ 2 / 2)) =
        (a - b ^ 2 / 2) * gbmCoord x0 a b t w := by
      unfold gbmCoord; ring
    rw [← heq]
    exact h
  refine ⟨hw1, hw2, ht1, by ring⟩

private lemma elemMat_sq_entry {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (r s i j : Fin N) :
    ((B r s • elemMat r s) * (B r s • elemMat r s)) i j =
      if i = r ∧ r = s ∧ j = s then (B r s) ^ 2 else 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin N,
      (B r s • elemMat r s) i k * (B r s • elemMat r s) k j =
        if k = s ∧ i = r ∧ k = r ∧ j = s then (B r s) ^ 2 else 0 := by
    intro k
    simp only [Matrix.smul_apply, smul_eq_mul, elemMat]
    by_cases h1 : i = r ∧ k = s
    · by_cases h2 : k = r ∧ j = s
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1.2, h1.1, h2.1, h2.2⟩]; ring
      · have hneg : ¬ (k = s ∧ i = r ∧ k = r ∧ j = s) := fun h => h2 ⟨h.2.2.1, h.2.2.2⟩
        rw [if_pos h1, if_neg h2, if_neg hneg]; ring
    · have hneg : ¬ (k = s ∧ i = r ∧ k = r ∧ j = s) := fun h => h1 ⟨h.2.1, h.1⟩
      rw [if_neg h1, if_neg hneg]; ring
  simp_rw [hterm]
  by_cases hrs : i = r ∧ r = s ∧ j = s
  · rcases hrs with ⟨hi, hrs', hj⟩
    subst hi; subst hrs'; subst hj
    rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  · rw [if_neg hrs]
    refine Finset.sum_eq_zero ?_
    intro k _
    have hneg : ¬ (k = s ∧ i = r ∧ k = r ∧ j = s) := by
      rintro ⟨rfl, rfl, hkr, rfl⟩
      exact hrs ⟨rfl, hkr.symm, rfl⟩
    rw [if_neg hneg]

private lemma part2 :
    ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℝ),
      (∑ r : Fin N, ∑ s : Fin N, (B r s • elemMat r s) * (B r s • elemMat r s)) =
        Matrix.diagonal (fun i : Fin N => (B i i) ^ 2) := by
  intro N B
  ext i j
  simp only [Matrix.sum_apply, elemMat_sq_entry, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hsi
        simp [hsi.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · intro r _ hri
      refine Finset.sum_eq_zero ?_
      intro s _
      simp [hri.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hij]
    refine Finset.sum_eq_zero ?_
    intro r _
    refine Finset.sum_eq_zero ?_
    intro s _
    have hneg : ¬ (i = r ∧ r = s ∧ j = s) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact hij rfl
    rw [if_neg hneg]

private lemma part3 :
    ∀ (u v w : ℝ), u ≠ v →
      expUT2 u v w 0 = 1 ∧
      ∀ (t : ℝ) (i j : Fin 2),
        HasDerivAt (fun t' => expUT2 u v w t' i j)
          ((matUT2 u v w * expUT2 u v w t) i j) t := by
  intro u v w huv
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [expUT2]
  · intro t i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hfn : (fun t' => expUT2 u v w t' 0 0) = (fun t' => Real.exp (t' * u)) := by
        ext t'; simp [expUT2]
      have hval : (matUT2 u v w * expUT2 u v w t) 0 0 = Real.exp (t * u) * (1 * u) := by
        simp [Matrix.mul_apply, matUT2, expUT2]; ring
      rw [hfn, hval]
      exact ((hasDerivAt_id t).mul_const u).exp
    · have hfn : (fun t' => expUT2 u v w t' 0 1) =
          (fun t' => w * (Real.exp (t' * u) - Real.exp (t' * v)) / (u - v)) := by
        ext t'; simp [expUT2]
      have hval : (matUT2 u v w * expUT2 u v w t) 0 1 =
          w * (Real.exp (t * u) * (1 * u) - Real.exp (t * v) * (1 * v)) / (u - v) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, matUT2, expUT2]
        field_simp [huv0]
        ring
      rw [hfn, hval]
      have hu : HasDerivAt (fun t' => Real.exp (t' * u)) (Real.exp (t * u) * (1 * u)) t :=
        ((hasDerivAt_id t).mul_const u).exp
      have hv : HasDerivAt (fun t' => Real.exp (t' * v)) (Real.exp (t * v) * (1 * v)) t :=
        ((hasDerivAt_id t).mul_const v).exp
      exact ((hu.sub hv).const_mul w).div_const (u - v)
    · have hfn : (fun t' => expUT2 u v w t' 1 0) = (fun _ => (0 : ℝ)) := by
        ext t'; simp [expUT2]
      have hval : (matUT2 u v w * expUT2 u v w t) 1 0 = 0 := by
        simp [Matrix.mul_apply, matUT2, expUT2]
      rw [hfn, hval]
      exact hasDerivAt_const t (0 : ℝ)
    · have hfn : (fun t' => expUT2 u v w t' 1 1) = (fun t' => Real.exp (t' * v)) := by
        ext t'; simp [expUT2]
      have hval : (matUT2 u v w * expUT2 u v w t) 1 1 = Real.exp (t * v) * (1 * v) := by
        simp [Matrix.mul_apply, matUT2, expUT2]; ring
      rw [hfn, hval]
      exact ((hasDerivAt_id t).mul_const v).exp

private lemma part4 :
    ∀ (w : ℝ), w ≠ 0 →
      ∃ d01 : ℝ,
        HasDerivAt (fun u => expUT2 u 0 w 1 0 1) d01 1 ∧
        d01 ≠ (elemMat (0 : Fin 2) 0 * expUT2 1 0 w 1) 0 1 := by
  intro w hw
  refine ⟨w, ?_, ?_⟩
  · have hfn : (fun u : ℝ => expUT2 u 0 w 1 0 1) = (fun u : ℝ => w * (Real.exp u - 1) / u) := by
      ext u
      simp [expUT2]
    rw [hfn]
    have hnum : HasDerivAt (fun u => w * (Real.exp u - 1)) (w * Real.exp 1) 1 := by
      have h1 : HasDerivAt (fun u => Real.exp u - 1) (Real.exp 1) 1 :=
        (Real.hasDerivAt_exp 1).sub_const 1
      exact h1.const_mul w
    have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-1) 1 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
          t⁻¹ • ((1 + t)⁻¹ - (1 : ℝ)⁻¹) = -(1 + t)⁻¹ := by
        have hopen : IsOpen {t : ℝ | 1 + t ≠ 0} :=
          isOpen_ne.preimage (continuous_const.add continuous_id)
        have hmem : {t : ℝ | 1 + t ≠ 0} ∈ nhds (0 : ℝ) :=
          hopen.mem_nhds (by norm_num)
        filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht0
        have ht0' : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
        simp only [smul_eq_mul, inv_one]
        field_simp [ht0', ht1]
        ring
      refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      have hcont : ContinuousAt (fun t : ℝ => -(1 + t)⁻¹) 0 :=
        ((continuousAt_const.add continuousAt_id).inv₀ (by norm_num)).neg
      have htend : Filter.Tendsto (fun t : ℝ => -(1 + t)⁻¹) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhds (-(1 + (0 : ℝ))⁻¹)) :=
        hcont.tendsto.mono_left nhdsWithin_le_nhds
      simpa using htend
    have hmul : HasDerivAt (fun u : ℝ => w * (Real.exp u - 1) * u⁻¹)
        ((w * Real.exp 1) * (1 : ℝ)⁻¹ + (w * (Real.exp 1 - 1)) * (-1)) 1 :=
      hnum.mul hinv
    have hdiv_fn : (fun u : ℝ => w * (Real.exp u - 1) / u) =
        (fun u : ℝ => w * (Real.exp u - 1) * u⁻¹) := by
      ext u; rw [div_eq_mul_inv]
    rw [hdiv_fn]
    have heq : (w * Real.exp 1) * (1 : ℝ)⁻¹ + (w * (Real.exp 1 - 1)) * (-1) = w := by ring
    rw [heq] at hmul
    exact hmul
  · have hrhs : (elemMat (0 : Fin 2) 0 * expUT2 1 0 w 1) 0 1 = w * (Real.exp 1 - 1) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, elemMat, expUT2]
    rw [hrhs]
    have hexp2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    intro heq
    have h1 : w * (Real.exp 1 - 2) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h0 | h2
    · exact hw h0
    · linarith

private lemma part5 :
    (∀ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
        IsUpperTri2 A → IsUpperTri2 B → IsUpperTri2 C → IsUpperTri2 D →
        matComm (matComm A B) (matComm C D) = 0) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsTraceless2 A →
        ∃ (X1 Y1 X2 Y2 X3 Y3 : Matrix (Fin 2) (Fin 2) ℝ),
          IsTraceless2 X1 ∧ IsTraceless2 Y1 ∧
          IsTraceless2 X2 ∧ IsTraceless2 Y2 ∧
          IsTraceless2 X3 ∧ IsTraceless2 Y3 ∧
          A = matComm X1 Y1 + matComm X2 Y2 + matComm X3 Y3) := by
  constructor
  · intro A B C D hA hB hC hD
    unfold IsUpperTri2 at hA hB hC hD
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matComm, Matrix.mul_apply, Fin.sum_univ_two, hA, hB, hC, hD] <;> ring
  · intro A hA
    unfold IsTraceless2 at hA
    let a : ℝ := A 0 0
    let b : ℝ := A 0 1
    let c : ℝ := A 1 0
    let X1 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then a else 0
    let Y1 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
    let X2 : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j => if i = 0 ∧ j = 0 then (1 / 2 : ℝ) else if i = 1 ∧ j = 1 then -(1 / 2 : ℝ) else 0
    let Y2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then b else 0
    let X3 : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j => if i = 0 ∧ j = 0 then -(1 / 2 : ℝ) else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0
    let Y3 : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then c else 0
    refine ⟨X1, Y1, X2, Y2, X3, Y3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [IsTraceless2, X1]
    · simp [IsTraceless2, Y1]
    · simp [IsTraceless2, X2]
    · simp [IsTraceless2, Y2]
    · simp [IsTraceless2, X3]
    · simp [IsTraceless2, Y3]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, matComm, Matrix.add_apply, Matrix.sub_apply,
          Matrix.mul_apply, Fin.sum_univ_two]
      · simp [X1, Y1, X2, Y2, X3, Y3, a]
      · simp [X1, Y1, X2, Y2, X3, Y3, b]; ring
      · simp [X1, Y1, X2, Y2, X3, Y3, c]; ring
      · simp [X1, Y1, X2, Y2, X3, Y3, a]
        linarith

end OMA.P_mo_285251

theorem OMA.solution : type_of% @OMA.S_mo_285251.main :=
  ⟨OMA.P_mo_285251.part1,
   OMA.P_mo_285251.part2,
   OMA.P_mo_285251.part3,
   OMA.P_mo_285251.part4,
   OMA.P_mo_285251.part5⟩
