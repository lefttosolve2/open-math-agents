import OMAStatements.S_mo_244255
import Mathlib

-- Problem: mo-244255
-- Upstream: https://mathoverflow.net/questions/244255
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_244255

open S_mo_244255 MeasureTheory Filter Topology

private theorem zero_mem_shifts (r : ℕ) : (0 : ℤ) ∈ shifts r := by
  simp [shifts]

private theorem inside_zero {r : ℕ} {j : ℤ} (hj : j ∈ shifts r) : inside r j 0 := by
  refine ⟨hj, zero_mem_shifts r, ?_⟩
  simpa only [sub_zero, abs_le] using (Finset.mem_Icc.mp hj)

private theorem coded_sum (r : ℕ) (f : ℤ → ℝ) :
    (∑ j ∈ shifts r, coded j * f j) = f 0 := by
  classical
  rw [Finset.sum_eq_single 0]
  · simp [coded]
  · intro j _ hj
    simp [coded, hj]
  · exact fun h => (h (zero_mem_shifts r)).elim

theorem row_coded (r : ℕ) (B : Table) : row r coded B = B 0 0 :=
  coded_sum r (fun j => B j 0)

theorem norm_coded (r : ℕ) (w : ℤ → ℝ) (B : Table) :
    normRow r coded w B = ∑ j ∈ shifts r, w j * B j 0 := by
  unfold normRow
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [coded_sum]

theorem coeff_transpose (φ : ℝ → ℝ) (j k : ℤ) :
    transposeTable (coeff φ) j k =
      ∫ x : ℝ, φ x * φ (x - j) * deriv φ (x - k) := by
  unfold transposeTable coeff
  congr 1
  funext x
  ring

private theorem shifted_derivative {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (c x : ℝ) :
    HasDerivAt (fun y => φ (y - c)) (deriv φ (x - c)) x := by
  simpa [Function.comp_def] using
    (hφ (x - c)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const c)

theorem sum_coeff (φ : ℝ → ℝ) (hφ : Regular φ) (j k : ℤ) :
    first φ j k + coeff φ j k + coeff φ k j = 0 := by
  let f₁ : ℝ → ℝ := fun x => deriv φ x * φ (x - j) * φ (x - k)
  let f₂ : ℝ → ℝ := fun x => φ x * deriv φ (x - j) * φ (x - k)
  let f₃ : ℝ → ℝ := fun x => φ x * deriv φ (x - k) * φ (x - j)
  obtain ⟨hd, hr⟩ := hφ
  obtain ⟨h₁, h₂, hb, ht⟩ := hr j k
  have h₃ : Integrable f₃ := (hr k j).2.1
  have hderiv (x : ℝ) : HasDerivAt
      (fun y : ℝ => φ y * φ (y - j) * φ (y - k))
      ((f₁ x + f₂ x) + f₃ x) x := by
    have heq : (deriv φ x * φ (x - j) + φ x * deriv φ (x - j)) * φ (x - k) +
        φ x * φ (x - j) * deriv φ (x - k) = f₁ x + f₂ x + f₃ x := by
      dsimp [f₁, f₂, f₃]
      ring
    rw [← heq]
    exact ((hd x).hasDerivAt.fun_mul (shifted_derivative hd (j : ℝ) x)).fun_mul
      (shifted_derivative hd (k : ℝ) x)
  change Integrable f₁ at h₁
  change Integrable f₂ at h₂
  have h₁₂ : Integrable (fun x => f₁ x + f₂ x) := h₁.add h₂
  have h := integral_of_hasDerivAt_of_tendsto hderiv (h₁₂.add h₃) hb ht
  change (∫ x, (f₁ x + f₂ x) + f₃ x) = 0 - 0 at h
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, sub_zero] at h
  exact h

private theorem inside_swap {r : ℕ} {j k : ℤ} (h : inside r j k) : inside r k j :=
  ⟨h.2.1, h.1, (abs_sub_comm k j).le.trans h.2.2⟩

private theorem refines_transpose {r : ℕ} {a : ℕ → ℝ} {B : Table}
    (hB : Refines r a B) : Refines r a (transposeTable B) := by
  constructor
  · intro j k h
    exact hB.1 k j (fun h' => h (inside_swap h'))
  · intro j k hjk
    unfold transposeTable
    rw [← hB.2 k j (inside_swap hjk)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    ring

private def blend (c d : ℝ) (B D : Table) : Table := fun j k => c * B j k + d * D j k

private theorem refines_blend {r : ℕ} {a : ℕ → ℝ} {B D : Table}
    (hB : Refines r a B) (hD : Refines r a D) (c d : ℝ) :
    Refines r a (blend c d B D) := by
  constructor
  · intro j k hjk
    simp [blend, hB.1 j k hjk, hD.1 j k hjk]
  · intro j k hjk
    unfold blend
    rw [← hB.2 j k hjk, ← hD.2 j k hjk]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring

private theorem norm_blend (r : ℕ) (w : ℤ → ℝ) (B D : Table) (c d : ℝ) :
    normRow r coded w (blend c d B D) =
      c * normRow r coded w B + d * normRow r coded w D := by
  simp only [norm_coded, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold blend
  ring

theorem distinct_output (φ : ℝ → ℝ) (hφ : Regular φ) (r : ℕ) (a : ℕ → ℝ)
    (w : ℤ → ℝ) (hB : Solves r a w (coeff φ)) :
    ∃ U V : Table, Solves r a w U ∧ Solves r a w V ∧
      (∀ j, output U V j j = first φ j j) ∧
      ∃ j k, inside r j k ∧ j ≠ k ∧ output U V j k ≠ first φ j k := by
  let B := coeff φ
  let D := transposeTable B
  have hD : Refines r a D := refines_transpose hB.1
  have hsum (j k : ℤ) : first φ j k + B j k + B k j = 0 := sum_coeff φ hφ j k
  have hcolumn (j : ℤ) : D j 0 = -(B j 0) / 2 := by
    have heq : first φ 0 j = B 0 j := by
      unfold first B coeff
      congr 1
      funext x
      simp only [Int.cast_zero, sub_zero]
      ring
    change B 0 j = -(B j 0) / 2
    linarith [hsum 0 j, heq]
  have hnormB : normRow r coded w B = 1 := hB.2.2
  have hnormD : normRow r coded w D = -(1 : ℝ) / 2 := by
    have h : normRow r coded w D = (-(1 : ℝ) / 2) * normRow r coded w B := by
      rw [norm_coded, norm_coded, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcolumn]
      ring
    simpa [hnormB] using h
  have hzero : B 0 0 = 0 := (row_coded r B).symm.trans hB.2.1
  have hsolve (c d : ℝ) (h : c * 1 + d * (-(1 : ℝ) / 2) = 1) :
      Solves r a w (blend c d B D) := by
    refine ⟨refines_blend hB.1 hD c d, ?_, ?_⟩
    · simp [row_coded, blend, D, transposeTable, hzero]
    · rwa [norm_blend, hnormB, hnormD]
  refine ⟨blend 2 2 B D, blend 0 (-2) B D, hsolve 2 2 (by norm_num),
    hsolve 0 (-2) (by norm_num), ?_, ?_⟩
  · intro j
    dsimp [output, blend, D, transposeTable]
    linarith [hsum j j]
  · have hex : ∃ j ∈ shifts r, B j 0 ≠ D j 0 := by
      by_contra! h
      have heq : normRow r coded w B = normRow r coded w D := by
        simp only [norm_coded]
        exact Finset.sum_congr rfl fun j hj => congrArg (w j * ·) (h j hj)
      linarith
    obtain ⟨j, hj, hne⟩ := hex
    refine ⟨j, 0, inside_zero hj, ?_, ?_⟩
    · intro heq
      subst j
      exact hne rfl
    · intro heq
      change B j 0 ≠ B 0 j at hne
      dsimp [output, blend, D, transposeTable] at heq
      exact hne (by linarith [hsum j 0])

end OMA.Aux_mo_244255

open OMA.S_mo_244255 OMA.Aux_mo_244255 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_244255.main := by
  intro φ hφ
  have hm (i : ℤ) : momentZero φ i = 1 :=
    (integral_sub_right_eq_self φ (i : ℝ)).trans hφ
  refine ⟨fun i => ⟨hm i, ?_⟩, coeff_transpose φ, ?_⟩
  · by_cases hi : i = 0 <;> simp [coded, hm, hi]
  · intro r a w
    constructor
    · intro B
      exact ⟨row_coded r B, by simp [row, hm], norm_coded r w B, by simp [normRow, hm]⟩
    · intro hreg
      constructor
      · funext j k
        unfold output
        linarith [sum_coeff φ hreg j k]
      · by_cases hB : Solves r a w (coeff φ)
        · exact Or.inr (distinct_output φ hreg r a w hB)
        · exact Or.inl hB
