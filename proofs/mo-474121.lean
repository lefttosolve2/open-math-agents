import OMAStatements.S_mo_474121

/-!
# Convexity of level-one norms and non-convexity of level-two norms

We prove `OMA.S_mo_474121.main`:
1. Both the `L^1` and `L^2` norms of the scaled level-one signature `a ↦ (a i * p i)` are convex
   on `univ` by the triangle and Cauchy-Schwarz inequalities.
2. For the closed unit square path `p = ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]`, the scaled
   level-two signature simplifies to `[[0, a₀ a₁], [-a₀ a₁, 0]]`, so both the `L^1` and `L^2`
   norms vanish at `![1, 0]` and `![0, 1]` while strictly positive at `![1/2, 1/2]`.
-/

open Set OMA.S_mo_474121

namespace OMA.P_mo_474121

private lemma levelOne_l1_convex (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ univ (fun a => ∑ i, |levelOne p a i|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have heq : levelOne p (a • x + b • y) i = a * levelOne p x i + b * levelOne p y i := by
    dsimp [levelOne]
    ring
  rw [heq]
  calc
    |a * levelOne p x i + b * levelOne p y i|
      ≤ |a * levelOne p x i| + |b * levelOne p y i| := abs_add_le _ _
    _ = a * |levelOne p x i| + b * |levelOne p y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma levelOne_l2_convex (d : ℕ) (p : Fin d → ℝ) :
    ConvexOn ℝ univ (fun a => Real.sqrt (oneNormSq (levelOne p a))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  let u : Fin d → ℝ := fun i => a * levelOne p x i
  let v : Fin d → ℝ := fun i => b * levelOne p y i
  have hlhs : oneNormSq (levelOne p (a • x + b • y)) = ∑ i, (u i + v i) ^ 2 := by
    unfold oneNormSq levelOne
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [u, v, levelOne]
    ring
  have hu_norm : Real.sqrt (∑ i, u i ^ 2) = a * Real.sqrt (oneNormSq (levelOne p x)) := by
    have hsum : ∑ i, u i ^ 2 = a ^ 2 * oneNormSq (levelOne p x) := by
      unfold oneNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [u]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have hv_norm : Real.sqrt (∑ i, v i ^ 2) = b * Real.sqrt (oneNormSq (levelOne p y)) := by
    have hsum : ∑ i, v i ^ 2 = b ^ 2 * oneNormSq (levelOne p y) := by
      unfold oneNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [v]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  dsimp only
  rw [hlhs, ← hu_norm, ← hv_norm, Real.sqrt_le_left (by positivity)]
  have hcs : ∑ i, u i * v i ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hexp : ∑ i, (u i + v i) ^ 2 = (∑ i, u i ^ 2) + 2 * (∑ i, u i * v i) + (∑ i, v i ^ 2) := by
    simp_rw [add_sq, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    have h2 : ∑ i, 2 * u i * v i = ∑ i, 2 * (u i * v i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
  rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith

private def squareLoop (k : Fin 4) (i : Fin 2) : ℝ :=
  if k.val = 0 ∧ i.val = 0 then 1
  else if k.val = 1 ∧ i.val = 1 then 1
  else if k.val = 2 ∧ i.val = 0 then -1
  else if k.val = 3 ∧ i.val = 1 then -1
  else 0

private lemma squareLoop_coeff (i j : Fin 2) :
    (∑ k : Fin 4, ((squareLoop k i * squareLoop k j) / 2 +
      ∑ l ∈ Finset.univ.filter (fun l : Fin 4 => k < l), squareLoop k i * squareLoop l j)) =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    · simp [Fin.sum_univ_four, Finset.sum_filter, squareLoop]
      try norm_num

private lemma levelTwo_squareLoop (a : Fin 2 → ℝ) (i j : Fin 2) :
    levelTwo squareLoop a i j =
      if i = 0 ∧ j = 1 then a 0 * a 1
      else if i = 1 ∧ j = 0 then -(a 0 * a 1)
      else 0 := by
  rw [levelTwo, squareLoop_coeff]
  fin_cases i <;> fin_cases j <;> (simp; try ring)

end OMA.P_mo_474121

/-- Proof of `OMA.S_mo_474121.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_474121.main := by
  refine ⟨fun d p => ⟨OMA.P_mo_474121.levelOne_l1_convex d p,
    OMA.P_mo_474121.levelOne_l2_convex d p⟩, ?_⟩
  refine ⟨OMA.P_mo_474121.squareLoop, ?_, ?_⟩
  · intro hc
    have hmid := hc.2 (mem_univ (![(1 : ℝ), 0])) (mem_univ (![(0 : ℝ), 1]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hx : (∑ i : Fin 2, ∑ j : Fin 2,
        |levelTwo OMA.P_mo_474121.squareLoop ![(1 : ℝ), 0] i j|) = 0 := by
      simp [OMA.P_mo_474121.levelTwo_squareLoop]
    have hy : (∑ i : Fin 2, ∑ j : Fin 2,
        |levelTwo OMA.P_mo_474121.squareLoop ![(0 : ℝ), 1] i j|) = 0 := by
      simp [OMA.P_mo_474121.levelTwo_squareLoop]
    have havg : (1 / 2 : ℝ) • ![(1 : ℝ), 0] + (1 / 2 : ℝ) • ![(0 : ℝ), 1] = ![1 / 2, 1 / 2] := by
      ext i; fin_cases i <;> simp
    have hm : (∑ i : Fin 2, ∑ j : Fin 2,
        |levelTwo OMA.P_mo_474121.squareLoop ![1 / 2, 1 / 2] i j|) = 1 / 2 := by
      simp [OMA.P_mo_474121.levelTwo_squareLoop]
      norm_num
    dsimp only at hmid
    rw [havg, hm, hx, hy] at hmid
    simp only [smul_eq_mul] at hmid
    linarith
  · intro hc
    have hmid := hc.2 (mem_univ (![(1 : ℝ), 0])) (mem_univ (![(0 : ℝ), 1]))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hx : Real.sqrt (twoNormSq (levelTwo OMA.P_mo_474121.squareLoop ![(1 : ℝ), 0])) = 0 := by
      simp [twoNormSq, OMA.P_mo_474121.levelTwo_squareLoop]
    have hy : Real.sqrt (twoNormSq (levelTwo OMA.P_mo_474121.squareLoop ![(0 : ℝ), 1])) = 0 := by
      simp [twoNormSq, OMA.P_mo_474121.levelTwo_squareLoop]
    have havg : (1 / 2 : ℝ) • ![(1 : ℝ), 0] + (1 / 2 : ℝ) • ![(0 : ℝ), 1] = ![1 / 2, 1 / 2] := by
      ext i; fin_cases i <;> simp
    have hm : Real.sqrt (twoNormSq (levelTwo OMA.P_mo_474121.squareLoop ![1 / 2, 1 / 2])) =
        Real.sqrt (1 / 8) := by
      simp [twoNormSq, OMA.P_mo_474121.levelTwo_squareLoop]
      norm_num
    dsimp only at hmid
    rw [havg, hm, hx, hy] at hmid
    simp only [smul_eq_mul] at hmid
    have hpos : 0 < Real.sqrt (1 / 8 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    linarith
