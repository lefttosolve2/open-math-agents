import OMAStatements.S_arxiv_1907_00160

open OMA.S_arxiv_1907_00160
open Matrix Set

namespace SharesCounterexample

private def swapTypes : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def mixedChildren : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private def exclusiveChildren : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 4]
private def acrossChildren : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

private def process : Process 2 2 where
  changeRate := 1
  shareRate := 1
  changeRate_pos := by norm_num
  shareRate_pos := by norm_num
  changeMixed := swapTypes
  changeExclusive := swapTypes
  offspringMixed := mixedChildren
  offspringExclusive := exclusiveChildren
  offspringAcross := acrossChildren
  changeMixed_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [swapTypes]
  changeExclusive_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [swapTypes]
  changeMixed_substochastic := by
    intro i
    fin_cases i <;> norm_num [swapTypes, Fin.sum_univ_two]
  changeExclusive_substochastic := by
    intro i
    fin_cases i <;> norm_num [swapTypes, Fin.sum_univ_two]
  offspringMixed_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [mixedChildren]
  offspringExclusive_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exclusiveChildren]
  offspringAcross_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [acrossChildren]
  decomposes := ⟨0, 0, by norm_num [acrossChildren]⟩
  mixedIrreducible := by
    intro i j
    fin_cases i <;> fin_cases j <;> apply Relation.ReflTransGen.single <;>
      norm_num [swapTypes, mixedChildren]
  exclusiveIrreducible := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      norm_num [swapTypes, exclusiveChildren]
    · apply Relation.ReflTransGen.single
      norm_num [swapTypes, exclusiveChildren]
    · exact Relation.ReflTransGen.refl

private lemma perron : IsPerronRate process.exclusiveGenerator 3 := by
  refine ⟨fun _ => 1, by intro i; norm_num, ?_⟩
  funext i
  fin_cases i <;> norm_num [Process.exclusiveGenerator, process, swapTypes, exclusiveChildren,
    Matrix.mulVec, dotProduct, Matrix.one_apply, Fin.sum_univ_two]

private noncomputable def wave (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then
    (4 / 5) * Real.exp (3 * t) + (3 / 4) * Real.exp (2 * t) -
      (1 / 20) * Real.exp (-2 * t) - 3 / 2
  else
    (8 / 15) * Real.exp (3 * t) + (3 / 4) * Real.exp (2 * t) +
      (1 / 20) * Real.exp (-2 * t) - 4 / 3

private noncomputable def exclusiveWave (t : ℝ) (_ : Fin 2) : ℝ :=
  (4 / 3) * (Real.exp (3 * t) - 1)

private lemma expLinear_deriv (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp

private lemma renewal (c : ℝ) (F G : ℝ → ℝ) (hF0 : F 0 = 0) (hG : Continuous G)
    (hF : ∀ t, HasDerivAt F (G t - c * F t) t) (t : ℝ) :
    F t = ∫ s in 0..t, Real.exp (-c * s) * G (t - s) := by
  have dF (s : ℝ) : HasDerivAt (fun u => Real.exp (c * u) * F u)
      (Real.exp (c * s) * G s) s := by
    have hd := (expLinear_deriv c s).mul (hF s)
    rw [show c * Real.exp (c * s) * F s + Real.exp (c * s) * (G s - c * F s) =
      Real.exp (c * s) * G s by ring] at hd
    simpa only [Pi.mul_def] using hd
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun s _ => dF s)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hG).intervalIntegrable 0 t)
  simp only [mul_zero, Real.exp_zero, hF0, mul_zero, sub_zero] at hi
  have hExp : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
    rw [← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero]
  let k (s : ℝ) := Real.exp (-c * (t - s)) * G s
  calc
    F t = Real.exp (-c * t) * (Real.exp (c * t) * F t) := by rw [← mul_assoc, hExp, one_mul]
    _ = Real.exp (-c * t) * (∫ s in 0..t, Real.exp (c * s) * G s) := by rw [hi]
    _ = ∫ s in 0..t, k s := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext s
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ = ∫ s in 0..t, Real.exp (-c * s) * G (t - s) := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) k t
      simpa [k] using h.symm

private lemma expected : process.expectedShares wave exclusiveWave := by
  have hWave (i : Fin 2) : Continuous (fun t => wave t i) := by
    fin_cases i <;> simp [wave] <;> fun_prop
  have hExclusive (i : Fin 2) : Continuous (fun t => exclusiveWave t i) := by
    unfold exclusiveWave
    fun_prop
  refine ⟨fun i => (hWave i).continuousOn, fun i => (hExclusive i).continuousOn, ?_, ?_⟩
  · intro t ht i
    refine renewal _ (fun s => wave s i) (fun s => process.mixedSource wave exclusiveWave s i) ?_ ?_ ?_ t
    · fin_cases i <;> norm_num [wave]
    · unfold Process.mixedSource
      fun_prop
    · intro s
      have h₃ := expLinear_deriv 3 s
      have h₂ := expLinear_deriv 2 s
      have hNegTwo := expLinear_deriv (-2) s
      fin_cases i
      · have d := (((h₃.const_mul (4 / 5)).add (h₂.const_mul (3 / 4))).sub
          (hNegTwo.const_mul (1 / 20))).sub_const (3 / 2)
        have hd : HasDerivAt (fun t => wave t 0)
            ((4 / 5) * (3 * Real.exp (3 * s)) + (3 / 4) * (2 * Real.exp (2 * s)) -
              (1 / 20) * (-2 * Real.exp (-2 * s))) s := by
          simpa only [wave, if_true, Pi.add_def, Pi.sub_def] using d
        have he : process.mixedSource wave exclusiveWave s 0 -
            (process.changeRate + process.shareRate) * wave s 0 =
              (4 / 5) * (3 * Real.exp (3 * s)) + (3 / 4) * (2 * Real.exp (2 * s)) -
                (1 / 20) * (-2 * Real.exp (-2 * s)) := by
          norm_num [Process.mixedSource, process, swapTypes, mixedChildren, acrossChildren,
            wave, exclusiveWave, Fin.sum_univ_two]
          ring
        change HasDerivAt (fun t => wave t 0)
          (process.mixedSource wave exclusiveWave s 0 -
            (process.changeRate + process.shareRate) * wave s 0) s
        rw [he]
        exact hd
      · have d := (((h₃.const_mul (8 / 15)).add (h₂.const_mul (3 / 4))).add
          (hNegTwo.const_mul (1 / 20))).sub_const (4 / 3)
        have hd : HasDerivAt (fun t => wave t 1)
            ((8 / 15) * (3 * Real.exp (3 * s)) + (3 / 4) * (2 * Real.exp (2 * s)) +
              (1 / 20) * (-2 * Real.exp (-2 * s))) s := by
          simpa [wave, Pi.add_def] using d
        have he : process.mixedSource wave exclusiveWave s 1 -
            (process.changeRate + process.shareRate) * wave s 1 =
              (8 / 15) * (3 * Real.exp (3 * s)) + (3 / 4) * (2 * Real.exp (2 * s)) +
                (1 / 20) * (-2 * Real.exp (-2 * s)) := by
          norm_num [Process.mixedSource, process, swapTypes, mixedChildren, acrossChildren,
            wave, exclusiveWave, Fin.sum_univ_two]
          ring
        change HasDerivAt (fun t => wave t 1)
          (process.mixedSource wave exclusiveWave s 1 -
            (process.changeRate + process.shareRate) * wave s 1) s
        rw [he]
        exact hd
  · intro t ht i
    refine renewal _ (fun s => exclusiveWave s i) (fun s => process.exclusiveSource exclusiveWave s i) ?_ ?_ ?_ t
    · norm_num [exclusiveWave]
    · unfold Process.exclusiveSource
      fun_prop
    · intro s
      have d := ((expLinear_deriv 3 s).sub_const 1).const_mul (4 / 3)
      fin_cases i <;>
        simp [Process.exclusiveSource, process, swapTypes, exclusiveChildren, exclusiveWave,
          Fin.sum_univ_two] <;>
        convert! d using 1 <;> (first | rfl | ring)

private def hankel (a b c d e : ℝ) : ℝ :=
  a * c * e + 2 * b * c * d - c^3 - a * d^2 - b^2 * e

private lemma three_geometries (a b c x y z : ℝ) :
    let D (k : ℕ) := a * x^k + b * y^k + c * z^k
    hankel (D 0) (D 1) (D 2) (D 3) (D 4) =
      a * b * c * (x - y)^2 * (x - z)^2 * (y - z)^2 := by
  dsimp [hankel]
  ring

private lemma not_two_exponentials (g h o α β : ℝ)
    (hw : ∀ t : ℝ, 0 ≤ t → wave t 0 = g + h * Real.exp (α * t) + o * Real.exp (β * t)) :
    False := by
  let D (k : ℕ) := wave (↑(k + 1)) 0 - wave (↑k) 0
  have expNat (r : ℝ) (k : ℕ) : Real.exp (r * ↑k) = (Real.exp r)^k := by
    rw [mul_comm, Real.exp_nat_mul]
  let x := Real.exp 3
  let y := Real.exp 2
  let z := Real.exp (-2)
  let a : ℝ := (4 / 5) * (x - 1)
  let b : ℝ := (3 / 4) * (y - 1)
  let c : ℝ := -(1 / 20) * (z - 1)
  have hTriple (k : ℕ) : D k = a * x^k + b * y^k + c * z^k := by
    simp only [D, wave, if_true, expNat, pow_succ, a, b, c, x, y, z]
    ring
  have hDouble (k : ℕ) : D k =
      (h * (Real.exp α - 1)) * (Real.exp α)^k +
      (o * (Real.exp β - 1)) * (Real.exp β)^k := by
    simp only [D, hw _ (Nat.cast_nonneg _), expNat, pow_succ]
    ring
  have hzero : hankel (D 0) (D 1) (D 2) (D 3) (D 4) = 0 := by
    simp only [hDouble, hankel]
    ring
  have hformula : hankel (D 0) (D 1) (D 2) (D 3) (D 4) =
      a * b * c * (x - y)^2 * (x - z)^2 * (y - z)^2 := by
    simp only [hTriple]
    exact three_geometries a b c x y z
  have a0 : a ≠ 0 := by
    dsimp [a, x]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))))
  have b0 : b ≠ 0 := by
    dsimp [b, y]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ne_of_gt (Real.one_lt_exp_iff.mpr (by norm_num))))
  have c0 : c ≠ 0 := by
    dsimp [c, z]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))))
  have xy : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by norm_num)))
  have xz : x - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by norm_num)))
  have yz : y - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by norm_num)))
  rw [hformula] at hzero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 b0) c0)
      (pow_ne_zero _ xy)) (pow_ne_zero _ xz)) (pow_ne_zero _ yz)) hzero

end SharesCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_00160.main) := by
  intro h
  obtain ⟨β, _, g, u, v, hv⟩ :=
    h 2 2 SharesCounterexample.process 3 (by norm_num) SharesCounterexample.perron
      SharesCounterexample.wave SharesCounterexample.exclusiveWave SharesCounterexample.expected
  exact SharesCounterexample.not_two_exponentials (g 0) (u 0) (v 0) 3 β
    fun t ht => hv t ht 0
