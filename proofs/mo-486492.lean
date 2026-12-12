import OMAStatements.S_mo_486492
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_486492
open scoped Matrix BigOperators

namespace OMA.P_mo_486492

variable {R : Type} [CommRing R] {k : ℕ}
variable (f : Matrix (Fin k) (Fin k) R) (U : Fin k → Quat R)

def coords : Matrix (Fin k) (Fin 4) R :=
  fun a => ![(U a).re, (U a).imI, (U a).imJ, (U a).imK]

def moment : Matrix (Fin 4) (Fin 4) R := (coords U)ᵀ * f * coords U

lemma moment_apply (i j : Fin 4) :
    moment f U i j = ∑ a : Fin k, ∑ b : Fin k, f a b * (coords U a i * coords U b j) := by
  rw [moment, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma moment_symm (hf : fᵀ = f) (i j : Fin 4) : moment f U i j = moment f U j i := by
  have h : (moment f U)ᵀ = moment f U := by
    simp [moment, hf, Matrix.mul_assoc]
  exact congrFun (congrFun h j) i

lemma pure (hf : fᵀ = f) (e : Quat R) (he : e.re = 0) :
    (adhmCurvComp k f U e).re = 0 := by
  let H := moment f U
  calc
    _ = e.imI * (H 1 0 - H 0 1 + H 3 2 - H 2 3) +
        e.imJ * (H 2 0 - H 0 2 + H 1 3 - H 3 1) +
        e.imK * (H 3 0 - H 0 3 + H 2 1 - H 1 2) := by
      simp only [adhmCurvComp, qSum, qScale, H, moment_apply, mul_add, mul_sub, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp [adhmCurvComp, qSum, qScale, qMul, qConj, coords, he] at *
      ring
    _ = 0 := by
      simp [H, moment_symm f U hf 1 0, moment_symm f U hf 2 0, moment_symm f U hf 3 0,
        moment_symm f U hf 3 2, moment_symm f U hf 3 1, moment_symm f U hf 2 1]

lemma energy (hf : fᵀ = f) :
    adhmEnergyCore k f U = 4 * Matrix.trace (moment f U * moment f U) -
      Matrix.trace (moment f U) ^ 2 := by
  let H := moment f U
  let I := adhmCurvComp k f U qI
  let J := adhmCurvComp k f U qJ
  let K := adhmCurvComp k f U qK
  have hi : I.imI = H 1 1 + H 0 0 - H 3 3 - H 2 2 ∧
      I.imJ = H 1 2 - H 0 3 - H 3 0 + H 2 1 ∧
      I.imK = H 1 3 + H 0 2 + H 3 1 + H 2 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [I, adhmCurvComp, qSum, qScale, H, moment_apply,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        simp [qMul, qConj, qI, coords] <;> ring
  have hj : J.imI = H 2 1 + H 3 0 + H 0 3 + H 1 2 ∧
      J.imJ = H 2 2 - H 3 3 + H 0 0 - H 1 1 ∧
      J.imK = H 2 3 + H 3 2 - H 0 1 - H 1 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [J, adhmCurvComp, qSum, qScale, H, moment_apply,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        simp [qMul, qConj, qJ, coords] <;> ring
  have hk : K.imI = H 3 1 - H 2 0 + H 1 3 - H 0 2 ∧
      K.imJ = H 3 2 + H 2 3 + H 1 0 + H 0 1 ∧
      K.imK = H 3 3 - H 2 2 - H 1 1 + H 0 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [K, adhmCurvComp, qSum, qScale, H, moment_apply,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        simp [qMul, qConj, qK, coords] <;> ring
  change qNormSq I + qNormSq J + qNormSq K =
    4 * Matrix.trace (H * H) - Matrix.trace H ^ 2
  have hs (i j : Fin 4) : H i j = H j i := moment_symm f U hf i j
  simp only [qNormSq, hi.1, hi.2.1, hi.2.2, hj.1, hj.2.1, hj.2.2, hk.1, hk.2.1, hk.2.2,
    show I.re = 0 from pure f U hf qI rfl, show J.re = 0 from pure f U hf qJ rfl,
    show K.re = 0 from pure f U hf qK rfl, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (0 : Fin 2).succ.succ = (2 : Fin 4) from rfl,
    show (0 : Fin 1).succ.succ.succ = (3 : Fin 4) from rfl]
  simp only [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  ring

lemma gram : gramMatrix k U = coords U * (coords U)ᵀ := by
  funext a b
  simp [gramMatrix, qMul, qConj, coords, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma traced (hf : fᵀ = f) :
    adhmEnergyCore k f U =
      4 * matTrace k (matMul k (matMul k f (gramMatrix k U)) (matMul k f (gramMatrix k U))) -
      (matTrace k (matMul k f (gramMatrix k U))) ^ 2 := by
  rw [gram U]
  change _ = 4 * Matrix.trace ((f * (coords U * (coords U)ᵀ)) *
    (f * (coords U * (coords U)ᵀ))) - Matrix.trace (f * (coords U * (coords U)ᵀ)) ^ 2
  rw [energy f U hf]
  simp only [moment, Matrix.mul_assoc (coords U)ᵀ f]
  let T := f * coords U
  have hh : Matrix.trace ((coords U)ᵀ * T * ((coords U)ᵀ * T)) =
      Matrix.trace (T * (coords U)ᵀ * (T * (coords U)ᵀ)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm ((coords U)ᵀ)]
    simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc f, hh, Matrix.trace_mul_comm (coords U)ᵀ]

lemma acted (O : Matrix (Fin k) (Fin k) R) : coords (quatVecAct k O U) = O * coords U := by
  ext a i
  fin_cases i <;> rfl

lemma invariant (O : Matrix (Fin k) (Fin k) R) (hf : fᵀ = f) (ho : Oᵀ * O = 1) :
    adhmEnergyCore k (matMul k (matMul k O f) (matTransp k O)) (quatVecAct k O U) =
      adhmEnergyCore k f U := by
  change adhmEnergyCore k (O * f * Oᵀ) (quatVecAct k O U) = _
  have hs : (O * f * Oᵀ)ᵀ = O * f * Oᵀ := by simp [hf, Matrix.mul_assoc]
  have hm : moment (O * f * Oᵀ) (quatVecAct k O U) = moment f U := by
    rw [moment, acted U, Matrix.transpose_mul]
    rw [Matrix.mul_assoc (coords U)ᵀ, ← Matrix.mul_assoc Oᵀ, ← Matrix.mul_assoc Oᵀ,
      ho, one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Oᵀ, ho]
    simp [moment, Matrix.mul_assoc]
  rw [energy _ _ hs, energy _ _ hf, hm]

end OMA.P_mo_486492

open OMA.P_mo_486492

theorem OMA.solution : type_of% @OMA.S_mo_486492.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ k f U e hf he
    exact pure f U (funext fun a => funext fun b => hf b a) e he
  · intro R _ k f U hf
    exact traced f U (funext fun a => funext fun b => hf b a)
  · intro R _ k f O U hf ho
    apply invariant f U O (funext fun a => funext fun b => hf b a)
    ext a b
    exact (ho a b).trans Matrix.one_apply.symm
  · intro K _ b q lam r hr hd u U f sig
    rw [traced f U rfl]
    have hu : qNormSq u = lam ^ 2 / r := by
      have h : qNormSq (qAdd b (qScale (-1) q)) = r := by
        dsimp [r, qNormSq, qAdd, qScale]
        ring
      change qNormSq (qScale (lam * r⁻¹) (qAdd b (qScale (-1) q))) = _
      have scale (s : K) (x : Quat K) : qNormSq (qScale s x) = s ^ 2 * qNormSq x := by
        simp only [qNormSq, qScale]
        ring
      rw [scale, h]
      field_simp
    have hg (x : Quat K) : (qMul (qConj x) x).re = qNormSq x := by
      simp only [qMul, qConj, qNormSq]
      ring
    dsimp [sig, matTrace, matMul, gramMatrix, U, f]
    simp only [Fin.sum_univ_one, hg, hu]
    have hd' : lam ^ 2 + r ≠ 0 := by simpa [pow_two] using hd
    have hsig : 1 + lam ^ 2 / r = (lam ^ 2 + r) / r := by
      field_simp
      ring
    rw [hsig, inv_div]
    field_simp [hr, hd, hd'] <;> ring
  · decide +kernel
