import OMAStatements.S_mo_476688
import Mathlib

/-!
# Detecting a strict localization kernel on the determinant summand

Antisymmetrization realizes the determinant character inside the tensor
square. Projection back by the difference of the off-diagonal entries
detects twice each scalar cocycle. A positive power of every specified
inertia element lies in any given finite-index subgroup. On that
power the projected coboundary vanishes and only one coefficient remains.
-/

namespace OMA.P476688
open OMA.S_mo_476688 Matrix

variable {R G : Type} [CommRing R] [Group G]

def skew (X : T R) : R := X 0 1 - X 1 0

lemma project (A X : T R) :
    skew (tensorAction A X - X) = (A.det - 1)*skew X := by
  simp [skew,tensorAction,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

lemma includeDet (A : T R) (x : R) : tensorAction A (alt x) = alt (A.det*x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorAction,alt,Matrix.mul_apply,Matrix.det_fin_two,Fin.sum_univ_two] <;> ring

lemma altPlus (x y : R) : alt x + alt y = alt (x+y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alt]
  ring

lemma altMinus (x y : R) : alt x - alt y = alt (x-y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [alt]
  ring

lemma inertial (ρ : G →* T R) (x : G) (hx : (ρ x).det = 1)
    (b : G → R) (hb : ∀ g h, b (g*h) = b g + (ρ g).det * b h)
    (m : ℕ) : b (x^m) = (m:R)*b x := by
  induction m with
  | zero =>
    have he := hb 1 1
    rw [one_mul,map_one,Matrix.det_one,one_mul] at he
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact (add_eq_left.mp he.symm)
  | succ n ih =>
    rw [pow_succ,hb,ih,map_pow,Matrix.det_pow,hx,one_pow,Nat.cast_succ]
    ring

lemma linear {n : ℕ} (r : R) (x a : Fin n → R) :
    skew (∑ i, a i • alt (r*x i)) = 2 * ∑ i, a i * (r * x i) := by
  simp [skew,alt,Matrix.sum_apply,Finset.sum_neg_distrib,two_mul]

end OMA.P476688

open OMA.P476688 OMA.S_mo_476688

theorem OMA.solution : type_of% @OMA.S_mo_476688.main := by
  intro R G L _ _ _ _ _ ρ loc n b c r s z u w τ hr hb hc hu hw ht
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i g h
    unfold combo
    rw [includeDet,altPlus,hb,hc]
    congr 1
    ring
  · intro i
    refine ⟨alt (r*w i-s i*u),fun x => ?_⟩
    unfold combo
    rw [includeDet,altMinus,hu,hw]
    congr 1
    ring
  · rintro H hH a ⟨X,hX⟩ j
    obtain ⟨m,hm,_,hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hH (τ j)
    have hdet : (ρ (τ j ^ m)).det = 1 := by
      rw [map_pow,Matrix.det_pow,(ht j).1,one_pow]
    have eq := congrArg skew (hX _ hmem)
    rw [project,hdet,sub_self,zero_mul] at eq
    have hval (i : Fin n) :
        combo b (c i) r (s i) (τ j ^ m) = alt (r * (if i = j then (m:R) else 0)) := by
      unfold combo
      rw [inertial ρ _ (ht j).1 b hb, inertial ρ _ (ht j).1 (c i) (hc i),
        (ht j).2.1,(ht j).2.2 i]
      split <;> simp
    simp_rw [hval] at eq
    rw [linear r (fun i => if i = j then (m:R) else 0) a] at eq
    have hh : (2:R) * (a j * (r * (m:R))) = 0 := by
      simpa [mul_ite] using eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_right
      (mul_ne_zero hr (by exact_mod_cast hm.ne'))
