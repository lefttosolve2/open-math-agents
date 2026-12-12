import OMAStatements.S_mo_483451
import Mathlib

/-!
# Equal polynomial discriminant valuation and opposite projective inertia

Compute the quintic discriminant by two resultant factorizations.
The quadratic has discriminant 4m, the cubic has discriminant −16,
and the cross resultant is (1−m)(1+m)². Multiplication by a square
of a scalar changes the discriminant by the sixteenth power of
that scalar. This lets the thickness vary by 16 while fixing e.
An invertible step modulo n reaches both inertia behaviors.
-/

namespace OMA.S_mo_483451
open Polynomial
noncomputable section

def quad (m : ℚ) := X^2 - C m
def cub : ℚ[X] := (X - C 1) * (X^2 + C 1)

lemma qd (m) : (quad m).natDegree = 2 := by unfold quad; compute_degree!
lemma cd : cub.natDegree = 3 := by unfold cub; compute_degree!
lemma qm (m) : (quad m).Monic := monic_X_pow_sub_C _ (by decide)
lemma cm : cub.Monic := by unfold cub; monicity!
lemma rd (m) : (raw m).natDegree = 5 := by
  change (quad m * cub).natDegree = 5
  rw [natDegree_mul (qm m).ne_zero cm.ne_zero,qd,cd]

lemma qdisc (m) : (quad m).discr = 4*m := by
  have d : (quad m).degree = 2 := by rw [degree_eq_natDegree (qm m).ne_zero,qd];norm_num
  rw [discr_of_degree_eq_two d]
  simp [quad,coeff_X_pow,coeff_C]

lemma cdisc : cub.discr = -16 := by
  have d : cub.degree = 3 := by rw [degree_eq_natDegree cm.ne_zero,cd];norm_num
  have e : cub = X^3 - X^2 + X - 1 := by simp [cub];ring
  rw [discr_of_degree_eq_three d,e]
  norm_num [coeff_X_pow,coeff_X,coeff_one]

lemma cross (m) : resultant (quad m) cub 2 3 = (1-m)*(1+m)^2 := by
  have e : (X-C (1:ℚ)).natDegree + (X^2 + C (1:ℚ)).natDegree = 3 := by
    rw [natDegree_X_sub_C,natDegree_X_pow_add_C]
  unfold cub
  rw [← e,resultant_mul_right _ _ _ _ (qd m).le,natDegree_X_sub_C,
    resultant_X_sub_C_right _ _ _ (qd m).le,natDegree_X_pow_add_C]
  have r : (X^2 + C (1:ℚ)) = C (1+m) + quad m * 1 := by
    simp [quad];ring
  rw [r,resultant_add_mul_right _ _ _ _ _ (by simp) (qd m).le,resultant_C_right]
  have c : (quad m).coeff 2 = 1 := by simp [quad]
  rw [c]
  simp [quad]

lemma productDisc (m) : (raw m).discr = -64*m*(1-m)^2*(1+m)^4 := by
  let f := quad m
  let g := cub
  have f2 : f.natDegree=2 := qd m
  have g3 : g.natDegree=3 := cd
  have fm : f.Monic := qm m
  have gm : g.Monic := cm
  have fd : f.derivative.natDegree = 1 := by unfold f quad; simp; compute_degree!
  have gd : g.derivative.natDegree = 2 := by
    have e : g = X^3 - X^2 + X - 1 := by simp [g,cub];ring
    rw [e]
    simp
    compute_degree!
  have R (a : ℚ[X]) (ha : a.Monic) (d : ℕ) (hd : a.natDegree=d) (hp : 0<d) :
      resultant a (derivative a) d (d-1) = (-1)^(d*(d-1)/2)*a.discr := by
    subst d
    simpa [ha.leadingCoeff] using resultant_deriv (natDegree_pos_iff_degree_pos.mp hp)
  have t := R (f*g) (fm.mul gm) 5 (rd m) (by decide)
  have a := R f fm 2 f2 (by decide)
  have b := R g gm 3 g3 (by decide)
  have e1 := resultant_mul_left f g (derivative (f*g)) 4 (by
    have p := natDegree_derivative_le (f*g)
    rw [show (f*g).natDegree = 5 from rd m] at p
    exact p)
  have e2 := resultant_mul_right f (derivative f) g 2 f2.le
  have e3 := resultant_mul_right g f (derivative g) 3 g3.le
  rw [f2,g3] at e1
  rw [fd,g3] at e2
  rw [f2,gd] at e3
  have e4 : resultant g f 3 2 = resultant f g 2 3 := by rw [resultant_comm];norm_num
  have ef : resultant f (derivative (f*g)) 2 4 = resultant f (derivative f*g) 2 4 := by
    rw [derivative_mul,resultant_add_mul_right _ _ _ _ _ (by omega) f2.le]
  have eg : resultant g (derivative (f*g)) 3 4 = resultant g (f*derivative g) 3 4 := by
    rw [derivative_mul,add_comm,mul_comm (derivative f),
      resultant_add_mul_right _ _ _ _ _ (by omega) g3.le]
  norm_num at t a b e1 e2 e3
  change (f*g).discr = _
  rw [← t,e1,ef,eg,e2,e3,a,b,e4]
  unfold f g
  rw [cross,qdisc,cdisc]
  ring

end
end OMA.S_mo_483451

namespace OMA.S_mo_483451
open Polynomial

lemma mulDisc (c m : ℚ) (h : c ≠ 0) : (C c * raw m).discr = c^8 * (raw m).discr := by
  have d := rd m
  have e : (C c * raw m).natDegree = 5 := by rw [natDegree_C_mul h,d]
  have r := resultant_deriv (natDegree_pos_iff_degree_pos.mp
    (show 0 < (C c * raw m).natDegree by omega))
  have s := resultant_deriv (natDegree_pos_iff_degree_pos.mp
    (show 0 < (raw m).natDegree by omega))
  have fm : (raw m).Monic := (qm m).mul cm
  rw [e,derivative_C_mul,resultant_C_mul_left,resultant_C_mul_right,
      leadingCoeff_mul,leadingCoeff_C,fm.leadingCoeff] at r
  rw [d,fm.leadingCoeff] at s
  norm_num at r s
  rw [s] at r
  apply mul_left_cancel₀ h
  rw [← r]
  ring

lemma ord (l e k : ℕ) (hl : Nat.Prime l) (l2 : 2 < l) (he : 0 < e) :
    (model l e k).natDegree = 5 ∧ exactOrder l e (model l e k).discr := by
  have : Fact (Nat.Prime l) := ⟨hl⟩
  have lp : 0 < (l:ℚ) := by exact_mod_cast hl.pos
  have nz : (2:ZMod l) ≠ 0 := by
    have h := mt (Nat.le_of_dvd (show 0 < 2 by decide) (m:=l)) l2.not_ge
    simpa using (ZMod.natCast_eq_zero_iff 2 l).not.mpr h
  unfold model
  rw [← map_pow, natDegree_C_mul (by positivity), rd, mulDisc _ _ (by positivity), productDisc]
  refine ⟨rfl, -64*(1-(l:ℤ)^(e+16*k))^2*(1+(l:ℤ)^(e+16*k))^4,?_,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h0 : (l:ZMod l)^(e+16*k)=0 := by rw [ZMod.natCast_self,zero_pow (by omega)]
    have h64 : (64:ZMod l) ≠ 0 := by
      rw [show (64:ZMod l) = 2^6 by norm_num]
      exact pow_ne_zero _ nz
    rw [h0];simp [h64]
  · push_cast
    rw [pow_add, pow_mul]
    rw [show ((l:ℚ)^16)^k = ((l:ℚ)^k)^16 by rw [← pow_mul,mul_comm,pow_mul]]
    field_simp

end OMA.S_mo_483451

open OMA.S_mo_483451

theorem OMA.solution : type_of% @OMA.S_mo_483451.main := by
  intro l n e hl l2 hn n2 _ he
  have : Fact (Nat.Prime n) := ⟨hn⟩
  have eq (M : ℕ) : trivialModSign n M ↔ (M:ZMod n) = 0 := by
    constructor
    · rintro (h|h) <;> have k := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod n) => T 0 1) h <;>
        simpa [inertia,Matrix.one_apply] using k
    · intro h
      left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [inertia,h]
  constructor
  · intro k
    exact ⟨(ord l e k hl l2 he).1,(ord l e k hl l2 he).2,(eq _).trans (ZMod.natCast_eq_zero_iff _ _)⟩
  · have nz : (2:ZMod n) ≠ 0 := by
      have h : ¬ n ∣ 2 := fun d => n2.not_ge (Nat.le_of_dvd (by decide) d)
      simpa using (ZMod.natCast_eq_zero_iff 2 n).not.mpr h
    have a : (16:ZMod n) ≠ 0 := by
      rw [show (16:ZMod n)=2^4 by norm_num]
      exact pow_ne_zero _ nz
    let u := -(e:ZMod n)/16
    have hu : (e:ZMod n) + 16*u=0 := by unfold u;rw [mul_div_cancel₀ _ a,add_neg_cancel]
    refine ⟨u.val,u.val+1,(eq _).mpr ?_,(eq _).not.mpr ?_⟩
    · push_cast
      simpa only [ZMod.natCast_zmod_val] using hu
    · push_cast
      simp only [ZMod.natCast_zmod_val,mul_add,mul_one,← add_assoc,hu,zero_add]
      exact a
