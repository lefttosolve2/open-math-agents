import OMAStatements.S_mo_407338
import Mathlib

/-!
# An algebraic list of spherical geodesic nets

First count turns using a polynomial comparison of points on the circle.
Then differentiate the equations over abstract fields of characteristic
zero. The endpoint variations of the phase cancel by balance. This works
at antipodes and loops as well, with no division by the sine of a length.

To get one polynomial for every realization of the given graph, suppose
each finite list of candidate polynomials could be avoided. The resulting
ultraproduct would have a transcendental total phase. A derivation taking
that phase to one contradicts the same balance identity. Finally, the
number of turns is bounded by the total multiplicity.
-/

namespace Spherical
open scoped TensorProduct
-- Derivation on a transcendental element, from @bufoproover, MO 481200.
lemma fieldDeriv {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
    (a : K) (ha : Transcendental k a) : ∃ D : Derivation k K K, D a = 1 := by
  classical
  let v : ({a} : Set K) := ⟨a, Set.mem_singleton a⟩
  have hs : AlgebraicIndepOn k id {a} :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun z : ({a} : Set K) => (z : K)) v).mpr ha
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hs
  let B := Algebra.adjoin k (Set.range ((↑) : t → K))
  let T := IntermediateField.adjoin k (Set.range ((↑) : t → K))
  let _ : Algebra (↥B) (↥T) := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k _
  have : IsScalarTower (↥B) (↥T) K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsFractionRing (↥B) (↥T) := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin k _
  have : Algebra.IsAlgebraic T K := ht.isAlgebraic_field
  have : Algebra.FormallyEtale T K := Algebra.FormallyEtale.of_isSeparable T K
  have : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallyEtale B K := Algebra.FormallyEtale.comp B T K
  let e := ht.1.aevalEquiv
  let b : t := ⟨a, hst (Set.mem_singleton a)⟩
  let φ : MvPolynomial t k →ₐ[k] K := (Algebra.ofId B K).restrictScalars k |>.comp e.toAlgHom
  let db : B →ₗ[k] K := (φ.toLinearMap.comp (MvPolynomial.pderiv b).toLinearMap).comp e.symm.toLinearMap
  let d : Derivation k B K := Derivation.mk' db (by
    intro x y
    simp only [db, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, Algebra.smul_def, AlgHom.toLinearMap_apply, φ]
    aesop)
  let bmap : K →ₗ[K] Ω[B⁄k] →ₗ[B] K := {
    toFun := fun x => x • d.liftKaehlerDifferential
    map_add' := fun _ _ => add_smul _ _ _
    map_smul' := fun _ _ => smul_assoc _ _ _ }
  let g : K ⊗[B] Ω[B⁄k] →ₗ[K] K := TensorProduct.AlgebraTensorModule.lift bmap
  let D : Derivation k K K := (g.comp (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B K).symm.toLinearMap).compDer (KaehlerDifferential.D k K)
  let z : B := e (MvPolynomial.X b)
  have hz : algebraMap B K z = a := by
    change (MvPolynomial.aeval ((↑) : t → K) (MvPolynomial.X b)) = a
    simp [b]
  refine ⟨D, ?_⟩
  rw [← hz]
  change g ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k B K).symm
    ((KaehlerDifferential.D k K) (algebraMap B K z))) = 1
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp [g, bmap, d, db, z]

end Spherical

namespace Spherical
open Complex OMA.S_mo_407338
open scoped Real
noncomputable section

lemma p_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  rw [phase,phase,phase,ofReal_add,add_mul,exp_add]

lemma p_zero : phase 0 = 1 := by simp [phase]

lemma p_cycle : phase (2*π) = 1 := by
  unfold phase
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma pc (s : ℝ) : circle (phase s) := by
  rw [circle,phase,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  exact Real.cos_sq_add_sin_sq s

lemma represent {z : ℂ} (h : circle z) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 2*π ∧ phase t = z := by
  have h1 : ‖z‖ = 1 := by
    have q : ‖z‖^2 = 1 := by rw [Complex.sq_norm,normSq_apply,←sq,←sq];exact h
    nlinarith [norm_nonneg z]
  have q : phase z.arg = z := by
    simpa only [h1,ofReal_one,one_mul] using! norm_mul_exp_arg_mul_I z
  by_cases p : 0 < z.arg
  · exact ⟨_,p,by linarith [arg_le_pi z,Real.pi_pos],q⟩
  exact ⟨z.arg+2*π,by linarith [neg_pi_lt_arg z,Real.pi_pos],by linarith,
    by rw [p_add,p_cycle,mul_one,q]⟩

lemma upperHalf {s : ℝ} (hs : 0 ≤ s) (b : s < 2*π) : 0 ≤ (phase s).im ↔ s ≤ π := by
  rw [phase,exp_ofReal_mul_I_im]
  refine ⟨fun h => ?_,Real.sin_nonneg_of_nonneg_of_le_pi hs⟩
  by_contra! t
  have m := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2*π-s) (by linarith)
  rw [Real.sin_two_pi_sub] at m
  linarith

lemma order {s t : ℝ} (ps : 0 ≤ s) (hs : s < 2*π) (pt : 0 ≤ t) (ht : t < 2*π) :
    earlier (phase s) (phase t) ↔ s < t := by
  have ns : (phase s).im < 0 ↔ π < s := by rw [←not_le,upperHalf ps hs,not_le]
  have nt : (phase t).im < 0 ↔ π < t := by rw [←not_le,upperHalf pt ht,not_le]
  simp only [earlier,upperHalf ps hs,upperHalf pt ht,ns,nt]
  simp only [phase,exp_ofReal_mul_I_re]
  rcases le_or_gt s π with a|a <;> rcases le_or_gt t π with b|b
  · have e := Real.strictAntiOn_cos.lt_iff_gt (show t ∈ Set.Icc 0 π from ⟨pt,b⟩)
      (show s ∈ Set.Icc 0 π from ⟨ps,a⟩)
    simp [a,b,not_lt.mpr a,not_lt.mpr b,e]
  · simp [a,not_lt.mpr a,b,not_le.mpr b,a.trans_lt b]
  · simp [a,not_le.mpr a,b,not_lt.mpr b,not_lt.mpr (b.trans a.le)]
  · have e := Real.strictAntiOn_cos.lt_iff_gt
      (show 2*π-s ∈ Set.Icc 0 π from ⟨by linarith,by linarith⟩)
      (show 2*π-t ∈ Set.Icc 0 π from ⟨by linarith,by linarith⟩)
    rw [Real.cos_two_pi_sub,Real.cos_two_pi_sub] at e
    simp [a,b,not_le.mpr a,not_le.mpr b,e]

lemma no_one {s : ℝ} (a : 0 < s) (b : s < 2*π) : phase s ≠ 1 := by
  have h := (order le_rfl Real.two_pi_pos a.le b).mpr a
  rw [p_zero] at h
  intro e;rw [e] at h;simp [earlier] at h

lemma arc {s : ℝ} (a : 0 < s) (b : s ≤ 2*π) (u : ℂ) :
    interiorArc (phase s) u ↔ ∃ t : ℝ, 0 < t ∧ t < s ∧ phase t = u := by
  constructor
  · rintro ⟨cu,ne,h⟩
    obtain ⟨t,p,w,rfl⟩ := represent cu
    have lt := w.lt_of_ne (fun e => ne (e ▸ p_cycle))
    refine ⟨t,p,?_,rfl⟩
    rcases b.eq_or_lt with e|l
    · rwa [e]
    · exact (order p.le lt a.le l).mp (h.resolve_left (no_one a l))
  · rintro ⟨t,p,w,rfl⟩
    refine ⟨pc t,no_one p (w.trans_le b),?_⟩
    rcases b.eq_or_lt with e|l
    · exact Or.inl (by rw [e,p_cycle])
    exact Or.inr ((order p.le (w.trans l) a.le l).mpr w)

end
end Spherical

namespace Spherical
open Complex OMA.S_mo_407338
open scoped Real
noncomputable section

lemma walk (L : List ℝ) (ok : ∀ t ∈ L, 0 < t ∧ t ≤ 2*π) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 2*π ∧
      (sweep (L.map phase)).2 = phase r ∧
      L.sum = 2*π*(sweep (L.map phase)).1 + r := by
  induction L with
  | nil => exact ⟨0,le_rfl,Real.two_pi_pos,by simp [sweep,p_zero],by simp [sweep]⟩
  | cons t l ih =>
    obtain ⟨p,q⟩ := ok t (by simp)
    obtain ⟨r,rp,rt,e,v⟩ := ih (fun u hu => ok u (List.mem_cons_of_mem _ hu))
    rw [List.map_cons,sweep,List.sum_cons,e,←p_add]
    by_cases a : r+t < 2*π
    · have g := (order (by linarith : 0 ≤ r+t) a rp rt).not.mpr (by linarith)
      have n := no_one p (by linarith : t < 2*π)
      refine ⟨r+t,by linarith,a,rfl,?_⟩
      simp only [n,g,or_self,ite_false,add_zero]
      linarith
    · let u := r+t-2*π
      have up : 0 ≤ u := by unfold u;linarith
      have ut : u < 2*π := by unfold u;linarith
      have eu : phase (r+t) = phase u := by
        rw [show r+t = u+2*π by unfold u;ring,p_add,p_cycle,mul_one]
      have b : phase t = 1 ∨ earlier (phase (r+t)) (phase r) := by
        rcases q.eq_or_lt with h|h
        · left;rw [h,p_cycle]
        right;rw [eu,order up ut rp rt];unfold u;linarith
      refine ⟨u,up,ut,eu,?_⟩
      simp only [if_pos b,Nat.cast_add,Nat.cast_one]
      unfold u
      linarith

lemma limit (q : ℕ) (L : List ℝ) (ok : ∀ t ∈ L, 0 < t ∧ t ≤ 2*π) :
    within q (sweep (L.map phase)) ↔ L.sum ≤ 2*π*q := by
  obtain ⟨r,p,b,e,v⟩ := walk L ok
  let j := (sweep (L.map phase)).1
  rw [within,e,v]
  change (j<q ∨ j=q ∧ phase r = 1) ↔ 2*π*j+r ≤ 2*π*q
  rcases lt_trichotomy j q with h|h|h
  · exact iff_of_true (Or.inl h) (by
      have w : (j:ℝ)+1 ≤ q := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left w Real.pi_pos.le])
  · subst q
    simp only [lt_self_iff_false,false_or,true_and,le_iff_eq_or_lt]
    constructor
    · intro a
      have : r = 0 := p.eq_or_lt.elim Eq.symm (fun pos => (no_one pos b a).elim)
      left;linarith
    · intro a
      rw [show r = 0 by rcases a with a|a <;> linarith,p_zero]
  · have l : (q:ℝ)<j := by exact_mod_cast h
    exact iff_of_false (by omega) (by nlinarith [mul_lt_mul_of_pos_left l Real.pi_pos])

variable {n k : ℕ}
def lengths (g : Graph n k) (l : Fin k → ℝ) :=
  (List.ofFn (fun e => List.replicate (weight g e) (l e))).flatten

lemma ls (g : Graph n k) (l : Fin k → ℝ) : (lengths g l).sum = total g l := by
  rw [lengths,List.sum_flatten,List.map_ofFn,List.sum_ofFn,total]
  simp [List.sum_replicate,nsmul_eq_mul]

lemma classify (g : Graph n k) (q : ℕ) (a : Frame n k) (z : Fin k → ℂ) :
    test g q a z ↔ ∃ l, net g a l ∧ (∀ e, phase (l e) = z e) ∧ total g l ≤ 2*π*q := by
  have eq (l : Fin k → ℝ) (h : ∀ e, 0 < l e ∧ l e ≤ 2*π) (hz : ∀ e, phase (l e) = z e) :
      test g q a z ↔ net g a l ∧ total g l ≤ 2*π*q := by
    have c (e) : circle (z e) := (hz e) ▸ pc (l e)
    have w : (lengths g l).map phase =
        (List.ofFn (fun e => List.replicate (weight g e) (z e))).flatten := by
      simp [lengths,List.map_flatten,List.map_ofFn,Function.comp_def,hz]
    have p (t : ℝ) (ht : t ∈ lengths g l) : 0<t ∧ t ≤ 2*π := by
      obtain ⟨x,hx,tx⟩ := List.mem_flatten.mp ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      rw [List.mem_replicate.mp tx |>.2]
      exact h i
    have u : (fun e => interiorArc (z e)) =
        (fun e v => ∃ t : ℝ, 0<t ∧ t<l e ∧ phase t=v) := by
      funext e v
      rw [←hz e]
      exact propext (arc (h e).1 (h e).2 v)
    rw [test,net,←w,limit q _ p,ls,u,show (fun e => phase (l e)) = z from funext hz]
    tauto
  constructor
  · intro t
    choose l hl using fun e => represent (t.1 e)
    have b := (eq l (fun e => ⟨(hl e).1,(hl e).2.1⟩) (fun e => (hl e).2.2)).mp t
    exact ⟨l,b.1,fun e => (hl e).2.2,b.2⟩
  · rintro ⟨l,m,e,t⟩
    exact (eq l m.1 e).mpr ⟨m,t⟩

end
end Spherical

namespace Spherical
open OMA.S_mo_407338
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def inner3 (p v : Fin 3 → K) : K := ∑ j, p j*v j
def action (D : Derivation ℚ K K) (p v : Fin 3 → K) := ∑ j, D (p j)*v j

lemma tangent (D : Derivation ℚ K K) {p : Fin 3 → K} (h : inner3 p p = 1) :
    action D p p = 0 := by
  have d := congrArg D h
  simp only [inner3,map_sum,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at d
  rw [Finset.sum_add_distrib,←two_mul] at d
  unfold action
  simp_rw [mul_comm (D _)]
  exact (mul_eq_zero.mp d).resolve_left two_ne_zero

lemma along (D : Derivation ℚ K K) {p v : Fin 3 → K} (h : inner3 p v = 0) :
    action D v p = -action D p v := by
  have d := congrArg D h
  simp only [inner3,map_sum,Derivation.leibniz,smul_eq_mul,map_zero,Finset.sum_add_distrib] at d
  unfold action
  simp_rw [mul_comm (D _)]
  exact eq_neg_of_add_eq_zero_left d

lemma edge (D : Derivation ℚ K K) {p v : Fin 3 → K} {c s : K}
    (hp : inner3 p p = 1) (hv : inner3 v v = 1)
    (o : inner3 p v = 0) (cs : c^2+s^2=1) :
    action D p v + action D (fun j => c*p j+s*v j) (fun j => s*p j-c*v j)
      = s * D c - c * D s := by
  have e : action D (fun j => c*p j+s*v j) (fun j => s*p j-c*v j) =
      c*s*action D p p - c^2*action D p v + D c*s*inner3 p p - D c*c*inner3 p v +
        s^2*action D v p - s*c*action D v v + D s*s*inner3 p v - D s*c*inner3 v v := by
    simp only [action,inner3,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_add,Derivation.leibniz,smul_eq_mul]
    ring
  rw [e,tangent D hp,tangent D hv,hp,hv,o,along D o]
  linear_combination -action D p v * cs

lemma deriv_phase (D : Derivation ℚ K K) {i c s : K} (hi : i^2 = -1) (h : c^2+s^2=1) :
    D (c+i*s) = (c+i*s)*(-i*(s*D c-c*D s)) := by
  have m := congrArg D hi
  have n := congrArg D h
  simp only [sq,Derivation.leibniz,smul_eq_mul,map_neg,Derivation.map_one_eq_zero,
    map_add,neg_zero] at m n
  have ni : i ≠ 0 := by intro e;rw [e] at hi;norm_num at hi
  have d : D i = 0 := (mul_eq_zero.mp (by linear_combination m : (2*i)*D i=0)).resolve_left
    (mul_ne_zero two_ne_zero ni)
  have g : c*D c+s*D s=0 := by linear_combination n/2
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d]
  linear_combination (-(D c+i*D s))*h + (c+i*s)*g + (s^2*D c-s*c*D s)*hi

end
end Spherical

namespace Spherical
open OMA.S_mo_407338
noncomputable section
variable {K : Type} [Field K] [CharZero K] {n k : ℕ}

omit [CharZero K] in
lemma tally (g : Graph n k) (h : Fin k → Fin n) (P : Fin n → Fin 3 → K)
    (V : Fin k → Fin 3 → K) :
    (∑ i, ∑ j, P i j * ∑ e, (weight g e : K) * (if h e = i then V e j else 0)) =
    ∑ e, (weight g e : K) * ∑ j, P (h e) j * V e j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans _ (Finset.sum_comm (f := fun j e => (weight g e : K)*(P (h e) j*V e j)))
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp [mul_ite,mul_left_comm]

lemma cancel (D : Derivation ℚ K K) (g : Graph n k) (p : Fin n → Fin 3 → K)
    (v w : Fin k → Fin 3 → K)
    (b : ∀ i j, ∑ e, (weight g e:K) *
      ((if g.src e = i then v e j else 0)+(if g.dst e = i then w e j else 0)) = 0) :
    ∑ e, (weight g e:K) * (action D (p (g.src e)) (v e) + action D (p (g.dst e)) (w e)) = 0 := by
  simp only [mul_add,Finset.sum_add_distrib,action] at b ⊢
  rw [←tally g g.src (fun i j => D (p i j)) v,←tally g g.dst (fun i j => D (p i j)) w]
  simp only [←Finset.sum_add_distrib,←mul_add,b,mul_zero,Finset.sum_const_zero]

lemma deriv_prod {α : Type} (D : Derivation ℚ K K) (x t : α → K)
    (e : ∀ i, D (x i) = x i*t i) (l : Finset α) :
    D (∏ i ∈ l, x i) = (∏ i ∈ l, x i) * ∑ i ∈ l, t i := by
  classical
  induction l using Finset.induction_on with
  | empty => simp
  | @insert i l h ih =>
    rw [Finset.prod_insert h,Finset.sum_insert h,Derivation.leibniz,ih,e,smul_eq_mul,smul_eq_mul]
    ring

lemma power (D : Derivation ℚ K K) (x t : K) (e : D x = x*t) (m : ℕ) :
    D (x^m) = x^m*((m:K)*t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Derivation.leibniz,e,ih,Nat.cast_succ,smul_eq_mul,smul_eq_mul]
    ring

lemma stationary (D : Derivation ℚ K K) (g : Graph n k)
    (p : Fin n → Fin 3 → K) (v : Fin k → Fin 3 → K) (c s : Fin k → K)
    (i : K) (hi : i^2 = -1)
    (sp : ∀ x, inner3 (p x) (p x) = 1)
    (unit : ∀ e, c e^2 + s e^2 = 1)
    (valid : ∀ e, inner3 (v e) (v e) = 1 ∧ inner3 (p (g.src e)) (v e) = 0 ∧
      p (g.dst e) = fun j => c e*p (g.src e) j + s e*v e j)
    (b : ∀ x j, ∑ e, (weight g e:K) *
      ((if g.src e = x then v e j else 0) +
        (if g.dst e = x then s e*p (g.src e) j - c e*v e j else 0)) = 0) :
    D (∏ e, (c e+i*s e)^(weight g e)) = 0 := by
  let w := fun e j => s e*p (g.src e) j - c e*v e j
  let t := fun e => s e * D (c e) - c e * D (s e)
  have h (e : Fin k) : action D (p (g.src e)) (v e) + action D (p (g.dst e)) (w e) = t e := by
    rw [(valid e).2.2]
    exact edge D (sp _) (valid e).1 (valid e).2.1 (unit e)
  have z := cancel D g p v w b
  simp_rw [h] at z
  have dl := deriv_prod D (fun e => (c e+i*s e)^(weight g e))
    (fun e => (weight g e:K)*(-i*t e))
    (fun e => power D _ _ (deriv_phase D hi (unit e)) (weight g e)) Finset.univ
  rw [dl]
  simp_rw [mul_left_comm (G := K) _ (-i),← Finset.mul_sum,z,mul_zero]

end
end Spherical

namespace Spherical
open Filter Polynomial
noncomputable section

/-- One relation for a whole family. If no such polynomial exists, select
a realization avoiding each finite list of polynomials. In the ultraproduct
their value would be transcendental, detected by a derivation. -/
lemma common {T : Type} (f : T → ℂ)
    (rigid : ∀ {ι K : Type} [Field K] [CharZero K] (x : ι → T)
      (φ : (ι → ℂ) →+* K) (D : Derivation ℚ K K), D (φ (f ∘ x)) = 0) :
    ∃ P : ℚ[X], P ≠ 0 ∧ ∀ t, aeval (f t) P = 0 := by
  classical
  by_contra! bad
  let J := {p : ℚ[X] // p ≠ 0}
  let ι := Finset J
  have e (s : ι) : ∃ t, ∀ p ∈ s, aeval (f t) p.val ≠ 0 := by
    obtain ⟨t,h⟩ := bad (∏ p ∈ s, p.val)
      (Finset.prod_ne_zero_iff.mpr fun p _ => p.property)
    rw [map_prod] at h
    exact ⟨t,Finset.prod_ne_zero_iff.mp h⟩
  choose x hx using e
  let U := Ultrafilter.of (atTop : Filter ι)
  let K := Germ (U : Filter ι) ℂ
  let φ : (ι → ℂ) →+* K := Germ.coeRingHom (R := ℂ) (U : Filter ι)
  let _ : Field K := inferInstanceAs (Field (Germ (U : Filter ι) ℂ))
  have : CharZero K := charZero_of_injective_ringHom ((φ.comp (Pi.constRingHom ι ℂ)).injective)
  let v := f ∘ x
  have alg : IsAlgebraic ℚ (φ v) := by
    by_contra tr
    obtain ⟨D,h⟩ := fieldDeriv (φ v) (show Transcendental ℚ (φ v) from tr)
    exact zero_ne_one ((rigid x φ D).symm.trans h)
  obtain ⟨p,hn,h⟩ := alg
  have c : φ (aeval v p) = 0 :=
    (aeval_algHom_apply φ.toRatAlgHom v p).symm.trans h
  have z : aeval v p =ᶠ[(U:Filter ι)] (0 : ι → ℂ) :=
    Germ.coe_eq.mp (c.trans (map_zero φ).symm)
  let P : J := ⟨p,hn⟩
  have hP : ∀ᶠ s in (U:Filter ι), P ∈ s :=
    ((eventually_ge_atTop ({P}:ι)).mono (fun s h => h (Finset.mem_singleton_self P))).filter_mono
      (Ultrafilter.of_le _)
  obtain ⟨s,b,k⟩ := (z.and hP).exists
  apply hx s P k
  exact (aeval_algHom_apply (Pi.evalAlgHom ℚ (fun _ : ι => ℂ) s) v p).trans b

end
end Spherical

namespace Spherical
open OMA.S_mo_407338 Complex
noncomputable section
variable {n k : ℕ}

lemma total_exp (g : Graph n k) (l : Fin k → ℝ) :
    phase (total g l) = ∏ e, (phase (l e))^(weight g e) := by
  unfold phase total
  push_cast
  rw [Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro e _
  rw [mul_assoc,Complex.exp_nat_mul]

def extendReal {ι K : Type} [Field K] (φ : (ι → ℂ) →+* K) : (ι → ℝ) →+* K :=
  φ.comp (RingHom.pi fun x => Complex.ofRealHom.comp (Pi.evalRingHom (fun _ : ι => ℝ) x))

lemma equation (g : Graph n k) :
    ∃ P : Polynomial ℚ, P ≠ 0 ∧ ∀ a l, net g a l → Polynomial.aeval (phase (total g l)) P = 0 := by
  let T := {p : Frame n k × (Fin k → ℝ) // net g p.1 p.2}
  let f := fun x : T => phase (total g x.val.2)
  suffices u : ∃ P : Polynomial ℚ, P ≠ 0 ∧ ∀ t, Polynomial.aeval (f t) P = 0 by
    obtain ⟨P,hp,e⟩ := u
    exact ⟨P,hp,fun a l h => e ⟨(a,l),h⟩⟩
  apply common
  intro ι K _ _ x φ D
  let F := extendReal φ
  let p := fun r j (y : ι) => (x y).val.1.p r j
  let v := fun e j (y : ι) => (x y).val.1.v e j
  let l := fun (y : ι) => (x y).val.2
  let c := fun e y => (phase (l y e)).re
  let s := fun e y => (phase (l y e)).im
  let i := fun _ : ι => I
  have cast (a : ι → ℝ) : F a = φ (fun y => (a y:ℂ)) := rfl
  have u : f ∘ x = ∏ e, ((fun y => (c e y:ℂ)) + i*(fun y => (s e y:ℂ)))^(weight g e) := by
    funext y
    rw [Function.comp_apply,Finset.prod_apply]
    apply (total_exp g _).trans
    apply Finset.prod_congr rfl
    intro e _
    simp only [Pi.pow_apply,Pi.add_apply,Pi.mul_apply,i,c,s]
    rw [mul_comm I,Complex.re_add_im]
  rw [u,map_prod]
  simp only [map_pow,map_add,map_mul,←cast]
  have ii : φ i ^2 = -1 := by
    rw [←map_pow,show i^2 = -1 from funext (fun _ => I_sq),map_neg,map_one]
  apply stationary D g (fun r j => F (p r j)) (fun e j => F (v e j))
    (fun e => F (c e)) (fun e => F (s e)) _ ii
  · intro r
    have h : ∑ j, p r j * p r j = 1 := by
      funext y
      rw [Finset.sum_apply]
      exact (x y).property.2.1.1 r
    simpa only [inner3,map_one,map_sum,map_mul] using congrArg F h
  · intro e
    have h : (c e)^2 + (s e)^2 = 1 := by
      funext y
      exact pc (l y e)
    simpa only [map_pow,map_one,map_add] using congrArg F h
  · intro e
    have h : ∑ j, v e j * v e j = 1 := by
      funext y
      rw [Finset.sum_apply]
      exact ((x y).property.2.1.2.1 e).1
    have o : ∑ j, p (g.src e) j * v e j = 0 := by
      funext y
      rw [Finset.sum_apply]
      exact ((x y).property.2.1.2.1 e).2.1
    refine ⟨?_,?_,?_⟩
    · simpa only [inner3,map_one,map_sum,map_mul] using congrArg F h
    · simpa only [inner3,map_zero,map_sum,map_mul] using congrArg F o
    · funext j
      have u : p (g.dst e) j = c e * p (g.src e) j + s e * v e j := by
        funext y
        exact congrFun ((x y).property.2.1.2.1 e).2.2.symm j
      rw [u,map_add,map_mul,map_mul]
  · intro r j
    have h : ∑ e, (weight g e : ι → ℝ) *
        ((if g.src e = r then v e j else 0) +
         (if g.dst e = r then s e*p (g.src e) j-c e*v e j else 0)) = 0 := by
      funext y
      rw [Finset.sum_apply]
      apply Eq.trans _ ((x y).property.2.1.2.2 r j)
      apply Finset.sum_congr rfl
      intro e _
      simp only [Pi.mul_apply,Pi.natCast_apply,Pi.add_apply,Pi.sub_apply,ite_apply,Pi.zero_apply]
      rfl
    simpa only [map_sum,map_mul,map_add,map_natCast,apply_ite F,map_zero,map_sub] using congrArg F h

end
end Spherical

namespace Spherical
open Complex OMA.S_mo_407338
open scoped Real
noncomputable section
variable {n k : ℕ}

lemma all_lengths (g : Graph n k) (P : Polynomial ℚ) (hP : P ≠ 0)
    (h : ∀ a l, net g a l → Polynomial.aeval (phase (total g l)) P = 0) :
    Set.Finite {t : ℝ | ∃ a l, net g a l ∧ total g l = t} := by
  let B := ∑ e, weight g e
  let A := {z | z ∈ P.aroots ℂ}
  have af : A.Finite := (P.aroots ℂ).finite_toSet
  let E := {r : ℝ | 0 ≤ r ∧ r < 2*π ∧ phase r ∈ A}
  have ef : E.Finite := by
    apply Set.Finite.of_finite_image (f := phase) (af.subset ?_)
    · intro x hx y hy e
      rcases lt_trichotomy x y with l|l|l
      · have i := (order hx.1 hx.2.1 hy.1 hy.2.1).mpr l
        rw [e] at i
        exact ((order hy.1 hy.2.1 hy.1 hy.2.1).mp i).false.elim
      · exact l
      have i := (order hy.1 hy.2.1 hx.1 hx.2.1).mpr l
      rw [e] at i
      exact ((order hy.1 hy.2.1 hy.1 hy.2.1).mp i).false.elim
    · rintro _ ⟨r,hr,rfl⟩;exact hr.2.2
  apply (((Set.finite_Iic B).prod ef).image (fun x => 2*π*(x.1:ℝ)+x.2)).subset
  rintro _ ⟨a,l,t,rfl⟩
  have p (u : ℝ) (hu : u ∈ lengths g l) : 0<u ∧ u ≤ 2*π := by
    obtain ⟨x,hx,tx⟩ := List.mem_flatten.mp hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [(List.mem_replicate.mp tx).2]
    exact t.1 i
  obtain ⟨r,rp,rt,_,v⟩ := walk _ p
  rw [ls] at v
  let q := (sweep ((lengths g l).map phase)).1
  have ub : total g l ≤ 2*π*(B:ℝ) := by
    unfold total B
    rw [Nat.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (t.1 e).2 (by positivity)
  have qb : q ≤ B := by
    have m : 2*π*(q:ℝ) ≤ 2*π*(B:ℝ) := le_trans (le_add_of_nonneg_right rp) (v.ge.trans ub)
    exact_mod_cast (le_of_mul_le_mul_left m Real.two_pi_pos)
  have m : phase r ∈ A := by
    have cyc : phase (2*π*(q:ℝ)) = 1 := by
      unfold phase
      push_cast
      rw [show 2*(π:ℂ)*q*I=(q:ℂ)*(2*π*I) by ring,exp_nat_mul,exp_two_pi_mul_I,one_pow]
    have b := h a l t
    rw [v,p_add,cyc,one_mul] at b
    exact Polynomial.mem_aroots.mpr ⟨hP,b⟩
  exact ⟨(q,r),⟨qb,rp,rt,m⟩,v.symm⟩

end
end Spherical
open Spherical
theorem OMA.solution : type_of% @OMA.S_mo_407338.main := by
  intro n k g
  obtain ⟨P,h,e⟩ := equation g
  exact ⟨classify g,⟨P,h,e⟩,all_lengths g P h e⟩
