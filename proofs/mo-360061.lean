import OMAStatements.S_mo_360061
import Mathlib

-- Problem: mo-360061
-- Upstream: https://mathoverflow.net/questions/360061
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_360061

open OMA.S_mo_360061
open Polynomial

theorem natSum_split (m : Nat) (f : Fin m → Nat) (i : Fin m) :
    f i ≤ natSum m f ∧ ∀ j : Fin m, j ≠ i → f i + f j ≤ natSum m f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [natSum]
    let g : Fin m → Nat := fun j => f j.castSucc
    change f i ≤ natSum m g + f (Fin.last m) ∧
      ∀ j : Fin (m+1), j ≠ i → f i + f j ≤ natSum m g + f (Fin.last m)
    refine Fin.lastCases ?_ (fun a => ?_) i
    · constructor
      · omega
      · intro j
        refine Fin.lastCases ?_ (fun b => ?_) j
        · intro hj
          exact (hj rfl).elim
        · intro _
          have h := (ih g b).1
          change f b.castSucc ≤ natSum m g at h
          omega
    · have ha := (ih g a).1
      change f a.castSucc ≤ natSum m g at ha
      constructor
      · omega
      · intro j
        refine Fin.lastCases ?_ (fun b => ?_) j
        · intro _
          omega
        · intro hj
          have hab : b ≠ a := fun e => hj (congrArg Fin.castSucc e)
          have h := (ih g a).2 b hab
          change f a.castSucc + f b.castSucc ≤ natSum m g at h
          omega

theorem partOne : Part1 := by
  intro g m δ h ⟨i, hi⟩
  have hb := natSum_split m δ i
  refine ⟨by omega, i, by omega, ?_⟩
  intro j hj
  have := hb.2 j hj
  omega

theorem partTwo : Part2 := by
  intro C h
  have hv (d : Int) (hd : 1 ≤ d) : C.h1 d = 0 :=
    C.h1_vanish d (by rw [h]; norm_num; exact hd)
  have hh (d : Nat) (hd : 1 ≤ d) : C.h0 (d : Int) = d ∧ C.h1 (d : Int) = 0 := by
    have hvd := hv (d : Int) (by exact_mod_cast hd)
    have hr := C.riemann_roch (d : Int)
    rw [h, hvd] at hr
    exact ⟨by omega, hvd⟩
  have h3 : C.h0 3 = 3 ∧ C.h1 3 = 0 := hh 3 (by omega)
  refine ⟨hh, h3, ?_, ?_⟩
  · intro a b c hr hs
    rw [h3.1, h3.2] at hr
    rw [h3.1] at hs
    omega
  · intro d hd
    subst d
    norm_num
    exact ⟨(hh 1 (by omega)).2, (hh 1 (by omega)).1⟩

section Bridge
variable {k : Type} [Field k]

noncomputable def truncP (f : OMA.S_mo_360061.Poly k) : Nat → Polynomial k
  | 0 => C (f 0)
  | d+1 => truncP f d + monomial (d+1) (f (d+1))

theorem coeff_trunc (f : OMA.S_mo_360061.Poly k) (d n : Nat) :
    (truncP f d).coeff n = if n ≤ d then f n else 0 := by
  induction d with
  | zero => by_cases hn : n = 0 <;> simp [truncP, coeff_C, hn]
  | succ d ih =>
    rw [truncP, coeff_add, ih, coeff_monomial]
    by_cases h : n ≤ d
    · simp [h, show n ≤ d+1 by omega, show d+1 ≠ n by omega]
    · by_cases h' : n = d+1
      · subst n
        simp
      · simp [h, Ne.symm h', show ¬ n ≤ d+1 by omega]

theorem coeff_trunc_eq (f : OMA.S_mo_360061.Poly k) (d : Nat) (h : DegLe d f) :
    (truncP f d).coeff = f := by
  funext n
  rw [coeff_trunc]
  split
  · rfl
  · exact (h n (by omega)).symm

theorem degree_trunc (f : OMA.S_mo_360061.Poly k) (d : Nat) : (truncP f d).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp [coeff_trunc, show ¬ n ≤ d by omega]

theorem trunc_coeff (p : Polynomial k) (d : Nat) (h : p.natDegree ≤ d) :
    truncP p.coeff d = p := by
  ext n
  rw [coeff_trunc]
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem coeff_bound (p : Polynomial k) (d : Nat) (h : p.natDegree ≤ d) :
    DegLe d p.coeff := natDegree_le_iff_coeff_eq_zero.mp h

theorem finSum_eq (d : Nat) (f : Nat → k) :
    finSum d f = ∑ i ∈ Finset.range (d+1), f i := by
  induction d with
  | zero => simp [finSum]
  | succ d ih => rw [finSum, ih, Finset.sum_range_succ f (d+1)]

theorem coeff_product (p q : Polynomial k) :
    (p*q).coeff = polyMul p.coeff q.coeff := by
  funext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  simp [polyMul, finSum_eq]

theorem coeff_const (a : k) : (C a).coeff = polyConst a := by
  funext n
  simp [polyConst, coeff_C]

theorem coeff_plus (p q : Polynomial k) : (p+q).coeff = polyAdd p.coeff q.coeff := by
  funext n
  rfl

theorem coeff_scale (a : k) (p : Polynomial k) :
    (C a*p).coeff = polySmul a p.coeff := by
  funext n
  simp [coeff_C_mul, polySmul]

theorem coeff_power (p : Polynomial k) (n : Nat) :
    (p^n).coeff = polyPow p.coeff n := by
  induction n with
  | zero => simp [polyPow, ← coeff_const]
  | succ n ih => rw [pow_succ, coeff_product, ih, polyPow]

theorem coeff_comp (f : OMA.S_mo_360061.Poly k) (d : Nat) (p : Polynomial k) :
    ((truncP f d).comp p).coeff = polyComp d f p.coeff := by
  induction d with
  | zero => simp [truncP, polyComp, coeff_const]
  | succ d ih =>
    rw [truncP, add_comp, coeff_plus, ih, polyComp]
    congr 1
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      coeff_scale, coeff_power]

theorem eval_trunc (f : OMA.S_mo_360061.Poly k) (d : Nat) (t : k) :
    (truncP f d).eval t = polyEval d f t := by
  induction d with
  | zero => simp [truncP, polyEval, finSum]
  | succ d ih =>
    rw [truncP, eval_add, ih, eval_monomial]
    rfl

theorem coeff_deriv (p : Polynomial k) :
    p.derivative.coeff = polyDeriv p.coeff := by
  funext n
  simp [coeff_derivative, polyDeriv, mul_comm, Nat.cast_add]

theorem eval_coeff (p : Polynomial k) (d : Nat) (t : k) (h : p.natDegree ≤ d) :
    polyEval d p.coeff t = p.eval t := by
  rw [← eval_trunc, trunc_coeff _ _ h]

theorem cuspXcoeff : ((X : Polynomial k)^2).coeff = cuspX := by
  funext n
  simp [coeff_X_pow, cuspX]

theorem cuspYcoeff : ((X : Polynomial k)^3).coeff = cuspY := by
  funext n
  simp [coeff_X_pow, cuspY]

theorem nodeUcoeff : ((X : Polynomial k)^2-X).coeff = nodeU := by
  funext n
  simp only [coeff_sub, coeff_X_pow, coeff_X, nodeU]
  rcases n with _ | _ | _ | n <;> simp

theorem nodeVcoeff : ((X : Polynomial k)^3-X^2).coeff = nodeV := by
  funext n
  simp only [coeff_sub, coeff_X_pow, nodeV]
  rcases n with _ | _ | _ | _ | n <;> simp

end Bridge

end OMA.Aux_mo_360061

namespace OMA.Aux_mo_360061

open OMA.S_mo_360061
open Polynomial

section Normal
variable {k : Type} [Field k]

theorem lower_by_monic (p B : Polynomial k) (d : Nat)
    (hp : p.natDegree ≤ d+1) (hB : B.Monic) (hd : B.natDegree = d+1) :
    (p - C (p.coeff (d+1))*B).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub, coeff_C_mul]
  by_cases h : n = d+1
  · subst n
    rw [← hd, hB.coeff_natDegree, mul_one, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < n by omega),
      coeff_eq_zero_of_natDegree_lt (show B.natDegree < n by omega), mul_zero, sub_zero]

theorem normal_exists (U V : Polynomial k) (hU : U.Monic) (hV : V.Monic)
    (du : U.natDegree = 2) (dv : V.natDegree = 3)
    (G : Polynomial k → Prop)
    (base : ∀ p, p.natDegree ≤ 1 → G p → p = C (p.coeff 0))
    (even_step : ∀ p a i, G p → G (p - C a * U^i))
    (odd_step : ∀ p a i, G p → G (p - C a * (V * U^i)))
    (d : Nat) (p : Polynomial k) (hp : p.natDegree ≤ d) (hg : G p) :
    ∃ P Q : Polynomial k, P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧
      p = P.comp U + V * Q.comp U := by
  induction d generalizing p with
  | zero =>
    refine ⟨C (p.coeff 0), 0, by simp, by simp, ?_⟩
    simpa using base p (by omega) hg
  | succ d ih =>
    by_cases hd : d = 0
    · refine ⟨C (p.coeff 0), 0, by simp, by simp, ?_⟩
      simpa using base p (by omega) hg
    · by_cases he : (d+1) % 2 = 0
      · let i := (d+1)/2
        have hi : i*2 = d+1 := by dsimp [i]; omega
        have hB : (U^i).natDegree = d+1 := by rw [natDegree_pow, du, hi]
        obtain ⟨P,Q,hP,hQ,hPQ⟩ := ih _ (lower_by_monic p _ d hp (hU.pow i) hB)
          (even_step p _ i hg)
        refine ⟨P + C (p.coeff (d+1))*X^i, Q, ?_, by omega, ?_⟩
        · exact (natDegree_add_le _ _).trans (max_le (by omega)
            ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
        · rw [add_comp, mul_comp, C_comp, pow_comp, X_comp]
          linear_combination hPQ
      · let i := (d+1-3)/2
        have hi : 3+i*2 = d+1 := by dsimp [i]; omega
        have hB : (V*U^i).natDegree = d+1 := by
          rw [hV.natDegree_mul (hU.pow i), natDegree_pow, du, dv, hi]
        obtain ⟨P,Q,hP,hQ,hPQ⟩ := ih _ (lower_by_monic p _ d hp (hV.mul (hU.pow i)) hB)
          (odd_step p _ i hg)
        refine ⟨P, Q + C (p.coeff (d+1))*X^i, by omega, ?_, ?_⟩
        · exact (natDegree_add_le _ _).trans (max_le (by omega)
            ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
        · rw [add_comp, mul_comp, C_comp, pow_comp, X_comp]
          linear_combination hPQ

theorem comp_nonzero (P U : Polynomial k) (du : U.natDegree = 2) (hp : P ≠ 0) :
    P.comp U ≠ 0 := by
  intro h
  rcases comp_eq_zero_iff.mp h with h' | ⟨_, h'⟩
  · exact hp h'
  · have := congrArg natDegree h'
    rw [du, natDegree_C] at this
    omega

theorem normal_zero (U V P Q : Polynomial k)
    (du : U.natDegree = 2) (dv : V.natDegree = 3)
    (h : P.comp U + V * Q.comp U = 0) : P = 0 ∧ Q = 0 := by
  have hv : V ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at dv
    omega
  by_cases hq : Q = 0
  · subst Q
    simp at h
    exact ⟨by by_contra hn; exact comp_nonzero P U du hn h, rfl⟩
  · have hq' : Q.comp U ≠ 0 := comp_nonzero Q U du hq
    have hdeg : (V * Q.comp U).natDegree = 3+Q.natDegree*2 := by
      rw [natDegree_mul hv hq', natDegree_comp, du, dv]
    have heq : P.comp U = -(V * Q.comp U) := eq_neg_of_add_eq_zero_left h
    have hd := congrArg natDegree heq
    rw [natDegree_comp, du, natDegree_neg, hdeg] at hd
    omega

theorem normal_unique (U V P Q P' Q' : Polynomial k)
    (du : U.natDegree = 2) (dv : V.natDegree = 3)
    (h : P.comp U + V*Q.comp U = P'.comp U + V*Q'.comp U) : P = P' ∧ Q = Q' := by
  have hh : (P-P').comp U + V*(Q-Q').comp U = 0 := by
    rw [sub_comp, sub_comp]
    linear_combination h
  have hz := normal_zero U V (P-P') (Q-Q') du dv hh
  exact ⟨sub_eq_zero.mp hz.1, sub_eq_zero.mp hz.2⟩

theorem coeffLinear (p : Polynomial k) (hp : p.natDegree ≤ 1) :
    p = C (p.coeff 0) + C (p.coeff 1)*X := by
  calc
    p = truncP p.coeff 1 := (trunc_coeff p 1 hp).symm
    _ = _ := by simp [truncP, ← C_mul_X_pow_eq_monomial]

theorem cusp_base (p : Polynomial k) (hp : p.natDegree ≤ 1) (hg : p.coeff 1 = 0) :
    p = C (p.coeff 0) := by
  conv_lhs => rw [coeffLinear p hp]
  simp [hg]

theorem node_base (p : Polynomial k) (hp : p.natDegree ≤ 1) (hg : p.eval 0 = p.eval 1) :
    p = C (p.coeff 0) := by
  have h := coeffLinear p hp
  conv at hg =>
    lhs
    rw [h]
  conv at hg =>
    rhs
    rw [h]
  simp at hg
  conv_lhs => rw [h]
  simp [hg]

theorem cusp_even (p : Polynomial k) (a : k) (i : Nat) (h : p.coeff 1 = 0) :
    (p - C a * ((X : Polynomial k)^2)^i).coeff 1 = 0 := by
  rw [coeff_sub, coeff_C_mul, ← pow_mul, coeff_X_pow, h]
  simp [show 1 ≠ 2*i by omega]

theorem cusp_odd (p : Polynomial k) (a : k) (i : Nat) (h : p.coeff 1 = 0) :
    (p - C a * ((X : Polynomial k)^3 * ((X : Polynomial k)^2)^i)).coeff 1 = 0 := by
  rw [coeff_sub, coeff_C_mul, ← pow_mul, ← pow_add, coeff_X_pow, h]
  simp [show 1 ≠ 3+2*i by omega]

theorem node_even (p : Polynomial k) (a : k) (i : Nat) (h : p.eval 0 = p.eval 1) :
    (p - C a * ((X : Polynomial k)^2-X)^i).eval 0 =
    (p - C a * ((X : Polynomial k)^2-X)^i).eval 1 := by
  simp [eval_sub, eval_mul, eval_pow, h]

theorem node_odd (p : Polynomial k) (a : k) (i : Nat) (h : p.eval 0 = p.eval 1) :
    (p - C a * (((X : Polynomial k)^3-X^2) * (X^2-X)^i)).eval 0 =
    (p - C a * (((X : Polynomial k)^3-X^2) * (X^2-X)^i)).eval 1 := by
  simp [eval_sub, eval_mul, eval_pow, h]

theorem node_monicU : ((X : Polynomial k)^2-X).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (n := 2)
  · exact (natDegree_sub_le _ _).trans (by simp)
  · simp [coeff_sub, coeff_X_pow, coeff_X]

theorem node_degreeU : ((X : Polynomial k)^2-X).natDegree = 2 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

theorem node_monicV : ((X : Polynomial k)^3-X^2).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (n := 3)
  · exact (natDegree_sub_le _ _).trans (by simp)
  · simp [coeff_sub, coeff_X_pow]

theorem node_degreeV : ((X : Polynomial k)^3-X^2).natDegree = 3 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

end Normal

end OMA.Aux_mo_360061

namespace OMA.Aux_mo_360061

open OMA.S_mo_360061
open Polynomial

section Representation
variable {k : Type} [Field k]

theorem normal_coeff_eq (U V P Q : Polynomial k) (d : Nat)
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
    (P.comp U + V * Q.comp U).coeff =
      polyAdd (polyComp d P.coeff U.coeff) (polyMul V.coeff (polyComp d Q.coeff U.coeff)) := by
  have hpc := coeff_comp P.coeff d U
  have hqc := coeff_comp Q.coeff d U
  rw [trunc_coeff _ _ hP] at hpc
  rw [trunc_coeff _ _ hQ] at hqc
  rw [coeff_plus, coeff_product, hpc, hqc]

theorem normal_coeff_unique (U V : Polynomial k) (du : U.natDegree = 2) (dv : V.natDegree = 3)
    (d : Nat) (f : OMA.S_mo_360061.Poly k) (hf : DegLe d f)
    (hex : ∃ P Q : Polynomial k, P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧
      truncP f d = P.comp U + V*Q.comp U) :
    ∃! pq : OMA.S_mo_360061.Poly k × OMA.S_mo_360061.Poly k,
      DegLe d pq.1 ∧ DegLe d pq.2 ∧
      f = polyAdd (polyComp d pq.1 U.coeff) (polyMul V.coeff (polyComp d pq.2 U.coeff)) := by
  obtain ⟨P,Q,hP,hQ,heq⟩ := hex
  have he : f = (P.comp U + V*Q.comp U).coeff := by
    rw [← heq, coeff_trunc_eq _ _ hf]
  refine ⟨(P.coeff,Q.coeff), ⟨coeff_bound _ _ hP, coeff_bound _ _ hQ,
    he.trans (normal_coeff_eq _ _ _ _ _ hP hQ)⟩, ?_⟩
  rintro ⟨p,q⟩ ⟨hp,hq,he'⟩
  let p' := truncP p d
  let q' := truncP q d
  have hpc : p'.coeff = p := coeff_trunc_eq _ _ hp
  have hqc : q'.coeff = q := coeff_trunc_eq _ _ hq
  have hEq : p'.comp U + V*q'.comp U = P.comp U + V*Q.comp U := by
    ext n
    have hh := normal_coeff_eq U V p' q' d (degree_trunc _ _) (degree_trunc _ _)
    rw [hpc, hqc, ← he'] at hh
    exact congrFun (hh.trans he) n
  have huu := normal_unique U V p' q' P Q du dv hEq
  apply Prod.ext
  · exact hpc.symm.trans (congrArg Polynomial.coeff huu.1)
  · exact hqc.symm.trans (congrArg Polynomial.coeff huu.2)

theorem cusp_representation (d : Nat) (f : OMA.S_mo_360061.Poly k)
    (hf : DegLe d f) (hg : InCuspRing f) :
    ∃! pq : OMA.S_mo_360061.Poly k × OMA.S_mo_360061.Poly k,
      DegLe d pq.1 ∧ DegLe d pq.2 ∧
      f = polyAdd (polyComp d pq.1 cuspX) (polyMul cuspY (polyComp d pq.2 cuspX)) := by
  have h : (truncP f d).coeff 1 = 0 := by rw [coeff_trunc_eq _ _ hf]; exact hg
  have hex := normal_exists ((X : Polynomial k)^2) (X^3) (monic_X_pow _) (monic_X_pow _)
    (natDegree_X_pow _) (natDegree_X_pow _) (fun p => p.coeff 1 = 0)
    cusp_base cusp_even cusp_odd d (truncP f d) (degree_trunc _ _) h
  simpa only [cuspXcoeff, cuspYcoeff] using
    normal_coeff_unique ((X : Polynomial k)^2) (X^3) (natDegree_X_pow _) (natDegree_X_pow _) d f hf hex

theorem node_representation (d : Nat) (f : OMA.S_mo_360061.Poly k)
    (hf : InNodeRing d f) :
    ∃! pq : OMA.S_mo_360061.Poly k × OMA.S_mo_360061.Poly k,
      DegLe d pq.1 ∧ DegLe d pq.2 ∧
      f = polyAdd (polyComp d pq.1 nodeU) (polyMul nodeV (polyComp d pq.2 nodeU)) := by
  have h : (truncP f d).eval 0 = (truncP f d).eval 1 := by
    rw [eval_trunc, eval_trunc]; exact hf.2
  have hex := normal_exists ((X : Polynomial k)^2-X) (X^3-X^2) node_monicU node_monicV
    node_degreeU node_degreeV (fun p => p.eval 0 = p.eval 1)
    node_base node_even node_odd d (truncP f d) (degree_trunc _ _) h
  simpa only [nodeUcoeff, nodeVcoeff] using
    normal_coeff_unique ((X : Polynomial k)^2-X) (X^3-X^2) node_degreeU node_degreeV d f hf.1 hex

theorem cusp_relation : polyMul (cuspY : OMA.S_mo_360061.Poly k) cuspY = polyPow cuspX 3 := by
  rw [← cuspYcoeff, ← cuspXcoeff, ← coeff_product, ← coeff_power]
  congr 1
  ring

theorem node_relation :
    polyMul (nodeV : OMA.S_mo_360061.Poly k) nodeV =
      polyAdd (polyMul nodeU nodeV) (polyPow nodeU 3) := by
  rw [← nodeVcoeff, ← nodeUcoeff, ← coeff_product, ← coeff_product, ← coeff_power, ← coeff_plus]
  congr 1
  ring

end Representation

end OMA.Aux_mo_360061

namespace OMA.Aux_mo_360061

open OMA.S_mo_360061
open Polynomial

section Small
variable {k : Type} [Field k]

theorem cusp_span (f : OMA.S_mo_360061.Poly k) (hf : DegLe 3 f) (hg : InCuspRing f) :
    ∃! triple : k × k × k,
      f = polyAdd (polyConst triple.1)
        (polyAdd (polySmul triple.2.1 cuspX) (polySmul triple.2.2 cuspY)) := by
  have h1 : f 1 = 0 := hg
  refine ⟨(f 0, f 2, f 3), ?_, ?_⟩
  · funext n
    by_cases hn : n ≤ 3
    · interval_cases n <;> simp [polyAdd, polyConst, polySmul, cuspX, cuspY, h1]
    · simp [polyAdd, polyConst, polySmul, cuspX, cuspY,
        hf n (by omega), show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
  · rintro ⟨a,b,c⟩ h
    have ha := congrFun h 0
    have hb := congrFun h 2
    have hc := congrFun h 3
    simp [polyAdd, polyConst, polySmul, cuspX, cuspY] at ha hb hc
    exact Prod.ext ha.symm (Prod.ext hb.symm hc.symm)

theorem cusp_point (s t : k) (h2 : s^2 = t^2) (h3 : s^3 = t^3) : s = t := by
  have h : (s-t)*t^2 = 0 := by linear_combination h3 - s*h2
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · have ht : t = 0 := by simpa using h
    have hs : s = 0 := by simpa [ht] using h2
    rw [hs, ht]

theorem cusp_tangent (t : k) (ht : t ≠ 0) :
    ¬ ((2:k)*t = 0 ∧ (3:k)*t^2 = 0) := by
  rintro ⟨h2,h3⟩
  have h : t^2 = 0 := by linear_combination h3 - t*h2
  exact ht (by simpa using h)

theorem cusp_product (g h : OMA.S_mo_360061.Poly k) (hg : InCuspMaxIdeal g) (hh : InCuspMaxIdeal h) :
    polyMul g h 0 = 0 ∧ polyMul g h 2 = 0 ∧ polyMul g h 3 = 0 := by
  rcases hg with ⟨hg0,hg1⟩
  rcases hh with ⟨hh0,hh1⟩
  norm_num [polyMul, finSum, hg0, hg1, hh0, hh1]

theorem cusp_cot (a b c : k) :
    ∃! f : OMA.S_mo_360061.Poly k,
      DegLe 3 f ∧ InCuspRing f ∧ f 0 = a ∧ f 2 = b ∧ f 3 = c := by
  let f : OMA.S_mo_360061.Poly k := fun n => if n=0 then a else if n=2 then b else if n=3 then c else 0
  refine ⟨f, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      simp [f, show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]
    · simp [f, InCuspRing]
    · simp [f]
    · simp [f]
    · simp [f]
  · rintro g ⟨hg,h1,h0,h2,h3⟩
    have hg1 : g 1 = 0 := h1
    funext n
    by_cases hn : n ≤ 3
    · interval_cases n <;> simp [f, h0, hg1, h2, h3]
    · simp [f, hg n (by omega), show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega]

theorem eval3zero (f : OMA.S_mo_360061.Poly k) : polyEval 3 f 0 = f 0 := by
  norm_num [polyEval, finSum]

theorem eval3one (f : OMA.S_mo_360061.Poly k) : polyEval 3 f 1 = f 0 + f 1 + f 2 + f 3 := by
  norm_num [polyEval, finSum]

theorem deriv3zero (f : OMA.S_mo_360061.Poly k) : polyEval 3 (polyDeriv f) 0 = f 1 := by
  rw [eval3zero]
  norm_num [polyDeriv]

theorem deriv3one (f : OMA.S_mo_360061.Poly k) (hf : DegLe 3 f) :
    polyEval 3 (polyDeriv f) 1 = f 1 + 2*f 2 + 3*f 3 := by
  rw [eval3one]
  norm_num [polyDeriv, hf 4 (by omega)]

theorem node_span (f : OMA.S_mo_360061.Poly k) (hg : InNodeRing 3 f) :
    ∃! triple : k × k × k,
      f = polyAdd (polyConst triple.1)
        (polyAdd (polySmul triple.2.1 nodeU) (polySmul triple.2.2 nodeV)) := by
  obtain ⟨hf, he⟩ := hg
  rw [eval3zero, eval3one] at he
  refine ⟨(f 0, -f 1, f 3), ?_, ?_⟩
  · funext n
    by_cases hn : n ≤ 3
    · interval_cases n <;> simp [polyAdd, polyConst, polySmul, nodeU, nodeV]
      linear_combination -he
    · simp [polyAdd, polyConst, polySmul, nodeU, nodeV,
        hf n (by omega), show n ≠ 0 by omega, show n ≠ 1 by omega,
        show n ≠ 2 by omega, show n ≠ 3 by omega]
  · rintro ⟨a,b,c⟩ h
    have ha := congrFun h 0
    have hb := congrFun h 1
    have hc := congrFun h 3
    simp [polyAdd, polyConst, polySmul, nodeU, nodeV] at ha hb hc
    refine Prod.ext ha.symm (Prod.ext ?_ hc.symm)
    linear_combination hb

theorem node_point (s t : k) :
    (s^2-s = t^2-t ∧ s^3-s^2 = t^3-t^2) ↔
      (s=t ∨ ((s=0 ∨ s=1) ∧ (t=0 ∨ t=1))) := by
  constructor
  · rintro ⟨h2,h3⟩
    have h : (s-t)*(t^2-t) = 0 := by linear_combination h3 - s*h2
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      have ht : t*(t-1) = 0 := by linear_combination h
      have hs : s*(s-1) = 0 := by linear_combination h2 + h
      exact ⟨(mul_eq_zero.mp hs).imp_right sub_eq_zero.mp,
        (mul_eq_zero.mp ht).imp_right sub_eq_zero.mp⟩
  · rintro (rfl | ⟨hs,ht⟩)
    · exact ⟨rfl,rfl⟩
    · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

theorem node_tangent (t : k) (h0 : t ≠ 0) (_h1 : t ≠ 1) :
    ¬ ((2:k)*t-1 = 0 ∧ (3:k)*t^2-(2:k)*t = 0) := by
  rintro ⟨h2,h3⟩
  have h : t^2-t = 0 := by linear_combination h3 - t*h2
  have ht : t*(t-1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp ht with h' | h'
  · exact h0 h'
  · exact _h1 (sub_eq_zero.mp h')

theorem node_product (d₁ d₂ : Nat) (g h : OMA.S_mo_360061.Poly k)
    (hg : InNodeMaxIdeal d₁ g) (hh : InNodeMaxIdeal d₂ h) :
    polyEval (d₁+d₂) (polyMul g h) 0 = 0 ∧
    polyEval (d₁+d₂) (polyDeriv (polyMul g h)) 0 = 0 ∧
    polyEval (d₁+d₂) (polyDeriv (polyMul g h)) 1 = 0 := by
  let P := truncP g d₁
  let Q := truncP h d₂
  have hPc : P.coeff = g := coeff_trunc_eq _ _ hg.1
  have hQc : Q.coeff = h := coeff_trunc_eq _ _ hh.1
  have hPQ : (P*Q).coeff = polyMul g h := by rw [coeff_product,hPc,hQc]
  have hdeg : (P*Q).natDegree ≤ d₁+d₂ :=
    (natDegree_mul_le).trans (Nat.add_le_add (degree_trunc _ _) (degree_trunc _ _))
  have hdeg' : (P*Q).derivative.natDegree ≤ d₁+d₂ :=
    (natDegree_derivative_le _).trans (by omega)
  have hp0 : P.eval 0 = 0 := (eval_trunc _ _ _).trans hg.2.1
  have hp1 : P.eval 1 = 0 := (eval_trunc _ _ _).trans hg.2.2
  have hq0 : Q.eval 0 = 0 := (eval_trunc _ _ _).trans hh.2.1
  have hq1 : Q.eval 1 = 0 := (eval_trunc _ _ _).trans hh.2.2
  rw [← hPQ, ← coeff_deriv, eval_coeff _ _ _ hdeg,
    eval_coeff _ _ _ hdeg', eval_coeff _ _ _ hdeg']
  simp [derivative_mul, eval_mul, eval_add, hp0,hp1,hq0,hq1]

theorem node_cot (a b c : k) :
    ∃! f : OMA.S_mo_360061.Poly k,
      InNodeRing 3 f ∧ polyEval 3 f 0 = a ∧ polyEval 3 (polyDeriv f) 0 = b ∧
      polyEval 3 (polyDeriv f) 1 = c := by
  let f : OMA.S_mo_360061.Poly k := fun n =>
    if n=0 then a else if n=1 then b else if n=2 then -2*b-c else if n=3 then b+c else 0
  have hf : DegLe 3 f := by
    intro n hn
    simp [f, show n ≠ 0 by omega, show n ≠ 1 by omega,
      show n ≠ 2 by omega, show n ≠ 3 by omega]
  refine ⟨f, ?_, ?_⟩
  · refine ⟨⟨hf, ?_⟩, ?_, ?_, ?_⟩
    · rw [eval3zero, eval3one]
      simp [f]
      ring
    · simp [eval3zero, f]
    · simp [deriv3zero, f]
    · rw [deriv3one _ hf]
      simp [f]
      ring
  · rintro g ⟨⟨hg,he⟩,h0,h1,hd⟩
    rw [eval3zero, eval3one] at he
    rw [eval3zero] at h0
    rw [deriv3zero] at h1
    rw [deriv3one _ hg] at hd
    have h2 : g 2 = -2*b-c := by linear_combination -3*he - hd - 2*h1
    have h3 : g 3 = b+c := by linear_combination 2*he + hd + h1
    funext n
    by_cases hn : n ≤ 3
    · interval_cases n <;> simp [f,h0,h1,h2,h3]
    · simp [f, hg n (by omega), show n ≠ 0 by omega, show n ≠ 1 by omega,
        show n ≠ 2 by omega, show n ≠ 3 by omega]

end Small

theorem partThree : Part3 := by
  intro k inst
  exact ⟨cusp_span, (by intro t; ring), (by ring), cusp_point, cusp_tangent,
    cusp_relation, cusp_representation, cusp_product, cusp_cot⟩

theorem partFour : Part4 := by
  intro k inst
  exact ⟨node_span, (by intro t; dsimp; ring), (by ring), node_point, node_tangent,
    node_relation, node_representation, node_product, node_cot⟩

end OMA.Aux_mo_360061

theorem OMA.solution : type_of% @OMA.S_mo_360061.main := by
  exact ⟨OMA.Aux_mo_360061.partOne, OMA.Aux_mo_360061.partTwo,
    OMA.Aux_mo_360061.partThree, OMA.Aux_mo_360061.partFour⟩
