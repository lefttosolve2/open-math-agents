import Research.PermutablePrimeTrinomials
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.KummerExtension

/-!
# Eisenstein irreducibility in prime-power degrees

The obstruction applies to a polynomial of the form A(X^m−1)+B X^j whenever
m is a power of p, p does not divide A, and p divides B exactly once. Applying
the criterion to the six mixed digit patterns in Slinko's *Absolute Primes*,
Theorem 3 (https://arxiv.org/abs/1811.08613), gives infinite families in
degrees that are powers of two, three, or five. A separate norm argument
extends irreducibility at every midpoint to all dyadic degrees and offsets.
-/

open Polynomial IntermediateField

namespace PrimePositions

private theorem coprime_eisenstein_trinomial {p n j : ℕ} (pp : p.Prime) (hj : 0<j) (jm : j<p^n)
    {A B : ℤ} (AB : IsCoprime A B) (hA : ¬(p:ℤ)∣A) (hB : (p:ℤ)∣B)
    (hB2 : ¬(p:ℤ)^2∣B) :
    Irreducible (C (A:ℚ)*(X^(p^n)-1) + C (B:ℚ)*X^j) := by
  let : Fact p.Prime := ⟨pp⟩
  let m := p^n
  let f : ℤ[X] := C A*X^m + (C B*X^j-C A)
  have an : A≠0 := by rintro rfl; exact hA (dvd_zero _)
  have hl : degree (C B*X^j-C A)<degree (C A*X^m) := by
    rw [degree_C_mul_X_pow m an]
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast jm)
    · exact degree_C_le.trans_lt (by exact_mod_cast (show 0<m from hj.trans jm))
  have nd : f.natDegree = m := by
    dsimp [f]
    rw [natDegree_add_eq_left_of_degree_lt hl,natDegree_C_mul_X_pow _ _ an]
  have lead : f.leadingCoeff=A := by
    change leadingCoeff (C A*X^m+(C B*X^j-C A))=A
    rw [add_comm,leadingCoeff_add_of_degree_lt hl,leadingCoeff_C_mul_X_pow]
  have ev : f.eval 1=B := by simp [f]
  have prim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro u h
    apply AB.isUnit_of_dvd'
    · rw [←lead,leadingCoeff]
      exact (C_dvd_iff_dvd_coeff u f).mp h _
    · simpa [ev] using (eval_dvd h (x:=1))
  have irr : Irreducible f := by
    apply generalizedEisenstein (K:=ZMod p) (q:=X-C (1:ℤ)) (p:=m)
    · simpa using (irreducible_X_sub_C (1:ZMod p))
    · exact monic_X_sub_C 1
    · exact prim
    · rw [nd]; exact hj.trans jm
    · rw [lead]; exact fun h => hA ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    · have bv : algebraMap ℤ (ZMod p) B=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hB
      rw [lead]
      simp only [f,m,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
        map_C,map_X,bv,C_0,zero_mul,C_1,Polynomial.map_one,sub_pow_char_pow,one_pow]
      ring
    · rw [modByMonic_X_sub_C_eq_C_eval,ev,map_C,ne_eq,C_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
      change B ∉ (RingHom.ker (Int.castRingHom (ZMod p)))^2
      rw [ZMod.ker_intCastRingHom,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact hB2
  have mp := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp irr
  convert mp using 1
  simp [f,m]
  ring

/-- A single prime divisor of the middle coefficient gives irreducibility for every
corresponding prime-power degree. The outer coefficients may have common factors
with the middle coefficient away from this prime. -/
theorem irreducible_prime_power_trinomial {p n j : ℕ} (pp : p.Prime) (hj : 0<j) (jm : j<p^n)
    {A B : ℤ} (hA : ¬(p:ℤ)∣A) (hB : (p:ℤ)∣B) (hB2 : ¬(p:ℤ)^2∣B) :
    Irreducible (C (A:ℚ)*(X^(p^n)-1) + C (B:ℚ)*X^j) := by
  have an : A≠0 := by rintro rfl; exact hA (dvd_zero _)
  obtain ⟨g,u,v,hg,hc,hu,hv⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left B an)
  have ug : ¬(p:ℤ)∣u := fun h => hA (hu ▸ dvd_mul_of_dvd_left h _)
  have gn : ¬(p:ℤ)∣(g:ℤ) := fun h => hA (hu ▸ dvd_mul_of_dvd_right h _)
  have pv : (p:ℤ)∣v := ((Nat.prime_iff_prime_int.mp pp).dvd_mul.mp (hv ▸ hB)).resolve_right gn
  have sq : ¬(p:ℤ)^2∣v := fun h => hB2 (hv ▸ dvd_mul_of_dvd_left h _)
  have hi := coprime_eisenstein_trinomial pp hj jm (Int.isCoprime_iff_gcd_eq_one.mpr hc) ug pv sq
  have gc : IsUnit (C (g:ℚ) : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hg.ne'))
  have e : C (A:ℚ)*(X^(p^n)-1)+C (B:ℚ)*X^j =
      C (g:ℚ)*(C (u:ℚ)*(X^(p^n)-1)+C (v:ℚ)*X^j) := by
    rw [hu,hv]
    push_cast
    simp only [map_mul]
    ring
  rw [e,irreducible_isUnit_mul gc]
  exact hi

private theorem irreducible_scaled_trinomial {p n j : ℕ} (pp : p.Prime) (hj : 0<j) (jm : j<p^n)
    {A B a b s : ℤ} {w : ℚ} (hw : w≠0) (hA : ¬(p:ℤ)∣A) (hB : (p:ℤ)∣B)
    (hB2 : ¬(p:ℤ)^2∣B) (ea : (a:ℚ)=w*A) (eb : ((9*(b-a):ℤ):ℚ)*(10:ℚ)^s=w*B) :
    Irreducible (permutableTrinomial (p^n) j a b s) := by
  have e : permutableTrinomial (p^n) j a b s =
      C w*(C (A:ℚ)*(X^(p^n)-1)+C (B:ℚ)*X^j) := by
    unfold permutableTrinomial
    rw [eb,ea]
    simp only [map_mul]
    ring
  rw [e,irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hw))]
  exact irreducible_prime_power_trinomial pp hj jm hA hB hB2

/-- At offset 1, every interior placement for all six pairs gives an
irreducible polynomial in every degree that is a power of five. -/
theorem irreducible_five_power_permutableTrinomial {n j : ℕ} (hj : 0<j) (jm : j<5^n)
    {a b : ℤ} (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ))) :
    Irreducible (permutableTrinomial (5^n) j a b 1) := by
  have checks : ∀ t ∈ ([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)]:List (ℤ×ℤ)),
      (¬(5:ℤ)∣t.1) ∧ (5:ℤ)∣(9*(t.2-t.1)*10) ∧ ¬(5:ℤ)^2∣(9*(t.2-t.1)*10) := by decide
  obtain ⟨a5,b5,b25⟩ := checks _ p
  apply irreducible_scaled_trinomial (p:=5) (w:=1) (by decide) hj jm one_ne_zero a5 b5 b25
  · simp
  · push_cast; simp

/-- Each surviving pair has a fixed small offset giving irreducibility at
every interior placement in every power-of-two degree. -/
theorem irreducible_two_power_permutableTrinomial {n j : ℕ} (hj : 0<j) (jm : j<2^n)
    {a b s : ℤ} (p : (a,b,s)∈([(1,3,0),(1,9,-2),(3,1,0),(3,7,-1),(7,3,-1),(7,9,0)] :
      List (ℤ×ℤ×ℤ))) : Irreducible (permutableTrinomial (2^n) j a b s) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · apply irreducible_scaled_trinomial (p:=2) (w:=1) (A:=1) (B:=18) (by decide) hj jm <;> first | decide | norm_num
  · apply irreducible_scaled_trinomial (p:=2) (w:=1/25) (A:=25) (B:=18) (by decide) hj jm <;> first | decide | norm_num
  · apply irreducible_scaled_trinomial (p:=2) (w:=1) (A:=3) (B:= -18) (by decide) hj jm <;> first | decide | norm_num
  · apply irreducible_scaled_trinomial (p:=2) (w:=1/5) (A:=15) (B:=18) (by decide) hj jm <;> first | decide | norm_num
  · apply irreducible_scaled_trinomial (p:=2) (w:=1/5) (A:=35) (B:= -18) (by decide) hj jm <;> first | decide | norm_num
  · apply irreducible_scaled_trinomial (p:=2) (w:=1) (A:=7) (B:=18) (by decide) hj jm <;> first | decide | norm_num

/-- When 3 is the repeated digit, either exceptional digit works at every offset
and every interior placement in every power-of-three degree. -/
theorem irreducible_three_power_permutableTrinomial {n j : ℕ} (hj : 0<j) (jm : j<3^n)
    {b : ℤ} (hb : b=1 ∨ b=7) (s:ℤ) : Irreducible (permutableTrinomial (3^n) j 3 b s) := by
  let d := 3*(b-3)
  have hd : (3:ℤ)∣d := ⟨b-3,rfl⟩
  have hn : ¬(9:ℤ)∣d := by rcases hb with rfl|rfl <;> decide
  have d9 : (d:ZMod 9)≠0 := fun e => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  cases s with
  | ofNat t =>
    have d9' : ¬(3:ℤ)^2∣d*10^t := by
      intro e
      have H := (ZMod.intCast_zmod_eq_zero_iff_dvd (d*10^t) 9).mpr e
      push_cast at H
      simp [show (10:ZMod 9)=1 by decide,d9] at H
    apply irreducible_scaled_trinomial (p:=3) (w:=3) (A:=1) (B:=d*10^t) (by decide) hj jm
      (by decide) (by decide) (dvd_mul_of_dvd_left hd _) d9' (by norm_num)
    dsimp [d]
    push_cast
    rw [zpow_natCast]
    ring
  | negSucc t =>
    have nd : ¬ (3:ℤ)∣10^(t+1) := by
      intro e
      have H := (ZMod.intCast_zmod_eq_zero_iff_dvd (10^(t+1)) 3).mpr e
      push_cast at H
      simp [show (10:ZMod 3)=1 by decide] at H
    apply irreducible_scaled_trinomial (p:=3) (w:=3/(10:ℚ)^(t+1)) (A:=(10:ℤ)^(t+1)) (B:=d)
      (by decide) hj jm (by positivity) nd hd hn
    · push_cast
      field_simp
    · rw [zpow_negSucc]
      dsimp [d]
      push_cast
      ring


/-- An even-degree monic irreducible ordered-field polynomial with negative constant
term remains irreducible after substituting X². -/
theorem irreducible_comp_square_of_negative_constant {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {f : K[X]} (hm : f.Monic)
    (hf : Irreducible f) (he : Even f.natDegree) (hc : f.coeff 0 < 0) :
    Irreducible (f.comp (X^2)) := by
  apply irreducible_comp hm (monic_X_pow 2) hf
  intro E _ _ x hx
  rw [Polynomial.map_pow,map_X]
  apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 2)
  intro y hy
  have hi : IsIntegral K x := by
    by_contra hn
    have h0 := minpoly.eq_zero hn
    rw [hx] at h0
    exact hf.ne_zero h0
  have norm : Algebra.norm K (AdjoinSimple.gen K x) = f.coeff 0 := by
    rw [←adjoin.powerBasis_gen hi,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi),
      ←(adjoin.powerBasis hi).natDegree_minpoly,adjoin.powerBasis_gen,minpoly_gen,hx,he.neg_one_pow,one_mul]
  have sq : (Algebra.norm K y)^2 = f.coeff 0 := by rw [←map_pow,hy,norm]
  exact (not_lt_of_ge (sq_nonneg (Algebra.norm K y))) (sq ▸ hc)

theorem irreducible_comp_dyadic_of_negative_constant {f : ℚ[X]} (hm : f.Monic)
    (hf : Irreducible f) (he : Even f.natDegree) (hc : f.coeff 0 < 0) (t : ℕ) :
    Irreducible (f.comp (X^(2^t))) := by
  induction t with
  | zero => simpa using hf
  | succ t ih =>
    have inn : (2:ℕ)^t≠0 := by positivity
    have fm : (f.comp (X^(2^t))).Monic := hm.comp (monic_X_pow _) (by simp)
    have fe : Even (f.comp (X^(2^t))).natDegree := by
      rw [natDegree_comp,natDegree_X_pow]
      exact he.mul_right _
    have fc : (f.comp (X^(2^t))).coeff 0 < 0 := by
      simpa [coeff_zero_eq_eval_zero,inn] using hc
    have hs := irreducible_comp_square_of_negative_constant fm ih fe fc
    rw [comp_assoc,pow_comp,X_comp,←pow_mul] at hs
    simpa [pow_succ,mul_comm] using hs

/-- All six digit pairs give an irreducible midpoint trinomial in every
power-of-two degree, for every integer displacement from the midpoint. -/
theorem irreducible_midpoint_permutableTrinomial (t : ℕ) {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ))) (s:ℤ) :
    Irreducible (permutableTrinomial (2^(t+1)) (2^t) a b s) := by
  have valid : ∀ q∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)), q.1≠0 := by decide
  have a0 : (a:ℚ)≠0 := by exact_mod_cast valid _ p
  have au : IsUnit (C (a:ℚ) : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr a0)
  let c : ℚ := ((9*(b-a):ℤ):ℚ)*10^s/a
  let f : ℚ[X] := X^2+(C c*X-1)
  have hdeg : degree (C c*X-1)<degree (X^2:ℚ[X]) := by
    rw [degree_X_pow]
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · simpa using (degree_C_mul_X_le c).trans_lt (by decide : (1:WithBot ℕ)<2)
    · simp
  have mon : f.Monic := monic_X_pow_add (by simpa using hdeg)
  have deg : f.natDegree=2 := (natDegree_add_eq_left_of_degree_lt hdeg).trans (natDegree_X_pow _)
  have coef : f.coeff 0 < 0 := by norm_num [f]
  have e (n:ℕ) : permutableTrinomial (2*n) n a b s = C (a:ℚ)*(f.comp (X^n)) := by
    have bc : ((9*(b-a):ℤ):ℚ)*10^s=(a:ℚ)*c := by dsimp [c]; field_simp
    simp only [permutableTrinomial,f,add_comp,sub_comp,mul_comp,pow_comp,X_comp,C_comp,one_comp]
    rw [bc,map_mul,←pow_mul,mul_comm n 2]
    ring
  have ir : Irreducible f := by
    have hi := irreducible_permutable_trinomial_of_degree_le_three (m:=2) (j:=1)
      (by decide) (by decide) (by decide) p s
    rw [show (2:ℕ)=2*1 by decide,e 1,pow_one,comp_X,irreducible_isUnit_mul au] at hi
    exact hi
  rw [pow_succ,mul_comm (2^t) 2,e,irreducible_isUnit_mul au]
  exact irreducible_comp_dyadic_of_negative_constant mon ir (deg ▸ (by decide : Even 2)) coef t

end PrimePositions
