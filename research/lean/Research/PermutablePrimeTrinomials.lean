import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Rational linear factors of decimal near-repdigit trinomials

A mixed decimal number with repeated digit a, exceptional digit b at index i,
and length L satisfies 9N = a(10^L - 1) + 9(b-a)10^i. Slinko's *Absolute
Primes*, Theorem 3 (https://arxiv.org/abs/1811.08613), leaves six ordered
digit pairs. This file treats interior positions i = j t + s for L = m t
and 0 < j < m. It rules out every rational linear factor of the resulting
trinomial in X = 10^t for those six pairs, for every integer offset s.
-/

open Polynomial

namespace PrimePositions

/-- A monic interior trinomial with constant term -1 and middle coefficient
of absolute value greater than two cannot have a rational linear factor. -/
theorem no_rational_root_interior {m j : ℕ} (hj : 0 < j) (hjm : j < m)
    {c : ℤ} (hc : 2 < |c|) (x : ℚ) : x^m + c*x^j ≠ 1 := by
  intro h
  let f : ℤ[X] := X^m + (C c * X^j - 1)
  have hm : 0 < m := by omega
  have fmon : f.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · exact (degree_C_mul_X_pow_le j c).trans_lt (by exact_mod_cast hjm)
    · simpa using hm
  have heval : aeval x f = 0 := by
    simp only [f,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one]
    change x^m + ((c:ℚ)*x^j-1) = 0
    linarith only [h]
  obtain ⟨z,hz,hd⟩ := exists_integer_of_is_root_of_monic fmon heval
  have hcoeff : f.coeff 0 = -1 := by
    simp [f,coeff_X_pow,Ne.symm hm.ne',Ne.symm hj.ne']
  rw [hcoeff] at hd
  have unit : IsUnit z := isUnit_of_dvd_one (by simpa using hd)
  have hx : x = 1 ∨ x = -1 := by
    rcases Int.isUnit_iff.mp unit with e|e <;> simp [hz,e]
  have hp (k : ℕ) : x^k = 1 ∨ x^k = -1 := by
    rcases hx with rfl|rfl
    · simp
    · exact neg_one_pow_eq_or ℚ k
  have hcq : (2:ℚ) < |(c:ℚ)| := by exact_mod_cast hc
  rcases hp m with hm|hm <;> rcases hp j with hj|hj <;> rw [hm,hj] at h <;>
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith only [h],by linarith only [h]⟩)) hcq

private theorem clear_denominators {a c u v : ℤ} {x : ℚ} {m j : ℕ} (jm : j≤m)
    (hmul : x*(v:ℚ)=(u:ℚ)) (h : (a:ℚ)*(x^m-1)+(c:ℚ)*x^j=0) :
    a*(u^m-v^m)+c*u^j*v^(m-j)=0 := by
  have mpow : x^m*(v:ℚ)^m=(u:ℚ)^m := by rw [← mul_pow,hmul]
  have jpow : x^j*(v:ℚ)^m=(u:ℚ)^j*(v:ℚ)^(m-j) := by
    calc _ = (x*(v:ℚ))^j*(v:ℚ)^(m-j) := by
               rw [mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le jm]
         _ = _ := by rw [hmul]
  exact_mod_cast (show (a:ℚ)*((u:ℚ)^m-(v:ℚ)^m) + (c:ℚ)*(u:ℚ)^j*(v:ℚ)^(m-j)=0 by
    calc _ = ((a:ℚ)*(x^m-1)+(c:ℚ)*x^j)*(v:ℚ)^m := by
              rw [←mpow,mul_assoc (c:ℚ),←jpow]
              ring
         _ = 0 := by rw [h,zero_mul])

private def signedDivisor (i : Fin 4) : ℤ := ![1,-1,7,-7] i

private theorem divisor_of_seven {u : ℤ} (h : u ∣ 7) : ∃ i, u = signedDivisor i := by
  have hh := Int.le_of_dvd (by decide : (0:ℤ)<7) h
  have hl := Int.le_of_dvd (by decide : (0:ℤ)<7) (show -u ∣ 7 by simpa using h)
  have hlo : -7 ≤ u := by omega
  interval_cases u <;> norm_num at h <;>
    first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩

private theorem mod_six_pow {M : Type*} [Monoid M] {u : M} (h : u^6=1) (m : ℕ) :
    u^m = u^(m%6) := by
  conv_lhs => rw [← Nat.div_add_mod m 6,pow_add,pow_mul,h,one_pow,one_mul]

/- On the signed divisors of seven, equal powers modulo nine remain equal modulo nineteen. -/
private theorem transfer_powers (i j : Fin 4) (m : ℕ)
    (h : (signedDivisor i : ZMod 9)^m = (signedDivisor j : ZMod 9)^m) :
    (signedDivisor i : ZMod 19)^m = (signedDivisor j : ZMod 19)^m := by
  have periods : ∀ h : Fin 4, (signedDivisor h : ZMod 9)^6=1 ∧ (signedDivisor h : ZMod 19)^6=1 := by decide
  have tab : ∀ i j : Fin 4, ∀ s : Fin 6,
      (signedDivisor i : ZMod 9)^s.val = (signedDivisor j : ZMod 9)^s.val →
      (signedDivisor i : ZMod 19)^s.val = (signedDivisor j : ZMod 19)^s.val := by decide
  rw [mod_six_pow (periods i).1, mod_six_pow (periods j).1] at h
  rw [mod_six_pow (periods i).2, mod_six_pow (periods j).2]
  exact tab i j ⟨m%6,Nat.mod_lt _ (by decide)⟩ h

private theorem no_integral_relation (i k : Fin 4) (m j r s : ℕ) {c : ℤ} (hc : c=-36 ∨ c=18) :
    7*((signedDivisor i)^m-(signedDivisor k)^m) +
      c*10^s*(signedDivisor i)^j*(signedDivisor k)^r ≠ 0 := by
  intro he
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have e9 := congrArg (fun z : ℤ => (z : ZMod 9)) he
  have e19 := congrArg (fun z : ℤ => (z : ZMod 19)) he
  push_cast at e9 e19
  have c9 : (c : ZMod 9) = 0 := by rcases hc with rfl|rfl <;> decide
  have c19 : (c : ZMod 19) ≠ 0 := by rcases hc with rfl|rfl <;> decide
  have d9 : (7:ZMod 9)*((signedDivisor i : ZMod 9)^m-(signedDivisor k : ZMod 9)^m)=0 := by
    simpa [c9] using e9
  have pow9 : (signedDivisor i : ZMod 9)^m=(signedDivisor k : ZMod 9)^m := by
    apply sub_eq_zero.mp
    calc _ = ((4:ZMod 9)*7)*((signedDivisor i : ZMod 9)^m-(signedDivisor k : ZMod 9)^m) := by
                rw [show (4:ZMod 9)*7=1 by decide,one_mul]
         _ = 0 := by rw [mul_assoc,d9,mul_zero]
  have pow19 := transfer_powers i k m pow9
  have d19 : (c:ZMod 19)*10^s*(signedDivisor i : ZMod 19)^j*(signedDivisor k : ZMod 19)^r=0 := by
    simpa only [pow19,sub_self,mul_zero,zero_add] using e19
  have nz : ∀ t : Fin 4, (signedDivisor t : ZMod 19) ≠ 0 := by decide
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero c19 (pow_ne_zero _ (by decide : (10 : ZMod 19)≠0))) (pow_ne_zero _ (nz i))) (pow_ne_zero _ (nz k))) d19

private theorem no_rational_root_seven {m j : ℕ} (hj : 0<j) (hjm : j<m) {c : ℤ}
    (hc : c=-36 ∨ c=18) (s : ℕ) (x : ℚ) :
    7*(x^m-1) + c*10^s*x^j ≠ 0 := by
  intro h
  let f : ℤ[X] := C 7 * X^m + (C (c*10^s) * X^j - C 7)
  have hm : 0<m := by omega
  have hlow : degree (C (c*10^s)*X^j-C (7:ℤ)) < m := by
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · exact (degree_C_mul_X_pow_le j _).trans_lt (by exact_mod_cast hjm)
    · exact degree_C_le.trans_lt (by exact_mod_cast hm)
  have lead : f.leadingCoeff = 7 := by
    apply (leadingCoeff_add_of_degree_lt' (p:=C 7*X^m) (q:=C (c*10^s)*X^j-C 7) ?_).trans
    · rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
    · rwa [degree_C_mul_X_pow m (by decide : (7:ℤ)≠0)]
  have constant : f.coeff 0 = -7 := by simp [f,coeff_X_pow,Ne.symm hm.ne',Ne.symm hj.ne']
  have ev : aeval x f=0 := by
    simp only [f,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat]
    change (7:ℚ)*x^m+((c:ℚ)*10^s*x^j-7)=0
    linarith only [h]
  let u := IsFractionRing.num ℤ x
  let v : ℤ := IsFractionRing.den ℤ x
  have hu : u ∣ 7 := by simpa [u,constant] using (num_dvd_of_is_root ev)
  have hv : v ∣ 7 := by simpa [v,lead] using (den_dvd_of_is_root ev)
  have hmul : x*(v:ℚ)=(u:ℚ) := (IsFractionRing.num_mul_den_eq_num_iff_eq (A:=ℤ)).mpr rfl
  have he := clear_denominators (a:=7) (c:=c*10^s) hjm.le hmul (by push_cast; exact h)
  obtain ⟨i,hi⟩ := divisor_of_seven hu
  obtain ⟨k,hk⟩ := divisor_of_seven hv
  rw [hi,hk] at he
  exact no_integral_relation i k m j (m-j) s hc he

private def smallInt (i : Fin 145) : ℤ := (i.val:ℤ)-72

/- Once the magnitudes are at most 72 and the degree is at most 3, only four products survive. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem finite_pairs : ∀ i k : Fin 145, ∀ f : Fin 2,
    let u := smallInt i
    let v := smallInt k
    let m := 2+f.val
    u ≠ 0 → v ≠ 0 → 5 ∣ u*v → ¬(5 ∣ u ∧ 5 ∣ v) → u^m-v^m ∣ 72 →
    m = 2 ∧ ((u*v).natAbs,(u^m-v^m).natAbs) ∈ ([(5,24),(20,9),(35,24),(80,36)] : List (ℕ×ℕ)) := by decide

private theorem bounded_signed_pairs {u v : ℤ} {m : ℕ} (hu : |u| ≤ 72) (hv : |v| ≤ 72)
    (mlo : 2≤m) (mhi : m≤3) (un : u≠0) (vn : v≠0) (h5 : 5∣u*v)
    (hcop : ¬(5∣u ∧ 5∣v)) (hd : u^m-v^m ∣ 72) :
    m=2 ∧ ((u*v).natAbs,(u^m-v^m).natAbs) ∈ ([(5,24),(20,9),(35,24),(80,36)] : List (ℕ×ℕ)) := by
  obtain ⟨ul,ur⟩ := abs_le.mp hu
  obtain ⟨vl,vr⟩ := abs_le.mp hv
  let i : Fin 145 := ⟨(u+72).toNat,by omega⟩
  let k : Fin 145 := ⟨(v+72).toNat,by omega⟩
  let f : Fin 2 := ⟨m-2,by omega⟩
  have eu : smallInt i=u := by simp [smallInt,i]; omega
  have ev : smallInt k=v := by simp [smallInt,k]; omega
  have em : 2+f.val=m := by dsimp [f]; omega
  have H := finite_pairs i k f
  dsimp only at H
  rw [eu,ev,em] at H
  exact H un vn h5 hcop hd

/- Distinct numerator and denominator magnitudes force a difference at least U^(m-1). -/
private theorem one_sided {U V : ℤ} {m : ℕ} (V0 : 0≤V) (VU : V<U) (U5 : 5≤U)
    (lo : 2≤m) (gap : U^m-V^m≤72) : U≤72 ∧ m≤3 := by
  let r := m-1
  have r1 : 1≤r := by dsimp [r]; omega
  have eq : m=r+1 := by dsimp [r]; omega
  have pV : V^r≤U^r := pow_le_pow_left₀ V0 VU.le _
  have p0 : 0≤U^r := by positivity
  have x : U^r ≤ U^m-V^m := by
    rw [eq,pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_left (show V+1≤U by omega) p0
    nlinarith only [h,mul_le_mul_of_nonneg_right pV V0]
  have Ule : U ≤ U^r := by
    calc _ = U^1 := by simp
         _ ≤ _ := pow_le_pow_right₀ (by omega) r1
  refine ⟨Ule.trans (x.trans gap),?_⟩
  by_contra! h
  have p : (5:ℤ)^3 ≤ U^r :=
    (pow_le_pow_left₀ (by decide : (0:ℤ)≤5) U5 3).trans
      (pow_le_pow_right₀ (by omega) (by dsimp [r]; omega))
  norm_num at p
  omega

private theorem difference_coprime {u v : ℤ} (uv : IsCoprime u v) {m : ℕ} (mpos : 0<m)
    (j r : ℕ) : IsCoprime (u^m-v^m) (u^j*v^r) := by
  have eu : u^m = u*u^(m-1) := by
    simpa [Nat.sub_add_cancel mpos] using (pow_succ' u (m-1))
  have ev : v^m = v*v^(m-1) := by
    simpa [Nat.sub_add_cancel mpos] using (pow_succ' v (m-1))
  have ca : IsCoprime (u^m-v^m) u := by
    have hh := ((uv.symm.pow_left (m:=m)).neg_left).mul_add_left_left (u^(m-1))
    simpa only [eu,sub_eq_add_neg] using hh
  have cb : IsCoprime (u^m-v^m) v := by
    have hh := (uv.pow_left (m:=m)).add_mul_left_left (-v^(m-1))
    simpa only [ev,sub_eq_add_neg,mul_neg] using hh
  exact ca.pow_right.mul_right cb.pow_right

private theorem impossible_products {A C U D t : ℕ} (ht : 0<t) (a : A ∈ ([1,3,7]:List ℕ))
    (c : C ∈ ([18,36,72]:List ℕ))
    (shape : (U,D) ∈ ([(5,24),(20,9),(35,24),(80,36)] : List (ℕ×ℕ))) :
    A*10^t*D ≠ C*U := by
  have test : ∀ A ∈ ([1,3,7]:List ℕ), ∀ C ∈ ([18,36,72]:List ℕ),
      ∀ p ∈ ([(5,24),(20,9),(35,24),(80,36)] : List (ℕ×ℕ)),
        A*10*p.2 ≠ C*p.1 ∧ ¬25 ∣ C*p.1 := by decide
  obtain ⟨num,mod25⟩ := test _ a _ c _ shape
  intro h
  by_cases h1 : t=1
  · subst t
    exact num (by simpa using h)
  · apply mod25
    rw [← h]
    have d : 25 ∣ 10^t := dvd_trans (by decide : 25∣(10:ℕ)^2) (pow_dvd_pow 10 (by omega))
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _

private theorem negative_integer_obstruction {u v a c : ℤ} {t m j : ℕ} (ut : u≠0) (vt : v≠0)
    (uv : IsCoprime u v) (tpos : 0<t) (jpos : 0<j) (jm : j<m)
    (ad : a∈([1,3,7]:List ℤ)) (cd : c∈([18,72,-18,36,-36]:List ℤ)) :
    a*10^t*(u^m-v^m) + c*u^j*v^(m-j) ≠ 0 := by
  intro he
  have mpos : 0<m := by omega
  have coeff : ∀ c ∈ ([18,72,-18,36,-36] :List ℤ), c∣72 ∧ ¬5∣c ∧ c.natAbs∈([18,36,72]:List ℕ) := by decide
  obtain ⟨c72,c5,ca⟩ := coeff _ cd
  have rearr : c*(u^j*v^(m-j)) = -(a*10^t*(u^m-v^m)) := by linear_combination he
  have hd : u^m-v^m ∣ c*(u^j*v^(m-j)) := by
    refine ⟨-(a*10^t),?_⟩
    rw [rearr]; ring
  have dd : u^m-v^m ∣ 72 := dvd_trans ((difference_coprime uv mpos j (m-j)).dvd_of_dvd_mul_right hd) c72
  have d0 : (5:ℤ)∣10^t := dvd_trans (by decide : (5:ℤ)∣10) (dvd_pow_self _ tpos.ne')
  have d5 : (5:ℤ)∣c*(u^j*v^(m-j)) := by
    rw [rearr,dvd_neg]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d0 _) _
  have pr : Prime (5:ℤ) := by norm_num
  have p5 := (pr.dvd_mul.mp d5).resolve_left c5
  have either : 5∣u ∨ 5∣v := (pr.dvd_mul.mp p5).imp pr.dvd_of_dvd_pow pr.dvd_of_dvd_pow
  have notboth : ¬(5∣u ∧ 5∣v) := by
    rintro ⟨uk,vk⟩
    have ni := uv.isUnit_of_dvd' uk vk
    exact pr.not_isUnit ni
  have neq : |u| ≠ |v| := by
    intro eq
    rcases abs_eq_abs.mp eq with eq|eq
    · subst u; tauto
    · simp only [eq,dvd_neg] at either notboth; tauto
  have dx : |u^m-v^m|≤72 := by
    apply Int.le_of_dvd (by decide)
    exact ((abs_dvd _ _).mpr dd)
  have dr := (abs_abs_sub_abs_le_abs_sub (u^m) (v^m)).trans dx
  rw [abs_pow,abs_pow] at dr
  have uv5 : 5≤|u| ∨ 5≤|v| :=
    either.imp (fun h => Int.le_of_dvd (abs_pos.mpr ut) ((dvd_abs _ _).mpr h))
      (fun h => Int.le_of_dvd (abs_pos.mpr vt) ((dvd_abs _ _).mpr h))
  have both : |u| ≤ 72 ∧ |v| ≤ 72 ∧ m≤3 := by
    rcases lt_or_gt_of_ne neq with small|large
    · have hb := one_sided (abs_nonneg u) small (by omega) (by omega : 2≤m) (by have := (abs_le.mp dr).1; omega)
      omega
    · have hb := one_sided (abs_nonneg v) large (by omega) (by omega : 2≤m) (abs_le.mp dr).2
      omega
  have hdiv : 5∣u*v := either.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  obtain ⟨rfl,sh⟩ := bounded_signed_pairs both.1 both.2.1 (by omega) both.2.2 ut vt hdiv notboth dd
  have j1 : j=1 := by omega
  subst j
  have ae : ∀ a∈([1,3,7]:List ℤ),a.natAbs∈([1,3,7]:List ℕ) := by decide
  apply impossible_products tpos (ae _ ad) ca sh
  have H := congrArg Int.natAbs rearr
  simpa [Int.natAbs_mul,Int.natAbs_pow,mul_assoc] using H.symm

private theorem positive_patterns {m j : ℕ} (hj : 0<j) (jm : j<m) {a b : ℤ}
    (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ))) (s : ℕ) (x : ℚ) :
    (a:ℚ)*(x^m-1)+((9*(b-a):ℤ):ℚ)*10^s*x^j ≠ 0 := by
  have monic (c : ℤ) (hc : 2 < |c|) : x^m+(c:ℚ)*10^s*x^j≠1 := by
    have ht : (1:ℤ)≤10^s := by
      have hpos : 0<(10:ℤ)^s := by positivity
      omega
    have hl : 2 < |c*10^s| := by
      rw [abs_mul,abs_of_pos (show 0<(10:ℤ)^s by positivity)]
      nlinarith only [hc,mul_le_mul_of_nonneg_left ht (abs_nonneg c)]
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using (no_rational_root_interior hj jm hl x)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> intro h
  · apply monic 18 (by decide)
    norm_num at h ⊢
    linear_combination h
  · apply monic 72 (by decide)
    norm_num at h ⊢
    linear_combination h
  · apply monic (-6) (by decide)
    norm_num at h ⊢
    linear_combination (1/3:ℚ)*h
  · apply monic 12 (by decide)
    norm_num at h ⊢
    linear_combination (1/3:ℚ)*h
  · apply no_rational_root_seven hj jm (Or.inl rfl) s x
    norm_num at h ⊢
    exact h
  · apply no_rational_root_seven hj jm (Or.inr rfl) s x
    norm_num at h ⊢
    exact h

private theorem negative_patterns {m j t : ℕ} (hj : 0<j) (jm : j<m) (ht : 0<t) {a c : ℤ}
    (ad : a∈([1,3,7]:List ℤ)) (cd : c∈([18,72,-18,36,-36]:List ℤ)) (x : ℚ) :
    (a:ℚ)*10^t*(x^m-1)+(c:ℚ)*x^j ≠ 0 := by
  intro h
  have mpos : 0<m := by omega
  have nonzero : ∀ a∈([1,3,7]:List ℤ), a≠0 := by decide
  have an : (a:ℚ)≠0 := by exact_mod_cast nonzero _ ad
  have xn : x≠0 := by
    intro e
    have H := mul_ne_zero an (pow_ne_zero t (by decide : (10:ℚ)≠0))
    simp [e,zero_pow hj.ne',zero_pow mpos.ne',H] at h
  let u := IsFractionRing.num ℤ x
  let v : ℤ := IsFractionRing.den ℤ x
  have ut : u≠0 := fun z => xn (IsFractionRing.eq_zero_of_num_eq_zero (A:=ℤ) z)
  have vt : v≠0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den ℤ x).property
  have uv : IsCoprime u v := (IsFractionRing.num_den_reduced ℤ x).isCoprime
  have hmul : x*(v:ℚ)=(u:ℚ) := (IsFractionRing.num_mul_den_eq_num_iff_eq (A:=ℤ)).mpr rfl
  exact negative_integer_obstruction ut vt uv ht hj jm ad cd
    (clear_denominators (a:=a*10^t) (c:=c) jm.le hmul (by push_cast;exact h))

/-- For each surviving permutable-prime digit pair, putting the exceptional digit
at position jL/m+s produces a trinomial in X=10^(L/m) with no rational root.
Here 0<j<m and the fixed shift s may be any integer. -/
theorem no_rational_root_permutable_trinomial {m j : ℕ} (hj : 0<j) (jm : j<m)
    {a b : ℤ} (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) (x : ℚ) :
    (a:ℚ)*(x^m-1)+((9*(b-a):ℤ):ℚ)*(10:ℚ)^s*x^j ≠ 0 := by
  cases s with
  | ofNat s =>
    change (a:ℚ)*(x^m-1)+((9*(b-a):ℤ):ℚ)*(10:ℚ)^(s:ℤ)*x^j ≠ 0
    rw [zpow_natCast]
    exact positive_patterns hj jm p s x
  | negSucc s =>
    have digits : ∀ q ∈ ([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)),
        q.1∈([1,3,7]:List ℤ) ∧ 9*(q.2-q.1)∈([18,72,-18,36,-36]:List ℤ) := by decide
    obtain ⟨ad,cd⟩ := digits _ p
    intro h
    rw [zpow_negSucc] at h
    apply negative_patterns hj jm (Nat.succ_pos s) ad cd x
    field_simp at h
    change (a:ℚ)*10^(s+1)*(x^m-1)+((9*(b-a):ℤ):ℚ)*x^j=0
    linear_combination h

/-- The trinomial obtained from nine times a mixed decimal number by substituting
X = 10^t, length = m t and exceptional-digit index = j t + s. -/
noncomputable def permutableTrinomial (m j : ℕ) (a b s : ℤ) : ℚ[X] :=
  C (a : ℚ) * (X^m-1) + C (((9*(b-a):ℤ):ℚ)*(10:ℚ)^s)*X^j

/-- No rational linear factor occurs in an interior-position substitution for
any of the six ordered digit patterns left by Slinko's classification. -/
theorem no_linear_factor_permutable_trinomial {m j : ℕ} (hj : 0<j) (jm : j<m)
    {a b : ℤ} (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) (x : ℚ) : ¬ X-C x ∣ permutableTrinomial m j a b s := by
  intro hf
  apply no_rational_root_permutable_trinomial hj jm p s x
  simpa [permutableTrinomial,IsRoot.def] using (dvd_iff_isRoot.mp hf)

private theorem repeat_formula (a n : ℕ) :
    (9:ℚ)*(Nat.ofDigits (α:=ℕ) 10 (List.replicate n a) : ℚ)=(a:ℚ)*(10^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    linear_combination 10*ih

private theorem placement_formula (a b i r : ℕ) :
    (9:ℚ)*(Nat.ofDigits (α:=ℕ) 10 (List.replicate i a ++ b :: List.replicate r a):ℚ) =
    (a:ℚ)*(10^(i+r+1)-1)+9*((b:ℚ)-a)*10^i := by
  have h := repeat_formula a (i+r+1)
  rw [show i+r+1=i+(r+1) by omega, List.replicate_add,List.replicate_succ,Nat.ofDigits_append,
    Nat.ofDigits_cons] at h
  rw [Nat.ofDigits_append,Nat.ofDigits_cons]
  simp only [List.length_replicate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at *
  rw [show i+r+1=i+(r+1) by omega]
  linear_combination h

/-- Evaluation recovers nine times the exact integer represented by the digit list. -/
theorem eval_permutable_trinomial {a b i r m j t : ℕ} {s : ℤ}
    (length_eq : i+r+1=m*t) (index_eq : (i:ℤ)=((j*t:ℕ):ℤ)+s) :
    (permutableTrinomial m j a b s).eval (10^t) =
    (9:ℚ)*(Nat.ofDigits (α:=ℕ) 10 (List.replicate i a ++ b :: List.replicate r a):ℚ) := by
  have plen : (10:ℚ)^(i+r+1) = ((10:ℚ)^t)^m := by
    rw [length_eq,←pow_mul,mul_comm m t]
  have pos : (10:ℚ)^i = (10:ℚ)^s*((10:ℚ)^t)^j := by
    calc _ = (10:ℚ)^(i:ℤ) := (zpow_natCast _ _).symm
         _ = (10:ℚ)^((j*t:ℕ):ℤ)*(10:ℚ)^s := by rw [index_eq,zpow_add₀ (by decide : (10:ℚ)≠0)]
         _ = _ := by rw [zpow_natCast,←pow_mul,mul_comm t j,mul_comm]
  rw [placement_formula,plen,pos]
  simp [permutableTrinomial]
  ring

theorem natDegree_permutableTrinomial {m j : ℕ} (jm : j<m) {a b s : ℤ} (ha : a≠0) :
    (permutableTrinomial m j a b s).natDegree=m := by
  let c : ℚ := ((9*(b-a):ℤ):ℚ)*(10:ℚ)^s
  have a0 : (a:ℚ)≠0 := by exact_mod_cast ha
  have eq : permutableTrinomial m j a b s = C (a:ℚ) * X^m + (C c * X^j - C (a:ℚ)) := by
    unfold permutableTrinomial c
    ring
  have hlow : degree (C c*X^j-C (a:ℚ)) < degree (C (a:ℚ)*X^m) := by
    rw [degree_C_mul_X_pow m a0]
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · exact (degree_C_mul_X_pow_le j c).trans_lt (by exact_mod_cast jm)
    · exact degree_C_le.trans_lt (by exact_mod_cast (show 0<m by omega))
  rw [eq,natDegree_add_eq_left_of_degree_lt hlow,natDegree_C_mul_X_pow m _ a0]

/-- Quadratic and cubic interior substitutions for all six patterns are irreducible over ℚ. -/
theorem irreducible_permutable_trinomial_of_degree_le_three {m j : ℕ} (hj : 0<j) (jm : j<m)
    (hm : m≤3) {a b : ℤ} (p : (a,b)∈([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)] : List (ℤ×ℤ)))
    (s : ℤ) : Irreducible (permutableTrinomial m j a b s) := by
  have ad : ∀ q ∈ ([(1,3),(1,9),(3,1),(3,7),(7,3),(7,9)]:List (ℤ×ℤ)), q.1≠0 := by decide
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_permutableTrinomial jm (ad _ p),Finset.mem_Icc]
    omega
  · intro x h
    exact no_linear_factor_permutable_trinomial hj jm p s x (dvd_iff_isRoot.mpr h)

end PrimePositions
