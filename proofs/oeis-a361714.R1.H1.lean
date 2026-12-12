import OMAReductions.R_oeis_a361714_R1

-- Derived from the merged proof of oeis-a361714.
-- The step is the prime-level half (q91) of that proof; only the declarations it needs are copied below.

/-!
# OEIS A361714

The prime-power localization and weighted reciprocal-sum infrastructure is
adapted from the checked A361715 proof in open-math-agents PR #17970:
https://github.com/lefttosolve2/open-math-agents/pull/17970.
This adaptation replaces its q143 (1-x)^2*(1+x) by (1+x)^2*(1-x),
reproves the signed binomial factorization and affected product/shell formulas,
and transports an auxiliary integer sum to the exact signed target at odd n.
The prime-level proof is new here: q104 of harmonic prefixes proves the
mixed harmonic sum H_{1,3} vanishes modulo p, and the cubic factorization then
gives the required modulus p^5. The predecessor's final theorem is not used.
The predecessor credits its localization infrastructure to @physbuzz's A008793
proof (PR #13260) and the rectangular-box formalization for A352656.
-/

/-!
# OEIS A361714

Peter Bala conjectured the adjacent prime-power congruence for this
binomial sum. His prime-level note (https://oeis.org/A361714/a361715.pdf)
factors each nonzero-index q118 into a cubic prefactor and a product
of shifted ratios. Here that factorization is used at arbitrary prime powers. Separate indices divisible by the
scaling prime, then group the difference by their valuations. Only
the final two nonunit groups need weighted reciprocal-sum cancellation.
The unit group is handled by complete residue blocks and two low-level
expansions.

The localization and prime-power reduction infrastructure is adapted
from @physbuzz's A008793 proof (open-math-agents PR 13260) and our
rectangular-box formalization for A352656.
-/

namespace A361714

open Finset

def q118 (n k : ℕ) : ℤ := (-1)^(k+1)*(n.choose k)*((n+k-1).choose k)^2

noncomputable def a (n:ℕ):ℤ := 1+∑k∈Ico 1 n,q118 n k

def q26 {R : Type*} [CommRing R] (x : R) : R := (1+x)^2*(1-x)

def q143 (n k : ℕ) : ℚ := ∏ j ∈ Ico 1 k, q26 ((n:ℚ)/j)

lemma q121 (n k : ℕ) (_hn : 0<n) (hk : k<n) :
    (q118 n (k+1):ℚ)*(k+1)^3 = -(q118 n k:ℚ)*((n:ℚ)-k)*(n+k)^2 := by
  have hd := Nat.add_one_mul_choose_eq (n+k-1) k
  rw [show n+k-1+1=n+k by omega] at hd
  have h₁ : ((n+k:ℕ):ℚ)*((n+k-1).choose k:ℚ) =
      ((n+k).choose (k+1):ℚ)*(k+1) := by exact_mod_cast hd
  have h₂ : (n.choose (k+1):ℚ)*(k+1)=(n.choose k:ℚ)*((n:ℚ)-k) := by
    have h := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hk.le] at h
    exact h
  unfold q118
  rw [show n+(k+1)-1=n+k by omega]
  push_cast
  calc
    _ = (-1:ℚ)^(k+1+1)*((n.choose (k+1):ℚ)*(k+1))*
      (((n+k).choose (k+1):ℚ)*(k+1))^2 := by ring
    _ = _ := by rw [h₂,←h₁,pow_succ]; push_cast; ring

lemma q144 (n k : ℕ) (hk : 1≤k) :
    q143 n (k+1) = q143 n k * q26 ((n:ℚ)/k) := by
  unfold q143
  rw [prod_Ico_succ_top hk]

lemma q119 {n k : ℕ} (hk0 : 0<k) (hk : k≤n) :
    (q118 n k:ℚ) = ((n:ℚ)/k)^3 * q143 n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k
      simp [q118,q143,Nat.choose_one_right]
      ring
    have hk1 : 1≤k := by omega
    have hkn : k<n := by omega
    apply mul_right_cancel₀ (show ((k:ℚ)+1)^3≠0 by positivity)
    rw [q121 n k (by omega) hkn, ih (by omega) hkn.le, q144 n k hk1]
    unfold q26
    push_cast
    have hkq : (k:ℚ)≠0 := by exact_mod_cast h
    have hsq : (k:ℚ)+1≠0 := by positivity
    field_simp [hkq,hsq]
    ring

lemma q117 {n : ℕ} (_hn : 0<n) :
    a n = 1 + ∑ k ∈ Ico 1 n, q118 n k := rfl

end A361714

namespace A361714
open Finset

def q71 (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | ∃ a : ℤ, ∃ b : ℕ, ¬p∣b ∧ q*b=a}
  zero_mem' := ⟨0,1,(Fact.out : p.Prime).not_dvd_one,by simp⟩
  one_mem' := ⟨1,1,(Fact.out : p.Prime).not_dvd_one,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,he⟩ ⟨c,d,hd,hf⟩
    refine ⟨a*d+c*b,b*d,fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd,?_⟩
    push_cast
    linear_combination (d:ℚ)*he+(b:ℚ)*hf
  mul_mem' := by
    rintro x y ⟨a,b,hb,he⟩ ⟨c,d,hd,hf⟩
    refine ⟨a*c,b*d,fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd,?_⟩
    push_cast
    linear_combination (y*(d:ℚ))*he+(a:ℚ)*hf
  neg_mem' := by
    rintro x ⟨a,b,hb,h⟩
    exact ⟨-a,b,hb,by push_cast; linarith⟩

lemma linv {p : ℕ} [Fact p.Prime] (x : ℕ) (hx : ¬p∣x) : (x:ℚ)⁻¹ ∈ q71 p := by
  have hn : x≠0 := by rintro rfl; simp at hx
  exact ⟨1,x,hx,by simp [hn]⟩

lemma q52 {p : ℕ} [Fact p.Prime] {m : ℤ} {k : ℕ} {u : ℚ}
    (hu : u∈q71 p) (hm : (m:ℚ)=(p:ℚ)^k*u) : (p:ℤ)^k ∣ m := by
  obtain ⟨a,b,hb,he⟩ := hu
  have h : (p:ℤ)^k∣m*(b:ℤ) := by
    refine ⟨a,?_⟩
    exact_mod_cast (show (m:ℚ)*b=(p:ℚ)^k*a by rw [hm,mul_assoc,he])
  have cop : IsCoprime ((p:ℤ)^k) (b:ℤ) := by
    exact (Nat.Coprime.isCoprime ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hb)).pow_left
  exact cop.dvd_of_dvd_mul_right h

end A361714

/-! Reduction of these rationals modulo a prime power. -/

namespace A361714
variable {p r : ℕ} [Fact p.Prime]

lemma q99 (hr : 0<r) (x : q71 p) :
    ∃ z : ZMod (p^r), ∀ (a : ℤ) (b : ℕ), ¬p∣b → (x:ℚ)*b=a → z*b=a := by
  obtain ⟨a,b,hb,he⟩ := x.property
  have ub := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hb
  refine ⟨(a:ZMod (p^r))*(b:ZMod (p^r))⁻¹,?_⟩
  intro c d hd hf
  have eq : a*(d:ℤ)=c*(b:ℤ) := by
    exact_mod_cast (show (a:ℚ)*d=(c:ℚ)*b by rw [← he,← hf]; ring)
  have eq' := congrArg (fun t : ℤ => (t : ZMod (p^r))) eq
  push_cast at eq'
  have bi := ZMod.mul_inv_of_unit _ ub
  linear_combination (b:ZMod (p^r))⁻¹*eq'+(c:ZMod (p^r))*bi

noncomputable def red (hr : 0<r) (x : q71 p) := (q99 hr x).choose

lemma q97 (hr : 0<r) (x : q71 p) (a : ℤ) (b : ℕ) (hb : ¬p∣b)
    (he : (x:ℚ)*b=a) : red hr x*b=a := (q99 hr x).choose_spec a b hb he

noncomputable def q98 (hr : 0<r) : q71 p →+* ZMod (p^r) where
  toFun := red hr
  map_zero' := by simpa using q97 (p:=p) hr 0 0 1 (Fact.out : p.Prime).not_dvd_one (by simp)
  map_one' := by simpa using q97 (p:=p) hr 1 1 1 (Fact.out : p.Prime).not_dvd_one (by simp)
  map_add' := by
    intro x y
    obtain ⟨a,b,hb,he⟩ := x.property
    obtain ⟨c,d,hd,hf⟩ := y.property
    have hbd : ¬p∣b*d := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd
    have hz := q97 hr (x+y) (a*d+c*b) (b*d) hbd (by push_cast; linear_combination (d:ℚ)*he+(b:ℚ)*hf)
    have hx := q97 hr x a b hb he
    have hy := q97 hr y c d hd hf
    apply ((ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hbd).mul_left_inj.mp
    push_cast at hz ⊢
    linear_combination hz-(d:ZMod (p^r))*hx-(b:ZMod (p^r))*hy
  map_mul' := by
    intro x y
    obtain ⟨a,b,hb,he⟩ := x.property
    obtain ⟨c,d,hd,hf⟩ := y.property
    have hbd : ¬p∣b*d := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd
    have hz := q97 hr (x*y) (a*c) (b*d) hbd (by push_cast; linear_combination (y.val*(d:ℚ))*he+(a:ℚ)*hf)
    have hx := q97 hr x a b hb he
    have hy := q97 hr y c d hd hf
    apply ((ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hbd).mul_left_inj.mp
    push_cast at hz ⊢
    linear_combination hz-(red hr y*(d:ZMod (p^r)))*hx-(a:ZMod (p^r))*hy

lemma q64 (hr : 0<r) (x : q71 p) (h : q98 hr x=0) : (p:q71 p)^r ∣ x := by
  obtain ⟨a,b,hb,he⟩ := x.property
  have hz := q97 hr x a b hb he
  change red hr x = 0 at h
  rw [h,zero_mul] at hz
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.symm
  let inv : q71 p := ⟨(b:ℚ)⁻¹,linv b hb⟩
  have bn : b≠0 := by rintro rfl; simp at hb
  refine ⟨(k:q71 p)*inv,Subtype.ext ?_⟩
  change (x:ℚ)=(p:ℚ)^r*((k:ℚ)*(b:ℚ)⁻¹)
  field_simp [bn]
  have hq := congrArg (fun t : ℤ => (t:ℚ)) hk
  push_cast at hq
  linear_combination he+hq

noncomputable def q53 (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : ¬p∣k) : q71 p :=
  ⟨(k:ℚ)⁻¹,linv k hk⟩

lemma q96 (hr : 0<r) (k : ℕ) (hk : ¬p∣k) : q98 hr (q53 p k hk)=(k:ZMod (p^r))⁻¹ := by
  have hn : k≠0 := by rintro rfl; simp at hk
  have he := q97 hr (q53 p k hk) 1 k hk (by simp [q53,hn])
  have un := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hk
  change red hr _ = _
  apply un.mul_left_inj.mp
  simpa only [ZMod.inv_mul_of_unit _ un,Int.cast_one] using he

end A361714

/-! Inverse-square sums over complete blocks of residues. -/

namespace A361714
open Finset
variable {p r : ℕ} [Fact p.Prime]

noncomputable def safe (p : ℕ) [Fact p.Prime] (x : ℕ) : q71 p :=
  if h : ¬p∣x then q53 p x h else 0

lemma q105 (x : ℕ) (h : ¬p∣x) : (x:q71 p)*safe p x = 1 := by
  have nz : x≠0 := by rintro rfl; simp at h
  apply Subtype.ext
  simp [safe,h,q53,nz]

lemma q89 {P : ℕ} [NeZero P] (hP : 0<P) (n : ℕ) (f : ZMod P → ZMod P) :
    (∑ x ∈ range (n*P), f x)=(n:ZMod P)*∑ z : ZMod P, f z := by
  have block : (∑ x ∈ range P, f x)=∑ z : ZMod P, f z := by
    cases P with
    | zero => omega
    | succ P =>
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i hi
      congr 1
      exact ZMod.natCast_zmod_val (n:=P+1) (show ZMod (P+1) from i)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,block,Nat.cast_succ]
    ring

end A361714

namespace A361714
open Finset
variable {p : ℕ} [Fact p.Prime]

def q110 (p L : ℕ) := (Ico 1 L).filter (fun x => ¬ p ∣ x)
omit [Fact p.Prime] in
lemma q104 {R : Type*} [AddCommMonoid R] {N : ℕ} (hN : p∣N) (f : ℕ → R) :
    (∑ x ∈ q110 p N,f (N-x))=∑ x ∈ q110 p N,f x := by
  apply sum_bij (fun x _ => N-x)
  · intro x hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro h
    have hh := Nat.dvd_sub hN h
    rw [show N-(N-x)=x by omega] at hh; exact hd hh
  · intro x hx y hy he
    have := mem_Ico.mp (mem_filter.mp hx).1
    have := mem_Ico.mp (mem_filter.mp hy).1
    omega
  · intro x hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    refine ⟨N-x,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    intro h
    have hh := Nat.dvd_sub hN h
    rw [show N-(N-x)=x by omega] at hh; exact hd hh
  · intros; rfl

end A361714
namespace A361714

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma q141 {k : ℕ} (hk : k≠0) :
    k=p^(padicValNat p k)*(k/p^(padicValNat p k)) ∧ ¬p∣k/p^(padicValNat p k) := by
  have d : p^padicValNat p k∣k := (padicValNat_dvd_iff_le hk).2 le_rfl
  have h : p^padicValNat p k*(k/p^padicValNat p k)=k := Nat.mul_div_cancel' d
  refine ⟨h.symm,?_⟩
  rintro ⟨z, hz⟩
  apply pow_succ_padicValNat_not_dvd (p:=p) hk
  refine ⟨z,?_⟩
  nth_rw 1 [←h]
  rw [hz,pow_succ,mul_assoc]

lemma q142 {r k : ℕ} (hk0 : 0<k) (hk : k<p^r) : padicValNat p k<r := by
  by_contra! h
  have hd : p^r∣k := (padicValNat_dvd_iff_le hk0.ne').2 h
  exact (not_le_of_gt hk) (Nat.le_of_dvd hk0 hd)

noncomputable def q65 (p r k : ℕ) [Fact p.Prime] : q71 p :=
  (p:q71 p)^(r-padicValNat p k)*safe p (k/p^(padicValNat p k))

lemma q66 {r k : ℕ} (hk0 : 0<k) (hk : k<p^r) :
    (q65 p r k:ℚ)=(p:ℚ)^r/k := by
  obtain ⟨he,hnd⟩ := q141 (p:=p) hk0.ne'
  have hpow : (p:ℚ)^(r-padicValNat p k)*(p:ℚ)^padicValNat p k=(p:ℚ)^r := by
    rw [←pow_add,Nat.sub_add_cancel (q142 (p:=p) hk0 hk).le]
  have hs : (safe p (k/p^padicValNat p k):ℚ)*(k/p^padicValNat p k:ℕ)=1 := by
    have hh := congrArg (fun q : q71 p => (q:ℚ)) (q105 (k/p^padicValNat p k) hnd)
    change ((k/p^padicValNat p k:ℕ):ℚ)*(safe p (k/p^padicValNat p k):ℚ)=1 at hh
    simpa only [mul_comm] using hh
  change (p:ℚ)^(r-padicValNat p k)*(safe p (k/p^padicValNat p k):ℚ)=_
  apply (eq_div_iff (show (k:ℚ)≠0 by positivity)).mpr
  rw [show (k:ℚ)=(p:ℚ)^padicValNat p k*((k/p^padicValNat p k:ℕ):ℚ) by exact_mod_cast he]
  linear_combination (p:ℚ)^(r-padicValNat p k)*(p:ℚ)^padicValNat p k*hs + hpow

lemma q70 {k r : ℕ} (hk : ¬p∣k) :
    q65 p r k=(p:q71 p)^r*safe p k := by
  simp only [q65,padicValNat.eq_zero_of_not_dvd hk,Nat.sub_zero,pow_zero,Nat.div_one]

noncomputable def q72 (p r k : ℕ) [Fact p.Prime] : q71 p :=
  ∏ j ∈ Ico 1 k, q26 (q65 p r j)

noncomputable def q133 (p r k : ℕ) [Fact p.Prime] : q71 p :=
  ∏ j ∈ (Ico 1 k).filter (fun j => ¬p∣j), q26 ((p:q71 p)^r*safe p j)

lemma q73 {r k : ℕ} (hk : k≤p^r) :
    (q72 p r k:ℚ)=q143 (p^r) k := by
  unfold q72 q143
  change (q71 p).subtype _ = _
  rw [map_prod]
  apply prod_congr rfl
  intro j hj
  unfold q26
  rw [map_mul,map_pow,map_sub,map_add,map_one]
  have h := mem_Ico.mp hj
  change (1+(q65 p r j:ℚ))^2*(1-(q65 p r j:ℚ))=_
  rw [q66 (by omega) (h.2.trans_le hk)]
  push_cast; rfl

lemma q120 {r k : ℕ} (hk0 : 0<k) (hk : k<p^r) :
    (q118 (p^r) k:q71 p)=q65 p r k^3*q72 p r k := by
  apply Subtype.ext
  change (q118 (p^r) k:ℚ)=(q65 p r k:ℚ)^3*(q72 p r k:ℚ)
  rw [q119 hk0 hk.le,q66 hk0 hk,q73 hk.le]
  push_cast; rfl

end A361714
namespace A361714

open Finset

lemma q28 {R : Type*} [CommRing R] (x : R) :
    q26 x = 1+x-x^2-x^3 := by unfold q26; ring

lemma q94 {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (z : R) (v : ι→R) :
    z^2 ∣ (∏ i ∈ s, q26 (z*v i))-1-z*(∑ i ∈ s,v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩ := ih
    rw [prod_insert hi,sum_insert hi]
    let S := ∑ j ∈ s,v j
    let a := v i
    let P := ∏ j ∈ s,q26 (z*v j)
    let F := q26 (z*a)
    change P-1-z*S=z^2*u at hu
    change z^2∣F*P-1-z*(a+S)
    refine ⟨F*u-a^2-z*a^3+(a-z*a^2-z^2*a^3)*S,?_⟩
    have hf : F=1+z*a-z^2*a^2-z^3*a^3 := by
      dsimp [F]; rw [q28]; ring
    rw [hf]
    linear_combination (1+z*a-z^2*a^2-z^3*a^3)*hu

end A361714

namespace A361714

section InverseExpansion

variable {R : Type*} [CommRing R]
variable {x y t : R}

theorem q109 {a b : R} (ha : a*x=1) (hb : b*y=1) (ht : b=a+t) :
    y-x= -t*x*y := by
  rw [ht] at hb
  linear_combination x*hb-y*ha

theorem q57 (h : y-x= -t*x*y) :
    t^2 ∣ y-(x-t*x^2) := by
  refine ⟨x^2*y,?_⟩
  linear_combination (1-t*x)*h

theorem q55 (h : y-x= -t*x*y) :
    t^2 ∣ y^3-(x^3-3*t*x^4) := by
  have h₁ := (q57 h).trans (sub_dvd_pow_sub_pow y (x-t*x^2) 3)
  have h₂ : t^2 ∣ (x-t*x^2)^3-(x^3-3*t*x^4) := ⟨3*x^5-t*x^6,by ring⟩
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

end InverseExpansion

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def H (p m K : ℕ) [Fact p.Prime] : q71 p :=
  ∑ j ∈ q110 p K, (safe p j)^m

lemma q107 (hp : p≠2) : ¬p∣2 := by
  intro h
  exact ((Nat.dvd_prime Nat.prime_two).mp h).elim (Fact.out : p.Prime).ne_one hp

lemma q25 (hp : p≠2) {q v : q71 p} (h : q∣2*v) : q∣v := by
  obtain ⟨u,hu⟩ := h
  have eq := q105 2 (q107 hp)
  norm_cast at eq
  refine ⟨u*safe p 2,?_⟩
  linear_combination safe p 2*hu - v*eq

omit [Fact p.Prime] in
lemma q103 {K j : ℕ} (hK : p∣K) (hj : j∈q110 p K) : ¬p∣K-j := by
  have hlt := (mem_Ico.mp (mem_filter.mp hj).1).2
  intro h
  have d := Nat.dvd_sub hK h
  rw [show K-(K-j)=j by omega] at d
  exact (mem_filter.mp hj).2 d

lemma q102 {K j : ℕ} (hK : p∣K) (hj : j∈q110 p K) :
    safe p (K-j)-(-safe p j)= -(K:q71 p)*(-safe p j)*safe p (K-j) := by
  have a := q105 j (mem_filter.mp hj).2
  have b := q105 (K-j) (q103 hK hj)
  have lo := (mem_Ico.mp (mem_filter.mp hj).1).2.le
  exact q109 (show (-(j:q71 p))*(-safe p j)=1 by simpa using a)
    b (by rw [Nat.cast_sub lo]; ring)

lemma q36 {K : ℕ} (hK : p∣K) :
    (K:q71 p)^2 ∣ 2*H p 3 K+3*(K:q71 p)*H p 4 K := by
  unfold H
  rw [two_mul]
  nth_rw 2 [← q104 hK (fun j => (safe p j)^3)]
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q55 (q102 hK hj)
  convert h using 1; ring

lemma q49 {m K : ℕ} (hm : 0 < m) :
    H p m K = ∑ j ∈ range K,(safe p j)^m := by
  unfold H
  apply sum_subset
  · intro j hj
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hj).1).2
  · intro j hj hno
    have hd : p∣j := by
      by_cases z : j=0
      · simp [z]
      by_contra! h
      exact hno (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp hj⟩,h⟩)
    simp [safe,hd,hm.ne']

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma q79 {j : ℕ} (hj : p∣j) : safe p j=0 := by
  simp [safe,hj]

lemma q16 (s b : ℕ) :
    (p:q71 p)^s∣((b*p^s:ℕ):q71 p) := by
  refine ⟨(b:q71 p),?_⟩
  push_cast
  ring

lemma q101 {m : ℕ} (hm : 0 < m) (n : ℕ) :
    q98 (p:=p) (r:=1) (by decide) (H p m (n*p)) =
      (n:ZMod (p^1))*∑ z : ZMod (p^1), z⁻¹^m := by
  have hr : 0 < (1:ℕ) := by decide
  have hP : 0 < p^1 := pow_pos (Fact.out : p.Prime).pos _
  let _ : NeZero (p^1) := ⟨hP.ne'⟩
  have hu (x : ℕ) : q98 (p:=p) hr (safe p x)^m = (((x:ZMod (p^1))⁻¹)^m) := by
    by_cases hx : p∣x
    · have hcast : (x:ZMod (p^1))=0 := (ZMod.natCast_eq_zero_iff _ _).2 (by simpa only [pow_one] using hx)
      simp [q79 hx,hcast,hm.ne', ZMod.inv_zero]
    · simp [safe,hx,q96 hr]
  rw [q49 hm,map_sum]
  simp only [map_pow,hu]
  rw [show n*p=n*(p^1) by rw [pow_one]]
  exact q89 hP n (fun z => z⁻¹^m)

lemma q50 {m : ℕ} (hm : 0 < m) (hlt : m < p-1) (n : ℕ) :
    (p:q71 p) ∣ H p m (n*p) := by
  have hr : 0 < (1:ℕ) := by decide
  let _ : Fact (Nat.Prime (p^1)) := ⟨by simpa only [pow_one] using (Fact.out : p.Prime)⟩
  have eq := Equiv.sum_comp (Equiv.inv (ZMod (p^1))) (fun z : ZMod (p^1) => z^m)
  have hz := FiniteField.sum_pow_lt_card_sub_one (ZMod (p^1)) m (by simpa only [ZMod.card,pow_one] using hlt)
  change (∑ z : ZMod (p^1), z⁻¹^m) = _ at eq
  have he := q101 (p:=p) hm n
  rw [eq,hz,mul_zero] at he
  simpa only [pow_one] using q64 hr _ he

lemma q42 (hp : 7≤p) (n : ℕ) :
    (p:q71 p)∣H p 4 (n*p) := q50 (by decide) (by omega) n

lemma q35 (hp : 7≤p) (n : ℕ) :
    (p:q71 p)^2∣H p 3 (n*p) := by
  have hK : p∣n*p := dvd_mul_left .. 
  have hb := q36 (p:=p) hK
  have hd := q42 (p:=p) hp n
  have hs : (p:q71 p)∣((n*p:ℕ):q71 p) := by
    simpa only [pow_one] using q16 (p:=p) 1 n
  have h1 := (pow_dvd_pow_of_dvd hs 2).trans hb
  have h2 : (p:q71 p)^2 ∣ 3*((n*p:ℕ):q71 p)*H p 4 (n*p) := by
    rw [pow_two,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hs hd) _
  apply q25 (by omega : p≠2)
  simpa only [add_sub_cancel_right] using dvd_sub h1 h2

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma q82 {R : Type*} [CommMonoid R] {q a b : R} {i j : ℕ}
    (h : q^i∣a) (k : q^j∣b) : q^(i+j)∣a*b := by
  rw [pow_add]
  exact mul_dvd_mul h k

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def q23 (p r K m : ℕ) [Fact p.Prime] : q71 p :=
  ∏ j ∈ (Ico 1 K).filter (fun j => m∣j), q26 (q65 p r j)

lemma q75 {r K : ℕ} :
    q72 p r K = q23 p r K p * q133 p r K := by
  unfold q72 q23 q133
  rw [←prod_filter_mul_prod_filter_not (Ico 1 K) (fun j => p∣j)]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [q70 (mem_filter.mp hj).2]

lemma q134 (r K : ℕ) :
    (p:q71 p)^(2*r)∣q133 p r K-1-(p:q71 p)^r*H p 1 K := by
  have h := q94 (q110 p K) ((p:q71 p)^r) (safe p)
  simpa only [H,q133,q110,pow_one,←pow_mul, Nat.mul_comm] using h

end A361714

namespace A361714
open Finset

def q85 (n:ℕ):ℤ := ∑k∈range n,(-1:ℤ)^(n+k+1)*
  ((n.choose k)*((n+k-1).choose k)^2:ℕ)

lemma q83 {n:ℕ} (hn:Odd n) (k:ℕ) :
    (-1:ℤ)^(n+k+1) = -(-1:ℤ)^(k+1) := by
  obtain ⟨t,rfl⟩ := hn
  rw [show 2*t+1+k+1=2*(t+1)+k by omega,pow_add,pow_mul]
  norm_num [pow_succ]

lemma q86 {n:ℕ} (hn:1≤n) (hodd:Odd n) : q85 n=2-a n := by
  have hall : q85 n= -(∑k∈range n,q118 n k) := by
    unfold q85
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [q83 hodd k]
    unfold q118
    push_cast
    ring
  have hsum : (∑k∈range n,q118 n k)= -1+∑k∈Ico 1 n,q118 n k := by
    rw [←sum_range_add_sum_Ico (q118 n) hn]
    simp [q118]
  rw [hall,hsum]
  unfold a
  ring

end A361714

namespace A361714
open Finset
variable {p:ℕ} [Fact p.Prime]

lemma q92 {k:ℕ} (hk:k≤p) : q72 p 1 k=q133 p 1 k := by
  rw [q75]
  have he : (Ico 1 k).filter (fun j=>p∣j)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj0 := (mem_Ico.mp (mem_filter.mp hj).1).1
    have hjp := lt_of_lt_of_le (mem_Ico.mp (mem_filter.mp hj).1).2 hk
    have := Nat.le_of_dvd hj0 (mem_filter.mp hj).2
    omega
  simp [q23,he]

lemma q90 (hp7:7≤p)
    (h13:(p:q71 p)∣∑k∈q110 p p,(safe p k)^3*H p 1 k) :
    (p:ℤ)^5 ∣ a p-a 1 := by
  let q : q71 p := p
  have hp := (Fact.out:p.Prime)
  have her : ∀k∈Ico 1 p,q^5∣(q118 p k:q71 p)-q^3*(safe p k)^3-
      q^4*((safe p k)^3*H p 1 k) := by
    intro k hk
    have hk0 := (mem_Ico.mp hk).1
    have hkp := (mem_Ico.mp hk).2
    have hku : ¬p∣k := by
      intro hd
      have := Nat.le_of_dvd hk0 hd
      omega
    have hw := q134 (p:=p) 1 k
    rw [←q92 hkp.le] at hw
    simp only [pow_one] at hw
    have he := q82 (i:=3) (j:=2) (dvd_refl (q^3)) hw
    have hem := dvd_mul_of_dvd_right he ((safe p k)^3)
    have hterm := q120 (r:=1) (by omega : 0<k) (by simpa only [pow_one] using hkp)
    rw [q70 hku,pow_one] at hterm
    simp only [pow_one] at hterm
    rw [hterm]
    convert hem using 1 <;> dsimp [q] <;> ring
  have herr := Finset.dvd_sum her
  have hsmall : q110 p p=Ico 1 p := by
    apply filter_eq_self.mpr
    intro k hk hd
    have := Nat.le_of_dvd (mem_Ico.mp hk).1 hd
    have := (mem_Ico.mp hk).2
    omega
  have h3 := q35 (p:=p) hp7 1
  simp only [one_mul] at h3
  have h3' := q82 (i:=3) (j:=2) (dvd_refl (q^3)) h3
  have h13' := q82 (i:=4) (j:=1) (dvd_refl (q^4)) (by simpa only [pow_one] using h13)
  have hsum : q^5∣∑k∈Ico 1 p,(q118 p k:q71 p) := by
    unfold H at h3'
    rw [hsmall] at h3' h13'
    simp only [sum_sub_distrib,←mul_sum] at herr
    convert dvd_add (dvd_add herr h3') h13' using 1 <;> ring
  have hlocal : q^5∣((a p-a 1:ℤ):q71 p) := by
    have h1 : a 1=1 := by simp [a]
    rw [h1,q117 hp.pos]
    push_cast
    simpa only [add_sub_cancel_left] using hsum
  obtain ⟨u,hu⟩ := hlocal
  apply q52 u.property
  have he := congrArg (fun x:q71 p=>(x:ℚ)) hu
  dsimp [q] at he
  push_cast at he ⊢
  exact he
end A361714

open Finset
namespace A361714

lemma q131 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R)
    (hodd : ∀ k ∈ Ico 1 p, f (p-k) = -f k)
    (hzero : ∑ k ∈ Ico 1 p, f k = 0) {k : ℕ} (hk : k ∈ Ico 1 p) :
    ∑ j ∈ Ico 1 (p-k), f j = (∑ j ∈ Ico 1 k, f j)+f k := by
  have hlo := (mem_Ico.mp hk).1
  have hhi := (mem_Ico.mp hk).2
  have hr := sum_Ico_reflect f (k+1) (m:=p) (n:=p) (by omega)
  simp only [Nat.add_sub_cancel_left, show p+1-(k+1)=p-k by omega] at hr
  have hl : (∑ j ∈ Ico (k+1) p, f (p-j)) = -(∑ j ∈ Ico (k+1) p, f j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    apply hodd
    exact mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega, (mem_Ico.mp hj).2⟩
  rw [hl] at hr
  have hs := sum_Ico_consecutive f (show 1≤k+1 by omega) (show k+1≤p by omega)
  rw [sum_Ico_succ_top hlo, hzero] at hs
  linear_combination -hs-hr

lemma q130 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R)
    (hodd : ∀ k ∈ Ico 1 p, f (p-k) = -f k)
    (hzero : ∑ k ∈ Ico 1 p, f k = 0)
    (hfour : ∑ k ∈ Ico 1 p, f k^4 = 0) :
    2*(∑ k ∈ Ico 1 p, f k^3*(∑ j ∈ Ico 1 k, f j)) = 0 := by
  let F (k : ℕ) : R := f k^3*(∑ j ∈ Ico 1 k, f j)
  have hr := sum_Ico_reflect F 1 (m:=p) (n:=p) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hr
  have he : (∑ k ∈ Ico 1 p, F (p-k)) =
      -(∑ k ∈ Ico 1 p, F k) - ∑ k ∈ Ico 1 p, f k^4 := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    dsimp [F]
    rw [hodd k hk, q131 p f hodd hzero hk]
    ring
  rw [he,hfour] at hr
  dsimp [F] at hr
  linear_combination -hr

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma q111 {K : ℕ} (hK : K ≤ p) : q110 p K = Ico 1 K := by
  apply filter_eq_self.mpr
  intro j hj
  have h := mem_Ico.mp hj
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

lemma q100 {x : q71 p} (hx : (p:q71 p) ∣ x) :
    q98 (p:=p) (r:=1) (by decide) x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul, map_natCast]
  have hz : (p:ZMod (p^1))=0 := by exact (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  rw [hz,zero_mul]

/-- Prime-level depth-two harmonic sum of q143 four. -/
lemma q47 (hp7 : 7 ≤ p) :
    (p:q71 p) ∣ ∑ k ∈ q110 p p, (safe p k)^3 * H p 1 k := by
  let red := q98 (p:=p) (r:=1) (by decide)
  let f (k : ℕ) := red (safe p k)
  have hzeroP : red (p:q71 p)=0 := by
    dsimp [red]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  have hodd : ∀ k ∈ Ico 1 p, f (p-k) = -f k := by
    intro k hk
    have hmem : k ∈ q110 p p := by rwa [q111 (le_refl p)]
    have hh := congrArg red (q102 (p:=p) (dvd_refl p) hmem)
    simp only [map_sub,map_neg,map_mul,hzeroP,zero_mul,neg_zero,sub_eq_zero] at hh
    exact hh
  have hH (m K : ℕ) (hK : K≤p) :
      red (H p m K) = ∑ j ∈ Ico 1 K, f j^m := by
    simp only [H, map_sum,map_pow,q111 hK]
    rfl
  have hzero : ∑ k ∈ Ico 1 p, f k = 0 := by
    have hd := q50 (p:=p) (m:=1) (by decide) (by omega) 1
    simp only [one_mul] at hd
    have hh : red (H p 1 p)=0 := q100 hd
    rw [hH 1 p (le_refl p)] at hh
    simpa only [pow_one] using hh
  have hfour : ∑ k ∈ Ico 1 p, f k^4 = 0 := by
    have hd := q42 (p:=p) hp7 1
    simp only [one_mul] at hd
    simpa only [← hH 4 p (le_refl p)] using q100 hd
  have hc := q130 p f hodd hzero hfour
  apply q25 (by omega : p≠2)
  have hz : red (2*(∑ k ∈ q110 p p, (safe p k)^3 * H p 1 k))=0 := by
    simp only [map_mul,map_ofNat,map_sum,map_pow,q111 (le_refl p)]
    convert hc using 1
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [hH 1 k (mem_Ico.mp hk).2.le]
    simp only [pow_one]
    rfl
  simpa only [pow_one] using q64 (p:=p) (r:=1) (by decide) _ hz
end A361714

namespace A361714

theorem q91 (p:ℕ) (hp:p.Prime) (hp7:7≤p) :
    (p:ℤ)^5 ∣ q85 p-q85 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := q90 hp7 (q47 hp7)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [q86 hp.one_le hodd,q86 (by decide : 1≤1) odd_one]
  have he : (2-a p)-(2-a 1)= -(a p-a 1) := by ring
  rw [he]
  exact dvd_neg.mpr h

end A361714

theorem OMA.solution : OMA.R_oeis_a361714_R1.H1 := A361714.q91
