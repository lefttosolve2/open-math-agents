import OMAReductions.R_oeis_a113191_R1_H1_R1
import Mathlib

/-!
# Cubes in the Lucas sequence

The only cube among the nonnegative-index Lucas numbers is 1. This proves the
exponent-three residual of @MBimrose's reduction of OEIS A113191.

The result is due to H. London and R. Finkelstein. The descent below follows
J. C. Lagarias and D. P. Weisser, “Fibonacci and Lucas Cubes”, Fibonacci Quarterly 19 (1981),
39–43, Theorems 3–4, https://www.mathstat.dal.ca/FQ/Scanned/19-1/lagarias.pdf.
A single period modulo 504 excludes even indices and even bases. For odd
indices, we factor the resulting Pell equation in the norm-Euclidean ring
of integers of ℚ(√5). Its units modulo cubes have representatives 1, φ, φ².
-/

namespace LucasCube
open QuadraticAlgebra

private abbrev G := QuadraticAlgebra ℤ 1 1

private theorem norm_ne_zero {z : G} (hz : z ≠ 0) : z.norm ≠ 0 := by
  intro hn
  have h : z.re * z.re + z.re * z.im - z.im * z.im = 0 := by
    simpa [norm_def] using hn
  by_cases hi : z.im = 0
  · apply hz
    ext
    · simp [hi] at h
      simpa using h
    · simpa using hi
  · have hsq : IsSquare (5 : ℚ) := by
      refine ⟨(2*(z.re:ℚ)+z.im)/z.im, ?_⟩
      have hq : (z.re:ℚ)*z.re + z.re*z.im-z.im*z.im = 0 := by exact_mod_cast h
      field_simp
      nlinarith [hq]
    exact (by norm_num : ¬ IsSquare (5 : ℤ)) (Rat.isSquare_intCast_iff.mp (by simpa using hsq))

/-- Divide in the fraction field and round each coefficient in the basis (1, φ). -/
private noncomputable def quot (x y : G) : G :=
  let c := x * star y
  ⟨round ((c.re : ℚ) / y.norm), round ((c.im : ℚ) / y.norm)⟩

private lemma round_error (z n : ℤ) (hn : n ≠ 0) :
    2 * |z - round ((z:ℚ)/n) * n| ≤ |n| := by
  have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have he : (z:ℚ) - round ((z:ℚ)/n) * n =
      ((z:ℚ)/n - round ((z:ℚ)/n)) * n := by field_simp
  have hr := mul_le_mul_of_nonneg_right (abs_sub_round ((z:ℚ)/n)) (abs_nonneg (n:ℚ))
  have hb : 2 * |(z:ℚ) - round ((z:ℚ)/n) * n| ≤ |(n:ℚ)| := by
    rw [he, abs_mul]
    linarith
  exact_mod_cast hb

private theorem norm_small (e : G) (d : ℤ) (hd : 0 < d)
    (hx : 2*|e.re| ≤ d) (hy : 2*|e.im| ≤ d) : |e.norm| < d*d := by
  have hxx := mul_le_mul hx hx (by positivity) hd.le
  have hyy := mul_le_mul hy hy (by positivity) hd.le
  have hxy := mul_le_mul hx hy (by positivity) hd.le
  have hab : |e.norm| ≤ |e.re| *|e.re| + |e.re| *|e.im| + |e.im| *|e.im| := by
    calc
      |e.norm| ≤ |e.re*e.re+e.re*e.im| + |e.im*e.im| := by
        simpa [norm_def] using abs_sub (e.re*e.re+e.re*e.im) (e.im*e.im)
      _ ≤ _ := by simpa [abs_mul] using add_le_add_right (abs_add_le (e.re*e.re) (e.re*e.im)) |e.im*e.im|
  nlinarith [mul_self_pos.mpr hd.ne']

private theorem rem_lt (x y : G) (hy : y ≠ 0) :
    (x-y*quot x y).norm.natAbs < y.norm.natAbs := by
  let c := x * star y
  let q := quot x y
  let e := c - (y.norm : G)*q
  have hny := norm_ne_zero hy
  have hh : e = (x-y*q) * star y := by
    dsimp [e,c]
    have he : (y.norm : G) = y * star y := algebraMap_norm_eq_mul_star y
    rw [he]
    ring
  have ex : 2*|e.re| ≤ |y.norm| := by
    simpa [e,q,quot,c,mul_comm] using round_error c.re y.norm hny
  have ey : 2*|e.im| ≤ |y.norm| := by
    simpa [e,q,quot,c,mul_comm] using round_error c.im y.norm hny
  have small := norm_small e |y.norm| (abs_pos.mpr hny) ex ey
  rw [hh,map_mul,QuadraticAlgebra.norm_star,abs_mul] at small
  have small' := lt_of_mul_lt_mul_right small (abs_nonneg _)
  rw [← Int.natCast_natAbs (x-y*q).norm, ← Int.natCast_natAbs y.norm] at small'
  exact_mod_cast small'

private noncomputable abbrev goldenEuclidean : EuclideanDomain G where
  quotient := quot
  quotient_zero x := by ext <;> simp [quot]
  remainder x y := x-y*quot x y
  quotient_mul_add_remainder_eq x y := by ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := (measure (fun x : G => x.norm.natAbs)).wf
  remainder_lt := rem_lt
  mul_left_not_lt x y hy := by
    rw [map_mul,Int.natAbs_mul]
    exact Nat.not_lt.mpr (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_ne_zero hy)))

end LucasCube

namespace LucasCube
open QuadraticAlgebra

private def phi : G := ⟨0,1⟩
private def iphi : G := ⟨-1,1⟩
private lemma phi_inv : phi * iphi = 1 := by decide +kernel
private lemma inv_phi : iphi * phi = 1 := by rw [mul_comm, phi_inv]

private def Twist (x : G) : Prop :=
  (∃ z, x=z^3) ∨ (∃ z, x=phi*z^3) ∨ (∃ z, x=phi^2*z^3)

private lemma twist_next {x : G} (h : Twist x) : Twist (x*phi) := by
  rcases h with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact Or.inr (Or.inl ⟨z,by ring⟩)
  · exact Or.inr (Or.inr ⟨z,by ring⟩)
  · exact Or.inl ⟨phi*z,by ring⟩

private lemma twist_mul_cube {x : G} (h : Twist x) (w : G) : Twist (x*w^3) := by
  rcases h with ⟨z,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact Or.inl ⟨z*w,by ring⟩
  · exact Or.inr (Or.inl ⟨z*w,by ring⟩)
  · exact Or.inr (Or.inr ⟨z*w,by ring⟩)

private lemma twist_prev {x : G} (h : Twist x) : Twist (x*iphi) := by
  have e : x*phi*phi*iphi^3 = x*(phi*iphi)^2*iphi := by ring
  simpa [e,phi_inv] using twist_mul_cube (twist_next (twist_next h)) iphi

/-- Multiplication by φ or its inverse decreases the sum of the absolute coefficients. -/
private lemma scale_down (a b : ℤ) (ha : a≠0) (hb : b≠0)
    (hn : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1) :
    |a+b| < |a| ∨ |b-a| < |b| := by
  have lower : -1 ≤ a*a+a*b-b*b := by omega
  have upper : a*a+a*b-b*b ≤ 1 := by omega
  rcases lt_or_gt_of_ne ha with an|ap <;> rcases lt_or_gt_of_ne hb with bn|bp
  · right
    rw [abs_lt, abs_of_neg bn]
    constructor
    · omega
    · by_contra! h
      have h₁ : 0 ≤ (b-a)*(-b) := mul_nonneg (by omega) (by omega)
      nlinarith [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)]
  · left
    rw [abs_lt, abs_of_neg an]
    constructor
    · omega
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ b+a by omega) bp.le,
        mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ b+2 by omega),
        mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ a+b by omega)]
  · left
    rw [abs_lt, abs_of_pos ap]
    constructor
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ -b-2 by omega) (show 0 ≤ -b+2 by omega),
        mul_nonneg ap.le (show 0 ≤ -b-a by omega)]
    · omega
  · right
    rw [abs_lt, abs_of_pos bp]
    constructor
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega),
        mul_nonneg bp.le (show 0 ≤ a-b by omega)]
    · omega

private lemma unit_small (x : G) (hn : x.norm=1 ∨ x.norm= -1)
    (hc : x.re=0 ∨ x.im=0) : Twist x := by
  obtain ⟨a,b⟩ := x
  change a=0 ∨ b=0 at hc
  change a*a+1*a*b-1*b*b=1 ∨ a*a+1*a*b-1*b*b= -1 at hn
  rcases hc with rfl|rfl
  · have h : b^2=1 := by rcases hn with h|h <;> nlinarith [sq_nonneg b]
    rcases sq_eq_one_iff.mp h with rfl|rfl
    · exact Or.inr (Or.inl ⟨1,by decide +kernel⟩)
    · exact Or.inr (Or.inl ⟨-1,by decide +kernel⟩)
  · have h : a^2=1 := by rcases hn with h|h <;> nlinarith [sq_nonneg a]
    rcases sq_eq_one_iff.mp h with rfl|rfl
    · exact Or.inl ⟨1,by decide +kernel⟩
    · exact Or.inl ⟨-1,by decide +kernel⟩

private theorem unit_twist (x : G) (hn : x.norm=1 ∨ x.norm= -1) : Twist x := by
  by_cases ha : x.re=0
  · exact unit_small _ hn (Or.inl ha)
  by_cases hb : x.im=0
  · exact unit_small _ hn (Or.inr hb)
  have h : x.re*x.re+x.re*x.im-x.im*x.im=1 ∨ x.re*x.re+x.re*x.im-x.im*x.im= -1 := by
    simpa [norm_def] using hn
  rcases scale_down x.re x.im ha hb h with hf|hi
  · have s : (x*phi).re=x.im := by simp [phi]
    have t : (x*phi).im=x.re+x.im := by simp [phi]
    have hd : (x*phi).re.natAbs+(x*phi).im.natAbs < x.re.natAbs+x.im.natAbs := by
      rw [s,t]
      have hz : (x.re+x.im).natAbs < x.re.natAbs := by
        exact_mod_cast (show ((x.re+x.im).natAbs:ℤ)<(x.re.natAbs:ℤ) by simpa using hf)
      omega
    have hn' : (x*phi).norm=1 ∨ (x*phi).norm= -1 := by
      rw [map_mul, show phi.norm= -1 by decide +kernel]; omega
    simpa [mul_assoc,phi_inv] using twist_prev (unit_twist (x*phi) hn')
  · have s : (x*iphi).re=x.im-x.re := by simp [iphi]; ring
    have t : (x*iphi).im=x.re := by simp [iphi]
    have hd : (x*iphi).re.natAbs+(x*iphi).im.natAbs < x.re.natAbs+x.im.natAbs := by
      rw [s,t]
      have hz : (x.im-x.re).natAbs < x.im.natAbs := by
        exact_mod_cast (show ((x.im-x.re).natAbs:ℤ)<(x.im.natAbs:ℤ) by simpa using hi)
      omega
    have hn' : (x*iphi).norm=1 ∨ (x*iphi).norm= -1 := by
      rw [map_mul, show iphi.norm= -1 by decide +kernel]; omega
    simpa [mul_assoc,inv_phi] using twist_next (unit_twist (x*iphi) hn')
termination_by x.re.natAbs+x.im.natAbs
decreasing_by all_goals assumption

end LucasCube


namespace LucasCube
open QuadraticAlgebra

private lemma cube_im_even (z : G) : (z^3).im % 2 = 0 := by
  have form : (z^3).im = 3*z.re^2*z.im+3*z.re*z.im^2+2*z.im^3 := by
    simp [pow_succ]; ring
  rw [form]
  have huge (a b : ZMod 2) : 3*a^2*b+3*a*b^2+2*b^3=0 := by
    revert a b; decide
  apply Int.emod_eq_zero_of_dvd
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  exact huge _ _

private lemma twist_is_cube (x : G) (hr : x.re%2=1) (hi : x.im%2=0)
    (h : Twist x) : ∃ z : G, x=z^3 := by
  rcases h with good | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact good
  · have e : (phi*z^3).re = (z^3).im := by simp [phi]
    rw [e] at hr
    have := cube_im_even z
    omega
  · have e : (phi^2*z^3).re = (z^3).re+(z^3).im := by simp [phi,pow_two]
    have f : (phi^2*z^3).im = (z^3).re+2*(z^3).im := by simp [phi,pow_two]; ring
    rw [e] at hr; rw [f] at hi
    have := cube_im_even z
    omega

/-- If a cube has trace four, its root has trace one and second coefficient ±1. -/
private lemma trace_four_norm (v : G) (h : 2*(v^3).re + (v^3).im=4) :
    (v^3).norm = -1 := by
  let t := 2*v.re+v.im
  have e : t*(t^2+15*v.im^2)=16 := by
    calc
      _ = 4*(2*(v^3).re+(v^3).im) := by simp [t,pow_succ]; ring
      _ = 16 := by rw [h]; decide
  have hp : 0 ≤ t^2+15*v.im^2 := by positivity
  have ht : 0 < t := by
    by_contra! small
    have := mul_nonpos_of_nonpos_of_nonneg small hp
    omega
  have hb : t^2+15*v.im^2 ≤ 16 := by
    have := mul_nonneg (show 0≤t-1 by omega) hp
    nlinarith
  have ht' : t≤4 := by
    by_contra! large
    nlinarith [sq_nonneg v.im,mul_nonneg (show 0≤t-5 by omega) (show 0≤t+5 by omega)]
  have vb : -1 ≤ v.im ∧ v.im ≤ 1 := by
    constructor <;> by_contra! large
    · nlinarith [sq_nonneg t,mul_nonneg (show 0≤ -v.im-2 by omega) (show 0≤ -v.im+2 by omega)]
    · nlinarith [sq_nonneg t,mul_nonneg (show 0≤ v.im-2 by omega) (show 0≤ v.im+2 by omega)]
  have rel : 4*v.norm=t^2-5*v.im^2 := by simp [norm_def,t]; ring
  have hn : v.norm= -1 := by
    obtain ⟨hlo,hhi⟩ := vb
    generalize hw : v.im = w at e hlo hhi rel
    interval_cases t <;> interval_cases w <;> norm_num at e <;> norm_num at rel <;> omega
  rw [map_pow,hn]; decide

/-- Odd Lucas cubes give a coprime pair with product a sixth power in ℤ[(1+√5)/2]. -/
private theorem odd_pell_cube (a y : ℤ) (ha : Odd a) (hy : y % 2=1)
    (pell : a^6=5*y^2-4) : a^6=1 := by
  let : EuclideanDomain G := goldenEuclidean
  let : IsPrincipalIdealRing G := @EuclideanDomain.to_principal_ideal_domain G goldenEuclidean
  let x : G := ⟨2-y,2*y⟩
  let b : G := ⟨-2-y,2*y⟩
  have prod : x*b=(a^2:G)^3 := by
    ext
    · simp [x,b,pow_succ]; nlinarith [pell]
    · simp [x,b,pow_succ]; ring
  have prod' : x*b=(a^6 : ℤ) := by
    rw [prod]; push_cast; ring
  have diff : x-b=4 := by ext <;> simp [x,b]
  obtain ⟨v,hv⟩ := ha.pow (n:=3)
  let c := v*(v+1)
  have four : a^6-4*c=1 := by
    rw [show a^6=(a^3)^2 by ring,hv]; dsimp [c]; ring
  have cop : IsCoprime x b := by
    refine ⟨b-(c:G),c,?_⟩
    calc
      _ = x*b-(c:G)*(x-b) := by ring
      _ = 1 := by rw [prod',diff]; exact_mod_cast (show a^6-c*4=1 by linarith)
  obtain ⟨w,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have hnu := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp u.isUnit
  have hn : (u:G).norm=1 ∨ (u:G).norm= -1 := Int.isUnit_iff.mp hnu
  have htw := twist_mul_cube (unit_twist (u:G) hn) w
  rw [mul_comm,hu] at htw
  obtain ⟨z,hz⟩ := twist_is_cube x (by dsimp [x]; omega) (by dsimp [x]; omega) htw
  have trace : 2*(z^3).re+(z^3).im=4 := by rw [←hz]; dsimp [x]; ring
  have norm := trace_four_norm z trace
  rw [←hz] at norm
  simp [x,norm_def] at norm
  nlinarith [pell]

end LucasCube

namespace LucasCube

open OMA.S_oeis_a113191 (lucas)

private def step (p : ℕ × ℕ) : ℕ × ℕ := (p.2,(p.1+p.2)%504)
private def residues : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | k+1 => step (residues k)

private theorem residues_spec (k : ℕ) : residues k = (lucas k % 504,lucas (k+1) % 504) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change step (residues k) = _
    rw [ih]
    apply Prod.ext
    · rfl
    · exact (Nat.add_mod _ _ _).symm

private theorem residues_period (k : ℕ) : residues (k+48)=residues k := by
  induction k with
  | zero => decide +kernel
  | succ k ih => exact congrArg step ih

private theorem residues_reduce (k : ℕ) : residues k=residues (k%48) := by
  by_cases hk : k < 48
  · rw [Nat.mod_eq_of_lt hk]
  calc
    residues k = residues ((k-48)+48) := by congr 1; omega
    _ = residues (k-48) := residues_period _
    _ = residues ((k-48)%48) := residues_reduce _
    _ = residues (k%48) := by congr 1; omega
termination_by k

private theorem cube_parities (k a : ℕ) (h : lucas k = a^3) : Odd k ∧ Odd a := by
  have tab : ∀ i : Fin 48, ∀ j : Fin 504,
      (residues i.val).1 = j.val^3%504 → i.val%2=1 ∧ j.val%2=1 := by decide +kernel
  let i : Fin 48 := ⟨k%48,Nat.mod_lt _ (by decide)⟩
  let j : Fin 504 := ⟨a%504,Nat.mod_lt _ (by decide)⟩
  have same : (residues i.val).1 = j.val^3%504 := by
    dsimp only [i,j]
    rw [←residues_reduce,residues_spec,h]
    exact Nat.pow_mod _ _ _
  obtain ⟨hp,hq⟩ := tab i j same
  dsimp [i,j] at hp hq
  exact ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega)⟩

private theorem lucas_fib (k : ℕ) :
    (lucas k:ℤ)=2*(Nat.fib (k+1):ℤ)-Nat.fib k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih jh =>
    change ((lucas n+lucas (n+1):ℕ):ℤ)=_
    rw [Nat.cast_add,ih,jh,@Nat.fib_add_two (n+1),@Nat.fib_add_two n]
    push_cast; ring

private theorem fib_invariant (k : ℕ) :
    (Nat.fib (k+1):ℤ)^2-(Nat.fib k:ℤ)*Nat.fib (k+1)-(Nat.fib k:ℤ)^2=(-1:ℤ)^k := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Nat.fib_add_two,pow_succ (-1)]
    push_cast
    linear_combination -ih

private theorem odd_pell (k a : ℕ) (hk : Odd k) (h : lucas k=a^3) :
    (a:ℤ)^6=5*(Nat.fib k:ℤ)^2-4 := by
  have c := fib_invariant k
  rw [hk.neg_one_pow] at c
  have e : (a:ℤ)^3=2*(Nat.fib (k+1):ℤ)-Nat.fib k := by
    simpa [h] using lucas_fib k
  calc
    (a:ℤ)^6 = ((a:ℤ)^3)^2 := by ring
    _ = _ := by rw [e]; linear_combination 4*c

private theorem fib_odd_of_pell (a y : ℤ) (ha : Odd a) (h : a^6=5*y^2-4) : y % 2=1 := by
  by_contra hn
  obtain ⟨v,hv⟩ := Int.even_iff.mpr (show y%2=0 by omega)
  obtain ⟨r,hr⟩ := ha.pow (n:=6)
  rw [hv,hr] at h
  have val : 5*(v+v)^2-4 = 2*(10*v^2-2) := by ring
  omega

end LucasCube


theorem OMA.solution : OMA.R_oeis_a113191_R1_H1_R1.H1 := by
  intro k a _ _ _ hns h
  obtain ⟨hk, ha⟩ := LucasCube.cube_parities k a h
  have hodd : Odd (a : ℤ) := by exact_mod_cast ha
  have eqn := LucasCube.odd_pell k a hk h
  have hy := LucasCube.fib_odd_of_pell a (Nat.fib k) hodd eqn
  have one : a ^ 6 = 1 := by exact_mod_cast LucasCube.odd_pell_cube a (Nat.fib k) hodd hy eqn
  have : a = 1 := by simpa using one
  subst a
  exact hns ⟨1, rfl⟩
