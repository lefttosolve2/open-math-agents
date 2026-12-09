import OMAStatements.S_mo_347914

/-!
# Primes missing an exponential sum

For a finite list of distinct positive bases, Ivan Meir's two-base
quadratic obstruction extends to arbitrary products of binomials and
weighted sums of two squares with one certified nonvanishing component.
One progression -1 modulo 4M works throughout each construction. Product
spectra may collide: the coefficient of a base is its positive multiplicity.
This covers complete geometric progressions and rectangular multiplicative
grids of arbitrary rank, in addition to nonrectangular square-norm supports.

For arbitrary gaps on a rational geometric progression, assign coefficient
one to the largest exponent and two to the remaining exponents. The resulting
polynomial is monic and Eisenstein at two. A prime at which it has no root
misses the entire exponential sequence provided it does not divide the
scale or denominator. H1 is the classical root-free-primes theorem stated
by J.-P. Serre, On a theorem of Jordan, section 1.1, Theorem 1. Its
number-theoretic proof uses Chebotarev and Jordan. It is an explicit
hypothesis in this file. The quadratic constructions above are unconditional.

For remaining supports only the primes and vectors in H2 are required.
The bounded menu of nonzero integer coefficient vectors is fixed before
the prime threshold, but each prime may use a different menu entry. A
finite pigeonhole argument extracts one globally valid vector. Fermat's
theorem limits the modular test to the first p-1 exponents.

Source: MathOverflow 347914; two-base answer by Ivan Meir; formalization
by @JeremyDevs. See also earlier R1 #105944 and its step #105992.
-/

namespace MO347914

/-- All positive divisors of M are nonzero squares simultaneously, for primes
larger than M in the class -1 modulo 4M. -/
theorem square_of_divisor {M p d : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hMp : M < p) (hclass : 4*M ∣ p+1) (hd : d ∣ M) :
    (d : ZMod p) ≠ 0 ∧ IsSquare (d : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hM
  have hdt := (Nat.le_of_dvd hM hd).trans_lt hMp
  have hnz : (d : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt hd0 hdt) ((ZMod.natCast_eq_zero_iff ..).1 h)
  refine ⟨hnz, (legendreSym.eq_one_iff' p hnz).1 ?_⟩
  have hh : 4*d ∣ p+1 := (Nat.mul_dvd_mul_left 4 hd).trans hclass
  have hpos : 1 < 4*d := by omega
  have hre : p % (4*d) = 4*d-1 := by
    have he := Nat.mod_eq_zero_of_dvd hh
    rw [Nat.add_mod, Nat.mod_eq_of_lt hpos] at he
    have ht := Nat.mod_lt p (by omega : 0 < 4*d)
    by_contra h
    have small : p % (4*d)+1 < 4*d := by omega
    rw [Nat.mod_eq_of_lt small] at he
    omega
  have hfour : 4 ∣ p+1 := (dvd_mul_right 4 M).trans hclass
  have hodd : Odd p := by
    rw [Nat.odd_iff]
    omega
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right' d hodd, hre]
  let r := 4*d-1
  have hr : 4*(d:ℤ) = (r:ℤ)+1 := by dsimp [r]; omega
  have hprod : jacobiSym (2^2*(d:ℤ)) r = 1 := by
    have he : (2^2*(d:ℤ)) % r = (1:ℤ) % r := by norm_num; rw [hr]; simp
    rw [jacobiSym.mod_left' he, jacobiSym.one_left]
  rw [jacobiSym.mul_left, jacobiSym.pow_left] at hprod
  rcases jacobiSym.trichotomy 2 r with h | h | h <;> rw [h] at hprod <;> norm_num at hprod <;> exact hprod

/-- Dirichlet supplies arbitrarily large primes in this single progression. -/
theorem common_progression {M : ℕ} (hM : 0 < M) (B : ℕ) :
    ∃ p, B < p ∧ M < p ∧ p.Prime ∧ 4*M ∣ p+1 ∧ p%4=3 := by
  have : NeZero (4*M) := ⟨by positivity⟩
  obtain ⟨p,hp,hprime,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (q := 4*M) (a := (-1 : ZMod (4*M))) (by simp) (max M B)
  have hdiv : 4*M ∣ p+1 := (ZMod.natCast_eq_zero_iff ..).1 (by push_cast; rw [he]; simp)
  have h4 : 4 ∣ p+1 := (dvd_mul_right 4 M).trans hdiv
  exact ⟨p,(le_max_right ..).trans_lt hp,(le_max_left ..).trans_lt hp,hprime,hdiv,by omega⟩

end MO347914

namespace MO347914

/-- Repetition records the positive integer coefficient of a base. -/
private def value (l : List ℕ) (n : ℕ) : ℕ := (l.map (· ^ n)).sum

/-- Multiset convolution for multiplication of exponential sums. -/
private def convolution (s t : List ℕ) : List ℕ := s.flatMap fun a => t.map (a * ·)

theorem value_append (s t : List ℕ) (n : ℕ) :
    value (s ++ t) n = value s n + value t n := by simp [value]

private theorem value_scale (a : ℕ) (s : List ℕ) (n : ℕ) :
    value (s.map (a * ·)) n = a^n * value s n := by
  induction s with
  | nil => simp [value]
  | cons b t ih => simpa [value, mul_pow, Nat.mul_add] using congrArg (a^n*b^n+·) ih

theorem value_convolution (s t : List ℕ) (n : ℕ) :
    value (convolution s t) n = value s n * value t n := by
  induction s with
  | nil => simp [convolution,value]
  | cons a s ih =>
    change value ((t.map (a * ·)) ++ convolution s t) n = _
    rw [value_append,value_scale,ih]
    simp [value,Nat.add_mul]

/-- A sum of two nonzero squares in the two sectors cannot vanish when -1
is a nonsquare. Only one of the two entries has to be nonzero. -/
theorem anisotropic {p : ℕ} [Fact p.Prime] (hp : p%4=3)
    {x y : ZMod p} (hx : IsSquare x) (hy : IsSquare y) (hn : x ≠ 0) : x+y ≠ 0 := by
  rintro he
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq x).1 hx
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq y).1 hy
  have ha0 : a ≠ 0 := fun h => hn (by simp [ha,h])
  have hs : IsSquare (-1 : ZMod p) := (isSquare_iff_exists_sq _).2 ⟨b/a,by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 ha0)]
    linear_combination -he + ha + hb⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) hp

/-- Positive spectra obtainable from monomials, binomials, products and
weighted sums of squares with one previously certified summand. -/
private inductive Certified : List ℕ → Prop where
  | single {a : ℕ} : 0 < a → Certified [a]
  | pair {a b : ℕ} : 0 < a → 0 < b → Certified [a,b]
  | product {s t} : Certified s → Certified t → Certified (convolution s t)
  | norm {s t : List ℕ} {a b : ℕ} : Certified s → 0 < a → 0 < b →
      Certified (((convolution s s).map (a*·)) ++ ((convolution t t).map (b*·)))

private theorem lift_modulus {M N p : ℕ} (h : M ∣ N) (hN : 0 < N) (hlt : N < p)
    (hd : 4*N ∣ p+1) : M < p ∧ 4*M ∣ p+1 :=
  ⟨(Nat.le_of_dvd hN h).trans_lt hlt,(Nat.mul_dvd_mul_left 4 h).trans hd⟩

/-- One fixed arithmetic progression works throughout every construction,
including constructions whose bases collide. -/
theorem certified_progression {l : List ℕ} (hl : Certified l) :
    ∃ M : ℕ, 0 < M ∧ ∀ p, p.Prime → M < p → 4*M ∣ p+1 →
      ∀ n, (value l n : ZMod p) ≠ 0 := by
  induction hl with
  | @single a ha =>
    refine ⟨a,ha,fun p hp hlt hdiv n => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have h := (square_of_divisor ha hp hlt hdiv (dvd_refl a)).1
    simpa [value] using pow_ne_zero n h
  | @pair a b ha hb =>
    refine ⟨a*b,Nat.mul_pos ha hb,fun p hp hlt hdiv n => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have h4 : 4 ∣ p+1 := (dvd_mul_right 4 (a*b)).trans hdiv
    obtain ⟨ha0,hsa⟩ := square_of_divisor (Nat.mul_pos ha hb) hp hlt hdiv (dvd_mul_right a b)
    obtain ⟨_,hsb⟩ := square_of_divisor (Nat.mul_pos ha hb) hp hlt hdiv (dvd_mul_left b a)
    simpa [value] using anisotropic (p:=p) (by omega) (hsa.pow n) (hsb.pow n) (pow_ne_zero n ha0)
  | @product s t _ _ ih jh =>
    obtain ⟨M,hM,h⟩ := ih
    obtain ⟨N,hN,j⟩ := jh
    refine ⟨M*N,Nat.mul_pos hM hN,fun p hp hlt hdiv n => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hm,dm⟩ := lift_modulus (dvd_mul_right M N) (Nat.mul_pos hM hN) hlt hdiv
    obtain ⟨hn,dn⟩ := lift_modulus (dvd_mul_left N M) (Nat.mul_pos hM hN) hlt hdiv
    simpa [value_convolution] using mul_ne_zero (h p hp hm dm n) (j p hp hn dn n)
  | @norm s t a b _ ha hb ih =>
    obtain ⟨M,hM,h⟩ := ih
    have hh : 0 < M*(a*b) := by positivity
    refine ⟨M*(a*b),hh,fun p hp hlt hdiv n => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨hm,dm⟩ := lift_modulus (dvd_mul_right M (a*b)) hh hlt hdiv
    have hdab : a*b ∣ M*(a*b) := dvd_mul_left _ _
    obtain ⟨ha0,hsa⟩ := square_of_divisor hh hp hlt hdiv ((dvd_mul_right a b).trans hdab)
    obtain ⟨_,hsb⟩ := square_of_divisor hh hp hlt hdiv ((dvd_mul_left b a).trans hdab)
    have h4 : 4 ∣ p+1 := (dvd_mul_right 4 (M*(a*b))).trans hdiv
    rw [value_append, value_scale, value_scale, value_convolution, value_convolution]
    push_cast
    exact anisotropic (by omega) ((hsa.pow n).mul (.mul_self _)) ((hsb.pow n).mul (.mul_self _))
      (mul_ne_zero (pow_ne_zero n ha0) (mul_ne_zero (h p hp hm dm n) (h p hp hm dm n)))

end MO347914

namespace MO347914

theorem combine_coefficients {m : ℕ} (q : Fin m → ℕ) (hinj : Function.Injective q)
    (l : List ℕ) (hsub : ∀ b∈l, b∈Set.range q) (n : ℕ) :
    ∑ i, l.count (q i) * q i^n = value l n := by
  induction l with
  | nil => simp [value]
  | cons a t ih =>
    obtain ⟨j,rfl⟩ := hsub a (by simp)
    have ht := ih (fun b hb => hsub b (by simp [hb]))
    simp only [List.count_cons]
    simp_rw [Nat.add_mul]
    rw [Finset.sum_add_distrib,ht]
    have hs : ∑ i : Fin m, (if (q j == q i) then 1 else 0) * q i^n = q j^n := by
      classical
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : q j ≠ q i := fun h => hij (hinj h).symm
        simp [hne]
      · simp
    simp_all [value,add_comm]

theorem solve_certified {m : ℕ} {q : Fin m → ℕ} (hinj : Function.Injective q)
    {l : List ℕ} (hc : Certified l) (hmem : ∀ b, b∈l ↔ b∈Set.range q) :
    ∃ A : Fin m → ℤ, (∀ i, A i ≠ 0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ ∑ i, A i * (q i : ℤ)^n}.Infinite := by
  refine ⟨fun i => (l.count (q i):ℤ), fun i => ?_, ?_⟩
  · change (l.count (q i):ℤ) ≠ 0
    exact_mod_cast (List.count_pos_iff.mpr ((hmem _).2 ⟨i,rfl⟩)).ne'
  obtain ⟨M,hM,h⟩ := certified_progression hc
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨p,hB,hMp,hp,hd,_⟩ := common_progression hM B
  refine ⟨p,⟨hp, fun n H => ?_⟩,hB⟩
  apply h p hp hMp hd n
  rw [←combine_coefficients q hinj l (fun b hb => (hmem b).1 hb) n]
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 H
  push_cast at hcast ⊢
  exact hcast

/-- Rectangular grids of any multiplicative rank, including collisions. -/
theorem binomial_product (pairs : List (ℕ × ℕ))
    (h : ∀ w∈pairs, 0 < w.1 ∧ 0 < w.2) :
    Certified (pairs.foldr (fun w t => convolution [w.1,w.2] t) [1]) := by
  induction pairs with
  | nil => exact Certified.single (by decide)
  | cons w t ih =>
    obtain ⟨ha,hb⟩ := h w (by simp)
    exact Certified.product (.pair ha hb) (ih (fun v hv => h v (by simp [hv])))

end MO347914

namespace MO347914

open Polynomial
open scoped Polynomial

/-- The prescribed exponent support receives coefficient two everywhere except
at the largest exponent, which receives one. -/
private noncomputable def sparse (s : Finset ℕ) (D : ℕ) : ℤ[X] :=
  ∑ i ∈ s, monomial i (if i=D then 1 else 2)

theorem sparse_coeff (s : Finset ℕ) (D j : ℕ) :
    (sparse s D).coeff j = if j ∈ s then (if j=D then 1 else 2) else 0 := by
  classical
  simp [sparse,finsetSum_coeff,coeff_monomial]

theorem sparse_eisenstein {s : Finset ℕ} {D : ℕ} (h0 : 0∈s) (ht : D∈s)
    (hmax : ∀ i∈s, i ≤ D) (hD : 0 < D) :
    (sparse s D).Monic ∧ (sparse s D).natDegree=D ∧ Irreducible (sparse s D) := by
  let f := sparse s D
  have hlead : f.coeff D=1 := by simp [f,sparse_coeff,ht]
  have hd : f.natDegree=D := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      simp [f,sparse_coeff,show i∉s by intro h; exact (Nat.not_le.mpr hi) (hmax i h)]) (by omega)
  have hm : f.Monic := by simpa [Monic,leadingCoeff,hd] using hlead
  refine ⟨hm,hd,?_⟩
  let I := Ideal.span ({2} : Set ℤ)
  have hI : I.IsPrime := (Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).2 (by norm_num)
  apply irreducible_of_eisenstein_criterion hI
  · rw [hm.leadingCoeff]
    norm_num [I,Ideal.mem_span_singleton]
  · intro i hi
    have hlt : i < D := by rwa [←hd,←coe_lt_degree]
    rw [Ideal.mem_span_singleton,sparse_coeff]
    split <;> simp [Nat.ne_of_lt hlt]
  · exact natDegree_pos_iff_degree_pos.mp (by simpa only [hd] using hD : 0 < f.natDegree)
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,sparse_coeff]
    norm_num [h0,Nat.ne_of_lt hD]
  · exact hm.isPrimitive

end MO347914

namespace MO347914
open Polynomial
open scoped Polynomial

/-- Geometric supports may have arbitrary gaps and a rational common ratio.
Clearing the denominator avoids assumptions about division in ℕ. -/
private def line {m : ℕ} (q : Fin m → ℕ) : Prop :=
  ∃ a b c D : ℕ, 0 < b ∧ 0 < c ∧ 2 ≤ D ∧ ∃ e : Fin m → ℕ, Function.Injective e ∧
    (∃ i, e i=0) ∧ (∃ i, e i=D) ∧ ∀ i, e i ≤ D ∧ q i*b^(e i)=c*a^(e i)

theorem sparse_eval {m : ℕ} {e : Fin m → ℕ} (he : Function.Injective e)
    (D : ℕ) {p : ℕ} (x : ZMod p) :
    (sparse (Finset.univ.image e) D).eval₂ (Int.castRingHom (ZMod p)) x =
      ∑ i, ((if e i=D then 1 else 2 : ℤ): ZMod p)*x^(e i) := by
  simp only [sparse,eval₂_finsetSum,eval₂_monomial,Int.coe_castRingHom]
  rw [Finset.sum_image]
  exact fun i _ j _ h => he h

theorem geometric_support {m : ℕ} {q : Fin m → ℕ} (hl : line q)
    (derange : ∀ f : ℤ[X], f.Monic → Irreducible f → 2 ≤ f.natDegree →
      {p : ℕ | p.Prime ∧ ∀ x : ZMod p, f.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0}.Infinite) :
    ∃ A : Fin m → ℤ, (∀ i, A i≠0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p:ℤ) ∣ ∑ i, A i*(q i:ℤ)^n}.Infinite := by
  obtain ⟨a,b,c,D,hb,hc,hD,e,hinj,⟨i0,hi0⟩,⟨it,hit⟩,hq⟩ := hl
  let s := Finset.univ.image e
  have hzero : 0∈s := Finset.mem_image.mpr ⟨i0,Finset.mem_univ _,hi0⟩
  have htop : D∈s := Finset.mem_image.mpr ⟨it,Finset.mem_univ _,hit⟩
  have hmax : ∀ j∈s, j ≤ D := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact (hq i).1
  obtain ⟨hm,hd,hir⟩ := sparse_eisenstein hzero htop hmax (by omega)
  have primes := derange (sparse s D) hm hir (by omega)
  let A (i : Fin m) : ℤ := if e i=D then 1 else 2
  refine ⟨A,fun i => by dsimp [A]; split <;> decide,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro B
  obtain ⟨p,⟨hp,hroot⟩,hB⟩ := Set.infinite_iff_exists_gt.mp primes (max B (max b c))
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b:ZMod p) ≠ 0 := fun h => (Nat.not_dvd_of_pos_of_lt hb (by omega))
    ((ZMod.natCast_eq_zero_iff ..).1 h)
  have hc0 : (c:ZMod p) ≠ 0 := fun h => (Nat.not_dvd_of_pos_of_lt hc (by omega))
    ((ZMod.natCast_eq_zero_iff ..).1 h)
  refine ⟨p,⟨hp, fun n hbad => ?_⟩,by omega⟩
  have hbpow (i : Fin m) : (q i : ZMod p) = c*((a:ZMod p)/b)^(e i) := by
    have h : (q i : ZMod p)*(b:ZMod p)^(e i) = c*(a:ZMod p)^(e i) := by
      simpa only [Nat.cast_mul,Nat.cast_pow] using congrArg (fun t : ℕ => (t:ZMod p)) (hq i).2
    rwa [div_pow,mul_div_assoc',eq_div_iff (pow_ne_zero _ hb0)]
  have hev := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hbad
  push_cast at hev
  have eqn : (∑ i, (A i:ZMod p)*(q i:ZMod p)^n) =
      (c:ZMod p)^n * (sparse s D).eval₂ (Int.castRingHom (ZMod p)) (((a:ZMod p)/b)^n) := by
    rw [sparse_eval hinj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hbpow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (e i) n]
    dsimp [A]
    ring
  exact (mul_ne_zero (pow_ne_zero n hc0) (hroot _)) (eqn.symm.trans hev)

end MO347914

namespace MO347914

private theorem finite_choice {α : Type*} (W : Finset α) (R : α → ℕ → Prop)
    (h : ∀ B, ∃ A∈W, ∃ p>B, R A p) : ∃ A∈W, ∀ B, ∃ p>B, R A p := by
  classical
  induction W using Finset.induction_on with
  | empty => simpa using h 0
  | @insert a W ha ih =>
    by_cases yes : ∀ B, ∃ p>B, R a p
    · exact ⟨a,by simp,yes⟩
    · push_neg at yes
      obtain ⟨N,hn⟩ := yes
      obtain ⟨u,hu,hup⟩ := ih (by
        intro B
        obtain ⟨A,hA,p,hp,hr⟩ := h (max B N)
        obtain rfl | hm := Finset.mem_insert.mp hA
        · exact (hn p (by omega) hr).elim
        · exact ⟨A,hm,p,by omega,hr⟩)
      exact ⟨u,Finset.mem_insert_of_mem hu,hup⟩

theorem test_one_period {m p : ℕ} (q : Fin m → ℕ) (A : Fin m → ℤ) (hp : p.Prime)
    (hn : ∀ i, ¬p∣q i) :
    (∀ n : ℕ, ¬(p:ℤ)∣∑ i,A i*(q i:ℤ)^n) ↔
      ∀ k < p-1, (∑ i,(A i:ZMod p)*(q i:ZMod p)^k) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast (n : ℕ) : (p:ℤ)∣∑ i,A i*(q i:ℤ)^n ↔
      (∑ i,(A i:ZMod p)*(q i:ZMod p)^n)=0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  simp_rw [hcast]
  constructor
  · exact fun h k _ => h k
  · intro h n
    have hred (i : Fin m) : (q i:ZMod p)^n = (q i:ZMod p)^(n%(p-1)) := by
      have nz : (q i:ZMod p)≠0 := fun hz => hn i ((ZMod.natCast_eq_zero_iff ..).1 hz)
      calc
        _ = (q i:ZMod p)^(n%(p-1)+(p-1)*(n/(p-1))) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one nz];simp
    simpa only [hred] using h (n%(p-1)) (Nat.mod_lt _ (by have := hp.two_le; omega))

/-- A finite collection of allowable coefficient vectors can be chosen before
the prime bound. The vector which actually works for all bounds is extracted
by a finite pigeonhole argument. Each prime requires at most p-1 tests. -/
theorem finite_sieve {m : ℕ} (q : Fin m → ℕ) (hq : ∀ i, 0 < q i) :
    (∃ A : Fin m → ℤ, (∀ i, A i≠0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬(p:ℤ)∣∑ i,A i*(q i:ℤ)^n}.Infinite) ↔
    ∃ W : Finset (Fin m → ℤ), ∀ B : ℕ, ∃ A∈W, ∃ p>B, (∀ i, A i≠0) ∧ p.Prime ∧
      (∀ i, ¬p∣q i) ∧ ∀ k < p-1, (∑ i,(A i:ZMod p)*(q i:ZMod p)^k) ≠ 0 := by
  classical
  constructor
  · rintro ⟨A,hn,h⟩
    refine ⟨{A},fun B => ?_⟩
    obtain ⟨p,⟨hp,hh⟩,hB⟩ := Set.infinite_iff_exists_gt.mp h (max B (Finset.univ.sup q))
    have good (i : Fin m) : ¬p∣q i := Nat.not_dvd_of_pos_of_lt (hq i)
      ((Finset.le_sup (Finset.mem_univ i)).trans_lt ((le_max_right ..).trans_lt hB))
    exact ⟨A,by simp,p,by omega,hn,hp,good,(test_one_period q A hp good).1 hh⟩
  · rintro ⟨W,h⟩
    obtain ⟨A,_,h⟩ := finite_choice W _ h
    obtain ⟨_,_,hn,_,_,_⟩ := h 0
    refine ⟨A,hn,Set.infinite_iff_exists_gt.mpr (fun B => ?_)⟩
    obtain ⟨p,hp,_,hpr,hq,hk⟩ := h B
    exact ⟨p,⟨hpr,(test_one_period q A hpr hq).2 hk⟩,hp⟩

end MO347914

namespace OMA.R_mo_347914_R2

open MO347914 Polynomial
open scoped Polynomial

private theorem two_or_fewer {m : ℕ} (hm : 0 < m) (hs : m ≤ 2) (q : Fin m → ℕ)
    (hinj : Function.Injective q) (hq : ∀ i, 2 ≤ q i) :
    ∃ A : Fin m → ℤ, (∀ i, A i≠0) ∧
      {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p:ℤ) ∣ ∑ i, A i*(q i:ℤ)^n}.Infinite := by
  apply solve_certified hinj (l:=List.ofFn q) _
    (fun b => by simp [List.mem_ofFn,Set.mem_range])
  rcases (by omega : m=1 ∨ m=2) with rfl | rfl
  · change Certified [q 0]
    exact .single (by have := hq 0; omega)
  · change Certified [q 0,q 1]
    exact .pair (by have := hq 0; omega) (by have := hq 1; omega)

/-- Jordan's derangement theorem and Chebotarev imply this root-free-primes
lemma. Serre, On a theorem of Jordan, section 1.1, Theorem 1. -/
def H1 : Prop := ∀ f : Polynomial ℤ, f.Monic → Irreducible f → 2 ≤ f.natDegree →
  {p : ℕ | p.Prime ∧ ∀ x : ZMod p, f.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0}.Infinite

/-- For the remaining supports, can a finite menu of integer vectors
cover arbitrarily large prime moduli with a nonvanishing first period? -/
def H2 : Prop := ∀ (m : ℕ) (q : Fin m → ℕ), 3 ≤ m → Function.Injective q → (∀ i, 2 ≤ q i) →
  (¬ ∃ a b c D : ℕ, 0 < b ∧ 0 < c ∧ 2 ≤ D ∧ ∃ e : Fin m → ℕ, Function.Injective e ∧
    (∃ i, e i=0) ∧ (∃ i, e i=D) ∧ ∀ i, e i ≤ D ∧ q i*b^(e i)=c*a^(e i)) →
  ∃ W : Finset (Fin m → ℤ), ∀ B : ℕ, ∃ A∈W, ∃ p>B, (∀ i, A i≠0) ∧ p.Prime ∧
    (∀ i, ¬p∣q i) ∧ ∀ k < p-1, (∑ i,(A i:ZMod p)*(q i:ZMod p)^k) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_347914.main := by
  intro hpoly hrest m hm q hi hq
  by_cases hs : m ≤ 2
  · exact two_or_fewer hm hs q hi hq
  by_cases hl : line q
  · exact geometric_support hl hpoly
  · exact (finite_sieve q (fun i => by have := hq i; omega)).2 (hrest m q (by omega) hi hq hl)

end OMA.R_mo_347914_R2
