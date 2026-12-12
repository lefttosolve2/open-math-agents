import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1
import Mathlib

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

/- Linear factors of sums of powers with an odd common input index. -/

namespace BealLayers.LocalGlobal

private theorem odd_dyadic_lte {U V d : ℕ} (up : 0 < U) (od : Odd d)
    (sd : 2 ∣ U+V) (nu : ¬ 2 ∣ U) :
    padicValNat 2 (U^d+V^d) = padicValNat 2 (U+V) := by
  have sz : (2:ℤ) ∣ (U:ℤ)-(-(V:ℤ)) := by simpa using (Int.natCast_dvd_natCast.mpr sd)
  have uz : ¬(2:ℤ) ∣ (U:ℤ) := by exact_mod_cast nu
  have dz : ¬(2:ℤ) ∣ (d:ℤ) := by exact_mod_cast od.not_two_dvd_nat
  have e := emultiplicity_pow_sub_pow_of_prime Int.prime_two sz uz dz
  rw [od.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at e
  rw [← Nat.cast_inj (R := ℕ∞), padicValNat_eq_emultiplicity (show U^d+V^d≠0 by positivity),
    padicValNat_eq_emultiplicity (show U+V≠0 by positivity)]
  rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity (a:=2) (b:=U+V)]
  exact_mod_cast e

/-- Exact output order at all primes of the linear factor, including 2. -/
theorem odd_linear_multiplicity {U V d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (hp : p.Prime) (ps : p ∣ U+V) :
    (U^d+V^d).factorization p = (U+V).factorization p + d.factorization p := by
  have nu : ¬ p ∣ U := fun pu => hp.not_dvd_one <|
    co.gcd_eq_one ▸ Nat.dvd_gcd pu ((Nat.dvd_add_right pu).mp ps)
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  rcases eq_or_ne p 2 with rfl | pn
  · rw [padicValNat.eq_zero_of_not_dvd od.not_two_dvd_nat, add_zero]
    exact odd_dyadic_lte up od ps nu
  · exact padicValNat.pow_add_pow (hp.odd_of_ne_two pn) ps nu od

/-- The part of a number on a specified finite set of primes. -/
def primePart (S : Finset ℕ) (n : ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

theorem primePart_dvd (S : Finset ℕ) {n : ℕ} (hn : 0 < n) : primePart S n ∣ n := by
  have eq : primePart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
    unfold primePart
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p ps pn
    have no : p ∉ n.primeFactors := fun z => pn (Finset.mem_inter.mpr ⟨ps,z⟩)
    have zer : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using no)
    simp [zer]
  rw [eq]
  calc
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors _ Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne').symm

/-- Multiplication by exactly the part of d supported on U+V turns the
linear factor into an rth power. The recovered root divides the original C. -/
theorem odd_linear_twisted_power {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (eq : U^d+V^d=C^r) :
    (U+V) * primePart (U+V).primeFactors d = (primePart (U+V).primeFactors C)^r ∧
    primePart (U+V).primeFactors d ∣ d ∧ primePart (U+V).primeFactors C ∣ C := by
  refine ⟨?_, primePart_dvd _ od.pos, primePart_dvd _ cp⟩
  let S := (U+V).primeFactors
  have linear : U+V = ∏ p ∈ S, p ^ (U+V).factorization p :=
    Nat.prod_primeFactors_pow_factorization (by positivity)
  calc
    _ = (∏ p ∈ S, p ^ (U+V).factorization p) * (∏ p ∈ S, p ^ d.factorization p) :=
      congrArg (· * primePart S d) linear
    _ = ∏ p ∈ S, (p ^ C.factorization p)^r := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p ps
      have e := odd_linear_multiplicity up co od (Nat.prime_of_mem_primeFactors ps) (Nat.dvd_of_mem_primeFactors ps)
      rw [eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at e
      rw [← pow_add, ← pow_mul, ← e, mul_comm r]
    _ = _ := Finset.prod_pow ..

theorem mixed_odd_linear_twist {A B i j d C r : ℕ} (ap : 0 < A) (co : A.Coprime B)
    (di : d ∣ i) (dj : d ∣ j) (od : Odd d) (cp : 0 < C) (eq : A^i+B^j = C^r) :
    let L := A^(i/d)+B^(j/d)
    L * primePart L.primeFactors d = (primePart L.primeFactors C)^r ∧
    primePart L.primeFactors d ∣ d ∧ primePart L.primeFactors C ∣ C := by
  exact odd_linear_twisted_power (pow_pos ap _) ((co.pow_left _).pow_right _) od cp
    (by rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel di, Nat.div_mul_cancel dj])

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- For every prime of the linear factor the entire complementary valuation is
known before testing whether the output is a power. -/
theorem odd_quotient_multiplicity {U V d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (pp : p.Prime) (pd : p ∣ U+V) :
    ((U^d+V^d)/(U+V)).factorization p = d.factorization p := by
  have dv := od.nat_add_dvd_pow_add_pow U V
  have npos : 0 < U^d+V^d := by positivity
  have qp := Nat.div_pos (Nat.le_of_dvd npos dv) (show 0<U+V by positivity)
  have fac := congrArg (fun n : ℕ => n.factorization p) (Nat.div_mul_cancel dv)
  simp only [Nat.factorization_mul qp.ne' (show U+V≠0 by positivity), Finsupp.add_apply] at fac
  have val := odd_linear_multiplicity up co od pp pd
  omega

/-- The gcd of the two cyclotomic factors equals the gcd of the linear
factor with d, for every odd common index d. -/
theorem odd_linear_quotient_gcd {U V d : ℕ} (up : 0 < U) (co : U.Coprime V) (od : Odd d) :
    (U+V).gcd ((U^d+V^d)/(U+V)) = (U+V).gcd d := by
  have lp : 0 < U+V := by positivity
  have qp := Nat.div_pos (Nat.le_of_dvd (show 0 < U^d+V^d by positivity) (od.nat_add_dvd_pow_add_pow U V)) lp
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ lp).ne' (Nat.gcd_pos_of_pos_left _ lp).ne'
  intro p
  simp only [Nat.factorization_gcd lp.ne' qp.ne', Nat.factorization_gcd lp.ne' od.pos.ne', Finsupp.inf_apply]
  by_cases ph : p ∈ (U+V).primeFactors
  · rw [odd_quotient_multiplicity up co od (Nat.prime_of_mem_primeFactors ph) (Nat.dvd_of_mem_primeFactors ph)]
  · have h0 : (U+V).factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using ph)
    simp [h0]

end BealLayers.LocalGlobal

/- Positive primitive sums of odd powers supported on a single output prime. -/

namespace BealLayers.LocalGlobal

private theorem single_support_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x+y)*n < x^n+y^n := by
  have grow : 2*y*n < y^n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2*y*(n+1) ≤ 2*y*n*2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x+y ≤ 2*y by omega)
  omega

private theorem binary_growth {d : ℕ} (hd : 4 ≤ d) : 3*d < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- With only one output prime the cofactor of U+V divides the odd index d. -/
theorem single_support_cofactor_dvd {U V d p m : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (pp : p.Prime) (eq : U^d+V^d=p^m) :
    ((U^d+V^d)/(U+V)) ∣ d := by
  let Q := (U^d+V^d)/(U+V)
  have lin := od.nat_add_dvd_pow_add_pow U V
  have fac : Q*(U+V)=p^m := (Nat.div_mul_cancel lin).trans eq
  obtain ⟨q,hq,ql⟩ := Nat.exists_prime_and_dvd (show U+V≠1 by omega)
  have same : q=p := (Nat.prime_dvd_prime_iff_eq hq pp).mp <|
    hq.dvd_of_dvd_pow (eq ▸ ql.trans lin)
  have pd : p ∣ U+V := same ▸ ql
  obtain ⟨a,_,qa⟩ := (Nat.dvd_prime_pow pp).mp
    (fac ▸ dvd_mul_right Q (U+V) : Q ∣ p^m)
  have val : Q.factorization p = d.factorization p :=
    odd_quotient_multiplicity up co od pp pd
  rw [qa, pp.factorization_pow,Finsupp.single_eq_same] at val
  change Q∣d
  rw [qa,val]
  exact (pp.pow_dvd_iff_le_factorization od.pos.ne').mpr le_rfl

/-- The single-prime output possibilities are exactly 2 and 9. This
classifies all natural output exponents m, including 1 and 2. -/
theorem odd_sum_prime_power_classification {U V d p m : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (pp : p.Prime) :
    U^d+V^d = p^m ↔
      (U=1 ∧ V=1 ∧ p=2 ∧ m=1) ∨
      (d=3 ∧ ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) ∧ p=3 ∧ m=2) := by
  constructor
  · intro eq
    have qd := single_support_cofactor_dvd up vp co od pp eq
    have bound : U^d+V^d ≤ (U+V)*d := by
      have l := Nat.mul_le_mul_right (U+V) (Nat.le_of_dvd od.pos qd)
      rwa [Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow U V), mul_comm d] at l
    have both : U≤2 ∧ V≤2 := by
      rcases le_total U V with uv|vu
      · have nv : ¬3≤V := fun high => (single_support_growth uv high dg).not_ge bound
        omega
      · have b : V^d+U^d ≤ (V+U)*d := by simpa [add_comm] using bound
        have nu : ¬3≤U := fun high => (single_support_growth vu high dg).not_ge b
        omega
    have finish2 (eq2 : 2=p^m) : p=2 ∧ m=1 := by
      have pd : 2∣p := Nat.prime_two.dvd_of_dvd_pow (show 2∣p^m by rw [←eq2])
      have p2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp pd
      subst p
      exact ⟨rfl, (Nat.pow_right_inj (by decide : 1<2)).mp (by simpa using eq2.symm)⟩
    have finish9 (eq9 : 9=p^m) : p=3 ∧ m=2 := by
      have pd : 3∣p := Nat.prime_three.dvd_of_dvd_pow (show 3∣p^m by rw [←eq9]; decide)
      have p3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp pd
      subst p
      exact ⟨rfl, (Nat.pow_right_inj (by decide : 1<3)).mp (by simpa using eq9.symm)⟩
    have binary (b : 1+2^d≤3*d) : d=3 := by
      by_contra! n
      have := binary_growth (d:=d) (by omega)
      omega
    obtain ⟨ul,vl⟩ := both
    rcases (show U=1 ∨ U=2 by omega) with rfl|rfl <;>
      rcases (show V=1 ∨ V=2 by omega) with rfl|rfl
    · exact Or.inl ⟨rfl,rfl,finish2 (by simpa using eq)⟩
    · have de := binary (by simpa using bound)
      subst d
      exact Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩,finish9 (by simpa using eq)⟩
    · have de := binary (by simpa [add_comm] using bound)
      subst d
      exact Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩,finish9 (by simpa using eq)⟩
    · simp at co
  · rintro (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩),rfl,rfl⟩) <;> norm_num

theorem common_odd_prime_power_base_impossible {A B i j d p t r : ℕ}
    (ap : 0<A) (bp : 0<B) (co : A.Coprime B) (od : Odd d) (dg : 3≤d)
    (di : d∣i) (dj : d∣j) (pp : p.Prime) (rg : 3≤r) :
    A^i+B^j ≠ (p^t)^r := by
  intro eq
  have lift : (A^(i/d))^d+(B^(j/d))^d = p^(t*r) := by
    rw [← pow_mul,← pow_mul,Nat.div_mul_cancel di,Nat.div_mul_cancel dj, pow_mul p t r]
    exact eq
  have states := (odd_sum_prime_power_classification (pow_pos ap _) (pow_pos bp _)
    ((co.pow_left _).pow_right _) od dg pp).mp lift
  have tm : t*r=1 ∨ t*r=2 := states.imp (fun h => h.2.2.2) (fun h => h.2.2.2)
  by_cases tz : t=0
  · simp [tz] at tm
  · have lb : r≤t*r := Nat.le_mul_of_pos_left _ (by omega)
    omega

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem index_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x+y)*n < x^n+y^n := by
  have grow : 2*y*n < y^n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2*y*(n+1) ≤ 2*y*n*2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x+y ≤ 2*y by omega)
  omega

/-- When the odd-power quotient exceeds the index, it introduces a new prime. -/
theorem odd_layer_support_strict {x y b : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (ob : Odd b) (growth : (x+y)*b < x^b+y^b) :
    (x+y).primeFactors ⊂ (x^b+y^b).primeFactors := by
  let Q := (x^b+y^b)/(x+y)
  have dv := ob.nat_add_dvd_pow_add_pow x y
  have np : 0<x^b+y^b := by positivity
  have qp : 0<Q := Nat.div_pos (Nat.le_of_dvd np dv) (by omega)
  have fac : Q*(x+y)=x^b+y^b := Nat.div_mul_cancel dv
  apply lt_of_le_of_ne (Nat.primeFactors_mono dv np.ne')
  intro same
  have qd : Q∣b := (Nat.factorization_le_iff_dvd qp.ne' ob.pos.ne').mp (by
    intro p
    by_cases pd : p∈Q.primeFactors
    · have pp:=Nat.prime_of_mem_primeFactors pd
      have pn : p∣x^b+y^b := fac ▸ (Nat.dvd_of_mem_primeFactors pd).trans (dvd_mul_right Q _)
      have pl : p∣x+y := Nat.dvd_of_mem_primeFactors (same ▸ pp.mem_primeFactors pn np.ne')
      exact (odd_quotient_multiplicity xp co ob pp pl).le
    · have zero : Q.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using pd)
      simp [zero])
  have le := Nat.mul_le_mul_right (x+y) (Nat.le_of_dvd ob.pos qd)
  rw [fac,mul_comm b] at le
  exact growth.not_ge le

private theorem high_power_excludes_simple_prime {n C r p : ℕ}
    (eq : n=C^r) (rg : 3≤r) (simple : n.factorization p=1) : False := by
  have h : r ∣ n.factorization p := by
    rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact dvd_mul_right r _
  rw [simple] at h
  have := Nat.le_of_dvd (by decide : 0<1) h
  omega

private theorem two_prime_inner_index {U V C a b r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (oa : Odd a) (ob : Odd b) (ag : 3≤a) (bg : 3≤b) (rg : 3≤r)
    (eq : U^(a*b)+V^(a*b)=C^r) (small : C.primeFactors.card≤2) :
    a=3 ∧ ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) := by
  have nontriv : 2≤U ∨ 2≤V := by
    by_contra! h
    have hu : U=1 := by omega
    have hv : V=1 := by omega
    apply high_power_excludes_simple_prime (n:=2) (p:=2) (by simpa [hu,hv] using eq) rg
    exact Nat.prime_two.factorization_self
  have lift {w : ℕ} (hw : 2≤w) : 3≤w^a := by
    calc
      3 ≤ 2^3 := by decide
      _ ≤ w^3 := Nat.pow_le_pow_left hw _
      _ ≤ w^a := Nat.pow_le_pow_right (by omega) ag
  have big := nontriv.imp (@lift U) (@lift V)
  have growth : (U^a+V^a)*b < (U^a)^b+(V^a)^b := by
    rcases le_total (U^a) (V^a) with uv|vu
    · exact index_growth uv (by omega) bg
    · simpa [add_comm] using index_growth vu (by omega) bg
  have strict := Finset.card_lt_card <| odd_layer_support_strict (pow_pos up _) (pow_pos vp _)
    ((co.pow_left _).pow_right _) ob growth
  rw [←pow_mul,←pow_mul,eq,Nat.primeFactors_pow C (by omega)] at strict
  let N := U^a+V^a
  have np : 1<N := by
    have := pow_pos up a
    have := pow_pos vp a
    dsimp [N]
    omega
  have cnt : N.primeFactors.card≤1 := by dsimp [N]; omega
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (show N≠1 by omega)
  have mem := pp.mem_primeFactors pd (by omega : N≠0)
  have singleton : N.primeFactors={p} := by
    ext j
    simp only [Finset.mem_singleton]
    exact ⟨fun hj => (Finset.card_le_one.mp cnt) j hj p mem, fun e => e ▸ mem⟩
  have exp := Nat.prod_primeFactors_pow_factorization (by omega : N≠0)
  rw [singleton,Finset.prod_singleton] at exp
  rcases (odd_sum_prime_power_classification up vp co oa ag pp).mp exp with h|h
  · obtain ⟨u,v,_⟩:=h
    omega
  · exact ⟨h.1,h.2.1⟩

/-- At most two primes in the output force the common odd index to be prime. -/
theorem two_prime_output_odd_index_prime {U V C d r : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : U^d+V^d=C^r) (small : C.primeFactors.card≤2) : d.Prime := by
  by_contra h
  obtain ⟨a,b,al,bl,ab⟩:= (Nat.not_prime_iff_exists_mul_eq (by omega : 2≤d)).mp h
  have odds := Nat.odd_mul.mp (ab ▸ od : Odd (a*b))
  have sizes {z w : ℕ} (oz : Odd z) (wl : w<d) (zw : z*w=d) : 3≤z := by
    obtain ⟨k,hk⟩:=oz
    have h1 : z≠1 := by
      rintro rfl
      rw [one_mul] at zw
      omega
    omega
  have ag := sizes odds.1 bl ab
  have bg := sizes odds.2 al ((Nat.mul_comm b a).trans ab)
  have eq' : U^(a*b)+V^(a*b)=C^r := by rwa [ab]
  have s := two_prime_inner_index up vp co odds.1 odds.2 ag bg rg eq' small
  have t := two_prime_inner_index up vp co odds.2 odds.1 bg ag rg
    (by simpa [Nat.mul_comm b a] using eq') small
  obtain ⟨rfl,inputs⟩ := s
  obtain ⟨rfl,_⟩ := t
  have eq513 : 513=C^r := by
    rcases inputs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at eq' <;> exact eq'
  apply high_power_excludes_simple_prime (p:=19) eq513 rg
  rw [show 513=27*19 by decide,Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬19∣27),
    (show Nat.Prime 19 by decide).factorization_self]

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem tower_growth {x y n : ℕ} (hxy : x ≤ y) (hy : 3 ≤ y) (hn : 3 ≤ n) :
    (x+y)*n < x^n+y^n := by
  have grow : 2*y*n < y^n := by
    induction n, hn using Nat.le_induction with
    | base => nlinarith [Nat.pow_le_pow_left hy 2]
    | succ n h ih =>
      rw [pow_succ]
      have hle : 2*y*(n+1) ≤ 2*y*n*2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*y) (show n+1 ≤ n*2 by omega)
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)).trans_le
        (Nat.mul_le_mul_left _ (show 2 ≤ y by omega)))
  have le := Nat.mul_le_mul_right n (show x+y ≤ 2*y by omega)
  omega

/-- Each successive odd index at least three adds a previously absent prime. -/
theorem odd_tower_support_lower_bound {x y : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (large : 3≤x ∨ 3≤y) (F : List ℕ)
    (indices : ∀p∈F, Odd p ∧ 3≤p) :
    (x+y).primeFactors.card + F.length ≤ (x^F.prod+y^F.prod).primeFactors.card := by
  induction F generalizing x y with
  | nil => simp
  | cons p F ih =>
    obtain ⟨op,pg⟩:=indices p (.head _)
    have growth : (x+y)*p < x^p+y^p := by
      rcases le_total x y with xy|yx
      · exact tower_growth xy (by omega) pg
      · simpa [add_comm] using tower_growth yx (by omega) pg
    have step := Finset.card_lt_card (odd_layer_support_strict xp yp co op growth)
    have lift {w : ℕ} (hw : 3≤w) : 3≤w^p := by
      calc 3 ≤ w^1 := by simpa
           _ ≤ w^p := Nat.pow_le_pow_right (by omega) (by omega)
    have rest := ih (pow_pos xp p) (pow_pos yp p) ((co.pow_left p).pow_right p)
      (large.imp (@lift x) (@lift y)) (fun q hq => indices q (.tail _ hq))
    simp only [List.prod_cons,pow_mul,List.length_cons]
    omega

/-- Ω(d) counts prime factors with multiplicity. -/
theorem odd_index_support_lower_bound {x y d : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (large : 3≤x ∨ 3≤y) (od : Odd d) :
    (x+y).primeFactors.card + d.primeFactorsList.length ≤ (x^d+y^d).primeFactors.card := by
  have indices (p : ℕ) (hp : p∈d.primeFactorsList) : Odd p ∧ 3≤p := by
    have pp:=Nat.prime_of_mem_primeFactorsList hp
    have pd:=Nat.dvd_of_mem_primeFactorsList hp
    have ne : p≠2 := by rintro rfl; exact od.not_two_dvd_nat pd
    exact ⟨pp.odd_of_ne_two ne,by have := pp.two_le; omega⟩
  simpa [Nat.prod_primeFactorsList od.pos.ne'] using
    odd_tower_support_lower_bound xp yp co large d.primeFactorsList indices

private theorem tower_power_dvd {N C r : ℕ} (eq : N=C^r) (p : ℕ) :
    r∣N.factorization p := by
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right r _

private theorem binary_ternary_tower_impossible {C r : ℕ} (rg : 3≤r) (k : ℕ) :
    1+2^(3^k) ≠ C^r := by
  intro eq
  have no (s : ℕ) (pos : 0<s) (small : s<r) (dv : r∣s) : False := by
    have := Nat.le_of_dvd pos dv
    omega
  cases k with
  | zero =>
    have ord := tower_power_dvd eq 3
    change r∣(3:ℕ).factorization 3 at ord
    rw [Nat.prime_three.factorization_self] at ord
    exact no 1 (by decide) (by omega) ord
  | succ k =>
    cases k with
    | zero =>
      have ord := tower_power_dvd eq 3
      change r∣((3:ℕ)^2).factorization 3 at ord
      rw [Nat.prime_three.factorization_pow,Finsupp.single_eq_same] at ord
      exact no 2 (by decide) (by omega) ord
    | succ k =>
      have p19 : Nat.Prime 19 := by decide
      have v19 : (1+512 : ℕ).factorization 19 = 1 := by
        rw [show (1+512:ℕ)=27*19 by decide,Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬19∣27),
          p19.factorization_self]
      have clean : ¬19∣3^k := fun h => (by decide : ¬19∣3) (p19.dvd_of_dvd_pow h)
      have val := odd_linear_multiplicity (U:=1) (V:=512) (by decide) (by simp)
        ((by decide : Odd 3).pow (n:=k)) p19 (by decide)
      rw [v19,Nat.factorization_eq_zero_of_not_dvd clean,add_zero,one_pow] at val
      have ex : 3^(k+1+1) = 9*3^k := by rw [pow_succ,pow_succ]; ring
      rw [ex,pow_mul] at eq
      have ord := tower_power_dvd eq 19
      change r∣(1+512^(3^k)).factorization 19 at ord
      exact no 1 (by decide) (by omega) (val ▸ ord)

private theorem binary_has_large_index {d C r : ℕ} (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : 1+2^d=C^r) : ∃p, p.Prime ∧ p∣d ∧ 5≤p := by
  by_contra! h
  have unique {p : ℕ} (pp : p.Prime) (pd : p∣d) : p=3 := by
    have low := h p pp pd
    have evenFree : p≠2 := by rintro rfl; exact od.not_two_dvd_nat pd
    have four : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pp
    have := pp.two_le
    omega
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (by omega : d≠1)
  have p3 := unique pp pd
  have sing : d.primeFactors={3} := by
    ext q
    simp only [Finset.mem_singleton]
    exact ⟨fun m => unique (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m),
      fun e => e ▸ p3 ▸ pp.mem_primeFactors pd od.pos.ne'⟩
  have tern := Nat.prod_primeFactors_pow_factorization od.pos.ne'
  rw [sing,Finset.prod_singleton] at tern
  exact binary_ternary_tower_impossible rg (d.factorization 3) (tern ▸ eq)

private theorem binary_index_support {d C r : ℕ} (od : Odd d) (dg : 3≤d) (rg : 3≤r)
    (eq : 1+2^d=C^r) :
    (1+2:ℕ).primeFactors.card+d.primeFactorsList.length≤C.primeFactors.card := by
  obtain ⟨p,pp,⟨k,dk⟩,pl⟩:=binary_has_large_index od dg rg eq
  have odds := Nat.odd_mul.mp (dk ▸ od : Odd (p*k))
  have bg {i : ℕ} (gi : 4 ≤ i) : 3*i < 2^i := by
    induction i, gi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have growth : (1+2)*p < 1^p+2^p := by
    have := bg (i:=p) (by omega)
    simp only [one_pow]
    omega
  have step := Finset.card_lt_card <| odd_layer_support_strict (by decide : 0<1)
    (by decide : 0<2) (by simp) odds.1 growth
  have big : 3≤2^p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤p by omega)
    omega
  have rest := odd_index_support_lower_bound (by decide : 0<1) (pow_pos (by decide : 0<2) p)
    (by simp) (Or.inr big) odds.2
  have counts := (Nat.perm_primeFactorsList_mul pp.ne_zero odds.2.pos.ne').length_eq
  rw [Nat.primeFactorsList_prime pp,List.length_append,List.length_singleton] at counts
  rw [one_pow] at step
  rw [one_pow,←pow_mul,←dk,eq,Nat.primeFactors_pow C (by omega)] at rest
  rw [dk]
  omega

/-- In a primitive perfect power, every odd common-index factor counted
with multiplicity requires its own additional distinct output prime. -/
theorem perfect_power_odd_index_support {x y C d r : ℕ} (xp : 0<x) (yp : 0<y)
    (co : x.Coprime y) (od : Odd d) (dg : 3≤d) (rg : 3≤r) (eq : x^d+y^d=C^r) :
    (x+y).primeFactors.card + d.primeFactorsList.length ≤ C.primeFactors.card := by
  by_cases big : 3≤x ∨ 3≤y
  · have b := odd_index_support_lower_bound xp yp co big od
    rwa [eq,Nat.primeFactors_pow C (by omega)] at b
  · push Not at big
    rcases (show x=1 ∨ x=2 by omega) with rfl|rfl <;>
      rcases (show y=1 ∨ y=2 by omega) with rfl|rfl
    · have ord := tower_power_dvd (show 2=C^r by simpa using eq) 2
      rw [Nat.prime_two.factorization_self] at ord
      have := Nat.le_of_dvd (by decide : 0<1) ord
      omega
    · exact binary_index_support od dg rg (by simpa using eq)
    · exact binary_index_support od dg rg (by simpa [add_comm] using eq)
    · simp at co

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- With exactly two prime divisors of the output, one supplies the linear
factor and the other supplies the cyclotomic factor, up to their common
divisor with the index. The latter prime is 1 modulo twice the index. -/
theorem two_prime_odd_layer {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d + V^d = C^r) (card : C.primeFactors.card = 2) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < a ∧ 0 < b ∧ C = p^a * q^b ∧
      (U+V) * (U+V).gcd d = p^(r*a) ∧
      (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) ∧ 2*d ∣ q-1 := by
  have cp : 0 < C := by
    by_contra! hz
    have z : C = 0 := by omega
    simp [z] at card
  obtain ⟨q, qq, qc, qn⟩ := OMA.R_BealConjecture_beal_conjecture_R3.exists_new_prime up vp co od dg (by omega) eq
  obtain ⟨p, pp, pl⟩ := Nat.exists_prime_and_dvd (show U+V ≠ 1 by omega)
  have lifts {s : ℕ} (sp : s.Prime) (sl : s ∣ U+V) : s ∣ C :=
    sp.dvd_of_dvd_pow (eq ▸ sl.trans (od.nat_add_dvd_pow_add_pow U V) : s ∣ C^r)
  have pc := lifts pp pl
  have pq : p ≠ q := fun h => qn (h ▸ pl)
  have pc' := pp.mem_primeFactors pc cp.ne'
  have qc' := qq.mem_primeFactors qc cp.ne'
  have sc : C.primeFactors = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro s hs
      rcases Finset.mem_insert.mp hs with h | h
      · simpa [h] using pc'
      · simpa [Finset.mem_singleton.mp h] using qc'
    · simp [pq, card]
  have sl : (U+V).primeFactors = {p} := by
    ext s
    constructor
    · intro hs
      have sp := Nat.prime_of_mem_primeFactors hs
      have sd := Nat.dvd_of_mem_primeFactors hs
      have sm := sp.mem_primeFactors (lifts sp sd) cp.ne'
      rw [sc, Finset.mem_insert, Finset.mem_singleton] at sm
      rcases sm with rfl | rfl
      · simp
      · exact (qn sd).elim
    · intro hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact pp.mem_primeFactors pl (by omega)
  let a := C.factorization p
  let b := C.factorization q
  have ap : 0 < a := (pp.dvd_iff_one_le_factorization cp.ne').mp pc
  have bp : 0 < b := (qq.dvd_iff_one_le_factorization cp.ne').mp qc
  have facC : C = p^a * q^b := by
    simpa [sc, pq, a, b] using Nat.prod_primeFactors_pow_factorization cp.ne'
  have mark : primePart (U+V).primeFactors d = (U+V).gcd d := by
    by_cases e : p = d
    · subst d
      simp [primePart, sl, pp.factorization_self, Nat.gcd_eq_right pl]
    · have npd : ¬ p ∣ d := fun h => e ((Nat.prime_dvd_prime_iff_eq pp dp).mp h)
      have ndl : ¬ d ∣ U+V := by
        intro h
        have hh := dp.mem_primeFactors h (show U+V ≠ 0 by omega)
        rw [sl] at hh
        exact e (Finset.mem_singleton.mp hh).symm
      have gg := (dp.coprime_iff_not_dvd.mpr ndl).symm.gcd_eq_one
      simp [primePart, sl, gg, Nat.factorization_eq_zero_of_not_dvd npd]
  have root : primePart (U+V).primeFactors C = p^a := by simp [primePart, sl, a]
  have lw := (odd_linear_twisted_power up co od cp eq).1
  rw [mark, root, ← pow_mul, mul_comm a r] at lw
  have prodEq : U^d+V^d = (U+V) * ((U+V).gcd d * q^(r*b)) := calc
    _ = C^r := eq
    _ = p^(r*a) * q^(r*b) := by
      nth_rw 1 [facC]
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a r, mul_comm b r]
    _ = _ := by rw [← lw, mul_assoc]
  have qu : (U^d+V^d)/(U+V) = (U+V).gcd d * q^(r*b) := by
    rw [prodEq, Nat.mul_div_cancel_left _ (show 0 < U+V by omega)]
  have qsum : q ∣ U^d+V^d := eq.symm ▸ (dvd_pow qc (by omega : r ≠ 0))
  have qm := OMA.R_BealConjecture_beal_conjecture_R3.new_prime_congruence (k := 0) dp od qq co
    (by simpa using qsum) (by simpa using qn)
  exact ⟨p, q, a, b, pp, qq, pq, ap, bp, facC, lw, qu, by simpa using qm⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem binomial_three_terms (x y : ℤ) (n : ℕ) :
    ∃ t : ℤ, (x+y)^(n+2) = x^(n+2) + (n+2 : ℕ)*x^(n+1)*y +
      ((n+2).choose 2 : ℕ)*x^n*y^2 + y^3*t := by
  induction n with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(x+y)*t + ((n+2).choose 2 : ℕ)*x^n, ?_⟩
    rw [show n+1+2 = (n+2)+1 by omega, pow_succ (x+y), ht, Nat.choose_succ_succ (n+2) 1,
      Nat.choose_one_right]
    push_cast
    ring

/-- In a ramified odd-prime cyclotomic factor the residual factor equals
the Fermat power of either summand modulo the entire linear factor. -/
theorem ramified_cofactor_residue {U V d t : ℕ} (lp : 0 < U+V) (dp : d.Prime)
    (od : Odd d) (dg : 3 ≤ d) (dl : d ∣ U+V)
    (fac : U^d+V^d = (U+V)*(d*t)) : U^(d-1) ≡ t [MOD U+V] := by
  let L : ℤ := (U:ℤ) + V
  let x : ℤ := -(U:ℤ)
  have ln : L ≠ 0 := by dsimp [L]; exact_mod_cast lp.ne'
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast dp.ne_zero
  obtain ⟨k, hk⟩ := dp.dvd_choose_self (k:=2) (by decide) (by omega)
  have ck : ((d.choose 2 : ℕ):ℤ) = (d:ℤ)*k := by exact_mod_cast hk
  obtain ⟨w, hw⟩ := dl
  have wl : L=(d:ℤ)*w := by dsimp [L]; exact_mod_cast hw
  have f : (U:ℤ)^d+(V:ℤ)^d = L*((d:ℤ)*t) := by dsimp [L]; exact_mod_cast fac
  have first : x^d = -(U:ℤ)^d := od.neg_pow _
  have ee : Even (d-1) := by obtain ⟨i,hi⟩ := od; exact ⟨i,by omega⟩
  have second : x^(d-1) = (U:ℤ)^(d-1) := ee.neg_pow _
  obtain ⟨z, hz⟩ := binomial_three_terms x L (d-2)
  rw [show d-2+2=d by omega, show d-2+1=d-1 by omega,
    show x+L=(V:ℤ) by dsimp [x,L]; ring, first, second] at hz
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  change L ∣ (t:ℤ) - (U:ℤ)^(d-1)
  refine ⟨(k:ℤ)*x^(d-2) + w*z, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ln dn)
  calc
    (L*(d:ℤ))*((t:ℤ)-(U:ℤ)^(d-1)) =
        ((d.choose 2 : ℕ):ℤ)*x^(d-2)*L^2 + L^3*z := by linear_combination hz - f
    _ = (L*(d:ℤ))*(L*((k:ℤ)*x^(d-2)+w*z)) := by
        rw [ck]
        linear_combination L^2*z*wl

/-- At the ramified prime, both summands satisfy the same Fermat congruence
up to the lesser of the linear precision and the exact order of the
complementary prime power minus one. -/
theorem two_prime_ramified_precision {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      U^(d-1) ≡ q^(r*b) [MOD U+V] ∧ V^(d-1) ≡ q^(r*b) [MOD U+V] ∧
      (∀ k : ℕ, k ≤ r*a-1 → k ≤ padicValNat d (q-1) + padicValNat d (r*b) →
        U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k]) ∧
      ((d ∣ r*b ∨ d^2 ∣ q-1) →
        U^(d-1) ≡ 1 [MOD d^2] ∧ V^(d-1) ≡ 1 [MOD d^2]) := by
  obtain ⟨p,q,a,b,pp,qq,pq,ap,bp,cf,lw,qu,qm⟩ :=
    two_prime_odd_layer up vp co dp od dg rg eq card
  rw [Nat.gcd_eq_right dl] at lw qu
  have dd : d ∣ p^(r*a) := lw ▸ dvd_mul_left _ _
  have pd := (Nat.prime_dvd_prime_iff_eq dp pp).mp (dp.dvd_of_dvd_pow dd)
  subst p
  have ra : 3 ≤ r*a := (by simpa using Nat.mul_le_mul_left r ap : r ≤ r*a) |> rg.trans
  have rb : 0 < r*b := Nat.mul_pos (by omega) bp
  have lf : U+V = d^(r*a-1) := by
    apply Nat.eq_of_mul_eq_mul_right dp.pos
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r*a)]
  have fac : U^d+V^d = (U+V)*(d*q^(r*b)) := by
    rw [← qu, mul_comm (U+V), Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow _ _)]
  have ru := ramified_cofactor_residue (by omega : 0 < U+V) dp od dg dl fac
  have rv : V^(d-1) ≡ q^(r*b) [MOD U+V] := by
    simpa only [add_comm V U] using ramified_cofactor_residue
      (by omega : 0 < V+U) dp od dg (by simpa only [add_comm V U] using dl)
      (by simpa only [add_comm V U, add_comm (V^d) (U^d)] using fac)
  have dq : d ∣ q-1 := (dvd_mul_left d 2).trans qm
  have qg := qq.one_lt
  have dne : ¬ d ∣ q := fun dv => pq ((Nat.prime_dvd_prime_iff_eq dp qq).mp dv)
  let : Fact d.Prime := ⟨dp⟩
  have lte : padicValNat d (q^(r*b)-1) = padicValNat d (q-1) + padicValNat d (r*b) := by
    simpa only [one_pow] using padicValNat.pow_sub_pow od qg dq dne rb.ne'
  have qp : 1 < q^(r*b) := one_lt_pow₀ qg rb.ne'
  have prec (k : ℕ) (kl : k ≤ r*a-1) (kv : k ≤ padicValNat d (q-1) + padicValNat d (r*b)) :
      U^(d-1) ≡ 1 [MOD d^k] ∧ V^(d-1) ≡ 1 [MOD d^k] := by
    have dv : d^k ∣ U+V := lf ▸ pow_dvd_pow d kl
    have ev : d^k ∣ q^(r*b)-1 :=
      (padicValNat_dvd_iff_le (by omega : q^(r*b)-1 ≠ 0)).mpr (lte ▸ kv)
    have mo : q^(r*b) ≡ 1 [MOD d^k] := ((Nat.modEq_iff_dvd' qp.le).mpr ev).symm
    exact ⟨(ru.of_dvd dv).trans mo,(rv.of_dvd dv).trans mo⟩
  refine ⟨q,a,b,qq,pq,ap,bp,cf,lf,qm,ru,rv,prec,?_⟩
  intro hh
  apply prec 2 (by omega)
  have nn : q-1 ≠ 0 := by omega
  have q1 : 1 ≤ padicValNat d (q-1) :=
    (padicValNat_dvd_iff_le nn).mp (by simpa using dq : d^1 ∣ q-1)
  rcases hh with dr | dd2
  · have b1 := (padicValNat_dvd_iff_le rb.ne').mp (by simpa using dr : d^1 ∣ r*b)
    omega
  · have q2 := (padicValNat_dvd_iff_le nn).mp dd2
    omega

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1.H1 := by
  intro U V C d k up vp co od dg kg eq
  refine ⟨BealLayers.LocalGlobal.perfect_power_odd_index_support up vp co od dg kg eq,?_⟩
  intro dp card dl
  exact BealLayers.LocalGlobal.two_prime_ramified_precision up vp co dp od dg kg eq card dl
