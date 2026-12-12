import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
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

private theorem unit_factor_of_three_power {A n : ℕ} (dv : A ∣ 3^n)
    (nd : ¬3 ∣ A) : A=1 := by
  obtain ⟨k,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dv
  by_cases kz : k=0
  · simpa [kz] using eq
  · exact (nd (eq ▸ dvd_pow_self 3 kz)).elim

private theorem cubic_ramified_ordered {U V t W : ℕ} (up : 0 < U) (uv : U ≤ V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) :
    U^3+V^3 ≠ 3*(U+V)*W^2 := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le uv
  let K := 3^(t-1)
  have lk : U+(U+D)=3*K := by
    rw [lf, show 3*K=3^((t-1)+1) by dsimp [K]; rw [pow_succ']]
    congr 1
    omega
  have kg : 3 ≤ K := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 3)
      (by omega : 1 ≤ t-1))
  have nD : ¬3 ∣ D := by
    intro hd
    have s2 : 3 ∣ 2*U := by
      have hsum : 3 ∣ U+(U+D) := ⟨K,lk⟩
      obtain ⟨s,hs⟩ := hsum
      obtain ⟨v,hv⟩ := hd
      omega
    have du := (Nat.prime_three.dvd_mul.mp s2).resolve_left (by decide : ¬3 ∣ 2)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) du (dvd_add du hd)) co
  intro eq
  have quad : U^2+(U+D)^2=U*(U+D)+3*W^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < U+(U+D) by omega)
    nlinarith only [eq]
  have sep : (2*W)^2=D^2+3*K^2 := by
    have sq := congrArg (fun n : ℕ => n^2) lk
    change (U+(U+D))^2=(3*K)^2 at sq
    nlinarith only [sq,quad]
  have dw : D < 2*W := by
    by_contra! le
    have bound := Nat.pow_le_pow_left le 2
    have pos : 0<K^2 := pow_pos (by omega) _
    omega
  let A := 2*W-D
  have ar : A+D=2*W := Nat.sub_add_cancel dw.le
  have fa : A*(2*W+D) = 3*K^2 := by
    have h := congrArg (fun x : ℕ => x*(2*W+D)) ar
    change (A+D)*(2*W+D)=(2*W)*(2*W+D) at h
    nlinarith only [h,sep]
  have pp : A*(2*W+D) = 3^((t-1)*2+1) := by
    rw [fa, pow_succ' 3 ((t-1)*2), pow_mul]
  have fa1 : A=1 := by
    by_cases ha : 3 ∣ A
    · have nb : ¬3 ∣ 2*W+D := by
        intro hb
        have h2 : 3 ∣ 2*D := by
          obtain ⟨x,hx⟩ := ha
          obtain ⟨y,hy⟩ := hb
          omega
        exact nD ((Nat.prime_three.dvd_mul.mp h2).resolve_left (by decide))
      have one := unit_factor_of_three_power (pp ▸ dvd_mul_left _ _) nb
      omega
    · exact unit_factor_of_three_power (pp ▸ dvd_mul_right _ _) ha
  rw [fa1, one_mul] at fa
  have gap : 2*D+1=3*K^2 := by omega
  have growth := Nat.mul_le_mul_right K kg
  nlinarith only [growth, gap, lk, up, kg]

/-- A primitive positive cubic sum with linear factor 3^t, t at least two,
has a cyclotomic quotient that cannot be three times a square. -/
theorem cubic_ramified_no_square {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t) :
    U^3+V^3 ≠ 3*(U+V)*W^2 := by
  rcases le_total U V with h | h
  · exact cubic_ramified_ordered up h co tg lf
  · simpa only [add_comm V U, add_comm (V^3) (U^3)] using
      cubic_ramified_ordered (W:=W) vp h co.symm tg (by simpa only [add_comm V U] using lf)

/-- The only positive primitive square case on the entire 3-power line is
the unordered pair 1, 2 at its first level. -/
theorem cubic_ramified_square_iff {U V t W : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (lf : U+V=3^t) :
    U^3+V^3=3*(U+V)*W^2 ↔ t=1 ∧ W=1 ∧
      ((U=1 ∧ V=2) ∨ (U=2 ∧ V=1)) := by
  constructor
  · intro eq
    have small : t < 2 := by
      by_contra! large
      exact cubic_ramified_no_square up vp co large lf eq
    have first : t=1 := by
      by_contra h
      have zero : t=0 := by omega
      simp [zero] at lf
      omega
    have three : U+V=3 := by simpa [first] using lf
    have pair : (U=1 ∧ V=2) ∨ (U=2 ∧ V=1) := by omega
    refine ⟨first,?_,pair⟩
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at eq <;> nlinarith
  · rintro ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> decide

/-- The residual exponent in any ramified cubic factorization of this
type is odd. This also applies when the complementary base is composite. -/
theorem cubic_ramified_odd_product {U V t q r b : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (tg : 2 ≤ t) (lf : U+V=3^t)
    (eq : U^3+V^3=3*(U+V)*q^(r*b)) : Odd r ∧ Odd b := by
  apply Nat.odd_mul.mp
  by_contra ne
  obtain ⟨w,hw⟩ := Nat.not_odd_iff_even.mp ne
  apply cubic_ramified_no_square (W:=q^w) up vp co tg lf
  simpa only [hw, pow_add, pow_two] using eq

/-- If 3 divides the linear factor of a primitive cubic sum supported on
two output primes, the output exponent and complementary prime exponent
are both odd. -/
theorem two_prime_cubic_ramified_odd {U V C r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (rg : 3 ≤ r) (eq : U^3+V^3=C^r)
    (card : C.primeFactors.card=2) (dl : 3 ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ 3≠q ∧ 0<a ∧ 0<b ∧ C=3^a*q^b ∧
      U+V=3^(r*a-1) ∧ 6 ∣ q-1 ∧ Odd r ∧ Odd b := by
  obtain ⟨p,q,a,b,pp,qq,pq,ap,bp,cf,lw,qu,qm⟩ := two_prime_odd_layer
    up vp co Nat.prime_three (by decide : Odd 3) (by decide) rg eq card
  rw [Nat.gcd_eq_right dl] at lw qu
  have dd : 3 ∣ p^(r*a) := lw ▸ dvd_mul_left _ _
  have pd := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow dd)
  subst p
  have ra : 3 ≤ r*a := rg.trans (by simpa using Nat.mul_le_mul_left r ap)
  have lf : U+V=3^(r*a-1) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0<3)
    rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r*a)]
  have fac : U^3+V^3=3*(U+V)*q^(r*b) := by
    calc
      _ = ((U^3+V^3)/(U+V))*(U+V) :=
        (Nat.div_mul_cancel ((by decide : Odd 3).nat_add_dvd_pow_add_pow _ _)).symm
      _ = _ := by rw [qu]; ring
  exact ⟨q,a,b,qq,pq,ap,bp,cf,lf,qm,cubic_ramified_odd_product up vp co (by omega) lf fac⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

theorem linear_order_bound {U V C r d p : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (hp : p.Prime) (pl : p ∣ U+V) (eq : U^d+V^d=C^r) :
    r ∣ (U+V).factorization p + d.factorization p ∧
    r ≤ (U+V).factorization p + d.factorization p := by
  have e := odd_linear_multiplicity up co od hp pl
  rw [eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
  have div : r ∣ (U+V).factorization p + d.factorization p := ⟨_, e.symm⟩
  exact ⟨div,Nat.le_of_dvd (Nat.add_pos_left (hp.factorization_pos_of_dvd (by positivity) pl) _) div⟩

/-- The rth power of the squarefree kernel of the linear factor divides the
linear factor times the common odd index. -/
theorem linear_radical_power_dvd {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (eq : U^d+V^d=C^r) :
    (∏ p ∈ (U+V).primeFactors, p)^r ∣ (U+V)*d := by
  obtain ⟨tw,ed,_⟩ := odd_linear_twisted_power up co od cp eq
  have incl : (∏ p ∈ (U+V).primeFactors,p) ∣ primePart (U+V).primeFactors C := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p pp
    have prime := Nat.prime_of_mem_primeFactors pp
    have pl := Nat.dvd_of_mem_primeFactors pp
    have pc : p ∣ C := prime.dvd_of_dvd_pow (eq ▸ pl.trans (od.nat_add_dvd_pow_add_pow U V))
    exact dvd_pow_self _ (prime.factorization_pos_of_dvd cp.ne' pc).ne'
  have stretch := pow_dvd_pow_of_dvd incl r
  rw [← tw] at stretch
  exact stretch.trans (Nat.mul_dvd_mul_left _ ed)

theorem squarefree_linear_power_dvd_index {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (cp : 0 < C) (rp : 0 < r) (eq : U^d+V^d=C^r)
    (sf : Squarefree (U+V)) : (U+V)^(r-1) ∣ d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
  have h := linear_radical_power_dvd up co od cp eq
  rw [Nat.prod_primeFactors_of_squarefree sf, pow_succ'] at h
  exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<U+V) h

theorem squarefree_index_forces_repeated_linear_prime {U V C r d : ℕ} (up : 0 < U)
    (vp : 0 < V) (co : U.Coprime V) (od : Odd d) (ds : Squarefree d) (rg : 3 ≤ r)
    (eq : U^d+V^d=C^r) : ¬Squarefree (U+V) := by
  intro sf
  obtain ⟨p,hp,pl⟩ := Nat.exists_prime_and_dvd (show U+V≠1 by omega)
  have b := (linear_order_bound up co od hp pl eq).2
  rw [Nat.factorization_eq_one_of_squarefree sf hp pl] at b
  have lim := ds.natFactorization_le_one p
  omega

/-- Applies to a mixed signature as soon as the two input exponents have any
odd squarefree common divisor. -/
theorem mixed_squarefree_linear_impossible {A B i j C r d : ℕ} (ap : 0 < A) (bp : 0 < B)
    (co : A.Coprime B) (di : d ∣ i) (dj : d ∣ j) (od : Odd d) (ds : Squarefree d)
    (rg : 3 ≤ r) (eq : A^i+B^j=C^r) : ¬Squarefree (A^(i/d)+B^(j/d)) := by
  exact squarefree_index_forces_repeated_linear_prime (pow_pos ap _) (pow_pos bp _)
    ((co.pow_left _).pow_right _) od ds rg
    (by rwa [← pow_mul, ← pow_mul, Nat.div_mul_cancel di, Nat.div_mul_cancel dj])

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

theorem squarefree_index_linear_orders {U V C r d : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (ds : Squarefree d) (eq : U^d+V^d=C^r) :
    (∀ p ∈ (U+V).primeFactors, p^(r-1) ∣ U+V ∧ (¬p ∣ d → p^r ∣ U+V)) ∧
    (∏ p ∈ (U+V).primeFactors, p)^(r-1) ∣ U+V := by
  have line (p : ℕ) (hp : p ∈ (U+V).primeFactors) :
      r-1 ≤ (U+V).factorization p ∧ (¬p ∣ d → r ≤ (U+V).factorization p) := by
    have hi := (linear_order_bound up co od (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) eq).2
    have lim := ds.natFactorization_le_one p
    exact ⟨by omega, fun nd => by simpa [Nat.factorization_eq_zero_of_not_dvd nd] using hi⟩
  constructor
  · intro p hp
    have iff (k : ℕ) := (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (k := k) (show U+V≠0 by positivity)
    exact ⟨(iff _).mpr (line p hp).1, fun nd => (iff _).mpr ((line p hp).2 nd)⟩
  · calc
      _ = ∏ p ∈ (U+V).primeFactors, p^(r-1) := (Finset.prod_pow ..).symm
      _ ∣ ∏ p ∈ (U+V).primeFactors, p^(U+V).factorization p :=
        Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ (line p hp).1
      _ = _ := (Nat.prod_primeFactors_pow_factorization (by positivity)).symm

private theorem primePart_inter (S : Finset ℕ) (n : ℕ) :
    primePart S n = ∏ p ∈ n.primeFactors ∩ S, p^n.factorization p := by
  unfold primePart
  symm
  apply Finset.prod_subset Finset.inter_subset_right
  intro p ps pn
  have no : p ∉ n.primeFactors := fun z => pn (Finset.mem_inter.mpr ⟨z,ps⟩)
  have zero : n.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using no)
  simp [zero]

private theorem primePart_squarefree {L d : ℕ} (lp : 0 < L) (ds : Squarefree d) :
    primePart L.primeFactors d = L.gcd d := by
  have gs := ds.squarefree_of_dvd (Nat.gcd_dvd_right L d)
  rw [primePart_inter, ← Nat.prod_primeFactors_of_squarefree gs, Nat.primeFactors_gcd lp.ne' ds.ne_zero,
      Finset.inter_comm L.primeFactors]
  apply Finset.prod_congr rfl
  intro p hp
  have pd := (Finset.mem_inter.mp hp).1
  rw [Nat.factorization_eq_one_of_squarefree ds (Nat.prime_of_mem_primeFactors pd) (Nat.dvd_of_mem_primeFactors pd), pow_one]

private theorem primePart_split {L C : ℕ} (lp : 0 < L) (cp : 0 < C) :
    ∃ t : ℕ, C=primePart L.primeFactors C*t ∧ L.Coprime t := by
  let S := C.primeFactors \ L.primeFactors
  refine ⟨∏ p ∈ S, p^C.factorization p,?_,?_⟩
  · rw [primePart_inter,Finset.prod_inter_mul_prod_sdiff]
    exact Nat.prod_primeFactors_pow_factorization cp.ne'
  · apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨pc,pl⟩ := Finset.mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primeFactors pc
    exact (prime.coprime_iff_not_dvd.mpr (fun dv => pl (prime.mem_primeFactors dv lp.ne'))).symm.pow_right _

/-- The full split at a squarefree odd index. Writing L=U+V and g=gcd(L,d),
the complementary quotient is g times an rth power coprime to L. -/
theorem squarefree_index_exact_split {U V d C r : ℕ} (up : 0 < U) (co : U.Coprime V)
    (od : Odd d) (ds : Squarefree d) (cp : 0 < C) (rp : 0 < r) (eq : U^d+V^d=C^r) :
    let L := U+V
    let g := L.gcd d
    ∃ w t : ℕ, L=g^(r-1)*w^r ∧ U^d+V^d=L*(g*t^r) ∧ C=g*w*t ∧ L.Coprime t := by
  let L := U+V
  let g := L.gcd d
  let R := primePart L.primeFactors C
  have lp : 0<L := by dsimp [L]; positivity
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ lp
  have gs : Squarefree g := ds.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
  have lw : L*g=R^r := by
    simpa only [L,g,R,primePart_squarefree lp ds] using (odd_linear_twisted_power up co od cp eq).1
  obtain ⟨t,ct,sep⟩ := primePart_split lp cp
  have gr : g ∣ R := (gs.dvd_pow_iff_dvd rp.ne').mp (lw ▸ dvd_mul_left _ _)
  obtain ⟨w,hw⟩ := gr
  refine ⟨w,t,?_,?_,?_,sep⟩
  · apply Nat.eq_of_mul_eq_mul_left gp
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
    change g*L=g*(g^n*w^(n+1))
    rw [mul_comm g L, lw, hw, mul_pow, pow_succ' g, mul_assoc]
  · calc
      _ = (R*t)^r := by rw [eq,← ct]
      _ = L*(g*t^r) := by rw [mul_pow,← lw,mul_assoc]
  · change C = g*w*t
    exact ct.trans (congrArg (·*t) hw)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- The odd cofactor evaluated modulo any divisor of the linear factor. -/
theorem odd_cofactor_linear_residue {X Y d m : ℕ} (lp : 0<X+Y) (od : Odd d)
    (ml : m∣X+Y) : (X^d+Y^d)/(X+Y) ≡ d*X^(d-1) [MOD m] := by
  let Q := (X^d+Y^d)/(X+Y)
  have geom := geom_sum₂_mul (X:ℤ) (-(Y:ℤ)) d
  rw [od.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at geom
  have fac : Q*(X+Y)=X^d+Y^d := Nat.div_mul_cancel (od.nat_add_dvd_pow_add_pow _ _)
  have polynomial : (Q:ℤ) = ∑ i ∈ Finset.range d, (X:ℤ)^i*(-(Y:ℤ))^(d-1-i) := by
    apply mul_right_cancel₀ (show (X:ℤ)+Y≠0 by exact_mod_cast lp.ne')
    rw [geom]
    exact_mod_cast fac
  have image := congrArg (Int.castRingHom (ZMod m)) polynomial
  rw [RingHom.map_geom_sum₂] at image
  simp only [map_neg,map_natCast] at image
  have lin := (ZMod.natCast_eq_zero_iff _ _).mpr ml
  rw [Nat.cast_add] at lin
  have same : -(Y:ZMod m)=(X:ZMod m) := by linear_combination -lin
  rw [same,geom_sum₂_self] at image
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_mul,Nat.cast_pow] using image

private theorem odd_square_dyadic {x : ℕ} (ox : Odd x) : x^2 ≡ 1 [MOD 8] := by
  obtain ⟨k,rfl⟩:=ox
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact (by decide : ∀ t : ZMod 8, (2*t+1)^2=1) _

/-- The entire cofactor is the odd index modulo eight at a primitive dyadic linear factor. -/
theorem dyadic_odd_cofactor {X Y d : ℕ} (xp : 0<X) (co : X.Coprime Y) (od : Odd d)
    (dy : 8∣X+Y) : (X^d+Y^d)/(X+Y) ≡ d [MOD 8] := by
  have ox : Odd X := by
    apply Nat.not_even_iff_odd.mp
    intro hx
    have tx := even_iff_two_dvd.mp hx
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) tx
      ((Nat.dvd_add_right tx).mp ((by decide : 2∣8).trans dy))) co
  have sq := odd_square_dyadic ox
  obtain ⟨k,hk⟩:=od
  have ev : d-1=2*k := by omega
  have unity : X^(d-1) ≡ 1 [MOD 8] := by simpa [ev,pow_mul] using sq.pow k
  exact (odd_cofactor_linear_residue (by omega) ⟨k,hk⟩ dy).trans
    (by simpa only [mul_one] using unity.mul_left d)

private theorem odd_square_residue_one {u d : ℕ} (od : Odd d) (sq : u^2 ≡ d [MOD 8]) :
    d ≡ 1 [MOD 8] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hit := (ZMod.natCast_eq_natCast_iff _ _ _).mpr sq
  obtain ⟨k,hk⟩:=od
  rw [hk] at hit ⊢
  push_cast at hit ⊢
  exact (by decide : ∀ t k : ZMod 8, t^2=2*k+1 → 2*k+1=1) _ _ hit

/-- At an unramified prime index, a dyadic linear factor and an even output exponent
force the common index into the residue class one modulo eight. -/
theorem dyadic_even_output_index_one {X Y C d r : ℕ} (xp : 0<X) (yp : 0<Y)
    (co : X.Coprime Y) (dp : d.Prime) (od : Odd d) (dy : 8∣X+Y) (nd : ¬d∣X+Y)
    (er : Even r) (eq : X^d+Y^d=C^r) : d ≡ 1 [MOD 8] := by
  have xn:=pow_pos xp d
  have yn:=pow_pos yp d
  have rp : 0<r := by
    by_contra! h
    have rz : r=0 := by omega
    rw [rz,pow_zero] at eq
    omega
  have cp : 0<C := by
    by_contra! h
    have cz : C=0 := by omega
    rw [cz,zero_pow rp.ne'] at eq
    omega
  obtain ⟨w,t,_,fac,_,_⟩:=squarefree_index_exact_split xp co od dp.squarefree cp rp eq
  have gcd := (dp.coprime_iff_not_dvd.mpr nd).symm.gcd_eq_one
  rw [gcd,one_mul] at fac
  have quotient := dyadic_odd_cofactor xp co od dy
  rw [fac,Nat.mul_div_cancel_left _ (by omega : 0<X+Y)] at quotient
  obtain ⟨k,hk⟩:=er
  rw [show r=k*2 by omega,pow_mul] at quotient
  exact odd_square_residue_one od quotient

theorem dyadic_prime_power_residue {X Y d q e : ℕ} (xp : 0<X) (co : X.Coprime Y)
    (od : Odd d) (dy : 8∣X+Y) (oq : Odd q) (other : ¬ d ≡ 1 [MOD 8])
    (fac : (X^d+Y^d)/(X+Y) = q^e) : Odd e ∧ q ≡ d [MOD 8] := by
  have hit := dyadic_odd_cofactor xp co od dy
  rw [fac] at hit
  have oe : Odd e := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    rw [show e=k*2 by omega,pow_mul] at hit
    exact other (odd_square_residue_one od hit)
  obtain ⟨k,hk⟩ := oe
  refine ⟨⟨k,hk⟩,?_⟩
  have same : q^e ≡ q [MOD 8] := by
    rw [hk,pow_succ,pow_mul]
    simpa using ((odd_square_dyadic oq).pow k).mul_right q
  exact same.symm.trans hit

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  ⟨fun _ _ _ _ up vp co tg lf => BealLayers.LocalGlobal.cubic_ramified_no_square up vp co tg lf,
   fun _ _ _ _ _ up vp co dp od dy nd even eq =>
     BealLayers.LocalGlobal.dyadic_even_output_index_one up vp co dp od dy nd even eq⟩
