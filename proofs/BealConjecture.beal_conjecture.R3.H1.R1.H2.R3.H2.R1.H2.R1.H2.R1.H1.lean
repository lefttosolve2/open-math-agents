import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1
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

namespace BealLayers.LocalGlobal

/-- Read the first base-d digit of a principal unit raised to a power. -/
theorem principal_unit_first_digit {X q d e : ℕ} (xp : 0 < X) (qp : 0 < q)
    (dp : 0 < d) (dq : d ∣ q-1) (h : X ≡ q^e [MOD d^2]) :
    (X-1)/d ≡ e*((q-1)/d) [MOD d] := by
  let s := (q-1)/d
  have ds : d*s = q-1 := Nat.mul_div_cancel' dq
  have qs : q = 1+d*s := by omega
  have expand (n : ℕ) : ∃ z : ℕ, (1+d*s)^n = 1+d*(n*s) + z*d^2 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨z*(1+d*s)+n*s^2, by rw [pow_succ, hz]; ring⟩
  obtain ⟨z,hz⟩ := expand e
  rw [← qs] at hz
  rw [hz] at h
  have h1 : X ≡ 1+d*(e*s) [MOD d^2] := by simpa using h
  have m : X-1 ≡ d*(e*s) [MOD d^2] := by
    apply Nat.ModEq.add_left_cancel' 1
    rwa [show 1+(X-1)=X by omega]
  have dd : d ∣ X-1 := Nat.modEq_zero_iff_dvd.mp
    ((m.of_dvd (dvd_pow_self d (by decide : 2 ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d _)))
  apply Nat.ModEq.mul_left_cancel' dp.ne'
  rw [Nat.mul_div_cancel' dd, ← pow_two]
  exact m

/-- In the ramified two-prime branch, the two Fermat quotients determine the
exponent of the complementary prime modulo d as soon as the coefficients
are units. This includes the case d does not divide the output exponent. -/
theorem two_prime_ramified_exponent_digit {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      (U^(d-1)-1)/d ≡ r*b*((q-1)/d) [MOD d] ∧
      (V^(d-1)-1)/d ≡ r*b*((q-1)/d) [MOD d] ∧
      (¬d ∣ r → ¬d^2 ∣ q-1 → ∀ j : ℕ,
        (U^(d-1)-1)/d ≡ r*j*((q-1)/d) [MOD d] → j ≡ b [MOD d]) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,ru,rv,_,_⟩ :=
    two_prime_ramified_precision up vp co dp od dg rg eq card dl
  have ra : 3 ≤ r*a := rg.trans (by simpa using Nat.mul_le_mul_left r ap)
  have d2l : d^2 ∣ U+V := lf ▸ pow_dvd_pow d (by omega)
  have divq : d ∣ q-1 := (dvd_mul_left d 2).trans qm
  have ud := principal_unit_first_digit (pow_pos up _) qq.pos dp.pos divq (ru.of_dvd d2l)
  have vd := principal_unit_first_digit (pow_pos vp _) qq.pos dp.pos divq (rv.of_dvd d2l)
  refine ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,ud,vd,?_⟩
  intro dr d2q j hj
  have dc : ¬ d ∣ (q-1)/d := by
    intro h
    exact d2q (by simpa only [pow_two, Nat.mul_div_cancel' divq] using Nat.mul_dvd_mul_left d h)
  let : Fact d.Prime := ⟨dp⟩
  have coeff : ((r : ZMod d) * (((q-1)/d : ℕ) : ZMod d)) ≠ 0 :=
    mul_ne_zero (fun h => dr ((ZMod.natCast_eq_zero_iff _ _).mp h))
      (fun h => dc ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have prod := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hj.symm.trans ud)
  push_cast at prod
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  apply mul_left_cancel₀ coeff
  linear_combination prod

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- The exact exponent period of a positive principal unit modulo powers
of an odd prime, with an additional exponent r. -/
theorem principal_unit_exponent_period {d q r : ℕ} (dp : d.Prime) (od : Odd d)
    (qg : 1 < q) (dq : d ∣ q-1) (rp : 0 < r) (N j b : ℕ) :
    q^(r*j) ≡ q^(r*b) [MOD d^N] ↔
      j ≡ b [MOD d^(N - (padicValNat d (q-1) + padicValNat d r))] := by
  let : Fact d.Prime := ⟨dp⟩
  have dn : ¬ d ∣ q := by
    intro h
    have hh := Nat.dvd_sub h dq
    rw [show q-(q-1)=1 by omega] at hh
    exact dp.not_dvd_one hh
  have sorted (a k : ℕ) :
      q^(r*a) ≡ q^(r*(a+k)) [MOD d^N] ↔
        a ≡ a+k [MOD d^(N-(padicValNat d (q-1)+padicValNat d r))] := by
    by_cases kz : k=0
    · subst k
      exact ⟨fun _ => Nat.ModEq.rfl, fun _ => Nat.ModEq.rfl⟩
    have rk : r*k ≠ 0 := mul_ne_zero rp.ne' kz
    have qp : 0 < q^(r*a) := pow_pos (by omega) _
    have qk := one_lt_pow₀ qg rk
    have qpnd : ¬ d ∣ q^(r*a) := fun h => dn (dp.dvd_of_dvd_pow h)
    have diff : q^(r*(a+k))-q^(r*a) = q^(r*a)*(q^(r*k)-1) := by
      rw [Nat.mul_add, pow_add, Nat.mul_sub, mul_one]
    have posdiff : q^(r*k)-1 ≠ 0 := by omega
    have val : padicValNat d (q^(r*k)-1) =
        padicValNat d (q-1)+padicValNat d r+padicValNat d k := by
      have hh := padicValNat.pow_sub_pow od qg dq dn rk
      simpa only [one_pow, padicValNat.mul rp.ne' kz, add_assoc] using hh
    have le : q^(r*a) ≤ q^(r*(a+k)) := Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left r (by omega))
    rw [Nat.modEq_iff_dvd' le,Nat.modEq_iff_dvd' (show a ≤ a+k by omega),
      show a+k-a=k by omega, diff, padicValNat_dvd_iff_le (mul_ne_zero qp.ne' posdiff),
      padicValNat.mul qp.ne' posdiff, padicValNat.eq_zero_of_not_dvd qpnd,
      zero_add, val, padicValNat_dvd_iff_le kz]
    omega
  rcases le_total j b with jb | bj
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le jb
    exact sorted j k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le bj
    exact ⟨fun h => ((sorted b k).mp h.symm).symm,fun h => ((sorted b k).mpr h.symm).symm⟩

/-- Exactly the same exponent residue class matches either ramified
summand modulo the full linear factor. -/
theorem two_prime_ramified_exponent_period {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧ ∀ j : ℕ,
      let M := d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))
      (q^(r*j) ≡ U^(d-1) [MOD U+V] ↔ j ≡ b [MOD M]) ∧
      (q^(r*j) ≡ V^(d-1) [MOD U+V] ↔ j ≡ b [MOD M]) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,ru,rv,_,_⟩ :=
    two_prime_ramified_precision up vp co dp od dg rg eq card dl
  refine ⟨q,a,b,qq,dq,ap,bp,cf,lf,qm,?_⟩
  intro j
  have hh := principal_unit_exponent_period dp od qq.one_lt ((dvd_mul_left d 2).trans qm)
    (by omega : 0 < r) (r*a-1) j b
  rw [← lf] at hh
  exact ⟨⟨fun h => hh.mp (h.trans ru),fun h => (hh.mpr h).trans ru.symm⟩,
    ⟨fun h => hh.mp (h.trans rv),fun h => (hh.mpr h).trans rv.symm⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem complementary_exponent_height {U V C q d r a b : ℕ}
    (dp : d.Prime) (qq : q.Prime) (rp : 0 < r) (bp : 0 < b)
    (fac : C=d^a*q^b) (lf : U+V=d^(r*a-1)) (eq : U^d+V^d=C^r) :
    padicValNat d (q-1)*b < (d-1)*a := by
  let : Fact d.Prime := ⟨dp⟩
  let s := padicValNat d (q-1)
  have dq : d^s < q := by
    have qg := qq.one_lt
    have dv := (padicValNat_dvd_iff_le (by omega : q-1 ≠ 0)).mpr (le_refl s)
    have := Nat.le_of_dvd (by omega : 0 < q-1) dv
    omega
  have pows : d^(r*(a+s*b)) < d^(r*(a*d)) := calc
    _ = d^(r*a)*(d^s)^(r*b) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ < d^(r*a)*q^(r*b) := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left dq (mul_pos rp bp).ne') (pow_pos dp.pos _)
    _ = C^r := by
      rw [fac, mul_pow, ← pow_mul, ← pow_mul, mul_comm a r, mul_comm b r]
    _ ≤ (U+V)^d := eq ▸ pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) dp.ne_zero
    _ ≤ _ := by
      rw [lf, ← pow_mul, ← mul_assoc r a d]
      exact Nat.pow_le_pow_right dp.pos (Nat.mul_le_mul_right d (Nat.sub_le _ _))
  have bound : a+s*b < a*d := Nat.lt_of_mul_lt_mul_left ((Nat.pow_lt_pow_iff_right dp.one_lt).mp pows)
  rw [Nat.sub_mul, one_mul, mul_comm d a]
  change s*b < a*d-a
  omega

/-- In the height range forced by positivity, a sufficiently precise
ramified congruence determines the ordinary natural exponent b. The
precision always suffices if q is 1 modulo d but not modulo its square,
and d does not divide the output exponent. -/
theorem two_prime_ramified_integer_recovery {U V C d r : ℕ} (up : 0 < U) (vp : 0 < V)
    (co : U.Coprime V) (dp : d.Prime) (od : Odd d) (dg : 3 ≤ d) (rg : 3 ≤ r)
    (eq : U^d+V^d = C^r) (card : C.primeFactors.card = 2) (dl : d ∣ U+V) :
    ∃ q a b : ℕ, q.Prime ∧ d ≠ q ∧ 0 < a ∧ 0 < b ∧ C = d^a*q^b ∧
      U+V = d^(r*a-1) ∧ 2*d ∣ q-1 ∧
      let s := padicValNat d (q-1)
      let M := d^((r*a-1)-(s+padicValNat d r))
      let H := (d-1)*a
      s*b < H ∧
        (H ≤ s*M → ∀ j : ℕ, s*j < H →
          (q^(r*j) ≡ U^(d-1) [MOD U+V] ↔ j=b) ∧
          (q^(r*j) ≡ V^(d-1) [MOD U+V] ↔ j=b)) ∧
        (¬d ∣ r → ¬d^2 ∣ q-1 → H ≤ s*M) := by
  obtain ⟨q,a,b,qq,dq,ap,bp,fac,lf,qm,period⟩ :=
    two_prime_ramified_exponent_period up vp co dp od dg rg eq card dl
  have ht := complementary_exponent_height dp qq (by omega : 0 < r) bp fac lf eq
  refine ⟨q,a,b,qq,dq,ap,bp,fac,lf,qm,ht,?_,?_⟩
  · intro room j hj
    have bl := Nat.lt_of_mul_lt_mul_left (ht.trans_le room)
    have jl := Nat.lt_of_mul_lt_mul_left (hj.trans_le room)
    have test : j ≡ b [MOD d^((r*a-1)-(padicValNat d (q-1)+padicValNat d r))] ↔ j=b := by
      simp only [Nat.ModEq, Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt bl]
    exact ⟨(period j).1.trans test,(period j).2.trans test⟩
  · intro dr dq2
    let : Fact d.Prime := ⟨dp⟩
    have qg := qq.one_lt
    have nzero : q-1 ≠ 0 := by omega
    have dq1 : d^1 ∣ q-1 := by simpa using (dvd_mul_left d 2).trans qm
    have s1 : padicValNat d (q-1) = 1 := by
      have lo := (padicValNat_dvd_iff_le nzero).mp dq1
      have hi := mt (padicValNat_dvd_iff_le nzero).mpr dq2
      omega
    rw [s1, padicValNat.eq_zero_of_not_dvd dr, add_zero, one_mul]
    calc
      (d-1)*a ≤ d*a := Nat.mul_le_mul_right a (Nat.sub_le _ _)
      _ ≤ d^a := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ap.ne'
        rw [pow_succ']
        exact Nat.mul_le_mul_left d (n.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) n))
      _ ≤ _ := by
        have mul3 := Nat.mul_le_mul_right a rg
        exact Nat.pow_le_pow_right dp.pos (by omega)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem two_prime_factorization_unique {d q t a b A B : ℕ}
    (dp : d.Prime) (qp : q.Prime) (tp : t.Prime) (dq : d≠q) (dt : d≠t)
    (bp : 0<b) (eq : d^a*q^b=d^A*t^B) : q=t ∧ a=A ∧ b=B := by
  have qprod : q ∣ d^A*t^B := eq ▸ (dvd_mul_of_dvd_right (dvd_pow_self q bp.ne') _)
  have qt : q=t := by
    rcases qp.dvd_mul.mp qprod with hd|ht
    · exact (dq ((Nat.prime_dvd_prime_iff_eq qp dp).mp (qp.dvd_of_dvd_pow hd)).symm).elim
    · exact (Nat.prime_dvd_prime_iff_eq qp tp).mp (qp.dvd_of_dvd_pow ht)
  subst t
  have index := congrArg (fun n : ℕ => n.factorization d) eq
  have aa : a=A := by
    simpa [Nat.factorization_mul (pow_ne_zero _ dp.ne_zero) (pow_ne_zero _ qp.ne_zero),
      dp.factorization_pow, qp.factorization_pow, Finsupp.single_apply, dq, dq.symm] using index
  subst A
  have bb := Nat.eq_of_mul_eq_mul_left (pow_pos dp.pos a) eq
  exact ⟨rfl,rfl,pow_right_injective₀ qp.pos qp.ne_one bb⟩

/-- Both coordinate residues select the exact same exponent class.
Inside the indicated height window this class has at most one candidate. -/
theorem ramified_common_recovery {U V C d k q a b : ℕ} (up : 0<U) (vp : 0<V)
    (co : U.Coprime V) (od : Odd d) (dg : 3≤d) (kg : 3≤k) (eq : U^d+V^d=C^k)
    (dp : d.Prime) (card : C.primeFactors.card=2) (dl : d∣U+V)
    (qp : q.Prime) (dq : d≠q) (bp : 0<b) (fac : C=d^a*q^b) :
    let s := padicValNat d (q-1)
    let H := (d-1)*a
    let M := d^((k*a-1)-(s+padicValNat d k))
    let F (T : ℕ) := T^(d-1)
    s*b<H ∧ (¬d∣k → ¬d^2∣q-1 → H ≤ s*M) ∧ ∀ T∈[U,V],
      (F T-1)/d ≡ k*b*((q-1)/d) [MOD d] ∧
      (¬d∣k → ¬d^2∣q-1 → ∀ j : ℕ, (F T-1)/d ≡ k*j*((q-1)/d) [MOD d] → j ≡ b [MOD d]) ∧
      ∀ j : ℕ, (q^(k*j) ≡ F T [MOD U+V] ↔ j ≡ b [MOD M]) ∧
        (H ≤ s*M → s*j<H → (q^(k*j) ≡ F T [MOD U+V] ↔ j=b)) := by
  obtain ⟨Q,A,B,Qp,dQ,_,_,cf,_,_,du,dv,uniq⟩ := two_prime_ramified_exponent_digit up vp co dp od dg kg eq card dl
  obtain ⟨rfl,rfl,rfl⟩ := two_prime_factorization_unique dp qp Qp dq dQ bp (fac.symm.trans cf)
  obtain ⟨Q,A,B,Qp,dQ,_,_,cf,_,_,per⟩ := two_prime_ramified_exponent_period up vp co dp od dg kg eq card dl
  obtain ⟨rfl,rfl,rfl⟩ := two_prime_factorization_unique dp qp Qp dq dQ bp (fac.symm.trans cf)
  obtain ⟨Q,A,B,Qp,dQ,_,_,cf,_,_,height,recov,room⟩ := two_prime_ramified_integer_recovery up vp co dp od dg kg eq card dl
  obtain ⟨rfl,rfl,rfl⟩ := two_prime_factorization_unique dp qp Qp dq dQ bp (fac.symm.trans cf)
  refine ⟨height,room,?_⟩
  intro T mem
  rcases (by simpa using mem : T=U ∨ T=V) with rfl|rfl
  · exact ⟨du,uniq,fun j => ⟨(per j).1,fun h hj => (recov h j hj).1⟩⟩
  · exact ⟨dv,fun dr dq2 j hj => uniq dr dq2 j ((du.trans dv.symm).trans hj),
      fun j => ⟨(per j).2,fun h hj => (recov h j hj).2⟩⟩

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 :=
  fun _ _ _ _ _ _ _ _ up vp co od dg kg eq dp card dl qp dq bp fac =>
    BealLayers.LocalGlobal.ramified_common_recovery up vp co od dg kg eq dp card dl qp dq bp fac
