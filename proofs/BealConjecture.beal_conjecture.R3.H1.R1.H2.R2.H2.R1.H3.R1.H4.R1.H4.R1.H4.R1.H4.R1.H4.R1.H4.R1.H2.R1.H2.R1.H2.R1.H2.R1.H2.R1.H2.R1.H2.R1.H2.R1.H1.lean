import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib


/-! Positive integer powers detected on the finite prime support of their value. -/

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


/-! Linear factors of sums of powers with an odd common input index. -/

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
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R2_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by

  intro X Y Z hx hy co sum d k U V C dg od sf kg xu yv zc
  subst X
  subst Y
  subst Z
  have up : 0<U := by
    by_contra! hz
    have uz : U=0 := by omega
    simp [uz,zero_pow od.pos.ne'] at hx
  have vp : 0<V := by
    by_contra! hz
    have vz : V=0 := by omega
    simp [vz,zero_pow od.pos.ne'] at hy
  have cp : 0<C := by
    by_contra! hz
    have cz : C=0 := by omega
    simp [cz,zero_pow (by omega : k≠0)] at sum
    omega
  have uv : U.Coprime V := by
    simpa only [Nat.coprime_pow_left_iff od.pos, Nat.coprime_pow_right_iff od.pos] using co
  dsimp only
  obtain ⟨w,t,first,second,third,fourth⟩ :=
    BealLayers.LocalGlobal.squarefree_index_exact_split up uv od sf cp (by omega) sum
  exact ⟨(BealLayers.LocalGlobal.squarefree_index_linear_orders up uv od sf sum).2,
    BealLayers.LocalGlobal.squarefree_index_forces_repeated_linear_prime up vp uv od sf kg sum,
    w,t,first,sum ▸ second,third,fourth⟩
