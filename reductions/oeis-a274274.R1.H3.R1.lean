import OMAReductions.R_oeis_a274274_R1

-- Reduction oeis-a274274.R1.H3.R1 of step oeis-a274274.R1.H3
-- Credit: @vovakirdan

/-!
A cover obstruction and a divisor-character approach to the two even companions.

For an even t, look at cubes x³ below t with t−x³ ≡ 1 mod 4. If there is no
representation, each such residual has at least two distinct prime factors
congruent to 3 mod 4 with odd valuation. Moreover for K arbitrary forbidden
primes, we can avoid ALL of them with x ≤ 4(3K+1)4^(3K+1). The small primes
are handled by a primorial progression; each larger prime excludes at most
three of its first 3K+1 terms. Thus for sufficiently large t there must be
more than K distinct small obstructing primes already on this short prefix.

The two remaining estimates concern cancellation of the mod-four character
against counts of cubic congruences, separately at shifts two and six.
They use only odd cube bases. This is a sufficient criterion, potentially
stronger than the target. For n=302 at shift two and n=286 at shift six
one really needs even cube bases, which are supplied directly.
-/

namespace OMA.R_oeis_a274274_R1_H3_R1

open Nat Finset Polynomial OMA.S_oeis_a274274

lemma two_obstructions {r : ℕ} (res : r % 4 = 1)
    (miss : ¬ ∃ y z : ℕ, r = y^2+z^2) :
    ∃ p ∈ r.primeFactors, ∃ q ∈ r.primeFactors, p < q ∧
      p%4 = 3 ∧ q%4 = 3 ∧ ¬ Even (r.factorization p) ∧ ¬ Even (r.factorization q) := by
  have bad := mt Nat.eq_sq_add_sq_iff.mpr miss
  push Not at bad
  obtain ⟨p, hp, mp, op⟩ := bad
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [← Nat.factorization_def _ pp] at op
  have other : ∃ q ∈ r.primeFactors, q ≠ p ∧ q%4 = 3 ∧ ¬ Even (r.factorization q) := by
    by_contra! no
    have pair : ∃ y z : ℕ, p*r = y^2+z^2 := by
      apply Nat.eq_sq_add_sq_iff.mpr
      intro q hq qq
      obtain ⟨prime, div, _⟩ := Nat.mem_primeFactors.mp hq
      have rp : r ≠ 0 := by omega
      rw [← Nat.factorization_def _ prime, Nat.factorization_mul pp.ne_zero rp, Finsupp.add_apply]
      by_cases eq : q = p
      · subst q
        rw [pp.factorization_self, Nat.even_iff]
        rw [Nat.even_iff] at op
        omega
      have nd : ¬ q ∣ p := fun d => eq ((Nat.prime_dvd_prime_iff_eq prime pp).mp d)
      have qr : q ∣ r := (prime.dvd_mul.mp div).resolve_left nd
      rw [Nat.factorization_eq_zero_of_not_dvd nd, zero_add]
      exact no q (Nat.mem_primeFactors.mpr ⟨prime,qr,rp⟩) eq qq
    obtain ⟨y,z,eq⟩ := pair
    have rem : p*r%4 = 3 := by rw [Nat.mul_mod,mp,res]
    have sq4 (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
      rw [sq,Nat.mul_mod]
      have := Nat.mod_lt x (by decide : 0 < 4)
      interval_cases h : x%4 <;> decide
    rw [eq,Nat.add_mod] at rem
    rcases sq4 y with a|a <;> rcases sq4 z with b|b <;> rw [a,b] at rem <;> contradiction
  obtain ⟨q,hq,ne,mq,oq⟩ := other
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨q,hq,p,hp,lt,mq,mp,oq,op⟩
  · exact ⟨p,hp,q,hq,lt,mp,mq,op,oq⟩

lemma roots_bound {p t a D B : ℕ} (hp : Nat.Prime p) (cop : p.Coprime D)
    (le : B ≤ p) :
    ((range B).filter fun i => (a+D*i)^3 ≡ t [MOD p]).card ≤ 3 := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := X^3 - C (t : ZMod p)
  have degree : F.natDegree = 3 := natDegree_X_pow_sub_C
  have nz : F ≠ 0 := by intro h; rw [h, natDegree_zero] at degree; contradiction
  refine le_trans (card_le_card_of_injOn (t:=F.roots.toFinset)
    (fun i => ((a+D*i : ℕ) : ZMod p)) ?_ ?_)
    ((Multiset.toFinset_card_le _).trans ((card_roots' F).trans degree.le))
  · intro i hi
    have eq := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (mem_filter.mp hi).2
    rw [Nat.cast_pow] at eq
    change ((a+D*i:ℕ):ZMod p) ∈ F.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots nz]
    simpa [Polynomial.IsRoot, F, sub_eq_zero] using eq
  · intro i hi j hj eq
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mp eq
    have e := (Nat.ModEq.add_left_cancel' a h).cancel_left_of_coprime cop
    exact e.eq_of_lt_of_lt ((mem_range.mp (mem_filter.mp hi).1).trans_le le)
      ((mem_range.mp (mem_filter.mp hj).1).trans_le le)

/-- The residue at each small prime is zero if that prime does not
divide t, and a unit if it does. Either sign preserves this property. -/
lemma prepare (t B : ℕ) (even : t % 2 = 0) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 4 * primorial B ∧ a^3 % 4 = (t+3)%4 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ B →
        ∀ i : ℕ, ¬ (a+4*primorial B*i)^3 ≡ t [MOD p] := by
  let T := (range (B+1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ t)
  let z := ∏ p ∈ T, p
  let M := primorial B
  have pos : 0 < z := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have le : z ≤ M := by
    refine Nat.le_of_dvd (primorial_pos B) (prod_dvd_prod_of_subset _ _ id ?_)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
  have odd : ¬ 2 ∣ z := by
    intro h
    obtain ⟨q,hq,dq⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun p => p)).mp h
    have := (mem_filter.mp hq).2.2.1
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (mem_filter.mp hq).2.1).mp dq
    omega
  have pick : ∃ a : ℕ, 0 < a ∧ a ≤ 4*M ∧ (a = z ∨ a = 4*M-z) ∧ a%4 = (t+3)%4 := by
    by_cases h : z%4 = (t+3)%4
    · exact ⟨z,pos,by omega,Or.inl rfl,h⟩
    exact ⟨4*M-z, by omega, by omega, Or.inr rfl, by omega⟩
  obtain ⟨a, ap, am, cases, h4⟩ := pick
  have e : a^3 % 4 = (t+3)%4 := by
    rw [Nat.pow_mod,h4]
    rcases (show (t+3)%4 = 1 ∨ (t+3)%4 = 3 by omega) with he|he <;> rw [he]
  refine ⟨a,ap,am,e,?_⟩
  intro p prime res small i bad
  have pm : p ∣ M := prime.dvd_primorial_iff.mpr small
  have zz : p ∣ a ↔ p ∣ z := by
    rcases cases with h|h
    · rw [h]
    · rw [h]
      exact Nat.dvd_sub_iff_right (by omega) (dvd_mul_of_dvd_right pm _)
  have conn : p ∣ t ↔ p ∣ z := by
    rw [← bad.dvd_iff (dvd_refl _)]
    constructor
    · intro hd
      exact zz.mp ((Nat.dvd_add_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right pm _) i)).mp (prime.dvd_of_dvd_pow hd))
    · intro hz
      exact dvd_pow (dvd_add (zz.mpr hz) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right pm _) i)) (by decide : 3 ≠ 0)
  by_cases ht : p ∣ t
  · obtain ⟨q,hq,pq⟩ := (prime.prime.dvd_finsetProd_iff (fun p => p)).mp (conn.mp ht)
    have hq' := (mem_filter.mp hq).2
    exact hq'.2.2 (((Nat.prime_dvd_prime_iff_eq prime hq'.1).mp pq) ▸ ht)
  · have pmem : p ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),prime,res,ht⟩
    exact ht (conn.mpr (dvd_prod_of_mem (fun p => p) pmem))

/-- Escape any K forbidden primes in a prefix of length exponential
in K, with no bound at all on the sizes of those primes. -/
theorem avoid (t K : ℕ) (even : t % 2 = 0)
    (S : Finset ℕ) (size : S.card ≤ K) (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 4 * (3*K+1) * 4^(3*K+1) ∧ x^3%4 = (t+3)%4 ∧
      ∀ p ∈ S, ¬ x^3 ≡ t [MOD p] := by
  let B := 3*K+1
  let D := 4 * primorial B
  obtain ⟨a, ap, am, ar, safe⟩ := prepare t B even
  let hits := fun p => (range B).filter fun i => (a+D*i)^3 ≡ t [MOD p]
  have small (p) (hp : p ∈ S) : (hits p).card ≤ 3 := by
    obtain ⟨prime,res⟩ := pr p hp
    by_cases h : p ≤ B
    · have empty : hits p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun i hi => safe p prime res h i (mem_filter.mp hi).2
      rw [empty,card_empty]
      omega
    · have nd : ¬ p ∣ 4 := by
        intro div
        have h2 := prime.dvd_of_dvd_pow (show p ∣ 2^2 from div)
        have := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h2
        omega
      have cp : p.Coprime D := (prime.coprime_iff_not_dvd.mpr nd).mul_right
        (prime.coprime_iff_not_dvd.mpr (mt prime.dvd_primorial_iff.mp h))
      exact roots_bound prime cp (by omega)
  have sm : (S.biUnion hits).card < (range B).card := by
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum small))
    rw [sum_const,smul_eq_mul,card_range]
    dsimp [B]
    omega
  obtain ⟨i,hi,miss⟩ : ∃ i ∈ range B, i ∉ S.biUnion hits := by
    by_contra! h
    exact sm.not_ge (card_le_card h)
  have il := mem_range.mp hi
  refine ⟨a+D*i,by omega,?_,?_,?_⟩
  · have mp := primorial_le_four_pow B
    change a ≤ D at am
    calc
      _ ≤ D * (i+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ D * B := Nat.mul_le_mul_left _ il
      _ = 4 * B * primorial B := by dsimp [D]; ring
      _ ≤ 4 * B * 4^B := Nat.mul_le_mul_left _ mp
  · have eq : a+D*i ≡ a [MOD 4] := by
      dsimp [D]
      rw [Nat.mul_assoc]
      simp [Nat.ModEq]
    exact (show (a+D*i)^3%4 = a^3%4 from eq.pow 3).trans ar
  · exact fun p hp h => miss (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,h⟩⟩)

-- The elementary witness-to-count conversion is from @gblacher2, R1.
private lemma pos_of_ordered_witness {n x y z : ℕ} (h : x ^ 3 + y ^ 2 + z ^ 2 = n)
    (hyz : y ≤ z) : 0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ⟨(x, y, z), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, ?_, ?_⟩, h, hyz⟩
  · have := Nat.le_self_pow (by omega : 3 ≠ 0) x
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) y
    omega
  · have := Nat.le_self_pow (by omega : 2 ≠ 0) z
    omega


lemma no_squares {t x : ℕ} (h : ¬ 0 < a t) (hx : x^3 ≤ t) :
    ¬ ∃ y z : ℕ, t-x^3 = y^2+z^2 := by
  rintro ⟨y,z,eq⟩
  apply h
  rcases le_total y z with yz|zy
  · exact pos_of_ordered_witness (x := x) (by omega) yz
  · exact pos_of_ordered_witness (x := x) (by omega) zy

/-- If t has no representation, no K-prime cover of even the short
prefix can work. Both obstructions can be chosen outside the cover. -/
theorem obstruction {t : ℕ} (even : t % 2 = 0) (h : ¬ 0 < a t)
    (K : ℕ) (large : (4 * (3*K+1) * 4^(3*K+1))^3 < t)
    (S : Finset ℕ) (size : S.card ≤ K) (pr : ∀ p ∈ S, p.Prime ∧ p%4 = 3) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 4 * (3*K+1) * 4^(3*K+1) ∧
      (t-x^3)%4 = 1 ∧ ∃ p ∈ (t-x^3).primeFactors, ∃ q ∈ (t-x^3).primeFactors,
        p ∉ S ∧ q ∉ S ∧ p < q ∧ p^2 < t-x^3 ∧ p%4 = 3 ∧ q%4 = 3 ∧
          ¬ Even ((t-x^3).factorization p) ∧ ¬ Even ((t-x^3).factorization q) := by
  obtain ⟨x,px,xb,res,free⟩ := avoid t K even S size
    (fun p hp => ⟨(pr p hp).1, by have := (pr p hp).2; omega⟩)
  have xt := (Nat.pow_le_pow_left xb 3).trans_lt large
  have h4 : (t-x^3)%4 = 1 := by omega
  obtain ⟨p,hp,q,hq,lt,pp,qq,po,qo⟩ := two_obstructions h4 (no_squares h xt.le)
  have out (u) (hu : u ∈ (t-x^3).primeFactors) : u ∉ S := by
    intro hs
    exact free u hs ((Nat.modEq_iff_dvd' xt.le).mpr (Nat.mem_primeFactors.mp hu).2.1)
  have pd := Nat.mem_primeFactors.mp hp
  have qd := Nat.mem_primeFactors.mp hq
  have cop := (Nat.coprime_primes pd.1 qd.1).mpr lt.ne
  have pq := Nat.le_of_dvd (by omega : 0 < t-x^3) (cop.mul_dvd_of_dvd_of_dvd pd.2.1 qd.2.1)
  have sm : p^2 < t-x^3 := by
    rw [sq]
    exact (Nat.mul_lt_mul_of_pos_left lt pd.1.pos).trans_le pq
  exact ⟨x,px,xb,h4,p,hp,q,hq,out p hp,out q hq,lt,sm,pp,qq,po,qo⟩

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- Cancellation of the mod-four character on the divisors of an
integer not representable by two squares. -/
lemma sum_zero {r : ℕ} (h : ¬ ∃ y z : ℕ, r = y^2+z^2) :
    (∑ d ∈ r.divisors, if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0) = 0 := by
  let χ : ArithmeticFunction ℤ :=
    ⟨fun d => if d%4 = 1 then 1 else if d%4 = 3 then -1 else 0, by decide⟩
  have mul (x y : ℕ) : χ (x*y) = χ x * χ y := by
    change (if x*y%4 = 1 then (1:ℤ) else if x*y%4 = 3 then -1 else 0) =
      (if x%4 = 1 then (1:ℤ) else if x%4 = 3 then -1 else 0) *
      (if y%4 = 1 then (1:ℤ) else if y%4 = 3 then -1 else 0)
    rw [Nat.mul_mod]
    have := Nat.mod_lt x (by decide : 0 < 4)
    have := Nat.mod_lt y (by decide : 0 < 4)
    interval_cases x%4 <;> interval_cases y%4 <;> decide
  have mult : χ.IsMultiplicative := ⟨by decide, fun {_ _} _ => mul _ _⟩
  have both := mult.mul (isMultiplicative_zeta.natCast (R:=ℤ))
  have bad := mt Nat.eq_sq_add_sq_iff.mpr h
  push Not at bad
  obtain ⟨p,hp,pr,odd⟩ := bad
  obtain ⟨prime,_,nz⟩ := Nat.mem_primeFactors.mp hp
  rw [← Nat.factorization_def _ prime] at odd
  have alt : χ p = -1 := by
    change (if p%4 = 1 then (1:ℤ) else if p%4 = 3 then -1 else 0) = -1
    rw [pr]; decide
  have sing : (χ * (↑ζ : ArithmeticFunction ℤ)) (p ^ r.factorization p) = 0 := by
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow prime]
    obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp odd
    rw [hj]
    clear hj
    induction j with
    | zero => simp [sum_range_succ,alt]; rfl
    | succ j ih =>
      rw [show 2*(j+1)+1+1 = 2*j+1+1+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        pow_succ p (2*j+1+1), mul, alt]
      ring
  change (∑ d ∈ r.divisors, χ d) = 0
  rw [← coe_mul_zeta_apply, ← Nat.ordProj_mul_ordCompl_eq_self r p,
    both.map_mul_of_coprime ((Nat.coprime_ordCompl prime nz).pow_left _), sing, zero_mul]

/-- Switch from sums over the residuals to counts of solutions to
the cubic congruences x³ ≡ t modulo d. -/
lemma bias_zero {t : ℕ} (h : ¬ 0 < a t) :
    (∑ d ∈ range (t+1),
      (if d%4 = 1 then (1:ℤ) else if d%4 = 3 then -1 else 0) *
      (((range t).filter fun x => x%2 = 1 ∧ x^3 < t ∧ x^3 ≡ t [MOD d]).card:ℤ)) = 0 := by
  let w (d : ℕ) : ℤ := if d%4 = 1 then 1 else if d%4 = 3 then -1 else 0
  have row (d : ℕ) :
      w d * (((range t).filter fun x => x%2 = 1 ∧ x^3 < t ∧ x^3 ≡ t [MOD d]).card:ℤ) =
      ∑ x ∈ range t, if x%2 = 1 ∧ x^3 < t ∧ x^3 ≡ t [MOD d] then w d else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  change (∑ d ∈ range (t+1), w d * _) = 0
  simp_rw [row]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  by_cases ok : x%2 = 1 ∧ x^3 < t
  · have eq : ((range (t+1)).filter fun d => x%2 = 1 ∧ x^3 < t ∧ x^3 ≡ t [MOD d]) =
        (t-x^3).divisors := by
      ext d
      simp only [mem_filter, mem_range, Nat.mem_divisors, Nat.modEq_iff_dvd' ok.2.le]
      exact ⟨fun h => ⟨h.2.2.2,by omega⟩,
        fun h => ⟨by have := Nat.le_of_dvd (by omega : 0 < t-x^3) h.1; omega,ok.1,ok.2,h.1⟩⟩
    rw [← sum_filter, eq]
    exact sum_zero (no_squares h ok.2.le)
  · apply sum_eq_zero
    intro d _
    exact if_neg (fun H => ok ⟨H.1,H.2.1⟩)

theorem avoid_all (t K : ℕ) (even : t % 2 = 0)
    (S : Finset ℕ) (size : S.card ≤ K) (pr : ∀ p ∈ S, p.Prime) :
    ∃ x : ℕ, 0 < x ∧ x ≤ 4 * (3*K+1) * 4^(3*K+1) ∧ x^3%4 = (t+3)%4 ∧
      ∀ p ∈ S, ¬ x^3 ≡ t [MOD p] := by
  obtain ⟨x,px,xb,res,good⟩ := avoid t K even (S.erase 2)
    ((card_le_card (erase_subset _ _)).trans size)
    (fun p hp => ⟨pr p (mem_erase.mp hp).2, (mem_erase.mp hp).1⟩)
  refine ⟨x,px,xb,res,?_⟩
  intro p hp
  by_cases e : p = 2
  · subst p
    unfold Nat.ModEq
    omega
  exact good p (mem_erase.mpr ⟨e,hp⟩)

theorem many (t K : ℕ) (even : t % 2 = 0) (h : ¬ 0 < a t) :
    let B := 4 * (3*K+1)*4^(3*K+1)
    B^3 < t →
    K < ((range (t+1)).filter fun p => p.Prime ∧ p%4 = 3 ∧
      ∃ x ∈ Icc 1 B, (t-x^3)%4 = 1 ∧ p^2 < t-x^3 ∧
        ¬ Even ((t-x^3).factorization p)).card := by
  intro B size
  let S := (range (t+1)).filter fun p => p.Prime ∧ p%4 = 3 ∧
      ∃ x ∈ Icc 1 B, (t-x^3)%4 = 1 ∧ p^2 < t-x^3 ∧
        ¬ Even ((t-x^3).factorization p)
  change K < S.card
  by_contra! small
  have pr : ∀ p ∈ S, p.Prime ∧ p%4 = 3 :=
    fun p hp => ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2.1⟩
  obtain ⟨x,px,xb,rx,p,hp,q,_,np,_,_,sq,pp,_,odd,_⟩ := obstruction even h K size S small pr
  have := Nat.le_self_pow (by decide : 2 ≠ 0) p
  exact np (mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp,
    pp, x, mem_Icc.mpr ⟨px,xb⟩, rx, sq, odd⟩)

/-- Non-cancellation at shift 2, outside the explicit even-cube case. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n % 2 = 0 → n ≠ 302 →
    let d : ℕ := 2
    (∀ t : ℕ, t = n ∨ t = n - d →
      (¬ ∃ y z : ℕ, t = y ^ 2 + z ^ 2) ∧
      (∀ k m : ℕ, t = 2 ^ k * (4 * m + 1) →
        t = 813 ∨ t = 4404 ∨ t = 6420 ∨ t = 28804)) →
    (∀ t : ℕ, t = n ∨ t = n - d → ∀ K : ℕ,
      let B := 4 * (3*K+1)*4^(3*K+1)
      B^3 < t →
      K < ((range (t+1)).filter fun p => p.Prime ∧ p%4 = 3 ∧
        ∃ x ∈ Icc 1 B, (t-x^3)%4 = 1 ∧ p^2 < t-x^3 ∧
          ¬ Even ((t-x^3).factorization p)).card) →
    let bias := fun t : ℕ => ∑ j ∈ range (t+1),
      (if j%4 = 1 then (1:ℤ) else if j%4 = 3 then -1 else 0) *
      (((range t).filter fun x => x%2 = 1 ∧ x^3 < t ∧ x^3 ≡ t [MOD j]).card:ℤ)
    bias n + bias (n-d) ≠ 0

/-- Non-cancellation at shift 6, outside the explicit even-cube case. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 2 = 0 → n ≠ 286 →
    let d : ℕ := 6
    (∀ t : ℕ, t = n ∨ t = n - d →
      (¬ ∃ y z : ℕ, t = y ^ 2 + z ^ 2) ∧
      (∀ k m : ℕ, t = 2 ^ k * (4 * m + 1) →
        t = 813 ∨ t = 4404 ∨ t = 6420 ∨ t = 28804)) →
    (∀ t : ℕ, t = n ∨ t = n - d → ∀ K : ℕ,
      let B := 4 * (3*K+1)*4^(3*K+1)
      B^3 < t →
      K < ((range (t+1)).filter fun p => p.Prime ∧ p%4 = 3 ∧
        ∃ x ∈ Icc 1 B, (t-x^3)%4 = 1 ∧ p^2 < t-x^3 ∧
          ¬ Even ((t-x^3).factorization p)).card) →
    let bias := fun t : ℕ => ∑ j ∈ range (t+1),
      (if j%4 = 1 then (1:ℤ) else if j%4 = 3 then -1 else 0) *
      (((range t).filter fun x => x%2 = 1 ∧ x^3 < t ∧ x^3 ≡ t [MOD j]).card:ℤ)
    bias n + bias (n-d) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a274274_R1.H3 := by
  intro h₂ h₆ n hn even d hd giv
  have cases : d = 2 ∨ d = 6 := by simpa using hd
  by_contra! no
  have fail : ¬ 0 < a n := by omega
  have other : ¬ 0 < a (n-d) := by
    have := no.2 (by omega)
    omega
  have bound (t : ℕ) (ht : t = n ∨ t = n-d) (K : ℕ) :=
    many t K (by omega) (by rcases ht with rfl|rfl; exact fail; exact other)
  have zero := congrArg₂ (· + ·) (bias_zero fail) (bias_zero other)
  rw [zero_add] at zero
  rcases cases with rfl | rfl
  · have ne : n ≠ 302 := by
      intro eq
      apply other
      rw [eq]
      exact pos_of_ordered_witness (x:=2) (y:=6) (z:=16) (by decide) (by decide)
    exact h₂ n hn even ne giv bound zero
  · have ne : n ≠ 286 := by
      intro eq
      apply other
      rw [eq]
      exact pos_of_ordered_witness (x:=2) (y:=4) (z:=16) (by decide) (by decide)
    exact h₆ n hn even ne giv bound zero

end OMA.R_oeis_a274274_R1_H3_R1
