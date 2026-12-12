import OMAReductions.R_OeisA215926_conjecture_2_R2

-- Reduction OeisA215926.conjecture_2.R2.H1.R2 of step OeisA215926.conjecture_2.R2.H1
-- Credit: @bravehon8690

namespace OMA.R_OeisA215926_conjecture_2_R2_H1_R2

/- Recover all missing data from c, the square root of the odd part
after stripping its largest prime power. A prime divisor q of c below
the missing prime forces the unique dyadic scale via scale_recovery.
Both residual tests are indexed by c alone. See through_twenty for the
unconditional initial range and inline credits for reused lemmas. -/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- The shape lemma is from OeisA215926.conjecture_2.R1.H1.R1.
The repunit criterion and geometricBalance are from @ordinarybob's
OeisA215926.conjecture_1.R1.H2.R1.H2.R1.H2.R1. The checker allows
only the parent reduction as an OMA import, so they are reproduced here. -/
private theorem geom_parity (p e : ℕ) (ho : Odd p) :
    (∑ j ∈ range (e+1), p^j)%2 = (e+1)%2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (p^(e+1)) from ho.pow)]
    omega

theorem shape (n : ℕ) (hn : Odd (σ 1 n)) :
    ∃ a b : ℕ, Odd b ∧ n = 2^a*b^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at hn
  | prime_pow p e hp =>
    by_cases htwo : p=2
    · subst p
      exact ⟨e,1,by decide,by simp⟩
    · have oddp := hp.odd_of_ne_two htwo
      rw [sigma_one_apply_prime_pow hp] at hn
      have h := Nat.odd_iff.mp hn
      rw [geom_parity p e oddp] at h
      have two : e/2*2=e := by omega
      exact ⟨0,p^(e/2),oddp.pow,by rw [←pow_mul,two]; simp⟩
  | coprime x y hx hy hc ihx ihy =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.odd_mul] at hn
    obtain ⟨a,b,hb,ex⟩ := ihx hn.1
    obtain ⟨c,d,hd,ey⟩ := ihy hn.2
    exact ⟨a+c,b*d,hb.mul hd,by rw [ex,ey,pow_add,mul_pow]; ring⟩



theorem geometricBalance (prime exponent : ℕ) :
    prime ^ exponent + (∑ index ∈ range exponent, prime ^ index) =
      1 + prime * (∑ index ∈ range exponent, prime ^ index) := by
  induction exponent with
  | zero => simp
  | succ exponent before =>
    rw [sum_range_succ, pow_succ]
    nlinarith only [before]

theorem repunitCriterion (total cost prime exponent : ℕ)
    (exponentPos : 0 < exponent) (distinct : prime ≠ total) :
    let gap := total - cost
    let units := ∑ index ∈ range exponent, prime ^ index
    1 + cost * (∑ index ∈ range (exponent + 1), prime ^ index) = total * prime ^ exponent ↔
      cost < total ∧ total / gap = prime ∧ 0 < total % gap ∧ 1 + total % gap * units = gap := by
  intro gap units
  have positive : 1 ≤ units := by
    have one := single_le_sum (f := fun index => prime ^ index) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr exponentPos : 0 ∈ range exponent)
    simpa [units] using one
  have divide (bounded : cost ≤ total) :
      (1 + cost * (units + prime ^ exponent) = total * prime ^ exponent) ↔
      (1 + total * units = gap + prime * gap * units) := by
    have parts : cost + gap = total := Nat.add_sub_of_le bounded
    have geom := congrArg (fun amount => gap * amount) (geometricBalance prime exponent)
    change gap * (prime ^ exponent + units) = gap * (1 + prime * units) at geom
    rw [← parts]
    constructor <;> intro equation <;> nlinarith only [equation, geom]
  rw [sum_range_succ]
  change (1 + cost * (units + prime ^ exponent) = total * prime ^ exponent) ↔ _
  constructor
  · intro equation
    have bounded : cost < total := by
      by_contra! ordering
      have upper := Nat.mul_le_mul_right (prime ^ exponent) ordering
      have lower := Nat.mul_le_mul_left cost (show prime ^ exponent ≤ units + prime ^ exponent by omega)
      omega
    have gapPos : 0 < gap := Nat.sub_pos_of_lt bounded
    have balance := (divide bounded.le).mp equation
    have fits : prime * gap ≤ total := by
      by_contra! beyond
      have strict := Nat.mul_lt_mul_of_pos_right beyond (show 0 < units by omega)
      omega
    have strict : prime * gap < total := by
      by_contra! reverse
      have equal := le_antisymm fits reverse
      rw [equal] at balance
      have unit : gap = 1 := by omega
      exact distinct (by simpa [unit] using equal)
    let remainder := total - prime * gap
    have parts : prime * gap + remainder = total := Nat.add_sub_of_le fits
    have identity : 1 + remainder * units = gap := by
      rw [← parts] at balance
      nlinarith only [balance]
    have small : remainder < gap := by
      have lower : remainder ≤ remainder * units := by
        simpa using Nat.mul_le_mul_left remainder positive
      omega
    have quotient : total / gap = prime := by
      have reordered : total = remainder + gap * prime := by nlinarith only [parts]
      rw [reordered, Nat.add_mul_div_left _ _ gapPos, Nat.div_eq_of_lt small, Nat.zero_add]
    have modulus : total % gap = remainder := by
      have reconstruction := Nat.mod_add_div total gap
      rw [quotient] at reconstruction
      nlinarith only [reconstruction, parts]
    exact ⟨bounded, quotient, modulus ▸ Nat.sub_pos_of_lt strict, modulus ▸ identity⟩
  · rintro ⟨bounded, quotient, _, identity⟩
    apply (divide bounded.le).mpr
    have reconstruction := Nat.mod_add_div total gap
    rw [quotient] at reconstruction
    calc
      _ = 1 + (total % gap + gap * prime) * units := by rw [reconstruction]
      _ = _ := by nlinarith only [identity]

theorem sigmaCriterion (scale cofactor prime exponent : ℕ) (isPrime : prime.Prime)
    (disjoint : prime.Coprime cofactor) (exponentPos : 0 < exponent) (different : prime ≠ scale * cofactor) :
    let total := scale * cofactor
    let cost := (scale - 1) * σ 1 cofactor
    let gap := total - cost
    1 + (scale - 1) * σ 1 (prime ^ exponent * cofactor) = scale * (prime ^ exponent * cofactor) ↔
      cost < total ∧ total / gap = prime ∧ 0 < total % gap ∧
        1 + total % gap * (∑ index ∈ range exponent, prime ^ index) = gap := by
  intro total cost gap
  rw [isMultiplicative_sigma.map_mul_of_coprime (disjoint.pow_left exponent), sigma_one_apply_prime_pow isPrime]
  convert repunitCriterion total cost prime exponent exponentPos different using 2 <;>
    dsimp only [total, cost, gap] <;> ring


/-- Recover the dyadic scale from the smaller square alone. -/
theorem scale_recovery {a y p q : ℕ} (hy : 0 < y)
    (hq : q.Prime) (hd : q ∣ y) (hqp : q < p)
    (hs : (2^(a+1)-1)*σ 1 y < 2^(a+1)*y)
    (hp : 2^(a+1)*y / (2^(a+1)*y - (2^(a+1)-1)*σ 1 y) = p) :
    ((σ 1 y - 1)/(σ 1 y - y)).log2 = a+1 := by
  let D := 2^(a+1)
  let s := σ 1 y
  let C := D*y - (D-1)*s
  let d := s-y
  have hD : 0 < D := by unfold D; positivity
  have sub : (D-1)*s + C = D*y := Nat.add_sub_of_le hs.le
  have hC : 0 < C := Nat.sub_pos_of_lt hs
  have qpos := hq.pos
  have ht : y/q ∈ y.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self hy hq.one_lt⟩
  have hs' : s = (∑ i ∈ y.properDivisors, i) + y := by
    rw [show s = _ from sigma_one_apply y,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hdiv : y/q ≤ d := by
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) ht
    dsimp [d]; omega
  have hdpos : 0 < d := (Nat.div_pos (Nat.le_of_dvd hy hd) hq.pos).trans_le hdiv
  have hsmall : y < p*d := calc
    y = q * (y / q) := (Nat.mul_div_cancel' hd).symm
    _ ≤ q*d := Nat.mul_le_mul_left q hdiv
    _ < p*d := Nat.mul_lt_mul_of_pos_right hqp hdpos
  have hpc : p*C ≤ D*y := (Nat.le_div_iff_mul_le hC).mp hp.ge
  have csmall : C < D*d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    nlinarith only [hpc,Nat.mul_lt_mul_of_pos_left hsmall hD]
  have sy : d + y = s := Nat.sub_add_cancel (by omega)
  have key : C + D*d = s := by
    have hmul := congrArg (fun z => D*z) sy
    have hsub := congrArg (fun z => z*s) (Nat.sub_add_cancel hD : D-1+1 = D)

    nlinarith only [hmul,hsub,sub]
  have lo : D ≤ (s-1)/d := (Nat.le_div_iff_mul_le hdpos).mpr (by omega)
  have hi : (s-1)/d < 2^(a+1+1) := by
    rw [pow_succ]
    apply (Nat.div_lt_iff_lt_mul hdpos).mpr
    change s-1 < D*2*d
    rw [mul_comm D, mul_assoc]; omega
  exact (Nat.log2_eq_iff (by change (s-1)/d ≠ 0; omega)).mpr ⟨lo,hi⟩

/-- The entire prime power is recovered by one additional division. -/
theorem power_recovery {p e C W : ℕ} (hw : 0 < W) (hp : 0 < p)
    (hd : 1 + W * (∑ i ∈ range e, p^i) = C) :
    1 + (p-1)*((C-1)/W) = p^e := by
  have hx : (C-1)/W = ∑ i ∈ range e, p^i := by
    rw [←hd,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hw]
  rw [hx]
  have geom := geometricBalance p e
  have mul := congrArg (fun z => z * (∑ i ∈ range e, p^i)) (Nat.sub_add_cancel hp : p-1+1=p)

  nlinarith only [geom,mul]

theorem pairedUnits (prime half : ℕ) :
    (∑ index ∈ range (2 * half), prime ^ index) =
      (prime + 1) * ∑ index ∈ range half, (prime ^ 2) ^ index := by
  induction half with
  | zero => simp
  | succ half before =>
    rw [show 2 * (half + 1) = 2 * half + 1 + 1 by omega, sum_range_succ, sum_range_succ, before, sum_range_succ]
    rw [pow_succ, pow_mul]
    ring


private theorem geom_two (n : ℕ) : ∑ i ∈ Finset.range (n + 1), 2 ^ i + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]; omega
private theorem sigma_two_pow (n : ℕ) : ∑ d ∈ (2 ^ n).divisors, d + 1 = 2 ^ (n + 1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  exact geom_two n


-- Use the prime-factor product for kernel evaluation, following the other branch.
private theorem coreSigma_eq (b : ℕ) (hb : b ≠ 0) : (∏ p ∈ b.primeFactors, ∑ i ∈ range (2*b.factorization p+1),p^i) = σ 1 (b^2) := by
  rw [sigma_one_apply,Nat.sum_divisors (pow_ne_zero _ hb),Nat.primeFactors_pow _ (by decide : 2≠0)]
  simp [Nat.factorization_pow,Finsupp.smul_apply]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem short_table (j : ℕ) (hj : j < 127) :
    let b := 2*j+3
    let s := (∏ p ∈ b.primeFactors, ∑ i ∈ range (2*b.factorization p+1),p^i)
    let D := 2^(((s-1)/(s-b^2)).log2)
    let T := D*b^2
    let C := T - (D-1)*s
    let p := T/C
    let W := T%C
    (C-1) % (W*(p+1)) ≠ 0 := by
  interval_cases j <;> decide +kernel


-- A proper factor of the root determines the two-part, last prime, exponent and number.
set_option maxHeartbeats 1800000 in
theorem recover {k : ℕ} (hs : σ 1 k + 1 = 2*k)
    (hn : ∀ a : ℕ, k ≠ 2^a) :
    ∃ c : ℕ, Odd c ∧ 257 ≤ c ∧
    let s := σ 1 (c^2)
    let D := 2^(((s-1)/(s-c^2)).log2)
    let T := D*c^2
    let C := T - (D-1)*s
    let p := T/C
    let W := T%C
    let E := 1 + (p-1)*((C-1)/W)
    let n := (D/2)*(E*c^2)
    2 ≤ D ∧ p.Prime ∧ 5 ≤ p ∧ (∀ q ∈ c.primeFactors, q < p) ∧
      0 < W ∧ (C-1) % (W*(p+1)) = 0 ∧ n = k ∧
      ∃ f : ℕ, 0 < f ∧ E = p^(2*f) := by
  obtain ⟨a,b,hbo,eq⟩ := shape k (Nat.odd_iff.mpr (by omega))
  have hb : b ≠ 1 := by
    intro h; apply hn a; simpa [h] using eq
  have hb0 : b ≠ 0 := by intro h; simp [h] at hbo
  obtain ⟨l,hl,hdl⟩ := Nat.exists_prime_and_dvd hb
  have ne : b.primeFactors.Nonempty := ⟨l,Nat.mem_primeFactors.mpr ⟨hl,hdl,hb0⟩⟩
  let p := b.primeFactors.max' ne
  have mem : p ∈ b.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp,hpb,_⟩ := Nat.mem_primeFactors.mp mem
  let f := b.factorization p
  let c := b / p^f
  let D := 2^(a+1)
  let T := D*c^2
  let C := T - (D-1)*σ 1 (c^2)
  let W := T%C
  have hf : 0 < f := hp.factorization_pos_of_dvd hb0 hpb
  have fc : p^f*c = b := Nat.ordProj_mul_ordCompl_eq_self b p
  have hcb : c ∣ b := Nat.ordCompl_dvd b p
  have hc : 0 < c := Nat.ordCompl_pos p hb0
  have hco := hbo.of_dvd_nat hcb
  have hpo := hbo.of_dvd_nat hpb
  have hcop : p.Coprime c := Nat.coprime_ordCompl hp hb0
  have all : ∀ q ∈ c.primeFactors, q < p := by
    intro q hq
    have hle : q ≤ p := Finset.le_max' _ _ (Nat.primeFactors_mono hcb hb0 hq)
    exact lt_of_le_of_ne hle (fun h => (hp.coprime_iff_not_dvd.mp hcop)
      (h ▸ (Nat.mem_primeFactors.mp hq).2.1))
  have fac : p^(2*f)*c^2 = b^2 := by rw [mul_comm 2 f,pow_mul,←mul_pow,fc]
  have hD : D = 2^a*2 := pow_succ _ _
  have hD2 : 2 ≤ D := by have := Nat.two_pow_pos a; omega
  have hpt : p ≠ D*c^2 := by
    intro h
    apply Nat.not_even_iff_odd.mpr hpo
    rw [h,hD]
    exact (even_two.mul_left _).mul_right _
  have id : 1 + (D-1)*σ 1 (p^(2*f)*c^2) = D*(p^(2*f)*c^2) := by
    rw [fac]
    rw [eq,isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_two_left.mpr hbo).pow_left a |>.pow_right 2)] at hs
    have two : σ 1 (2^a) = D-1 := by
      rw [sigma_one_apply]
      have h := sigma_two_pow a
      change (∑ d ∈ (2^a).divisors, d) + 1 = D at h
      omega
    rw [two] at hs
    nlinarith only [hs,congrArg (fun z => z*b^2) hD]
  obtain ⟨hcost,hquot,hW,hunit⟩ := (sigmaCriterion D (c^2) p (2*f) hp
    (hcop.pow_right 2) (by omega) hpt).mp id
  change T/C = p at hquot
  change 0 < W at hW
  change 1 + W*(∑ i ∈ range (2*f),p^i) = C at hunit
  have hc1 : c ≠ 1 := by
    intro h
    have hC : C = 1 := by
      change D*c^2-(D-1)*σ 1 (c^2) = 1
      rw [h,one_pow,sigma_one_apply]
      simp only [Nat.divisors_one,Finset.sum_singleton,mul_one]
      omega
    change 0 < T%C at hW
    rw [hC,Nat.mod_one] at hW
    exact (Nat.lt_irrefl 0) hW
  obtain ⟨q,hq,hqc⟩ := Nat.exists_prime_and_dvd hc1
  have hqp := all q (Nat.mem_primeFactors.mpr ⟨hq,hqc,hc.ne'⟩)
  have hp5 : 5 ≤ p := by
    have := Nat.odd_iff.mp (hco.of_dvd_nat hqc)
    have := Nat.odd_iff.mp hpo
    have := hq.two_le
    omega
  have dy := scale_recovery (a:=a) (y:=c^2) (by positivity) hq
    (dvd_pow hqc (by decide : 2 ≠ 0)) hqp hcost hquot
  have hmod : (C-1) % (W*(p+1)) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [←hunit,Nat.add_sub_cancel_left,pairedUnits,←mul_assoc]
    exact dvd_mul_right _ _
  have big : 257 ≤ c := by
    by_contra! h
    have := Nat.odd_iff.mp hco
    let j := (c-3)/2
    have hj : j < 127 := by unfold j; omega
    have je : 2*j+3=c := by unfold j; omega
    have check := short_table j hj
    dsimp only at check
    rw [je,coreSigma_eq c hc.ne',dy] at check
    change (C-1) % (W*(T/C+1)) ≠ 0 at check
    rw [hquot] at check
    exact check hmod
  refine ⟨c,hco,big,?_⟩
  dsimp only
  rw [dy]
  change 2 ≤ D ∧ (T/C).Prime ∧ 5 ≤ T/C ∧ (∀ q ∈ c.primeFactors, q < T/C) ∧
    0 < W ∧ (C-1) % (W*(T/C+1)) = 0 ∧ D/2*((1+(T/C-1)*((C-1)/W))*c^2) = k ∧
    ∃ t : ℕ, 0 < t ∧ 1+(T/C-1)*((C-1)/W) = (T/C)^(2*t)
  rw [hquot,power_recovery hW hp.pos hunit]
  refine ⟨hD2,hp,hp5,all,hW,hmod,?_,f,hf,rfl⟩
  rw [fac,hD,Nat.mul_div_cancel _ (by decide : 0 < 2),eq]

open OeisA215926

-- Bertrand, multiplicativity and the last deficiency unit, adapted from
-- @lettucrisp's #256508 (including geom_two and sigma_two_pow above).
private theorem deficient_iff' (k : ℕ) : k.Deficient ↔ ∑ d ∈ k.divisors, d < 2 * k := by
  unfold Nat.Deficient
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega
private theorem nondef_iff {n : ℕ} (hn : 0 < n) :
    (n.Perfect ∨ n.Abundant) ↔ 2 * n ≤ ∑ d ∈ n.divisors, d := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn, Nat.abundant_iff_sum_divisors]
  omega
private theorem next_spec (m : ℕ) (hm : 1 ≤ m) :
    2 ^ m < nextPrimeTwoPow m ∧ (nextPrimeTwoPow m).Prime ∧
      nextPrimeTwoPow m < 2 ^ (m + 1) := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ m) (by positivity)
  have hmem : q ∈ {p : ℕ | 2 ^ m < p ∧ p.Prime} := ⟨hlt, hq⟩
  have hin : nextPrimeTwoPow m ∈ {p : ℕ | 2 ^ m < p ∧ p.Prime} := Nat.sInf_mem ⟨q, hmem⟩
  have hle' : nextPrimeTwoPow m ≤ q := Nat.sInf_le hmem
  refine ⟨hin.1, hin.2, ?_⟩
  rcases (show nextPrimeTwoPow m ≤ 2 ^ (m + 1) by
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [h2]; exact le_trans hle' hle).lt_or_eq with h | h
  · exact h
  · exfalso
    have hp := hin.2
    rw [h] at hp
    have h2 : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    have : 2 ^ 1 < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

private theorem occurs (m : ℕ) (hm : 1 ≤ m)
    (safe : ∀ k : ℕ, k < 2^m → (∀ a : ℕ, k ≠ 2^a) →
      σ 1 k + 1 = 2*k → 2^m < 2*k → 2*k ≤ nextPrimeTwoPow m) :
    2 ≤ nextPrimeTwoPow m ∧ a (nextPrimeTwoPow m) = 2^m := by
  obtain ⟨hlo, hp, hhi⟩ := next_spec m hm
  set p := nextPrimeTwoPow m with hpdef
  refine ⟨hp.two_le, ?_⟩
  have hp_odd : ¬ 2 ∣ p := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have sigma_p : ∑ d ∈ p.divisors, d = p + 1 := by
    rw [← pow_one p, Nat.sum_divisors_prime_pow hp]; simp [Finset.sum_range_succ]; ring
  have cop_of_lt : ∀ k, 0 < k → k < p → k.Coprime p := by
    intro k hk hkp
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun h => absurd (Nat.le_of_dvd hk h) (by omega))))
  have hmem : 2 ^ m ∈ {k : ℕ | k.Deficient ∧ ((k * p).Perfect ∨ (k * p).Abundant)} := by
    refine ⟨Nat.prime_two.deficient_pow, ?_⟩
    rw [nondef_iff (by have := hp.pos; positivity),
      Nat.Coprime.sum_divisors_mul (cop_of_lt _ (by positivity) hlo), sigma_p]
    have h1 := sigma_two_pow m
    rw [pow_succ] at h1 hhi
    nlinarith
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro k ⟨hdef, hnd⟩
  by_contra hlt
  push Not at hlt
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [Nat.Deficient] at hdef
    · exact h
  rw [deficient_iff'] at hdef
  rw [nondef_iff (by have := hp.pos; positivity),
    Nat.Coprime.sum_divisors_mul (cop_of_lt k hk0 (by omega)), sigma_p] at hnd
  set s := ∑ d ∈ k.divisors, d with hs
  rcases (show s = 2 * k - 1 ∨ s + 2 ≤ 2 * k by omega) with h | h
  · by_cases hpk : p < 2 * k
    · have hn : ∀ a : ℕ, k ≠ 2^a := by
        intro a he
        have ham : a < m := by
          by_contra! hg
          exact hlt.not_ge (by rw [he]; exact Nat.pow_le_pow_right (by decide) hg)
        have lt : 2^(a+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) ham
        rw [pow_succ,←he] at lt
        omega
      have sig : σ 1 k + 1 = 2*k := by rw [sigma_one_apply]; omega
      exact hpk.not_ge (safe k hlt hn sig (by omega))
    · push Not at hpk
      have h' : s + 1 = 2 * k := by omega
      nlinarith
  · nlinarith

/-- Unconditional range, with no remaining prime-gap test. -/
theorem through_twenty (m : ℕ) (hm : 1 ≤ m) (h20 : m ≤ 20) :
    2 ≤ nextPrimeTwoPow m ∧ a (nextPrimeTwoPow m) = 2^m := by
  apply occurs m hm
  intro k hk hn hs _
  obtain ⟨c,_,hc,rest⟩ := recover hs hn
  let s := σ 1 (c^2)
  let D := 2^(((s-1)/(s-c^2)).log2)
  let T := D*c^2
  let C := T - (D-1)*s
  let p := T/C
  let W := T%C
  let E := 1 + (p-1)*((C-1)/W)
  let n := (D/2)*(E*c^2)
  change 2 ≤ D ∧ p.Prime ∧ 5 ≤ p ∧ (∀ q ∈ c.primeFactors, q < p) ∧
    0 < W ∧ (C-1) % (W*(p+1)) = 0 ∧ n = k ∧
    ∃ f : ℕ, 0 < f ∧ E = p^(2*f) at rest
  obtain ⟨hd,_,hp,_,_,_,he,f,hf,hE⟩ := rest
  have ep : 5^2 ≤ E := by
    rw [hE]
    exact (Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have low : 1*(5^2*257^2) ≤ k := by
    rw [←he]
    exact Nat.mul_le_mul (by omega : 1 ≤ D/2) (Nat.mul_le_mul ep (Nat.pow_le_pow_left hc 2))
  have high := hk.trans_le (Nat.pow_le_pow_right (by decide) h20)
  omega

/-- A square as the last prime power. All quantities are computed from c. -/
def H1 : Prop := ∀ c : ℕ, Odd c → 257 ≤ c →
    let s := σ 1 (c^2)
    let D := 2^(((s-1)/(s-c^2)).log2)
    let T := D*c^2
    let C := T - (D-1)*s
    let p := T/C
    let W := T%C
    let E := 1 + (p-1)*((C-1)/W)
    let n := (D/2)*(E*c^2)
    2 ≤ D → p.Prime → 5 ≤ p → (∀ q ∈ c.primeFactors, q < p) →
    0 < W → (C-1) % (W*(p+1)) = 0 →
    E = p^2 → 2*n ≤ nextPrimeTwoPow (n.log2+1)

/-- A fourth or higher even power. There is no free exponent or scale. -/
def H2 : Prop := ∀ c : ℕ, Odd c → 257 ≤ c →
    let s := σ 1 (c^2)
    let D := 2^(((s-1)/(s-c^2)).log2)
    let T := D*c^2
    let C := T - (D-1)*s
    let p := T/C
    let W := T%C
    let E := 1 + (p-1)*((C-1)/W)
    let n := (D/2)*(E*c^2)
    2 ≤ D → p.Prime → 5 ≤ p → (∀ q ∈ c.primeFactors, q < p) →
    0 < W → (C-1) % (W*(p+1)) = 0 →
    let e := Nat.log p E
    4 ≤ e → Even e → E = p^e → 2*n ≤ nextPrimeTwoPow (n.log2+1)

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R2.H1 := by
  intro h1 h2 m hm
  apply occurs m hm
  intro k hk hn hs ho
  obtain ⟨c,hodd,hc,rest⟩ := recover hs hn
  let s := σ 1 (c^2)
  let D := 2^(((s-1)/(s-c^2)).log2)
  let T := D*c^2
  let C := T - (D-1)*s
  let p := T/C
  let W := T%C
  let E := 1 + (p-1)*((C-1)/W)
  let n := (D/2)*(E*c^2)
  change 2 ≤ D ∧ p.Prime ∧ 5 ≤ p ∧ (∀ q ∈ c.primeFactors, q < p) ∧
    0 < W ∧ (C-1) % (W*(p+1)) = 0 ∧ n = k ∧
    ∃ f : ℕ, 0 < f ∧ E = p^(2*f) at rest
  obtain ⟨hd,hp,h5,hall,hw,hmod,he,f,hf,hE⟩ := rest
  have index : k.log2+1 = m := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have lo : 2^t ≤ k := by rw [pow_succ] at ho; omega
    have hk0 := Nat.two_pow_pos t
    rw [(Nat.log2_eq_iff (by omega : k ≠ 0)).mpr ⟨lo,hk⟩]
  suffices 2*n ≤ nextPrimeTwoPow (n.log2+1) by rwa [he,index] at this
  by_cases hf1 : f = 1
  · apply h1 c hodd hc hd hp h5 hall hw hmod
    simpa [hf1] using hE
  · have logE : Nat.log p E = 2*f := by rw [hE,Nat.log_pow hp.one_lt]
    have h4 : 4 ≤ Nat.log p E := by omega
    have ev : Even (Nat.log p E) := ⟨f,by omega⟩
    apply h2 c hodd hc hd hp h5 hall hw hmod h4 ev
    change E = p^Nat.log p E
    rwa [logE]

end OMA.R_OeisA215926_conjecture_2_R2_H1_R2
