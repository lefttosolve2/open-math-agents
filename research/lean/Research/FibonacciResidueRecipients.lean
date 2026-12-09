import Research.SharedFibonacciRanks
import Research.FibonacciPrimePowerLayers

/-! The Fibonacci residue at an odd index detects prime-power layers which need
a prime congruent to two modulo three. The rank and payment counts use the
same definition of a primitive Fibonacci divisor as the other two modules. -/

namespace FibonacciResidueRecipients
open FibonacciRecipientPacking

private theorem fib_eight (n : ℕ) : (n+8).fib % 3 = n.fib % 3 := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [show (n+2)+8 = (n+8)+2 by omega, Nat.fib_add_two (n:=n+8), Nat.fib_add_two (n:=n),
      Nat.add_mod, a, show n+8+1=n+1+8 by omega,b,← Nat.add_mod]

private theorem fib_eight_mul (k r : ℕ) : (8*k+r).fib % 3 = r.fib % 3 := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 8*(k+1)+r=(8*k+r)+8 by omega, fib_eight, ih]

theorem fibonacci_mod_three (n : ℕ) : n.fib % 3 = (n%8).fib % 3 := by
  conv_lhs => rw [show n=8*(n/8)+n%8 by omega]
  exact fib_eight_mul ..

/-- Multiplying any odd index by 3 or 5 modulo 8 reverses its nonzero Fibonacci residue. -/
theorem fibonacci_flip {d l : ℕ} (odd : d%2=1) (neg : l%8=3 ∨ l%8=5) :
    (d*l).fib % 3 = (2*d.fib) % 3 ∧ d.fib % 3 ≠ 0 := by
  rw [fibonacci_mod_three (d*l), Nat.mul_mod d l 8,
    Nat.mul_mod 2 d.fib 3, fibonacci_mod_three d]
  have dr : d%8 = 1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 := by omega
  rcases dr with h|h|h|h <;> rcases neg with ln|ln <;> rw [h,ln] <;> decide

private theorem prime_two_mod_three {c : ℕ} (neg : c%3=2) :
    ∃ b, b.Prime ∧ b ∣ c ∧ b%3=2 := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases prime : c.Prime
    · exact ⟨c,prime,dvd_refl c,neg⟩
    obtain ⟨x,y,xl,yl,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ c)).mp prime
    rw [Nat.mul_mod] at neg
    by_cases hx : x%3=2
    · obtain ⟨b,bp,bd,bn⟩ := ih x xl hx
      exact ⟨b,bp,bd.trans (dvd_mul_right ..),bn⟩
    · have xm := Nat.mod_lt x (by decide : 0 < 3)
      have ym := Nat.mod_lt y (by decide : 0 < 3)
      have hy : y%3=2 := by
        by_contra hn
        interval_cases h : x%3 <;> interval_cases h' : y%3 <;> omega
      obtain ⟨b,bp,bd,bn⟩ := ih y yl hy
      exact ⟨b,bp,bd.trans (dvd_mul_left ..),bn⟩

/-- The exact Fibonacci quotient always contains a prime which is two modulo three. -/
theorem negative_prime_in_layer {d l : ℕ} (odd : d%2=1) (neg : l%8=3 ∨ l%8=5) :
    ∃ b, b.Prime ∧ b%3=2 ∧ b ∣ (d*l).fib / d.fib := by
  obtain ⟨flip, nz⟩ := fibonacci_flip odd neg
  have dv := Nat.fib_dvd d (d*l) (dvd_mul_right d l)
  let c := (d*l).fib / d.fib
  have eqn : c*d.fib = (d*l).fib := Nat.div_mul_cancel dv
  rw [← eqn, Nat.mul_mod, Nat.mul_mod 2] at flip
  have ha := Nat.mod_lt d.fib (by decide : 0 < 3)
  have hc := Nat.mod_lt c (by decide : 0 < 3)
  have hm : c%3=2 := by
    interval_cases h : c%3 <;> interval_cases h' : d.fib%3 <;> omega
  obtain ⟨b,bp,bd,bn⟩ := prime_two_mod_three hm
  exact ⟨b,bp,bn,bd⟩

/-- The negative prime forced in each eligible prime-power layer has that exact rank. -/
theorem negative_primitive {l : ℕ} (lp : l.Prime) (big : 5 < l) (neg : l%8=3 ∨ l%8=5)
    (k : ℕ) : ∃ b, b.Prime ∧ 2 < b ∧ b%3=2 ∧ PrimitiveAt b (l^(k+1)) := by
  have odd := lp.odd_of_ne_two (by omega)
  have c := FibonacciPrimePowerLayers.prime_power_layer_coprime lp odd (by omega) k
  obtain ⟨b,bp,bn,bd⟩ := negative_prime_in_layer (Nat.odd_iff.mp (odd.pow (n:=k))) neg
  rw [←pow_succ] at bd
  have pos := pow_pos lp.pos k
  have divides : b ∣ (l^(k+1)).fib :=
    bd.trans (Nat.div_dvd_of_dvd (Nat.fib_dvd _ _ (pow_dvd_pow l (by omega : k≤k+1))))
  have old : ¬ b ∣ (l^k).fib := fun h => bp.ne_one (Nat.eq_one_of_dvd_coprimes c h bd)
  have size : 3 < l^(k+1) := by rw [pow_succ]; nlinarith
  have pr : PrimitiveAt b (l^(k+1)) := by
    refine ⟨by omega,divides,?_⟩
    intro d dp dl prev
    let g := d.gcd (l^(k+1))
    obtain ⟨r,rl,eq⟩ := (Nat.dvd_prime_pow lp).mp (Nat.gcd_dvd_right d (l^(k+1)))
    have lt : r ≤ k := by
      have t := Nat.le_of_dvd dp (Nat.gcd_dvd_left d (l^(k+1)))
      by_contra hn
      have eqr : r=k+1 := by omega
      rw [eqr] at eq
      omega
    have bg : b ∣ g.fib := by
      dsimp [g]; rw [Nat.fib_gcd]; exact Nat.dvd_gcd prev divides
    apply old
    exact bg.trans (Nat.fib_dvd _ _ (by dsimp [g]; rw [eq]; exact pow_dvd_pow _ lt))
  have nb : b ≠ 2 := by
    rintro rfl
    exact pr.2.2 3 (by decide) size (by decide)
  have := bp.two_le
  exact ⟨b,bp,by omega,bn,pr⟩

def negativeIndexPrimes (m : ℕ) := m.primeFactors.filter (fun l => 5 < l ∧ (l%8=3 ∨ l%8=5))

/-- Even with unrestricted exterior primes, each occurrence of a prime greater
than five in the two negative residue classes needs its own repeated recipient. -/
theorem negative_index_budget {h k : ℕ} (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (S : Finset ℕ)
    (paid : ∀ b : ℕ, b.Prime → 2 < b → b%3=2 → (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ S) :
    (∑ l ∈ negativeIndexPrimes (h*k), (h*k).factorization l) ≤ S.card := by
  classical
  let A := (negativeIndexPrimes (h*k)).sigma fun l => Finset.range ((h*k).factorization l)
  have data (a : A) :
      a.val.1.Prime ∧ 5<a.val.1 ∧ (a.val.1%8=3 ∨ a.val.1%8=5) ∧
      a.val.1^(a.val.2+1) ∣ h*k := by
    have ⟨left,right⟩ := Finset.mem_sigma.mp a.property
    have ⟨mem,big,neg⟩ := Finset.mem_filter.mp left
    have prime := Nat.prime_of_mem_primeFactors mem
    exact ⟨prime,big,neg,(prime.pow_dvd_iff_le_factorization (by positivity)).mpr
      (Finset.mem_range.mp right)⟩
  have witness (a : A) : ∃ b ∈ S, PrimitiveAt b (a.val.1^(a.val.2+1)) := by
    obtain ⟨lp,big,neg,dv⟩ := data a
    obtain ⟨b,bp,big',bn,pr⟩ := negative_primitive lp big neg a.val.2
    refine ⟨b,paid b bp big' bn ?_,pr⟩
    by_cases dl : a.val.1 ∣ h
    · have dk : ¬ a.val.1 ∣ k := fun e => lp.ne_one (Nat.eq_one_of_dvd_coprimes cop dl e)
      have only := (lp.coprime_pow_of_not_dvd (m:=a.val.2+1) dk).symm.dvd_mul_right.mp dv
      exact Or.inl (pr.2.1.trans (Nat.fib_dvd _ _ only))
    · have only := (lp.coprime_pow_of_not_dvd (m:=a.val.2+1) dl).symm.dvd_mul_left.mp dv
      exact Or.inr (pr.2.1.trans (Nat.fib_dvd _ _ only))
  let f (a : A) : S := ⟨(witness a).choose,(witness a).choose_spec.1⟩
  have inj : Function.Injective f := by
    intro a b eq
    have same := congrArg Subtype.val eq
    change (witness a).choose = (witness b).choose at same
    have first := (witness a).choose_spec.2
    rw [same] at first
    have val := (data a).1.pow_inj (data b).1 (first.unique (witness b).choose_spec.2)
    apply Subtype.ext
    exact Sigma.ext val.1 (heq_of_eq val.2)
  simpa [A,Finset.card_sigma] using Fintype.card_le_of_injective f inj

/-- The four reserved bases are the two bounded donors and the reciprocal-square pair.
The leading two accounts for one factor three in each residual index. -/
theorem negative_index_bound_55 {h k : ℕ} (hp : 0<h) (kp : 0<k) (cop : h.Coprime k)
    (S reserved : Finset ℕ) (sub : reserved ⊆ S) (four : 4 ≤ reserved.card) (cap : S.card ≤ 57)
    (paid : ∀ b : ℕ, b.Prime → 2 < b → b%3=2 →
      (b ∣ h.fib ∨ b ∣ k.fib) → b ∈ S \ reserved) :
    2 + (∑ l ∈ negativeIndexPrimes (h*k), (h*k).factorization l) ≤ 55 := by
  have count := negative_index_budget hp kp cop (S \ reserved) paid
  have slots := Finset.card_sdiff_add_card_eq_card sub
  omega

private def allowed (r : ℕ) : Bool :=
  !(decide (2∣r+2) || decide (3∣r+2) || decide (3∣r+4) ||
    decide (5∣r+2) || decide (5∣r+4) || decide (5∣r) || decide (5∣r+6) ||
    decide (9∣r) || decide (9∣r+6))

private theorem residue_table : ∀ r : Fin 90, allowed r = true → r.val=87 := by
  decide +kernel

/-- The two excluded divisibility directions from the exact branch lie at Fibonacci
indices 5 and 9. Splitting the five consecutive odd coefficients gives the residue 89. -/
theorem square_pair_index_mod_ninety {i : ℕ} (ip : i.Prime) (jp : (i+2).Prime)
    (lower : 5 < i)
    (fiveL : ¬ 5 ∣ (i-2).fib) (fiveR : ¬ 5 ∣ (i+4).fib)
    (sevL : ¬ 17 ∣ (i-2).fib) (sevR : ¬ 17 ∣ (i+4).fib) : i%90=89 := by
  have transfer (p d k : ℕ) (h : p ∣ d.fib) (block : ¬p ∣ k.fib) : ¬d∣k :=
    fun dv => block (h.trans (Nat.fib_dvd d k dv))
  have fl := transfer 5 5 (i-2) (by decide) fiveL
  have fr := transfer 5 5 (i+4) (by decide) fiveR
  have nl := transfer 17 9 (i-2) (by decide) sevL
  have nr := transfer 17 9 (i+4) (by decide) sevR
  have no_div (q : ℕ) (qp : q.Prime) (hs : q < i) : ¬q∣i ∧ ¬q∣i+2 := by
    constructor
    · exact fun hd => (ip.eq_one_or_self_of_dvd q hd).elim qp.ne_one (by omega)
    · exact fun hd => (jp.eq_one_or_self_of_dvd q hd).elim qp.ne_one (by omega)
  obtain ⟨f₁,f₂⟩ := no_div 5 (by decide) lower
  obtain ⟨t₁,t₂⟩ := no_div 3 (by decide) (by omega)
  have ⟨two, _⟩ := no_div 2 (by decide) (by omega)
  let j := i-2
  have hi : i = j+2 := by dsimp [j]; omega
  have shift (k d : ℕ) (hd : d∣90) (hn : ¬ d∣j+k) : ¬ d∣j%90+k :=
    fun h => hn (((Nat.mod_modEq j 90).add_right k).dvd_iff hd |>.mp h)
  have pass : allowed (j%90) = true := by
    simp only [allowed,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨shift 2 2 (by decide) (by rwa [←hi]),shift 2 3 (by decide) (by rwa [←hi])⟩,
      shift 4 3 (by decide) (by rwa [show j+4=i+2 by omega])⟩,
      shift 2 5 (by decide) (by rwa [←hi])⟩,
      shift 4 5 (by decide) (by rwa [show j+4=i+2 by omega])⟩,
      by simpa using shift 0 5 (by decide) (by simpa [j] using fl)⟩,
      shift 6 5 (by decide) (by rwa [show j+6=i+4 by omega])⟩,
      by simpa using shift 0 9 (by decide) (by simpa [j] using nl)⟩,
      shift 6 9 (by decide) (by rwa [show j+6=i+4 by omega])⟩
  have h := residue_table ⟨j%90,Nat.mod_lt _ (by decide)⟩ pass
  change j%90=87 at h
  rw [hi,Nat.add_mod,h]

/-- A source congruent to two modulo three must have even exponent if another
source already pays the unique factor three. A square-row recipient of this
residue class is five modulo twelve. -/
theorem negative_recipient_shape {b x e : ℕ} (bp : b.Prime) (odd : 2<b)
    (negative : b%3=2) (square : b ∣ x^2+1) (threeUsed : ¬3 ∣ b^e+1) :
    b%12=5 ∧ Even e := by
  have modFour := square_row_mod_four bp odd square
  constructor
  · have table : ∀ r : Fin 12, r.val%3=2 → r.val%4=1 → r.val=5 := by decide
    exact table ⟨b%12,Nat.mod_lt _ (by decide)⟩
      (by rwa [Nat.mod_mod_of_dvd b (by decide : 3 ∣ 12)])
      (by rwa [Nat.mod_mod_of_dvd b (by decide : 4 ∣ 12)])
  · by_contra hn
    have he := Nat.not_even_iff_odd.mp hn
    have chain : b+1 ∣ b^e+1 := by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow b 1
    exact threeUsed ((show 3 ∣ b+1 by omega).trans chain)

/-- With exactly one factor three on each side, the earlier 769 equality
classification yields an upper bound of 768 under the same divisor estimates. -/
theorem singleton_multiplicity_le_768 {h k Y Z : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hZ : 0 < Z) (fh : ¬3 ∣ h) (fk : ¬3 ∣ k)
    (cut : 3*Z ≤ Y) (hs : h^2 ≤ Z^59) (ks : k^2 ≤ Z^59)
    (budget : smallDivisorCount (3*h) Y + smallDivisorCount (3*k) Y ≤ 53) :
    (3*h).primeFactorsList.length+(3*k).primeFactorsList.length ≤ 768 := by
  obtain ⟨bound,exactCase⟩ := two_multiplicities_le_769_and_equality (v:=1) (w:=1)
    (by decide) (by decide) hh hk hZ fh fk (by simpa using cut) (by simpa using cut)
    hs ks (by simpa using budget)
  simp only [pow_one] at bound exactCase
  by_contra hn
  obtain ⟨p,hp,wrong⟩ := exactCase (by omega)
  rcases wrong with h'|h' <;> omega

end FibonacciResidueRecipients

#print axioms FibonacciResidueRecipients.negative_prime_in_layer
#print axioms FibonacciResidueRecipients.square_pair_index_mod_ninety
#print axioms FibonacciResidueRecipients.negative_primitive
#print axioms FibonacciResidueRecipients.negative_index_budget
#print axioms FibonacciResidueRecipients.negative_recipient_shape
#print axioms FibonacciResidueRecipients.singleton_multiplicity_le_768
#print axioms FibonacciResidueRecipients.negative_index_bound_55
