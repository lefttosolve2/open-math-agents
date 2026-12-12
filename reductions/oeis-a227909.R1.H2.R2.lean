import OMAReductions.R_oeis_a227909_R1

-- Reduction oeis-a227909.R1.H2.R2 of step oeis-a227909.R1.H2
-- Credit: @vovakirdan
/-!
## A symmetric large-prime-factor test for the ordered problem

The two companions of an unordered Goldbach pair multiply to
(pq)^2 + 4 - (2n)^2. For p,q at least 7 both companions lie below
8pq/7 and above pq/4. Neither is divisible by 2 or 3. Away from
multiples of 5 neither is divisible by 5 either. This creates a gap
between possible proper prime divisors and the companions themselves.

The same dichotomy appears at the local level. For any finite set
of sieve primes, an explicit integer displacement d makes n+d, n-d
and the forward companion nonzero modulo all of them. The reflected
companion can be made nonzero simultaneously exactly when 5 does
not divide n, if the sieve includes 5. This says nothing about the
size of d. The two remaining global conditions are open.
-/
namespace OMA.R_oeis_a227909_R1_H2_R2

private lemma cleared {x : ℕ} (h : x.Prime) {p : ℕ} (p2 : 2 ≤ p) (le : p < x) :
    (x : ZMod p) ≠ 0 := by
  intro eq
  have := (Nat.dvd_prime h).mp ((ZMod.natCast_eq_zero_iff x p).mp eq)
  omega

private lemma form {p q : ℕ} (lo : 3 ≤ p) :
    (p-1)*(q+1)-1 + q + 2 = p*q + p := by
  have h : 0 < (p-1)*(q+1) := Nat.mul_pos (by omega) (by omega)
  have e : (p-1)*(q+1) + (q+1) = p*(q+1) := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  rw [mul_add p,mul_one] at e
  omega

private lemma cast_form {p q : ℕ} (lo : 3 ≤ p) (m : ℕ) :
    (((p-1)*(q+1)-1 : ℕ) : ZMod m) = (p:ZMod m)*q+p-q-2 := by
  have e := congrArg (fun x : ℕ => (x : ZMod m)) (form (q:=q) lo)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul] at e
  linear_combination e

/-- For primes above 5 the two companions have no prime divisor below
5. A factor 5 is possible exactly on multiples of 5 of the midpoint,
with the losing orientation determined by the first residue. -/
theorem wheel {n p q : ℕ} (sum : p+q=2*n) (hp : p.Prime) (hq : q.Prime)
    (lp : 7 ≤ p) (lq : 7 ≤ q) :
    let a := (p-1)*(q+1)-1
    ¬2 ∣ a ∧ ¬3 ∣ a ∧
      (5 ∣ a ↔ 5 ∣ n ∧ ((p:ZMod 5) = 3 ∨ (p:ZMod 5) = 4)) := by
  intro a
  have test2 : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x*y+x-y-2 ≠ 0 := by decide
  have test3 : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x*y+x-y-2 ≠ 0 := by decide
  have test5 : ∀ x y z : ZMod 5, x ≠ 0 → y ≠ 0 → x+y=2*z →
      (x*y+x-y-2 = 0 ↔ z = 0 ∧ (x = 3 ∨ x = 4)) := by decide +kernel
  have eq : (p:ZMod 5)+q=2*(n:ZMod 5) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun x : ℕ => (x:ZMod 5)) sum
  unfold a
  rw [← ZMod.natCast_eq_zero_iff _ 2,← ZMod.natCast_eq_zero_iff _ 3,
    ← ZMod.natCast_eq_zero_iff _ 5,← ZMod.natCast_eq_zero_iff n 5,
    cast_form (by omega : 3 ≤ p) 2,cast_form (by omega : 3 ≤ p) 3,cast_form (by omega : 3 ≤ p) 5]
  exact ⟨test2 _ _ (cleared hp (by decide) (by omega)) (cleared hq (by decide) (by omega)),
    test3 _ _ (cleared hp (by decide) (by omega)) (cleared hq (by decide) (by omega)),
    test5 _ _ _ (cleared hp (by decide) (by omega)) (cleared hq (by decide) (by omega)) eq⟩

private lemma bounds {p q : ℕ} (lp : 7 ≤ p) (lq : 7 ≤ q) :
    p*q < 4*((p-1)*(q+1)-1) ∧ 7*((p-1)*(q+1)-1) < 8*(p*q) := by
  have e := form (p:=p) (q:=q) (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_right q lp, Nat.mul_le_mul_left p lq]

theorem symmetric_product {n p q : ℕ} (sum : p+q=2*n) (lp : 3 ≤ p) (lq : 3 ≤ q) :
    ((p-1)*(q+1)-1)*((q-1)*(p+1)-1) = (p*q)^2+4-(2*n)^2 := by
  have h : ((p-1)*(q+1)-1)*((q-1)*(p+1)-1)+(2*n)^2 = (p*q)^2+4 := by
    zify
    have e := form (p:=p) (q:=q) lp
    have f := form (p:=q) (q:=p) lq
    zify at e f sum
    linear_combination
      ((↑((q-1)*(p+1)-1 : ℕ) : ℤ)) * e +
      ((p:ℤ)*q+p-q-2) * f - ((p:ℤ)+q+2*n) * sum
  omega

private theorem large_dvd {n p q r : ℕ} (sum : p+q=2*n) (hp : p.Prime) (hq : q.Prime)
    (lp : 7 ≤ p) (lq : 7 ≤ q) (hr : r.Prime)
    (big : p*q < (if 5 ∣ n then 4 else 6)*r)
    (dv : r ∣ (p-1)*(q+1)-1) : ((p-1)*(q+1)-1).Prime := by
  obtain ⟨low,high⟩ := bounds lp lq
  obtain ⟨two,three,five⟩ := wheel sum hp hq lp lq
  obtain ⟨k,eq⟩ := dv
  have zero : 0 < k := by
    by_contra! h
    rw [eq,show k = 0 by omega,mul_zero] at low
    omega
  by_cases one : k = 1
  · rw [eq,one,mul_one]; exact hr
  have dk : k ∣ (p-1)*(q+1)-1 := ⟨r,eq.trans (mul_comm _ _)⟩
  have k2 : ¬2 ∣ k := fun h => two (h.trans dk)
  have k3 : ¬3 ∣ k := fun h => three (h.trans dk)
  rw [eq] at high
  split at big
  next h =>
    have f : 5 ≤ k := by omega
    nlinarith [Nat.mul_le_mul_left r f]
  next h =>
    have k5 : ¬ 5 ∣ k := fun d => h (five.mp (d.trans dk)).1
    have f : 7 ≤ k := by
      by_contra! hsmall
      interval_cases k <;> contradiction
    nlinarith [Nat.mul_le_mul_left r f]

theorem large_factor_iff {n p q : ℕ} (sum : p+q=2*n) (hp : p.Prime) (hq : q.Prime)
    (lp : 7 ≤ p) (lq : 7 ≤ q) :
    (((p-1)*(q+1)-1).Prime ∨ ((q-1)*(p+1)-1).Prime) ↔
      ∃ r : ℕ, r.Prime ∧ p*q < (if 5 ∣ n then 4 else 6)*r ∧ r ∣ (p*q)^2+4-(2*n)^2 := by
  rw [← symmetric_product sum (by omega) (by omega)]
  have rev : q+p = 2*n := (add_comm _ _).trans sum
  constructor
  · rintro (a|a)
    · exact ⟨_,a,by split <;> have := (bounds lp lq).1 <;> omega,dvd_mul_right _ _⟩
    · exact ⟨_,a,by rw [mul_comm p]; split <;> have := (bounds lq lp).1 <;> omega,
        dvd_mul_left _ _⟩
  · rintro ⟨r,hr,big,dvd⟩
    rcases hr.dvd_mul.mp dvd with a|b
    · exact Or.inl (large_dvd sum hp hq lp lq hr big a)
    · rw [mul_comm p] at big
      exact Or.inr (large_dvd rev hq hp lq lp hr big b)

private theorem small_cast {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  intro h
  exact ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h))

/-- The same integer displacement avoids every prime up to B at once,
including for the reflected companion except for the forced factor 5.
This is a local statement. No size bound on the displacement is claimed. -/
theorem finite_sieve (n B : ℕ) :
    ∃ z : ℤ, ∀ p : ℕ, p.Prime → p ≤ B →
      let x : ZMod p := n
      let d : ZMod p := z
      x+d ≠ 0 ∧ x-d ≠ 0 ∧ x^2-1-(d-1)^2 ≠ 0 ∧
        (x^2-1-(d+1)^2 = 0 ↔ p = 5 ∧ 5 ∣ n) := by
  refine ⟨1 - ((n:ℤ)*((n:ℤ)^2-2))^B.factorial,?_⟩
  intro p hp le x d
  let _ : Fact p.Prime := ⟨hp⟩
  have shift : d = 1 - (x*(x^2-2))^B.factorial := by
    unfold d x
    push_cast
    rfl
  by_cases zero : x*(x^2-2) = 0
  · rw [zero,zero_pow (Nat.factorial_pos B).ne',sub_zero] at shift
    rw [shift]
    rcases mul_eq_zero.mp zero with h|h
    · have h5 : (5:ZMod p) = 0 ↔ p = 5 ∧ 5 ∣ n := by
        have hpn := (ZMod.natCast_eq_zero_iff n p).mp h
        rw [← Nat.cast_ofNat (R := ZMod p) (n:=5),ZMod.natCast_eq_zero_iff,
          Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)]
        exact ⟨fun e => ⟨e,by rwa [← e]⟩,And.left⟩
      rw [h,show (0:ZMod p)^2-1-(1+1)^2 = -5 by ring]
      simpa using h5
    · have hsq := sub_eq_zero.mp h
      have n3 : p ≠ 3 := by
        intro e
        have test : ∀ a : ZMod 3, a^2 ≠ 2 := by decide
        subst p
        exact test _ hsq
      have nz : (3:ZMod p) ≠ 0 := by
        simpa using small_cast hp (by decide : Nat.Prime 3) n3
      have not5 : ¬(p = 5 ∧ 5 ∣ n) := by
        rintro ⟨e,dv⟩
        have test : ∀ a : ZMod 5, a^2 ≠ 2 := by decide
        subst p
        exact test _ hsq
      have no : (1:ZMod p) ≠ 2 := by
        intro eq
        have : (1:ZMod p) = 0 := by linear_combination -eq
        exact one_ne_zero this
      refine ⟨?_,?_,?_,?_⟩
      · intro e
        have hx : x = -1 := eq_neg_of_add_eq_zero_left e
        rw [hx] at hsq
        exact no (by simpa using hsq)
      · intro e
        rw [sub_eq_zero.mp e] at hsq
        exact no (by simpa using hsq)
      · rw [hsq,show (2:ZMod p)-1-(1-1)^2 = 1 by ring]
        exact one_ne_zero
      · rw [hsq,show (2:ZMod p)-1-(1+1)^2 = -3 by ring]
        simp [nz,not5]
  have div : p-1 ∣ B.factorial := Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)
  have he : (x*(x^2-2))^B.factorial = 1 := by
    obtain ⟨k,ek⟩ := div
    rw [ek,pow_mul,ZMod.pow_card_sub_one_eq_one zero,one_pow]
  rw [he,sub_self] at shift
  have hn := left_ne_zero_of_mul zero
  have hs := right_ne_zero_of_mul zero
  have bad : ¬(p=5 ∧ 5 ∣ n) := by
    rintro ⟨e,dv⟩
    exact hn ((ZMod.natCast_eq_zero_iff n p).mpr (by rwa [e]))
  rw [shift,show x^2-1-(0-1)^2 = x^2-2 by ring,show x^2-1-(0+1)^2 = x^2-2 by ring]
  simp [hn,hs,bad]

/-- Joint admissibility fails only for multiples of five. -/
theorem joint_iff (n : ℕ) :
    (∀ B : ℕ, ∃ z : ℤ, ∀ p : ℕ, p.Prime → p ≤ B →
      let x : ZMod p := n
      let d : ZMod p := z
      x+d ≠ 0 ∧ x-d ≠ 0 ∧ x^2-1-(d-1)^2 ≠ 0 ∧ x^2-1-(d+1)^2 ≠ 0) ↔ ¬ 5 ∣ n := by
  constructor
  · intro yes bad
    obtain ⟨z,h⟩ := yes 5
    have e := h 5 (by decide) le_rfl
    have hn := (ZMod.natCast_eq_zero_iff n 5).mpr bad
    dsimp only at e
    rw [hn] at e
    have test : ∀ d : ZMod 5, ¬ (0+d ≠ 0 ∧ 0-d ≠ 0 ∧ 0^2-1-(d-1)^2 ≠ 0 ∧
        0^2-1-(d+1)^2 ≠ 0) := by decide
    exact test _ e
  · intro h B
    obtain ⟨z,hz⟩ := finite_sieve n B
    refine ⟨z,fun p hp le => ?_⟩
    obtain ⟨a,b,c,e⟩ := hz p hp le
    exact ⟨a,b,c,fun d => h (e.mp d).2⟩

private theorem sort_pair {n : ℕ} (hn : 1001 < n) :
    (∃ p q : ℕ, p+q=2*n ∧ p.Prime ∧ q.Prime ∧ ((p-1)*(q+1)-1).Prime) ↔
    ∃ p q : ℕ, p+q=2*n ∧ p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p ≤ q ∧
      (((p-1)*(q+1)-1).Prime ∨ ((q-1)*(p+1)-1).Prime) := by
  constructor
  · rintro ⟨p,q,e,a,b,c⟩
    have ad := a.eq_two_or_odd
    have ap := a.two_le
    have bd := b.eq_two_or_odd
    have bp := b.two_le
    rcases le_total p q with l|l
    · exact ⟨p,q,e,a,b,by omega,l,Or.inl c⟩
    exact ⟨q,p,by omega,b,a,by omega,l,Or.inr c⟩
  rintro ⟨p,q,e,a,b,_,_,c|c⟩
  · exact ⟨p,q,e,a,b,c⟩
  exact ⟨q,p,by omega,b,a,c⟩

private lemma three {n q : ℕ} (h : 3+q=2*n) (l : 3 ≤ q) :
    (3-1)*(q+1)-1 = 4*n-5 ∧ (q-1)*(3+1)-1 = 8*n-17 := by omega

private lemma five {n q : ℕ} (h : 5+q=2*n) (l : 5 ≤ q) :
    (5-1)*(q+1)-1 = 8*n-17 ∧ (q-1)*(5+1)-1 = 12*n-37 := by omega

theorem characterize {n : ℕ} (hn : 1001 < n) :
    (∃ p q : ℕ, p+q=2*n ∧ p.Prime ∧ q.Prime ∧ ((p-1)*(q+1)-1).Prime) ↔
    ((2*n-3).Prime ∧ ((4*n-5).Prime ∨ (8*n-17).Prime)) ∨
    ((2*n-5).Prime ∧ ((8*n-17).Prime ∨ (12*n-37).Prime)) ∨
    (n.Prime ∧ (n^2-2).Prime) ∨
    ∃ p q r : ℕ, 7 ≤ p ∧ p < q ∧ p+q=2*n ∧ p.Prime ∧ q.Prime ∧
      r.Prime ∧ p*q < (if 5 ∣ n then 4 else 6)*r ∧ r ∣ (p*q)^2+4-(2*n)^2 := by
  have diag : (n-1)*(n+1)-1 = n^2-2 := by
    have e := form (p:=n) (q:=n) (by omega)
    rw [sq]
    omega
  rw [sort_pair hn]
  constructor
  · rintro ⟨p,q,e,a,b,lo,le,h⟩
    by_cases h3 : p = 3
    · subst p
      obtain ⟨l,r⟩ := three e le
      rw [l,r] at h
      exact Or.inl ⟨by rwa [show 2*n-3=q by omega],h⟩
    by_cases h5 : p = 5
    · subst p
      obtain ⟨l,r⟩ := five e le
      rw [l,r] at h
      exact Or.inr (Or.inl ⟨by rwa [show 2*n-5=q by omega],h⟩)
    by_cases eq : p = q
    · have hpn : p = n := by omega
      subst q
      subst p
      rw [diag, or_self] at h
      exact Or.inr (Or.inr (Or.inl ⟨a,h⟩))
    have l : 7 ≤ p := by have := a.eq_two_or_odd; omega
    obtain ⟨r,hp,gt,dv⟩ := (large_factor_iff e a b l (by omega)).mp h
    exact Or.inr (Or.inr (Or.inr ⟨p,q,r,l,by omega,e,a,b,hp,gt,dv⟩))
  · rintro (⟨b,h⟩|⟨b,h⟩|⟨a,b⟩|⟨p,q,r,l,lt,e,a,b,rp,gt,dv⟩)
    · have e : 3+(2*n-3) = 2*n := by omega
      obtain ⟨h1,h2⟩ := three e (by omega)
      exact ⟨3,_,e,Nat.prime_three,b,le_rfl,by omega,by rwa [h1,h2]⟩
    · have e : 5+(2*n-5) = 2*n := by omega
      obtain ⟨h1,h2⟩ := five e (by omega)
      exact ⟨5,_,e,by decide,b,by omega,by omega,by rwa [h1,h2]⟩
    · exact ⟨n,n,by omega,a,a,by omega,le_rfl,Or.inl (by rwa [diag])⟩
    · exact ⟨p,q,e,a,b,by omega,lt.le,(large_factor_iff e a b l (by omega)).mpr ⟨r,rp,gt,dv⟩⟩

/-- The locally obstructed class. Apart from one explicit linear pair,
it suffices to find a prime factor exceeding one quarter of pq. -/
def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → 5 ∣ n →
    ¬ ((2*n-3).Prime ∧ (8*n-17).Prime) →
    ∃ p q r : ℕ, 7 ≤ p ∧ p < q ∧ p+q=2*n ∧ p.Prime ∧ q.Prime ∧
      r.Prime ∧ p*q < 4*r ∧ r ∣ (p*q)^2+4-(2*n)^2

/-- Away from multiples of five one sixth suffices, and small or
diagonal witnesses are accounted for separately. -/
def H2 : Prop :=
  ∀ n : ℕ, 1001 < n → ¬ 5 ∣ n →
    ¬ ((2*n-3).Prime ∧ ((4*n-5).Prime ∨ (8*n-17).Prime)) →
    ¬ ((2*n-5).Prime ∧ ((8*n-17).Prime ∨ (12*n-37).Prime)) →
    ¬ (n.Prime ∧ (n^2-2).Prime) →
    ∃ p q r : ℕ, 7 ≤ p ∧ p < q ∧ p+q=2*n ∧ p.Prime ∧ q.Prime ∧
      r.Prime ∧ p*q < 6*r ∧ r ∣ (p*q)^2+4-(2*n)^2

theorem main : H1 → H2 → OMA.R_oeis_a227909_R1.H2 := by
  intro hit miss n _ hn
  apply (characterize hn).mpr
  by_cases f : 5 ∣ n
  · rw [if_pos f]
    by_cases small : (2*n-3).Prime ∧ (8*n-17).Prime
    · exact Or.inl ⟨small.1,Or.inr small.2⟩
    exact Or.inr (Or.inr (Or.inr (hit n hn f small)))
  rw [if_neg f]
  by_contra bad
  obtain ⟨a,b,c,rest⟩ := (not_or.mp bad).imp id
    (fun h => (not_or.mp h).imp id not_or.mp)
  exact rest (miss n hn f a b c)

theorem necessary (h : OMA.R_oeis_a227909_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn f small
    have d := (characterize hn).mp (h n (by omega) hn)
    rw [if_pos f] at d
    have no (x : ℕ) (gt : 5 < x) (dv : 5 ∣ x) : ¬ x.Prime := by
      intro hp
      have := (Nat.dvd_prime hp).mp dv
      omega
    rcases d with ⟨a,b|b⟩|⟨a,_⟩|⟨a,_⟩|yes
    · exact (no (4*n-5) (by omega) (by omega) b).elim
    · exact (small ⟨a,b⟩).elim
    · exact (no (2*n-5) (by omega) (by omega) a).elim
    · exact (no n (by omega) f a).elim
    exact yes
  · intro n hn f a b c
    have d := (characterize hn).mp (h n (by omega) hn)
    rw [if_neg f] at d
    exact ((d.resolve_left a).resolve_left b).resolve_left c

end OMA.R_oeis_a227909_R1_H2_R2
