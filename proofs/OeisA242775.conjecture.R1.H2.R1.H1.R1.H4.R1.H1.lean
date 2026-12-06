import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H4_R1

/-!
# Multiplicative-order restrictions on any finite prime cover

For a prime ℓ and ℓ^(a+1) dividing the order of ten modulo the suffix, take h to
be ℓ^a times the part of B! coprime to ℓ. A prime that hits the phase d+ht for
0 ≤ t < ℓ has order divisible by ℓ^(a+1). A prime hitting two of these phases would
have order dividing h times their difference. This forces the ℓ primes to be distinct.
The divisors also obey a separate congruence involving the ℓ-primary part of q−1.

For a safe prime p=2ℓ+1 above 99, every cutoff below 2ℓ²+1 has arbitrarily long
prefixes avoiding all its primes. A numerical example uses p=1000000007.
-/
-- Credit: @rongou
-- uses note #695120

namespace ThreesDigits
open OeisA242775

abbrev places (p : ℕ) := max 1 (Nat.digits 10 p).length
def threes (k : ℕ) := (10^k-1)/3

theorem triple (k : ℕ) : 3*threes k+1=10^k := by
  have h : 10^k ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 3] by decide).pow k
  change 10^k%3=1%3 at h
  have pos : 0<10^k := by positivity
  unfold threes
  omega

theorem three_dvd (k : ℕ) : 3∣threes k := by
  have h : 10^k ≡ 1 [MOD 9] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 9] by decide).pow k
  change 10^k%9=1%9 at h
  have t := triple k
  omega

theorem clear_concat (p k : ℕ) : 3*concatThrees k p + 10^places p = 10^(places p+k)+3*p := by
  change 3*(threes k*10^places p + p)+_ = _
  rw [pow_add,←triple k]
  ring

theorem small_free {p q : ℕ} (hp : p.Prime) (lo : 7≤p) (hq : q.Prime) (small : q≤5)
    (k : ℕ) : ¬q∣concatThrees k p := by
  have term : q ∣ threes k*10^places p := by
    by_cases three : q=3
    · subst q; exact dvd_mul_of_dvd_left (three_dvd k) _
    have div : q∣10 := by interval_cases q <;> norm_num at *
    have d : places p ≠ 0 := by unfold places; omega
    exact dvd_mul_of_dvd_right (div.trans (dvd_pow_self 10 d)) _
  intro h
  change q∣threes k*10^places p+p at h
  have qp := (Nat.dvd_add_right term).mp h
  rcases hp.eq_one_or_self_of_dvd q qp with r | r <;> have z := hq.one_lt <;> omega

theorem large_coprime {q : ℕ} (hq : q.Prime) (lo : 7≤q) : Nat.Coprime 10 q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  rcases hq.dvd_mul.mp (show q∣2*5 from h) with h | h
  · have := Nat.le_of_dvd (by decide : 0<2) h; omega
  · have := Nat.le_of_dvd (by decide : 0<5) h; omega

theorem divisor_iff {q : ℕ} (hq : q.Prime) (lo : 7≤q) (p k : ℕ) :
    q∣concatThrees k p ↔ 10^(places p+k)+3*p ≡ 10^places p [MOD q] := by
  rw [←clear_concat]
  constructor
  · intro h
    have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h 3)
    simpa only [zero_add] using z.add_right (10^places p)
  · intro h
    have div := h.symm.dvd'
    rw [Nat.add_sub_cancel] at div
    exact (hq.dvd_mul.mp div).resolve_left (fun e => by have := Nat.le_of_dvd (by decide : 0<3) e; omega)

theorem period {B q : ℕ} (hq : q.Prime) (lo : 7≤q) (hi : q≤B) :
    10^B.factorial ≡ 1 [MOD q] := by
  have base := Nat.ModEq.pow_totient (large_coprime hq lo)
  rw [Nat.totient_prime hq] at base
  have div : q-1 ∣ B.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨c,hc⟩ := div
  rw [hc,pow_mul]
  simpa only [one_pow] using base.pow c

theorem lift_anchor {p B j : ℕ} (hp : p.Prime) (lo : 7≤p)
    (anchor : ∀ q, q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^places p [MOD q])) :
    ∀ T, ∃ k, T<k ∧ ∀ q, q.Prime → q≤B → ¬q∣concatThrees k p := by
  intro T
  let s := places p+T+1
  let e := j+B.factorial*s
  have big : places p+T<e := by
    have h := Nat.mul_le_mul_right s (Nat.factorial_pos B)
    dsimp [e,s] at *
    simp only [one_mul] at h
    omega
  refine ⟨e-places p,by omega,?_⟩
  intro q hq qB
  by_cases small : q≤5
  · exact small_free hp lo hq small _
  have qlo : 7≤q := by
    by_contra bad
    have h : q=6 := by omega
    subst q
    norm_num at hq
  have pp := (period hq qlo qB).pow s
  have eq : 10^e ≡ 10^j [MOD q] := by
    dsimp [e]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using pp.mul_left (10^j)
  have fix : places p+(e-places p)=e := by omega
  intro d
  have h := (divisor_iff hq qlo p _).mp d
  rw [fix] at h
  exact anchor q hq qlo qB ((eq.add_right _).symm.trans h)

end ThreesDigits

namespace ThreesDigits

theorem phase_reduce {q B : ℕ} (hq : q.Prime) (lo : 7≤q) (hi : q≤B) (e : ℕ) :
    10^e ≡ 10^(e%B.factorial) [MOD q] := by
  have h := (period hq lo hi).pow (e/B.factorial)
  calc
    10^e = 10^(e%B.factorial+B.factorial*(e/B.factorial)) := congrArg (10^·) (Nat.mod_add_div _ _).symm
    _ ≡ 10^(e%B.factorial) [MOD q] := by
      rw [pow_add,pow_mul]
      simpa only [one_pow,mul_one] using h.mul_left (10^(e%B.factorial))

end ThreesDigits

namespace ThreesCrowd

theorem order_ten {q : ℕ} (hq : q.Prime) (lo : 7≤q) : orderOf (10 : ZMod q) ∣ q-1 := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have h := Nat.ModEq.pow_totient (ThreesDigits.large_coprime hq lo)
  rw [Nat.totient_prime hq] at h
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem zhit {p d q k : ℕ} (h : 10^(d+k)+3*p ≡ 10^d [MOD q]) :
    (10 : ZMod q)^d*(10 : ZMod q)^k + 3*(p : ZMod q) = (10 : ZMod q)^d := by
  simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_add] using
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem suffix_of_fixed {p d q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 7≤q)
    (hh : 10^(d+k)+3*p ≡ 10^d [MOD q]) (fix : orderOf (10 : ZMod q) ∣ k) : q=p := by
  have z := zhit hh
  rw [orderOf_dvd_iff_pow_eq_one.mp fix,mul_one] at z
  have qdiv : q∣3*p := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination z
  rcases hp.eq_one_or_self_of_dvd q ((hq.dvd_mul.mp qdiv).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide : 0<3) h
    omega)) with e | e <;> omega

theorem small_stride {D o ell a : ℕ} (hD : D≠0) (hop : o∣D) (prime : ell.Prime)
    (small : ¬ell^(a+1)∣o) : o ∣ ell^a*(ordCompl[ell] D) := by
  have ho : o≠0 := fun eq => by simp [eq,hD] at hop
  have under : o.factorization ell≤a := by
    rw [prime.pow_dvd_iff_le_factorization ho] at small
    omega
  nth_rewrite 1 [←Nat.ordProj_mul_ordCompl_eq_self o ell]
  exact Nat.mul_dvd_mul (pow_dvd_pow ell under) (Nat.ordCompl_dvd_ordCompl_of_dvd hop ell)

theorem large_stride {D o ell a t : ℕ} (hD : D≠0) (prime : ell.Prime)
    (big : ell^(a+1)∣o) (lo : 0<t) (hi : t<ell) : ¬o ∣ (ell^a*(ordCompl[ell] D))*t := by
  intro dv
  have bad := big.trans dv
  rw [pow_succ,Nat.mul_assoc] at bad
  have pos : 0<ell^a := pow_pos prime.pos _
  have ed : ell ∣ (ordCompl[ell] D)*t := Nat.dvd_of_mul_dvd_mul_left pos bad
  rcases prime.dvd_mul.mp ed with e | e
  · exact Nat.not_dvd_ordCompl prime hD e
  · exact (Nat.not_dvd_of_pos_of_lt lo hi) e

theorem collision {p d q h i j : ℕ} (hq : q.Prime) (lo : 7≤q) (ij : i≤j)
    (hi : 10^(d+h*i)+3*p ≡ 10^d [MOD q]) (hj : 10^(d+h*j)+3*p ≡ 10^d [MOD q]) :
    orderOf (10 : ZMod q) ∣ h*(j-i) := by
  let : Fact q.Prime := ⟨hq⟩
  have nz : (10 : ZMod q) ≠ 0 := by
    simpa using (ZMod.isUnit_iff_coprime 10 q).mpr (ThreesDigits.large_coprime hq lo) |>.ne_zero
  have ei := zhit hi
  have ej := zhit hj
  have eq : (10 : ZMod q)^(h*i)=(10 : ZMod q)^(h*j) := by
    apply mul_left_cancel₀ (pow_ne_zero d nz)
    linear_combination ei-ej
  have sub : h*j=h*i+h*(j-i) := by rw [←Nat.mul_add, Nat.add_sub_of_le ij]
  rw [sub,pow_add] at eq
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply mul_left_cancel₀ (pow_ne_zero (h*i) nz)
  simpa only [mul_one] using eq.symm

theorem cyclotomic_hit {p d q h t ell a B : ℕ} (hq : q.Prime) (lo : 7≤q) (qB : q≤B)
    (stride : h=ell^a*(ordCompl[ell] B.factorial))
    (hit : 10^(d+h*t)+3*p ≡ 10^d [MOD q]) :
    ((10 : ZMod q)^d-3*(p : ZMod q))^(ordProj[ell] (q-1)) =
      ((10 : ZMod q)^d)^(ordProj[ell] (q-1)) := by
  have fac : q-1∣B.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨c,hc⟩ := Nat.ordCompl_dvd_ordCompl_of_dvd fac ell
  have dv : q-1 ∣ h*t*(ordProj[ell] (q-1)) := by
    refine ⟨ell^a*c*t,?_⟩
    rw [stride,hc]
    conv_rhs => lhs; rw [←Nat.ordProj_mul_ordCompl_eq_self (q-1) ell]
    ring
  have power := orderOf_dvd_iff_pow_eq_one.mp ((order_ten hq lo).trans dv)
  rw [pow_mul] at power
  have z := zhit hit
  have base : (10 : ZMod q)^d-3*(p : ZMod q)=(10 : ZMod q)^d*(10 : ZMod q)^(h*t) := by
    linear_combination -z
  rw [base,mul_pow,power,mul_one]

theorem prime_power_cover {p B d : ℕ} (hp : p.Prime)
    (cover : ∀ j<B.factorial,∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q]))
    (ell a : ℕ) (prime : ell.Prime) (ob : ell^(a+1)∣orderOf (10 : ZMod p)) :
    ∃ f : Fin ell ↪ ℕ, ∀ t, (t.val=0 → f t=p) ∧
      (f t).Prime ∧ 7≤f t ∧ f t≤B ∧ ell^(a+1)∣orderOf (10 : ZMod (f t)) ∧
      ell^(a+1)∣f t-1 ∧
      ((10 : ZMod (f t))^d-3*(p : ZMod (f t)))^(ordProj[ell] (f t-1)) =
        ((10 : ZMod (f t))^d)^(ordProj[ell] (f t-1)) := by
  let h := ell^a*(ordCompl[ell] B.factorial)
  have pick (t : Fin ell) : ∃ q,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^(d+h*t.val)+3*p ≡ 10^d [MOD q]) := by
    obtain ⟨q,hq,lo,hi,eq⟩ := cover ((d+h*t.val)%B.factorial) (Nat.mod_lt _ (Nat.factorial_pos B))
    exact ⟨q,hq,lo,hi,((ThreesDigits.phase_reduce hq lo hi _).add_right _).trans eq⟩
  choose f hq qlo qhi hit using pick
  have big (t : Fin ell) : ell^(a+1)∣orderOf (10 : ZMod (f t)) := by
    by_contra no
    have ofac : orderOf (10 : ZMod (f t)) ∣ B.factorial := (order_ten (hq t) (qlo t)).trans (Nat.dvd_factorial (by have := qlo t; omega) (by have := qhi t; omega))
    have fixed := small_stride (Nat.factorial_ne_zero B) ofac prime no
    have fp := suffix_of_fixed hp (hq t) (qlo t) (hit t) (fixed.trans (dvd_mul_right h t.val))
    rw [fp] at no
    exact no ob
  have separate (i j : Fin ell) (ij : i.val<j.val) (eq : f i=f j) : False := by
    have hi := hit i
    rw [eq] at hi
    have dv := collision (hq j) (qlo j) ij.le hi (hit j)
    have := j.isLt
    exact large_stride (Nat.factorial_ne_zero B) prime (big j) (by omega) (by omega) dv
  have inj : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    by_contra diff
    rcases lt_or_gt_of_ne diff with ij | ji
    · exact separate i j ij eq
    · exact separate j i ji eq.symm
  refine ⟨⟨f,inj⟩,fun t => ⟨?_,hq t,qlo t,qhi t,big t,(big t).trans (order_ten (hq t) (qlo t)),?_⟩⟩
  · intro zero
    apply suffix_of_fixed hp (hq t) (qlo t) (hit t)
    simp [zero]
  · exact cyclotomic_hit (hq t) (qlo t) (qhi t) rfl (hit t)

end ThreesCrowd

namespace ThreesCrowd

theorem progression_bound {m n B : ℕ} (hm : 0 < m) (hn : 0 < n) (f : Fin n ↪ ℕ)
    (conditions : ∀ i,1<f i ∧ f i≤B ∧ m∣f i-1) : m*n+1≤B := by
  let rank (i : Fin n) := (f i-1)/m
  have spec (i : Fin n) : 0<rank i ∧ rank i≤(B-1)/m ∧ m*rank i+1=f i := by
    obtain ⟨lo,hi,dv⟩ := conditions i
    refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) dv) hm,Nat.div_le_div_right (by omega),?_⟩
    dsimp [rank]
    rw [Nat.mul_div_cancel' dv]
    omega
  let idx (i : Fin n) : Fin ((B-1)/m) := ⟨rank i-1,by have := spec i; omega⟩
  have inj : Function.Injective idx := by
    intro i j eq
    have ei := spec i
    have ej := spec j
    have e : rank i-1=rank j-1 := congrArg Fin.val eq
    have rankeq : rank i=rank j := by omega
    apply f.injective
    rw [←ei.2.2,←ej.2.2,rankeq]
  have card : n ≤ (B-1)/m := by simpa using Fintype.card_le_of_injective idx inj
  have low := (Nat.mul_le_mul_left m card).trans (Nat.mul_div_le (B-1) m)
  have entry := conditions ⟨0,hn⟩
  omega

theorem cover_size {p B d : ℕ} (hp : p.Prime)
    (cover : ∀ j<B.factorial,∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q]))
    (ell a : ℕ) (prime : ell.Prime) (ob : ell^(a+1)∣orderOf (10 : ZMod p)) :
    ell^(a+2)+1≤B ∧ (ell≠2 → 2*ell^(a+2)+1≤B) := by
  obtain ⟨f,spec⟩ := prime_power_cover hp cover ell a prime ob
  have basic (i : Fin ell) := (spec i).2
  constructor
  · have e := progression_bound (pow_pos prime.pos (a+1)) prime.pos f (fun i =>
      ⟨by have := (basic i).2.1; omega,(basic i).2.2.1,(basic i).2.2.2.2.1⟩)
    simpa only [pow_succ ell (a+1)] using e
  · intro odd
    have cop : Nat.Coprime 2 (ell^(a+1)) :=
      ((Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm odd)).pow_right _
    have e := progression_bound (Nat.mul_pos (by decide : 0<2) (pow_pos prime.pos (a+1))) prime.pos f (fun i =>
      ⟨by have := (basic i).2.1; omega,(basic i).2.2.1,cop.mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp ((basic i).1.even_sub_one (by have := (basic i).2.1; omega)))
        (basic i).2.2.2.2.1⟩)
    simpa only [pow_succ ell (a+1),Nat.mul_assoc] using e

theorem safe_order {p ell : ℕ} (hp : p.Prime) (prime : ell.Prime) (shape : p=2*ell+1)
    (large : 99<p) : ell∣orderOf (10 : ZMod p) := by
  have ord := order_ten hp (by omega)
  have pp : p-1=2*ell := by omega
  rw [pp] at ord
  by_contra h
  have co : Nat.Coprime ell (orderOf (10 : ZMod p)) := prime.coprime_iff_not_dvd.mpr h
  have short : orderOf (10 : ZMod p) ∣ 2 := co.symm.dvd_of_dvd_mul_right ord
  have eq := orderOf_dvd_iff_pow_eq_one.mp short
  have zd : (99 : ZMod p)=0 := by linear_combination eq
  have dv : p∣99 := (ZMod.natCast_eq_zero_iff 99 p).mp (by exact_mod_cast zd)
  have le := Nat.le_of_dvd (by decide : 0<99) dv
  omega

theorem safe_cover_bound {p B d ell : ℕ} (hp : p.Prime) (prime : ell.Prime) (shape : p=2*ell+1)
    (large : 99<p)
    (cover : ∀ j<B.factorial,∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q])) :
    2*ell^2+1≤B := by
  have e := (cover_size hp cover ell 0 prime (by simpa using safe_order hp prime shape large)).2
  exact e (by omega)

end ThreesCrowd

namespace ThreesCrowd
open OeisA242775

theorem safe_escape {p ell B : ℕ} (hp : p.Prime) (prime : ell.Prime) (shape : p=2*ell+1)
    (large : 99<p) (below : B<2*ell^2+1) (T : ℕ) :
    ∃ k>T,∀q : ℕ,q.Prime → q≤B → ¬q∣concatThrees k p := by
  let d := ThreesDigits.places p
  have clear : ∃j<B.factorial,∀q : ℕ,q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^d [MOD q]) := by
    by_contra no
    have blocked (j : ℕ) (hj : j<B.factorial) :
        ∃ q,q.Prime ∧ 7≤q ∧ q≤B ∧ (10^j+3*p ≡ 10^d [MOD q]) := by
      by_contra missing
      exact no ⟨j,hj,fun q hq lo hi hit => missing ⟨q,hq,lo,hi,hit⟩⟩
    exact (Nat.not_le_of_lt below) (safe_cover_bound hp prime shape large blocked)
  obtain ⟨j,_,anchor⟩ := clear
  exact ThreesDigits.lift_anchor hp (by omega) anchor T



/-- Binary modular exponentiation with a bound on the number of digits. -/
private def modPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | t + 1, a, k =>
    let b := modPow p t (a * a % p) (k / 2)
    if k == 0 then 1 % p else if k % 2 == 0 then b else a * b % p

-- adapted from `cast_modPow` in oeis-a341541.lean
private lemma cast_modPow (p t a k : ℕ) (hk : k < 2 ^ t) :
    (modPow p t a k : ZMod p) = (a : ZMod p) ^ k := by
  induction t generalizing a k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, modPow, ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at hk
    by_cases h0 : k = 0
    · simp [h0, modPow, ZMod.natCast_mod]
    have hhalf := ih (a * a % p) (k / 2) (by omega)
    have hpow : k = 2 * (k / 2) + k % 2 := by omega
    have hrec : (modPow p t (a * a % p) (k / 2) : ZMod p) =
        (a : ZMod p) ^ (2 * (k / 2)) := by
      rw [hhalf, pow_mul]
      simp [ZMod.natCast_mod, pow_two]
    conv_rhs => rw [hpow, pow_add]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;>
      simp [modPow, h0, h, hrec, ZMod.natCast_mod, mul_comm]

private def powerIsOne (p a k : ℕ) : Bool :=
  modPow p 256 a k % p == 1 % p

-- adapted from `test_iff` in oeis-a341541.lean
private lemma powerIsOne_iff (p a k : ℕ) (hk : k < 2 ^ 256) :
    powerIsOne p a k = true ↔ (a : ZMod p) ^ k = 1 := by
  rw [← cast_modPow p 256 a k hk]
  simpa only [powerIsOne, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (modPow p 256 a k) 1 p).symm


private def rowOK (p a : ℕ) (f : List ℕ) : Bool :=
  (p < 2^256) && (f.prod == p-1) && powerIsOne p a (p-1) &&
    f.all fun q => !(powerIsOne p a ((p-1)/q))

private theorem certify (p a : ℕ) (f : List ℕ) (hp : ∀ q ∈ f, Nat.Prime q)
    (ok : rowOK p a f = true) : p.Prime := by
  simp only [rowOK,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨lim,prod⟩,full⟩,checks⟩ := ok
  apply lucas_primality p (a : ZMod p) ((powerIsOne_iff _ _ _ (by omega)).mp full)
  intro q hq hd he
  have inside := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun z hz => Nat.prime_iff.mp (hp z hz)) (show q ∣ f.prod by rwa [prod])
  have test := (powerIsOne_iff p a ((p-1)/q) ((Nat.div_le_self _ _).trans_lt (by omega))).mpr he
  rw [checks q inside] at test
  contradiction

private theorem primes_nil : ∀ p ∈ ([] : List ℕ), Nat.Prime p := by simp

private theorem primes_cons {p : ℕ} {l : List ℕ} (h : p.Prime) (hs : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ p::l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hm
  · exact h
  · exact hs q hm

private theorem leaf2 : Nat.Prime 2 := by norm_num1

private theorem leaf41 : Nat.Prime 41 := by norm_num1

private theorem leaf13 : Nat.Prime 13 := by norm_num1

private theorem leaf11 : Nat.Prime 11 := by norm_num1

private theorem leaf5 : Nat.Prime 5 := by norm_num1

private theorem leaf148721 : Nat.Prime 148721 :=
  certify _ 6 [2, 2, 2, 2, 5, 11, 13, 13] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf13 (primes_cons leaf13 primes_nil)))))))) (by decide +kernel)

private theorem leaf500000003 : Nat.Prime 500000003 :=
  certify _ 2 [2, 41, 41, 148721] (primes_cons leaf2 (primes_cons leaf41 (primes_cons leaf41 (primes_cons leaf148721 primes_nil)))) (by decide +kernel)

private theorem leaf1000000007 : Nat.Prime 1000000007 :=
  certify _ 5 [2, 500000003] (primes_cons leaf2 (primes_cons leaf500000003 primes_nil)) (by decide +kernel)

theorem billion_suffix {B : ℕ} (below : B<500000006000000019) (T : ℕ) :
    ∃ k>T,∀q : ℕ,q.Prime → q≤B → ¬q∣concatThrees k 1000000007 :=
  safe_escape leaf1000000007 leaf500000003 (by decide) (by decide) (by exact below) T

end ThreesCrowd

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro p B d hp cover ell a prime ord
  exact ⟨ThreesCrowd.prime_power_cover hp cover ell a prime ord,
    ThreesCrowd.cover_size hp cover ell a prime ord⟩
