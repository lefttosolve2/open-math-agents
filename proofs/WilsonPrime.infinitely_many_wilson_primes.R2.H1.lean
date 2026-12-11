import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R2

/-!
Lerch's congruence (Agoh, Integers 22 (2022), A86, Eq. (1.1))
relates the first power-sum defect to the Wilson quotient. Translation
of a complete block preserves an even power sum modulo the square of
an odd prime. The correction at the other primes vanishes modulo that
same square, giving a simultaneous congruence for the whole interval.
-/
-- Credit: @magnusbjorklof
open Finset
namespace WilsonFermatSums

def fermat (p a : ℕ) := (a^(p-1)-1)/p
def wilson (p : ℕ) := ((p-1).factorial+1)/p

private theorem wexact {p : ℕ} (hp : p.Prime) : p * wilson p = (p-1).factorial+1 := by
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_one,
    (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp,neg_add_cancel]

private theorem fexact {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (lt : a < p) :
    1+p*fermat p a = a^(p-1) := by
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha lt)).symm
  have div := Nat.dvd_iff_mod_eq_zero.mpr (Nat.pow_card_sub_one_sub_one_mod_card hp cop)
  have := Nat.mul_div_cancel' div
  have := pow_pos ha (p-1)
  unfold fermat
  omega

private theorem powers {p : ℕ} (hp : p.Prime) :
    (∏ i ∈ range (p-1), (1+p*fermat p (i+1))) = (p-1).factorial^(p-1) := by
  rw [Nat.factorial_eq_prod_range_add_one, ← Finset.prod_pow]
  apply prod_congr rfl
  intro i hi
  exact fexact hp (by omega) (by have := mem_range.mp hi; omega)

private theorem linear {ι R : Type*} [CommRing R] (s : Finset ι) (x : R)
    (sq : x*x=0) (f : ι → R) :
    (∏ i ∈ s, (1+x*f i)) = 1+x*∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,ih]
    linear_combination (f a * ∑ i ∈ s, f i) * sq

private theorem linear_pow {R : Type*} [CommRing R] (x y : R) (sq : x*x=0) (n : ℕ) :
    (1+x*y)^n = 1+x*(n:R)*y := by
  simpa [mul_assoc,mul_left_comm,mul_comm] using linear (range n) x sq (fun _ => y)

theorem lerch {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (∑ i ∈ range (p-1), fermat p (i+1)) ≡ wilson p [MOD p] := by
  let x : ZMod (p*p) := p
  let W : ZMod (p*p) := wilson p
  let F : ZMod (p*p) := (p-1).factorial
  have sq : x*x=0 := by
    change (p:ZMod (p*p)) * p = 0
    rw [← Nat.cast_mul,ZMod.natCast_self]
  have fcast : x*W=F+1 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,x,W,F] using congrArg (fun z : ℕ => (z:ZMod (p*p))) (wexact hp)
  have fneg : -F = 1+x*(-W) := by rw [mul_neg,fcast]; ring
  have even : Even (p-1) := by obtain ⟨i,hi⟩ := ho; exact ⟨i,by omega⟩
  have pc : ((p-1:ℕ):ZMod (p*p)) = x-1 := by simpa only [Nat.cast_one,x] using (Nat.cast_sub (R := ZMod (p*p)) hp.one_le)
  have liftEq := congrArg (fun z : ℕ => (z:ZMod (p*p))) (powers hp)
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow] at liftEq
  change (∏ i ∈ range (p-1), (1+x*(fermat p (i+1):ZMod (p*p)))) = F^(p-1) at liftEq
  rw [linear _ x sq,← even.neg_pow F,fneg,linear_pow x _ sq,pc] at liftEq
  have base : 1+p*(∑ i ∈ range (p-1), fermat p (i+1)) ≡ 1+p*wilson p [MOD p*p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    change 1+x*(∑ i ∈ range (p-1), (fermat p (i+1):ZMod (p*p))) = 1+x*W
    rw [liftEq]
    linear_combination -W * sq
  exact Nat.ModEq.mul_left_cancel' hp.ne_zero (Nat.ModEq.rfl.add_iff_left.mp base)

theorem local_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ range p, i^((p-1)*k)) ≡ (p-1) + p*k*wilson p [MOD p*p] := by
  let x : ZMod (p*p) := p
  have sq : x*x=0 := by
    change (p:ZMod (p*p))*p=0
    rw [← Nat.cast_mul,ZMod.natCast_self]
  have term (i : ℕ) (hi : i ∈ range (p-1)) :
      ((i+1:ℕ):ZMod (p*p))^((p-1)*k) = 1+x*k*(fermat p (i+1):ZMod (p*p)) := by
    have e := fexact hp (by omega : 0 < i+1) (by have := mem_range.mp hi; omega)
    rw [pow_mul,← Nat.cast_pow,← e,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    exact linear_pow _ _ sq k
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((lerch hp ho).mul_left' p)
  simp only [Nat.cast_mul,Nat.cast_sum] at eq
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hk
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hp.one_le]
  simp only [sum_range_succ',zero_pow pos.ne',add_zero,Nat.cast_sum,Nat.cast_pow,
    Nat.cast_add,Nat.cast_mul]
  simp only [← Nat.cast_add]
  rw [sum_congr rfl term,sum_add_distrib,← mul_sum]
  simp only [sum_const,card_range,nsmul_one]
  change _ = _ + x*k*(wilson p:ZMod (p*p))
  change x*(∑ i ∈ range (p-1), (fermat p (i+1):ZMod (p*p))) = x*(wilson p:ZMod (p*p)) at eq
  linear_combination (k:ZMod (p*p))*eq



private theorem odd_sum {p d : ℕ} (hp : p.Prime) (po : Odd p) (odd : Odd d) :
    p ∣ ∑ i ∈ range p, i^d := by
  let : Fact p.Prime := ⟨hp⟩
  let f (i : ℕ) : ZMod p := ((i+1 : ℕ):ZMod p)^d
  have neg (i : ℕ) (hi : i ∈ range (p-1)) : f (p-1-1-i) = -f i := by
    have := mem_range.mp hi
    have e : (p-1-1-i+1)+(i+1)=p := by omega
    have a : ((p-1-1-i+1:ℕ):ZMod p) + ((i+1:ℕ):ZMod p) = 0 := by
      rw [← Nat.cast_add,e,ZMod.natCast_self]
    exact (congrArg (fun z : ZMod p => z^d) (eq_neg_of_add_eq_zero_left a)).trans (odd.neg_pow _)
  have both := (sum_range_reflect f (p-1)).symm.trans (sum_congr rfl neg)
  rw [sum_neg_distrib] at both
  have eq : (2:ZMod p) * (∑ i ∈ range (p-1), f i) = 0 := by linear_combination both
  have two : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by obtain ⟨i,hi⟩ := po; have := hp.two_le; omega)
  have z := (mul_eq_zero.mp eq).resolve_left two
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hp.one_le]
  simpa only [sum_range_succ',zero_pow odd.pos.ne',Nat.cast_zero,add_zero,Nat.cast_pow,f] using z

private theorem shifted_power {R : Type*} [CommRing R] (a x : R) (z : x*x=0) (n : ℕ) :
    (a+x)^(n+1)=a^(n+1)+(n+1:R)*a^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+x) (n+1),ih,Nat.cast_succ,pow_succ a (n+1),pow_succ a n]
    linear_combination (n+1:R)*a^n*z

private theorem block {p d : ℕ} (hp : p.Prime) (po : Odd p) (odd : Odd d) (j : ℕ) :
    (∑ i ∈ range p, (p*j+i)^(d+1)) ≡ ∑ i ∈ range p, i^(d+1) [MOD p*p] := by
  obtain ⟨b,hb⟩ := odd_sum hp po odd
  let x : ZMod (p*p) := (p*j : ℕ)
  have pp : (p:ZMod (p*p))*p=0 := by rw [← Nat.cast_mul,ZMod.natCast_self]
  have px : (p:ZMod (p*p))*x=0 := by
    dsimp [x]; push_cast; rw [← mul_assoc,pp,zero_mul]
  have xx : x*x=0 := by
    calc x*x = (j:ZMod (p*p))*(p*x) := by dsimp [x]; push_cast; ring
         _ = 0 := by rw [px,mul_zero]
  have hb' : (∑ i ∈ range p, (i:ZMod (p*p))^d) = (p:ZMod (p*p))*b := by
    exact_mod_cast congrArg (fun a : ℕ => (a:ZMod (p*p))) hb
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_sum,Nat.cast_pow,Nat.cast_add]
  change (∑ i ∈ range p, (x+i)^(d+1)) = _
  simp_rw [add_comm x,shifted_power _ x xx d]
  rw [sum_add_distrib,← sum_mul,← mul_sum,hb']
  linear_combination ((d+1:ZMod (p*p))*b) * px

theorem blocks {p d : ℕ} (hp : p.Prime) (po : Odd p) (odd : Odd d) (C : ℕ) :
    (∑ i ∈ range (p*C), i^(d+1)) ≡ C * ∑ i ∈ range p, i^(d+1) [MOD p*p] := by
  induction C with
  | zero => simp [Nat.ModEq]
  | succ C ih =>
    rw [Nat.mul_succ,sum_range_add,Nat.succ_mul]
    exact ih.add (block hp po odd C)

/-- A common power sum recovers a Wilson quotient at every prime in the set. -/
theorem simultaneous {s : Finset ℕ} (primes : ∀ q ∈ s, q.Prime)
    {p E k : ℕ} (mem : p ∈ s) (odd : Odd p) (e : E=(p-1)*k) (hk : 0 < k) :
    let M := ∏ q ∈ s, q
    let C := fun q => ∏ r ∈ s.erase q, r
    ((∑ i ∈ range M, i^E) + ∑ q ∈ s, C q) ≡
      M + (∑ q ∈ s, C q*q^E) + M*k*wilson p [MOD p*p] := by
  let M := ∏ q ∈ s, q
  let C := fun q => ∏ r ∈ s.erase q, r
  let V := ∑ q ∈ s.erase p, C q
  let W := wilson p
  have pM : p*C p=M := mul_prod_erase s id mem
  have hp := primes p mem
  have pp := hp.two_le
  have e2 : 2 ≤ E := by
    obtain ⟨j,hj⟩ := odd
    have := Nat.mul_le_mul_left (p-1) hk
    simpa [e] using (show 2 ≤ (p-1)*k by omega)
  have eEven : Even E := by
    obtain ⟨j,hj⟩ := odd
    have ep : Even (p-1) := ⟨j,by omega⟩
    exact e ▸ ep.mul_right k
  have eo : Odd (E-1) := by obtain ⟨a,h⟩ := eEven; exact ⟨a-1,by omega⟩
  have matchSum : (∑ i ∈ range M, i^E) ≡ C p*((p-1)+p*k*W) [MOD p*p] := by
    have lift := blocks hp odd eo (C p)
    rw [pM,Nat.sub_add_cancel (by omega : 1 ≤ E)] at lift
    apply lift.trans
    exact (e ▸ local_power hp odd k hk).mul_left _
  have others (q : ℕ) (hq : q ∈ s.erase p) : C q*q^E ≡ C q [MOD p*p] := by
    obtain ⟨ne,qs⟩ := mem_erase.mp hq
    have cf := (hp.coprime_iff_not_dvd.mpr fun h => ne ((Nat.prime_dvd_prime_iff_eq hp (primes q qs)).mp h).symm).symm
    have flt := (Nat.ModEq.pow_card_sub_one_eq_one hp cf).pow k
    rw [← pow_mul,← e,one_pow] at flt
    have d : p ∣ C q := dvd_prod_of_mem id (mem_erase.mpr ⟨ne.symm,mem⟩)
    obtain ⟨t,ht⟩ := d
    simpa only [ht,mul_assoc,mul_one] using (flt.mul_left t).mul_left' p
  have epow : p^E ≡ 0 [MOD p*p] := by
    exact (show p*p ∣ p^E by rw [← sq]; exact pow_dvd_pow p e2).modEq_zero_nat
  have right : (∑ q ∈ s, C q*q^E) ≡ V [MOD p*p] := by
    rw [← add_sum_erase s (fun q => C q*q^E) mem]
    simpa only [mul_zero,zero_add,V] using ((epow.mul_left (C p)).add (Nat.ModEq.sum others))
  have plain : (∑ q ∈ s, C q) = C p+V := (add_sum_erase s C mem).symm
  change ((∑ i ∈ range M, i^E) + ∑ q ∈ s, C q) ≡
    M+(∑ q ∈ s, C q*q^E)+M*k*W [MOD p*p]
  rw [plain]
  apply (matchSum.add_right _).trans
  apply Nat.ModEq.trans _ (((right.add_left M).add_right _).symm)
  apply congrArg (· % (p*p))
  rw [← pM]
  have sub : p-1+1=p := by omega
  nlinarith only [congrArg (C p * ·) sub, Nat.mul_assoc (C p) (p*k) W,
    Nat.mul_add (C p) (p-1) (p*k*W)]

end WilsonFermatSums

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2.H1 := by
  intro s primes p E k mem odd e hk
  exact WilsonFermatSums.simultaneous primes mem odd e hk
