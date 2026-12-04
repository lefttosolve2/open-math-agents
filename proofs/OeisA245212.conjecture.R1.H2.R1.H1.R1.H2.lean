import OMAReductions.R_OeisA245212_conjecture_R1_H2_R1_H1_R1

/-! The 2-adic weighted-divisor bridge. First evaluate every odd prime-power local factor, then use multiplicativity. -/
-- Credit: @ordinarybob
namespace OMAProof.WeightedDivisorBridge
open Finset

def W (p k : ℕ) := ∑ j ∈ range k, (j+1)*p^j

def G (p k : ℕ) := ∑ j ∈ range k, p^j

abbrev v (n : ℕ) := padicValNat 2 n

lemma w_succ (p k : ℕ) : W p (k+1)=W p k+(k+1)*p^k := by simp [W,sum_range_succ]

lemma g_succ (p k : ℕ) : G p (k+1)=G p k+p^k := by simp [G,sum_range_succ]

lemma w_pos (p k : ℕ) (hk : 0 < k) : 0 < W p k := by
  have h:=Finset.single_le_sum (f:=fun j : ℕ => (j+1)*p^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  change 0 < ∑ j ∈ range k, (j+1)*p^j
  exact lt_of_lt_of_le (by decide : 0 < 1) (by simpa using h)

lemma g_pos (p k : ℕ) (hk : 0 < k) : 0 < G p k := by
  have h:=Finset.single_le_sum (f:=fun j : ℕ => p^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  change 0 < ∑ j ∈ range k, p^j
  exact lt_of_lt_of_le (by decide : 0 < 1) (by simpa using h)

lemma w_double (p k : ℕ) : W p (2*k) = (1+p^k)*W p k + k*p^k*G p k := by
  rw [show 2*k=k+k by omega]
  unfold W G;rw [sum_range_add]
  simp_rw [pow_add]
  rw [add_mul,one_mul,mul_sum,mul_sum]
  simp_rw [←sum_add_distrib]
  apply sum_congr rfl;intro i hi;ring

lemma pow_odd (p : ℕ) (hp : p%2=1) (k : ℕ) : p^k%2=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih,hp]

lemma geom_mod (p : ℕ) (hp : p%2=1) (k : ℕ) : G p k%2=k%2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [g_succ,Nat.add_mod,ih,pow_odd p hp];omega

lemma moment_mod (p : ℕ) (hp : p%2=1) (k : ℕ) : W p (2*k)%2=k%2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega,w_succ,w_succ]
    have a : ((2*k+1)*p^(2*k))%2=1 := by rw [Nat.mul_mod,pow_odd p hp];omega
    have b : ((2*k+1+1)*p^(2*k+1))%2=0 := by rw [Nat.mul_mod,pow_odd p hp];omega
    omega

lemma v_two : v 2 = 1 := padicValNat_self

lemma vmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : v (a*b) = v a+v b := padicValNat.mul ha.ne' hb.ne'

lemma vodd {a : ℕ} (ha : a%2=1) : v a=0 := padicValNat.eq_zero_of_not_dvd (fun hh => by have :=Nat.mod_eq_zero_of_dvd hh;omega)

lemma veven {a : ℕ} (ha : 0 < a) (h : a%2=0) : 1 ≤ v a :=
  one_le_padicValNat_of_dvd ha.ne' (Nat.dvd_of_mod_eq_zero h)

lemma vone {a : ℕ} (h : a%4=2) : v a=1 := by
  have pos : 0 < a := by omega
  have low:=veven pos (by omega)
  have upper : ¬2 ≤ v a := fun hv => by
    have hd : 2^2 ∣ a := (padicValNat_dvd_iff_le (p:=2) pos.ne').mpr hv
    have hh : a%4=0 := Nat.mod_eq_zero_of_dvd hd;omega
  omega

lemma odd_square_pow (p : ℕ) (hp : p%2=1) (k : ℕ) : p^(2*k)%4=1 := by
  have sq : p^2%4=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h] <;> decide
  rw [pow_mul];induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih,sq]

lemma vadd_low {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : v a < v b) : v (a+b)=v a := by
  have hh : padicValRat 2 (a:ℚ) < padicValRat 2 (b:ℚ) := by simpa only [padicValRat.of_nat,Int.ofNat_lt] using h
  have z:=padicValRat.add_eq_of_lt (p:=2) (q:=(a:ℚ)) (r:=(b:ℚ)) (by positivity) (by positivity) (by positivity) hh
  rw [←Nat.cast_add,padicValRat.of_nat,padicValRat.of_nat] at z;exact_mod_cast z

lemma vremove {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : v (a+b) < v b) : v a=v (a+b) := by
  have hh : padicValRat 2 ((a+b:ℕ):ℚ) < padicValRat 2 (-(b:ℚ)) := by
    rw [padicValRat.neg,padicValRat.of_nat,padicValRat.of_nat];exact_mod_cast h
  have x : ((a+b:ℕ):ℚ) + -(b:ℚ) = (a:ℚ) := by push_cast;ring
  have z:=padicValRat.add_eq_of_lt (p:=2) (by rw [x];positivity) (by positivity) (by exact neg_ne_zero.mpr (by positivity)) hh
  rw [x,padicValRat.of_nat,padicValRat.of_nat] at z;exact_mod_cast z

theorem even_length (p : ℕ) (hp : p%2=1) (k : ℕ) : v (W p (2*k))=v k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases zero : k=0
    · subst k;rfl
    by_cases odd : k%2=1
    · rw [vodd odd,vodd (by rw [moment_mod p hp];exact odd)]
    let t:=k/2
    have ht : 0 < t := by dsimp [t];omega
    have tk : 2*t=k := by dsimp [t];omega
    have z:=ih t (by omega)
    have wp:=w_pos p (2*t) (by omega)
    have gp:=g_pos p (2*t) (by omega)
    have pp : 0 < p^(2*t) := pow_pos (by omega) _
    have va : v ((1+p^(2*t))*W p (2*t)) = 1+v t := by
      rw [vmul (by omega) wp,vone (by have := odd_square_pow p hp t;omega),z]
    have vb : 1+v t < v ((2*t)*p^(2*t)*G p (2*t)) := by
      rw [vmul (by positivity) gp,vmul (by omega) pp,vmul (by decide) ht,v_two]
      have ge:=veven gp (by rw [geom_mod p hp];omega)
      omega
    rw [←tk,w_double p (2*t),vadd_low (by positivity) (by positivity) (va ▸ vb),va,vmul (by decide) ht,v_two]

theorem odd_length (p : ℕ) (hp : p%2=1) (k : ℕ) : v (W p (2*k+1))=v (k+1) := by
  have we:=even_length p hp (k+1)
  have wpos:=w_pos p (2*k+1) (by omega)
  have pp : 0 < p^(2*k+1) := pow_pos (by omega) _
  rw [show 2*(k+1)=(2*k+1)+1 by omega,w_succ] at we
  have vv : v ((2*k+1+1)*p^(2*k+1)) = 1+v (k+1) := by
    rw [show 2*k+1+1=2*(k+1) by omega,vmul (by positivity) pp,vmul (by decide) (by omega),v_two,vodd (pow_odd p hp _)];omega
  have hh:=vremove wpos (show 0 < (2*k+1+1)*p^(2*k+1) by positivity) (by rw [we,vv];omega)
  exact hh.trans we

theorem prime_power_valuation (p e : ℕ) (hp : p%2=1) :
    v (W p (e+1))+1 = v (e+1)+v (e+2) := by
  rcases Nat.even_or_odd e with ⟨k,h⟩|⟨k,h⟩
  · have e2 : e=2*k := by omega
    rw [e2,odd_length p hp,vodd (show (2*k+1)%2=1 by omega),show 2*k+2=2*(k+1) by omega,vmul (by decide) (by omega),v_two];omega
  · have e2 : e=2*k+1 := by omega
    rw [e2,show 2*k+1+1=2*(k+1) by omega,even_length p hp,vmul (by decide) (by omega),v_two,vodd (show (2*k+1+2)%2=1 by omega)];omega

def moment (n : ℕ) := ∑ d ∈ n.divisors, d*d.divisors.card

-- Elementary multiplicativity and divisor budget from the merged R3 reduction.

private theorem moment_mul {x y : ℕ} (h : x.Coprime y) :
    (∑ d ∈ (x*y).divisors, d * d.divisors.card) = (∑ d ∈ x.divisors, d * d.divisors.card) * (∑ d ∈ y.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ z ∈ (x.divisors ×ˢ y.divisors).attach,
    z.val.1 * z.val.2 * (z.val.1 * z.val.2).divisors.card) = _
  rw [sum_attach (f := fun z : ℕ × ℕ => z.1*z.2*(z.1*z.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

lemma prime_moment_eq (p e : ℕ) (hp : p.Prime) : moment (p^e)=W p (e+1) := by
  unfold moment W
  rw [Nat.divisors_prime_pow hp,sum_map]
  apply sum_congr rfl;intro i _
  change p^i*(p^i).divisors.card=(i+1)*p^i
  rw [Nat.divisors_prime_pow hp,card_map,card_range,mul_comm]

lemma moments (n : ℕ) (hn : 0 < n) : moment n = ∏ p ∈ n.primeFactors, W p (n.factorization p+1) := by
  have hh:=Nat.multiplicative_factorization moment (fun _ _ h => moment_mul h) (by simp [moment]) hn.ne'
  rw [hh]
  change (∏ p ∈ n.primeFactors, moment (p^n.factorization p)) = _
  exact prod_congr rfl (fun p hp => prime_moment_eq _ _ (Nat.prime_of_mem_primeFactors hp))

lemma tau (n : ℕ) (hn : 0 < n) : n.divisors.card= ∏ p ∈ n.primeFactors, (n.factorization p+1) := by
  have hh:=Nat.multiplicative_factorization (fun x : ℕ => x.divisors.card) (fun _ _ h => h.card_divisors_mul) (by simp) hn.ne'
  rw [hh]
  change (∏ p ∈ n.primeFactors, (p^n.factorization p).divisors.card) = _
  exact prod_congr rfl (fun p hp => by simp [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)])

lemma vprod {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ S, 0 < f i) :
    v (∏ i ∈ S,f i) = ∑ i ∈ S,v (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [v]
  | insert i S hi ih =>
    have is:=h i (mem_insert_self ..)
    have rs : ∀ j ∈ S, 0 < f j := fun j hj=>h j (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,vmul is (prod_pos rs),ih rs]

lemma factor_odd {n p : ℕ} (h : n%2=1) (hp : p ∈ n.primeFactors) : p%2=1 := by
  have hd:=Nat.dvd_of_mem_primeFactors hp
  by_contra bad
  have hh : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  have :=Nat.mod_eq_zero_of_dvd (hh.trans hd)
  omega

theorem odd_moment_bridge (m : ℕ) (hm : Odd m) :
    padicValNat 2 (∑ d∈m.divisors,d*d.divisors.card)+m.primeFactors.card =
      padicValNat 2 m.divisors.card+∑ p∈m.primeFactors,padicValNat 2 (m.factorization p+2) := by
  obtain ⟨j,hj⟩:=hm
  have mp : 0 < m := by omega
  have mo : m%2=1 := by omega
  change v (moment m)+m.primeFactors.card=v m.divisors.card+_
  rw [moments m mp,tau m mp,vprod _ _ (fun p _ => w_pos _ _ (by omega)),vprod _ _ (fun p _ => by omega)]
  calc (∑ p∈m.primeFactors,v (W p (m.factorization p+1)))+m.primeFactors.card =
           ∑ p∈m.primeFactors,(v (W p (m.factorization p+1))+1) := by simp [sum_add_distrib]
       _ = ∑ p∈m.primeFactors,(v (m.factorization p+1)+v (m.factorization p+2)) :=
           sum_congr rfl (fun p hp => prime_power_valuation p _ (factor_odd mo hp))
       _ = _ := sum_add_distrib

end OMAProof.WeightedDivisorBridge

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R1_H2_R1_H1_R1.H2 := OMAProof.WeightedDivisorBridge.odd_moment_bridge
