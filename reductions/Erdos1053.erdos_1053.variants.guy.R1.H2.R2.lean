import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1

/-! Explicit width bounds for the odd multiperfect problem. The exponent restrictions
are the 2-adic Euler-part budget, compare Chen and Luo, Odd Multiperfect Numbers (arXiv:1102.4396).
The width certificates compare abundancy with exact products over the smallest permitted odd primes. -/
-- Credit: @ordinarybob
namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R2
open Finset ArithmeticFunction
open scoped sigma

private def G (p k : ℕ) := ∑ j ∈ range k, p^j

private abbrev v (n : ℕ) := padicValNat 2 n

private lemma g_succ (p k : ℕ) : G p (k+1)=G p k+p^k := by simp [G,sum_range_succ]

private lemma g_pos (p k : ℕ) (hk : 0 < k) : 0 < G p k := by
  have h:=Finset.single_le_sum (f:=fun j : ℕ => p^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)
  change 0 < ∑ j ∈ range k, p^j
  exact lt_of_lt_of_le (by decide : 0 < 1) (by simpa using h)

private lemma pow_odd (p : ℕ) (hp : p%2=1) (k : ℕ) : p^k%2=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih,hp]

private lemma geom_mod (p : ℕ) (hp : p%2=1) (k : ℕ) : G p k%2=k%2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [g_succ,Nat.add_mod,ih,pow_odd p hp];omega

private lemma v_two : v 2 = 1 := padicValNat_self

private lemma vmul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : v (a*b) = v a+v b := padicValNat.mul ha.ne' hb.ne'

private lemma vodd {a : ℕ} (ha : a%2=1) : v a=0 := padicValNat.eq_zero_of_not_dvd (fun hh => by have :=Nat.mod_eq_zero_of_dvd hh;omega)

private lemma veven {a : ℕ} (ha : 0 < a) (h : a%2=0) : 1 ≤ v a :=
  one_le_padicValNat_of_dvd ha.ne' (Nat.dvd_of_mod_eq_zero h)

private lemma vone {a : ℕ} (h : a%4=2) : v a=1 := by
  have pos : 0 < a := by omega
  have low:=veven pos (by omega)
  have upper : ¬2 ≤ v a := fun hv => by
    have hd : 2^2 ∣ a := (padicValNat_dvd_iff_le (p:=2) pos.ne').mpr hv
    have hh : a%4=0 := Nat.mod_eq_zero_of_dvd hd;omega
  omega

private lemma odd_square_pow (p : ℕ) (hp : p%2=1) (k : ℕ) : p^(2*k)%4=1 := by
  have sq : p^2%4=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h] <;> decide
  rw [pow_mul];induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih,sq]

open Finset ArithmeticFunction
open scoped sigma
lemma geom_half (p m : ℕ) : G p (2*m)=(1+p^m)*G p m := by
  rw [show 2*m=m+m by omega]
  unfold G;rw [sum_range_add]
  simp_rw [pow_add];rw [add_mul,one_mul,mul_sum]

lemma geom_pair (p m : ℕ) : G p (2*m)=(1+p)*G (p^2) m := by
  induction m with
  | zero => simp [G]
  | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,g_succ,g_succ,ih,g_succ,pow_succ p (2*m),←pow_mul];ring

lemma square_geom_val (p m : ℕ) (odd : p%2=1) (hm : 0 < m) :
    v (G (p^2) m)=v m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases parity : m%2=1
    · have od:=pow_odd p odd 2
      rw [vodd (by rw [geom_mod (p^2) od m];exact parity),vodd parity]
    · let j:=m/2
      have hpj : 0<j := by dsimp [j];omega
      have jm : j < m := by dsimp [j];omega
      have eq : m=2*j := by dsimp [j];omega
      have oq : (p^2)^j%4=1 := by rw [←pow_mul];exact odd_square_pow p odd j
      have vv:=vone (show (1+(p^2)^j)%4=2 by omega)
      rw [eq,geom_half,vmul (by omega) (g_pos _ _ hpj),vv,ih j jm hpj,vmul (by decide) hpj,v_two]

lemma geom_profile {p e : ℕ} (odd : p%2=1) :
    v (G p (e+1))=if e%2=1 then v (p+1)+v ((e+1)/2) else 0 := by
  by_cases he : e%2=1
  · rw [if_pos he]
    let j:=(e+1)/2
    have hpj : 0<j := by dsimp [j];omega
    have eq : e+1=2*j := by dsimp [j];omega
    change v (G p (e+1))=v (p+1)+v j
    rw [eq,geom_pair,vmul (by omega) (g_pos _ _ hpj),square_geom_val p j odd hpj,Nat.add_comm 1 p]
  · rw [if_neg he];exact vodd (by rw [geom_mod p odd];omega)

private lemma valuation_product {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hp : ∀ i∈s,0<f i) : v (∏ i∈s,f i)=∑ i∈s,v (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [v]
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,vmul (hp a (mem_insert_self _ _))
      (prod_pos (fun i hi => hp i (mem_insert_of_mem hi))),ih (fun i hi => hp i (mem_insert_of_mem hi))]

theorem budget {n k : ℕ} (hn : 0<n) (hk : 0<k) (odd : n%2=1) (eq : σ 1 n=k*n) :
    padicValNat 2 k=∑ p∈n.primeFactors,
      if n.factorization p%2=1 then padicValNat 2 (p+1)+padicValNat 2 ((n.factorization p+1)/2) else 0 := by
  have hs:=sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn.ne'
  simp only [Nat.mul_one] at hs
  have ff : k*n=∏ p∈n.primeFactors,G p (n.factorization p+1) := eq.symm.trans hs
  have vv:=congrArg v ff
  rw [vmul hk hn,vodd odd,add_zero,valuation_product _ _ (fun p _ => g_pos _ _ (by omega))] at vv
  change v k=_
  rw [vv];apply sum_congr rfl
  intro p hp
  have od : p%2=1 := by
    by_contra h
    have d2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have :=Nat.mod_eq_zero_of_dvd (d2.trans (Nat.dvd_of_mem_primeFactors hp));omega
  exact geom_profile od

theorem odd_exponent_count {n k : ℕ} (hn : 0<n) (hk : 0<k) (odd : n%2=1) (eq : σ 1 n=k*n) :
    (n.primeFactors.filter fun p => n.factorization p%2=1).card ≤ padicValNat 2 k := by
  have count : (n.primeFactors.filter fun p => n.factorization p%2=1).card =
        ∑ p ∈ n.primeFactors,(if n.factorization p%2=1 then 1 else 0 : ℕ) := by simp
  rw [budget hn hk odd eq,count]
  apply sum_le_sum
  intro p hp
  by_cases he : n.factorization p%2=1
  · simp only [if_pos he]
    have od : p%2=1 := by
      by_contra h;have d2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have :=Nat.mod_eq_zero_of_dvd (d2.trans (Nat.dvd_of_mem_primeFactors hp));omega
    have hh:=veven (show 0<p+1 by omega) (show (p+1)%2=0 by omega)
    change 1 ≤ v (p+1)+_;omega
  · simp [he]
theorem euler_congruences {n k : ℕ} (hn : 0<n) (hk : 0<k) (odd : n%2=1) (eq : σ 1 n=k*n)
    (km : k%4=2) :
    (n.primeFactors.filter fun p => n.factorization p%2=1).card=1 ∧
    ∀ p∈n.primeFactors,n.factorization p%2=1 → p%4=1 ∧ n.factorization p%4=1 := by
  let A:=n.primeFactors.filter fun p => n.factorization p%2=1
  have one : padicValNat 2 k=1:=vone km
  have ub:=odd_exponent_count hn hk odd eq
  have bs:=budget hn hk odd eq
  rw [one] at bs ub
  have count : A.card=1 := by
    by_contra no
    have empty : A=∅ := card_eq_zero.mp (by change A.card≤1 at ub;omega)
    have h : ∀ p∈n.primeFactors,n.factorization p%2≠1 := by
      intro p pm em
      have x : p∈A := mem_filter.mpr ⟨pm,em⟩
      rw [empty] at x;exact notMem_empty _ x
    have z : (∑ p∈n.primeFactors,if n.factorization p%2=1 then v (p+1)+v ((n.factorization p+1)/2) else 0)=0 :=
      sum_eq_zero (fun p pm => if_neg (h p pm))
    exact Nat.one_ne_zero (bs.trans z)
  refine ⟨count,?_⟩
  intro p pp ep
  let f:=fun q => if n.factorization q%2=1 then v (q+1)+v ((n.factorization q+1)/2) else 0
  have bound : f p ≤ 1 := (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) pp).trans_eq bs.symm
  simp only [f,ep,if_true] at bound
  have od : p%2=1 := by
    by_contra h;have d2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have :=Nat.mod_eq_zero_of_dvd (d2.trans (Nat.dvd_of_mem_primeFactors pp));omega
  have pv:=veven (show 0<p+1 by omega) (show (p+1)%2=0 by omega)
  constructor
  · by_contra no
    have dv : 2^2 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by norm_num;omega)
    have vv : 2 ≤ v (p+1) := (padicValNat_dvd_iff_le (p:=2) (by omega : p+1≠0)).mp dv
    omega
  · by_contra no
    have vv:=veven (show 0<(n.factorization p+1)/2 by omega) (show ((n.factorization p+1)/2)%2=0 by omega)
    omega

open Finset ArithmeticFunction
open scoped sigma
private def R (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
private def T (B : ℕ) (exc : Finset ℕ) := (range B).filter fun p => p.Prime ∧ p%2=1 ∧ p ∉ exc

private lemma rpos {p : ℕ} (hp : 1<p) : 0 < R p := by
  unfold R; have hp' : (1:ℚ)<p := by exact_mod_cast hp
  positivity

private lemma rone {p : ℕ} (hp : 1<p) : 1 ≤ R p := by
  unfold R; have hp' : (1:ℚ)<p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)];linarith

private lemma rmono {p q : ℕ} (hp : 1<p) (hpq : p≤q) : R q ≤ R p := by
  unfold R; have hp' : (1:ℚ)<p := by exact_mod_cast hp
  have hpq' : (p:ℚ)≤q := by exact_mod_cast hpq
  rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith

private lemma geo_le (p e : ℕ) (hp : 1<p) : (∑ i ∈ range (e+1),(p:ℚ)^i) ≤ (p:ℚ)^e*R p := by
  have hp' : (1:ℚ)<p := by exact_mod_cast hp
  have h:=geom_sum_mul (p:ℚ) (e+1)
  rw [pow_succ] at h
  unfold R;rw [←mul_div_assoc,le_div_iff₀ (by linarith)];linarith

lemma abundancy {n k : ℕ} (hn : 0<n) (eq : σ 1 n=k*n) : (k:ℚ) ≤ ∏ p ∈ n.primeFactors,R p := by
  have hs:=sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn.ne'
  simp only [Nat.mul_one] at hs
  have hprod : (k:ℚ)*n = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1),(p:ℚ)^i := by
    exact_mod_cast eq.symm.trans hs
  have hnprod : (n:ℚ)=∏ p ∈ n.primeFactors,(p:ℚ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have le : (k:ℚ)*n ≤ (∏ p ∈ n.primeFactors,R p)*n := by
    rw [hprod,hnprod,mul_comm,←prod_mul_distrib]
    apply prod_le_prod (fun p _ => by positivity)
    intro p hp;exact geo_le _ _ (Nat.prime_of_mem_primeFactors hp).one_lt
  exact le_of_mul_le_mul_right le (by exact_mod_cast hn)

private lemma prime_list_bound {n k B : ℕ} (exc : Finset ℕ)
    (hn : 0<n) (odd : n%2=1) (eq : σ 1 n=k*n) (hB : 1<B)
    (he : ∀ p∈exc, ¬p ∣ n) (hwidth : n.primeFactors.card ≤ (T B exc).card) :
    (k:ℚ) ≤ ∏ p ∈ T B exc,R p := by
  let A:=n.primeFactors
  let U:=T B exc
  let I:=A ∩ U
  have ai : I ⊆ A := inter_subset_left
  have ui : I ⊆ U := inter_subset_right
  have oddp (p : ℕ) (hp : p ∈ A) : p%2=1 := by
    have d:=Nat.dvd_of_mem_primeFactors hp
    by_contra hh
    have hh2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have :=Nat.mod_eq_zero_of_dvd (hh2.trans d);omega
  have cmp : (A \ I).card ≤ (U \ I).card := by
    rw [card_sdiff_of_subset ai,card_sdiff_of_subset ui]
    exact Nat.sub_le_sub_right hwidth _
  have left : ∏ p ∈ A \ I,R p ≤ (R B)^(A \ I).card := by
    rw [←prod_const]
    apply prod_le_prod
    · intro p hp;exact (rpos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).one_lt).le
    · intro p hp
      obtain ⟨pm,no⟩:=mem_sdiff.mp hp
      apply rmono hB
      by_contra! lt
      apply no;apply mem_inter.mpr;refine ⟨pm,mem_filter.mpr ⟨mem_range.mpr lt,Nat.prime_of_mem_primeFactors pm,oddp _ pm,?_⟩⟩
      intro excluded;exact he p excluded (Nat.dvd_of_mem_primeFactors pm)
  have right : (R B)^(U \ I).card ≤ ∏ p ∈ U \ I,R p := by
    rw [←prod_const]
    apply prod_le_prod (fun _ _ => (rpos hB).le)
    intro p hp
    have pm:=mem_filter.mp ((mem_sdiff.mp hp).1 : p ∈ T B exc)
    exact rmono pm.2.1.one_lt (mem_range.mp pm.1).le
  have mid := (pow_le_pow_right₀ (rone hB) cmp)
  have all : ∏ p ∈ A,R p ≤ ∏ p ∈ U,R p := by
    rw [←prod_sdiff ai,←prod_sdiff ui]
    apply mul_le_mul_of_nonneg_right ((left.trans mid).trans right)
    exact prod_nonneg (fun p hp => (rpos (Nat.prime_of_mem_primeFactors (ai hp)).one_lt).le)
  exact (abundancy hn eq).trans all

private lemma cut {n k B d w : ℕ} (exc : Finset ℕ)
    (hn : 0<n) (odd : n%2=1) (eq : σ 1 n=k*n) (hd : d≤k) (hB : 1<B)
    (he : ∀ p∈exc, ¬p ∣ n)
    (cert : (T B exc).card=w ∧ (∏ p ∈ T B exc,p) < d*(∏ p ∈ T B exc,(p-1))) :
    w<n.primeFactors.card := by
  by_contra! bad
  have h:=prime_list_bound exc hn odd eq hB he (by omega)
  have dp (p : ℕ) (pm : p ∈ T B exc) : 1 < p := (mem_filter.mp pm).2.1.one_lt
  have pos : 0 < ∏ p ∈ T B exc,((p-1:ℕ):ℚ) := by
    apply prod_pos;intro p pm;exact_mod_cast (show 0 < p-1 by have :=dp p pm;omega)
  have cmp : ∏ p ∈ T B exc,R p < (d:ℚ) := by
    have same : ∏ p ∈ T B exc,R p = (∏ p ∈ T B exc,(p:ℚ))/(∏ p ∈ T B exc,((p-1:ℕ):ℚ)) := by
      rw [←prod_div_distrib]
      exact prod_congr rfl (fun p hp => by unfold R; rw [Nat.cast_sub (dp p hp).le,Nat.cast_one])
    rw [same,div_lt_iff₀ pos]
    have cc : ((∏ p ∈ T B exc,p : ℕ):ℚ) < ((d*(∏ p ∈ T B exc,(p-1)) : ℕ):ℚ) := by exact_mod_cast cert.2
    simpa only [Nat.cast_prod,Nat.cast_mul] using cc
  have dk : (d:ℚ)≤k := by exact_mod_cast hd
  linarith

private def trial : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67}
private abbrev quick (p : ℕ) := 2≤p ∧ ∀ q∈trial,q=p ∨ p%q≠0
private lemma trial_complete : ∀ i : Fin 68,i.val.Prime → i.val∈trial := by decide
private lemma trial_nonunit : ∀ q∈trial,1<q := by decide
private lemma quick_iff {p : ℕ} (up : p≤4483) : p.Prime ↔ quick p := by
  constructor
  · intro hp;refine ⟨hp.two_le,?_⟩
    intro q qm
    by_cases eq : q=p
    · exact Or.inl eq
    · right;intro zero
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero zero) with hz|hz
      · have :=trial_nonunit q qm;omega
      · exact eq hz
  · rintro ⟨ge,tests⟩
    by_contra np
    have bound:=Nat.minFac_sq_le_self (by omega : 0<p) np
    have lt : p.minFac<68 := by
      by_contra! high
      have hh:=Nat.mul_le_mul high high
      norm_num at hh;nlinarith
    have qp:=Nat.minFac_prime (by omega : p≠1)
    have inS:=trial_complete ⟨p.minFac,lt⟩ qp
    rcases tests p.minFac inS with e|e
    · exact np (Nat.prime_def_minFac.mpr ⟨ge,e⟩)
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))
private def block (l h : ℕ) := (Ico l h).filter fun p => quick p ∧ p%2=1
private def stat (s : Finset ℕ) : ℕ × ℕ × ℕ := (s.card, ∏ p ∈ s,p, ∏ p ∈ s,(p-1))
private def joinStat (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.1+y.1,x.2.1*y.2.1,x.2.2*y.2.2)
private lemma stat_join {s u : Finset ℕ} (d : Disjoint s u) :
    stat (s ∪ u)=joinStat (stat s) (stat u) := by
  simp only [stat,joinStat,card_union_of_disjoint d,prod_union d]
private lemma block_join (l m h : ℕ) (lm : l ≤ m) (mh : m ≤ h) :
    stat (block l h)=joinStat (stat (block l m)) (stat (block m h)) := by
  have eq : block l h=block l m ∪ block m h := by
    unfold block;rw [←Ico_union_Ico_eq_Ico lm mh,filter_union]
  rw [eq];apply stat_join;apply disjoint_left.mpr
  intro p a b
  have x:=(mem_Ico.mp (mem_filter.mp a).1).2
  have y:=(mem_Ico.mp (mem_filter.mp b).1).1;omega
private lemma split_six (B : ℕ) (exc : Finset ℕ) (hB : 6≤B) (upper : B≤4483) (small : ∀ p∈exc,p<6) :
    stat (T B exc)=joinStat (stat (T 6 exc)) (stat (block 6 B)) := by
  have eq : T B exc=T 6 exc ∪ block 6 B := by
    ext p
    simp only [T,block,mem_filter,mem_union,mem_range,mem_Ico]
    constructor
    · rintro ⟨lt,prime,od,ok⟩
      by_cases b : p<6
      · exact Or.inl ⟨b,prime,od,ok⟩
      · exact Or.inr ⟨⟨by omega,lt⟩,(quick_iff (by omega : p≤4483)).mp prime,od⟩
    · rintro (⟨lt,prime,od,ok⟩|⟨⟨ge,lt⟩,prime,od⟩)
      · exact ⟨by omega,prime,od,ok⟩
      · exact ⟨lt,(quick_iff (by omega : p≤4483)).mpr prime,od,fun pm => (not_lt_of_ge ge) (small p pm)⟩
  rw [eq];apply stat_join;apply disjoint_left.mpr
  intro p a b
  have :=mem_range.mp (mem_filter.mp a).1;have :=(mem_Ico.mp (mem_filter.mp b).1).1;omega

private lemma certified {s : Finset ℕ} {w a b d : ℕ} (hs : stat s=(w,a,b)) (h : a<d*b) :
    s.card=w ∧ (∏ p ∈ s,p)<d*(∏ p ∈ s,(p-1)) := by
  have hc:=congrArg (fun v : ℕ×ℕ×ℕ => v.1) hs
  have ha:=congrArg (fun v : ℕ×ℕ×ℕ => v.2.1) hs
  have hb:=congrArg (fun v : ℕ×ℕ×ℕ => v.2.2) hs
  change s.card=w at hc
  change (∏ p ∈ s,p)=a at ha
  change (∏ p ∈ s,(p-1))=b at hb
  exact ⟨hc,by rw [ha,hb];exact h⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_6_42 : stat (block 6 42) = (10,10141675450907,5518098432000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_42_79 : stat (block 42 79) = (8,133869006807307,116295840460800) := by decide

private lemma b_6_79 : stat (block 6 79) = (18,1357656019974967471687377449,641731894894862637465600000) := (block_join 6 42 79 (by decide) (by decide)).trans (congrArg₂ joinStat b_6_42 b_42_79)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_79_123 : stat (block 79 123) = (9,776093850365240417,706659457145241600) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_123_168 : stat (block 123 168) = (9,30463326675327195973,28630739636868096000) := by decide

private lemma b_79_168 : stat (block 79 168) = (18,23642400494388821670493794718619240741,20232182929455960334026013251993600000) := (block_join 79 123 168 (by decide) (by decide)).trans (congrArg₂ joinStat b_79_123 b_123_168)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_168_212 : stat (block 168 212) = (8,1709110503185451733,1638386422751232000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_212_257 : stat (block 212 257) = (7,39049078408188253,37897665039360000) := by decide

private lemma b_168_257 : stat (block 168 257) = (15,66739190047146783666372651909092449,62091019854461458272768491520000000) := (block_join 168 212 257 (by decide) (by decide)).trans (congrArg₂ joinStat b_168_212 b_212_257)

private lemma b_79_257 : stat (block 79 257) = (33,1577874659765772644805894367414111974930570309190263595240205854756264709,1256236871971946222707608566950217573289403825854623904694272000000000000) := (block_join 79 168 257 (by decide) (by decide)).trans (congrArg₂ joinStat b_79_168 b_168_257)

private lemma b_6_257 : stat (block 6 257) = (51,2142211030596954829077687840936890443696006219720306937141491956029938345596023438417506691441147341,806167268287352004898650528344046970496618221426051940902834608827033810740917043200000000000000000) := (block_join 6 79 257 (by decide) (by decide)).trans (congrArg₂ joinStat b_6_79 b_79_257)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_257_292 : stat (block 257 292) = (7,108538288030848139,105768424813363200) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_292_327 : stat (block 292 327) = (5,2775683761181,2730911639040) := by decide

private lemma b_257_327 : stat (block 257 327) = (12,301267963553611276612954292159,288844222365740702606819328000) := (block_join 257 292 327 (by decide) (by decide)).trans (congrArg₂ joinStat b_257_292 b_292_327)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_327_362 : stat (block 327 362) = (6,1711914026665907,1682419332464640) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_362_398 : stat (block 362 398) = (6,3068689788020071,3020689594492416) := by decide

private lemma b_327_398 : stat (block 327 398) = (12,5253333091597988325086927419397,5082066571148814618971068170240) := (block_join 327 362 398 (by decide) (by decide)).trans (congrArg₂ joinStat b_327_362 b_362_398)

private lemma b_257_398 : stat (block 257 398) = (24,1582660962374522796909360683890953621874763899072696661608123,1467925566754405603265521252908065218634032746987226398720000) := (block_join 257 327 398 (by decide) (by decide)).trans (congrArg₂ joinStat b_257_327 b_327_398)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_398_433 : stat (block 398 433) = (5,12469271167721,12320098560000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_433_468 : stat (block 433 468) = (8,1722334420124525757853,1692032526067126763520) := by decide

private lemma b_398_468 : stat (block 398 468) = (13,21476254926032216698855019795863013,20846007487872770902580212531200000) := (block_join 398 433 468 (by decide) (by decide)).trans (congrArg₂ joinStat b_398_433 b_433_468)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_468_503 : stat (block 468 503) = (4,57153984457,56687798160) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_503_539 : stat (block 503 539) = (4,69763005041,69221543040) := by decide

private lemma b_468_539 : stat (block 468 539) = (8,3987233705786926647737,3924016860175272806400) := (block_join 468 503 539 (by decide) (by decide)).trans (congrArg₂ joinStat b_468_503 b_503_539)

private lemma b_398_539 : stat (block 398 539) = (21,85630847515148173632426335019800358170586419880958451581,81800084849752736791277045997051570883451871559680000000) := (block_join 398 468 539 (by decide) (by decide)).trans (congrArg₂ joinStat b_398_468 b_468_539)

private lemma b_257_539 : stat (block 257 539) = (45,135524599537270422566731170178218420924265903560173092500417521149581695379864450038015210112059496645936967491792463,120076435913631753472632920425245997042364127760973579655588930922029004480026469355452213283586875955609600000000000) := (block_join 257 398 539 (by decide) (by decide)).trans (congrArg₂ joinStat b_257_398 b_398_539)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_539_574 : stat (block 539 574) = (6,30150641449095443,29827764192844800) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_574_609 : stat (block 574 609) = (6,43889293834596251,43447707367833600) := by decide

private lemma b_539_609 : stat (block 539 609) = (12,1323290361860906801452063068984193,1295947970087466249878797025280000) := (block_join 539 574 609 (by decide) (by decide)).trans (congrArg₂ joinStat b_539_574 b_574_609)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_609_644 : stat (block 609 644) = (6,60888412234461547,60308171462246400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_644_680 : stat (block 644 680) = (6,83850965748659689,83093281790238720) := by decide

private lemma b_609_680 : stat (block 609 680) = (12,5105552168762106738498631859478883,5011203885566473228304523460608000) := (block_join 609 644 680 (by decide) (by decide)).trans (congrArg₂ joinStat b_609_644 b_644_680)

private lemma b_539_680 : stat (block 539 680) = (24,6756127976900945736364016175866813493947059040065035715869144296419,6494259503194294491529149441738424063326654534542281660170240000000) := (block_join 539 609 680 (by decide) (by decide)).trans (congrArg₂ joinStat b_539_609 b_609_680)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_680_715 : stat (block 680 715) = (4,234564888577,233219448000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_715_750 : stat (block 715 750) = (5,210378099765433,208945206904896) := by decide

private lemma b_680_750 : stat (block 680 750) = (9,49347315530519781481158841,48730085816605633617408000) := (block_join 680 715 750 (by decide) (by decide)).trans (congrArg₂ joinStat b_680_715 b_715_750)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_750_785 : stat (block 750 785) = (5,257173554220399,255490744320000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_785_821 : stat (block 785 821) = (4,411530880661,409479338880) := by decide

private lemma b_750_821 : stat (block 750 821) = (9,105834859251040233760803739,104618181074112715161600000) := (block_join 750 785 821 (by decide) (by decide)).trans (congrArg₂ joinStat b_750_785 b_785_821)

private lemma b_680_821 : stat (block 680 821) = (18,5222666193589232896019083813209837918978557285706499,5098052941718699953332092354492848535293132800000000) := (block_join 680 750 821 (by decide) (by decide)).trans (congrArg₂ joinStat b_680_750 b_750_821)

private lemma b_539_821 : stat (block 539 821) = (42,35285001184522987060740736069114308869951986190793747882815649549983761032790069255501348403544986741844846438690727081,33108078764544295928832516628716589611678967636452563544027789083968384116126273012460306376032750927872000000000000000) := (block_join 539 680 821 (by decide) (by decide)).trans (congrArg₂ joinStat b_539_680 b_680_821)

private lemma b_257_821 : stat (block 257 821) = (87,4781985655204590324365352036600803437451049099249234547843438545290046756714001119975563480665426877559523066636698910751654084993692832194782415206943438832385221259561797148907392123938483426291382436958840833273071666394493425790503,3975500097994275510479869600620163135398419482165277395136511177986476553622047706262567210359821560603347135719063496625667072310395986996256981955402432253569634139556958627956971407596905902677581083390771200000000000000000000000000) := (block_join 257 539 821 (by decide) (by decide)).trans (congrArg₂ joinStat b_257_539 b_539_821)

private lemma b_6_821 : stat (block 6 821) = (138,10244022418735679728941346200679804131740796036576445926962714974204241533736802111997714651789133346978156582579238835975509622874308781462039953126789044848408656840508197295367783086600654706410640706635713146002922758582594086564691584834398739434622353633987388857933335646992532915208926174266623328449209164730798585034221502523,3204918054076145291556298556887087745369485149858088994900844791140935964491958246321080172902752648982157644815032745764674937336322515385178294183321156957180005822177212862187034846615975890747610134633706398893044506677626257791177009096181342801315260714020851030787163608414827671715840000000000000000000000000000000000000000000) := (block_join 6 257 821 (by decide) (by decide)).trans (congrArg₂ joinStat b_6_257 b_257_821)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_821_849 : stat (block 821 849) = (5,388655656900571,386313666802560) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_849_878 : stat (block 849 878) = (5,475262344414189,472511104445952) := by decide

private lemma b_821_878 : stat (block 821 878) = (10,184713398668402046274414601919,182537497363443127964175237120) := (block_join 821 849 878 (by decide) (by decide)).trans (congrArg₂ joinStat b_821_849 b_849_878)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_878_906 : stat (block 878 906) = (3,690017701,687677760) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_906_935 : stat (block 906 935) = (4,705434815027,702360771840) := by decide

private lemma b_878_935 : stat (block 878 935) = (7,486762509270290792927,482997882290802278400) := (block_join 878 906 935 (by decide) (by decide)).trans (congrArg₂ joinStat b_878_906 b_906_935)

private lemma b_821_935 : stat (block 821 935) = (17,89911557431674970055591609163869523756433565826913,88165224665205935160874865886612692371356254208000) := (block_join 821 878 935 (by decide) (by decide)).trans (congrArg₂ joinStat b_821_878 b_878_935)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_935_963 : stat (block 935 963) = (4,795741657047,792376865280) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_963_992 : stat (block 963 992) = (5,893649959517317,889089253113600) := by decide

private lemma b_935_992 : stat (block 935 992) = (9,711114499606294297871582899,704493755336290847735808000) := (block_join 935 963 992 (by decide) (by decide)).trans (congrArg₂ joinStat b_935_963 b_963_992)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_992_1020 : stat (block 992 1020) = (4,1038412611331,1034303897088) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1020_1049 : stat (block 1020 1049) = (4,1129796633837,1125419529600) := by decide

private lemma b_992_1049 : stat (block 992 1049) = (8,1173195072815652804207047,1164025805324223769804800) := (block_join 992 1020 1049 (by decide) (by decide)).trans (congrArg₂ joinStat b_992_1020 b_1020_1049)

private lemma b_935_1049 : stat (block 935 1049) = (17,834276027145872946160806109854425966979216420489253,820048910901212620908878989953195660278130278400000) := (block_join 935 992 1049 (by decide) (by decide)).trans (congrArg₂ joinStat b_935_992 b_992_1049)

private lemma b_821_1049 : stat (block 821 1049) = (34,75011056928595781749787886205781244716011194256807091864959431598961815166132213226228478892974665989,72299796466062855247756492425304024713255028247652026071051735549292176499141208448452211507200000000) := (block_join 821 935 1049 (by decide) (by decide)).trans (congrArg₂ joinStat b_821_935 b_935_1049)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1049_1077 : stat (block 1049 1077) = (5,1329243538453333,1322976763584000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1077_1106 : stat (block 1077 1106) = (5,1568399144144471,1561245178671360) := by decide

private lemma b_1049_1106 : stat (block 1049 1106) = (10,2084784428069775704390843471843,2065491093639759677951754240000) := (block_join 1049 1077 1106 (by decide) (by decide)).trans (congrArg₂ joinStat b_1049_1077 b_1077_1106)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1106_1134 : stat (block 1106 1134) = (4,1570574049851,1564969621248) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1134_1163 : stat (block 1134 1163) = (2,1327103,1324800) := by decide

private lemma b_1106_1163 : stat (block 1106 1163) = (6,2084313533279411653,2073271754229350400) := (block_join 1106 1134 1163 (by decide) (by decide)).trans (congrArg₂ joinStat b_1106_1134 b_1134_1163)

private lemma b_1049_1163 : stat (block 1049 1163) = (16,4345344397396011632132078198550154283850911586479,4282324343055604000168224978583842975645696000000) := (block_join 1049 1106 1163 (by decide) (by decide)).trans (congrArg₂ joinStat b_1049_1106 b_1106_1163)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1163_1191 : stat (block 1163 1191) = (4,1909137579431,1902649039200) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1191_1220 : stat (block 1191 1220) = (4,2115119115253,2108112076800) := by decide

private lemma b_1163_1220 : stat (block 1163 1220) = (8,4038053387902350731161043,4010997417449436610560000) := (block_join 1163 1191 1220 (by decide) (by decide)).trans (congrArg₂ joinStat b_1163_1191 b_1191_1220)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1220_1249 : stat (block 1220 1249) = (4,2288790765049,2281356492480) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1249_1278 : stat (block 1249 1278) = (3,2008071007,2003299584) := by decide

private lemma b_1220_1278 : stat (block 1220 1278) = (7,4596054376384245834343,4570240512340883128320) := (block_join 1220 1249 1278 (by decide) (by decide)).trans (congrArg₂ joinStat b_1220_1249 b_1249_1278)

private lemma b_1163_1278 : stat (block 1163 1278) = (15,18559112945541829731795627820180159056633099749,18331222892122072256500883913949230347059200000) := (block_join 1163 1220 1278 (by decide) (by decide)).trans (congrArg₂ joinStat b_1163_1220 b_1220_1278)

private lemma b_1049_1278 : stat (block 1049 1278) = (31,80645737458549980562673745418407699046904730450602225046658537204495439362956805882645046693771,78500242028912502272396000469915269229702507205680235647234323669186288067294737203200000000000) := (block_join 1049 1163 1278 (by decide) (by decide)).trans (congrArg₂ joinStat b_1049_1163 b_1163_1278)

private lemma b_821_1278 : stat (block 821 1278) = (65,6049322003551881890896003175993352205729288746118694394305175840590084658243877162959339873877421431836585484621455086465357391819415628724963033640169163199719784071901745483016313753467491854519,5675551521227046953778665239078438785994585814343241753787845883562480303820962206261900436298911490799611472428932037648903597257829104728468391452835002520316460770886984663040000000000000000000) := (block_join 821 1049 1278 (by decide) (by decide)).trans (congrArg₂ joinStat b_821_1049 b_1049_1278)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1278_1306 : stat (block 1278 1306) = (7,6003963575571210452213,5971504864189842432000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1306_1335 : stat (block 1306 1335) = (4,3021997659211,3012839818560) := by decide

private lemma b_1278_1335 : stat (block 1278 1335) = (11,18143963871364303888829542774783943,17991187631555882314221869137920000) := (block_join 1278 1306 1335 (by decide) (by decide)).trans (congrArg₂ joinStat b_1278_1306 b_1306_1335)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1335_1363 : stat (block 1335 1363) = (1,1361,1360) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1363_1392 : stat (block 1363 1392) = (3,2591986471,2586329760) := by decide

private lemma b_1335_1392 : stat (block 1335 1392) = (4,3527693587031,3517408473600) := (block_join 1335 1363 1392 (by decide) (by decide)).trans (congrArg₂ joinStat b_1335_1363 b_1363_1392)

private lemma b_1278_1392 : stat (block 1278 1392) = (15,64006344992334010649355432403301216857691843233,63282355825362175203968380296150135078912000000) := (block_join 1278 1335 1392 (by decide) (by decide)).trans (congrArg₂ joinStat b_1278_1335 b_1335_1392)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1392_1420 : stat (block 1392 1420) = (2,1971191,1968384) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1420_1449 : stat (block 1420 1449) = (6,8658379505175487601,8622188759541643776) := by decide

private lemma b_1392_1449 : stat (block 1392 1449) = (8,17067319755186374579702791,16971778399261618942377984) := (block_join 1392 1420 1449 (by decide) (by decide)).trans (congrArg₂ joinStat b_1392_1420 b_1420_1449)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1449_1478 : stat (block 1449 1478) = (4,4524816707267,4512419604000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1478_1507 : stat (block 1478 1507) = (6,10883368053883355323,10839576036611911680) := by decide

private lemma b_1449_1507 : stat (block 1449 1507) = (10,49245245601547341665114637232241,48912715406656212004748574720000) := (block_join 1449 1478 1507 (by decide) (by decide)).trans (congrArg₂ joinStat b_1449_1478 b_1478_1507)

private lemma b_1392_1507 : stat (block 1392 1507) = (18,840484353104293864920094745326447299518019222616622884631,830135766787918892594881067621613036012657231506964480000) := (block_join 1392 1449 1507 (by decide) (by decide)).trans (congrArg₂ joinStat b_1392_1449 b_1449_1507)

private lemma b_1278_1507 : stat (block 1278 1507) = (33,53796331465452109999178076514760572427493013744315778227533036149740586960353016320287054520811897052023,52532946977232955263087083597346793218127629524544659401732570207369532420486991644882381045760000000000) := (block_join 1278 1392 1507 (by decide) (by decide)).trans (congrArg₂ joinStat b_1278_1392 b_1392_1507)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1507_1535 : stat (block 1507 1535) = (3,3523218343,3516276600) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1535_1564 : stat (block 1535 1564) = (4,5786752590589,5771842880256) := by decide

private lemma b_1507_1564 : stat (block 1507 1564) = (7,20387992873565933974027,20295396058720774809600) := (block_join 1507 1535 1564 (by decide) (by decide)).trans (congrArg₂ joinStat b_1507_1535 b_1535_1564)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1564_1592 : stat (block 1564 1592) = (4,6153301941649,6137689133520) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1592_1621 : stat (block 1592 1621) = (6,17264316336968551717,17199982687452364800) := by decide

private lemma b_1564_1621 : stat (block 1564 1621) = (10,106232551237511140638867572761333,105568146837508505885586948096000) := (block_join 1564 1592 1621 (by decide) (by decide)).trans (congrArg₂ joinStat b_1564_1592 b_1592_1621)

private lemma b_1507_1621 : stat (block 1507 1621) = (17,2165868497571105075496204316823306159089513762691897991,2142547351252426157828441180871873417466139482521600000) := (block_join 1507 1564 1621 (by decide) (by decide)).trans (congrArg₂ joinStat b_1507_1564 b_1564_1621)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1621_1649 : stat (block 1621 1649) = (3,4317369779,4309420320) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1649_1678 : stat (block 1649 1678) = (4,7666668658793,7648255633536) := by decide

private lemma b_1621_1678 : stat (block 1621 1678) = (7,33099843573079360816747,32959548239714511851520) := (block_join 1621 1649 1678 (by decide) (by decide)).trans (congrArg₂ joinStat b_1621_1649 b_1649_1678)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1678_1707 : stat (block 1678 1707) = (3,4881262679,4872635136) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1707_1736 : stat (block 1707 1736) = (4,8782269765251,8761880951040) := by decide

private lemma b_1678_1736 : stat (block 1678 1736) = (7,42868565642029797367429,42693448979486599741440) := (block_join 1678 1707 1736 (by decide) (by decide)).trans (congrArg₂ joinStat b_1678_1707 b_1707_1736)

private lemma b_1621_1736 : stat (block 1621 1736) = (14,1418942816953470691448910972333807075895533463,1407156791159178880910184232204445447670988800) := (block_join 1621 1678 1736 (by decide) (by decide)).trans (congrArg₂ joinStat b_1621_1678 b_1678_1736)

private lemma b_1507_1736 : stat (block 1507 1736) = (31,3073243547094325130023012261783397962150916670893679367629750327793158820719745033463721934922972833,3014900055694962112883769429555108272579802495278339093081275779096883711417181171164989358080000000) := (block_join 1507 1621 1736 (by decide) (by decide)).trans (congrArg₂ joinStat b_1507_1621 b_1621_1736)

private lemma b_1278_1736 : stat (block 1278 1736) = (64,165329228533548096452748034999976384302755983105648958895923081236414005182590038688316156620762924602958382388021954242842554408859697623642901686052978391307758407476557834145811087231218254692016691159,158381584767480128397802630895984878307038461789238937775070396195207382670583197786394772542083538985674537911856066995152919696703964884627356919574837085354434889777828750801901505740800000000000000000) := (block_join 1278 1507 1736 (by decide) (by decide)).trans (congrArg₂ joinStat b_1278_1507 b_1507_1736)

private lemma b_821_1736 : stat (block 821 1736) = (129,1000129739998250130793846903667205969564808839759152091779680086808233015555999345519917935377435304780309549062369257222265093845558126812127969829291999741980463573681269142882223908093733263674551890774904859038578935457398729664955349779877934072374392197250174757484379563864701062006325600078224761296589144614395699891361097909423167147119762312155945524179131623524839006062565861022981497521,898902844361422330421517826048870360948514472274660197524040608198768044706454778408180139265285357654950276007823366170669677387445380420658144199011810254971530561452632588066017298300738851539454479114549644683562484163801786074303860079846761693306350324983886449147343344201357306340748663276322980653722024852193920535315390813077309779741725276772113580032000000000000000000000000000000000000) := (block_join 821 1278 1736 (by decide) (by decide)).trans (congrArg₂ joinStat b_821_1278 b_1278_1736)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1736_1764 : stat (block 1736 1764) = (4,9378630625729,9357211808640) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1764_1793 : stat (block 1764 1793) = (4,10129165428713,10106473234176) := by decide

private lemma b_1736_1793 : stat (block 1736 1793) = (8,94997701102803157733156777,94568410690535759220080640) := (block_join 1736 1764 1793 (by decide) (by decide)).trans (congrArg₂ joinStat b_1736_1764 b_1764_1793)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1793_1821 : stat (block 1793 1821) = (2,3261611,3258000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1821_1850 : stat (block 1821 1850) = (3,6165125311,6155043960) := by decide

private lemma b_1793_1850 : stat (block 1793 1850) = (5,20108240530736021,20053133221680000) := (block_join 1793 1821 1850 (by decide) (by decide)).trans (congrArg₂ joinStat b_1793_1821 b_1821_1850)

private lemma b_1736_1850 : stat (block 1736 1850) = (13,1910236623642132455905232311073487594164317,1896392938139860702774220448552596275200000) := (block_join 1736 1793 1850 (by decide) (by decide)).trans (congrArg₂ joinStat b_1736_1793 b_1793_1850)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1850_1878 : stat (block 1850 1878) = (5,22854226572329917,22793177293286400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1878_1907 : stat (block 1878 1907) = (3,6747468331,6736761600) := by decide

private lemma b_1850_1907 : stat (block 1850 1907) = (8,154208170026294795841358527,153552201531403757322240000) := (block_join 1850 1878 1907 (by decide) (by decide)).trans (congrArg₂ joinStat b_1850_1878 b_1878_1907)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1907_1936 : stat (block 1907 1936) = (4,13616948372693,13588615662720) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1936_1965 : stat (block 1936 1965) = (2,3802499,3798600) := by decide

private lemma b_1907_1965 : stat (block 1907 1965) = (6,51778432570216759807,51617715456408192000) := (block_join 1907 1936 1965 (by decide) (by decide)).trans (congrArg₂ joinStat b_1907_1936 b_1936_1965)

private lemma b_1850_1965 : stat (block 1850 1965) = (14,7984657333483026346586421752335701666930324289,7926013846353045373956167583050319790080000000) := (block_join 1850 1907 1965 (by decide) (by decide)).trans (congrArg₂ joinStat b_1850_1907 b_1907_1965)

private lemma b_1736_1965 : stat (block 1736 1965) = (27,15252584865652008699234453085717423860723631250850491052244044885993946267443360762195613,15030836685822670168713184387238060748211405058542146525039596926007053910016000000000000) := (block_join 1736 1850 1965 (by decide) (by decide)).trans (congrArg₂ joinStat b_1736_1850 b_1850_1965)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1965_1993 : stat (block 1965 1993) = (3,7758374629,7746623376) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_1993_2022 : stat (block 1993 2022) = (6,64639364166339388219,64446006870408683520) := by decide

private lemma b_1965_2022 : stat (block 1965 2022) = (9,501496402982819245361671095751,499238943312164510429417963520) := (block_join 1965 1993 2022 (by decide) (by decide)).trans (congrArg₂ joinStat b_1965_1993 b_1993_2022)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2022_2050 : stat (block 2022 2050) = (3,8385964537,8373587664) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2050_2079 : stat (block 2050 2079) = (3,8762916391,8750171232) := by decide

private lemma b_2022_2079 : stat (block 2022 2079) = (6,73485506095622025967,73270325886162882048) := (block_join 2022 2050 2079 (by decide) (by decide)).trans (congrArg₂ joinStat b_2022_2050 b_2050_2079)

private lemma b_1965_2079 : stat (block 1965 2079) = (15,36852716978326483620320791611677742830415465366217,36579400071545890968735141247184520636066126888960) := (block_join 1965 2022 2079 (by decide) (by decide)).trans (congrArg₂ joinStat b_1965_2022 b_2022_2079)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2079_2107 : stat (block 2079 2107) = (5,39667486059740711,39572577874851840) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2107_2136 : stat (block 2107 2136) = (4,20237033076157,20198894284800) := by decide

private lemma b_2079_2136 : stat (block 2079 2136) = (9,802752227438969475802136327627,799322317071147760622764032000) := (block_join 2079 2107 2136 (by decide) (by decide)).trans (congrArg₂ joinStat b_2079_2107 b_2107_2136)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2136_2165 : stat (block 2136 2165) = (5,45618621452253523,45512480550297600) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2165_2194 : stat (block 2165 2194) = (1,2179,2178) := by decide

private lemma b_2136_2194 : stat (block 2136 2194) = (6,99402976144460426617,99126182638548172800) := (block_join 2136 2165 2194 (by decide) (by decide)).trans (congrArg₂ joinStat b_2136_2165 b_2165_2194)

private lemma b_2079_2194 : stat (block 2079 2194) = (15,79795960514028353511472881929052290120990103247859,79233769989062104912428190923563586719160729600000) := (block_join 2079 2136 2194 (by decide) (by decide)).trans (congrArg₂ joinStat b_2079_2136 b_2136_2194)

private lemma b_1965_2194 : stat (block 1965 2194) = (30,2940697948837202384701237506069108785372744408723875000118205940831816007014904834585474380556179403,2898323771606749029112951690203456957783701811179717877573080100264610671558493297870651785216000000) := (block_join 1965 2079 2194 (by decide) (by decide)).trans (congrArg₂ joinStat b_1965_2079 b_2079_2194)

private lemma b_1736_2194 : stat (block 1736 2194) = (57,44853245028888218086298771329756566811376390093395216740241309487885720538793340585687177923460621754399683892301256146130115294513064741499327184545825324821962011296772684926521007559039,43564231273658649206552244390527929249847693115489622583323792019617395143180280772564456794717187941436024324401731540955283575067494572621627872914684508116183423123456000000000000000000) := (block_join 1736 1965 2194 (by decide) (by decide)).trans (congrArg₂ joinStat b_1736_1965 b_1965_2194)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2194_2222 : stat (block 2194 2222) = (4,23897188142533,23853983791680) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2222_2251 : stat (block 2222 2251) = (3,11234386249,11219344656) := by decide

private lemma b_2194_2251 : stat (block 2194 2251) = (7,268470241858238587228717,267626065577495625262080) := (block_join 2194 2222 2251 (by decide) (by decide)).trans (congrArg₂ joinStat b_2194_2222 b_2222_2251)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2251_2279 : stat (block 2251 2279) = (4,26318488687429,26272040256000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2279_2308 : stat (block 2279 2308) = (4,27476189298587,27428216578560) := by decide

private lemma b_2251_2308 : stat (block 2251 2308) = (8,723131777228519709794362823,720595210102214906511360000) := (block_join 2251 2279 2308 (by decide) (by decide)).trans (congrArg₂ joinStat b_2251_2279 b_2279_2308)

private lemma b_2194_2308 : stat (block 2194 2308) = (15,194139363127918593430538710060189695241888382788091,192850060953644604632816658582082895498497228800000) := (block_join 2194 2251 2308 (by decide) (by decide)).trans (congrArg₂ joinStat b_2194_2251 b_2251_2308)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2308_2336 : stat (block 2308 2336) = (3,12449118967,12433011360) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2336_2365 : stat (block 2336 2365) = (5,71212615484344871,71061033646512000) := by decide

private lemma b_2308_2365 : stat (block 2308 2365) = (8,886534322115835625135268257,883502638580425920376320000) := (block_join 2308 2336 2365 (by decide) (by decide)).trans (congrArg₂ joinStat b_2308_2336 b_2336_2365)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2365_2394 : stat (block 2365 2394) = (6,182811293610836059357,182351354797695283200) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2394_2423 : stat (block 2394 2423) = (3,13979901413,13962498880) := by decide

private lemma b_2365_2423 : stat (block 2365 2423) = (9,2555683861862484898316276171441,2546080587129303018261282816000) := (block_join 2365 2394 2423 (by decide) (by decide)).trans (congrArg₂ joinStat b_2365_2394 b_2394_2423)

private lemma b_2308_2423 : stat (block 2308 2423) = (17,2265701460018638944351016340899897101877540298066457248337,2249468916767139231872012451081649798689076669317120000000) := (block_join 2308 2365 2423 (by decide) (by decide)).trans (congrArg₂ joinStat b_2308_2365 b_2365_2423)

private lemma b_2194_2423 : stat (block 2194 2423) = (32,439861838486013876682400992339197446016246765610501532381019998077235058756778968532808970530901480033154667,433810217711871702659080369996131314510624120224103140190169571143913960316609475147718308397056000000000000) := (block_join 2194 2308 2423 (by decide) (by decide)).trans (congrArg₂ joinStat b_2194_2308 b_2308_2423)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2423_2451 : stat (block 2423 2451) = (4,35270424939077,35212568254080) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2451_2480 : stat (block 2451 2480) = (4,37160179330213,37100012639616) := by decide

private lemma b_2423_2480 : stat (block 2423 2480) = (8,1310655315788918245190433401,1306386727299709105361633280) := (block_join 2423 2451 2480 (by decide) (by decide)).trans (congrArg₂ joinStat b_2423_2451 b_2451_2480)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2480_2508 : stat (block 2480 2508) = (1,2503,2502) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2508_2537 : stat (block 2508 2537) = (2,6380651,6375600) := by decide

private lemma b_2480_2537 : stat (block 2480 2537) = (3,15970769453,15951751200) := (block_join 2480 2508 2537 (by decide) (by decide)).trans (congrArg₂ joinStat b_2480_2508 b_2508_2537)

private lemma b_2423_2537 : stat (block 2423 2537) = (11,20932173880813724106201737928521699653,20839156044867207481103360108199936000) := (block_join 2423 2480 2537 (by decide) (by decide)).trans (congrArg₂ joinStat b_2423_2480 b_2480_2537)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2537_2565 : stat (block 2537 2565) = (5,107354457876499411,107143941217622400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2565_2594 : stat (block 2565 2594) = (3,17326916077,17306835840) := by decide

private lemma b_2537_2594 : stat (block 2537 2594) = (8,1860121682117936924936930647,1854322601904000591906816000) := (block_join 2537 2565 2594 (by decide) (by decide)).trans (congrArg₂ joinStat b_2537_2565 b_2565_2594)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2594_2623 : stat (block 2594 2623) = (3,17895540613,17875023360) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2623_2652 : stat (block 2623 2652) = (2,6969551,6964272) := by decide

private lemma b_2594_2652 : stat (block 2594 2652) = (5,124723882974874763,124486524685393920) := (block_join 2594 2623 2652 (by decide) (by decide)).trans (congrArg₂ joinStat b_2594_2623 b_2623_2652)

private lemma b_2537_2652 : stat (block 2537 2652) = (13,232001598999504759115161693205450708441561661,230838176356606252444004485116916892958720000) := (block_join 2537 2594 2652 (by decide) (by decide)).trans (congrArg₂ joinStat b_2537_2594 b_2594_2652)

private lemma b_2423_2652 : stat (block 2423 2652) = (24,4856297810884452945469325533041321209540522772221758842452408916876945297321803633,4810472778207893678407371562363016670031476414955571611603893634652354641920000000) := (block_join 2423 2537 2652 (by decide) (by decide)).trans (congrArg₂ joinStat b_2423_2537 b_2537_2652)

private lemma b_2194_2652 : stat (block 2194 2652) = (56,2136100083331240003610861710993271720507942293077046106561077858367578281637765100729685603749365758256561937484730175973667201844101541855710109559034260003747013455059396338997231291505211,2086832243211398674960840033068801834098032906072893017802652487828027829366625703148075123357805230744015272159483811721234555545372100841772789631915778920893596062187520000000000000000000) := (block_join 2194 2423 2652 (by decide) (by decide)).trans (congrArg₂ joinStat b_2194_2423 b_2423_2652)

private lemma b_1736_2652 : stat (block 1736 2652) = (113,95811020443884649097192705047808398168998536626239176069563001081225891292558655893417731914037908697084129231332889954351869657375074822393489154062420595153841949093395065796913786219931434339281806996707791181064457796123112591144241791179321819120862848490059634484412038676351206190138293494916725155052596397079682648511977979346986364004445210886844830315825439258652229,90911242472589246506998617446664970673544192700337210743626915768465049409717203381262741213494464009152868036015443418890570986323910469285991003059207958560455746900539939487727604810277950832488808046566853108476774048694699334528173522066263397091800042121805969422653119989843428362046189723962013617764316588627746682266736934382469120000000000000000000000000000000000000) := (block_join 1736 2194 2652 (by decide) (by decide)).trans (congrArg₂ joinStat b_1736_2194 b_2194_2652)

private lemma b_821_2652 : stat (block 821 2652) = (242,95823450965509381937281716315018794997098927629240566538013195736044432670688362214613705654170622930547808201841922131413753986935301987066352986327781141640868027652235277246582471427370062985048594380949934530748586414614286338549655065064606153091547905176488625192142365788683142943823446478111364518045188225737071611148202723038938777473169688802366925556171001470625187527399364012221392458540600405169386647725216665480685586839835853451904227753513275318927071607432039344319968579074473776173108082529397999561854713144838845025244574374540541426630822996889663379796624454029391139004110532914256423886801713953037956778033563954841708474129293199071739863826737422217025140991592854851747688463718112959047324026452893110757812446946980379960386345621278564624309,81720374443041418844916999022826511090499281606002487761126307965349665637321300223960544208546503587751873159018109980558604753724374197098078646159395585910612020663448522685370818738897828978121824910215531734769318729425464988657952922978887731209056837942858639935220131808543357887018550124071661818009914052671513927843502227598946777876482951321406226132501539284014736806402376850870664383372143679185091067032322180255220675139978169279661504074315466994713992703010633052994198277071207021722196777608404780301695619744382150349501600586305660002524227141414967316447670712618219106221103584461065771797977306917033506780048738153151091678278814476254822582035416429935940750286023382888611840000000000000000000000000000000000000000000000000000000000000000000000000) := (block_join 821 1736 2652 (by decide) (by decide)).trans (congrArg₂ joinStat b_821_1736 b_1736_2652)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2652_2680 : stat (block 2652 2680) = (5,134525098090407223,134272930940881920) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2680_2709 : stat (block 2680 2709) = (6,381422786925856069481,380573758563619332096) := by decide

private lemma b_2652_2709 : stat (block 2652 2709) = (11,51310937825117281435713688277472261263,51100754001524727784127560611602104320) := (block_join 2652 2680 2709 (by decide) (by decide)).trans (congrArg₂ joinStat b_2652_2680 b_2680_2709)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2709_2737 : stat (block 2709 2737) = (5,149043745089609283,148770026883878400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2737_2766 : stat (block 2737 2766) = (3,20743879777,20721239040) := by decide

private lemma b_2709_2766 : stat (block 2709 2766) = (8,3091745529652689058455169891,3082699289048070648692736000) := (block_join 2709 2737 2766 (by decide) (by decide)).trans (congrArg₂ joinStat b_2709_2737 b_2737_2766)

private lemma b_2652_2766 : stat (block 2652 2766) = (19,158640362643093426477030057792737839994239278952342387168603232333,157528258030320629649589795159297061917692207780664794698219520000) := (block_join 2652 2709 2766 (by decide) (by decide)).trans (congrArg₂ joinStat b_2652_2709 b_2709_2766)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2766_2794 : stat (block 2766 2794) = (4,59812697567941,59726712424320) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2794_2823 : stat (block 2794 2823) = (4,61904717895829,61816486636800) := by decide

private lemma b_2766_2823 : stat (block 2766 2823) = (8,3702688169531924927288018089,3692095520437973811326976000) := (block_join 2766 2794 2823 (by decide) (by decide)).trans (congrArg₂ joinStat b_2766_2794 b_2794_2823)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2823_2851 : stat (block 2823 2851) = (3,22849819303,22825670784) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2851_2880 : stat (block 2851 2880) = (4,67091419458433,66997698768000) := by decide

private lemma b_2823_2880 : stat (block 2823 2880) = (7,1533026811406972169532199,1529267415363970394112000) := (block_join 2823 2851 2880 (by decide) (by decide)).trans (congrArg₂ joinStat b_2823_2851 b_2851_2880)

private lemma b_2766_2880 : stat (block 2766 2880) = (15,5676320238171845271427371393030277102769320979947711,5646201373817073339958661386246454184417165312000000) := (block_join 2766 2823 2880 (by decide) (by decide)).trans (congrArg₂ joinStat b_2766_2823 b_2823_2880)

private lemma b_2652_2880 : stat (block 2652 2880) = (34,900493501061911983814069778108098386209983625296045511966411689927251096339705047627334782066826171812932151924539763,889436266905806754684442308639920861825460534144128244055741652733803333415497437909121794702170371905290240000000000) := (block_join 2652 2766 2880 (by decide) (by decide)).trans (congrArg₂ joinStat b_2652_2766 b_2766_2880)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2880_2908 : stat (block 2880 2908) = (3,24279644017,24254498112) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2908_2937 : stat (block 2908 2937) = (3,24837213631,24811684128) := by decide

private lemma b_2880_2937 : stat (block 2880 2937) = (6,603038705334859995727,601794945838116366336) := (block_join 2880 2908 2937 (by decide) (by decide)).trans (congrArg₂ joinStat b_2880_2908 b_2908_2937)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2937_2965 : stat (block 2937 2965) = (4,76040682997397,75937733119872) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2965_2994 : stat (block 2965 2994) = (2,8820899,8814960) := by decide

private lemma b_2937_2994 : stat (block 2937 2994) = (6,670747184611056199903,669388079942346885120) := (block_join 2937 2965 2994 (by decide) (by decide)).trans (congrArg₂ joinStat b_2937_2965 b_2965_2994)

private lemma b_2880_2994 : stat (block 2880 2994) = (12,404486513814853658844481804871475437814481,402834363313585352131623374128822427320320) := (block_join 2880 2937 2994 (by decide) (by decide)).trans (congrArg₂ joinStat b_2880_2937 b_2937_2994)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_2994_3022 : stat (block 2994 3022) = (4,81811871909791,81703114920000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3022_3051 : stat (block 3022 3051) = (4,85124933099659,85012888688640) := by decide

private lemma b_2994_3051 : stat (block 2994 3051) = (8,6964230123078830261660861269,6945817814209122018508800000) := (block_join 2994 3022 3051 (by decide) (by decide)).trans (congrArg₂ joinStat b_2994_3022 b_3022_3051)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3051_3080 : stat (block 3051 3080) = (3,28905919873,28877672880) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3080_3109 : stat (block 3080 3109) = (2,9523387,9517216) := by decide

private lemma b_3051_3109 : stat (block 3051 3109) = (5,275282261541569851,274835050376302080) := (block_join 3051 3080 3109 (by decide) (by decide)).trans (congrArg₂ joinStat b_3051_3080 b_3080_3109)

private lemma b_2994_3109 : stat (block 2994 3109) = (13,1917129018177065745750737271399612858984000919,1908954188872780451200913143978659938304000000) := (block_join 2994 3051 3109 (by decide) (by decide)).trans (congrArg₂ joinStat b_2994_3051 b_3051_3109)

private lemma b_2880_3109 : stat (block 2880 3109) = (25,775452833095734535008971374160698379538204991733368773708889866675507533892074655508039,768992345269368272619180763778312664818476615226362858038412225435235895245537280000000) := (block_join 2880 2994 3109 (by decide) (by decide)).trans (congrArg₂ joinStat b_2880_2994 b_2994_3109)

private lemma b_2652_3109 : stat (block 2652 3109) = (59,698290236582756482848033368802277426461204012033570808761010680411913882905919544829687661299137829768567906977515271966669888774334655612481732043483863491763943260395048659109290932696311643598021654757,683969680855528141222898805288371220689331120020547851978383351491054879020884943908006635429748121728599628545681719961731792848379185696733745146003484092245640307755176055378183140147200000000000000000) := (block_join 2652 2880 3109 (by decide) (by decide)).trans (congrArg₂ joinStat b_2652_2880 b_2880_3109)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3109_3137 : stat (block 3109 3137) = (3,30264246491,30235121280) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3137_3166 : stat (block 3137 3166) = (2,9922331,9916032) := by decide

private lemma b_3109_3166 : stat (block 3109 3166) = (5,300291871149290521,299812430136360960) := (block_join 3109 3137 3166 (by decide) (by decide)).trans (congrArg₂ joinStat b_3109_3137 b_3137_3166)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3166_3194 : stat (block 3166 3194) = (5,324670507102932271,324160174860825600) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3194_3223 : stat (block 3194 3223) = (4,106504618601639,106372067128320) := by decide

private lemma b_3166_3223 : stat (block 3166 3223) = (9,34578908530198527425628546592169,34481587880623690036656340992000) := (block_join 3166 3194 3223 (by decide) (by decide)).trans (congrArg₂ joinStat b_3166_3194 b_3194_3223)

private lemma b_3109_3223 : stat (block 3109 3223) = (14,10383765144833479072171491999977977431416684530049,10338008657450280851182938439861024407756472320000) := (block_join 3109 3166 3223 (by decide) (by decide)).trans (congrArg₂ joinStat b_3109_3166 b_3166_3223)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3223_3251 : stat (block 3223 3251) = (1,3229,3228) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3251_3280 : stat (block 3251 3280) = (5,367183955462968219,366620821950240000) := by decide

private lemma b_3223_3280 : stat (block 3223 3280) = (6,1185636992189924379151,1183452013255374720000) := (block_join 3223 3251 3280 (by decide) (by decide)).trans (congrArg₂ joinStat b_3223_3251 b_3251_3280)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3280_3309 : stat (block 3280 3309) = (3,36013226693,35980520400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3309_3338 : stat (block 3309 3338) = (5,405179493694551319,404570198949396480) := by decide

private lemma b_3280_3338 : stat (block 3280 3338) = (8,14591820957776840750069158067,14556646296530818616328192000) := (block_join 3280 3309 3338 (by decide) (by decide)).trans (congrArg₂ joinStat b_3280_3309 b_3309_3338)

private lemma b_3223_3338 : stat (block 3223 3338) = (14,17300602710952435010263337027193496470188258261117,17227092365875791680147068266566095460106240000000) := (block_join 3223 3280 3338 (by decide) (by decide)).trans (congrArg₂ joinStat b_3223_3280 b_3280_3338)

private lemma b_3109_3338 : stat (block 3109 3338) = (28,179645395414599491997029956012316656686721782100178138082877825057684122013524265582518379074804733,178093830021119575590002619011720701433040724626278103782533203262410360119047714819276800000000000) := (block_join 3109 3223 3338 (by decide) (by decide)).trans (congrArg₂ joinStat b_3109_3223 b_3223_3338)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3338_3366 : stat (block 3338 3366) = (4,126319560292579,126168910076160) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3366_3395 : stat (block 3366 3395) = (4,130669567103917,130515041764800) := by decide

private lemma b_3338_3395 : stat (block 3338 3395) = (8,16506122260188440990216931943,16466940568009317948807168000) := (block_join 3338 3366 3395 (by decide) (by decide)).trans (congrArg₂ joinStat b_3338_3366 b_3366_3395)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3395_3423 : stat (block 3395 3423) = (2,11628091,11621272) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3423_3452 : stat (block 3423 3452) = (2,11840417,11833536) := by decide

private lemma b_3395_3452 : stat (block 3395 3452) = (4,137681446353947,137520740577792) := (block_join 3395 3423 3452 (by decide) (by decide)).trans (congrArg₂ joinStat b_3395_3423 b_3423_3452)

private lemma b_3338_3452 : stat (block 3338 3452) = (12,2272586786477825243645657166760141988429021,2264545861963128255886483696941511213056000) := (block_join 3338 3395 3452 (by decide) (by decide)).trans (congrArg₂ joinStat b_3338_3395 b_3395_3452)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3452_3480 : stat (block 3452 3480) = (5,498323779650735373,497604779745730560) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3480_3509 : stat (block 3480 3509) = (2,12215009,12208020) := by decide

private lemma b_3452_3509 : stat (block 3452 3509) = (7,6087029453347749437813357,6074769103231473591091200) := (block_join 3452 3480 3509 (by decide) (by decide)).trans (congrArg₂ joinStat b_3452_3480 b_3480_3509)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3509_3538 : stat (block 3509 3538) = (5,543005155846543393,542235019171023360) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3538_3567 : stat (block 3538 3567) = (5,562703389343467039,561910979246924160) := by decide

private lemma b_3509_3567 : stat (block 3509 3567) = (10,305550841625827504217004674578723327,304687810604364431280858279508377600) := (block_join 3509 3538 3567 (by decide) (by decide)).trans (congrArg₂ joinStat b_3509_3538 b_3538_3567)

private lemma b_3452_3567 : stat (block 3452 3567) = (17,1859896972471605557065168752742205941345699651244343568078739,1850908097990635985779432235187601305789992952747125637120000) := (block_join 3452 3509 3567 (by decide) (by decide)).trans (congrArg₂ joinStat b_3452_3509 b_3509_3567)

private lemma b_3338_3567 : stat (block 3338 3567) = (29,4226777283849082273217536493958635755280210070555649258560900679075321210814479091264559525913840684519,4191466274178739026578358223853730369770599851374674918566287677175599975097129941742088062238720000000) := (block_join 3338 3452 3567 (by decide) (by decide)).trans (congrArg₂ joinStat b_3338_3452 b_3452_3567)

private lemma b_3109_3567 : stat (block 3109 3567) = (57,759321076486515220028077865067137570790475553181806697347227791175757693258639455317018910333419434297893576152876725342717234345175751326760965217910436153458846883128752043683330443849708110981028427,746474282172843726624276132740111855790358570601306922243325142650038636978329587904508424549339040112403502073789213312569906198930072368333878628838100986929990390053671235219357696000000000000000000) := (block_join 3109 3338 3567 (by decide) (by decide)).trans (congrArg₂ joinStat b_3109_3338 b_3338_3567)

private lemma b_2652_3567 : stat (block 2652 3567) = (116,530226494142042043696662559582557515745368072957752725689579528890202624175058870817100558356908476856008432657638916292679946181571720848057427298800799930534115007134654219824515076559863815616202278189176009448863631020463778336840619364040932569148224054940526419836183430856934511610361398343275189010509206505842972306897783108204075395770602545373113758334417621065745260787927774394783548196777239,510565776544619383487244286539092364562627814026340997770300242916950575333893034415969173446891932746060863120836161815630603988871219239541665824731899282341957335380294515818457292207727601905564378546315468641095957879437930182120033181339302723270232710378681976077255603031109899040283886299299113539218067698308850971866268078018141624601018178004968080734892851200000000000000000000000000000000000) := (block_join 2652 3109 3567 (by decide) (by decide)).trans (congrArg₂ joinStat b_2652_3109 b_3109_3567)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3567_3595 : stat (block 3567 3595) = (4,164625913015969,164442152246400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3595_3624 : stat (block 3595 3624) = (4,170777616011581,170588728364544) := by decide

private lemma b_3567_3624 : stat (block 3567 3624) = (8,28114420958597088448541936989,28051977641242118527711641600) := (block_join 3567 3595 3624 (by decide) (by decide)).trans (congrArg₂ joinStat b_3567_3595 b_3595_3624)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3624_3652 : stat (block 3624 3652) = (3,48109264921,48069592560) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3652_3681 : stat (block 3652 3681) = (4,181410053834369,181212411841920) := by decide

private lemma b_3624_3681 : stat (block 3624 3681) = (7,8727504339250530075869849,8710806804056013528115200) := (block_join 3624 3652 3681 (by decide) (by decide)).trans (congrArg₂ joinStat b_3624_3652 b_3652_3681)

private lemma b_3567_3681 : stat (block 3567 3681) = (15,245368730911672136803210734715171659175375199522944661,244355357704559007320859707384491833267079945912320000) := (block_join 3567 3624 3681 (by decide) (by decide)).trans (congrArg₂ joinStat b_3567_3624 b_3624_3681)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3681_3709 : stat (block 3681 3709) = (3,50502465527,50461488000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3709_3738 : stat (block 3709 3738) = (4,191911232401961,191705069020608) := by decide

private lemma b_3681_3738 : stat (block 3681 3738) = (7,9691990398624120809698447,9673723039922582344704000) := (block_join 3681 3709 3738 (by decide) (by decide)).trans (congrArg₂ joinStat b_3681_3709 b_3709_3738)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3738_3767 : stat (block 3738 3767) = (2,14062379,14054880) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3767_3796 : stat (block 3767 3796) = (4,203508002832781,203292563378688) := by decide

private lemma b_3738_3796 : stat (block 3738 3796) = (6,2861806665367640045999,2857252583179854397440) := (block_join 3738 3767 3796 (by decide) (by decide)).trans (congrArg₂ joinStat b_3738_3767 b_3767_3796)

private lemma b_3681_3796 : stat (block 3681 3796) = (13,27736602723461679558932250385537725180398863553,27640270144785272152782421482287520295157760000) := (block_join 3681 3738 3796 (by decide) (by decide)).trans (congrArg₂ joinStat b_3681_3738 b_3738_3796)

private lemma b_3567_3796 : stat (block 3567 3796) = (28,6805695010057021389602230202795191431902580385481362291037237741840867906265551019156069592508840533,6754048098279648160525613711502079505806836732024630813374158320568856327911748822801527603200000000) := (block_join 3567 3681 3796 (by decide) (by decide)).trans (congrArg₂ joinStat b_3567_3681 b_3681_3796)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3796_3824 : stat (block 3796 3824) = (4,210934811050853,210713500495680) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3824_3853 : stat (block 3824 3853) = (3,56785116901,56740807200) := by decide

private lemma b_3796_3853 : stat (block 3796 3853) = (7,11977957904013034260766553,11956054106062483312896000) := (block_join 3796 3824 3853 (by decide) (by decide)).trans (congrArg₂ joinStat b_3796_3824 b_3824_3853)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3853_3881 : stat (block 3853 3881) = (3,57705806903,57661019424) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3881_3910 : stat (block 3881 3910) = (3,58969167563,58923728640) := by decide

private lemma b_3853_3910 : stat (block 3853 3910) = (6,3402863396621129087389,3397602261645545103360) := (block_join 3853 3881 3910 (by decide) (by decide)).trans (congrArg₂ joinStat b_3853_3881 b_3881_3910)

private lemma b_3796_3910 : stat (block 3796 3910) = (13,40759354517834693854559897335944707312465300117,40621916471114399294846078250697723540930560000) := (block_join 3796 3853 3910 (by decide) (by decide)).trans (congrArg₂ joinStat b_3796_3853 b_3853_3910)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3910_3938 : stat (block 3910 3938) = (6,3637642638040815250381,3632080713431774630400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3938_3967 : stat (block 3938 3967) = (2,15563021,15555132) := by decide

private lemma b_3910_3967 : stat (block 3910 3967) = (8,56612708766324606598799761001,56497494932085427370123212800) := (block_join 3910 3938 3967 (by decide) (by decide)).trans (congrArg₂ joinStat b_3910_3938 b_3938_3967)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3967_3996 : stat (block 3967 3996) = (2,15824363,15816408) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_3996_4025 : stat (block 3996 4025) = (6,4161929534827264492927,4155707101381839360000) := by decide

private lemma b_3967_4025 : stat (block 3967 4025) = (8,65859883739527775633087780501,65728359043952535108218880000) := (block_join 3967 3996 4025 (by decide) (by decide)).trans (congrArg₂ joinStat b_3967_3996 b_3996_4025)

private lemma b_3910_4025 : stat (block 3910 4025) = (16,3728506417529883517141825586736478849537422037652348041501,3713487631979999718380787398983054679220527551217664000000) := (block_join 3910 3967 4025 (by decide) (by decide)).trans (congrArg₂ joinStat b_3910_3967 b_3967_4025)

private lemma b_3796_4025 : stat (block 3796 4025) = (29,151971514894122307110297848101695586289479384476743084618323432627972068633240779678607890104347136155617,150848984402807957269186014002255228361844762447060935442502083749337224812206573954671669411840000000000) := (block_join 3796 3910 4025 (by decide) (by decide)).trans (congrArg₂ joinStat b_3796_3910 b_3910_4025)

private lemma b_3567_4025 : stat (block 3567 4025) = (57,1034271780585734490789460462560541115812606106734469515541025297287433196751257284546250666422930391475243738494042785064355750992306604037444420410756154695723701370769999649422539388600016076711725223861,1018841296233201390658613310532098979122349512208196914400259295419679792423036070183741190588447073083908589352860060275525206688158867728023840031648283277472834019870081479094868901888000000000000000000) := (block_join 3567 3796 4025 (by decide) (by decide)).trans (congrArg₂ joinStat b_3567_3796 b_3796_4025)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4025_4053 : stat (block 4025 4053) = (3,66052863473,66003854400) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4053_4082 : stat (block 4053 4082) = (3,67402052719,67352378496) := by decide

private lemma b_4025_4082 : stat (block 4025 4082) = (6,4452098586048055433087,4445516583743674982400) := (block_join 4025 4053 4082 (by decide) (by decide)).trans (congrArg₂ joinStat b_4025_4053 b_4053_4082)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4082_4110 : stat (block 4082 4110) = (3,68635553837,68585275440) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4110_4139 : stat (block 4110 4139) = (4,289529108982229,289248454402560) := by decide

private lemma b_4082_4139 : stat (block 4082 4139) = (7,19871990746928418805762673,19838184915793858241126400) := (block_join 4082 4110 4139 (by decide) (by decide)).trans (congrArg₂ joinStat b_4082_4110 b_4110_4139)

private lemma b_4025_4139 : stat (block 4025 4139) = (13,88472061906360054329996306895579418582353761551,88190980034535217238579566808588970476175360000) := (block_join 4025 4082 4139 (by decide) (by decide)).trans (congrArg₂ joinStat b_4025_4082 b_4082_4139)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4139_4167 : stat (block 4139 4167) = (4,297184601160121,296898398552448) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4167_4196 : stat (block 4167 4196) = (1,4177,4176) := by decide

private lemma b_4139_4196 : stat (block 4139 4196) = (5,1241340079045825417,1239847712355022848) := (block_join 4139 4167 4196 (by decide) (by decide)).trans (congrArg₂ joinStat b_4139_4167 b_4167_4196)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4196_4225 : stat (block 4196 4225) = (4,314739354185953,314440562016000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4225_4254 : stat (block 4225 4254) = (5,1369359242504506661,1367744958466790400) := by decide

private lemma b_4196_4254 : stat (block 4196 4254) = (9,430991243634434227793277521132933,430074493434848151047673446400000) := (block_join 4196 4225 4254 (by decide) (by decide)).trans (congrArg₂ joinStat b_4196_4225 b_4225_4254)

private lemma b_4139_4254 : stat (block 4139 4254) = (14,535006704441227184912107657799779151924349967158061,533226876827441772655285418474673847514903347200000) := (block_join 4139 4196 4254 (by decide) (by decide)).trans (congrArg₂ joinStat b_4139_4196 b_4196_4254)

private lemma b_4025_4254 : stat (block 4025 4254) = (27,47333146275641928122665216112614827321710597009939723394641576360792065278615287953538136721512611,47025800848166486852091833692694426291164734590110567914858348999864542584994590718164992000000000) := (block_join 4025 4139 4254 (by decide) (by decide)).trans (congrArg₂ joinStat b_4025_4139 b_4139_4254)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4254_4282 : stat (block 4254 4282) = (4,331193373240817,330882939475200) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4282_4311 : stat (block 4282 4311) = (3,78934974739,78879783936) := by decide

private lemma b_4254_4311 : stat (block 4254 4311) = (7,26142740550488088458721763,26099974773912341230387200) := (block_join 4254 4282 4311 (by decide) (by decide)).trans (congrArg₂ joinStat b_4254_4282 b_4282_4311)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4311_4339 : stat (block 4311 4339) = (2,18766199,18757536) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4339_4368 : stat (block 4339 4368) = (4,358716894152801,358387303336128) := by decide

private lemma b_4311_4368 : stat (block 4311 4368) = (6,6731752620333399973399,6722462744270341060608) := (block_join 4311 4339 4368 (by decide) (by decide)).trans (congrArg₂ joinStat b_4311_4339 b_4339_4368)

private lemma b_4254_4368 : stat (block 4254 4368) = (13,175986462203444420764901677234873254693742382437,175456108044021431905314580032320083326507417600) := (block_join 4254 4311 4368 (by decide) (by decide)).trans (congrArg₂ joinStat b_4254_4311 b_4311_4368)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4368_4396 : stat (block 4368 4396) = (2,19201843,19193080) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4396_4425 : stat (block 4396 4425) = (4,379082746710959,378739217176320) := by decide

private lemma b_4368_4425 : stat (block 4368 4425) = (6,7279087386352601097437,7269172094402483865600) := (block_join 4368 4396 4425 (by decide) (by decide)).trans (congrArg₂ joinStat b_4368_4396 b_4396_4425)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4425_4454 : stat (block 4425 4454) = (3,87903364277,87844068000) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma b_4454_4483 : stat (block 4454 4483) = (3,89134219271,89074370560) := by decide

private lemma b_4425_4483 : stat (block 4425 4483) = (6,7835197746124706382067,7824655064529838080000) := (block_join 4425 4454 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_4425_4454 b_4454_4483)

private lemma b_4368_4483 : stat (block 4368 4483) = (12,57033089083394679932577076691038222016462279,56878764243405365618833126196980482048000000) := (block_join 4368 4425 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_4368_4425 b_4425_4483)

private lemma b_4254_4483 : stat (block 4254 4483) = (25,10037051576320516443960906056901797063713002346878804134752294370496536745714953667802593923,9979726604501354764796982895390144242316601664768689821507573329082376095095639244800000000) := (block_join 4254 4368 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_4254_4368 b_4368_4483)

private lemma b_4025_4483 : stat (block 4025 4483) = (52,475085230438141396801025783995522635146842439240257668848958885509139051823827311507746527256259881488651533347562158025647514881814123790403672349267150644243861782188808902623701956462953,469304635822429462782659353520577758262380718913432615049965287568569377393161249521888639059754911819007090551246344648006426680421326751192877895310368075036629476678041600000000000000000) := (block_join 4025 4254 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_4025_4254 b_4254_4483)

private lemma b_3567_4483 : stat (block 3567 4483) = (109,491367247215240487893361476819457551664830918064663283029375150013692156003235120876427805911954167543525181718420688497857965787870271318569668459217765250221362473826277313455284428146558004332213685541978560286447240774560857293966168293507981822603955875543228712188031230141749149998640511411052802752224982774260961531227052153948343427961245269636417351367996591991923640566899678121533,478146943489574553446393045812368393377628629673783717598501151238618525448455824885870203576939361578723276208109215398276147295093868339490281416475086586196113025688578444198201514577264001962423135618993164280547449929382515686682697496138575032429511864476454616454707746746345561862118758577987586876314321707547708838685177240034265980704312714382540800000000000000000000000000000000000) := (block_join 3567 4025 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_3567_4025 b_4025_4483)

private lemma b_2652_4483 : stat (block 2652 4483) = (225,260535932827163035262602485505337823858548406057464530382430995491108876102568445083561214012092688066373506337590094390933443408364149181984673733657044802649823960224833832899919242932027650378769344411708225143203705714853411261251575180721830629572825330679153130495661860088186701623182397335138348057770214135966791401403432087572172218550081083927796194519682695806275923295673966943819806455140369820803830148419206851209393238596080263484358932711390836291066686426437762776137647735776717643021472921944329242149809710774646828601052014115213686218378025975405100269842398623310161605744750524497586791833327803955936044249671048128053547259741171349082273452635841509092471510490579569410647485367296020700032919903230694506280547717342413767890047230104648853628736001686389827970187387,244125465505190873369813466408095991460489574372026233436219989050208670543578699779914509790198528496277262671753700026339020046894530105316936801770927332852287802443542410085856479983884892782641510815901839886174873567076469528773586058567725553780749137154755997187190094820807361887862449415546928927526899812477600372965548421564542100542160563959865805807846224703387684558325348412861633774255717719375455702739368442443838853491183373586814098129032368320267824077151724121097209848802711422374573258910883201646645358001657663474205862737593828141121260324039694836056585364919161954090578438106248516543069572525166856579628901908572673592240545803356741911569642257718833137079228938234260795688568106660656012328960000000000000000000000000000000000000000000000000000000000000000000000) := (block_join 2652 3567 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_2652_3567 b_3567_4483)

private lemma b_821_4483 : stat (block 821 4483) = (467,24965452184016903227741554584150778642297192050942040526171499499235369488316214555035770091917804579116293220672305795768296654664859547065834172512759410276331665877429839282993593769547986927157258577281140894472806687588521723503920680593603614769470152611131520425375981377995596533104093878675519400828686243018299053583019861161488318895181184825404923881872338965528918825618371971433803252276485314801334891872860660089142951208131783042045851684663259227775250925745630651897825281438664936755256853320176231566400142302046803389817213924361265861817147688525957976112098881167889203340193748545800237816275207735585515327064148568227942074074181142713824442260272286174244671724287509684101731804404566249427574937359066854911172619917179342423410921433514037822257763478604983450464830120854075736857078476712485074219972709954535582459071377762764666135847652769616203014792558237977770693135024112062480940434680218643258083634343420413341953072508995096979232900263246577991321368340312463250689108375397450636419323677312855360390848440524287037705051043873345107225427238441045594710039574731191377405757389456288875210735726787181479375500823871439491215397561972094491077351467843241068427647548250136045757277928775229690581483912326634591019802824793180908890746366642608168733232321615436310188689724634147078170358506339870896785673903670412052976538800439712927902257056314685896203616686996055564957898497979639358230910230745145609165336623499828998733761416482822375700767741134039724136458982889666935628569387730994671101708383916716511985390583,19950024452165989726763403383223061898629579482896134735576037259716986335221550776575112002503787244780336227230377841993214805066095138520547132654358878640581222785095620982836310787090580241360230801031485065060328847534883712723882112655268055094244680388414510169024791603591867831606265024237984733588414054606655040885114496440301521763895227213709950441293142413413831919391361503868597419742726868879656449864983240185662954842373091711501520693637823562726709852485245831320592575071016794533005461118062025268453031658431177739396099608186778240849134431683304118566641738628600997632488071448521066424712878755860219763428974937024505801163817932836874337090827703682578898410329764499550683047809063625918178745097899765462215396760523924090086332186788185436963176224656584455886449307436848016696952161517006789548053552373824711413646750323167856850379810311557049918737422550792941822832802402691050251283839370526030553086387878532286236368408235337886115859792112615551325146476211169453841637750667734206436266160065810071517789185226097845042402465772283409689353313314070568850049228757078229709744104078970025415034118577275458579107077568643470522036784613443848562970316105104933488236051497236044620341276186725007577735142546011784692733089106705717371274676035087370837215804999936594706932006155167302222115089790072005269699074602632998468341555770867632994405141294225456116200330004630465419830886400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := (block_join 821 2652 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_821_2652 b_2652_4483)

private lemma b_6_4483 : stat (block 6 4483) = (605,255746651866942795051556739545876102969287454338042424714966976261143876301682104433853306888536043872616781611562287702762772277952794801026577025039653764392315380461912861222760216268753602518712310843585919153380519331430157663247101839529669197564434560904474261283020776504148091511552054723179391340841493939348276372420671729660637751467070910063152134721239140475314348678178656346685033923194573287072679738557765365669214317064493230818749395874318704605944092323492714545034216107575225164634515744532284094241426207386084802186334249396719622005116208933147766101257170373226492400115525494598997180618656324957714317234985106559395180092425449004837448099169284705073108545071692102026928006830279873657233537019880994546571689482837790244520949254084583543172875746043907249545682036061586818608833475428699638541604712815006718884655443482164219978136859064147261999394327963452050532273671124089153695985085912716163619914822732414760963298079820879295364366355444432557375524058765902669147608343443838618500934498593632608472811373162582441831476352735897892866322558863877240439658823908045669801656628816384482983996850260262209498939872477330440234152817904850239144968507449049815695345996455428545366016221163606600290758626663372252053541555040274406431099818391724633334461344722429762502992179902283787836437378906050919046888225527202714937012199280717462513737710224671668303496423215479639162664171076679283760547989796315446345100592097195782282877536046871073816067075606930899399355109378861256555418411298268809576802212930529780789715505115982813712847573924366338967145719239316843880348441481260395424896711532427951037344241923877817748609483059652048701314102498412011697954375148773999691086514558324380454748253745581320256044433751695195215420662206512586407300898235765861123525604145027058311088447627480720146072288947721114024653361457777757465508858575274940909,63938193546007340308548023170025734995490703531865276384983920105850437812649762917596864509918215136106015795342701033724113507895627279955362242121306285217500687503742641076241267676541284305175422627721704787666642230678501730607481044638169195040742828033461324179770189333807082026898147834038188343329168017702979546726626540269930752181743361582260889589463353085178955136916960699070777020464616674964220775932638860325444505173450105984636868034897747798477356987622234010966604779366224748584099993268958479960077677814160365561127745146265415167577199655064668559406450682207538982702091283841717011665004937888488105980356321226056890416118035192522276888628876083148043582229750101114049155456527597386000669927408845470742561553510442398629781490616995761862825174031222381987082748638215203898127838219791717344253681376528291066168012919405310971162343513817625747939183045363851859731441648672673228014984092595323884421039847067941700597299173762401012267098871576309885592891988411663091179095153402193600075615273361235474576463068215737506548808360060024656359246133449666546882882471221358389325839823707718334542482646886650303957441458927663687004873950537511290822417411045594190193600094157788972798834344733128987173837775868610852910122758601181406913301234849763849411166630595591673163108075680053845318527702336869239797876031689544084303549312603663554743488952288976218900190737990622410908318330410184882660680372967911002014992492171399263823602498472549479536670209955171812153109061915289810187441597922236067207491636078055988762859842030372944243961174153512809446883623542152165057346266540917691207886201519955648891660422528495485531818449989758645319426704731287385309316120576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := (block_join 6 821 4483 (by decide) (by decide)).trans (congrArg₂ joinStat b_6_821 b_821_4483)

private lemma cert_79_4_ : (T 79 ∅).card=20 ∧ (∏ p ∈ T 79 ∅,p) < 4*(∏ p ∈ T 79 ∅,(p-1)) := by
  have pref : stat (T 6 ∅)=(2,15,8) := by decide
  have calcS : stat (T 79 ∅)=(20,20364840299624512075310661735,5133855159158901099724800000) := by
    exact (split_six 79 ∅ (by decide) (by decide) (by simp)).trans (congrArg₂ joinStat pref b_6_79)
  exact certified calcS (by decide)

private lemma cert_257_4_5 : (T 257 {5}).card=52 ∧ (∏ p ∈ T 257 {5},p) < 4*(∏ p ∈ T 257 {5},(p-1)) := by
  have pref : stat (T 6 {5})=(1,3,2) := by decide
  have calcS : stat (T 257 {5})=(52,6426633091790864487233063522810671331088018659160920811424475868089815036788070315252520074323442023,1612334536574704009797301056688093940993236442852103881805669217654067621481834086400000000000000000) := by
    exact (split_six 257 {5} (by decide) (by decide) (by intro p hp;rw [mem_singleton] at hp;subst p;decide)).trans (congrArg₂ joinStat pref b_6_257)
  exact certified calcS (by decide)

private lemma cert_821_4_3 : (T 821 {3}).card=139 ∧ (∏ p ∈ T 821 {3},p) < 4*(∏ p ∈ T 821 {3},(p-1)) := by
  have pref : stat (T 6 {3})=(1,5,4) := by decide
  have calcS : stat (T 821 {3})=(139,51220112093678398644706731003399020658703980182882229634813574871021207668684010559988573258945666734890782912896194179877548114371543907310199765633945224242043284202540986476838915433003273532053203533178565730014613792912970432823457924171993697173111768169936944289666678234962664576044630871333116642246045823653992925171107512615,12819672216304581166225194227548350981477940599432355979603379164563743857967832985284320691611010595928630579260130983058699749345290061540713176733284627828720023288708851448748139386463903562990440538534825595572178026710505031164708036384725371205261042856083404123148654433659310686863360000000000000000000000000000000000000000000) := by
    exact (split_six 821 {3} (by decide) (by decide) (by intro p hp;rw [mem_singleton] at hp;subst p;decide)).trans (congrArg₂ joinStat pref b_6_821)
  exact certified calcS (by decide)

private lemma cert_821_6_ : (T 821 ∅).card=140 ∧ (∏ p ∈ T 821 ∅,p) < 6*(∏ p ∈ T 821 ∅,(p-1)) := by
  have pref : stat (T 6 ∅)=(2,15,8) := by decide
  have calcS : stat (T 821 ∅)=(140,153660336281035195934120193010197061976111940548646688904440724613063623006052031679965719776837000204672348738688582539632644343114631721930599296901835672726129852607622959430516746299009820596159610599535697190043841378738911298470373772515981091519335304509810832869000034704887993728133892613999349926738137470961978775513322537845,25639344432609162332450388455096701962955881198864711959206758329127487715935665970568641383222021191857261158520261966117399498690580123081426353466569255657440046577417702897496278772927807125980881077069651191144356053421010062329416072769450742410522085712166808246297308867318621373726720000000000000000000000000000000000000000000) := by
    exact (split_six 821 ∅ (by decide) (by decide) (by simp)).trans (congrArg₂ joinStat pref b_6_821)
  exact certified calcS (by decide)

private lemma cert_4483_4_3_5 : (T 4483 {3,5}).card=605 ∧ (∏ p ∈ T 4483 {3,5},p) < 4*(∏ p ∈ T 4483 {3,5},(p-1)) := by
  have pref : stat (T 6 {3,5})=(0,1,1) := by decide
  have calcS : stat (T 4483 {3,5})=(605,255746651866942795051556739545876102969287454338042424714966976261143876301682104433853306888536043872616781611562287702762772277952794801026577025039653764392315380461912861222760216268753602518712310843585919153380519331430157663247101839529669197564434560904474261283020776504148091511552054723179391340841493939348276372420671729660637751467070910063152134721239140475314348678178656346685033923194573287072679738557765365669214317064493230818749395874318704605944092323492714545034216107575225164634515744532284094241426207386084802186334249396719622005116208933147766101257170373226492400115525494598997180618656324957714317234985106559395180092425449004837448099169284705073108545071692102026928006830279873657233537019880994546571689482837790244520949254084583543172875746043907249545682036061586818608833475428699638541604712815006718884655443482164219978136859064147261999394327963452050532273671124089153695985085912716163619914822732414760963298079820879295364366355444432557375524058765902669147608343443838618500934498593632608472811373162582441831476352735897892866322558863877240439658823908045669801656628816384482983996850260262209498939872477330440234152817904850239144968507449049815695345996455428545366016221163606600290758626663372252053541555040274406431099818391724633334461344722429762502992179902283787836437378906050919046888225527202714937012199280717462513737710224671668303496423215479639162664171076679283760547989796315446345100592097195782282877536046871073816067075606930899399355109378861256555418411298268809576802212930529780789715505115982813712847573924366338967145719239316843880348441481260395424896711532427951037344241923877817748609483059652048701314102498412011697954375148773999691086514558324380454748253745581320256044433751695195215420662206512586407300898235765861123525604145027058311088447627480720146072288947721114024653361457777757465508858575274940909,63938193546007340308548023170025734995490703531865276384983920105850437812649762917596864509918215136106015795342701033724113507895627279955362242121306285217500687503742641076241267676541284305175422627721704787666642230678501730607481044638169195040742828033461324179770189333807082026898147834038188343329168017702979546726626540269930752181743361582260889589463353085178955136916960699070777020464616674964220775932638860325444505173450105984636868034897747798477356987622234010966604779366224748584099993268958479960077677814160365561127745146265415167577199655064668559406450682207538982702091283841717011665004937888488105980356321226056890416118035192522276888628876083148043582229750101114049155456527597386000669927408845470742561553510442398629781490616995761862825174031222381987082748638215203898127838219791717344253681376528291066168012919405310971162343513817625747939183045363851859731441648672673228014984092595323884421039847067941700597299173762401012267098871576309885592891988411663091179095153402193600075615273361235474576463068215737506548808360060024656359246133449666546882882471221358389325839823707718334542482646886650303957441458927663687004873950537511290822417411045594190193600094157788972798834344733128987173837775868610852910122758601181406913301234849763849411166630595591673163108075680053845318527702336869239797876031689544084303549312603663554743488952288976218900190737990622410908318330410184882660680372967911002014992492171399263823602498472549479536670209955171812153109061915289810187441597922236067207491636078055988762859842030372944243961174153512809446883623542152165057346266540917691207886201519955648891660422528495485531818449989758645319426704731287385309316120576000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    exact (split_six 4483 {3,5} (by decide) (by decide) (by intro p hp;simp only [mem_insert,mem_singleton] at hp;rcases hp with rfl|rfl <;> decide)).trans (congrArg₂ joinStat pref b_6_4483)
  exact certified calcS (by decide)

private lemma cert_4483_6_5 : (T 4483 {5}).card=606 ∧ (∏ p ∈ T 4483 {5},p) < 6*(∏ p ∈ T 4483 {5},(p-1)) := by
  have pref : stat (T 6 {5})=(1,3,2) := by decide
  have calcS : stat (T 4483 {5})=(606,767239955600828385154670218637628308907862363014127274144900928783431628905046313301559920665608131617850344834686863108288316833858384403079731075118961293176946141385738583668280648806260807556136932530757757460141557994290472989741305518589007592693303682713422783849062329512444274534656164169538174022524481818044829117262015188981913254401212730189456404163717421425943046034535969040055101769583719861218039215673296097007642951193479692456248187622956113817832276970478143635102648322725675493903547233596852282724278622158254406559002748190158866015348626799443298303771511119679477200346576483796991541855968974873142951704955319678185540277276347014512344297507854115219325635215076306080784020490839620971700611059642983639715068448513370733562847762253750629518627238131721748637046108184760455826500426286098915624814138445020156653966330446492659934410577192441785998182983890356151596821013372267461087955257738148490859744468197244282889894239462637886093099066333297672126572176297708007442825030331515855502803495780897825418434119487747325494429058207693678598967676591631721318976471724137009404969886449153448951990550780786628496819617431991320702458453714550717434905522347149447086037989366285636098048663490819800872275879990116756160624665120823219293299455175173900003384034167289287508976539706851363509312136718152757140664676581608144811036597842152387541213130674015004910489269646438917487992513230037851281643969388946339035301776291587346848632608140613221448201226820792698198065328136583769666255233894806428730406638791589342369146515347948441138542721773099016901437157717950531641045324443781186274690134597283853112032725771633453245828449178956146103942307495236035093863125446321999073259543674973141364244761236743960768133301255085585646261986619537759221902694707297583370576812435081174933265342882442160438216866843163342073960084373333272396526575725824822727,127876387092014680617096046340051469990981407063730552769967840211700875625299525835193729019836430272212031590685402067448227015791254559910724484242612570435001375007485282152482535353082568610350845255443409575333284461357003461214962089276338390081485656066922648359540378667614164053796295668076376686658336035405959093453253080539861504363486723164521779178926706170357910273833921398141554040929233349928441551865277720650889010346900211969273736069795495596954713975244468021933209558732449497168199986537916959920155355628320731122255490292530830335154399310129337118812901364415077965404182567683434023330009875776976211960712642452113780832236070385044553777257752166296087164459500202228098310913055194772001339854817690941485123107020884797259562981233991523725650348062444763974165497276430407796255676439583434688507362753056582132336025838810621942324687027635251495878366090727703719462883297345346456029968185190647768842079694135883401194598347524802024534197743152619771185783976823326182358190306804387200151230546722470949152926136431475013097616720120049312718492266899333093765764942442716778651679647415436669084965293773300607914882917855327374009747901075022581644834822091188380387200188315577945597668689466257974347675551737221705820245517202362813826602469699527698822333261191183346326216151360107690637055404673738479595752063379088168607098625207327109486977904577952437800381475981244821816636660820369765321360745935822004029984984342798527647204996945098959073340419910343624306218123830579620374883195844472134414983272156111977525719684060745888487922348307025618893767247084304330114692533081835382415772403039911297783320845056990971063636899979517290638853409462574770618632241152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    exact (split_six 4483 {5} (by decide) (by decide) (by intro p hp;rw [mem_singleton] at hp;subst p;decide)).trans (congrArg₂ joinStat pref b_6_4483)
  exact certified calcS (by decide)

private def exponentConditions (n k : ℕ) : Prop :=
  (padicValNat 2 k = ∑ p∈n.primeFactors, if n.factorization p%2=1
    then padicValNat 2 (p+1)+padicValNat 2 ((n.factorization p+1)/2) else 0) ∧
  (n.primeFactors.filter fun p => n.factorization p%2=1).card ≤ padicValNat 2 k ∧
  (k%4=2 → (n.primeFactors.filter fun p => n.factorization p%2=1).card=1 ∧
    ∀ p∈n.primeFactors,n.factorization p%2=1 → p%4=1 ∧ n.factorization p%4=1)

/-- The case divisible by three. Missing five, or increasing the abundancy, raises the width bound. -/
def H1 : Prop := ∀ k ≥ 3, Even k →
  {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ ¬ Squarefree n ∧ 3 ∣ n ∧
    21 ≤ n.primeFactors.card ∧ (¬5 ∣ n → 53 ≤ n.primeFactors.card) ∧
    (6 ≤ k → 141 ≤ n.primeFactors.card) ∧
    (6 ≤ k → ¬5 ∣ n → 607 ≤ n.primeFactors.card) ∧ exponentConditions n k}.Finite

/-- The case missing three. Missing five as well forces at least 606 distinct primes. -/
def H2 : Prop := ∀ k ≥ 3, Even k →
  {n : ℕ | Nat.IsPerfectFor n 1 k ∧ Odd n ∧ ¬ Squarefree n ∧ ¬3 ∣ n ∧
    140 ≤ n.primeFactors.card ∧ (¬5 ∣ n → 606 ≤ n.primeFactors.card) ∧
    (6 ≤ k → 141 ≤ n.primeFactors.card) ∧
    (6 ≤ k → ¬5 ∣ n → 607 ≤ n.primeFactors.card) ∧ exponentConditions n k}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1.H2 := by
  intro h1 h2 k hk even
  apply ((h1 k hk even).union (h2 k hk even)).subset
  intro n hn
  obtain ⟨perfect,odd,nsq⟩:=hn
  have eq : σ 1 n=k*n := by simpa [Nat.IsPerfectFor] using perfect.2
  obtain ⟨j,hj⟩:=odd
  have pos : 0<n := by omega
  have od : n%2=1 := by omega
  have o : Odd n := ⟨j,hj⟩
  obtain ⟨i,hi⟩:=even
  have k4 : 4≤k := by omega
  have kp : 0<k := by omega
  have ec : exponentConditions n k := ⟨budget pos kp od eq,odd_exponent_count pos kp od eq,euler_congruences pos kp od eq⟩
  have base : 21 ≤ n.primeFactors.card :=
    cut ∅ pos od eq k4 (by decide) (by simp) cert_79_4_
  have six (ks : 6 ≤ k) : 141 ≤ n.primeFactors.card :=
    cut ∅ pos od eq ks (by decide) (by simp) cert_821_6_
  have six5 (ks : 6 ≤ k) (no5 : ¬5 ∣ n) : 607 ≤ n.primeFactors.card :=
    cut {5} pos od eq ks (by decide) (by simpa using no5) cert_4483_6_5
  by_cases by3 : 3 ∣ n
  · left
    have five (no5 : ¬5 ∣ n) : 53 ≤ n.primeFactors.card :=
      cut {5} pos od eq k4 (by decide) (by simpa using no5) cert_257_4_5
    exact ⟨perfect,o,nsq,by3,base,five,six,six5,ec⟩
  · right
    have three : 140 ≤ n.primeFactors.card :=
      cut {3} pos od eq k4 (by decide) (by simpa using by3) cert_821_4_3
    have both (no5 : ¬5 ∣ n) : 606 ≤ n.primeFactors.card :=
      cut {3,5} pos od eq k4 (by decide) (by
        intro p hp;simp only [mem_insert,mem_singleton] at hp;rcases hp with rfl|rfl <;> assumption) cert_4483_4_3_5
    exact ⟨perfect,o,nsq,by3,three,both,six,six5,ec⟩

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H2_R2
