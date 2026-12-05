import OMAReductions.R_oeis_a261628_R1
import Mathlib
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Exact finite sieve for Sun's shifted Goldbach conjecture A261628. The local obstruction counts are computed for every prime. Every finite list admits arbitrarily large prime parameters, by the Chinese remainder theorem and Dirichlet. The separate recurring-shift lemma records the deduction from prime offsets and infinitely many two-prime translations; its analytic inputs are Green--Tao, Linear Equations in Primes, and Maynard, Small Gaps Between Primes. The remaining odd and even short-interval sieve problems are not assumed to follow from those inputs. Credit: @ordinarybob. -/

open Finset
namespace OMA.SunCentered
lemma roots (q : ℕ) [Fact q.Prime] (a c : ZMod q) (hc : c≠0) :
    (univ.filter (fun x : ZMod q => x*(a+1-c*x)*(a-1+c*x)=0)) =
      {0,(a+1)/c,(1-a)/c} := by
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,mul_eq_zero]
  have hi : a+1-c*x=0 ↔ x=(a+1)/c := by
    rw [eq_div_iff hc]; constructor <;> intro h <;> linear_combination -h
  have lo : a-1+c*x=0 ↔ x=(1-a)/c := by
    rw [eq_div_iff hc]; constructor <;> intro h <;> linear_combination h
  rw [hi,lo]; tauto

lemma root_count (q : ℕ) [Fact q.Prime] (hq : 2 < q) (a c : ZMod q) (hc : c≠0) :
    (univ.filter (fun x : ZMod q => x*(a+1-c*x)*(a-1+c*x)=0)).card =
      if a=0 ∨ a=1 ∨ a= -1 then 2 else 3 := by
  rw [roots q a c hc]
  have two : (2:ZMod q)≠0 := by
    have h := ZMod.val_natCast_of_lt (n:=q) (a:=2) hq
    intro e; rw [Nat.cast_two,e,ZMod.val_zero] at h; omega
  have eq : (a+1)/c=(1-a)/c ↔ a=0 := by
    rw [div_left_inj' hc]
    constructor
    · intro h
      have e : 2*a=0 := by linear_combination h
      exact (mul_eq_zero.mp e).resolve_left two
    · intro h; simp [h]
  have high : (a+1)/c=0 ↔ a= -1 := by simp only [div_eq_zero_iff,hc,or_false]; constructor <;> intro h <;> linear_combination h
  have low : (1-a)/c=0 ↔ a=1 := by simp only [div_eq_zero_iff,hc,or_false]; constructor <;> intro h <;> linear_combination -h
  have onem : (1:ZMod q)≠ -1 := by intro e; apply two; linear_combination e
  by_cases z : a=0
  · have same := eq.mpr z
    have nz : (1-a)/c≠0 := fun h => by have e := low.mp h; rw [z] at e; exact zero_ne_one e
    rw [if_pos (Or.inl z),same]
    have pair : ({0,(1-a)/c,(1-a)/c}:Finset (ZMod q)) = {0,(1-a)/c} := by ext x; simp
    rw [pair]; exact Finset.card_pair (Ne.symm nz)
  · by_cases p : a=1
    · have zero := low.mpr p
      have non : (a+1)/c≠0 := fun h => onem (p.symm.trans (high.mp h))
      rw [if_pos (Or.inr (Or.inl p)),zero]
      have pair : ({0,(a+1)/c,0}:Finset (ZMod q)) = {(a+1)/c,0} := by ext x; simp
      rw [pair]; exact Finset.card_pair non
    · by_cases m : a= -1
      · have zero := high.mpr m
        have non : (1-a)/c≠0 := fun h => p (low.mp h)
        rw [if_pos (Or.inr (Or.inr m)),zero]
        have pair : ({0,0,(1-a)/c}:Finset (ZMod q)) = {0,(1-a)/c} := by ext x; simp
        rw [pair]; exact Finset.card_pair (Ne.symm non)
      · have x : (a+1)/c≠0 := fun h => m (high.mp h)
        have y : (1-a)/c≠0 := fun h => p (low.mp h)
        have xy : (a+1)/c≠(1-a)/c := fun h => z (eq.mp h)
        simp [Finset.card_insert_of_notMem,ne_comm.mp x,ne_comm.mp y,xy,z,p,m]

private theorem two_even_card :
    (univ.filter (fun x : ZMod 2 => x*(0+1-((2-0:ℕ):ZMod 2)*x)*(0-1+((2-0:ℕ):ZMod 2)*x)=0)).card=1 := by decide
private theorem two_odd_card :
    (univ.filter (fun x : ZMod 2 => x*(1+1-((2-1:ℕ):ZMod 2)*x)*(1-1+((2-1:ℕ):ZMod 2)*x)=0)).card=1 := by decide

lemma centered_local_count (q n : ℕ) [Fact q.Prime] :
    (univ.filter (fun x : ZMod q => x*((n:ZMod q)+1-((2-n%2:ℕ):ZMod q)*x)*
      ((n:ZMod q)-1+((2-n%2:ℕ):ZMod q)*x)=0)).card =
      if q=2 then 1 else if (n:ZMod q)=0 ∨ (n:ZMod q)=1 ∨ (n:ZMod q)= -1 then 2 else 3 := by
  have pp : q.Prime := Fact.out
  by_cases e : q=2
  · subst q
    have v := ZMod.val_natCast 2 n
    have a : n%2=0 ∨ n%2=1 := by omega
    rcases a with h|h
    · have cast : (n:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
      rw [h,cast,if_pos rfl]; exact two_even_card
    · have cast : (n:ZMod 2)=1 := by apply ZMod.val_injective 2; rw [v,h]; decide +revert
      rw [h,cast,if_pos rfl]; exact two_odd_card
  · have gt : 2 < q := by have hh := pp.two_le; omega
    rw [if_neg e]
    apply root_count q gt
    intro zero
    have v := ZMod.val_natCast_of_lt (n:=q) (a:=2-n%2) (by omega)
    rw [zero,ZMod.val_zero] at v; omega

end OMA.SunCentered

open Real
namespace OMA.SunCentered

theorem short_bound (n : ℕ) (hn : 3000 < n) :
    16*(Real.sqrt (2*(n:ℝ))*Real.log (5*n)) < 7*n := by
  let s := Real.sqrt (2*(n:ℝ))
  let t := s/64
  have np : (3000:ℝ) < n := by exact_mod_cast hn
  have ss : s^2=2*(n:ℝ) := Real.sq_sqrt (by positivity)
  have sp : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have tp : 0 < t := by dsimp [t]; positivity
  have large : 1 ≤ t := by
    dsimp [t]; by_contra! h
    have b : s < 64 := by linarith
    nlinarith [mul_pos (by linarith : 0 < 64-s) (by linarith : 0 < 64+s)]
  have anchor : Real.log (10240:ℝ) < 14 := by
    have lt := Real.log_lt_log (by norm_num : 0 < (10240:ℝ)) (by norm_num : (10240:ℝ) < 2^14)
    rw [Real.log_pow] at lt
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at lt h; linarith
  have eq : 5*(n:ℝ)=10240*t^2 := by dsimp only [t]; nlinarith [ss]
  have logbound : Real.log (5*(n:ℝ)) < 14*t := by
    rw [eq,Real.log_mul (by norm_num) (pow_ne_zero _ tp.ne'),Real.log_pow]
    have l := Real.log_le_sub_one_of_pos tp
    push_cast; linarith
  change 16*(s*Real.log (5*(n:ℝ))) < _
  have z := mul_lt_mul_of_pos_left logbound sp
  dsimp only [t] at z; nlinarith [ss]

lemma prime_sieve (N x : ℕ) (big : N.sqrt < x) (hx : 1 < x) (hi : x ≤ N) :
    x.Prime ↔ ∀ q : ℕ, q.Prime → q ≤ N.sqrt → ¬q∣x := by
  constructor
  · intro px q pq le div
    rcases px.eq_one_or_self_of_dvd q div with h|h <;> have two := pq.two_le <;> omega
  · intro no; by_contra bad
    have prime := Nat.minFac_prime (n:=x) (by omega)
    have sq := Nat.minFac_sq_le_self (n:=x) (by omega) bad
    exact no x.minFac prime (Nat.le_sqrt'.mpr (sq.trans hi)) (Nat.minFac_dvd x)

lemma end_bounds (n p c : ℕ) (hn : 3000 < n) (cp : c=1 ∨ c=2) (pos : 0 < p)
    (bound : (p:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n)) :
    let d := p*c-1
    (2*n).sqrt < n-d ∧ (2*n).sqrt < n+d ∧ 1 < n-d ∧ 1 < n+d ∧ n-d ≤ 2*n ∧ n+d ≤ 2*n := by
  have lim : 16*p < 7*n := by
    have h := short_bound n hn
    have lt : 16*(p:ℝ) < 7*n := by linarith
    exact_mod_cast lt
  let t := (2*n).sqrt
  have st : t*t ≤ 2*n := Nat.sqrt_le _
  have small : 8*t < n := by
    by_contra! bad
    have b := Nat.mul_self_le_mul_self bad
    nlinarith [Nat.mul_le_mul_left n (show 129 ≤ n by omega)]
  rcases cp with e|e <;> subst c <;> change t < _ ∧ t < _ ∧ _ < _ ∧ _ < _ ∧ _  ≤  _ ∧ _  ≤  _ <;> omega

lemma no_small_factor_iff (n p c : ℕ) (hn : 3000 < n) (cp : c=1 ∨ c=2) (pos : 0 < p)
    (bound : (p:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n)) :
    (n-(p*c-1)).Prime ∧ (n+(p*c-1)).Prime ↔
      ∀ q : ℕ, q.Prime → q ≤ (2*n).sqrt →
        ((n:ZMod q)+1-(c:ZMod q)*p)*((n:ZMod q)-1+(c:ZMod q)*p)≠0 := by
  obtain ⟨a,b,h1,h2,h3,h4⟩ := end_bounds n p c hn cp pos bound
  have lo : p*c-1 ≤ n := by omega
  have pp : 1 ≤ p*c := by rcases cp with e|e <;> subst c <;> omega
  have eq (q : ℕ) : ((n-(p*c-1):ℕ):ZMod q)=(n:ZMod q)+1-(c:ZMod q)*p ∧
       ((n+(p*c-1):ℕ):ZMod q)=(n:ZMod q)-1+(c:ZMod q)*p := by
    simp only [Nat.cast_sub lo,Nat.cast_add,Nat.cast_sub pp,Nat.cast_one,Nat.cast_mul]; constructor <;> ring
  rw [prime_sieve (2*n) _ a h1 h3,prime_sieve (2*n) _ b h2 h4]
  constructor
  · rintro ⟨left,right⟩ q qprime below
    letI : Fact q.Prime := ⟨qprime⟩
    obtain ⟨l,r⟩ := eq q; rw [←l,←r]
    exact mul_ne_zero (fun z => left q qprime below ((ZMod.natCast_eq_zero_iff _ _).mp z))
      (fun z => right q qprime below ((ZMod.natCast_eq_zero_iff _ _).mp z))
  · intro s; constructor
    · intro q pp below d
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
      apply s q pp below; rw [←(eq q).1,z,zero_mul]
    · intro q pp below d
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
      apply s q pp below; rw [←(eq q).2,z,mul_zero]

end OMA.SunCentered

open Finset
namespace OMA.SunCentered

private lemma three_residues : ∀ x : ZMod 3, x=0 ∨ x=1 ∨ x= -1 := by decide

lemma local_survivor (q n : ℕ) (pp : q.Prime) :
    ∃ x : ZMod q, x*((n:ZMod q)+1-((2-n%2:ℕ):ZMod q)*x)*
      ((n:ZMod q)-1+((2-n%2:ℕ):ZMod q)*x)≠0 := by
  letI : Fact q.Prime := ⟨pp⟩
  by_contra! none
  have full : (univ.filter (fun x : ZMod q => x*((n:ZMod q)+1-((2-n%2:ℕ):ZMod q)*x)*
      ((n:ZMod q)-1+((2-n%2:ℕ):ZMod q)*x)=0)) = univ := by ext x; simp only [mem_filter,mem_univ,true_and,iff_true]; exact none x
  have h := centered_local_count q n
  rw [full,card_univ,ZMod.card] at h
  by_cases two : q=2
  · rw [if_pos two] at h; omega
  · rw [if_neg two] at h
    by_cases three : q=3
    · subst q
      have all3 := three_residues
      rw [if_pos (all3 n)] at h; omega
    · split_ifs at h <;> omega

theorem prime_survivors (n B : ℕ) (S : Finset ℕ) (ps : ∀ q ∈ S, q.Prime) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ q ∈ S,
      (p:ZMod q)*((n:ZMod q)+1-((2-n%2:ℕ):ZMod q)*p)*
      ((n:ZMod q)-1+((2-n%2:ℕ):ZMod q)*p)≠0 := by
  classical
  let ok := fun (q r : ℕ) => (r:ZMod q)*((n:ZMod q)+1-((2-n%2:ℕ):ZMod q)*r)*
       ((n:ZMod q)-1+((2-n%2:ℕ):ZMod q)*r)≠0
  have all : ∀ q : ℕ, ∃ r : ℕ, q ∈ S → ok q r := by
    intro q
    by_cases h : q ∈ S
    · letI : NeZero q := ⟨(ps q h).ne_zero⟩
      obtain ⟨x,hx⟩ := local_survivor q n (ps q h)
      refine ⟨x.val,fun _ => ?_⟩; dsimp only [ok]; simpa only [ZMod.natCast_zmod_val] using hx
    · exact ⟨0,by simp [h]⟩
  choose a good using all
  have nz : ∀ q ∈ S, q≠0 := fun q h => (ps q h).ne_zero
  have cop : Set.Pairwise (S:Set ℕ) Nat.Coprime := by
    intro i hi j hj ne; exact (Nat.coprime_primes (ps i hi) (ps j hj)).mpr ne
  let z := Nat.chineseRemainderOfFinset a id S nz cop
  let Q := ∏ q ∈ S, q
  have Qpos : Q≠0 := Finset.prod_ne_zero_iff.mpr nz
  have atZ (q : ℕ) (h : q∈S) : (z.val:ZMod q)=(a q:ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (z.property q h)
  have c : z.val.Coprime Q := by
    apply Nat.coprime_prod_right_iff.mpr; intro q h
    rw [Nat.coprime_comm,(ps q h).coprime_iff_not_dvd]
    intro div
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr div
    rw [atZ q h] at zero
    have hold := good q h; dsimp only [ok] at hold; simp [zero] at hold
  obtain ⟨p,above,prime,mod⟩ := Nat.forall_exists_prime_gt_and_modEq B Qpos c
  refine ⟨p,above,prime,?_⟩; intro q h
  have divides : q∣Q := Finset.dvd_prod_of_mem (fun t => t) h
  have eq : (p:ZMod q)=(a q:ZMod q) :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (mod.of_dvd divides)).trans (atZ q h)
  rw [eq]; exact good q h

end OMA.SunCentered

open Filter Real
namespace OMA.SunCentered

lemma fixed_bound (p n : ℕ) (hn : 3 ≤ n) (np : p^2  ≤  n) :
    (p:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n) := by
  have nn : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pp : (p:ℝ)^2 ≤ n := by exact_mod_cast np
  have pos : 0 < Real.sqrt (2*(n:ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ))
  have large : (p:ℝ) < Real.sqrt (2*(n:ℝ)) := by
    by_contra! bad
    have mul := mul_self_le_mul_self pos.le bad; nlinarith
  have lg : 1 < Real.log (5*(n:ℝ)) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    linarith [Real.exp_one_lt_d9]
  exact large.trans (by nlinarith [mul_pos pos (sub_pos.mpr lg)])

theorem recurring_shift (k B : ℕ) (h : Fin k → ℕ)
    (pairs : ∀ i j : Fin k, i < j → ∃ p : ℕ, p.Prime ∧ max 2 B < p ∧ h j=h i+2*(p-1))
    (many : ∃ᶠ m : ℕ in atTop, ∃ i j : Fin k, i < j ∧ (m+h i).Prime ∧ (m+h j).Prime) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∀ L : ℕ, ∃ n : ℕ, L < n ∧ Odd n ∧
      (p:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n) ∧
      (n-(p-1)).Prime ∧ (n+(p-1)).Prime := by
  obtain ⟨i,hi⟩ := Filter.frequently_exists.mp many
  obtain ⟨j,hj⟩ := Filter.frequently_exists.mp hi
  obtain ⟨m,_,ij,_,_⟩ := Filter.frequently_atTop.mp hj 0
  obtain ⟨p,pp,gt,delta⟩ := pairs i j ij
  refine ⟨p,pp,by omega,?_⟩
  intro L
  obtain ⟨v,high,_,low,top⟩ := Filter.frequently_atTop.mp hj (max (L+3) (p^2))
  let n := v+h i+(p-1)
  have left : n-(p-1)=v+h i := by dsimp only [n]; omega
  have right : n+(p-1)=v+h j := by dsimp only [n]; omega
  have oddP := pp.odd_of_ne_two (by omega)
  have oddQ := low.odd_of_ne_two (by omega)
  have oddN : Odd n := by
    obtain ⟨a,ea⟩ := oddP; obtain ⟨b,eb⟩ := oddQ
    refine ⟨a+b,?_⟩; dsimp only [n]; omega
  refine ⟨n,by dsimp only [n]; omega,oddN,fixed_bound p n (by dsimp only [n]; omega)
       (by dsimp only [n]; omega),?_,?_⟩
  · rw [left]; exact low
  · rw [right]; exact top

end OMA.SunCentered

open Real
namespace OMA.SunCentered

theorem every_small_parameter_in_bound (n p : ℕ) (hn : 3000 < n) (small : p ≤ (2*n).sqrt) :
    (p:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n) := by
  have sq : p^2 ≤ 2*n := Nat.le_sqrt'.mp small
  have sqR : (p:ℝ)^2 ≤ 2*(n:ℝ) := by exact_mod_cast sq
  have nn : (3000:ℝ) < n := by exact_mod_cast hn
  have s := Real.sq_sqrt (by positivity : 0 ≤ 2*(n:ℝ))
  have sp : 0 < Real.sqrt (2*(n:ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have large : (p:ℝ) ≤ Real.sqrt (2*(n:ℝ)) := by
    by_contra! h; nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0 < (p:ℝ)+Real.sqrt (2*n))]
  have lg : 1 < Real.log (5*(n:ℝ)) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr; linarith [Real.exp_one_lt_d9]
  exact large.trans_lt (by nlinarith [mul_pos sp (sub_pos.mpr lg)])

theorem large_iff (n p c : ℕ) (hn : 3000 < n) (shape : c=1 ∨ c=2)
    (large : (2*n).sqrt < p) (upper : (p:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n)) :
    p.Prime ∧ (n-(p*c-1)).Prime ∧ (n+(p*c-1)).Prime ↔
      ∀ q : ℕ, q.Prime → q ≤ (2*n).sqrt →
        (p:ZMod q)*((n:ZMod q)+1-(c:ZMod q)*p)*((n:ZMod q)-1+(c:ZMod q)*p)≠0 := by
  have hh : 1 ≤ (2*n).sqrt := Nat.le_sqrt'.mpr (by omega)
  have lim := short_bound n hn
  have lim' : (p:ℝ) < 2*n := by linarith [show (0:ℝ) ≤ n by positivity]
  have limN : p ≤ 2*n := by exact_mod_cast lim'.le
  rw [prime_sieve (2*n) p large (by omega) limN,no_small_factor_iff n p c hn shape (by omega) upper]
  constructor
  · rintro ⟨left,right⟩ q prime le
    letI : Fact q.Prime := ⟨prime⟩
    rw [mul_assoc]
    exact mul_ne_zero (fun h => left q prime le ((ZMod.natCast_eq_zero_iff _ _).mp h)) (right q prime le)
  · intro qr; constructor
    · intro q hp le d
      apply qr q hp le
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr d,zero_mul,zero_mul]
    · intro q hp le h
      apply qr q hp le
      rw [mul_assoc,h,mul_zero]

end OMA.SunCentered

namespace OMA.SunCentered
open Real

lemma upgrade (n c : ℕ) (hn : 3000 < n) (shape : c=1 ∨ c=2)
    (long : (¬∃ p : ℕ, p.Prime ∧ p ≤ (2*n).sqrt ∧ (n-(p*c-1)).Prime ∧ (n+(p*c-1)).Prime) →
      ∃ x : ℕ, (2*n).sqrt < x ∧ (x:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n) ∧
        ∀ q : ℕ, q.Prime → q ≤ (2*n).sqrt →
          (x:ZMod q)*((n:ZMod q)+1-(c:ZMod q)*x)*((n:ZMod q)-1+(c:ZMod q)*x)≠0) :
    ∃ p : ℕ, p.Prime ∧ (p:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n) ∧
      (n-(p*c-1)).Prime ∧ (n+(p*c-1)).Prime := by
  by_cases small : ∃ p : ℕ, p.Prime ∧ p ≤ (2*n).sqrt ∧ (n-(p*c-1)).Prime ∧ (n+(p*c-1)).Prime
  · obtain ⟨p,pp,h,low,high⟩ := small
    exact ⟨p,pp,every_small_parameter_in_bound n p hn h,low,high⟩
  · obtain ⟨p,high,h,crt⟩ := long small
    obtain ⟨pp,l,r⟩ := (large_iff n p c hn shape high h).mpr crt
    exact ⟨p,pp,h,l,r⟩

theorem gap_consequence (cover : OMA.R_oeis_a261628_R1.H2)
    (a b : ℕ) (prime : a.Prime) (ha : 3000 < a)
    (consecutive : ∀ q : ℕ, a < q → q < b → ¬q.Prime) :
    (b:ℝ) < a+1+Real.sqrt (2*((a:ℝ)+2))*Real.log (5*((a:ℝ)+2)) := by
  obtain ⟨p,pp,bnd,_,top⟩ := cover (a+2) (by omega)
  have odd := prime.odd_of_ne_two (by omega)
  have c : OMA.S_oeis_a261628.np (a+2)=1 := by
    unfold OMA.S_oeis_a261628.np; obtain ⟨t,e⟩ := odd; omega
  rw [c,mul_one] at top
  have two := pp.two_le
  have upper : b ≤ a+2+(p-1) := by
    by_contra! bad; exact consecutive _ (by omega) bad top
  have up : (b:ℝ) ≤ (a:ℝ)+1+p := by exact_mod_cast (show b ≤ a+1+p by omega)
  push_cast at bnd; linarith

end OMA.SunCentered

namespace OMA.R_oeis_a261628_R1_H2_R1
open Real OMA.SunCentered

/-- Odd centers. After the direct search up to the square root, a surviving residue
in the indicated interval is automatically prime together with both endpoints. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n%2=1 →
    (¬∃ p : ℕ, p.Prime ∧ p ≤ (2*n).sqrt ∧ (n-(p-1)).Prime ∧ (n+(p-1)).Prime) →
    ∃ x : ℕ, (2*n).sqrt < x ∧ (x:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n) ∧
      ∀ q : ℕ, q.Prime → q ≤ (2*n).sqrt →
        (x:ZMod q)*((n:ZMod q)+1-x)*((n:ZMod q)-1+x)≠0

/-- Even centers. The local obstructions come from the parameter and the two
forms with coefficients plus and minus two. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → n%2=0 →
    (¬∃ p : ℕ, p.Prime ∧ p ≤ (2*n).sqrt ∧ (n-(2*p-1)).Prime ∧ (n+(2*p-1)).Prime) →
    ∃ x : ℕ, (2*n).sqrt < x ∧ (x:ℝ) < Real.sqrt (2*(n:ℝ))*Real.log (5*n) ∧
      ∀ q : ℕ, q.Prime → q ≤ (2*n).sqrt →
        (x:ZMod q)*((n:ZMod q)+1-2*x)*((n:ZMod q)-1+2*x)≠0

theorem main : H1 → H2 → OMA.R_oeis_a261628_R1.H2 := by
  intro odd even n hn
  by_cases e : n%2=0
  · have c : OMA.S_oeis_a261628.np n=2 := by simp [OMA.S_oeis_a261628.np,e]
    rw [c]
    apply upgrade n 2 hn (Or.inr rfl)
    simpa only [Nat.cast_two,mul_comm _ (2:ℕ)] using even n hn e
  · have o : n%2=1 := by omega
    have c : OMA.S_oeis_a261628.np n=1 := by simp [OMA.S_oeis_a261628.np,o]
    rw [c]
    apply upgrade n 1 hn (Or.inl rfl)
    simpa only [mul_one,one_mul,Nat.cast_one] using odd n hn o
end OMA.R_oeis_a261628_R1_H2_R1
