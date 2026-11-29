import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! The odd exponent in this balance has at most two distinct
prime divisors. Each squarefree divisor contributes a prime of residue three
modulo eight to the factorization of the seed. Every marked simple prime
contributes at least one marked factor through its successor, and the fixed
coefficient 243 contributes only five.

The cyclotomic-block and marked-factor lemmas are adapted from @drdedge's
Erdős 1052 reduction R2.H2.R3.H1.R3.H1.R2 (PR #49716), including the
quadratic-residue observation credited there to @npnelson (PR #46665). -/

namespace SevenOddExponent
open Finset Polynomial

private theorem seed_not_seven {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2^a+1) : p%8 ≠ 7 := by
  intro h7
  let : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr h7)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (2 : ZMod p)^a = -1 := by linear_combination hz
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp (hn ▸ hs.pow a)
  omega

private theorem weight_mul (w : ℕ → Bool) {x y : ℕ} (hx:x≠0) (hy:y≠0) :
    (x*y).primeFactorsList.countP w=x.primeFactorsList.countP w+y.primeFactorsList.countP w := by
  have p := Nat.perm_primeFactorsList_mul hx hy
  simpa [List.countP_eq_length_filter] using (p.filter w).length_eq

private theorem weight_prod (w : ℕ → Bool) (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀p∈S,f p≠0) :
    (∏p∈S,f p).primeFactorsList.countP w=∑p∈S,(f p).primeFactorsList.countP w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,sum_insert hp,weight_mul w (hf p (mem_insert_self _ _))
      (prod_ne_zero_iff.mpr (fun q hq=>hf q (mem_insert_of_mem hq))),
      ih (fun q hq=>hf q (mem_insert_of_mem hq))]

private theorem weight_pow (w:ℕ→Bool) {x : ℕ} (hx:x≠0) (e : ℕ) :
    (x^e).primeFactorsList.countP w=e*x.primeFactorsList.countP w := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ,weight_mul w (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

private theorem factor_not_one {n m : ℕ} (hn:n≠0) (hm:1 < m) (rem:n%m≠1) :
    ∃p,p.Prime ∧ p∣n ∧ p%m≠1 := by
  by_contra! allOne
  apply rem
  have same (l : List ℕ) (each : ∀p∈l,p%m=1) : l.prod%m=1 := by
    induction l with
    | nil => exact Nat.mod_eq_of_lt hm
    | cons p l ih =>
      rw [List.prod_cons,Nat.mul_mod,each p (by simp),ih (fun q hq=>each q (by simp [hq]))]
      simp [Nat.mod_eq_of_lt hm]
  rw [←Nat.prod_primeFactorsList hn]
  exact same _ (fun p hp=>allOne p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))

private theorem weight_positive (w : ℕ→Bool) {q n : ℕ} (qprime:q.Prime) (hn:n≠0)
    (div:q∣n) (val:w q=true) : 0<n.primeFactorsList.countP w := by
  have mem := (Nat.mem_primeFactorsList_iff_dvd hn qprime).mpr div
  exact List.countP_pos_iff.mpr ⟨q,mem,val⟩

private theorem successor_cost (p : ℕ) (hp:p.Prime) (odd:p≠2) :
    let w := fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
    (if w p then 1 else 0) ≤ (p+1).primeFactorsList.countP w + (if p=3 then 1 else 0) := by
  dsimp only
  split_ifs with h h3 h3 <;> try omega
  simp only [decide_eq_true_eq] at h
  rcases h.2 with rfl|mod3|mod8
  · contradiction
  · exact weight_positive _ Nat.prime_three (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
  · by_cases mod3 : p%3=2
    · exact weight_positive _ Nat.prime_three (by omega) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
    have nd : ¬3∣p := fun d=>h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d).symm)
    have pmod : p%3=1 := by omega
    let b:=(p+1)/4
    have br:b%3=2 := by dsimp [b]; omega
    obtain ⟨q,qp,qd,qm⟩:=factor_not_one (n:=b) (m:=3) (by omega) (by decide) (by omega)
    have bn : ¬3∣b := by omega
    have sr : q%3=2 := by
      have : ¬3∣q := fun d=>bn (d.trans qd)
      omega
    have no2 : q≠2 := by
      rintro rfl
      dsimp [b] at qd
      omega
    have bp : b∣p+1 := ⟨4,by dsimp [b]; omega⟩
    exact weight_positive _ qp (by omega) (qd.trans bp) (by simp [no2,sr])

private theorem squarefree_count {n : ℕ} (hn:n≠0) :
    (n.divisors.filter Squarefree).card=2^n.primeFactors.card := by
  have cnt:=Nat.sum_divisors_filter_squarefree hn (f:=fun _=>(1:ℕ))
  rw [Nat.factors_eq n,List.toFinset_coe] at cnt
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_id,Nat.toFinset_factors] using cnt

private theorem abs_product (S:Finset ℕ) (f:ℕ→ℤ) :
    (∏i∈S,f i).natAbs=∏i∈S,(f i).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,prod_insert hi,Int.natAbs_mul,ih]

private theorem cyclo_seed {d:ℕ} (odd:Odd d) :
    (∏i∈d.divisors,((cyclotomic i ℤ).eval (-2)).natAbs)=2^d+1 := by
  have ev:=congrArg (Polynomial.eval (-2:ℤ)) (prod_cyclotomic_eq_X_pow_sub_one odd.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] at ev
  rw [←abs_product,ev,odd.neg_pow]
  have pos : -(2:ℤ)^d-1 = -((2:ℤ)^d+1) := by ring
  rw [pos,Int.natAbs_neg]
  exact_mod_cast (Int.natAbs_natCast (2^d+1))

private theorem cyclo_squarefree_mod {d:ℕ} (odd:Odd d) (sq:Squarefree d) :
    ((cyclotomic d ℤ).eval (-2)).natAbs%4=3 := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases one : d=1
    · subst d; norm_num [cyclotomic_one]
    let B := fun i:ℕ=>((cyclotomic i ℤ).eval (-2)).natAbs
    let P:=d.divisors.erase d
    have mem : d∈d.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,odd.pos.ne'⟩
    have count:=squarefree_count odd.pos.ne'
    rw [Nat.divisors_filter_squarefree_of_squarefree sq] at count
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd one
    have pn:=Finset.card_pos.mpr (⟨p,Nat.mem_primeFactors.mpr ⟨hp,pd,odd.pos.ne'⟩⟩ : d.primeFactors.Nonempty)
    have even : Even d.divisors.card := by
      rw [count]
      exact Even.pow_of_ne_zero (by decide : Even 2) pn.ne'
    have cp := card_erase_of_mem mem
    have oddP : Odd P.card := by
      change Odd (d.divisors.erase d).card
      rw [Nat.odd_iff]
      have en:=Nat.even_iff.mp even
      have pos:=card_pos.mpr (⟨d,mem⟩ : d.divisors.Nonempty)
      omega
    have vals (i) (hi:i∈P) : (B i:ZMod 4) = -1 := by
      have e:=mem_erase.mp hi
      have idv:=Nat.dvd_of_mem_divisors e.2
      have ord : Odd i := odd.of_dvd_nat idv
      have h:=ih i (lt_of_le_of_ne (Nat.le_of_dvd odd.pos idv) e.1) ord (sq.squarefree_of_dvd idv)
      apply ZMod.val_injective
      change B i%4=3
      exact h
    have prodV : ((∏i∈P,B i : ℕ):ZMod 4) = -1 := by
      push_cast
      rw [prod_congr rfl vals,prod_const,oddP.neg_one_pow]
    have eq : (∏i∈P,B i)*B d=2^d+1 := (prod_erase_mul _ _ mem).trans (cyclo_seed odd)
    have big : 2≤d := by have:=odd.pos; omega
    have dv : 4∣(2:ℕ)^d := pow_dvd_pow 2 big
    have zz : ((2^d:ℕ):ZMod 4)=0 := (ZMod.natCast_eq_zero_iff ..).mpr dv
    have z := congrArg (fun n:ℕ=>(n:ZMod 4)) eq
    change (( (∏i∈P,B i)*B d : ℕ):ZMod 4)=((2^d+1:ℕ):ZMod 4) at z
    rw [Nat.cast_mul,Nat.cast_add,prodV,zz] at z
    have result : (B d:ZMod 4) = -1 := by linear_combination -z
    exact congrArg ZMod.val result
private theorem five_units {M : ℕ} {P : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (bal : (2^M+1)*256*(∏q∈P,(q+1))=2^(M+1)*243*(∏q∈P,q)) :
    let w := fun q : ℕ => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3))
    (2^M+1).primeFactorsList.countP w ≤ 5 := by
  classical
  let w := fun q : ℕ => decide (q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3))
  have pn (q : ℕ) (hq : q ∈ P) := (pr q hq).1.ne_zero
  have un (q : ℕ) (_ : q ∈ P) : q + 1 ≠ 0 := by omega
  have two : (2:ℕ).primeFactorsList.countP w = 0 := by simp [w, Nat.primeFactorsList_prime Nat.prime_two]
  have weight256 : (256:ℕ).primeFactorsList.countP w = 0 := by
    rw [show (256:ℕ) = 2^8 by decide, weight_pow w (by decide), two, mul_zero]
  have weight243 : (243:ℕ).primeFactorsList.countP w = 5 := by
    rw [show (243:ℕ) = 3^5 by decide, weight_pow w (by decide)]
    simp [w, Nat.primeFactorsList_prime Nat.prime_three]
  have eq := congrArg (fun x : ℕ => x.primeFactorsList.countP w) bal
  change (((2^M+1)*256)*(∏q∈P,(q+1))).primeFactorsList.countP w =
    ((2^(M+1)*243)*(∏q∈P,q)).primeFactorsList.countP w at eq
  rw [weight_mul w (by positivity) (prod_ne_zero_iff.mpr un),
    weight_mul w (by positivity) (by decide), weight256, weight_prod w P _ un,
    weight_mul w (by positivity) (prod_ne_zero_iff.mpr pn),
    weight_mul w (by positivity) (by decide), weight_pow w (by decide),
    two, weight243, weight_prod w P _ pn] at eq
  have nondecreasing : (∑q∈P,q.primeFactorsList.countP w) ≤
      ∑q∈P,(q+1).primeFactorsList.countP w := by
    apply sum_le_sum
    intro q hq
    obtain ⟨qp,q2,q3⟩ := pr q hq
    simpa [w, Nat.primeFactorsList_prime qp, q3] using successor_cost q qp q2
  change (2^M+1).primeFactorsList.countP w ≤ 5
  omega

theorem at_most_two {a : ℕ} {P : Finset ℕ} (odd : Odd a)
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (bal : (2^a+1)*256*(∏q∈P,(q+1))=2^(a+1)*243*(∏q∈P,q)) :
    a.primeFactors.card ≤ 2 := by
  classical
  let w:=fun q:ℕ=>decide (q≠2 ∧ (q=3 ∨ q%3=2 ∨ q%8=3))
  let B:=fun d:ℕ=>((cyclotomic d ℤ).eval (-2)).natAbs
  have fac : (∏d∈a.divisors,B d)=2^a+1 := cyclo_seed odd
  have nonzero : ∀d∈a.divisors,B d≠0 := prod_ne_zero_iff.mp (fac ▸ (by positivity : 2^a+1≠0))
  have one (d) (hd:d∈a.divisors) (sq:Squarefree d) : 1≤(B d).primeFactorsList.countP w := by
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    have mod4:B d%4=3:=cyclo_squarefree_mod od sq
    obtain ⟨p,pp,pd,ne⟩:=factor_not_one (n:=B d) (m:=4) (nonzero d hd) (by decide) (by omega)
    have no2:p≠2 := by rintro rfl; omega
    have seed:p∣2^a+1 := fac ▸ pd.trans (dvd_prod_of_mem B hd)
    have ne7:=seed_not_seven pp seed
    have op:=pp.mod_two_eq_one_iff_ne_two.mpr no2
    have p8:p%8=3 := by omega
    exact weight_positive w pp (nonzero d hd) pd (by simp [w,p8,no2])
  have budget := five_units pr bal
  change (2^a+1).primeFactorsList.countP w ≤ 5 at budget
  rw [←fac,weight_prod w a.divisors B nonzero] at budget
  have power : 2^a.primeFactors.card ≤ 5 := by
    calc 2^a.primeFactors.card = (a.divisors.filter Squarefree).card := (squarefree_count odd.pos.ne').symm
         _ = ∑_d∈a.divisors.filter Squarefree,1 := by simp
         _ ≤ ∑d∈a.divisors.filter Squarefree,(B d).primeFactorsList.countP w :=
           sum_le_sum fun d hd => one d (mem_filter.mp hd).1 (mem_filter.mp hd).2
         _ ≤ ∑d∈a.divisors,(B d).primeFactorsList.countP w :=
           sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
         _ ≤ 5 := budget
  by_contra! large
  have lower : 2^3 ≤ 2^a.primeFactors.card := Nat.pow_le_pow_right (by decide) large
  omega

end SevenOddExponent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro a P odd pr bal
  exact (SevenOddExponent.at_most_two odd pr bal).trans (by decide)
