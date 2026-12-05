import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
# Three necessary new labels in the 257 branch

The nine fixed labels leave four ordinary primes available as factors of
further shifts. A least additional prime or an ordinary chain tip can
only use those four primes, 2, and 257. The reciprocal sum over possible
half-shifts is bounded using the sum of divisors of two prime powers and
a fixed squarefree integer. An explicit set of 110 half-shifts accounts
for enough of that sum to force at least one of 7927, 8191 and 8221.

The forest identities are from the parent reduction. The finite geometric
and product inequalities are from the five-prime support reduction.
-/

namespace Erdos1052ThreeLabels

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen one_add_le_B)

private theorem smaller_factor {p q : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hq : q ∈ (p+1).primeFactorsList) : q < p := by
  obtain ⟨prime, dv, _⟩ := Nat.mem_primeFactorsList'.mp hq
  have le := Nat.le_of_dvd (by omega : 0 < p+1) dv
  have neq : q ≠ p := by
    intro he
    subst q
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp dv)
  rcases prime.eq_two_or_odd with two | odd
  · have := hp.two_le; omega
  · have := hp.eq_two_or_odd.resolve_left h2
    omega

private theorem nodes_laws :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  (nodes 2 = {2}) ∧ (nodes 257 = {257}) ∧
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → nodes p = {p} + forest (p+1) := by
  intro nodes forest
  refine ⟨?_, ?_, ?_⟩
  · unfold nodes
    rw [Nat.strongRecOn_eq]; simp
  · unfold nodes
    rw [Nat.strongRecOn_eq]; simp
  intro p hp h2 hz
  unfold nodes
  rw [Nat.strongRecOn_eq]
  simp only [h2, hz, or_self, if_false]
  change {p} + ((p+1).primeFactorsList.map (fun q => if _ : q < p then nodes q else 0)).sum = _
  congr 2
  apply List.map_congr_left
  intro q hq
  simp [smaller_factor hp h2 hq]


private theorem forest_decode :
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  let w := fun p : ℕ => if p=2 ∨ p=257 then (p:ℚ) else p/(p+1:ℚ)
  ∀ x : ℕ, x ≠ 0 → ((forest x).map w).prod = x := by
  intro nodes forest w
  obtain ⟨two,z,rule⟩ := nodes_laws
  change nodes 2 = {2} at two
  change nodes 257 = {257} at z
  change ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → nodes p = {p} + forest (p+1) at rule
  have combine (l : List ℕ) (h : ∀ p ∈ l, ((nodes p).map w).prod = p) :
      (((l.map nodes).sum).map w).prod = (l.prod:ℕ) := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,Multiset.map_add,Multiset.prod_add,
        List.prod_cons,Nat.cast_mul]
      rw [h p (by simp),ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
  have decode_prime (p : ℕ) (pr : p.Prime) : ((nodes p).map w).prod = p := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases p2 : p=2
      · subst p; rw [two]; norm_num [w]
      by_cases pz : p=257
      · subst p; rw [z]; norm_num [w]
      rw [rule p pr p2 pz,Multiset.map_add,Multiset.prod_add]
      have subs := combine (p+1).primeFactorsList (fun q hq =>
        ih q (smaller_factor pr p2 hq) (Nat.prime_of_mem_primeFactorsList hq))
      rw [Nat.prod_primeFactorsList (by omega : p+1 ≠ 0)] at subs
      change _ * (((((p+1).primeFactorsList.map nodes).sum).map w).prod) = _
      rw [subs]
      simp [w,p2,pz]
      field_simp
  intro x hx
  exact (combine x.primeFactorsList (fun p hp => decode_prime p
    (Nat.prime_of_mem_primeFactorsList hp))).trans (by rw [Nat.prod_primeFactorsList hx])

private theorem forest_primes :
    let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∀ x q : ℕ, q ∈ forest x → q.Prime := by
  intro nodes forest
  obtain ⟨two,z,rule⟩ := nodes_laws
  change nodes 2 = {2} at two
  change nodes 257 = {257} at z
  change ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → nodes p = {p} + forest (p+1) at rule
  have combine (l : List ℕ) (h : ∀ x ∈ l, ∀ q ∈ nodes x, q.Prime) :
      ∀ q ∈ (l.map nodes).sum, q.Prime := by
    induction l with
    | nil => simp
    | cons x l ih =>
      intro q hq
      simp only [List.map_cons,List.sum_cons,Multiset.mem_add] at hq
      rcases hq with hx | hl
      · exact h x (List.mem_cons_self) q hx
      · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) q hl
  have allP (p : ℕ) (hp : p.Prime) : ∀ q ∈ nodes p, q.Prime := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases h2 : p = 2
      · subst p; rw [two]; simpa using Nat.prime_two
      by_cases hz : p = 257
      · subst p; rw [z]; simpa using (show Nat.Prime 257 by norm_num)
      rw [rule p hp h2 hz]
      intro q hq
      rcases Multiset.mem_add.mp hq with hq | hq
      · rwa [Multiset.mem_singleton.mp hq]
      · exact combine (p+1).primeFactorsList (fun r hr =>
          ih r (smaller_factor hp h2 hr) (Nat.prime_of_mem_primeFactorsList hr)) q hq
  intro x
  exact combine x.primeFactorsList (fun p hp => allP p (Nat.prime_of_mem_primeFactorsList hp))

private theorem from_forest :
    let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∀ a e : ℕ, ∀ P : Finset ℕ, (2 ∉ P) → (257 ∉ P) →
  forest (2^a+1) + forest (1+257^e) = (a+1) • ({2}:Multiset ℕ) + e • ({257}:Multiset ℕ) + P.val →
  (2^a+1)*(1+257^e)*(∏ p∈P,p+1) = 2^(a+1)*257^e*∏ p∈P,p := by
  intro nodes forest a e P h2 hz eqn
  let w := fun p : ℕ => if p=2 ∨ p=257 then (p:ℚ) else p/(p+1:ℚ)
  have dec : ∀ x : ℕ, x ≠ 0 → ((forest x).map w).prod = x := forest_decode
  have copies (p k : ℕ) : ((k • ({p}:Multiset ℕ)).map w).prod = w p ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp [succ_nsmul,Multiset.map_add,Multiset.prod_add,ih,pow_succ,mul_comm]
  have ordinary : (P.val.map w).prod = (∏ p∈P,(p:ℚ))/(∏ p∈P,((p:ℚ)+1)) := by
    change (∏ p∈P,w p) = _
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp => by
      have ne2 : p ≠ 2 := fun eq => h2 (eq ▸ hp)
      have nez : p ≠ 257 := fun eq => hz (eq ▸ hp)
      simp [w,ne2,nez]
  have H := congrArg (fun M : Multiset ℕ => (M.map w).prod) eqn
  dsimp only at H
  simp only [Multiset.map_add,Multiset.prod_add,dec _ (by positivity : 2^a+1 ≠ 0),
    dec _ (by positivity : 1+257^e ≠ 0),copies,ordinary] at H
  have w2 : w 2 = 2 := by norm_num [w]
  have wz : w 257 = 257 := by norm_num [w]
  rw [w2,wz,← mul_div_assoc] at H
  have pos : (0:ℚ) < ∏ p∈P,((p:ℚ)+1) := Finset.prod_pos fun p _ => by positivity
  have HH := (eq_div_iff pos.ne').mp H
  push_cast at HH
  exact_mod_cast HH

theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp


private theorem reciprocal_sum {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, 1/(d:ℚ)) = ((∑ d∈n.divisors,d : ℕ):ℚ)/n := by
  have qn : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [eq_div_iff qn]
  rw [Finset.sum_mul,← Nat.sum_div_divisors n (fun d : ℕ => d)]
  push_cast
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : (d:ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have div : ((n/d:ℕ):ℚ)*(d:ℚ) = n := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  calc 1/(d:ℚ)*n = (n:ℚ)/d := by ring
       _ = ((n/d:ℕ):ℚ) := (div_eq_iff hd0).2 div.symm

private theorem reciprocal_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    (∑ d∈(m*n).divisors,1/(d:ℚ)) =
      (∑ d∈m.divisors,1/(d:ℚ)) * (∑ d∈n.divisors,1/(d:ℚ)) := by
  rw [reciprocal_sum (mul_ne_zero hm hn),reciprocal_sum hm,reciprocal_sum hn,hcop.sum_divisors_mul]
  push_cast <;> rw [div_mul_div_comm]

private theorem reciprocal_prime_pow (p k : ℕ) (hp : p.Prime) :
    (∑ d∈(p^k).divisors,1/(d:ℚ)) ≤ (p:ℚ)/(p-1:ℚ) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simpa only [Nat.cast_pow,one_div_pow] using geom_inv_le hp.two_le (Finset.range (k+1))

private theorem reciprocal_box (s j : ℕ) :
    (∑ d∈(2^s*257^j*138014931877).divisors,1/(d:ℚ)) ≤ 292221911680/138014931877 := by
  have ab : (2^s).Coprime (257^j) :=
    ((by decide : Nat.Coprime 2 257).pow_left s).pow_right j
  have ac : (2^s).Coprime 138014931877 := (by decide : Nat.Coprime 2 138014931877).pow_left s
  have bc : (257^j).Coprime 138014931877 := (by decide : Nat.Coprime 257 138014931877).pow_left j
  rw [reciprocal_mul (by positivity) (by decide) (ac.mul_left bc),
    reciprocal_mul (by positivity) (by positivity) ab]
  have core : (∑ d∈(138014931877:ℕ).divisors,1/(d:ℚ)) =
      (20/19)*(992/991)*(1784/1783)*(4112/4111) := by
    change (∑ d∈((19*991*1783*4111):ℕ).divisors,1/(d:ℚ)) = _
    rw [reciprocal_mul (by decide) (by decide) (by decide : Nat.Coprime (19*991*1783) 4111),
        reciprocal_mul (by decide) (by decide) (by decide : Nat.Coprime (19*991) 1783),
        reciprocal_mul (by decide) (by decide) (by decide : Nat.Coprime 19 991)]
    have sp (p : ℕ) (hp : p.Prime) : (∑ d∈p.divisors,1/(d:ℚ)) = 1+1/(p:ℚ) := by
      conv_lhs => rw [← pow_one p, Nat.sum_divisors_prime_pow hp]
      simp [Finset.sum_range_succ]
    rw [sp 19 (by norm_num),sp 991 (by norm_num),sp 1783 (by norm_num),sp 4111 (by norm_num)]
    norm_num
  rw [core]
  have h2 := reciprocal_prime_pow 2 s Nat.prime_two
  have hz := reciprocal_prime_pow 257 j (by norm_num)
  have hp0 : (0:ℚ) ≤ ∑ d∈(257^j:ℕ).divisors,1/(d:ℚ) := Finset.sum_nonneg fun _ _ => by positivity
  have H := mul_le_mul h2 hz hp0 (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right H (by norm_num))
  norm_num

private theorem weight_bounds (c : ℕ) (hc : 2 ≤ c) :
    1+1/(c:ℚ) ≤ (if c ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((c:ℚ)+1)/(4*(c:ℚ)-1) else ((c:ℚ)+1)/((c:ℚ)-1)) ∧ (if c ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((c:ℚ)+1)/(4*(c:ℚ)-1) else ((c:ℚ)+1)/((c:ℚ)-1)) ≤ ((c:ℚ)+1)/((c:ℚ)-1) := by
  have pos : (2:ℚ) ≤ c := by exact_mod_cast hc
  by_cases inE : c ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ)
  · simp only [if_pos inE]
    constructor
    · have pc : (0:ℚ) < c := by linarith
      rw [le_div_iff₀ (by linarith)]
      field_simp [pc.ne'] <;> nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · simp only [if_neg inE]
    exact ⟨one_add_le_B hc,le_rfl⟩

private theorem improved_step {p c : ℕ} (pp : p.Prime) (cp : c.Prime) (p2 : p ≠ 2)
    (c2 : c ≠ 2) (pm : p%3=1) (cm : c%3=1) (hd : c ∣ p+1)
    (neq : (if c ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((c:ℚ)+1)/(4*(c:ℚ)-1) else ((c:ℚ)+1)/((c:ℚ)-1)) ≠ ((c:ℚ)+1)/((c:ℚ)-1)) : (1+1/(c:ℚ))*(if p ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((p:ℚ)+1)/(4*(p:ℚ)-1) else ((p:ℚ)+1)/((p:ℚ)-1)) ≤ (if c ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((c:ℚ)+1)/(4*(c:ℚ)-1) else ((c:ℚ)+1)/((c:ℚ)-1)) := by
  by_cases ih : c ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ)
  · have composite : ∀ u ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ), ¬ (2*u-1).Prime := by decide +kernel
    obtain ⟨k,hk⟩ := hd
    have hpar := congrArg (fun z : ℕ => z%2) hk
    have hmod := congrArg (fun z : ℕ => z%3) hk
    have cp2 := Nat.odd_iff.mp (cp.odd_of_ne_two c2)
    have pp2 := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    change (p+1)%2=(c*k)%2 at hpar
    change (p+1)%3=(c*k)%3 at hmod
    rw [Nat.add_mod,pp2,Nat.mul_mod,cp2] at hpar
    rw [Nat.add_mod,pm,Nat.mul_mod,cm] at hmod
    have hk2 : k ≠ 2 := by
      rintro rfl
      exact composite c ih (show (2*c-1).Prime by rwa [show 2*c-1=p by omega])
    have big : 8 ≤ k := by omega
    have hb : 8*c ≤ p+1 := by
      calc 8*c ≤ k*c := Nat.mul_le_mul_right c big
           _ = p+1 := by rw [Nat.mul_comm,hk]
    have hB : 8*(c:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast hb
    have cpos : (2:ℚ) ≤ c := by exact_mod_cast cp.two_le
    have ppos : (2:ℚ) ≤ p := by exact_mod_cast pp.two_le
    have dec : ((p:ℚ)+1)/((p:ℚ)-1) ≤ (8*(c:ℚ))/(8*(c:ℚ)-2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    rw [if_pos ih]
    refine (mul_le_mul_of_nonneg_left ((weight_bounds p pp.two_le).2.trans dec) (by positivity)).trans ?_
    have h0 : (c:ℚ) ≠ 0 := by linarith
    have h1 : 8*(c:ℚ)-2 ≠ 0 := by linarith
    have h2 : 4*(c:ℚ)-1 ≠ 0 := by linarith
    apply le_of_eq
    field_simp
    <;> ring
  · exact False.elim (neq (by simp only [if_neg ih]))

private theorem core_balance {a e : ℕ} {P : Finset ℕ} (hc : ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) ⊆ P)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,p+1) = 2^(a+1)*257^e*∏ p∈P,p) :
    (2^a+1)*((1+257^e)*275951648768)*(∏ p∈P \ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),p+1) =
    2^(a+1)*(257^e*138014931877)*(∏ p∈P \ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),p) := by
  rw [← Finset.prod_sdiff (f := fun p => p+1) hc,← Finset.prod_sdiff (f := id) hc] at bal
  have one : (∏ p∈({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),p+1) = 275951648768*725865 := by decide +kernel
  have two : (∏ p∈({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),id p) = 138014931877*725865 := by decide +kernel
  change (2^a+1)*(1+257^e)*((∏ p∈P \ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),p+1)*(∏ p∈({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),p+1)) =
    2^(a+1)*257^e*((∏ p∈P \ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),p)*(∏ p∈({3,5,7,19,31,223,991,1783,4111} : Finset ℕ),id p)) at bal
  rw [one,two] at bal
  nlinarith only [bal]

private theorem leaf_witness {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ q∈P,q.Prime ∧ q ≠ 2 ∧ q ≠ 257) (ha : 24≤a) (he : 24≤e)
    (core : ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) ⊆ P) (gap : ∀ q∈P,q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529≤q)
    (bal : (2^a+1)*(1+257^e)*(∏ p∈P,p+1) = 2^(a+1)*257^e*∏ p∈P,p) :
    ∃ L : Finset ℕ, (∀ q∈L,q ∈ P \ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) ∧ q.Prime ∧ q%3=1 ∧ 3529≤q ∧
       (q+1)/2 ∣ (2^(a+1)*257^e*138014931877)) ∧
       (2:ℚ) ≤ (((1+1/(2:ℚ)^24)*(1+1/(2:ℚ)^24))*(275951648768/138014931877)) * ∏ q∈L,(if q ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((q:ℚ)+1)/(4*(q:ℚ)-1) else ((q:ℚ)+1)/((q:ℚ)-1)) := by
  let X := P \ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ)
  have xp (p : ℕ) (hp : p∈X) := pr p (Finset.mem_sdiff.mp hp).1
  have xn {p : ℕ} (hp : p ∈ X) : p ∉ (insert 257 ({19,991,1783,4111} : Finset ℕ)) := by
    intro hin
    have sub : ({19,991,1783,4111} : Finset ℕ) ⊆ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) := by decide
    rcases Finset.mem_insert.mp hin with h | h
    · exact (xp p hp).2.2 h
    · exact (Finset.mem_sdiff.mp hp).2 (sub h)
  have src : ∀ c : ℕ, c.Prime → c ∣ 257^e → c ∈ ({257}:Finset ℕ) := by
    intro c cp hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq cp (by norm_num)).mp (cp.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts (N:=({257}:Finset ℕ)) (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) src bal
  have three (p : ℕ) (hp : p∈X) : p%3=1 := by
    have pP := (Finset.mem_sdiff.mp hp).1
    have p0 : ¬ 3 ∣ p := fun h => (Finset.mem_sdiff.mp hp).2 (by
      rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p pP).1).mp h]; decide)
    have p5 : p ≠ 5 := fun h => (Finset.mem_sdiff.mp hp).2 (by rw [h]; decide)
    have s5 := core (by decide : 5 ∈ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ))
    have pn : ¬ 3 ∣ p+1 := fun h => p5 (unique 3 Nat.prime_three (by decide) (by decide) p pP 5 s5 h (by decide))
    omega
  have ksrc : ∀ c : ℕ, c.Prime → c ∣ 257^e*138014931877 → c∈(insert 257 ({19,991,1783,4111} : Finset ℕ)) := by
    intro c cp h
    rcases cp.dvd_mul.mp h with hl | hr
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (src _ cp hl)))
    · change c ∣ 19*991*1783*4111 at hr
      simp only [cp.dvd_mul] at hr
      rcases hr with ((h|h)|h)|h
      all_goals
        first
        | rw [(Nat.prime_dvd_prime_iff_eq cp (by norm_num : Nat.Prime 19)).mp h]; decide
        | rw [(Nat.prime_dvd_prime_iff_eq cp (by norm_num : Nat.Prime 991)).mp h]; decide
        | rw [(Nat.prime_dvd_prime_iff_eq cp (by norm_num : Nat.Prime 1783)).mp h]; decide
        | rw [(Nat.prime_dvd_prime_iff_eq cp (by norm_num : Nat.Prime 4111)).mp h]; decide
  have E := core_balance core bal
  change (2^a+1)*((1+257^e)*275951648768)*(∏ p∈X,p+1) =
    2^(a+1)*(257^e*138014931877)*(∏ p∈X,p) at E
  obtain ⟨L,hLX,root,ineq⟩ := master_gen (N:=(insert 257 ({19,991,1783,4111} : Finset ℕ))) (fun p hp => ⟨(xp p hp).1,(xp p hp).2.1⟩)
    ksrc (by positivity) E (fun q => (if q ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((q:ℚ)+1)/(4*(q:ℚ)-1) else ((q:ℚ)+1)/((q:ℚ)-1))) (fun p hp => weight_bounds p (xp p hp).1.two_le)
    (fun p hp c hc hd _ ne => improved_step (xp p hp).1 (xp c hc).1 (xp p hp).2.1 (xp c hc).2.1
      (three p hp) (three c hc) hd ne)
  refine ⟨L,?_,ineq.trans ?_⟩
  · intro q hq
    have hx := hLX hq
    refine ⟨hx,(xp q hx).1,three q hx,gap q (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2,?_⟩
    have cp : (q+1).Coprime (∏ p∈X,p) := Nat.coprime_prod_right_iff.mpr (fun x h =>
      ((xp x h).1.coprime_iff_not_dvd.mpr (fun hd => xn h (root q hq x (xp x h).1 (xp x h).2.1 hd))).symm)
    have hd := (Finset.dvd_prod_of_mem (fun p => p+1) hx).trans (dvd_mul_left _ ((2^a+1)*((1+257^e)*275951648768)))
    rw [E] at hd
    have ev : 2 ∣ q+1 := by have := Nat.odd_iff.mp ((xp q hx).1.odd_of_ne_two (xp q hx).2.1); omega
    simpa only [Nat.mul_assoc] using (Nat.div_dvd_of_dvd ev).trans (cp.dvd_mul_right.mp hd)
  · apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun q hq =>
      (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (weight_bounds q (xp q (hLX hq)).1.two_le).1)
    have h1 : (2:ℚ)^24 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    have h2 : (2:ℚ)^24 ≤ 257^e :=
      (pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (by norm_num : (2:ℚ)≤257) 24).trans
        (pow_le_pow_right₀ (by norm_num) he)
    have hz : (0:ℚ) < 257^e := by positivity
    have hpow1 := one_div_le_one_div_of_le (show (0:ℚ)<2^24 by norm_num) h1
    have hpow2 := one_div_le_one_div_of_le (show (0:ℚ)<2^24 by norm_num) h2
    push_cast
    have eq : ((1+(257:ℚ)^e)*275951648768)/((257:ℚ)^e*138014931877) =
        (1+1/(257:ℚ)^e)*(275951648768/138014931877) := by field_simp <;> ring
    rw [eq,← mul_assoc]
    change _ ≤ ((1+1/(2:ℚ)^24)*(1+1/(2:ℚ)^24))*(275951648768/138014931877)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply mul_le_mul (by linarith only [hpow1]) (by linarith only [hpow2]) (by positivity) (by positivity)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem leaves_excluded {a e : ℕ} {L : Finset ℕ}
    (hL : ∀ q∈L, q.Prime ∧ 3529 ≤ q ∧ q%3=1 ∧ q ∉ ({4111,7927,8191,8221} : Finset ℕ) ∧
      (q+1)/2 ∣ 2^(a+1)*257^e*138014931877)
    (two : (2:ℚ) ≤ (((1+1/(2:ℚ)^24)*(1+1/(2:ℚ)^24))*(275951648768/138014931877)) * ∏ q∈L,(if q ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((q:ℚ)+1)/(4*(q:ℚ)-1) else ((q:ℚ)+1)/((q:ℚ)-1))) : False := by
  classical
  let H : Finset ℕ := ({16447,19531,32887,37657,131071,156217,228223,263167,524287,528391,2029567} : Finset ℕ)
  let C : Finset ℕ := ({1,2,4,8,16,19,32,38,64,76,128,152,256,257,304,512,514,608,991,1024,1028,1216,1783,1982,2048,2056,2432,3566,3964,4096,4111,4112,4864,4883,7132,7928,8192,8222,8224,9728,9766,14264,15856,16384,16444,16448,18829,19456,19532,28528,31712,32768,32888,32896,33877,37658,38912,39064,57056,63424,65536,65776,65792,66049,67754,75316,77824,78109,78128,114112,126848,131072,131552,131584,132098,135508,150632,155648,156218,156256,228224,253696,254687,262144,263104,263168,264196,271016,301264,311296,312436,312512,456448,458231,507392,509374,524288,526208,526336,528392,542032,602528,622592,624872,625024,912896,916462,1014784,1018748,1048576} : Finset ℕ)
  let b := fun q : ℕ => (q+1)/2
  let beta := fun q : ℕ => (if q ∈ ({16447,19531,32887,37657,131071,156217,228223,263167,528391,2029567} : Finset ℕ) then 4*((q:ℚ)+1)/(4*(q:ℚ)-1) else ((q:ℚ)+1)/((q:ℚ)-1))
  let x := fun q : ℕ => beta q - 1
  let tail := L.filter (fun q => b q ∉ C)
  let head := L.filter (fun q => b q ∈ C)
  let N := 2^((a+1)+24)*257^(e+2)*138014931877
  let E : ℚ := 292221911680/138014931877
  have evenq {q : ℕ} (hq : q∈L) : 2*b q=q+1 := by
    have hp := (hL q hq).1
    have hbig := (hL q hq).2.1
    have par := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp [b]; omega
  have hn : N ≠ 0 := by dsimp [N]; positivity
  have hcore : ∀ t∈C, t ∣ (2^24*257^2*138014931877 : ℕ) := by
    dsimp only [C]; decide +kernel
  have hC : C ⊆ N.divisors := by
    intro t ht
    refine Nat.mem_divisors.mpr ⟨(hcore t ht).trans ?_,hn⟩
    refine ⟨2^(a+1)*257^e, ?_⟩
    dsimp [N]; rw [pow_add,pow_add]; ring
  have hB : tail.image b ⊆ N.divisors := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    have hd := (hL q (Finset.mem_filter.mp hq).1).2.2.2.2
    refine Nat.mem_divisors.mpr ⟨hd.trans ?_,hn⟩
    refine ⟨2^24*257^2, ?_⟩
    dsimp [N]; rw [pow_add,pow_add]; ring
  have sep : Disjoint C (tail.image b) := by
    rw [Finset.disjoint_left]
    intro t ht him
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp him
    exact (Finset.mem_filter.mp hq).2 ht
  have hinj : ∀ q∈tail, ∀ r∈tail, b q=b r → q=r := by
    intro q hq r hr eq
    have e1 := evenq (Finset.mem_filter.mp hq).1
    have e2 := evenq (Finset.mem_filter.mp hr).1
    omega
  have hrec : (∑ q∈tail,1/(b q:ℚ)) ≤ E - ∑ t∈C,1/(t:ℚ) := by
    have sub : C ∪ tail.image b ⊆ N.divisors := Finset.union_subset hC hB
    have Hsum := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun t : ℕ => 1/(t:ℚ)) sub
      (fun _ _ _ => by positivity)).trans (reciprocal_box ((a+1)+24) (e+2))
    rw [Finset.sum_union sep,Finset.sum_image hinj] at Hsum
    dsimp only [E]
    linarith only [Hsum]
  have small : ∀ t∈C, let q := 2*t-1; q.Prime → 3529≤q → q%3=1 → q ∉ ({4111,7927,8191,8221} : Finset ℕ) → q∈H := by
    dsimp only [C,H]; decide +kernel
  have hhead : head ⊆ H := by
    intro q hq
    obtain ⟨h,hc⟩ := Finset.mem_filter.mp hq
    have val := small (b q) hc
    dsimp only at val
    rw [show 2*b q-1=q by have := evenq h; omega] at val
    exact val (hL q h).1 (hL q h).2.1 (hL q h).2.2.1 (hL q h).2.2.2.1
  have nonneg {q : ℕ} (hq : 2≤q) : 0 ≤ x q := by
    dsimp only [x,beta]
    linarith only [(weight_bounds q hq).1,show (0:ℚ)≤1/(q:ℚ) by positivity]
  have hHpos : ∀ q∈H, 2≤q := by dsimp only [H]; decide
  have shead : (∑ q∈head,x q) ≤ ∑ q∈H,x q :=
    Finset.sum_le_sum_of_subset_of_nonneg hhead (fun q h _ => nonneg (hHpos q h))
  have point {q : ℕ} (hq : q∈tail) : x q ≤ (1765/1764:ℚ)*(1/(b q:ℚ)) := by
    have h := (Finset.mem_filter.mp hq).1
    have qlow := (hL q h).2.1
    have he : 2*(b q:ℚ)=(q:ℚ)+1 := by exact_mod_cast evenq h
    have qrat : (3529:ℚ)≤q := by exact_mod_cast qlow
    have bt : 0<(b q:ℚ) := by linarith
    have qp : 0<(q:ℚ)-1 := by linarith
    have w := (weight_bounds q (hL q h).1.two_le).2
    change beta q ≤ ((q:ℚ)+1)/((q:ℚ)-1) at w
    change beta q - 1 ≤ _
    calc
      _ ≤ ((q:ℚ)+1)/((q:ℚ)-1)-1 := sub_le_sub_right w 1
      _ = 2/((q:ℚ)-1) := by field_simp; ring
      _ ≤ _ := by
        rw [← mul_div_assoc,div_le_div_iff₀ qp bt]
        linarith
  have stail : (∑ q∈tail,x q) ≤ (1765/1764:ℚ)*(E-∑ t∈C,1/(t:ℚ)) := by
    calc
      _ ≤ ∑ q∈tail,(1765/1764:ℚ)*(1/(b q:ℚ)) := Finset.sum_le_sum (fun _ h => point h)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by norm_num)
  have total : (∑ q∈L,x q) ≤ (281:ℚ)/1000000 := by
    have rat : (∑ q∈H,x q)+(1765/1764:ℚ)*(E-∑ t∈C,1/(t:ℚ)) ≤ 281/1000000 := by
      dsimp only [H,C,E,x,beta]; decide +kernel
    have eq := Finset.sum_filter_add_sum_filter_not L (fun q => b q ∈ C) x
    change (∑ q∈head,x q)+(∑ q∈tail,x q)=_ at eq
    linarith only [eq,shead,stail,rat]
  have positive (q : ℕ) (hh : q∈L) : 0≤x q := nonneg (hL q hh).1.two_le
  have bound := one_sub_sum_mul_prod_le L x positive
  have eqprod : (∏ q∈L,1+x q) = ∏ q∈L,beta q := by
    apply Finset.prod_congr rfl
    intro q _; dsimp only [x]; ring
  rw [eqprod] at bound
  have pos : (0:ℚ) ≤ ∏ q∈L,beta q := Finset.prod_nonneg (fun q h => by
    have := positive q h; dsimp only [x] at this; linarith)
  have u := (mul_le_mul_of_nonneg_right (sub_le_sub_left total 1) pos).trans bound
  change (2:ℚ) ≤ (((1+1/(2:ℚ)^24)*(1+1/(2:ℚ)^24))*(275951648768/138014931877)) * ∏ q∈L,beta q at two
  norm_num at two u
  linarith only [u,two]

theorem three_labels :
    let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∀ a e : ℕ, 24≤a → 24≤e →
    let F := forest (2^a+1)+forest (1+257^e)
    let P := (F.toFinset.erase 2).erase 257
    ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) ⊆ P → (∀ q∈P,q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529≤q) →
    F = (a+1) • ({2}:Multiset ℕ) + e • ({257}:Multiset ℕ) + P.val →
    7927 ∈ P ∨ 8191 ∈ P ∨ 8221 ∈ P := by
  intro nodes forest a e ha he F P core gap eqn
  have p2 : 2 ∉ P := by simp [P]
  have pz : 257 ∉ P := by simp [P]
  have pr : ∀ q∈P,q.Prime ∧ q≠2 ∧ q≠257 := by
    intro q hq
    have f := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    have ff : q ∈ F := Multiset.mem_toFinset.mp f
    have pp : q.Prime := by
      rcases Multiset.mem_add.mp ff with hb | hz
      · exact forest_primes (2^a+1) q hb
      · exact forest_primes (1+257^e) q hz
    exact ⟨pp,fun h => p2 (h ▸ hq),fun h => pz (h ▸ hq)⟩
  have bal := from_forest a e P p2 pz eqn
  obtain ⟨L,hL,two⟩ := leaf_witness pr ha he core gap bal
  by_contra! none
  apply leaves_excluded (a:=a) (e:=e) (L:=L) _ two
  intro q hq
  obtain ⟨hx,hp,hm,hlo,hd⟩ := hL q hq
  have qP := (Finset.mem_sdiff.mp hx).1
  refine ⟨hp,hlo,hm,?_,hd⟩
  intro hin
  simp only [Finset.mem_insert,Finset.mem_singleton] at hin
  rcases hin with rfl | rfl | rfl | rfl
  · exact (Finset.mem_sdiff.mp hx).2 (by decide)
  · exact none.1 qP
  · exact none.2.1 qP
  · exact none.2.2 qP

end Erdos1052ThreeLabels

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∃ A : ℕ, ∀ a e : ℕ, a % 16 = 8 → 24 ≤ a → 0 < e → 524288 ∣ e →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p) → ¬257 ∣ a →
    let B := forest (2^a+1)
    let Z := forest (1+257^e)
    let F := B + Z
    let P := (F.toFinset.erase 2).erase 257
    {3,5,7,19,31,223,991,1783,4111} ⊆ P → 607 ∉ P →
    (∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    (let j := e - Z.count 257
     a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
     257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
     j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2))) →
    F = (a+1) • ({2} : Multiset ℕ) + e • ({257} : Multiset ℕ) + P.val →
    7927 ∈ P → a ≤ A

def H2 : Prop :=
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∃ A : ℕ, ∀ a e : ℕ, a % 16 = 8 → 24 ≤ a → 0 < e → 524288 ∣ e →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p) → ¬257 ∣ a →
    let B := forest (2^a+1)
    let Z := forest (1+257^e)
    let F := B + Z
    let P := (F.toFinset.erase 2).erase 257
    {3,5,7,19,31,223,991,1783,4111} ⊆ P → 607 ∉ P →
    (∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    (let j := e - Z.count 257
     a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
     257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
     j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2))) →
    F = (a+1) • ({2} : Multiset ℕ) + e • ({257} : Multiset ℕ) + P.val →
    8191 ∈ P → a ≤ A

def H3 : Prop :=
  let nodes : ℕ → Multiset ℕ := fun p => Nat.strongRecOn (motive := fun _ => Multiset ℕ) p fun z rec =>
    if z = 2 ∨ z = 257 then {z} else {z} +
      ((z+1).primeFactorsList.map fun q => if h : q < z then rec q h else 0).sum
  let forest := fun x : ℕ => (x.primeFactorsList.map nodes).sum
  ∃ A : ℕ, ∀ a e : ℕ, a % 16 = 8 → 24 ≤ a → 0 < e → 524288 ∣ e →
    (∀ p : ℕ, p.Prime → p ∣ a → p=2 ∨ 151 ≤ p) → ¬257 ∣ a →
    let B := forest (2^a+1)
    let Z := forest (1+257^e)
    let F := B + Z
    let P := (F.toFinset.erase 2).erase 257
    {3,5,7,19,31,223,991,1783,4111} ⊆ P → 607 ∉ P →
    (∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529 ≤ q) →
    (let j := e - Z.count 257
     a = B.count 2 + Nat.log 2 (257^(B.count 257)) ∧
     257^j < 2^(Z.count 2) ∧ 2^(Z.count 2) < 2*257^j ∧
     j = B.count 257 ∧ e = Z.count 257 + Nat.log 257 (2^(Z.count 2))) →
    F = (a+1) • ({2} : Multiset ℕ) + e • ({257} : Multiset ℕ) + P.val →
    8221 ∈ P → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  intro nodes forest
  refine ⟨max A (max B C), ?_⟩
  intro a e ha low ep ed rough no257 T Z F P core absent gap sigs eqn
  have elow : 24≤e := by have h := Nat.le_of_dvd ep ed; omega
  rcases Erdos1052ThreeLabels.three_labels a e low elow core gap eqn with h | h | h
  · exact (hA a e ha low ep ed rough no257 core absent gap sigs eqn h).trans (le_max_left _ _)
  · exact (hB a e ha low ep ed rough no257 core absent gap sigs eqn h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC a e ha low ep ed rough no257 core absent gap sigs eqn h).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R2_H2_R1
