import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1

/- The signed base-five estimate follows the argument attributed to kaleidoKurt
in the parent reduction. We work with formal signed sums and use a completely
multiplicative upper bound on their minimum length. -/

open Finset
namespace FiveWeight

/- Signed sums of powers of five. The second index counts summands. -/
private inductive Rep : ℤ → ℕ → Prop
  | zero : Rep 0 0
  | one : Rep 1 1
  | neg {x k} : Rep x k → Rep (-x) k
  | add {x y k l} : Rep x k → Rep y l → Rep (x+y) (k+l)
  | shift {x k} : Rep x k → Rep (5*x) k

private lemma rep_mul {x y : ℤ} {k l : ℕ} (hx : Rep x k) (hy : Rep y l) : Rep (x*y) (k*l) := by
  induction hx with
  | zero => simpa using Rep.zero
  | one => simpa using hy
  | neg _ ih => simpa [neg_mul] using ih.neg
  | add _ _ ha hb => rw [add_mul,add_mul]; exact ha.add hb
  | shift _ ih => rw [mul_assoc]; exact ih.shift

private lemma rep_pos {x : ℤ} {k : ℕ} (h : Rep x k) : k = 0 → x = 0 := by
  induction h with
  | zero => simp
  | one => simp
  | neg _ ih => intro h; rw [ih h,neg_zero]
  | add _ _ ha hb => intro h; rw [ha (by omega),hb (by omega),add_zero]
  | shift _ ih => intro h; rw [ih h,mul_zero]

/-- Separate all constant terms and divide the others by five. -/
private lemma strip {x : ℤ} {k : ℕ} (h : Rep x k) :
    ∃ y : ℤ, ∃ l : ℕ, Rep y l ∧ (x - 5*y).natAbs + l ≤ k := by
  induction h with
  | zero => exact ⟨0,0,.zero,by decide⟩
  | one => exact ⟨0,0,.zero,by decide⟩
  | neg _ ih =>
    obtain ⟨y,l,r,hl⟩ := ih
    exact ⟨-y,l,r.neg,by omega⟩
  | add _ _ ha hb =>
    obtain ⟨u,l,r,hl⟩ := ha
    obtain ⟨v,m,s,hm⟩ := hb
    exact ⟨u+v,l+m,r.add s,by omega⟩
  | shift h _ => exact ⟨_,_,h,by simp⟩

/-- A lower bound robust under a change in the units digit. Two base-five
places carry a single alternating digit, and any carry costs at least as much. -/
private lemma alternating (m : ℕ) (P x : ℤ) (k : ℕ)
    (form : 26*P = (25:ℤ)^m - (-1:ℤ)^m) (h : Rep x k) : m ≤ (P-x).natAbs+k := by
  induction m generalizing P x k with
  | zero => omega
  | succ m ih =>
    obtain ⟨y,l,r,hl⟩ := strip h
    obtain ⟨z,j,t,hj⟩ := strip r
    have unit : (-1:ℤ)^m = 1 ∨ (-1:ℤ)^m = -1 := by
      rcases Nat.even_or_odd m with ev | od
      · exact .inl ev.neg_one_pow
      · exact .inr od.neg_one_pow
    have div : 26 ∣ (25:ℤ)^m - (-1:ℤ)^m := by
      have a : (25:ℤ) ≡ -1 [ZMOD 26] := by decide
      exact Int.modEq_iff_dvd.mp (a.pow m).symm
    obtain ⟨Q,hQ⟩ := div
    have prev := ih Q z j hQ.symm t
    rw [pow_succ,pow_succ] at form
    rcases unit with u|u <;> omega

private lemma rep_nat (n : ℕ) : ∃ k, Rep n k := by
  induction n with
  | zero => exact ⟨0,by simpa using Rep.zero⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    exact ⟨k+1,by simpa using h.add .one⟩

open scoped Classical in
private noncomputable def weight (n : ℕ) := Nat.find (rep_nat n)

private lemma realize (n : ℕ) : Rep n (weight n) := by
  classical
  exact Nat.find_spec (rep_nat n)

private lemma weight_le {n k : ℕ} (h : Rep n k) : weight n ≤ k := by
  classical
  exact Nat.find_min' (rep_nat n) h

private lemma weight_pos {n : ℕ} (hn : 0 < n) : 0 < weight n := by
  by_contra! lo
  have := rep_pos (realize n) (by omega)
  omega

private lemma weight_mul (a b : ℕ) : weight (a*b) ≤ weight a * weight b := by
  apply weight_le
  push_cast
  exact rep_mul (realize a) (realize b)

private lemma alternating_weight {m P : ℕ} (form : 26 * P = 5^(2*m)+1) (odd : Odd m) :
    m ≤ weight P := by
  have h : 26 * (P:ℤ) = (25:ℤ)^m - (-1:ℤ)^m := by
    rw [odd.neg_one_pow,sub_neg_eq_add,show (25:ℤ) = 5^2 by norm_num,←pow_mul]
    exact_mod_cast form
  simpa using alternating m P P (weight P) h (realize P)

private noncomputable def fee (p : ℕ) := if p = 2 then 3 else weight p
private noncomputable def W (n : ℕ) := (n.primeFactorsList.map fee).prod

private lemma W_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : W (a*b) = W a * W b := by
  unfold W
  rw [((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map fee).prod_eq,List.map_append,List.prod_append]

private lemma W_prime {p : ℕ} (pr : p.Prime) : W p = fee p := by
  simp [W,Nat.primeFactorsList_prime pr]

private lemma W_two : W 2 = 3 := by rw [W_prime Nat.prime_two]; rfl

private lemma W_five : W 5 = 1 := by
  rw [W_prime (by decide),fee,if_neg (by decide)]
  have lo := weight_pos (by decide : 0 < 5)
  have hi : weight 5 ≤ 1 := weight_le (by norm_num; simpa using Rep.one.shift)
  omega

private lemma W_one : W 1 = 1 := by simp [W]

private lemma W_pow {a : ℕ} (ha : 0 < a) (k : ℕ) : W (a^k) = W a ^ k := by
  induction k with
  | zero => simp [W_one]
  | succ k ih => rw [pow_succ,W_mul (by positivity) ha,ih,pow_succ]

private lemma W_prod (S : Finset ℕ) (f : ℕ → ℕ) (hp : ∀ i ∈ S, 0 < f i) :
    W (∏ i ∈ S, f i) = ∏ i ∈ S, W (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [W_one]
  | @insert p S out ih =>
    have ps := fun i (hi : i ∈ S) => hp i (mem_insert_of_mem hi)
    rw [prod_insert out,prod_insert out,W_mul (hp p (mem_insert_self _ _)) (prod_pos ps),ih ps]

private lemma weight_W {n : ℕ} (hn : 0 < n) : weight n ≤ W n := by
  have aux (L : List ℕ) : weight L.prod ≤ (L.map fee).prod := by
    induction L with
    | nil => simpa using (show weight 1 ≤ 1 from weight_le (by simpa using Rep.one))
    | cons p L ih =>
      simp only [List.prod_cons,List.map_cons]
      apply (weight_mul p L.prod).trans
      refine Nat.mul_le_mul ?_ ih
      unfold fee
      split
      · subst p
        exact le_trans (weight_le (show Rep ((2:ℕ):ℤ) (1+1) by norm_num; simpa using Rep.one.add .one)) (by decide)
      · exact le_rfl
  simpa [Nat.prod_primeFactorsList hn.ne', W] using aux n.primeFactorsList

private lemma W_pos {n : ℕ} (hn : 0 < n) : 0 < W n := (weight_pos hn).trans_le (weight_W hn)

private lemma W_succ {p : ℕ} (pr : p.Prime) (ne : p ≠ 2) : W p ≤ W (p+1) := by
  obtain ⟨u,hu⟩ := pr.odd_of_ne_two ne
  have he : p+1 = 2*(u+1) := by omega
  have hs : weight p ≤ 2*weight (u+1)+1 := by
    have h := realize (u+1)
    rw [two_mul]
    apply weight_le
    convert (h.add h).add Rep.one.neg using 1
    omega
  rw [he,W_mul (by decide) (by omega),W_two,W_prime pr,fee,if_neg ne]
  have lo := weight_pos (show 0 < u+1 by omega)
  have hi := weight_W (show 0 < u+1 by omega)
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding main H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding main H1 H2 H3 H4
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1
  (belongs seed_units v5 value down_le)

private lemma charge {A B : ℕ} (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (ha : 0 < A) (hb : 0 < B)
    (eq : A * (∏ p ∈ S, (p+1)) = B * ∏ p ∈ S, p) : W A ≤ W B := by
  have lo : 0 < ∏ p ∈ S, p := prod_pos (fun p hp => (pr p hp).1.pos)
  have hi : 0 < ∏ p ∈ S, (p+1) := prod_pos (fun _ _ => by omega)
  have mono : W (∏ p ∈ S, p) ≤ W (∏ p ∈ S, (p+1)) := by
    rw [W_prod S (fun p => p) (fun p hp => (pr p hp).1.pos),
      W_prod S (fun p => p+1) (fun _ _ => by omega)]
    exact prod_le_prod' (fun p hp => W_succ (pr p hp).1 (pr p hp).2)
  have eq' := congrArg W eq
  rw [W_mul ha hi,W_mul hb lo] at eq'
  exact (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ mono).trans_eq eq') (W_pos lo))

/-- The edges 13 → 7 and 7 → 1 account for four powers of two in
addition to the factor two in 1 + 5^e. -/
private lemma lower {e u v : ℕ} {G : Finset ℕ} (he : e%4 = 2)
    (pr : ∀ p ∈ G, p.Prime ∧ p ≠ 2)
    (eq : (1+5^e) * (∏ p ∈ G, (p+1)) = 2^u*5^v * ∏ p ∈ G, p) :
    3^5 * (e / 2) ≤ 3^u := by
  have d : 26 ∣ 1 + 5^e := one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) he
  have m13 := (belongs pr ⟨u,v,eq⟩ (by decide : Nat.Prime 13) (by decide) (by decide)).mp
    (((by decide : 13 ∣ 26).trans d).mul_right _)
  have d7 : 7 ∣ ∏ p ∈ G, (p+1) := (by decide : (7:ℕ) ∣ 13+1).trans
    (dvd_prod_of_mem (fun p => p+1) m13)
  have m7 := (belongs pr ⟨u,v,eq⟩ (by decide : Nat.Prime 7) (by decide) (by decide)).mp (d7.mul_left _)
  have m7' : 7 ∈ G.erase 13 := mem_erase.mpr ⟨by decide,m7⟩
  obtain ⟨P,hP⟩ := d
  have pos : 0 < P := Nat.pos_of_ne_zero (by
    intro z
    rw [z,mul_zero] at hP
    exact (by positivity : 0 < 1+5^e).ne' hP)
  have hform : 26 * P = 5^(2*(e/2))+1 := by rw [show 2*(e/2) = e by omega,←hP,add_comm]
  have hlo := alternating_weight hform (by rw [Nat.odd_iff]; omega)
  let S := (G.erase 13).erase 7
  have red : (2^5*P) * (∏ p ∈ S, (p+1)) = 2^u*5^v * ∏ p ∈ S, p := by
    rw [hP,←prod_erase_mul G (fun p => p+1) m13,←prod_erase_mul G (fun p => p) m13,
      ←prod_erase_mul _ (fun p => p+1) m7',←prod_erase_mul _ (fun p => p) m7'] at eq
    unfold S
    linarith only [eq]
  have hi := charge S (fun p hp => pr p (mem_of_mem_erase (mem_of_mem_erase hp)))
    (by positivity) (by positivity) red
  rw [W_mul (by positivity) pos,W_mul (by positivity) (by positivity),
    W_pow (by decide) 5,W_pow (by decide) u,W_pow (by decide) v,W_two,W_five,one_pow,mul_one] at hi
  exact (Nat.mul_le_mul_left _ (hlo.trans (weight_W pos))).trans hi

private lemma comparison {u j m : ℕ} (lo : 3^5*m ≤ 3^u) (hi : 2^u < 2*5^j) :
    81*m < 13^j := by
  by_cases hm : m = 0
  · rw [hm,mul_zero]; positivity
  have hu : 1 ≤ u := by
    by_contra! bad
    rw [show u = 0 by omega] at lo
    norm_num at lo
    omega
  let t := u-1
  have a : 81 * m ≤ 3^t := by rw [show u = t+1 by omega,pow_succ] at lo; omega
  have b : 2^t < 5^j := by rw [show u = t+1 by omega,pow_succ] at hi; omega
  refine a.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 17 ≠ 0)).mp ?_)
  calc
    (3^t)^17 = (3^17)^t := by rw [←pow_mul,←pow_mul,mul_comm t]
    _ ≤ (2^27)^t := Nat.pow_le_pow_left (by decide) _
    _ = (2^t)^27 := by rw [←pow_mul,←pow_mul,mul_comm t]
    _ < (5^j)^27 := Nat.pow_lt_pow_left b (by decide)
    _ = (5^27)^j := by rw [←pow_mul,←pow_mul,mul_comm j]
    _ ≤ (13^17)^j := Nat.pow_le_pow_left (by decide) _
    _ = (13^j)^17 := by rw [←pow_mul,←pow_mul,mul_comm j]

private lemma upper {a e i j u v : ℕ} {F G : Finset ℕ}
    (pr : ∀ p ∈ F ∪ G, p.Prime ∧ p ≠ 2) (dis : Disjoint F G)
    (eq : (2^a+1)*(1+5^e)*(∏ p ∈ F ∪ G,(p+1)) = 2^(a+1)*5^e * ∏ p ∈ F ∪ G,p)
    (fx : (2^a+1)*(∏ p ∈ F,(p+1)) = 2^i*5^j*(∏ p ∈ F,p))
    (gy : (1+5^e)*(∏ p ∈ G,(p+1)) = 2^u*5^v*(∏ p ∈ G,p)) : 2^u < 2*5^j := by
  have df : 0 < ∏ p ∈ F,p := prod_pos (fun p hp => (pr p (mem_union_left G hp)).1.pos)
  have dg : 0 < ∏ p ∈ G,p := prod_pos (fun p hp => (pr p (mem_union_right F hp)).1.pos)
  have lx : 2^a < 2^i*5^j := by
    apply Nat.lt_of_mul_lt_mul_right (a := ∏ p ∈ F,p)
    rw [←fx]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) df).trans_le (Nat.mul_le_mul_left _ (down_le F))
  have xy : 2^i*5^j * (2^u*5^v) = 2^(a+1)*5^e := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos df dg)
    rw [mul_mul_mul_comm (2^i*5^j),←fx,←gy,mul_mul_mul_comm (2^a+1)]
    simpa only [prod_union dis] using eq
  have v2 (b c : ℕ) : (2^b*5^c).factorization 2 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (fun d => (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow d)),
      Nat.add_zero]
  have zij := congrArg (fun x : ℕ => x.factorization 2) xy
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,v2,v2,v2] at zij
  apply Nat.lt_of_mul_lt_mul_left (a := 2^i)
  rw [←pow_add,zij,pow_succ,mul_left_comm (2^i) 2,mul_comm (2^a)]
  exact Nat.mul_lt_mul_of_pos_left lx (by decide)

end FiveWeight

open FiveWeight
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1 (seed_units value v5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1.H1 := by
  rintro n hn hs _ he ha F G dis cover ⟨i,j,fx⟩ ⟨u,v,gy⟩
  obtain ⟨pr,no5,eq⟩ := setup hn hs
  rw [←cover] at pr no5 eq
  have seed := (seed_units pr eq ha he).1
  have pf (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≠ 5 := by
    have hm := mem_union_left G hp
    exact ⟨(pr p hm).1,fun r => no5 (r ▸ hm)⟩
  have val := value pf (by decide : Nat.Prime 5) (by positivity) (by positivity : 0 < 2^i*5^j) fx
  rw [v5,seed,add_comm] at val
  rw [← val]
  exact comparison (lower he (fun p hp => pr p (mem_union_right F hp)) gy) (upper pr dis eq fx gy)
