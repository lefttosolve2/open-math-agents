import OMAReductions.R_oeis_a076481_R1_H2_R2

/-!
# A076481 with exactly three primes after removing the power of three

Credit: @para1lel, following @alecdibble (#172104) and @zianyan233 (#203771).
The adaptive rational approximation argument is adapted from our #271453.

Write x = 3^(a+1). In (x−1)σ(m)+1=xm neither m nor σ(m) has a factor 3.
Approximating m/σ(m) by X/Y with local denominators 1, p or σ(p^e)
therefore cannot give (x−1)/x exactly. To bound a target, count only
weights strictly below it. For the j-th prime at most 2(j−1) weights
matter. For any prime power, omit at least its own σ weight. Hence each
exponent is at most 38, independently of a. The abundance estimate also
gives a shorter interval for the middle prime.

Enumerate just the first two primes and their exponents. Euclidean division
recovers the entire last block. The square and nonsquare exclusions below
are finite for each a. Both uniform exclusions remain open.
-/

namespace OMA.R_oeis_a076481_R1_H2_R2_H1_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 550000 in
private lemma product_threshold {ι : Type} (w : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hw : ∀ i ∈ s, 0 < w i) (B : ℕ) (hb : 0 < B) :
    ∃ U, A*B ≤ U ∧ U ≤ (A*B)^(2^s.card) ∧
      A*B*∏ i ∈ s, (if w i ≤ U then w i else 1) ≤ U := by
  classical
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, w i ≤ A*B
    · obtain ⟨i,hi,hi'⟩ := h
      have hwi := hw i hi
      obtain ⟨U,hU,hmax,hprod⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) _ (Nat.mul_pos hb hwi)
      have hstep : A*B ≤ A*(B*w i) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hwi)
      refine ⟨U,hstep.trans hU,hmax.trans ?_,?_⟩
      · have hcard : s.card = (s.erase i).card + 1 := by
          rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega
        rw [hcard,pow_succ',pow_mul]
        exact Nat.pow_le_pow_left (by rw [← mul_assoc,sq];exact Nat.mul_le_mul_left _ hi') _
      · rw [← mul_prod_erase _ _ hi,if_pos (hi'.trans (hstep.trans hU)),← mul_assoc,mul_assoc A B]
        exact hprod
    · push Not at h
      refine ⟨A*B,le_rfl,Nat.le_self_pow (by positivity) _,?_⟩
      rw [prod_eq_one (fun i hi => if_neg (h i hi).not_ge),mul_one]

set_option maxHeartbeats 550000 in
private lemma mc_block_ratio {p i : ℕ} (hp : Nat.Prime p) :
    0 < sigma 1 (p^i) ∧ p^i ≤ sigma 1 (p^i) ∧
    ((p^i : ℕ) : ℚ) / sigma 1 (p^i) - ((p-1 : ℕ) : ℚ) / p =
      1 / ((p : ℚ) * sigma 1 (p^i)) := by
  have hp0 := hp.pos
  have ha : p^i ≤ sigma 1 (p^i) := by
    rw [sigma_one_apply_prime_pow hp, sum_range_succ]
    exact Nat.le_add_left _ _
  have hs : 0 < sigma 1 (p^i) := lt_of_lt_of_le (pow_pos hp0 i) ha
  have hg : sigma 1 (p^i) * (p-1) + 1 = p^i * p := by
    rw [sigma_one_apply_prime_pow hp, ← pow_succ]
    simpa only [Nat.sub_add_cancel (show 1 ≤ p from hp0)] using geom_sum_mul_add (p-1) (i+1)
  have he : (sigma 1 (p^i) : ℚ) * ((p-1 : ℕ) : ℚ) + 1 = ((p^i : ℕ) : ℚ) * p := by
    exact_mod_cast hg
  refine ⟨hs, ha, ?_⟩
  field_simp
  linarith only [he]

set_option maxHeartbeats 550000 in
private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


set_option maxHeartbeats 550000 in
private lemma local_approx {p e U : ℕ} (hp : p.Prime) (ho : ¬ 3 ∣ p)
    (hs : ¬ 3 ∣ (sigma 1 (p^e))) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ ¬ 3 ∣ y ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,he⟩ := mc_block_ratio (i := e) hp
  split_ifs with h h' h''
  · refine ⟨p^e,_,hsp,ha,hs,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,ho,by simp,?_⟩
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h').trans (Nat.le_mul_of_pos_left _ hp0)
  · refine ⟨p^e,_,hsp,ha,hs,by simp,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨1,1,Nat.one_pos,le_rfl,(by decide),by simp,?_⟩
    have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [he,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h))

set_option maxHeartbeats 550000 in
private lemma joint_approx {m U : ℕ} (hm : 0 < m) (ho : ¬ 3 ∣ m) (hs : ¬ 3 ∣ (sigma 1 m))
    (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ ¬ 3 ∣ Y ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ ¬ 3 ∣ Y ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by norm_num⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hodd : ¬ 3 ∣ (sigma 1 (p^m.factorization p)) := by
        intro h3
        apply hs
        apply h3.trans
        rw [← hsprod]
        exact dvd_prod_of_mem (fun q => sigma 1 (q^m.factorization q)) hp
      obtain ⟨x,y,hy,hxy,hy',hdy,he⟩ := local_approx hp' (fun h => ho (h.trans (Nat.dvd_of_mem_primeFactors hp))) hodd hu
      obtain ⟨X,Y,hY,hXY,hY',hdY,hE⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,(fun h => ((show Nat.Prime 3 by decide).dvd_mul.mp h).elim hy' hY'),?_,?_⟩
      · rw [prod_insert hps]; exact Nat.mul_le_mul hdy hdY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) he hE
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  obtain ⟨X,Y,hy,_,hyo,hd,he⟩ := h
  exact ⟨X,Y,hy,hyo,hd,he⟩

set_option maxHeartbeats 550000 in
private lemma separate_three {q X Y s m S U : ℕ} (ho : 3 ∣ q+1) (hyo : ¬ 3 ∣ Y)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ S) (he : q*S+1=(q+1)*m)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U) (hden : ((q+1)*s+1)*Y < U) : False := by
  have hs' := hu.trans_le hs
  have he' : (q:ℚ)*S+1=(q+1:ℚ)*m := by exact_mod_cast he
  have hsmall : |((q:ℚ)+1)*X-q*Y| < 1 := by
    rw [show ((q:ℚ)+1)*X-q*Y = (((q:ℚ)+1)*((X:ℚ)/Y-(m:ℚ)/S)+1/S)*Y by
      field_simp;linear_combination -Y*he', abs_mul, abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_pos (show (0:ℚ)<q+1 by positivity),abs_of_pos (by positivity : (0:ℚ)<1/S)]
    have hi : (1:ℚ)/S ≤ 1/U := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hs)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hi) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hden
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : (q+1)*X < q*Y+1 := by exact_mod_cast (show ((q:ℚ)+1)*X < q*Y+1 by linarith)
  have h₂ : q*Y < (q+1)*X+1 := by exact_mod_cast (show (q:ℚ)*Y < (q+1)*X+1 by linarith)
  have heq : (q+1)*X=q*Y := by omega
  have hd : 3 ∣ q*Y := heq ▸ dvd_mul_of_dvd_left ho X
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp hd with h | h <;> omega


/- Only count labels lighter than the target C. If the resulting threshold
is below C, every omitted label gives a unit factor at that threshold. -/
set_option maxHeartbeats 550000 in
private lemma rank_bound {q m C : ℕ} (hq : 3 ∣ q+1) (hm : 0 < m) (ho : ¬ 3 ∣ m)
    (he : q*sigma 1 m+1=(q+1)*m) (hC : C ≤ m) (hc : m.primeFactors.card=3)
    (s : Finset (ℕ × Bool)) (hsub : s ⊆ m.primeFactors ×ˢ (univ : Finset Bool))
    (hcover : ∀ p ∈ m.primeFactors, ∀ b : Bool,
      (p,b) ∉ s → C ≤ if b then sigma 1 (p^m.factorization p) else p) :
    C ≤ ((q+1)*3+2)^(2^s.card) := by
  let A := (q+1)*3+2
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ s) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp (hsub hi)).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A s hw 1 Nat.one_pos
  rw [mul_one] at hmax hprod hU
  by_contra! hn
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  have hsmall : U < C := hmax.trans_lt hn
  have heq : (∏ i ∈ s, if w i ≤ U then w i else 1) =
      ∏ i ∈ m.primeFactors ×ˢ (univ : Finset Bool), if w i ≤ U then w i else 1 := by
    refine prod_subset hsub ?_
    rintro ⟨p,b⟩ hi hs
    exact if_neg (hsmall.trans_le (hcover p (mem_product.mp hi).1 b hs)).not_ge
  rw [heq,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  have hs : ¬ 3 ∣ sigma 1 m := by
    intro h
    have h1 := dvd_mul_of_dvd_right h q
    have h2 := dvd_mul_of_dvd_left hq m
    omega
  obtain ⟨X,Y,hy,hyo,hd,herr⟩ := joint_approx hm ho hs hu
  have hden : ((q+1)*m.primeFactors.card+1)*Y < U := by
    rw [hc]
    apply lt_of_lt_of_le _ hprod
    rw [show A = (q+1)*3+1+1 by unfold A;omega]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hy)
    apply Nat.mul_le_mul_left
    exact hd.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _)))
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact separate_three hq hyo hy hu (hsmall.le.trans (hC.trans hms)) he herr hden

set_option maxHeartbeats 550000 in
private lemma ternary_caps {x m : ℕ} (hx : 243 ≤ x) (h3 : 3 ∣ x) (hm : 0 < m)
    (ho : ¬ 3 ∣ m) (he : (x-1)*sigma 1 m+1=x*m) (hc : m.primeFactors.card=3)
    (hb : ∀ p ∈ m.primeFactors, x < p) :
    ∀ p ∈ m.primeFactors, m.factorization p ≤ 38 ∧
      p ≤ (x*3+2)^(2^(2*(m.primeFactors.filter (· < p)).card)) := by
  let s := m.primeFactors ×ˢ (univ : Finset Bool)
  have hq : x-1+1=x := by omega
  have hq3 : 3 ∣ x-1+1 := by rwa [hq]
  have he' : (x-1)*sigma 1 m+1=(x-1+1)*m := by rwa [hq]
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  constructor
  · have hlim := rank_bound hq3 hm ho he'
      (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) hc (s.erase (p,true)) (erase_subset _ _) (by
        intro r hr b h
        have hi : (r,b) ∈ s := mem_product.mpr ⟨hr,mem_univ _⟩
        have hpair : (r,b) = (p,true) := by
          by_contra hne
          exact h (mem_erase.mpr ⟨hne,hi⟩)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
        exact (mc_block_ratio hp').2.1)
    have hcard : (s.erase (p,true)).card=5 := by
      rw [card_erase_of_mem (mem_product.mpr ⟨hp,mem_univ _⟩)]
      simp [card_product,hc]
    rw [hcard,hq] at hlim
    change p^m.factorization p ≤ (x*3+2)^32 at hlim
    have hx' := hb p hp
    have h32 : (x*3+2)^32 < p^39 := by
      calc
        _ ≤ (3*p)^32 := Nat.pow_le_pow_left (by omega) _
        _ < p^39 := by
          rw [mul_pow,show 39=7+32 by decide,pow_add]
          have hbase : (3:ℕ)^32 < p^7 := by
            exact lt_of_lt_of_le (by decide : 3^32 < (243:ℕ)^7)
              (Nat.pow_le_pow_left (hx.trans hx'.le) 7)
          exact Nat.mul_lt_mul_of_pos_right hbase (pow_pos hp'.pos 32)
    by_contra! h
    exact h32.not_ge ((Nat.pow_le_pow_right hp'.pos h).trans hlim)
  · let small := m.primeFactors.filter (· < p)
    have hlim := rank_bound hq3 hm ho he' (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)) hc
      (small ×ˢ (univ : Finset Bool)) (fun i hi => mem_product.mpr
        ⟨(mem_filter.mp (mem_product.mp hi).1).1,mem_univ _⟩) (by
        intro r hr b h
        have hpr : p ≤ r := le_of_not_gt fun hh => h (mem_product.mpr ⟨mem_filter.mpr ⟨hr,hh⟩,mem_univ _⟩)
        cases b
        · exact hpr
        · have hepos : 0 < m.factorization r := Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hr))
          exact hpr.trans ((Nat.le_self_pow hepos.ne' r).trans
            (mc_block_ratio (i := m.factorization r) (Nat.prime_of_mem_primeFactors hr)).2.1))
    rw [hq,card_product,show (univ : Finset Bool).card=2 by decide,mul_comm small.card] at hlim
    exact hlim

/- Reverse the Euclidean recovery argument of @zianyan233 (#203771).
   Cancelling q-1 identifies the quotient with the geometric sum. -/
set_option maxHeartbeats 550000 in
private lemma reverse_power {x u : ℕ} (hx : 2 ≤ x) (hu : u.primeFactors.card = 2) :
    let B := x*u
    let D := B-(x-1)*sigma 1 u
    let q := B/D
    let r := B%D
    let t := 1+(q-1)*((D-1)/r)
    1 < D → q.Prime → x < q → (∀ p ∈ u.primeFactors, x < p ∧ p < q) →
    0 < r → r ∣ D-1 → 1 < t → t = q^(t.factorization q) →
    (x-1)*sigma 1 (u*t)+1 = x*(u*t) ∧ (u*t).primeFactors.card = 3 ∧
      (∀ p ∈ (u*t).primeFactors, x < p) := by
  intro B D q r t hD hq hxq hbounds hr hd ht hpow
  let C := (x-1)*sigma 1 u
  let e := t.factorization q
  let T := ∑ i ∈ Finset.range e, q^i
  change t = q^e at hpow
  have he : e ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hpow
    exact ht.ne hpow.symm
  have hu0 : u ≠ 0 := by
    intro hz
    simp [hz] at hu
  have hnq : q ∉ u.primeFactors := fun h => (hbounds q h).2.false
  have hcop : q.Coprime u := hq.coprime_iff_not_dvd.mpr fun h =>
    hnq (Nat.mem_primeFactors.mpr ⟨hq,h,hu0⟩)
  have hset : (u*t).primeFactors = insert q u.primeFactors := by
    rw [hpow, Nat.primeFactors_mul hu0 (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow he hq, Finset.union_comm, Finset.singleton_union]
  refine ⟨?_, ?_, ?_⟩
  · have hq1 : 1 < q := by omega
    have hg : 1+(q-1)*T = q^e := by
      rw [Nat.add_comm, Nat.mul_comm]
      simpa only [T, Nat.sub_add_cancel hq1.le] using geom_sum_mul_add (q-1) e
    have hT : (D-1)/r = T :=
      Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hq1) (Nat.add_left_cancel (hpow.trans hg.symm))
    have hrT : r*T+1 = D := by
      obtain ⟨w, hw⟩ := hd
      rw [← hT, hw, Nat.mul_div_cancel_left _ hr, ← hw, Nat.sub_add_cancel hD.le]
    have hB : r+D*q = B := Nat.mod_add_div B D
    have hDC : D+C = B := by
      change 1 < B-C at hD
      exact Nat.sub_add_cancel (by omega : C ≤ B)
    have hdt : D*q^e+D*T = B*T+1 := by
      calc
        _ = D+D*((q-1)+1)*T := by rw [← hg]; ring
        _ = D+D*q*T := by rw [Nat.sub_add_cancel hq1.le]
        _ = (r+D*q)*T+1 := by rw [← hrT]; ring
        _ = _ := by rw [hB]
    rw [hpow, isMultiplicative_sigma.map_mul_of_coprime (hcop.symm.pow_right e),
      sigma_one_apply_prime_pow hq, Finset.sum_range_succ, ← Nat.mul_assoc, ← Nat.mul_assoc x]
    change C*(T+q^e)+1 = B*q^e
    nlinarith only [hdt, congrArg (fun n : ℕ => n*(T+q^e)) hDC]
  · rw [hset, Finset.card_insert_of_notMem hnq, hu]
  · intro p hp
    rw [hset, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hxq
    · exact (hbounds p hp).1

-- Adapted from @alecdibble #172104 (oeis-a076481.R1), especially the sigma
-- product in main, a076481_geometric and the mod 3 step of a076481_cofactor_residue.
set_option maxHeartbeats 550000 in
private lemma ternary_blocks {a m : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hc : m.primeFactors.card = 3)
    (he : (3^(a+1)-1)*sigma 1 m+1 = 3^(a+1)*m)
    (hb : ∀ p ∈ m.primeFactors, 3^(a+1) < p) :
    (∃ p ∈ m.primeFactors, 1 < m.factorization p) ∧
    (∀ p ∈ m.primeFactors, (p%3 = 1 → m.factorization p%3 ≠ 2) ∧
      (p%3 = 2 → Even (m.factorization p))) := by
  have hx : 3^2 ≤ (3 : ℕ)^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : sigma 1 m % 3 = 1 := by
    have hd : 3 ∣ (3 : ℕ)^(a+1) := dvd_pow_self _ (Nat.succ_ne_zero a)
    have hl := dvd_mul_of_dvd_left hd (sigma 1 m)
    have hr := dvd_mul_of_dvd_left hd m
    rw [← he] at hr
    rw [Nat.sub_mul, Nat.one_mul] at hr
    have := Nat.mul_le_mul_right (sigma 1 m) (show 1 ≤ (3 : ℕ)^(a+1) by omega)
    rw [Nat.one_mul] at this
    omega
  have hprod : sigma 1 m = ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.factorization p + 1), p^i := by
    simpa only [mul_one] using
      sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm.ne'
  rw [hprod] at hs
  suffices ht : ∀ p ∈ m.primeFactors, (p%3 = 1 → m.factorization p%3 ≠ 2) ∧
      (p%3 = 2 → Even (m.factorization p)) by
    refine ⟨?_, ht⟩
    by_contra! h
    have htwo (p : ℕ) (hp : p ∈ m.primeFactors) :
        (∑ i ∈ range (m.factorization p + 1), p^i) % 3 = 2 := by
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpos := hprime.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hle := h p hp
      have hpow : m.factorization p = 1 := by omega
      have hlarge := hb p hp
      have hn : ¬ 3 ∣ p := fun hd => by
        have := (Nat.dvd_prime_two_le hprime (by decide : 2 ≤ 3)).mp hd
        omega
      have hn' : p % 3 ≠ 2 := fun hr => by
        have := Nat.even_iff.mp ((ht p hp).2 hr)
        omega
      rw [hpow, sum_range_succ, sum_range_one, pow_zero, pow_one]
      omega
    rw [prod_nat_mod, prod_eq_pow_card htwo, hc] at hs
    norm_num at hs
  intro p hp
  let e := m.factorization p
  let S := ∑ i ∈ range (e+1), p^i
  have hnd : ¬ 3 ∣ S := by
    intro hd
    have hdiv : 3 ∣ ∏ q ∈ m.primeFactors, ∑ i ∈ range (m.factorization q + 1), q^i :=
      hd.trans (dvd_prod_of_mem _ hp)
    omega
  change (p%3 = 1 → e%3 ≠ 2) ∧ (p%3 = 2 → Even e)
  constructor
  · intro h1 he2
    apply hnd
    have hi (i : ℕ) : p^i % 3 = 1 := by rw [Nat.pow_mod, h1, one_pow]; decide
    apply Nat.dvd_of_mod_eq_zero
    dsimp only [S]
    rw [sum_nat_mod]
    simp only [hi, sum_const, card_range, smul_eq_mul, mul_one]
    omega
  · intro h2
    rw [Nat.even_iff]
    by_contra hodd
    have hsq : p^2 % 3 = 1 := by rw [Nat.pow_mod, h2]
    have hpow : p^(e+1) % 3 = 1 := by
      rw [show e+1 = 2*((e+1)/2) by omega, pow_mul, Nat.pow_mod, hsq, one_pow]
      decide
    have hgeo : S * (p-1) + 1 = p^(e+1) := by
      simpa only [S, Nat.sub_add_cancel (Nat.prime_of_mem_primeFactors hp).one_lt.le]
        using geom_sum_mul_add (p-1) (e+1)
    have hd : 3 ∣ S * (p-1) := by omega
    exact hnd ((Nat.prime_three.dvd_mul.mp hd).resolve_right (by omega))

/- Put the two factors of u into increasing order, as in @alecdibble
   (#172104). Extract their exponents from the full number m. -/
set_option maxHeartbeats 550000 in
private lemma ordered_base {u m q t : ℕ} (hu : u.primeFactors.card = 2)
    (hq : q.Prime) (ht : 1 < t) (htq : t=q^(t.factorization q)) (hm : m=u*t)
    (hlt : ∀ p ∈ u.primeFactors, p < q) :
    ∃ p r : ℕ, p < r ∧ r < q ∧ m.primeFactors = {p,r,q} ∧
      u=p^m.factorization p*r^m.factorization r ∧ t.factorization q = m.factorization q := by
  have hu0 : u ≠ 0 := by intro h;simp [h] at hu
  have ht0 : t ≠ 0 := by omega
  have he : t.factorization q ≠ 0 := by intro h;rw [h,pow_zero] at htq;omega
  have htS : t.primeFactors = {q} := by
    conv_lhs => rw [htq]
    exact Nat.primeFactors_prime_pow he hq
  have hmq : m.primeFactors=u.primeFactors ∪ {q} := by
    rw [hm,Nat.primeFactors_mul hu0 ht0,htS]
  have hf : m.factorization = u.factorization+t.factorization := by
    rw [hm,Nat.factorization_mul hu0 ht0]
  have hft (p : ℕ) (h : p ∈ u.primeFactors) : m.factorization p=u.factorization p := by
    have hne : p ∉ t.primeFactors := by rw [htS,mem_singleton];exact (hlt p h).ne
    have hz : t.factorization p = 0 := by
      by_contra hh
      exact hne (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hh)
    rw [hf,Finsupp.add_apply,hz,add_zero]
  have hfu : u.factorization q=0 := by
    by_contra hh
    exact (hlt q (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hh)).false
  obtain ⟨p,r,hpr,hs⟩ : ∃ p r, p < r ∧ u.primeFactors={p,r} := by
    obtain ⟨p,r,hne,hs⟩ := card_eq_two.mp hu
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p,r,h,hs⟩
    · exact ⟨r,p,h,hs.trans (pair_comm _ _)⟩
  have hp : p ∈ u.primeFactors := by simp [hs]
  have hr : r ∈ u.primeFactors := by simp [hs]
  refine ⟨p,r,hpr,hlt r hr,?_,?_,by rw [hf,Finsupp.add_apply,hfu,zero_add]⟩
  · rw [hmq,hs,insert_union,singleton_union]
  · rw [hft p hp,hft r hr]
    have h := Nat.prod_primeFactors_pow_factorization hu0
    simpa only [hs,prod_insert (show p ∉ ({r} : Finset ℕ) by simp [hpr.ne]),prod_singleton] using h

set_option maxHeartbeats 550000 in
private lemma ordered_caps {x m p r q : ℕ} (hx : 243 ≤ x) (h3 : 3 ∣ x) (hm : 0 < m)
    (ho : ¬ 3 ∣ m) (he : (x-1)*sigma 1 m+1=x*m) (hc : m.primeFactors.card=3)
    (hb : ∀ p ∈ m.primeFactors, x < p) (hpr : p < r) (hrq : r < q)
    (hs : m.primeFactors = {p,r,q}) :
    p ≤ x*3+2 ∧ r ≤ (x*3+2)^4 ∧ q ≤ (x*3+2)^16 ∧
      ∀ z ∈ m.primeFactors, m.factorization z ≤ 38 := by
  have h := ternary_caps hx h3 hm ho he hc hb
  have hp := (h p (by simp [hs])).2
  have hr := (h r (by simp [hs])).2
  have hq := (h q (by simp [hs])).2
  have hpq := hpr.trans hrq
  rw [hs,filter_insert,filter_insert,filter_singleton] at hp hr hq
  simp only [lt_self_iff_false,hpr,hrq,hpq,hpr.not_gt,hrq.not_gt,hpq.not_gt,
    if_true,if_false,insert_empty_eq,card_empty,card_singleton,card_pair hpr.ne] at hp hr hq
  exact ⟨by simpa using hp,hr,hq,fun z hz => (h z hz).1⟩

/- The three estimates below and the choice of denominators are from
   @zianyan233 (#203771, OEIS A076481 R1.H2.R2). -/
private theorem upper3 {k x A B C P Q R d f g u v w i j h : ℕ}
    (he : k * (A * B * C) + 1 = x * (P * Q * R)) (hpos : 0 < P * Q * R)
    (ha : d*A ≤ u*P) (hb : f*B ≤ v*Q) (hc : g*C ≤ w*R)
    (hi : d ≤ i*P) (hj : f ≤ j*Q) (hh : g ≤ h*R) :
    x * d * f * g ≤ k * u * v * w + i*j*h := by
  apply Nat.le_of_mul_le_mul_right (c := P*Q*R)
  · calc
      x*d*f*g*(P*Q*R) = (x*(P*Q*R))*(d*f*g) := by ring
      _ = k*((d*A)*(f*B)*(g*C)) + d*f*g := by rw [← he]; ring
      _ ≤ k*((u*P)*(v*Q)*(w*R)) + (i*P)*(j*Q)*(h*R) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc))
          (Nat.mul_le_mul (Nat.mul_le_mul hi hj) hh)
      _ = _ := by ring
  · exact hpos

private theorem geom_data (q e : ℕ) (hq : 1 < q) (he : 0 < e) :
    let P := q^e
    let S := ∑ i ∈ Finset.range (e+1), q^i
    S * (q-1) + 1 = q*P ∧ q ≤ P ∧ P ≤ S := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel hq.le, pow_succ'] using geom_sum_mul_add (q-1) (e+1)
  · simpa using (Nat.pow_le_pow_right (by omega : 0 < q) he : q^1 ≤ q^e)
  · exact Finset.single_le_sum (fun i _ => Nat.zero_le (q^i)) (Finset.mem_range.mpr (by omega))

private theorem coarse_upper {q P S y : ℕ} (hgeo : S*(q-1)+1 = q*P)
    (hle : P ≤ S) (hy : 1 ≤ y) (hyq : y ≤ q) : (y-1)*S ≤ y*P := by
  have hq' : q = (q-1)+1 := by omega
  have hy' : y = (y-1)+1 := by omega
  have hm := Nat.mul_le_mul_left (q-y) hle
  rw [Nat.sub_mul, Nat.sub_mul] at hm
  have ha := congrArg (fun t : ℕ => t*S) hq'
  have hb := congrArg (fun t : ℕ => t*S) hy'
  try dsimp only at ha hb
  rw [Nat.add_mul, Nat.one_mul] at ha hb
  nlinarith only [ha,hb,hgeo,hm,Nat.sub_add_cancel (Nat.mul_le_mul_right P hyq),
    Nat.sub_add_cancel (Nat.mul_le_mul_right S hyq)]

set_option maxHeartbeats 550000 in
private lemma middle_bound {x m p r q : ℕ} (hx : 243 ≤ x) (hx1 : x < p) (hpr : p < r)
    (hrq : r < q) (hs : m.primeFactors = {p,r,q}) (he : (x-1)*sigma 1 m+1 = x*m) :
    (p-x)*r ≤ 2*x*p := by
  have pm : p ∈ m.primeFactors := by simp [hs]
  have rm : r ∈ m.primeFactors := by simp [hs]
  have qm : q ∈ m.primeFactors := by simp [hs]
  have hm := (Nat.mem_primeFactors.mp pm).2.2
  have data (z : ℕ) (hz : z ∈ m.primeFactors) :=
    geom_data z (m.factorization z) (Nat.prime_of_mem_primeFactors hz).one_lt
      ((Nat.prime_of_mem_primeFactors hz).factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hz))
  obtain ⟨gp,hP,hS⟩ := data p pm
  obtain ⟨gr,hR,hT⟩ := data r rm
  obtain ⟨gq,hQ,hU⟩ := data q qm
  have hprod := Nat.prod_primeFactors_pow_factorization hm
  have hsig := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm
  simp only [hs, prod_insert (show p ∉ ({r,q} : Finset ℕ) by simp [hpr.ne,(hpr.trans hrq).ne]),
    prod_insert (show r ∉ ({q} : Finset ℕ) by simp [hrq.ne]), prod_singleton, mul_one,
    ← Nat.mul_assoc] at hprod hsig
  rw [hsig] at he
  have eq := he.trans (congrArg (fun n : ℕ => x*n) hprod)
  have hpos : 0 < p^m.factorization p * r^m.factorization r * q^m.factorization q := by
    rw [← hprod]
    exact Nat.pos_of_ne_zero hm
  have hx0 : 1 ≤ x := by omega
  have hp0 : 1 ≤ p := by omega
  have hr0 : 1 ≤ r := by omega
  have ub := upper3 eq hpos (coarse_upper gp hS hp0 le_rfl) (coarse_upper gr hT hr0 le_rfl)
    (coarse_upper gq hU hr0 hrq.le) (show p-1 ≤ 1*p^m.factorization p by omega)
    (show r-1 ≤ 1*r^m.factorization r by omega) (show r-1 ≤ 1*q^m.factorization q by omega)
  apply Nat.le_of_mul_le_mul_right (c := r) _ hr0
  have hxp : x ≤ x*p := Nat.le_mul_of_pos_right x hp0
  have hxr : 1 ≤ x*r := Nat.mul_pos hx0 hr0
  zify [hx0, hp0, hr0, hx1.le] at ub hxp hxr ⊢
  linarith only [ub,hxp,hxr]

-- Use the outer prime condition of @alecdibble #172104 (oeis-a076481.R1)
-- together with the bound 4 ≤ a of @zianyan233 #203771 (oeis-a076481.R1.H2.R2).
set_option maxHeartbeats 550000 in
private lemma nonsquare_even {a m : ℕ} (ha : 4 ≤ a) (hae : Even a) (hm : 0 < m)
    (ho : ¬ 2 ∣ m) (hp : ((3^a*m-1)/2).Prime) : ¬ IsSquare m := by
  intro hs
  have hm4 : m % 4 = 1 := by
    obtain ⟨n, rfl⟩ := hs
    have hn : ¬ 2 ∣ n := fun hd => ho (dvd_mul_of_dvd_left hd n)
    have hr : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rw [Nat.mul_mod]
    rcases hr with hr | hr <;> norm_num [hr]
  have ha4 : (3 : ℕ)^a % 4 = 1 := by
    obtain ⟨k, hk⟩ := hae
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod, show (3 : ℕ)^2 % 4 = 1 by decide, one_pow]
    decide
  have hmod : 3^a*m % 4 = 1 := by rw [Nat.mul_mod, ha4, hm4]
  have hd : 2 ∣ (3^a*m-1)/2 := by omega
  have he := (Nat.dvd_prime_two_le hp le_rfl).mp hd
  have hlarge : 3^4*m ≤ 3^a*m := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) ha)
  omega

set_option maxHeartbeats 550000 in
private lemma square_odd_eight {a m : ℕ} (ha : 4 ≤ a) (hm : 0 < m)
    (ho : ¬ 2 ∣ m) (hp : ((3^a*m-1)/2).Prime) (hs : IsSquare m) :
    Odd a ∧ 8 ∣ 3^(a+1)-1 := by
  have hodd := Nat.not_even_iff_odd.mp (fun he => nonsquare_even ha he hm ho hp hs)
  refine ⟨hodd, ?_⟩
  have hmod : (3 : ℕ)^(a+1) % 8 = 1 := by
    obtain ⟨k, hk⟩ := (show Even (a+1) from hodd.add_one)
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod, show (3 : ℕ)^2 % 8 = 1 by decide, one_pow]
    decide
  omega

/-- Square cofactor. The exponent a must be odd. -/
def H1 : Prop := ∀ a p r i j : ℕ, 4 ≤ a →
  let x := 3^(a+1)
  let u := p^i*r^j
  let B := x*u
  let D := B-(x-1)*sigma 1 u
  let q := B/D
  let h := B%D
  let t := 1+(q-1)*((D-1)/h)
  let m := u*t
  p.Prime → r.Prime → x < p → p < r → p ≤ x*3+2 → (p-x)*r ≤ 2*x*p →
    0 < i → i ≤ 38 → 0 < j → j ≤ 38 →
    1 < D → q.Prime → r < q → q ≤ (x*3+2)^16 → 0 < h → h ∣ D-1 →
    1 < t → t = q^(t.factorization q) → t.factorization q ≤ 38 →
    m%3=1 → x-1 ∣ m-1 → (∃ z ∈ m.primeFactors, 1 < m.factorization z) →
    (∀ z ∈ m.primeFactors, (z%3=1 → m.factorization z%3 ≠ 2) ∧
      (z%3=2 → Even (m.factorization z))) →
    IsSquare m → Odd a → 8 ∣ x-1 → ¬ ((3^a*m-1)/2).Prime

/-- Nonsquare cofactor with at least one repeated prime. -/
def H2 : Prop := ∀ a p r i j : ℕ, 4 ≤ a →
  let x := 3^(a+1)
  let u := p^i*r^j
  let B := x*u
  let D := B-(x-1)*sigma 1 u
  let q := B/D
  let h := B%D
  let t := 1+(q-1)*((D-1)/h)
  let m := u*t
  p.Prime → r.Prime → x < p → p < r → p ≤ x*3+2 → (p-x)*r ≤ 2*x*p →
    0 < i → i ≤ 38 → 0 < j → j ≤ 38 →
    1 < D → q.Prime → r < q → q ≤ (x*3+2)^16 → 0 < h → h ∣ D-1 →
    1 < t → t = q^(t.factorization q) → t.factorization q ≤ 38 →
    m%3=1 → x-1 ∣ m-1 → (∃ z ∈ m.primeFactors, 1 < m.factorization z) →
    (∀ z ∈ m.primeFactors, (z%3=1 → m.factorization z%3 ≠ 2) ∧
      (z%3=2 → Even (m.factorization z))) →
    ¬ IsSquare m → ¬ ((3^a*m-1)/2).Prime


set_option maxHeartbeats 950000 in
theorem main : H1 → H2 → OMA.R_oeis_a076481_R1_H2_R2.H1 := by
  intro h1 h2 a u ha hu
  let x := 3^(a+1)
  let B := x*u
  let D := B-(x-1)*sigma 1 u
  let q := B/D
  let h := B%D
  let t := 1+(q-1)*((D-1)/h)
  let m := u*t
  dsimp only
  intro hD hq hxq hb hh hd ht htq h3 hdiv hprime
  have hx : 243 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ a+1 by omega)
  have h3x : 3 ∣ x := dvd_pow_self _ (Nat.succ_ne_zero _)
  obtain ⟨he,hc,hb'⟩ := reverse_power (show 2 ≤ x by omega) hu hD hq hxq hb hh hd ht htq
  change (x-1)*sigma 1 m+1=x*m at he
  change m%3=1 at h3
  have hm : 0 < m := by omega
  have hm3 : ¬ 3 ∣ m := by omega
  obtain ⟨p,r,hpr,hrq,hs,hu',hg⟩ := ordered_base hu hq ht htq (show m=u*t from rfl)
    (fun z hz => (hb z hz).2)
  have hp : p ∈ m.primeFactors := by simp [hs]
  have hr : r ∈ m.primeFactors := by simp [hs]
  have hq' : q ∈ m.primeFactors := by rw [hs];exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hi := hpp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hj := hrp.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hr)
  obtain ⟨hpmax,_,hqmax,hcap⟩ := ordered_caps hx h3x hm hm3 he hc hb' hpr hrq hs
  have hxp : x < p := hb' p hp
  have hmid := middle_bound hx hxp hpr hrq hs he
  obtain ⟨hrep,hres⟩ := ternary_blocks (show 0 < a by omega) hm hc he hb'
  have hg' : t.factorization q ≤ 38 := hg.trans_le (hcap q hq')
  by_cases hsquare : IsSquare m
  · have ho : ¬ 2 ∣ m := by
      intro htwo
      have := hb' 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,htwo,hm.ne'⟩)
      change x < 2 at this
      omega
    obtain ⟨hodd,h8⟩ := square_odd_eight ha hm ho hprime hsquare
    have htest := h1 a p r (m.factorization p) (m.factorization r) ha
    rw [← hu'] at htest
    exact htest hpp hrp hxp hpr hpmax hmid hi (hcap p hp) hj (hcap r hr)
      hD hq hrq hqmax hh hd ht htq hg' h3 hdiv hrep hres hsquare hodd h8 hprime
  · have htest := h2 a p r (m.factorization p) (m.factorization r) ha
    rw [← hu'] at htest
    exact htest hpp hrp hxp hpr hpmax hmid hi (hcap p hp) hj (hcap r hr)
      hD hq hrq hqmax hh hd ht htq hg' h3 hdiv hrep hres hsquare hprime

end OMA.R_oeis_a076481_R1_H2_R2_H1_R1

