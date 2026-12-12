import OMAReductions.R_oeis_a076481_R1_H2_R2

/-!
# A076481 with at least four primes beyond three

Credit: @para1lel, following @alecdibble (#172104) and @zianyan233 (#203771).
The threshold argument adapts our #271453 and #275488.

Let m be the cofactor of the ternary power and put x=3^(a+1), k=ω(m).
Every block exponent is bounded in k alone. Ordered primes have bounds
in x, k and rank. In addition, after *any* coprime prefix w, write v=m/w,
B=xw and D=B−(x−1)σ(w). The next prime p=minFac(v) satisfies
B < (p+1)D and pD ≤ ω(v)B. The upper cut counts proper divisors of v
through their missing prime factors.

If two exponents are one, remove both primes r<s. For this w the identity
(Dr−A)(Ds−A)=AB+D, A=B−D, recovers both primes from a small divisor.
Otherwise use the parent's one-block division. In both cases the free
parameters range over finite sets once a and k are fixed. The two uniform
exclusions remain open.
-/

namespace OMA.R_oeis_a076481_R1_H2_R2_H2_R1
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
    (he : q*sigma 1 m+1=(q+1)*m) (hC : C ≤ m)
    (s : Finset (ℕ × Bool)) (hsub : s ⊆ m.primeFactors ×ˢ (univ : Finset Bool))
    (hcover : ∀ p ∈ m.primeFactors, ∀ b : Bool,
      (p,b) ∉ s → C ≤ if b then sigma 1 (p^m.factorization p) else p) :
    C ≤ ((q+1)*m.primeFactors.card+2)^(2^s.card) := by
  let A := (q+1)*m.primeFactors.card+2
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
    apply lt_of_lt_of_le _ hprod
    rw [show A = (q+1)*m.primeFactors.card+1+1 by unfold A;omega]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hy)
    apply Nat.mul_le_mul_left
    exact hd.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _)))
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact separate_three hq hyo hy hu (hsmall.le.trans (hC.trans hms)) he herr hden

set_option maxHeartbeats 550000 in
private lemma support_caps {x m : ℕ} (hx : 9 ≤ x) (h3 : 3 ∣ x) (hm : 0 < m)
    (ho : ¬ 3 ∣ m) (he : (x-1)*sigma 1 m+1=x*m)
    (hb : ∀ p ∈ m.primeFactors, x < p) :
    ∀ p ∈ m.primeFactors, m.factorization p ≤ (Nat.log 9 (m.primeFactors.card+1)+2)*2^(2*m.primeFactors.card-1) ∧
      p ≤ (x*m.primeFactors.card+2)^(2^(2*(m.primeFactors.filter (· < p)).card)) := by
  let s := m.primeFactors ×ˢ (univ : Finset Bool)
  have hq : x-1+1=x := by omega
  have hq3 : 3 ∣ x-1+1 := by rwa [hq]
  have he' : (x-1)*sigma 1 m+1=(x-1+1)*m := by rwa [hq]
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  constructor
  · have hlim := rank_bound hq3 hm ho he'
      (Nat.le_of_dvd hm (Nat.ordProj_dvd m p)) (s.erase (p,true)) (erase_subset _ _) (by
        intro r hr b h
        have hi : (r,b) ∈ s := mem_product.mpr ⟨hr,mem_univ _⟩
        have hpair : (r,b) = (p,true) := by
          by_contra hne
          exact h (mem_erase.mpr ⟨hne,hi⟩)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
        exact (mc_block_ratio hp').2.1)
    have hcard : (s.erase (p,true)).card = 2*m.primeFactors.card-1 := by
      rw [card_erase_of_mem (mem_product.mpr ⟨hp,mem_univ _⟩),card_product,
        show (univ : Finset Bool).card=2 by decide,mul_comm]
    rw [hcard,hq] at hlim
    have hx' := hb p hp
    let k := m.primeFactors.card
    let L := Nat.log 9 (k+1)
    have hlog : k+1 < 9^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hbase : x*k+2 ≤ p^(L+2) := by
      calc
        _ ≤ p*(k+1) := by
          rw [mul_add,mul_one]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ hx'.le) hp'.two_le
        _ ≤ p*(p^(L+1)) := Nat.mul_le_mul_left _ (hlog.le.trans
          (Nat.pow_le_pow_left (hx.trans hx'.le) _))
        _ = _ := (pow_succ' p (L+1)).symm
    apply (Nat.pow_le_pow_iff_right hp'.one_lt).mp
    rw [pow_mul]
    exact hlim.trans (Nat.pow_le_pow_left hbase _)
  · let small := m.primeFactors.filter (· < p)
    have hlim := rank_bound hq3 hm ho he' (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp))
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

set_option maxHeartbeats 550000 in
private lemma total_bound {x m : ℕ} (hx : 9 ≤ x) (h3 : 3 ∣ x) (hm : 0 < m)
    (ho : ¬ 3 ∣ m) (he : (x-1)*sigma 1 m+1=x*m) :
    m ≤ (x*m.primeFactors.card+2)^(2^(2*m.primeFactors.card)) := by
  have hq : x-1+1=x := by omega
  have h := rank_bound (show 3 ∣ x-1+1 by rwa [hq]) hm ho
    (show (x-1)*sigma 1 m+1=(x-1+1)*m by rwa [hq]) (le_refl m)
    (m.primeFactors ×ˢ (univ : Finset Bool)) (Subset.refl _)
    (fun p hp b h => False.elim (h (mem_product.mpr ⟨hp,mem_univ _⟩)))
  rw [hq,card_product,show (univ : Finset Bool).card=2 by decide,mul_comm m.primeFactors.card] at h
  exact h

/- Reverse the Euclidean recovery argument of @zianyan233 (#203771).
   Cancelling q-1 identifies the quotient with the geometric sum. -/
set_option maxHeartbeats 550000 in
private lemma reverse_power {x u : ℕ} (hx : 2 ≤ x) (hu : 3 ≤ u.primeFactors.card) :
    let B := x*u
    let D := B-(x-1)*sigma 1 u
    let q := B/D
    let r := B%D
    let t := 1+(q-1)*((D-1)/r)
    1 < D → q.Prime → x < q → (∀ p ∈ u.primeFactors, x < p ∧ p < q) →
    0 < r → r ∣ D-1 → 1 < t → t = q^(t.factorization q) →
    (x-1)*sigma 1 (u*t)+1 = x*(u*t) ∧ (u*t).primeFactors.card = u.primeFactors.card+1 ∧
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
  · rw [hset, Finset.card_insert_of_notMem hnq]
  · intro p hp
    rw [hset, Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact hxq
    · exact (hbounds p hp).1

/- If p is the smallest prime still to come, the sum of proper divisors
   is at most k/p times the entire divisor sum. -/
set_option maxHeartbeats 550000 in
private lemma tail_mass {p v : ℕ} (hv : 0 < v) (hmin : ∀ z ∈ v.primeFactors, p ≤ z) :
    p*sigma 1 v ≤ p*v + v.primeFactors.card*sigma 1 v := by
  let S := fun z : ℕ => sigma 1 (z^v.factorization z)
  let T := fun z : ℕ => z^v.factorization z
  have h (s : Finset ℕ) (hs : s ⊆ v.primeFactors) :
      p*(∏ z ∈ s, S z) ≤ p*(∏ z ∈ s, T z)+s.card*(∏ z ∈ s, S z) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert z s hz ih =>
      have hmem := hs (mem_insert_self z s)
      have hp := hmin z hmem
      have hzp := Nat.prime_of_mem_primeFactors hmem
      have hsub : s ⊆ v.primeFactors := fun _ ha => hs (mem_insert_of_mem ha)
      have hle : T z ≤ S z := (mc_block_ratio hzp).2.1
      have hgeom : S z*(z-1)+1 = T z*z := by
        unfold T S
        rw [sigma_one_apply_prime_pow hzp,← pow_succ]
        simpa only [Nat.sub_add_cancel hzp.one_lt.le] using geom_sum_mul_add (z-1) (v.factorization z+1)
      have hloc : p*S z ≤ p*T z+S z := by
        have hz' : z-1+1=z := Nat.sub_add_cancel hzp.pos
        nlinarith only [hgeom,congrArg (fun k : ℕ => k*S z) hz',
          Nat.mul_le_mul_left (z-p) hle,congrArg (fun k : ℕ => k*S z) (Nat.sub_add_cancel hp),
          congrArg (fun k : ℕ => k*T z) (Nat.sub_add_cancel hp)]
      rw [prod_insert hz,prod_insert hz,card_insert_of_notMem hz]
      have hsub' := ih hsub
      nlinarith only [Nat.mul_le_mul_right (∏ z ∈ s, S z) hloc,Nat.mul_le_mul_left (T z) hsub',
        Nat.mul_le_mul_right (s.card*(∏ z ∈ s, S z)) hle]
  have hS : (∏ z ∈ v.primeFactors, S z) = sigma 1 v :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hv.ne').symm
  have hT : (∏ z ∈ v.primeFactors, T z) = v := Nat.prod_factorization_pow_eq_self hv.ne'
  simpa only [hS,hT] using h v.primeFactors (Subset.refl _)

set_option maxHeartbeats 550000 in
private lemma prefix_cut {x m : ℕ} (he : (x-1)*sigma 1 m+1=x*m)
    (w v p : ℕ) (hv : 0 < v) (hm : m=w*v) (hcop : w.Coprime v)
    (hp : p ∈ v.primeFactors) (hmin : ∀ z ∈ v.primeFactors, p ≤ z) :
    let B := x*w
    let D := B-(x-1)*sigma 1 w
    B < (p+1)*D ∧ p*D ≤ v.primeFactors.card*B := by
  intro B D
  let S := sigma 1 v
  let C := (x-1)*sigma 1 w
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hlower : (p+1)*v ≤ p*S := by
    obtain ⟨t,ht⟩ := hd
    have ht0 : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hv : 0 < p*t)
    have ht' : t < v := by rw [ht];exact lt_mul_of_one_lt_left ht0 hpp.one_lt
    have hsum : v+t ≤ S := by
      unfold S
      rw [sigma_one_apply]
      have hsub : ({v,t} : Finset ℕ) ⊆ v.divisors := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hv.ne'⟩
        · exact Nat.mem_divisors.mpr ⟨ht ▸ dvd_mul_left _ _,hv.ne'⟩
      simpa [ht'.ne'] using sum_le_sum_of_subset_of_nonneg hsub (f:=fun z => z)
        (fun _ _ _ => Nat.zero_le _)
    nlinarith only [Nat.mul_le_mul_left p hsum,ht]
  have hpv := Nat.le_of_dvd hv hd
  have hps : p < S := by nlinarith only [hlower,Nat.mul_le_mul_left p hpv,hv]
  have he' : C*S+1=B*v := by
    rw [hm,isMultiplicative_sigma.map_mul_of_coprime hcop,← mul_assoc,← mul_assoc x] at he
    exact he
  have hc : C ≤ B := by
    by_contra! h
    have hvs : v ≤ S := by nlinarith only [hlower,hv]
    exact (Nat.lt_succ_self _).not_ge (he'.le.trans (Nat.mul_le_mul h.le hvs))
  have hD : D+C=B := Nat.sub_add_cancel hc
  have hupper : p*S ≤ p*v+v.primeFactors.card*S := tail_mass hv hmin
  constructor
  · refine Nat.lt_of_mul_lt_mul_right (show B*S < (p+1)*D*S from ?_)
    nlinarith only [Nat.mul_le_mul_left B hlower,congrArg (fun k : ℕ => (p+1)*k*S) hD,
      congrArg (fun k : ℕ => (p+1)*k) he', Nat.zero_le p]
  · by_contra! h
    nlinarith only [Nat.mul_le_mul_left B hupper,congrArg (fun k : ℕ => p*k*S) hD,
      congrArg (fun k : ℕ => p*k) he',Nat.mul_le_mul_right S (Nat.succ_le_of_lt h),hps]


set_option maxHeartbeats 550000 in
private lemma split_two {m : ℕ} (hm : 0 < m)
    (h : 2 ≤ (m.primeFactors.filter (fun p => m.factorization p = 1)).card) :
    ∃ r s w : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ 0 < w ∧ r.Coprime w ∧ s.Coprime w ∧
      m = w * r * s ∧ w.primeFactors.card + 2 = m.primeFactors.card ∧
      r ∈ m.primeFactors ∧ s ∈ m.primeFactors ∧ m.factorization r = 1 ∧
      m.factorization s = 1 := by
  let t := m.primeFactors.filter (fun p => m.factorization p = 1)
  have ht : (↑t : Set ℕ).Nontrivial := Finset.one_lt_card.mp h
  obtain ⟨r, hr, s, hs, hrs⟩ := ht.exists_lt
  obtain ⟨hrm, hfr⟩ := Finset.mem_filter.mp (show r ∈ t from hr)
  obtain ⟨hsm, hfs⟩ := Finset.mem_filter.mp (show s ∈ t from hs)
  obtain ⟨pr, dr, _⟩ := Nat.mem_primeFactors.mp hrm
  obtain ⟨ps, ds, _⟩ := Nat.mem_primeFactors.mp hsm
  have cop := (Nat.coprime_primes pr ps).mpr hrs.ne
  obtain ⟨w, heq⟩ := cop.mul_dvd_of_dvd_of_dvd dr ds
  have hw : 0 < w := Nat.pos_of_mul_pos_left (heq ▸ hm : 0 < r * s * w)
  have hn := mul_ne_zero pr.ne_zero ps.ne_zero
  have hf : m.factorization = r.factorization + s.factorization + w.factorization := by
    rw [heq, Nat.factorization_mul hn hw.ne', Nat.factorization_mul pr.ne_zero ps.ne_zero]
  have hrw : r ∉ w.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff]
    rw [hf, Finsupp.add_apply, Finsupp.add_apply, pr.factorization_self] at hfr
    omega
  have hsw : s ∉ w.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff]
    rw [hf, Finsupp.add_apply, Finsupp.add_apply, ps.factorization_self] at hfs
    omega
  refine ⟨r, s, w, pr, ps, hrs, hw, pr.coprime_iff_not_dvd.mpr ?_,
    ps.coprime_iff_not_dvd.mpr ?_, ?_, ?_, hrm, hsm, hfr, hfs⟩
  · exact fun hd => hrw (Nat.mem_primeFactors.mpr ⟨pr, hd, hw.ne'⟩)
  · exact fun hd => hsw (Nat.mem_primeFactors.mpr ⟨ps, hd, hw.ne'⟩)
  · rw [heq, Nat.mul_comm (r * s) w, Nat.mul_assoc]
  · have hri : r ∉ insert s w.primeFactors := by simp [hrs.ne, hrw]
    rw [heq, Nat.primeFactors_mul hn hw.ne', Nat.primeFactors_mul pr.ne_zero ps.ne_zero,
      pr.primeFactors, ps.primeFactors, Finset.singleton_union, Finset.insert_union,
      Finset.singleton_union, Finset.card_insert_of_notMem hri, Finset.card_insert_of_notMem hsw]




set_option maxHeartbeats 550000 in
private lemma pair_gap {x m r s w : ℕ} 
    (hr : r.Prime) (hs : s.Prime) (hrs : r < s) (hrw : r.Coprime w)
    (hsw : s.Coprime w) (hm : m = w*r*s) (he : (x-1)*sigma 1 m + 1 = x*m) :
    let A := (x-1)*sigma 1 w
    let B := x*w
    let D := B-A
    let M := A*B+D
    0 < D ∧ ∃ d : ℕ, 0 < d ∧ d*d < M ∧ d ∣ M ∧ r = (d+A)/D ∧ s = (M/d+A)/D := by
  intro A B D M
  have hσ {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
    rw [sigma_apply, hp.divisors]
    simp [Ne.symm hp.ne_one, add_comm]
  have hcop := hsw.symm.mul_left ((Nat.coprime_primes hr hs).2 hrs.ne)
  have hprod : A * (r+1) * (s+1) + 1 = B * r * s := by
    rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime hrw.symm, hσ hr, hσ hs] at he
    simpa only [A, B, mul_assoc] using he
  have hsum : A*(r*s) + (A*(r+s+1)+1) = B*(r*s) := by
    rw [← mul_assoc B, ← hprod]
    ring
  have hab : A < B := by
    apply Nat.lt_of_mul_lt_mul_right (a := r*s)
    rw [← hsum]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hD : 0 < D := Nat.sub_pos_of_lt hab
  have hDA : D+A = B := Nat.sub_add_cancel hab.le
  have heq : D*r*s = A*(r+s+1)+1 := by
    apply Nat.add_left_cancel (n := A*(r*s))
    rw [hsum, mul_assoc D, ← add_mul, add_comm A D, hDA]
  have har : A < D*r := by
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    rw [heq]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left A (by omega))
  have hlt := Nat.mul_lt_mul_of_pos_left hrs hD
  let d := D*r-A
  let e := D*s-A
  have hd : 0 < d := Nat.sub_pos_of_lt har
  have hde : d < e := Nat.sub_lt_sub_right har.le hlt
  have hdr : d+A = D*r := Nat.sub_add_cancel har.le
  have hes : e+A = D*s := Nat.sub_add_cancel (har.trans hlt).le
  have hfac : d*e = M := by
    apply Nat.add_right_cancel (m := A*(D*r+D*s))
    calc
      d*e + A*(D*r+D*s) = (d+A)*(e+A)+A*A := by rw [← hdr, ← hes]; ring
      _ = D*(D*r*s)+A*A := by rw [hdr, hes]; ring
      _ = A*(D+A)+D + A*(D*r+D*s) := by rw [heq]; ring
      _ = M + A*(D*r+D*s) := by rw [hDA]
  refine ⟨hD, d, hd, ?_, ⟨e, hfac.symm⟩, ?_, ?_⟩
  · exact (Nat.mul_lt_mul_of_pos_left hde hd).trans_eq hfac
  · rw [hdr, Nat.mul_div_cancel_left _ hD]
  · rw [← hfac, Nat.mul_div_cancel_left _ hd, hes, Nat.mul_div_cancel_left _ hD]

-- Adapted from @alecdibble #172104 (oeis-a076481.R1), via our #275488,
-- for the sigma product and the geometric and mod 3 arguments.
set_option maxHeartbeats 550000 in
private lemma local_cuts {x m : ℕ} (hx : 9 ≤ x) (h3 : 3 ∣ x) (hm : 0 < m)
    (hb : ∀ p ∈ m.primeFactors, x < p) (he : (x-1)*sigma 1 m+1 = x*m) :
    (∀ p ∈ m.primeFactors, (p%3 = 1 → m.factorization p%3 ≠ 2) ∧
      (p%3 = 2 → Even (m.factorization p)) ∧ (sigma 1 (p^m.factorization p)).Coprime m) ∧
    Even (m.primeFactors.filter (fun p => p%3 = 1 ∧ m.factorization p%3 = 1)).card ∧
    2^(m.primeFactors.filter (fun p => Odd (m.factorization p))).card ∣ x*m-1 := by
  let S (p : ℕ) := ∑ i ∈ range (m.factorization p + 1), p^i
  have hprod : sigma 1 m = ∏ p ∈ m.primeFactors, S p := by
    simpa only [mul_one] using
      sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm.ne'
  have hcop : (sigma 1 m).Coprime m := by
    refine Nat.coprime_of_dvd' ?_
    intro k _ h₁ h₂
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h₁ (x-1))).mpr
    rw [he]
    exact dvd_mul_of_dvd_right h₂ x
  have hs : sigma 1 m % 3 = 1 := by
    have hl := dvd_mul_of_dvd_left h3 (sigma 1 m)
    have hr := dvd_mul_of_dvd_left h3 m
    rw [← he, Nat.sub_mul, Nat.one_mul] at hr
    have := Nat.mul_le_mul_right (sigma 1 m) (show 1 ≤ x by omega)
    rw [Nat.one_mul] at this
    omega
  rw [hprod] at hs hcop
  have hsum (p k : ℕ) (hk : 1 < k) (hp : p % k = 1) :
      S p % k = (m.factorization p + 1) % k := by
    have hi (i : ℕ) : p^i % k = 1 := by
      rw [Nat.pow_mod, hp, one_pow, Nat.mod_eq_of_lt hk]
    dsimp only [S]
    rw [sum_nat_mod]
    simp only [hi, sum_const, card_range, smul_eq_mul, mul_one]
  have hpow (p e : ℕ) (hp : p % 3 = 2) : p^e % 3 = if Even e then 1 else 2 := by
    have hsq : p^2 % 3 = 1 := by rw [Nat.pow_mod, hp]
    have hpair (n : ℕ) : p^(2*n) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod, hsq, one_pow]
      decide
    split <;> rename_i heven <;> rw [Nat.even_iff] at heven
    · rw [show e = 2*(e/2) by omega, hpair]
    · rw [show e = 2*(e/2)+1 by omega, pow_succ, Nat.mul_mod, hpair, one_mul,
          Nat.mod_mod, hp]
  let C (p : ℕ) := p%3 = 1 ∧ m.factorization p%3 = 1
  have hlocal (p : ℕ) (hp : p ∈ m.primeFactors) :
      (p%3 = 1 → m.factorization p%3 ≠ 2) ∧ (p%3 = 2 → Even (m.factorization p)) ∧
      S p % 3 = if C p then 2 else 1 := by
    have hnd : S p % 3 ≠ 0 := by
      intro hzero
      have hd := (Nat.dvd_of_mod_eq_zero hzero).trans (dvd_prod_of_mem S hp)
      omega
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hlarge := hb p hp
    have hn : ¬ 3 ∣ p := fun hd => by
      have := (Nat.dvd_prime_two_le hprime (by decide : 2 ≤ 3)).mp hd
      omega
    by_cases h1 : p%3 = 1
    · have h := hsum p 3 (by decide) h1
      refine ⟨fun _ => by omega, fun h2 => by omega, ?_⟩
      unfold C
      split <;> omega
    have h2 : p%3 = 2 := by omega
    have hgeo : S p * (p-1) + 1 = p^(m.factorization p+1) := by
      simpa only [S, Nat.sub_add_cancel hprime.one_lt.le]
        using geom_sum_mul_add (p-1) (m.factorization p+1)
    have hmod := congrArg (· % 3) hgeo
    rw [Nat.add_mod, Nat.mul_mod, show (p-1)%3 = 1 by omega, mul_one, Nat.mod_mod,
        hpow p _ h2] at hmod
    split at hmod
    · omega
    · rename_i ho
      rw [Nat.even_iff] at ho
      refine ⟨fun h => (h1 h).elim, fun _ => Nat.even_iff.mpr (by omega), ?_⟩
      rw [if_neg (show ¬ C p from fun h => h1 h.1)]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨(hlocal p hp).1, (hlocal p hp).2.1, ?_⟩
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    exact Nat.Coprime.of_dvd_left (dvd_prod_of_mem S hp) hcop
  · rw [prod_nat_mod, prod_congr rfl (fun p hp => (hlocal p hp).2.2),
        ← prod_filter C (fun _ => (2 : ℕ)), prod_const, hpow 2 _ (by decide)] at hs
    split at hs
    · assumption
    · contradiction
  · rw [← he, Nat.add_sub_cancel]
    apply dvd_mul_of_dvd_right
    rw [hprod, ← prod_const, prod_filter]
    refine prod_dvd_prod_of_dvd _ _ ?_
    intro p hp
    split
    · rename_i ho
      have hl := hb p hp
      have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (by omega)
      apply Nat.dvd_of_mod_eq_zero
      rw [hsum p 2 (by decide) (Nat.odd_iff.mp hodd)]
      rw [Nat.odd_iff] at ho
      omega
    · exact one_dvd _

/-- Two primes of exponent one. Enumerate w and a divisor below the square root. -/
def H1 : Prop := ∀ a w d : ℕ, 0 < a → 0 < w → 2 ≤ w.primeFactors.card →
  let x := 3^(a+1)
  let k := w.primeFactors.card+2
  let A := (x-1)*sigma 1 w
  let B := x*w
  let D := B-A
  let M := A*B+D
  let r := (d+A)/D
  let s := (M/d+A)/D
  let m := w*r*s
  w ≤ (x*k+2)^(2^(2*k)) → 0 < D → 0 < d → d*d < M → d ∣ M →
    r.Prime → s.Prime → r < s → r.Coprime w → s.Coprime w →
    m.factorization r = 1 → m.factorization s = 1 →
    m.primeFactors.card=k → m%3=1 → x-1 ∣ m-1 →
    m ≤ (x*k+2)^(2^(2*k)) →
    (∀ p ∈ m.primeFactors, x < p) →
    (∀ p ∈ m.primeFactors,
      m.factorization p ≤ (Nat.log 9 (k+1)+2)*2^(2*k-1) ∧
      p ≤ (x*k+2)^(2^(2*(m.primeFactors.filter (· < p)).card))) →
    (∀ p ∈ m.primeFactors, (p%3=1 → m.factorization p%3 ≠ 2) ∧
      (p%3=2 → Even (m.factorization p)) ∧ (sigma 1 (p^m.factorization p)).Coprime m) →
    Even (m.primeFactors.filter (fun p => p%3=1 ∧ m.factorization p%3=1)).card →
    2^(m.primeFactors.filter (fun p => Odd (m.factorization p))).card ∣ x*m-1 →
    (∀ y v p : ℕ, 0 < v → m=y*v → y.Coprime v → p ∈ v.primeFactors →
      (∀ z ∈ v.primeFactors, p ≤ z) →
        let b := x*y
        let c := b-(x-1)*sigma 1 y
        b < (p+1)*c ∧ p*c ≤ v.primeFactors.card*b) →
    ¬ ((3^a*m-1)/2).Prime

/-- At most one prime of exponent one. Use a single Euclidean reconstruction. -/
def H2 : Prop := ∀ a u : ℕ, 0 < a → 3 ≤ u.primeFactors.card →
  let x := 3^(a+1)
  let k := u.primeFactors.card+1
  let B := x*u
  let D := B-(x-1)*sigma 1 u
  let q := B/D
  let r := B%D
  let t := 1+(q-1)*((D-1)/r)
  let m := u*t
  u ≤ (x*k+2)^(2^(2*k)) → 1 < D → q.Prime → x < q →
    (∀ p ∈ u.primeFactors, x < p ∧ p < q) → 0 < r → r ∣ D-1 →
    1 < t → t = q^(t.factorization q) →
    (m.primeFactors.filter (fun z => m.factorization z=1)).card ≤ 1 →
    m.primeFactors.card=k → m%3=1 → x-1 ∣ m-1 →
    m ≤ (x*k+2)^(2^(2*k)) →
    (∀ p ∈ m.primeFactors, x < p) →
    (∀ p ∈ m.primeFactors,
      m.factorization p ≤ (Nat.log 9 (k+1)+2)*2^(2*k-1) ∧
      p ≤ (x*k+2)^(2^(2*(m.primeFactors.filter (· < p)).card))) →
    (∀ p ∈ m.primeFactors, (p%3=1 → m.factorization p%3 ≠ 2) ∧
      (p%3=2 → Even (m.factorization p)) ∧ (sigma 1 (p^m.factorization p)).Coprime m) →
    Even (m.primeFactors.filter (fun p => p%3=1 ∧ m.factorization p%3=1)).card →
    2^(m.primeFactors.filter (fun p => Odd (m.factorization p))).card ∣ x*m-1 →
    (∀ y v p : ℕ, 0 < v → m=y*v → y.Coprime v → p ∈ v.primeFactors →
      (∀ z ∈ v.primeFactors, p ≤ z) →
        let b := x*y
        let c := b-(x-1)*sigma 1 y
        b < (p+1)*c ∧ p*c ≤ v.primeFactors.card*b) →
    ¬ ((3^a*m-1)/2).Prime

set_option maxHeartbeats 1050000 in
theorem main : H1 → H2 → OMA.R_oeis_a076481_R1_H2_R2.H2 := by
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
  have hx : 9 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ a+1 by omega)
  have h3x : 3 ∣ x := dvd_pow_self _ (Nat.succ_ne_zero _)
  obtain ⟨he,hc,hb'⟩ := reverse_power (show 2 ≤ x by omega) hu hD hq hxq hb hh hd ht htq
  change (x-1)*sigma 1 m+1=x*m at he
  change m.primeFactors.card = u.primeFactors.card+1 at hc
  change m%3=1 at h3
  have hm : 0 < m := by omega
  have hm3 : ¬ 3 ∣ m := by omega
  have hmax := total_bound hx h3x hm hm3 he
  have hcaps := support_caps hx h3x hm hm3 he hb'
  obtain ⟨hloc,hpar,h2ad⟩ := local_cuts hx h3x hm hb' he
  have hcut := prefix_cut he
  by_cases hsing : 2 ≤ (m.primeFactors.filter (fun z => m.factorization z=1)).card
  · obtain ⟨r,s,w,hr,hs,hrs,hw,hrw,hsw,heq,hwc,_,_,her,hes⟩ := split_two hm hsing
    obtain ⟨hpos,d,hd0,hdd,hdv,hre,hse⟩ := pair_gap hr hs hrs hrw hsw heq he
    have htest := h1 a w d ha hw (by omega)
    dsimp only at htest
    rw [← hre,← hse,← heq,hwc] at htest
    have hwm : w ≤ m := by
      rw [heq]
      exact (Nat.le_mul_of_pos_right w hr.pos).trans (Nat.le_mul_of_pos_right _ hs.pos)
    exact htest (hwm.trans hmax) hpos hd0 hdd hdv hr hs hrs hrw hsw her hes
      rfl h3 hdiv hmax hb' hcaps hloc hpar h2ad hcut hprime
  · have htest := h2 a u ha hu
    dsimp only at htest
    rw [← hc] at htest
    have hum : u ≤ m := Nat.le_mul_of_pos_right u (show 0 < t from Nat.zero_lt_one.trans ht)
    exact htest (hum.trans hmax) hD hq hxq hb hh hd ht htq (Nat.le_of_lt_succ (lt_of_not_ge hsing))
      rfl h3 hdiv hmax hb' hcaps hloc hpar h2ad hcut hprime

end OMA.R_oeis_a076481_R1_H2_R2_H2_R1

