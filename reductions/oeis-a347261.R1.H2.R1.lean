import OMAReductions.R_oeis_a347261_R1

/-!
# A347261, the obstruction at eleven in A341623

Credit to Timothy L. Tiffin (OEIS A347261), Sudharsan Rajendiran,
@baenregod (#134952) and @sbkoth's note #1811520 about the obstacle at 11.
Adapted from @para1lel #276259, #276346 and #276555, including @dk8827's
cyclotomic lemma via LTS Wiki 19566. All needed lemmas are proved here.

If k is even, 3 must divide it since an even perfect number cannot contain
11. The abundance of 4·9·11 then forces 3k=2m with m odd. Similarly 5 and
7 cannot divide m. Small divisors of the lengths at 3,11,13 force excluded
primes, so a factor of 11 cannot occur exactly twice in this case.

The two residual tests concern odd numbers of abundancy 8/3 and 16/9.
Only h, the product of the full 3-part and all other prime powers of
exponent different from two, is free. Starting at 1, take the radical
of the reduced numerator of Cσ(x²)/N. The first step contains every
omitted prime that is 2 modulo 3. Each further prime costs a factor of 3.
The dyadic valuation gives an exact budget for the odd exponents in h.
A rational separation bound makes each test finite at fixed support.
-/

namespace OMA.R_oeis_a347261_R1_H2_R1
open Finset ArithmeticFunction

/- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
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

set_option maxHeartbeats 750000 in
private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
set_option maxHeartbeats 750000 in
private lemma merge_order {x y a b X Y A B : ℕ}
    (ha : 0 < a) (hA : 0 < A) (hy : 0 < y) (hY : 0 < Y)
    (hl : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b))
    (hr : Odd X → A*Y ≤ X*B ∧ (A*Y=X*B → Y=B))
    (ho : Odd (x*X)) : (a*A)*(y*Y) ≤ (x*X)*(b*B) ∧
        ((a*A)*(y*Y)=(x*X)*(b*B) → y*Y=b*B) := by
  obtain ⟨h₁,e₁⟩ := hl (ho.of_dvd_nat (dvd_mul_right _ _))
  obtain ⟨h₂,e₂⟩ := hr (ho.of_dvd_nat (dvd_mul_left _ _))
  rw [mul_mul_mul_comm a A y Y,mul_mul_mul_comm x X b B]
  refine ⟨Nat.mul_le_mul h₁ h₂,fun he => ?_⟩
  have el : a*y=x*b := h₁.eq_or_lt.resolve_right fun h =>
    (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hA hY)).not_ge
      (le_trans (Nat.mul_le_mul_left _ h₂) he.ge)
  have er : A*Y=X*B := by
    rw [← el] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha hy) he
  rw [e₁ el,e₂ er]

set_option maxHeartbeats 750000 in
private lemma super_local {p e U : ℕ} (hp : p.Prime) (ho : Odd p) (he : e ≠ 0) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ y ∣ p^e*sigma 1 (p^e) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) ∧
      (Odd x → p^e*y ≤ x*sigma 1 (p^e) ∧ (p^e*y=x*sigma 1 (p^e) → y=sigma 1 (p^e))) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,heq⟩ := mc_block_ratio (i := e) hp
  by_cases h : sigma 1 (p^e) ≤ U
  · have h₁ : p ≤ U := (Nat.le_self_pow he p).trans (ha.trans h)
    refine ⟨p^e,_,hsp,ha,dvd_mul_left _ _,?_,?_,fun _ => ⟨le_rfl,fun _ => rfl⟩⟩
    · simp only [if_pos h₁,if_pos h];exact Nat.le_mul_of_pos_left _ hp0
    · rw [sub_self,abs_zero];positivity
  by_cases h₁ : p ≤ U
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,dvd_mul_of_dvd_left (dvd_pow_self _ he) _,by simp [h,h₁],?_,?_⟩
    · rw [abs_sub_comm,heq,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (le_of_not_ge h).trans (Nat.le_mul_of_pos_left _ hp0)
    · intro heven
      rw [Nat.odd_iff] at ho heven
      omega
  refine ⟨1,1,Nat.one_pos,le_rfl,one_dvd _,by simp [h,h₁],?_,?_⟩
  · have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [heq,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h₁))
  · intro _
    rw [mul_one,one_mul]
    refine ⟨ha,fun heq => False.elim ?_⟩
    rw [sigma_one_apply_prime_pow hp,sum_range_succ] at heq
    have h1 : 1 ≤ ∑ i ∈ range e, p^i := by
      simpa using single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.pos_of_ne_zero he))
    omega

set_option maxHeartbeats 750000 in
private lemma super_product {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ m*sigma 1 m ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U ∧
      (Odd X → m*Y ≤ X*sigma 1 m ∧ (m*Y=X*sigma 1 m → Y=sigma 1 m)) := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Y ∣ a*b ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U ∧
        (Odd X → a*Y ≤ X*b ∧ (a*Y=X*b → Y=b)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have he : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      obtain ⟨x,y,hy,hxy,hdy,hwy,herr,hord⟩ := super_local hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) he hu
      obtain ⟨X,Y,hY,hXY,hdY,hwY,hErr,hOrd⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,?_,?_,?_,?_⟩
      · rw [prod_insert hps,prod_insert hps,mul_mul_mul_comm (p^_)]
        exact mul_dvd_mul hdy hdY
      · rw [prod_insert hps]; exact Nat.mul_le_mul hwy hwY
      · simp only [prod_insert hps,card_insert_of_notMem hps,Nat.cast_mul,mul_div_mul_comm,
          Nat.cast_add,Nat.cast_one,add_div]
        obtain ⟨hsp,ha,_⟩ := mc_block_ratio (i := m.factorization p) hp'
        rw [add_comm]
        exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast ha))
          (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) herr hErr
      · rw [prod_insert hps,prod_insert hps]
        exact merge_order (pow_pos hp'.pos _) (prod_pos fun q hq => pow_pos
          (Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))).pos _) hy hY hord hOrd
  have h := hall m.primeFactors (Subset.refl _)
  have hmp : (∏ p ∈ m.primeFactors, p^m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  rw [hmp,hsprod] at h
  exact h

set_option maxHeartbeats 750000 in
private lemma rational_force {a b x y k U K D : ℕ} (ha : 0 < a) (ho : Odd a) (hD : 0 < D) (he : D*b=K*a)
    (hK : 0<K) (hy : 0 < y) (hd : y ∣ a*b) (hden : (K*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0<b := Nat.pos_of_dvd_of_pos (show b ∣ K*a from he ▸ dvd_mul_left b D) (Nat.mul_pos hK ha)
  have hex : (a:ℚ)/b = (D:ℚ)/K := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact_mod_cast he.symm
  rw [hex] at hgap
  have hs : |(K:ℚ)*x-D*y| < 1 := by
    rw [show (K:ℚ)*x-D*y=((x:ℚ)/y-(D:ℚ)/K)*(K*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<K*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(K*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : K*x < D*y+1 := by exact_mod_cast (show (K:ℚ)*x<D*y+1 by linarith)
  have h₂ : D*y < K*x+1 := by exact_mod_cast (show (D:ℚ)*y<K*x+1 by linarith)
  have hxy : D*y=K*x := by omega
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left D hd
    rw [hxy,mul_left_comm D,he,mul_left_comm a] at hd'
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left hK).mp hd')
  have hmatch : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left hD
    rw [mul_left_comm D a,hxy,mul_left_comm D x,he];ring
  exact (hord hx).2 hmatch ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < K*k+1)).trans hden

set_option maxHeartbeats 750000 in
private lemma rational_bound {m K D : ℕ} (hm : Odd m) (hK : 0 < K) (hD : 0 < D) (he : D*sigma 1 m=K*m) :
    sigma 1 m ≤ (K*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) := by
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (K*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide] at hmax
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hm.pos hm
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine rational_force hm.pos hm hD he hK hy hdy ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega


set_option maxHeartbeats 750000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2


set_option maxHeartbeats 750000 in
private lemma terminal {s : ℕ} (hs : Squarefree s) (h3 : ¬3 ∣ s)
    (hd : s^2 ∣ sigma 1 (s^2)) : s = 1 := by
  have hprod : sigma 1 (s^2) = ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    have h := phi_product s.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rwa [Nat.prod_primeFactors_of_squarefree hs] at h
  rw [hprod] at hd
  have h1 (p) (hp : p ∈ s.primeFactors) : p%3=1 := by
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hn := mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (not_not.mpr ((dvd_pow hpd two_ne_zero).trans hd))
    rw [Nat.coprime_prod_right_iff] at hn
    push Not at hn
    obtain ⟨q,_,hq⟩ := hn
    exact (cyclotomic_prime_mod_three (Nat.prime_of_mem_primeFactors hp)
      (not_not.mp (mt (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr hq))).resolve_left
        (fun he => h3 (he ▸ hpd))
  have hv : 3^s.primeFactors.card ∣ ∏ p ∈ s.primeFactors, (p^2+p+1) := by
    rw [← Finset.prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.add_mod (p^2),Nat.pow_mod,h1 p hp]
  have hle := (((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left _).pow_right 2).mul_dvd_of_dvd_of_dvd hv hd
  by_contra hn
  have hne := Nat.nonempty_primeFactors.mpr (show 1<s by have := hs.ne_zero;omega)
  have hlt : ∏ p ∈ s.primeFactors, (p^2+p+1) < ∏ p ∈ s.primeFactors, 3*p^2 := by
    refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun p hp => ?_) hne
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    nlinarith
  rw [prod_mul_distrib,prod_const,prod_pow,Nat.prod_primeFactors_of_squarefree hs] at hlt
  exact hlt.not_ge (Nat.le_of_dvd (prod_pos fun _ _ => by positivity) hle)

-- Prime splitting argument of @para1lel (#270161, #269578) and @dk8827 (LTS Wiki #19566).
set_option maxHeartbeats 750000 in
private lemma tail_budget {t C N : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hc : 0 < C)
    (hn : 0 < N) (h : C * sigma 1 (t^2) = N * t^2) (hct : t.Coprime N) :
    t.primeFactors.card ≤ (C / Nat.gcd C N).primeFactors.card + (N.factorization 3 - C.factorization 3) := by
  have hphi := phi_product t.primeFactors (fun _ hq => (Nat.mem_primeFactors.mp hq).1)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hphi
  rw [hphi] at h
  let A := t.primeFactors.filter (fun q => q % 3 = 1)
  let B := t.primeFactors.filter (fun q => ¬q % 3 = 1)
  have hB : B ⊆ (C / Nat.gcd C N).primeFactors := by
    intro q hq
    obtain ⟨hmem, hres⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hcop : q.Coprime (∏ r ∈ t.primeFactors, (r^2+r+1)) := by
      refine Nat.coprime_prod_right_iff.mpr fun r _ => hp.coprime_iff_not_dvd.mpr fun hr => ?_
      rcases cyclotomic_prime_mod_three hp hr with he | he
      · exact h3 (he ▸ hd)
      · exact hres he
    have hg := Nat.gcd_dvd_left C N
    have hcg : C = Nat.gcd C N * (C / Nat.gcd C N) := (Nat.mul_div_cancel' hg).symm
    have hq : q ∣ C := by
      apply hcop.dvd_of_dvd_mul_right
      rw [h, sq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd t) N
    rw [hcg] at hq
    have hcq := (hct.of_dvd_left hd).of_dvd_right (Nat.gcd_dvd_right C N)
    exact Nat.mem_primeFactors.mpr ⟨hp,hcq.dvd_of_dvd_mul_left hq,
      fun hz => hc.ne' (by rwa [hz,mul_zero] at hcg)⟩
  have hA : 3^A.card ∣ ∏ q ∈ A, (q^2+q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hres := (Finset.mem_filter.mp hq).2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.add_mod (q^2), Nat.pow_mod, hres]
  have hpow : 3^(C.factorization 3 + A.card) ∣ N * t^2 := by
    rw [← h,pow_add]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd _ _) (hA.trans (Finset.prod_dvd_prod_of_subset A t.primeFactors
      (fun q => q^2+q+1) (Finset.filter_subset _ _)))
  have hcop := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2).pow_left (C.factorization 3 + A.card)
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp
    (hcop.dvd_of_dvd_mul_right hpow)
  rw [← Finset.card_filter_add_card_filter_not (fun q => q % 3 = 1), Nat.add_comm]
  exact Nat.add_le_add (Finset.card_le_card hB) (show A.card ≤ N.factorization 3 - C.factorization 3 by omega)

-- Based on @para1lel (#270161, #269578) and @dk8827 (via LTS Wiki #19566).
set_option maxHeartbeats 750000 in
private lemma strip_divides {x N y : ℕ} (hn : 0 < N) :
    x / Nat.gcd x N ∣ y ↔ x ∣ N*y := by
  let g := Nat.gcd x N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hn
  have dx : g ∣ x := Nat.gcd_dvd_left _ _
  have dn : g ∣ N := Nat.gcd_dvd_right _ _
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : x ∣ N*y ↔ x/g ∣ N/g*y := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, ← mul_assoc, Nat.mul_div_cancel' dx, Nat.mul_div_cancel' dn]
  exact h.trans (Iff.intro hc.dvd_of_dvd_mul_left (fun d => dvd_mul_of_dvd_right d _)) |>.symm

/- Iterating the radical of the reduced numerator recovers the squarefree tail. -/
set_option maxHeartbeats 750000 in
private lemma recover_tail {t C N a : ℕ} (hs : Squarefree t) (h3 : ¬3 ∣ t) (hn : 0 < N)
    (h : C*sigma 1 (t^2) = N*t^2) (hk : t.primeFactors.card ≤ (C / Nat.gcd C N).primeFactors.card + a) :
    (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[a+1] 1 = t := by
  let g := fun x : ℕ => (C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N
  let f := fun x : ℕ => ∏ p ∈ (g x).primeFactors, p
  have hgt : g t = t^2 := by
    unfold g
    rw [h, Nat.gcd_comm, Nat.gcd_mul_right_right, Nat.mul_div_cancel_left _ hn]
  have hft : f t = t := by
    unfold f
    rw [hgt, Nat.primeFactors_pow t (by decide : 2 ≠ 0), Nat.prod_primeFactors_of_squarefree hs]
  have hsplit (x s : ℕ) (hxs : Squarefree (x*s)) :
      sigma 1 ((x*s)^2) = sigma 1 (x^2)*sigma 1 (s^2) := by
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      (((Nat.coprime_of_squarefree_mul hxs).pow_left 2).pow_right 2)]
  have gmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : g x ∣ g y := by
    have sy := hs.squarefree_of_dvd dy
    obtain ⟨z,rfl⟩ := d
    have hh : C*sigma 1 (x^2) ∣ C*sigma 1 ((x*z)^2) := by
      rw [hsplit x z sy]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
    exact (strip_divides hn).mpr (hh.trans ((strip_divides hn).mp (dvd_refl _)))
  have gdvd (x : ℕ) (dx : x ∣ t) : g x ∣ t^2 :=
    (gmono x t dx (dvd_refl t)).trans (dvd_of_eq hgt)
  have gnz (x : ℕ) (dx : x ∣ t) : g x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hs.ne_zero) (gdvd x dx)
  have hmono (x y : ℕ) (d : x ∣ y) (dy : y ∣ t) : f x ∣ f y :=
    Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
      (Nat.primeFactors_mono (gmono x y d dy) (gnz y dy))
  have fixed (x : ℕ) (dx : x ∣ t) (e : f x = x) : x = t := by
    obtain ⟨s,he⟩ := (show ∃ s, t = x*s from dx)
    have hsf : Squarefree (x*s) := he ▸ hs
    have hcop : (g x).Coprime s := by
      refine Nat.coprime_of_dvd' fun p hp hpg hps => ?_
      have hpx : p ∣ x := by
        have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpg,gnz x dx⟩
        exact (Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem).trans (dvd_of_eq e)
      simpa only [(Nat.coprime_of_squarefree_mul hsf).gcd_eq_one] using Nat.dvd_gcd hpx hps
    have hd : C*sigma 1 (x^2) ∣ N*x^2 := by
      apply (strip_divides hn).mp
      apply (hcop.pow_right 2).dvd_of_dvd_mul_right
      rw [← mul_pow, ← he]
      exact gdvd x dx
    have hdiv : s^2 ∣ sigma 1 (s^2) := by
      apply Nat.dvd_of_mul_dvd_mul_left (mul_pos hn (pow_pos (Nat.pos_of_ne_zero hsf.of_mul_left.ne_zero) 2))
      rw [he, hsplit x s hsf, mul_pow, ← mul_assoc, ← mul_assoc] at h
      rw [← h]
      exact Nat.mul_dvd_mul hd (dvd_refl _)
    have hst : s ∣ t := by rw [he]; exact dvd_mul_left _ _
    rw [he, terminal hsf.of_mul_right (fun d => h3 (d.trans hst)) hdiv, mul_one]
  have iter (n : ℕ) : f^[n+1] 1 ∣ t ∧ f^[n+1] 1 ∣ f (f^[n+1] 1) ∧
      (f^[n+1] 1 = t ∨ (C / Nat.gcd C N).primeFactors.card + n ≤ (f^[n+1] 1).primeFactors.card) := by
    induction n with
    | zero =>
      have ht := (hmono 1 t (one_dvd _) (dvd_refl t)).trans (dvd_of_eq hft)
      refine ⟨ht,hmono 1 (f 1) (one_dvd _) ht,Or.inr ?_⟩
      rw [Nat.add_zero]
      apply card_le_card
      change (C / Nat.gcd C N).primeFactors ⊆ (f 1).primeFactors
      have h1 : g 1 = C / Nat.gcd C N := by simp [g]
      rw [← h1]
      exact fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        dvd_prod_of_mem (fun q : ℕ => q) hp, (hs.squarefree_of_dvd ht).ne_zero⟩
    | succ n ih =>
      obtain ⟨dx,df,ih⟩ := ih
      let x := f^[n+1] 1
      have dt : f x ∣ t := (hmono x t dx (dvd_refl t)).trans (dvd_of_eq hft)
      rw [Function.iterate_succ_apply']
      refine ⟨dt,hmono x (f x) df dt,?_⟩
      rcases ih with he|he
      · exact Or.inl (by rw [he,hft])
      by_cases eq : f x = x
      · exact Or.inl (eq.trans (fixed x dx eq))
      right
      have sy := hs.squarefree_of_dvd dt
      have sx := hs.squarefree_of_dvd dx
      rw [← Nat.add_assoc]
      apply lt_of_le_of_lt he
      apply Finset.card_lt_card
      refine ⟨Nat.primeFactors_mono df sy.ne_zero,fun hsub => eq ?_⟩
      exact (Nat.prod_primeFactors_of_squarefree sy).symm.trans
        ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) (Finset.Subset.antisymm hsub
          (Nat.primeFactors_mono df sy.ne_zero))).trans (Nat.prod_primeFactors_of_squarefree sx))
  obtain ⟨dx,_,he⟩ := iter a
  rcases he with he|he
  · exact he
  have hx := hs.squarefree_of_dvd dx
  have eq := Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono dx hs.ne_zero) (hk.trans he)
  exact (Nat.prod_primeFactors_of_squarefree hx).symm.trans
    ((congrArg (fun S : Finset ℕ => ∏ r ∈ S, r) eq).trans (Nat.prod_primeFactors_of_squarefree hs))

-- Adapted from @para1lel #276259. Extract exactly the primes other than 3 of exponent two.
set_option maxHeartbeats 750000 in
private lemma shape87 {m : ℕ} (hm : 0 < m) :
    ∃ h t : ℕ, 0 < h ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ m = h*t^2 ∧
      ∀ p ∈ h.primeFactors, p = 3 ∨ h.factorization p ≠ 2 := by
  let S := m.primeFactors.filter fun p => p ≠ 3 ∧ m.factorization p = 2
  have hd : (∏ p ∈ S, p)^2 ∣ m := by
    calc
      _ = ∏ p ∈ S, p ^ m.factorization p := by
        rw [← Finset.prod_pow]
        exact prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2]
      _ ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        prod_dvd_prod_of_subset S m.primeFactors (fun p => p ^ m.factorization p) (filter_subset _ _)
      _ = m := Nat.prod_factorization_pow_eq_self hm.ne'
  have ht := Nat.pos_of_dvd_of_pos hd hm
  obtain ⟨h,he⟩ := hd
  have hdm : h ∣ m := ⟨_, he.trans (mul_comm _ _)⟩
  have hh := Nat.pos_of_dvd_of_pos hdm hm
  have hp (p) (h : p ∈ S) := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hco : h.Coprime (∏ p ∈ S, p) := by
    refine Nat.Coprime.prod_right fun p hps => ?_
    apply Nat.Coprime.symm
    apply (hp p hps).coprime_iff_not_dvd.mpr
    intro hph
    have h3 : p^3 ∣ m := by
      rw [pow_succ, he]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun q => q) hps) 2) hph
    have hle := ((hp p hps).pow_dvd_iff_le_factorization hm.ne').mp h3
    rw [(mem_filter.mp hps).2.2] at hle
    exact (by decide : ¬ 3 ≤ (2 : ℕ)) hle
  refine ⟨h,_,hh,?_,?_,hco,he.trans (mul_comm _ _),?_⟩
  · exact squarefree_prod_of_pairwise_isCoprime (fun p u q v hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p u) (hp q v)).mpr hne))
      (fun p u => (hp p u).squarefree)
  · rw [← Nat.prime_three.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    exact fun p u => (Nat.coprime_primes Nat.prime_three (hp p u)).mpr (mem_filter.mp u).2.1.symm
  intro p ph
  obtain ⟨hpr,hph,_⟩ := Nat.mem_primeFactors.mp ph
  have hpt := hco.of_dvd_left hph
  refine or_iff_not_imp_left.mpr fun hne hf => ?_
  have hfm : m.factorization p = 2 := by
    rw [he, Nat.factorization_mul ht.ne' hh.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hpr.coprime_iff_not_dvd.mp (hpt.pow_right 2)),
      zero_add, hf]
  have hps : p ∈ S := mem_filter.mpr ⟨hpr.mem_primeFactors (hph.trans hdm) hm.ne',hne,hfm⟩
  exact hpr.coprime_iff_not_dvd.mp hpt (dvd_prod_of_mem (fun q => q) hps)


-- For the reduction of @baenregod (#134952), measure the 2-part of each prime-power sum.
set_option maxHeartbeats 750000 in
private lemma sigma_v2_87 {p e : ℕ} (hp : p.Prime) (ho : Odd p) :
    (sigma 1 (p ^ e)).factorization 2 =
      if Odd e then (p + 1).factorization 2 + (e + 1).factorization 2 - 1 else 0 := by
  split_ifs with he
  · have hg : sigma 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
      rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_lt.le]
    have ht := padicValNat.pow_two_sub_one hp.one_lt ho.not_two_dvd_nat (Nat.add_one_ne_zero e)
      (he.add_odd odd_one)
    rw [← hg, padicValNat.mul (sigma_pos 1 _ (pow_ne_zero e hp.ne_zero)).ne'
      (Nat.sub_ne_zero_of_lt hp.one_lt)] at ht
    simp only [Nat.factorization_def _ Nat.prime_two]
    omega
  · have hs : Odd (sigma 1 (p ^ e)) := by
      rw [sigma_one_apply_prime_pow hp, odd_sum_iff_odd_card_odd,
        filter_true_of_mem (fun _ _ => ho.pow), card_range]
      exact Nat.odd_add_one.mpr he
    exact Nat.factorization_eq_zero_of_not_dvd hs.not_two_dvd_nat

set_option maxHeartbeats 750000 in
private lemma odd_budget87 {m D a w : ℕ} (ho : Odd m) (hd : Odd D) (hw : Odd w)
    (he : D * sigma 1 m = 2 ^ a * w) :
    (∑ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)),
      ((p + 1).factorization 2 + (m.factorization p + 1).factorization 2 - 1)) = a := by
  have hv : (sigma 1 m).factorization 2 = a := by
    have h := congrArg (fun x : ℕ => x.factorization 2) he
    rw [Nat.factorization_mul hd.pos.ne' (sigma_pos 1 m ho.pos.ne').ne',
      Nat.factorization_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) hw.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hw.not_two_dvd_nat,
      Nat.factorization_eq_zero_of_not_dvd hd.not_two_dvd_nat, zero_add, add_zero] at h
    exact h
  have hprod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) :=
    IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma ho.pos.ne'
  rw [← hv, hprod, Nat.factorization_prod_apply, sum_filter]
  · refine sum_congr rfl (fun p hp => ?_)
    exact (sigma_v2_87 (Nat.prime_of_mem_primeFactors hp)
      (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))).symm
  · intro p hp
    exact (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'

set_option maxHeartbeats 750000 in
private lemma odd_count87 {m D a w : ℕ} (ho : Odd m) (hd : Odd D) (hw : Odd w)
    (he : D * sigma 1 m = 2 ^ a * w) :
    (m.primeFactors.filter (fun p => Odd (m.factorization p))).card ≤ a := by
  rw [← odd_budget87 ho hd hw he, card_eq_sum_ones]
  refine sum_le_sum (fun p hp => ?_)
  obtain ⟨hp, he'⟩ := mem_filter.mp hp
  have hpo := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.prime_two.factorization_pos_of_dvd (Nat.add_one_ne_zero p)
    (hpo.add_odd odd_one).two_dvd
  have h₂ := Nat.prime_two.factorization_pos_of_dvd (Nat.add_one_ne_zero (m.factorization p))
    (he'.add_odd odd_one).two_dvd
  omega

-- The divisor inequality and exclusion argument follow our A388012 work (#276346).
set_option maxHeartbeats 750000 in
private lemma sigma_mul_le87 (d c : ℕ) (hd : 0 < d) (hc : 0 < c) :
    sigma 1 d * c ≤ sigma 1 (d * c) := by
  rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
  have himg : ∑ x ∈ d.divisors.image (fun e => e * c), x = ∑ e ∈ d.divisors, e * c :=
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hc h)
  rw [← himg]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  exact Nat.mem_divisors.mpr
    ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors he) c, (Nat.mul_pos hd hc).ne'⟩

set_option maxHeartbeats 750000 in
private lemma exclude87 {k d : ℕ} (hk : 0 < k) (he : sigma 1 (3*k) = 8*k)
    (hd : d ∣ 3*k) (hb : 8*d < 3*sigma 1 d) : False := by
  have hpos : 0 < 3*k := by positivity
  have hdp := Nat.pos_of_dvd_of_pos hd hpos
  obtain ⟨c, hc⟩ := hd
  have hcp : 0 < c := Nat.pos_of_dvd_of_pos (Dvd.intro_left _ hc.symm) hpos
  have hle := sigma_mul_le87 d c hdp hcp
  rw [← hc, he] at hle
  have hlt := Nat.mul_lt_mul_of_pos_right hb hcp
  rw [mul_assoc, mul_assoc, ← hc] at hlt
  omega

-- Euler's even perfect number argument, as in Aaron Anderson's Mathlib Archive
-- (Wiedijk100Theorems/PerfectNumbers). Here only the obstruction at 11 is needed.
set_option maxHeartbeats 750000 in
private lemma perfect_not_eleven87 {k : ℕ} (hk : 0 < k) (he : sigma 1 k = 2*k)
    (h11 : 11 ∣ k) (hev : Even k) : False := by
  obtain ⟨a, n, hn, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at hev
    exact Nat.not_even_iff_odd.mpr hn hev
  have hp : 1 < (2 : ℕ)^a := one_lt_pow₀ (by decide) ha
  have hg : sigma 1 (2^a) + 1 = 2 * 2^a := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, ← pow_succ']
    simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (a+1)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hn.coprime_two_left.pow_left a),
    sigma_one_apply n, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← mul_assoc,
    ← hg, add_mul, one_mul, mul_add] at he
  have hs : sigma 1 (2^a) * (∑ x ∈ n.properDivisors, x) = n := by omega
  rcases Nat.sum_properDivisors_dvd (Dvd.intro_left _ hs) with ho | ho
  · have hprime := Nat.sum_properDivisors_eq_one_iff_prime.mp ho
    have hdiv : 11 ∣ n := ((show Nat.Coprime 11 2 by decide).pow_right a).dvd_of_dvd_mul_left h11
    have hn11 : n = 11 := (hprime.dvd_iff_eq (by decide)).mp hdiv
    rw [ho, mul_one] at hs
    by_cases h : a ≤ 2
    · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    · have hge := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ a)
      omega
  · rw [ho] at hs
    have hnpos := Nat.pos_of_dvd_of_pos (dvd_mul_left n (2^a)) hk
    exact (Nat.ne_of_gt (show 1 < sigma 1 (2^a) by omega))
      (Nat.eq_of_mul_eq_mul_right hnpos (hs.trans (one_mul n).symm))

-- Even branch of @baenregod's A347261 reduction (#134952).
set_option maxHeartbeats 750000 in
private lemma even87 {k : ℕ} (hk : 0 < k) (he : sigma 1 (3*k) = 8*k)
    (h11 : 11 ∣ k) (hev : Even k) :
    ∃ m : ℕ, 3*k = 2*m ∧ Odd m ∧ 9 ∣ m ∧ 11 ∣ m ∧ ¬5 ∣ m ∧ ¬7 ∣ m ∧
      9*sigma 1 m = 16*m := by
  have h3 : 3 ∣ k := by
    by_contra h
    have hc := Nat.prime_three.coprime_iff_not_dvd.mpr h
    have hs : sigma 1 3 = 4 := by rw [sigma_one_apply]; decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hs] at he
    exact perfect_not_eleven87 hk (by omega) h11 hev
  have h9 : 9 ∣ 3*k := Nat.mul_dvd_mul_left 3 h3
  have h99 := (show Nat.Coprime 9 11 by decide).mul_dvd_of_dvd_of_dvd h9
    (dvd_mul_of_dvd_right h11 _)
  have hs99 : sigma 1 (9*11) = 156 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 11),
      sigma_one_apply, sigma_one_apply]
    decide
  have exclude : ∀ d : ℕ, d ∣ 3*k → Nat.Coprime d (9*11) →
      8 * (d * (9*11)) < 3 * (sigma 1 d * 156) → False := by
    intro d hd hc hb
    apply exclude87 hk he (hc.mul_dvd_of_dvd_of_dvd hd h99)
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, hs99]
    exact hb
  obtain ⟨m, hm⟩ := dvd_mul_of_dvd_right (even_iff_two_dvd.mp hev) 3
  have extend : ∀ d : ℕ, d ∣ m → 2*d ∣ 3*k := by
    intro d hd
    rw [hm]
    exact Nat.mul_dvd_mul_left 2 hd
  have ho : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h
    exact exclude 4 (extend 2 h) (by decide) (by rw [sigma_one_apply]; decide)
  refine ⟨m, hm, ho, ?_, ?_, ?_, ?_, ?_⟩
  · apply (show Nat.Coprime 9 2 by decide).dvd_of_dvd_mul_left
    rwa [← hm]
  · apply (show Nat.Coprime 11 2 by decide).dvd_of_dvd_mul_left
    rw [← hm]
    exact dvd_mul_of_dvd_right h11 3
  · intro h5
    exact exclude 10 (extend 5 h5) (by decide) (by rw [sigma_one_apply]; decide)
  · intro h7
    exact exclude 14 (extend 7 h7) (by decide) (by rw [sigma_one_apply]; decide)
  · have hs : sigma 1 2 = 3 := by rw [sigma_one_apply]; decide
    rw [hm, isMultiplicative_sigma.map_mul_of_coprime ho.coprime_two_left, hs] at he
    clear * - he hm
    omega

set_option maxHeartbeats 750000 in
private lemma lengthGeom86 {n d p q : ℕ} (hd : d ∣ n)
    (hg : q ∣ ∑ i ∈ range d, p ^ i) : q ∣ ∑ i ∈ range n, p ^ i := by
  obtain ⟨k, rfl⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_of_dvd_right hg _)

-- Every odd prime factor of a geometric sum over a divisor of a local
-- length is forced into the solution.
set_option maxHeartbeats 750000 in
private lemma force87 {p q d m : ℕ} (hp : p.Prime) (hq : q.Prime) (h2 : ¬ q ∣ 16)
    (hm : 0 < m) (he : 9*sigma 1 m=16*m) (hd : 1<d) (hL : d ∣ m.factorization p + 1)
    (hg : q ∣ ∑ i ∈ range d, p^i) : q ∣ m := by
  have hpm : p ∈ m.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    intro hz
    rw [hz,zero_add] at hL
    have := Nat.le_of_dvd (by decide : 0<1) hL
    omega
  have hs : q ∣ sigma 1 m := by
    rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hm.ne']
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hpm)
    change q ∣ sigma 1 (p^m.factorization p)
    rw [sigma_one_apply_prime_pow hp]
    exact lengthGeom86 hL hg
  exact (hq.dvd_mul.mp (show q ∣ 16*m from he ▸ dvd_mul_of_dvd_right hs 9)).resolve_left h2

set_option maxHeartbeats 750000 in
private lemma sieve87 {m : ℕ} (hm : 0 < m) (he : 9*sigma 1 m=16*m) (h5 : ¬5 ∣ m) (h7 : ¬7 ∣ m) :
    (¬4 ∣ m.factorization 3+1) ∧ (¬6 ∣ m.factorization 3+1) ∧
    (¬3 ∣ m.factorization 11+1) ∧ (¬5 ∣ m.factorization 11+1) ∧
    (¬2 ∣ m.factorization 13+1) ∧ (3 ∣ m.factorization 3+1 → 13 ∣ m) := by
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  have h7p : Nat.Prime 7 := by decide
  refine ⟨fun hd => h5 (force87 Nat.prime_three Nat.prime_five (by decide) hm he (by decide : 1<4) hd (by decide)),
    fun hd => h7 (force87 Nat.prime_three h7p (by decide) hm he (by decide : 1<6) hd (by decide)),
    fun hd => h7 (force87 h11 h7p (by decide) hm he (by decide : 1<3) hd (by decide)),
    fun hd => h5 (force87 h11 Nat.prime_five (by decide) hm he (by decide : 1<5) hd (by decide)),
    fun hd => h7 (force87 h13 h7p (by decide) hm he (by decide : 1<2) hd (by decide)),
    fun hd => force87 Nat.prime_three h13 (by decide) hm he (by decide : 1<3) hd (by decide)⟩

set_option maxHeartbeats 750000 in
private lemma pack87 {m D a : ℕ} (ho : Odd m) (hd : Odd D) (h3 : 3 ∣ m)
    (h11 : 11 ∣ m) (he : D*sigma 1 m = 2^a*m) :
    ∃ h : ℕ, 0<h ∧ Odd h ∧ 3 ∣ h ∧ (∀ p ∈ h.primeFactors, p=3 ∨ h.factorization p≠2) ∧
    let C := D*sigma 1 h
    let N := 2^a*h
    let b := N.factorization 3 - C.factorization 3
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[b+1] 1
    let S := h.primeFactors.filter (fun p => Odd (h.factorization p))
    m=h*t^2 ∧ Squarefree t ∧ ¬3 ∣ t ∧ h.Coprime t ∧ (11 ∣ h ∨ (7 ∣ m ∧ 19 ∣ m)) ∧ S.card ≤ a ∧
    (∑ p ∈ S, ((p+1).factorization 2+(h.factorization p+1).factorization 2-1))=a ∧
    sigma 1 m ≤ (2^a*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) ∧
    C*sigma 1 (t^2)=N*t^2 := by
  obtain ⟨h,t,hh,ht,h3t,hct,rfl,hcore⟩ := shape87 ho.pos
  have hho := ho.of_dvd_nat (dvd_mul_right h (t^2))
  have hto := ho.of_dvd_nat (show t ∣ h*t^2 from dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _)
  have h3h := (Nat.prime_three.dvd_mul.mp h3).resolve_right (fun h => h3t (Nat.prime_three.dvd_of_dvd_pow h))
  let C := D*sigma 1 h
  let N := 2^a*h
  have hn : 0<N := by unfold N;positivity
  have hc : 0<C := Nat.mul_pos hd.pos (sigma_pos 1 h hh.ne')
  have hb : C*sigma 1 (t^2)=N*t^2 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hct.pow_right 2),← mul_assoc,← mul_assoc] at he
    exact he
  have htN : t.Coprime N := ((Nat.coprime_two_left.mpr hto).symm.pow_right a).mul_right hct.symm
  have hrec := recover_tail ht h3t hn hb (tail_budget ht h3t hc hn hb htN)
  have h11h : 11 ∣ h ∨ (7 ∣ h*t^2 ∧ 19 ∣ h*t^2) := by
    refine or_iff_not_imp_left.mpr fun hno => ?_
    have h11p := (by decide : Nat.Prime 11)
    have h11t := h11p.dvd_of_dvd_pow ((h11p.dvd_mul.mp h11).resolve_left hno)
    have h11mem := Nat.mem_primeFactors.mpr ⟨h11p,h11t,ht.ne_zero⟩
    have hphi := phi_product t.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree ht] at hphi
    have h133 : 133 ∣ 2^a*(h*t^2) := by
      rw [← mul_assoc,← hb,hphi]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p : ℕ => p^2+p+1) h11mem) _
    have h := ((show Nat.Coprime 133 2 by decide).pow_right a).dvd_of_dvd_mul_left h133
    exact ⟨(by decide : 7 ∣ 133).trans h,(by decide : 19 ∣ 133).trans h⟩
  have htodd : Odd (sigma 1 (t^2)) := by
    have hphi := phi_product t.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree ht] at hphi
    rw [hphi,← Nat.coprime_two_left,Nat.coprime_prod_right_iff]
    intro p hp
    have hpodd := hto.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact Nat.coprime_two_left.mpr (((show Odd (p^2) from hpodd.pow).add_odd hpodd).add_odd odd_one)
  have hhEq : (D*sigma 1 (t^2))*sigma 1 h=2^a*(h*t^2) := by
    rw [mul_right_comm D,← mul_assoc (2^a)]
    exact hb
  refine ⟨h,hh,hho,h3h,hcore,?_⟩
  dsimp only
  rw [hrec]
  exact ⟨rfl,ht,h3t,hct,h11h,odd_count87 hho (hd.mul htodd) ho hhEq,
    odd_budget87 hho (hd.mul htodd) ho hhEq,rational_bound ho (by positivity) hd.pos he,hb⟩

/- Odd k. -/
def H1 : Prop :=
  ∀ h : ℕ, 0<h → Odd h → 3 ∣ h → (∀ p ∈ h.primeFactors, p=3 ∨ h.factorization p≠2) →
    let C := 3*sigma 1 h
    let N := 8*h
    let b := N.factorization 3 - C.factorization 3
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[b+1] 1
    let m := h*t^2
    let S := h.primeFactors.filter (fun p => Odd (h.factorization p))
    Squarefree t → ¬3 ∣ t → h.Coprime t → S.card ≤ 3 →
    (∑ p ∈ S, ((p+1).factorization 2+(h.factorization p+1).factorization 2-1))=3 →
    sigma 1 m ≤ (8*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) →
    11 ∣ m → (11 ∣ h ∨ (7 ∣ m ∧ 19 ∣ m)) → C*sigma 1 (t^2) ≠ N*t^2

/- Even k. -/
def H2 : Prop :=
  ∀ h : ℕ, 0<h → Odd h → 3 ∣ h → (∀ p ∈ h.primeFactors, p=3 ∨ h.factorization p≠2) →
    let C := 9*sigma 1 h
    let N := 16*h
    let b := N.factorization 3 - C.factorization 3
    let t := (fun x : ℕ => ∏ p ∈ ((C*sigma 1 (x^2)) / Nat.gcd (C*sigma 1 (x^2)) N).primeFactors, p)^[b+1] 1
    let m := h*t^2
    let S := h.primeFactors.filter (fun p => Odd (h.factorization p))
    Squarefree t → ¬3 ∣ t → h.Coprime t → S.card ≤ 4 →
    (∑ p ∈ S, ((p+1).factorization 2+(h.factorization p+1).factorization 2-1))=4 →
    sigma 1 m ≤ (16*m.primeFactors.card+1)^(2^(m.primeFactors.card*2)) →
    9 ∣ m → 11 ∣ h → ¬5 ∣ m → ¬7 ∣ m →
    ¬4 ∣ m.factorization 3+1 → ¬6 ∣ m.factorization 3+1 →
    ¬3 ∣ m.factorization 11+1 → ¬5 ∣ m.factorization 11+1 →
    ¬2 ∣ m.factorization 13+1 → (3 ∣ m.factorization 3+1 → 13 ∣ m) →
    C*sigma 1 (t^2) ≠ N*t^2

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_oeis_a347261_R1.H2 := by
  intro h1 h2 k hk h11
  obtain ⟨hk,he⟩ := hk
  rcases Nat.even_or_odd k with hev|ho
  · obtain ⟨m,_,hm,h9,h11m,h5,h7,hs⟩ := even87 hk he h11 hev
    have h3 := (show 3 ∣ 9 by decide).trans h9
    obtain ⟨h,hh,hho,h3h,hcore,heq,ht,ht3,hcop,hd,hcard,hval,hmax,hb⟩ :=
      pack87 (a:=4) hm (by decide : Odd 9) h3 h11m hs
    obtain ⟨h4,h6,h113,h115,h132,h13⟩ := sieve87 hm.pos hs h5 h7
    have h11h := hd.resolve_right (fun hz => h7 hz.1)
    subst m
    exact h2 h hh hho h3h hcore ht ht3 hcop hcard hval hmax h9 h11h h5 h7 h4 h6 h113 h115 h132 h13 hb
  · have hs : 3*sigma 1 (3*k)=2^3*(3*k) := by omega
    have h11m : 11 ∣ 3*k := dvd_mul_of_dvd_right h11 _
    obtain ⟨h,hh,hho,h3h,hcore,heq,ht,ht3,hcop,hd,hcard,hval,hmax,hb⟩ :=
      pack87 ((by decide : Odd 3).mul ho) (by decide : Odd 3) (dvd_mul_right _ _) h11m hs
    rw [heq] at h11m hd hmax
    exact h1 h hh hho h3h hcore ht ht3 hcop hcard hval hmax h11m hd hb

end OMA.R_oeis_a347261_R1_H2_R1

