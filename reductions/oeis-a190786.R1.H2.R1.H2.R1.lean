import OMAReductions.R_oeis_a190786_R1_H2_R1

/-!
# Odd squares prime to three in A190786

Credit to @Air-crypto for the parent (#173367, merged via #175412).
We use the exceptional prime argument of @para1lel (#188939) and adapt
our support bounds and prime-power recovery (#271565, #271688).

For n = 2m-1, 2σ(n) = 3(n+1), approximate n/σ(n) by a product of
local ratios. The value 2/3 is impossible for this approximation. There
would be exactly one limiting ratio (p-1)/p by parity, but then the
prime p would have to divide 3. This gives effective finiteness at
each fixed number of distinct prime factors.

Remove the full power r^b of the exceptional prime from n, leaving t.
Put B=3t, D=B-2σ(t) and h=B-Dr. We have h(1+...+r^(b-1))=D+3 and
0<h<D. Thus B/D recovers r by integer division, and a second division
recovers r^b. The two remaining searches only range over t.

If every exponent is two, the primes left in t are 11 modulo 12.
We sieve them and their cyclotomic values and bound the Euler product
below 87360 by 117/100. Counting allowable residues in the tail and
telescoping the 43rd powers forces at least 2527547 primes in that tail.
-/
namespace OMA.R_oeis_a190786_R1_H2_R1_H2_R1
open Finset ArithmeticFunction

/-- Admit a weight whenever it is at most A times the running product.
The threshold at most squares at each admission. -/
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

private lemma mc_mul_error {x y a b e f : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hx : |x-a| ≤ e) (hb : |y-b| ≤ f) :
    |x*y-a*b| ≤ e+f := by
  calc
    |x*y-a*b| ≤ |x*y-a*y| + |a*y-a*b| := abs_sub_le _ _ _
    _ = |x-a| * y + a * |y-b| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hy, abs_of_nonneg ha]
    _ ≤ e+f := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy').trans hx)
      ((mul_le_of_le_one_left (abs_nonneg _) ha').trans hb)


/-- An exact or omitted block contributes an odd divisor of its prime power.
A limiting block contributes p-1 on top and p below. Two such limits force
four on top. With just one limit its prime survives in the denominator. -/
private lemma mark77 {p e x y X Y : ℕ} {s : Finset ℕ} (hp : p.Prime) (ho : Odd p)
    (hps : p ∉ s) (hs : ∀ q ∈ s, q.Prime)
    (h : (x ∣ p^e ∧ Odd x) ∨ (x=p-1 ∧ y=p))
    (hi : (Odd X ∧ (∀ q : ℕ, q.Prime → q ∣ X → q ∈ s)) ∨ 4 ∣ X ∨
      (2 ∣ X ∧ ∃ q ∈ s, q ∣ Y ∧ ¬q ∣ X)) :
    (Odd (x*X) ∧ (∀ q : ℕ, q.Prime → q ∣ x*X → q ∈ insert p s)) ∨ 4 ∣ x*X ∨
      (2 ∣ x*X ∧ ∃ q ∈ insert p s, q ∣ y*Y ∧ ¬q ∣ x*X) := by
  rcases h with ⟨hx,hxo⟩ | ⟨hpx,hpy⟩
  · have key (q : ℕ) (hq : q.Prime) (hd : q ∣ x) : q=p :=
      (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (hd.trans hx))
    rcases hi with ⟨h1,h2⟩|h4|⟨hX,q,hq,hd,hn⟩
    · left
      refine ⟨hxo.mul h1,fun q hq hd => ?_⟩
      rcases hq.dvd_mul.mp hd with hl|hr
      · exact mem_insert.mpr (.inl (key q hq hl))
      · exact mem_insert_of_mem (h2 q hq hr)
    · exact .inr (.inl (dvd_mul_of_dvd_right h4 _))
    · refine .inr (.inr ⟨dvd_mul_of_dvd_right hX _,q,mem_insert_of_mem hq,dvd_mul_of_dvd_right hd _,?_⟩)
      intro hh
      exact hps (key q (hs q hq) (((hs q hq).dvd_mul.mp hh).resolve_right hn) ▸ hq)
  · subst x y
    have he : 2 ∣ p-1 := by rw [Nat.odd_iff] at ho;omega
    rcases hi with ⟨_,h2⟩|h4|⟨hX,q,hq,hd,hn⟩
    · refine .inr (.inr ⟨dvd_mul_of_dvd_left he _,p,mem_insert_self _ _,dvd_mul_right _ _,?_⟩)
      intro hh
      rcases hp.dvd_mul.mp hh with hbad|hbad
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hbad;have := hp.pos;omega
      · exact hps (h2 p hp hbad)
    · exact .inr (.inl (dvd_mul_of_dvd_right h4 _))
    · exact .inr (.inl (Nat.mul_dvd_mul he hX))

private lemma local_approx {p e U : ℕ} (hp : p.Prime) (ho : Odd p)
    (hs : Odd (sigma 1 (p^e))) (hu : 0 < U) :
    ∃ x y : ℕ, 0 < y ∧ x ≤ y ∧ Odd y ∧ ((x ∣ p^e ∧ Odd x) ∨ (x=p-1 ∧ y=p)) ∧
      y ≤ (if p ≤ U then p else 1)*(if sigma 1 (p^e) ≤ U then sigma 1 (p^e) else 1) ∧
      |(x:ℚ)/y - ((p^e:ℕ):ℚ)/sigma 1 (p^e)| ≤ 1/(U:ℚ) := by
  have hp0 := hp.pos
  obtain ⟨hsp,ha,he⟩ := mc_block_ratio (i := e) hp
  split_ifs with h h' h''
  · refine ⟨p^e,_,hsp,ha,hs,.inl ⟨dvd_refl _,ho.pow⟩,Nat.le_mul_of_pos_left _ hp0,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨p-1,p,hp0,Nat.sub_le _ _,ho,.inr ⟨rfl,rfl⟩,by simp,?_⟩
    rw [abs_sub_comm,he,abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact_mod_cast (le_of_not_ge h').trans (Nat.le_mul_of_pos_left _ hp0)
  · refine ⟨p^e,_,hsp,ha,hs,.inl ⟨dvd_refl _,ho.pow⟩,by simp,?_⟩
    rw [sub_self,abs_zero]; positivity
  · refine ⟨1,1,Nat.one_pos,le_rfl,odd_one,.inl ⟨one_dvd _,odd_one⟩,by simp,?_⟩
    have hle : ((p^e:ℕ):ℚ)/sigma 1 (p^e) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    rw [Nat.cast_one,div_one,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdiff : (1:ℚ) - ((p-1:ℕ):ℚ)/p = 1/p := by
      rw [Nat.cast_sub hp0,Nat.cast_one];field_simp;ring
    have hn : (0:ℚ) ≤ 1/((p:ℚ)*sigma 1 (p^e)) := by positivity
    exact le_trans (by linarith only [he,hdiff,hn] : _ ≤ (1:ℚ)/p)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast le_of_not_ge h))

private lemma joint_approx {m U : ℕ} (hm : 0 < m) (ho : Odd m) (hs : Odd (sigma 1 m)) (h3 : ¬3 ∣ m)
    (hu : 0 < U) :
    ∃ X Y : ℕ, 0 < Y ∧ 3*X ≠ 2*Y ∧ Y ≤ ∏ p ∈ m.primeFactors,
      (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
      |(X:ℚ)/Y - (m:ℚ)/sigma 1 m| ≤ (m.primeFactors.card:ℚ)/U := by
  have hsprod : (∏ p ∈ m.primeFactors, sigma 1 (p^m.factorization p)) = sigma 1 m :=
    (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hm.ne').symm
  have hall (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) :
      let a := ∏ p ∈ s, p^m.factorization p
      let b := ∏ p ∈ s, sigma 1 (p^m.factorization p)
      ∃ X Y : ℕ, 0 < Y ∧ X ≤ Y ∧ Odd Y ∧
        ((Odd X ∧ (∀ q : ℕ, q.Prime → q ∣ X → q ∈ s)) ∨ 4 ∣ X ∨
          (2 ∣ X ∧ ∃ q ∈ s, q ∣ Y ∧ ¬q ∣ X)) ∧ Y ≤ ∏ p ∈ s,
        (if p ≤ U then p else 1)*(if sigma 1 (p^m.factorization p) ≤ U then sigma 1 (p^m.factorization p) else 1) ∧
        |(X:ℚ)/Y - (a:ℚ)/b| ≤ (s.card:ℚ)/U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,1,by simp;exact fun _ hq => hq.ne_one⟩
    | @insert p s hps ih =>
      have hp := hsub (mem_insert_self _ _)
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (sigma 1 (p^m.factorization p)) := by
        apply hs.of_dvd_nat
        rw [← hsprod]
        exact dvd_prod_of_mem (fun q => sigma 1 (q^m.factorization q)) hp
      obtain ⟨x,y,hy,hxy,hy',hx,hdy,he⟩ := local_approx hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hodd hu
      obtain ⟨X,Y,hY,hXY,hY',hX,hdY,hE⟩ := ih (fun q hq => hsub (mem_insert_of_mem hq))
      refine ⟨x*X,y*Y,Nat.mul_pos hy hY,Nat.mul_le_mul hxy hXY,hy'.mul hY',?_,?_,?_⟩
      · exact mark77 hp' (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hps
          (fun q hq => Nat.prime_of_mem_primeFactors (hsub (mem_insert_of_mem hq))) hx hX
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
  obtain ⟨X,Y,hy,_,hyo,hX,hd,he⟩ := h
  refine ⟨X,Y,hy,?_,hd,he⟩
  intro hh
  rcases hX with ⟨hodd,_⟩|h4|⟨_,q,hq,hdiv,hnot⟩
  · rw [Nat.odd_iff] at hodd;omega
  · rw [Nat.odd_iff] at hyo;omega
  · have hq' := Nat.prime_of_mem_primeFactors hq
    have hq3 := (hq'.dvd_mul.mp (show q ∣ 3*X by rw [hh];exact dvd_mul_of_dvd_right hdiv _)).resolve_right hnot
    have heq := (Nat.prime_dvd_prime_iff_eq hq' (by decide : Nat.Prime 3)).mp hq3
    exact h3 (heq ▸ Nat.dvd_of_mem_primeFactors hq)

private lemma separate_odd {X Y s m S U : ℕ} (hne : 3*X ≠ 2*Y)
    (hy : 0 < Y) (hu : 0 < U) (hs : U ≤ S) (he : 2*S=3*m+3)
    (herr : |(X:ℚ)/Y-(m:ℚ)/S| ≤ (s:ℚ)/U) (hden : (3*s+3)*Y < U) : False := by
  have hs' := hu.trans_le hs
  have he' : (2:ℚ)*S=3*m+3 := by exact_mod_cast he
  have hsmall : |(3:ℚ)*X-2*Y| < 1 := by
    rw [show (3:ℚ)*X-2*Y = ((3:ℚ)*((X:ℚ)/Y-(m:ℚ)/S)+ -(3/S))*Y by
      field_simp;linear_combination -Y*he', abs_mul, abs_of_pos (by exact_mod_cast hy : (0:ℚ)<Y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))
    rw [abs_mul,abs_of_pos (show (0:ℚ)<3 by positivity),abs_neg,abs_of_pos (by positivity : (0:ℚ)<3/S)]
    have hi : (3:ℚ)/S ≤ 3/U := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hs)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left herr (by positivity)) hi) (by positivity))
    rw [← mul_div_assoc,← add_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hden
  obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
  have h₁ : 3*X < 2*Y+1 := by exact_mod_cast (show (3:ℚ)*X < 2*Y+1 by linarith)
  have h₂ : 2*Y < 3*X+1 := by exact_mod_cast (show (2:ℚ)*Y < 3*X+1 by linarith)
  have heq : 3*X=2*Y := by omega
  exact hne heq

private lemma finite_support {m : ℕ} (h3 : ¬3 ∣ m) (hs : Odd (sigma 1 m)) (hm : 0 < m) (ho : Odd m)
    (he : 2*sigma 1 m=3*m+3) :
    m < (3*m.primeFactors.card+4)^(2^(m.primeFactors.card*2)) := by
  let A := 3*m.primeFactors.card+4
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold w A _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card = 2 by decide] at hmax
  have hu : 0 < U := lt_of_lt_of_le (by unfold A;positivity) hU
  obtain ⟨X,Y,hy,hyo,hd,herr⟩ := joint_approx hm ho hs h3 hu
  have hden : (3*m.primeFactors.card+3)*Y < U := by
    rw [mul_one,prod_product] at hprod
    simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
    apply lt_of_lt_of_le _ hprod
    rw [show A = 3*m.primeFactors.card+3+1 by unfold A;omega]
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hy)
    apply Nat.mul_le_mul_left
    apply hd.trans
    exact le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))
  apply lt_of_lt_of_le _ hmax
  by_contra! h
  have hms : m ≤ sigma 1 m := by
    rw [sigma_one_apply]
    exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)
  exact separate_odd hyo hy hu (h.trans hms) he herr hden

-- The square, divisor-sum and congruence lemmas below are adapted from @para1lel #188939.
private theorem square_of_even_support {n : ℕ} (hn : n ≠ 0) (h : ∀ p, Even (n.factorization p)) :
    ∃ r : ℕ, n = r ^ 2 := by
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc
    n = ∏ p ∈ n.factorization.support, p ^ n.factorization p := (Nat.prod_factorization_pow_eq_self hn).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul]
      obtain ⟨k,hk⟩ := h p
      congr 1; omega

private theorem sigma_square_three77 {m n : ℕ} (heq : 2*m=n+1) (hn : n ≠ 0)
    (h : ∀ p, Even (n.factorization p)) (hσ : sigma 1 n=3*m) :
    3 ∣ sigma 1 n ∧ ¬ 9 ∣ sigma 1 n := by
  obtain ⟨r,hr⟩ := square_of_even_support hn h
  have hres : r^2%3=0 ∨ r^2%3=1 := by
    rw [Nat.pow_mod]
    have ht := Nat.mod_lt r (by decide : 0<3)
    interval_cases r%3 <;> decide
  rw [hσ]
  constructor
  · exact dvd_mul_right _ _
  · rintro ⟨k,hk⟩
    omega

private theorem geom_sum_mul_eq_zero77 {R : Type*} [Semiring R] (a : R) (d : ℕ)
    (h : (∑ i ∈ Finset.range d, a ^ i) = 0) (k : ℕ) :
    (∑ i ∈ Finset.range (k * d), a ^ i) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      simp_rw [pow_add, ← Finset.mul_sum, h, mul_zero, add_zero]

private theorem three_dvd_geom_sum_iff77 (p e : ℕ) (he : Even e) :
    3 ∣ (∑ i ∈ Finset.range (e + 1), p ^ i) ↔ p % 3 = 1 ∧ 3 ∣ e + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp with hp | hp | hp
  · rw [← ZMod.natCast_mod p 3, hp]
    simp [Finset.sum_range_succ', zero_pow]
  · rw [← ZMod.natCast_mod p 3, hp]
    simpa [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (e + 1) 3)
  · have ha : (p : ZMod 3) = 2 := by rw [← ZMod.natCast_mod p 3, hp]; rfl
    rw [ha, hp]
    obtain ⟨k, rfl⟩ := he
    rw [← Nat.mul_two k, Finset.sum_range_succ]
    have hpair : (∑ i ∈ Finset.range 2, (2 : ZMod 3) ^ i) = 0 := by decide
    have hsquare : (2 : ZMod 3) ^ 2 = 1 := by decide
    have hlast : (2 : ZMod 3) ^ (k * 2) = 1 := by
      rw [Nat.mul_comm k 2, pow_mul, hsquare, one_pow]
    rw [geom_sum_mul_eq_zero77 2 2 hpair k, hlast]
    simp

private theorem nine_dvd_geom_sum77 (p e : ℕ) (hp : p % 3 = 1) (he : 9 ∣ e + 1) :
    9 ∣ (∑ i ∈ Finset.range (e + 1), p ^ i) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  obtain ⟨k, hk⟩ := he
  rw [hk, Nat.mul_comm 9 k]
  apply geom_sum_mul_eq_zero77
  have hmod : p % 9 % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 9), hp]
  have hp9 : p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by omega
  rw [← ZMod.natCast_mod p 9]
  rcases hp9 with h | h | h <;> rw [h] <;> decide

private theorem prod_dvd_three_not_dvd_nine77 {α : Type*} (s : Finset α) (f : α → ℕ)
    (h₃ : 3 ∣ ∏ x ∈ s, f x) (h₉ : ¬ 9 ∣ ∏ x ∈ s, f x) :
    (∃! x, x ∈ s ∧ 3 ∣ f x) ∧ (∀ x ∈ s, ¬ 9 ∣ f x) := by
  classical
  have hp : Prime (3 : ℕ) := Nat.prime_three.prime
  obtain ⟨x, hx, hfx⟩ := (hp.dvd_finsetProd_iff f).mp h₃
  refine ⟨⟨x, ⟨hx, hfx⟩, ?_⟩, ?_⟩
  · rintro y ⟨hy, hfy⟩
    by_contra hne
    have hy' : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hy⟩
    have hrest : 3 ∣ ∏ z ∈ s.erase x, f z :=
      hfy.trans (Finset.dvd_prod_of_mem f hy')
    apply h₉
    rw [← Finset.mul_prod_erase s f hx]
    exact mul_dvd_mul hfx hrest
  · intro y hy hfy
    exact h₉ (hfy.trans (Finset.dvd_prod_of_mem f hy))

private theorem sqmod477 (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0<4)
  interval_cases x%4 <;> decide

private theorem divisor_square_plus_one77 {r d : ℕ} (h : d ∣ r^2+1) : d%4 ≠ 3 := by
  have hneg : IsSquare (-1 : ZMod (r^2+1)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (x:=r) (y:=1) (by simp) (by simp)
  obtain ⟨a,b,hab⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd h hneg)
  rw [hab,Nat.add_mod]
  rcases sqmod477 a with ha|ha <;> rcases sqmod477 b with hb|hb <;> rw [ha,hb] <;> decide

private theorem exceptional_geom_mod_four77 {m r f : ℕ} (hm : Odd m) (hr : 2*m=r^2+1)
    (hf : f ∣ 3*m) (h3 : 3 ∣ f) : f%4=3 := by
  obtain ⟨d,rfl⟩ := h3
  have hd : d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hf
  have hodd := Odd.of_dvd_nat hm hd
  have hdiv : d ∣ r^2+1 := hr ▸ dvd_mul_of_dvd_right hd 2
  have hres := divisor_square_plus_one77 hdiv
  obtain ⟨a,ha⟩ := hodd
  omega

private theorem geom_mod477 (p e : ℕ) (hp : Odd p) (he : Even e) :
    (∑ i ∈ range (e+1), p^i) % 4 = if p%4=1 then (e+1)%4 else 1 := by
  obtain ⟨t,ht⟩ := he
  rw [ht]
  have hpair (t : ℕ) : (∑ i ∈ range (t+t+1), (p : ZMod 4)^i) =
      if p%4=1 then (↑(t+t+1) : ZMod 4) else 1 := by
    by_cases h : p%4=1
    · have h1 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4,h]; rfl
      simp [h,h1]
    · have h3 : p%4=3 := by obtain ⟨a,ha⟩ := hp; omega
      have hp' : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4,h3]; decide
      simp only [h,if_false,hp']
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show t+1+(t+1)+1=(t+t+1)+1+1 by omega, sum_range_succ, sum_range_succ, ih, pow_succ (-1 : ZMod 4) (t+t+1)]
        ring
  have hc : (↑(∑ i ∈ range (t+t+1), p^i) : ZMod 4) =
      ↑(if p%4=1 then t+t+1 else 1) := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow, hpair]
    split_ifs <;> simp
  have hv := congrArg ZMod.val hc
  simp only [ZMod.val_natCast] at hv
  split_ifs at hv ⊢ <;> exact hv

private theorem exceptional_exponents77 {p e : ℕ} (hp : Odd p) (he : Even e)
    (h : (∑ i ∈ range (e+1), p^i)%4=3) : p%4=1 ∧ e%4=2 := by
  rw [geom_mod477 p e hp he] at h
  split_ifs at h with h1 <;> omega

-- Adapted from @para1lel #188939. Keep the exceptional geometric factor to control
-- every divisor of each remaining factor when all exponents are two.
private lemma exceptional77 {n m : ℕ} (hm : Odd m) (hn : n ≠ 0) (hr : 2*m=n+1)
    (he : ∀ p, Even (n.factorization p)) (h3 : ¬ 3 ∣ n) (hs : sigma 1 n=3*m) :
    ∃ r ∈ n.primeFactors, r%12=1 ∧ 13 ≤ r ∧ n.factorization r%12=2 ∧
      ¬9 ∣ n.factorization r+1 ∧ ((∀ p ∈ n.primeFactors, n.factorization p=2) →
        ∀ p ∈ n.primeFactors.erase r, p.Prime ∧ p%12=11 ∧
          ∀ d : ℕ, d ∣ p^2+p+1 → d%4≠3) := by
  let f (p : ℕ) := ∑ i ∈ range (n.factorization p+1), p^i
  have prod : sigma 1 n = ∏ p ∈ n.primeFactors, f p := by
    simpa only [Nat.mul_one] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hn
  have hfdvd (p : ℕ) (hp : p ∈ n.primeFactors) : f p ∣ 3*m :=
    hs ▸ prod.symm ▸ dvd_prod_of_mem f hp
  obtain ⟨hthree,h9⟩ := sigma_square_three77 hr hn he hs
  rw [prod] at hthree h9
  obtain ⟨⟨r, ⟨hrp, hfr⟩, hu⟩, hall⟩ := prod_dvd_three_not_dvd_nine77 _ _ hthree h9
  obtain ⟨hr3,he3⟩ := (three_dvd_geom_sum_iff77 _ _ (he r)).mp hfr
  obtain ⟨a,ha⟩ := square_of_even_support hn he
  have h4 := exceptional_geom_mod_four77 hm (ha ▸ hr) (hfdvd r hrp) hfr
  have ho : Odd n := ⟨m-1,by omega⟩
  obtain ⟨hrprime,hrdvd,_⟩ := Nat.mem_primeFactors.mp hrp
  obtain ⟨hr4,he4⟩ := exceptional_exponents77 (Odd.of_dvd_nat ho hrdvd) (he r) h4
  have hr2 := hrprime.two_le
  refine ⟨r,hrp,by omega,by omega,by omega,fun h => hall r hrp (nine_dvd_geom_sum77 _ _ hr3 h),?_⟩
  intro htwo p hp
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hnot3 : ¬ 3 ∣ f p := fun h => hne (hu p ⟨hp,h⟩)
  have hmdiv : f p ∣ m :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3).symm.dvd_of_dvd_mul_left (hfdvd p hp)
  have hma : m ∣ a^2+1 := by rw [← ha, ← hr]; exact dvd_mul_left m 2
  have hd4 (d : ℕ) (hd : d ∣ f p) : d%4 ≠ 3 :=
    divisor_square_plus_one77 ((hd.trans hmdiv).trans hma)
  have hodd := Odd.of_dvd_nat ho hpd
  have h2 := htwo p hp
  have hp3 : p%3 ≠ 1 := fun h => hnot3 ((three_dvd_geom_sum_iff77 p _ (he p)).mpr
    ⟨h,by rw [h2]⟩)
  have hp0 : ¬ 3 ∣ p := fun h => h3 (h.trans hpd)
  have hp4 : p%4 ≠ 1 := by
    intro h
    apply hd4 _ (dvd_refl _)
    dsimp [f]
    rw [geom_mod477 p _ hodd (he p), if_pos h, h2]
  obtain ⟨k,hk⟩ := hodd
  refine ⟨hpp,by omega,?_⟩
  have hfp : f p = p^2+p+1 := by
    dsimp [f]
    rw [h2]
    norm_num [sum_range_succ]
    ring
  rw [← hfp]
  exact hd4

private lemma extract77 {n r : ℕ} (hn : n ≠ 0) (ho : Odd n)
    (he : ∀ p, Even (n.factorization p)) (hr : r ∈ n.primeFactors) :
    ∃ t : ℕ, 0 < t ∧ Odd t ∧ IsSquare t ∧ ¬ r ∣ t ∧
      t.Coprime (r^n.factorization r) ∧ n=t*r^n.factorization r ∧
      n.primeFactors.erase r=t.primeFactors ∧ n.primeFactors.card=t.primeFactors.card+1 := by
  let b := n.factorization r
  let t := ordCompl[r] n
  have hp := Nat.prime_of_mem_primeFactors hr
  have hne : b ≠ 0 := Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  have ht : 0 < t := Nat.ordCompl_pos r hn
  have hco : r.Coprime t := Nat.coprime_ordCompl hp hn
  have hnt : ¬r ∣ t := hp.coprime_iff_not_dvd.mp hco
  have hnt' : r ∉ t.primeFactors := fun h => hnt (Nat.dvd_of_mem_primeFactors h)
  have hntt : n=t*r^b := by rw [mul_comm];exact (Nat.ordProj_mul_ordCompl_eq_self n r).symm
  have hs : n.primeFactors=insert r t.primeFactors := by
    have eq := congrArg Nat.primeFactors hntt
    rw [Nat.primeFactors_mul ht.ne' (pow_ne_zero _ hp.ne_zero),Nat.primeFactors_pow r hne,
      hp.primeFactors,union_comm,singleton_union] at eq
    exact eq
  refine ⟨t,ht,ho.of_dvd_nat (Nat.ordCompl_dvd n r),?_,hnt,hco.symm.pow_right _,hntt,?_,?_⟩
  · obtain ⟨u,hu⟩ := square_of_even_support ht.ne' (fun p => by
      have h := he p
      have hh := congrArg (fun x : ℕ => x.factorization p) hntt
      change n.factorization p = (t*r^b).factorization p at hh
      rw [Nat.factorization_mul ht.ne' (pow_ne_zero _ hp.ne_zero),Finsupp.add_apply,
        Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hh
      rw [hh] at h
      have hmul : Even (b*r.factorization p) := (he r).mul_right _
      exact (Nat.even_add.mp h).mpr hmul)
    exact ⟨u,by rw [hu,pow_two]⟩
  · rw [hs,erase_insert hnt']
  · rw [hs,card_insert_of_notMem hnt']

/-- The identity works with any removed block. The quotient B/D identifies
its prime and a second division determines the entire prime power. -/
private lemma recover_block {A B r b : ℕ} (hr : 5 ≤ r) (hb : 2 ≤ b) (ha : 0 < A)
    (he : A*(∑ i ∈ range (b+1), r^i) = B*r^b+3) :
    let D := B-A
    let h := B-D*r
    1 < D ∧ 0 < h ∧ h < D ∧ B/D = r ∧ D+3 = h*(∑ i ∈ range b, r^i) ∧
    r^b = (D+3)/h*(r-1)+1 ∧ r^b < 4*B := by
  let T := ∑ i ∈ range b, r^i
  have hT : 1+r ≤ T := by
    have hw := sum_le_sum_of_subset (f := fun i => r^i) (range_mono hb)
    simpa [sum_range_succ,T] using hw
  have hg : T*(r-1)+1 = r^b := by
    simpa only [show r-1+1=r by omega] using geom_sum_mul_add (r-1) b
  have hg' : T*r+1 = r^b+T := by
    rw [Nat.mul_sub,mul_one] at hg
    have := Nat.mul_le_mul_left T (show 1 ≤ r by omega)
    omega
  rw [sum_range_succ] at he
  change A*(T+r^b) = _ at he
  have hAB : A < B := by
    by_contra! h
    have := Nat.mul_le_mul_right (r^b) h
    have h₁ := Nat.le_mul_of_pos_left T ha
    rw [mul_add] at he
    omega
  let D := B-A
  have eD : D+A=B := by unfold D;omega
  have eT : D*r*T+(D+3)=B*T := by
    nlinarith only [he,congrArg (D*·) hg',congrArg (·*r^b) eD,congrArg (·*T) eD]
  have hlt : D*r < B := by
    by_contra! h
    have := Nat.mul_le_mul_right T h
    omega
  let H := B-D*r
  have hH : H+D*r = B := by unfold H;omega
  have hx : D+3=H*T := by
    have h := congrArg (·*T) hH
    rw [add_mul] at h
    omega
  have hp : 0 < H := by omega
  have hsmall : H < D := by nlinarith only [hx,show 6 ≤ T by omega,hp]
  refine ⟨by omega,hp,hsmall,?_,hx,?_,?_⟩
  · exact Nat.div_eq_of_lt_le (by nlinarith only [hlt]) (by nlinarith only [hH,hsmall])
  · change r^b = (D+3)/H*(r-1)+1
    rw [hx, Nat.mul_div_cancel_left _ hp, hg]
  · have ht : T ≤ D+3 := hx.symm ▸ Nat.le_mul_of_pos_left T hp
    have hh := Nat.mul_le_mul_right r ht
    rw [add_mul] at hh
    have := Nat.le_mul_of_pos_left r (show 0 < D by omega)
    omega

private lemma tight77 {t D h r b : ℕ} (ht : Odd t)
    (hr : r%12=1) (hr13 : 13 ≤ r) (hb : 2 ≤ b) (hd : D+2*sigma 1 t=3*t)
    (hh : h+D*r=3*t) (hp : 0 < h) (he : D+3=h*(∑ i ∈ range b, r^i)) :
    2 ≤ h ∧ r^b < 2*t ∧ h*(∑ i ∈ range (b+1), r^i)=3*(t+r) := by
  have hcomp : h*(∑ i ∈ range (b+1), r^i)=3*(t+r) := by
    rw [sum_range_succ']
    simp only [pow_succ,← sum_mul,pow_zero]
    nlinarith only [hh,congrArg (·*r) he]
  have hD : Odd D := by rw [Nat.odd_iff] at ht ⊢;omega
  have hDr := hD.mul (show Odd r by rw [Nat.odd_iff];omega)
  have hh2 : 2 ≤ h := by rw [Nat.odd_iff] at hDr ht;omega
  have h1 : 2*r^b ≤ 3*(t+r) := by
    rw [← hcomp,sum_range_succ]
    exact Nat.mul_le_mul hh2 (Nat.le_add_left _ _)
  have h2 := Nat.pow_le_pow_right (show 0 < r by omega) hb
  have h3 : 13*r ≤ r^2 := by nlinarith
  exact ⟨hh2,by omega,hcomp⟩

private lemma abundance77 {n r : ℕ} (hn : n ≠ 0) (he : 2*sigma 1 n = 3*n+3)
    (hr : r ∈ n.primeFactors) (hr13 : 13 ≤ r) (hr2 : n.factorization r=2) :
    169*(∏ p ∈ n.primeFactors.erase r, (p-1)) ≤ 122*(∏ p ∈ n.primeFactors.erase r, p) := by
  let s := n.primeFactors.erase r
  let a := ∏ p ∈ s, p^n.factorization p
  let c := ∏ p ∈ s, sigma 1 (p^n.factorization p)
  have hA : r^2*a = n := by
    rw [← hr2]
    exact (mul_prod_erase _ (fun p => p^n.factorization p) hr).trans (Nat.prod_factorization_pow_eq_self hn)
  have hC : (r^2+r+1)*c = sigma 1 n := by
    have hh := mul_prod_erase _ (fun p => sigma 1 (p^n.factorization p)) hr
    rw [hr2,sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hr)] at hh
    have hsum : (∑ i ∈ range (2+1),r^i) = r^2+r+1 := by simp [sum_range_succ];ring
    rw [hsum] at hh
    exact hh.trans (isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn).symm
  have hpos : 0 < a := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at hA;omega
  have hσ : 169*a ≤ 122*c := by
    rw [← hC,← hA] at he
    have hl : 169*(r^2+r+1) ≤ 183*r^2 := by nlinarith [Nat.mul_le_mul_right (r-13) hr13]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*r^2 by positivity)
    nlinarith only [Nat.mul_le_mul_right c hl,he]
  have hp : c*(∏ p ∈ s, (p-1)) ≤ a*(∏ p ∈ s, p) := by
    unfold c a
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    have hpr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase h)
    rw [sigma_one_apply_prime_pow hpr,← pow_succ]
    have h := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel hpr.one_le] at h
    omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  change a*(169*(∏ p ∈ s, (p-1))) ≤ a*(122*(∏ p ∈ s, p))
  nlinarith only [hp,Nat.mul_le_mul_right (∏ p ∈ s, (p-1)) hσ]

-- Adapted from @para1lel (#271565). Enumerate the single progression 11 mod 12
-- and batch the trial divisions of p and p²+p+1 into two gcd computations.
private lemma smallTrial77 {S : Finset ℕ}
    (hf : ∀ p ∈ S, p.Prime ∧ p%12=11 ∧ ∀ d : ℕ, d ∣ p^2+p+1 → d%4≠3)
    (hs : ∀ p ∈ S, p < 87360) (ds es : List ℕ)
    (hds : ∀ d ∈ ds, d.Prime ∧ d ≤ 59)
    (hes : ∀ d ∈ es, d.Prime ∧ d%4 = 3)
    (hc : let l := ((List.range 7280).map (fun i => 12*i+11)).filter fun q : ℕ =>
            (q.gcd ds.prod == 1 || (q ≤ 59 && ds.contains q)) && (q^2+q+1).gcd es.prod == 1
          100*l.prod < 117*(l.map (fun q => q-1)).prod) :
    100 * (∏ p ∈ S, p) < 117 * (∏ p ∈ S, (p-1)) := by
  let l := ((List.range 7280).map (fun i => 12*i+11)).filter fun q : ℕ =>
    (q.gcd ds.prod == 1 || (q ≤ 59 && ds.contains q)) && (q^2+q+1).gcd es.prod == 1
  have hn : l.Nodup := by
    apply List.Nodup.filter
    apply List.nodup_range.map
    intro i j h
    change 12*i+11 = 12*j+11 at h
    omega
  have hsub : S ⊆ l.toFinset := by
    intro p hp
    obtain ⟨hprime, hr, hd⟩ := hf p hp
    have hlt := hs p hp
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    constructor
    · exact List.mem_map.mpr ⟨p/12, List.mem_range.mpr (by omega), by omega⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem,
        beq_iff_eq]
      constructor
      · by_cases h : p ∈ ds
        · exact Or.inr ⟨(hds p h).2, h⟩
        · left
          apply Nat.coprime_list_prod_right_iff.mpr
          intro d hmem
          apply hprime.coprime_iff_not_dvd.mpr
          intro hdiv
          have he := (Nat.prime_dvd_prime_iff_eq hprime (hds d hmem).1).mp hdiv
          exact h (he.symm ▸ hmem)
      · apply Nat.coprime_list_prod_right_iff.mpr
        intro d hmem
        obtain ⟨hdp, hd3⟩ := hes d hmem
        exact (hdp.coprime_iff_not_dvd.mpr fun h => hd d h hd3).symm
  have cert : 100 * (∏ p ∈ l.toFinset, p) < 117 * (∏ p ∈ l.toFinset, (p-1)) := by
    rw [List.prod_toFinset _ hn, List.prod_toFinset _ hn, List.map_id']
    exact hc
  have hle : (∏ p ∈ l.toFinset \ S, (p-1)) ≤ ∏ p ∈ l.toFinset \ S, p :=
    prod_le_prod' (fun _ _ => Nat.sub_le _ _)
  rw [← prod_sdiff hsub, ← prod_sdiff hsub, mul_left_comm 100, mul_left_comm 117] at cert
  exact Nat.lt_of_mul_lt_mul_left (cert.trans_le (Nat.mul_le_mul_right _ hle))

-- The sieve from @para1lel (#271565) here retains the trial primes themselves
-- and excludes divisors congruent to 3 mod 4 of the quadratic factor.
set_option maxRecDepth 24000 in
private lemma small77 {S : Finset ℕ}
    (hf : ∀ p ∈ S, p.Prime ∧ p%12=11 ∧ ∀ d : ℕ, d ∣ p^2+p+1 → d%4≠3)
    (hs : ∀ p ∈ S, p < 87360) :
    100 * (∏ p ∈ S, p) < 117 * (∏ p ∈ S, (p-1)) := by
  exact smallTrial77 hf hs
    [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
    [7,19,31,43,67,79,103,127,139,151]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Adapted from @para1lel #271565, tail_count. Instead of rounding up to
-- whole wheel periods, keep bounds in each progression coprime to the wheel.
private lemma tail_crt77 (T : Finset ℕ) {b q : ℕ} (hc : b.Coprime q)
    (r j : ℕ) (hj : j < q) : ∃ w : ℕ,
    ((T.filter (fun x => x ≡ r [MOD b])).filter (fun x => x % q = j)) =
      T.filter (fun x => x ≡ w [MOD b*q]) := by
  obtain ⟨w, hw, hw'⟩ := Nat.chineseRemainder hc r j
  refine ⟨w, ?_⟩
  ext x
  simp only [mem_filter, ← Nat.modEq_and_modEq_iff_modEq_mul hc, and_assoc]
  unfold Nat.ModEq at hw hw' ⊢
  rw [hw, hw', Nat.mod_eq_of_lt hj]

private lemma tail_start77 (p : ℕ) (hp : 87360 ≤ p) :
    ∀ b : ℕ, 0 < b → b.Coprime 12 → ∀ r : ℕ,
      (1/12 : ℚ) * (p + 1 - 87360) / b - 1 ≤
      (((((Ico 87360 (p+1)).filter (fun x => x%12=11)).filter
        (fun x => x ≡ r [MOD b])).card) : ℚ) ∧
      (((((Ico 87360 (p+1)).filter (fun x => x%12=11)).filter
        (fun x => x ≡ r [MOD b])).card) : ℚ) ≤
      (1/12 : ℚ) * (p + 1 - 87360) / b + 1 := by
  intro b hb hc r
  obtain ⟨w, hw⟩ := tail_crt77 (Ico 87360 (p+1)) hc r 11 (by decide)
  have he : (((Ico 87360 (p+1)).filter (fun x => x%12=11)).filter
      (fun x => x ≡ r [MOD b])) = (Ico 87360 (p+1)).filter (fun x => x ≡ w [MOD b*12]) := by
    rw [← hw, filter_filter, filter_filter]
    simp only [and_comm]
  rw [he]
  have h := Nat.Ico_filter_modEq_card 87360 (p+1) (show 0 < b*12 by omega) w
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_mono (div_le_div_of_nonneg_right
    (sub_le_sub (Nat.cast_le.mpr (Nat.le_succ_of_le hp)) le_rfl) (by positivity))))] at h
  have h' := congrArg (fun v : ℤ => (v : ℚ)) h
  push_cast at h'
  let y := ((p : ℚ) + 1 - w) / (b * 12)
  let z := ((87360 : ℚ) - w) / (b * 12)
  rw [h', show (1/12 : ℚ) * (p + 1 - 87360) / b = y - z by unfold y z; ring]
  exact ⟨by linarith only [Int.le_ceil y, Int.ceil_lt_add_one z],
    by linarith only [Int.le_ceil z, Int.ceil_lt_add_one y]⟩

-- The upper bound subtracts a lower bound on the excluded classes. For the
-- reverse estimate we may count exclusions in a larger set U, trading some
-- density for a smaller rounding error at each step.
private lemma tail_step77 {T U : Finset ℕ} {M m : ℕ} {N L R E F l u e f : ℚ}
    (hT : ∀ b : ℕ, 0 < b → b.Coprime M → ∀ r : ℕ,
      L*N/b-E ≤ ((T.filter (fun x => x ≡ r [MOD b])).card : ℚ) ∧
      ((T.filter (fun x => x ≡ r [MOD b])).card : ℚ) ≤ R*N/b+F)
    (hU : ∀ b : ℕ, 0 < b → b.Coprime m → ∀ r : ℕ,
      l*N/b-e ≤ ((U.filter (fun x => x ≡ r [MOD b])).card : ℚ) ∧
      ((U.filter (fun x => x ≡ r [MOD b])).card : ℚ) ≤ u*N/b+f)
    (hs : T ⊆ U) (hm : m ∣ M) (q : ℕ) (A : Finset ℕ) (k : ℕ)
    (hq : 0 < q) (hc : q.Coprime M) (ha : ∀ j ∈ A, j < q) (hk : A.card = k) :
    ∀ b : ℕ, 0 < b → b.Coprime (M*q) → ∀ r : ℕ,
      (L-k*u/q)*N/b-(E+k*f) ≤
        (((T.filter (fun x => x%q ∉ A)).filter (fun x => x ≡ r [MOD b])).card : ℚ) ∧
      (((T.filter (fun x => x%q ∉ A)).filter (fun x => x ≡ r [MOD b])).card : ℚ) ≤
        (R-k*L/q)*N/b+(F+k*E) := by
  intro b hb hbc r
  obtain ⟨hbM, hbq⟩ := Nat.coprime_mul_iff_right.mp hbc
  have hc' := hbM.mul_left hc
  let V := T.filter (fun x => x ≡ r [MOD b])
  have hbounds (j : ℕ) (hj : j ∈ A) :
      L*N/(b*q)-E ≤ ((V.filter (fun x => x%q=j)).card : ℚ) ∧
      ((V.filter (fun x => x%q=j)).card : ℚ) ≤ u*N/(b*q)+f := by
    obtain ⟨w, hw⟩ := tail_crt77 T hbq r j (ha j hj)
    unfold V
    rw [hw]
    have hle := card_le_card (filter_subset_filter (fun x => x ≡ w [MOD b*q]) hs)
    have h₁ := (hT (b*q) (by positivity) hc' w).1
    have h₂ := (hU (b*q) (by positivity) (hc'.of_dvd_right hm) w).2
    rw [Nat.cast_mul] at h₁ h₂
    exact ⟨h₁, (Nat.cast_le.mpr hle).trans h₂⟩
  have hlo := sum_le_sum (s := A) fun j hj => (hbounds j hj).1
  have hhi := sum_le_sum (s := A) fun j hj => (hbounds j hj).2
  have he : (∑ j ∈ A, ((V.filter (fun x => x%q=j)).card : ℚ)) +
      (((T.filter (fun x => x%q ∉ A)).filter (fun x => x ≡ r [MOD b])).card : ℚ) = V.card := by
    rw [← Nat.cast_sum, ← Nat.cast_add, sum_card_fiberwise_eq_card_filter V A (· % q)]
    have he' : ((T.filter (fun x => x%q ∉ A)).filter (fun x => x ≡ r [MOD b])) =
        V.filter (fun x => x%q ∉ A) := by
      unfold V
      rw [filter_filter, filter_filter]
      simp only [and_comm]
    rw [he', card_filter_add_card_filter_not]
  rw [sum_const, nsmul_eq_mul, hk] at hlo hhi
  obtain ⟨hmin, hmax⟩ := hT b hb hbM r
  constructor
  · rw [show (L-k*u/q)*N/b-(E+k*f) = L*N/b-E-k*(u*N/(b*q)+f) by ring]
    linarith only [he, hhi, hmin]
  · rw [show (R-k*L/q)*N/b+(F+k*E) = R*N/b+F-k*(L*N/(b*q)-E) by ring]
    linarith only [he, hlo, hmax]

private lemma tail77 {S : Finset ℕ}
    (hf : ∀ p ∈ S, p.Prime ∧ p%12=11 ∧ ∀ d : ℕ, d ∣ p^2+p+1 → d%4≠3)
    (hs : ∀ p ∈ S, 87360 ≤ p) {p : ℕ} (hp : p ∈ S) (hm : ∀ x ∈ S, x ≤ p) :
    76350+43*S.card ≤ p := by
  have h₀ := tail_start77 p (hs p hp)
  have h₁ := tail_step77 h₀ h₀ (Subset.refl _) (dvd_refl _) 7 {0,2,4} 3
    (by decide) (by decide) (by decide) (by decide)
  have h₂ := tail_step77 h₁ h₁ (Subset.refl _) (dvd_refl _) 5 {0} 1
    (by decide) (by decide) (by decide) (by decide)
  have h₃ := tail_step77 h₂ h₁ (filter_subset _ _) (by decide) 31 {0,5,25} 3
    (by decide) (by decide) (by decide) (by decide)
  have h₄ := tail_step77 h₃ h₁ (by intro x hx; exact (mem_filter.mp (mem_filter.mp hx).1).1)
    (by decide) 23 {0} 1 (by decide) (by decide) (by decide) (by decide)
  have h₅ := tail_step77 h₄ h₁ (by intro x hx; simp only [mem_filter] at hx ⊢; exact hx.1.1.1)
    (by decide) 19 {0,7,11} 3 (by decide) (by decide) (by decide) (by decide)
  have h₆ := tail_step77 h₅ h₂ (by intro x hx; simp only [mem_filter] at hx ⊢; exact hx.1.1.1)
    (by decide) 17 {0} 1 (by decide) (by decide) (by decide) (by decide)
  have h₇ := tail_step77 h₆ h₂ (by intro x hx; simp only [mem_filter] at hx ⊢; exact hx.1.1.1.1)
    (by decide) 13 {0} 1 (by decide) (by decide) (by decide) (by decide)
  have h₈ := tail_step77 h₇ h₂ (by intro x hx; simp only [mem_filter] at hx ⊢; exact hx.1.1.1.1.1)
    (by decide) 11 {0} 1 (by decide) (by decide) (by decide) (by decide)
  have bound := (h₈ 1 (by decide) (Nat.coprime_one_left _) 0).2
  have ht : (S.card : ℚ) ≤ _ := le_trans (b := _) ?_ bound
  · norm_num at ht
    have hl : (87360 : ℚ) ≤ p := by exact_mod_cast hs p hp
    exact_mod_cast (show (76350 : ℚ)+43*S.card ≤ p by linarith only [ht, hl])
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨hpr, hr, hd⟩ := hf x hx
    have hmin := hs x hx
    have hzero (d : ℕ) (h₁ : 2 ≤ d) (h₂ : d ≤ 31) : x%d ≠ 0 := by
      intro h
      have := hpr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
      omega
    have hbad (d j : ℕ) (hd' : d%4=3) (hj : d ∣ j^2+j+1) : x%d ≠ j := by
      intro h
      rw [← h] at hj
      have he := Nat.mod_modEq x d
      exact hd d (((((he.pow 2).add he).add_right 1).dvd_iff (dvd_refl d)).mp hj) hd'
    simp only [mem_filter, mem_Ico, mem_insert, mem_singleton, not_or]
    refine ⟨?_, Nat.modEq_one⟩
    repeat' apply And.intro
    all_goals first | exact hmin | exact Nat.lt_succ_of_le (hm x hx) | exact hr |
      exact hzero _ (by decide) (by decide) | exact hbad _ _ (by decide) (by decide)

/-- An integral version of Bernoulli's inequality, arranged to telescope. -/
private lemma local_step (n x p : ℕ) (hp : x+n ≤ p) :
    x*p^n ≤ (x+n)*(p-1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (x+n)*p ≤ (x+(n+1))*(p-1) := by
      rw [Nat.mul_sub,mul_one];exact Nat.le_sub_of_add_le (by nlinarith)
    rw [pow_succ,pow_succ,← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right p (ih (by omega)))
    rw [mul_right_comm,mul_comm ((p-1)^n),← mul_assoc (x+(n+1))]
    exact Nat.mul_le_mul_right _ hs

private lemma telescope (s : Finset ℕ)
    (hg : ∀ t ⊆ s, ∀ p ∈ t, (∀ x ∈ t, x ≤ p) → 76350+43*t.card ≤ p) :
    76350*(∏ p ∈ s, p)^43 ≤ (76350+43*s.card)*(∏ p ∈ s, (p-1))^43 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hn
    · simp [he]
    let p := s.max' hn
    have hp : p ∈ s := max'_mem _ hn
    have hmax := hg s (Subset.refl _) p hp (fun x hx => le_max' _ _ hx)
    have hprev := ih (s.erase p) (erase_ssubset hp)
      (fun t ht => hg t (Subset.trans ht (erase_subset _ _)))
    have hcard : 76350+43*s.card=76350+43*(s.erase p).card+43 := by
      rw [card_erase_of_mem hp];have := card_pos.mpr hn;omega
    rw [hcard] at hmax ⊢
    have hs := local_step 43 _ _ hmax
    rw [← mul_prod_erase _ _ hp,← mul_prod_erase _ (fun p => p-1) hp,mul_pow,mul_pow,
      mul_left_comm 76350]
    exact (Nat.mul_le_mul_left _ hprev).trans (by
      rw [← mul_assoc,mul_comm (p^43),← mul_assoc]; exact Nat.mul_le_mul_right _ hs)

private lemma combine77 {a b c d k : ℕ} (h : 169*(b*d) ≤ 122*(a*c))
    (ha : 100*a < 117*b) (hc : 76350*c^43 ≤ (76350+43*k)*d^43) (hd : 0 < d) :
    2527546 < k := by
  have hx : 16900*d ≤ 14274*c := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    nlinarith only [h, Nat.mul_le_mul_right c ha.le]
  have hl := Nat.pow_le_pow_left hx 43
  rw [mul_pow,mul_pow] at hl
  have hz : 76350*16900^43*d^43 ≤ 14274^43*(76350+43*k)*d^43 := by
    rw [mul_assoc,mul_assoc (14274^43)]
    apply le_trans (Nat.mul_le_mul_left _ hl)
    rw [mul_left_comm];exact Nat.mul_le_mul_left _ hc
  have := Nat.le_of_mul_le_mul_right hz (pow_pos hd 43)
  norm_num at this
  omega

private lemma many77 {S : Finset ℕ}
    (hf : ∀ p ∈ S, p.Prime ∧ p%12=11 ∧ ∀ d : ℕ, d ∣ p^2+p+1 → d%4≠3)
    (h : 169*(∏ p ∈ S, (p-1)) ≤ 122*(∏ p ∈ S, p))
    (hg : ∀ t ⊆ S, (∀ p ∈ t, 87360 ≤ p) → ∀ p ∈ t, (∀ x ∈ t, x ≤ p) → 76350+43*t.card ≤ p) :
    2527546 < (S.filter (fun p => 87360 ≤ p)).card := by
  let s := S.filter (fun p => 87360 ≤ p)
  let t := S \ s
  have hsub : s ⊆ S := filter_subset _ _
  have hl (p : ℕ) (hp : p ∈ s) := (mem_filter.mp hp).2
  have ha := small77 (S:=t) (fun p hp => hf p (mem_sdiff.mp hp).1) (by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    exact lt_of_not_ge fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))
  have hc := telescope s (fun u hu => hg u (Subset.trans hu hsub) (fun r hr => hl r (hu hr)))
  rw [← prod_sdiff hsub,← prod_sdiff hsub] at h
  exact combine77 h ha hc (prod_pos (fun p hp => Nat.sub_pos_of_lt (by have := hl p hp; omega)))

/-- Squarefree square root. Test a single quotient and remainder. -/
def H1 : Prop := ∀ t : ℕ, 0 < t → Odd t → IsSquare t → ¬3 ∣ t →
  let k := t.primeFactors.card+1
  let D := 3*t-2*sigma 1 t
  let r := 3*t/D
  let h := 3*t-D*r
  1 < D → 2 ≤ h → h < D → r.Prime → 13 ≤ r → r%12=1 → ¬r ∣ t →
  r^2 < 2*t → t*r^2 < (3*k+4)^(2^(k*2)) →
  (∀ p ∈ (t*r^2).primeFactors, (t*r^2).factorization p=2) →
  (∀ p ∈ t.primeFactors, p%12=11 ∧ ∀ d : ℕ, d ∣ p^2+p+1 → d%4≠3) →
  2527546 < (t.primeFactors.filter (fun p => 87360 ≤ p)).card → D+3 ≠ h*(1+r)

/-- At least one higher exponent. Test a single recovered power. -/
def H2 : Prop := ∀ t : ℕ, 0 < t → Odd t → IsSquare t → ¬3 ∣ t →
  let k := t.primeFactors.card+1
  let D := 3*t-2*sigma 1 t
  let r := 3*t/D
  let h := 3*t-D*r
  let V := (D+3)/h*(r-1)+1
  let b := Nat.log r V
  4 ≤ k → 1 < D → 2 ≤ h → h < D → h ∣ D+3 → r.Prime → 13 ≤ r → r%12=1 → ¬r ∣ t →
  V < 2*t → t*V < (3*k+4)^(2^(k*2)) → b%12=2 → ¬9 ∣ b+1 →
  (¬ ∀ p ∈ (t*V).primeFactors, (t*V).factorization p=2) → V ≠ r^b

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_oeis_a190786_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho
  dsimp only
  intro he hc h3 hs
  let n := 2*m-1
  have hn : 0 < n := by unfold n;omega
  have hno : Odd n := ⟨m-1,by unfold n;omega⟩
  have hnm : 2*m=n+1 := by unfold n;omega
  change sigma 1 n=3*m at hs
  change ¬ 3 ∣ n at h3
  change 4 ≤ n.primeFactors.card at hc
  have hσ : 2*sigma 1 n=3*n+3 := by omega
  obtain ⟨r,hr,hr12,hr13,hb12,hb9,hrest⟩ := exceptional77 ho hn.ne' hnm he h3 hs
  have hp := Nat.prime_of_mem_primeFactors hr
  obtain ⟨t,ht,hto,htsq,hnt,hco,hntt,her,hcard⟩ := extract77 hn.ne' hno he hr
  have ht3 : ¬3 ∣ t := fun h => h3 (h.trans (hntt.symm ▸ dvd_mul_right _ _))
  have hb : 2 ≤ n.factorization r := by omega
  have hbound := finite_support h3 (hs.symm ▸ (show Odd (3*m) from (by decide : Odd 3).mul ho)) hn hno hσ
  rw [hcard] at hbound
  have htpos : 0 < 2*sigma 1 t := by
    have hh : t ≤ sigma 1 t := by
      rw [sigma_one_apply]
      exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,ht.ne'⟩)
    omega
  have hblock : 2*sigma 1 t*(∑ i ∈ range (n.factorization r+1),r^i) = 3*t*r^n.factorization r+3 := by
    rw [mul_assoc,← sigma_one_apply_prime_pow hp,← isMultiplicative_sigma.map_mul_of_coprime hco,
      mul_assoc 3,← hntt,hσ]
  obtain ⟨hD,hh,hlt,hq,hdiv,hv,_⟩ := recover_block (by omega : 5 ≤ r) hb htpos hblock
  obtain ⟨hh2,hsize,_⟩ := tight77 hto hr12 hr13 hb (Nat.sub_add_cancel (by omega))
    (Nat.sub_add_cancel (Nat.lt_of_sub_pos hh).le) hh hdiv
  by_cases hall : ∀ p ∈ n.primeFactors, n.factorization p=2
  · have hf := hrest hall
    have ha := abundance77 hn.ne' hσ hr hr13 (hall r hr)
    rw [her] at hf ha
    have hmany := many77 hf ha (fun u hu hl _ hp hmax =>
      tail77 (fun q hq => hf q (hu hq)) hl hp hmax)
    rw [hall r hr] at hntt hdiv hsize
    have test := h1 t ht hto htsq ht3
    dsimp only at test
    rw [hq,← hntt] at test
    exact test hD hh2 hlt hp hr13 hr12 hnt hsize hbound hall (fun p h => (hf p h).2) hmany
      (by simpa [sum_range_succ] using hdiv)
  · have test := h2 t ht hto htsq ht3
    dsimp only at test
    rw [hq,← hv,Nat.log_pow hp.one_lt,← hntt] at test
    exact test (hcard ▸ hc) hD hh2 hlt ⟨_,hdiv⟩ hp hr13 hr12 hnt hsize hbound hb12 hb9 hall rfl

end OMA.R_oeis_a190786_R1_H2_R1_H2_R1

