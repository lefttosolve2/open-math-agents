import OMAReductions.R_oeis_a388012_R1

/-!
# A388012, a single power of three in the square root

Credit: @para1lel, following @DevinWatson (#112765) and Weiner (2000),
Theorem 3. The residue restrictions build on @magnusbjorklof (#216841)
and @Rob1Ham (odd_perfect_number, five_thirds_residue_primes). We use
@dk8827's cyclotomic lemma via LTS Wiki 19566 and adapt our #269578 and
#276023. No claims about unmerged reductions are assumed.

For s=3t the equation becomes 13σ(t²)=15t². Retain the full prime powers
of t whose exponents exceed one, with product h. Every missing prime that
is 2 modulo 3 is read off from σ(h²) by discarding 5 and primes already in h.
The product b of these primes satisfies 5b² ∣ σ(h²). At most one missing
prime is 1 modulo 3 because each costs one factor of 3. When present, this
prime is determined by division from w=hb.

Thus both open conditions are tests on powerful h alone. The valuation at
5 forces a fifth-cyclotomic source inside h. Reciprocal approximation gives
an explicit bound at fixed total support.
-/

namespace OMA.R_oeis_a388012_R1_H1_R1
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


/- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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

set_option maxHeartbeats 550000 in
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

-- The reduction to the ratio 15/13 follows @DevinWatson #112765 and Weiner (2000).
-- Adapted from the threshold and approximation argument of @para1lel #276023, #271943.
set_option maxHeartbeats 550000 in
private lemma size_force {a b x y k U : ℕ} (ha : Odd a) (he : 13*b = 15*a)
    (hy : 0 < y) (hd : y ∣ a*b) (hden : (15*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hb : 0 < b := by have := ha.pos; omega
  have hex : (a:ℚ)/b = 13/15 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), mul_comm]
    exact_mod_cast he.symm
  rw [hex] at hgap
  have hs : |(15:ℚ)*x-13*y| < 1 := by
    rw [show (15:ℚ)*x-13*y = ((x:ℚ)/y-13/15)*(15*y) by field_simp, abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<15*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast (show k*(15*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : 15*x < 13*y+1 := by exact_mod_cast (show (15:ℚ)*x<13*y+1 by linarith)
  have h₂ : 13*y < 15*x+1 := by exact_mod_cast (show (13:ℚ)*y<15*x+1 by linarith)
  have hxy : 13*y=15*x := by omega
  have hmatch : a*y=x*b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<13 by decide)
    rw [mul_left_comm 13 a,hxy,mul_left_comm 13 x,he]; ring
  have hx : Odd x := by
    have hd' := Nat.mul_dvd_mul_left 13 hd
    rw [hxy,mul_left_comm 13,he,mul_left_comm a] at hd'
    exact (ha.mul ha).of_dvd_nat ((Nat.mul_dvd_mul_iff_left (by decide : 0<15)).mp hd')
  exact (hord hx).2 hmatch ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < 15*k+1)).trans hden

set_option maxHeartbeats 550000 in
private lemma size_bound {t : ℕ} (ho : Odd t) (he : 13*sigma 1 (t^2)=15*t^2) :
    sigma 1 (t^2) ≤ (15*t.primeFactors.card+1)^(2^(t.primeFactors.card*2)) := by
  let m := t^2
  have hm : Odd m := ho.pow
  have hpw : m.primeFactors = t.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨hp,hp.dvd_of_dvd_pow hd,ho.pos.ne'⟩,
      fun ⟨hp,hd,_⟩ => ⟨hp,hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0)),hm.pos.ne'⟩⟩
  let w (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  have hw (i : ℕ × Bool) (hi : i ∈ m.primeFactors ×ˢ (univ : Finset Bool)) : 0 < w i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (15*m.primeFactors.card+1) _ hw 1 Nat.one_pos
  rw [mul_one,card_product,show (univ : Finset Bool).card=2 by decide,hpw] at hmax
  obtain ⟨x,y,hy,_,hd,hwy,hg,hord⟩ := super_product hm.pos hm
    (lt_of_lt_of_le (by positivity) hU)
  rw [mul_one,prod_product] at hprod
  simp only [Fintype.prod_bool,w,if_true,if_false,Bool.false_eq_true] at hprod
  apply le_trans _ hmax
  refine size_force hm he hy hd ?_ hg hord
  apply le_trans _ hprod
  exact Nat.mul_le_mul_left _ (hwy.trans (le_of_eq (prod_congr rfl (fun _ _ => mul_comm _ _))))

-- The split at 3 follows @DevinWatson's A388012 reduction (#112765).
-- The restrictions on small prime factors are in the spirit of Weiner (2000).
set_option maxHeartbeats 550000 in
private lemma exclude_t_factor {t d : ℕ} (ht : 0 < t)
    (he : 13 * sigma 1 (t ^ 2) = 15 * t ^ 2) (hd : d ∣ t)
    (hb : 15 * d ^ 2 < 13 * sigma 1 (d ^ 2)) : False := by
  have hdp := Nat.pos_of_dvd_of_pos hd ht
  obtain ⟨c, rfl⟩ := hd
  have hc := Nat.pos_of_dvd_of_pos (dvd_mul_left c d) ht
  have hle := OMA.R_oeis_a388012_R1.sigma_mul_le (d ^ 2) (c ^ 2)
    (by positivity) (by positivity)
  rw [mul_pow] at he
  apply lt_irrefl (15 * (d ^ 2 * c ^ 2))
  calc
    _ = 15 * d ^ 2 * c ^ 2 := (mul_assoc _ _ _).symm
    _ < 13 * sigma 1 (d ^ 2) * c ^ 2 := Nat.mul_lt_mul_of_pos_right hb (by positivity)
    _ = 13 * (sigma 1 (d ^ 2) * c ^ 2) := mul_assoc _ _ _
    _ ≤ 13 * sigma 1 (d ^ 2 * c ^ 2) := Nat.mul_le_mul_left _ hle
    _ = _ := he

set_option maxHeartbeats 550000 in
private lemma sigma_thirteen_sq : sigma 1 (13 ^ 2) = 183 := by
  rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
  decide

set_option maxHeartbeats 550000 in
private lemma extract_t {s : ℕ} (ho : Odd s) (h3 : 3 ∣ s) (h9 : ¬9 ∣ s)
    (h13 : 13 ∣ s) (h5 : ¬5 ∣ s) (hs : sigma 1 (5*s^2)=2*(5*s^2)) :
    ∃ t : ℕ, Odd t ∧ ¬3 ∣ t ∧ ¬5 ∣ t ∧ ¬7 ∣ t ∧ ¬11 ∣ t ∧ 13 ∣ t ∧
      13*sigma 1 (t^2)=15*t^2 := by
  have hc5 := Nat.Coprime.pow_right 2 (Nat.prime_five.coprime_iff_not_dvd.mpr h5)
  have hs5 : sigma 1 5 = 6 := by rw [sigma_one_apply]; decide
  rw [isMultiplicative_sigma.map_mul_of_coprime hc5, hs5] at hs
  obtain ⟨t, rfl⟩ := h3
  have hot := (Nat.odd_mul.mp ho).2
  have ht : 0 < t := by
    obtain ⟨k, hk⟩ := hot
    omega
  have ht3 : ¬3 ∣ t := by omega
  have ht5 : ¬5 ∣ t := fun h => h5 (dvd_mul_of_dvd_right h _)
  have ht13 := ((Nat.Prime.dvd_mul (by norm_num : Nat.Prime 13)).mp h13).resolve_left
    (by decide)
  have hc3 := Nat.Coprime.pow 2 2 (Nat.prime_three.coprime_iff_not_dvd.mpr ht3)
  have hs9 : sigma 1 (3 ^ 2) = 13 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc3, hs9,
    show (3 : ℕ) ^ 2 = 9 by decide] at hs
  have he : 13 * sigma 1 (t ^ 2) = 15 * t ^ 2 := by omega
  refine ⟨t, hot, ht3, ht5, ?_, ?_, ht13, he⟩
  · intro h7
    apply exclude_t_factor ht he h7
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    decide
  · intro h11
    have hd := (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd h11 ht13
    apply exclude_t_factor ht he hd
    have hc : Nat.Coprime (11 ^ 2) (13 ^ 2) := by decide
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc, sigma_thirteen_sq,
      sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    decide

set_option maxHeartbeats 550000 in
private lemma force61 {t : ℕ} (ht : 0<t) (h13 : 13∣t) (h169 : ¬169∣t)
    (he : 13*sigma 1 (t^2)=15*t^2) : 61 ∣ t := by
  obtain ⟨u, rfl⟩ := h13
  have hu : ¬13 ∣ u := by omega
  have hp13 : Nat.Prime 13 := by norm_num
  have hc := Nat.Coprime.pow 2 2 (hp13.coprime_iff_not_dvd.mpr hu)
  have hd : 61 ∣ 15 * (13 * u) ^ 2 := by
    rw [← he, mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc, sigma_thirteen_sq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide : 61 ∣ 183) _) _
  have hp61 : Nat.Prime 61 := by norm_num
  exact hp61.dvd_of_dvd_pow ((hp61.dvd_mul.mp hd).resolve_left (by decide))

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


set_option maxHeartbeats 550000 in
private lemma phi_product (S : Finset ℕ) (hs : ∀ q ∈ S, q.Prime) :
    sigma 1 ((∏ q ∈ S, q)^2) = ∏ q ∈ S, (q^2+q+1) := by
  rw [← Finset.prod_pow, isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (hs q hq)]
    simp [Finset.sum_range_succ]; ring
  · intro p hp q hq hpq
    exact (((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).pow_left 2).pow_right 2

set_option maxHeartbeats 550000 in
private lemma inert_coprime (B S : Finset ℕ) (hb : ∀ q ∈ B, q.Prime ∧ q%3 = 2) :
    ((∏ q ∈ B, q)^2).Coprime (∏ q ∈ S, (q^2+q+1)) := by
  apply Nat.Coprime.pow_left
  refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r _ => ?_
  obtain ⟨hprime, hres⟩ := hb q hq
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  have := cyclotomic_prime_mod_three hprime hd
  omega


set_option maxHeartbeats 550000 in
private lemma rad_split (s : ℕ) (hs : Odd s) :
    ∃ (h : ℕ) (B C : Finset ℕ), 0 < h ∧
      (∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) ∧
      (∀ q ∈ B, q.Prime ∧ q % 3 = 2) ∧
      (∀ q ∈ C, q.Prime ∧ q % 3 = 1) ∧ Disjoint B C ∧
      h.Coprime ((∏ q ∈ B, q) * (∏ q ∈ C, q)) ∧
      s = h * ((∏ q ∈ B, q) * (∏ q ∈ C, q)) := by
  let S := s.primeFactors.filter fun q => q ≠ 3 ∧ ¬ q ^ 2 ∣ s
  obtain ⟨h, he⟩ : (∏ q ∈ S, q) ∣ s :=
    (Finset.prod_dvd_prod_of_subset S s.primeFactors (fun q => q)
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd s)
  have hd : h ∣ s := ⟨_, he.trans (mul_comm _ _)⟩
  have hco : h.Coprime (∏ q ∈ S, q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    obtain ⟨hp, _, hn⟩ := Finset.mem_filter.mp hq
    apply Nat.Coprime.symm
    apply (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
    intro hqh
    apply hn
    rw [sq, he]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun p => p) hq) hqh
  let B := S.filter fun q => q % 3 = 2
  let C := S.filter fun q => ¬ q % 3 = 2
  have hprod : (∏ q ∈ B, q) * (∏ q ∈ C, q) = ∏ q ∈ S, q :=
    Finset.prod_filter_mul_prod_filter_not S (fun q => q % 3 = 2) (fun q => q)
  refine ⟨h, B, C, Nat.pos_of_dvd_of_pos hd hs.pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hp, hqh, _⟩ := Nat.mem_primeFactors.mp hq
    have hqt := hco.of_dvd_left hqh
    refine or_iff_not_imp_left.mpr fun hne => ?_
    apply (hqt.pow_left 2).dvd_of_dvd_mul_left
    rw [← he]
    by_contra hn
    have hqs : q ∈ S := Finset.mem_filter.mpr
      ⟨hp.mem_primeFactors (hqh.trans hd) hs.pos.ne', hne, hn⟩
    exact hp.coprime_iff_not_dvd.mp hqt (Finset.dvd_prod_of_mem (fun p => p) hqs)
  · intro q hq
    obtain ⟨hqS, hmod⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1, hmod⟩
  · intro q hq
    obtain ⟨hqS, hmod⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqs, hne, _⟩ := Finset.mem_filter.mp hqS
    have hp := Nat.prime_of_mem_primeFactors hqs
    have hn : q % 3 ≠ 0 := fun hz => hne
      ((Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp (Nat.dvd_of_mod_eq_zero hz)).symm
    exact ⟨hp, by omega⟩
  · exact Finset.disjoint_left.mpr fun _ hb hc =>
      (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hb).2
  · rw [hprod]
    exact hco
  · rw [hprod]
    exact he.trans (mul_comm _ _)

set_option maxHeartbeats 550000 in
private lemma inert_source {A p : ℕ} (B C : Finset ℕ) (hp : p.Prime) (hp2 : p%3=2)
    (hd : p ∣ 13*A*(∏ q ∈ B, (q^2+q+1))*(∏ q ∈ C, (q^2+q+1))) : p ∣ A := by
  have hc (S : Finset ℕ) : ¬p ∣ ∏ q ∈ S, (q^2+q+1) := by
    rw [← hp.coprime_iff_not_dvd,Nat.coprime_prod_right_iff]
    intro q _
    apply hp.coprime_iff_not_dvd.mpr
    intro hq
    have := cyclotomic_prime_mod_three hp hq
    omega
  have h : ¬p ∣ 13 := fun h => by
    have he := (show Nat.Prime 13 by decide).eq_one_or_self_of_dvd p h
    have := hp.two_le
    omega
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right (hc C))).resolve_right (hc B))).resolve_left h

set_option maxHeartbeats 550000 in
private lemma inert_exact {t h : ℕ} {B C : Finset ℕ} (hh : 0<h) (h5 : ¬5 ∣ t)
    (hb : ∀ q ∈ B, q.Prime ∧ q%3=2) (hc : ∀ q ∈ C, q.Prime ∧ q%3=1)
    (hco : h.Coprime ((∏ p ∈ B,p)*(∏ p ∈ C,p))) (hf : t=h*((∏ p ∈ B,p)*(∏ p ∈ C,p)))
    (he : 13*sigma 1 (h^2)*(∏ q ∈ B, (q^2+q+1))*(∏ q ∈ C, (q^2+q+1)) = 15*t^2) :
    5 ∣ sigma 1 (h^2) ∧
    B = (sigma 1 (h^2)).primeFactors.filter (fun p => p%3=2 ∧ p≠5 ∧ ¬p ∣ h) := by
  have hv : 0 < sigma 1 (h^2) := by
    rw [sigma_one_apply]
    exact lt_of_lt_of_le Nat.one_pos (single_le_sum (f:=fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_divisors.mpr (by positivity)))
  refine ⟨inert_source B C Nat.prime_five rfl (by rw [he];exact (by decide : 5 ∣ 15).trans (dvd_mul_right _ _)),?_⟩
  ext p
  rw [mem_filter,Nat.mem_primeFactors]
  constructor
  · intro hpb
    obtain ⟨hp,hp2⟩ := hb p hpb
    have hv' := (dvd_prod_of_mem (fun q => q) hpb).trans (dvd_mul_right _ (∏ q ∈ C,q))
    have hpt : p ∣ t := by rw [hf];exact hv'.trans (dvd_mul_left _ _)
    have hd : p ∣ 15*t^2 := (dvd_pow hpt two_ne_zero).trans (dvd_mul_left _ _)
    rw [← he] at hd
    exact ⟨⟨hp,inert_source B C hp hp2 hd,hv.ne'⟩,hp2,fun e => h5 (e ▸ hpt),
      hp.coprime_iff_not_dvd.mp (hco.symm.of_dvd_left hv')⟩
  rintro ⟨⟨hp,hpd,_⟩,hp2,hp5,hph⟩
  have h15 : ¬p ∣ 15 := by
    rw [show 15=3*5 by decide,hp.dvd_mul]
    rintro (h|h)
    · have := Nat.prime_three.eq_one_or_self_of_dvd _ h;omega
    · exact hp5 ((Nat.prime_five.eq_one_or_self_of_dvd _ h).resolve_left hp.ne_one)
  have hd : p ∣ 15*t^2 := by rw [← he];exact ((hpd.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hpt := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left h15)
  rw [hf] at hpt
  have hpc : ¬p ∣ ∏ q ∈ C,q := by
    intro hd'
    have hpm := Nat.mem_primeFactors.mpr ⟨hp,hd', (prod_pos fun q hq => (hc q hq).1.pos).ne'⟩
    rw [Nat.primeFactors_prod (fun q hq => (hc q hq).1)] at hpm
    have := (hc p hpm).2
    omega
  have hpb := (hp.dvd_mul.mp ((hp.dvd_mul.mp hpt).resolve_left hph)).resolve_right hpc
  have hpm := Nat.mem_primeFactors.mpr ⟨hp,hpb, (prod_pos fun q hq => (hb q hq).1.pos).ne'⟩
  rwa [Nat.primeFactors_prod (fun q hq => (hb q hq).1)] at hpm

set_option maxHeartbeats 550000 in
private lemma split_card {t A : ℕ} {C : Finset ℕ} (h3 : ¬3 ∣ t)
    (hc : ∀ q ∈ C, q.Prime ∧ q%3=1)
    (he : A*(∏ q ∈ C,(q^2+q+1)) = 15*t^2) : C.card ≤ 1 := by
  have hpow : 3^C.card ∣ ∏ q ∈ C, (q^2+q+1) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod,(hc q hq).2]
  have hd : 3^C.card ∣ 15*t^2 := by rw [← he];exact hpow.trans (dvd_mul_left _ _)
  have hv := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2).pow_left C.card
  by_contra! hh
  exact (by decide : ¬ 3^2 ∣ 15) ((pow_dvd_pow _ (by omega : 2≤C.card)).trans (hv.dvd_of_dvd_mul_right hd))

set_option maxHeartbeats 550000 in
private lemma recover_split {w p : ℕ} (hw : 0<w) (hp : p.Prime) (hco : w.Coprime p)
    (he : 13*sigma 1 ((w*p)^2)=15*(w*p)^2) :
    let A := 13*sigma 1 (w^2)
    let D := 15*w^2-A
    0<D ∧ p=A/D+1 ∧ (p+1)*(A%D)=D := by
  intro A D
  rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hco.pow_left 2).pow_right 2),
    sigma_one_apply_prime_pow hp,← mul_assoc,← mul_assoc] at he
  have h : A*(p^2+p+1)=15*w^2*p^2 := by
    simpa only [show ∑ i ∈ range (2+1), p^i = p^2+p+1 by simp [sum_range_succ];ring] using he
  have ha : 0<A := Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at h;have := hp.pos;exact (by positivity : 0<15*w^2*p^2).ne h)
  have hl : A<15*w^2 := by
    by_contra! hl
    nlinarith only [h,ha,Nat.mul_le_mul_right (p^2) hl,Nat.zero_le (A*p)]
  have hd : 0<D := Nat.sub_pos_of_lt hl
  have heq : D*p^2=A*(p+1) := by
    unfold D
    rw [Nat.sub_mul,← h,show A*(p^2+p+1)=A*(p+1)+A*p^2 by ring,Nat.add_sub_cancel]
  have hp1 : 0<p+1 := by omega
  have hpp := hp.two_le
  have h1 : D*p ≤ A+D := by
    apply Nat.le_of_mul_le_mul_right _ hp1
    nlinarith only [heq,hd]
  have h2 : A < D*p := by
    have ht : A*(p+1)<D*p*(p+1) := by nlinarith only [heq,Nat.mul_pos hd hp.pos]
    exact Nat.lt_of_mul_lt_mul_right ht
  have hq : A/D=p-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm,Nat.mul_sub,mul_one];omega
    · rw [Nat.sub_add_cancel (by omega : 1≤p),mul_comm];exact h2
  have hr := Nat.mod_add_div A D
  rw [hq,Nat.mul_sub,mul_one] at hr
  refine ⟨hd,by omega,?_⟩
  have hu : D ≤ D*p := Nat.le_mul_of_pos_right _ hp.pos
  have hr' : A%D+D*p=A+D := by omega
  nlinarith only [heq,hr',congrArg (fun n : ℕ => n*p) hr']

set_option maxHeartbeats 550000 in
private lemma decompose_blocks {t h : ℕ} {B C : Finset ℕ}
    (hb : ∀ q ∈ B, q.Prime ∧ q%3=2) (hc : ∀ q ∈ C, q.Prime ∧ q%3=1)
    (hco : h.Coprime ((∏ p ∈ B,p)*(∏ p ∈ C,p))) (hf : t=h*((∏ p ∈ B,p)*(∏ p ∈ C,p)))
    (he : 13*sigma 1 (t^2)=15*t^2) :
    (h*(∏ p ∈ B,p)).Coprime (∏ p ∈ C,p) ∧
    13*sigma 1 (h^2)*(∏ q ∈ B,(q^2+q+1))*(∏ q ∈ C,(q^2+q+1)) = 15*t^2 := by
  have hbc : (∏ q ∈ B, q).Coprime (∏ q ∈ C, q) := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => Nat.coprime_prod_right_iff.mpr fun r hr => ?_
    apply (Nat.coprime_primes (hb q hq).1 (hc r hr).1).mpr
    rintro rfl
    have := (hb q hq).2
    have := (hc q hr).2
    omega
  refine ⟨Nat.Coprime.mul_left (hco.of_dvd_right (dvd_mul_left _ _)) hbc,?_⟩
  rw [← he,hf,mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hco.pow_left 2).pow_right 2),
    mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hbc.pow_left 2).pow_right 2),
    phi_product B (fun q hq => (hb q hq).1),phi_product C (fun q hq => (hc q hq).1)]
  ring

set_option maxHeartbeats 550000 in
private lemma inert_square {t h : ℕ} {B C : Finset ℕ}
    (h5 : ¬5 ∣ t) (hb : ∀ q ∈ B, q.Prime ∧ q%3=2) (h5d : 5 ∣ sigma 1 (h^2))
    (hf : t=h*((∏ p ∈ B,p)*(∏ p ∈ C,p)))
    (he : 13*sigma 1 (h^2)*(∏ q ∈ B,(q^2+q+1))*(∏ q ∈ C,(q^2+q+1)) = 15*t^2) :
    5*(∏ q ∈ B,q)^2 ∣ sigma 1 (h^2) := by
  have hd : (∏ q ∈ B,q) ∣ t := by rw [hf];exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have hc := Nat.prime_five.coprime_iff_not_dvd.mpr (show ¬5 ∣ ∏ q ∈ B,q from fun h => h5 (h.trans hd))
  refine (hc.pow_right 2).mul_dvd_of_dvd_of_dvd h5d ?_
  have hc13 : (∏ q ∈ B,q).Coprime 13 := by
    refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
    apply (Nat.coprime_primes (hb q hq).1 (by decide : Nat.Prime 13)).mpr
    have := (hb q hq).2
    omega
  apply (hc13.pow_left 2).dvd_of_dvd_mul_left
  apply (inert_coprime B B hb).dvd_of_dvd_mul_right
  apply (inert_coprime B C hb).dvd_of_dvd_mul_right
  rw [he]
  exact (pow_dvd_pow_of_dvd hd 2).trans (dvd_mul_left _ _)



/- The cofactor equation comes from the A388012 reduction of @DevinWatson #112765
   and the abundancy setting of Weiner (2000). For the two residue primes, see
   @magnusbjorklof #216841 and @Rob1Ham five_thirds_residue_primes. Here we
   isolate the source in an arbitrary square and use Φ₅(p)/5 directly. -/

set_option maxHeartbeats 550000 in
private lemma five_square_product {h : ℕ} (hh : 0 < h) :
    sigma 1 (h^2) = ∏ p ∈ h.primeFactors, ∑ i ∈ range (2*h.factorization p+1), p^i := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hh.ne')]
  simp only [Nat.primeFactors_pow h (by decide : (2:ℕ) ≠ 0), Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, mul_one]

set_option maxHeartbeats 550000 in
private lemma five_high {h : ℕ} (hh : 0<h) (hd : 5 ∣ sigma 1 (h^2)) :
    ∃ p ∈ h.primeFactors, p%5=1 ∧ 5 ∣ 2*h.factorization p+1 := by
  rw [five_square_product hh] at hd
  obtain ⟨p, hp, hsum⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff _).mp hd
  let d := 2*h.factorization p+1
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hz : ∑ i ∈ range d, (p : ZMod 5)^i = 0 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hsum
  have hpow : (p : ZMod 5)^d = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  have hne : (p : ZMod 5) ≠ 0 := by
    intro he
    rw [he, zero_pow (show d ≠ 0 from Nat.succ_ne_zero _)] at hpow
    exact zero_ne_one hpow
  have hodd : Odd d := ⟨_, rfl⟩
  have hp1 : (p : ZMod 5) = 1 := by
    apply orderOf_eq_one_iff.mp
    exact Nat.eq_one_of_dvd_coprimes (hodd.coprime_two_right.pow_right 2)
      (orderOf_dvd_of_pow_eq_one hpow) (ZMod.orderOf_dvd_card_sub_one hne)
  refine ⟨p, hp, (ZMod.natCast_eq_natCast_iff p 1 5).mp ?_, (ZMod.natCast_eq_zero_iff d 5).mp ?_⟩
  · simpa only [Nat.cast_one] using hp1
  · simpa only [hp1, one_pow, sum_const, card_range, nsmul_one] using hz

-- At p = 1 + 5k the cofactor Φ₅(p)/5 is itself 1 modulo 5 and exceeds 1.
set_option maxHeartbeats 550000 in
private lemma five_primitive_factor {p : ℕ} (hp : 1 < p) (hr : p%5=1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ range 5, p^i) ∧ IsPrimitiveRoot (p : ZMod q) 5 := by
  let k := p / 5
  have hpk : p = 1 + 5*k := by simpa only [hr] using (Nat.mod_add_div p 5).symm
  let c := 2*k + 10*k^2 + 25*k^3 + 25*k^4
  have hsize : 1 < 1 + 5*c := by dsimp [c]; omega
  have hphi : (∑ i ∈ range 5, p^i) = 5 * (1 + 5*c) := by
    rw [hpk]
    simp only [sum_range_succ, sum_range_zero, c]
    ring
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hsize.ne'
  have hq5 : ¬ q ∣ 5 := by
    intro hd
    rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp hd] at hqc
    omega
  have hdiv : q ∣ ∑ i ∈ range 5, p^i := hphi.symm ▸ dvd_mul_of_dvd_right hqc 5
  refine ⟨q, hq, hdiv, ?_⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let : NeZero ((5 : ℕ) : ZMod q) := NeZero.of_not_dvd (ZMod q) hq5
  apply Polynomial.isRoot_cyclotomic_iff.mp
  rw [Polynomial.cyclotomic_prime]
  simpa only [Polynomial.IsRoot, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hdiv

set_option maxHeartbeats 550000 in
private lemma second_five {t p : ℕ} (ht : 0<t) (hp : p ∈ t.primeFactors) (hr : p%5=1)
    (hd : 5 ∣ 2*t.factorization p+1) (he : 13*sigma 1 (t^2)=15*t^2) :
    ∃ q ∈ t.primeFactors, q%5=1 ∧ q≠p ∧ q ∣ ∑ i ∈ range 5, p^i := by
  obtain ⟨q, hq, hdiv, hroot⟩ := five_primitive_factor (Nat.prime_of_mem_primeFactors hp).one_lt hr
  let : Fact (Nat.Prime q) := ⟨hq⟩
  have hnz := hroot.ne_zero (by decide)
  have hres : q%5=1 := by
    have := (hroot.pow_eq_one_iff_dvd (q-1)).mp (ZMod.pow_card_sub_one_eq_one hnz)
    have := hq.one_lt
    omega
  have hne : q ≠ p := by
    rintro rfl
    exact hnz (ZMod.natCast_self q)
  have hsum : q ∣ ∑ i ∈ range (2*t.factorization p+1), p^i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp only [Nat.cast_pow]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr (hroot.ne_one (by decide)))
    rw [geom_sum_mul, (hroot.pow_eq_one_iff_dvd _).mpr hd, sub_self]
  have hs : q ∣ sigma 1 (t^2) := by
    rw [five_square_product ht]
    exact hsum.trans (dvd_prod_of_mem _ hp)
  have hright : q ∣ 15*t^2 := he ▸ dvd_mul_of_dvd_right hs 13
  have hq15 : ¬ q ∣ 15 := by
    have hbig : 5 < q := by have := hq.one_lt; omega
    rw [show 15 = 3*5 by decide, hq.dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
      Nat.not_dvd_of_pos_of_lt (by decide) hbig⟩
  have hqt := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hright).resolve_left hq15)
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqt, ht.ne'⟩, hres, hne, hdiv⟩

set_option maxHeartbeats 550000 in
private lemma residue_source {t h y : ℕ} (ht : 0<t) (hh : 0<h) (hf : t=h*y)
    (hco : h.Coprime y) (h5 : 5 ∣ sigma 1 (h^2)) (he : 13*sigma 1 (t^2)=15*t^2) :
    ∃ p ∈ h.primeFactors, p%5=1 ∧ 5 ∣ 2*h.factorization p+1 ∧
      ∃ q ∈ t.primeFactors, q%5=1 ∧ q≠p ∧ q ∣ ∑ i ∈ range 5, p^i := by
  obtain ⟨p,hp,hr,hd⟩ := five_high hh h5
  have hpt := Nat.primeFactors_mono (show h ∣ t by rw [hf];exact dvd_mul_right _ _) ht.ne' hp
  have hyp := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hco.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  have hy : y≠0 := by intro hy;rw [hf,hy,mul_zero] at ht;omega
  have hp' : t.factorization p=h.factorization p := by
    rw [hf,Nat.factorization_mul hh.ne' hy,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hyp,add_zero]
  exact ⟨p,hp,hr,hd,second_five ht hpt hr (by rwa [hp']) he⟩

/- No simple prime is 1 modulo 3. -/
def H1 : Prop :=
  ∀ h : ℕ, 0<h → (∀ q ∈ h.primeFactors, q^2 ∣ h) →
    let B := (sigma 1 (h^2)).primeFactors.filter (fun q => q%3=2 ∧ q≠5 ∧ ¬q ∣ h)
    let b := ∏ q ∈ B,q
    let t := h*b
    5*b^2 ∣ sigma 1 (h^2) → Odd t → ¬3 ∣ t → ¬5 ∣ t → ¬7 ∣ t → ¬11 ∣ t →
    13 ∣ t → (¬169 ∣ t → 61 ∣ t) →
    sigma 1 (t^2) ≤ (15*t.primeFactors.card+1)^(2^(t.primeFactors.card*2)) →
    ∀ p ∈ h.primeFactors, p%5=1 → 5 ∣ 2*h.factorization p+1 →
    ∀ q ∈ t.primeFactors, q%5=1 → q≠p → q ∣ ∑ i ∈ range 5,p^i →
    13*sigma 1 (t^2) ≠ 15*t^2

/- Exactly one simple prime is 1 modulo 3. -/
def H2 : Prop :=
  ∀ h : ℕ, 0<h → (∀ q ∈ h.primeFactors, q^2 ∣ h) →
    let B := (sigma 1 (h^2)).primeFactors.filter (fun q => q%3=2 ∧ q≠5 ∧ ¬q ∣ h)
    let b := ∏ q ∈ B,q
    let w := h*b
    let A := 13*sigma 1 (w^2)
    let D := 15*w^2-A
    let r := A/D+1
    let t := w*r
    0<D → r.Prime → r%3=1 → (r+1)*(A%D)=D →
    5*b^2 ∣ sigma 1 (h^2) → Odd t → ¬3 ∣ t → ¬5 ∣ t → ¬7 ∣ t → ¬11 ∣ t →
    13 ∣ t → (¬169 ∣ t → 61 ∣ t) →
    sigma 1 (t^2) ≤ (15*t.primeFactors.card+1)^(2^(t.primeFactors.card*2)) →
    ∀ p ∈ h.primeFactors, p%5=1 → 5 ∣ 2*h.factorization p+1 →
    ∀ q ∈ t.primeFactors, q%5=1 → q≠p → q ∣ ∑ i ∈ range 5,p^i →
    13*sigma 1 (t^2) ≠ 15*t^2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a388012_R1.H1 := by
  intro h1 h2 s ho h3 h9 h13 h5 he
  obtain ⟨t,hto,ht3,ht5,ht7,ht11,ht13,ht⟩ := extract_t ho h3 h9 h13 h5 he
  have ht0 := hto.pos
  have h61 := fun h => force61 ht0 ht13 h ht
  have hsize := size_bound hto ht
  obtain ⟨h,B,C,hh,hhp,hb,hc,_,hco,hf⟩ := rad_split t hto
  have hpow (q) (hq : q ∈ h.primeFactors) : q^2 ∣ h := by
    refine (hhp q hq).resolve_left fun heq => ht3 ?_
    have hqh := Nat.dvd_of_mem_primeFactors hq
    rw [hf,← heq]
    exact hqh.trans (dvd_mul_right _ _)
  obtain ⟨hBC,heq⟩ := decompose_blocks hb hc hco hf ht
  obtain ⟨h5d,hB⟩ := inert_exact hh ht5 hb hc hco hf heq
  have hsq := inert_square ht5 hb h5d hf heq
  obtain ⟨p,hp,hpr,hpd,q,hqt,hqr,hneq,hqd⟩ := residue_source ht0 hh hf hco h5d ht
  have hcard := split_card ht3 hc heq
  rw [← mul_assoc] at hf
  have hbound := h1 h hh hpow
  have hplus := h2 h hh hpow
  dsimp only at hbound hplus
  rw [← hB] at hbound hplus
  rcases eq_or_lt_of_le hcard with h|h
  · obtain ⟨r,rfl⟩ := card_eq_one.mp h
    obtain ⟨hr,hr1⟩ := hc r (mem_singleton_self _)
    rw [prod_singleton] at hf hBC
    have hw : 0 < _ := Nat.mul_pos hh (prod_pos (s:=B) (f:=fun x => x) fun x hx => (hb x hx).1.pos)
    subst t
    obtain ⟨hD,hr',hm⟩ := recover_split hw hr hBC ht
    rw [← hr'] at hplus
    exact hplus hD hr hr1 hm hsq hto ht3 ht5 ht7 ht11 ht13 h61 hsize p hp hpr hpd q hqt hqr hneq hqd ht
  · rw [card_eq_zero.mp (show C.card=0 by omega),prod_empty,mul_one] at hf
    subst t
    exact hbound hsq hto ht3 ht5 ht7 ht11 ht13 h61 hsize p hp hpr hpd q hqt hqr hneq hqd ht

end OMA.R_oeis_a388012_R1_H1_R1

