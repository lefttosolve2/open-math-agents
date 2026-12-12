import OMAReductions.R_oeis_a061652_R1

/-!
# Odd superperfect multiples of three

Credit: @para1lel. Parent by @Value-DD (#131112). For background see Tomohiro
Yamada, doi:10.5802/jtnb.1121. Shubham Barmase and Gemini 4 Neon's
shu195/odd-superperfect-3nmid-bound treats the complementary coprimality branch.
Our adaptive product argument extends our bounds for almost-perfect squares
(#271453 and #271565) to two coupled factorizations.

Write M=σ(n), σ(M)=2n. Approximate n/M and M/(2n) simultaneously, using
an exact local fraction, its limit, or one, according to the prime and the
block sum. If the resulting fraction equals 1/2, its numerator is odd since
its denominator divides 2(nM)². This excludes every limiting fraction. The
remaining errors are one-sided, so all blocks must be exact. Otherwise integer
separation contradicts the error bound. This bounds nM at fixed total support
without any coprimality assumption on n and M.

Write n=3^a t with 3 coprime to t. Each block of σ(M) dominates the cube
of its 3-part, with one possible exception at the Euler prime q. There we
pair consecutive terms, costing at most (q+1)², and prove q divides σ(t)
whenever the exception occurs. Thus both remaining tests are finite for fixed
t as well as for fixed total support. The uniform exclusions remain open.
-/
namespace OMA.R_oeis_a061652_R1_H1_R1
open Finset ArithmeticFunction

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


/-- Odd approximate numerator means that no limiting factor (p−1)/p was
used. The only remaining errors then all have the same sign. -/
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

set_option maxHeartbeats 550000 in
private lemma super_force {a b x y k U : ℕ} (ha : 0 < a) (ho : Odd a) (he : b=2*a)
    (hy : 0 < y) (hd : y ∣ a*b) (hden : (2*k+1)*y ≤ U)
    (hgap : |(x:ℚ)/y - (a:ℚ)/b| ≤ (k:ℚ)/U)
    (hord : Odd x → a*y ≤ x*b ∧ (a*y=x*b → y=b)) : b ≤ U := by
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hden
  have hex : (a:ℚ)/b = 1/2 := by rw [he];push_cast;field_simp
  rw [hex] at hgap
  have hs : |2*(x:ℚ)-y| < 1 := by
    rw [show 2*(x:ℚ)-y=((x:ℚ)/y-1/2)*(2*y) by field_simp,abs_mul,
      abs_of_pos (by positivity : (0:ℚ)<2*y)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hgap (by positivity))
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast (show k*(2*y)<U by nlinarith only [hden,hy])
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : 2*x < y+1 := by exact_mod_cast (show 2*(x:ℚ)<y+1 by linarith)
  have h₂ : y < 2*x+1 := by exact_mod_cast (show (y:ℚ)<2*x+1 by linarith)
  have hxy : y=2*x := by omega
  have hx : Odd x := by
    rw [he,hxy,mul_left_comm a] at hd
    exact (ho.mul ho).of_dvd_nat ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd)
  have hyb := (hord hx).2 (by rw [he,hxy];ring)
  exact hyb ▸ (Nat.le_mul_of_pos_left y (by omega : 0 < 2*k+1)).trans hden

private lemma both_bounds {n M U : ℕ} (hn : Odd n) (hM : Odd M)
    (hs : sigma 1 n=M) (ht : sigma 1 M=2*n)
    (hu : 0 < U)
    (hbound : (2*(n.primeFactors.card+M.primeFactors.card)+1)*
      ((∏ p ∈ n.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^n.factorization p) ≤ U then sigma 1 (p^n.factorization p) else 1))*
       (∏ p ∈ M.primeFactors, (if p ≤ U then p else 1)*(if sigma 1 (p^M.factorization p) ≤ U then sigma 1 (p^M.factorization p) else 1))) ≤ U) :
    2*(n*M) ≤ U := by
  have hn0 := hn.pos
  have hM0 := hM.pos
  have sn : 0 < sigma 1 n := by omega
  have sM : 0 < sigma 1 M := by omega
  have hle : n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    exact single_le_sum (f:=fun i => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hn0.ne'⟩)
  obtain ⟨x,y,hy,_,hdy,hwy,hg,hord⟩ := super_product hn0 hn hu
  obtain ⟨X,Y,hY,hXY,hdY,hwY,hG,hOrd⟩ := super_product hM0 hM hu
  have he : sigma 1 n*sigma 1 M=2*(n*M) := by rw [hs,ht];ring
  rw [← he]
  refine super_force (Nat.mul_pos hn0 hM0) (hn.mul hM) he (Nat.mul_pos hy hY) ?_
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hwy hwY)).trans hbound) ?_
    (merge_order hn0 hM0 hy hY hord hOrd)
  · rw [mul_mul_mul_comm n M];exact mul_dvd_mul hdy hdY
  · simp only [Nat.cast_mul,mul_div_mul_comm,Nat.cast_add,add_div]
    exact mc_mul_error (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hle))
      (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hXY)) hg hG

private lemma joint_size {n M : ℕ} (hn : Odd n) (hM : Odd M)
    (hs : sigma 1 n=M) (ht : sigma 1 M=2*n) :
    let k := n.primeFactors.card+M.primeFactors.card
    2*(n*M) ≤ (2*k+1)^(2^(k*2)) := by
  let k := n.primeFactors.card+M.primeFactors.card
  let w (m : ℕ) (i : ℕ × Bool) := if i.2 then sigma 1 (i.1^m.factorization i.1) else i.1
  let s (m : ℕ) := m.primeFactors ×ˢ (univ : Finset Bool)
  have hw (m : ℕ) (i : ℕ × Bool) (hi : i ∈ s m) : 0 < w m i := by
    have hp := Nat.prime_of_mem_primeFactors (mem_product.mp hi).1
    unfold w
    split
    · exact (mc_block_ratio hp).1
    · exact hp.pos
  have hw' (i) (hi : i ∈ (s n).disjSum (s M)) : 0 < Sum.elim (w n) (w M) i := by
    cases i with
    | inl i => exact hw n i (by simpa using hi)
    | inr i => exact hw M i (by simpa using hi)
  obtain ⟨U,hU,hmax,hprod⟩ := product_threshold _ (2*k+1) _ hw' 1 Nat.one_pos
  rw [mul_one,card_disjSum] at hmax
  simp only [s,card_product,show (univ : Finset Bool).card = 2 by decide,← add_mul] at hmax
  refine le_trans (both_bounds hn hM hs ht (lt_of_lt_of_le (by positivity) hU) ?_) hmax
  rw [mul_one,prod_disjSum] at hprod
  simp only [s,prod_product,Fintype.prod_bool,Sum.elim_inl,Sum.elim_inr,w,if_true,if_false,
    Bool.false_eq_true] at hprod
  simpa only [k,mul_comm (if sigma 1 _ ≤ U then sigma 1 _ else 1)] using hprod

private lemma three_geom_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ i ∈ range (n.factorization p + 1), p ^ i) ∣ sigma 1 n := by
  rw [sigma_one_apply, Nat.sum_divisors hn]
  exact dvd_prod_of_mem (fun q => ∑ i ∈ range (n.factorization q + 1), q ^ i) hp

private lemma three_sq_dvd {n p : ℕ} (hn : n ≠ 0) (hs : ¬ 4 ∣ sigma 1 n)
    (hp : p.Prime) (h4 : 4 ∣ p + 1) (hd : p ∣ n) : p ^ 2 ∣ n := by
  rw [hp.pow_dvd_iff_le_factorization hn]
  by_contra! h
  have hpos := hp.factorization_pos_of_dvd hn hd
  have he : n.factorization p = 1 := by omega
  have hsum := three_geom_dvd hn (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)
  rw [he] at hsum
  apply hs
  apply h4.trans
  simpa [sum_range_succ, add_comm] using hsum

private lemma three_sigma_bound {n M a b : ℕ} (hn : n ≠ 0) (hM : M ≠ 0)
    (hs : sigma 1 n = M) (ht : sigma 1 M = 2*n) (ha : a ∣ n) (hb : b ∣ M) :
    sigma 1 a * sigma 1 b ≤ 2 * (a*b) := by
  have ha0 := Nat.pos_of_dvd_of_pos ha (Nat.pos_of_ne_zero hn)
  have hb0 := Nat.pos_of_dvd_of_pos hb (Nat.pos_of_ne_zero hM)
  have htop : n.abundancyIndex * M.abundancyIndex = 2 := by
    simp only [Nat.abundancyIndex, ← sigma_one_apply, hs, ht, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have h : a.abundancyIndex * b.abundancyIndex ≤ 2 := by
    rw [← htop]
    exact mul_le_mul (Nat.abundancyIndex_le_of_dvd hn ha) (Nat.abundancyIndex_le_of_dvd hM hb)
      (by unfold Nat.abundancyIndex; positivity) (by unfold Nat.abundancyIndex; positivity)
  rw [Nat.abundancyIndex, Nat.abundancyIndex, ← sigma_one_apply, ← sigma_one_apply,
    div_mul_div_comm, div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

set_option maxHeartbeats 550000 in
private lemma super_three {n M : ℕ} (hn : Odd n) (hM : Odd M) (h3 : 3 ∣ n)
    (hs : sigma 1 n = M) (ht : sigma 1 M = 2*n) :
    9 ∣ n ∧ ¬ 3 ∣ M ∧ (∀ p ∈ n.primeFactors, p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1) ∧
      (¬ 5 ∣ n*M ∨ ¬ 7 ∣ n*M) := by
  rw [Nat.odd_iff] at hn hM
  have hn0 : n ≠ 0 := by omega
  have hM0 : M ≠ 0 := by omega
  have hn4 : ¬ 4 ∣ sigma 1 n := by rw [hs]; omega
  have hM4 : ¬ 4 ∣ sigma 1 M := by rw [ht]; omega
  have h9 : 9 ∣ n := three_sq_dvd hn0 hn4 (by decide : Nat.Prime 3) (by decide) h3
  have hs9 : sigma 1 9 = 13 := by
    rw [show 9 = 3^2 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [sum_range_succ]
  have hnot : ¬ 3 ∣ M := by
    intro hd
    have h9M : 9 ∣ M := three_sq_dvd hM0 hM4 (by decide : Nat.Prime 3) (by decide) hd
    have h := three_sigma_bound hn0 hM0 hs ht h9 h9M
    rw [hs9] at h
    omega
  refine ⟨h9, hnot, ?_, ?_⟩
  · intro p hp hp3 hd
    have hmod : p ≡ 1 [MOD 3] := hp3
    have he : (∑ i ∈ range (n.factorization p + 1), p ^ i) ≡ n.factorization p + 1 [MOD 3] := by
      simpa using (Nat.ModEq.sum (s := range (n.factorization p + 1))
        (f := fun i => p ^ i) (g := fun i => 1 ^ i) (fun i _ => hmod.pow i))
    apply hnot
    rw [← hs]
    exact (Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hd))).trans
      (three_geom_dvd hn0 hp)
  · by_contra! h
    have h7 : 49 ∣ n ∨ 49 ∣ M := by
      have hp : Nat.Prime 7 := by decide
      exact (hp.dvd_mul.mp h.2).imp (three_sq_dvd hn0 hn4 hp (by decide))
        (three_sq_dvd hM0 hM4 hp (by decide))
    have hbig : 2 * (9*5*49) < sigma 1 (9*5*49) := by
      have hs5 : sigma 1 5 = 6 := by
        simpa [sum_range_succ] using sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 5)
      have hs49 : sigma 1 49 = 57 := by
        rw [show 49 = 7^2 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
        norm_num [sum_range_succ]
      rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (9*5) 49),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 5), hs9, hs5, hs49]
      decide
    have hsmall (a b : ℕ) (ha : a ∣ n) (hb : b ∣ M) (hc : a.Coprime b) :
        sigma 1 (a*b) ≤ 2 * (a*b) := by
      rw [isMultiplicative_sigma.map_mul_of_coprime hc]
      exact three_sigma_bound hn0 hM0 hs ht ha hb
    apply hbig.not_ge
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h.1 with h5 | h5 <;> rcases h7 with h7 | h7
    · have h45 := (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5
      have hall := (by decide : Nat.Coprime (9*5) 49).mul_dvd_of_dvd_of_dvd h45 h7
      exact hsmall (9*5*49) 1 hall (one_dvd M) (by decide)
    · exact hsmall (9*5) 49 ((by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5)
        h7 (by decide)
    · exact hsmall (9*49) 5 ((by decide : Nat.Coprime 9 49).mul_dvd_of_dvd_of_dvd h9 h7)
        h5 (by decide)
    · exact hsmall 9 (5*49) h9 ((by decide : Nat.Coprime 5 49).mul_dvd_of_dvd_of_dvd h5 h7)
        (by decide)

-- The sum parity argument adapts @para1lel's odd_sigma_square for oeis-a339599.R1.H2.R1.
private lemma super_geom_odd {p : ℕ} (hp : Odd p) (a : ℕ) :
    Odd (∑ i ∈ range (a + 1), p ^ i) ↔ Even a := by
  rw [odd_sum_iff_odd_card_odd, filter_eq_self.mpr (fun i _ => hp.pow),
    card_range, Nat.odd_add_one, Nat.not_odd_iff_even]

private lemma super_square {n : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n)) : IsSquare n := by
  rw [sigma_one_apply, Nat.sum_divisors hn.pos.ne'] at hs
  rw [Nat.prod_primeFactors_pow_factorization hn.pos.ne']
  refine isSquare_prod _ fun p hp => ?_
  have ho := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  exact ((super_geom_odd ho _).mp (hs.of_dvd_nat (dvd_prod_of_mem _ hp))).isSquare_pow p

private lemma super_geom_pair (q k : ℕ) :
    (∑ i ∈ range (2 * k), q ^ i) = (q + 1) * ∑ i ∈ range k, (q ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, pow_succ, pow_mul]
    ring

-- Euler form for the inner divisor sum, as in the discussion of Yamada (2020), Corollary 1.5.
private lemma super_euler {n M : ℕ} (hn : Odd n) (hM : Odd M) (hs : sigma 1 M = 2*n) :
    ∃ q ∈ M.primeFactors, q%4=1 ∧ M.factorization q%4=1 ∧ (q+1)/2 ∣ n ∧
      ∀ p ∈ M.primeFactors, p ≠ q → Even (M.factorization p) := by
  let f := fun p : ℕ => ∑ i ∈ range (M.factorization p + 1), p ^ i
  rw [sigma_one_apply, Nat.sum_divisors hM.pos.ne'] at hs
  change M.primeFactors.prod f = 2 * n at hs
  have h2 : 2 ∣ M.primeFactors.prod f := by rw [hs]; exact dvd_mul_right _ _
  obtain ⟨q, hq, hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff f).mp h2
  have ho := hM.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hexp : Odd (M.factorization q) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact Nat.not_even_iff_odd.mpr ((super_geom_odd ho _).mpr he) (even_iff_two_dvd.mpr hq2)
  obtain ⟨t, ht⟩ := hexp.exists_bit1
  have hqodd := Nat.odd_iff.mp ho
  have hsplit : (q+1)/2 * (∑ i ∈ range (t + 1), (q ^ 2) ^ i) *
      (M.primeFactors.erase q).prod f = n := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← mul_assoc, ← mul_assoc, show 2 * ((q+1)/2) = q+1 by omega,
      ← super_geom_pair, ← hs, ← mul_prod_erase _ f hq]
    simp only [f, ht, Nat.mul_succ]
  rw [← hsplit, Nat.odd_mul, Nat.odd_mul] at hn
  have hhalf := Nat.odd_iff.mp hn.1.1
  have he := Nat.even_iff.mp ((super_geom_odd ho.pow t).mp hn.1.2)
  refine ⟨q, hq, by omega, by omega, ?_, ?_⟩
  · rw [← hsplit]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · intro p hp hpq
    have hop := hM.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact (super_geom_odd hop _).mp (hn.2.of_dvd_nat (dvd_prod_of_mem f (mem_erase.mpr ⟨hpq, hp⟩)))

private lemma geom_cube_size {p e : ℕ} (hp : 5 ≤ p) (he : 2 ≤ e) :
    (e + 1)^3 ≤ ∑ i ∈ range (e + 1), p^i := by
  induction e, he using Nat.le_induction with
  | base =>
    norm_num [sum_range_succ]
    nlinarith
  | succ e he ih =>
    rw [geom_sum_succ]
    calc
      (e + 1 + 1)^3 ≤ 5 * (e + 1)^3 := by
        have h := Nat.pow_le_pow_left (show 2 * (e + 1 + 1) ≤ 3 * (e + 1) by omega) 3
        nlinarith
      _ ≤ p * ∑ i ∈ range (e + 1), p^i := Nat.mul_le_mul hp ih
      _ ≤ _ := Nat.le_add_right _ _

private lemma geom_cube {p e : ℕ} (hp : 5 ≤ p) (hc : ¬ 3 ∣ p) (he : Even e ∨ p % 3 = 1) :
    (3^((∑ i ∈ range (e + 1), p^i : ℕ).factorization 3))^3 ≤ ∑ i ∈ range (e + 1), p^i := by
  have hs : 0 < ∑ i ∈ range (e + 1), p^i := by
    rw [geom_sum_succ]
    exact Nat.succ_pos _
  by_cases hd : 3 ∣ ∑ i ∈ range (e + 1), p^i
  · have hp1 : 1 ≤ p := by omega
    have hm : p % 3 = 1 := by
      by_contra hn
      obtain ⟨k, hk⟩ := (he.resolve_right hn).two_dvd
      have h2 : p ≡ 2 [MOD 3] := by
        rw [Nat.dvd_iff_mod_eq_zero] at hc
        show p % 3 = 2 % 3
        omega
      have hsq : p^2 ≡ 1 [MOD 3] := (h2.pow 2).trans (by decide)
      have hpow : p^(e + 1) ≡ p [MOD 3] := by
        rw [hk, pow_succ, pow_mul]
        simpa only [one_pow, one_mul] using (hsq.pow k).mul_right p
      have hdiv := Nat.dvd_mul_right_of_dvd hd (p - 1)
      rw [geom_sum_mul_of_one_le hp1] at hdiv
      have hmod := (Nat.modEq_iff_dvd' (Nat.one_le_pow (e + 1) p (by omega))).mpr hdiv
      exact hn (hmod.trans hpow).symm
    have hd1 : 3 ∣ p - 1 := (Nat.modEq_iff_dvd' hp1).mp (show 1 ≡ p [MOD 3] from hm.symm)
    have hval := padicValNat.pow_sub_pow (show Odd 3 from ⟨1, rfl⟩) (show 1 < p by omega)
      hd1 hc (Nat.succ_ne_zero e)
    rw [one_pow, ← geom_sum_mul_of_one_le hp1, ← Nat.factorization_def _ Nat.prime_three,
      Nat.factorization_mul hs.ne' (by omega), Finsupp.add_apply,
      ← Nat.factorization_def _ Nat.prime_three, ← Nat.factorization_def _ Nat.prime_three,
      add_comm _ ((p - 1).factorization 3)] at hval
    rw [Nat.add_left_cancel hval]
    by_cases he2 : 2 ≤ e
    · exact (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos e) (Nat.ordProj_dvd _ 3)) 3).trans
        (geom_cube_size hp he2)
    · rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ e + 1 by omega), pow_zero, one_pow]
      exact hs
  · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, one_pow]
    exact hs

private lemma cube_mul {x y c d : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : (3^x.factorization 3)^3 ≤ c*x) (g : (3^y.factorization 3)^3 ≤ d*y) :
    (3^(x*y).factorization 3)^3 ≤ (c*d)*(x*y) := by
  rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply,pow_add,mul_pow,mul_mul_mul_comm c d]
  exact Nat.mul_le_mul h g

set_option maxHeartbeats 550000 in
private lemma cube_super {M q : ℕ} (hM : Odd M) (h3 : ¬ 3 ∣ M)
    (hq : q ∈ M.primeFactors) (he : M.factorization q%4=1)
    (hrest : ∀ p ∈ M.primeFactors, p ≠ q → Even (M.factorization p)) :
    (3^((sigma 1 M).factorization 3))^3 ≤ (if q%3=1 then 1 else (q+1)^2) * sigma 1 M := by
  let f (p : ℕ) := ∑ i ∈ range (M.factorization p+1), p^i
  have hf (p : ℕ) : 0 < f p := by
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩
  have hp (p : ℕ) (h : p ∈ M.primeFactors) : 5 ≤ p ∧ ¬3 ∣ p := by
    have h1 := (Nat.prime_of_mem_primeFactors h).two_le
    have h2 := Nat.odd_iff.mp (hM.of_dvd_nat (Nat.dvd_of_mem_primeFactors h))
    have h33 : ¬3 ∣ p := fun h' => h3 (h'.trans (Nat.dvd_of_mem_primeFactors h))
    exact ⟨by omega,h33⟩
  have htail (s : Finset ℕ) (hsub : s ⊆ M.primeFactors.erase q) :
      (3^(s.prod f).factorization 3)^3 ≤ 1*s.prod f := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      obtain ⟨hne,hpm⟩ := mem_erase.mp (hsub (mem_insert_self p s))
      obtain ⟨hp1,hp2⟩ := hp p hpm
      rw [prod_insert hps]
      exact cube_mul (c:=1) (d:=1) (hf p) (prod_pos fun i _ => hf i)
        (by rw [one_mul];exact geom_cube hp1 hp2 (Or.inl (hrest p hpm hne)))
        (ih (fun i hi => hsub (mem_insert_of_mem hi)))
  rw [sigma_one_apply,Nat.sum_divisors hM.pos.ne']
  change (3^(M.primeFactors.prod f).factorization 3)^3 ≤ _ * M.primeFactors.prod f
  rw [← mul_prod_erase _ f hq]
  have hh := htail _ (Subset.refl _)
  suffices e : (3^(f q).factorization 3)^3 ≤ (if q%3=1 then 1 else (q+1)^2)*f q by
    simpa only [mul_one] using cube_mul (hf q) (prod_pos fun i _ => hf i) e hh
  obtain ⟨hq5,hq3⟩ := hp q hq
  split
  · rename_i h1
    rw [one_mul]; exact geom_cube hq5 hq3 (Or.inr h1)
  · have heq : M.factorization q+1=2*(M.factorization q/2+1) := by omega
    unfold f
    rw [heq,super_geom_pair]
    have hq2 : q^2%3=1 := by
      rw [sq,Nat.mul_mod]
      rcases (show q%3=1 ∨ q%3=2 by omega) with h|h <;> rw [h]
    have hg := geom_cube (e:=M.factorization q/2) (show 5 ≤ q^2 by nlinarith) (by omega) (Or.inr hq2)
    have hx : (3^(q+1).factorization 3)^3 ≤ (q+1)^2*(q+1) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)) _
    have hy : 0 < ∑ i ∈ range (M.factorization q/2+1), (q^2)^i :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (Nat.succ_pos _),by simp⟩
    simpa only [mul_one] using cube_mul (d:=1) (by omega) hy hx (by rw [one_mul];exact hg)

-- Quadratic reciprocity adapted from @MBimrose's A067843 proof #249145.
private lemma special_outside {t q a : ℕ} (ht : 0 < t) (ha : Even a) (ha2 : 2 ≤ a)
    (h3 : ¬ 3 ∣ t) (hq : q.Prime) (h4 : q % 4 = 1) (h2 : q % 3 = 2)
    (hd : q ∣ sigma 1 (3^a*t)) (he : sigma 1 (sigma 1 (3^a*t)) = 2*(3^a*t)) :
    q ∣ sigma 1 t ∧ 3*sigma 1 t < 5*t := by
  have hg : sigma 1 (3^a) * 2 + 1 = 3^(a+1) := by
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    exact geom_sum_mul_add (2 : ℕ) (a+1)
  have hm : sigma 1 (3^a*t) = sigma 1 (3^a) * sigma 1 t :=
    isMultiplicative_sigma.map_mul_of_coprime ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left a)
  constructor
  · rw [hm] at hd
    apply (hq.dvd_mul.mp hd).resolve_left
    intro hd3
    let : Fact q.Prime := ⟨hq⟩
    let : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
    have hp : (3 : ZMod q)^(a+1) = 1 := by
      have h := congrArg (Nat.cast : ℕ → ZMod q) hg.symm
      push_cast at h
      rwa [(ZMod.natCast_eq_zero_iff _ q).mpr hd3, zero_mul, zero_add] at h
    have hs : IsSquare ((3 : ℕ) : ZMod q) := by
      have h := (ha.add (by decide : Even (2 : ℕ))).isSquare_pow (3 : ZMod q)
      rw [show a+2 = a+1+1 by rfl, pow_succ, hp, one_mul] at h
      exact h
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide),
      ← ZMod.natCast_mod q 3, h2] at hs
    exact (by decide : ¬ ∃ x : ZMod 3, ((2 : ℕ) : ZMod 3) = x * x) hs
  · have hle : sigma 1 (3^a*t) ≤ 2*(3^a*t) := by
      rw [← he, sigma_one_apply (sigma 1 (3^a*t))]
      exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_refl _, (sigma_pos 1 _ (by positivity)).ne'⟩)
    rw [hm] at hle
    have h13 : 13 * 3^a ≤ 9 * sigma 1 (3^a) := by
      rw [pow_succ] at hg
      have : 9 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0 < 3) ha2
      omega
    have hb : 13 * sigma 1 t ≤ 18 * t := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 3^a)
      calc
        _ = 13 * 3^a * sigma 1 t := by ring
        _ ≤ 9 * sigma 1 (3^a) * sigma 1 t := Nat.mul_le_mul_right _ h13
        _ = 9 * (sigma 1 (3^a) * sigma 1 t) := mul_assoc _ _ _
        _ ≤ 9 * (2*(3^a*t)) := Nat.mul_le_mul_left _ hle
        _ = 3^a * (18*t) := by ring
    omega

private lemma split_three {n : ℕ} (hn : Odd n) (h9 : 9 ∣ n) (hs : IsSquare n) :
    ∃ a t : ℕ, n=3^a*t ∧ 2 ≤ a ∧ Even a ∧ 0 < t ∧ ¬3 ∣ t ∧ IsSquare t := by
  obtain ⟨x,rfl⟩ := hs
  have hx := (Nat.odd_mul.mp hn).1
  let b := x.factorization 3
  let y := ordCompl[3] x
  have hp : 3^b*y=x := Nat.ordProj_mul_ordCompl_eq_self x 3
  have hy : 0 < y := Nat.ordCompl_pos 3 hx.pos.ne'
  have h3 : ¬3 ∣ y := Nat.prime_three.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl Nat.prime_three hx.pos.ne')
  have hdx := Nat.prime_three.dvd_of_dvd_pow (n:=2) (by rw [sq];exact dvd_trans (by decide : 3 ∣ 9) h9)
  have hb : 0 < b := Nat.prime_three.factorization_pos_of_dvd hx.pos.ne' hdx
  exact ⟨b+b,y*y,by rw [pow_add,mul_mul_mul_comm, hp],by omega,⟨b,rfl⟩,Nat.mul_pos hy hy,
    fun h => (Nat.prime_three.dvd_mul.mp h).elim h3 h3,⟨y,rfl⟩⟩

private lemma super_bound {t a M q : ℕ} (ht : 0 < t) (hM : Odd M) (h3 : ¬3 ∣ M)
    (he : sigma 1 M = 2*(3^a*t)) (hq : q ∈ M.primeFactors) (hq1 : M.factorization q%4=1)
    (hrest : ∀ p ∈ M.primeFactors, p ≠ q → Even (M.factorization p)) :
    (3^a)^2 ≤ 2*t*(if q%3=1 then 1 else (q+1)^2) := by
  have h := cube_super hM h3 hq hq1 hrest
  rw [he] at h
  have ha := (Nat.prime_three.pow_dvd_iff_le_factorization (show 2*(3^a*t) ≠ 0 by positivity)).mp
    (dvd_mul_of_dvd_right (dvd_mul_right (3^a) t) 2)
  have hle := (Nat.pow_le_pow_left (Nat.pow_le_pow_right (show 0 < 3 by decide) ha) 3).trans h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^a by positivity)
  rw [← pow_succ]
  exact le_trans hle (le_of_eq (by ring))

/-- The Euler prime is 1 modulo 3. Only test 3^a up to √(2t). -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → IsSquare t → ¬3 ∣ t → ∀ a : ℕ, Even a → 2 ≤ a → (3^a)^2 ≤ 2*t →
    let n := 3^a*t
    let M := sigma 1 n
    let k := n.primeFactors.card + M.primeFactors.card
    Odd n → Odd M → ¬3 ∣ M → (¬5 ∣ n*M ∨ ¬7 ∣ n*M) →
    (∀ p ∈ n.primeFactors, p%3=1 → ¬3 ∣ n.factorization p+1) →
    2*(n*M) ≤ (2*k+1)^(2^(k*2)) →
    ∀ q ∈ M.primeFactors, q%12=1 → M.factorization q%4=1 → (q+1)/2 ∣ n →
      (∀ p ∈ M.primeFactors, p ≠ q → Even (M.factorization p)) → sigma 1 M ≠ 2*n

/-- In the exceptional case enumerate q from the prime factors of σ(t) first. -/
def H2 : Prop :=
  ∀ t : ℕ, 0 < t → IsSquare t → ¬3 ∣ t → 3*sigma 1 t < 5*t →
    ∀ q ∈ (sigma 1 t).primeFactors, q%12=5 →
    ∀ a : ℕ, Even a → 2 ≤ a → (3^a)^2 ≤ 2*t*(q+1)^2 →
    let n := 3^a*t
    let M := sigma 1 n
    let k := n.primeFactors.card + M.primeFactors.card
    Odd n → Odd M → ¬3 ∣ M → (¬5 ∣ n*M ∨ ¬7 ∣ n*M) →
    (∀ p ∈ n.primeFactors, p%3=1 → ¬3 ∣ n.factorization p+1) →
    2*(n*M) ≤ (2*k+1)^(2^(k*2)) →
    M.factorization q%4=1 → (q+1)/2 ∣ n →
      (∀ p ∈ M.primeFactors, p ≠ q → Even (M.factorization p)) → sigma 1 M ≠ 2*n

theorem main : H1 → H2 → OMA.R_oeis_a061652_R1.H1 := by
  intro h1 h2 n hn hM h3 he
  obtain ⟨h9,h3M,hr,hs⟩ := super_three hn hM h3 rfl he
  obtain ⟨q,hq,h4,hv,hd,hrest⟩ := super_euler hn hM he
  have hj := joint_size hn hM rfl he
  obtain ⟨a,t,rfl,ha2,ha,ht,ht3,hsq⟩ := split_three hn h9 (super_square hn hM)
  have hb := super_bound ht hM h3M he hq hv hrest
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hdq := Nat.dvd_of_mem_primeFactors hq
  have hq3 : ¬3 ∣ q := fun h => h3M (h.trans hdq)
  rcases (show q%3=1 ∨ q%3=2 by omega) with h|h
  · rw [if_pos h,mul_one] at hb
    exact h1 t ht hsq ht3 a ha ha2 hb hn hM h3M hs hr hj q hq (by omega) hv hd hrest he
  · rw [if_neg (by omega : ¬q%3=1)] at hb
    obtain ⟨hd',hlt⟩ := special_outside ht ha ha2 ht3 hqp h4 h hdq he
    have ht0 : sigma 1 t ≠ 0 := by
      rw [sigma_one_apply]
      exact (sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨t,Nat.mem_divisors.mpr ⟨dvd_refl t,ht.ne'⟩,ht⟩).ne'
    exact h2 t ht hsq ht3 hlt q (Nat.mem_primeFactors.mpr ⟨hqp,hd',ht0⟩) (by omega)
      a ha ha2 hb hn hM h3M hs hr hj hv hd hrest he

end OMA.R_oeis_a061652_R1_H1_R1

