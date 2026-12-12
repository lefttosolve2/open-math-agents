import OMAReductions.R_mo_262802_R2

/-!
Credit: @Aranduil. Source: https://mathoverflow.net/questions/262802
Uses the linear binomial lemma of @UlteriorAI's R2 and the starting congruence
in R2 attributed there to @masmt555.

Write z = 1+kx and b = k+qx. For k < x, let d = x-k-1. Two size comparisons
give 2^q < x^2 and 2^(dq) < x. The quadratic congruence then forces
2q = d(d+1) outside a small box. The next coefficient forces x to divide
(2d+1)(q-3), leaving only d=2, q=3. But then x+z is (x-1)^2 and the
congruence there would imply that x-1 divides 1.

For k ≥ x, comparison with the exponential function gives b > 2k.
Collect the binomial expansions modulo x^5. A combination of the
coefficients yields the following nonzero multiple of x^3.

  (6k+3-2qx)^2 + 4q(q+1)x^2 - 9 - 72q

It follows that x < 22q^2. The range k ≤ 2x becomes a finite congruence
test with q < 64. One can enumerate the positive quotient by x^3 and
recover k by a square test. A second expansion modulo z^2 excludes more
candidates than the test modulo z. For k > 2x the only possible exponent
is an explicit logarithmic floor and even its positive gap has to be
smaller than x*z^b/2^b.
-/

namespace OMA.R_mo_262802_R2_H2_R1

lemma quad (k x : ℤ) (n : ℕ) :
    ∃ r : ℤ, 2 * (1+k*x)^n =
      2 + 2*n*k*x + (n:ℤ)*(n-1)*k^2*x^2 + r*x^3 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(n:ℤ)*(n-1)*k^3 + r*(1+k*x), ?_⟩
    rw [pow_succ,← mul_assoc,hr]
    push_cast
    ring

lemma cubic (k x : ℤ) (n : ℕ) :
    ∃ r : ℤ, 6 * (1+k*x)^n =
      6 + 6*n*k*x + 3*(n:ℤ)*(n-1)*k^2*x^2 +
        (n:ℤ)*(n-1)*(n-2)*k^3*x^3 + r*x^4 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(n:ℤ)*(n-1)*(n-2)*k^4 + r*(1+k*x), ?_⟩
    rw [pow_succ,← mul_assoc,hr]
    push_cast
    ring

lemma expand_two (x k q : ℤ) (b : ℕ) (hx : x ≠ 0) (hb : 3 ≤ b)
    (bq : (b:ℤ) = k+q*x)
    (h : x^(b+(b+1)) + (1+(k+1)*x)^b = (1+k*x)^(b+1)) :
    x ∣ k*(k+1)-2*q := by
  obtain ⟨r, hr⟩ := quad (k+1) x b
  obtain ⟨s, hs⟩ := quad k x (b+1)
  push_cast at hs
  rw [show b+(b+1) = b+(b+1)-3+3 by omega, pow_add] at h
  have he : x^2 * (k*(k+1)-2*q) =
      x^2 * (x * (2*x^(b+(b+1)-3)+r-s - q*(1-2*k^2) + x*q^2*(2*k+1))) := by
    rw [bq] at hr hs
    linear_combination hr - hs - 2*h
  exact ⟨_, mul_left_cancel₀ (pow_ne_zero 2 hx) he⟩

lemma expand_three (x k q : ℤ) (b : ℕ) (hx : x ≠ 0) (hb : 3 ≤ b)
    (bq : (b:ℤ) = k+q*x)
    (h : x^(b+(b+1)) + (1+(k+1)*x)^b = (1+k*x)^(b+1)) :
    x^2 ∣ 3*(k*(k+1)-2*q) + x * (3*q*(1-2*k^2) +
      ((b:ℤ)+1)*b*(b-1)*k^3 - (b:ℤ)*(b-1)*(b-2)*(k+1)^3) := by
  obtain ⟨r, hr⟩ := cubic (k+1) x b
  obtain ⟨s, hs⟩ := cubic k x (b+1)
  push_cast at hs
  rw [show b+(b+1) = b+(b+1)-4+4 by omega, pow_add] at h
  refine ⟨6*x^(b+(b+1)-4)+r-s + 3*q^2*(2*k+1), ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [bq] at hr hs ⊢
  linear_combination hr - hs - 6*h

lemma lift_again (x k q u t : ℤ) (b : ℕ) (hx : x ≠ 0) (hb : 3 ≤ b)
    (bq : (b:ℤ) = k+q*x) (ku : k = u*x-t) (tq : 2*q = t*(t-1))
    (h : x^(b+(b+1)) + (1+(k+1)*x)^b = (1+k*x)^(b+1)) :
    x ∣ (2*t-1)*(q-3*u) := by
  obtain ⟨r,hr⟩ := expand_three x k q b hx hb bq h
  have he : 3*(u*u*x+u*(1-2*t)) + (3*q*(1-2*k^2) +
      ((b:ℤ)+1)*b*(b-1)*k^3 - (b:ℤ)*(b-1)*(b-2)*(k+1)^3) = x*r := by
    apply mul_left_cancel₀ hx
    rw [tq,ku] at hr
    rw [ku]
    linear_combination hr
  have hk : k ≡ -t [ZMOD x] := Int.modEq_iff_dvd.mpr ⟨-u,by rw [ku]; ring⟩
  have hn : (b:ℤ) ≡ -t [ZMOD x] :=
    Int.ModEq.trans (Int.modEq_iff_dvd.mpr ⟨-q,by rw [bq]; ring⟩ : (b:ℤ) ≡ k [ZMOD x]) hk
  have hx0 : x ≡ 0 [ZMOD x] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  apply Int.modEq_zero_iff_dvd.mp
  calc
    _ = 3*(u*u*0+u*(1-2*t)) + (3*q*(1-2*(-t)^2) +
       (-t+1)*(-t)*(-t-1)*(-t)^3 - (-t)*(-t-1)*(-t-2)*(-t+1)^3) := by
       linear_combination (3*t^2+t-2)*tq
    _ ≡ 3*(u*u*x+u*(1-2*t)) + (3*q*(1-2*k^2) +
      ((b:ℤ)+1)*b*(b-1)*k^3 - (b:ℤ)*(b-1)*(b-2)*(k+1)^3) [ZMOD x] := by
       gcongr
    _ = x*r := he
    _ ≡ 0 [ZMOD x] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

lemma bern (x : ℕ) (hx : 0 < (x:ℝ)) : 2 ≤ (1+(x:ℝ)⁻¹)^x := by
  have ha : (-2:ℝ) ≤ (x:ℝ)⁻¹ := by linarith [inv_pos.mpr hx]
  have h := one_add_mul_le_pow ha x
  rwa [mul_inv_cancel₀ hx.ne',one_add_one_eq_two] at h

lemma arch_q (x z b q : ℕ) (hx : 0 < x) (hz : 0 < z)
    (hzx : z ≤ x^2) (hq : q*x ≤ b)
    (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    2^q < x^2 := by
  have hr : 0 < (x:ℝ) := by exact_mod_cast hx
  have hs : 0 < (z:ℝ) := by exact_mod_cast hz
  have ht : (z:ℝ) ≤ (x:ℝ)^2 := by exact_mod_cast hzx
  have hi : 1 + (x:ℝ)⁻¹ ≤ ((x:ℝ)+z) / z := by field_simp; nlinarith
  have hh : ((x:ℝ)+z)^b < (z:ℝ)^(b+1) := by
    exact_mod_cast show (x+z)^b < z^(b+1) by have := Nat.pow_pos hx (n:=b+(b+1)); omega
  suffices (2:ℝ)^q < (x:ℝ)^2 by exact_mod_cast this
  calc
    _ ≤ ((1+(x:ℝ)⁻¹)^x)^q := by gcongr; exact bern x hr
    _ = (1+(x:ℝ)⁻¹)^(q*x) := by rw [← pow_mul,mul_comm x q]
    _ ≤ (1+(x:ℝ)⁻¹)^b := pow_le_pow_right₀ (by simp) hq
    _ ≤ (((x:ℝ)+z)/z)^b := by gcongr
    _ < z := by rw [div_pow,div_lt_iff₀ (by positivity),← pow_succ']; exact hh
    _ ≤ (x:ℝ)^2 := ht

lemma reach (x : ℝ) (hx : 0 < x) (d : ℕ) : (1+x⁻¹)^d * (x-d) ≤ x := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hp : (1+x⁻¹) * (x-((d:ℝ)+1)) ≤ x-d := by field_simp; linarith
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans ih

lemma arch_d (x z b q d : ℕ) (hx : 0 < x) (hz : 0 < z)
    (hd : z+x*d ≤ x^2) (hq : q*x ≤ b)
    (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    2^(d*q) < x := by
  have hr : 0 < (x:ℝ) := by exact_mod_cast hx
  have hs : 0 < (z:ℝ) := by exact_mod_cast hz
  have ht : (z:ℝ)+(x:ℝ)*d ≤ (x:ℝ)^2 := by exact_mod_cast hd
  have hi : (1+(x:ℝ)⁻¹)^d ≤ (x:ℝ)^2 / z := by
    apply (le_div_iff₀ hs).mpr
    calc
      _ ≤ (1+(x:ℝ)⁻¹)^d * (((x:ℝ)-d)*x) := by gcongr; nlinarith
      _ ≤ (x:ℝ)^2 := by
        rw [← mul_assoc,sq]
        exact mul_le_mul_of_nonneg_right (reach _ hr _) hr.le
  have hl : (x:ℝ)^(b+(b+1)) < (z:ℝ)^(b+1) := by
    exact_mod_cast show x^(b+(b+1)) < z^(b+1) by
      have := Nat.pow_pos (by omega : 0<x+z) (n:=b)
      omega
  suffices (2:ℝ)^(d*q) < x by exact_mod_cast this
  calc
    _ ≤ ((1+(x:ℝ)⁻¹)^x)^(d*q) := by gcongr; exact bern x hr
    _ = ((1+(x:ℝ)⁻¹)^d)^(q*x) := by rw [← pow_mul,← pow_mul,show x*(d*q)=d*(q*x) by ring]
    _ ≤ ((x:ℝ)^2/z)^(q*x) := by gcongr
    _ ≤ ((x:ℝ)^2/z)^(b+1) := pow_le_pow_right₀ ((le_div_iff₀ hs).mpr (by nlinarith)) (by omega)
    _ < x := by
      rw [div_pow,div_lt_iff₀ (by positivity),← pow_mul,show 2*(b+1)=b+(b+1)+1 by omega,pow_succ']
      exact mul_lt_mul_of_pos_left hl hr

lemma d_size {x q d : ℕ} (hx : 20 < x) (hq : 0 < q) (hd : 2^(d*q) < x) :
    (d+1)*d < x := by
  by_cases he : d < 5
  · nlinarith
  have aux (n : ℕ) (hn : 5 ≤ n) : (n+1)*n ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith
  exact lt_of_le_of_lt ((aux d (by omega)).trans
    (Nat.pow_le_pow_right (by decide) (by nlinarith : d ≤ d*q))) hd

lemma q_size {x q : ℕ} (hx : 20 < x) (hq : 2^q < x^2) : 2*q < x := by
  by_cases he : q < 9
  · omega
  have aux (n : ℕ) (hn : 9 ≤ n) : (2*n)^2 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2 n]; nlinarith
  have h := (aux q (by omega)).trans_lt hq
  nlinarith

lemma product_size {q d : ℕ} (hd : 3 ≤ d) (hq : 3 < q) :
    (2*d+1)*(q-3) ≤ 2^(d*q) := by
  have h1 (n : ℕ) (hn : 3 ≤ n) : 2*n+1 ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2 n]; omega
  calc
    _ ≤ 2^d * 2^q := Nat.mul_le_mul (h1 d hd) (by have := h1 q (by omega);omega)
    _ = 2^(d+q) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma finite_box :
    ∀ x : Fin 21, ∀ k : Fin 21, ∀ q : Fin 9, 0 < k.val → k.val < x.val →
    let b := k.val + q.val*x.val
    let z := 1 + k.val*x.val
    3 ≤ b → x.val^(b+(b+1)) + (x.val+z)^b ≠ z^(b+1) := by
  decide +kernel

lemma exceptional (x z b : ℕ) (hx : 20 < x) (hy : x+z = (x-1)^2)
    (hb : b = 4*(x-1)+1) (hm : (x:ZMod (x+z))^b = (-1:ZMod (x+z))^(b+1)) :
    False := by
  have ht : 1 < x-1 := by omega
  have hp : (-1:ZMod (x+z))^(b+1) = 1 := by
    rw [show b+1 = 2*(2*(x-1)+1) by omega,pow_mul,neg_sq,one_pow,one_pow]
  rw [hp,← Nat.cast_pow,← Nat.cast_one (R := ZMod (x+z))] at hm
  have hw : x^b ≡ 1 [MOD x+z] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hm
  obtain ⟨s,hs⟩ := OMA.R_mo_262802_R2.linear_binomial 1 (x-1) b
  rw [one_mul,show 1+(x-1)=x by omega,mul_one] at hs
  rw [hy,hs] at hw
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hw.symm
  have hk : 1+(4+s)*(x-1) = (x-1)*a := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x-1)
    rw [hb] at ha
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at ha
    nlinarith only [ha]
  have h1 : x-1 ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_left _ (4+s))).mpr
    (by rw [hk];exact dvd_mul_right _ _)
  exact (not_le_of_gt ht) (Nat.le_of_dvd (by decide) h1)

lemma classify_gap (x q d : ℕ) (hx : 20 < x) (hq : 0 < q)
    (hd : 2^(d*q) < x) (hqd : 2*q = (d+1)*d)
    (div : (x:ℤ) ∣ (2*((d:ℤ)+1)-1)*(q-3)) : d = 2 ∧ q = 3 := by
  by_cases hs : d < 3
  · interval_cases d
    · simp at hqd; omega
    · norm_num at hqd
      have hq1 : q = 1 := by omega
      rw [hq1] at div
      norm_num at div
      have e := Int.le_of_dvd (by decide : (0:ℤ)<6) div
      omega
    · norm_num at hqd; omega
  have hq' : 3 < q := by nlinarith
  have dv : x ∣ (2*d+1)*(q-3) := by
    have e : (x:ℤ) ∣ ((↑(2*d+1):ℤ)*↑(q-3)) := by
      rw [Nat.cast_sub (by omega : 3 ≤ q)]
      push_cast
      convert div using 2
      ring
    exact_mod_cast e
  have up := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) dv
  exact False.elim ((not_le_of_gt ((product_size (by omega) hq').trans_lt hd)) up)

lemma small_k (x z b k : ℕ) (hx : 0 < x) (hz : x < z)
    (hb : 3 ≤ b) (hxb : x ≤ b) (hk : k < x) (hz' : z = 1+k*x)
    (hk' : k ≡ b [MOD x]) (hm : (x:ZMod (x+z))^b = (-1:ZMod (x+z))^(b+1))
    (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) : False := by
  have hkp : 0 < k := by
    by_contra! hle
    have : k = 0 := by omega
    simp [this] at hz'
    omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (by omega : k ≤ b)).mp hk'
  have bq : b = k+q*x := by rw [mul_comm q,← hq];omega
  have qp : 0 < q := by
    by_contra! he
    rw [show q=0 by omega, zero_mul] at bq
    omega
  have qx : q*x ≤ b := by omega
  let d := x-k-1
  have kd : k+(d+1) = x := by unfold d;omega
  have gd : z+x*d ≤ x^2 := by nlinarith
  have gq := arch_q x z b q hx (by omega) (by nlinarith) qx h
  by_cases box : x ≤ 20
  · have ql : q < 9 := by
      by_contra! e
      have hge := Nat.pow_le_pow_right (by decide : 0 < 2) e
      norm_num at hge
      nlinarith
    have cert := finite_box ⟨x,by omega⟩ ⟨k,by omega⟩ ⟨q,ql⟩ hkp hk
    dsimp only at cert
    rw [← bq,← hz'] at cert
    exact cert hb h
  have close := arch_d x z b q d hx (by omega) gd qx h
  have hi : (x:ℤ) ≠ 0 := by omega
  have hbi : (b:ℤ) = k+q*(x:ℤ) := by exact_mod_cast bq
  have hi' : (x:ℤ)^(b+(b+1)) + (1+((k:ℤ)+1)*x)^b = (1+(k:ℤ)*x)^(b+1) := by
    rw [hz',show x+(1+k*x)=1+(k+1)*x by ring] at h
    exact_mod_cast h
  have first := expand_two x k q b hi hb hbi hi'
  have ht : 2*q ≡ (d+1)*d [MOD x] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    have hu : (k:ℤ) ≡ -(d+1:ℤ) [ZMOD x] :=
      Int.modEq_iff_dvd.mpr ⟨-1, by omega⟩
    calc
      _ ≡ (k:ℤ)*(k+1) [ZMOD x] := Int.modEq_iff_dvd.mpr first
      _ ≡ -(d+1:ℤ)*(-(d+1:ℤ)+1) [ZMOD x] := by gcongr
      _ = ((d:ℤ)+1)*d := by ring
  have eq := ht.eq_of_lt_of_lt (q_size (by omega) gq) (d_size (by omega) qp close)
  have he : 2*(q:ℤ) = ((d:ℤ)+1)*(d+1-1) := by
    rw [add_sub_cancel_right]
    exact_mod_cast eq
  have div := lift_again x k q 1 (d+1) b hi hb hbi (by omega) he hi'
  rw [mul_one] at div
  obtain ⟨hd,hq3⟩ := classify_gap x q d (by omega) qp close eq div
  apply exceptional x z b (by omega) _ _ hm
  · obtain ⟨a,ha⟩ : ∃ a : ℕ, x=a+1 := ⟨x-1,by omega⟩
    rw [ha,Nat.add_sub_cancel]
    nlinarith [show k+2=a by omega]
  · rw [hq3] at bq
    omega

lemma quartic (k x : ℤ) (n : ℕ) :
    ∃ r : ℤ, 24 * (1+k*x)^n =
      24 + 24*n*k*x + 12*(n:ℤ)*(n-1)*k^2*x^2 +
        4*(n:ℤ)*(n-1)*(n-2)*k^3*x^3 +
        (n:ℤ)*(n-1)*(n-2)*(n-3)*k^4*x^4 + r*x^5 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(n:ℤ)*(n-1)*(n-2)*(n-3)*k^5 + r*(1+k*x), ?_⟩
    rw [pow_succ,← mul_assoc,hr]
    push_cast
    ring

set_option maxHeartbeats 3200000 in
lemma expand_four (x k q : ℤ) (b : ℕ) (hx : x ≠ 0) (hb : 3 ≤ b)
    (bq : (b:ℤ) = k+q*x)
    (h : x^(b+(b+1)) + (1+(k+1)*x)^b = (1+k*x)^(b+1)) :
    x^3 ∣ 4*(9*(k*(k+1)-2*q)-3*q*(2*k+1)*x+q*(2*q+1)*x^2) := by
  obtain ⟨f,hf⟩ := expand_two x k q b hx hb bq h
  obtain ⟨r,hr⟩ := quartic (k+1) x b
  obtain ⟨s,hs⟩ := quartic k x (b+1)
  push_cast at hs
  rw [show b+(b+1) = b+(b+1)-5+5 by omega, pow_add] at h
  let c := 12*k^4+8*k^3-24*k^2*q-12*k^2-8*k+12*q
  let d := 6*k^6-4*k^5-12*k^4*q-19*k^4+24*k^3*q-2*k^3+36*k^2*q+13*k^2-
    24*k*q^2+6*k-12*q^2-8*q
  let a := 24*x^(b+(b+1)-5)+r-s -
    (-4*x^3*k^3*q^4-6*x^3*k^2*q^4-4*x^3*k*q^4-x^3*q^4-12*x^2*k^4*q^3+
      20*x^2*k^2*q^3+20*x^2*k*q^3+6*x^2*q^3-12*x*k^5*q^2+24*x*k^4*q^2+
      40*x*k^3*q^2-12*x*k^2*q^3-12*x*k*q^3-26*x*k*q^2-4*x*q^3-11*x*q^2-
      4*k^6*q+24*k^5*q+12*k^4*q-24*k^3*q^2-40*k^3*q-34*k^2*q+
      24*k*q^2+2*k*q+12*q^2+6*q)
  have he : 12*(k*(k+1)-2*q) + c*x + d*x^2 = a*x^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [bq] at hr hs
    dsimp only [c,d,a]
    linear_combination hr - hs - 24*h
  let w := -(3*k^2-k-2)
  let v := -18*k^4-6*k^3+17*k^2+36*k*q+5*k+22*q+2
  refine ⟨(3+w*x)*a - w*d - v*f, ?_⟩
  dsimp only [w,v,c,d] at he ⊢
  linear_combination (3-(3*k^2-k-2)*x)*he - (-18*k^4-6*k^3+17*k^2+36*k*q+5*k+22*q+2)*x^2*hf

lemma last_exponent (x z b : ℕ) (hx : 0 < x) (hz : x^2 < z)
    (hxb : x ≤ b) (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    ⌊Real.log z / Real.log (1+(x:ℝ)/z)⌋₊ = b := by
  have hr : 0 < (x:ℝ) := by exact_mod_cast hx
  have hs : 0 < (z:ℝ) := by exact_mod_cast show 0 < z by omega
  have ht : (x:ℝ)^2+1 ≤ z := by exact_mod_cast show x^2+1 ≤ z by omega
  have hu : (x:ℝ) ≤ b := by exact_mod_cast hxb
  have ha : 1 < 1+(x:ℝ)/z := by simp; positivity
  have hL := Real.log_pos ha
  have he : (x:ℝ)^(b+(b+1)) + ((x:ℝ)+z)^b = (z:ℝ)^(b+1) := by exact_mod_cast h
  have eq : ((x:ℝ)^2/z)^b * x + (1+(x:ℝ)/z)^b = z := by
    rw [show 1+(x:ℝ)/z = ((x:ℝ)+z)/z by field_simp; ring, div_pow,div_pow, ← pow_mul]
    rw [show b+(b+1)=2*b+1 by omega, pow_succ, pow_succ (z:ℝ) b] at he
    field_simp
    linarith
  have lb : (1+(x:ℝ)/z)^b < z := by
    exact (lt_add_of_pos_left _ (by positivity)).trans_eq eq
  have hh : 1+(x:ℝ)/z < ((z:ℝ)/x^2)^b := by
    calc
      _ < 1+(x:ℝ)/(x:ℝ)^2 := by gcongr;linarith
      _ ≤ 1+(b:ℝ)*(1/(x:ℝ)^2) := by rw [← mul_one_div];gcongr
      _ ≤ (1+1/(x:ℝ)^2)^b := one_add_mul_le_pow (by linarith [show 0 < 1/(x:ℝ)^2 by positivity]) _
      _ ≤ ((z:ℝ)/x^2)^b := by gcongr;field_simp;linarith
  have hb : ((x:ℝ)^2/z)^b * (1+(x:ℝ)/z) < 1 := by
    have hu' := mul_lt_mul_of_pos_left hh (show 0 < ((x:ℝ)^2/z)^b by positivity)
    rw [← mul_pow, div_mul_div_cancel₀ hs.ne', div_self (by positivity), one_pow] at hu'
    exact hu'
  have ub : (z:ℝ) < (1+(x:ℝ)/z)^(b+1) := by
    have e2 := congrArg (fun t : ℝ => t * (1+(x:ℝ)/z)) eq
    rw [show (z:ℝ)*(1+(x:ℝ)/z) = z+x by field_simp] at e2
    rw [pow_succ]
    nlinarith only [e2, mul_lt_mul_of_pos_right hb hr]
  have hl := Real.log_lt_log (by positivity) lb
  have hh' := Real.log_lt_log hs ub
  rw [Real.log_pow] at hl hh'
  rw [Nat.cast_add,Nat.cast_one] at hh'
  exact (Nat.floor_eq_iff (div_nonneg (Real.log_nonneg (by nlinarith)) hL.le)).mpr
    ⟨(le_div_iff₀ hL).mpr hl.le, (div_lt_iff₀ hL).mpr hh'⟩

lemma above_twice (x z b k : ℕ) (hx : 3 ≤ x) (hk : x ≤ k)
    (hz : z = 1+k*x) (hb : 3 ≤ b) (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    2*k < b := by
  by_contra! hle
  have wide : x+9 ≤ z := by
    by_cases bx : x = 3 ∧ k = 3
    · obtain ⟨rfl,rfl⟩ := bx
      norm_num at hz hle
      subst z
      interval_cases b <;> norm_num at h
    · have h4 : 4 ≤ k := by omega
      nlinarith
  have hxz : x^2 < z := by nlinarith
  have hr : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
  have hs : 0 < (z:ℝ) := by exact_mod_cast show 0 < z by omega
  have ht : (k:ℝ)*x < z := by exact_mod_cast show k*x < z by omega
  have grow : ((x:ℝ)+z)^b < 9*(z:ℝ)^b := by
    rw [← div_lt_iff₀ (by positivity), ← div_pow]
    calc
      _ ≤ (1+(k:ℝ)⁻¹)^b := by gcongr;field_simp;linarith
      _ ≤ (1+(k:ℝ)⁻¹)^(k*2) := pow_le_pow_right₀ (by simp) (by omega)
      _ < 9 := by
        rw [pow_mul]
        have he := (Real.one_add_inv_pow_le_exp (n:=k)).trans_lt Real.exp_one_lt_three
        nlinarith [show 0 < (1+(k:ℝ)⁻¹)^k by positivity]
  have g : (x+z)^b < 9*z^b := by exact_mod_cast grow
  rw [show b+(b+1) = b*2+1 by omega,pow_succ, mul_comm b 2, pow_mul, pow_succ z b] at h
  have hi := Nat.pow_le_pow_left hxz.le b
  nlinarith [Nat.mul_le_mul_right (z^b) wide, Nat.mul_le_mul_right x hi]

lemma quartic_bound (x k q : ℤ) (hx : 3 ≤ x) (hk : x ≤ k) (hq : k < q*x)
    (div : x^3 ∣ 4*(9*(k*(k+1)-2*q)-3*q*(2*k+1)*x+q*(2*q+1)*x^2)) :
    x < 22*q^2 := by
  have hq2 : 2 ≤ q := by
    by_contra! hlt
    have hu : q ≤ 1 := by omega
    nlinarith
  have sq : 4*(9*(k*(k+1)-2*q)-3*q*(2*k+1)*x+q*(2*q+1)*x^2) =
      (6*k+3-2*q*x)^2 + 4*q*(q+1)*x^2 - 9 - 72*q := by ring
  rw [sq] at div
  have pos : 0 < (6*k+3-2*q*x)^2 + 4*q*(q+1)*x^2 - 9 - 72*q := by
    have h1 : 9 ≤ x^2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*q*(q+1) by positivity)
    nlinarith [sq_nonneg (6*k+3-2*q*x)]
  have lo : -(4*q*x) < 6*k+3-2*q*x := by nlinarith
  have hi : 6*k+3-2*q*x < 4*q*x := by linarith [show k+1 ≤ q*x by omega]
  have sqL : (6*k+3-2*q*x)^2 < (4*q*x)^2 := by nlinarith
  have up : 4*q*(q+1)*x^2 ≤ 6*q^2*x^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
    nlinarith
  have le := Int.le_of_dvd pos div
  apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
  nlinarith only [le,up,sqL,hq2]

lemma avoid_three (n : ℕ) (h : IsSquare (-1 : ZMod n)) : n%4 ≠ 3 := by
  obtain ⟨a,b,rfl⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one h
  have sqmod (v : ℕ) : v^2%4 = 0 ∨ v^2%4 = 1 := by
    rw [Nat.pow_mod]
    have : v%4 = 0 ∨ v%4 = 1 ∨ v%4 = 2 ∨ v%4 = 3 := by omega
    rcases this with e|e|e|e <;> rw [e] <;> decide
  rw [Nat.add_mod]
  have := sqmod a
  have := sqmod b
  omega

lemma avoid_two (x z b k : ℕ) (hz : z = 1+k*x) (hk : k ≡ b [MOD x])
    (hd : z ∣ x^(b+1)+1) (hm : (x:ZMod (x+z))^b = (-1:ZMod (x+z))^(b+1)) :
    x%4 ≠ 2 := by
  intro he
  have even := hk.of_dvd (show 2 ∣ x by omega)
  unfold Nat.ModEq at even
  have hx : x ≡ 2 [MOD 4] := he
  have hz4 := (hx.mul_left k).add_left 1
  rw [← hz] at hz4
  unfold Nat.ModEq at hz4
  obtain ⟨m,hm'⟩ : ∃ m : ℕ, b=2*m ∨ b=2*m+1 := ⟨b/2,by omega⟩
  rcases hm' with ev|od
  · have hs : IsSquare (-1 : ZMod (x+z)) := by
      refine ⟨(x:ZMod (x+z))^m,?_⟩
      rw [← sq,← pow_mul, mul_comm m 2, ← ev,hm,pow_succ,ev,pow_mul,neg_sq,one_pow,one_pow,one_mul]
    exact avoid_three _ hs (by omega)
  · have hs : IsSquare (-1 : ZMod z) := by
      refine ⟨(x:ZMod z)^(m+1),?_⟩
      rw [← sq,← pow_mul,show (m+1)*2=b+1 by omega,← Nat.cast_pow]
      have hv := (ZMod.natCast_eq_zero_iff (x^(b+1)+1) z).mpr hd
      rw [Nat.cast_add,Nat.cast_one] at hv
      exact (eq_neg_of_add_eq_zero_left hv).symm
    exact avoid_three _ hs (by omega)

lemma min_base (x z b k : ℕ) (hx : 0 < x) (hz : x < z) (hb : 3 ≤ b)
    (hz' : z = 1+k*x) (hk : k ≡ b [MOD x])
    (hd : z ∣ x^(b+1)+1) (hm : (x:ZMod (x+z))^b = (-1:ZMod (x+z))^(b+1))
    (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) : 3 ≤ x := by
  have := avoid_two x z b k hz' hk hd hm
  by_contra! hsmall
  have one : x = 1 := by omega
  subst x
  rw [one_pow] at hd
  have := Nat.le_of_dvd (by decide : 0 < 1+1) hd
  have two : z = 2 := by omega
  rw [two] at h
  have hi (n : ℕ) (hn : 3 ≤ n) : 2^(n+1) < 3^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ 2 (n+1),pow_succ 3 n]; omega
  norm_num only [one_pow,show 1+2=3 by decide] at h
  have := hi b hb
  omega

lemma growth (q : ℕ) (hq : 64 ≤ q) :
    3*(22*q^2)^2*15^q ≤ 22^q := by
  induction q,hq using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 15 n,pow_succ 22 n]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16^4)
    calc
      _ = 15*3*22^2*(16*(n+1))^4*15^n := by ring
      _ ≤ 15*3*22^2*(17*n)^4*15^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = (15*17^4)*(3*(22*n^2)^2*15^n) := by ring
      _ ≤ (16^4*22)*22^n := Nat.mul_le_mul (by decide) ih
      _ = _ := by ring

lemma short_range (x z b k q : ℕ) (hx : 3 ≤ x) (hz : z = 1+k*x) (hk : k ≤ 2*x)
    (hq : x < 22*q^2) (hb : b = k+q*x) (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    q < 64 := by
  have hz' : 7*z ≤ 15*x^2 := by nlinarith
  have hr : 0 < (x:ℝ) := by exact_mod_cast show 0 < x by omega
  have hs : 0 < (z:ℝ) := by exact_mod_cast show 0 < z by omega
  have ht : 7*(z:ℝ) ≤ 15*(x:ℝ)^2 := by exact_mod_cast hz'
  have hi : (22:ℝ)/15 ≤ (1+(x:ℝ)/z)^x := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [show 0 < (x:ℝ)/z by positivity]) x)
    field_simp
    linarith
  have hh : ((x:ℝ)+z)^b < (z:ℝ)^(b+1) := by
    exact_mod_cast show (x+z)^b < z^(b+1) by have := Nat.pow_pos (by omega : 0 < x) (n:=b+(b+1));omega
  have big : ((22:ℝ)/15)^q < z := by
    calc
      _ ≤ ((1+(x:ℝ)/z)^x)^q := by gcongr
      _ = (1+(x:ℝ)/z)^(q*x) := by rw [← pow_mul,mul_comm q x]
      _ ≤ (1+(x:ℝ)/z)^b := pow_le_pow_right₀ (by simp; positivity) (by omega)
      _ < z := by
        rw [show 1+(x:ℝ)/z = ((x:ℝ)+z)/z by field_simp; ring,
          div_pow,div_lt_iff₀ (by positivity),← pow_succ']
        exact hh
  have upper : z ≤ 3*(22*q^2)^2 := by
    apply le_trans (show z ≤ 3*x^2 by nlinarith)
    gcongr
  by_contra! hge
  rw [div_pow,div_lt_iff₀ (by positivity)] at big
  have lt : 22^q < z*15^q := by exact_mod_cast big
  exact lt.not_ge ((Nat.mul_le_mul_right _ upper).trans (growth q hge))

lemma large_gap (x z b k : ℕ) (hx : 3 ≤ x) (hz : z = 1+k*x) (hk : 2*x < k)
    (hb : 3 ≤ b) (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    (z^(b+1)-(x+z)^b)*2^b < x*z^b := by
  have hlt : 2*x^2 < z := by nlinarith
  rw [← h, Nat.add_sub_cancel, show b+(b+1)=b*2+1 by omega, pow_succ,
    mul_comm b 2, pow_mul, mul_comm _ x, mul_assoc, ← mul_pow, mul_comm (x^2)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by omega)) (by omega)

lemma linear_second (x z b : ℕ) :
    ∃ r : ℕ, x*(x+z)^b = x^b*(x+b*z) + r*z^2 := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r*(x+z)+b*x^b, ?_⟩
    rw [pow_succ,← mul_assoc,hr,pow_succ x b]
    ring

lemma lift_z (x z b : ℕ) (hb : 3 ≤ b) (cop : x.Coprime z)
    (h : x^(b+(b+1)) + (x+z)^b = z^(b+1)) :
    z^2 ∣ x^(b+2) + x + b*z := by
  obtain ⟨r,hr⟩ := linear_second x z b
  have he : x^b*(x^(b+2)+x+b*z) + r*z^2 = x*z^(b+1) := by
    rw [← h, mul_add x,hr,show b+(b+1)=b+b+1 by omega]
    simp only [pow_add]
    ring
  apply (cop.symm.pow 2 b).dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_left (dvd_mul_left _ r)).mpr
  rw [he]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
/-- Finite congruence test, with no power comparison, up to twice a square. -/
def H1 : Prop :=
  ∀ q x k : ℕ, 2 ≤ q → q < 64 → 3 ≤ x → x%4 ≠ 2 → x < 22*q^2 →
    x ≤ k → k ≤ 2*x → k < q*x →
    (x:ℤ)^3 ∣ 4*(9*((k:ℤ)*(k+1)-2*q)-3*q*(2*k+1)*x+q*(2*q+1)*x^2) →
    let z := 1+k*x
    let b := k+q*x
    z ∣ x^(b+1)+1 → (x:ZMod (x+z))^b = (-1:ZMod (x+z))^(b+1) →
    ¬ z^2 ∣ x^(b+2) + x + b*z

/-- The large range has only one possible exponent. Test the exceptional
near-integer cases surviving the two local divisibilities and the quartic lift. -/
def H2 : Prop :=
  ∀ x k : ℕ, 3 ≤ x → x%4 ≠ 2 → 2*x < k →
    let z := 1+k*x
    let b := ⌊Real.log z / Real.log (1+(x:ℝ)/z)⌋₊
    let q := (b-k)/x
    b = k+q*x → k < q*x → x < 22*q^2 →
    (x:ℤ)^3 ∣ 4*(9*((k:ℤ)*(k+1)-2*q)-3*q*(2*k+1)*x+q*(2*q+1)*x^2) →
    z ∣ x^(b+1)+1 → (x:ZMod (x+z))^b = (-1:ZMod (x+z))^(b+1) →
    z^2 ∣ x^(b+2) + x + b*z →
    let gap := z^(b+1)-(x+z)^b
    0 < gap → gap*2^b < x*z^b → gap ≠ x^(b+(b+1))

theorem main : H1 → H2 → OMA.R_mo_262802_R2.H2 := by
  rintro finitecheck closecheck x z b hx hz hb hxb _ cop hd hm ⟨k,hz',hk⟩ h
  have lower := min_base x z b k hx hz hb hz' hk hd hm h
  have double := lift_z x z b hb cop h
  have two := avoid_two x z b k hz' hk hd hm
  by_cases small : k < x
  · exact small_k x z b k hx hz hb hxb small hz' hk hm h
  have tw := above_twice x z b k lower (by omega) hz' hb h
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' (by omega : k ≤ b)).mp hk
  have bq : b = k+q*x := by rw [mul_comm q,← hq];omega
  have qk : k < q*x := by omega
  have qq : 2 ≤ q := by
    by_contra! hlt
    have hu : q ≤ 1 := by omega
    nlinarith
  have he : (x:ℤ)^(b+(b+1)) + (1+((k:ℤ)+1)*x)^b = (1+(k:ℤ)*x)^(b+1) := by
    rw [hz',show x+(1+k*x)=1+(k+1)*x by ring] at h
    exact_mod_cast h
  have four := expand_four x k q b (by omega) hb (by exact_mod_cast bq) he
  have size : x < 22*q^2 := by
    exact_mod_cast quartic_bound x k q (by omega) (by omega) (by exact_mod_cast qk) four
  by_cases short : k ≤ 2*x
  · have range := short_range x z b k q lower hz' short size bq h
    have test := finitecheck q x k qq range lower two size (by omega) short qk four
    dsimp only at test
    rw [← hz',← bq] at test
    exact test hd hm double
  have hi : x^2 < z := by nlinarith
  have e := last_exponent x z b hx hi hxb h
  have e' : (b-k)/x = q := by rw [bq,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hx]
  have strong := large_gap x z b k lower hz' (by omega) hb h
  have test := closecheck x k lower two (by omega)
  dsimp only at test
  rw [← hz',e,e'] at test
  have gap : z^(b+1)-(x+z)^b = x^(b+(b+1)) := by rw [← h,Nat.add_sub_cancel]
  exact test bq qk size four hd hm double (by rw [gap]; positivity) strong gap

end OMA.R_mo_262802_R2_H2_R1
