import OMAStatements.S_mo_470571

/-!
# Reduction of the even-integer comparison: all binary powers proved

For a binary-power-plus-one modulus M=2^L+1 and L≥2, write the residue
J(M)=Mc+b with 0≤b<M. The binomial expansion modulo M² and division of
2^L by L give two exact parity relations on c. We prove the quantitative
bound M<2 L²(c+1), implying J(M)≥2M for L≥4 (the four small exponents
are evaluated directly). Therefore the original inequality holds for all
n=2^a, a≥1, including cases where n^4+1 is composite.

The linked MathOverflow question 470555 treats Fermat-number exponents;
the present bound covers arbitrary binary exponents. The two remaining
hypotheses isolate non-binary-power even n, separating prime and
composite moduli n^4+1.
-/

namespace OMA.R_mo_470571_R1

open OMA.S_mo_470571

private theorem small_multiple {m x k : ℤ} (hm : 0 < m)
    (ha : -m < x) (hb : x < m) (he : x = m*k) : k = 0 := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have h := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hm.le
    nlinarith
  · exact hk
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hm.le
    nlinarith

private theorem positive_multiple_ge {t k : ℤ} (ht : 0 < t)
    (hk : 0 < t*k) : t ≤ t*k := by
  have hkp : 0 < k := by
    by_contra h
    have he := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)
    omega
  have he := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) ht.le
  simpa using he

/-- Pure integer arithmetic with the two possible parity congruences. -/
private theorem high_digit_arithmetic {l m c q r t u : ℤ}
    (hl : 2 ≤ l) (hm : 0 < m) (hc : 0 ≤ c) (hr0 : 0 ≤ r) (hr : r < l)
    (ht : 0 < t) (hu : 2 ≤ u)
    (hM : m = t*u+1) (hR : l*q+r+1=m) (hnot : ¬ l ∣ t)
    (hpar : (∃ k : ℤ, c+q*t=m*k) ∨ (∃ k : ℤ, c+1-q*t=m*k)) :
    m < 2*l*l*(c+1) := by
  let A := (r+1)*t
  have hlp : 0 < l := by omega
  have hAt : A ≤ l*t := mul_le_mul_of_nonneg_right (by omega) ht.le
  have hAp : 0 < A := by dsimp [A]; positivity
  have htm : t < m-1 := by
    have h := mul_le_mul_of_nonneg_left hu ht.le
    nlinarith
  have hCc : 0 < l*(c+1) := by positivity
  have hlc : 0 ≤ l*c := by positivity
  by_contra hbad'
  have hbad : 2*l*l*(c+1) ≤ m := le_of_not_gt hbad'
  have hC2 : 2*(l*(c+1)) ≤ m := by
    have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ l by omega)
      (show 0 ≤ 2*l*(c+1) by positivity)
    nlinarith
  have hlcm : l*c < m := by nlinarith
  rcases hpar with ⟨k,hk⟩ | ⟨k,hk⟩
  · let h := t-l*k
    have heq : A-l*c = m*h := by
      dsimp [A,h]
      linear_combination t*hR - l*hk
    have h0 : h ≠ 0 := by
      intro hh
      apply hnot
      refine ⟨k,?_⟩
      dsimp [h] at hh
      omega
    have hA : m ≤ A := by
      by_contra hh
      have hh' : A < m := lt_of_not_ge hh
      exact h0 (small_multiple hm (by omega) (by omega) heq)
    have hhpos : 0 < h := by
      by_contra hh
      have hmul := mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_gt hh)
      omega
    have hhlt : h < l := by
      have hA' : A < l*m :=
        lt_of_le_of_lt hAt (mul_lt_mul_of_pos_left (by omega : t < m) hlp)
      refine lt_of_mul_lt_mul_left ?_ hm.le
      nlinarith
    have hdiv : h+l*c = t*((r+1)-u*h) := by
      dsimp [A] at heq
      linear_combination -heq - h*hM
    have htdiv : t ≤ h+l*c := by
      rw [hdiv]
      apply positive_multiple_ge ht
      rw [←hdiv]
      omega
    have htlarge : 2*l*(c+1) ≤ t := by
      refine le_of_mul_le_mul_left ?_ hlp
      nlinarith
    nlinarith
  · let h := t+l*k
    have heq : A+l*(c+1) = m*h := by
      dsimp [A,h]
      linear_combination t*hR + l*hk
    have hhpos : 0 < h := by
      by_contra hh
      have hmul := mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_gt hh)
      omega
    have hhlt : h < l*(c+1) := by
      have hA' : A < l*(m-1) :=
        lt_of_le_of_lt hAt (mul_lt_mul_of_pos_left htm hlp)
      have hcc : l ≤ l*(c+1) := by nlinarith [mul_nonneg hlp.le hc]
      have hprod := mul_le_mul_of_nonneg_right hcc (show 0 ≤ m-1 by omega)
      refine lt_of_mul_lt_mul_left ?_ hm.le
      nlinarith
    have hmle : m ≤ m*h := by
      simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ h by omega) hm.le
    have htlarge : l*(c+1) ≤ t := by
      refine le_of_mul_le_mul_left ?_ (show 0 < 2*l by positivity)
      nlinarith
    have hdiv : l*(c+1)-h = t*(u*h-(r+1)) := by
      dsimp [A] at heq
      linear_combination heq + h*hM
    have htdiv : t ≤ l*(c+1)-h := by
      rw [hdiv]
      apply positive_multiple_ge ht
      rw [←hdiv]
      omega
    omega

private theorem one_sub_pow_of_sq_zero {R : Type*} [CommRing R] (x : R)
    (hx : x*x=0) (q : ℕ) : (1-x)^q=1-(q:R)*x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    calc
      (1-(q:R)*x)*(1-x) = 1-((q:R)+1)*x+(q:R)*(x*x) := by ring
      _ = 1-((q:R)+1)*x := by rw [hx,mul_zero,add_zero]

/-- For every L≥2, the upper base-M digit of J(M), M=2^L+1,
has the stronger uniform quantitative lower bound M < 2 L² (c+1). -/
theorem binary_high_digit_bound (L : ℕ) (hL : 2 ≤ L) :
    2^L+1 < 2*L*L*(J (2^L+1)/(2^L+1)+1) := by
  let E := 2^L
  let M := E+1
  let q := E/L
  let r := E%L
  let t := 2^r
  let u := 2^(L-r)
  let c := J M/M
  let b := J M%M
  have hLp : 0 < L := by omega
  have hM : 0 < M := by dsimp [M,E]; positivity
  have hE : L*q+r=E := by
    simpa [q,r,Nat.mul_comm] using Nat.div_add_mod E L
  have hr : r < L := Nat.mod_lt _ hLp
  have ht : 0 < t := by dsimp [t]; positivity
  have htM : t < M := by
    have he : t < E := Nat.pow_lt_pow_right (by decide : 1 < 2) hr
    dsimp [M]
    omega
  have htu : t*u=E := by
    dsimp [t,u,E]
    rw [←pow_add,Nat.add_sub_of_le hr.le]
  have hu : 2 ≤ u := by
    have hh : 1 ≤ L-r := by omega
    simpa [u] using Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have hnot : ¬ (L:ℤ) ∣ (t:ℤ) := by
    intro hd
    have hd' : L ∣ t := Int.natCast_dvd_natCast.mp hd
    have hdE : L ∣ E := hd'.trans ⟨u,htu.symm⟩
    have hr0 : r=0 := Nat.mod_eq_zero_of_dvd hdE
    have ht1 : t=1 := by simp [t,hr0]
    rw [ht1] at hd'
    have h1 := Nat.dvd_one.mp hd'
    omega
  have hJc : M*c+b=J M := by
    simpa [c,b,Nat.mul_comm] using Nat.div_add_mod (J M) M
  have hb : b < M := Nat.mod_lt _ hM
  let R := ZMod (M^2)
  have hJv : J M=(2^E-1)%M^2 := by simp [J,M]
  have hJcast : (J M : R) = ((2^E-1 : ℕ) : R) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    rw [hJv]
    exact Nat.mod_modEq _ _
  have hJpow : (J M:R)+1=(2:R)^E := by
    rw [hJcast,Nat.cast_sub (Nat.one_le_pow E 2 (by decide)),Nat.cast_pow,Nat.cast_one]
    ring
  have hMsq : (M:R)*(M:R)=0 := by
    rw [←Nat.cast_mul,show M*M=M^2 by ring]
    exact ZMod.natCast_self _
  have hcastM : (M:R) = (2:R)^L+1 := by
    change ((2^L+1 : ℕ):R)=(2:R)^L+1
    push_cast
    rfl
  have hML : (2:R)^L=(M:R)-1 := by
    rw [hcastM]
    ring
  have htc : (2:R)^r=(t:R) := by simp [t]
  have hpow : (J M:R)+1=(-1:R)^q*(1-(q:R)*(M:R))*(t:R) := by
    calc
      (J M:R)+1=(2:R)^E := hJpow
      _=((2:R)^L)^q*(2:R)^r := by rw [←hE,pow_add,pow_mul]
      _=((M:R)-1)^q*(t:R) := by rw [hML,htc]
      _=(-1:R)^q*(1-(q:R)*(M:R))*(t:R) := by
        rw [show (M:R)-1=(-1:R)*(1-(M:R)) by ring,mul_pow,
          one_sub_pow_of_sq_zero (M:R) hMsq q]
  have hJz : (M:ℤ)*(c:ℤ)+(b:ℤ)=(J M:ℤ) := by exact_mod_cast hJc
  have hpar : (∃ k : ℤ, (c:ℤ)+(q:ℤ)*(t:ℤ)=(M:ℤ)*k) ∨
      (∃ k : ℤ, (c:ℤ)+1-(q:ℤ)*(t:ℤ)=(M:ℤ)*k) := by
    rcases Nat.even_or_odd q with he | ho
    · left
      have hp : (J M:R)+1=(1-(q:R)*(M:R))*(t:R) := by
        simpa [he.neg_one_pow] using hpow
      have hcast :
          (((1-(q:ℤ)*(M:ℤ))*(t:ℤ) : ℤ) : R) =
            (((J M:ℤ)+1 : ℤ) : R) := by
        change (Int.castRingHom R) ((1-(q:ℤ)*(M:ℤ))*(t:ℤ)) =
          (Int.castRingHom R) ((J M:ℤ)+1)
        simp only [map_mul,map_sub,map_add,map_one,map_natCast]
        exact hp.symm
      obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (M^2)).mp hcast
      push_cast at hk
      have hmul : (b:ℤ)+1-(t:ℤ)=(M:ℤ)*((M:ℤ)*k-(c:ℤ)-(q:ℤ)*(t:ℤ)) := by
        linear_combination hk+hJz
      have hz := small_multiple (by exact_mod_cast hM : 0 < (M:ℤ))
        (by omega : -(M:ℤ) < (b:ℤ)+1-(t:ℤ))
        (by omega : (b:ℤ)+1-(t:ℤ)<(M:ℤ)) hmul
      exact ⟨k,by omega⟩
    · right
      have hp : (J M:R)+1=((q:R)*(M:R)-1)*(t:R) := by
        rw [hpow,ho.neg_one_pow]
        ring
      have hcast :
          ((((q:ℤ)*(M:ℤ)-1)*(t:ℤ) : ℤ) : R) =
            (((J M:ℤ)+1 : ℤ) : R) := by
        simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_natCast]
        exact hp.symm
      obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (M^2)).mp hcast
      push_cast at hk
      have hmul : (b:ℤ)+1+(t:ℤ)-(M:ℤ)=(M:ℤ)*
          ((M:ℤ)*k-(c:ℤ)+(q:ℤ)*(t:ℤ)-1) := by
        linear_combination hk+hJz
      have hz := small_multiple (by exact_mod_cast hM : 0 < (M:ℤ))
        (by omega : -(M:ℤ) < (b:ℤ)+1+(t:ℤ)-(M:ℤ))
        (by omega : (b:ℤ)+1+(t:ℤ)-(M:ℤ)<(M:ℤ)) hmul
      exact ⟨k,by omega⟩
  have hMZ : (M:ℤ)=(t:ℤ)*(u:ℤ)+1 := by
    exact_mod_cast (show M=t*u+1 by rw [htu] <;> rfl)
  have hRZ : (L:ℤ)*(q:ℤ)+(r:ℤ)+1=(M:ℤ) := by
    exact_mod_cast (show L*q+r+1=M by rw [hE] <;> rfl)
  have hh := high_digit_arithmetic (by exact_mod_cast hL) (by exact_mod_cast hM)
    (by positivity : 0 ≤ (c:ℤ)) (by positivity : 0 ≤ (r:ℤ))
    (by exact_mod_cast hr) (by exact_mod_cast ht) (by exact_mod_cast hu)
    hMZ hRZ hnot hpar
  exact_mod_cast hh

private theorem pow_two_gt_square (L : ℕ) (hL : 8 ≤ L) :
    4*L^2 < 2^L+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hL
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hs : 8 ≤ 8+k := by omega
    have hh : 4*(8+k)^2 ≤ 2^(8+k) := by
      have h := ih hs
      omega
    have he : 2^(8+(k+1))=2^(8+k)*2 := by rw [Nat.add_succ,pow_succ]
    rw [he]
    have hsq : 4*(8+(k+1))^2 ≤ 8*(8+k)^2 := by nlinarith
    omega

/-- The remainder is at least twice the modulus for every binary-power-plus-one
modulus with exponent at least four. -/
theorem binary_remainder_lower (L : ℕ) (hL : 4 ≤ L) :
    2*(2^L+1) ≤ J (2^L+1) := by
  by_cases h8 : 8 ≤ L
  · let M := 2^L+1
    let c := J M/M
    have hh : M < 2*L*L*(c+1) := binary_high_digit_bound L (by omega)
    have hpow : 4*L^2 < M := pow_two_gt_square L h8
    have hc : 2 ≤ c := by
      by_contra h
      have hc' : c+1 ≤ 2 := by omega
      have hm := Nat.mul_le_mul_left (2*L*L) hc'
      nlinarith
    have hd : M*c+(J M)%M=J M := by
      simpa [c,Nat.mul_comm] using Nat.div_add_mod (J M) M
    calc
      2*M≤M*c := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left M hc
      _≤J M := by omega
  · interval_cases L <;> norm_num [J]

/-- Complete infinite family n=2^a, a≥1, of the original root conjecture. -/
theorem power_two_case (a : ℕ) (ha : 1 ≤ a) :
    J ((2^a)^2+1) < J ((2^a)^4+1) := by
  have hL : 4 ≤ a*4 := by omega
  have hbig := binary_remainder_lower (a*4) hL
  rw [pow_mul] at hbig
  have hsmall : J ((2^a)^2+1)<((2^a)^2+1)^2 := Nat.mod_lt _ (by positivity)
  have hcomp : ((2^a)^2+1)^2 ≤ 2*((2^a)^4+1) := by
    exact_mod_cast (show (((2^a:ℕ):ℤ)^2+1)^2≤2*(((2^a:ℕ):ℤ)^4+1) by
      nlinarith [sq_nonneg (((2^a:ℕ):ℤ)^2-1)])
  exact lt_of_lt_of_le hsmall (hcomp.trans hbig)


/-- Remaining non-binary-power even n for which n^4+1 is prime. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (∀ a : ℕ, n ≠ 2^a) →
    (n^4+1).Prime → J (n^2+1) < J (n^4+1)

/-- Remaining non-binary-power even n for which n^4+1 is composite. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (∀ a : ℕ, n ≠ 2^a) →
    ¬ (n^4+1).Prime → J (n^2+1) < J (n^4+1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_470571.main := by
  intro h1 h2 n hn he
  by_cases hp : ∃ a : ℕ, n=2^a
  · obtain ⟨a,ha⟩ := hp
    subst n
    have hapos : a≠0 := by
      intro hz
      subst a
      norm_num at hn
    exact power_two_case a (by omega)
  · have hnp : ∀ a : ℕ, n≠2^a := fun a ha=>hp ⟨a,ha⟩
    by_cases hm : (n^4+1).Prime
    · exact h1 n hn he hnp hm
    · exact h2 n hn he hnp hm


end OMA.R_mo_470571_R1
