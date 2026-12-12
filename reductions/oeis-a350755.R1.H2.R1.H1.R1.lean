import OMAReductions.R_oeis_a350755_R1_H2_R1

/-
# Excluding fifth powers at a decimal Kaprekar split

Write Y = 10^a - 1 when the width is 5a. Extracting Y from the cofactor
leaves h = 5 + tY. For 1 ≤ t ≤ 5 the factor h would divide the small
positive integer (5-t)^5 + t^5. For larger t the next congruence
t + 25k ≡ 10 (mod Y) contradicts upper and lower bounds. The case t=0
is excluded separately. This works for every a ≥ 5, including mixed widths.
Combining with the four small widths, no positive multiple of five occurs.

For the remaining prime powers m = r^(a+1) we also force m | k and
m | h-1 before separating squares from higher powers. The fixed-width
step at m = 25 and the prime-square cofactor congruence were discussed
by @Thetrial94 (note #691869) and @mattalldianhr (note #537923).
The factor extraction adapts the cube argument in oeis-a350755.R1.
Related work on widths divisible by 35, 55 or 65 appears in PR #259739.
-/

namespace KaprekarFive

/-- If h = 5 + tY divides the fifth cyclotomic value at Y + 1, then
h divides (5 - t)^5 + t^5 for t ≤ 5. -/
private theorem small_cofactor {Y h t : ℕ} (hy : 99999 ≤ Y)
    (ht : h = 5 + Y * t) (htpos : 0 < t) (htle : t ≤ 5)
    (hpow : (Y + 1)^5 ≡ 1 [MOD h]) : False := by
  let u := 5 - t
  have hu : u + t = 5 := Nat.sub_add_cancel htle
  have hs : t * (Y + 1) + u = h := by linarith only [ht, hu]
  have hd : h ∣ (t * (Y + 1))^5 + u^5 := by
    rw [← hs]
    exact Odd.nat_add_dvd_pow_add_pow _ _ ⟨2, rfl⟩
  have hx : (t * (Y + 1))^5 ≡ t^5 [MOD h] := by
    rw [mul_pow]
    simpa only [Nat.mul_one] using hpow.mul_left (t^5)
  have hd' : h ∣ t^5 + u^5 := Nat.modEq_zero_iff_dvd.mp
    ((hx.symm.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hpos : 0 < t^5 + u^5 := Nat.add_pos_left (Nat.pow_pos htpos) _
  have hle := Nat.le_of_dvd hpos hd'
  have htt := Nat.pow_le_pow_left htle 5
  have huu := Nat.pow_le_pow_left (show u ≤ 5 by omega) 5
  have hY := Nat.le_mul_of_pos_right Y htpos
  omega

/-- The first two nonconstant coefficients of the fifth cyclotomic value
control the size of the cofactor and of the quotient. -/
private theorem quotient_bound {Y h t k : ℕ} (hy : 99999 ≤ Y)
    (ht : h = 5 + Y * t)
    (he : Y^3 + 5*Y^2 + 10*Y + 10 = t + h^2*k) :
    8 * (t^2 * k) < 9 * Y := by
  have hsmall : 8 * (Y^3 + 5*Y^2 + 10*Y + 10) < 9 * Y^3 := by
    linarith only [hy, Nat.mul_le_mul_right Y hy, Nat.mul_le_mul_right (Y^2) hy]
  have hpow := Nat.pow_le_pow_left (show Y * t ≤ h by omega) 2
  have hmul := Nat.mul_le_mul_right k hpow
  have hh : Y^2 * (8 * (t^2 * k)) < Y^2 * (9 * Y) := by
    linarith only [he, hsmall, hmul, Nat.zero_le t]
  exact Nat.lt_of_mul_lt_mul_left hh

/-- The fifth-power obstruction, independent of the original decimal base. -/
theorem residual {Y h k : ℕ} (hy : 99999 ≤ Y) (_hh : 0 < h) (hk : 0 < k)
    (he : Y^4 + 5*Y^3 + 10*Y^2 + 10*Y + 5 = h + Y*h^2*k) : False := by
  have hmod : h ≡ 5 [MOD Y] := by
    calc
      h ≡ Y * (h^2*k) + h [MOD Y] := Nat.ModEq.modulus_mul_add.symm
      _ = Y * (Y^3 + 5*Y^2 + 10*Y + 10) + 5 := by linarith only [he]
      _ ≡ 5 [MOD Y] := Nat.ModEq.modulus_mul_add
  let t := h / Y
  have ht : h = 5 + Y * t := by
    have hm : h % Y = 5 := Eq.trans hmod (Nat.mod_eq_of_lt (by omega : 5 < Y))
    exact (Nat.mod_add_div h Y).symm.trans (congrArg (· + Y * t) hm)
  have hq : Y^3 + 5*Y^2 + 10*Y + 10 = t + h^2*k := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < Y)
    linarith only [he, ht]
  have htpos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro ht0
    have hh5 : h = 5 := by simpa [ht0] using ht
    rw [hh5, ht0] at hq
    have hd : 5 ∣ Y^3 := by omega
    obtain ⟨z, rfl⟩ := Nat.prime_five.dvd_of_dvd_pow hd
    have hbad : 25 * (5*z^3 + 5*z^2 + 2*z) + 10 = 25*k := by linarith only [hq]
    omega
  have ht6 : 6 ≤ t := by
    by_contra! hlt
    have hpow : (Y + 1)^5 ≡ 1 [MOD h] := by
      rw [show (Y + 1)^5 = h * (Y + Y^2*h*k) + 1 by
        linarith only [congrArg (Y * ·) he]]
      exact Nat.ModEq.modulus_mul_add
    exact small_cofactor hy ht htpos (by omega) hpow
  have hb := quotient_bound hy ht hq
  have hkt := Nat.mul_le_mul_right k (Nat.pow_le_pow_left ht6 2)
  have ht2 := Nat.le_mul_of_pos_right (t^2) hk
  have ht8 : 8*t < Y := by
    by_contra! hle
    have ht9 : 9 ≤ t := by omega
    have hs : 9*t ≤ t^2 := by simpa only [sq] using Nat.mul_le_mul_right t ht9
    omega
  have hbnd : t + 25*k < Y := by omega
  have hm : t + 25*k ≡ 10 [MOD Y] := by
    calc
      t + 25*k ≡ t + h^2*k [MOD Y] := ((hmod.pow 2).mul_right k).symm.add_left _
      _ = Y^3 + 5*Y^2 + 10*Y + 10 := hq.symm
      _ = Y * (Y^2 + 5*Y + 10) + 10 := by ring
      _ ≡ 10 [MOD Y] := Nat.ModEq.modulus_mul_add
  rw [Nat.ModEq, Nat.mod_eq_of_lt hbnd, Nat.mod_eq_of_lt (by omega : 10 < Y)] at hm
  omega

end KaprekarFive

namespace KaprekarLift

/-- Geometric quotient of ((Y+1)^r-1) by Y, without division. -/
private def geom (Y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => geom Y n * (Y+1) + 1

theorem geom_mul (Y r : ℕ) : (Y+1)^r = 1 + Y * geom Y r := by
  induction r with
  | zero => simp [geom]
  | succ n ih => rw [pow_succ,ih,geom]; ring

theorem geom_mod (Y r : ℕ) : geom Y r % Y = r % Y := by
  induction r with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, show geom Y n * (Y+1) + 1 = (geom Y n + 1) + geom Y n * Y by ring,
        Nat.add_mul_mod_self_right, Nat.add_mod (geom Y n), ih, ← Nat.add_mod]

/-- Peel off the complete factor Y of the decimal cofactor. -/
theorem peel {Y r p s k : ℕ} (hy : r < Y) (hr : 2 ≤ r) (hp : p.Prime)
    (hk : 0 < k) (he : (Y+1)^r = 1 + p*s) (hcong : p = 1+s*k) :
    ∃ h t : ℕ, 0 < h ∧ s = Y*h ∧ h = r + Y*t ∧ geom Y r = p*h := by
  have hsp : s < p := by have := Nat.le_mul_of_pos_right s hk; omega
  have hyp : Y < p := by
    by_contra! hn
    have hle := Nat.pow_le_pow_right (by omega : 0 < Y+1) hr
    nlinarith [Nat.mul_le_mul hn (show s ≤ Y by omega)]
  have hfac : Y * geom Y r = p*s := by
    rw [geom_mul] at he
    exact Nat.add_left_cancel he
  have hd : p ∣ Y * geom Y r := ⟨s,hfac⟩
  have hg := (hp.dvd_mul.mp hd).resolve_left
    (fun h => (not_le.mpr hyp) (Nat.le_of_dvd (by omega) h))
  obtain ⟨h,hg⟩ := hg
  have hs : s = Y*h := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← hfac,hg]
    ring
  have hm := geom_mod Y r
  rw [hg,hcong,hs,show (1 + Y*h*k)*h = h + (h*k*h)*Y by ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at hm
  have hh := Nat.mod_add_div h Y
  rw [hm] at hh
  exact ⟨h,h/Y,by omega,hs,hh.symm,hg⟩

/-- All widths divisible by five and at least 25 are excluded, even mixed widths. -/
theorem no_fifth {a p s k : ℕ} (ha : 5 ≤ a) (hp : p.Prime) (hk : 0 < k)
    (he : 10^(a*5) = 1+p*s) (hcong : p=1+s*k) : False := by
  let Y := 10^a - 1
  have hb : 100000 ≤ 10^a := Nat.pow_le_pow_right (by decide : 0 < 10) ha
  have hy : 99999 ≤ Y := by unfold Y; omega
  have hid : 10^a = Y+1 := by unfold Y; omega
  rw [pow_mul,hid] at he
  obtain ⟨h,_,hh,hs,_,hg⟩ := peel (by omega : 5 < Y) (by decide) hp hk he hcong
  apply KaprekarFive.residual hy hh hk
  calc
    _ = geom Y 5 := by norm_num [geom]; ring
    _ = h + Y*h^2*k := by rw [hg,hcong,hs]; ring


/-- No Kaprekar prime has any positive splitting width divisible by five.
For the four small widths we use the previous even/cubic theorems and
the explicit factorization of 99999. -/
theorem no_five {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (h : ∃ q r : ℕ, r < 10^m ∧ p = q+r ∧ p^2 = q*10^m+r) : ¬5 ∣ m := by
  obtain ⟨s,k,_,hk,he,hcong⟩ := Kaprekar.parameters hp hm h
  have h2 := Kaprekar.no_two hp hm h
  have h3 := Kaprekar.no_three hp hm h
  rintro ⟨a,rfl⟩
  by_cases ha : 5 ≤ a
  · rw [Nat.mul_comm 5 a] at he
    exact no_fifth ha hp hk he hcong
  have ha1 : a = 1 := by omega
  subst a
  have hfac : 9*41*271 = p*s := by norm_num at he ⊢; omega
  have hd : p ∣ 9*41*271 := ⟨s,hfac⟩
  have hle : p ≤ 271 := by
    rcases hp.dvd_mul.mp hd with hd' | hd'
    · rcases hp.dvd_mul.mp hd' with hd'' | hd''
      · have := Nat.le_of_dvd (by decide : 0 < 9) hd''
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 41) hd''
        omega
    · exact Nat.le_of_dvd (by decide) hd'
  have hsp : s < p := by have := Nat.le_mul_of_pos_right s hk; omega
  have := Nat.mul_le_mul hle (show s ≤ 271 by omega)
  omega

/-- With prime-power width, the entire width divides k, since the
decimal cofactor cannot contain the base prime. -/
theorem width_dvd {r a p s k : ℕ} (hr : r.Prime) (hl : 7 ≤ r)
    (he : 10^(r^a) = 1+p*s) (hcong : p=1+s*k) (hd : r^a ∣ p-1) :
    ¬r ∣ s ∧ r^a ∣ k := by
  have hn : ¬r ∣ s := by
    intro h
    let : Fact r.Prime := ⟨hr⟩
    have hz := congrArg (fun n : ℕ => (n : ZMod r)) he
    rw [Nat.cast_pow, ZMod.pow_card_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff s r).mpr h, mul_zero, add_zero] at hz
    have h9 : r ∣ 9 := by
      apply (ZMod.natCast_eq_zero_iff 9 r).mp
      rw [show (9 : ℕ) = 10 - 1 by decide, Nat.cast_sub (by decide : 1 ≤ 10), hz,
        Nat.cast_one, sub_self]
    have h3 := hr.dvd_mul.mp (show r ∣ 3 * 3 from h9)
    have := Nat.le_of_dvd (by decide : 0 < 3) (h3.elim id id)
    omega
  rw [hcong, Nat.add_sub_cancel_left] at hd
  exact ⟨hn, ((hr.coprime_iff_not_dvd.mpr hn).pow_left a).dvd_of_dvd_mul_left hd⟩

/-- For m = r^(a+1), Euler's theorem reduces 10^m to 10^(r^a) even
modulo the full width m. Thus the residual cofactor is 1 modulo m. -/
theorem residual_mod {r a p s Y h : ℕ} (hr : r.Prime) (hl : 7 ≤ r)
    (he : 10^(r^(a+1)) = 1+p*s) (hd : r^(a+1) ∣ p-1)
    (hp : 0 < p) (hs : s = Y*h) (hy : 10^(r^a) = Y+1) (hn : ¬r ∣ s) :
    r^(a+1) ∣ h-1 := by
  let m := r^(a+1)
  have h10 : Nat.Coprime 10 m := by
    have hn10 : ¬r ∣ 10 := by
      intro h
      rcases hr.dvd_mul.mp (show r ∣ 2*5 from h) with h2|h5
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 5) h5
        omega
    exact (hr.coprime_iff_not_dvd.mpr hn10).symm.pow_right _
  have ht : m = r^a + m.totient := by
    unfold m
    rw [Nat.totient_prime_pow_succ hr, pow_succ]
    have h : r - 1 + 1 = r := Nat.sub_add_cancel hr.one_le
    nlinarith [congrArg (fun z => r^a * z) h]
  have hmod : 10^m ≡ 10^(r^a) [MOD m] := calc
    _ = 10^(r^a) * 10^m.totient := by rw [← pow_add, ← ht]
    _ ≡ 10^(r^a) * 1 [MOD m] := (Nat.ModEq.pow_totient h10).mul_left _
    _ = _ := Nat.mul_one _
  have hpm : 1 ≡ p [MOD m] := (Nat.modEq_iff_dvd' hp).mpr hd
  have hsm : s ≡ Y [MOD m] := by
    change 10^(r^(a+1)) ≡ _ [MOD m] at hmod
    rw [he,hy, Nat.add_comm Y] at hmod
    simpa only [one_mul] using (hpm.mul_right s).trans (hmod.add_left_cancel' 1)
  have hc : Nat.Coprime m Y := by
    apply Nat.Coprime.pow_left
    exact hr.coprime_iff_not_dvd.mpr (fun h => hn (h.trans (show Y ∣ s by rw [hs]; exact dvd_mul_right _ _)))
  rw [hs] at hsm
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.mul_sub, Nat.mul_one]
  exact hsm.symm.dvd'

/-- The residual equation has two positive unknowns t and l.
All powers of r in the width divide both k and h-1. -/
private def candidate (r a : ℕ) : Prop :=
  let Y := 10^(r^a) - 1
  let m := r^(a+1)
  ∃ t l : ℕ, 0 < t ∧ 0 < l ∧
    let h := r + Y*t
    let P := 1 + Y*h*(m*l)
    m ∣ h-1 ∧ P.Prime ∧ (Y+1)^r = 1 + Y*(P*h)

theorem normalize {r a p s k : ℕ} (hr : r.Prime) (hl : 7 ≤ r)
    (ha : 0 < a) (hp : p.Prime) (hk : 0 < k)
    (he : 10^(r^(a+1)) = 1+p*s) (hcong : p=1+s*k) (hd : r^(a+1) ∣ p-1) :
    candidate r a := by
  have hra : r ≤ r^a := by
    simpa using Nat.pow_le_pow_right hr.pos ha
  let Y := 10^(r^a) - 1
  have hy : r < Y := by
    unfold Y
    generalize r^a = u at hra ⊢
    cases u with
    | zero => omega
    | succ u =>
      rw [pow_succ]
      have : u < 10^u := Nat.lt_pow_self (by decide : 1 < (10:ℕ))
      omega
  have hid : 10^(r^a) = Y+1 := by unfold Y at *; omega
  have hf : (Y+1)^r = 1+p*s := by rw [← hid,← pow_mul,← pow_succ,he]
  obtain ⟨h,t,_,hs,ht,hg⟩ := peel hy hr.two_le hp hk hf hcong
  obtain ⟨hn, l,hlk⟩ := width_dvd hr hl he hcong hd
  have hdiv := residual_mod hr hl he hd hp.pos hs hid hn
  have htpos : 0 < t := by
    apply Nat.pos_of_ne_zero
    intro heq
    apply hn
    rw [hs,ht,heq,mul_zero,add_zero]
    exact dvd_mul_left _ _
  have hlpos : 0 < l := by
    apply Nat.pos_of_ne_zero
    intro h0
    simp [h0] at hlk
    omega
  refine ⟨t,l,htpos,hlpos,?_⟩
  change r^(a+1) ∣ (r+Y*t)-1 ∧ (1+Y*(r+Y*t)*(r^(a+1)*l)).Prime ∧
    (Y+1)^r = 1 + Y*((1+Y*(r+Y*t)*(r^(a+1)*l))*(r+Y*t))
  rw [← ht,← hs,← hlk,← hcong]
  exact ⟨hdiv,hp,by rw [geom_mul,hg]⟩

end KaprekarLift

namespace OMA.R_oeis_a350755_R1_H2_R1_H1_R1
open KaprekarLift

/-- The first layer: prime-square widths r². -/
def H1 : Prop := ∀ r : ℕ, r.Prime → 7 ≤ r → ¬ (
  let Y := 10^r - 1
  let m := r^2
  ∃ t l : ℕ, 0 < t ∧ 0 < l ∧
    let h := r + Y*t
    let P := 1 + Y*h*(m*l)
    m ∣ h-1 ∧ P.Prime ∧ (Y+1)^r = 1 + Y*(P*h))

/-- Higher powers r³, r⁴, ... . -/
def H2 : Prop := ∀ r a : ℕ, r.Prime → 7 ≤ r → 2 ≤ a → ¬ (
  let Y := 10^(r^a) - 1
  let m := r^(a+1)
  ∃ t l : ℕ, 0 < t ∧ 0 < l ∧
    let h := r + Y*t
    let P := 1 + Y*h*(m*l)
    m ∣ h-1 ∧ P.Prime ∧ (Y+1)^r = 1 + Y*(P*h))

theorem main : H1 → H2 → OMA.R_oeis_a350755_R1_H2_R1.H1 := by
  intro h1 h2 m p s k hm hc hpow hn2 hn3 hp _ _ hk he hcong _ _ _
  obtain ⟨r,b,hr,hb,rfl⟩ := (isPrimePow_nat_iff m).mp hpow
  cases b with
  | zero => omega
  | succ a =>
    have ha : 0 < a := by
      apply Nat.pos_of_ne_zero
      intro h0
      apply hc
      simpa [h0] using hr
    have hd : r ∣ r^(a+1) := by rw [pow_succ]; exact dvd_mul_left _ _
    have hr2 : r ≠ 2 := by intro h; subst r; exact hn2 hd
    have hr3 : r ≠ 3 := by intro h; subst r; exact hn3 hd
    have hr4 : r ≠ 4 := by intro h; subst r; exact (by decide : ¬Nat.Prime 4) hr
    have hr6 : r ≠ 6 := by intro h; subst r; exact (by decide : ¬Nat.Prime 6) hr
    by_cases hr5 : r = 5
    · subst r
      rw [pow_succ] at he
      have hl : 5 ≤ 5^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 5) ha
      exact KaprekarLift.no_fifth hl hp hk he hcong
    have hl : 7 ≤ r := by have := hr.two_le; omega
    have hdord : r^(a+1) ∣ p-1 := by
      let : Fact p.Prime := ⟨hp⟩
      have hten : (10 : ZMod p) ≠ 0 := by
        intro hz
        have hz' := congrArg (fun n : ℕ => (n : ZMod p)) he
        rw [Nat.cast_pow, Nat.cast_ofNat, hz, zero_pow (by omega : r^(a+1) ≠ 0),
          Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul,
          add_zero] at hz'
        exact zero_ne_one hz'
      rw [← KaprekarScout.orderOf_ten_eq_of_parameters hp (by omega : 0 < r^(a+1)) hk he hcong]
      exact ZMod.orderOf_dvd_card_sub_one hten
    have hcan := normalize hr hl ha hp hk he hcong hdord
    by_cases ha1 : a = 1
    · subst a
      apply h1 r hr hl
      simpa only [KaprekarLift.candidate, pow_one] using hcan
    · exact h2 r a hr hl (by omega) hcan

end OMA.R_oeis_a350755_R1_H2_R1_H1_R1
