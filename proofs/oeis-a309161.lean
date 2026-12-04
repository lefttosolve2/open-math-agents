import OMAStatements.S_oeis_a309161

namespace OMA.X_oeis_a309161

open OMA.S_oeis_a309161

theorem small_triple {a b c : ℕ} (h : IsOrderedMarkoffTriple a b c) (hc : c ≤ 2) :
    a = 1 ∧ b = 1 := by
  obtain ⟨ha, hab, hbc, he⟩ := h
  have hb : b ≤ 2 := hbc.trans hc
  have ha' : a ≤ 2 := hab.trans hb
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num at *

theorem twice_middle_lt {a b c : ℕ} (h : IsOrderedMarkoffTriple a b c) (hc : 3 ≤ c) :
    2 * b < c := by
  obtain ⟨ha, hab, hbc, he⟩ := h
  by_contra! hle
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have habZ : (a : ℤ) ≤ b := by exact_mod_cast hab
  have hbcZ : (b : ℤ) ≤ c := by exact_mod_cast hbc
  have hleZ : (c : ℤ) ≤ 2 * b := by exact_mod_cast hle
  have heZ : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = 3 * a * b * c := by exact_mod_cast he
  have hFirst : ((c : ℤ) - b) * (2 * b - c) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr hbcZ) (sub_nonneg.mpr hleZ)
  have hSecond : ((b : ℤ) - a) * (b + a) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr habZ) (by positivity)
  have hThird : ((a : ℤ) - 1) * (3 * b * c) ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr haZ) (by positivity)
  have hSum : ((c : ℤ) - b) * (2 * b - c) + (b - a) * (b + a) +
      (a - 1) * (3 * b * c) = 0 := by linear_combination -heZ
  have ha1 : a = 1 := by
    have hzero : ((a : ℤ) - 1) * (3 * b * c) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hh | hh
    · omega
    · have hbZ : (0 : ℤ) < b := by omega
      have hcZ : (0 : ℤ) < c := by omega
      exact False.elim ((show (0 : ℤ) < 3 * b * c by positivity).ne' hh)
  have hb1 : b = 1 := by
    have hzero : ((b : ℤ) - a) * (b + a) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hh | hh <;> omega
  omega

theorem descend {a b c : ℕ} (h : IsOrderedMarkoffTriple a b c) (hc : 3 ≤ c) :
    ∃ t : ℕ, 0 < t ∧ t < b ∧ c + t = 3 * a * b ∧
      a^2 + b^2 + t^2 = 3 * a * b * t := by
  have hlt := twice_middle_lt h hc
  obtain ⟨ha, hab, hbc, he⟩ := h
  have hprod : c * c < (3 * a * b) * c := by nlinarith
  have hpos : c < 3 * a * b := by
    by_contra! hh
    exact hprod.not_ge (Nat.mul_le_mul_right c hh)
  let t := 3 * a * b - c
  have hsum : c + t = 3 * a * b := by omega
  have hct : c * t = a^2 + b^2 := by nlinarith [congrArg (· * c) hsum]
  have htwo : 2 * b * b < c * b := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have haa : a * a ≤ b * b := Nat.mul_le_mul hab hab
  have ht : t < b := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left c hh]
  refine ⟨t, by omega, ht, hsum, ?_⟩
  nlinarith [congrArg (· * t) hsum]

theorem common_divisor {a b c : ℕ} (h : IsOrderedMarkoffTriple a b c)
    {r : ℕ} (ha : r ∣ a) (hb : r ∣ b) (hc : r ∣ c) : r = 1 := by
  induction c using Nat.strong_induction_on generalizing a b with
  | h c ih =>
    by_cases hs : c ≤ 2
    · rw [(small_triple h hs).1] at ha
      exact Nat.dvd_one.mp ha
    · have hlt := twice_middle_lt h (by omega)
      obtain ⟨t, ht, htb, he, htEq⟩ := descend h (by omega)
      have hd : r ∣ t := by
        have hAll : r ∣ 3 * a * b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 3) b
        rw [← he] at hAll
        exact (Nat.dvd_add_iff_right hc).mpr hAll
      by_cases hat : a ≤ t
      · apply ih b (by omega) (a := a) (b := t) _ ha hd hb
        exact ⟨h.1, hat, htb.le, by nlinarith⟩
      · apply ih b (by omega) (a := t) (b := a) _ hd ha hb
        exact ⟨ht, by omega, h.2.1, by nlinarith⟩

theorem coprime_entries {a b c : ℕ} (h : IsOrderedMarkoffTriple a b c) :
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  have he := h.2.2.2
  constructor
  · by_contra hn
    obtain ⟨r, hr, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hcd : r ∣ c^2 := by
      have hh : r ∣ a^2+b^2 := dvd_add (dvd_pow ha (by decide)) (dvd_pow hb (by decide))
      apply (Nat.dvd_add_iff_right hh).mpr
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 3) b) c
    exact hr.ne_one (common_divisor h ha hb (hr.dvd_of_dvd_pow hcd))
  · constructor
    · by_contra hn
      obtain ⟨r, hr, ha, hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have hbd : r ∣ b^2 := by
        have hh : r ∣ a^2+c^2 := dvd_add (dvd_pow ha (by decide)) (dvd_pow hc (by decide))
        apply (Nat.dvd_add_iff_right hh).mpr
        rw [show a^2+c^2+b^2 = 3*a*b*c by nlinarith]
        exact dvd_mul_of_dvd_right hc _
      exact hr.ne_one (common_divisor h ha (hr.dvd_of_dvd_pow hbd) hc)
    · by_contra hn
      obtain ⟨r, hr, hb, hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      have had : r ∣ a^2 := by
        have hh : r ∣ b^2+c^2 := dvd_add (dvd_pow hb (by decide)) (dvd_pow hc (by decide))
        apply (Nat.dvd_add_iff_right hh).mpr
        rw [show b^2+c^2+a^2 = 3*a*b*c by nlinarith]
        exact dvd_mul_of_dvd_right hc _
      exact hr.ne_one (common_divisor h (hr.dvd_of_dvd_pow had) hb hc)

theorem normalized_root {a b c : ℕ} (h : IsOrderedMarkoffTriple a b c) (hc : 3 ≤ c) :
    ∃ x : ℕ, (1 ≤ x ∧ x ≤ c/2 ∧ c ∣ x^2+1) ∧
      ((a : ZMod c) * x = b ∨ (b : ZMod c) * x = a) := by
  let : NeZero c := ⟨by omega⟩
  let : Fact (1 < c) := ⟨by omega⟩
  have hcop := (coprime_entries h).2.1
  have hunit := (ZMod.isUnit_iff_coprime a c).2 hcop
  let y : ZMod c := (a : ZMod c)⁻¹ * b
  have hy : (a : ZMod c) * y = b := by
    dsimp [y]
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one a hcop, one_mul]
  have he := congrArg (fun k : ℕ => (k : ZMod c)) h.2.2.2
  push_cast at he
  simp only [ZMod.natCast_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] at he
  have hY : y^2 + 1 = 0 := by
    apply (hunit.pow 2).mul_left_cancel
    rw [mul_zero, mul_add, ← mul_pow, hy, mul_one, add_comm]
    exact he
  have hy0 : y ≠ 0 := by
    intro hh
    simp [hh] at hY
  let : NeZero y := ⟨hy0⟩
  have hval := ZMod.val_lt y
  have hvalPos := ZMod.val_pos.mpr hy0
  have hq (z : ZMod c) (hz : z^2 + 1 = 0) : c ∣ z.val^2+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hz
  by_cases hlow : y.val ≤ c/2
  · refine ⟨y.val, ⟨hvalPos, hlow, hq _ hY⟩, Or.inl ?_⟩
    rwa [ZMod.natCast_zmod_val]
  · have hn := ZMod.val_neg_of_ne_zero y
    have hmY : (-y)^2 + 1 = 0 := by rwa [neg_sq]
    refine ⟨(-y).val, ⟨by omega, by omega, hq _ hmY⟩, Or.inr ?_⟩
    rw [ZMod.natCast_zmod_val]
    have hs : y^2 = -1 := eq_neg_of_add_eq_zero_left hY
    calc
      (b : ZMod c) * -y = -(a * y^2) := by rw [← hy]; ring
      _ = a := by simp [hs]

structure PairAt (c a b : ℕ) : Prop where
  left_pos : 0 < a
  right_pos : 0 < b
  left_small : 2 * a < c
  right_small : 2 * b < c
  coprime : a.Coprime b
  left_coprime : a.Coprime c
  right_coprime : b.Coprime c
  equation : a^2 + b^2 + c^2 = 3 * a * b * c

theorem PairAt.swap {c a b : ℕ} (h : PairAt c a b) : PairAt c b a :=
  ⟨h.right_pos, h.left_pos, h.right_small, h.left_small, h.coprime.symm,
    h.right_coprime, h.left_coprime, by nlinarith [h.equation]⟩

theorem ordered_to_pair {a b c : ℕ} (h : IsOrderedMarkoffTriple a b c) (hc : 3 ≤ c) :
    PairAt c a b := by
  have hm := twice_middle_lt h hc
  obtain ⟨h₁, h₂, h₃⟩ := coprime_entries h
  exact ⟨h.1, by have := h.2.1; have := h.1; omega, by have := h.2.1; omega,
    hm, h₁, h₂, h₃, h.2.2.2⟩

theorem pair_eq_of_aligned {a b d e c : ℕ} (hc : 3 ≤ c)
    (hab : PairAt c a b) (hde : PairAt c d e)
    {x : ZMod c} (hx : x ^ 2 + 1 = 0)
    (hax : (a : ZMod c) * x = b) (hdx : (d : ZMod c) * x = e) :
    a = d ∧ b = e := by
  let delta : ℤ := a * (e : ℤ) - b * (d : ℤ)
  let gamma : ℤ := a * (d : ℤ) - b * (e : ℤ)
  have hdelta : (c : ℤ) ∣ delta := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [delta]
    push_cast
    rw [← hax, ← hdx]
    ring
  obtain ⟨v, hv⟩ := hdelta
  have heq₁ : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 = 3*a*b*c := by
    exact_mod_cast hab.equation
  have heq₂ : (d : ℤ)^2 + (e : ℤ)^2 + (c : ℤ)^2 = 3*d*e*c := by
    exact_mod_cast hde.equation
  have hIdentity : (c : ℤ)^2 * (a*(b : ℤ)-d*(e : ℤ)) = gamma * delta := by
    dsimp [gamma, delta]
    linear_combination (a * (b : ℤ)) * heq₂ - (d * (e : ℤ)) * heq₁
  have hGammaV : gamma * v = c * (a*(b : ℤ)-d*(e : ℤ)) := by
    apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by omega)
    rw [hv] at hIdentity
    linear_combination -hIdentity
  have hGamma : (gamma : ZMod c) = 2 * a * d := by
    dsimp [gamma]
    push_cast
    rw [← hax, ← hdx]
    linear_combination -(a * d) * hx
  have hZero := congrArg (fun z : ℤ => (z : ZMod c)) hGammaV
  push_cast at hZero
  rw [hGamma, ZMod.natCast_self, zero_mul] at hZero
  have hUnit : IsUnit ((a : ZMod c) * d) :=
    ((ZMod.isUnit_iff_coprime a c).2 hab.left_coprime).mul
      ((ZMod.isUnit_iff_coprime d c).2 hde.left_coprime)
  have hTwoV : (2 * (v : ZMod c)) = 0 := by
    apply hUnit.mul_left_cancel
    calc
      (a * d : ZMod c) * (2 * (v : ZMod c)) = (2*a*d)*(v : ZMod c) := by ring
      _ = 0 := hZero
      _ = (a * d : ZMod c) * 0 := by rw [mul_zero]
  have hDvdV : (c : ℤ) ∣ 2 * v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact hTwoV
  have hDvdDelta : (c : ℤ)^2 ∣ 2 * delta := by
    obtain ⟨w, hw⟩ := hDvdV
    refine ⟨w, ?_⟩
    linear_combination 2 * hv + (c : ℤ) * hw
  have hsmallA : 2 * a < c := hab.left_small
  have hsmallB : 2 * b < c := hab.right_small
  have hsmallD : 2 * d < c := hde.left_small
  have hsmallE : 2 * e < c := hde.right_small
  have hAE : 2 * a * e < c*c := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsmallA hde.right_pos)
    exact Nat.mul_le_mul_left c (by omega)
  have hBD : 2 * b * d < c*c := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsmallB hde.left_pos)
    exact Nat.mul_le_mul_left c (by omega)
  have hAE' : 2 * (a : ℤ) * e < (c : ℤ)*c := by exact_mod_cast hAE
  have hBD' : 2 * (b : ℤ) * d < (c : ℤ)*c := by exact_mod_cast hBD
  have habs : |2 * delta| < (c : ℤ)^2 := by
    apply abs_lt.mpr
    dsimp [delta]
    constructor <;> nlinarith
  have hbound : (2 * delta).natAbs < ((c : ℤ)^2).natAbs := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (sq_nonneg (c : ℤ))]
    exact habs
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hDvdDelta hbound
  have hMul : a*e = b*d := by
    have hInt : (a : ℤ)*e = b*d := by dsimp [delta] at hz; linarith
    exact_mod_cast hInt
  have had : a ∣ d := hab.coprime.dvd_of_dvd_mul_left (hMul ▸ dvd_mul_right a e)
  have hda : d ∣ a := hde.coprime.dvd_of_dvd_mul_right
    (hMul.symm ▸ dvd_mul_left d b)
  have ha : a = d := Nat.dvd_antisymm had hda
  subst d
  exact ⟨rfl, by nlinarith [hab.left_pos]⟩

theorem uniqueness {c : ℕ} (hc : 3 ≤ c)
    (hr : ∃! x : ℕ, 1 ≤ x ∧ x ≤ c/2 ∧ c ∣ x^2+1)
    {a b d e : ℕ} (hab : IsOrderedMarkoffTriple a b c) (hde : IsOrderedMarkoffTriple d e c) :
    a = d ∧ b = e := by
  obtain ⟨x, hx, hu⟩ := hr
  obtain ⟨s, hs, hxs⟩ := normalized_root hab hc
  obtain ⟨t, ht, hxt⟩ := normalized_root hde hc
  have hsx := hu s hs
  have htx := hu t ht
  subst s
  subst t
  have hxZ : (x : ZMod c)^2 + 1 = 0 := by
    have hh := (ZMod.natCast_eq_zero_iff (x^2+1) c).2 hx.2.2
    push_cast at hh
    exact hh
  have hpair := ordered_to_pair hab hc
  have hpair' := ordered_to_pair hde hc
  rcases hxs with hxs | hxs <;> rcases hxt with hxt | hxt
  · exact pair_eq_of_aligned hc hpair hpair' hxZ hxs hxt
  · have h := pair_eq_of_aligned hc hpair hpair'.swap hxZ hxs hxt
    have := hab.2.1
    have := hde.2.1
    omega
  · have h := pair_eq_of_aligned hc hpair.swap hpair' hxZ hxs hxt
    have := hab.2.1
    have := hde.2.1
    omega
  · exact (pair_eq_of_aligned hc hpair.swap hpair'.swap hxZ hxs hxt).symm

end OMA.X_oeis_a309161

open OMA.S_oeis_a309161 OMA.X_oeis_a309161

theorem OMA.solution : type_of% @OMA.S_oeis_a309161.main := by
  intro n _ hn a b d e hab hde
  by_cases hc : 3 ≤ m n
  · exact uniqueness hc hn hab hde
  · obtain ⟨ha, hb⟩ := small_triple hab (by omega)
    obtain ⟨hd, he⟩ := small_triple hde (by omega)
    omega
