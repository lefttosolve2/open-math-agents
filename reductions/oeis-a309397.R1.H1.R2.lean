import OMAReductions.R_oeis_a309397_R1
import Mathlib

/-! # A binomial scaling criterion for the prime power case of A309397

The accepted first reduction of this step identifies the precise harmonic
obstruction. We use that theorem, including its proof, and transform the
obstruction into a question about scaling Pascal's triangle.

For p at least seven we prove a formula for the effect of scaling any entry
modulo p⁶. The error is controlled by two coefficients. The first is p times
the harmonic sum and the second is killed by p. The second drops out on the
conic a²+ab+b² ≡ 1. For every prime above seven we exhibit positive a,b on
that conic with sum below p, by using the point (3/7,5/7) or its negative.
A single such comparison is equivalent to the harmonic condition. The
theorem digit_test gives an alternative involving just two fixed entries.

We separate the case of uniform scaling from the case of a nonzero central
error of exact order five. No prime search bound is assumed. The theorem
sharp proves the reverse implication as well.
-/

namespace OMA.R_oeis_a309397_R1_H1_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a309397.R1.H1.R1.lean#L27-L464 (via LTS Wiki)
namespace PrimeUnitSum

private theorem sum_unit_squares {R : Type*} [CommRing R] [Fintype Rˣ]
    (two : IsUnit (2:R)) (three : IsUnit (3:R)) : (∑ u : Rˣ, (u:R)^2) = 0 := by
  classical
  let s : R := ∑ u : Rˣ, (u:R)^2
  have perm := Equiv.sum_comp (Equiv.mulLeft two.unit) (fun u : Rˣ => (u:R)^2)
  change (∑ u : Rˣ, ((two.unit*u:Rˣ):R)^2) = s at perm
  simp only [Units.val_mul, IsUnit.unit_spec, mul_pow, ←Finset.mul_sum] at perm
  have zero : (3:R)*s = 0 := by linear_combination perm
  exact three.mul_right_inj.mp (by simpa only [mul_zero] using zero)

theorem square_zero (p a : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (ha : 0 < a) :
    (∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), ((k : ZMod (p^a))⁻¹)^2) = 0 := by
  classical
  have prime : p.Prime := Fact.out
  let : NeZero (p^a) := ⟨pow_ne_zero a prime.ne_zero⟩
  let R := ZMod (p^a)
  have hu (k : ℕ) : IsUnit (k : R) ↔ ¬p∣k := ZMod.isUnit_natCast_iff_not_dvd_pow prime ha
  have two : IsUnit (2:R) := (hu 2).2 (by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  have three : IsUnit (3:R) := (hu 3).2 (by intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)
  have reindex : (∑ u : Rˣ, ((u:R)⁻¹)^2) =
      ∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), ((k:R)⁻¹)^2 := by
    apply Finset.sum_bij (fun (u : Rˣ) _ => (u:R).val)
    · intro u _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), (hu _).1 ?_⟩
      exact (ZMod.natCast_zmod_val (u : ZMod (p^a))).symm ▸ u.isUnit
    · intro u _ v _ h
      exact Units.ext (ZMod.val_injective _ h)
    · intro k hk
      obtain ⟨bnd,hk⟩ := Finset.mem_filter.mp hk
      have unit := (hu k).2 hk
      exact ⟨unit.unit,Finset.mem_univ _,by rw [IsUnit.unit_spec,ZMod.val_natCast_of_lt (Finset.mem_range.mp bnd)]⟩
    · intro u _
      rw [ZMod.natCast_zmod_val]
  rw [←reindex]
  have changeInv (u : Rˣ) : ((u:R)⁻¹)^2 = ((u⁻¹:Rˣ):R)^2 :=
    congrArg (· ^ 2) (ZMod.inv_coe_unit u)
  simp_rw [changeInv]
  exact (Equiv.sum_comp (Equiv.inv Rˣ) (fun u : Rˣ => (u:R)^2)).trans (sum_unit_squares two three)

end PrimeUnitSum

namespace PrimeUnitSum
open Finset

theorem member {p a k : ℕ} (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : k < p^a ∧ ¬p∣k :=
  ⟨mem_range.mp (mem_filter.mp hk).1, (mem_filter.mp hk).2⟩

theorem member_pos {p a k : ℕ} (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : 0<k := by
  have h := (member hk).2
  by_contra! he
  simp [show k=0 by omega] at h

theorem reflect {p a k : ℕ} (ha : 0<a) (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : p^a-k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)) := by
  obtain ⟨hlt, hn⟩ := member hk
  have hpos := member_pos hk
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
  intro hd
  have hp : p∣p^a := dvd_pow_self _ (by omega)
  exact hn (by simpa [Nat.sub_sub_self hlt.le] using Nat.dvd_sub hp hd)

theorem denom_dvd {p a k : ℕ} (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) : k ∣ ((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) :=
  dvd_prod_of_mem id hk

theorem p_not_dvd_denom (p a : ℕ) [Fact p.Prime] : ¬p∣((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) := by
  apply (Nat.prime_iff.mp (Fact.out : p.Prime)).not_dvd_finsetProd
  exact fun k hk => (member hk).2

theorem denom_pos (p a : ℕ) : 0<((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) := Finset.prod_pos (fun _ h => member_pos h)

theorem odd_weight (p a : ℕ) [Fact p.Prime] (hp : 3≤p) :
    padicValRat p ((2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2)=0 := by
  have he : ¬ p∣2 := fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd; omega
  have hh : padicValRat p (2:ℚ)=0 := by
    change padicValRat p ((2:ℕ):ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd he, Nat.cast_zero]
  rw [padicValRat.mul (by norm_num) (by exact_mod_cast (pow_pos (denom_pos p a) 2).ne'),
    hh, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (p_not_dvd_denom p a)]
  simp

theorem sum_reflect {p a : ℕ} (ha : 0<a) (f : ℕ → ℚ) :
    (∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), f (p^a-k)) = ∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), f k := by
  apply sum_nbij' (fun k => p^a-k) (fun k => p^a-k) (fun _ => reflect ha) (fun _ => reflect ha)
  · intro k hk; exact Nat.sub_sub_self (member hk).1.le
  · intro k hk; exact Nat.sub_sub_self (member hk).1.le
  · intro _ _; rfl

theorem pair_identity (p a : ℕ) (ha : 0<a) :
    ((2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2) * (∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹) = (p^a:ℕ) * (((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ):ℚ) := by
  have reflected :=  sum_reflect (p:=p) ha (fun k => (k:ℚ)⁻¹)
  push_cast only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = (∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), ((k:ℚ)⁻¹+((p^a-k:ℕ):ℚ)⁻¹))*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2 := by
      rw [sum_add_distrib, reflected]; ring
    _ = _ := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro k hk
      have h := member hk
      have hk' : (k:ℚ) ≠ 0 := by exact_mod_cast (member_pos hk).ne'
      have hl' : ((p^a-k:ℕ):ℚ) ≠ 0 := by exact_mod_cast (member_pos (reflect ha hk)).ne'
      rw [Nat.cast_div (denom_dvd hk) hk', Nat.cast_div (denom_dvd (reflect ha hk)) hl']
      have he : (k:ℚ) + ((p^a-k:ℕ):ℚ) = ((p^a:ℕ):ℚ) := by exact_mod_cast Nat.add_sub_of_le h.1.le
      rw [← he]
      field_simp
      ring

theorem harmonic_pos (p a : ℕ) [Fact p.Prime] (ha : 0<a) : 0<(∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h : 1 ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)) := mem_filter.mpr ⟨mem_range.mpr (one_lt_pow₀ hp (by omega)), by
    intro hd; have := Nat.le_of_dvd Nat.one_pos hd; omega⟩
  apply Finset.sum_pos' (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg k))
  exact ⟨1,h,by norm_num⟩

theorem pair_val_eq (p a : ℕ) [Fact p.Prime] (hp : 3≤p) (ha : 0<a) :
    padicValRat p ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹)) = a+(padicValNat p (((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ)):ℤ) := by
  have hw : (2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2 ≠ 0 := by
    have h : 0<(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ) := by exact_mod_cast denom_pos p a
    positivity
  have hu := (harmonic_pos p a ha).ne'
  have hN : ((p^a:ℕ):ℚ)≠0 := by exact_mod_cast (pow_pos (Fact.out : p.Prime).pos a).ne'
  have hn : (((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ):ℚ) ≠ 0 := by
    intro h
    have := pair_identity p a ha
    rw [h,mul_zero] at this
    exact (mul_ne_zero hw hu) this
  have h := congrArg (padicValRat p) (pair_identity p a ha)
  rw [padicValRat.mul hw hu, odd_weight p a hp, zero_add, padicValRat.mul hN hn,
    Nat.cast_pow, padicValRat.pow, padicValRat.self (by omega), mul_one, padicValRat.of_nat] at h
  exact h

theorem pair_valuation (p a : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (ha : 0<a) :
    (a:ℤ) ≤ padicValRat p (∑ k ∈ (Finset.range (p^a)).filter (fun k=> ¬p∣k), (k:ℚ)⁻¹) := by
  change _ ≤ padicValRat p ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹))
  rw [pair_val_eq p a hp ha]
  omega
end PrimeUnitSum

namespace PrimeUnitSum
open Finset

theorem modular_quotient {p a k : ℕ} [Fact p.Prime] (hk : k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s))) :
    ((((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/k:ℕ):ZMod (p^a)) = (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ZMod (p^a))*(k:ZMod (p^a))⁻¹ := by
  have cop : Nat.Coprime k (p^a) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (member hk).2).symm.pow_right a
  have eq := congrArg (fun n : ℕ => (n:ZMod (p^a))) (Nat.div_mul_cancel (denom_dvd hk))
  simp only [Nat.cast_mul] at eq
  rw [← eq, mul_assoc, ZMod.coe_mul_inv_eq_one _ cop, mul_one]

theorem paired_dvd (p a : ℕ) [Fact p.Prime] (hp : 5≤p) (ha : 0<a) :
    p^a ∣ ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast only [Nat.cast_sum, Nat.cast_mul]
  calc
    _ = ∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)),
        (-(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ZMod (p^a))^2)*((k:ZMod (p^a))⁻¹)^2 := by
      apply sum_congr rfl
      intro k hk
      have hc : Nat.Coprime k (p^a) :=
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (member hk).2).symm.pow_right a
      have reflected : ((p^a-k:ℕ):ZMod (p^a)) = -(k:ZMod (p^a)) := by
        rw [Nat.cast_sub (member hk).1.le, ZMod.natCast_self, zero_sub]
      have invrefl : ((p^a-k:ℕ):ZMod (p^a))⁻¹ = -(k:ZMod (p^a))⁻¹ := by
        apply ZMod.inv_eq_of_mul_eq_one
        rw [reflected, neg_mul_neg, ZMod.coe_mul_inv_eq_one _ hc]
      rw [modular_quotient hk, modular_quotient (reflect ha hk), invrefl]
      ring
    _ = 0 := by
      rw [← mul_sum, show (∑ k ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), ((k:ZMod (p^a))⁻¹)^2) = 0 from square_zero p a hp ha, mul_zero]

theorem valuation (p a : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (ha : 0<a) :
    (2*a:ℤ) ≤ padicValRat p (∑ k ∈ (Finset.range (p^a)).filter (fun k=> ¬p∣k), (k:ℚ)⁻¹) := by
  change _ ≤ padicValRat p ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (z:ℚ)⁻¹))
  rw [pair_val_eq p a (by omega) ha]
  have hpos : ((∑ z ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), (((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/z)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ)/(p^a-z))):ℕ) ≠ 0 := by
    intro h
    have ident := pair_identity p a ha
    have hD : (0:ℚ) < ((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ) := by exact_mod_cast denom_pos p a
    have hU := harmonic_pos p a ha
    rw [h,Nat.cast_zero,mul_zero] at ident
    nlinarith [mul_pos (show 0<(2:ℚ)*(((∏ s ∈ ((Finset.range (p^a)).filter (fun s => ¬p∣s)), s):ℕ):ℚ)^2 by positivity) hU]
  have h := (padicValNat_dvd_iff_le hpos).1 (paired_dvd p a hp ha)
  omega

end PrimeUnitSum

namespace PrimeHarmonicLayers

theorem harmonic_range {N : ℕ} (hN : 0 < N) :
    harmonic (N-1) = ∑ k ∈ Finset.range N, (k:ℚ)⁻¹ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
  simp [harmonic, Finset.sum_range_succ']

theorem split_mul {p N : ℕ} (hp : 0 < p) (hN : 0 < N) :
    harmonic (p*N-1) = harmonic (N-1)/(p:ℚ) +
      ∑ k ∈ (Finset.range (p*N)).filter (fun k => ¬p ∣ k), (k:ℚ)⁻¹ := by
  classical
  rw [harmonic_range (Nat.mul_pos hp hN), harmonic_range hN]
  have part : ((Finset.range (p*N)).filter (p ∣ ·)) =
      (Finset.range N).image (p*·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, j, rfl⟩
      exact ⟨j, (Nat.mul_lt_mul_left hp).mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hp).mpr hj, dvd_mul_right p j⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p*N)) (p ∣ ·)]
  congr 1
  rw [part, Finset.sum_image (by intro a _ b _ eq; exact Nat.eq_of_mul_eq_mul_left hp eq),
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [div_eq_mul_inv, mul_comm]

theorem split (p a : ℕ) [Fact p.Prime] :
    harmonic (p^(a+1)-1) = harmonic (p^a-1)/(p:ℚ) +
      ∑ k ∈ (Finset.range (p^(a+1))).filter (fun k => ¬p∣k), (k:ℚ)⁻¹ := by
  simpa only [pow_succ'] using split_mul (p := p) (N := p^a) (Fact.out : p.Prime).pos
    (pow_pos (Fact.out : p.Prime).pos a)

theorem num_iff {p k : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) (hk : 0 < k) :
    p^k ∣ q.num.natAbs ↔ (k : ℤ) ≤ padicValRat p q := by
  have prime : p.Prime := Fact.out
  have nonzero : q.num.natAbs ≠ 0 := by simpa using hq
  change p^k ∣ q.num.natAbs ↔ (k : ℤ) ≤ (padicValNat p q.num.natAbs : ℤ) - padicValNat p q.den
  constructor
  · intro h
    have hd : p ∣ q.num.natAbs := dvd_trans (dvd_pow_self p hk.ne') h
    have nd : ¬p ∣ q.den := by
      intro hp
      have hdiv := Nat.dvd_gcd hd hp
      rw [show q.num.natAbs.gcd q.den = 1 from q.reduced] at hdiv
      exact prime.not_dvd_one hdiv
    rw [padicValNat.eq_zero_of_not_dvd nd]
    have := (Nat.pow_dvd_iff_le_padicValNat prime.ne_one nonzero).1 h
    omega
  · intro h
    apply (Nat.pow_dvd_iff_le_padicValNat prime.ne_one nonzero).2
    omega

end PrimeHarmonicLayers

namespace PrimeHarmonicLayers

theorem harmonicNum_iff {p k m : ℕ} [Fact p.Prime] (hm : 0 < m) (hk : 0 < k) :
    p^k ∣ OMA.S_oeis_a309397.harmonicNum m ↔ (k : ℤ) ≤ padicValRat p (harmonic m) := by
  rw [OMA.S_oeis_a309397.harmonicNum, OMA.R_oeis_a309397_R1.sum_eq_harmonic]
  exact num_iff (harmonic_pos hm.ne').ne' hk

theorem square_iff {p a : ℕ} [Fact p.Prime] (ha : 0 < a) :
    (p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^a-1) ↔
      (2 : ℤ)*a ≤ padicValRat p (harmonic (p^a-1)) := by
  have hpa : 1 < p^a := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.ne'
  rw [← pow_mul, harmonicNum_iff (by omega) (by omega)]
  push_cast
  rw [mul_comm]

end PrimeHarmonicLayers

namespace HarmonicPropagation

theorem valuation_step {p : ℕ} [Fact p.Prime] {s t u : ℚ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (step : t = s / p + u)
    (gap : padicValRat p s - 1 < padicValRat p u) :
    padicValRat p t = padicValRat p s - 1 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have divval : padicValRat p (s / p) = padicValRat p s - 1 := by
    rw [padicValRat.div hs hp, padicValRat.self (Fact.out : p.Prime).one_lt]
  rw [step, padicValRat.add_eq_of_lt (step ▸ ht) (div_ne_zero hs hp) hu (divval ▸ gap), divval]

theorem threshold_step {p : ℕ} [Fact p.Prime] {s t u : ℚ} {z : ℤ}
    (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (step : t = s / p + u)
    (high : z ≤ padicValRat p u) :
    z ≤ padicValRat p t ↔ z + 1 ≤ padicValRat p s := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases good : z + 1 ≤ padicValRat p s
  · have lower := padicValRat.min_le_padicValRat_add (p := p) (step ▸ ht)
    rw [padicValRat.div hs hp, padicValRat.self (Fact.out : p.Prime).one_lt, ← step] at lower
    exact iff_of_true ((le_min (by omega) high).trans lower) good
  · have eqval := valuation_step hs ht hu step (by omega)
    omega

theorem propagate {p : ℕ} [Fact p.Prime] (f u : ℕ → ℚ)
    (hf : ∀ k, 0 < k → f k ≠ 0) (hu : ∀ k, 0 < k → u k ≠ 0)
    (step : ∀ k, 0 < k → f (k + 1) = f k / p + u (k + 1))
    (high : ∀ k : ℕ, 3 ≤ k → (k : ℤ) ≤ padicValRat p (u k))
    (good : padicValRat p (f 2) < 4) (j : ℕ) :
    padicValRat p (f (j+2)) = padicValRat p (f 2) - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hhigh := high (j+3) (by omega)
    have gap : padicValRat p (f (j+2)) - 1 < padicValRat p (u (j+3)) := by
      rw [ih]; omega
    have next := valuation_step (hf (j+2) (by omega)) (hf (j+3) (by omega))
      (hu (j+3) (by omega)) (step (j+2) (by omega)) gap
    rw [next, ih]; omega

end HarmonicPropagation

namespace PrimeHarmonicCriterion

private theorem nonzero (p a : ℕ) [Fact p.Prime] (ha : 0<a) : harmonic (p^a-1) ≠ 0 := by
  apply (harmonic_pos ?_).ne'
  have := Nat.one_lt_pow (Nat.ne_of_gt ha) (Fact.out : p.Prime).one_lt
  omega

theorem above_square (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (good : padicValRat p (harmonic (p^2-1)) < 4) (j : ℕ) :
    padicValRat p (harmonic (p^(j+2)-1)) = padicValRat p (harmonic (p^2-1)) - j := by
  exact HarmonicPropagation.propagate (p := p) (fun k => harmonic (p^k-1))
    (fun a : ℕ => (∑ k ∈ (Finset.range (p^a)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹)) (fun k hk => nonzero p k hk)
    (fun k hk => (PrimeUnitSum.harmonic_pos p k hk).ne')
    (fun k _ => PrimeHarmonicLayers.split p k)
    (fun k hk => PrimeUnitSum.pair_valuation p k hp (by omega)) good j

theorem square_threshold (p : ℕ) [Fact p.Prime] (hp : 5≤p) :
    4 ≤ padicValRat p (harmonic (p^2-1)) ↔ 5 ≤ padicValRat p (harmonic (p-1)) := by
  have e := HarmonicPropagation.threshold_step (z := 4) (nonzero p 1 (by decide))
    (nonzero p 2 (by decide)) (PrimeUnitSum.harmonic_pos p 2 (by decide)).ne'
    (PrimeHarmonicLayers.split p 1) (PrimeUnitSum.valuation p 2 hp (by decide))
  simpa using e

theorem exact_above (p : ℕ) [Fact p.Prime] (hp : 5≤p)
    (good : padicValRat p (harmonic (p-1))<5) (j : ℕ) :
    padicValRat p (harmonic (p^(j+2)-1)) = padicValRat p (harmonic (p-1)) - (j+1) := by
  have square : padicValRat p (harmonic (p^2-1)) < 4 := lt_of_not_ge (fun h =>
    good.not_ge ((square_threshold p hp).1 h))
  have high := PrimeUnitSum.valuation p 2 hp (by decide)
  have gap : padicValRat p (harmonic (p^1-1)) - 1 <
      padicValRat p (∑ k ∈ (Finset.range (p^2)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹) := by
    simp only [pow_one]; change (4:ℤ) ≤ padicValRat p (∑ k ∈ (Finset.range (p^2)).filter (fun k => ¬p∣k), (k:ℚ)⁻¹) at high
    omega
  have eq2 := HarmonicPropagation.valuation_step (nonzero p 1 (by decide))
    (nonzero p 2 (by decide)) (PrimeUnitSum.harmonic_pos p 2 (by decide)).ne'
    (PrimeHarmonicLayers.split p 1) gap
  simp only [pow_one] at eq2
  rw [above_square p (by omega) square j, eq2]; omega

theorem three_above (j : ℕ) : padicValRat 3 (harmonic (3^(j+2)-1)) = -(j:ℤ) := by
  have h8 : harmonic (3^2-1) = (761/280 : ℚ) := by
    change harmonic 8 = _
    norm_num [harmonic, Finset.sum_range_succ]
  have start : padicValRat 3 (harmonic (3^2-1)) = 0 := by
    rw [h8, padicValRat.div (by norm_num) (by norm_num)]
    change padicValRat 3 (761 : ℕ) - padicValRat 3 (280 : ℕ) = 0
    rw [padicValRat.of_nat, padicValRat.of_nat]
    rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣761),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣280)]; rfl
  rw [above_square 3 (by decide) (by omega) j, start]; omega

end PrimeHarmonicCriterion

namespace PrimeHarmonicCriterion

theorem registered_square_test (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (p^2)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^2-1) ↔
      p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) := by
  rw [PrimeHarmonicLayers.square_iff (p := p) (by decide : 0 < 2),
      PrimeHarmonicLayers.harmonicNum_iff (by omega : 0 < p-1) (by decide : 0 < 5)]
  exact square_threshold p hp

theorem only_square (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (a : ℕ) (ha : 2 ≤ a) :
    (p^a)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^a-1) →
    (p^2)^2 ∣ OMA.S_oeis_a309397.harmonicNum (p^2-1) := by
  rw [PrimeHarmonicLayers.square_iff (p := p) (by omega : 0<a),
    PrimeHarmonicLayers.square_iff (p := p) (by decide : 0<2)]
  intro h
  by_contra fail
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ha
  have val := above_square p hp (by norm_num at fail; omega) j
  rw [Nat.add_comm 2 j] at h
  omega

theorem registered_iff : OMA.R_oeis_a309397_R1.H1 ↔
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) := by
  constructor
  · intro root p hp large high
    let : Fact p.Prime := ⟨hp⟩
    have odd := hp.odd_of_ne_two (by omega)
    have notPrime : ¬(p^2).Prime := Nat.Prime.not_prime_pow (by decide)
    have pp : IsPrimePow (p^2) := (isPrimePow_nat_iff _).2 ⟨p,2,hp,by decide,rfl⟩
    exact root (p^2) (by nlinarith) (odd.pow) notPrime pp ((registered_square_test p large).2 high)
  · intro base n _ odd composite power hit
    obtain ⟨p,a,prime,positive,rfl⟩ := (isPrimePow_nat_iff n).1 power
    let : Fact p.Prime := ⟨prime⟩
    have a2 : 2 ≤ a := by
      by_contra h
      have a1 : a=1 := by omega
      exact composite (by simpa [a1] using prime)
    have p2 : p ≠ 2 := by
      rintro rfl
      have ht : Even ((2:ℕ)^a) := (even_two : Even (2:ℕ)).pow_of_ne_zero positive.ne'
      exact Nat.not_even_iff_odd.mpr odd ht
    have p3 : 3 ≤ p := by have := prime.two_le; omega
    have square := only_square p p3 a a2 hit
    by_cases p5 : 5 ≤ p
    · exact base p prime p5 ((registered_square_test p p5).1 square)
    · have e3 : p=3 := by
        have d := prime.eq_two_or_odd.resolve_left p2
        omega
      subst p
      have bound := (PrimeHarmonicLayers.square_iff (p := 3) (by decide : 0<2)).1 square
      have zero := three_above 0
      norm_num at zero bound
      omega

end PrimeHarmonicCriterion

end OMA.R_oeis_a309397_R1_H1_R2

namespace OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a089026.R1.H1.R1.lean#L16-L76 (via LTS Wiki)
private theorem unit_digit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hlt : i < p) (n : ℕ) :
    IsUnit (i : ZMod (p^n)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le.mpr hlt) (Nat.le_of_dvd hi h))).pow_right n

private theorem pair_sum {A : Type*} [AddCommMonoid A] (h : ℕ) (f : ℕ → A) :
    ∑ k ∈ range (2*h), f (k+1) = ∑ j ∈ range h, (f (j+1) + f (2*h-j)) := by
  rw [two_mul, sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun k => f (h+k+1)) h]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  congr 1; omega

private theorem pair_prod {A : Type*} [CommMonoid A] (h : ℕ) (f : ℕ → A) :
    ∏ k ∈ range (2*h), f (k+1) = ∏ j ∈ range h, (f (j+1) * f (2*h-j)) := by
  rw [two_mul, prod_range_add, prod_mul_distrib]
  congr 1
  rw [← prod_range_reflect (fun k => f (h+k+1)) h]
  apply prod_congr rfl
  intro j hj
  simp only [mem_range] at hj
  congr 1; omega

private theorem half_field {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (k : ℕ) (hk : k=2 ∨ k=4) :
    ∑ j ∈ range (p/2), ((((j+1 : ℕ) : ZMod p)⁻¹)^k) = 0 := by
  have odd := Nat.two_mul_div_two_add_one_of_odd (Fact.out (p := p.Prime) |>.odd_of_ne_two (by omega))
  have nonzero : k ≠ 0 := by omega
  have sum0 : ∑ i ∈ range p, ((i : ZMod p)⁻¹)^k = 0 := by
    calc
      _ = ∑ x : ZMod p, (x⁻¹)^k := by
        apply sum_bij' (s := range p) (t := univ) (fun (i : ℕ) _ => (i : ZMod p))
          (fun (x : ZMod p) _ => x.val)
        · simp
        · exact fun x _ => mem_range.mpr x.val_lt
        · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi)
        · exact fun x _ => ZMod.natCast_zmod_val x
        · intros; rfl
      _ = ∑ x : ZMod p, x^k := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^k)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  have h0 : ∑ j ∈ range (2*(p/2)), ((((j+1 : ℕ) : ZMod p)⁻¹)^k) = 0 := by
    have lens : range p = range (2*(p/2)+1) := congrArg range odd.symm
    rw [lens, sum_range_succ'] at sum0
    simpa only [Nat.cast_zero,inv_zero,zero_pow nonzero,add_zero] using sum0
  rw [pair_sum _ (fun i : ℕ => ((i : ZMod p)⁻¹)^k), sum_add_distrib] at h0
  have opposite : ∑ j ∈ range (p/2), (((2*(p/2)-j : ℕ) : ZMod p)⁻¹)^k =
      ∑ j ∈ range (p/2), (((j+1 : ℕ) : ZMod p)⁻¹)^k := by
    apply sum_congr rfl
    intro j hj
    have hlt := mem_range.mp hj
    have eq : ((2*(p/2)-j : ℕ) : ZMod p) = -((j+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show 2*(p/2)-j+(j+1)=p by omega, ZMod.natCast_self]
    rw [eq, inv_neg]
    rcases hk with rfl | rfl <;> ring
  rw [opposite, ← two_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h)))

/-- Clearing the common denominator before reducing modulo the sixth power. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a089026.R1.H1.R1.lean#L210-L272 (via LTS Wiki)
private theorem numerator_iff {p n : ℕ} (hp : p.Prime) (hlt : n < p) :
    p^5 ∣ OMA.S_oeis_a309397.harmonicNum n ↔
    (p : ZMod (p^6)) * ∑ k ∈ range n, (((k+1 : ℕ) : ZMod (p^6))⁻¹) = 0 := by
  let D := n.factorial
  let A := ∑ k ∈ range n, D/(k+1)
  let H := ∑ k ∈ range n, (1 : ℚ)/((k+1 : ℕ) : ℚ)
  have cancel (k : ℕ) (hk : k ∈ range n) : D/(k+1)*(k+1)=D :=
    Nat.div_mul_cancel (Nat.dvd_factorial (by omega) (mem_range.mp hk))
  have hclear : H * (D : ℚ) = A := by
    dsimp only [H,A]
    rw [sum_mul,Nat.cast_sum]
    apply sum_congr rfl
    intro k hk
    have hu : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hd : ((D / (k+1) : ℕ) : ℚ) * ((k+1 : ℕ) : ℚ) = D := by exact_mod_cast cancel k hk
    rw [← hd]
    field_simp
  have hq : H=(A : ℚ)/(D : ℚ) := (eq_div_iff (by dsimp [D]; positivity)).mpr hclear
  have he : OMA.S_oeis_a309397.harmonicNum n=H.num.natAbs := by
    unfold OMA.S_oeis_a309397.harmonicNum
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [H,Nat.add_comm]
  have res : (A : ZMod (p^6)) = (∑ k ∈ range n, (((k+1 : ℕ) : ZMod (p^6))⁻¹))*(D : ZMod (p^6)) := by
    dsimp only [A]
    rw [Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro k hk
    have hd : ((D/(k+1) : ℕ) : ZMod (p^6)) * ((k+1 : ℕ) : ZMod (p^6))=D := by
      simpa only [Nat.cast_mul] using congrArg (fun z : ℕ => (z : ZMod (p^6))) (cancel k hk)
    have hu := unit_digit hp (i := k+1) (by omega) (by have := mem_range.mp hk; omega) 6
    rw [← hd, mul_left_comm, ZMod.inv_mul_of_unit _ hu,mul_one]
  have uD : IsUnit (D : ZMod (p^6)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_factorial_of_lt hlt).symm.pow_right 6)
  constructor
  · intro hnum
    rw [he,hq,Rat.natCast_div_eq_divInt] at hnum
    have hA : p^5 ∣ A := hnum.trans (by
      simpa using Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (A : ℤ) (by dsimp [D]; positivity : (D : ℤ) ≠ 0)))
    apply uD.mul_left_inj.mp
    rw [mul_assoc,←res,zero_mul]
    obtain ⟨v,hv⟩ := hA
    rw [hv,Nat.cast_mul,Nat.cast_pow,←mul_assoc,←pow_succ',←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  · intro hz
    have modA : ((p*A : ℕ) : ZMod (p^6)) = 0 := by
      rw [Nat.cast_mul,res,←mul_assoc,hz,zero_mul]
    have d := (ZMod.natCast_eq_zero_iff _ _).mp modA
    have da := Nat.dvd_of_mul_dvd_mul_left hp.pos
      (show p*p^5 ∣ p*A by rwa [←pow_succ'])
    have cross : H.num*(D : ℤ)=(A : ℤ)*H.den := by
      have eq : (H.num : ℚ)*(D : ℚ)=(A : ℚ)*H.den := by
        rw [← Rat.mul_den_eq_num,← hclear]
        ring
      exact_mod_cast eq
    have crossN : H.num.natAbs*D=A*H.den := by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs cross
    rw [he]
    apply ((hp.coprime_factorial_of_lt hlt).pow_left 5).dvd_of_dvd_mul_right
    change p^5 ∣ H.num.natAbs*D
    rw [crossN]
    exact dvd_mul_of_dvd_left da _

private theorem expansion {A : Type*} [CommRing A] (P z : A) (nil : P^6=0)
    (t : ℕ → A) (n : ℕ) :
    2 * ∏ i ∈ range n, (1+z*P^2*t i) =
      2+2*z*P^2*(∑ i ∈ range n, t i) +
        z^2*P^4*((∑ i ∈ range n, t i)^2 - ∑ i ∈ range n, (t i)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,←mul_assoc,ih,sum_range_succ,sum_range_succ]
    linear_combination z^3*t n*((∑ i ∈ range n, t i)^2 - ∑ i ∈ range n, (t i)^2)*nil

end OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale

namespace OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a089026.R1.H1.R1.lean#L98-L208 (via LTS Wiki)
/-- The coefficient of the first power of m(m+1) is p times the harmonic sum.
The coefficient of the second power already lies in the fifth power ideal. -/
theorem blocks {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∃ D E : ZMod (p^6), D^2=0 ∧ D*E=0 ∧ E^2=0 ∧ (p : ZMod (p^6))*E=0 ∧
      (p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) ↔ D=0) ∧
      ∀ m : ℕ, (((m*p+(p-1)).choose (p-1) : ℕ) : ZMod (p^6)) =
         1 + (m : ZMod (p^6))*((m : ZMod (p^6))+1)*D + ((m : ZMod (p^6))*((m : ZMod (p^6))+1))^2 * E := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P : ZMod (p^6) := p
  let h := p/2
  have odd : 2*h+1=p := Nat.two_mul_div_two_add_one_of_odd (hp.odd_of_ne_two (by omega))
  have len : p-1=2*h := by omega
  let x (j : ℕ) : ZMod (p^6) := j+1
  let y (j : ℕ) : ZMod (p^6) := (2*h-j : ℕ)
  let t (j : ℕ) := (x j)⁻¹*(y j)⁻¹
  have ux (j : ℕ) (hj : j<h) : IsUnit (x j) := by
    simpa only [x,Nat.cast_add,Nat.cast_one] using unit_digit hp (i := j+1) (by omega) (by omega) 6
  have uy (j : ℕ) (hj : j<h) : IsUnit (y j) := unit_digit hp (by omega) (by omega) 6
  have xy (j : ℕ) (hj : j<h) : x j + y j=P := by
    dsimp [x,y,P]
    rw [← Nat.cast_one (R := ZMod (p^6)), ← Nat.cast_add, ← Nat.cast_add]
    congr 1; omega
  let red := ZMod.castHom (dvd_pow_self p (by decide : 6 ≠ 0)) (ZMod p)
  have redt (j : ℕ) (hj : j<h) : red (t j) = -(((j+1 : ℕ) : ZMod p)⁻¹)^2 := by
    have xinv := congrArg red (ZMod.inv_mul_of_unit _ (ux j hj))
    have yinv := congrArg red (ZMod.inv_mul_of_unit _ (uy j hj))
    have hs := congrArg red (xy j hj)
    have rx : red (x j) = ((j+1 : ℕ) : ZMod p) := by simp [x,red]
    have rp : red P=0 := by simp [P,red]
    rw [map_add,rx,rp] at hs
    have ry : red (y j) = -((j+1 : ℕ) : ZMod p) := by linear_combination hs
    rw [map_mul,rx,map_one] at xinv
    rw [map_mul,ry,map_one] at yinv
    have rix : red ((x j)⁻¹) = (((j+1 : ℕ) : ZMod p)⁻¹) := (eq_inv_of_mul_eq_one_left xinv)
    have riy : red ((y j)⁻¹) = -(((j+1 : ℕ) : ZMod p)⁻¹) := by
      simpa only [inv_neg] using eq_inv_of_mul_eq_one_left yinv
    dsimp only [t]
    rw [map_mul,rix,riy]
    ring
  let S := ∑ j ∈ range h, t j
  let T := ∑ j ∈ range h, (t j)^2
  have rS : red S=0 := by
    dsimp only [S]
    rw [map_sum]
    calc
      _ = ∑ j ∈ range h, -(((j+1 : ℕ) : ZMod p)⁻¹)^2 :=
        sum_congr rfl (fun j hj => redt j (mem_range.mp hj))
      _ = 0 := by rw [sum_neg_distrib, half_field h7 2 (Or.inl rfl), neg_zero]
  have rT : red T=0 := by
    dsimp only [T]
    rw [map_sum]
    calc
      _ = ∑ j ∈ range h, (((j+1 : ℕ) : ZMod p)⁻¹)^4 := by
        apply sum_congr rfl
        intro j hj
        rw [map_pow, redt j (mem_range.mp hj)]
        ring
      _ = 0 := half_field h7 4 (Or.inr rfl)
  have nil : P^6=0 := by dsimp [P]; rw [← Nat.cast_pow,ZMod.natCast_self]
  have van (z : ZMod (p^6)) (hz : red z = 0) : ∃ c : ZMod (p^6), z=P*c := by
    have e := ZMod.natCast_zmod_val z
    rw [← e, map_natCast] at hz
    obtain ⟨v,hv⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact ⟨v, by rw [← e,hv,Nat.cast_mul]⟩
  have two : IsUnit (2 : ZMod (p^6)) := by
    simpa only [Nat.cast_ofNat] using unit_digit hp (i := 2) (by decide) (by omega) 6
  let E := (2 : ZMod (p^6))⁻¹*P^4*(S^2-T)
  have eE : 2*E=P^4*(S^2-T) := by
    dsimp only [E]
    rw [← mul_assoc, ← mul_assoc, ZMod.mul_inv_of_unit _ two,one_mul]
  have kill : P*E=0 := by
    obtain ⟨v,hv⟩ := van (S^2-T) (by rw [map_sub,map_pow,rS,rT]; ring)
    apply two.mul_right_inj.mp
    rw [mul_zero,mul_left_comm,eE,hv]
    linear_combination v*nil
  refine ⟨P^2*S, E, ?_, ?_, ?_, kill, ?_, ?_⟩
  · obtain ⟨v,hv⟩ := van S rS
    rw [hv]
    linear_combination v^2*nil
  · linear_combination P*S*kill
  · calc E^2 = (2 : ZMod (p^6))⁻¹*P^4*(S^2-T)*E := pow_two E
         _ = 0 := by linear_combination (2 : ZMod (p^6))⁻¹*P^3*(S^2-T)*kill
  · rw [numerator_iff hp (by omega),len,pair_sum _ (fun i : ℕ => (i : ZMod (p^6))⁻¹)]
    have pair (j : ℕ) (hj : j<h) : (x j)⁻¹+(y j)⁻¹=P*t j := by
      have xx := ZMod.inv_mul_of_unit _ (ux j hj)
      have yy := ZMod.inv_mul_of_unit _ (uy j hj)
      rw [← xy j hj]
      dsimp only [t]
      linear_combination -(y j)⁻¹*xx - (x j)⁻¹*yy
    simp only [Nat.cast_add,Nat.cast_one]
    change P * (∑ j ∈ range h, ((x j)⁻¹+(y j)⁻¹)) = 0 ↔ P^2*S=0
    rw [sum_congr rfl (fun j hj => pair j (mem_range.mp hj)),←mul_sum,←mul_assoc,←sq]
  intro m
  let z : ZMod (p^6) := (m : ZMod (p^6))*((m : ZMod (p^6))+1)
  have pair (j : ℕ) (hj : j<h) :
      (1+(m : ZMod (p^6))*P*(x j)⁻¹)*(1+(m : ZMod (p^6))*P*(y j)⁻¹) =
      1+z*P^2*t j := by
    have xx := ZMod.inv_mul_of_unit _ (ux j hj)
    have yy := ZMod.inv_mul_of_unit _ (uy j hj)
    rw [← xy j hj]
    dsimp only [t,z]
    linear_combination -(m : ZMod (p^6))*(y j+x j)*(y j)⁻¹*xx -
      (m : ZMod (p^6))*(y j+x j)*(x j)⁻¹*yy
  have binprod : (((m*p+(p-1)).choose (p-1) : ℕ) : ZMod (p^6)) =
      ∏ i ∈ range (p-1), (1+(m : ZMod (p^6))*P*(((i+1 : ℕ) : ZMod (p^6))⁻¹)) := by
    let D : ZMod (p^6) := ((p-1).factorial : ℕ)
    have dprod : D = ∏ i ∈ range (p-1), ((i+1 : ℕ) : ZMod (p^6)) := by
      dsimp [D]
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    have unitD : IsUnit D := by
      exact (ZMod.isUnit_iff_coprime _ _).mpr
        ((hp.coprime_factorial_of_lt (by omega : p-1<p)).symm.pow_right 6)
    apply unitD.mul_left_inj.mp
    rw [dprod, ← prod_mul_distrib]
    calc
      _ = ∏ i ∈ range (p-1), ((m*p+1+i : ℕ) : ZMod (p^6)) := by
        rw [← dprod]
        dsimp [D]
        have eq := Nat.ascFactorial_eq_factorial_mul_choose (m*p) (p-1)
        rw [Nat.ascFactorial_eq_prod_range, mul_comm (p-1).factorial] at eq
        simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg (fun n : ℕ => (n : ZMod (p^6))) eq.symm
      _ = _ := by
        apply prod_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have u := ZMod.inv_mul_of_unit _ (unit_digit hp (i := i+1) (by omega) (by omega) 6)
        dsimp only [P]
        push_cast at u ⊢
        linear_combination -(m : ZMod (p^6))*(p : ZMod (p^6))*u
  rw [binprod,len,pair_prod _ (fun i : ℕ => 1+(m : ZMod (p^6))*P*(i : ZMod (p^6))⁻¹)]
  simp only [Nat.cast_add,Nat.cast_one]
  change (∏ j ∈ range h, ((1+(m : ZMod (p^6))*P*(x j)⁻¹)*(1+(m : ZMod (p^6))*P*(y j)⁻¹))) =
      1+z*(P^2*S)+z^2*E
  apply two.mul_right_inj.mp
  rw [prod_congr (s₁ := range h) rfl (fun j hj => pair j (mem_range.mp hj)),expansion P z nil]
  change 2+2*z*P^2*S+z^2*P^4*(S^2-T) = 2*(1+z*(P^2*S)+z^2*E)
  linear_combination -z^2*eE

end OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale

namespace OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale
open Finset

/-- Factorials split into complete residue blocks, as an equality of naturals. -/
private theorem factorial_blocks {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (n*p).factorial = n.factorial * p.factorial^n *
      ∏ i ∈ range n, (i*p+(p-1)).choose (p-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := Nat.add_choose_mul_factorial_mul_factorial (n*p) (p-1)
    have plen : n.succ*p=n*p+(p-1)+1 := by rw [Nat.succ_mul]; omega
    have pf : p.factorial = p*(p-1).factorial := by
      simpa [Nat.sub_add_cancel hp] using Nat.factorial_succ (p-1)
    rw [plen,Nat.factorial_succ,← b,ih,← plen,Nat.succ_mul,Nat.factorial_succ,
        pow_succ,prod_range_succ,pf]
    ring

private theorem blocks_eq {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    ((a+b)*p).choose (b*p) * (∏ i ∈ range a, (i*p+(p-1)).choose (p-1)) *
      (∏ i ∈ range b, (i*p+(p-1)).choose (p-1)) =
      (a+b).choose b * ∏ i ∈ range (a+b), (i*p+(p-1)).choose (p-1) := by
  have both := Nat.add_choose_mul_factorial_mul_factorial (a*p) (b*p)
  rw [←Nat.add_mul, factorial_blocks hp a, factorial_blocks hp b, factorial_blocks hp (a+b),
    pow_add, ←Nat.add_choose_mul_factorial_mul_factorial a b] at both
  apply Nat.eq_of_mul_eq_mul_left (show 0<a.factorial*b.factorial*p.factorial^a*p.factorial^b by
    positivity)
  calc
    _ = ((a+b)*p).choose (b*p) * (a.factorial*p.factorial^a *
          ∏ i ∈ range a, (i*p+(p-1)).choose (p-1)) *
          (b.factorial*p.factorial^b * ∏ i ∈ range b, (i*p+(p-1)).choose (p-1)) := by ring
    _ = _ := by rw [both]; ring

section
variable {A : Type*} [CommRing A] {D E : A}
    (d2 : D^2=0) (de : D*E=0) (e2 : E^2=0)
include d2 de e2

private theorem factors (x y z w : A) :
    (1+x*D+y*E) * (1+z*D+w*E) = 1+(x+z)*D+(y+w)*E := by
  linear_combination x*z*d2 + (x*w+y*z)*de + y*w*e2

private theorem invertible (x y : A) : IsUnit (1+x*D+y*E) := by
  refine IsUnit.of_mul_eq_one (1+(-x)*D+(-y)*E) ?_
  rw [factors d2 de e2]
  simp

private theorem row_add (U : ℕ → A) (zero : U 0=1)
    (step : ∀ i : ℕ, U (i+1) = U i *
      (1+(i:A)*((i:A)+1)*D+((i:A)*((i:A)+1))^2*E)) (a b : ℕ) :
    U (a+b) = U a * U b *
     (1+(a:A)*(b:A)*((a:A)+(b:A))*D +
       ((a:A)*(b:A)*((a:A)+(b:A))*((a:A)^2+(a:A)*(b:A)+(b:A)^2-1))*E) := by
  induction b with
  | zero => simp [zero]
  | succ b ih =>
    rw [←Nat.add_assoc, step (a+b),ih,step b]
    push_cast
    rw [mul_assoc (U a * U b), factors d2 de e2, ←mul_assoc (U a) (U b),
      mul_assoc (U a * U b), factors d2 de e2]
    ring

end

/-- Scaling both entries of Pascal's triangle by a prime, to precision p⁶.
No upper bound on either entry or coprimality assumption is needed. -/
theorem scaling {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    ∃ D E : ZMod (p^6), (p : ZMod (p^6))*E=0 ∧
      (p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) ↔ D=0) ∧
      ∀ a b : ℕ, ((((a+b)*p).choose (b*p) : ℕ) : ZMod (p^6)) =
        (((a+b).choose b : ℕ) : ZMod (p^6)) *
          (1+((a*b*(a+b) : ℕ) : ZMod (p^6))*D+
            (((a*b*(a+b) : ℕ) : ZMod (p^6))*(((a^2+a*b+b^2 : ℕ) : ZMod (p^6))-1))*E) := by
  obtain ⟨D,E,d2,de,e2,kill,equiv,form⟩ := blocks hp h7
  let U (m : ℕ) : ZMod (p^6) :=
    ∏ i ∈ range m, (((i*p+(p-1)).choose (p-1) : ℕ) : ZMod (p^6))
  have zero : U 0=1 := by simp [U]
  have step (i : ℕ) : U (i+1) = U i *
      (1+(i:ZMod (p^6))*((i:ZMod (p^6))+1)*D+((i:ZMod (p^6))*((i:ZMod (p^6))+1))^2*E) := by
    dsimp only [U]
    rw [prod_range_succ,form]
  have units (m : ℕ) : IsUnit (U m) := by
    induction m with
    | zero => rw [zero]; exact isUnit_one
    | succ i ih =>
      rw [step]
      exact ih.mul (invertible d2 de e2 _ _)
  refine ⟨D,E,kill,equiv,?_⟩
  intro a b
  have h := congrArg (fun n : ℕ => (n : ZMod (p^6))) (blocks_eq hp.pos a b)
  simp only [Nat.cast_prod,Nat.cast_mul] at h
  change ((((a+b)*p).choose (b*p) : ℕ) : ZMod (p^6)) * U a * U b =
    (((a+b).choose b : ℕ) : ZMod (p^6)) * U (a+b) at h
  rw [row_add d2 de e2 U zero step] at h
  apply (units b).mul_left_inj.mp
  apply (units a).mul_left_inj.mp
  rw [mul_right_comm _ (U b) (U a),h]
  push_cast
  ring

end OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale

namespace OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale
open Finset

private theorem unit_small {p k : ℕ} (hp : p.Prime) (hk : 0<k) (lt : k<p) :
    IsUnit (k : ZMod (p^6)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_of_lt_prime hk.ne' lt hp).symm.pow_right 6)

private theorem prime_coefficient {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    IsUnit (12 : ZMod (p^6)) := by
  have u := unit_small hp (k := 2) (by decide) (by omega)
  have v := unit_small hp (k := 3) (by decide) (by omega)
  convert (u.pow 2).mul v using 1
  norm_num

/-- Two individual binomial coefficients detect all five powers exactly. -/
theorem digit_test {p : ℕ} (hp : p.Prime) (h7 : 7≤p) :
    p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) ↔
      9 * (2*p-1).choose (p-1) ≡ (3*p-1).choose (p-1)+8 [MOD p^6] := by
  obtain ⟨D,E,_,_,_,_,equiv,form⟩ := blocks hp h7
  have m1 := form 1
  have m2 := form 2
  rw [show 1*p+(p-1)=2*p-1 by omega] at m1
  rw [show 2*p+(p-1)=3*p-1 by omega] at m2
  rw [equiv, ←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_add,m1,m2]
  push_cast
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply (prime_coefficient hp h7).mul_right_inj.mp
    rw [mul_zero]
    linear_combination h

private theorem vanish {p n : ℕ} {E : ZMod (p^6)} (kill : (p : ZMod (p^6))*E=0)
    (norm : n ≡ 1 [MOD p]) : ((n : ZMod (p^6))-1)*E=0 := by
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd,Nat.cast_one] at norm
  obtain ⟨k,hk⟩ := norm
  have e : (n : ZMod (p^6))-1 = (p : ZMod (p^6))*(k : ZMod (p^6)) := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod (p^6))) hk
  rw [e,mul_right_comm,kill,zero_mul]

/-- On the conic, every pair with positive entries and sum below p gives an
exact single test. There is no dependence on the choice among such pairs. -/
theorem conic_test {p a b : ℕ} (hp : p.Prime) (h7 : 7≤p)
    (ha : 0<a) (hb : 0<b) (hab : a+b<p) (norm : a^2+a*b+b^2 ≡ 1 [MOD p]) :
    p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) ↔
      ((a+b)*p).choose (b*p) ≡ (a+b).choose b [MOD p^6] := by
  obtain ⟨D,E,kill,equiv,form⟩ := scaling hp h7
  have v := vanish kill norm
  have un : IsUnit (((a+b).choose b : ℕ) : ZMod (p^6)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_choose_of_lt hab (Nat.le_add_left b a)).symm.pow_right 6)
  have ua : IsUnit ((a*b*(a+b) : ℕ) : ZMod (p^6)) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    exact ((unit_small hp ha (by omega)).mul (unit_small hp hb (by omega))).mul
      (unit_small hp (by omega) hab)
  rw [equiv, ←ZMod.natCast_eq_natCast_iff, form a b, mul_assoc _ (_-1) E, v, mul_zero, add_zero]
  constructor
  · intro h
    rw [h,mul_zero,add_zero,mul_one]
  · intro h
    have he := un.mul_right_inj.mp (h.trans (mul_one _).symm)
    exact ua.mul_right_inj.mp (by rw [mul_zero]; exact add_eq_left.mp he)

/-- A failure of the harmonic bound forces the central coefficient to agree
through the fifth power. Agreement through the sixth power then forces full
scaling for every binomial coefficient, including those having carries. -/
theorem dichotomy {p : ℕ} (hp : p.Prime) (h7 : 7≤p)
    (high : p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1)) :
    (2*p).choose p ≡ 2 [MOD p^5] ∧
      ((2*p).choose p ≡ 2 [MOD p^6] →
       ∀ a b : ℕ, ((a+b)*p).choose (b*p) ≡ (a+b).choose b [MOD p^6]) ∧
      ∀ a b : ℕ, a^2+a*b+b^2 ≡ 1 [MOD p] →
        ((a+b)*p).choose (b*p) ≡ (a+b).choose b [MOD p^6] := by
  obtain ⟨D,E,kill,equiv,form⟩ := scaling hp h7
  have d := equiv.mp high
  subst D
  have center : (((2*p).choose p : ℕ) : ZMod (p^6)) = 2+8*E := by
    have r := form 1 1
    rw [show (1:ℕ)+1=2 by decide,one_mul,show (2:ℕ).choose 1 = 2 by decide] at r
    push_cast at r
    linear_combination r
  refine ⟨?_,?_,?_⟩
  · have c : p * (2*p).choose p ≡ p*2 [MOD p^6] := by
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,center]
      push_cast
      linear_combination 8*kill
    rw [show p^6=p*p^5 by ring] at c
    exact Nat.ModEq.mul_left_cancel' hp.ne_zero c
  · intro cent a b
    rw [←ZMod.natCast_eq_natCast_iff,center] at cent
    have u8 : IsUnit (8 : ZMod (p^6)) := by
      convert (unit_small hp (k:=2) (by decide) (by omega)).pow 3 using 1
      norm_num
    have ez : E=0 := by
      apply u8.mul_right_inj.mp
      push_cast at cent
      rw [mul_zero]
      linear_combination cent
    rw [←ZMod.natCast_eq_natCast_iff,form,ez]
    ring
  · intro a b norm
    rw [←ZMod.natCast_eq_natCast_iff,form a b,mul_assoc _ (_-1) E,vanish kill norm]
    ring

end OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale

namespace OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale
open Finset

/-- Use the point with coordinates 3/7 and 5/7, changing both signs if
the least nonnegative representatives would produce a carry. -/
theorem conic_point {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a+b<p ∧ a^2+a*b+b^2 ≡ 1 [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nz (r : ℕ) (hr : 0<r) (lt : r<p) : (r : ZMod p) ≠ 0 := by
    intro e
    exact (not_le.mpr lt) (Nat.le_of_dvd hr ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast nz 3 (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by decide) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by exact_mod_cast nz 7 (by decide) (by omega)
  have h8 : (8 : ZMod p) ≠ 0 := by exact_mod_cast nz 8 (by decide) (by omega)
  let x := (3:ZMod p)/7
  let y := (5:ZMod p)/7
  have hx : x ≠ 0 := div_ne_zero h3 h7
  have hy : y ≠ 0 := div_ne_zero h5 h7
  have hs : x+y ≠ 0 := by
    dsimp only [x,y]
    rw [← add_div, show (3:ZMod p)+5=8 by norm_num]
    exact div_ne_zero h8 h7
  have hq : x^2+x*y+y^2=1 := by
    dsimp only [x,y]
    field_simp
    ring
  have test (u v : ZMod p) (eq : u^2+u*v+v^2=1) :
      u.val^2+u.val*v.val+v.val^2 ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one] using eq
  by_cases sm : x.val+y.val<p
  · exact ⟨x.val,y.val,ZMod.val_pos.mpr hx,ZMod.val_pos.mpr hy,sm,test x y hq⟩
  have ne : x.val+y.val ≠ p := by
    intro e
    apply hs
    calc
      x+y = ((x.val+y.val : ℕ) : ZMod p) := by simp
      _ = 0 := by rw [e,ZMod.natCast_self]
  let _ : NeZero x := ⟨hx⟩
  let _ : NeZero y := ⟨hy⟩
  refine ⟨(-x).val,(-y).val,ZMod.val_pos.mpr (neg_ne_zero.mpr hx),
    ZMod.val_pos.mpr (neg_ne_zero.mpr hy),?_,test (-x) (-y) ?_⟩
  · rw [ZMod.val_neg_of_ne_zero,ZMod.val_neg_of_ne_zero]
    have := x.val_lt
    have := y.val_lt
    omega
  · linear_combination hq

theorem small {p : ℕ} (hp : p.Prime) (h5 : 5≤p) (hs : p<11) :
    ¬ p^5 ∣ OMA.S_oeis_a309397.harmonicNum (p-1) := by
  rw [OMA.S_oeis_a309397.harmonicNum,OMA.R_oeis_a309397_R1.sum_eq_harmonic]
  have cases : p=5 ∨ p=7 := by interval_cases p <;> revert hp <;> decide
  rcases cases with rfl | rfl <;> norm_num [harmonic,Finset.sum_range_succ]

end OMA.R_oeis_a309397_R1_H1_R2.HarmonicScale

namespace OMA.R_oeis_a309397_R1_H1_R2

/-- Exclude primes for which scaling preserves the whole of Pascal's triangle
modulo the sixth power. A single failed entry suffices. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
    ∃ a b : ℕ, ¬ ((a+b)*p).choose (b*p) ≡ (a+b).choose b [MOD p^6]

/-- If the central coefficient has exact precision five, find a failed scaling
on the conic of norm one. This is a finite search in one residue triangle. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 11 ≤ p →
    (2*p).choose p ≡ 2 [MOD p^5] → ¬ (2*p).choose p ≡ 2 [MOD p^6] →
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a+b<p ∧ a^2+a*b+b^2 ≡ 1 [MOD p] ∧
      ¬ ((a+b)*p).choose (b*p) ≡ (a+b).choose b [MOD p^6]

/-- The two remaining assertions together are also necessary. -/
theorem sharp : OMA.R_oeis_a309397_R1.H1 → H1 ∧ H2 := by
  intro original
  have test (p : ℕ) (hp : p.Prime) (big : 11 ≤ p) :
      ∃ a b : ℕ, 0<a ∧ 0<b ∧ a+b<p ∧ a^2+a*b+b^2 ≡ 1 [MOD p] ∧
        ¬ ((a+b)*p).choose (b*p) ≡ (a+b).choose b [MOD p^6] := by
    obtain ⟨a,b,u,v,w,q⟩ := HarmonicScale.conic_point hp big
    refine ⟨a,b,u,v,w,q,?_⟩
    rw [← HarmonicScale.conic_test hp (by omega) u v w q]
    exact PrimeHarmonicCriterion.registered_iff.mp original p hp (by omega)
  constructor
  · intro p hp big
    obtain ⟨a,b,_,_,_,_,fail⟩ := test p hp big
    exact ⟨a,b,fail⟩
  · exact fun p hp big _ _ => test p hp big

theorem main : H1 → H2 → OMA.R_oeis_a309397_R1.H1 := by
  intro h1 h2
  apply PrimeHarmonicCriterion.registered_iff.mpr
  intro p hp h5 high
  by_cases big : 11≤p
  · obtain ⟨hcen,flat,conic⟩ := HarmonicScale.dichotomy hp (by omega) high
    by_cases h6 : (2*p).choose p ≡ 2 [MOD p^6]
    · obtain ⟨a,b,fail⟩ := h1 p hp big
      exact fail (flat h6 a b)
    · obtain ⟨a,b,_,_,_,norm,fail⟩ := h2 p hp big hcen h6
      exact fail (conic a b norm)
  · exact HarmonicScale.small hp h5 (by omega) high

end OMA.R_oeis_a309397_R1_H1_R2

