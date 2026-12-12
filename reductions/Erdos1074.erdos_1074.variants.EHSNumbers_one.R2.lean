import FormalConjectures.ErdosProblems.«1074»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
For k³ ≤ log m, both m*k+1 prime and m = k*p with p prime occur on
sets of density zero, even after taking the union over the growing range.
The latter estimate gives an increasing lower bound on the exponent of
m in m! off a negligible set. Apply it to a prospective factorization
of m!+1 whose prime factors are all congruent to one modulo m.
-/

namespace OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R2

namespace EHSShort

open Filter
open scoped Nat.Prime Topology

/-- The pair (k,p) determines m by the quotient (p-1)/k. -/
theorem count (N K : ℕ) :
    ({m : ℕ | ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ (m*k+1).Prime} ∩ Set.Iio N).ncard ≤
      K * π (N*K) := by
  let A := Finset.Icc 1 K ×ˢ Nat.primesLE (N*K)
  let f := fun t : ℕ × ℕ => (t.2 - 1) / t.1
  have hs : {m : ℕ | ∃ k : ℕ, 0 < k ∧ k ≤ K ∧ (m*k+1).Prime} ∩ Set.Iio N ⊆
      (↑(A.image f) : Set ℕ) := by
    rintro m ⟨⟨k,hk,hK,hp⟩,hm⟩
    have hl : m*k < N*K :=
      (Nat.mul_lt_mul_of_pos_right (show m < N from hm) hk).trans_le
        (Nat.mul_le_mul_left N hK)
    apply Finset.mem_image.mpr
    refine ⟨(k,m*k+1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hK⟩,
      Nat.mem_primesLE.mpr ⟨hl,hp⟩⟩, ?_⟩
    exact Nat.mul_div_cancel m hk
  have h := Set.ncard_le_ncard hs (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  refine (h.trans Finset.card_image_le).trans_eq ?_
  simp [A, Nat.card_Icc]

/-- Chebyshev's upper bound at NK turns the cost K·π(NK) into a
vanishing proportion when K is the integer cube root of log N. -/
private theorem negligible (S : Set ℕ)
    (bound : ∀ N K : ℕ, 1 ≤ N → 1 ≤ K →
      (∀ k : ℕ, (k : ℝ)^3 ≤ Real.log (N : ℝ) → k ≤ K) →
      (S ∩ Set.Iio N).ncard ≤ K * π (N*K)) : S.HasDensity 0 := by
  let K := fun N : ℕ => Nat.nthRoot 3 ⌊Real.log (N : ℝ)⌋₊
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cap (N k : ℕ) (h : (k : ℝ)^3 ≤ Real.log (N : ℝ)) : k ≤ K N := by
    apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    exact Nat.le_floor (by push_cast; exact h)
  have hK : Tendsto K atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hlog.eventually (eventually_ge_atTop ((k : ℝ)^3))] with N hN
    exact cap N k hN
  have hNK : Tendsto (fun N : ℕ => N*K N) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [hK.eventually (eventually_ge_atTop 1)] with N hk
    exact Nat.le_mul_of_pos_right N hk
  have hC : 0 < Real.log 4 + 1 := add_pos (Real.log_pos (by norm_num)) one_pos
  have hπ : ∀ᶠ N : ℕ in atTop, (π (N*K N) : ℝ) ≤
      (Real.log 4 + 1) * ((N : ℝ) * K N) / Real.log ((N : ℝ) * K N) := by
    have h := (tendsto_natCast_atTop_atTop.comp hNK).eventually
      (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
    simp only [Function.comp_apply, Nat.floor_natCast] at h
    simpa only [Nat.cast_mul] using h
  have hlim : Tendsto (fun N : ℕ => (Real.log 4 + 1) / (K N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hK)
  simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1, hK.eventually (eventually_ge_atTop 1), hπ] with N hN hk hp
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hkk : 1 ≤ (K N : ℝ) := by exact_mod_cast hk
  have hn₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hn
  have hk₀ : 0 < (K N : ℝ) := zero_lt_one.trans_le hkk
  have hL : (K N : ℝ)^3 ≤ Real.log ((N : ℝ) * K N) := by
    have ht : (K N)^3 ≤ ⌊Real.log (N : ℝ)⌋₊ := Nat.pow_nthRoot_le (.inl (by decide))
    refine le_trans ?_ (Real.log_le_log hn₀ (le_mul_of_one_le_right hn₀.le hkk))
    simpa only [Nat.cast_pow] using (Nat.le_floor_iff (Real.log_nonneg hn)).mp ht
  have hb : ((S ∩ Set.Iio N).ncard : ℝ) ≤ (K N : ℝ) * π (N*K N) := by
    exact_mod_cast bound N (K N) hN hk (cap N)
  calc
    _ ≤ (K N : ℝ) * π (N*K N) / N := div_le_div_of_nonneg_right hb hn₀.le
    _ ≤ (K N : ℝ) * ((Real.log 4 + 1) * ((N : ℝ) * K N) / (K N : ℝ)^3) / N := by
      apply div_le_div_of_nonneg_right _ hn₀.le
      apply mul_le_mul_of_nonneg_left _ hk₀.le
      exact hp.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hL)
    _ = (Real.log 4 + 1) / (K N : ℝ) := by field_simp

theorem short : Set.HasDensity
    {m : ℕ | ∃ k : ℕ, 0 < k ∧ (k : ℝ)^3 ≤ Real.log (m : ℝ) ∧ (m*k+1).Prime} 0 := by
  apply negligible
  intro N K _ _ cap
  refine le_trans ?_ (count N K)
  apply Set.ncard_le_ncard _ ((Set.finite_Iio _).inter_of_right _)
  rintro m ⟨⟨k,hk,hm,hp⟩,hlt⟩
  have hm₀ : 0 < m := by
    by_contra! h
    have h0 : m = 0 := by omega
    apply Nat.not_prime_one
    simpa only [h0, zero_mul, zero_add] using hp
  exact ⟨⟨k,hk,cap k (hm.trans (Real.log_le_log (by positivity)
    (by exact_mod_cast (show m ≤ N from le_of_lt hlt)))),hp⟩,hlt⟩

theorem primes : Set.HasDensity {m : ℕ | m.Prime} 0 := by
  apply negligible
  intro N K _ hk _
  have hs : {m : ℕ | m.Prime} ∩ Set.Iio N ⊆ (↑(Nat.primesLE (N*K)) : Set ℕ) := by
    rintro m ⟨hp,hm⟩
    exact Nat.mem_primesLE.mpr ⟨(le_of_lt (show m < N from hm)).trans
      (Nat.le_mul_of_pos_right N hk),hp⟩
  have hh := Set.ncard_le_ncard hs (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting] at hh
  exact hh.trans (Nat.le_mul_of_pos_left _ hk)

/-- The same growing cutoff also removes integers with a prime
cofactor and a multiplier whose cube is at most log m. -/
theorem multiples : Set.HasDensity
    {m : ℕ | ∃ k p : ℕ, 0 < k ∧ (k : ℝ)^3 ≤ Real.log (m : ℝ) ∧ p.Prime ∧ m = k*p} 0 := by
  apply negligible
  intro N K _ hK cap
  let A := Finset.Icc 1 K ×ˢ Nat.primesLE (N*K)
  let f := fun t : ℕ × ℕ => t.1 * t.2
  have hs : {m : ℕ | ∃ k p : ℕ, 0 < k ∧ (k : ℝ)^3 ≤ Real.log (m : ℝ) ∧
      p.Prime ∧ m = k*p} ∩ Set.Iio N ⊆ (↑(A.image f) : Set ℕ) := by
    rintro m ⟨⟨k,p,hk,hm,hp,rfl⟩,hlt⟩
    have hle : k*p ≤ N := le_of_lt hlt
    have hk' : k ≤ K := cap k (hm.trans (Real.log_le_log
      (Nat.cast_pos.mpr (Nat.mul_pos hk hp.pos)) (by exact_mod_cast hle)))
    have hp' : p ≤ N*K := (Nat.le_mul_of_pos_left p hk).trans
      (hle.trans (Nat.le_mul_of_pos_right N hK))
    exact Finset.mem_image.mpr ⟨(k,p), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk,hk'⟩, Nat.mem_primesLE.mpr ⟨hp',hp⟩⟩, rfl⟩
  have h := Set.ncard_le_ncard hs (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  refine (h.trans Finset.card_image_le).trans_eq ?_
  simp [A, Nat.card_Icc]

end EHSShort

namespace EHSArithmetic

/-- Each additional block of length x supplies another factor x. -/
private theorem pow_block {x : ℕ} (hx : 0 < x) (t : ℕ) :
    x ^ t ∣ (x * t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_dvd_mul ih (Nat.dvd_factorial hx le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- A number outside the short prime multiples has a factorisation with
both factors large. Allocate t blocks to each factor. -/
theorem high_power {m t : ℕ} (ht : 0 < t) (hm : (2*t)^3 ≤ m)
    (hex : ¬ ∃ k p : ℕ, 0 < k ∧ k ≤ 2*t ∧ p.Prime ∧ m = k*p) :
    m^t ∣ m.factorial := by
  have h2 : 2 ≤ 2*t := by omega
  have hkm : 2*t ≤ m := (Nat.le_self_pow (by decide : 3 ≠ 0) (2*t)).trans hm
  have ex : ∃ a : ℕ, 2*t ≤ a ∧ a ∣ m := ⟨m,hkm,dvd_refl _⟩
  let a := Nat.find ex
  have ha : 2*t ≤ a := (Nat.find_spec ex).1
  have ham : a ∣ m := (Nat.find_spec ex).2
  obtain ⟨b,hab⟩ := ham
  have hb : 2*t ≤ b := by
    by_contra! hsmall
    have hbpos : 0 < b := by
      by_contra! h
      have hb0 : b = 0 := by omega
      rw [hb0,mul_zero] at hab
      omega
    have hnp : ¬ a.Prime := fun hp =>
      hex ⟨b,a,hbpos,hsmall.le,hp,hab.trans (mul_comm _ _)⟩
    obtain ⟨u,v,hu,hv,huv⟩ :=
      (Nat.not_prime_iff_exists_mul_eq (h2.trans ha)).mp hnp
    have small (z : ℕ) (hz : z < a) (hz' : z ∣ a) : z < 2*t := by
      by_contra! hn
      exact Nat.find_min ex hz ⟨hn,hz'.trans ⟨b,hab⟩⟩
    have hult := small u hu ⟨v,huv.symm⟩
    have hvlt := small v hv ⟨u,huv.symm.trans (mul_comm _ _)⟩
    have ble : a ≤ (2*t)^2 := by
      rw [← huv,pow_two]
      exact Nat.mul_le_mul hult.le hvlt.le
    apply hm.not_gt
    calc
      m = a*b := hab
      _ < a*(2*t) := Nat.mul_lt_mul_of_pos_left hsmall (by omega)
      _ ≤ (2*t)^2*(2*t) := Nat.mul_le_mul_right _ ble
      _ = (2*t)^3 := by ring
  have size : a*t+b*t ≤ m := by
    rw [hab]
    have ea := Nat.mul_le_mul_left a hb
    have eb := Nat.mul_le_mul_left b ha
    nlinarith
  rw [hab,mul_pow]
  exact (mul_dvd_mul (pow_block (show 0 < a by omega) t) (pow_block (show 0 < b by omega) t)).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
      (Nat.factorial_dvd_factorial (by rwa [← hab])))

/-- Remove the first power of m in the expanded product. -/
theorem lift {m t a b : ℕ} (hm : 0 < m)
    (hprod : (1+m*a)*(1+m*b) = m.factorial+1)
    (hd : m^(t+1) ∣ m.factorial) : m^t ∣ a+b+m*a*b := by
  have he : m*(a+b+m*a*b) = m.factorial := by
    apply Nat.add_right_cancel (m := 1)
    calc
      m*(a+b+m*a*b)+1 = (1+m*a)*(1+m*b) := by ring
      _ = _ := hprod
  rw [pow_succ',← he] at hd
  exact Nat.dvd_of_mul_dvd_mul_left hm hd

/-- Two nontrivial factors of a composite m > 4 take up fewer than
m places together, so their product divides (m-1)!. -/
private theorem square_dvd_factorial {m : ℕ} (hm : 4 < m) (hnp : ¬ m.Prime) :
    m^2 ∣ m.factorial := by
  let x := m.minFac
  let y := m / x
  have hx : 2 ≤ x := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
  have hxy : x ≤ y := Nat.minFac_le_div (by omega) hnp
  have he : x*y = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hy : 3 ≤ y := by
    by_contra! h
    have hle := Nat.mul_le_mul (show x ≤ 2 by omega) (show y ≤ 2 by omega)
    omega
  have hsum : x+y ≤ m-1 := by
    have hlt : x+y < x*y := by nlinarith
    omega
  have hd : m ∣ (m-1).factorial := by
    rw [← he] at hsum ⊢
    exact (mul_dvd_mul (Nat.dvd_factorial (show 0 < x by omega) le_rfl)
      (Nat.dvd_factorial (show 0 < y by omega) le_rfl)).trans
      ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
        (Nat.factorial_dvd_factorial hsum))
  have hpred : m-1+1 = m := by omega
  have hs := Nat.factorial_succ (m-1)
  rw [hpred] at hs
  rw [pow_two,hs]
  exact mul_dvd_mul_left _ hd

/-- Every divisor is one modulo m. Splitting off the least prime divisor
then produces ordered positive multipliers whose sum is zero modulo m. -/
theorem factor {m : ℕ} (hm : 4 < m) (hnp : ¬ m.Prime)
    (hne : m ∉ Erdos1074.EHSNumbers) (hcomp : ¬ (m.factorial+1).Prime) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ Nat.Prime (1+m*a) ∧
      (1+m*a)*(1+m*b) = m.factorial+1 ∧ m ∣ a+b ∧
      (∀ d, d ∣ m.factorial+1 → d ≡ 1 [MOD m]) := by
  have hf := Nat.factorial_pos m
  have all : ∀ d, d ∣ m.factorial+1 → d ≡ 1 [MOD m] := by
    refine induction_on_primes ?_ ?_ ?_
    · intro hd
      have hz := Nat.eq_zero_of_zero_dvd hd
      omega
    · exact fun _ => Nat.ModEq.refl 1
    · intro p d hp ih hd
      have hp' : p ≡ 1 [MOD m] := by
        by_contra hn
        exact hne ⟨by omega,p,hp,hn,(dvd_mul_right _ _).trans hd⟩
      simpa only [one_mul] using hp'.mul (ih ((dvd_mul_left _ _).trans hd))
  let n := m.factorial+1
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime (show n ≠ 1 by unfold n; omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hpq : p ≤ q := Nat.minFac_le_div (show 0 < n by unfold n; omega) hcomp
  have he : p*q = m.factorial+1 := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ p by omega)).mp
    (all p ⟨q,he.symm⟩).symm
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ q by omega)).mp
    (all q ⟨p,he.symm.trans (mul_comm _ _)⟩).symm
  rw [ha,hb] at he hpq
  rw [ha] at hp hp2
  have ha0 : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega,mul_zero] at hp2
    omega
  have hab : a ≤ b := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hpq) (by omega)
  refine ⟨a,b,ha0,hab,hp,he,?_,all⟩
  have hd := lift (t := 1) (by omega) he (square_dvd_factorial hm hnp)
  rw [pow_one] at hd
  exact (Nat.dvd_add_iff_left (show m ∣ m*a*b from ⟨a*b,mul_assoc _ _ _⟩)).mpr hd

end EHSArithmetic

open Filter

/-- Having a prime factorial successor is a separate possible obstruction. -/
def H1 : Prop :=
  Set.HasDensity {m : ℕ | (m.factorial + 1).Prime} 0

/-- The composite branch after removing a zero-density set of indices.
The modular tests increase in depth with m. The last condition concerns
only the complementary factor. -/
def H2 : Prop :=
  Set.HasDensity {m : ℕ | 4 < m ∧ ¬ m.Prime ∧
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ (1+m*a).Prime ∧
      (1+m*a)*(1+m*b) = m.factorial+1 ∧
      Real.log (m : ℝ) < (a : ℝ)^3 ∧ m ≤ 2*b ∧ m ∣ a+b ∧
      (∀ t : ℕ, (2*((t:ℝ)+1))^3 ≤ Real.log (m : ℝ) → m^t ∣ a+b+m*a*b) ∧
      (∀ d : ℕ, d ∣ 1+m*b → d ≡ 1 [MOD m])} 0

private theorem subadd (A B : Set ℕ) (n : ℕ) :
    (A ∪ B).partialDensity Set.univ n ≤
      A.partialDensity Set.univ n + B.partialDensity Set.univ n := by
  have e : (A ∪ B) ∩ Set.Iio n = (A ∩ Set.Iio n) ∪ (B ∩ Set.Iio n) := by
    ext x
    exact or_and_right
  simp only [Set.partialDensity, Set.inter_univ, e, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_union_le (A ∩ Set.Iio n) (B ∩ Set.Iio n)

private theorem zero_union {A B : Set ℕ} (ha : A.HasDensity 0) (hb : B.HasDensity 0) :
    (A ∪ B).HasDensity 0 := by
  unfold Set.HasDensity at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ha.add hb) (fun n => by unfold Set.partialDensity; positivity)
    (subadd A B)

private theorem cover {A B : Set ℕ} (hb : B.HasDensity 0) (h : ∀ m, m ∉ A → m ∈ B) :
    A.HasDensity 1 := by
  have hu : A ∪ B = Set.univ := Set.eq_univ_of_forall fun m => or_iff_not_imp_left.mpr (h m)
  have ht : (A ∪ B).HasDensity 1 := hu.symm ▸ Set.HasDensity.univ_nat_hasDensity_one
  unfold Set.HasDensity at *
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.sub hb)
    tendsto_const_nhds (fun n => sub_le_iff_le_add.mpr (subadd A B n))
    (Set.partialDensity_le_one A Set.univ)

theorem main : H1 → H2 → type_of% @Erdos1074.erdos_1074.variants.EHSNumbers_one := by
  intro h1 h2
  have hsmall := Nat.hasDensity_zero_of_finite (Set.finite_Iic 4)
  have hz := zero_union (zero_union EHSShort.short EHSShort.multiples)
    (zero_union (zero_union hsmall EHSShort.primes) (zero_union h1 h2))
  apply cover hz
  intro m hne
  by_cases hs : ∃ k : ℕ, 0 < k ∧ (k : ℝ)^3 ≤ Real.log (m : ℝ) ∧ (m*k+1).Prime
  · exact .inl (.inl hs)
  by_cases he : ∃ k p : ℕ, 0 < k ∧ (k : ℝ)^3 ≤ Real.log (m : ℝ) ∧ p.Prime ∧ m = k*p
  · exact .inl (.inr he)
  right
  by_cases hm : m ≤ 4
  · exact .inl (.inl hm)
  by_cases hmp : m.Prime
  · exact .inl (.inr hmp)
  by_cases hfp : (m.factorial+1).Prime
  · exact .inr (.inl hfp)
  obtain ⟨a,b,ha,hab,hp,hprod,hd,hall⟩ := EHSArithmetic.factor (lt_of_not_ge hm) hmp hne hfp
  have hsum := Nat.le_of_dvd (by omega : 0 < a+b) hd
  refine .inr (.inr ⟨by omega,hmp,a,b,ha,hab,hp,hprod,?_,by omega,hd,?_,?_⟩)
  · exact lt_of_not_ge fun h => hs ⟨a,ha,h,by rwa [add_comm]⟩
  · intro t ht
    have hbound : ((↑(2*(t+1) : ℕ) : ℝ))^3 ≤ Real.log (m : ℝ) := by
      push_cast
      exact ht
    apply EHSArithmetic.lift (by omega : 0 < m) hprod
    apply EHSArithmetic.high_power (by omega)
    · have hle := hbound.trans (Real.log_le_self (by positivity : (0 : ℝ) ≤ m))
      exact_mod_cast hle
    · rintro ⟨k,p,hk,hkt,hpp,hkp⟩
      have hpow : (k : ℝ)^3 ≤ ((↑(2*(t+1) : ℕ) : ℝ))^3 := by
        exact_mod_cast Nat.pow_le_pow_left hkt 3
      exact he ⟨k,p,hk,hpow.trans hbound,hpp,hkp⟩
  · intro d hdb
    apply hall
    rw [← hprod]
    exact dvd_mul_of_dvd_right hdb _

end OMA.R_Erdos1074_erdos_1074_variants_EHSNumbers_one_R2
