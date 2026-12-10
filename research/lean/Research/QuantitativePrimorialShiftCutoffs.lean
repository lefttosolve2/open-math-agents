import Research.PrimorialShiftCutoffs
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Logarithmic primorial obstructions for prime shifts

A finite Euler product dominates the harmonic sum up to the base sieve limit.
Averaging and the Chinese remainder theorem then cover almost `r log r`
arbitrary shifts with the first `r` primes.
-/

open Finset
open scoped BigOperators

namespace PrimeShiftCover

/-- The smooth-number Euler product contains the first m terms of the harmonic series. -/
theorem harmonic_le_primorial_ratio (m : ℕ) :
    let D := ∏ p ∈ (m+1).primesBelow, p
    (harmonic m : ℝ) ≤ (D : ℝ) / D.totient := by
  classical
  let S := (m+1).primesBelow
  let D := ∏ p ∈ S, p
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := Nat.prime_of_mem_primesBelow h
  have hd : 0 < D := prod_pos fun p h => (hp p h).pos
  have hφ : D.totient = ∏ p ∈ S, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hp]
    change D / D * _ = _
    rw [Nat.div_self hd, one_mul]
  let f (n : ℕ) := (n : ℝ)⁻¹
  have h1 : f 1 = 1 := by simp [f]
  have hmul {a b : ℕ} (_ : a.Coprime b) : f (a*b) = f a * f b := by simp [f, mul_comm]
  have small {p : ℕ} (h : p.Prime) : (p : ℝ)⁻¹ < 1 := by
    have : 1 < (p : ℝ) := by exact_mod_cast h.one_lt
    exact inv_lt_one_of_one_lt₀ this
  have hs {p : ℕ} (h : p.Prime) : Summable fun j : ℕ => ‖f (p^j)‖ := by
    simpa [f, Real.norm_eq_abs] using
      summable_geometric_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p)) (small h)
  have euler := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    h1 (@hmul) (@hs) (m+1)).2
  let e : Fin m ↪ (m+1).smoothNumbers :=
    ⟨fun j => ⟨j.val+1, Nat.mem_smoothNumbers_of_lt (by omega) (by have := j.isLt; omega)⟩,
      fun i j h => Fin.ext (by simpa using congrArg Subtype.val h)⟩
  have hle := euler.summable.sum_le_tsum (univ.map e) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [sum_map, euler.tsum_eq] at hle
  have hpartial : (harmonic m : ℝ) ≤ ∏ p ∈ S, ∑' j : ℕ, f (p^j) := by
    change ∑ j : Fin m, (((j.val+1 : ℕ) : ℝ)⁻¹) ≤ _ at hle
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j+1 : ℕ) : ℝ)⁻¹)] at hle
    simpa [harmonic, f] using hle
  refine hpartial.trans_eq ?_
  change _ = (D : ℝ) / D.totient
  rw [hφ, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun p h => ?_
  have hp1 : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  have g := tsum_geometric_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p)) (small (hp p h))
  simpa only [f, Nat.cast_pow, inv_pow] using g.trans (show (1-(p:ℝ)⁻¹)⁻¹ = p / ((p-1:ℕ):ℝ) by
    rw [Nat.cast_sub (hp p h).one_le, Nat.cast_one]
    field_simp)


/-- A base sieve through m leaves one fresh prime per surviving shift. -/
theorem primorial_blocks_harmonic_prefix (m r L : ℕ)
    (hr : (m+1).primesBelow.card ≤ r)
    (hlen : (L : ℝ) ≤ (r-(m+1).primesBelow.card : ℕ) * (harmonic m : ℝ))
    (s : ℕ → ℕ) :
    let M := ∏ i ∈ range r, Nat.nth Nat.Prime i
    ∃ b < M, ∀ n > M, n ≡ b [MOD M] → ∀ i < L, ¬ (n+s i).Prime := by
  let S := (m+1).primesBelow
  let D := ∏ p ∈ S, p
  have hpr (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hd : 0 < D := prod_pos fun p hp => (hpr p hp).pos
  have hφ : (0 : ℝ) < D.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hratio : (harmonic m : ℝ)*D.totient ≤ D :=
    (le_div_iff₀ hφ).mp (harmonic_le_primorial_ratio m)
  let T := range L
  obtain ⟨a,_,ha⟩ := few_surviving_shifts s T hd
  let t := (T.filter fun i => (a+s i).Coprime D).card
  have ht : D*t ≤ L*D.totient := by simpa [T,t] using ha
  have fit : t ≤ r-S.card := by
    have ha' : (D : ℝ)*t ≤ (L : ℝ)*D.totient := by exact_mod_cast ht
    have h := calc
      (D : ℝ)*t ≤ (L : ℝ)*D.totient := ha'
      _ ≤ ((r-S.card : ℕ) : ℝ) * (harmonic m : ℝ) * D.totient := mul_le_mul_of_nonneg_right hlen hφ.le
      _ = (r-S.card : ℕ) * ((harmonic m : ℝ) * D.totient) := by ring
      _ ≤ (r-S.card : ℕ) * (D:ℝ) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = D * ((r-S.card : ℕ) : ℝ) := mul_comm _ _
    exact_mod_cast le_of_mul_le_mul_left h (by exact_mod_cast hd : (0:ℝ)<D)
  obtain ⟨P, pp, dis, hc, hprod⟩ := primorial_complement (m+1) r hr
  change P.card = r-D.primeFactors.card at hc
  rw [show D.primeFactors = S from Nat.primeFactors_prod hpr] at hc
  change D * (∏ p ∈ P, p) = ∏ i ∈ range r, Nat.nth Nat.Prime i at hprod
  have fresh (p : ℕ) (h : p ∈ P) : p.Prime ∧ ¬p ∣ D := by
    exact ⟨pp p h, fun hdiv => disjoint_left.mp dis h (Nat.mem_primeFactors.mpr ⟨pp p h,hdiv,hd.ne'⟩)⟩
  obtain ⟨b,hb,_,hit⟩ := extend_with_prescribed_primes T s D a hd P fresh (hc.symm ▸ fit)
  rw [hprod] at hb hit
  refine ⟨b,hb,?_⟩
  intro n hn hnb i hi hp
  have cop := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (first_primes_product_spec r).1 (by omega))
  exact hit i (mem_range.mpr hi) ((hnb.add_right (s i)).gcd_eq.symm.trans cop)

/-- Sieving through m and reserving at least r−m larger primes blocks a
prefix of length floor((r−m) log(m+1)). -/
theorem primorial_blocks_log_sieve (r m : ℕ) (hm : m ≤ r) (s : ℕ → ℕ) :
    let M := ∏ i ∈ range r, Nat.nth Nat.Prime i
    ∃ b < M, ∀ n > M, n ≡ b [MOD M] →
      ∀ i < ⌊((r-m : ℕ) : ℝ) * Real.log ((m+1 : ℕ) : ℝ)⌋₊, ¬ (n+s i).Prime := by
  have hs : (m+1).primesBelow ⊆ Icc 1 m := by
    intro p hp
    have h := Nat.mem_primesBelow.mp hp
    exact mem_Icc.mpr ⟨h.2.one_le, by omega⟩
  have hc : (m+1).primesBelow.card ≤ m := by simpa using card_le_card hs
  apply primorial_blocks_harmonic_prefix m r _ (hc.trans hm)
  have logpos : 0 ≤ Real.log ((m+1 : ℕ) : ℝ) := Real.log_nonneg (by simp)
  refine (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) logpos)).trans ?_
  exact mul_le_mul (by exact_mod_cast Nat.sub_le_sub_left hc r)
    (log_add_one_le_harmonic m) logpos (Nat.cast_nonneg _)

/-- One explicit choice for every r, with no asymptotic threshold. -/
theorem primorial_blocks_logarithmic_prefix (r : ℕ) (s : ℕ → ℕ) :
    let M := ∏ i ∈ range r, Nat.nth Nat.Prime i
    ∃ b < M, ∀ n > M, n ≡ b [MOD M] →
      ∀ i < ⌊((r-r/2 : ℕ) : ℝ) * Real.log ((r/2+1 : ℕ) : ℝ)⌋₊, ¬ (n+s i).Prime :=
  primorial_blocks_log_sieve r (r/2) (Nat.div_le_self _ _) s

private theorem exists_logarithmic_sieve_parameter (c : ℝ) (hc : c < 1) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ m ≤ r,
      c * r * Real.log r ≤ ((r-m:ℕ):ℝ) * Real.log ((m+1:ℕ):ℝ) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (2:ℝ) (2/(1-c)))
  have hq2 : (2:ℝ) < q := (le_max_left _ _).trans_lt hq
  have hqnat : 2 < q := by exact_mod_cast hq2
  have hqpos : (0:ℝ) < q := by positivity
  have hε : 2 < (q:ℝ)*(1-c) := (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hq)
  refine ⟨q^q,?_⟩
  intro r hr
  let m := r/q
  have hmr : m ≤ r := Nat.div_le_self _ _
  have hrpos : 0 < r := (pow_pos (by omega : 0<q) _).trans_le hr
  have hrq : (q:ℝ)^q ≤ r := by exact_mod_cast hr
  have hratio : (m:ℝ)*q ≤ r := by exact_mod_cast Nat.div_mul_le_self r q
  have hlo : r ≤ q*(m+1) := by
    have h := Nat.mod_add_div r q
    have h' := Nat.mod_lt r (by omega : 0<q)
    dsimp [m]
    rw [Nat.mul_add_one]
    omega
  have hlo' : (r:ℝ) ≤ (q:ℝ)*((m+1:ℕ):ℝ) := by exact_mod_cast hlo
  have hlog₁ := Real.log_le_log (pow_pos hqpos _) hrq
  rw [Real.log_pow] at hlog₁
  have hlog₂ := Real.log_le_log (by exact_mod_cast hrpos) hlo'
  rw [Real.log_mul (ne_of_gt hqpos) (by positivity)] at hlog₂
  have hrlog : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast hrpos)
  have div1 : (1 - 1/(q:ℝ))*r ≤ ((r-m:ℕ):ℝ) := by
    rw [Nat.cast_sub hmr]
    field_simp
    linarith
  have div2 : (1 - 1/(q:ℝ))*Real.log r ≤ Real.log ((m+1:ℕ):ℝ) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlog₂ hqpos.le]
  have cfit : c ≤ (1 - 1/(q:ℝ))^2 := by
    have : c ≤ 1 - 2 / (q:ℝ) := by
      field_simp
      linarith
    refine this.trans ?_
    calc 1 - 2/(q:ℝ) = (1-1/(q:ℝ))^2 - (1/(q:ℝ))^2 := by ring
         _ ≤ _ := sub_le_self _ (sq_nonneg _)
  have hp : 0 ≤ 1 - 1/(q:ℝ) := by
    have := (div_le_one hqpos).mpr (show (1:ℝ) ≤ q by linarith)
    linarith
  refine ⟨m,hmr,?_⟩
  calc c * r * Real.log r ≤ (1-1/(q:ℝ))^2 * r * Real.log r :=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cfit (Nat.cast_nonneg _)) hrlog
    _ = ((1-1/(q:ℝ))*r) * ((1-1/(q:ℝ))*Real.log r) := by ring
    _ ≤ ((r-m:ℕ):ℝ) * Real.log ((m+1:ℕ):ℝ) :=
         mul_le_mul div1 div2 (mul_nonneg hp hrlog) (Nat.cast_nonneg _)

/-- Every constant c < 1 gives a uniform obstruction of length floor(c r log r)
on the primorial for all sufficiently large r. -/
theorem primorial_blocks_nearly_r_log_r (c : ℝ) (hc : c < 1) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ s : ℕ → ℕ,
      let M := ∏ i ∈ range r, Nat.nth Nat.Prime i
      ∃ b < M, ∀ n > M, n ≡ b [MOD M] →
        ∀ i < ⌊c * r * Real.log r⌋₊, ¬ (n+s i).Prime := by
  obtain ⟨r₀, h⟩ := exists_logarithmic_sieve_parameter c hc
  refine ⟨r₀, ?_⟩
  intro r hr s
  obtain ⟨m,hm,hfit⟩ := h r hr
  obtain ⟨b,hb,hit⟩ := primorial_blocks_log_sieve r m hm s
  exact ⟨b,hb, fun n hn hnb i hi => hit n hn hnb i (hi.trans_le (Nat.floor_le_floor hfit))⟩

/-- Any cutoff guaranteeing a prime shift at arbitrarily large starts in every
residue class has asymptotic lower leading coefficient at least one. -/
theorem cutoff_logarithmic_leading_constant (c : ℝ) (hc : c < 1) :
    ∃ r₀ : ℕ, ∀ s K : ℕ → ℕ,
      (∀ r M b : ℕ, 0 < M → b < M → M.primeFactors.card ≤ r →
        ∀ B : ℕ, ∃ n > B, n ≡ b [MOD M] ∧ ∃ i < K r, (n+s i).Prime) →
      ∀ r ≥ r₀, c * r * Real.log r < (K r : ℝ) := by
  obtain ⟨r₀,h⟩ := primorial_blocks_nearly_r_log_r c hc
  refine ⟨r₀, ?_⟩
  intro s K cover r hr
  obtain ⟨b,hb,hit⟩ := h r hr s
  obtain ⟨hM,hnp⟩ := first_primes_product_spec r
  obtain ⟨n,hn,hnb,i,hi,hp⟩ := cover r _ b hM hb hnp.le _
  apply Nat.lt_of_floor_lt
  by_contra! hbad
  exact hit n hn hnb i (hi.trans_le hbad) hp

end PrimeShiftCover

#print axioms PrimeShiftCover.harmonic_le_primorial_ratio
#print axioms PrimeShiftCover.primorial_blocks_harmonic_prefix
#print axioms PrimeShiftCover.primorial_blocks_nearly_r_log_r
#print axioms PrimeShiftCover.cutoff_logarithmic_leading_constant
