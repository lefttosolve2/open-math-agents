import OMAStatements.S_mo_264161

/-! Anton, MathOverflow 264161. Disjoint geometric dilates, and a factorial-square harmonic estimate. -/


namespace MO264161
open Finset Filter

/-- A factorial square has enough divisors to bound the density of its units
by the reciprocal of an arbitrarily large harmonic sum. -/
theorem exists_small_totient (K : ℕ) : ∃ M : ℕ, M ≠ 0 ∧ M.totient * K ≤ M := by
  classical
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (K : ℝ)).exists
  let F := N.factorial
  let M := F * F
  have hF : F ≠ 0 := Nat.factorial_ne_zero N
  have hM : M ≠ 0 := mul_ne_zero hF hF
  refine ⟨M, hM, ?_⟩
  have hdiv (i : ℕ) (hi : i ∈ range N) : i + 1 ∣ F :=
    Nat.dvd_factorial (Nat.succ_pos i) (Nat.succ_le_of_lt (mem_range.mp hi))
  have hdivM (i : ℕ) (hi : i ∈ range N) : i + 1 ∣ M :=
    dvd_trans (hdiv i hi) (dvd_mul_right F F)
  have hφ (i : ℕ) (hi : i ∈ range N) :
      M.totient = (M / (i+1)).totient * (i+1) := by
    have hJ := hdivM i hi
    have hsq : (i+1) * (i+1) ∣ M := Nat.mul_dvd_mul (hdiv i hi) (hdiv i hi)
    have hquot : i+1 ∣ M / (i+1) := (Nat.dvd_div_iff_mul_dvd hJ).2 hsq
    have h := Nat.totient_gcd_mul_totient_mul (i+1) (M / (i+1))
    rw [Nat.gcd_eq_left hquot, Nat.mul_div_cancel' hJ, Nat.mul_assoc] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (by omega)) h
  have hsub : (range N).image Nat.succ ⊆ M.divisors := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact Nat.mem_divisors.mpr ⟨hdivM i hi, hM⟩
  have hsum : (∑ i ∈ range N, (M / (i+1)).totient) ≤ M := by
    calc
      _ = ∑ j ∈ (range N).image Nat.succ, (M / j).totient := by
        rw [sum_image]; exact Nat.succ_injective.injOn
      _ ≤ ∑ j ∈ M.divisors, (M / j).totient := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ = M := by rw [Nat.sum_div_divisors M Nat.totient, Nat.sum_totient]
  have hreal : (M.totient : ℝ) * (K : ℝ) ≤ (M : ℝ) := by
    calc
      _ ≤ (M.totient : ℝ) * (∑ i ∈ range N, (1 / (i + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)
      _ = ∑ i ∈ range N, ((M / (i+1)).totient : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [mul_one_div, div_eq_iff (by positivity : (i : ℝ) + 1 ≠ 0)]
        exact_mod_cast hφ i hi
      _ ≤ (M : ℝ) := by exact_mod_cast hsum
  exact_mod_cast hreal

end MO264161


open scoped BigOperators

namespace MO264161

/-- Enlarging the set of distinct prime divisors can only decrease the density of units. -/
theorem totient_cross_of_primeFactors_subset {D n : ℕ} (_hD : D ≠ 0) (_hn : n ≠ 0)
    (h : D.primeFactors ⊆ n.primeFactors) : n.totient * D ≤ D.totient * n := by
  classical
  let f : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹
  have he : (∏ p ∈ n.primeFactors, f p) ≤ ∏ p ∈ D.primeFactors, f p := by
    refine Finset.prod_le_prod_of_subset_of_le_one h ?_ ?_
    · intro p hp
      have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      have hp1' : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp1
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1')
    · intro p _ _
      exact sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hr : (n.totient : ℚ) * D ≤ (D.totient : ℚ) * n := by
    rw [Nat.totient_eq_mul_prod_factors n, Nat.totient_eq_mul_prod_factors D]
    change (n : ℚ) * (∏ p ∈ n.primeFactors, f p) * D ≤
      (D : ℚ) * (∏ p ∈ D.primeFactors, f p) * n
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul_of_nonneg_left he (show 0 ≤ (n : ℚ) * D by positivity))
  exact_mod_cast hr

end MO264161

namespace MO264161
open OMA.S_mo_264161

theorem pack {n t : ℕ} [NeZero n] {B : Finset (ZMod n)ˣ} (hB : Avoids n t B)
    {q L : ℕ} (hq : 2 ≤ q) (hc : q.Coprime n) (hL : q ^ L ≤ t) :
    (L+1)*B.card ≤ n.totient := by
  classical
  let u := ZMod.unitOfCoprime q hc
  let f : Fin (L+1) × ↥B → (ZMod n)ˣ := fun x => u ^ (x.1.val) * x.2.val
  have aux (i j : Fin (L+1)) (a b : ↥B) (hl : i.val < j.val)
      (he : u ^ i.val * a.val = u ^ j.val * b.val) : False := by
    let d := j.val - i.val
    have hd : 0 < d := by dsimp [d]; omega
    have hsum : i.val + d = j.val := by dsimp [d]; omega
    have he' : a.val = u ^ d * b.val := by
      apply mul_left_cancel (a := u ^ i.val)
      rw [← mul_assoc, ← pow_add, hsum]; exact he
    have hp1 : 2 ≤ q^d := calc
      2 ≤ q := hq
      _ = q^1 := (pow_one q).symm
      _ ≤ q^d := Nat.pow_le_pow_right (by omega) hd
    have hp2 : q^d ≤ t := (Nat.pow_le_pow_right (by omega) (show d ≤ L by dsimp [d]; omega)).trans hL
    apply hB a.val a.property b.val b.property (q^d) hp1 hp2
    have hez := congrArg (fun z : (ZMod n)ˣ => (z : ZMod n)) he'
    simpa [u] using hez
  have hinj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change u ^ i.val * a.val = u ^ j.val * b.val at h
    rcases lt_trichotomy i.val j.val with hl|he|hg
    · exact (aux i j a b hl h).elim
    · have hij : i = j := Fin.ext he
      subst j
      have hab : a.val = b.val := mul_left_cancel h
      rw [Subtype.ext hab]
    · exact (aux j i b a hg h.symm).elim
  simpa [Fintype.card_prod, ZMod.card_units_eq_totient] using Fintype.card_le_of_injective f hinj

end MO264161

open MO264161 OMA.S_mo_264161

theorem OMA.solution : type_of% @OMA.S_mo_264161.main := by
  classical
  constructor
  · intro n t hn _ _ B hB q L hq hc hL
    haveI : NeZero n := ⟨by omega⟩
    exact pack hB hq hc hL
  · intro K
    obtain ⟨M,hM,hm⟩ := exists_small_totient K
    refine ⟨K*(2*(M^K+2))+1, ?_⟩
    intro n hn h13 B _ hB
    have hn0 : n ≠ 0 := by omega
    haveI : NeZero n := ⟨hn0⟩
    have hcard : B.card ≤ n.totient := by
      simpa only [ZMod.card_units_eq_totient] using (Finset.card_le_univ B)
    by_cases hd : K * n.totient ≤ n
    · exact (Nat.mul_le_mul_left K hcard).trans hd
    by_cases hs : M.primeFactors ⊆ n.primeFactors
    · have h := totient_cross_of_primeFactors_subset hM hn0 hs
      have h1 := Nat.mul_le_mul_left K h
      have h2 := Nat.mul_le_mul_right n hm
      have h3 : (K*n.totient)*M ≤ n*M := by nlinarith only [h1,h2]
      exact (Nat.mul_le_mul_left K hcard).trans (Nat.le_of_mul_le_mul_right h3 (by omega))
    · obtain ⟨p,hp,hpn⟩ := Finset.not_subset.mp hs
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hcp := hp'.coprime_iff_not_dvd.mpr (fun h => hpn (Nat.mem_primeFactors.mpr ⟨hp',h,hn0⟩))
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.dvd_of_mem_primeFactors hp)
      have hφ : 2*(M^K+2) ≤ n.totient := by
        by_contra! hh
        have he := Nat.mul_le_mul_left K hh.le
        omega
      have ht : p^K ≤ n.totient / 2 - 2 := (Nat.pow_le_pow_left hle K).trans (by omega)
      have h := pack hB hp'.two_le hcp ht
      exact (Nat.mul_le_mul_right B.card (show K ≤ K+1 by omega)).trans (h.trans (Nat.totient_le n))
