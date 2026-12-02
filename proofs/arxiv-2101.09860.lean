import OMAStatements.S_arxiv_2101_09860
import Mathlib

-- Problem: the q-square root of a normalized generating function (arXiv 2101.09860, Lemmas 4.2, 4.3)
-- Lemma 4.2: the n-th coefficient of b(qt) b(q⁻¹t) is the antidiagonal sum, rewritten over range.
-- Lemma 4.3: splitting off i = 0 and i = n gives a_n = (q^n + q^-n) b_n + (middle terms); since q is
-- not a root of unity, q^n + q^-n ≠ 0, so b_n is determined recursively (uniqueness by strong
-- induction) and the recursion defines a solution (existence).

namespace OMA.P2101_09860

open OMA.S_arxiv_2101_09860 Finset

variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]

theorem zpow_aux (q : F) (hq : q ≠ 0) (i j : ℕ) :
    q ^ i * q⁻¹ ^ j = q ^ (2 * (i : ℤ) - ((i + j : ℕ) : ℤ)) := by
  rw [show 2 * (i : ℤ) - ((i + j : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) by push_cast; ring,
    zpow_sub₀ hq, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

theorem coeff_qProd (q : F) (hq : q ≠ 0) (b : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (qProd q b) = qSum q b (range (n + 1)) n := by
  unfold qProd qSum
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [PowerSeries.coeff_rescale]
  have e := zpow_aux q hq i (n - i)
  rw [show i + (n - i) = n by omega] at e
  rw [← e, map_mul, map_pow, map_pow]
  ring

theorem t_ne (q : F) (hq : q ≠ 0) (hroot : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (n : ℕ) (hn : 1 ≤ n) :
    q ^ n + (q ^ n)⁻¹ ≠ 0 := by
  intro h
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq
  have h2 : q ^ n * q ^ n = -1 := by
    have : q ^ n * (q ^ n + (q ^ n)⁻¹) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_inv_cancel₀ hqn] at this
    linear_combination this
  apply hroot (4 * n) (by omega)
  rw [show 4 * n = n + n + (n + n) by ring, pow_add, pow_add, h2]
  norm_num

theorem split (q : F) (b : PowerSeries A) (hb : PowerSeries.constantCoeff b = 1) (n : ℕ)
    (hn : 1 ≤ n) :
    qSum q b (range (n + 1)) n =
      (q ^ n + (q ^ n)⁻¹) • PowerSeries.coeff n b + qSum q b (Ico 1 n) n := by
  have hb0 : PowerSeries.coeff 0 b = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hb
  unfold qSum
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  simp only [Nat.sub_zero, Nat.sub_self, hb0, Nat.cast_zero, mul_zero, zero_sub, one_mul,
    mul_one, Nat.zero_add]
  rw [show 2 * (n : ℤ) - n = n by ring, zpow_natCast, zpow_neg, zpow_natCast, Algebra.smul_def,
    map_add]
  ring

noncomputable def cseq (q : F) (a : PowerSeries A) (n : ℕ) : A :=
  Nat.strongRec (motive := fun _ => A) (fun n ih =>
    if h : n = 0 then 1 else
      (q ^ n + (q ^ n)⁻¹)⁻¹ • (PowerSeries.coeff n a -
        ∑ i ∈ (Ico 1 n).attach,
          ih i.1 (Finset.mem_Ico.1 i.2).2 *
            ih (n - i.1) (Nat.sub_lt (by omega) (Finset.mem_Ico.1 i.2).1) *
            algebraMap F A (q ^ (2 * (i.1 : ℤ) - (n : ℤ))))) n

theorem cseq_zero (q : F) (a : PowerSeries A) : cseq q a 0 = 1 := by
  unfold cseq
  rw [Nat.strongRec_eq]
  simp

theorem cseq_pos (q : F) (a : PowerSeries A) (n : ℕ) (hn : n ≠ 0) :
    cseq q a n = (q ^ n + (q ^ n)⁻¹)⁻¹ • (PowerSeries.coeff n a -
      ∑ i ∈ Ico 1 n, cseq q a i * cseq q a (n - i) *
        algebraMap F A (q ^ (2 * (i : ℤ) - (n : ℤ)))) := by
  rw [cseq, Nat.strongRec_eq, dif_neg hn]
  congr 2
  exact Finset.sum_attach (Ico 1 n) (fun i => cseq q a i * cseq q a (n - i) *
    algebraMap F A (q ^ (2 * (i : ℤ) - (n : ℤ))))

end OMA.P2101_09860

open OMA.S_arxiv_2101_09860 OMA.P2101_09860 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_09860.main := by
  intro F A _ _ _ q hq hroot
  have part1 : ∀ a b : PowerSeries A,
      a = qProd q b ↔ ∀ n : ℕ, PowerSeries.coeff n a = qSum q b (range (n + 1)) n := by
    intro a b
    rw [PowerSeries.ext_iff]
    simp only [coeff_qProd q hq]
  have formula : ∀ a b : PowerSeries A, PowerSeries.constantCoeff b = 1 → a = qProd q b →
      ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n b =
        (q ^ n + (q ^ n)⁻¹)⁻¹ • (PowerSeries.coeff n a - qSum q b (Ico 1 n) n) := by
    intro a b hb hab n hn
    have h := (part1 a b).1 hab n
    rw [split q b hb n hn] at h
    rw [h, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (t_ne q hq hroot n hn), one_smul]
  refine ⟨part1, fun a ha => ⟨?_, formula a⟩⟩
  refine ⟨PowerSeries.mk (cseq q a), ⟨?_, ?_⟩, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, cseq_zero]
  · rw [part1]
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [qSum, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ha]
      simp [cseq_zero]
    · have hb : PowerSeries.constantCoeff (PowerSeries.mk (cseq q a)) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, cseq_zero]
      rw [split q _ hb n hn, PowerSeries.coeff_mk, cseq_pos q a n (by omega)]
      have : qSum q (PowerSeries.mk (cseq q a)) (Ico 1 n) n =
          ∑ i ∈ Ico 1 n, cseq q a i * cseq q a (n - i) *
            algebraMap F A (q ^ (2 * (i : ℤ) - (n : ℤ))) := by
        simp only [qSum, PowerSeries.coeff_mk]
      rw [this, smul_smul, mul_inv_cancel₀ (t_ne q hq hroot n hn), one_smul, sub_add_cancel]
  · rintro b ⟨hb, hab⟩
    have hb0 : PowerSeries.coeff 0 b = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hb
    ext n
    rw [PowerSeries.coeff_mk]
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hb0, cseq_zero]
      · rw [formula a b hb hab n hn, cseq_pos q a n (by omega)]
        congr 2
        unfold qSum
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Ico.1 hi
        rw [ih i hi'.2, ih (n - i) (by omega)]
