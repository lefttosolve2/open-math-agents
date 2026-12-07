import FormalConjectures.ErdosProblems.«252»
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Real.Irrational

/-!
Streamlined version of the dilation-grid proof of Erdős Problem 252
(adapted from github.com/tokengr1nder/Erdos252, GPL-3.0).
This derivative work is distributed under the GNU General Public License, version 3 or later.
-/

namespace E252
open Filter Finset
open scoped Nat BigOperators Topology ArithmeticFunction.sigma
noncomputable section

private lemma sumS (k : ℕ) : Summable (fun n : ℕ => (σ k n : ℝ) / (n ! : ℝ)) := by
  refine .of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (Real.summable_pow_div_factorial ((2 : ℝ) ^ (k + 1)))
  gcongr
  exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ k n).trans
    ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le (k + 1)).trans_eq (pow_right_comm 2 n (k + 1)))

private lemma sigSq (k n : ℕ) (hn : 0 < n) : (σ k n : ℝ) ≤ 2 * (n : ℝ) ^ k * √(n : ℝ) := by
  let S := Icc 1 (Nat.sqrt n)
  have hcov : n.divisors ⊆ S ∪ S.image (n / ·) := fun d hd => by
    have hdvd := Nat.dvd_of_mem_divisors hd
    rcases Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' hdvd).symm with h | h
    · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n / d, mem_Icc.mpr ⟨Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd), h⟩, Nat.div_div_self hdvd hn.ne'⟩)
  have hdiv : n.divisors.card ≤ 2 * Nat.sqrt n :=
    (card_le_card hcov).trans ((card_union_le _ _).trans (by simpa [S, two_mul] using card_image_le (s := S) (f := (n / ·))))
  have hnat : σ k n ≤ n.divisors.card * n ^ k := by
    simpa only [ArithmeticFunction.sigma_apply, sum_const, nsmul_eq_mul, Nat.cast_id] using
      sum_le_sum (s := n.divisors) fun d hd => Nat.pow_le_pow_left (Nat.divisor_le hd) k
  have hc : (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) :=
    (by exact_mod_cast hdiv : (n.divisors.card : ℝ) ≤ 2 * Nat.sqrt n).trans (by linarith [Real.nat_sqrt_le_real_sqrt (a := n)])
  calc (σ k n : ℝ) ≤ n.divisors.card * (n : ℝ) ^ k := by exact_mod_cast hnat
    _ ≤ 2 * (n : ℝ) ^ k * √(n : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg n) k)]

private def dR (h : ℕ) (x : ℝ) : ℝ := 1 / ∏ j ∈ range h, (x - (j : ℝ))
private def sP (j L : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range L, (Nat.stirlingSecond i j : ℝ) / x ^ (i + 1)
private def sE (j L : ℕ) (x : ℝ) : ℝ := dR (j + 1) x - sP j L x

private lemma sEb (H L : ℕ) (x : ℝ) (hx : (H : ℝ) ≤ x) (j : ℕ) (hH : j + 1 ≤ H) :
    0 ≤ sE j L x ∧ sE j L x ≤ (H : ℝ) ^ L / x ^ (L + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast (show 0 < H by omega)) hx
  have hd : ∀ h, 1 ≤ h → h ≤ H → 0 < dR h x ∧ dR h x ≤ 1 / x := fun h hh => by
    induction h, hh using Nat.le_induction with
    | base => intro _; simp only [dR, range_one, prod_singleton, Nat.cast_zero, sub_zero]; exact ⟨one_div_pos.mpr hx0, le_rfl⟩
    | succ h hh ih =>
      intro hH'
      have hdiff : (1 : ℝ) ≤ x - h := by linarith [(by exact_mod_cast hH' : (h : ℝ) + 1 ≤ H)]
      have hb := ih (by omega)
      rw [show dR (h + 1) x = dR h x / (x - (h : ℝ)) by simp only [dR, prod_range_succ, div_div]]
      exact ⟨div_pos hb.1 (by linarith), (div_le_self hb.1.le hdiff).trans hb.2⟩
  induction L generalizing j with
  | zero => have h := hd (j + 1) j.succ_pos hH; simpa [sE, sP] using And.intro h.1.le h.2
  | succ L ih =>
    obtain _ | j := j
    · simp [sE, dR, sP, sum_range_succ', Nat.stirlingSecond]; positivity
    have hjR : (j : ℝ) + 2 ≤ H := by exact_mod_cast hH
    have hp := ih j (by omega); have hc := ih (j + 1) hH
    have hpoly : sP (j + 1) (L + 1) x = (sP j L x + ((j : ℝ) + 1) * sP (j + 1) L x) / x := by
      simp only [sP, sum_range_succ', Nat.stirlingSecond_zero_succ, Nat.cast_zero, zero_div, add_zero, mul_sum, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i _ => by push_cast [Nat.stirlingSecond_succ_succ]; ring
    have herr : sE (j + 1) (L + 1) x = (sE j L x + ((j : ℝ) + 1) * sE (j + 1) L x) / x := by
      have hds : dR (j + 2) x = dR (j + 1) x / (x - ((j : ℝ) + 1)) := by simp only [dR, prod_range_succ, div_div, Nat.cast_succ]
      simp only [sE, hpoly, hds]; have : x - ((j : ℝ) + 1) ≠ 0 := by linarith
      field_simp [hx0.ne', this]; ring
    rw [herr]
    refine ⟨div_nonneg (add_nonneg hp.1 (mul_nonneg (by positivity) hc.1)) hx0.le, ?_⟩
    rw [div_le_iff₀ hx0, show (H : ℝ) ^ (L + 1) / x ^ (L + 1 + 1) * x = H * (H ^ L / x ^ (L + 1)) by field_simp; ring]
    nlinarith [hp.2, mul_le_mul_of_nonneg_left hc.2 (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1),
      mul_le_mul_of_nonneg_right hjR (by positivity : 0 ≤ (H : ℝ) ^ L / x ^ (L + 1))]

private def sT (k n : ℕ) : ℝ := ((n - 1).factorial : ℝ) * (Erdos252.erdos_252_sum k - ∑ m ∈ range n, (σ k m : ℝ) / (m ! : ℝ))
private def tM (k n : ℕ) : ℝ := ∑ j ∈ range (k + 1), (σ k (n + (j + 1)) : ℝ) * sP j (k + 1) ((n + (j + 1) : ℕ) : ℝ)
private def tE (k n : ℕ) : ℝ := sT k (n + 1) - tM k n

private lemma evInt (k : ℕ) (hx : ¬ Irrational (Erdos252.erdos_252_sum k)) : ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, sT k n = z := by
  obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hx
  filter_upwards [eventually_ge_atTop (r.den + 1)] with n hn
  obtain ⟨c, hc⟩ := Nat.dvd_factorial r.pos (by omega : r.den ≤ n - 1)
  have hzp : ((n - 1).factorial : ℝ) * ∑ m ∈ range n, (σ k m : ℝ) / (m ! : ℝ) = ((∑ m ∈ range n, ((n - 1).factorial / m !) * σ k m : ℕ) : ℤ) := by
    push_cast [mul_sum]
    exact sum_congr rfl fun m hm => by push_cast [Nat.factorial_dvd_factorial (Nat.le_sub_one_of_lt (mem_range.mp hm))]; field
  refine ⟨(c : ℤ) * r.num - ((∑ m ∈ range n, ((n - 1).factorial / m !) * σ k m : ℕ) : ℤ), ?_⟩
  rw [sT, mul_sub, hzp, hr, Rat.cast_def, hc]; push_cast; field_simp

private lemma tEm (k : ℕ) : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * tE k n) atTop (𝓝 0) := by
  let blk (n j : ℕ) : ℝ := (σ k (n + j) : ℝ) / (n.ascFactorial (j + 1) : ℝ)
  have hblk (n : ℕ) (hn : 0 < n) : HasSum (blk n) (sT k n) := by
    rw [sT, Erdos252.erdos_252_sum, ← (sumS k).sum_add_tsum_nat_add n, add_sub_cancel_left]
    refine (((summable_nat_add_iff n).2 (sumS k)).hasSum.mul_left _).congr_fun fun j => ?_
    dsimp only [blk]
    rw [Nat.add_comm j n, mul_div_left_comm, show n + j = n + (j + 1) - 1 by omega,
      ← Nat.factorial_mul_ascFactorial' n (j + 1) hn, Nat.cast_mul, div_mul_eq_div_div, div_self (by positivity), mul_one_div]
  have hdc (n h : ℕ) : dR h ((n + h : ℕ) : ℝ) = 1 / ((n + 1).ascFactorial h : ℝ) := by
    rw [dR, ← Nat.add_descFactorial_eq_ascFactorial, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact congrArg (1 / ·) (prod_congr rfl fun j hj => (Nat.cast_sub (by have := mem_range.mp hj; omega)).symm)
  have heq (n : ℕ) : tE k n = (∑' r : ℕ, blk (n + 1) (r + (k + 1))) +
      ∑ j ∈ range (k + 1), (σ k (n + (j + 1)) : ℝ) * sE j (k + 1) ((n + (j + 1) : ℕ) : ℝ) := by
    unfold tE tM sE
    rw [← (hblk (n + 1) (by omega)).tsum_eq, ← (hblk (n + 1) (by omega)).summable.sum_add_tsum_nat_add (k + 1)]
    simp_rw [hdc, mul_sub, sum_sub_distrib]; simp only [blk, Nat.add_right_comm n 1, Nat.add_assoc, mul_one_div]; ring
  have hsig {n m : ℕ} (hnm : n + 1 ≤ m) : (σ k m : ℝ) ≤ (2 / √((n : ℝ) + 1)) * (m : ℝ) ^ (k + 1) := by
    rw [div_mul_eq_mul_div]
    calc (σ k m : ℝ) ≤ 2 * (m : ℝ) ^ k * √(m : ℝ) := sigSq k m (by omega)
      _ = 2 * (m : ℝ) ^ (k + 1) / √(m : ℝ) := by simp only [pow_succ, mul_assoc, mul_div_assoc, Real.div_sqrt]
      _ ≤ 2 * (m : ℝ) ^ (k + 1) / √((n : ℝ) + 1) := by gcongr; exact_mod_cast hnm
  have hlim (C : ℝ) : Tendsto (fun n : ℕ => C / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => √(n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_apply, Real.sqrt_div_self', mul_one_div, mul_zero] using (hsq.comp (tendsto_add_atTop_nat 1)).const_mul C
  have hf : Tendsto (fun n : ℕ => ∑ j ∈ range (k + 1), ((n : ℝ) + 1) * (σ k (n + (j + 1)) : ℝ) * sE j (k + 1) ((n + (j + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := range (k + 1))]; exact tendsto_finsetSum (range (k + 1)) fun j hj =>
      squeeze_zero_norm' ((eventually_ge_atTop (k + 1)).mono fun n hn => by
        have hx : (0 : ℝ) < ((n + (j + 1) : ℕ) : ℝ) := by positivity
        have he := sEb (k + 1) (k + 1) ((n + (j + 1) : ℕ) : ℝ) (by exact_mod_cast (show k + 1 ≤ n + (j + 1) by omega)) j (by have := mem_range.mp hj; omega)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) * (σ k (n + (j + 1)) : ℝ)) he.1)]
        calc ((n : ℝ) + 1) * (σ k (n + (j + 1)) : ℝ) * sE j (k + 1) ((n + (j + 1) : ℕ) : ℝ)
            ≤ ((n + (j + 1) : ℕ) : ℝ) * ((2 / √((n : ℝ) + 1)) * ((n + (j + 1) : ℕ) : ℝ) ^ (k + 1)) * (((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((n + (j + 1) : ℕ) : ℝ) ^ (k + 1 + 1)) :=
              mul_le_mul (mul_le_mul (by norm_cast; omega) (hsig (by omega)) (by positivity) hx.le) he.2 he.1 (by positivity)
          _ = 2 * ((k : ℝ) + 1) ^ (k + 1) / √((n : ℝ) + 1) := by push_cast; field_simp; ring) (hlim _)
  have ho : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∑' r : ℕ, blk (n + 1) (r + (k + 1))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity) (tsum_nonneg fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      ((eventually_ge_atTop 1).mono fun n hn => by
        have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        let C := (2 / √((n : ℝ) + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)
        have hterm (r : ℕ) : blk (n + 1) (r + (k + 1)) ≤ C / ((n : ℝ) + 1) ^ (r + 1) := by
          dsimp only [blk, C]
          have hlin : n + 1 + (r + (k + 1)) ≤ (k + 1) * (n + 1 + (r + 1)) := by nlinarith [Nat.mul_le_mul_right (n + r + 1) (show 0 < k + 1 by omega)]
          have hasc : (n + 1 + (r + (k + 1))) ^ (k + 1) * (n + 1) ^ (r + 1) ≤ (k + 1) ^ (k + 1) * (n + 1).ascFactorial (r + (k + 1) + 1) := by
            calc _ ≤ ((k + 1) ^ (k + 1) * (n + 1 + (r + 1)).ascFactorial (k + 1)) * (n + 1).ascFactorial (r + 1) :=
                  Nat.mul_le_mul ((Nat.pow_le_pow_left hlin _).trans ((Nat.mul_pow ..).le.trans (Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial ..)))) (Nat.pow_succ_le_ascFactorial ..)
              _ = _ := by rw [mul_assoc, Nat.mul_comm ((n + 1 + (r + 1)).ascFactorial _), Nat.ascFactorial_mul_ascFactorial, Nat.add_right_comm r 1 (k + 1)]
          have hpb : ((n + 1 + (r + (k + 1)) : ℕ) : ℝ) ^ (k + 1) / ((n + 1).ascFactorial (r + (k + 1) + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((n : ℝ) + 1) ^ (r + 1) := by
            rw [div_le_div_iff₀ (by exact_mod_cast Nat.ascFactorial_pos n (r + (k + 1) + 1)) (by positivity)]; exact_mod_cast hasc
          refine (div_le_div_of_nonneg_right (hsig (n := n) (m := n + 1 + (r + (k + 1))) (by omega)) (Nat.cast_nonneg _)).trans ?_
          simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hpb (by positivity)
        have hgeo : HasSum (fun r : ℕ => C / ((n : ℝ) + 1) ^ (r + 1)) (C / (n : ℝ)) := by
          convert! HasSum.mul_left (C / ((n : ℝ) + 1)) (hasSum_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr (by linarith : (1 : ℝ) < n + 1))) using 1
          · ext r; simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]; ring
          · field_simp [hnR.ne']; ring
        have hts : (∑' r : ℕ, blk (n + 1) (r + (k + 1))) ≤ C / (n : ℝ) := by
          simpa only [hgeo.tsum_eq] using ((summable_nat_add_iff (k + 1)).2 (hblk (n + 1) (by omega)).summable).tsum_le_tsum hterm hgeo.summable
        have hrat : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := (div_le_iff₀ hnR).mpr (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
        refine (mul_le_mul_of_nonneg_left hts (by positivity)).trans ?_
        rw [← mul_div_assoc, mul_div_right_comm, show (4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) / √((n : ℝ) + 1) = 2 * C by dsimp [C]; ring]
        exact mul_le_mul_of_nonneg_right hrat (by positivity)) (hlim _)
  simpa only [heq, mul_sum, mul_add, mul_assoc, add_zero] using ho.add hf

private def ph (k n : ℕ) : ℝ := (σ k n : ℝ) / (n : ℝ) ^ k
private def mT (k Q A d : ℕ) : ℝ := if Nat.gcd d Q ∣ A then (Nat.gcd d Q : ℝ) / (d : ℝ) ^ (k + 1) else 0
private def pM (k Q A : ℕ) : ℝ := ∑' d : ℕ, mT k Q A d

private lemma affR {d Q A : ℕ} (hd : 0 < d) (hcop : Nat.Coprime Q d) : ∃ v < d, d ∣ Q * v + A := by
  let _ : NeZero d := ⟨hd.ne'⟩
  refine ⟨(-(A : ZMod d) * (Q : ZMod d)⁻¹).val, ZMod.val_lt _, (ZMod.natCast_eq_zero_iff _ d).mp ?_⟩
  push_cast; rw [ZMod.natCast_zmod_val, mul_left_comm, ZMod.coe_mul_inv_eq_one Q hcop, mul_one, neg_add_cancel]

private lemma sumM {k Q : ℕ} (hk : 0 < k) (hQ : 0 < Q) (A : ℕ) : Summable (mT k Q A) := by
  refine .of_nonneg_of_le (fun d => by unfold mT; split_ifs <;> positivity) (fun d => ?_)
    (by simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).mul_left (Q : ℝ))
  unfold mT; split_ifs
  · gcongr; exact_mod_cast Nat.gcd_le_right d hQ
  · positivity

private lemma tPM {k Q A : ℕ} (hk : 0 < k) (hQ : 0 < Q) (hA : 0 < A) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, ph k (Q * n + A)) / (N : ℝ)) atTop (𝓝 (pM k Q A)) := by
  let dt (d n : ℕ) : ℝ := if d ∣ n then 1 / (d : ℝ) ^ k else 0
  have hdt {n : ℕ} (hn : 0 < n) : HasSum (fun d => dt d n) (ph k n) := by
    have hs : ph k n = ∑ d ∈ n.divisors, dt d n := by
      rw [ph, ArithmeticFunction.sigma_eq_sum_div, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun d hd => ?_
      dsimp only [dt]
      rw [if_pos (Nat.dvd_of_mem_divisors hd), Nat.cast_pow, Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd),
        div_pow, div_right_comm, div_self (by positivity : (n : ℝ) ^ k ≠ 0)]
    rw [hs]; exact hasSum_sum_of_ne_finset_zero fun d hd => if_neg fun h => hd (Nat.mem_divisors.mpr ⟨h, hn.ne'⟩)
  have hcnt (d N : ℕ) : (∑ n ∈ range N, dt d (Q * n + A)) / (N : ℝ) = (((range N).filter fun n => d ∣ Q * n + A).card : ℝ) / (N : ℝ) / (d : ℝ) ^ k := by
    simp only [dt, ← sum_filter, sum_const, nsmul_eq_mul]; ring
  have hces (d : ℕ) : Tendsto (fun N : ℕ => (∑ n ∈ range N, dt d (Q * n + A)) / (N : ℝ)) atTop (𝓝 (mT k Q A d)) := by
    simp_rw [hcnt, mT]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow hk.ne', zero_pow (Nat.succ_ne_zero k)]
    by_cases hc : Nat.gcd d Q ∣ A
    · have hg : 0 < Nat.gcd d Q := Nat.gcd_pos_of_pos_left Q hd
      have hgd : Nat.gcd d Q ∣ d := Nat.gcd_dvd_left d Q
      have hr : 0 < d / Nat.gcd d Q := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
      have hcop : Nat.Coprime (Q / Nat.gcd d Q) (d / Nat.gcd d Q) := (Nat.coprime_div_gcd_div_gcd hg).symm
      obtain ⟨v, -, hv⟩ := affR (A := A / Nat.gcd d Q) hr hcop
      have hiff (j : ℕ) : d ∣ Q * j + A ↔ j ≡ v [MOD d / Nat.gcd d Q] := by
        have hm : d / Nat.gcd d Q ∣ Q / Nat.gcd d Q * j + A / Nat.gcd d Q ↔ j ≡ v [MOD d / Nat.gcd d Q] :=
          ⟨fun hj => Nat.ModEq.cancel_left_of_coprime hcop.symm.gcd_eq_one (Nat.ModEq.add_right_cancel' _ (hj.modEq_zero_nat.trans hv.modEq_zero_nat.symm)),
           fun hj => Nat.modEq_zero_iff_dvd.mp (((hj.mul_left _).add_right _).trans hv.modEq_zero_nat)⟩
        rw [← hm, Nat.div_dvd_iff_dvd_mul hgd hg, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d Q), Nat.mul_div_cancel' hc]
      simp_rw [hiff, ← Nat.count_eq_card_filter_range, if_pos hc]
      have hε : Tendsto (fun N : ℕ => (if v % (d / Nat.gcd d Q) < N % (d / Nat.gcd d Q) then (1 : ℝ) else 0) / (N : ℝ)) atTop (𝓝 0) :=
        squeeze_zero (fun _ => by positivity) (fun _ => by gcongr; split_ifs <;> norm_num) (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have key (N : ℕ) : (Nat.count (· ≡ v [MOD d / Nat.gcd d Q]) N : ℝ) / (N : ℝ) =
          ((N / (d / Nat.gcd d Q) : ℕ) : ℝ) / (N : ℝ) + (if v % (d / Nat.gcd d Q) < N % (d / Nat.gcd d Q) then (1 : ℝ) else 0) / (N : ℝ) := by
        rw [Nat.count_modEq_card N hr v]; split_ifs <;> push_cast <;> ring
      have hc0 : Tendsto (fun N : ℕ => (Nat.count (· ≡ v [MOD d / Nat.gcd d Q]) N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / ((d / Nat.gcd d Q : ℕ) : ℝ))) := by
        simpa only [key, add_zero, Function.comp_def, one_div_mul_eq_div, Nat.floor_div_eq_div] using
          ((tendsto_nat_floor_mul_div_atTop (a := (1 : ℝ) / ((d / Nat.gcd d Q : ℕ) : ℝ)) (by positivity)).comp tendsto_natCast_atTop_atTop).add hε
      convert hc0.div_const ((d : ℝ) ^ k) using 2
      rw [Nat.cast_div hgd (Nat.cast_ne_zero.mpr hg.ne'), one_div_div, div_div, pow_succ, mul_comm ((d : ℝ) ^ k)]
    · have h0 (n : ℕ) : ¬ d ∣ Q * n + A := fun h => hc ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d Q) n)).mpr ((Nat.gcd_dvd_left d Q).trans h))
      simp [h0, hc]
  have hbnd (N d : ℕ) : ‖(∑ n ∈ range N, dt d (Q * n + A)) / (N : ℝ)‖ ≤ ((Q + A : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) := by
    rw [hcnt]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Nat.cast_zero, div_zero, zero_div, norm_zero]; positivity
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow hk.ne', zero_pow (Nat.succ_ne_zero k)]
    have hcard : ((range N).filter fun n => d ∣ Q * n + A).card ≤ (Q * N + A) / d := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      refine card_le_card_of_injOn (fun n => Q * n + A) (fun n hn => ?_) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hQ (Nat.add_right_cancel h))
      simp only [mem_coe, mem_filter, mem_range, mem_Ioc] at hn ⊢
      exact ⟨⟨by omega, Nat.add_le_add_right (Nat.mul_le_mul_left Q hn.1.le) A⟩, hn.2⟩
    have hmul : (((range N).filter fun n => d ∣ Q * n + A).card : ℝ) * d ≤ ((Q + A : ℕ) : ℝ) * N := by
      exact_mod_cast (Nat.mul_le_mul_right d hcard).trans ((Nat.div_mul_le_self _ _).trans (by nlinarith))
    rw [div_div, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmul (pow_nonneg (Nat.cast_nonneg d) k)]
  have hs : Summable (fun d : ℕ => ((Q + A : ℕ) : ℝ) / (d : ℝ) ^ (k + 1)) := by
    simpa only [mul_one_div] using (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 1)).mul_left ((Q + A : ℕ) : ℝ)
  refine (tendsto_tsum_of_dominated_convergence hs hces (Eventually.of_forall hbnd)).congr' (Eventually.of_forall fun N => ?_)
  rw [tsum_div_const, (hasSum_sum fun n _ => hdt (by omega : 0 < Q * n + A)).tsum_eq]

private lemma iso0 {k : ℕ} (hk : 0 < k) {ι : Type*} [Fintype ι] (r : ι → ℕ) (c : ι → ℝ) (i₀ : ι) (Q A : ℕ)
    (hQ : 0 < Q) (hrp : ∀ i, 0 < r i) (hu : ∀ i, r i = r i₀ → i = i₀) (hc : c i₀ ≠ 0) :
    ¬ Tendsto (fun n : ℕ => ∑ i, c i * ph k (Q * n + A + r i)) atTop (𝓝 0) := by
  classical
  obtain ⟨L, hbd, hp⟩ := Nat.exists_infinite_primes (Q + univ.sup r + 1)
  have hrL (i : ι) : r i < L := by have := le_sup (f := r) (mem_univ i); omega
  have hcop : Q.Coprime L := (Nat.coprime_of_lt_prime hQ.ne' (by omega) hp).symm
  obtain ⟨v₀, -, hv₀⟩ := affR (A := A) hp.pos hcop
  obtain ⟨v₁, -, hv₁⟩ := affR (A := A + r i₀) hp.pos hcop
  rw [← Nat.add_assoc] at hv₁
  have hmiss (i : ι) : ¬ L ∣ Q * v₀ + A + r i := fun hi => Nat.not_dvd_of_pos_of_lt (hrp i) (hrL i) ((Nat.dvd_add_iff_right hv₀).mpr hi)
  have hhit (i : ι) : L ∣ Q * v₁ + A + r i ↔ i = i₀ :=
    ⟨fun hi => hu i ((Nat.ModEq.add_left_cancel' _ (hi.modEq_zero_nat.trans hv₁.modEq_zero_nat.symm)).eq_of_lt_of_lt (hrL i) (hrL i₀)), fun h => by rwa [h]⟩
  have href {B A' : ℕ} (hBA : B ≡ A' [MOD Q]) : pM k (Q * L) B = pM k Q A' * (1 - 1 / (L : ℝ) ^ (k + 1) + if L ∣ B then 1 / (L : ℝ) ^ k else 0) := by
    have hs := sumM hk hQ B
    have hm : Summable (fun d => if L ∣ d then mT k Q B d else 0) := hs.summable_of_eq_zero_or_self fun d => by by_cases h : L ∣ d <;> simp [h]
    have hmul : (∑' d : ℕ, if L ∣ d then mT k Q B d else 0) = pM k Q B / (L : ℝ) ^ (k + 1) := by
      have hsup : Function.support (fun d => if L ∣ d then mT k Q B d else 0) ⊆ Set.range (L * ·) := by simp [Set.mem_range, dvd_def, eq_comm]
      simpa [mT, hcop.symm.gcd_mul_left_cancel, mul_pow, ite_div, div_div, mul_comm, pM, ← tsum_div_const] using ((mul_right_injective₀ hp.pos.ne').tsum_eq hsup).symm
    have hmt (d : ℕ) : mT k (Q * L) B d = mT k Q B d + (if L ∣ B then (L : ℝ) - 1 else -1) * (if L ∣ d then mT k Q B d else 0) := by
      have hg : Nat.gcd d L = if L ∣ d then L else 1 := by
        by_cases h : L ∣ d
        · simp [h, Nat.gcd_eq_right h]
        · simpa [h] using (hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
      have hpr : Nat.gcd d Q * L ∣ B ↔ Nat.gcd d Q ∣ B ∧ L ∣ B := ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun h => (hcop.gcd_left d).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [mT, hcop.gcd_mul, hg]; split_ifs <;> simp_all; ring
    rw [← (show pM k Q B = pM k Q A' from tsum_congr fun d => by simp only [mT, hBA.dvd_iff (Nat.gcd_dvd_right d Q)])]
    change (∑' d, mT k (Q * L) B d) = _
    simp_rw [hmt]; rw [hs.tsum_add (hm.mul_left _), tsum_mul_left, hmul]
    change pM k Q B + _ = _
    have hL : (L : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    split_ifs <;> simp only [pow_succ] <;> field_simp <;> ring
  intro hz
  have hmean (v : ℕ) (i : ι) : Tendsto (fun N : ℕ => (∑ n ∈ range N, ph k (Q * (L * n + v) + A + r i)) / (N : ℝ)) atTop
      (𝓝 (pM k Q (A + r i) * (1 - 1 / (L : ℝ) ^ (k + 1) + if L ∣ Q * v + A + r i then 1 / (L : ℝ) ^ k else 0))) := by
    have hh := tPM hk (Nat.mul_pos hQ hp.pos) (by have := hrp i; omega : 0 < Q * v + (A + r i))
    rw [href (A' := A + r i) (by simp [Nat.ModEq])] at hh; simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hh
  have heq (v : ℕ) := tendsto_nhds_unique (show Tendsto (fun N : ℕ => (∑ n ∈ range N, ∑ i, c i * ph k (Q * (L * n + v) + A + r i)) / (N : ℝ)) atTop
      (𝓝 (∑ i, c i * (pM k Q (A + r i) * (1 - 1 / (L : ℝ) ^ (k + 1) + if L ∣ Q * v + A + r i then 1 / (L : ℝ) ^ k else 0)))) by
      simpa only [sum_comm, div_eq_mul_inv, sum_mul, ← mul_sum, mul_assoc] using tendsto_finsetSum univ fun i _ => (hmean v i).const_mul (c i))
    (by simpa only [div_eq_mul_inv, mul_comm, Function.comp_def, id_eq] using (hz.comp ((tendsto_add_atTop_nat v).comp (tendsto_id.const_mul_atTop' hp.pos))).cesaro)
  have h₀ := heq v₀; have h₁ := heq v₁
  simp only [hmiss, hhit, ↓reduceIte, add_zero] at h₀ h₁
  simp_rw [mul_add, sum_add_distrib, mul_ite, mul_zero, h₀] at h₁
  have hLR : (0 : ℝ) < L := by exact_mod_cast hp.pos
  refine (mul_ne_zero (mul_ne_zero hc (lt_of_lt_of_le one_pos ?_).ne') (by positivity)) (by simpa [mul_assoc] using h₁ : c i₀ * pM k Q (A + r i₀) * (1 / (L : ℝ) ^ k) = 0)
  simpa [pM, mT] using (sumM hk hQ (A + r i₀)).le_tsum 1 fun d _ => by unfold mT; split_ifs <;> positivity

private def dW (o : ℕ) (i : Fin (o + 1)) : ℤ := (-1) ^ (o - (i : ℕ)) * Nat.choose o (i : ℕ)
private def cW (o : ℕ) {n : ℕ} (e : Fin n → Fin (o + 1)) : ℤ := ∏ j : Fin n, dW o (e j)

private lemma cCore {o l : ℕ} (hl : l < o) {n : ℕ} (d c : Fin n → ℝ) (i : Fin n) (hc : c i = 0) (g : ℝ → ℝ) (p q : ℝ) :
    (∑ e : Fin n → Fin (o + 1), (cW o e : ℝ) * ((p + ∑ a, d a * (e a : ℕ)) ^ l * g (q + ∑ a, c a * (e a : ℕ)))) = 0 := by
  have hmom (z δ : ℝ) : (∑ j : Fin (o + 1), (dW o j : ℝ) * (z + δ * (j : ℕ)) ^ l) = 0 := by
    have hh := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := (Polynomial.C δ * Polynomial.X + Polynomial.C z) ^ l) (n := o)
      ((Polynomial.natDegree_pow_le_of_le l Polynomial.natDegree_linear_le).trans_lt (by omega))) 0
    rw [fwdDiff_iter_eq_sum_shift, sum_range] at hh; simpa [dW, add_comm] using hh
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [← (Fin.insertNthEquiv (fun _ : Fin (n + 1) => Fin (o + 1)) i).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.insertNthEquiv, Equiv.coe_fn_mk, cW, Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Int.cast_mul]
    rw [sum_comm]; refine sum_eq_zero fun e _ => ?_
    have hm := congrArg (· * ((cW o e : ℝ) * g (q + ∑ b : Fin n, c (i.succAbove b) * (e b : ℕ))))
      (hmom (p + ∑ b : Fin n, d (i.succAbove b) * (e b : ℕ)) (d i))
    simp only [hc, zero_mul, zero_add, sum_mul, cW] at hm ⊢
    exact (sum_congr rfl fun _ _ => by ring).trans hm

theorem irrPos {k : ℕ} (hk : 0 < k) : Irrational (Erdos252.erdos_252_sum k) := by
  classical
  by_contra hx
  let V := Fin k → Fin (k + 2); let B := (k + 2) ^ k - 1; let D := B.factorial; let base := 1 + k * D * B
  let idx (e : V) : ℕ := ∑ j : Fin k, (e j).val * (k + 2) ^ j.val
  let widx (e : V) : ℕ := ∑ j : Fin k, (j.val + 1) * (e j).val * (k + 2) ^ j.val
  let mult (e : V) : ℕ := base + D * idx e; let off (e : V) : ℕ := D * widx e
  let sh (e : V) (j : ℕ) : ℕ := (j + 1) * mult e - off e
  let v0 : V := fun _ => 0; let M : ℕ := ∏ e : V, mult e ^ 2; let wt (e : V) : ℤ := cW (k + 1) e
  let coeff (e : V) (j : ℕ) : ℝ := (wt e : ℝ) * (mult e : ℝ) ^ (k + 1) * (Nat.stirlingSecond k j : ℝ)
  have hil (e : V) : idx e ≤ B := Nat.le_sub_one_of_lt (finFunctionFinEquiv e).isLt
  have hij : Function.Injective idx := fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)
  have hwl (e : V) : widx e ≤ k * idx e := by
    simp only [widx, idx, mul_sum]; exact sum_le_sum fun j _ => by simpa only [mul_assoc] using Nat.mul_le_mul_right ((e j).val * (k + 2) ^ j.val) j.isLt
  have hmp (e : V) : 0 < mult e := Nat.add_pos_left (Nat.add_pos_left Nat.one_pos _) _
  have hMp : 0 < M := prod_pos fun e _ => pow_pos (hmp e) 2
  have hcopD (e : V) : Nat.Coprime (mult e) D := by
    simp only [mult, base, Nat.coprime_add_mul_left_left, Nat.coprime_add_mul_right_left, Nat.mul_right_comm k D B, Nat.coprime_one_left_eq_true]
  have hcp : Pairwise fun e f : V => Nat.Coprime (mult e) (mult f) := by
    have hlt {e f : V} (hef : idx e < idx f) : Nat.Coprime (mult e) (mult f) := by
      refine Nat.coprime_of_dvd fun l hl hle hlf => ?_
      have hlD := (hcopD e).coprime_dvd_left hle; have hd := Nat.dvd_sub hlf hle
      simp only [mult, Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at hd
      exact (hl.coprime_iff_not_dvd.mp hlD) (Nat.dvd_factorial hl.pos ((Nat.le_of_dvd (Nat.sub_pos_of_lt hef) (hlD.dvd_mul_left.mp hd)).trans ((Nat.sub_le _ _).trans (hil f))))
    exact fun _ _ hef => (lt_or_gt_of_ne fun h => hef (hij h)).elim hlt fun h => (hlt h).symm
  have hol (e : V) : off e < base := by have := Nat.mul_le_mul_left D (hwl e); have := Nat.mul_le_mul_left (D * k) (hil e); dsimp only [off, base]; nlinarith
  have hsp (e : V) (j : ℕ) : 0 < sh e j := Nat.sub_pos_of_lt ((hol e).trans_le ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ j.succ_pos)))
  have hsa (e : V) (j : ℕ) : sh e j + off e = (j + 1) * mult e := Nat.sub_add_cancel (Nat.lt_of_sub_pos (hsp e j)).le
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ e : V, A ≡ off e [MOD mult e ^ 2] := ⟨_, fun e =>
    (Nat.chineseRemainderOfFinset off (fun e => mult e ^ 2) univ (fun e _ => (pow_pos (hmp e) 2).ne')
      (fun _ _ _ _ hef => ((hcp hef).pow_left 2).pow_right 2)).2 e (mem_univ e)⟩
  let tidx (N : ℕ) (e : V) : ℕ := (N - off e) / mult e
  let sMain (N : ℕ) : ℝ := ∑ e : V, ∑ j ∈ range (k + 1), coeff e j * ph k (N + sh e j) / ((N + sh e j : ℕ) : ℝ)
  let surv (N : ℕ) : ℝ := ∑ e : V, ∑ j ∈ range (k + 1), coeff e j * ph k (N + sh e j)
  let wTail (N : ℕ) : ℝ := ∑ e : V, (wt e : ℝ) * (σ k (mult e) : ℝ) * sT k (tidx N e + 1)
  let wMain (N : ℕ) : ℝ := ∑ e : V, (wt e : ℝ) * (σ k (mult e) : ℝ) * tM k (tidx N e)
  let wErr (N : ℕ) : ℝ := ∑ e : V, (wt e : ℝ) * (σ k (mult e) : ℝ) * tE k (tidx N e)
  have hwsp (N : ℕ) : wTail N = wMain N + wErr N := by simp only [wTail, wMain, wErr, tE, ← sum_add_distrib, ← mul_add, add_sub_cancel]
  have hP : Tendsto (fun t : ℕ => A + M * t) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) (tendsto_id.const_mul_atTop' hMp)
  have htidx (e : V) : Tendsto (fun t : ℕ => tidx (A + M * t) e) atTop atTop := (Nat.tendsto_div_const_atTop (hmp e).ne').comp ((tendsto_sub_atTop_nat (off e)).comp hP)
  have hcong (t : ℕ) (e : V) : A + M * t ≡ off e [MOD mult e ^ 2] := by
    simpa only [Nat.add_zero] using (hA e).add ((dvd_mul_of_dvd_left (dvd_prod_of_mem (fun f : V => mult f ^ 2) (mem_univ e)) t).modEq_zero_nat)
  have hfac {N : ℕ} (e : V) (hN : off e ≤ N) (hc : N ≡ off e [MOD mult e ^ 2]) (j : ℕ) : mult e * (tidx N e + (j + 1)) = N + sh e j := by
    have hi : mult e * tidx N e + off e = N := by rw [Nat.mul_comm, Nat.div_mul_cancel ((dvd_pow_self _ two_ne_zero).trans hc.symm.dvd'), Nat.sub_add_cancel hN]
    linarith [hsa e j]
  have hcan {j l : ℕ} (hj : j < k) (hl : l ≤ k) (g : ℕ → ℝ) : (∑ e : V, (wt e : ℝ) * ((mult e : ℝ) ^ l * g (sh e j))) = 0 := by
    have hmR (e : V) : (mult e : ℝ) = (base : ℝ) + ∑ i : Fin k, (D : ℝ) * ((k : ℝ) + 2) ^ i.val * (e i).val := by
      simp only [mult, idx, mul_sum, mul_comm]; push_cast; exact congrArg _ (sum_congr rfl fun _ _ => by ring)
    have hshR (e : V) : (sh e j : ℝ) = ((j : ℝ) + 1) * base + ∑ i : Fin k, ((j : ℝ) - i.val) * ((D : ℝ) * ((k : ℝ) + 2) ^ i.val) * (e i).val := by
      rw [show (sh e j : ℝ) = ((j : ℝ) + 1) * mult e - off e from eq_sub_of_add_eq (by exact_mod_cast hsa e j), hmR]
      simp only [off, widx]; push_cast; simp only [mul_add, mul_sum, add_sub_assoc, ← sum_sub_distrib]
      exact congrArg _ (sum_congr rfl fun _ _ => by ring)
    simpa only [← hmR, ← hshR, Nat.floor_natCast, wt] using
      cCore (Nat.lt_succ_of_le hl) (fun i : Fin k => (D : ℝ) * ((k : ℝ) + 2) ^ i.val)
        (fun i : Fin k => ((j : ℝ) - i.val) * ((D : ℝ) * ((k : ℝ) + 2) ^ i.val)) ⟨j, hj⟩ (by simp) (fun z => g ⌊z⌋₊) base (((j : ℝ) + 1) * base)
  have hwMe (N : ℕ) (hN : base ≤ N) (hc : ∀ e : V, N ≡ off e [MOD mult e ^ 2]) : wMain N = sMain N := by
    have hexp : wMain N = ∑ e : V, (wt e : ℝ) * ∑ j ∈ range (k + 1), ∑ i ∈ range (k + 1),
        (Nat.stirlingSecond i j : ℝ) * (mult e : ℝ) ^ (i + 1) * (σ k (N + sh e j) : ℝ) / ((N + sh e j : ℕ) : ℝ) ^ (i + 1) := by
      refine sum_congr rfl fun e _ => ?_; rw [mul_assoc]; congr 1
      simp only [tM, sP, mul_sum]
      refine sum_congr rfl fun j hj => sum_congr rfl fun i _ => ?_
      have hcop : Nat.Coprime (mult e) (tidx N e + (j + 1)) := by
        rw [Nat.coprime_add_iff_right (Nat.dvd_div_of_mul_dvd (by simpa only [pow_two] using (hc e).symm.dvd'))]
        exact (hcopD e).coprime_dvd_right (Nat.dvd_factorial j.succ_pos
          ((by have := mem_range.mp hj; omega : j + 1 ≤ k + 1).trans (Nat.le_sub_one_of_lt (le_self_pow (by omega : 1 ≤ k + 2) (by omega : k ≠ 0)))))
      have hres : (σ k (mult e) : ℝ) * ((σ k (tidx N e + (j + 1)) : ℝ) / ((tidx N e + (j + 1) : ℕ) : ℝ) ^ (i + 1)) =
          (mult e : ℝ) ^ (i + 1) * (σ k (N + sh e j) : ℝ) / ((N + sh e j : ℕ) : ℝ) ^ (i + 1) := by
        have hp : (mult e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hmp e).ne'
        rw [← hfac e ((hol e).le.trans hN) (hc e) j, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
        push_cast; rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero (i + 1) hp), mul_div_assoc]
      have hres' := congrArg ((Nat.stirlingSecond i j : ℝ) * ·) hres
      linarith [show (σ k (mult e) : ℝ) * ((σ k (tidx N e + (j + 1)) : ℝ) * ((Nat.stirlingSecond i j : ℝ) / ((tidx N e + (j + 1) : ℕ) : ℝ) ^ (i + 1))) =
          (Nat.stirlingSecond i j : ℝ) * ((σ k (mult e) : ℝ) * ((σ k (tidx N e + (j + 1)) : ℝ) / ((tidx N e + (j + 1) : ℕ) : ℝ) ^ (i + 1))) by ring,
        show (Nat.stirlingSecond i j : ℝ) * ((mult e : ℝ) ^ (i + 1) * (σ k (N + sh e j) : ℝ) / ((N + sh e j : ℕ) : ℝ) ^ (i + 1)) =
          (Nat.stirlingSecond i j : ℝ) * (mult e : ℝ) ^ (i + 1) * (σ k (N + sh e j) : ℝ) / ((N + sh e j : ℕ) : ℝ) ^ (i + 1) by ring]
    rw [hexp]; simp_rw [mul_sum]; rw [sum_comm]
    conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm, sum_eq_single_of_mem k (by simp)]
    · rw [sum_comm]; exact sum_congr rfl fun e _ => sum_congr rfl fun j _ => by dsimp only [coeff, ph]; rw [pow_succ]; ring
    · intro i hi hne; refine sum_eq_zero fun j hj => ?_
      have hik := mem_range.mp hi; have hjk := mem_range.mp hj
      by_cases hlt : j < k
      · have hc := congrArg ((Nat.stirlingSecond i j : ℝ) * ·) (hcan hlt (by omega : i + 1 ≤ k) fun s => (σ k (N + s) : ℝ) / ((N + s : ℕ) : ℝ) ^ (i + 1))
        rw [mul_zero, mul_sum] at hc; rw [← hc]; exact sum_congr rfl fun e _ => by ring
      · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : i < j)]
  have hpd : Tendsto (fun n : ℕ => ph k n / (n : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => √(n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_div_self, Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ => by unfold ph; positivity) ?_ (by simpa only [mul_zero] using hsq.const_mul (2 : ℝ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs : (σ k n : ℝ) / (n : ℝ) ^ k ≤ 2 * √(n : ℝ) := (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_assoc, mul_comm, mul_left_comm] using sigSq k n (by omega))
    simpa only [ph, mul_div_assoc] using div_le_div_of_nonneg_right hs (Nat.cast_nonneg n)
  have hterm0 (e : V) (h : ℕ) : Tendsto (fun N : ℕ => coeff e h * ph k (N + sh e h) / ((N + sh e h : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc, Function.comp_apply] using (hpd.comp (tendsto_add_atTop_nat (sh e h))).const_mul (coeff e h)
  have hs0 : Tendsto sMain atTop (𝓝 0) := by simpa only [sum_const_zero] using tendsto_finsetSum univ fun e _ => tendsto_finsetSum (range (k + 1)) fun h _ => hterm0 e h
  have hte0 : Tendsto (tE k) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero (R := ℝ) _)] using (tEm k).div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have heq : ∀ᶠ t : ℕ in atTop, wMain (A + M * t) = sMain (A + M * t) := (hP.eventually (eventually_ge_atTop base)).mono fun t ht => hwMe _ ht (hcong t)
  have hwT0 : Tendsto (fun t => wTail (A + M * t)) atTop (𝓝 0) := by
    have hE : Tendsto (fun t => wErr (A + M * t)) atTop (𝓝 0) := by
      simpa only [wErr, Function.comp_apply, mul_zero, sum_const_zero] using tendsto_finsetSum univ fun e _ => (hte0.comp (htidx e)).const_mul ((wt e : ℝ) * (σ k (mult e) : ℝ))
    simpa only [← hwsp, add_zero] using ((hs0.comp hP).congr' (EventuallyEq.symm heq)).add hE
  have hwTi : ∀ᶠ t : ℕ in atTop, ∃ z : ℤ, wTail (A + M * t) = z := by
    filter_upwards [eventually_all.mpr fun e : V => ((tendsto_add_atTop_nat 1).comp (htidx e)).eventually (evInt k hx)] with t ht
    choose z hz using ht; simp only [Function.comp_apply] at hz
    exact ⟨∑ e : V, wt e * (σ k (mult e) : ℤ) * z e, by simp only [wTail, hz, Int.cast_sum, Int.cast_mul, Int.cast_natCast]⟩
  have hwTz : ∀ᶠ t : ℕ in atTop, wTail (A + M * t) = 0 := by
    filter_upwards [hwTi, hwT0.eventually (Metric.ball_mem_nhds 0 one_pos)] with t ⟨z, hz⟩ hs
    rw [hz, dist_zero_right, Real.norm_eq_abs] at hs; simp [hz, Int.abs_lt_one_iff.mp (by exact_mod_cast hs)]
  have hwEm : Tendsto (fun t : ℕ => ((A + M * t : ℕ) : ℝ) * wErr (A + M * t)) atTop (𝓝 0) := by
    have hv (e : V) : Tendsto (fun t : ℕ => ((A + M * t : ℕ) : ℝ) * tE k (tidx (A + M * t) e)) atTop (𝓝 0) := by
      have hlim := (((tEm k).comp (htidx e)).const_mul (mult e : ℝ)).sub ((hte0.comp (htidx e)).const_mul (sh e 0 : ℝ))
      simp only [mul_zero, sub_zero, Function.comp_apply] at hlim
      refine hlim.congr' ((hP.eventually (eventually_ge_atTop (off e))).mono fun t hN => ?_)
      have h : (mult e : ℝ) * ((tidx (A + M * t) e : ℝ) + 1) = ((A + M * t : ℕ) : ℝ) + sh e 0 := by exact_mod_cast hfac e hN (hcong t e) 0
      rw [← mul_assoc, h]; ring
    have hsum := tendsto_finsetSum univ fun e : V => fun _ => (hv e).const_mul ((wt e : ℝ) * (σ k (mult e) : ℝ))
    simp only [mul_zero, sum_const_zero] at hsum
    exact hsum.congr fun t => by simp only [wErr, mul_sum]; exact sum_congr rfl fun e _ => by ring
  have hmm : Tendsto (fun t : ℕ => ((A + M * t : ℕ) : ℝ) * sMain (A + M * t)) atTop (𝓝 0) := by
    rw [← neg_zero]; refine hwEm.neg.congr' ?_
    filter_upwards [hwTz, heq] with t ht heq'; rw [← heq', eq_neg_of_add_eq_zero_left ((hwsp _).symm.trans ht), mul_neg]
  have hresc : Tendsto (fun N : ℕ => (N : ℝ) * sMain N - surv N) atTop (𝓝 0) := by
    have hh := tendsto_finsetSum univ fun e : V => fun _ => tendsto_finsetSum (range (k + 1)) fun h _ => (hterm0 e h).neg.mul_const (sh e h : ℝ)
    simp only [neg_zero, zero_mul, sum_const_zero] at hh
    refine hh.congr fun N => ?_; simp only [sMain, surv, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
    have : ((N + sh e h : ℕ) : ℝ) ≠ 0 := by have := hsp e h; positivity
    field_simp; push_cast; ring
  have hsu0 : Tendsto (fun t : ℕ => surv (M * t + A)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm, Function.comp_apply, sub_sub_cancel, sub_zero] using hmm.sub (hresc.comp hP)
  let i₀ : V × Fin (k + 1) := (v0, Fin.last k)
  have hu (i : V × Fin (k + 1)) (hi : sh i.1 i.2 = sh i₀.1 i₀.2) : i = i₀ := by
    have hi0 : sh i₀.1 i₀.2 = (k + 1) * base := by simp [i₀, sh, mult, off, idx, widx, v0]
    have hs := hsa i.1 i.2; rw [hi, hi0] at hs
    have hW := Nat.mul_le_mul_left D (hwl i.1); have hI := Nat.mul_le_mul_left (D * k) (hil i.1)
    have hjk : (i.2 : ℕ) = k := by
      by_contra hne; dsimp only [off, mult, base] at hs
      nlinarith [Nat.mul_le_mul_right (1 + k * D * B + D * idx i.1) (by have := i.2.isLt; omega : (i.2 : ℕ) + 1 ≤ k)]
    rw [hjk] at hs
    have hiz : idx i.1 = 0 := (Nat.mul_eq_zero.mp (by dsimp only [off, mult, base] at hs; nlinarith : D * idx i.1 = 0)).resolve_left (Nat.factorial_ne_zero _)
    exact Prod.ext (hij (hiz.trans (by simp [i₀, idx, v0]))) (Fin.ext hjk)
  exact iso0 hk (fun i : V × Fin (k + 1) => sh i.1 i.2) (fun i : V × Fin (k + 1) => coeff i.1 i.2) i₀ M A hMp (fun i => hsp i.1 i.2) hu
    (by simp [i₀, coeff, wt, v0, cW, dW, Nat.stirlingSecond_self, (hmp v0).ne'])
    (by simpa only [Fintype.sum_prod_type, surv, ← Fin.sum_univ_eq_sum_range] using hsu0)

theorem irrZero : Irrational (Erdos252.erdos_252_sum 0) := by
  by_contra hx
  have hm : Tendsto (tM 0) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => by simp [tM, sP]; positivity) (fun n => ?_)
      (by simpa only [Function.comp_apply, mul_zero] using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul (2 : ℝ)))
    have hs := sigSq 0 (n + 1) (Nat.succ_pos n)
    simp only [tM, range_one, sum_singleton, sP, Nat.stirlingSecond_self, Nat.cast_one, pow_zero, pow_one, mul_one, zero_add, one_div, ← div_eq_mul_inv] at hs ⊢
    calc (σ 0 (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 * √((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by gcongr
      _ = 2 / √((n + 1 : ℕ) : ℝ) := by rw [mul_div_assoc, Real.sqrt_div_self', mul_one_div]
  have he : Tendsto (tE 0) atTop (𝓝 0) := by
    simpa only [mul_div_cancel_left₀ _ (Nat.cast_add_one_ne_zero (R := ℝ) _)] using (tEm 0).div_atTop (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hst : Tendsto (fun n : ℕ => sT 0 (n + 1)) atTop (𝓝 0) :=
    (show Tendsto (fun n => tM 0 n + tE 0 n) atTop (𝓝 0) by simpa only [add_zero] using hm.add he).congr fun _ => by simp only [tE, add_sub_cancel]
  obtain ⟨n, ⟨z, hz⟩, hlt⟩ := (((tendsto_add_atTop_nat 1).eventually (evInt 0 hx)).and (hst.eventually (Iio_mem_nhds one_pos))).exists
  have hpos : 0 < sT 0 (n + 1) := by
    rw [sT, Erdos252.erdos_252_sum, ← (sumS 0).sum_add_tsum_nat_add (n + 1), add_sub_cancel_left]
    refine mul_pos (by positivity) ?_; rw [((summable_nat_add_iff (n + 1)).2 (sumS 0)).tsum_eq_zero_add]
    have h0 : 0 < (σ 0 (0 + (n + 1)) : ℝ) / ((0 + (n + 1)) ! : ℝ) := div_pos (by rw [zero_add, ArithmeticFunction.sigma_zero_apply]; exact_mod_cast card_pos.2 (Nat.nonempty_divisors.2 (Nat.succ_ne_zero n))) (by positivity)
    have hnn : (0 : ℝ) ≤ ∑' r : ℕ, (σ 0 (r + 1 + (n + 1)) : ℝ) / ((r + 1 + (n + 1)) ! : ℝ) := tsum_nonneg fun r => by positivity
    linarith
  rw [hz] at hpos hlt; have : (0 : ℤ) < z := by exact_mod_cast hpos
  have : z < 1 := by exact_mod_cast hlt
  omega

end
end E252

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.schinzel :=
  fun _ k => (Nat.eq_zero_or_pos k).elim (fun h => h ▸ E252.irrZero) E252.irrPos