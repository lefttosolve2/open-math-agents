import OMAReductions.R_mo_508109_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NeutralBranch508109

open OMA.S_mo_508109 Function Set

theorem circle_mem (a b x : ℝ) : circleMap a b x ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem iterate_mem {a b x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (circleMap a b)^[n] x ∈ Ico (0 : ℝ) 1 := by
  cases n with
  | zero => exact hx
  | succ n => rw [Function.iterate_succ_apply']; exact circle_mem _ _ _

theorem slow_formula (a x : ℝ) (hx : 1 / 2 ≤ x) :
    circleMap a (1 / 2) x = Int.fract (x + Int.fract (a + 3 / 4)) := by
  have h : circleMap a (1 / 2) x = Int.fract (x + (a + 3 / 4)) := by
    rcases eq_or_lt_of_le hx with h | h
    · subst x
      unfold circleMap
      rw [if_pos le_rfl]
      congr 1
      ring
    · unfold circleMap
      rw [if_neg h.not_ge]
      congr 1
      ring
  rw [h]
  apply Int.fract_eq_fract.mpr
  refine ⟨⌊a + 3 / 4⌋, ?_⟩
  linarith [Int.fract_add_floor (a + 3 / 4)]

theorem stays_slow (a x : ℝ) (hx : 1 / 2 ≤ x) (hx' : x < 1)
    (hy : 1 / 2 ≤ circleMap a (1 / 2) x) :
    let δ := Int.fract (a + 3 / 4)
    circleMap a (1 / 2) x = x + (if δ ≤ 1 / 2 then δ else δ - 1) := by
  let δ := Int.fract (a + 3 / 4)
  have hδ : 0 ≤ δ := Int.fract_nonneg _
  have hδ' : δ < 1 := Int.fract_lt_one _
  have h := slow_formula a x hx
  change circleMap a (1 / 2) x = Int.fract (x + δ) at h
  have wrap (hle : 1 ≤ x + δ) : Int.fract (x + δ) = x + δ - 1 := by
    rw [← Int.fract_sub_one]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  change circleMap a (1 / 2) x = x + (if δ ≤ 1 / 2 then δ else δ - 1)
  by_cases hs : δ ≤ 1 / 2
  · have hlt : x + δ < 1 := by
      by_contra! hle
      rw [h, wrap hle] at hy
      linarith
    rw [if_pos hs, h]
    exact Int.fract_eq_self.mpr ⟨by linarith, hlt⟩
  · rw [if_neg hs, h, wrap (by linarith)]
    ring

theorem slope_one_le (x : ℝ) : 1 ≤ slope (1 / 2) x := by
  unfold slope
  split <;> norm_num

theorem product_add (a x : ℝ) (m n : ℕ) :
    slopeProduct a (1 / 2) (m + n) x =
      slopeProduct a (1 / 2) m x * slopeProduct a (1 / 2) n ((circleMap a (1 / 2))^[m] x) := by
  unfold slopeProduct
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Nat.add_comm m j, Function.iterate_add_apply]

theorem uniformly_fast (a : ℝ) (hfixed : ∀ x ∈ Ico (0 : ℝ) 1,
    IsPeriodicPt (circleMap a (1 / 2)) 1 x → 1 < slopeProduct a (1 / 2) 1 x) :
    ∃ L : ℕ, 0 < L ∧ ∀ x ∈ Ico (0 : ℝ) 1, 3 ≤ slopeProduct a (1 / 2) L x := by
  let δ := Int.fract (a + 3 / 4)
  have hδ₁ : δ < 1 := Int.fract_lt_one _
  have hδ₀ : δ ≠ 0 := by
    intro hzero
    have hp : IsPeriodicPt (circleMap a (1 / 2)) 1 (3 / 4) := by
      change circleMap a (1 / 2) (3 / 4) = 3 / 4
      have h := slow_formula a (3 / 4) (by norm_num)
      change circleMap a (1 / 2) (3 / 4) = Int.fract (3 / 4 + δ) at h
      rw [h, hzero, add_zero, Int.fract_eq_self.mpr] <;> norm_num
    have hb := hfixed (3 / 4) (by norm_num) hp
    norm_num [slopeProduct, slope] at hb
  let d := if δ ≤ 1 / 2 then δ else δ - 1
  have hd : d ≠ 0 := by
    unfold d
    split
    · exact hδ₀
    · linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / |d|)
  have hm' : 1 < (m : ℝ) * |d| := (div_lt_iff₀ (abs_pos.mpr hd)).mp hm
  refine ⟨m + 1, Nat.succ_pos _, fun x hx => ?_⟩
  have hfast : ∃ j < m + 1, (circleMap a (1 / 2))^[j] x < 1 / 2 := by
    by_contra! hslow
    have horbit (j : ℕ) (hj : j ≤ m) :
        (circleMap a (1 / 2))^[j] x = x + (j : ℝ) * d := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hStep := stays_slow a ((circleMap a (1 / 2))^[j] x)
          (hslow j (by omega)) (iterate_mem hx j).2
          (by
            have hh := hslow (j + 1) (by omega)
            rw [Function.iterate_succ_apply'] at hh
            exact hh)
        change circleMap a (1 / 2) ((circleMap a (1 / 2))^[j] x) =
          (circleMap a (1 / 2))^[j] x + d at hStep
        rw [Function.iterate_succ_apply', hStep, ih (by omega), Nat.cast_succ]
        ring
    have hx' := iterate_mem (a := a) (b := 1 / 2) hx m
    rw [horbit m le_rfl] at hx'
    have hbound : |(m : ℝ) * d| < 1 := abs_lt.mpr ⟨by linarith [hx.2, hx'.1],
      by linarith [hx.1, hx'.2]⟩
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hbound
    linarith
  obtain ⟨j, hj, hjfast⟩ := hfast
  unfold slopeProduct
  calc
    3 = ∏ k ∈ ({j} : Finset ℕ), slope (1 / 2) ((circleMap a (1 / 2))^[k] x) := by
      norm_num [slope, hjfast]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hj))
      (fun i _ => (slope_one_le _).trans' zero_le_one) (fun _ _ _ => slope_one_le _)

end NeutralBranch508109

open OMA.S_mo_508109 NeutralBranch508109 Set

theorem OMA.solution : OMA.R_mo_508109_R1.H1 := by
  intro a ha
  obtain ⟨L, hL, hBlock⟩ := uniformly_fast a ha
  let lam : ℝ := (3 : ℝ) ^ (1 / (L : ℝ))
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hlam : 1 < lam := Real.one_lt_rpow (by norm_num) (by positivity)
  have hpow : lam ^ L = 3 := by
    dsimp [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (3 : ℝ)),
      div_mul_cancel₀ _ hL'.ne', Real.rpow_one]
  refine ⟨1 / 3, lam, by norm_num, hlam, fun x hx n => ?_⟩
  have hprod (m : ℕ) : (3 : ℝ) ^ m ≤ slopeProduct a (1 / 2) (L * m) x := by
    induction m with
    | zero => simp [slopeProduct]
    | succ m ih =>
      rw [Nat.mul_succ, product_add, pow_succ]
      exact mul_le_mul ih (hBlock _ (iterate_mem hx _)) (by norm_num) ((by positivity : 0 ≤ (3:ℝ)^m).trans ih)
  let q := n / L
  have hq : L * q ≤ n := Nat.mul_div_le n L
  have hnext : n ≤ L * (q + 1) := by
    have hm := Nat.mod_add_div n L
    have hr := Nat.mod_lt n hL
    change n ≤ L * (n / L + 1)
    rw [Nat.mul_add, mul_one]
    omega
  have hlow : (3 : ℝ) ^ q ≤ slopeProduct a (1 / 2) n x := (hprod q).trans (by
    unfold slopeProduct
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hq)
      (fun _ _ => (slope_one_le _).trans' zero_le_one) (fun _ _ _ => slope_one_le _))
  have hu : lam ^ n ≤ (3 : ℝ) ^ (q + 1) := by
    calc
      lam ^ n ≤ lam ^ (L * (q + 1)) := pow_le_pow_right₀ hlam.le hnext
      _ = _ := by rw [pow_mul, hpow]
  calc
    1 / 3 * lam ^ n ≤ 1 / 3 * (3 : ℝ) ^ (q + 1) := mul_le_mul_of_nonneg_left hu (by norm_num)
    _ = 3 ^ q := by rw [pow_succ]; ring
    _ ≤ _ := hlow
