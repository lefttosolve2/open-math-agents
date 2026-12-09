import OMAStatements.S_mo_86653
import Mathlib

namespace Mo86653Proof

open OMA.S_mo_86653 MeasureTheory Filter Topology
open scoped Real ENNReal

/-! ### Section 1: Legendre polynomials and differential/integral identities -/

private noncomputable def legP : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
      Polynomial.C ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * Polynomial.X * legP (k + 1) -
        Polynomial.C (((k : ℝ) + 1) / ((k : ℝ) + 2)) * legP k

private lemma legP_bonnet (k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * legP (k + 2) =
      Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.X * legP (k + 1) -
        Polynomial.C ((k : ℝ) + 1) * legP k := by
  have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
  simp only [legP, mul_sub, ← mul_assoc, ← Polynomial.C_mul]
  congr 3 <;> field_simp [hk]

private lemma legP_natDegree_le : ∀ n : ℕ, (legP n).natDegree ≤ n
  | 0 => by simp [legP]
  | 1 => by simp [legP, Polynomial.natDegree_X]
  | k + 2 => by
      dsimp only [legP]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [mul_assoc]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 := legP_natDegree_le (k + 1)
        have hX : (Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := Polynomial.natDegree_X_le
        omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by have := legP_natDegree_le k; omega)

private lemma legP_eval_one : ∀ n : ℕ, (legP n).eval 1 = 1
  | 0 => by simp [legP]
  | 1 => by simp [legP]
  | k + 2 => by
      have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
      simp only [legP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, legP_eval_one (k + 1), legP_eval_one k]
      field_simp [hk]; ring

private lemma legP_eval_neg_one : ∀ n : ℕ, (legP n).eval (-1) = (-1 : ℝ) ^ n
  | 0 => by simp [legP]
  | 1 => by simp [legP]
  | k + 2 => by
      have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
      simp only [legP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, legP_eval_neg_one (k + 1), legP_eval_neg_one k, pow_succ]
      field_simp [hk]; ring

private lemma legP_deriv_rels : ∀ k : ℕ,
    (legP (k + 1)).derivative =
      Polynomial.X * (legP k).derivative + Polynomial.C ((k : ℝ) + 1) * legP k ∧
    Polynomial.X * (legP (k + 1)).derivative - (legP k).derivative =
      Polynomial.C ((k : ℝ) + 1) * legP (k + 1)
  | 0 => by simp [legP]
  | k + 1 => by
      obtain ⟨hA, hB⟩ := legP_deriv_rels k
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hd := congr_arg Polynomial.derivative (legP_bonnet k)
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, zero_mul, zero_add, mul_one] at hd
      have hpk : (legP k).derivative =
          Polynomial.X * (legP (k + 1)).derivative - Polynomial.C ((k : ℝ) + 1) * legP (k + 1) := by
        rw [← hB]; ring
      have hA' : (legP (k + 2)).derivative =
          Polynomial.X * (legP (k + 1)).derivative +
            Polynomial.C ((k : ℝ) + 2) * legP (k + 1) := by
        have h1 : Polynomial.C ((k : ℝ) + 2) * (legP (k + 2)).derivative =
            Polynomial.C ((k : ℝ) + 2) *
              (Polynomial.X * (legP (k + 1)).derivative +
                Polynomial.C ((k : ℝ) + 2) * legP (k + 1)) := by
          rw [hd, hpk]
          have hc1 : Polynomial.C (2 * (k : ℝ) + 3) - Polynomial.C ((k : ℝ) + 1) =
              Polynomial.C ((k : ℝ) + 2) := by
            rw [← map_sub]; congr 1; ring
          have hc2 : Polynomial.C (2 * (k : ℝ) + 3) +
              Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 1) =
              Polynomial.C ((k : ℝ) + 2) * Polynomial.C ((k : ℝ) + 2) := by
            rw [← map_mul, ← map_add, ← map_mul]; congr 1; ring
          calc Polynomial.C (2 * (k : ℝ) + 3) * legP (k + 1) +
                  Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.X * (legP (k + 1)).derivative -
                Polynomial.C ((k : ℝ) + 1) *
                  (Polynomial.X * (legP (k + 1)).derivative -
                    Polynomial.C ((k : ℝ) + 1) * legP (k + 1))
              = (Polynomial.C (2 * (k : ℝ) + 3) - Polynomial.C ((k : ℝ) + 1)) *
                  (Polynomial.X * (legP (k + 1)).derivative) +
                (Polynomial.C (2 * (k : ℝ) + 3) +
                  Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 1)) * legP (k + 1) := by
                ring
            _ = _ := by rw [hc1, hc2]; ring
        have h2 := congr_arg (fun q => Polynomial.C (((k : ℝ) + 2)⁻¹) * q) h1
        simpa only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hk2, map_one,
          one_mul] using h2
      have hc12 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      refine ⟨by rw [hc12]; exact hA', ?_⟩
      rw [hc12]
      have hB' : Polynomial.C ((k : ℝ) + 2) * legP (k + 2) =
          Polynomial.X * (legP (k + 2)).derivative - (legP (k + 1)).derivative := by
        rw [legP_bonnet k, hA']
        have hsub : (Polynomial.X ^ 2 - 1) * (legP (k + 1)).derivative =
            Polynomial.C ((k : ℝ) + 1) * Polynomial.X * legP (k + 1) -
              Polynomial.C ((k : ℝ) + 1) * legP k := by
          calc (Polynomial.X ^ 2 - 1) * (legP (k + 1)).derivative
              = Polynomial.X * (Polynomial.X * (legP (k + 1)).derivative - (legP k).derivative) -
                  ((legP (k + 1)).derivative - Polynomial.X * (legP k).derivative) := by ring
            _ = Polynomial.X * (Polynomial.C ((k : ℝ) + 1) * legP (k + 1)) -
                  Polynomial.C ((k : ℝ) + 1) * legP k := by rw [hB, hA]; ring
            _ = _ := by ring
        have hc3 : Polynomial.C (2 * (k : ℝ) + 3) =
            Polynomial.C ((k : ℝ) + 1) + Polynomial.C ((k : ℝ) + 2) := by
          rw [← map_add]; congr 1; ring
        calc Polynomial.C (2 * (k : ℝ) + 3) * Polynomial.X * legP (k + 1) -
                Polynomial.C ((k : ℝ) + 1) * legP k
            = (Polynomial.C ((k : ℝ) + 1) * Polynomial.X * legP (k + 1) -
                Polynomial.C ((k : ℝ) + 1) * legP k) +
                Polynomial.C ((k : ℝ) + 2) * Polynomial.X * legP (k + 1) := by
              rw [hc3]; ring
          _ = (Polynomial.X ^ 2 - 1) * (legP (k + 1)).derivative +
                Polynomial.C ((k : ℝ) + 2) * Polynomial.X * legP (k + 1) := by rw [← hsub]
          _ = _ := by ring
      exact hB'.symm

private lemma legP_ode (n : ℕ) :
    (1 - Polynomial.X ^ 2) * (legP n).derivative.derivative -
      2 * Polynomial.X * (legP n).derivative +
      Polynomial.C ((n : ℝ) * ((n : ℝ) + 1)) * legP n = 0 := by
  cases n with
  | zero => simp [legP]
  | succ k =>
      obtain ⟨hA, hB⟩ := legP_deriv_rels k
      have h1 : (1 - Polynomial.X ^ 2) * (legP (k + 1)).derivative =
          Polynomial.C ((k : ℝ) + 1) * (legP k - Polynomial.X * legP (k + 1)) := by
        calc (1 - Polynomial.X ^ 2) * (legP (k + 1)).derivative
            = ((legP (k + 1)).derivative - Polynomial.X * (legP k).derivative) -
                Polynomial.X * (Polynomial.X * (legP (k + 1)).derivative -
                  (legP k).derivative) := by ring
          _ = Polynomial.C ((k : ℝ) + 1) * legP k -
                Polynomial.X * (Polynomial.C ((k : ℝ) + 1) * legP (k + 1)) := by
              rw [hB, hA]; ring
          _ = _ := by ring
      have hd := congr_arg Polynomial.derivative h1
      simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        sq, Polynomial.derivative_C, Polynomial.derivative_X,
        zero_sub, zero_mul, zero_add, one_mul, mul_one] at hd
      have hsub : (legP k).derivative - (legP (k + 1) +
          Polynomial.X * (legP (k + 1)).derivative) =
          -(Polynomial.C ((k : ℝ) + 2) * legP (k + 1)) := by
        have hc : Polynomial.C ((k : ℝ) + 2) = Polynomial.C ((k : ℝ) + 1) + 1 := by
          rw [← map_one Polynomial.C, ← map_add]; congr 1; ring
        rw [hc, add_mul, one_mul, ← hB]; ring
      rw [hsub] at hd
      have hcc : Polynomial.C (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) =
          Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 2) := by
        rw [← map_mul]; congr 1; push_cast; ring
      rw [hcc, sq]
      calc (1 - Polynomial.X * Polynomial.X) * (legP (k + 1)).derivative.derivative -
              2 * Polynomial.X * (legP (k + 1)).derivative +
              Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 2) * legP (k + 1)
          = (-(Polynomial.X + Polynomial.X) * (legP (k + 1)).derivative +
              (1 - Polynomial.X * Polynomial.X) * (legP (k + 1)).derivative.derivative) +
              Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 2) * legP (k + 1) := by ring
        _ = Polynomial.C ((k : ℝ) + 1) * -(Polynomial.C ((k : ℝ) + 2) * legP (k + 1)) +
              Polynomial.C ((k : ℝ) + 1) * Polynomial.C ((k : ℝ) + 2) * legP (k + 1) := by rw [hd]
        _ = 0 := by ring

private lemma legP_ode_eval (n : ℕ) (t : ℝ) :
    (1 - t ^ 2) * (legP n).derivative.derivative.eval t =
      2 * t * (legP n).derivative.eval t - (n : ℝ) * ((n : ℝ) + 1) * (legP n).eval t := by
  have h := congr_arg (Polynomial.eval t) (legP_ode n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_C,
    Polynomial.eval_zero] at h
  linarith

private lemma legP_abs_le_one (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(legP n).eval t| ≤ 1 := by
  cases n with
  | zero => simp [legP]
  | succ k =>
      set L : ℝ := ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)
      have hL : 0 < L := by positivity
      let p : ℝ → ℝ := fun x => (legP (k + 1)).eval x
      let dp : ℝ → ℝ := fun x => (legP (k + 1)).derivative.eval x
      let ddp : ℝ → ℝ := fun x => (legP (k + 1)).derivative.derivative.eval x
      let E : ℝ → ℝ := fun x => p x ^ 2 + (1 - x ^ 2) * dp x ^ 2 / L
      have hE' : ∀ x : ℝ, HasDerivAt E (2 * x * dp x ^ 2 / L) x := fun x => by
        have hp : HasDerivAt p (dp x) x := (legP (k + 1)).hasDerivAt x
        have hdp : HasDerivAt dp (ddp x) x := (legP (k + 1)).derivative.hasDerivAt x
        have h1 : HasDerivAt (fun y => p y ^ 2) (2 * p x * dp x) x :=
          (hp.pow 2).congr_deriv (by ring)
        have h2 : HasDerivAt (fun y => 1 - y ^ 2) (-2 * x) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).congr_deriv (by ring)
        have h3 : HasDerivAt (fun y => dp y ^ 2) (2 * dp x * ddp x) x :=
          (hdp.pow 2).congr_deriv (by ring)
        have h4 := (h1.add ((h2.mul h3).div_const L))
        refine h4.congr_deriv ?_
        have hode : (1 - x ^ 2) * ddp x = 2 * x * dp x - L * p x := legP_ode_eval (k + 1) x
        have hnum : 2 * p x * dp x * L + (-2 * x * dp x ^ 2 + (1 - x ^ 2) * (2 * dp x * ddp x)) =
            2 * x * dp x ^ 2 := by
          calc 2 * p x * dp x * L + (-2 * x * dp x ^ 2 + (1 - x ^ 2) * (2 * dp x * ddp x))
              = 2 * p x * dp x * L - 2 * x * dp x ^ 2 + 2 * dp x * ((1 - x ^ 2) * ddp x) := by ring
            _ = 2 * p x * dp x * L - 2 * x * dp x ^ 2 + 2 * dp x * (2 * x * dp x - L * p x) := by
                rw [hode]
            _ = 2 * x * dp x ^ 2 := by ring
        field_simp [hL.ne']; linarith
      have hEc : Continuous E := continuous_iff_continuousAt.mpr fun x => (hE' x).continuousAt
      have hEle : E t ≤ 1 := by
        rcases le_total t 0 with ht0 | ht0
        · have hanti : AntitoneOn E (Set.Icc (-1) 0) :=
            antitoneOn_of_deriv_nonpos (convex_Icc _ _) hEc.continuousOn
              (fun x _ => (hE' x).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                simp only [interior_Icc, Set.mem_Ioo] at hx
                rw [(hE' x).deriv]
                exact div_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (sq_nonneg _)) hL.le)
          have h1 : E (-1) = 1 := by
            dsimp only [E, p]
            rw [legP_eval_neg_one, ← pow_mul, mul_comm, pow_mul]
            norm_num
          exact (hanti ⟨by norm_num, by norm_num⟩ ⟨ht.1, ht0⟩ ht.1).trans_eq h1
        · have hmono : MonotoneOn E (Set.Icc 0 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc _ _) hEc.continuousOn
              (fun x _ => (hE' x).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                simp only [interior_Icc, Set.mem_Ioo] at hx
                rw [(hE' x).deriv]
                exact div_nonneg (mul_nonneg (by linarith [hx.1]) (sq_nonneg _)) hL.le)
          have h1 : E 1 = 1 := by simp [E, p, legP_eval_one]
          exact (hmono ⟨ht0, ht.2⟩ ⟨by norm_num, by norm_num⟩ ht.2).trans_eq h1
      have hnonneg : 0 ≤ (1 - t ^ 2) * dp t ^ 2 / L :=
        div_nonneg (mul_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg _)) hL.le
      have hpsq : p t ^ 2 ≤ 1 := by dsimp [E] at hEle; linarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma legP_deriv_abs_le : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 →
    |(legP n).derivative.eval t| ≤ (n : ℝ) * ((n : ℝ) + 1) / 2
  | 0, _, _ => by simp [legP]
  | k + 1, t, ht => by
      rw [(legP_deriv_rels k).1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      have h1 := legP_deriv_abs_le k ht
      have h2 := legP_abs_le_one k ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      have hmul : |t * (legP k).derivative.eval t| ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by
        rw [abs_mul]
        exact (mul_le_mul ht1 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hmul2 : |((k : ℝ) + 1) * (legP k).eval t| ≤ (k : ℝ) + 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact (mul_le_of_le_one_right (by positivity) h2)
      refine (abs_add_le _ _).trans ?_
      push_cast; linarith

private lemma legP_integral_mul_of_ne {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (-1 : ℝ)..1, (legP m).eval t * (legP n).eval t = 0 := by
  let Lm : ℝ := (m : ℝ) * ((m : ℝ) + 1)
  let Ln : ℝ := (n : ℝ) * ((n : ℝ) + 1)
  have hLne : Ln - Lm ≠ 0 := by
    intro h
    have heq : (n : ℝ) * ((n : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) := sub_eq_zero.mp h
    have hdiff : ((n : ℝ) - (m : ℝ)) * ((n : ℝ) + (m : ℝ) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hmn (Nat.cast_injective (sub_eq_zero.mp h1).symm)
    · linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
  let W : ℝ → ℝ := fun t =>
    (1 - t ^ 2) * ((legP m).eval t * (legP n).derivative.eval t -
      (legP m).derivative.eval t * (legP n).eval t)
  have hW' : ∀ t : ℝ, HasDerivAt W (-(Ln - Lm) * ((legP m).eval t * (legP n).eval t)) t := by
    intro t
    have h1 : HasDerivAt (fun x => 1 - x ^ 2) (-2 * t) t := by
      exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).congr_deriv (by ring)
    have hpm := (legP m).hasDerivAt t
    have hpn := (legP n).hasDerivAt t
    have hdpm := (legP m).derivative.hasDerivAt t
    have hdpn := (legP n).derivative.hasDerivAt t
    refine (h1.mul ((hpm.mul hdpn).sub (hdpm.mul hpn))).congr_deriv ?_
    have om := legP_ode_eval m t
    have on_ := legP_ode_eval n t
    calc -2 * t * ((legP m).eval t * (legP n).derivative.eval t -
            (legP m).derivative.eval t * (legP n).eval t) +
          (1 - t ^ 2) * (((legP m).derivative.eval t * (legP n).derivative.eval t +
            (legP m).eval t * (legP n).derivative.derivative.eval t) -
            ((legP m).derivative.derivative.eval t * (legP n).eval t +
              (legP m).derivative.eval t * (legP n).derivative.eval t))
        = -2 * t * ((legP m).eval t * (legP n).derivative.eval t -
            (legP m).derivative.eval t * (legP n).eval t) +
          (legP m).eval t * ((1 - t ^ 2) * (legP n).derivative.derivative.eval t) -
          (legP n).eval t * ((1 - t ^ 2) * (legP m).derivative.derivative.eval t) := by ring
      _ = _ := by rw [om, on_]; dsimp [Lm, Ln]; ring
  have hint : ∫ t in (-1 : ℝ)..1, -(Ln - Lm) * ((legP m).eval t * (legP n).eval t) =
      W 1 - W (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hW' t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hW0 : W 1 - W (-1) = 0 := by simp [W]
  rw [hW0, intervalIntegral.integral_const_mul] at hint
  exact (mul_eq_zero.mp hint).resolve_left (neg_ne_zero.mpr hLne)

private lemma legP_integral_sq : ∀ n : ℕ,
    ∫ t in (-1 : ℝ)..1, (legP n).eval t ^ 2 = 2 / (2 * (n : ℝ) + 1)
  | 0 => by simp [legP]; norm_num
  | 1 => by
      have h : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := fun t => by
        exact (((hasDerivAt_id' t).pow 3).div_const 3).congr_deriv (by ring)
      simp only [legP, Polynomial.eval_X]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
  | k + 1 => by
      have hrec1 : ∀ t : ℝ, ((k : ℝ) + 1) * (legP (k + 1)).eval t =
          (2 * (k : ℝ) + 1) * t * (legP k).eval t - (k : ℝ) * (legP (k - 1)).eval t := by
        cases k with
        | zero => intro t; simp [legP]
        | succ m =>
            intro t
            have h := congr_arg (Polynomial.eval t) (legP_bonnet m)
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X] at h
            push_cast at h ⊢; linarith
      have hrec2 : ∀ t : ℝ, (2 * (k : ℝ) + 3) * t * (legP (k + 1)).eval t =
          ((k : ℝ) + 2) * (legP (k + 2)).eval t + ((k : ℝ) + 1) * (legP k).eval t := fun t => by
        have h := congr_arg (Polynomial.eval t) (legP_bonnet k)
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X] at h
        linarith
      have hI1 : ((k : ℝ) + 1) * (∫ t in (-1 : ℝ)..1, (legP (k + 1)).eval t ^ 2) =
          (2 * (k : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, t * (legP k).eval t * (legP (k + 1)).eval t := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        have heq : (∫ t in (-1 : ℝ)..1, ((k : ℝ) + 1) * (legP (k + 1)).eval t ^ 2) =
            (∫ t in (-1 : ℝ)..1, (2 * (k : ℝ) + 1) *
              (t * (legP k).eval t * (legP (k + 1)).eval t)) -
            (k : ℝ) * ∫ t in (-1 : ℝ)..1, (legP (k - 1)).eval t * (legP (k + 1)).eval t := by
          rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_sub
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _)]
          refine intervalIntegral.integral_congr fun t _ => ?_
          have hr := congr_arg (fun z => z * (legP (k + 1)).eval t) (hrec1 t)
          linarith
        rw [heq, legP_integral_mul_of_ne (by omega), mul_zero, sub_zero]
      have hI2 : (2 * (k : ℝ) + 3) *
          (∫ t in (-1 : ℝ)..1, t * (legP k).eval t * (legP (k + 1)).eval t) =
          ((k : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, (legP k).eval t ^ 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        have heq : (∫ t in (-1 : ℝ)..1, (2 * (k : ℝ) + 3) *
              (t * (legP k).eval t * (legP (k + 1)).eval t)) =
            ((k : ℝ) + 2) * (∫ t in (-1 : ℝ)..1, (legP (k + 2)).eval t * (legP k).eval t) +
            ∫ t in (-1 : ℝ)..1, ((k : ℝ) + 1) * (legP k).eval t ^ 2 := by
          rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _)]
          refine intervalIntegral.integral_congr fun t _ => ?_
          have hr := congr_arg (fun z => z * (legP k).eval t) (hrec2 t)
          linarith
        rw [heq, legP_integral_mul_of_ne (by omega), mul_zero, zero_add]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have h2k3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
      have ih := legP_integral_sq k
      have hcomb : (2 * (k : ℝ) + 3) * ((k : ℝ) + 1) *
          (∫ t in (-1 : ℝ)..1, (legP (k + 1)).eval t ^ 2) =
          (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) * (2 / (2 * (k : ℝ) + 1)) := by
        calc (2 * (k : ℝ) + 3) * ((k : ℝ) + 1) *
                (∫ t in (-1 : ℝ)..1, (legP (k + 1)).eval t ^ 2)
            = (2 * (k : ℝ) + 3) *
                (((k : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, (legP (k + 1)).eval t ^ 2) := by ring
          _ = (2 * (k : ℝ) + 1) *
                ((2 * (k : ℝ) + 3) *
                  ∫ t in (-1 : ℝ)..1, t * (legP k).eval t * (legP (k + 1)).eval t) := by
              rw [hI1]; ring
          _ = (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) * (2 / (2 * (k : ℝ) + 1)) := by
              rw [hI2, ih]; ring
      push_cast
      have hgoal : 2 * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 := by ring
      rw [hgoal]
      field_simp [h2k1, h2k3] at hcomb ⊢
      nlinarith

private lemma legP_natDegree_eq (n : ℕ) : (legP n).natDegree = n := by
  have hle := legP_natDegree_le n
  have hne : legP n ≠ 0 := by
    intro h0
    have h := legP_integral_sq n
    simp only [h0, Polynomial.eval_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, intervalIntegral.integral_zero] at h
    have : (0 : ℝ) < 2 / (2 * (n : ℝ) + 1) := by positivity
    linarith
  cases n with
  | zero => omega
  | succ k =>
      have hlead : ∀ m : ℕ, 0 < (legP m).coeff m := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          rcases m with _ | _ | j
          · simp [legP]
          · simp [legP]
          · simp only [legP, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
              Polynomial.coeff_X_mul]
            have h0 : (legP j).coeff (j + 2) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by have := legP_natDegree_le j; omega)
            rw [h0, mul_zero, sub_zero]
            exact mul_pos (by positivity) (ih (j + 1) (by omega))
      exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hlead (k + 1)).ne')

private lemma legP_span_degree_le : ∀ (d : ℕ) (Q : Polynomial ℝ), Q.natDegree ≤ d →
    ∃ c : ℕ → ℝ, Q = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * legP k
  | 0, Q, hQ =>
      ⟨fun _ => Q.coeff 0, by
        rw [Finset.sum_range_one, legP, mul_one]
        exact Polynomial.eq_C_of_natDegree_le_zero hQ⟩
  | d + 1, Q, hQ => by
      have hne_d : legP (d + 1) ≠ 0 := fun h0 => by
        have h1 := legP_eval_one (d + 1)
        rw [h0, Polynomial.eval_zero] at h1; norm_num at h1
      have hlc : (legP (d + 1)).coeff (d + 1) ≠ 0 := by
        have hlc' : (legP (d + 1)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne_d
        rwa [Polynomial.leadingCoeff, legP_natDegree_eq (d + 1)] at hlc'
      let a : ℝ := Q.coeff (d + 1) / (legP (d + 1)).coeff (d + 1)
      let R : Polynomial ℝ := Q - Polynomial.C a * legP (d + 1)
      have hRd : R.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with heq | hgt
        · rw [← heq]; simp [a, div_mul_cancel₀ _ hlc]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt ((legP_natDegree_le _).trans_lt hgt)]
          ring
      obtain ⟨c, hc⟩ := legP_span_degree_le d R hRd
      refine ⟨fun k => if k = d + 1 then a else c k, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only; rw [if_pos rfl]
      have hsum : (∑ k ∈ Finset.range (d + 1),
          Polynomial.C (if k = d + 1 then a else c k) * legP k) = R := by
        rw [hc]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hk))]
      rw [hsum]; simp [R]

private lemma legP_integral_poly_mul {n : ℕ} {Q : Polynomial ℝ} (hQ : Q = 0 ∨ Q.natDegree < n) :
    ∫ t in (-1 : ℝ)..1, Q.eval t * (legP n).eval t = 0 := by
  rcases hQ with rfl | hlt
  · simp
  · cases n with
    | zero => omega
    | succ d =>
        obtain ⟨c, rfl⟩ := legP_span_degree_le d Q (Nat.le_of_lt_succ hlt)
        have hfn : (fun t : ℝ =>
            (∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * legP k).eval t * (legP (d + 1)).eval t) =
            fun t : ℝ => ∑ k ∈ Finset.range (d + 1),
              c k * ((legP k).eval t * (legP (d + 1)).eval t) := by
          ext t; simp [Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc]
        rw [hfn, intervalIntegral.integral_finsetSum
          (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [intervalIntegral.integral_const_mul,
          legP_integral_mul_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hk)), mul_zero]

private lemma legP_eq_of_ortho {n : ℕ} {Q : Polynomial ℝ} (hQ : Q.natDegree ≤ n)
    (horth : ∀ k < n, ∫ t in (-1 : ℝ)..1, Q.eval t * (legP k).eval t = 0) :
    Q = Polynomial.C (Q.eval 1) * legP n := by
  obtain ⟨c, hc⟩ := legP_span_degree_le n Q hQ
  have hck : ∀ k < n, c k = 0 := fun k hk => by
    have h0 := horth k hk
    have hfn : (fun t : ℝ => Q.eval t * (legP k).eval t) =
        fun t : ℝ => ∑ j ∈ Finset.range (n + 1), c j * ((legP j).eval t * (legP k).eval t) := by
      ext t; rw [hc]; simp [Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc]
    rw [hfn, intervalIntegral.integral_finsetSum
      (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)] at h0
    have hsum : (∑ j ∈ Finset.range (n + 1),
        ∫ t in (-1 : ℝ)..1, c j * ((legP j).eval t * (legP k).eval t)) =
        c k * (2 / (2 * (k : ℝ) + 1)) := by
      rw [Finset.sum_eq_single k]
      · rw [intervalIntegral.integral_const_mul, ← legP_integral_sq k]
        simp [sq]
      · intro j _ hjk
        rw [intervalIntegral.integral_const_mul, legP_integral_mul_of_ne hjk, mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [hsum] at h0
    exact (mul_eq_zero.mp h0).resolve_right (by positivity)
  have hQn : Q = Polynomial.C (c n) * legP n := by
    rw [hc, Finset.sum_range_succ]
    have h0 : (∑ j ∈ Finset.range n, Polynomial.C (c j) * legP j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hck j (Finset.mem_range.mp hj)]; simp
    rw [h0, zero_add]
  have hev : Q.eval 1 = c n := by
    rw [hQn, Polynomial.eval_mul, Polynomial.eval_C, legP_eval_one, mul_one]
  rw [hev, hQn]

/-! ### Section 2: Solid zonal harmonic polynomials on `ℝ³` -/

private noncomputable def rSqPoly : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, MvPolynomial.X i ^ 2

private noncomputable def zonalPoly : ℕ → MvPolynomial (Fin 3) ℝ
  | 0 => 1
  | 1 => MvPolynomial.X 2
  | k + 2 =>
      MvPolynomial.C ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * MvPolynomial.X 2 *
          zonalPoly (k + 1) -
        MvPolynomial.C (((k : ℝ) + 1) / ((k : ℝ) + 2)) * rSqPoly * zonalPoly k

private lemma rSqPoly_isHomogeneous : rSqPoly.IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2

private lemma zonalPoly_isHomogeneous : ∀ n : ℕ, (zonalPoly n).IsHomogeneous n
  | 0 => MvPolynomial.isHomogeneous_one (Fin 3) ℝ
  | 1 => MvPolynomial.isHomogeneous_X ℝ 2
  | k + 2 => by
      dsimp only [zonalPoly]
      have h1 : (MvPolynomial.C ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * MvPolynomial.X 2 *
          zonalPoly (k + 1)).IsHomogeneous (k + 2) := by
        have h := ((MvPolynomial.isHomogeneous_C (Fin 3)
          ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2))).mul
          (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3))).mul (zonalPoly_isHomogeneous (k + 1))
        simpa [Nat.add_comm, Nat.add_left_comm] using h
      have h2 : (MvPolynomial.C (((k : ℝ) + 1) / ((k : ℝ) + 2)) * rSqPoly *
          zonalPoly k).IsHomogeneous (k + 2) := by
        have h := ((MvPolynomial.isHomogeneous_C (Fin 3)
          (((k : ℝ) + 1) / ((k : ℝ) + 2))).mul rSqPoly_isHomogeneous).mul
          (zonalPoly_isHomogeneous k)
        simpa [Nat.add_comm] using h
      exact h1.sub h2

private lemma euler_homog {n : ℕ} {P : MvPolynomial (Fin 3) ℝ} (hP : P.IsHomogeneous n) :
    (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i P) = MvPolynomial.C (n : ℝ) * P := by
  classical
  conv_lhs => arg 2; ext i; rw [P.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [P.as_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : (∑ i : Fin 3, s i) = n := by
    have hmem : MvPolynomial.coeff s P ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP hmem
  have hterm : ∀ i : Fin 3,
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial s (MvPolynomial.coeff s P)) =
        MvPolynomial.C (s i : ℝ) * MvPolynomial.monomial s (MvPolynomial.coeff s P) := fun i => by
    rw [MvPolynomial.pderiv_monomial]
    by_cases hi : s i = 0
    · simp [hi]
    · rw [MvPolynomial.X, MvPolynomial.C_eq_smul_one, smul_mul_assoc, one_mul,
        MvPolynomial.monomial_mul, MvPolynomial.smul_monomial]
      have hexp : Finsupp.single i 1 + (s - Finsupp.single i 1) = s :=
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
      rw [hexp]; congr 1; ring
  simp_rw [hterm, ← Finset.sum_mul, ← map_sum, ← Nat.cast_sum, hdeg]

private lemma pderiv_mul_mv (i : Fin 3) (P Q : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv i (P * Q) =
      MvPolynomial.pderiv i P * Q + P * MvPolynomial.pderiv i Q := by
  have h := (MvPolynomial.pderiv i).leibniz P Q
  simp only [smul_eq_mul] at h
  rw [h]; ring

private lemma pderiv_C_mv (i : Fin 3) (c : ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.C c : MvPolynomial (Fin 3) ℝ) = 0 :=
  Derivation.map_algebraMap (MvPolynomial.pderiv i) c

private lemma pderiv_rSqPoly (i : Fin 3) :
    MvPolynomial.pderiv i rSqPoly = 2 * MvPolynomial.X i := by
  classical
  simp only [rSqPoly, map_sum, sq, pderiv_mul_mv, MvPolynomial.pderiv_X]
  rw [Finset.sum_eq_single i]
  · simp [two_mul]
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma zonalPoly_bonnet (k : ℕ) :
    MvPolynomial.C ((k : ℝ) + 2) * zonalPoly (k + 2) =
      MvPolynomial.C (2 * (k : ℝ) + 3) * MvPolynomial.X 2 * zonalPoly (k + 1) -
        MvPolynomial.C ((k : ℝ) + 1) * rSqPoly * zonalPoly k := by
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  change MvPolynomial.C ((k : ℝ) + 2) *
      (MvPolynomial.C ((2 * (k : ℝ) + 3) / ((k : ℝ) + 2)) * MvPolynomial.X 2 *
          zonalPoly (k + 1) -
        MvPolynomial.C (((k : ℝ) + 1) / ((k : ℝ) + 2)) * rSqPoly * zonalPoly k) = _
  simp only [mul_sub, ← mul_assoc, ← MvPolynomial.C_mul]
  congr 3 <;> field_simp [hk2]

private lemma pderiv2_zonalPoly : ∀ k : ℕ,
    MvPolynomial.pderiv 2 (zonalPoly (k + 1)) = MvPolynomial.C ((k : ℝ) + 1) * zonalPoly k
  | 0 => by simp [zonalPoly]
  | 1 => by
      have hz2 : zonalPoly 2 =
          MvPolynomial.C (3 / 2 : ℝ) * (MvPolynomial.X 2 * MvPolynomial.X 2) -
            MvPolynomial.C (1 / 2 : ℝ) * rSqPoly := by
        dsimp only [zonalPoly]; simp only [mul_one, mul_assoc]; norm_num
      have hz1 : zonalPoly 1 = MvPolynomial.X 2 := rfl
      change MvPolynomial.pderiv 2 (zonalPoly 2) = MvPolynomial.C (((1 : ℕ) : ℝ) + 1) * zonalPoly 1
      rw [hz2, hz1, map_sub, pderiv_mul_mv, pderiv_mul_mv, pderiv_mul_mv, pderiv_C_mv, pderiv_C_mv,
        MvPolynomial.pderiv_X_self, pderiv_rSqPoly]
      have hc2 : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := by
        simpa using (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) 2).symm
      simp only [zero_mul, zero_add, one_mul, mul_one, hc2]
      calc MvPolynomial.C (3 / 2 : ℝ) *
              (MvPolynomial.X (2 : Fin 3) + MvPolynomial.X (2 : Fin 3)) -
              MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C 2 * MvPolynomial.X (2 : Fin 3))
          = (MvPolynomial.C (3 / 2 : ℝ) * MvPolynomial.C 2 -
              MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.C 2) * MvPolynomial.X (2 : Fin 3) := by
            rw [← hc2]; ring
        _ = MvPolynomial.C (((1 : ℕ) : ℝ) + 1) * MvPolynomial.X 2 := by
            rw [← map_mul, ← map_mul, ← map_sub]; congr 2; push_cast; norm_num
  | k + 2 => by
      have hk3 : ((k : ℝ) + 3) ≠ 0 := by positivity
      have ih1 := pderiv2_zonalPoly (k + 1)
      have ih0 := pderiv2_zonalPoly k
      have hbon := zonalPoly_bonnet k
      have hrec := zonalPoly_bonnet (k + 1)
      have hd := congr_arg (MvPolynomial.pderiv (2 : Fin 3)) hrec
      simp only [map_sub, pderiv_mul_mv, pderiv_C_mv, zero_mul, zero_add,
        MvPolynomial.pderiv_X_self, mul_one, pderiv_rSqPoly] at hd
      rw [ih1, ih0] at hd
      have hc2 : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := by
        simpa using (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) 2).symm
      have ca : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      have cb : 2 * ((k + 1 : ℕ) : ℝ) + 3 = 2 * (k : ℝ) + 5 := by push_cast; ring
      have cc : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [ca, cb, cc, hc2] at hd
      have hrhs : MvPolynomial.C ((k : ℝ) + 3) * MvPolynomial.pderiv 2 (zonalPoly (k + 3)) =
          MvPolynomial.C ((k : ℝ) + 3) *
            (MvPolynomial.C ((k : ℝ) + 3) * zonalPoly (k + 2)) := by
        rw [hd]
        have he1 : (MvPolynomial.C (2 * (k : ℝ) + 5) : MvPolynomial (Fin 3) ℝ) -
            MvPolynomial.C (2 : ℝ) = MvPolynomial.C (2 * (k : ℝ) + 3) := by
          rw [← map_sub]; congr 1; ring
        have he2 : (MvPolynomial.C (2 * (k : ℝ) + 5) : MvPolynomial (Fin 3) ℝ) +
            MvPolynomial.C ((k : ℝ) + 2) * MvPolynomial.C ((k : ℝ) + 2) =
            MvPolynomial.C ((k : ℝ) + 3) * MvPolynomial.C ((k : ℝ) + 3) := by
          rw [← map_mul, ← map_add, ← map_mul]; congr 1; ring
        calc MvPolynomial.C (2 * (k : ℝ) + 5) * zonalPoly (k + 2) +
                MvPolynomial.C (2 * (k : ℝ) + 5) * MvPolynomial.X 2 *
                  (MvPolynomial.C ((k : ℝ) + 2) * zonalPoly (k + 1)) -
              (MvPolynomial.C ((k : ℝ) + 2) * (MvPolynomial.C 2 * MvPolynomial.X 2) *
                  zonalPoly (k + 1) +
                MvPolynomial.C ((k : ℝ) + 2) * rSqPoly *
                  (MvPolynomial.C ((k : ℝ) + 1) * zonalPoly k))
            = MvPolynomial.C (2 * (k : ℝ) + 5) * zonalPoly (k + 2) +
                MvPolynomial.C ((k : ℝ) + 2) *
                  ((MvPolynomial.C (2 * (k : ℝ) + 5) - MvPolynomial.C 2) *
                    MvPolynomial.X 2 * zonalPoly (k + 1) -
                    MvPolynomial.C ((k : ℝ) + 1) * rSqPoly * zonalPoly k) := by ring
          _ = (MvPolynomial.C (2 * (k : ℝ) + 5) +
                MvPolynomial.C ((k : ℝ) + 2) * MvPolynomial.C ((k : ℝ) + 2)) *
                zonalPoly (k + 2) := by rw [he1, ← hbon]; ring
          _ = _ := by rw [he2]; ring
      have hmul := congr_arg (fun P => MvPolynomial.C (((k : ℝ) + 3)⁻¹) * P) hrhs
      rw [show ((k + 2 : ℕ) : ℝ) + 1 = (k : ℝ) + 3 by push_cast; ring]
      simpa only [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hk3, map_one,
        one_mul] using hmul

private lemma polyLaplacian_sub (P Q : MvPolynomial (Fin 3) ℝ) :
    polyLaplacian (P - Q) = polyLaplacian P - polyLaplacian Q := by
  simp [polyLaplacian, Finset.sum_sub_distrib]

private lemma polyLaplacian_C_mul (c : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    polyLaplacian (MvPolynomial.C c * P) = MvPolynomial.C c * polyLaplacian P := by
  simp [polyLaplacian, Finset.mul_sum]

private lemma polyLaplacian_mul (P Q : MvPolynomial (Fin 3) ℝ) :
    polyLaplacian (P * Q) = polyLaplacian P * Q +
      2 * (∑ i : Fin 3, MvPolynomial.pderiv i P * MvPolynomial.pderiv i Q) +
      P * polyLaplacian Q := by
  have hstep : ∀ i : Fin 3,
      MvPolynomial.pderiv i (MvPolynomial.pderiv i (P * Q)) =
        MvPolynomial.pderiv i (MvPolynomial.pderiv i P) * Q +
          2 * (MvPolynomial.pderiv i P * MvPolynomial.pderiv i Q) +
          P * MvPolynomial.pderiv i (MvPolynomial.pderiv i Q) := fun i => by
    simp only [pderiv_mul_mv, map_add]; ring
  simp only [polyLaplacian, hstep, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private lemma polyLaplacian_zonalPoly : ∀ n : ℕ, polyLaplacian (zonalPoly n) = 0
  | 0 => by simp [zonalPoly, polyLaplacian]
  | 1 => by
      classical
      have hx : ∀ i : Fin 3,
          MvPolynomial.pderiv i (MvPolynomial.pderiv i
            (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ)) = 0 := fun i => by
        rw [MvPolynomial.pderiv_X]
        by_cases h : (2 : Fin 3) = i
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      exact Finset.sum_eq_zero fun i _ => hx i
  | k + 2 => by
      classical
      dsimp only [zonalPoly]
      rw [mul_assoc, mul_assoc, polyLaplacian_sub, polyLaplacian_C_mul, polyLaplacian_C_mul,
        polyLaplacian_mul, polyLaplacian_mul, polyLaplacian_zonalPoly (k + 1),
        polyLaplacian_zonalPoly k]
      have hX2 : polyLaplacian (MvPolynomial.X (2 : Fin 3)) = 0 := polyLaplacian_zonalPoly 1
      have hc2 : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := by
        simpa using (map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 3) ℝ) 2).symm
      have hR2 : polyLaplacian rSqPoly = MvPolynomial.C 6 := by
        simp only [polyLaplacian, pderiv_rSqPoly, hc2, pderiv_mul_mv, pderiv_C_mv, zero_mul,
          zero_add, MvPolynomial.pderiv_X_self, mul_one, Fin.sum_univ_three, ← map_add]
        congr 1; norm_num
      have hsumX : (∑ i : Fin 3,
          MvPolynomial.pderiv i (MvPolynomial.X 2) * MvPolynomial.pderiv i (zonalPoly (k + 1))) =
          MvPolynomial.C ((k : ℝ) + 1) * zonalPoly k := by
        rw [Finset.sum_eq_single (2 : Fin 3)]
        · rw [MvPolynomial.pderiv_X_self, one_mul, pderiv2_zonalPoly]
        · intro i _ hi; rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne' hi, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsumR : (∑ i : Fin 3,
          MvPolynomial.pderiv i rSqPoly * MvPolynomial.pderiv i (zonalPoly k)) =
          MvPolynomial.C (2 * (k : ℝ)) * zonalPoly k := by
        simp_rw [pderiv_rSqPoly, mul_assoc, ← Finset.mul_sum,
          euler_homog (zonalPoly_isHomogeneous k), hc2, ← mul_assoc, ← MvPolynomial.C_mul]
      rw [hX2, hR2, hsumX, hsumR, hc2]
      simp only [zero_mul, mul_zero, zero_add, add_zero,
        ← mul_assoc, ← MvPolynomial.C_mul, ← add_mul, ← sub_mul, ← map_add, ← map_sub]
      have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
      have hc : (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) * 2 * ((k : ℝ) + 1) -
          ((k : ℝ) + 1) / ((k : ℝ) + 2) * (6 + 2 * 2 * (k : ℝ)) = 0 := by
        field_simp [hk2]; ring
      rw [hc, map_zero, zero_mul]

private lemma r3_norm_sq (x : R3) :
    x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma unitSphere_sum_sq (u : UnitSphere) :
    u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2 + u.1.ofLp 2 ^ 2 = 1 := by
  have hu : ‖u.1‖ = 1 := by simp [mem_sphere_zero_iff_norm.mp u.2]
  rw [r3_norm_sq, hu, one_pow]

private lemma evalSphere_zonalPoly : ∀ (n : ℕ) (u : UnitSphere),
    evalSphere (zonalPoly n) u = (legP n).eval (u.1.ofLp 2)
  | 0, _ => by simp [evalSphere, zonalPoly, legP]
  | 1, _ => by simp [evalSphere, zonalPoly, legP]
  | k + 2, u => by
      have hr : MvPolynomial.eval u.1.ofLp rSqPoly = 1 := by
        rw [rSqPoly, map_sum, Fin.sum_univ_three]
        simp only [map_pow, MvPolynomial.eval_X]
        exact unitSphere_sum_sq u
      have h1 := evalSphere_zonalPoly (k + 1) u
      have h0 := evalSphere_zonalPoly k u
      simp only [evalSphere] at h1 h0 ⊢
      simp only [zonalPoly, legP, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        h1, h0, hr, mul_one, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]

/-! ### Section 3: `SO(3)`-invariant surface measure on `S²` and Funk–Hecke formula -/

private def mkR3 (x y z : ℝ) : R3 :=
  WithLp.toLp 2 ![x, y, z]

private lemma mkR3_ofLp (x y z : ℝ) :
    (mkR3 x y z).ofLp 0 = x ∧ (mkR3 x y z).ofLp 1 = y ∧ (mkR3 x y z).ofLp 2 = z :=
  ⟨rfl, rfl, rfl⟩

private lemma r3_inner_eq (x y : R3) :
    @inner ℝ R3 _ x y =
      x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

private lemma unitSphere_coord_mem_Icc (u : UnitSphere) (i : Fin 3) :
    u.1.ofLp i ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := unitSphere_sum_sq u
  have hsq : u.1.ofLp i ^ 2 ≤ 1 := by
    rcases i with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl
    · change u.1.ofLp 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (u.1.ofLp 1), sq_nonneg (u.1.ofLp 2)]
    · change u.1.ofLp 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 2)]
    · change u.1.ofLp 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1)]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma isSO3_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    R.transpose * R = 1 :=
  mul_eq_one_comm.mp hR.1

private lemma isSO3_one : IsSO3 1 :=
  ⟨by simp, by simp⟩

private def idSO3 : SO3 := ⟨1, isSO3_one⟩

private lemma isSO3_mul {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsSO3 A) (hB : IsSO3 B) :
    IsSO3 (A * B) :=
  ⟨by rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc A, hB.1, mul_one, hA.1],
   by rw [Matrix.det_mul, hA.2, hB.2, one_mul]⟩

private def invSO3 (R : SO3) : SO3 :=
  ⟨R.1.transpose, by dsimp [IsSO3]; rw [Matrix.transpose_transpose]; exact ⟨isSO3_transpose R.2, by simp [R.2.2]⟩⟩

private lemma applyRot_inner (R : SO3) (x y : R3) :
    @inner ℝ R3 _ (applyRot R x) (applyRot R y) = @inner ℝ R3 _ x y := by
  simp only [r3_inner_eq, applyRot]
  have hdot : dotProduct (Matrix.mulVec R.1 x.ofLp) (Matrix.mulVec R.1 y.ofLp) =
      dotProduct x.ofLp y.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, isSO3_transpose R.2, Matrix.vecMul_one]
  simpa only [dotProduct, Fin.sum_univ_three, add_assoc] using hdot

private lemma applyRot_norm (R : SO3) (x : R3) : ‖applyRot R x‖ = ‖x‖ := by
  have h1 : ‖applyRot R x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, applyRot_inner]
  nlinarith [norm_nonneg (applyRot R x), norm_nonneg x]

private lemma applyRot_inv_left (R : SO3) (x : R3) :
    applyRot (invSO3 R) (applyRot R x) = x := by
  simp [applyRot, invSO3, Matrix.mulVec_mulVec, isSO3_transpose R.2]

private lemma applyRot_inv_right (R : SO3) (x : R3) :
    applyRot R (applyRot (invSO3 R) x) = x := by
  simp [applyRot, invSO3, Matrix.mulVec_mulVec, R.2.1]

private noncomputable def applyRotLIE (R : SO3) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun := applyRot R
  invFun := applyRot (invSO3 R)
  map_add' x y := by
    ext i; simp [applyRot, Matrix.mulVec_add]
  map_smul' c x := by
    ext i; simp [applyRot, Matrix.mulVec_smul]
  left_inv := applyRot_inv_left R
  right_inv := applyRot_inv_right R
  norm_map' := applyRot_norm R

private lemma measurePreserving_applyRot (R : SO3) :
    MeasurePreserving (applyRot R) volume volume :=
  (applyRotLIE R).measurePreserving

private def rotSphere (R : SO3) (u : UnitSphere) : UnitSphere :=
  ⟨applyRot R u.1, by
    have hu : ‖u.1‖ = 1 := by simp [mem_sphere_zero_iff_norm.mp u.2]
    rw [mem_sphere_zero_iff_norm, applyRot_norm, hu]⟩

private lemma continuous_rotSphere (R : SO3) : Continuous (rotSphere R) :=
  ((applyRotLIE R).continuous.comp continuous_subtype_val).subtype_mk _

private def northPole : UnitSphere :=
  ⟨mkR3 0 0 1, by
    rw [mem_sphere_zero_iff_norm]
    have h1 : ‖mkR3 0 0 1‖ ^ 2 = 1 := by
      rw [← r3_norm_sq (mkR3 0 0 1)]; simp [mkR3]
    nlinarith [norm_nonneg (mkR3 0 0 1)]⟩

private noncomputable def projSphere (x : R3) : UnitSphere :=
  if hx : x = 0 then northPole
  else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma continuousOn_projSphere : ContinuousOn projSphere ({(0 : R3)}ᶜ) := by
  have hopen : IsOpen ({(0 : R3)}ᶜ : Set R3) := isClosed_singleton.isOpen_compl
  refine hopen.continuousOn_iff.mpr fun x (hx : x ≠ 0) => ?_
  have hc : ContinuousAt (fun y : R3 => ‖y‖⁻¹ • y) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
  have hev : ∀ᶠ y in 𝓝 x, y ≠ 0 := hopen.mem_nhds hx
  change Tendsto projSphere (𝓝 x) (𝓝 (projSphere x))
  rw [tendsto_subtype_rng]
  have hval : (fun y : R3 => (projSphere y).1) =ᶠ[𝓝 x] (fun y : R3 => ‖y‖⁻¹ • y) :=
    hev.mono fun y hy => by simp [projSphere, hy]
  have hxval : (projSphere x).1 = ‖x‖⁻¹ • x := by simp [projSphere, hx]
  rw [hxval]; exact hc.tendsto.congr' hval.symm

private lemma measurable_projSphere : Measurable projSphere := by
  refine Measurable.subtype_mk ?_
  have hfn : (fun x : R3 => (projSphere x).1) =
      fun x : R3 => if x = 0 then northPole.1 else ‖x‖⁻¹ • x := by
    ext x; by_cases hx : x = 0 <;> simp [projSphere, hx]
  change Measurable (fun x : R3 => (projSphere x).1)
  rw [hfn]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.norm.inv.smul measurable_id)

private def puncturedBall : Set R3 :=
  Metric.ball (0 : R3) 1 \ {(0 : R3)}

private lemma measurableSet_puncturedBall : MeasurableSet puncturedBall :=
  Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)

private noncomputable def sphereMeas : Measure UnitSphere :=
  (3 : ℝ≥0∞) • Measure.map projSphere (volume.restrict puncturedBall)

private lemma map_rotSphere_sphereMeas (R : SO3) :
    Measure.map (rotSphere R) sphereMeas = sphereMeas := by
  have hmR : Measurable (rotSphere R) := (continuous_rotSphere R).measurable
  dsimp only [sphereMeas]
  rw [Measure.map_smul, Measure.map_map hmR measurable_projSphere]
  have hpre : applyRot R ⁻¹' puncturedBall = puncturedBall := by
    ext x
    simp only [puncturedBall, Set.mem_preimage, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
      Set.mem_singleton_iff, applyRot_norm]
    refine and_congr_right fun _ => not_congr ?_
    constructor
    · intro h; have h1 := congr_arg (applyRot (invSO3 R)) h; rw [applyRot_inv_left] at h1; simpa [applyRot] using h1
    · intro h; simp [h, applyRot]
  have hpres : Measure.map (applyRot R) (volume.restrict puncturedBall) =
      volume.restrict puncturedBall := by
    ext s hs
    have hmA : Measurable (applyRot R) := (applyRotLIE R).continuous.measurable
    rw [Measure.map_apply hmA hs,
      Measure.restrict_apply hs,
      Measure.restrict_apply' measurableSet_puncturedBall]
    have h1 : applyRot R ⁻¹' s ∩ puncturedBall = applyRot R ⁻¹' (s ∩ puncturedBall) := by
      rw [Set.preimage_inter, hpre]
    rw [h1, (measurePreserving_applyRot R).measure_preimage
      (hs.inter measurableSet_puncturedBall).nullMeasurableSet]
  have hcomp : (rotSphere R ∘ projSphere) =ᵐ[volume.restrict puncturedBall]
      (projSphere ∘ applyRot R) := by
    filter_upwards [ae_restrict_mem measurableSet_puncturedBall] with x hx
    have hx0 : x ≠ 0 := hx.2
    have hRx0 : applyRot R x ≠ 0 := by
      rw [← norm_ne_zero_iff, applyRot_norm, norm_ne_zero_iff]; exact hx0
    apply Subtype.ext
    simp only [Function.comp_apply, projSphere, dif_neg hx0, dif_neg hRx0, rotSphere,
      applyRot_norm]
    exact (applyRotLIE R).map_smul ‖x‖⁻¹ x
  have hmA : Measurable (applyRot R) := (applyRotLIE R).continuous.measurable
  rw [Measure.map_congr hcomp, ← Measure.map_map measurable_projSphere hmA, hpres]

private noncomputable def sphVec (t φ : ℝ) : R3 :=
  mkR3 (Real.sqrt (1 - t ^ 2) * Real.cos φ) (Real.sqrt (1 - t ^ 2) * Real.sin φ) t

private lemma sphVec_norm {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    ‖sphVec t φ‖ = 1 := by
  have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : ‖sphVec t φ‖ ^ 2 = 1 := by
    rw [← r3_norm_sq]
    simp only [sphVec, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    calc (Real.sqrt (1 - t ^ 2) * Real.cos φ) ^ 2 +
            (Real.sqrt (1 - t ^ 2) * Real.sin φ) ^ 2 + t ^ 2
        = Real.sqrt (1 - t ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + t ^ 2 := by ring
      _ = 1 := by rw [Real.sq_sqrt h1mt, Real.cos_sq_add_sin_sq]; ring
  nlinarith [norm_nonneg (sphVec t φ)]

private noncomputable def sphUnit (t φ : ℝ) : UnitSphere :=
  let tc := max (-1 : ℝ) (min 1 t)
  ⟨sphVec tc φ, by
    rw [mem_sphere_zero_iff_norm]
    exact sphVec_norm ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩ φ⟩

private lemma sphUnit_val {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ) :
    (sphUnit t φ).1 = sphVec t φ := by
  simp [sphUnit, min_eq_right ht.2, max_eq_right ht.1]

private lemma continuous_sphUnit : Continuous (fun p : ℝ × ℝ => sphUnit p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have htc : Continuous (fun p : ℝ × ℝ => max (-1 : ℝ) (min 1 p.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have h1 : Continuous (fun p : ℝ × ℝ =>
      Real.sqrt (1 - (max (-1 : ℝ) (min 1 p.1)) ^ 2)) :=
    (continuous_const.sub (htc.pow 2)).sqrt
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h1.mul (Real.continuous_cos.comp continuous_snd)
  · exact h1.mul (Real.continuous_sin.comp continuous_snd)
  · exact htc

private noncomputable def sphBox : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ ![Set.Ioo (0 : ℝ) 1, Set.Ioo (-1 : ℝ) 1, Set.Ioo (0 : ℝ) (2 * Real.pi)]

private noncomputable def sphChart (p : Fin 3 → ℝ) : R3 :=
  p 0 • sphVec (p 1) (p 2)

private lemma measurableSet_sphBox : MeasurableSet sphBox :=
  MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo

private lemma cos_sin_inj_Ioo {φ₁ φ₂ : ℝ}
    (h1 : φ₁ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) (h2 : φ₂ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi))
    (hc : Real.cos φ₁ = Real.cos φ₂) (hs : Real.sin φ₁ = Real.sin φ₂) : φ₁ = φ₂ := by
  have hexp : Complex.exp ((φ₁ : ℂ) * Complex.I) = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hre : φ₁ = φ₂ + (k : ℝ) * (2 * Real.pi) := by
    have hk' : ((φ₁ : ℝ) : ℂ) * Complex.I =
        (((φ₂ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
      rw [hk]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk')
  have hk0 : k = 0 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have hlt1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [h1.2, h2.1]
    have hlt2 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [h1.1, h2.2]
    have hk_up : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 hpi.le
    have hk_lo : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hlt2 hpi.le
    have h1' : k < 1 := by exact_mod_cast hk_up
    have h2' : -1 < k := by exact_mod_cast hk_lo
    omega
  simp [hk0] at hre; exact hre

private lemma exists_angle_Ioo {x y : ℝ} (hsq : x ^ 2 + y ^ 2 = 1) (hnot : ¬ (y = 0 ∧ 0 ≤ x)) :
    ∃ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), Real.cos φ = x ∧ Real.sin φ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk]
    simpa [sq] using congr_arg Real.sqrt hsq
  let θ := Complex.arg z
  have hcos : Real.cos θ = x := by
    have := Complex.cos_arg (show z ≠ 0 by intro h; simp [h] at hz)
    simpa [z, hz] using this
  have hsin : Real.sin θ = y := by
    have := Complex.sin_arg z
    simpa [z, hz] using this
  have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi z
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg z
  have hθ0 : θ ≠ 0 := by
    intro h0
    rw [h0, Real.cos_zero] at hcos
    rw [h0, Real.sin_zero] at hsin
    exact hnot ⟨hsin.symm, by linarith⟩
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  · refine ⟨θ + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_two_pi]; exact hcos
    · rw [Real.sin_add_two_pi]; exact hsin
  · exact ⟨θ, ⟨hpos, by linarith [Real.pi_pos]⟩, hcos, hsin⟩

private lemma injOn_sphChart : Set.InjOn sphChart sphBox := by
  intro p hp q hq hpq
  have hp0 : p 0 ∈ Set.Ioo (0 : ℝ) 1 := hp 0 trivial
  have hp1 : p 1 ∈ Set.Ioo (-1 : ℝ) 1 := hp 1 trivial
  have hp2 : p 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := hp 2 trivial
  have hq0 : q 0 ∈ Set.Ioo (0 : ℝ) 1 := hq 0 trivial
  have hq1 : q 1 ∈ Set.Ioo (-1 : ℝ) 1 := hq 1 trivial
  have hq2 : q 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := hq 2 trivial
  have hr : p 0 = q 0 := by
    have hn := congr_arg norm hpq
    simp only [sphChart, norm_smul, Real.norm_of_nonneg hp0.1.le, Real.norm_of_nonneg hq0.1.le,
      sphVec_norm ⟨hp1.1.le, hp1.2.le⟩, sphVec_norm ⟨hq1.1.le, hq1.2.le⟩, mul_one] at hn
    exact hn
  have hvec : sphVec (p 1) (p 2) = sphVec (q 1) (q 2) := by
    rw [sphChart, sphChart, hr] at hpq
    exact smul_right_injective R3 hq0.1.ne' hpq
  have ht : p 1 = q 1 := congr_arg (fun v : R3 => v.ofLp 2) hvec
  have hspos : 0 < Real.sqrt (1 - q 1 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hq1.1, hq1.2])
  have hc : Real.cos (p 2) = Real.cos (q 2) := by
    have h0 := congr_arg (fun v : R3 => v.ofLp 0) hvec
    simp only [sphVec, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, ht] at h0
    exact mul_left_cancel₀ hspos.ne' h0
  have hs : Real.sin (p 2) = Real.sin (q 2) := by
    have h1 := congr_arg (fun v : R3 => v.ofLp 1) hvec
    simp only [sphVec, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_one, ht] at h1
    exact mul_left_cancel₀ hspos.ne' h1
  have hφ := cos_sin_inj_Ioo hp2 hq2 hc hs
  ext i; fin_cases i <;> assumption

private lemma image_sphChart_ae :
    (sphChart '' sphBox : Set R3) =ᵐ[volume] puncturedBall := by
  have hsub : sphChart '' sphBox ⊆ puncturedBall := by
    rintro _ ⟨p, hp, rfl⟩
    have hp0 : p 0 ∈ Set.Ioo (0 : ℝ) 1 := hp 0 trivial
    have hp1 : p 1 ∈ Set.Ioo (-1 : ℝ) 1 := hp 1 trivial
    have hn : ‖sphChart p‖ = p 0 := by
      rw [sphChart, norm_smul, Real.norm_of_nonneg hp0.1.le,
        sphVec_norm ⟨hp1.1.le, hp1.2.le⟩, mul_one]
    refine ⟨?_, ?_⟩
    · simp [Metric.mem_ball, hn, hp0.2]
    · intro h0; rw [h0, norm_zero] at hn; linarith [hp0.1]
  let H : Submodule ℝ R3 :=
    { carrier := {x : R3 | x.ofLp 1 = 0}
      add_mem' := fun {a b} ha hb => by
        change (a + b).ofLp 1 = 0
        have ha' : a.ofLp 1 = 0 := ha
        have hb' : b.ofLp 1 = 0 := hb
        simp [ha', hb']
      zero_mem' := rfl
      smul_mem' := fun c a ha => by
        change (c • a).ofLp 1 = 0
        have ha' : a.ofLp 1 = 0 := ha
        simp [ha'] }
  have hHne : H ≠ ⊤ := by
    intro htop
    have : mkR3 0 1 0 ∈ H := htop ▸ Submodule.mem_top
    change (1 : ℝ) = 0 at this; norm_num at this
  have hH0 : volume (H : Set R3) = 0 := Measure.addHaar_submodule volume H hHne
  have hdiff : puncturedBall \ (sphChart '' sphBox) ⊆ (H : Set R3) := by
    intro x ⟨hx, hnot⟩
    change x.ofLp 1 = 0
    by_contra hx1
    let r := ‖x‖
    have hr0 : 0 < r := norm_pos_iff.mpr hx.2
    have hr1 : r < 1 := by simpa [Metric.mem_ball] using hx.1
    let t := x.ofLp 2 / r
    have hsum : (x.ofLp 0 / r) ^ 2 + (x.ofLp 1 / r) ^ 2 + t ^ 2 = 1 := by
      dsimp only [t]
      field_simp [hr0.ne']
      exact r3_norm_sq x
    have hxy_pos : 0 < (x.ofLp 0 / r) ^ 2 + (x.ofLp 1 / r) ^ 2 := by
      have : 0 < (x.ofLp 1 / r) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hx1 hr0.ne')
      linarith [sq_nonneg (x.ofLp 0 / r)]
    have ht1 : t ∈ Set.Ioo (-1 : ℝ) 1 := by
      have : t ^ 2 < 1 := by linarith
      exact ⟨by nlinarith, by nlinarith⟩
    let s := Real.sqrt (1 - t ^ 2)
    have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hunit : (x.ofLp 0 / (r * s)) ^ 2 + (x.ofLp 1 / (r * s)) ^ 2 = 1 := by
      have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
      field_simp [hr0.ne', hs.ne']
      rw [hs2]
      have h3 := r3_norm_sq x
      have ht2 : 1 - t ^ 2 = (r ^ 2 - x.ofLp 2 ^ 2) / r ^ 2 := by
        dsimp [t]; field_simp [hr0.ne']
      rw [ht2]; field_simp [hr0.ne']; linarith
    have hy_ne : x.ofLp 1 / (r * s) ≠ 0 := div_ne_zero hx1 (mul_pos hr0 hs).ne'
    obtain ⟨φ, hφ, hcos, hsin⟩ := exists_angle_Ioo hunit (fun h => hy_ne h.1)
    apply hnot
    refine ⟨![r, t, φ], ?_, ?_⟩
    · intro i _; fin_cases i
      · exact ⟨hr0, hr1⟩
      · exact ht1
      · exact hφ
    · ext i
      simp only [sphChart, sphVec, mkR3, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      fin_cases i
      · change r * (s * Real.cos φ) = x.ofLp 0
        rw [hcos]; field_simp [hr0.ne', hs.ne']
      · change r * (s * Real.sin φ) = x.ofLp 1
        rw [hsin]; field_simp [hr0.ne', hs.ne']
      · change r * t = x.ofLp 2
        dsimp [t]; field_simp [hr0.ne']
  have hnull : volume (puncturedBall \ (sphChart '' sphBox)) = 0 :=
    measure_mono_null hdiff hH0
  exact Filter.EventuallyLE.antisymm (hsub.eventuallyLE)
    (ae_le_set.mpr hnull)

private noncomputable def sphDeriv (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  let r := p 0
  let t := p 1
  let φ := p 2
  let s := Real.sqrt (1 - t ^ 2)
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![s * Real.cos φ, r * (-t / s) * Real.cos φ, -r * s * Real.sin φ;
       s * Real.sin φ, r * (-t / s) * Real.sin φ, r * s * Real.cos φ;
       t, r, 0]
  Matrix.toLin' M |>.toContinuousLinearMap

private lemma hasFDerivAt_sphChart {p : Fin 3 → ℝ} (hp : p ∈ sphBox) :
    HasFDerivAt (fun q : Fin 3 → ℝ => (sphChart q).ofLp) (sphDeriv p) p ∧
    |(sphDeriv p).det| = p 0 ^ 2 := by
  have hp0 : p 0 ∈ Set.Ioo (0 : ℝ) 1 := hp 0 trivial
  have hp1 : p 1 ∈ Set.Ioo (-1 : ℝ) 1 := hp 1 trivial
  have h1mt : 0 < 1 - p 1 ^ 2 := by nlinarith [hp1.1, hp1.2]
  have hs : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.mpr h1mt
  let e0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  let e1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
  let e2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
  have hpr0 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0) e0 p := hasFDerivAt_apply 0 p
  have hpr1 : HasFDerivAt (fun q : Fin 3 → ℝ => q 1) e1 p := hasFDerivAt_apply 1 p
  have hpr2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2) e2 p := hasFDerivAt_apply 2 p
  have hsqrt1 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      (-p 1 / Real.sqrt (1 - p 1 ^ 2)) (p 1) := by
    have hq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * p 1) (p 1) := by
      exact ((hasDerivAt_const (p 1) (1 : ℝ)).sub ((hasDerivAt_id' (p 1)).pow 2)).congr_deriv (by ring)
    refine (hq.sqrt h1mt.ne').congr_deriv ?_
    field_simp [hs.ne']
  have hsqrt : HasFDerivAt (fun q : Fin 3 → ℝ => Real.sqrt (1 - q 1 ^ 2))
      ((-p 1 / Real.sqrt (1 - p 1 ^ 2)) • e1) p := by
    change HasFDerivAt ((fun t : ℝ => Real.sqrt (1 - t ^ 2)) ∘ fun q : Fin 3 → ℝ => q 1) _ p
    exact hsqrt1.comp_hasFDerivAt p hpr1
  have hcos : HasFDerivAt (fun q : Fin 3 → ℝ => Real.cos (q 2))
      ((-Real.sin (p 2)) • e2) p := by
    change HasFDerivAt (Real.cos ∘ fun q : Fin 3 → ℝ => q 2) _ p
    exact (Real.hasDerivAt_cos (p 2)).comp_hasFDerivAt p hpr2
  have hsin : HasFDerivAt (fun q : Fin 3 → ℝ => Real.sin (q 2))
      (Real.cos (p 2) • e2) p := by
    change HasFDerivAt (Real.sin ∘ fun q : Fin 3 → ℝ => q 2) _ p
    exact (Real.hasDerivAt_sin (p 2)).comp_hasFDerivAt p hpr2
  have hf0 : HasFDerivAt
      (fun q : Fin 3 → ℝ => q 0 * (Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2)))
      ((ContinuousLinearMap.proj (0 : Fin 3)).comp (sphDeriv p)) p :=
    (hpr0.mul (hsqrt.mul hcos)).congr_fderiv (by
      ext v; simp [sphDeriv, e0, e1, e2, dotProduct, Fin.sum_univ_three]; ring)
  have hf1 : HasFDerivAt
      (fun q : Fin 3 → ℝ => q 0 * (Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2)))
      ((ContinuousLinearMap.proj (1 : Fin 3)).comp (sphDeriv p)) p :=
    (hpr0.mul (hsqrt.mul hsin)).congr_fderiv (by
      ext v; simp [sphDeriv, e0, e1, e2, dotProduct, Fin.sum_univ_three]; ring)
  have hf2 : HasFDerivAt
      (fun q : Fin 3 → ℝ => q 0 * q 1)
      ((ContinuousLinearMap.proj (2 : Fin 3)).comp (sphDeriv p)) p :=
    (hpr0.mul hpr1).congr_fderiv (by
      ext v; simp [sphDeriv, e0, e1, dotProduct, Fin.sum_univ_three]; ring)
  refine ⟨?_, ?_⟩
  · have hpi : HasFDerivAt (fun q : Fin 3 → ℝ => (sphChart q).ofLp)
        (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i).comp (sphDeriv p)) p :=
      hasFDerivAt_pi.mpr fun i => by
        fin_cases i
        · exact hf0
        · exact hf1
        · exact hf2
    exact hpi.congr_fderiv (by ext v i; rfl)
  · set r := p 0; set t := p 1; set φ := p 2; set s := Real.sqrt (1 - t ^ 2)
    have hdet : (sphDeriv p).det = -r ^ 2 := by
      let M : Matrix (Fin 3) (Fin 3) ℝ :=
        !![s * Real.cos φ, r * (-t / s) * Real.cos φ, -r * s * Real.sin φ;
           s * Real.sin φ, r * (-t / s) * Real.sin φ, r * s * Real.cos φ;
           t, r, 0]
      change LinearMap.det (Matrix.toLin' M) = -r ^ 2
      rw [LinearMap.det_toLin']
      have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt.le
      have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hM : M.det =
          (s * Real.cos φ) * (r * (-t / s) * Real.sin φ) * 0 -
            (s * Real.cos φ) * (r * s * Real.cos φ) * r -
            (r * (-t / s) * Real.cos φ) * (s * Real.sin φ) * 0 +
            (r * (-t / s) * Real.cos φ) * (r * s * Real.cos φ) * t +
            (-r * s * Real.sin φ) * (s * Real.sin φ) * r -
            (-r * s * Real.sin φ) * (r * (-t / s) * Real.sin φ) * t := by
        rw [Matrix.det_fin_three]; rfl
      rw [hM]
      have hsimp : (s * Real.cos φ) * (r * (-t / s) * Real.sin φ) * 0 -
            (s * Real.cos φ) * (r * s * Real.cos φ) * r -
            (r * (-t / s) * Real.cos φ) * (s * Real.sin φ) * 0 +
            (r * (-t / s) * Real.cos φ) * (r * s * Real.cos φ) * t +
            (-r * s * Real.sin φ) * (s * Real.sin φ) * r -
            (-r * s * Real.sin φ) * (r * (-t / s) * Real.sin φ) * t =
          -r ^ 2 * (s ^ 2 + t ^ 2 * (s / s)) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      rw [hsimp, div_self hs.ne', mul_one, hs2, hcs]; ring
    rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg _)]

private lemma lintegral_puncturedBall (g : R3 → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in puncturedBall, g x ∂volume =
      ∫⁻ p in sphBox, ENNReal.ofReal (p 0 ^ 2) * g (sphChart p) ∂volume := by
  rw [setLIntegral_congr image_sphChart_ae.symm]
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p => (sphChart p).ofLp
  have himg : (sphChart '' sphBox : Set R3) =
      (WithLp.ofLp (p := 2)) ⁻¹' (f '' sphBox) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, hpx⟩
      refine ⟨p, hp, ?_⟩
      ext i; exact congr_fun hpx i
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hinj : Set.InjOn f sphBox := fun a ha b hb hab =>
    injOn_sphChart ha hb (by ext i; exact congr_fun hab i)
  have hmeas_img : MeasurableSet (f '' sphBox) :=
    measurable_image_of_fderivWithin measurableSet_sphBox
      (fun p hp => (hasFDerivAt_sphChart hp).1.hasFDerivWithinAt) hinj
  let g' : (Fin 3 → ℝ) → ℝ≥0∞ := fun y => g (WithLp.toLp 2 y)
  have hg' : Measurable g' := hg.comp (PiLp.continuous_toLp 2 _).measurable
  have htr : ∫⁻ x in sphChart '' sphBox, g x ∂volume =
      ∫⁻ y in f '' sphBox, g' y ∂volume := by
    rw [himg, ← lintegral_indicator (hmp.measurable hmeas_img),
      ← lintegral_indicator hmeas_img]
    have hcomp : (f '' sphBox).indicator g' ∘ (@WithLp.ofLp 2 (Fin 3 → ℝ)) =
        ((@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' (f '' sphBox)).indicator g := by
      ext x; by_cases hx : x.ofLp ∈ f '' sphBox <;> simp [g', hx]
    rw [← hcomp]
    exact hmp.lintegral_comp (hg'.indicator hmeas_img)
  rw [htr]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_sphBox
    (fun p hp => (hasFDerivAt_sphChart hp).1.hasFDerivWithinAt) hinj g']
  refine setLIntegral_congr_fun measurableSet_sphBox fun p hp => ?_
  rw [(hasFDerivAt_sphChart hp).2]

private lemma lintegral_sphBox_prod (F : (Fin 3 → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p in sphBox, F p ∂volume =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ∫⁻ t in Set.Ioo (-1 : ℝ) 1,
          ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), F ![r, t, φ] ∂volume ∂volume ∂volume := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  let e3 := MeasurableEquiv.funUnique (Fin 1) ℝ
  let E : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    e1.trans (MeasurableEquiv.refl ℝ |>.prodCongr
      (e2.trans (MeasurableEquiv.refl ℝ |>.prodCongr e3)))
  have hmp : MeasurePreserving E volume volume := by
    have h1 : MeasurePreserving e1 volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 : MeasurePreserving e2 volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have h3 : MeasurePreserving e3 volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    exact h1.trans ((MeasurePreserving.id volume).prod (h2.trans
      ((MeasurePreserving.id volume).prod h3)))
  let B : Set (ℝ × (ℝ × ℝ)) :=
    Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))
  have hB : MeasurableSet B :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hEp : ∀ p : Fin 3 → ℝ, E p = (p 0, (p 1, p 2)) := fun _ => rfl
  have hpre : E ⁻¹' B = sphBox := by
    ext p
    rw [Set.mem_preimage, hEp]
    simp only [sphBox, B, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  have hinv : ∀ q : ℝ × (ℝ × ℝ), E.symm q = ![q.1, q.2.1, q.2.2] := fun q => by
    ext i; fin_cases i <;> rfl
  rw [← hpre, ← lintegral_indicator (hmp.measurable hB)]
  have hrew : (E ⁻¹' B).indicator F = fun p => B.indicator (F ∘ E.symm) (E p) := by
    ext p; by_cases hp : E p ∈ B <;> simp [hp]
  rw [hrew, hmp.lintegral_comp ((hF.comp E.symm.measurable).indicator hB),
    lintegral_indicator hB]
  change ∫⁻ q in Set.Ioo (0 : ℝ) 1 ×ˢ (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)),
      F (E.symm q) ∂(volume.prod (volume.prod volume)) = _
  rw [← Measure.prod_restrict,
    lintegral_prod (fun q => F (E.symm q)) (hF.comp E.symm.measurable).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  rw [← Measure.prod_restrict,
    lintegral_prod (fun q => F (E.symm (r, q)))
      ((hF.comp E.symm.measurable).comp (measurable_const.prodMk measurable_id)).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  simp [hinv]

private lemma lintegral_r_sq :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂volume = ENNReal.ofReal (1 / 3) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ 2) (Set.Ioo 0 1) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun r => sq_nonneg r),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hd : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (r ^ 2) r := fun r => by
    exact (((hasDerivAt_id' r).pow 3).div_const 3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private lemma volume_unitBall_eq :
    volume unitBall = ENNReal.ofReal (4 * Real.pi / 3) := by
  have h1 : volume unitBall = volume puncturedBall := by
    dsimp [unitBall, puncturedBall]
    rw [measure_sdiff_null (measure_singleton (0 : R3)), EuclideanSpace.volume_closedBall,
      EuclideanSpace.volume_ball]
  rw [h1, ← setLIntegral_one, lintegral_puncturedBall _ measurable_const]
  simp only [mul_one]
  rw [lintegral_sphBox_prod (fun p => ENNReal.ofReal (p 0 ^ 2)) (by fun_prop)]
  simp only [Matrix.cons_val_zero, setLIntegral_const, Real.volume_Ioo]
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have h11 : (1 : ℝ) - -1 = 2 := by norm_num
  rw [sub_zero, h11]
  have hconst : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal 2 ∂volume =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂volume) *
        (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal 2) := by
    simp_rw [mul_assoc]
    exact lintegral_mul_const _ (by fun_prop)
  rw [hconst, lintegral_r_sq, ← ENNReal.ofReal_mul h2pi,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  congr 1; ring

private lemma measurable_slice_ioo {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∀ t : ℝ, Measurable (fun φ : ℝ => F (t, φ))) ∧
    Measurable (fun t : ℝ => ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), F (t, φ) ∂volume) :=
  ⟨fun _ => hF.comp (measurable_const.prodMk measurable_id), hF.lintegral_prod_right'⟩

private lemma measurable_sphUnit_slice (g : UnitSphere → ℝ≥0∞) (hg : Measurable g) :
    (∀ t : ℝ, Measurable (fun φ : ℝ => g (sphUnit t φ))) ∧
    Measurable (fun t : ℝ =>
      ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (sphUnit t φ) ∂volume) :=
  measurable_slice_ioo (F := fun p : ℝ × ℝ => g (sphUnit p.1 p.2))
    (Measurable.comp (g := g) (f := fun p : ℝ × ℝ => sphUnit p.1 p.2)
      hg continuous_sphUnit.measurable)

private lemma lintegral_sphereMeas (g : UnitSphere → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ u, g u ∂sphereMeas =
      ∫⁻ t in Set.Ioo (-1 : ℝ) 1,
        ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (sphUnit t φ) ∂volume ∂volume := by
  dsimp only [sphereMeas]
  rw [lintegral_smul_measure, lintegral_map hg measurable_projSphere,
    lintegral_puncturedBall (fun x => g (projSphere x)) (hg.comp measurable_projSphere),
    lintegral_sphBox_prod (fun p => ENNReal.ofReal (p 0 ^ 2) * g (projSphere (sphChart p)))
      ((by fun_prop : Measurable fun p : Fin 3 → ℝ =>
        ENNReal.ofReal (p 0 ^ 2)).mul (hg.comp (measurable_projSphere.comp
        (by
          have hsc : Continuous sphChart := by
            refine (continuous_apply 0).smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
            fin_cases i
            · exact ((continuous_const.sub ((continuous_apply 1).pow 2)).sqrt).mul
                (Real.continuous_cos.comp (continuous_apply 2))
            · exact ((continuous_const.sub ((continuous_apply 1).pow 2)).sqrt).mul
                (Real.continuous_sin.comp (continuous_apply 2))
            · exact continuous_apply 1
          exact hsc.measurable))))]
  have hproj : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      ∀ φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi),
      projSphere (sphChart ![r, t, φ]) = sphUnit t φ := by
    intro r hr t ht φ _
    have hn : ‖sphChart ![r, t, φ]‖ = r := by
      simp [sphChart, norm_smul, abs_of_pos hr.1, sphVec_norm ⟨ht.1.le, ht.2.le⟩]
    have hne : sphChart ![r, t, φ] ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn; linarith [hr.1]
    have hps : (projSphere (sphChart ![r, t, φ])).1 =
        ‖sphChart ![r, t, φ]‖⁻¹ • sphChart ![r, t, φ] := by
      unfold projSphere; rw [dif_neg hne]
    apply Subtype.ext
    rw [hps, hn, sphUnit_val ⟨ht.1.le, ht.2.le⟩]
    exact inv_smul_smul₀ hr.1.ne' (sphVec t φ)
  let I : ℝ≥0∞ := ∫⁻ t in Set.Ioo (-1 : ℝ) 1,
    ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (sphUnit t φ) ∂volume ∂volume
  have hinner : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ∫⁻ t in Set.Ioo (-1 : ℝ) 1,
        ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((![r, t, φ] : Fin 3 → ℝ) 0 ^ 2) *
            g (projSphere (sphChart ![r, t, φ])) ∂volume ∂volume ∂volume =
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) ∂volume) * I := by
    have hcongr : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (∫⁻ t in Set.Ioo (-1 : ℝ) 1,
          ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal ((![r, t, φ] : Fin 3 → ℝ) 0 ^ 2) *
              g (projSphere (sphChart ![r, t, φ])) ∂volume ∂volume) =
        ENNReal.ofReal (r ^ 2) * I := by
      intro r hr
      obtain ⟨hm1, hm2⟩ := measurable_sphUnit_slice g hg
      have hstep : (∫⁻ t in Set.Ioo (-1 : ℝ) 1,
          ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal ((![r, t, φ] : Fin 3 → ℝ) 0 ^ 2) *
              g (projSphere (sphChart ![r, t, φ])) ∂volume ∂volume) =
          ∫⁻ t in Set.Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (r ^ 2) *
              (∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), g (sphUnit t φ) ∂volume) ∂volume := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hstep2 : (∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal ((![r, t, φ] : Fin 3 → ℝ) 0 ^ 2) *
              g (projSphere (sphChart ![r, t, φ])) ∂volume) =
            ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (r ^ 2) * g (sphUnit t φ) ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => by
            rw [show (![r, t, φ] : Fin 3 → ℝ) 0 = r from rfl, hproj r hr t ht φ hφ]
        exact hstep2.trans (lintegral_const_mul (ENNReal.ofReal (r ^ 2)) (hm1 t))
      exact hstep.trans (lintegral_const_mul (ENNReal.ofReal (r ^ 2)) hm2)
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_mul_const _ (by fun_prop)]
  rw [hinner, lintegral_r_sq, smul_eq_mul, ← mul_assoc]
  have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal (1 / 3) = 1 := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [h3, one_mul]

private lemma sphereMeas_univ : sphereMeas Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [← lintegral_one, lintegral_sphereMeas _ measurable_const]
  simp only [setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero,
    show (1 : ℝ) - -1 = 2 by norm_num, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  congr 1; ring

private lemma isFiniteMeasure_sphereMeas : IsFiniteMeasure sphereMeas :=
  ⟨by rw [sphereMeas_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_sphereMeas {g : UnitSphere → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂sphereMeas =
      ∫ t in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), g (sphUnit t φ) := by
  let _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas
  have _ : Nonempty UnitSphere := ⟨northPole⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u : UnitSphere, |g u| ≤ M := by
    have hcomp : IsCompact (Set.univ : Set UnitSphere) := isCompact_univ
    obtain ⟨u₀, _, hu₀⟩ := hcomp.exists_isMaxOn Set.univ_nonempty hg.norm.continuousOn
    exact ⟨‖g u₀‖, fun u => hu₀ (Set.mem_univ u)⟩
  have hM0 : 0 ≤ M := (abs_nonneg (g northPole)).trans (hM northPole)
  let gp : UnitSphere → ℝ := fun u => max (g u) 0
  let gn : UnitSphere → ℝ := fun u => max (-g u) 0
  have hnonneg : ∀ h : UnitSphere → ℝ, Continuous h → (∀ u, 0 ≤ h u) →
      ∫ u, h u ∂sphereMeas =
        ∫ t in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), h (sphUnit t φ) := by
    intro h hhc hh0
    have hint_u : Integrable h sphereMeas := hhc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace h)
    have hl := lintegral_sphereMeas (fun u => ENNReal.ofReal (h u))
      (ENNReal.measurable_ofReal.comp hhc.measurable)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall hh0)] at hl
    have hc2 : Continuous (fun p : ℝ × ℝ => h (sphUnit p.1 p.2)) := hhc.comp continuous_sphUnit
    have hinner : ∀ t : ℝ,
        ∫⁻ φ in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (h (sphUnit t φ)) ∂volume =
          ENNReal.ofReal (∫ φ in (0 : ℝ)..(2 * Real.pi), h (sphUnit t φ)) := fun t => by
      have hct : Continuous (fun φ : ℝ => h (sphUnit t φ)) :=
        hc2.comp (continuous_const.prodMk continuous_id)
      rw [← ofReal_integral_eq_lintegral_ofReal (hct.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        (Eventually.of_forall fun φ => hh0 _),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity)]
    simp_rw [hinner] at hl
    have hct_int : Continuous (fun t : ℝ =>
        ∫ φ in (0 : ℝ)..(2 * Real.pi), h (sphUnit t φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun t φ => h (sphUnit t φ)) hc2 0 (2 * Real.pi)
    have hnn_int : ∀ t : ℝ, 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), h (sphUnit t φ) := fun t =>
      intervalIntegral.integral_nonneg (by positivity) fun φ _ => hh0 _
    rw [← ofReal_integral_eq_lintegral_ofReal (hct_int.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (Eventually.of_forall hnn_int),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hl
    have hlhs_nn : 0 ≤ ∫ u, h u ∂sphereMeas := integral_nonneg hh0
    have hrhs_nn : 0 ≤ ∫ t in (-1 : ℝ)..1,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), h (sphUnit t φ) :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => hnn_int t
    simpa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] using
      congr_arg ENNReal.toReal hl
  have hgp : Continuous gp := hg.max continuous_const
  have hgn : Continuous gn := hg.neg.max continuous_const
  have hsplit : ∀ u, g u = gp u - gn u := fun u => by
    simp only [gp, gn]
    rcases le_total 0 (g u) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hint_p : Integrable gp sphereMeas :=
    hgp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace gp)
  have hint_n : Integrable gn sphereMeas :=
    hgn.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace gn)
  calc ∫ u, g u ∂sphereMeas
      = (∫ u, gp u ∂sphereMeas) - ∫ u, gn u ∂sphereMeas := by
          rw [← integral_sub hint_p hint_n]
          exact integral_congr_ae (Eventually.of_forall hsplit)
    _ = (∫ t in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), gp (sphUnit t φ)) -
          ∫ t in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), gn (sphUnit t φ) := by
          rw [hnonneg gp hgp (fun _ => le_max_right _ _),
            hnonneg gn hgn (fun _ => le_max_right _ _)]
    _ = ∫ t in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), g (sphUnit t φ) := by
          have hcp : Continuous (fun t : ℝ =>
              ∫ φ in (0 : ℝ)..(2 * Real.pi), gp (sphUnit t φ)) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun t φ => gp (sphUnit t φ)) (hgp.comp continuous_sphUnit) 0 (2 * Real.pi)
          have hcn : Continuous (fun t : ℝ =>
              ∫ φ in (0 : ℝ)..(2 * Real.pi), gn (sphUnit t φ)) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun t φ => gn (sphUnit t φ)) (hgn.comp continuous_sphUnit) 0 (2 * Real.pi)
          rw [← intervalIntegral.integral_sub (hcp.intervalIntegrable _ _)
            (hcn.intervalIntegrable _ _)]
          refine intervalIntegral.integral_congr fun t _ => ?_
          have hgpt : Continuous (fun φ : ℝ => gp (sphUnit t φ)) :=
            hgp.comp (continuous_sphUnit.comp (continuous_const.prodMk continuous_id))
          have hgnt : Continuous (fun φ : ℝ => gn (sphUnit t φ)) :=
            hgn.comp (continuous_sphUnit.comp (continuous_const.prodMk continuous_id))
          rw [← intervalIntegral.integral_sub (hgpt.intervalIntegrable _ _) (hgnt.intervalIntegrable _ _)]
          exact intervalIntegral.integral_congr fun φ _ => (hsplit _).symm

private lemma integral_cos_pow_odd (m : ℕ) (x y : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (x * Real.cos φ + y * Real.sin φ) ^ (2 * m + 1) = 0 := by
  let f : ℝ → ℝ := fun φ => (x * Real.cos φ + y * Real.sin φ) ^ (2 * m + 1)
  have hneg : ∀ φ : ℝ, f (φ + Real.pi) = -f φ := fun φ => by
    dsimp only [f]
    rw [Real.cos_add_pi, Real.sin_add_pi,
      show x * -Real.cos φ + y * -Real.sin φ = -(x * Real.cos φ + y * Real.sin φ) by ring,
      Odd.neg_pow ⟨m, rfl⟩]
  have hfc : Continuous f := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hfc.intervalIntegrable (μ := volume) 0 Real.pi)
    (hfc.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))).symm
  rw [show (2 : ℝ) * Real.pi = Real.pi + Real.pi by ring] at hsplit ⊢
  have h2 : (∫ φ in Real.pi..(Real.pi + Real.pi), f φ) = -∫ φ in (0 : ℝ)..Real.pi, f φ := by
    have hcomp := intervalIntegral.integral_comp_add_right f Real.pi (a := 0) (b := Real.pi)
    rw [zero_add] at hcomp
    rw [← hcomp]
    simp_rw [hneg]
    exact intervalIntegral.integral_neg
  change ∫ φ in (0 : ℝ)..(Real.pi + Real.pi), f φ = 0
  rw [hsplit, h2, add_neg_cancel]

private lemma azimuth_avg_poly (v : UnitSphere) (n : ℕ) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ n ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (2 * Real.pi)⁻¹ *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (legP n).eval (@inner ℝ R3 _ v.1 (sphUnit t φ).1)) = Q.eval t) ∧
      Q.eval 1 = (legP n).eval (v.1.ofLp 2) := by
  have hpow : ∀ d : ℕ, ∃ Qd : Polynomial ℝ, Qd.natDegree ≤ d ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (2 * Real.pi)⁻¹ *
          (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (@inner ℝ R3 _ v.1 (sphUnit t φ).1) ^ d) = Qd.eval t := by
    intro d
    let vx := v.1.ofLp 0; let vy := v.1.ofLp 1; let vz := v.1.ofLp 2
    let Ij : ℕ → ℝ := fun j =>
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (vx * Real.cos φ + vy * Real.sin φ) ^ j
    let Qd : Polynomial ℝ := ∑ j ∈ Finset.range (d + 1),
      if Even j then
        Polynomial.C ((d.choose j : ℝ) * vz ^ (d - j) * Ij j) *
          (1 - Polynomial.X ^ 2) ^ (j / 2) * Polynomial.X ^ (d - j)
      else 0
    refine ⟨Qd, ?_, ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      by_cases he : Even j
      · simp only [if_pos he]
        obtain ⟨m, rfl⟩ := he
        have hm : (m + m) / 2 = m := by omega
        rw [hm, mul_assoc]
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        have h1 : ((1 - Polynomial.X ^ 2 : Polynomial ℝ) ^ m).natDegree ≤ m * 2 := by
          refine (Polynomial.natDegree_pow_le).trans ?_
          have h1x : (1 - Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            rw [Polynomial.natDegree_X_pow]
          exact Nat.mul_le_mul_left m h1x
        rw [Polynomial.natDegree_X_pow]
        omega
      · simp [if_neg he]
    · intro t ht
      have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hinner : ∀ φ : ℝ, @inner ℝ R3 _ v.1 (sphUnit t φ).1 =
          Real.sqrt (1 - t ^ 2) * (vx * Real.cos φ + vy * Real.sin φ) + vz * t := fun φ => by
        rw [sphUnit_val ht, r3_inner_eq]
        simp only [sphVec, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, vx, vy, vz]
        ring
      have hexp : (fun φ : ℝ => (@inner ℝ R3 _ v.1 (sphUnit t φ).1) ^ d) =
          fun φ : ℝ => ∑ j ∈ Finset.range (d + 1),
            ((d.choose j : ℝ) * vz ^ (d - j) * Real.sqrt (1 - t ^ 2) ^ j * t ^ (d - j)) *
              (vx * Real.cos φ + vy * Real.sin φ) ^ j := by
        ext φ
        rw [hinner, add_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, mul_pow]; ring
      rw [hexp, intervalIntegral.integral_finsetSum
        (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _),
        Finset.mul_sum]
      simp only [Qd, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [intervalIntegral.integral_const_mul]
      by_cases he : Even j
      · simp only [if_pos he, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
        obtain ⟨m, rfl⟩ := he
        have hm : (m + m) / 2 = m := by omega
        have hsp : Real.sqrt (1 - t ^ 2) ^ (m + m) = (1 - t ^ 2) ^ m := by
          rw [show m + m = 2 * m by ring, pow_mul, Real.sq_sqrt h1mt]
        rw [hm, hsp]; dsimp [Ij]; ring
      · simp only [if_neg he, Polynomial.eval_zero]
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp he
        rw [integral_cos_pow_odd m vx vy, mul_zero, mul_zero]
  choose Qd hQd_deg hQd_eq using hpow
  let P := legP n
  let Q : Polynomial ℝ := ∑ d ∈ Finset.range (n + 1), Polynomial.C (P.coeff d) * Qd d
  have hP_eval : ∀ x : ℝ, P.eval x = ∑ d ∈ Finset.range (n + 1), P.coeff d * x ^ d := fun x => by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (legP_natDegree_le n))]
  have hQ_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (2 * Real.pi)⁻¹ *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), P.eval (@inner ℝ R3 _ v.1 (sphUnit t φ).1)) =
      Q.eval t := fun t ht => by
    simp_rw [hP_eval]
    have hcs : Continuous (fun φ : ℝ => @inner ℝ R3 _ v.1 (sphUnit t φ).1) :=
      continuous_const.inner
        (continuous_subtype_val.comp (continuous_sphUnit.comp (continuous_const.prodMk continuous_id)))
    rw [intervalIntegral.integral_finsetSum
      (f := fun d φ => P.coeff d * (@inner ℝ R3 _ v.1 (sphUnit t φ).1) ^ d)
      (fun d _ => (continuous_const.mul (hcs.pow d)).intervalIntegrable _ _), Finset.mul_sum]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [intervalIntegral.integral_const_mul, ← hQd_eq d t ht]; ring
  refine ⟨Q, ?_, hQ_eq, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((hQd_deg d).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hd)))
  · rw [← hQ_eq 1 ⟨by norm_num, by norm_num⟩]
    have h1 : ∀ φ : ℝ, @inner ℝ R3 _ v.1 (sphUnit 1 φ).1 = v.1.ofLp 2 := fun φ => by
      rw [sphUnit_val ⟨by norm_num, by norm_num⟩, r3_inner_eq]
      simp [sphVec, mkR3]
    simp_rw [h1]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_mul]

private lemma exists_so3_to_northPole (v : UnitSphere) :
    ∃ R : SO3, applyRot R v.1 = northPole.1 := by
  let x := v.1.ofLp 0; let y := v.1.ofLp 1; let z := v.1.ofLp 2
  have hv : x ^ 2 + y ^ 2 + z ^ 2 = 1 := unitSphere_sum_sq v
  let ρ := Real.sqrt (x ^ 2 + y ^ 2)
  have hρ2 : ρ ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  let c : ℝ := if ρ = 0 then 1 else x / ρ
  let s : ℝ := if ρ = 0 then 0 else y / ρ
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    by_cases h0 : ρ = 0
    · simp [c, s, h0]
    · simp only [c, s, if_neg h0]; field_simp [h0]; linarith
  have hcx : c * x + s * y = ρ := by
    by_cases h0 : ρ = 0
    · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      simp [c, s, h0, hx0, hy0]
    · simp only [c, s, if_neg h0]; field_simp [h0]; linarith
  have hsx : -s * x + c * y = 0 := by
    by_cases h0 : ρ = 0
    · have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      simp [c, s, h0, hx0, hy0]
    · simp only [c, s, if_neg h0]; field_simp [h0]; ring
  let R1 : Matrix (Fin 3) (Fin 3) ℝ := !![c, s, 0; -s, c, 0; 0, 0, 1]
  have hR1 : IsSO3 R1 := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [R1, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · simp [R1, Matrix.det_fin_three]; linarith
  let R2 : Matrix (Fin 3) (Fin 3) ℝ := !![z, 0, -ρ; 0, 1, 0; ρ, 0, z]
  have hR2 : IsSO3 R2 := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [R2, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
    · simp [R2, Matrix.det_fin_three]; linarith
  refine ⟨⟨R2 * R1, isSO3_mul hR2 hR1⟩, ?_⟩
  ext i
  simp only [applyRot, northPole, mkR3, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec]
  have h1v : Matrix.mulVec R1 v.1.ofLp = ![ρ, 0, z] := by
    ext j; fin_cases j
    · simp [R1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith [hcx]
    · simp [R1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; linarith [hsx]
    · simp [R1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, z]
  rw [h1v]
  fin_cases i <;> simp [R2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ring
  · linarith

private lemma funk_hecke_unit (v : UnitSphere) (n m : ℕ) :
    ∫ u : UnitSphere,
      (legP n).eval (@inner ℝ R3 _ v.1 u.1) * (legP m).eval (u.1.ofLp 2) ∂sphereMeas =
    if n = m then (4 * Real.pi / (2 * (n : ℝ) + 1)) * (legP n).eval (v.1.ofLp 2) else 0 := by
  obtain ⟨Q, hQdeg, hQeq, hQ1⟩ := azimuth_avg_poly v n
  have hred : ∀ k : ℕ,
      ∫ u : UnitSphere,
        (legP n).eval (@inner ℝ R3 _ v.1 u.1) * (legP k).eval (u.1.ofLp 2) ∂sphereMeas =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, Q.eval t * (legP k).eval t := fun k => by
    have hc : Continuous (fun u : UnitSphere =>
        (legP n).eval (@inner ℝ R3 _ v.1 u.1) * (legP k).eval (u.1.ofLp 2)) :=
      ((legP n).continuous.comp (continuous_const.inner continuous_subtype_val)).mul
        ((legP k).continuous.comp (((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val))
    rw [integral_sphereMeas hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
    have hz : ∀ φ : ℝ, (sphUnit t φ).1.ofLp 2 = t := fun φ => by
      rw [sphUnit_val ht']; rfl
    simp_rw [hz, intervalIntegral.integral_mul_const, ← hQeq t ht']
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2pi]
  have horth : ∀ k < n, ∫ t in (-1 : ℝ)..1, Q.eval t * (legP k).eval t = 0 := fun k hk => by
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    suffices h : ∫ u : UnitSphere,
        (legP n).eval (@inner ℝ R3 _ v.1 u.1) * (legP k).eval (u.1.ofLp 2) ∂sphereMeas = 0 by
      rw [hred k] at h; exact (mul_eq_zero.mp h).resolve_left h2pi
    obtain ⟨R, hRv⟩ := exists_so3_to_northPole v
    let w : UnitSphere := rotSphere R northPole
    let F : UnitSphere → ℝ := fun u =>
      (legP n).eval (u.1.ofLp 2) * (legP k).eval (@inner ℝ R3 _ w.1 u.1)
    have hFc : Continuous F :=
      ((legP n).continuous.comp (((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)).mul
        ((legP k).continuous.comp (continuous_const.inner continuous_subtype_val))
    have hcomp : ∀ u : UnitSphere,
        (legP n).eval (@inner ℝ R3 _ v.1 u.1) * (legP k).eval (u.1.ofLp 2) =
        F (rotSphere R u) := fun u => by
      dsimp only [F, w, rotSphere]
      have h1 : @inner ℝ R3 _ v.1 u.1 = (applyRot R u.1).ofLp 2 := by
        rw [← applyRot_inner R v.1 u.1, hRv, r3_inner_eq]
        simp [northPole, mkR3]
      have h2 : u.1.ofLp 2 = @inner ℝ R3 _ (applyRot R northPole.1) (applyRot R u.1) := by
        rw [applyRot_inner, r3_inner_eq]; simp [northPole, mkR3]
      rw [h1, h2]
    simp_rw [hcomp]
    rw [← integral_map (continuous_rotSphere R).measurable.aemeasurable hFc.aestronglyMeasurable,
      map_rotSphere_sphereMeas R, integral_sphereMeas hFc]
    obtain ⟨Qk, hQk_deg, hQk_eq, _⟩ := azimuth_avg_poly w k
    have hcongr : ∫ t in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), F (sphUnit t φ) =
        2 * Real.pi * ∫ t in (-1 : ℝ)..1, Qk.eval t * (legP n).eval t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
      have hz : ∀ φ : ℝ, (sphUnit t φ).1.ofLp 2 = t := fun φ => by rw [sphUnit_val ht']; rfl
      dsimp only [F]
      simp_rw [hz, intervalIntegral.integral_const_mul, ← hQk_eq t ht']
      field_simp [h2pi]
    rw [hcongr, legP_integral_poly_mul (Or.inr (hQk_deg.trans_lt hk)), mul_zero]
  have hQ : Q = Polynomial.C ((legP n).eval (v.1.ofLp 2)) * legP n := by
    rw [← hQ1]; exact legP_eq_of_ortho hQdeg horth
  rw [hred m]
  simp only [hQ, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc,
    intervalIntegral.integral_const_mul]
  by_cases hnm : n = m
  · subst hnm
    rw [if_pos rfl]
    simp_rw [← sq]
    rw [legP_integral_sq]; ring
  · rw [if_neg hnm, legP_integral_mul_of_ne hnm, mul_zero, mul_zero, mul_zero]

private lemma funk_hecke_rot (R : SO3) (n m : ℕ) :
    ∫ u : UnitSphere,
      (legP n).eval ((applyRot R u.1).ofLp 2) * (legP m).eval (u.1.ofLp 2) ∂sphereMeas =
    if n = m then (4 * Real.pi / (2 * (n : ℝ) + 1)) * (legP n).eval (R.1 2 2) else 0 := by
  let v : UnitSphere := rotSphere (invSO3 R) northPole
  have h1 : ∀ u : UnitSphere, (applyRot R u.1).ofLp 2 = @inner ℝ R3 _ v.1 u.1 := fun u => by
    dsimp only [v, rotSphere]
    rw [← applyRot_inner R, applyRot_inv_right, r3_inner_eq]
    simp [northPole, mkR3]
  have h2 : v.1.ofLp 2 = R.1 2 2 := by
    simp [v, rotSphere, applyRot, invSO3, northPole, mkR3, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  simp_rw [h1]
  rw [funk_hecke_unit v n m, h2]

/-! ### Section 4: The counterexample Borel probability measure `muCE` on `S²` -/

private noncomputable def muTerm (m : ℕ) (u : UnitSphere) : ℝ :=
  (1 / 16 : ℝ) ^ (m + 2) * (legP (m + 2)).eval (u.1.ofLp 2)

private lemma norm_muTerm_le (m : ℕ) (u : UnitSphere) :
    ‖muTerm m u‖ ≤ (1 / 16 : ℝ) ^ (m + 2) := by
  rw [Real.norm_eq_abs, muTerm, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (legP_abs_le_one (m + 2) (unitSphere_coord_mem_Icc u 2))

private lemma summable_muBound : Summable (fun m : ℕ => (1 / 16 : ℝ) ^ (m + 2)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
    (fun _ _ h => by omega)

private lemma continuous_muTerm (m : ℕ) : Continuous (muTerm m) :=
  continuous_const.mul
    ((legP (m + 2)).continuous.comp (((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val))

private noncomputable def densFun (u : UnitSphere) : ℝ :=
  (4 * Real.pi)⁻¹ * (1 + ∑' m : ℕ, muTerm m u)

private lemma continuous_densFun : Continuous densFun :=
  continuous_const.mul (continuous_const.add
    (continuous_tsum continuous_muTerm summable_muBound norm_muTerm_le))

private lemma densFun_nonneg (u : UnitSphere) : 0 ≤ densFun u := by
  refine mul_nonneg (by positivity) ?_
  have hst : Summable (fun m : ℕ => muTerm m u) :=
    Summable.of_norm_bounded summable_muBound (fun m => norm_muTerm_le m u)
  have hge : ∀ m : ℕ, -((1 / 16 : ℝ) ^ (m + 2)) ≤ muTerm m u := fun m => by
    have h := norm_muTerm_le m u
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hts : -(∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 2)) ≤ ∑' m : ℕ, muTerm m u := by
    rw [← tsum_neg]
    exact Summable.tsum_le_tsum hge summable_muBound.neg hst
  have hle : (∑' m : ℕ, (1 / 16 : ℝ) ^ (m + 2)) ≤ 1 := by
    have hfin : ∀ s : Finset ℕ, (∑ m ∈ s, (1 / 16 : ℝ) ^ (m + 2)) ≤ 1 := fun s => by
      calc ∑ m ∈ s, (1 / 16 : ℝ) ^ (m + 2)
          ≤ ∑ m ∈ Finset.range (s.sup id + 1), (1 / 16 : ℝ) ^ (m + 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun m hm => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)))
              (fun _ _ _ => by positivity)
        _ = (∑ m ∈ Finset.range (s.sup id + 1), (1 / 16 : ℝ) ^ m) * (1 / 16 : ℝ) ^ 2 := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => pow_add _ m 2
        _ ≤ ((1 - (1 / 16 : ℝ))⁻¹) * (1 / 16 : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [geom_sum_eq (by norm_num)]
            have hp : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (s.sup id + 1) := by positivity
            have : ((1 / 16 : ℝ) ^ (s.sup id + 1) - 1) / (1 / 16 - 1) =
                (1 - (1 / 16 : ℝ) ^ (s.sup id + 1)) / (1 - 1 / 16) := by ring
            rw [this, div_eq_mul_inv]
            exact mul_le_of_le_one_left (by norm_num) (by linarith)
        _ ≤ 1 := by norm_num
    exact Real.tsum_le_of_sum_le (fun _ => by positivity) hfin
  linarith

private noncomputable def muCE : Measure UnitSphere :=
  sphereMeas.withDensity (fun u => ENNReal.ofReal (densFun u))

private lemma integral_muCE {g : UnitSphere → ℝ} (hg : Continuous g) :
    ∫ u, g u ∂muCE =
      (4 * Real.pi)⁻¹ *
        ((∫ u, g u ∂sphereMeas) + ∑' m : ℕ, ∫ u, muTerm m u * g u ∂sphereMeas) := by
  let _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas
  have _ : Nonempty UnitSphere := ⟨northPole⟩
  dsimp only [muCE]
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun u => ENNReal.ofReal (densFun u))
    (ENNReal.measurable_ofReal.comp continuous_densFun.measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (densFun_nonneg _), densFun, mul_assoc,
    integral_const_mul, add_mul, one_mul]
  congr 1
  have hint1 : Integrable g sphereMeas :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u : UnitSphere, ‖g u‖ ≤ M := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg.norm.continuousOn
    exact ⟨‖g u₀‖, fun u => hu₀ (Set.mem_univ u)⟩
  have hM0 : 0 ≤ M := (norm_nonneg (g northPole)).trans (hM northPole)
  have hsc : Continuous (fun u => ∑' m : ℕ, muTerm m u) :=
    continuous_tsum continuous_muTerm summable_muBound norm_muTerm_le
  have hint2 : Integrable (fun u => (∑' m : ℕ, muTerm m u) * g u) sphereMeas :=
    (hsc.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint1 hint2]
  congr 1
  have hfn : (fun u => (∑' m : ℕ, muTerm m u) * g u) = fun u => ∑' m : ℕ, muTerm m u * g u := by
    ext u; rw [tsum_mul_right]
  rw [hfn, integral_tsum]
  · intro m; exact ((continuous_muTerm m).mul hg).aestronglyMeasurable
  · have hle : ∀ m : ℕ, (∫⁻ u, ‖muTerm m u * g u‖ₑ ∂sphereMeas) ≤
        ENNReal.ofReal ((1 / 16 : ℝ) ^ (m + 2) * M * (4 * Real.pi)) := fun m => by
      calc ∫⁻ u, ‖muTerm m u * g u‖ₑ ∂sphereMeas
          ≤ ∫⁻ _ : UnitSphere, ENNReal.ofReal ((1 / 16 : ℝ) ^ (m + 2) * M) ∂sphereMeas := by
            refine lintegral_mono fun u => ?_
            rw [← ofReal_norm, norm_mul]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul (norm_muTerm_le m u) (hM u) (norm_nonneg _) (by positivity))
        _ = ENNReal.ofReal ((1 / 16 : ℝ) ^ (m + 2) * M) * sphereMeas Set.univ := by simp
        _ = _ := by
            rw [sphereMeas_univ, ← ENNReal.ofReal_mul (by positivity)]
    have hsum_real : Summable (fun m : ℕ => (1 / 16 : ℝ) ^ (m + 2) * M * (4 * Real.pi)) := by
      simpa [mul_assoc] using summable_muBound.mul_right (M * (4 * Real.pi))
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top

private lemma integral_sphereMeas_legP (n : ℕ) :
    ∫ u : UnitSphere, (legP n).eval (u.1.ofLp 2) ∂sphereMeas =
      if n = 0 then 4 * Real.pi else 0 := by
  have h := funk_hecke_rot idSO3 0 n
  simp only [legP, Polynomial.eval_one, one_mul] at h
  rw [h]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg (Ne.symm hn), if_neg hn]

private lemma isProb_muCE : IsProbabilityMeasure muCE := by
  refine ⟨?_⟩
  have h1 : ∫ _ : UnitSphere, (1 : ℝ) ∂muCE = 1 := by
    rw [integral_muCE continuous_const]
    have hs : ∫ _ : UnitSphere, (1 : ℝ) ∂sphereMeas = 4 * Real.pi := by
      simpa [legP] using integral_sphereMeas_legP 0
    have hm : ∀ m : ℕ, ∫ u, muTerm m u * 1 ∂sphereMeas = 0 := fun m => by
      simp only [mul_one, muTerm, integral_const_mul, integral_sphereMeas_legP (m + 2),
        if_neg (by omega : m + 2 ≠ 0), mul_zero]
    simp_rw [hm, tsum_zero, add_zero, hs]
    exact inv_mul_cancel₀ (by positivity)
  have _ : Nonempty UnitSphere := ⟨northPole⟩
  have hfin : muCE Set.univ < ⊤ := by
    dsimp [muCE]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ u, densFun u ≤ M := by
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        continuous_densFun.continuousOn
      exact ⟨densFun u₀, fun u => hu₀ (Set.mem_univ u)⟩
    calc ∫⁻ u, ENNReal.ofReal (densFun u) ∂sphereMeas
        ≤ ∫⁻ _ : UnitSphere, ENNReal.ofReal M ∂sphereMeas :=
          lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hM u)
      _ = ENNReal.ofReal M * sphereMeas Set.univ := by simp
      _ < ⊤ := by rw [sphereMeas_univ]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [integral_const, Measure.real, smul_eq_mul, mul_one] at h1
  exact (ENNReal.toReal_eq_one_iff _).mp h1

private lemma zeroFirst_muCE : HasZeroFirstMoment muCE := by
  intro i
  have hc_coord : ∀ j : Fin 3, Continuous (fun u : UnitSphere => u.1.ofLp j) := fun j =>
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  have hci : Continuous (fun u : UnitSphere => u.1.ofLp i) := hc_coord i
  rw [integral_muCE hci]
  fin_cases i
  · have h0 : ∀ f : ℝ → ℝ, Continuous f →
        ∫ u : UnitSphere, f (u.1.ofLp 2) * u.1.ofLp 0 ∂sphereMeas = 0 := fun f hf => by
      have hcf : Continuous (fun u : UnitSphere => f (u.1.ofLp 2) * u.1.ofLp 0) :=
        Continuous.mul (hf.comp (hc_coord 2)) (hc_coord 0)
      rw [integral_sphereMeas hcf]
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
      have hfn : (fun φ : ℝ => f ((sphUnit t φ).1.ofLp 2) * (sphUnit t φ).1.ofLp 0) =
          fun φ : ℝ => (f t * Real.sqrt (1 - t ^ 2)) * Real.cos φ := by
        ext φ; rw [sphUnit_val ht']; simp [sphVec, mkR3]; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
        sub_self, mul_zero]
    have ha : ∫ u : UnitSphere, u.1.ofLp 0 ∂sphereMeas = 0 := by
      simpa using h0 (fun _ => 1) continuous_const
    have hb : ∀ m : ℕ, ∫ u : UnitSphere, muTerm m u * u.1.ofLp 0 ∂sphereMeas = 0 := fun m =>
      h0 (fun z => (1 / 16 : ℝ) ^ (m + 2) * (legP (m + 2)).eval z) (by fun_prop)
    simp [ha, hb]
  · have h0 : ∀ f : ℝ → ℝ, Continuous f →
        ∫ u : UnitSphere, f (u.1.ofLp 2) * u.1.ofLp 1 ∂sphereMeas = 0 := fun f hf => by
      have hcf : Continuous (fun u : UnitSphere => f (u.1.ofLp 2) * u.1.ofLp 1) :=
        Continuous.mul (hf.comp (hc_coord 2)) (hc_coord 1)
      rw [integral_sphereMeas hcf]
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
        simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using ht
      have hfn : (fun φ : ℝ => f ((sphUnit t φ).1.ofLp 2) * (sphUnit t φ).1.ofLp 1) =
          fun φ : ℝ => (f t * Real.sqrt (1 - t ^ 2)) * Real.sin φ := by
        ext φ; rw [sphUnit_val ht']; simp [sphVec, mkR3]; ring
      rw [hfn, intervalIntegral.integral_const_mul, integral_sin, Real.cos_two_pi, Real.cos_zero,
        sub_self, mul_zero]
    have ha : ∫ u : UnitSphere, u.1.ofLp 1 ∂sphereMeas = 0 := by
      simpa using h0 (fun _ => 1) continuous_const
    have hb : ∀ m : ℕ, ∫ u : UnitSphere, muTerm m u * u.1.ofLp 1 ∂sphereMeas = 0 := fun m =>
      h0 (fun z => (1 / 16 : ℝ) ^ (m + 2) * (legP (m + 2)).eval z) (by fun_prop)
    simp [ha, hb]
  · have ha : ∫ u : UnitSphere, u.1.ofLp 2 ∂sphereMeas = 0 := by
      simpa [legP] using integral_sphereMeas_legP 1
    have hb : ∀ m : ℕ, ∫ u : UnitSphere, muTerm m u * u.1.ofLp 2 ∂sphereMeas = 0 := fun m => by
      have h := funk_hecke_rot idSO3 1 (m + 2)
      rw [if_neg (by omega : 1 ≠ m + 2)] at h
      simp only [muTerm, mul_assoc, integral_const_mul]
      have h' : ∫ u : UnitSphere, (legP (m + 2)).eval (u.1.ofLp 2) * u.1.ofLp 2 ∂sphereMeas = 0 := by
        have h1 : ∀ u : UnitSphere, (legP 1).eval ((applyRot idSO3 u.1).ofLp 2) = u.1.ofLp 2 :=
          fun u => by
            have hr : (applyRot idSO3 u.1).ofLp 2 = u.1.ofLp 2 := by
              change (Matrix.mulVec (1 : Matrix (Fin 3) (Fin 3) ℝ) u.1.ofLp) 2 = u.1.ofLp 2
              rw [Matrix.one_mulVec]
            rw [hr]; exact Polynomial.eval_X
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        dsimp only; rw [h1 u, mul_comm]
      rw [h', mul_zero]
    simp [ha, hb]

private lemma integral_muCE_rot_legP (R : SO3) {n : ℕ} (hn : 1 < n) :
    ∫ u : UnitSphere, (legP n).eval ((applyRot R u.1).ofLp 2) ∂muCE =
      ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)) * (legP n).eval (R.1 2 2) := by
  have hc : Continuous (fun u : UnitSphere => (legP n).eval ((applyRot R u.1).ofLp 2)) :=
    (legP n).continuous.comp
      (((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp ((applyRotLIE R).continuous.comp continuous_subtype_val))
  rw [integral_muCE hc]
  have ha : ∫ u : UnitSphere, (legP n).eval ((applyRot R u.1).ofLp 2) ∂sphereMeas = 0 := by
    have h := funk_hecke_rot R n 0
    rw [if_neg (by omega : n ≠ 0)] at h
    simpa [legP] using h
  have hsum : (∑' m : ℕ,
      ∫ u : UnitSphere, muTerm m u * (legP n).eval ((applyRot R u.1).ofLp 2) ∂sphereMeas) =
      (1 / 16 : ℝ) ^ n * ((4 * Real.pi / (2 * (n : ℝ) + 1)) * (legP n).eval (R.1 2 2)) := by
    rw [tsum_eq_single (n - 2)]
    · have hn2 : n - 2 + 2 = n := by omega
      simp only [muTerm, hn2, mul_assoc, integral_const_mul]
      congr 1
      have h := funk_hecke_rot R n n
      rw [if_pos rfl] at h
      simpa only [mul_comm] using h
    · intro m hm
      have hmn : n ≠ m + 2 := by omega
      simp only [muTerm, mul_assoc, integral_const_mul]
      have h := funk_hecke_rot R n (m + 2)
      rw [if_neg hmn] at h
      have h' : ∫ u : UnitSphere,
          (legP (m + 2)).eval (u.1.ofLp 2) *
            (legP n).eval ((applyRot R u.1).ofLp 2) ∂sphereMeas = 0 := by
        simpa only [mul_comm] using h
      rw [h', mul_zero]
  rw [ha, zero_add, hsum]
  have h4pi : (4 * Real.pi) ≠ 0 := by positivity
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h4pi, h2n1]

private lemma nonzeroHarm_muCE (n : ℕ) (hn : 1 < n) :
    HasNonzeroHarmonicProjection muCE n := by
  refine ⟨zonalPoly n, ⟨zonalPoly_isHomogeneous n, polyLaplacian_zonalPoly n⟩, ?_⟩
  simp_rw [evalSphere_zonalPoly]
  have h := integral_muCE_rot_legP idSO3 hn
  simp only [idSO3, applyRot, Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_apply_eq,
    legP_eval_one, mul_one] at h
  rw [h]
  positivity

private lemma supportHeight_unitBall (u : R3) (hu : ‖u‖ = 1) :
    supportHeight unitBall u = 1 := by
  dsimp only [supportHeight]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨@inner ℝ R3 _ u u, u, by simp [unitBall, hu], rfl⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := by simpa [unitBall] using hx
    exact (real_inner_le_norm x u).trans (by rw [hu, mul_one]; exact hx1)
  · intro w hw
    refine ⟨1, ⟨u, by simp [unitBall, hu], by dsimp only; rw [real_inner_self_eq_norm_sq, hu, one_pow]⟩, hw⟩

private lemma minGenWidth_unitBall : minGenWidth muCE unitBall = 1 := by
  let _ : IsProbabilityMeasure muCE := isProb_muCE
  have hdir : ∀ R : SO3, dirWidth muCE R unitBall = 1 := fun R => by
    dsimp only [dirWidth]
    have h1 : ∀ u : UnitSphere, supportHeight unitBall (applyRot R u.1) = 1 := fun u =>
      supportHeight_unitBall _ (by rw [applyRot_norm]; exact mem_sphere_zero_iff_norm.mp u.2)
    simp_rw [h1]
    rw [integral_const, probReal_univ, one_smul]
  have _ : Nonempty SO3 := ⟨idSO3⟩
  simp [minGenWidth, hdir]

/-! ### Section 5: Smooth axisymmetric convex bodies `bodyK n` close to `B` -/

private noncomputable def epsN (n : ℕ) : ℝ :=
  1 / (200 * (n : ℝ) ^ 6)

private lemma epsN_pos {n : ℕ} (hn : 1 ≤ n) : 0 < epsN n := by
  dsimp [epsN]; positivity

private noncomputable def fnA (n : ℕ) (t : ℝ) : ℝ :=
  (legP n).eval t - t * (legP n).derivative.eval t

private noncomputable def fnB (n : ℕ) (t : ℝ) : ℝ :=
  fnA n t + (1 - t ^ 2) * (legP n).derivative.derivative.eval t

private noncomputable def fnZ1 (n : ℕ) (t : ℝ) : ℝ :=
  t * (legP n).eval t + (1 - t ^ 2) * (legP n).derivative.eval t

private noncomputable def profH (n : ℕ) (t : ℝ) : ℝ :=
  1 + epsN n * (legP n).eval t

private noncomputable def profA (n : ℕ) (t : ℝ) : ℝ :=
  1 + epsN n * fnA n t

private noncomputable def profB (n : ℕ) (t : ℝ) : ℝ :=
  1 + epsN n * fnB n t

private noncomputable def profZ (n : ℕ) (t : ℝ) : ℝ :=
  t + epsN n * fnZ1 n t

private noncomputable def profR (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 2) * profA n t

private lemma fnA_abs_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |fnA n t| ≤ 2 * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := legP_abs_le_one n ht
  have hdp := legP_deriv_abs_le n ht
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  have htdp : |t * (legP n).derivative.eval t| ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    rw [abs_mul]
    exact (mul_le_mul ht1 hdp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (abs_sub _ _).trans ?_
  nlinarith

private lemma fnB_abs_le {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |fnB n t| ≤ 6 * (n : ℝ) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := legP_abs_le_one n ht
  have hdp := legP_deriv_abs_le n ht
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  have htdp : |t * (legP n).derivative.eval t| ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    rw [abs_mul]
    exact (mul_le_mul ht1 hdp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfb : fnB n t = (1 - (n : ℝ) * ((n : ℝ) + 1)) * (legP n).eval t +
      t * (legP n).derivative.eval t := by
    dsimp only [fnB, fnA]; rw [legP_ode_eval]; ring
  rw [hfb]
  have h1 : |(1 - (n : ℝ) * ((n : ℝ) + 1)) * (legP n).eval t| ≤
      (n : ℝ) * ((n : ℝ) + 1) := by
    rw [abs_mul]
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) + 1) - 1 := by nlinarith
    have habs : |1 - (n : ℝ) * ((n : ℝ) + 1)| = (n : ℝ) * ((n : ℝ) + 1) - 1 := by
      rw [abs_sub_comm, abs_of_nonneg hnn]
    rw [habs]
    exact (mul_le_of_le_one_right hnn hp).trans (by linarith)
  refine (abs_add_le _ _).trans ?_
  nlinarith

private lemma profA_pos {n : ℕ} (hn : 6 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < profA n t := by
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := fnA_abs_le (n := n) (by omega) ht
  have he : epsN n * |fnA n t| ≤ 1 / 100 := by
    calc epsN n * |fnA n t| ≤ 1 / (200 * (n : ℝ) ^ 6) * (2 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h (epsN_pos (n := n) (by omega)).le
      _ = 1 / (100 * (n : ℝ) ^ 4) := by field_simp; ring
      _ ≤ 1 / 100 := by
          refine one_div_le_one_div_of_le (by norm_num) ?_
          have : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
          linarith
  have h' : -(1 / 100) ≤ epsN n * fnA n t := by
    have := neg_abs_le (epsN n * fnA n t)
    rw [abs_mul, abs_of_pos (epsN_pos (n := n) (by omega))] at this
    linarith
  dsimp [profA]; linarith

private lemma profB_pos {n : ℕ} (hn : 6 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < profB n t := by
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := fnB_abs_le (n := n) (by omega) ht
  have he : epsN n * |fnB n t| ≤ 3 / 100 := by
    calc epsN n * |fnB n t| ≤ 1 / (200 * (n : ℝ) ^ 6) * (6 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h (epsN_pos (n := n) (by omega)).le
      _ = 3 / (100 * (n : ℝ) ^ 4) := by field_simp; ring
      _ ≤ 3 / 100 := by
          have : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by linarith)
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h' : -(3 / 100) ≤ epsN n * fnB n t := by
    have := neg_abs_le (epsN n * fnB n t)
    rw [abs_mul, abs_of_pos (epsN_pos (n := n) (by omega))] at this
    linarith
  dsimp [profB]; linarith

private lemma hasDerivAt_fnZ1 (n : ℕ) (t : ℝ) :
    HasDerivAt (fnZ1 n) (fnB n t) t := by
  have hp := (legP n).hasDerivAt t
  have hdp := (legP n).derivative.hasDerivAt t
  have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
    exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).congr_deriv (by ring)
  refine (((hasDerivAt_id' t).mul hp).add (h1.mul hdp)).congr_deriv ?_
  simp only [fnB, fnA]; ring

private lemma hasDerivAt_profZ (n : ℕ) (t : ℝ) :
    HasDerivAt (profZ n) (profB n t) t := by
  refine ((hasDerivAt_id' t).add ((hasDerivAt_fnZ1 n t).const_mul (epsN n))).congr_deriv ?_
  simp [profB]

private lemma strictMonoOn_profZ {n : ℕ} (hn : 6 ≤ n) :
    StrictMonoOn (profZ n) (Set.Icc (-1 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hasDerivAt_profZ n t).continuousAt.continuousWithinAt)
    (fun t ht => by
      simp only [interior_Icc, Set.mem_Ioo] at ht
      rw [(hasDerivAt_profZ n t).deriv]
      exact profB_pos hn ⟨ht.1.le, ht.2.le⟩)

private lemma hasDerivAt_profR (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (profR n) (-(t / Real.sqrt (1 - t ^ 2)) * profB n t) t := by
  have h1mt : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1mt
  have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
    have hq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).congr_deriv (by ring)
    refine (hq.sqrt h1mt.ne').congr_deriv ?_
    field_simp [hs.ne']
  have hA : HasDerivAt (fnA n) (-t * (legP n).derivative.derivative.eval t) t := by
    refine ((legP n).hasDerivAt t |>.sub
      ((hasDerivAt_id' t).mul ((legP n).derivative.hasDerivAt t))).congr_deriv ?_
    ring
  have hpA : HasDerivAt (profA n) (epsN n * (-t * (legP n).derivative.derivative.eval t)) t := by
    exact ((hasDerivAt_const t (1 : ℝ)).add (hA.const_mul (epsN n))).congr_deriv (by ring)
  refine (hsq.mul hpA).congr_deriv ?_
  have hs2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt.le
  simp only [profA, profB, fnB]
  field_simp [hs.ne']
  rw [hs2]; ring

private def bodyK (n : ℕ) : Set R3 :=
  {x : R3 | ∀ u : UnitSphere, @inner ℝ R3 _ x u.1 ≤ profH n (u.1.ofLp 2)}

private lemma bodyK_sandwich {n : ℕ} (hn : 6 ≤ n) :
    Metric.closedBall (0 : R3) (1 - epsN n) ⊆ bodyK n ∧
    bodyK n ⊆ Metric.closedBall (0 : R3) (1 + epsN n) := by
  have hep : 0 < epsN n := epsN_pos (n := n) (by omega)
  have he1 : epsN n < 1 / 2 := by
    dsimp [epsN]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨?_, ?_⟩
  · intro x hx u
    have hxn : ‖x‖ ≤ 1 - epsN n := by simpa [Metric.mem_closedBall] using hx
    have hun : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hp := (abs_le.mp (legP_abs_le_one n (unitSphere_coord_mem_Icc u 2))).1
    calc @inner ℝ R3 _ x u.1 ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm x u.1
      _ ≤ 1 - epsN n := by rw [hun, mul_one]; exact hxn
      _ ≤ 1 + epsN n * (legP n).eval (u.1.ofLp 2) := by nlinarith
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; linarith
    · let u : UnitSphere := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
      have h := hx u
      have hin : @inner ℝ R3 _ x u.1 = ‖x‖ := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hx0]
      have hp := (abs_le.mp (legP_abs_le_one n (unitSphere_coord_mem_Icc u 2))).2
      rw [hin] at h; dsimp [profH] at h; nlinarith

private lemma isConvexBody_bodyK {n : ℕ} (hn : 6 ≤ n) : IsConvexBody (bodyK n) := by
  have hep := epsN_pos (n := n) (by omega)
  have he1 : epsN n < 1 / 2 := by
    dsimp [epsN]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hsub1, hsub2⟩ := bodyK_sandwich hn
  have hclosed : IsClosed (bodyK n) := by
    have : bodyK n = ⋂ u : UnitSphere, {x : R3 | @inner ℝ R3 _ x u.1 ≤ profH n (u.1.ofLp 2)} := by
      ext x; simp [bodyK]
    rw [this]
    exact isClosed_iInter fun u => isClosed_le (continuous_id.inner continuous_const) continuous_const
  refine ⟨(isCompact_closedBall (0 : R3) (1 + epsN n)).of_isClosed_subset hclosed hsub2, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab u
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    calc a * @inner ℝ R3 _ x u.1 + b * @inner ℝ R3 _ y u.1
        ≤ a * profH n (u.1.ofLp 2) + b * profH n (u.1.ofLp 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx u) ha) (mul_le_mul_of_nonneg_left (hy u) hb)
      _ = profH n (u.1.ofLp 2) := by rw [← add_mul, hab, one_mul]
  · refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 - epsN n),
      Metric.ball_subset_closedBall.trans hsub1, Metric.isOpen_ball, ?_⟩⟩
    simp; linarith

private lemma hausdorffDist_bodyK_le {n : ℕ} (hn : 6 ≤ n) :
    Metric.hausdorffDist (bodyK n) unitBall ≤ epsN n := by
  have hep := epsN_pos (n := n) (by omega)
  have he1 : epsN n < 1 / 2 := by
    dsimp [epsN]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hsub1, hsub2⟩ := bodyK_sandwich hn
  refine Metric.hausdorffDist_le_of_mem_dist hep.le ?_ ?_
  · intro x hx
    have hxn : ‖x‖ ≤ 1 + epsN n := by simpa [Metric.mem_closedBall] using hsub2 hx
    by_cases h1 : ‖x‖ ≤ 1
    · exact ⟨x, by simpa [unitBall], by simp [hep.le]⟩
    · push Not at h1
      refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · simp [unitBall, norm_smul, inv_mul_cancel₀ (by linarith : ‖x‖ ≠ 0)]
      · have hsub : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by
          rw [sub_smul, one_smul]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)), sub_mul, one_mul,
          inv_mul_cancel₀ (by linarith : ‖x‖ ≠ 0)]
        linarith
  · intro y hy
    have hyn : ‖y‖ ≤ 1 := by simpa [unitBall] using hy
    refine ⟨(1 - epsN n) • y, hsub1 ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) hyn
    · have hsub : y - (1 - epsN n) • y = epsN n • y := by
        rw [sub_smul, one_smul, sub_sub_cancel]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hep.le]
      exact mul_le_of_le_one_right hep.le hyn

private noncomputable def surfPt (n : ℕ) (t φ : ℝ) : R3 :=
  mkR3 (profR n t * Real.cos φ) (profR n t * Real.sin φ) (profZ n t)

private lemma envelope_le {n : ℕ} (hn : 6 ≤ n) {t s : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    profR n t * Real.sqrt (1 - s ^ 2) + profZ n t * s ≤ profH n s := by
  let Φ : ℝ → ℝ := fun x => profR n x * Real.sqrt (1 - s ^ 2) + profZ n x * s
  have hΦs : Φ s = profH n s := by
    have h1ms : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 :=
      Real.sq_sqrt (by nlinarith [hs.1, hs.2])
    dsimp only [Φ, profR, profA, profZ, profH, fnA, fnZ1]
    calc Real.sqrt (1 - s ^ 2) * (1 + epsN n * ((legP n).eval s - s * (legP n).derivative.eval s)) *
            Real.sqrt (1 - s ^ 2) +
          (s + epsN n * (s * (legP n).eval s + (1 - s ^ 2) * (legP n).derivative.eval s)) * s
        = Real.sqrt (1 - s ^ 2) ^ 2 *
            (1 + epsN n * ((legP n).eval s - s * (legP n).derivative.eval s)) +
          (s + epsN n * (s * (legP n).eval s + (1 - s ^ 2) * (legP n).derivative.eval s)) * s := by
          ring
      _ = 1 + epsN n * (legP n).eval s := by rw [h1ms]; ring
  have hΦc : ContinuousOn Φ (Set.Icc (-1 : ℝ) 1) := by
    dsimp only [Φ, profR, profA, profZ, fnA, fnZ1]
    fun_prop
  have hΦd : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt Φ
        (profB n x * (s - x * Real.sqrt (1 - s ^ 2) / Real.sqrt (1 - x ^ 2))) x := by
    intro x hx
    refine (((hasDerivAt_profR n hx).mul_const _).add
      ((hasDerivAt_profZ n x).mul_const s)).congr_deriv ?_
    ring
  rw [← hΦs]
  rcases le_total t s with hts | hst
  · have hmono : MonotoneOn Φ (Set.Icc (-1 : ℝ) s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hΦc.mono (Set.Icc_subset_Icc_right hs.2))
        (fun x hx => (hΦd x ⟨(by simp at hx; exact hx.1),
          (by simp at hx; linarith [hx.2, hs.2])⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      simp only [interior_Icc, Set.mem_Ioo] at hx
      have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩
      rw [(hΦd x hx').deriv]
      refine mul_nonneg (profB_pos hn ⟨hx'.1.le, hx'.2.le⟩).le ?_
      have hden : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx'.1, hx'.2])
      rw [sub_nonneg, div_le_iff₀ hden]
      by_cases hs0 : 0 ≤ s
      · rcases le_or_gt x 0 with hx0 | hx0
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hx0 (Real.sqrt_nonneg _))
            (mul_nonneg hs0 hden.le)
        · have hsq : (x * Real.sqrt (1 - s ^ 2)) ^ 2 ≤ (s * Real.sqrt (1 - x ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hs.1, hs.2]),
              Real.sq_sqrt (by nlinarith [hx'.1, hx'.2])]
            nlinarith [hx.2]
          nlinarith [mul_nonneg hx0.le (Real.sqrt_nonneg (1 - s ^ 2)), mul_nonneg hs0 hden.le]
      · push Not at hs0
        have hx0 : x < 0 := lt_trans hx.2 hs0
        have hsq : (s * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ (x * Real.sqrt (1 - s ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hs.1, hs.2]),
            Real.sq_sqrt (by nlinarith [hx'.1, hx'.2])]
          nlinarith [hx.2]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hx0.le (Real.sqrt_nonneg (1 - s ^ 2)),
          mul_nonpos_of_nonpos_of_nonneg hs0.le hden.le]
    exact hmono ⟨ht.1, hts⟩ ⟨hs.1, le_rfl⟩ hts
  · have hanti : AntitoneOn Φ (Set.Icc s 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hΦc.mono (Set.Icc_subset_Icc_left hs.1))
        (fun x hx => (hΦd x ⟨(by simp at hx; linarith [hx.1, hs.1]),
          (by simp at hx; exact hx.2)⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      simp only [interior_Icc, Set.mem_Ioo] at hx
      have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_lt hs.1 hx.1, hx.2⟩
      rw [(hΦd x hx').deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (profB_pos hn ⟨hx'.1.le, hx'.2.le⟩).le ?_
      have hden : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx'.1, hx'.2])
      rw [sub_nonpos, le_div_iff₀ hden]
      by_cases hx0 : 0 ≤ x
      · rcases le_or_gt s 0 with hs0 | hs0
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hs0 hden.le)
            (mul_nonneg hx0 (Real.sqrt_nonneg _))
        · have hsq : (s * Real.sqrt (1 - x ^ 2)) ^ 2 ≤ (x * Real.sqrt (1 - s ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hs.1, hs.2]),
              Real.sq_sqrt (by nlinarith [hx'.1, hx'.2])]
            nlinarith [hx.1]
          nlinarith [mul_nonneg hx0 (Real.sqrt_nonneg (1 - s ^ 2)), mul_nonneg hs0.le hden.le]
      · push Not at hx0
        have hs0 : s < 0 := lt_trans hx.1 hx0
        have hsq : (x * Real.sqrt (1 - s ^ 2)) ^ 2 ≤ (s * Real.sqrt (1 - x ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hs.1, hs.2]),
            Real.sq_sqrt (by nlinarith [hx'.1, hx'.2])]
          nlinarith [hx.1]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hx0.le (Real.sqrt_nonneg (1 - s ^ 2)),
          mul_nonpos_of_nonpos_of_nonneg hs0.le hden.le]
    exact hanti ⟨le_rfl, hs.2⟩ ⟨hst, ht.2⟩ hst

private lemma surfPt_mem_bodyK {n : ℕ} (hn : 6 ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (φ : ℝ) : surfPt n t φ ∈ bodyK n := by
  intro u
  have hsu := unitSphere_sum_sq u
  have hs : u.1.ofLp 2 ∈ Set.Icc (-1 : ℝ) 1 := unitSphere_coord_mem_Icc u 2
  have hr_nn : 0 ≤ profR n t := mul_nonneg (Real.sqrt_nonneg _) (profA_pos hn ht).le
  have hcs : Real.cos φ * u.1.ofLp 0 + Real.sin φ * u.1.ofLp 1 ≤
      Real.sqrt (1 - u.1.ofLp 2 ^ 2) := by
    have hsq : (Real.cos φ * u.1.ofLp 0 + Real.sin φ * u.1.ofLp 1) ^ 2 ≤
        1 - u.1.ofLp 2 ^ 2 := by
      have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have h2 : u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2 = 1 - u.1.ofLp 2 ^ 2 := by linarith
      have h3 : 0 ≤ (Real.cos φ * u.1.ofLp 1 - Real.sin φ * u.1.ofLp 0) ^ 2 := sq_nonneg _
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  rw [r3_inner_eq]
  simp only [surfPt, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  calc profR n t * Real.cos φ * u.1.ofLp 0 + profR n t * Real.sin φ * u.1.ofLp 1 +
          profZ n t * u.1.ofLp 2
      = profR n t * (Real.cos φ * u.1.ofLp 0 + Real.sin φ * u.1.ofLp 1) +
          profZ n t * u.1.ofLp 2 := by ring
    _ ≤ profR n t * Real.sqrt (1 - u.1.ofLp 2 ^ 2) + profZ n t * u.1.ofLp 2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hcs hr_nn) _
    _ ≤ profH n (u.1.ofLp 2) := envelope_le hn ht hs

private lemma supportHeight_bodyK {n : ℕ} (hn : 6 ≤ n) (u : UnitSphere) :
    supportHeight (bodyK n) u.1 = profH n (u.1.ofLp 2) := by
  have hs : u.1.ofLp 2 ∈ Set.Icc (-1 : ℝ) 1 := unitSphere_coord_mem_Icc u 2
  have hsu := unitSphere_sum_sq u
  let ρ := Real.sqrt (1 - u.1.ofLp 2 ^ 2)
  let c : ℝ := if ρ = 0 then 1 else u.1.ofLp 0 / ρ
  let s : ℝ := if ρ = 0 then 0 else u.1.ofLp 1 / ρ
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    by_cases h0 : ρ = 0
    · simp [c, s, h0]
    · have hρ2 : ρ ^ 2 = 1 - u.1.ofLp 2 ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs.2])
      simp only [c, s, if_neg h0]; field_simp [h0]; linarith
  have hφ : ∃ φ : ℝ, Real.cos φ = c ∧ Real.sin φ = s := by
    by_cases h : s = 0 ∧ 0 ≤ c
    · have hc1 : c = 1 := by nlinarith [h.1, h.2]
      exact ⟨0, by simp [hc1], by simp [h.1]⟩
    · obtain ⟨φ, _, hc, hs'⟩ := exists_angle_Ioo hcs h
      exact ⟨φ, hc, hs'⟩
  obtain ⟨φ, hcos, hsin⟩ := hφ
  let x₀ := surfPt n (u.1.ofLp 2) φ
  have hx₀ : x₀ ∈ bodyK n := surfPt_mem_bodyK hn hs φ
  have hhit : @inner ℝ R3 _ x₀ u.1 = profH n (u.1.ofLp 2) := by
    have hdot : c * u.1.ofLp 0 + s * u.1.ofLp 1 = ρ := by
      have hρ2 : ρ ^ 2 = u.1.ofLp 0 ^ 2 + u.1.ofLp 1 ^ 2 := by
        dsimp [ρ]; rw [Real.sq_sqrt (by nlinarith [hs.1, hs.2])]; linarith
      by_cases h0 : ρ = 0
      · have hu0 : u.1.ofLp 0 = 0 := by nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1)]
        have hu1 : u.1.ofLp 1 = 0 := by nlinarith [sq_nonneg (u.1.ofLp 0), sq_nonneg (u.1.ofLp 1)]
        simp [c, s, h0, hu0, hu1]
      · simp only [c, s, if_neg h0]; field_simp [h0]; linarith
    have hρ2 : ρ ^ 2 = 1 - u.1.ofLp 2 ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs.2])
    rw [r3_inner_eq]
    simp only [x₀, surfPt, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hcos, hsin]
    calc profR n (u.1.ofLp 2) * c * u.1.ofLp 0 + profR n (u.1.ofLp 2) * s * u.1.ofLp 1 +
            profZ n (u.1.ofLp 2) * u.1.ofLp 2
        = profR n (u.1.ofLp 2) * (c * u.1.ofLp 0 + s * u.1.ofLp 1) +
            profZ n (u.1.ofLp 2) * u.1.ofLp 2 := by ring
      _ = ρ ^ 2 * profA n (u.1.ofLp 2) + profZ n (u.1.ofLp 2) * u.1.ofLp 2 := by
          rw [hdot]; dsimp [profR, ρ]; ring
      _ = profH n (u.1.ofLp 2) := by
          rw [hρ2]; simp only [profA, profZ, profH, fnA, fnZ1]; ring
  dsimp only [supportHeight]
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, x₀, hx₀, rfl⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hx u)
    (fun w hw => ⟨profH n (u.1.ofLp 2), ⟨x₀, hx₀, hhit⟩, hw⟩)

private lemma disk_convex_comb {u v R : ℝ} (hRp : 0 < R) (huv : u ^ 2 + v ^ 2 ≤ R ^ 2) :
    ∃ (φ a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧
      a * (R * Real.cos φ) + b * (R * Real.cos (φ + Real.pi)) = u ∧
      a * (R * Real.sin φ) + b * (R * Real.sin (φ + Real.pi)) = v := by
  rcases eq_or_ne (u ^ 2 + v ^ 2) 0 with h0 | h0
  · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    refine ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [hu, Real.cos_add_pi]; ring
    · rw [hv, Real.sin_add_pi]; ring
  · have hpos : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) h0.symm
    set ρ : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
    have hρp : 0 < ρ := Real.sqrt_pos.mpr hpos
    have hρ2 : ρ ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hpos.le
    have hρle : ρ ≤ R := Real.sqrt_le_iff.mpr ⟨hRp.le, huv⟩
    have hcs : (u / ρ) ^ 2 + (v / ρ) ^ 2 = 1 := by field_simp [hρp.ne']; linarith
    obtain ⟨φ, hcos, hsin⟩ : ∃ φ : ℝ, Real.cos φ = u / ρ ∧ Real.sin φ = v / ρ := by
      by_cases hs : v / ρ = 0 ∧ 0 ≤ u / ρ
      · have hu1 : u / ρ = 1 := by nlinarith [hs.1, hs.2]
        exact ⟨0, by rw [Real.cos_zero, hu1], by rw [Real.sin_zero, hs.1]⟩
      · obtain ⟨φ, _, hc, hs'⟩ := exists_angle_Ioo hcs hs
        exact ⟨φ, hc, hs'⟩
    have ha : 0 ≤ (1 + ρ / R) / 2 := by positivity
    have hb : 0 ≤ (1 - ρ / R) / 2 := by
      have : ρ / R ≤ 1 := (div_le_one hRp).mpr hρle; linarith
    have hab : (1 + ρ / R) / 2 + (1 - ρ / R) / 2 = 1 := by ring
    have heq1 : ((1 + ρ / R) / 2 - (1 - ρ / R) / 2) * R = ρ := by
      field_simp [hRp.ne']; ring
    have hc0 : (1 + ρ / R) / 2 * (R * Real.cos φ) +
        (1 - ρ / R) / 2 * (R * Real.cos (φ + Real.pi)) = u := by
      rw [Real.cos_add_pi, hcos]
      calc (1 + ρ / R) / 2 * (R * (u / ρ)) + (1 - ρ / R) / 2 * (R * -(u / ρ))
          = ((1 + ρ / R) / 2 - (1 - ρ / R) / 2) * R * (u / ρ) := by ring
        _ = u := by rw [heq1, mul_div_cancel₀ _ hρp.ne']
    have hc1 : (1 + ρ / R) / 2 * (R * Real.sin φ) +
        (1 - ρ / R) / 2 * (R * Real.sin (φ + Real.pi)) = v := by
      rw [Real.sin_add_pi, hsin]
      calc (1 + ρ / R) / 2 * (R * (v / ρ)) + (1 - ρ / R) / 2 * (R * -(v / ρ))
          = ((1 + ρ / R) / 2 - (1 - ρ / R) / 2) * R * (v / ρ) := by ring
        _ = v := by rw [heq1, mul_div_cancel₀ _ hρp.ne']
    exact ⟨φ, (1 + ρ / R) / 2, (1 - ρ / R) / 2, ha, hb, hab, hc0, hc1⟩

private lemma mem_bodyK_iff {n : ℕ} (hn : 6 ≤ n) (x : R3) :
    x ∈ bodyK n ↔
      ∃ t ∈ Set.Icc (-1 : ℝ) 1,
        x.ofLp 2 = profZ n t ∧ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ profR n t ^ 2 := by
  constructor
  · intro hx
    have htop : x.ofLp 2 ≤ profZ n 1 := by
      have h := hx northPole
      rw [r3_inner_eq] at h
      simp only [northPole, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero, mul_one, zero_add] at h
      have hz1 : profZ n 1 = profH n 1 := by simp [profZ, profH, fnZ1]
      linarith
    have hbot : profZ n (-1) ≤ x.ofLp 2 := by
      let sp : UnitSphere := ⟨mkR3 0 0 (-1), by
        rw [mem_sphere_zero_iff_norm]
        have h1 : ‖mkR3 0 0 (-1)‖ ^ 2 = 1 := by
          rw [← r3_norm_sq (mkR3 0 0 (-1))]; simp [mkR3]
        nlinarith [norm_nonneg (mkR3 0 0 (-1))]⟩
      have h := hx sp
      rw [r3_inner_eq] at h
      simp only [sp, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, zero_add, mul_neg, mul_one] at h
      have hzm1 : profZ n (-1) = -profH n (-1) := by simp [profZ, profH, fnZ1]; ring
      linarith
    have hcont : ContinuousOn (profZ n) (Set.Icc (-1 : ℝ) 1) :=
      fun t _ => (hasDerivAt_profZ n t).continuousAt.continuousWithinAt
    obtain ⟨t, ht, htz⟩ : ∃ t ∈ Set.Icc (-1 : ℝ) 1, profZ n t = x.ofLp 2 :=
      intermediate_value_Icc (by norm_num) hcont ⟨hbot, htop⟩
    refine ⟨t, ht, htz.symm, ?_⟩
    let ρ := Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ2 : ρ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
    have htest : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
        Real.sqrt (1 - s ^ 2) * ρ + s * x.ofLp 2 ≤ profH n s := by
      intro s hs
      let a := Real.sqrt (1 - s ^ 2)
      let c : ℝ := if ρ = 0 then 1 else x.ofLp 0 / ρ
      let d : ℝ := if ρ = 0 then 0 else x.ofLp 1 / ρ
      have hcd : c ^ 2 + d ^ 2 = 1 := by
        by_cases h0 : ρ = 0
        · simp [c, d, h0]
        · simp only [c, d, if_neg h0]; field_simp [h0]; linarith
      let u : UnitSphere := ⟨mkR3 (a * c) (a * d) s, by
        rw [mem_sphere_zero_iff_norm]
        have ha2 : a ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith [hs.1, hs.2])
        have h1 : ‖mkR3 (a * c) (a * d) s‖ ^ 2 = 1 := by
          rw [← r3_norm_sq (mkR3 (a * c) (a * d) s)]
          change (a * c) ^ 2 + (a * d) ^ 2 + s ^ 2 = 1
          calc (a * c) ^ 2 + (a * d) ^ 2 + s ^ 2 = a ^ 2 * (c ^ 2 + d ^ 2) + s ^ 2 := by ring
            _ = 1 := by rw [hcd, ha2]; ring
        nlinarith [norm_nonneg (mkR3 (a * c) (a * d) s)]⟩
      have h := hx u
      rw [r3_inner_eq] at h
      have hdot : x.ofLp 0 * c + x.ofLp 1 * d = ρ := by
        by_cases h0 : ρ = 0
        · have hx0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
          have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
          simp [c, d, h0, hx0, hx1]
        · simp only [c, d, if_neg h0]; field_simp [h0]; linarith
      simp only [u, mkR3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      have heq : x.ofLp 0 * (a * c) + x.ofLp 1 * (a * d) + x.ofLp 2 * s =
          a * ρ + s * x.ofLp 2 := by rw [← hdot]; ring
      linarith
    have hH_id : ∀ s : ℝ, profH n s - s * profZ n s = (1 - s ^ 2) * profA n s := fun s => by
      simp only [profH, profZ, profA, fnA, fnZ1]; ring
    by_cases hteq : t ∈ Set.Ioo (-1 : ℝ) 1
    · have ha : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hteq.1, hteq.2])
      have h := htest t hteq
      rw [← htz] at h
      have hle : Real.sqrt (1 - t ^ 2) * ρ ≤ Real.sqrt (1 - t ^ 2) * profR n t := by
        have h1 : Real.sqrt (1 - t ^ 2) * ρ ≤ (1 - t ^ 2) * profA n t := by linarith [hH_id t]
        have h2 : Real.sqrt (1 - t ^ 2) * profR n t = (1 - t ^ 2) * profA n t := by
          dsimp [profR]
          rw [← mul_assoc, ← sq, Real.sq_sqrt (by nlinarith [hteq.1, hteq.2])]
        linarith
      have hρle : ρ ≤ profR n t := le_of_mul_le_mul_left hle ha
      rw [← hρ2]; exact pow_le_pow_left₀ hρ0 hρle 2
    · have hpm : t = 1 ∨ t = -1 := by
        rcases eq_or_lt_of_le ht.1 with rfl | h1
        · exact Or.inr rfl
        · rcases eq_or_lt_of_le ht.2 with rfl | h2
          · exact Or.inl rfl
          · exact absurd ⟨h1, h2⟩ hteq
      have hρz : ρ = 0 := by
        by_contra hne
        have hρp : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hne)
        let M : ℝ := 2 + |(legP n).derivative.eval 1| + |(legP n).derivative.eval (-1)| +
          (n : ℝ) * ((n : ℝ) + 1)
        have hM : 0 < M := by positivity
        have hlip : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
            |profH n s - profH n t| ≤ M * |s - t| := fun s hs => by
          have hmv : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
              |epsN n * (legP n).derivative.eval y| ≤ M := fun y hy => by
            rw [abs_mul, abs_of_pos (epsN_pos (n := n) (by omega))]
            have hd := legP_deriv_abs_le n hy
            have he1 : epsN n ≤ 1 := by
              dsimp [epsN]
              have : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
              exact div_le_one_of_le₀ (by linarith) (by positivity)
            calc epsN n * |(legP n).derivative.eval y|
                ≤ 1 * ((n : ℝ) * ((n : ℝ) + 1) / 2) :=
                  mul_le_mul he1 hd (abs_nonneg _) zero_le_one
              _ ≤ M := by dsimp [M]; linarith [abs_nonneg ((legP n).derivative.eval 1),
                  abs_nonneg ((legP n).derivative.eval (-1))]
          have hdH : ∀ y : ℝ, HasDerivAt (profH n) (epsN n * (legP n).derivative.eval y) y :=
            fun y => ((hasDerivAt_const y (1 : ℝ)).add
              (((legP n).hasDerivAt y).const_mul (epsN n))).congr_deriv (by ring)
          have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := profH n) (f' := fun y => epsN n * (legP n).derivative.eval y) (C := M)
            (fun y _ => (hdH y).hasDerivWithinAt) (fun y hy => by simpa using hmv y hy)
            (convex_Icc (-1 : ℝ) 1) ht hs
          simpa [Real.norm_eq_abs] using this
        let M2 : ℝ := M + |x.ofLp 2| + 1
        have hM2 : 0 < M2 := by dsimp [M2]; linarith [abs_nonneg (x.ofLp 2)]
        let δ : ℝ := min (1 / 2) ((ρ / (2 * M2)) ^ 2)
        have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        have hδ2 : Real.sqrt δ ≤ ρ / (2 * M2) := by
          have := Real.sqrt_le_sqrt (min_le_right (1 / 2) ((ρ / (2 * M2)) ^ 2))
          rwa [Real.sqrt_sq (by positivity)] at this
        rcases hpm with rfl | rfl
        · have hz1 : x.ofLp 2 = profH n 1 := by rw [← htz]; simp [profZ, profH, fnZ1]
          let s := 1 - δ
          have hs : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have ht1 := htest s hs
          have hlip1 := hlip s ⟨hs.1.le, hs.2.le⟩
          have hst : |s - 1| = δ := by simp [s, abs_of_pos hδ]
          rw [hst] at hlip1
          have hup : profH n s - s * x.ofLp 2 ≤ M2 * δ := by
            have : profH n s - s * x.ofLp 2 = (profH n s - profH n 1) + δ * x.ofLp 2 := by
              rw [hz1]; dsimp [s]; ring
            rw [this]
            calc (profH n s - profH n 1) + δ * x.ofLp 2
                ≤ |profH n s - profH n 1| + δ * |x.ofLp 2| :=
                  add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) hδ.le)
              _ ≤ M * δ + δ * |x.ofLp 2| := add_le_add_left hlip1 _
              _ ≤ M2 * δ := by dsimp [M2]; nlinarith
          have hlo : Real.sqrt δ * ρ ≤ Real.sqrt (1 - s ^ 2) * ρ := by
            refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hρp.le
            dsimp [s]; nlinarith
          have hcomb : Real.sqrt δ * ρ ≤ M2 * (Real.sqrt δ * Real.sqrt δ) := by
            rw [Real.mul_self_sqrt hδ.le]; linarith
          have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
          have hdiv : ρ ≤ M2 * Real.sqrt δ := by
            refine le_of_mul_le_mul_left ?_ hsd
            linarith
          have : M2 * Real.sqrt δ ≤ ρ / 2 := by
            calc M2 * Real.sqrt δ ≤ M2 * (ρ / (2 * M2)) := mul_le_mul_of_nonneg_left hδ2 hM2.le
              _ = ρ / 2 := by field_simp [hM2.ne']
          linarith
        · have hzm1 : x.ofLp 2 = -profH n (-1) := by
            rw [← htz]; simp [profZ, profH, fnZ1]; ring
          let s := -1 + δ
          have hs : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have ht1 := htest s hs
          have hlip1 := hlip s ⟨hs.1.le, hs.2.le⟩
          have hst : |s - -1| = δ := by
            rw [show s - -1 = δ by dsimp [s]; ring, abs_of_pos hδ]
          rw [hst] at hlip1
          have hup : profH n s - s * x.ofLp 2 ≤ M2 * δ := by
            have : profH n s - s * x.ofLp 2 = (profH n s - profH n (-1)) - δ * x.ofLp 2 := by
              rw [hzm1]; dsimp [s]; ring
            rw [this]
            calc (profH n s - profH n (-1)) - δ * x.ofLp 2
                ≤ |profH n s - profH n (-1)| + δ * |x.ofLp 2| := by
                  have := neg_le_abs (x.ofLp 2)
                  have := le_abs_self (profH n s - profH n (-1))
                  nlinarith
              _ ≤ M * δ + δ * |x.ofLp 2| := add_le_add_left hlip1 _
              _ ≤ M2 * δ := by dsimp [M2]; nlinarith
          have hlo : Real.sqrt δ * ρ ≤ Real.sqrt (1 - s ^ 2) * ρ := by
            refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hρp.le
            dsimp [s]; nlinarith
          have hcomb : Real.sqrt δ * ρ ≤ M2 * (Real.sqrt δ * Real.sqrt δ) := by
            rw [Real.mul_self_sqrt hδ.le]; linarith
          have hsd : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
          have hdiv : ρ ≤ M2 * Real.sqrt δ := le_of_mul_le_mul_left (by linarith) hsd
          have : M2 * Real.sqrt δ ≤ ρ / 2 := by
            calc M2 * Real.sqrt δ ≤ M2 * (ρ / (2 * M2)) := mul_le_mul_of_nonneg_left hδ2 hM2.le
              _ = ρ / 2 := by field_simp [hM2.ne']
          linarith
      rw [← hρ2, hρz, zero_pow (by norm_num)]; exact sq_nonneg _
  · rintro ⟨t, ht, hxz, hxy⟩
    have hr0 : 0 ≤ profR n t := mul_nonneg (Real.sqrt_nonneg _) (profA_pos hn ht).le
    by_cases hr : profR n t = 0
    · rw [hr, zero_pow (by norm_num)] at hxy
      have hx0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      have hxeq : x = surfPt n t 0 := by
        ext i; fin_cases i <;> simp [surfPt, mkR3, hr, hx0, hx1, hxz]
      rw [hxeq]; exact surfPt_mem_bodyK hn ht 0
    · have hrp : 0 < profR n t := lt_of_le_of_ne hr0 (Ne.symm hr)
      obtain ⟨φ, a, b, ha, hb, hab, hc0, hc1⟩ := disk_convex_comb hrp hxy
      have hcomb : a • surfPt n t φ + b • surfPt n t (φ + Real.pi) = x := by
        refine PiLp.ext fun i => ?_
        fin_cases i
        · exact hc0
        · exact hc1
        · change a * profZ n t + b * profZ n t = x.ofLp 2
          rw [← add_mul, hab, one_mul, hxz]
      rw [← hcomb]
      exact (isConvexBody_bodyK hn).2.1 (surfPt_mem_bodyK hn ht φ)
        (surfPt_mem_bodyK hn ht (φ + Real.pi)) ha hb hab

private lemma volume_disk_r2 {R : ℝ} (hR : 0 ≤ R) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} = ENNReal.ofReal (Real.pi * R ^ 2) := by
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  have hmp : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod
  have hpre : e ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} = Metric.closedBall (0 : ℂ) R := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, e,
      Complex.measurableEquivRealProd_apply, Complex.norm_def, Complex.normSq_apply]
    rw [Real.sqrt_le_left hR]; simp [sq]
  rw [← hmp.measure_preimage
    (isClosed_le (by fun_prop) continuous_const).measurableSet.nullMeasurableSet,
    hpre, Complex.volume_closedBall, ← ENNReal.ofReal_pow hR]
  rw [show (ENNReal.ofReal (R ^ 2)) * ↑NNReal.pi = ENNReal.ofReal (Real.pi * R ^ 2) by
    rw [show (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from
      (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm,
      ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]]

private lemma volume_bodyK {n : ℕ} (hn : 6 ≤ n) :
    (volume (bodyK n)).toReal =
      Real.pi * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * profA n t ^ 2 * profB n t := by
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  let e3 := MeasurableEquiv.funUnique (Fin 1) ℝ
  let E0 : (Fin 3 → ℝ) ≃ᵐ (ℝ × ℝ) × ℝ :=
    (e1.trans ((MeasurableEquiv.refl ℝ).prodCongr
      (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3)))).trans
      (MeasurableEquiv.prodAssoc).symm
  let E : R3 ≃ᵐ (ℝ × ℝ) × ℝ := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans E0
  have hmp : MeasurePreserving E volume volume := by
    have h0 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have h1 : MeasurePreserving e1 volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 : MeasurePreserving e2 volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have h3 : MeasurePreserving e3 volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    exact h0.trans ((h1.trans ((MeasurePreserving.id volume).prod
      (h2.trans ((MeasurePreserving.id volume).prod h3)))).trans
      (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm)
  have hE : ∀ x : R3, E x = ((x.ofLp 0, x.ofLp 1), x.ofLp 2) := fun _ => rfl
  let S : Set ((ℝ × ℝ) × ℝ) := E '' bodyK n
  have hSm : MeasurableSet S := by
    have hSeq : S = E.symm ⁻¹' bodyK n := by
      ext q; simp [S, ← E.eq_symm_apply]
    rw [hSeq]; exact E.symm.measurable (isConvexBody_bodyK hn).1.isClosed.measurableSet
  have hvolS : volume (bodyK n) = volume S := by
    have hpre : E ⁻¹' S = bodyK n := Set.preimage_image_eq _ E.injective
    rw [← hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  classical
  let gSlice : ℝ → ℝ := fun z =>
    if hz : z ∈ profZ n '' Set.Icc (-1 : ℝ) 1 then
      Real.pi * profR n ((Set.mem_image _ _ _).mp hz).choose ^ 2
    else 0
  have hslice : ∀ z : ℝ,
      volume {p : ℝ × ℝ | (p, z) ∈ S} =
        if z ∈ profZ n '' Set.Icc (-1 : ℝ) 1 then ENNReal.ofReal (gSlice z) else 0 := by
    intro z
    have hmem : ∀ p : ℝ × ℝ, (p, z) ∈ S ↔
        ∃ t ∈ Set.Icc (-1 : ℝ) 1, z = profZ n t ∧ p.1 ^ 2 + p.2 ^ 2 ≤ profR n t ^ 2 := by
      intro p
      constructor
      · rintro ⟨x, hx, hEx⟩
        rw [hE] at hEx
        have hx0 : x.ofLp 0 = p.1 := congr_arg (fun q : (ℝ × ℝ) × ℝ => q.1.1) hEx
        have hx1 : x.ofLp 1 = p.2 := congr_arg (fun q : (ℝ × ℝ) × ℝ => q.1.2) hEx
        have hx2 : x.ofLp 2 = z := congr_arg (fun q : (ℝ × ℝ) × ℝ => q.2) hEx
        obtain ⟨t, ht, htz, hxy⟩ := (mem_bodyK_iff hn x).mp hx
        exact ⟨t, ht, hx2.symm.trans htz, by rwa [← hx0, ← hx1]⟩
      · rintro ⟨t, ht, htz, hxy⟩
        refine ⟨mkR3 p.1 p.2 z, (mem_bodyK_iff hn _).mpr ⟨t, ht, htz, hxy⟩, rfl⟩
    by_cases hz : z ∈ profZ n '' Set.Icc (-1 : ℝ) 1
    · rw [if_pos hz]
      have hg : gSlice z = Real.pi * profR n ((Set.mem_image _ _ _).mp hz).choose ^ 2 :=
        dif_pos hz
      rw [hg]
      set t₀ := ((Set.mem_image _ _ _).mp hz).choose
      have ht₀ : t₀ ∈ Set.Icc (-1 : ℝ) 1 := ((Set.mem_image _ _ _).mp hz).choose_spec.1
      have hzt₀ : profZ n t₀ = z := ((Set.mem_image _ _ _).mp hz).choose_spec.2
      have hset : {p : ℝ × ℝ | (p, z) ∈ S} =
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ profR n t₀ ^ 2} := by
        ext p; change (p, z) ∈ S ↔ p.1 ^ 2 + p.2 ^ 2 ≤ profR n t₀ ^ 2
        rw [hmem]
        constructor
        · rintro ⟨t, ht, htz, hxy⟩
          have htt : t = t₀ := (strictMonoOn_profZ hn).injOn ht ht₀ (htz.symm.trans hzt₀.symm)
          rwa [htt] at hxy
        · intro hxy; exact ⟨t₀, ht₀, hzt₀.symm, hxy⟩
      rw [hset]
      exact volume_disk_r2 (R := profR n t₀) (mul_nonneg (Real.sqrt_nonneg _) (profA_pos hn ht₀).le)
    · rw [if_neg hz]
      have hset : {p : ℝ × ℝ | (p, z) ∈ S} = ∅ := by
        ext p; simp only [Set.mem_empty_iff_false, iff_false, hmem]
        rintro ⟨t, ht, htz, _⟩; exact hz ⟨t, ht, htz.symm⟩
      simp [hset]
  have hfub : volume S = ∫⁻ z : ℝ, volume {p : ℝ × ℝ | (p, z) ∈ S} ∂volume := by
    change (volume.prod volume) S = _
    rw [Measure.prod_apply_symm hSm]; rfl
  have himg_Z : profZ n '' Set.Icc (-1 : ℝ) 1 = Set.Icc (profZ n (-1)) (profZ n 1) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(strictMonoOn_profZ hn).monotoneOn ⟨by norm_num, by norm_num⟩ ht ht.1,
        (strictMonoOn_profZ hn).monotoneOn ht ⟨by norm_num, by norm_num⟩ ht.2⟩
    · intro z hz
      exact intermediate_value_Icc (by norm_num)
        (fun t _ => (hasDerivAt_profZ n t).continuousAt.continuousWithinAt) hz
  have hgSlice_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      gSlice (profZ n t) = Real.pi * ((1 - t ^ 2) * profA n t ^ 2) := by
    intro t ht
    have hz : profZ n t ∈ profZ n '' Set.Icc (-1 : ℝ) 1 := ⟨t, ht, rfl⟩
    have hg : gSlice (profZ n t) = Real.pi * profR n ((Set.mem_image _ _ _).mp hz).choose ^ 2 :=
      dif_pos hz
    rw [hg]
    have htt : ((Set.mem_image _ _ _).mp hz).choose = t :=
      (strictMonoOn_profZ hn).injOn ((Set.mem_image _ _ _).mp hz).choose_spec.1 ht
        ((Set.mem_image _ _ _).mp hz).choose_spec.2
    rw [htt]; dsimp [profR]
    rw [mul_pow, Real.sq_sqrt (by nlinarith [ht.1, ht.2])]
  have hlin : volume S =
      ∫⁻ z in profZ n '' Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (gSlice z) ∂volume := by
    rw [hfub]
    have hfn : (fun z : ℝ => volume {p : ℝ × ℝ | (p, z) ∈ S}) =
        (profZ n '' Set.Icc (-1 : ℝ) 1).indicator (fun z => ENNReal.ofReal (gSlice z)) := by
      ext z
      rw [hslice z]
      by_cases hz : z ∈ profZ n '' Set.Icc (-1 : ℝ) 1 <;> simp [hz]
    rw [hfn, lintegral_indicator (by rw [himg_Z]; exact measurableSet_Icc)]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (s := Set.Icc (-1 : ℝ) 1) (f := profZ n)
    (f' := fun t => (profB n t) • ContinuousLinearMap.id ℝ ℝ)
    measurableSet_Icc
    (fun t _ => ((hasDerivAt_profZ n t).hasFDerivAt.congr_fderiv
      (by ext; simp)).hasFDerivWithinAt)
    (strictMonoOn_profZ hn).injOn
    (fun z => ENNReal.ofReal (gSlice z))
  rw [hvolS, hlin, hjac]
  have hcongr : ∫⁻ t in Set.Icc (-1 : ℝ) 1,
      ENNReal.ofReal |((profB n t) • ContinuousLinearMap.id ℝ ℝ).det| *
        ENNReal.ofReal (gSlice (profZ n t)) ∂volume =
      ∫⁻ t in Set.Icc (-1 : ℝ) 1,
        ENNReal.ofReal (Real.pi * ((1 - t ^ 2) * profA n t ^ 2 * profB n t)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hdet : ((profB n t) • ContinuousLinearMap.id ℝ ℝ).det = profB n t := by
      change LinearMap.det ((profB n t) • LinearMap.id) = profB n t
      simp
    rw [hdet, abs_of_pos (profB_pos hn ht), hgSlice_eq t ht,
      ← ENNReal.ofReal_mul (profB_pos hn ht).le]
    congr 1; ring
  rw [hcongr]
  let F : ℝ → ℝ := fun t => Real.pi * ((1 - t ^ 2) * profA n t ^ 2 * profB n t)
  have hFc : Continuous F := by dsimp [F, profA, profB, fnA, fnB]; fun_prop
  have hFnn : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ F t := fun t ht =>
    mul_nonneg Real.pi_pos.le (mul_nonneg
      (mul_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg _)) (profB_pos hn ht).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hFc.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono hFnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hFnn),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul]

/-! ### Section 6: Asymptotic comparison of `V(K_n)^{1/3}` and `f_2(K_n)` and disproof -/

private lemma volume_bodyK_upper {n : ℕ} (hn : 6 ≤ n) :
    (volume (bodyK n)).toReal ≤ (4 * Real.pi / 3) * (1 - (3 / 4) * epsN n ^ 2) := by
  let ε := epsN n
  have hε : 0 < ε := epsN_pos (n := n) (by omega)
  have hexp : ∀ t : ℝ, (1 - t ^ 2) * profA n t ^ 2 * profB n t =
      (1 - t ^ 2) +
        ε * ((1 - t ^ 2) * (2 * fnA n t + fnB n t)) +
        ε ^ 2 * ((1 - t ^ 2) * (fnA n t ^ 2 + 2 * fnA n t * fnB n t)) +
        ε ^ 3 * ((1 - t ^ 2) * fnA n t ^ 2 * fnB n t) := fun t => by
    dsimp [profA, profB, ε]; ring
  have hI0 : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) = 4 / 3 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - t ^ 2) t := fun t => by
      exact ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 3)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have hI1 : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * (2 * fnA n t + fnB n t) = 0 := by
    let G1 : ℝ → ℝ := fun t => (1 - t ^ 2) * fnZ1 n t
    have hG1 : ∀ t : ℝ, HasDerivAt G1
        ((1 - t ^ 2) * (2 * fnA n t + fnB n t) - 2 * (legP n).eval t) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).congr_deriv (by ring)
      refine (h1.mul (hasDerivAt_fnZ1 n t)).congr_deriv ?_
      simp only [fnA, fnB, fnZ1]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
      (fun t _ => hG1 t)
      (Continuous.intervalIntegrable (by dsimp [fnA, fnB]; fun_prop) _ _)
    have hG10 : G1 1 - G1 (-1) = 0 := by simp [G1]
    have hp0 : ∫ t in (-1 : ℝ)..1, (legP n).eval t = 0 := by
      simpa [legP] using legP_integral_mul_of_ne (show 0 ≠ n by omega)
    rw [hG10, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by dsimp [fnA, fnB]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, hp0, mul_zero, sub_zero] at hftc
    exact hftc
  let L : ℝ := (n : ℝ) * ((n : ℝ) + 1)
  have hI2 : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * (fnA n t ^ 2 + 2 * fnA n t * fnB n t) =
      -(2 * (L - 2) / (2 * (n : ℝ) + 1)) := by
    let G2 : ℝ → ℝ := fun t => (1 - t ^ 2) * fnA n t * fnZ1 n t
    have hG2 : ∀ t : ℝ, HasDerivAt G2
        ((1 - t ^ 2) * (fnA n t ^ 2 + 2 * fnA n t * fnB n t) +
          (L - 2) * (legP n).eval t ^ 2) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        exact ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 2)).congr_deriv (by ring)
      have hA : HasDerivAt (fnA n) (-t * (legP n).derivative.derivative.eval t) t := by
        refine ((legP n).hasDerivAt t |>.sub
          ((hasDerivAt_id' t).mul ((legP n).derivative.hasDerivAt t))).congr_deriv (by ring)
      refine ((h1.mul hA).mul (hasDerivAt_fnZ1 n t)).congr_deriv ?_
      have hode := legP_ode_eval n t
      calc (-2 * t * fnA n t + (1 - t ^ 2) * (-t * (legP n).derivative.derivative.eval t)) *
              fnZ1 n t + (1 - t ^ 2) * fnA n t * fnB n t
          = (1 - t ^ 2) * (fnA n t ^ 2 + 2 * fnA n t * fnB n t) -
              (legP n).eval t *
                (2 * (legP n).eval t +
                  (1 - t ^ 2) * (legP n).derivative.derivative.eval t -
                  2 * t * (legP n).derivative.eval t) := by
            simp only [fnA, fnB, fnZ1]; ring
        _ = _ := by rw [hode]; dsimp [L]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -1) (b := 1)
      (fun t _ => hG2 t)
      (Continuous.intervalIntegrable (by dsimp [fnA, fnB]; fun_prop) _ _)
    have hG20 : G2 1 - G2 (-1) = 0 := by simp [G2]
    rw [hG20, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by dsimp [fnA, fnB]; fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, legP_integral_sq] at hftc
    have : (L - 2) * (2 / (2 * (n : ℝ) + 1)) = 2 * (L - 2) / (2 * (n : ℝ) + 1) := by ring
    linarith
  have hI3 : |∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * fnA n t ^ 2 * fnB n t| ≤
      48 * (n : ℝ) ^ 6 := by
    have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        |(1 - t ^ 2) * fnA n t ^ 2 * fnB n t| ≤ 24 * (n : ℝ) ^ 6 := fun t ht => by
      have ha := fnA_abs_le (n := n) (by omega) ht
      have hb := fnB_abs_le (n := n) (by omega) ht
      have h1mt : |1 - t ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [ht.1, ht.2])]; nlinarith [sq_nonneg t]
      have ha2 : fnA n t ^ 2 ≤ 4 * (n : ℝ) ^ 4 := by
        calc fnA n t ^ 2 = |fnA n t| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * (n : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
          _ = 4 * (n : ℝ) ^ 4 := by ring
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (fnA n t))]
      calc |1 - t ^ 2| * fnA n t ^ 2 * |fnB n t|
          ≤ (1 * (4 * (n : ℝ) ^ 4)) * (6 * (n : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul h1mt ha2 (sq_nonneg _) zero_le_one) hb
              (abs_nonneg _) (by positivity)
        _ = 24 * (n : ℝ) ^ 6 := by ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
      (C := 24 * (n : ℝ) ^ 6) fun t ht => by
        have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [Set.uIoc_of_le (by norm_num)] at ht; exact ⟨ht.1.le, ht.2⟩
        rw [Real.norm_eq_abs]; exact hpt t ht'
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    rw [abs_of_nonneg (by norm_num)]; linarith
  have hsplit : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * profA n t ^ 2 * profB n t =
      4 / 3 + ε ^ 2 * (-(2 * (L - 2) / (2 * (n : ℝ) + 1))) +
        ε ^ 3 * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * fnA n t ^ 2 * fnB n t := by
    simp_rw [hexp]
    have ci0 : IntervalIntegrable (fun t : ℝ => 1 - t ^ 2) volume (-1) 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have ci1 : IntervalIntegrable
        (fun t : ℝ => ε * ((1 - t ^ 2) * (2 * fnA n t + fnB n t))) volume (-1) 1 :=
      Continuous.intervalIntegrable (by dsimp [fnA, fnB]; fun_prop) _ _
    have ci2 : IntervalIntegrable
        (fun t : ℝ => ε ^ 2 * ((1 - t ^ 2) * (fnA n t ^ 2 + 2 * fnA n t * fnB n t)))
        volume (-1) 1 :=
      Continuous.intervalIntegrable (by dsimp [fnA, fnB]; fun_prop) _ _
    have ci3 : IntervalIntegrable
        (fun t : ℝ => ε ^ 3 * ((1 - t ^ 2) * fnA n t ^ 2 * fnB n t)) volume (-1) 1 :=
      Continuous.intervalIntegrable (by dsimp [fnA, fnB]; fun_prop) _ _
    rw [intervalIntegral.integral_add ((ci0.add ci1).add ci2) ci3,
      intervalIntegral.integral_add (ci0.add ci1) ci2,
      intervalIntegral.integral_add ci0 ci1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hI0, hI1, hI2, mul_zero, add_zero]
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL_ge : 2 ≤ 2 * (L - 2) / (2 * (n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp [L]; nlinarith
  have hcub : ε * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * fnA n t ^ 2 * fnB n t) ≤ 1 := by
    calc ε * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * fnA n t ^ 2 * fnB n t)
        ≤ ε * (48 * (n : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hI3) hε.le
      _ = 48 / 200 := by dsimp [ε, epsN]; field_simp
      _ ≤ 1 := by norm_num
  have hint_le : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * profA n t ^ 2 * profB n t ≤
      4 / 3 - ε ^ 2 := by
    rw [hsplit]
    have h1 : ε ^ 2 * (-(2 * (L - 2) / (2 * (n : ℝ) + 1))) ≤ -2 * ε ^ 2 := by
      nlinarith [sq_nonneg ε]
    have h2 : ε ^ 3 * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * fnA n t ^ 2 * fnB n t) ≤ ε ^ 2 := by
      calc ε ^ 3 * _ = ε ^ 2 * (ε * _) := by ring
        _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hcub (sq_nonneg ε)
        _ = ε ^ 2 := mul_one _
    linarith
  rw [volume_bodyK hn]
  calc Real.pi * (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * profA n t ^ 2 * profB n t)
      ≤ Real.pi * (4 / 3 - ε ^ 2) := mul_le_mul_of_nonneg_left hint_le Real.pi_pos.le
    _ = (4 * Real.pi / 3) * (1 - (3 / 4) * epsN n ^ 2) := by dsimp [ε]; ring

private lemma minGenWidth_bodyK_lower {n : ℕ} (hn : 6 ≤ n) :
    1 - epsN n * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)) ≤ minGenWidth muCE (bodyK n) := by
  let _ : IsProbabilityMeasure muCE := isProb_muCE
  have _ : Nonempty SO3 := ⟨idSO3⟩
  refine le_ciInf fun R => ?_
  dsimp only [dirWidth]
  have hfn : ∀ u : UnitSphere,
      supportHeight (bodyK n) (applyRot R u.1) =
        1 + epsN n * (legP n).eval ((applyRot R u.1).ofLp 2) := fun u =>
    supportHeight_bodyK hn (rotSphere R u)
  simp_rw [hfn]
  have hc : Continuous (fun u : UnitSphere => (legP n).eval ((applyRot R u.1).ofLp 2)) :=
    (legP n).continuous.comp
      (((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp ((applyRotLIE R).continuous.comp continuous_subtype_val))
  rw [integral_add (integrable_const 1)
    ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_muCE_rot_legP R (by omega)]
  have hR22 : R.1 2 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have : (rotSphere (invSO3 R) northPole).1.ofLp 2 = R.1 2 2 := by
      simp [rotSphere, applyRot, invSO3, northPole, mkR3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    rw [← this]; exact unitSphere_coord_mem_Icc _ 2
  have hp : -1 ≤ (legP n).eval (R.1 2 2) := (abs_le.mp (legP_abs_le_one n hR22)).1
  have hcoef : 0 ≤ epsN n * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)) :=
    mul_nonneg (epsN_pos (n := n) (by omega)).le (by positivity)
  have hmul : -(epsN n * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1))) ≤
      epsN n * (((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)) * (legP n).eval (R.1 2 2)) := by
    calc -(epsN n * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)))
        = epsN n * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)) * (-1) := by ring
      _ ≤ epsN n * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)) * (legP n).eval (R.1 2 2) :=
          mul_le_mul_of_nonneg_left hp hcoef
      _ = _ := by ring
  linarith

private lemma exp_beats_poly : ∀ n : ℕ, 6 ≤ n →
    800 * (n : ℝ) ^ 6 < (2 * (n : ℝ) + 1) * (16 : ℝ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hstep : ((k : ℝ) + 1) ^ 6 ≤ 16 * (k : ℝ) ^ 6 := by
        have h1 : (k : ℝ) + 1 ≤ (7 / 6 : ℝ) * (k : ℝ) := by linarith
        calc ((k : ℝ) + 1) ^ 6 ≤ ((7 / 6 : ℝ) * (k : ℝ)) ^ 6 :=
              pow_le_pow_left₀ (by positivity) h1 6
          _ = (7 / 6 : ℝ) ^ 6 * (k : ℝ) ^ 6 := mul_pow _ _ 6
          _ ≤ 16 * (k : ℝ) ^ 6 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      push_cast
      calc 800 * ((k : ℝ) + 1) ^ 6 ≤ 16 * (800 * (k : ℝ) ^ 6) := by linarith
        _ < 16 * ((2 * (k : ℝ) + 1) * (16 : ℝ) ^ k) := mul_lt_mul_of_pos_left ih (by norm_num)
        _ = (2 * (k : ℝ) + 1) * (16 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ (2 * ((k : ℝ) + 1) + 1) * (16 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma ratio_bodyK_lt {n : ℕ} (hn : 6 ≤ n) :
    generalizedWidthRatio muCE (bodyK n) < generalizedWidthRatio muCE unitBall := by
  let ε := epsN n
  have hε : 0 < ε := epsN_pos (n := n) (by omega)
  let δ : ℝ := ε * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h3δ : 3 * δ < (3 / 4) * ε ^ 2 := by
    have hexp := exp_beats_poly n hn
    have h4 : 4 * ((1 / 16 : ℝ) ^ n / (2 * (n : ℝ) + 1)) < ε := by
      dsimp [ε, epsN]
      rw [one_div_pow, div_div, mul_one_div,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hmul := mul_lt_mul_of_pos_left h4 hε
    dsimp [δ]; nlinarith
  have hε_small : ε < 1 / 2 := by
    dsimp [ε, epsN]
    have : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ_lt : δ < 1 / 2 := by nlinarith
  have hcube : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
    have : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
    nlinarith [sq_nonneg δ]
  have hw_lo : 1 - δ ≤ minGenWidth muCE (bodyK n) := minGenWidth_bodyK_lower hn
  have hw_pos : 0 < minGenWidth muCE (bodyK n) := by linarith
  have hvB : (volume unitBall).toReal = 4 * Real.pi / 3 := by
    rw [volume_unitBall_eq, ENNReal.toReal_ofReal (by positivity)]
  have hvB_pos : 0 < (volume unitBall).toReal := by rw [hvB]; positivity
  have hvol_lt : (volume (bodyK n)).toReal <
      (volume unitBall).toReal * minGenWidth muCE (bodyK n) ^ 3 := by
    calc (volume (bodyK n)).toReal
        ≤ (4 * Real.pi / 3) * (1 - (3 / 4) * ε ^ 2) := volume_bodyK_upper hn
      _ < (4 * Real.pi / 3) * (1 - 3 * δ) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ ≤ (4 * Real.pi / 3) * (1 - δ) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ (volume unitBall).toReal * minGenWidth muCE (bodyK n) ^ 3 := by
          rw [hvB]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hw_lo 3) (by positivity)
  have hvol_nn : 0 ≤ (volume (bodyK n)).toReal := ENNReal.toReal_nonneg
  have hrpow := Real.rpow_lt_rpow hvol_nn hvol_lt (by norm_num : (0 : ℝ) < 1 / 3)
  rw [Real.mul_rpow hvB_pos.le (pow_nonneg hw_pos.le 3),
    ← Real.rpow_natCast (minGenWidth muCE (bodyK n)) 3,
    ← Real.rpow_mul hw_pos.le] at hrpow
  norm_num at hrpow
  dsimp only [generalizedWidthRatio, volCubeRoot]
  rw [minGenWidth_unitBall, div_one, div_lt_iff₀ hw_pos]
  exact hrpow

theorem not_main : ¬ (type_of% @OMA.S_mo_86653.main) := by
  intro hmain
  obtain ⟨ε, hε, hmin⟩ := hmain muCE isProb_muCE zeroFirst_muCE nonzeroHarm_muCE
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 / ε) + 6)
  let n : ℕ := max 6 N
  have hn6 : 6 ≤ n := le_max_left _ _
  have hneps : epsN n < ε := by
    have hn_gt : 1 / ε < (n : ℝ) := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn6_ge : (n : ℝ) ≤ 200 * (n : ℝ) ^ 6 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 6 := le_self_pow₀ hn1 (by norm_num)
      linarith
    have hlt : 1 / ε < 200 * (n : ℝ) ^ 6 := lt_of_lt_of_le hn_gt hn6_ge
    dsimp [epsN]
    rw [one_div_lt (by positivity) hε]
    exact hlt
  have hdist : Metric.hausdorffDist (bodyK n) unitBall < ε :=
    (hausdorffDist_bodyK_le hn6).trans_lt hneps
  have hge := hmin (bodyK n) (isConvexBody_bodyK hn6) hdist
  exact (ratio_bodyK_lt hn6).not_ge hge

end Mo86653Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86653.main) :=
  Mo86653Proof.not_main
