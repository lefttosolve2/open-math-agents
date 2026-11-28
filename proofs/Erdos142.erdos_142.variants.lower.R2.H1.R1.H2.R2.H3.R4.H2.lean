import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4
import Mathlib

/-!
Generalized von Neumann for affine forms over a finite field, following Gowers.
Each Cauchy–Schwarz application eliminates one of the other linear forms.
This adapts the kernel-checked inductive proof in PR #42197 to this target.
See Ben Green, Montréal Notes on Quadratic Fourier Analysis, Proposition 1.11.
-/

namespace Erdos142GeneralGowers

open Finset
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K]

lemma sum_shift (a : K) (F : K → ℝ) :
    (∑ x, F (x + a)) = ∑ x, F x :=
  Equiv.sum_comp (Equiv.addRight a) F

lemma sum_shear (a : K) (F : K → K → ℝ) :
    (∑ x, ∑ d, F (x + a * d) d) = ∑ x, ∑ d, F x d := by
  calc
    _ = ∑ d, ∑ x, F (x + a * d) d := Finset.sum_comm
    _ = ∑ d, ∑ x, F x d := Finset.sum_congr rfl fun d _ => sum_shift (a * d) (F · d)
    _ = _ := Finset.sum_comm

lemma cs_moment (b : K) (F : K → K → ℝ) :
    (∑ y, (∑ d, F (y - b * d) d) ^ 2) =
      ∑ h, ∑ x, ∑ d, F x d * F (x - b * h) (d + h) := by
  calc
    _ = ∑ y, ∑ d, ∑ e, F (y - b * d) d * F (y - b * e) e := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    _ = ∑ y, ∑ d, ∑ h, F (y - b * d) d * F (y - b * (d + h)) (d + h) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
      simpa only [add_comm d] using
        (sum_shift d (fun e => F (y - b * d) d * F (y - b * e) e)).symm
    _ = ∑ y, ∑ h, ∑ d, F (y - b * d) d * F (y - b * (d + h)) (d + h) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h, ∑ y, ∑ d, F (y - b * d) d * F (y - b * (d + h)) (d + h) :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun h _ => ?_
      calc
        _ = ∑ x, ∑ d, F (x + b * d - b * d) d * F (x + b * d - b * (d + h)) (d + h) :=
          (sum_shear b (fun y d => F (y - b * d) d * F (y - b * (d + h)) (d + h))).symm
        _ = _ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
          rw [add_sub_cancel_right, show x + b * d - b * (d + h) = x - b * h by ring]

lemma cs_remove (b : K) (g : K → ℝ) (F : K → K → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, ∑ d, g (x + b * d) * F x d) ^ 2 ≤
      (Fintype.card K : ℝ) * ∑ h, ∑ x, ∑ d, F x d * F (x - b * h) (d + h) := by
  have align : (∑ x, ∑ d, g (x + b * d) * F x d) = ∑ y, g y * ∑ d, F (y - b * d) d := by
    simpa only [add_sub_cancel_right, Finset.mul_sum] using
      (sum_shear b (fun y d => g y * F (y - b * d) d))
  have g_sq : (∑ y, (g y) ^ 2) ≤ (Fintype.card K : ℝ) := by
    calc
      _ ≤ ∑ _ : K, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h := abs_le.mp (hg y)
        nlinarith [mul_nonneg (show 0 ≤ 1 + g y by linarith [h.1])
          (show 0 ≤ 1 - g y by linarith [h.2])]
      _ = _ := by simp
  rw [align, ← cs_moment b F]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g _).trans
    (mul_le_mul_of_nonneg_right g_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma cs_sum {ι : Type*} [Fintype ι] (F : ι → ℝ) :
    (∑ i, F i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, F i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) F

def delta (t : K) (f : K → ℝ) (x : K) : ℝ := f x * f (x + t)

lemma delta_bounded {f : K → ℝ} (hf : ∀ x, |f x| ≤ 1) (t : K) (x : K) :
    |delta t f x| ≤ 1 := by
  rw [delta, abs_mul]
  simpa using mul_le_mul (hf x) (hf (x + t)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)


def cubeSum (s : ℕ) (f : K → ℝ) : ℝ :=
  ∑ x : K, ∑ h : Fin s → K, ∏ ω : Fin s → Bool,
    f (x + ∑ j : Fin s, if ω j then h j else 0)

def affineSum {s : ℕ} (c : Fin (s + 1) → K)
    (f : Fin (s + 1) → K → ℝ) : ℝ :=
  ∑ x : K, ∑ d : K, ∏ i : Fin (s + 1), f i (x + c i * d)

lemma cube_consing {s : ℕ} (f : K → ℝ) (x t : K) (h : Fin s → K) :
    (∏ ω : Fin (s + 1) → Bool,
      f (x + ∑ j : Fin (s + 1), if ω j then Fin.cons t h j else 0)) =
    ∏ ω : Fin s → Bool, delta t f (x + ∑ j : Fin s, if ω j then h j else 0) := by
  let g (ω : Fin (s + 1) → Bool) :=
    f (x + ∑ j : Fin (s + 1), if ω j then Fin.cons t h j else 0)
  have he := Equiv.prod_comp (Fin.consEquiv (fun _ : Fin (s + 1) => Bool)) g
  change (∏ ω : Bool × (Fin s → Bool), g (Fin.cons ω.1 ω.2)) = _ at he
  change (∏ ω, g ω) = _
  rw [← he, Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  simp only [g, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
    Bool.false_eq_true, Bool.true_eq, zero_add, delta]
  rw [show x + (t + ∑ j : Fin s, if ω j then h j else 0) =
    x + (∑ j : Fin s, if ω j then h j else 0) + t by ring, mul_comm]

lemma cube_succ (s : ℕ) (f : K → ℝ) :
    cubeSum (s + 1) f = ∑ t : K, cubeSum s (delta t f) := by
  unfold cubeSum
  calc
    _ = ∑ x : K, ∑ z : K × (Fin s → K), ∏ ω : Fin (s + 1) → Bool,
        f (x + ∑ j : Fin (s + 1), if ω j then Fin.cons z.1 z.2 j else 0) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => K))
        (fun h => ∏ ω : Fin (s + 1) → Bool, f (x + ∑ j, if ω j then h j else 0))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, cube_consing]
      exact Finset.sum_comm

lemma sum_power_two (s : ℕ) (H : K → ℝ) (hH : 0 ≤ ∑ t, H t) :
    (∑ t, H t) ^ (2 ^ s : ℕ) ≤
      (Fintype.card K : ℝ) ^ (2 ^ s - 1 : ℕ) * ∑ t, (H t) ^ (2 ^ s : ℕ) := by
  cases s with
  | zero => simp
  | succ s =>
    let q := 2 ^ (s + 1)
    have hq : 1 ≤ q := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have he : Even q := ⟨2 ^ s, by dsimp [q]; rw [pow_succ]; omega⟩
    have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset K) H hqr
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - ((1 : ℕ) : ℝ) := Nat.cast_sub hq
    rw [show (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) by simpa using hcast.symm] at h
    simp only [Real.rpow_natCast, Finset.card_univ, he.pow_abs] at h
    exact (pow_le_pow_left₀ hH
      (Finset.sum_le_sum fun t _ => le_abs_self (H t)) q).trans h

lemma pow_budget (s : ℕ) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ]
    omega

lemma exponent_succ (s : ℕ) :
    2 ^ s + (2 ^ s - 1) + (2 ^ (s + 1) - s - 1) = 2 ^ (s + 2) - (s + 1) - 1 := by
  have hs := pow_budget s
  have h₁ : 2 ^ (s + 1) = 2 ^ s * 2 := pow_succ _ _
  have h₂ : 2 ^ (s + 2) = 2 ^ (s + 1) * 2 := pow_succ _ _
  omega

end Erdos142GeneralGowers

namespace Erdos142GeneralGowers

open Finset

variable {K : Type*} [Field K] [Fintype K]

lemma generalized (s : ℕ) :
    ∀ (c : Fin (s + 1) → K), Function.Injective c →
    ∀ (f : Fin (s + 1) → K → ℝ),
      (∀ i : Fin s, ∀ x : K, |f i.castSucc x| ≤ 1) →
      affineSum c f ^ (2 ^ s : ℕ) ≤
        (Fintype.card K : ℝ) ^ (2 ^ (s + 1) - s - 1 : ℕ) * cubeSum s (f (Fin.last s)) := by
  induction s with
  | zero =>
    intro c _ f _
    have ha : affineSum c f = (Fintype.card K : ℝ) * ∑ x : K, f 0 x := by
      unfold affineSum
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      rw [Finset.sum_comm]
      simp_rw [sum_shift]
      simp
    have hc : cubeSum 0 (f 0) = ∑ x : K, f 0 x := by
      simp [cubeSum]
    simp [ha, hc]
  | succ s ih =>
    intro c hc f hf
    let n : ℝ := Fintype.card K
    have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    let c' (i : Fin (s + 1)) := c i.succ
    let F (x d : K) := ∏ i : Fin (s + 1), f i.succ (x + c' i * d)
    let g (t : K) (i : Fin (s + 1)) := delta ((c' i - c 0) * t) (f i.succ)
    let H (t : K) := affineSum c' (g t)
    have hL : affineSum c f = ∑ x : K, ∑ d : K, f 0 (x + c 0 * d) * F x d := by
      simp only [affineSum, Fin.prod_univ_succ, F, c']
    have hM :
        (∑ t : K, ∑ x : K, ∑ d : K, F x d * F (x - c 0 * t) (d + t)) =
          ∑ t : K, H t := by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun d _ => ?_
      change F x d * F (x - c 0 * t) (d + t) =
        ∏ i : Fin (s + 1), g t i (x + c' i * d)
      dsimp [F]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [g, delta]
      congr 2
      ring
    have hf0 : ∀ x : K, |f 0 x| ≤ 1 := by simpa using hf 0
    have hsquare := cs_remove (c 0) (f 0) F hf0
    rw [← hL, hM] at hsquare
    change affineSum c f ^ 2 ≤ n * ∑ t : K, H t at hsquare
    have hsum : 0 ≤ ∑ t : K, H t :=
      nonneg_of_mul_nonneg_right ((sq_nonneg (affineSum c f)).trans hsquare) hn
    have hc' : Function.Injective c' := fun _ _ h => Fin.succ_inj.mp (hc h)
    have hstep (t : K) : H t ^ (2 ^ s : ℕ) ≤
        n ^ (2 ^ (s + 1) - s - 1 : ℕ) * cubeSum s (g t (Fin.last s)) := by
      apply ih c' hc' (g t)
      intro i x
      apply delta_bounded
      exact hf i.succ
    have hlast : c (Fin.last (s + 1)) - c 0 ≠ 0 := by
      intro h
      have he := congrArg Fin.val (hc (sub_eq_zero.mp h))
      simp at he
    have hcube : (∑ t : K, cubeSum s (g t (Fin.last s))) =
        cubeSum (s + 1) (f (Fin.last (s + 1))) := by
      rw [cube_succ]
      exact Equiv.sum_comp (Equiv.mulLeft₀ (c (Fin.last (s + 1)) - c 0) hlast)
        (fun t => cubeSum s (delta t (f (Fin.last (s + 1)))))
    calc
      _ = (affineSum c f ^ 2) ^ (2 ^ s : ℕ) := by rw [← pow_mul, mul_comm 2, ← pow_succ]
      _ ≤ (n * ∑ t : K, H t) ^ (2 ^ s : ℕ) :=
        pow_le_pow_left₀ (sq_nonneg _) hsquare _
      _ = n ^ (2 ^ s : ℕ) * (∑ t : K, H t) ^ (2 ^ s : ℕ) := mul_pow _ _ _
      _ ≤ n ^ (2 ^ s : ℕ) * (n ^ (2 ^ s - 1 : ℕ) * ∑ t : K, H t ^ (2 ^ s : ℕ)) :=
        mul_le_mul_of_nonneg_left (sum_power_two s H hsum) (by positivity)
      _ ≤ n ^ (2 ^ s : ℕ) * (n ^ (2 ^ s - 1 : ℕ) *
          (n ^ (2 ^ (s + 1) - s - 1 : ℕ) * ∑ t : K, cubeSum s (g t (Fin.last s)))) := by
        gcongr
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ => hstep t
      _ = (n ^ (2 ^ s : ℕ) * n ^ (2 ^ s - 1 : ℕ) * n ^ (2 ^ (s + 1) - s - 1 : ℕ)) *
          (∑ t : K, cubeSum s (g t (Fin.last s))) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, exponent_succ, hcube]

end Erdos142GeneralGowers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R4.H2 := by
  intro s hs p _ c hc f hf
  have hbounded (i : Fin s) (x : ZMod p) : |f i.castSucc x| ≤ 1 :=
    hf i.castSucc i.isLt x
  have h := Erdos142GeneralGowers.generalized s c hc f hbounded
  have hpow : (2 ^ (s + 1) - s - 1 : ℕ) = 2 ^ (s + 1) - (s + 1) := by omega
  simpa [Erdos142GeneralGowers.affineSum, Erdos142GeneralGowers.cubeSum, ZMod.card, hpow] using h
