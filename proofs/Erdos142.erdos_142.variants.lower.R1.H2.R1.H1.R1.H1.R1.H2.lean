import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Generalized von Neumann for four-term progressions, following Gowers.
Each Cauchy–Schwarz application eliminates one of the other linear forms.
See Ben Green, Montréal Notes on Quadratic Fourier Analysis, Proposition 1.11.
-/

namespace Erdos142VonNeumann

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

lemma shift_linear (a b x t s : K) :
    x - b * s + a * (t + s) = x + a * t + (a - b) * s := by ring

lemma shift_zero (b x s : K) : x - b * s = x + (-b) * s := by ring

def cube (f : K → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ u, ∑ x, delta u (delta t (delta s f)) x

lemma cube_reindex (f : K → ℝ) {b c e : K} (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    (∑ s, ∑ t, ∑ u, ∑ x, delta ((-e) * u) (delta ((-c) * t) (delta ((-b) * s) f)) x) =
      cube f := by
  unfold cube
  calc
    _ = ∑ s, ∑ t, ∑ u, ∑ x, delta ((-e) * u) (delta ((-c) * t) (delta s f)) x :=
      Equiv.sum_comp (Equiv.mulLeft₀ (-b) (neg_ne_zero.mpr hb))
        (fun s => ∑ t, ∑ u, ∑ x, delta ((-e) * u) (delta ((-c) * t) (delta s f)) x)
    _ = ∑ s, ∑ t, ∑ u, ∑ x, delta ((-e) * u) (delta t (delta s f)) x :=
      Finset.sum_congr rfl fun s _ => Equiv.sum_comp (Equiv.mulLeft₀ (-c) (neg_ne_zero.mpr hc))
        (fun t => ∑ u, ∑ x, delta ((-e) * u) (delta t (delta s f)) x)
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      Equiv.sum_comp (Equiv.mulLeft₀ (-e) (neg_ne_zero.mpr he))
        (fun u => ∑ x, delta u (delta t (delta s f)) x)

lemma cube_order (f : K → ℝ) : cube f =
    ∑ x, ∑ s, ∑ t, ∑ u, f x * f (x + s) * f (x + t) * f (x + s + t) *
      f (x + u) * f (x + s + u) * f (x + t + u) * f (x + s + t + u) := by
  unfold cube
  calc
    _ = ∑ s, ∑ t, ∑ x, ∑ u, delta u (delta t (delta s f)) x :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ x, ∑ t, ∑ u, delta u (delta t (delta s f)) x :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x, ∑ s, ∑ t, ∑ u, delta u (delta t (delta s f)) x := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [delta, add_left_comm, add_comm]
      ring

lemma fixed_zero (f g h i : K → ℝ) {b c e : K} (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) (hi : ∀ x, |i x| ≤ 1) :
    (∑ x, ∑ d, f x * g (x + b * d) * h (x + c * d) * i (x + e * d)) ^ 8 ≤
      (Fintype.card K : ℝ) ^ 12 * cube f := by
  let p : ℝ := Fintype.card K
  let L := ∑ x, ∑ d, f x * g (x + b * d) * h (x + c * d) * i (x + e * d)
  let A := fun s : K => ∑ x, ∑ d,
    delta ((-b) * s) f x * delta ((c - b) * s) h (x + c * d) *
      delta ((e - b) * s) i (x + e * d)
  let B := fun s t : K => ∑ x, ∑ d,
    delta ((-c) * t) (delta ((-b) * s) f) x *
      delta ((e - c) * t) (delta ((e - b) * s) i) (x + e * d)
  let C := fun s t u : K => ∑ x,
    delta ((-e) * u) (delta ((-c) * t) (delta ((-b) * s) f)) x
  have hp : 0 ≤ p := Nat.cast_nonneg _
  have hL : L ^ 2 ≤ p * ∑ s, A s := by
    have cs := cs_remove b g (fun x d => f x * h (x + c * d) * i (x + e * d)) hg
    convert cs using 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    · congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun d _ => ?_
      simp only [delta, shift_zero b x s, show x + (-b) * s + c * (d + s) =
        x + c * d + (c - b) * s by ring, show x + (-b) * s + e * (d + s) =
        x + e * d + (e - b) * s by ring]
      ring
  have hA (s : K) : A s ^ 2 ≤ p * ∑ t, B s t := by
    have cs := cs_remove c (delta ((c - b) * s) h)
      (fun x d => delta ((-b) * s) f x * delta ((e - b) * s) i (x + e * d))
      (delta_bounded hh _)
    convert cs using 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    · congr 1
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun d _ => ?_
      rw [shift_linear e c x d t, shift_zero c x t]
      simp only [delta]
      ring
  have hB (s t : K) : B s t ^ 2 ≤ p ^ 2 * ∑ u, C s t u := by
    have cs := cs_remove e (delta ((e - c) * t) (delta ((e - b) * s) i))
      (fun x _ => delta ((-c) * t) (delta ((-b) * s) f) x)
      (delta_bounded (delta_bounded hi _) _)
    have hrewrite : (∑ u, ∑ x, ∑ _d : K,
      delta ((-c) * t) (delta ((-b) * s) f) x *
        delta ((-c) * t) (delta ((-b) * s) f) (x - e * u)) = p * ∑ u, C s t u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [p, delta, shift_zero e x u, nsmul_eq_mul]
    calc
      B s t ^ 2 ≤ p * (∑ u, ∑ x, ∑ _d : K,
        delta ((-c) * t) (delta ((-b) * s) f) x *
          delta ((-c) * t) (delta ((-b) * s) f) (x - e * u)) := by
        simpa only [B, mul_comm] using cs
      _ = p ^ 2 * ∑ u, C s t u := by rw [hrewrite]; ring
  have hA_sum : (∑ s, A s) ^ 2 ≤ p ^ 2 * ∑ s, ∑ t, B s t := by
    calc
      _ ≤ p * ∑ s, A s ^ 2 := cs_sum A
      _ ≤ p * ∑ s, p * ∑ t, B s t :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hA s) hp
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hB_sum : (∑ s, ∑ t, B s t) ^ 2 ≤ p ^ 4 * ∑ s, ∑ t, ∑ u, C s t u := by
    calc
      _ ≤ p * ∑ s, (∑ t, B s t) ^ 2 := cs_sum _
      _ ≤ p * ∑ s, p * ∑ t, B s t ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => cs_sum (B s)) hp
      _ ≤ p * ∑ s, p * ∑ t, p ^ 2 * ∑ u, C s t u :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hB s t) hp) hp
      _ = _ := by simp only [← Finset.mul_sum]; ring
  have hL_four : L ^ 4 ≤ p ^ 4 * ∑ s, ∑ t, B s t := by
    calc
      _ = (L ^ 2) ^ 2 := by ring
      _ ≤ (p * ∑ s, A s) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hL _
      _ = p ^ 2 * (∑ s, A s) ^ 2 := by rw [mul_pow]
      _ ≤ p ^ 2 * (p ^ 2 * ∑ s, ∑ t, B s t) :=
        mul_le_mul_of_nonneg_left hA_sum (sq_nonneg _)
      _ = _ := by ring
  change L ^ 8 ≤ p ^ 12 * cube f
  calc
    _ = (L ^ 4) ^ 2 := by ring
    _ ≤ (p ^ 4 * ∑ s, ∑ t, B s t) ^ 2 := pow_le_pow_left₀ (by positivity) hL_four _
    _ = p ^ 8 * (∑ s, ∑ t, B s t) ^ 2 := by rw [mul_pow]; ring
    _ ≤ p ^ 8 * (p ^ 4 * ∑ s, ∑ t, ∑ u, C s t u) :=
      mul_le_mul_of_nonneg_left hB_sum (by positivity)
    _ = _ := by rw [show (∑ s, ∑ t, ∑ u, C s t u) = cube f from cube_reindex f hb hc he]; ring

lemma fixed_slope (a b c e : K) (f g h i : K → ℝ) (hb : b ≠ a) (hc : c ≠ a) (he : e ≠ a)
    (hg : ∀ x, |g x| ≤ 1) (hh : ∀ x, |h x| ≤ 1) (hi : ∀ x, |i x| ≤ 1) :
    (∑ x, ∑ d, f (x + a * d) * g (x + b * d) * h (x + c * d) * i (x + e * d)) ^ 8 ≤
      (Fintype.card K : ℝ) ^ 12 * cube f := by
  have ht := sum_shear (-a) (fun x d =>
    f (x + a * d) * g (x + b * d) * h (x + c * d) * i (x + e * d))
  rw [← ht]
  have hx (q x d : K) : x + (-a) * d + q * d = x + (q - a) * d := by ring
  simp only [hx, sub_self, zero_mul, add_zero]
  exact fixed_zero f g h i (sub_ne_zero.mpr hb) (sub_ne_zero.mpr hc) (sub_ne_zero.mpr he) hg hh hi

lemma arbitrary_slopes {p : ℕ} [Fact p.Prime] (c₀ c₁ c₂ c₃ : ZMod p)
    (h₀ : c₀ ≠ c₃) (h₁ : c₁ ≠ c₃) (h₂ : c₂ ≠ c₃)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ)
    (hf₀ : ∀ x, |f₀ x| ≤ 1) (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
        f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
  simpa only [ZMod.card, cube_order, mul_assoc, mul_left_comm, mul_comm] using
    fixed_slope c₃ c₀ c₁ c₂ f₃ f₀ f₁ f₂ h₀ h₁ h₂ hf₀ hf₁ hf₂

end Erdos142VonNeumann

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R1.H2 := by

  intro p hp c₀ c₁ c₂ c₃ _ _ h₀ _ h₁ h₂ f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂

  exact Erdos142VonNeumann.arbitrary_slopes c₀ c₁ c₂ c₃ h₀ h₁ h₂ f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂
