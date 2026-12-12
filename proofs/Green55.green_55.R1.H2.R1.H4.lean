import OMAReductions.R_Green55_green_55_R1_H2_R1
import Mathlib

-- Proof of Green55.green_55.R1.H2.R1.H4
-- Credit: @Oceanswave

/-!
# Proof of `Green55.green_55.R1.H2.R1.H4` (Scalar Approximation & Coset Stability)

Combines the cocycle stability theorem on cosets (`near_cosets`) with the scalar Fourier
approximation iteration (`scalar_approximation`) to approximate robustly nondegenerate scalar
functions in `L²` by bounded-cost linear combinations of bilinear-phase test functions.
-/

namespace OMA.Green55Proof

open scoped BigOperators Classical Matrix ComplexOrder
open Complex

section M1_Prelim

noncomputable def avg {α : Type*} [Fintype α] (f : α → ℂ) : ℂ :=
  Complex.ofReal ((Fintype.card α : ℝ)⁻¹) * ∑ x : α, f x

noncomputable def avgR {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x : α, f x

noncomputable def l2Sq {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  avgR (fun x => ‖f x‖ ^ 2)

noncomputable def l2Norm {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  Real.sqrt (l2Sq f)

lemma card_pos_real {α : Type*} [Fintype α] [Nonempty α] : (0 : ℝ) < (Fintype.card α : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma avgR_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avgR f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ => hf x)

lemma avgR_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avgR f ≤ avgR g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma avgR_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avgR (fun _ : α => c) = c := by
  unfold avgR
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (card_pos_real (α := α)).ne', one_mul]

lemma avgR_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    avgR (fun x => f x + g x) = avgR f + avgR g := by
  unfold avgR; rw [Finset.sum_add_distrib, mul_add]

lemma avgR_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    avgR (fun x => f x - g x) = avgR f - avgR g := by
  unfold avgR; rw [Finset.sum_sub_distrib, mul_sub]

lemma avgR_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    avgR (fun x => c * f x) = c * avgR f := by
  unfold avgR; rw [← Finset.mul_sum]; ring

lemma avgR_le_const {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) :
    avgR f ≤ c := by
  calc avgR f ≤ avgR (fun _ => c) := avgR_mono h
    _ = c := avgR_const c

lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) :
    avg (fun _ : α => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have h1 : Complex.ofReal ((Fintype.card α : ℝ)⁻¹) * (Fintype.card α : ℂ) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (card_pos_real (α := α)).ne', Complex.ofReal_one]
  rw [h1, one_mul]

lemma avg_add {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, mul_add]

lemma avg_sub {α : Type*} [Fintype α] (f g : α → ℂ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg; rw [Finset.sum_sub_distrib, mul_sub]

lemma avg_mul_left {α : Type*} [Fintype α] (c : ℂ) (f : α → ℂ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum]; ring

lemma avg_mul_right {α : Type*} [Fintype α] (f : α → ℂ) (c : ℂ) :
    avg (fun x => f x * c) = avg f * c := by
  unfold avg; rw [← Finset.sum_mul]; ring

lemma avg_conj {α : Type*} [Fintype α] (f : α → ℂ) :
    star (avg f) = avg (fun x => star (f x)) := by
  unfold avg
  rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, mul_comm]

lemma avg_re {α : Type*} [Fintype α] (f : α → ℂ) :
    (avg f).re = avgR (fun x => (f x).re) := by
  unfold avg avgR
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]

lemma norm_avg_le {α : Type*} [Fintype α] (f : α → ℂ) :
    ‖avg f‖ ≤ avgR (fun x => ‖f x‖) := by
  unfold avg avgR
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℂ) :
    avg f = avg (fun a => avg (fun b => f (a, b))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv, Complex.ofReal_mul]
  simp_rw [← Finset.mul_sum]
  ring

lemma avgR_prod {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avgR f = avgR (fun a => avgR (fun b => f (a, b))) := by
  unfold avgR
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_inv]
  simp_rw [← Finset.mul_sum]
  ring

lemma avg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℂ) :
    avg (fun a => avg (fun b => f a b)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma avgR_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avgR (fun a => avgR (fun b => f a b)) = avgR (fun b => avgR (fun a => f a b)) := by
  unfold avgR
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℂ) :
    avg (fun a => f (e a)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

lemma avgR_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avgR (fun a => f (e a)) = avgR f := by
  unfold avgR
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

lemma avg_shift {G : Type*} [Fintype G] [AddCommGroup G] (h : G) (f : G → ℂ) :
    avg (fun x => f (x + h)) = avg f :=
  avg_equiv (Equiv.addRight h) f

lemma avgR_shift {G : Type*} [Fintype G] [AddCommGroup G] (h : G) (f : G → ℝ) :
    avgR (fun x => f (x + h)) = avgR f :=
  avgR_equiv (Equiv.addRight h) f

lemma avgR_mul_le_sqrt {α : Type*} [Fintype α] (a b : α → ℝ) :
    avgR (fun x => a x * b x) ≤ Real.sqrt (avgR (fun x => a x ^ 2)) * Real.sqrt (avgR (fun x => b x ^ 2)) := by
  by_cases hne : IsEmpty α
  · simp [avgR]
  · have : Nonempty α := not_isEmpty_iff.mp hne
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) a b
    have hsq : (avgR (fun x => a x * b x)) ^ 2 ≤ avgR (fun x => a x ^ 2) * avgR (fun x => b x ^ 2) := by
      unfold avgR
      calc ((Fintype.card α : ℝ)⁻¹ * ∑ x, a x * b x) ^ 2
          = ((Fintype.card α : ℝ)⁻¹) ^ 2 * (∑ x, a x * b x) ^ 2 := by ring
        _ ≤ ((Fintype.card α : ℝ)⁻¹) ^ 2 * ((∑ x, a x ^ 2) * ∑ x, b x ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((Fintype.card α : ℝ)⁻¹ * ∑ x, a x ^ 2) * ((Fintype.card α : ℝ)⁻¹ * ∑ x, b x ^ 2) := by ring
    calc avgR (fun x => a x * b x)
        ≤ Real.sqrt ((avgR (fun x => a x * b x)) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (avgR (fun x => a x ^ 2) * avgR (fun x => b x ^ 2)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (avgR (fun x => a x ^ 2)) * Real.sqrt (avgR (fun x => b x ^ 2)) :=
          Real.sqrt_mul (avgR_nonneg fun x => sq_nonneg _) _

lemma l2Sq_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ l2Sq f :=
  avgR_nonneg fun _ => sq_nonneg _

lemma l2Norm_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {α : Type*} [Fintype α] (f : α → ℂ) : (l2Norm f) ^ 2 = l2Sq f :=
  Real.sq_sqrt (l2Sq_nonneg f)

lemma avgR_norm_le_l2Norm {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    avgR (fun x => ‖f x‖) ≤ l2Norm f := by
  have h := avgR_mul_le_sqrt (fun x : α => ‖f x‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, avgR_const, Real.sqrt_one] at h
  exact h

lemma norm_avg_le_l2Norm {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    ‖avg f‖ ≤ l2Norm f :=
  (norm_avg_le f).trans (avgR_norm_le_l2Norm f)

lemma norm_avg_sq_le_l2Sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℂ) :
    ‖avg f‖ ^ 2 ≤ l2Sq f := by
  rw [← l2Norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_avg_le_l2Norm f) 2

lemma norm_avg_mul_le {α : Type*} [Fintype α] (f g : α → ℂ) :
    ‖avg (fun x => f x * g x)‖ ≤ l2Norm f * l2Norm g := by
  calc ‖avg (fun x => f x * g x)‖
      ≤ avgR (fun x => ‖f x * g x‖) := norm_avg_le _
    _ = avgR (fun x => ‖f x‖ * ‖g x‖) := by simp_rw [norm_mul]
    _ ≤ Real.sqrt (avgR (fun x => ‖f x‖ ^ 2)) * Real.sqrt (avgR (fun x => ‖g x‖ ^ 2)) :=
        avgR_mul_le_sqrt _ _

lemma l2Norm_add_le {α : Type*} [Fintype α] (f g : α → ℂ) :
    l2Norm (fun x => f x + g x) ≤ l2Norm f + l2Norm g := by
  have hsq : l2Sq (fun x => f x + g x) ≤ (l2Norm f + l2Norm g) ^ 2 := by
    have h1 : ∀ x, ‖f x + g x‖ ^ 2 ≤ ‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2 := fun x => by
      have ht : ‖f x + g x‖ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
      nlinarith [norm_nonneg (f x + g x), norm_nonneg (f x), norm_nonneg (g x)]
    have hcs : avgR (fun x => ‖f x‖ * ‖g x‖) ≤ l2Norm f * l2Norm g :=
      avgR_mul_le_sqrt (fun x => ‖f x‖) (fun x => ‖g x‖)
    calc l2Sq (fun x => f x + g x)
        ≤ avgR (fun x => ‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2) := avgR_mono h1
      _ = l2Sq f + 2 * avgR (fun x => ‖f x‖ * ‖g x‖) + l2Sq g := by
          simp only [avgR_add, avgR_mul_left, l2Sq]
      _ ≤ l2Sq f + 2 * (l2Norm f * l2Norm g) + l2Sq g := by linarith
      _ = (l2Norm f + l2Norm g) ^ 2 := by rw [← l2Norm_sq f, ← l2Norm_sq g]; ring
  calc l2Norm (fun x => f x + g x)
      = Real.sqrt (l2Sq (fun x => f x + g x)) := rfl
    _ ≤ Real.sqrt ((l2Norm f + l2Norm g) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2Norm f + l2Norm g := Real.sqrt_sq (add_nonneg (l2Norm_nonneg f) (l2Norm_nonneg g))

lemma l2Norm_sub_trans {α : Type*} [Fintype α] (f g h : α → ℂ) :
    l2Norm (fun x => f x - h x) ≤ l2Norm (fun x => f x - g x) + l2Norm (fun x => g x - h x) := by
  have heq : (fun x => f x - h x) = (fun x => (f x - g x) + (g x - h x)) := by ext x; ring
  rw [heq]
  exact l2Norm_add_le _ _

lemma exists_le_avgR {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x : α, f x ≤ avgR f := by
  by_contra h
  push Not at h
  have hsum : ∑ x : α, avgR f < ∑ x : α, f x :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun x _ => h x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold avgR at hsum
  have hne : (Fintype.card α : ℝ) ≠ 0 := (card_pos_real (α := α)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hsum
  exact lt_irrefl _ hsum

lemma exists_ge_avgR {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ x : α, avgR f ≤ f x := by
  obtain ⟨x, hx⟩ := exists_le_avgR (fun x : α => -f x)
  refine ⟨x, ?_⟩
  have hneg : avgR (fun y : α => -f y) = -avgR f := by
    unfold avgR; rw [Finset.sum_neg_distrib, mul_neg]
  linarith

lemma markov_avgR {α : Type*} [Fintype α] {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    avgR (fun x => if t ≤ f x then (1 : ℝ) else 0) ≤ avgR f / t := by
  rw [le_div_iff₀ ht, mul_comm, ← avgR_mul_left]
  refine avgR_mono fun x => ?_
  split_ifs with hle
  · linarith
  · rw [mul_zero]; exact hf x

def rectProd {A B : Type*} (g : A × B → ℂ) (a₀ a₁ : A) (b₀ b₁ : B) : ℂ :=
  g (a₀, b₀) * star (g (a₀, b₁)) * star (g (a₁, b₀)) * g (a₁, b₁)

noncomputable def box4 {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) : ℝ :=
  (avg (fun w : (A × A) × (B × B) => rectProd g w.1.1 w.1.2 w.2.1 w.2.2)).re

lemma box4_eq_avgR_sq {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    box4 g = avgR (fun b : B × B => ‖avg (fun a : A => g (a, b.1) * star (g (a, b.2)))‖ ^ 2) := by
  unfold box4
  have h1 : avg (fun w : (A × A) × (B × B) => rectProd g w.1.1 w.1.2 w.2.1 w.2.2) =
      avg (fun b : B × B =>
        avg (fun a₀ : A => g (a₀, b.1) * star (g (a₀, b.2))) *
        star (avg (fun a₁ : A => g (a₁, b.1) * star (g (a₁, b.2))))) := by
    rw [avg_prod, avg_comm]
    congr 1; ext b
    rw [avg_prod, avg_conj, ← avg_mul_right]
    congr 1; ext a₀
    rw [← avg_mul_left]
    congr 1; ext a₁
    unfold rectProd
    rw [star_mul', star_star]
    ring
  rw [h1, avg_re]
  congr 1; ext b
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma box4_nonneg {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) : 0 ≤ box4 g := by
  rw [box4_eq_avgR_sq]
  exact avgR_nonneg fun _ => sq_nonneg _

lemma box4_le_one {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {g : A × B → ℂ} (hg : ∀ z, ‖g z‖ ≤ 1) : box4 g ≤ 1 := by
  rw [box4_eq_avgR_sq]
  refine avgR_le_const fun b => ?_
  have h : ‖avg (fun a : A => g (a, b.1) * star (g (a, b.2)))‖ ≤ 1 := by
    calc ‖avg (fun a : A => g (a, b.1) * star (g (a, b.2)))‖
        ≤ avgR (fun a : A => ‖g (a, b.1) * star (g (a, b.2))‖) := norm_avg_le _
      _ ≤ 1 := avgR_le_const fun a => by
          rw [norm_mul, norm_star]
          exact mul_le_one₀ (hg _) (norm_nonneg _) (hg _)
  nlinarith [norm_nonneg (avg (fun a : A => g (a, b.1) * star (g (a, b.2))))]

lemma box4_conj {A B : Type*} [Fintype A] [Fintype B] (g : A × B → ℂ) :
    box4 (fun z => star (g z)) = box4 g := by
  unfold box4
  have h : (fun w : (A × A) × (B × B) => rectProd (fun z => star (g z)) w.1.1 w.1.2 w.2.1 w.2.2) =
      (fun w => star (rectProd g w.1.1 w.1.2 w.2.1 w.2.2)) := by
    ext w; unfold rectProd; simp only [star_mul', star_star]
  rw [h, ← avg_conj, Complex.star_def, Complex.conj_re]

lemma box4_eq_boxNorm4 {G : Type*} [Fintype G] (g : G × G → ℂ) :
    box4 g = Green55.boxNorm4 g := by
  unfold box4 Green55.boxNorm4 avg
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hcard : (Fintype.card ((G × G) × (G × G)) : ℝ) = (Nat.card G : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul]
    ring
  rw [hcard, one_div]
  congr 2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rfl

private lemma box4_cross_cs {X₀ X₁ Y : Type*} [Fintype X₀] [Fintype X₁] [Fintype Y]
    (u : X₀ × Y → ℂ) (v : X₁ × Y → ℂ) :
    (l2Sq (fun x : X₀ × X₁ => avg (fun y : Y => u (x.1, y) * star (v (x.2, y))))) ^ 2 ≤
      box4 u * box4 v := by
  have hexp : l2Sq (fun x : X₀ × X₁ => avg (fun y : Y => u (x.1, y) * star (v (x.2, y)))) =
      (avg (fun y : Y × Y =>
        avg (fun x₀ : X₀ => u (x₀, y.1) * star (u (x₀, y.2))) *
        avg (fun x₁ : X₁ => star (v (x₁, y.1)) * v (x₁, y.2)))).re := by
    unfold l2Sq
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hns]
    rw [← avg_re]
    congr 1
    have hlhs : avg (fun x : X₀ × X₁ =>
          avg (fun y₁ : Y => u (x.1, y₁) * star (v (x.2, y₁))) *
          star (avg (fun y₂ : Y => u (x.1, y₂) * star (v (x.2, y₂))))) =
        avg (fun x : X₀ × X₁ => avg (fun y : Y × Y =>
          (u (x.1, y.1) * star (u (x.1, y.2))) * (star (v (x.2, y.1)) * v (x.2, y.2)))) := by
      congr 1; ext x
      rw [avg_conj, avg_prod, ← avg_mul_right]
      congr 1; ext y₁
      rw [← avg_mul_left]
      congr 1; ext y₂
      rw [star_mul', star_star]; ring
    rw [hlhs, avg_comm]
    congr 1; ext y
    rw [avg_prod, ← avg_mul_right]
    congr 1; ext x₀
    rw [← avg_mul_left]
  have hle : l2Sq (fun x : X₀ × X₁ => avg (fun y : Y => u (x.1, y) * star (v (x.2, y)))) ≤
      l2Norm (fun y : Y × Y => avg (fun x₀ : X₀ => u (x₀, y.1) * star (u (x₀, y.2)))) *
      l2Norm (fun y : Y × Y => avg (fun x₁ : X₁ => star (v (x₁, y.1)) * v (x₁, y.2))) := by
    rw [hexp]
    exact (Complex.re_le_norm _).trans (norm_avg_mul_le _ _)
  have hsq := pow_le_pow_left₀ (l2Sq_nonneg _) hle 2
  rw [mul_pow, l2Norm_sq, l2Norm_sq] at hsq
  have hbu : l2Sq (fun y : Y × Y => avg (fun x₀ : X₀ => u (x₀, y.1) * star (u (x₀, y.2)))) = box4 u := by
    rw [box4_eq_avgR_sq]; rfl
  have hbv : l2Sq (fun y : Y × Y => avg (fun x₁ : X₁ => star (v (x₁, y.1)) * v (x₁, y.2))) = box4 v := by
    rw [box4_eq_avgR_sq]
    unfold l2Sq
    congr 1; ext y
    have hconj : avg (fun x₁ : X₁ => star (v (x₁, y.1)) * v (x₁, y.2)) =
        star (avg (fun x₁ : X₁ => v (x₁, y.1) * star (v (x₁, y.2)))) := by
      rw [avg_conj]; congr 1; ext x₁; rw [star_mul', star_star]
    dsimp only
    rw [hconj, norm_star]
  rwa [hbu, hbv] at hsq

lemma rect_cauchy_schwarz {A₀ A₁ B₀ B₁ : Type*} [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁]
    (g₀₀ : A₀ × B₀ → ℂ) (g₀₁ : A₀ × B₁ → ℂ) (g₁₀ : A₁ × B₀ → ℂ) (g₁₁ : A₁ × B₁ → ℂ) :
    ‖avg (fun w : (A₀ × A₁) × (B₀ × B₁) =>
        g₀₀ (w.1.1, w.2.1) * star (g₀₁ (w.1.1, w.2.2)) *
        star (g₁₀ (w.1.2, w.2.1)) * g₁₁ (w.1.2, w.2.2))‖ ^ 4 ≤
      box4 g₀₀ * box4 g₀₁ * box4 g₁₀ * box4 g₁₁ := by
  let S₀ : A₀ × A₁ → ℂ := fun a => avg (fun b₀ : B₀ => g₀₀ (a.1, b₀) * star (g₁₀ (a.2, b₀)))
  let S₁ : A₀ × A₁ → ℂ := fun a => avg (fun b₁ : B₁ => star (g₀₁ (a.1, b₁)) * g₁₁ (a.2, b₁))
  have hsplit : avg (fun w : (A₀ × A₁) × (B₀ × B₁) =>
      g₀₀ (w.1.1, w.2.1) * star (g₀₁ (w.1.1, w.2.2)) *
      star (g₁₀ (w.1.2, w.2.1)) * g₁₁ (w.1.2, w.2.2)) =
      avg (fun a : A₀ × A₁ => S₀ a * S₁ a) := by
    rw [avg_prod]
    congr 1; ext a
    rw [avg_prod]
    dsimp only [S₀, S₁]
    rw [← avg_mul_right]
    congr 1; ext b₀
    rw [← avg_mul_left]
    congr 1; ext b₁; ring
  have h1 : ‖avg (fun a : A₀ × A₁ => S₀ a * S₁ a)‖ ^ 2 ≤ l2Sq S₀ * l2Sq S₁ := by
    have hcs := norm_avg_mul_le S₀ S₁
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, l2Norm_sq, l2Norm_sq] at hsq
    exact hsq
  have hS₀ : (l2Sq S₀) ^ 2 ≤ box4 g₀₀ * box4 g₁₀ := box4_cross_cs g₀₀ g₁₀
  have hS₁ : (l2Sq S₁) ^ 2 ≤ box4 g₀₁ * box4 g₁₁ := by
    have h := box4_cross_cs (fun z => star (g₀₁ z)) (fun z => star (g₁₁ z))
    have heq : (fun x : A₀ × A₁ => avg (fun y : B₁ => star (g₀₁ (x.1, y)) * star (star (g₁₁ (x.2, y))))) = S₁ := by
      ext x; dsimp only [S₁]; simp only [star_star]
    rw [heq, box4_conj, box4_conj] at h
    exact h
  rw [hsplit]
  calc ‖avg (fun a : A₀ × A₁ => S₀ a * S₁ a)‖ ^ 4
      = (‖avg (fun a : A₀ × A₁ => S₀ a * S₁ a)‖ ^ 2) ^ 2 := by ring
    _ ≤ (l2Sq S₀ * l2Sq S₁) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (l2Sq S₀) ^ 2 * (l2Sq S₁) ^ 2 := by ring
    _ ≤ (box4 g₀₀ * box4 g₁₀) * (box4 g₀₁ * box4 g₁₁) :=
        mul_le_mul hS₀ hS₁ (sq_nonneg _) (mul_nonneg (box4_nonneg _) (box4_nonneg _))
    _ = box4 g₀₀ * box4 g₀₁ * box4 g₁₀ * box4 g₁₁ := by ring

lemma box4_pair_bound {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (g : A × B → ℂ) {u : A → ℂ} {v : B → ℂ} (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ b, ‖v b‖ ≤ 1) :
    ‖avg (fun z : A × B => g z * u z.1 * v z.2)‖ ^ 4 ≤ box4 g := by
  have h1 : ‖avg (fun z : A × B => g z * u z.1 * v z.2)‖ ^ 2 ≤
      l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b)) := by
    rw [avg_prod]
    have hpull : avg (fun a : A => avg (fun b : B => g (a, b) * u a * v b)) =
        avg (fun a : A => u a * avg (fun b : B => g (a, b) * v b)) := by
      congr 1; ext a; rw [← avg_mul_left]; congr 1; ext b; ring
    rw [hpull]
    have hcs := norm_avg_mul_le u (fun a : A => avg (fun b : B => g (a, b) * v b))
    have hu2 : l2Sq u ≤ 1 := avgR_le_const fun a => by nlinarith [hu a, norm_nonneg (u a)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, l2Norm_sq, l2Norm_sq] at hsq
    calc ‖avg (fun a : A => u a * avg (fun b : B => g (a, b) * v b))‖ ^ 2
        ≤ l2Sq u * l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b)) := hsq
      _ ≤ 1 * l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b)) :=
          mul_le_mul_of_nonneg_right hu2 (l2Sq_nonneg _)
      _ = l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b)) := one_mul _
  have h2 : (l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b))) ^ 2 ≤ box4 g := by
    have hexp : l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b)) =
        (avg (fun b : B × B => (v b.1 * star (v b.2)) *
          avg (fun a : A => g (a, b.1) * star (g (a, b.2))))).re := by
      unfold l2Sq
      have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hns]
      rw [← avg_re]
      congr 1
      have hinner : avg (fun a : A =>
            avg (fun b₁ : B => g (a, b₁) * v b₁) * star (avg (fun b₂ : B => g (a, b₂) * v b₂))) =
          avg (fun a : A => avg (fun b : B × B =>
            (v b.1 * star (v b.2)) * (g (a, b.1) * star (g (a, b.2))))) := by
        congr 1; ext a
        rw [avg_conj, avg_prod, ← avg_mul_right]
        congr 1; ext b₁
        rw [← avg_mul_left]
        congr 1; ext b₂
        rw [star_mul']; ring
      rw [hinner, avg_comm]
      congr 1; ext b
      rw [avg_mul_left]
    have hle : l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b)) ≤
        l2Norm (fun b : B × B => avg (fun a : A => g (a, b.1) * star (g (a, b.2)))) := by
      rw [hexp]
      calc (avg (fun b : B × B => (v b.1 * star (v b.2)) *
              avg (fun a : A => g (a, b.1) * star (g (a, b.2))))).re
          ≤ ‖avg (fun b : B × B => (v b.1 * star (v b.2)) *
              avg (fun a : A => g (a, b.1) * star (g (a, b.2))))‖ := Complex.re_le_norm _
        _ ≤ l2Norm (fun b : B × B => v b.1 * star (v b.2)) *
            l2Norm (fun b : B × B => avg (fun a : A => g (a, b.1) * star (g (a, b.2)))) :=
            norm_avg_mul_le _ _
        _ ≤ 1 * l2Norm (fun b : B × B => avg (fun a : A => g (a, b.1) * star (g (a, b.2)))) := by
            refine mul_le_mul_of_nonneg_right ?_ (l2Norm_nonneg _)
            rw [l2Norm, ← Real.sqrt_one]
            refine Real.sqrt_le_sqrt (avgR_le_const fun b => ?_)
            have hvb : ‖v b.1 * star (v b.2)‖ ≤ 1 := by
              rw [norm_mul, norm_star]; exact mul_le_one₀ (hv _) (norm_nonneg _) (hv _)
            nlinarith [norm_nonneg (v b.1 * star (v b.2))]
        _ = _ := one_mul _
    have hsq := pow_le_pow_left₀ (l2Sq_nonneg _) hle 2
    rw [l2Norm_sq] at hsq
    rw [box4_eq_avgR_sq]
    exact hsq
  calc ‖avg (fun z : A × B => g z * u z.1 * v z.2)‖ ^ 4
      = (‖avg (fun z : A × B => g z * u z.1 * v z.2)‖ ^ 2) ^ 2 := by ring
    _ ≤ (l2Sq (fun a : A => avg (fun b : B => g (a, b) * v b))) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ box4 g := h2

def Tshift {G : Type*} [AddCommGroup G] (h : G) (z : G × G) : G × G :=
  (z.1 + h, z.2 + h)

lemma Tshift_zero {G : Type*} [AddCommGroup G] (z : G × G) : Tshift 0 z = z := by
  simp [Tshift]

lemma Tshift_add {G : Type*} [AddCommGroup G] (h k : G) (z : G × G) :
    Tshift h (Tshift k z) = Tshift (h + k) z := by
  ext <;> dsimp [Tshift] <;> abel

lemma Tshift_diff {G : Type*} [AddCommGroup G] (h : G) (z : G × G) :
    (Tshift h z).1 - (Tshift h z).2 = z.1 - z.2 := by
  simp [Tshift, add_sub_add_right_eq_sub]

noncomputable def betaVal {G : Type*} [Fintype G] [AddCommGroup G] (g : G × G → ℂ) : ℝ :=
  avgR (fun h : G => box4 (fun z => g z * star (g (Tshift h z))))

lemma betaVal_nonneg {G : Type*} [Fintype G] [AddCommGroup G] (g : G × G → ℂ) :
    0 ≤ betaVal g :=
  avgR_nonneg fun _ => box4_nonneg _

lemma betaVal_le_one {G : Type*} [Fintype G] [AddCommGroup G] [Nonempty G]
    {g : G × G → ℂ} (hg : ∀ z, ‖g z‖ ≤ 1) : betaVal g ≤ 1 :=
  avgR_le_const fun h => box4_le_one fun z => by
    rw [norm_mul, norm_star]; exact mul_le_one₀ (hg _) (norm_nonneg _) (hg _)

lemma betaVal_eq_hyp {p n : ℕ} [Fact p.Prime] (f : 𝔽 p n × 𝔽 p n → ℂ) :
    betaVal f = (1 / (p ^ n : ℝ)) *
      ∑ h : 𝔽 p n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) := by
  unfold betaVal avgR
  have hcard : (Fintype.card (𝔽 p n) : ℝ) = (p ^ n : ℝ) := by
    simp [𝔽, ZMod.card]
  rw [hcard, one_div]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp only
  rw [box4_eq_boxNorm4]
  rfl

def rectShift {G : Type*} [AddCommGroup G] (h : G) (w : (G × G) × (G × G)) : (G × G) × (G × G) :=
  ((w.1.1 + h, w.1.2 + h), (w.2.1 + h, w.2.2 + h))

noncomputable def diagAvgRect {G : Type*} [Fintype G] [AddCommGroup G]
    (F : (G × G) × (G × G) → ℂ) (w : (G × G) × (G × G)) : ℂ :=
  avg (fun h : G => F (rectShift h w))

lemma diagAvgRect_shift {G : Type*} [Fintype G] [AddCommGroup G]
    (F : (G × G) × (G × G) → ℂ) (k : G) (w : (G × G) × (G × G)) :
    diagAvgRect F (rectShift k w) = diagAvgRect F w := by
  unfold diagAvgRect
  have h : (fun h : G => F (rectShift h (rectShift k w))) =
      (fun h : G => F (rectShift (h + k) w)) := by
    ext h
    have hpt : rectShift h (rectShift k w) = rectShift (h + k) w := by
      dsimp only [rectShift]
      congr 1 <;> congr 1 <;> abel
    rw [hpt]
  rw [h]
  exact avg_shift k (fun h => F (rectShift h w))

lemma betaVal_eq_l2Sq_diagAvg {G : Type*} [Fintype G] [AddCommGroup G] (g : G × G → ℂ) :
    betaVal g = l2Sq (diagAvgRect (fun w => rectProd g w.1.1 w.1.2 w.2.1 w.2.2)) := by
  let R : (G × G) × (G × G) → ℂ := fun w => rectProd g w.1.1 w.1.2 w.2.1 w.2.2
  have h1 : betaVal g = (avg (fun w => R w * star (diagAvgRect R w))).re := by
    unfold betaVal box4
    rw [← avg_re, avg_comm]
    congr 1; congr 1; ext w
    unfold diagAvgRect
    rw [avg_conj, ← avg_mul_left]
    congr 1; ext h
    dsimp only [R, rectProd, rectShift, Tshift]
    simp only [star_mul', star_star]
    ring
  have h2 : avg (fun w => R w * star (diagAvgRect R w)) =
      avg (fun w => diagAvgRect R w * star (diagAvgRect R w)) := by
    have hshift : ∀ h : G, avg (fun w => R (rectShift h w) * star (diagAvgRect R w)) =
        avg (fun w => R w * star (diagAvgRect R w)) := fun h => by
      have heq : (fun w => R (rectShift h w) * star (diagAvgRect R w)) =
          (fun w => R (rectShift h w) * star (diagAvgRect R (rectShift h w))) := by
        ext w; rw [diagAvgRect_shift]
      rw [heq]
      let e : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
        { toFun := rectShift h
          invFun := rectShift (-h)
          left_inv := fun w => by cases w with | mk a b => cases a; cases b; simp [rectShift]
          right_inv := fun w => by cases w with | mk a b => cases a; cases b; simp [rectShift] }
      exact avg_equiv e (fun w => R w * star (diagAvgRect R w))
    have havg : avg (fun h : G => avg (fun w => R (rectShift h w) * star (diagAvgRect R w))) =
        avg (fun w => R w * star (diagAvgRect R w)) := by
      simp_rw [hshift]
      exact avg_const _
    rw [← havg, avg_comm]
    congr 1; ext w
    rw [avg_mul_right]
    rfl
  rw [h1, h2, avg_re]
  unfold l2Sq
  congr 1; ext w
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma sample_hilbert_avg {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (X : Ω → ι → ℂ) {B : ℝ} (hB : avgR (fun ω => ∑ i, μ i * ‖X ω i‖ ^ 2) ≤ B)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ ωs : Fin q → Ω,
      ∑ i : ι, μ i * ‖Complex.ofReal ((q : ℝ)⁻¹) * (∑ t : Fin q, X (ωs t) i) - avg (fun ω => X ω i)‖ ^ 2 ≤
        B / (q : ℝ) := by
  let Y : Ω → ι → ℂ := fun ω i => X ω i - avg (fun ω' => X ω' i)
  have hY0 : ∀ i : ι, avg (fun ω => Y ω i) = 0 := fun i => by
    dsimp only [Y]; rw [avg_sub, avg_const, sub_self]
  have hY_var : ∀ i : ι, avgR (fun ω => ‖Y ω i‖ ^ 2) ≤ avgR (fun ω => ‖X ω i‖ ^ 2) := fun i => by
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    let m := avg (fun ω' => X ω' i)
    have hdiff : avgR (fun ω => ‖X ω i‖ ^ 2) - avgR (fun ω => ‖Y ω i‖ ^ 2) = ‖m‖ ^ 2 := by
      rw [← avgR_sub]
      have hterm : ∀ ω, ‖X ω i‖ ^ 2 - ‖Y ω i‖ ^ 2 =
          (X ω i * star m + m * star (X ω i) - m * star m).re := fun ω => by
        dsimp only [Y, m]
        rw [hns (X ω i), hns (X ω i - avg (fun ω' => X ω' i)), ← Complex.sub_re]
        congr 1
        rw [star_sub]; ring
      simp_rw [hterm]
      rw [← avg_re, avg_sub, avg_add, avg_mul_right, avg_mul_left, avg_conj, avg_const]
      have hm_eq : avg (fun ω => X ω i) = m := rfl
      have hms_eq : avg (fun ω => star (X ω i)) = star m := (avg_conj (fun ω => X ω i)).symm
      rw [hm_eq, hms_eq]
      have hsimp : m * star m + m * star m - m * star m = m * star m := by ring
      rw [hsimp, ← hns]
    linarith [sq_nonneg ‖m‖]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let E : (Fin q → Ω) → ℝ := fun ωs =>
    ∑ i : ι, μ i * ‖Complex.ofReal ((q : ℝ)⁻¹) * (∑ t : Fin q, X (ωs t) i) - avg (fun ω => X ω i)‖ ^ 2
  have hE_eq : ∀ ωs : Fin q → Ω,
      E ωs = (q : ℝ)⁻¹ ^ 2 * ∑ i : ι, μ i * ‖∑ t : Fin q, Y (ωs t) i‖ ^ 2 := fun ωs => by
    dsimp only [E]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiff : Complex.ofReal ((q : ℝ)⁻¹) * (∑ t : Fin q, X (ωs t) i) - avg (fun ω => X ω i) =
        Complex.ofReal ((q : ℝ)⁻¹) * ∑ t : Fin q, Y (ωs t) i := by
      dsimp only [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc]
      have h1 : Complex.ofReal ((q : ℝ)⁻¹) * (q : ℂ) = 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            inv_mul_cancel₀ hq_pos.ne', Complex.ofReal_one]
      rw [h1, one_mul]
    rw [hdiff, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    ring
  have hpair : ∀ (i : ι) (s t : Fin q),
      avg (fun ωs : Fin q → Ω => Y (ωs s) i * star (Y (ωs t) i)) =
        if s = t then Complex.ofReal (avgR (fun ω => ‖Y ω i‖ ^ 2)) else 0 := by
    intro i s t
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl]
      have hpush : ∀ g : Ω → ℂ, avg (fun ωs : Fin q → Ω => g (ωs s)) = avg g := by
        intro g
        let e : (Fin q → Ω) ≃ Ω × ({k : Fin q // k ≠ s} → Ω) :=
          { toFun := fun f => (f s, fun k => f k.1)
            invFun := fun p k => if hk : k = s then p.1 else p.2 ⟨k, hk⟩
            left_inv := fun f => by ext k; by_cases hk : k = s <;> simp [hk]
            right_inv := fun p => by
              ext
              · simp
              · rename_i k; simp [k.2] }
        rw [← avg_equiv e.symm]
        have hcomp : (fun p : Ω × ({k : Fin q // k ≠ s} → Ω) => g (e.symm p s)) =
            (fun p => g p.1) := by ext p; simp [e]
        rw [hcomp, avg_prod]
        simp_rw [avg_const]
      rw [hpush (fun ω => Y ω i * star (Y ω i))]
      unfold avg avgR
      rw [Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · rw [if_neg hst]
      let e : (Fin q → Ω) ≃ (Ω × Ω) × ({k : Fin q // k ≠ s ∧ k ≠ t} → Ω) :=
        { toFun := fun f => ((f s, f t), fun k => f k.1)
          invFun := fun p k =>
            if hk : k = s then p.1.1
            else if hk2 : k = t then p.1.2
            else p.2 ⟨k, hk, hk2⟩
          left_inv := fun f => by
            ext k
            by_cases h1 : k = s
            · simp [h1]
            · by_cases h2 : k = t
              · subst h2; simp [Ne.symm hst]
              · simp [h1, h2]
          right_inv := fun p => by
            rcases p with ⟨⟨a, b⟩, r⟩
            ext
            · simp
            · simp [Ne.symm hst]
            · rename_i k; simp [k.2.1, k.2.2] }
      rw [← avg_equiv e.symm]
      have hcomp : (fun p : (Ω × Ω) × ({k : Fin q // k ≠ s ∧ k ≠ t} → Ω) =>
            Y (e.symm p s) i * star (Y (e.symm p t) i)) =
          (fun p => Y p.1.1 i * star (Y p.1.2 i)) := by
        ext ⟨⟨a, b⟩, r⟩; simp [e, Ne.symm hst]
      rw [hcomp, avg_prod]
      simp_rw [avg_const]
      rw [avg_prod]
      simp_rw [avg_mul_left, ← avg_conj, hY0 i, star_zero, mul_zero]
      exact avg_const 0
  have havg_sum : ∀ i : ι,
      avgR (fun ωs : Fin q → Ω => ‖∑ t : Fin q, Y (ωs t) i‖ ^ 2) =
        (q : ℝ) * avgR (fun ω => ‖Y ω i‖ ^ 2) := fun i => by
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h1 : avgR (fun ωs : Fin q → Ω => ‖∑ t : Fin q, Y (ωs t) i‖ ^ 2) =
        (avg (fun ωs : Fin q → Ω => (∑ s : Fin q, Y (ωs s) i) * star (∑ t : Fin q, Y (ωs t) i))).re := by
      rw [avg_re]; congr 1; ext ωs; exact hns _
    have hexp : avg (fun ωs : Fin q → Ω => (∑ s : Fin q, Y (ωs s) i) * star (∑ t : Fin q, Y (ωs t) i)) =
        ∑ s : Fin q, ∑ t : Fin q, avg (fun ωs : Fin q → Ω => Y (ωs s) i * star (Y (ωs t) i)) := by
      have hpt : ∀ ωs : Fin q → Ω,
          (∑ s : Fin q, Y (ωs s) i) * star (∑ t : Fin q, Y (ωs t) i) =
          ∑ s : Fin q, ∑ t : Fin q, Y (ωs s) i * star (Y (ωs t) i) := fun ωs => by
        rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => Finset.mul_sum ..
      simp_rw [hpt]
      unfold avg
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [h1, hexp]
    simp_rw [hpair i]
    have hdiag : (∑ s : Fin q, ∑ t : Fin q,
        if s = t then Complex.ofReal (avgR (fun ω => ‖Y ω i‖ ^ 2)) else 0) =
        (q : ℂ) * Complex.ofReal (avgR (fun ω => ‖Y ω i‖ ^ 2)) := by
      have hinner : ∀ s : Fin q,
          (∑ t : Fin q, if s = t then Complex.ofReal (avgR (fun ω => ‖Y ω i‖ ^ 2)) else 0) =
            Complex.ofReal (avgR (fun ω => ‖Y ω i‖ ^ 2)) := fun s => by
        simp [Finset.sum_ite_eq]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiag, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have havgE : avgR E ≤ B / (q : ℝ) := by
    have heq : avgR E = (q : ℝ)⁻¹ * ∑ i : ι, μ i * avgR (fun ω => ‖Y ω i‖ ^ 2) := by
      have hE_fn : E = fun ωs => (q : ℝ)⁻¹ ^ 2 * ∑ i : ι, μ i * ‖∑ t : Fin q, Y (ωs t) i‖ ^ 2 :=
        funext hE_eq
      rw [hE_fn, avgR_mul_left]
      have hlin : avgR (fun ωs : Fin q → Ω => ∑ i : ι, μ i * ‖∑ t : Fin q, Y (ωs t) i‖ ^ 2) =
          ∑ i : ι, μ i * avgR (fun ωs : Fin q → Ω => ‖∑ t : Fin q, Y (ωs t) i‖ ^ 2) := by
        unfold avgR
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; ring
      rw [hlin]
      simp_rw [havg_sum]
      have hcomm : ∑ i : ι, μ i * ((q : ℝ) * avgR (fun ω => ‖Y ω i‖ ^ 2)) =
          (q : ℝ) * ∑ i : ι, μ i * avgR (fun ω => ‖Y ω i‖ ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcomm]; field_simp [hq_pos.ne']
    rw [heq, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hq_pos.le)
    calc ∑ i : ι, μ i * avgR (fun ω => ‖Y ω i‖ ^ 2)
        ≤ ∑ i : ι, μ i * avgR (fun ω => ‖X ω i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hY_var i) (hμ i)
      _ = avgR (fun ω => ∑ i : ι, μ i * ‖X ω i‖ ^ 2) := by
          unfold avgR; rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ B := hB
  obtain ⟨ωs, hωs⟩ := exists_le_avgR E
  exact ⟨ωs, hωs.trans havgE⟩

def IsStep {G α : Type*} (L : ℕ) (h : G × G → α) : Prop :=
  ∃ (pA pB : G → Fin L) (tbl : Fin L → Fin L → α), ∀ a b : G, h (a, b) = tbl (pA a) (pB b)

lemma isStep_mono {G α : Type*} [Nonempty α] {L₁ L₂ : ℕ} (hle : L₁ ≤ L₂) {h : G × G → α}
    (hh : IsStep L₁ h) : IsStep L₂ h := by
  obtain ⟨pA, pB, tbl, htbl⟩ := hh
  let a₀ : α := Classical.arbitrary α
  refine ⟨fun a => ⟨(pA a).1, lt_of_lt_of_le (pA a).2 hle⟩,
          fun b => ⟨(pB b).1, lt_of_lt_of_le (pB b).2 hle⟩,
          fun i j => if hi : i.1 < L₁ then if hj : j.1 < L₁ then tbl ⟨i.1, hi⟩ ⟨j.1, hj⟩ else a₀ else a₀,
          fun a b => ?_⟩
  simp [htbl a b, (pA a).2, (pB b).2]

lemma isStep_const {G α : Type*} (c : α) : IsStep 1 (fun _ : G × G => c) :=
  ⟨fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, fun _ _ => c, fun _ _ => rfl⟩

lemma isStep_comp {G α β : Type*} {L : ℕ} {h : G × G → α} (F : α → β) (hh : IsStep L h) :
    IsStep L (fun z => F (h z)) := by
  obtain ⟨pA, pB, tbl, htbl⟩ := hh
  exact ⟨pA, pB, fun i j => F (tbl i j), fun a b => by simp [htbl]⟩

lemma isStep_translate {G α : Type*} [AddCommGroup G] {L : ℕ} {h : G × G → α}
    (k : G) (hh : IsStep L h) : IsStep L (fun z => h (Tshift k z)) := by
  obtain ⟨pA, pB, tbl, htbl⟩ := hh
  exact ⟨fun a => pA (a + k), fun b => pB (b + k), tbl, fun a b => htbl (a + k) (b + k)⟩

lemma isStep_pair {G α β : Type*} {L₁ L₂ : ℕ} {h₁ : G × G → α} {h₂ : G × G → β}
    (hh₁ : IsStep L₁ h₁) (hh₂ : IsStep L₂ h₂) :
    IsStep (L₁ * L₂) (fun z => (h₁ z, h₂ z)) := by
  obtain ⟨pA₁, pB₁, tbl₁, htbl₁⟩ := hh₁
  obtain ⟨pA₂, pB₂, tbl₂, htbl₂⟩ := hh₂
  let e : Fin L₁ × Fin L₂ ≃ Fin (L₁ * L₂) := finProdFinEquiv
  refine ⟨fun a => e (pA₁ a, pA₂ a), fun b => e (pB₁ b, pB₂ b),
          fun i j => (tbl₁ (e.symm i).1 (e.symm j).1, tbl₂ (e.symm i).2 (e.symm j).2),
          fun a b => ?_⟩
  simp [htbl₁ a b, htbl₂ a b]

lemma isStep_pi {G α : Type*} {q L : ℕ} {h : Fin q → G × G → α}
    (hh : ∀ t : Fin q, IsStep L (h t)) :
    IsStep (L ^ q) (fun z => fun t : Fin q => h t z) := by
  induction q with
  | zero =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩, fun _ _ t => Fin.elim0 t,
            fun a b => by ext t; exact Fin.elim0 t⟩
  | succ m ih =>
    have hrest : IsStep (L ^ m) (fun z => fun t : Fin m => h t.succ z) :=
      ih (fun t => hh t.succ)
    have hpair := isStep_pair hrest (hh 0)
    have hpow : L ^ m * L = L ^ (m + 1) := by ring
    rw [hpow] at hpair
    have hp := isStep_comp (fun p : (Fin m → α) × α => Fin.cons (α := fun _ => α) p.2 p.1) hpair
    obtain ⟨pA, pB, tbl, htbl⟩ := hp
    refine ⟨pA, pB, tbl, fun a b => ?_⟩
    rw [← htbl a b]
    ext t
    refine Fin.cases ?_ ?_ t <;> simp

lemma isStep_sum {G : Type*} {q L : ℕ} {h : Fin q → G × G → ℂ}
    (hh : ∀ t : Fin q, IsStep L (h t)) :
    IsStep (L ^ q) (fun z => ∑ t : Fin q, h t z) :=
  isStep_comp (fun v : Fin q → ℂ => ∑ t : Fin q, v t) (isStep_pi hh)

lemma unit_disk_net {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (round : ℂ → Fin M) (rep : Fin M → ℂ),
      0 < M ∧ M ≤ (Nat.ceil (8 / η) + 1) ^ 2 ∧
      (∀ i : Fin M, ‖rep i‖ ≤ 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - rep (round z)‖ ≤ η) := by
  let N : ℕ := Nat.ceil (8 / η)
  let K : ℕ := N + 1
  have hN_ge : 8 / η ≤ (N : ℝ) := Nat.le_ceil _
  have hK_pos : 0 < K := Nat.succ_pos N
  have hN_pos : 0 < N := by
    have h8 : (0 : ℝ) < 8 / η := div_pos (by norm_num) hη
    exact Nat.cast_pos.mp (lt_of_lt_of_le h8 hN_ge)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let grid : Fin K → ℝ := fun i => -1 + 2 * (i.1 : ℝ) / (N : ℝ)
  let snap1 : ℝ → Fin K := fun x =>
    let idx := min N (Nat.floor ((x + 1) * (N : ℝ) / 2))
    ⟨idx, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hsnap1 : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |x - grid (snap1 x)| ≤ 2 / (N : ℝ) := by
    intro x hx1 hx2
    set u : ℝ := (x + 1) * (N : ℝ) / 2
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg (by linarith) hN_real.le) (by norm_num)
    have hu_le : u ≤ (N : ℝ) := by
      have h1 : x + 1 ≤ 2 := by linarith
      have h2 : (x + 1) * (N : ℝ) ≤ 2 * (N : ℝ) := mul_le_mul_of_nonneg_right h1 hN_real.le
      dsimp only [u]; linarith
    have hfl_le : Nat.floor u ≤ N := by
      rw [← Nat.cast_le (α := ℝ)]
      exact (Nat.floor_le hu_nn).trans hu_le
    have hmin_eq : min N (Nat.floor u) = Nat.floor u := Nat.min_eq_right hfl_le
    have hfl1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu_nn
    have hfl2 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
    have hval : grid (snap1 x) = -1 + 2 * (Nat.floor u : ℝ) / (N : ℝ) := by
      change -1 + 2 * ((min N (Nat.floor u) : ℕ) : ℝ) / (N : ℝ) = _
      rw [hmin_eq]
    rw [hval]
    have hx_eq : x = -1 + 2 * u / (N : ℝ) := by
      dsimp only [u]; field_simp [hN_real.ne']; ring
    rw [hx_eq]
    have hdiff : (-1 + 2 * u / (N : ℝ)) - (-1 + 2 * (Nat.floor u : ℝ) / (N : ℝ)) =
        2 * (u - (Nat.floor u : ℝ)) / (N : ℝ) := by ring
    rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) hN_real.le)]
    have hsub_le : u - (Nat.floor u : ℝ) ≤ 1 := by linarith
    have h2u : 2 * (u - (Nat.floor u : ℝ)) ≤ 2 := by linarith
    exact div_le_div_of_nonneg_right h2u hN_real.le
  let proj : ℂ → ℂ := fun w => if ‖w‖ ≤ 1 then w else Complex.ofReal (‖w‖⁻¹) * w
  have hproj_norm : ∀ w : ℂ, ‖proj w‖ ≤ 1 := fun w => by
    dsimp only [proj]
    split_ifs with hw
    · exact hw
    · push Not at hw
      have hw0 : (0 : ℝ) < ‖w‖ := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw0.le),
          inv_mul_cancel₀ hw0.ne']
  have hproj_dist : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖z - proj w‖ ≤ 2 * ‖z - w‖ := by
    intro z w hz
    dsimp only [proj]
    split_ifs with hw
    · linarith [norm_nonneg (z - w)]
    · push Not at hw
      have hw0 : (0 : ℝ) < ‖w‖ := by linarith
      have h1 : ‖w - Complex.ofReal (‖w‖⁻¹) * w‖ = ‖w‖ - 1 := by
        have hfac : w - Complex.ofReal (‖w‖⁻¹) * w = Complex.ofReal (1 - ‖w‖⁻¹) * w := by
          rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [hfac, norm_mul, Complex.norm_real]
        have hpos : 0 ≤ 1 - ‖w‖⁻¹ := by
          have : ‖w‖⁻¹ ≤ 1 := (inv_le_one₀ hw0).mpr hw.le
          linarith
        rw [Real.norm_of_nonneg hpos, sub_mul, one_mul, inv_mul_cancel₀ hw0.ne']
      have h2 : ‖w‖ - 1 ≤ ‖z - w‖ := by
        have ht : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
          calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        rw [norm_sub_rev] at ht
        linarith
      calc ‖z - Complex.ofReal (‖w‖⁻¹) * w‖
          = ‖(z - w) + (w - Complex.ofReal (‖w‖⁻¹) * w)‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w - Complex.ofReal (‖w‖⁻¹) * w‖ := norm_add_le _ _
        _ = ‖z - w‖ + (‖w‖ - 1) := by rw [h1]
        _ ≤ 2 * ‖z - w‖ := by linarith
  let e : Fin K × Fin K ≃ Fin (K * K) := finProdFinEquiv
  refine ⟨K * K,
          fun z => e (snap1 z.re, snap1 z.im),
          fun idx => proj (Complex.mk (grid (e.symm idx).1) (grid (e.symm idx).2)),
          by positivity,
          by rw [sq],
          fun idx => hproj_norm _,
          fun z hz => ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by
    have := (Complex.abs_re_le_norm z).trans hz; exact abs_le.mp this
  have him : -1 ≤ z.im ∧ z.im ≤ 1 := by
    have := (Complex.abs_im_le_norm z).trans hz; exact abs_le.mp this
  let w : ℂ := Complex.mk (grid (snap1 z.re)) (grid (snap1 z.im))
  have hdw : ‖z - w‖ ≤ 2 * Real.sqrt 2 / (N : ℝ) := by
    have h1 : |z.re - w.re| ≤ 2 / (N : ℝ) := hsnap1 z.re hre.1 hre.2
    have h2 : |z.im - w.im| ≤ 2 / (N : ℝ) := hsnap1 z.im him.1 him.2
    have hsq : ‖z - w‖ ^ 2 ≤ (2 * Real.sqrt 2 / (N : ℝ)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      have hs1 : (z.re - w.re) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hs2 : (z.im - w.im) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hrhs : (2 * Real.sqrt 2 / (N : ℝ)) ^ 2 = 2 * (2 / (N : ℝ)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hrhs]
      nlinarith
    have hnn : 0 ≤ 2 * Real.sqrt 2 / (N : ℝ) := by positivity
    nlinarith [norm_nonneg (z - w)]
  have h2N : 4 * Real.sqrt 2 / (N : ℝ) ≤ η := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have h8 : 8 ≤ η * (N : ℝ) := by
      have := (div_le_iff₀ hη).mp hN_ge; linarith
    rw [div_le_iff₀ hN_real]
    nlinarith
  have h2dw : 2 * ‖z - w‖ ≤ 4 * Real.sqrt 2 / (N : ℝ) := by
    calc 2 * ‖z - w‖ ≤ 2 * (2 * Real.sqrt 2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdw (by norm_num)
      _ = 4 * Real.sqrt 2 / (N : ℝ) := by ring
  calc ‖z - proj w‖ ≤ 2 * ‖z - w‖ := hproj_dist z w hz
    _ ≤ 4 * Real.sqrt 2 / (N : ℝ) := h2dw
    _ ≤ η := h2N

lemma approx_product_avg_step {G Ω : Type*} [Fintype G] [Nonempty G] [Fintype Ω] [Nonempty Ω]
    (u v : Ω → G → ℂ) (hu : ∀ ω a, ‖u ω a‖ ≤ 1) (hv : ∀ ω b, ‖v ω b‖ ≤ 1)
    {e : ℝ} (he : 0 < e) :
    let q : ℕ := max 1 (Nat.ceil (4 / e ^ 2))
    let M : ℕ := (Nat.ceil (32 / e) + 1) ^ 2
    ∃ h_e : G × G → ℂ,
      (∀ z, ‖h_e z‖ ≤ 1) ∧
      IsStep (M ^ q) h_e ∧
      l2Norm (fun z => avg (fun ω => u ω z.1 * v ω z.2) - h_e z) ≤ e := by
  intro q M
  have hq1 : 1 ≤ q := le_max_left _ _
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge : 4 / e ^ 2 ≤ (q : ℝ) :=
    (Nat.le_ceil (4 / e ^ 2)).trans (Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (4 / e ^ 2))))
  let μ : G × G → ℝ := fun _ => (Fintype.card (G × G) : ℝ)⁻¹
  have hμ : ∀ z, 0 ≤ μ z := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  let X : Ω → G × G → ℂ := fun ω z => u ω z.1 * v ω z.2
  have hX_bd : avgR (fun ω => ∑ z : G × G, μ z * ‖X ω z‖ ^ 2) ≤ 1 := by
    refine avgR_le_const fun ω => ?_
    have heq : ∑ z : G × G, μ z * ‖X ω z‖ ^ 2 = avgR (fun z : G × G => ‖u ω z.1 * v ω z.2‖ ^ 2) := by
      unfold avgR; rw [Finset.mul_sum]
    rw [heq]
    refine avgR_le_const fun z => ?_
    have h1 : ‖u ω z.1 * v ω z.2‖ ≤ 1 := by
      rw [norm_mul]; exact mul_le_one₀ (hu ω z.1) (norm_nonneg _) (hv ω z.2)
    nlinarith [norm_nonneg (u ω z.1 * v ω z.2)]
  obtain ⟨ωs, hωs⟩ := sample_hilbert_avg μ hμ X hX_bd hq1
  let h_samp : G × G → ℂ := fun z => Complex.ofReal ((q : ℝ)⁻¹) * ∑ t : Fin q, u (ωs t) z.1 * v (ωs t) z.2
  have hsamp_err : l2Norm (fun z => avg (fun ω => u ω z.1 * v ω z.2) - h_samp z) ≤ e / 2 := by
    have hsq : l2Sq (fun z => avg (fun ω => u ω z.1 * v ω z.2) - h_samp z) ≤ (e / 2) ^ 2 := by
      have heq : l2Sq (fun z => avg (fun ω => u ω z.1 * v ω z.2) - h_samp z) =
          ∑ z : G × G, μ z * ‖Complex.ofReal ((q : ℝ)⁻¹) * (∑ t : Fin q, X (ωs t) z) - avg (fun ω => X ω z)‖ ^ 2 := by
        unfold l2Sq avgR
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        dsimp only [μ, h_samp, X]
        rw [norm_sub_rev]
      rw [heq]
      calc _ ≤ 1 / (q : ℝ) := hωs
        _ ≤ (e / 2) ^ 2 := by
            have h1 : 4 ≤ e ^ 2 * (q : ℝ) := by
              have := (div_le_iff₀ (sq_pos_of_pos he)).mp hq_ge; linarith
            rw [div_le_iff₀ hq_pos]
            nlinarith
    calc l2Norm (fun z => avg (fun ω => u ω z.1 * v ω z.2) - h_samp z)
        = Real.sqrt (l2Sq _) := rfl
      _ ≤ Real.sqrt ((e / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = e / 2 := Real.sqrt_sq (by linarith)
  obtain ⟨M₀, round, rep, _, hM₀_le, hrep_bd, hround_err⟩ := unit_disk_net (η := e / 4) (by linarith)
  have hM₀_le' : M₀ ≤ M := by
    have : (8 : ℝ) / (e / 4) = 32 / e := by ring
    rw [this] at hM₀_le
    exact hM₀_le
  let h_e : G × G → ℂ := fun z =>
    Complex.ofReal ((q : ℝ)⁻¹) * ∑ t : Fin q, rep (round (u (ωs t) z.1)) * rep (round (v (ωs t) z.2))
  refine ⟨h_e, ?_, ?_, ?_⟩
  · intro z
    dsimp only [h_e]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    calc (q : ℝ)⁻¹ * ‖∑ t : Fin q, rep (round (u (ωs t) z.1)) * rep (round (v (ωs t) z.2))‖
        ≤ (q : ℝ)⁻¹ * ∑ t : Fin q, ‖rep (round (u (ωs t) z.1)) * rep (round (v (ωs t) z.2))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hq_pos.le)
      _ ≤ (q : ℝ)⁻¹ * ∑ _t : Fin q, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (inv_nonneg.mpr hq_pos.le)
          rw [norm_mul]; exact mul_le_one₀ (hrep_bd _) (norm_nonneg _) (hrep_bd _)
      _ = 1 := by simp [inv_mul_cancel₀ hq_pos.ne']
  · have hterm : ∀ t : Fin q,
        IsStep M (fun z : G × G => rep (round (u (ωs t) z.1)) * rep (round (v (ωs t) z.2))) := fun t => by
      refine isStep_mono hM₀_le' ?_
      exact ⟨fun a => round (u (ωs t) a), fun b => round (v (ωs t) b),
             fun i j => rep i * rep j, fun a b => rfl⟩
    exact isStep_comp (fun w => Complex.ofReal ((q : ℝ)⁻¹) * w) (isStep_sum hterm)
  · have hround_pt : ∀ z : G × G, ‖h_samp z - h_e z‖ ≤ e / 2 := fun z => by
      dsimp only [h_samp, h_e]
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
      have hterm : ∀ t : Fin q,
          ‖u (ωs t) z.1 * v (ωs t) z.2 - rep (round (u (ωs t) z.1)) * rep (round (v (ωs t) z.2))‖ ≤ e / 2 := fun t => by
        set a := u (ωs t) z.1; set b := v (ωs t) z.2
        set a' := rep (round a); set b' := rep (round b)
        have hsplit : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
        rw [hsplit]
        calc ‖(a - a') * b + a' * (b - b')‖
            ≤ ‖(a - a') * b‖ + ‖a' * (b - b')‖ := norm_add_le _ _
          _ = ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by simp only [norm_mul]
          _ ≤ (e / 4) * 1 + 1 * (e / 4) := by
              have h1 := mul_le_mul (hround_err a (hu _ _)) (hv (ωs t) z.2) (norm_nonneg _) (by linarith)
              have h2 := mul_le_mul (hrep_bd (round a)) (hround_err b (hv _ _)) (norm_nonneg _) (by norm_num)
              linarith
          _ = e / 2 := by ring
      calc (q : ℝ)⁻¹ * ‖∑ t : Fin q, (u (ωs t) z.1 * v (ωs t) z.2 -
              rep (round (u (ωs t) z.1)) * rep (round (v (ωs t) z.2)))‖
          ≤ (q : ℝ)⁻¹ * ∑ t : Fin q, ‖u (ωs t) z.1 * v (ωs t) z.2 -
              rep (round (u (ωs t) z.1)) * rep (round (v (ωs t) z.2))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hq_pos.le)
        _ ≤ (q : ℝ)⁻¹ * ∑ _t : Fin q, (e / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hterm t) (inv_nonneg.mpr hq_pos.le)
        _ = e / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
    have hround_l2 : l2Norm (fun z => h_samp z - h_e z) ≤ e / 2 := by
      rw [l2Norm, ← Real.sqrt_sq (by linarith : 0 ≤ e / 2)]
      refine Real.sqrt_le_sqrt (avgR_le_const fun z => ?_)
      exact pow_le_pow_left₀ (norm_nonneg _) (hround_pt z) 2
    have htri := l2Norm_sub_trans (fun z => avg (fun ω => u ω z.1 * v ω z.2)) h_samp h_e
    linarith

lemma norm_fin_prod_sub_le {k : ℕ} (x y : Fin k → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖(∏ i : Fin k, x i) - (∏ i : Fin k, y i)‖ ≤ ∑ i : Fin k, ‖x i - y i‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsplit : x 0 * (∏ i : Fin m, x i.succ) - y 0 * (∏ i : Fin m, y i.succ) =
        (x 0 - y 0) * (∏ i : Fin m, x i.succ) + y 0 * ((∏ i : Fin m, x i.succ) - (∏ i : Fin m, y i.succ)) := by
      ring
    rw [hsplit]
    have hpx : ‖∏ i : Fin m, x i.succ‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => hx i.succ)
    calc ‖(x 0 - y 0) * (∏ i : Fin m, x i.succ) +
            y 0 * ((∏ i : Fin m, x i.succ) - (∏ i : Fin m, y i.succ))‖
        ≤ ‖(x 0 - y 0) * (∏ i : Fin m, x i.succ)‖ +
          ‖y 0 * ((∏ i : Fin m, x i.succ) - (∏ i : Fin m, y i.succ))‖ := norm_add_le _ _
      _ = ‖x 0 - y 0‖ * ‖∏ i : Fin m, x i.succ‖ +
          ‖y 0‖ * ‖(∏ i : Fin m, x i.succ) - (∏ i : Fin m, y i.succ)‖ := by simp only [norm_mul]
      _ ≤ ‖x 0 - y 0‖ * 1 + 1 * ∑ i : Fin m, ‖x i.succ - y i.succ‖ := by
          have h1 := mul_le_mul_of_nonneg_left hpx (norm_nonneg (x 0 - y 0))
          have h2 := mul_le_mul (hy 0) (ih (fun i => x i.succ) (fun i => y i.succ)
            (fun i => hx i.succ) (fun i => hy i.succ)) (norm_nonneg _) (by norm_num)
          linarith
      _ = ‖x 0 - y 0‖ + ∑ i : Fin m, ‖x i.succ - y i.succ‖ := by ring

end M1_Prelim

section M0_Interfaces

noncomputable def TestPhase {p n : ℕ} [NeZero p]
    (u v w : 𝔽 p n → ℂ) (M : Fin n → Fin n → ZMod p) : 𝔽 p n × 𝔽 p n → ℂ :=
  fun z => u z.1 * v z.2 * w (z.1 - z.2) *
    ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, z.1 i * M i j * z.2 j)

def IsTest {p n : ℕ} [NeZero p] (s : 𝔽 p n × 𝔽 p n → ℂ) : Prop :=
  ∃ (u v w : 𝔽 p n → ℂ) (M : Fin n → Fin n → ZMod p),
    (∀ x, ‖u x‖ ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧ (∀ x, ‖w x‖ ≤ 1) ∧
    s = TestPhase u v w M

def HasTestApprox {p n : ℕ} [NeZero p] (F : 𝔽 p n × 𝔽 p n → ℂ) (err cost : ℝ) : Prop :=
  ∃ (m : ℕ) (coeff : Fin m → ℂ) (tests : Fin m → 𝔽 p n × 𝔽 p n → ℂ),
    (∀ i, IsTest (tests i)) ∧
    (∑ i : Fin m, ‖coeff i‖) ≤ cost ∧
    l2Norm (fun z => F z - ∑ i : Fin m, coeff i * tests i z) ≤ err

noncomputable def cosetBeta {p n : ℕ} [NeZero p] (H : Submodule (ZMod p) (𝔽 p n))
    (a₀ b₀ : 𝔽 p n) (g : 𝔽 p n × 𝔽 p n → ℂ) : ℝ :=
  betaVal (fun z : H × H => g (a₀ + z.1.1, b₀ + z.2.1))

def NearCosetsProp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n : ℕ) (H : Submodule (ZMod p) (𝔽 p n)) (a₀ b₀ : 𝔽 p n)
    (g : 𝔽 p n × 𝔽 p n → ℂ),
    (∀ x y : H, ‖g (a₀ + x.1, b₀ + y.1)‖ ≤ 1) →
    ∃ s : 𝔽 p n × 𝔽 p n → ℂ, IsTest s ∧
      l2Sq (fun z : H × H => g (a₀ + z.1.1, b₀ + z.2.1) - s (a₀ + z.1.1, b₀ + z.2.1)) ≤
        8192 * (1 - cosetBeta H a₀ b₀ g)

lemma norm_stdAddChar_eq_one {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
  have h : (ZMod.stdAddChar x : ℂ) * star (ZMod.stdAddChar x : ℂ) = 1 := by
    have hmul : (ZMod.stdAddChar x : ℂ) * (ZMod.stdAddChar (-x) : ℂ) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hneg : (ZMod.stdAddChar (-x) : ℂ) = star (ZMod.stdAddChar x : ℂ) := by
      have hp : ‖(ZMod.stdAddChar x : ℂ)‖ ^ 2 = 1 := by
        have hpow : (ZMod.stdAddChar x : ℂ) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          have h0 : p • x = 0 := by
            rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
          rw [h0, AddChar.map_zero_eq_one]
        have hn : ‖(ZMod.stdAddChar x : ℂ)‖ ^ p = 1 := by
          rw [← norm_pow, hpow, norm_one]
        have hp_pos : 0 < p := (Fact.out : p.Prime).pos
        have hnorm1 : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : ‖(ZMod.stdAddChar x : ℂ)‖ ^ p < 1 ^ p :=
              pow_lt_pow_left₀ hlt (norm_nonneg _) hp_pos.ne'
            rw [one_pow] at this; linarith
          · have : 1 ^ p < ‖(ZMod.stdAddChar x : ℂ)‖ ^ p :=
              pow_lt_pow_left₀ hgt (by norm_num) hp_pos.ne'
            rw [one_pow] at this; linarith
        rw [hnorm1, one_pow]
      have h1 : (ZMod.stdAddChar x : ℂ) * star (ZMod.stdAddChar x : ℂ) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp, Complex.ofReal_one]
      have hne0 : (ZMod.stdAddChar x : ℂ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
      exact mul_left_cancel₀ hne0 (hmul.trans h1.symm)
    rwa [← hneg]
  have hsq : ‖(ZMod.stdAddChar x : ℂ)‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg (ZMod.stdAddChar x : ℂ)]

lemma isTest_norm_le_one {p n : ℕ} [Fact p.Prime] {s : 𝔽 p n × 𝔽 p n → ℂ} (hs : IsTest s)
    (z : 𝔽 p n × 𝔽 p n) : ‖s z‖ ≤ 1 := by
  rcases hs with ⟨u, v, w, M, hu, hv, hw, rfl⟩
  unfold TestPhase
  simp only [norm_mul, norm_stdAddChar_eq_one, mul_one]
  exact mul_le_one₀ (mul_le_one₀ (hu _) (norm_nonneg _) (hv _)) (norm_nonneg _) (hw _)

lemma isTest_mul_left_right {p n : ℕ} [NeZero p] {s : 𝔽 p n × 𝔽 p n → ℂ} (hs : IsTest s)
    {a b : 𝔽 p n → ℂ} (ha : ∀ x, ‖a x‖ ≤ 1) (hb : ∀ y, ‖b y‖ ≤ 1) :
    IsTest (fun z => a z.1 * b z.2 * s z) := by
  rcases hs with ⟨u, v, w, M, hu, hv, hw, rfl⟩
  refine ⟨fun x => a x * u x, fun y => b y * v y, w, M,
    fun x => by rw [norm_mul]; exact mul_le_one₀ (ha x) (norm_nonneg _) (hu x),
    fun y => by rw [norm_mul]; exact mul_le_one₀ (hb y) (norm_nonneg _) (hv y),
    hw, ?_⟩
  ext z; unfold TestPhase; ring

lemma isTest_mul_diag {p n : ℕ} [NeZero p] {s : 𝔽 p n × 𝔽 p n → ℂ} (hs : IsTest s)
    {q : 𝔽 p n → ℂ} (hq : ∀ d, ‖q d‖ ≤ 1) :
    IsTest (fun z => q (z.1 - z.2) * s z) := by
  rcases hs with ⟨u, v, w, M, hu, hv, hw, rfl⟩
  refine ⟨u, v, fun d => q d * w d, M, hu, hv,
    fun d => by rw [norm_mul]; exact mul_le_one₀ (hq d) (norm_nonneg _) (hw d), ?_⟩
  ext z; unfold TestPhase; ring

lemma isTest_translate {p n : ℕ} [Fact p.Prime] {s : 𝔽 p n × 𝔽 p n → ℂ} (hs : IsTest s)
    (h : 𝔽 p n) : IsTest (fun z => s (Tshift h z)) := by
  rcases hs with ⟨u, v, w, M, hu, hv, hw, rfl⟩
  refine ⟨fun x => u (x + h) *
            ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M i j * h j) *
            ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, h i * M i j * h j),
          fun y => v (y + h) *
            ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, h i * M i j * y j),
          w, M,
          fun x => by
            simp only [norm_mul, norm_stdAddChar_eq_one, mul_one]; exact hu _,
          fun y => by
            simp only [norm_mul, norm_stdAddChar_eq_one, mul_one]; exact hv _,
          hw, ?_⟩
  ext z
  unfold TestPhase Tshift
  have hdiff : (z.1 + h) - (z.2 + h) = z.1 - z.2 := add_sub_add_right_eq_sub _ _ _
  have hbilin : (∑ i : Fin n, ∑ j : Fin n, (z.1 + h) i * M i j * (z.2 + h) j) =
      (∑ i : Fin n, ∑ j : Fin n, z.1 i * M i j * z.2 j) +
      (∑ i : Fin n, ∑ j : Fin n, z.1 i * M i j * h j) +
      (∑ i : Fin n, ∑ j : Fin n, h i * M i j * z.2 j) +
      (∑ i : Fin n, ∑ j : Fin n, h i * M i j * h j) := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff, hbilin, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

lemma isStep_mul_isTest_hasTestApprox {p n S : ℕ} [NeZero p] {h s : 𝔽 p n × 𝔽 p n → ℂ}
    (hh_bd : ∀ z, ‖h z‖ ≤ 1) (hh_step : IsStep S h) (hs : IsTest s) :
    HasTestApprox (fun z => h z * s z) 0 (S : ℝ) := by
  obtain ⟨pA, pB, tbl, htbl⟩ := hh_step
  let clamp : ℂ → ℂ := fun c => if ‖c‖ ≤ 1 then c else 0
  have hclamp_bd : ∀ c, ‖clamp c‖ ≤ 1 := fun c => by
    dsimp only [clamp]; split_ifs with hc <;> [exact hc; simp]
  have hclamp_eq : ∀ a b, clamp (tbl (pA a) (pB b)) = h (a, b) := fun a b => by
    rw [← htbl a b]; dsimp only [clamp]; rw [if_pos (hh_bd (a, b))]
  refine ⟨S, fun _ => 1,
    fun i z => (if pA z.1 = i then (1 : ℂ) else 0) * clamp (tbl i (pB z.2)) * s z,
    fun i => isTest_mul_left_right hs
      (a := fun x => if pA x = i then (1 : ℂ) else 0)
      (b := fun y => clamp (tbl i (pB y)))
      (fun a => by split_ifs <;> simp)
      (fun b => hclamp_bd _),
    by simp, ?_⟩
  have hzero : (fun z : 𝔽 p n × 𝔽 p n =>
      h z * s z - ∑ i : Fin S, 1 * ((if pA z.1 = i then (1 : ℂ) else 0) * clamp (tbl i (pB z.2)) * s z)) = 0 := by
    ext z
    simp only [Pi.zero_apply, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hclamp_eq z.1 z.2, sub_self]
  rw [hzero]; unfold l2Norm l2Sq avgR; simp

lemma hasTestApprox_zero {p n : ℕ} [NeZero p] :
    HasTestApprox (fun _ : 𝔽 p n × 𝔽 p n => (0 : ℂ)) 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp, by unfold l2Norm l2Sq avgR; simp⟩

lemma hasTestApprox_mono {p n : ℕ} [NeZero p] {F : 𝔽 p n × 𝔽 p n → ℂ} {e₁ e₂ c₁ c₂ : ℝ}
    (h : HasTestApprox F e₁ c₁) (he : e₁ ≤ e₂) (hc : c₁ ≤ c₂) :
    HasTestApprox F e₂ c₂ := by
  rcases h with ⟨m, coeff, tests, ht, hcost, herr⟩
  exact ⟨m, coeff, tests, ht, hcost.trans hc, herr.trans he⟩

lemma hasTestApprox_add {p n : ℕ} [NeZero p] {F₁ F₂ : 𝔽 p n × 𝔽 p n → ℂ} {e₁ e₂ c₁ c₂ : ℝ}
    (h₁ : HasTestApprox F₁ e₁ c₁) (h₂ : HasTestApprox F₂ e₂ c₂) :
    HasTestApprox (fun z => F₁ z + F₂ z) (e₁ + e₂) (c₁ + c₂) := by
  rcases h₁ with ⟨m₁, coeff₁, tests₁, ht₁, hc₁, he₁⟩
  rcases h₂ with ⟨m₂, coeff₂, tests₂, ht₂, hc₂, he₂⟩
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let coeff : Fin (m₁ + m₂) → ℂ := fun i => Sum.elim coeff₁ coeff₂ (e.symm i)
  let tests : Fin (m₁ + m₂) → 𝔽 p n × 𝔽 p n → ℂ := fun i => Sum.elim tests₁ tests₂ (e.symm i)
  refine ⟨m₁ + m₂, coeff, tests, ?_, ?_, ?_⟩
  · intro i
    dsimp only [tests]
    cases h : e.symm i with
    | inl j => exact ht₁ j
    | inr j => exact ht₂ j
  · have hsum : ∑ i : Fin (m₁ + m₂), ‖coeff i‖ =
        (∑ i : Fin m₁, ‖coeff₁ i‖) + (∑ i : Fin m₂, ‖coeff₂ i‖) := by
      dsimp only [coeff]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp
    linarith
  · have hsum_pt : ∀ z, ∑ i : Fin (m₁ + m₂), coeff i * tests i z =
        (∑ i : Fin m₁, coeff₁ i * tests₁ i z) + (∑ i : Fin m₂, coeff₂ i * tests₂ i z) := fun z => by
      dsimp only [coeff, tests]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      simp
    have hfun : (fun z => F₁ z + F₂ z - ∑ i : Fin (m₁ + m₂), coeff i * tests i z) =
        (fun z => (F₁ z - ∑ i : Fin m₁, coeff₁ i * tests₁ i z) +
                  (F₂ z - ∑ i : Fin m₂, coeff₂ i * tests₂ i z)) := by
      ext z; rw [hsum_pt z]; ring
    rw [hfun]
    exact (l2Norm_add_le _ _).trans (add_le_add he₁ he₂)

lemma hasTestApprox_sum {p n k : ℕ} [NeZero p] {F : Fin k → 𝔽 p n × 𝔽 p n → ℂ}
    {err cost : Fin k → ℝ} (h : ∀ j, HasTestApprox (F j) (err j) (cost j)) :
    HasTestApprox (fun z => ∑ j : Fin k, F j z) (∑ j : Fin k, err j) (∑ j : Fin k, cost j) := by
  induction k with
  | zero => simpa using (hasTestApprox_zero (p := p) (n := n))
  | succ m ih =>
    simp_rw [Fin.sum_univ_succ]
    exact hasTestApprox_add (h 0) (ih (fun j => h j.succ))

end M0_Interfaces


section StepBridge

private lemma card_F_eq {p n : ℕ} [Fact p.Prime] :
    (Fintype.card (𝔽 p n) : ℝ) = (p ^ n : ℝ) := by
  simp [𝔽, ZMod.card]

private lemma card_F_prod_eq {p n : ℕ} [Fact p.Prime] :
    (Fintype.card (𝔽 p n × 𝔽 p n) : ℝ) = (p ^ n : ℝ) ^ 2 := by
  rw [Fintype.card_prod, Nat.cast_mul, card_F_eq, sq]

private lemma avgR_F_eq {p n : ℕ} [Fact p.Prime] (g : 𝔽 p n → ℝ) :
    avgR g = (p ^ n : ℝ)⁻¹ * ∑ x : 𝔽 p n, g x := by
  unfold avgR; rw [card_F_eq]

private lemma avgR_F_prod_eq {p n : ℕ} [Fact p.Prime] (g : 𝔽 p n × 𝔽 p n → ℝ) :
    avgR g = ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z : 𝔽 p n × 𝔽 p n, g z := by
  unfold avgR; rw [card_F_prod_eq]

private lemma avg_F_prod_re {p n : ℕ} [Fact p.Prime] (g : 𝔽 p n × 𝔽 p n → ℂ) :
    (avg g).re = ((p ^ n : ℝ) ^ 2)⁻¹ * (∑ z : 𝔽 p n × 𝔽 p n, g z).re := by
  unfold avg
  rw [card_F_prod_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma isStep_to_fin {p n K : ℕ} {α : Type} {g : 𝔽 p n × 𝔽 p n → α}
    (hg : IsStep K g) :
    ∃ (a b : 𝔽 p n → Fin K) (v : Fin K → Fin K → α), ∀ z, g z = v (a z.1) (b z.2) := by
  rcases hg with ⟨a, b, v, hv⟩
  exact ⟨a, b, v, fun z => hv z.1 z.2⟩

private lemma isStep_of_fin {p n K : ℕ} {α : Type} {g : 𝔽 p n × 𝔽 p n → α}
    (hg : ∃ (a b : 𝔽 p n → Fin K) (v : Fin K → Fin K → α), ∀ z, g z = v (a z.1) (b z.2)) :
    IsStep K g := by
  rcases hg with ⟨a, b, v, hv⟩
  exact ⟨a, b, v, fun x y => hv (x, y)⟩

end StepBridge

section M3_Stability

private lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]

private lemma star_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, unit_mul_star hz]

private lemma norm_sub_sq_eq {u w : ℂ} :
    ‖u - w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 - 2 * (u * star w).re := by
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hns (u - w), hns u, hns w]
  have h1 : (u - w) * star (u - w) = u * star u + w * star w - (u * star w + star (u * star w)) := by
    rw [star_sub, star_mul', star_star]; ring
  rw [h1, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private lemma norm_one_sub_sq_unit {z : ℂ} (hz : ‖z‖ = 1) :
    ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
  rw [norm_sub_sq_eq, norm_one, hz, one_mul, Complex.star_def, Complex.conj_re]
  ring

private noncomputable def optPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.ofReal (‖z‖⁻¹) * z

private lemma norm_optPhase (z : ℂ) : ‖optPhase z‖ = 1 := by
  unfold optPhase
  split_ifs with hz
  · simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']

private lemma star_optPhase_mul (z : ℂ) : star (optPhase z) * z = Complex.ofReal ‖z‖ := by
  unfold optPhase
  split_ifs with hz
  · subst hz; simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_assoc,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    field_simp [hpos.ne']

private lemma norm_mul_optPhase (z : ℂ) : Complex.ofReal ‖z‖ * optPhase z = z := by
  unfold optPhase
  split_ifs with hz
  · subst hz; simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul]

private lemma norm_sub_optPhase {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z - optPhase z‖ = 1 - ‖z‖ := by
  have h1 : z - optPhase z = Complex.ofReal (‖z‖ - 1) * optPhase z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, norm_mul_optPhase]
  rw [h1, norm_mul, norm_optPhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
  ring

private lemma avgR_le_sqrt_avgR_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    avgR f ≤ Real.sqrt (avgR (fun x => f x ^ 2)) := by
  have h := avgR_mul_le_sqrt f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, avgR_const, Real.sqrt_one] at h
  exact h

private lemma sqrt_avgR_sq_add_le {α : Type*} [Fintype α] {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Real.sqrt (avgR (fun x => (f x + g x) ^ 2)) ≤
      Real.sqrt (avgR (fun x => f x ^ 2)) + Real.sqrt (avgR (fun x => g x ^ 2)) := by
  have h1 := l2Norm_add_le (fun x => Complex.ofReal (f x)) (fun x => Complex.ofReal (g x))
  have hcast : ∀ h : α → ℝ, (∀ x, 0 ≤ h x) →
      l2Norm (fun x => Complex.ofReal (h x)) = Real.sqrt (avgR (fun x => h x ^ 2)) := by
    intro h hh
    unfold l2Norm l2Sq
    congr 1; congr 1; ext x
    rw [Complex.norm_real, Real.norm_of_nonneg (hh x)]
  have hsum : (fun x => Complex.ofReal (f x) + Complex.ofReal (g x)) =
      (fun x => Complex.ofReal (f x + g x)) := by
    ext x; rw [Complex.ofReal_add]
  rw [hsum, hcast _ (fun x => add_nonneg (hf x) (hg x)), hcast f hf, hcast g hg] at h1
  exact h1

private lemma l2Norm_mul_left_unit {α : Type*} [Fintype α] (c : ℂ) (hc : ‖c‖ = 1) (f : α → ℂ) :
    l2Norm (fun x => c * f x) = l2Norm f := by
  unfold l2Norm l2Sq
  congr 1; congr 1; ext x
  rw [norm_mul, hc, one_mul]

private lemma l2Norm_neg_sub {α : Type*} [Fintype α] (f g : α → ℂ) :
    l2Norm (fun x => f x - g x) = l2Norm (fun x => g x - f x) := by
  unfold l2Norm l2Sq
  congr 1; congr 1; ext x
  rw [norm_sub_rev]

private lemma l2Norm_const_unit_mul {α : Type*} [Fintype α] [Nonempty α] (c : ℂ) (u : α → ℂ)
    (hu : ∀ x, ‖u x‖ = 1) : l2Norm (fun x => c * u x) = ‖c‖ := by
  unfold l2Norm l2Sq
  have hpt : (fun x => ‖c * u x‖ ^ 2) = fun _ => ‖c‖ ^ 2 := by
    ext x; rw [norm_mul, hu x, mul_one]
  rw [hpt, avgR_const, Real.sqrt_sq (norm_nonneg c)]

private lemma sin_ge_sub_cube {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have hcos : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let g : ℝ → ℝ := fun y => Real.cos y - (1 - y ^ 2 / 2)
    have hderiv : ∀ y : ℝ, HasDerivAt g (y - Real.sin y) y := fun y => by
      have h1 : HasDerivAt Real.cos (-Real.sin y) y := Real.hasDerivAt_cos y
      have h2 : HasDerivAt (fun z : ℝ => (1 : ℝ) - z ^ 2 / 2) (0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2) y :=
        (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)
      have hdeq : -Real.sin y - (0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) / 2) = y - Real.sin y := by
        norm_num; ring
      exact hdeq ▸ h1.sub h2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
      · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
        rw [(hderiv y).deriv]
        linarith [Real.sin_le hy0]
    have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    dsimp only [g] at h0
    simp only [Real.cos_zero, sq, mul_zero, zero_div, sub_zero, sub_self] at h0
    linarith
  let h : ℝ → ℝ := fun y => Real.sin y - (y - y ^ 3 / 6)
  have hderiv : ∀ y : ℝ, HasDerivAt h (Real.cos y - (1 - y ^ 2 / 2)) y := fun y => by
    have h1 : HasDerivAt Real.sin (Real.cos y) y := Real.hasDerivAt_sin y
    have h2 : HasDerivAt (fun z : ℝ => z - z ^ 3 / 6) (1 - ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6) y :=
      (hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)
    have hdeq : Real.cos y - (1 - ((3 : ℕ) : ℝ) * y ^ (3 - 1) / 6) = Real.cos y - (1 - y ^ 2 / 2) := by
      norm_num; ring
    exact hdeq ▸ h1.sub h2
  have hmono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hderiv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hderiv y).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      rw [(hderiv y).deriv]
      linarith [hcos y hy0]
  have h0 : h 0 ≤ h t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [h] at h0
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at h0
  linarith

private lemma norm_one_sub_exp_mul_I (θ : ℝ) :
    ‖1 - Complex.exp (Complex.ofReal θ * I)‖ = 2 * |Real.sin (θ / 2)| := by
  have hexp : ‖Complex.exp (Complex.ofReal θ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsq : ‖1 - Complex.exp (Complex.ofReal θ * I)‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [norm_one_sub_sq_unit hexp, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (θ / 2)
      have hsq1 := Real.sin_sq_add_cos_sq (θ / 2)
      have heq : 2 * (θ / 2) = θ := by ring
      rw [heq] at h2
      nlinarith
    rw [hcos, mul_pow, sq_abs]
    ring
  have hnn1 : 0 ≤ ‖1 - Complex.exp (Complex.ofReal θ * I)‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

private lemma norm_one_sub_exp_mul_I_le (θ : ℝ) :
    ‖1 - Complex.exp (Complex.ofReal θ * I)‖ ≤ |θ| := by
  rw [norm_one_sub_exp_mul_I]
  have h := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma abs_arg_le_of_norm_one_sub {z : ℂ} (hz : ‖z‖ = 1) (hclose : ‖1 - z‖ ≤ 3 / 4) :
    |Complex.arg z| ≤ (7 / 6) * ‖1 - z‖ := by
  set θ : ℝ := Complex.arg z
  have hz_eq : z = Complex.exp (Complex.ofReal θ * I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hdist : ‖1 - z‖ = 2 * Real.sin (|θ| / 2) := by
    rw [hz_eq, norm_one_sub_exp_mul_I]
    have hθ_le : |θ| ≤ Real.pi := abs_le.mpr ⟨le_of_lt (Complex.neg_pi_lt_arg z), Complex.arg_le_pi z⟩
    have hnn : 0 ≤ Real.sin (|θ| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    have habs : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
      rcases le_total 0 θ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (by rwa [abs_of_nonneg h0] at hnn)]
      · rw [abs_of_nonpos h0]
        have hneg : Real.sin (θ / 2) = -Real.sin (-θ / 2) := by
          have : θ / 2 = -(-θ / 2) := by ring
          rw [this, Real.sin_neg]
        rw [hneg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos h0] at hnn)]
    rw [habs]
  set t : ℝ := |θ| / 2
  have ht_nn : 0 ≤ t := by positivity
  have ht_le_half_pi : t ≤ Real.pi / 2 := by
    have hθ_le : |θ| ≤ Real.pi := abs_le.mpr ⟨le_of_lt (Complex.neg_pi_lt_arg z), Complex.arg_le_pi z⟩
    dsimp only [t]; linarith
  have hsin_le : Real.sin t ≤ 3 / 8 := by linarith
  have ht_le_06 : t ≤ 3 / 5 := by
    by_contra hgt
    push Not at hgt
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hmem1 : (3 / 5 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
    have hmem2 : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, ht_le_half_pi⟩
    have hlt : Real.sin (3 / 5) < Real.sin t := Real.strictMonoOn_sin hmem1 hmem2 hgt
    have hlb : (3 / 5 : ℝ) - (3 / 5 : ℝ) ^ 3 / 6 ≤ Real.sin (3 / 5) := sin_ge_sub_cube (by norm_num)
    linarith
  have hlb : t - t ^ 3 / 6 ≤ Real.sin t := sin_ge_sub_cube ht_nn
  have hcube : t ^ 3 / 6 ≤ (3 / 50 : ℝ) * t := by
    have ht2 : t ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsin_ge : (6 / 7 : ℝ) * t ≤ Real.sin t := by linarith
  have hθ_eq : |θ| = 2 * t := by dsimp only [t]; ring
  rw [hdist, hθ_eq]
  linarith

private lemma exp_ofReal_mul_I_eq_one_of_abs_lt {r : ℝ} (hr : |r| < 2 * Real.pi)
    (hexp : Complex.exp (Complex.ofReal r * I) = 1) : r = 0 := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hk0 : k = 0 := by
    by_contra hne
    have habs_k : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    have hpi : 0 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hge : 2 * Real.pi ≤ |r| := by
      rw [him, abs_mul, abs_of_pos hpi]
      nlinarith
    linarith
  rw [hk0] at him
  simpa using him

def coboundary {G : Type*} [AddCommGroup G] (F : G × G → ℂ) (a b c : G) : ℂ :=
  F (b, c) * F (a, b + c) * star (F (a + b, c)) * star (F (a, b))

private lemma norm_coboundary {G : Type*} [AddCommGroup G] {F : G × G → ℂ}
    (hF : ∀ z, ‖F z‖ = 1) (a b c : G) : ‖coboundary F a b c‖ = 1 := by
  unfold coboundary
  simp only [norm_mul, norm_star, hF, mul_one]

private def mulPhase {G : Type*} [AddCommGroup G] (a : G) (u w : G → ℂ) : G → ℂ :=
  fun x => u x * w (x + a)

private lemma norm_mulPhase {G : Type*} [AddCommGroup G] (a : G) {u w : G → ℂ}
    (hu : ∀ x, ‖u x‖ = 1) (hw : ∀ x, ‖w x‖ = 1) (x : G) : ‖mulPhase a u w x‖ = 1 := by
  simp [mulPhase, hu, hw]

private lemma mulPhase_assoc {G : Type*} [AddCommGroup G] (a b : G) (u v w : G → ℂ) :
    mulPhase (a + b) (mulPhase a u v) w = mulPhase a u (mulPhase b v w) := by
  ext x
  simp only [mulPhase, mul_assoc, add_assoc]

private noncomputable def projPhase {G : Type*} [Fintype G] (u w : G → ℂ) : ℂ :=
  optPhase (avg (fun x => u x * star (w x)))

private noncomputable def projDist {G : Type*} [Fintype G] (u w : G → ℂ) : ℝ :=
  l2Norm (fun x => u x - projPhase u w * w x)

private lemma norm_projPhase {G : Type*} [Fintype G] (u w : G → ℂ) : ‖projPhase u w‖ = 1 :=
  norm_optPhase _

private lemma projDist_nonneg {G : Type*} [Fintype G] (u w : G → ℂ) : 0 ≤ projDist u w :=
  l2Norm_nonneg _

private lemma projDist_le {G : Type*} [Fintype G] [Nonempty G] {u w : G → ℂ}
    (hu : ∀ x, ‖u x‖ = 1) (hw : ∀ x, ‖w x‖ = 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    projDist u w ≤ l2Norm (fun x => u x - ζ * w x) := by
  unfold projDist l2Norm
  refine Real.sqrt_le_sqrt ?_
  have hexp : ∀ α : ℂ, ‖α‖ = 1 →
      l2Sq (fun x => u x - α * w x) =
        2 - 2 * (star α * avg (fun x => u x * star (w x))).re := fun α hα => by
    unfold l2Sq
    have hpt : ∀ x, ‖u x - α * w x‖ ^ 2 = 2 - 2 * (star α * (u x * star (w x))).re := fun x => by
      rw [norm_sub_sq_eq, hu x, norm_mul, hα, hw x, one_mul, one_pow]
      have hre : (u x * star (α * w x)).re = (star α * (u x * star (w x))).re := by
        congr 1; rw [star_mul']; ring
      rw [hre]; ring
    simp_rw [hpt]
    rw [avgR_sub, avgR_const, avgR_mul_left, ← avg_re, avg_mul_left]
  rw [hexp (projPhase u w) (norm_projPhase u w), hexp ζ hζ]
  have hopt : (star (projPhase u w) * avg (fun x => u x * star (w x))).re =
      ‖avg (fun x => u x * star (w x))‖ := by
    unfold projPhase
    rw [star_optPhase_mul, Complex.ofReal_re]
  have hle : (star ζ * avg (fun x => u x * star (w x))).re ≤ ‖avg (fun x => u x * star (w x))‖ := by
    calc (star ζ * avg (fun x => u x * star (w x))).re
        ≤ ‖star ζ * avg (fun x => u x * star (w x))‖ := Complex.re_le_norm _
      _ = ‖avg (fun x => u x * star (w x))‖ := by rw [norm_mul, norm_star, hζ, one_mul]
  linarith

private lemma projDist_symm {G : Type*} [Fintype G] [Nonempty G] {u w : G → ℂ}
    (hu : ∀ x, ‖u x‖ = 1) (hw : ∀ x, ‖w x‖ = 1) : projDist u w = projDist w u := by
  have hone : ∀ (a b : G → ℂ), (∀ x, ‖a x‖ = 1) → (∀ x, ‖b x‖ = 1) →
      projDist a b ≤ projDist b a := fun a b ha hb => by
    let α := projPhase b a
    have hα : ‖α‖ = 1 := norm_projPhase b a
    have hle := projDist_le ha hb (ζ := star α) (by rw [norm_star, hα])
    have heq : l2Norm (fun x => a x - star α * b x) = l2Norm (fun x => b x - α * a x) := by
      have h1 := l2Norm_mul_left_unit α hα (fun x => a x - star α * b x)
      have h2 : (fun x => α * (a x - star α * b x)) = (fun x => α * a x - b x) := by
        ext x; rw [mul_sub, ← mul_assoc, unit_mul_star hα, one_mul]
      rw [← h1, h2, l2Norm_neg_sub]
    exact hle.trans_eq heq
  exact le_antisymm (hone u w hu hw) (hone w u hw hu)

private lemma projDist_mul_left_phase {G : Type*} [Fintype G] [Nonempty G]
    {u w : G → ℂ} (hu : ∀ x, ‖u x‖ = 1) (hw : ∀ x, ‖w x‖ = 1)
    {α : ℂ} (hα : ‖α‖ = 1) :
    projDist (fun x => α * u x) w = projDist u w := by
  have hαu : ∀ x, ‖α * u x‖ = 1 := fun x => by rw [norm_mul, hα, hu x, mul_one]
  apply le_antisymm
  · let ζ := α * projPhase u w
    have hζ : ‖ζ‖ = 1 := by rw [norm_mul, hα, norm_projPhase, mul_one]
    calc projDist (fun x => α * u x) w
        ≤ l2Norm (fun x => α * u x - ζ * w x) := projDist_le hαu hw hζ
      _ = l2Norm (fun x => α * (u x - projPhase u w * w x)) := by
          congr 1; ext x; dsimp only [ζ]; ring
      _ = projDist u w := l2Norm_mul_left_unit α hα _
  · let ζ := star α * projPhase (fun x => α * u x) w
    have hζ : ‖ζ‖ = 1 := by rw [norm_mul, norm_star, hα, norm_projPhase, mul_one]
    calc projDist u w
        ≤ l2Norm (fun x => u x - ζ * w x) := projDist_le hu hw hζ
      _ = l2Norm (fun x => α * (u x - ζ * w x)) := (l2Norm_mul_left_unit α hα _).symm
      _ = projDist (fun x => α * u x) w := by
          unfold projDist; congr 1; ext x; dsimp only [ζ]
          rw [mul_sub, ← mul_assoc, ← mul_assoc, unit_mul_star hα, one_mul]

private lemma projDist_triangle {G : Type*} [Fintype G] [Nonempty G] {u v w : G → ℂ}
    (hu : ∀ x, ‖u x‖ = 1) (_hv : ∀ x, ‖v x‖ = 1) (hw : ∀ x, ‖w x‖ = 1) :
    projDist u w ≤ projDist u v + projDist v w := by
  let ζ₁ := projPhase u v
  let ζ₂ := projPhase v w
  have hζ₁ : ‖ζ₁‖ = 1 := norm_projPhase u v
  have hζ₂ : ‖ζ₂‖ = 1 := norm_projPhase v w
  have hζ : ‖ζ₁ * ζ₂‖ = 1 := by rw [norm_mul, hζ₁, hζ₂, mul_one]
  calc projDist u w
      ≤ l2Norm (fun x => u x - (ζ₁ * ζ₂) * w x) := projDist_le hu hw hζ
    _ ≤ l2Norm (fun x => u x - ζ₁ * v x) + l2Norm (fun x => ζ₁ * v x - (ζ₁ * ζ₂) * w x) :=
        l2Norm_sub_trans u (fun x => ζ₁ * v x) (fun x => (ζ₁ * ζ₂) * w x)
    _ = projDist u v + l2Norm (fun x => ζ₁ * (v x - ζ₂ * w x)) := by
        congr 2; ext x; ring
    _ = projDist u v + projDist v w := by
        rw [l2Norm_mul_left_unit ζ₁ hζ₁]; rfl

private lemma l2Norm_mulPhase_left {G : Type*} [Fintype G] [AddCommGroup G] (c : G)
    {φ u w : G → ℂ} (hφ : ∀ x, ‖φ x‖ = 1) :
    l2Norm (fun x => mulPhase c φ u x - mulPhase c φ w x) = l2Norm (fun x => u x - w x) := by
  unfold l2Norm l2Sq
  congr 1
  have hpt : (fun x => ‖mulPhase c φ u x - mulPhase c φ w x‖ ^ 2) =
      (fun x => ‖u (x + c) - w (x + c)‖ ^ 2) := by
    ext x
    have h1 : mulPhase c φ u x - mulPhase c φ w x = φ x * (u (x + c) - w (x + c)) := by
      simp only [mulPhase]; ring
    rw [h1, norm_mul, hφ x, one_mul]
  rw [hpt]
  exact avgR_shift c (fun x => ‖u x - w x‖ ^ 2)

private lemma l2Norm_mulPhase_right {G : Type*} [Fintype G] [AddCommGroup G] (a : G)
    {u w φ : G → ℂ} (hφ : ∀ x, ‖φ x‖ = 1) :
    l2Norm (fun x => mulPhase a u φ x - mulPhase a w φ x) = l2Norm (fun x => u x - w x) := by
  unfold l2Norm l2Sq
  congr 1; congr 1; ext x; dsimp only
  have h1 : mulPhase a u φ x - mulPhase a w φ x = (u x - w x) * φ (x + a) := by
    simp only [mulPhase]; ring
  rw [h1, norm_mul, hφ (x + a), mul_one]

private lemma projDist_mulPhase_left {G : Type*} [Fintype G] [AddCommGroup G] (c : G)
    {φ u w : G → ℂ} (hφ : ∀ x, ‖φ x‖ = 1) (hu : ∀ x, ‖u x‖ = 1) (hw : ∀ x, ‖w x‖ = 1) :
    projDist (mulPhase c φ u) (mulPhase c φ w) = projDist u w := by
  have h1 : ∀ α : ℂ, l2Norm (fun x => mulPhase c φ u x - α * mulPhase c φ w x) =
      l2Norm (fun x => u x - α * w x) := fun α => by
    have heq : (fun x => mulPhase c φ u x - α * mulPhase c φ w x) =
        (fun x => mulPhase c φ u x - mulPhase c φ (fun y => α * w y) x) := by
      ext x; simp only [mulPhase]; ring
    rw [heq, l2Norm_mulPhase_left c hφ]
  apply le_antisymm
  · calc projDist (mulPhase c φ u) (mulPhase c φ w)
        ≤ l2Norm (fun x => mulPhase c φ u x - projPhase u w * mulPhase c φ w x) :=
          projDist_le (norm_mulPhase c hφ hu) (norm_mulPhase c hφ hw) (norm_projPhase u w)
      _ = projDist u w := h1 (projPhase u w)
  · calc projDist u w
        ≤ l2Norm (fun x => u x - projPhase (mulPhase c φ u) (mulPhase c φ w) * w x) :=
          projDist_le hu hw (norm_projPhase _ _)
      _ = projDist (mulPhase c φ u) (mulPhase c φ w) := (h1 _).symm

private lemma projDist_mulPhase_right {G : Type*} [Fintype G] [AddCommGroup G] (a : G)
    {u w φ : G → ℂ} (hu : ∀ x, ‖u x‖ = 1) (hw : ∀ x, ‖w x‖ = 1) (hφ : ∀ x, ‖φ x‖ = 1) :
    projDist (mulPhase a u φ) (mulPhase a w φ) = projDist u w := by
  have h1 : ∀ α : ℂ, l2Norm (fun x => mulPhase a u φ x - α * mulPhase a w φ x) =
      l2Norm (fun x => u x - α * w x) := fun α => by
    have heq : (fun x => mulPhase a u φ x - α * mulPhase a w φ x) =
        (fun x => mulPhase a u φ x - mulPhase a (fun y => α * w y) φ x) := by
      ext x; simp only [mulPhase]; ring
    rw [heq, l2Norm_mulPhase_right a hφ]
  apply le_antisymm
  · calc projDist (mulPhase a u φ) (mulPhase a w φ)
        ≤ l2Norm (fun x => mulPhase a u φ x - projPhase u w * mulPhase a w φ x) :=
          projDist_le (norm_mulPhase a hu hφ) (norm_mulPhase a hw hφ) (norm_projPhase u w)
      _ = projDist u w := h1 (projPhase u w)
  · calc projDist u w
        ≤ l2Norm (fun x => u x - projPhase (mulPhase a u φ) (mulPhase a w φ) * w x) :=
          projDist_le hu hw (norm_projPhase _ _)
      _ = projDist (mulPhase a u φ) (mulPhase a w φ) := (h1 _).symm

lemma cocycle_repair {G : Type*} [Fintype G] [AddCommGroup G]
    (F : G × G → ℂ) (hF : ∀ z, ‖F z‖ = 1)
    (hq : l2Norm (fun z : G × G × G => 1 - coboundary F z.1 z.2.1 z.2.2) ≤ 1 / 32) :
    ∃ F₀ : G × G → ℂ,
      (∀ z, ‖F₀ z‖ = 1) ∧
      (∀ a b c : G, F₀ (a, b) * F₀ (a + b, c) = F₀ (b, c) * F₀ (a, b + c)) ∧
      l2Norm (fun z => F z - F₀ z) ≤
        44 * l2Norm (fun z : G × G × G => 1 - coboundary F z.1 z.2.1 z.2.2) := by
  set q : ℝ := l2Norm (fun z : G × G × G => 1 - coboundary F z.1 z.2.1 z.2.2)
  have hq_nn : 0 ≤ q := l2Norm_nonneg _
  let U : G → G → ℂ := fun a x => F (x, a)
  have hU : ∀ a x, ‖U a x‖ = 1 := fun a x => hF (x, a)
  let err : G → G → ℝ := fun a b =>
    l2Norm (fun x => mulPhase a (U a) (U b) x - F (a, b) * U (a + b) x)
  have herr_nn : ∀ a b, 0 ≤ err a b := fun a b => l2Norm_nonneg _
  have herr_sq : ∀ a b, (err a b) ^ 2 = avgR (fun x => ‖1 - coboundary F x a b‖ ^ 2) := fun a b => by
    dsimp only [err]
    rw [l2Norm_sq]
    unfold l2Sq
    congr 1; ext x; dsimp only
    have hfac : mulPhase a (U a) (U b) x - F (a, b) * U (a + b) x =
        (F (x, a) * F (x + a, b)) * (1 - coboundary F x a b) := by
      dsimp only [mulPhase, U, coboundary]
      rw [mul_sub, mul_one]
      congr 1
      calc F (a, b) * F (x, a + b)
          = F (a, b) * F (x, a + b) * (F (x + a, b) * star (F (x + a, b))) *
              (F (x, a) * star (F (x, a))) := by
            rw [unit_mul_star (hF _), unit_mul_star (hF _), mul_one, mul_one]
        _ = (F (x, a) * F (x + a, b)) *
              (F (a, b) * F (x, a + b) * star (F (x + a, b)) * star (F (x, a))) := by ring
    rw [hfac, norm_mul, norm_mul, hF, hF, one_mul, one_mul]
  have havg_err_sq : avgR (fun p : G × G => (err p.1 p.2) ^ 2) = q ^ 2 := by
    have hqsq : q ^ 2 = l2Sq (fun z : G × G × G => 1 - coboundary F z.1 z.2.1 z.2.2) := l2Norm_sq _
    rw [hqsq]
    unfold l2Sq
    rw [avgR_prod (fun z : G × G × G => ‖1 - coboundary F z.1 z.2.1 z.2.2‖ ^ 2), avgR_comm]
    exact congrArg avgR (funext fun p => herr_sq p.1 p.2)
  have hproj_U_le : ∀ a b, projDist (mulPhase a (U a) (U b)) (U (a + b)) ≤ err a b := fun a b =>
    projDist_le (norm_mulPhase a (hU a) (hU b)) (hU (a + b)) (hF (a, b))

  let L : G → G → G → ℂ := fun a t x => F (x, a + t) * star (F (x + a, t))
  have hL : ∀ a t x, ‖L a t x‖ = 1 := fun a t x => by
    dsimp only [L]; rw [norm_mul, norm_star, hF, hF, mul_one]
  have hLU : ∀ a t, mulPhase a (L a t) (U t) = U (a + t) := fun a t => by
    ext x
    dsimp only [mulPhase, L, U]
    rw [mul_assoc, star_mul_unit (hF (x + a, t)), mul_one]
  have hL_comp : ∀ a b t, mulPhase a (L a (b + t)) (L b t) = L (a + b) t := fun a b t => by
    ext x
    dsimp only [mulPhase, L]
    have h1 : a + (b + t) = a + b + t := (add_assoc a b t).symm
    have h2 : x + a + b = x + (a + b) := add_assoc x a b
    rw [h1, h2]
    calc F (x, a + b + t) * star (F (x + a, b + t)) * (F (x + a, b + t) * star (F (x + (a + b), t)))
        = F (x, a + b + t) * (star (F (x + a, b + t)) * F (x + a, b + t)) * star (F (x + (a + b), t)) := by ring
      _ = F (x, a + b + t) * star (F (x + (a + b), t)) := by rw [star_mul_unit (hF _), mul_one]
  have hL_dist : ∀ a s t, projDist (L a s) (L a t) ≤ err (a + s) (t - s) + err s (t - s) := by
    intro a s t
    have h1 : projDist (L a s) (L a t) = projDist (mulPhase a (L a s) (U t)) (U (a + t)) := by
      rw [← hLU a t]
      exact (projDist_mulPhase_right a (hL a s) (hL a t) (hU t)).symm
    have hmid : mulPhase a (L a s) (mulPhase s (U s) (U (t - s))) =
        mulPhase (a + s) (U (a + s)) (U (t - s)) := by
      rw [← mulPhase_assoc, hLU a s]
    rw [h1]
    have htri := projDist_triangle (norm_mulPhase a (hL a s) (hU t))
      (norm_mulPhase (a + s) (hU (a + s)) (hU (t - s))) (hU (a + t))
    have ht1 : projDist (mulPhase a (L a s) (U t)) (mulPhase (a + s) (U (a + s)) (U (t - s))) ≤
        err s (t - s) := by
      rw [← hmid, projDist_mulPhase_left a (hL a s) (hU t) (norm_mulPhase s (hU s) (hU (t - s))),
          projDist_symm (hU t) (norm_mulPhase s (hU s) (hU (t - s)))]
      have hst : s + (t - s) = t := add_sub_cancel s t
      have hle := hproj_U_le s (t - s)
      rwa [hst] at hle
    have ht2 : projDist (mulPhase (a + s) (U (a + s)) (U (t - s))) (U (a + t)) ≤
        err (a + s) (t - s) := by
      have hast : (a + s) + (t - s) = a + t := by abel
      have hle := hproj_U_le (a + s) (t - s)
      rwa [hast] at hle
    linarith
  have hL_avg : ∀ a : G, avgR (fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2) ≤ (2 * q) ^ 2 := by
    intro a
    have h1 : avgR (fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2) ≤
        avgR (fun p : G × G => (err (a + p.1) (p.2 - p.1) + err p.1 (p.2 - p.1)) ^ 2) :=
      avgR_mono fun p => pow_le_pow_left₀ (projDist_nonneg _ _) (hL_dist a p.1 p.2) 2
    have he1 : avgR (fun p : G × G => err (a + p.1) (p.2 - p.1) ^ 2) = q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (a + p.1, p.2 - p.1)
          invFun := fun p => (p.1 - a, p.1 - a + p.2)
          left_inv := fun p => by ext <;> dsimp <;> abel
          right_inv := fun p => by ext <;> dsimp <;> abel }
      rw [← havg_err_sq]
      exact avgR_equiv e (fun p : G × G => err p.1 p.2 ^ 2)
    have he2 : avgR (fun p : G × G => err p.1 (p.2 - p.1) ^ 2) = q ^ 2 := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1, p.2 - p.1)
          invFun := fun p => (p.1, p.1 + p.2)
          left_inv := fun p => by ext <;> dsimp; abel
          right_inv := fun p => by ext <;> dsimp; abel }
      rw [← havg_err_sq]
      exact avgR_equiv e (fun p : G × G => err p.1 p.2 ^ 2)
    have hrt := sqrt_avgR_sq_add_le (f := fun p : G × G => err (a + p.1) (p.2 - p.1))
      (g := fun p : G × G => err p.1 (p.2 - p.1)) (fun _ => herr_nn _ _) (fun _ => herr_nn _ _)
    rw [he1, he2, Real.sqrt_sq hq_nn] at hrt
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rw [Real.sq_sqrt (avgR_nonneg fun _ => sq_nonneg _)] at hsq
    calc avgR (fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2)
        ≤ avgR (fun p : G × G => (err (a + p.1) (p.2 - p.1) + err p.1 (p.2 - p.1)) ^ 2) := h1
      _ ≤ (q + q) ^ 2 := hsq
      _ = (2 * q) ^ 2 := by ring

  have hs_ex : ∀ a : G, ∃ s : G, avgR (fun t => projDist (L a s) (L a t) ^ 2) ≤ (2 * q) ^ 2 := fun a => by
    obtain ⟨s, hs⟩ := exists_le_avgR (fun s : G => avgR (fun t => projDist (L a s) (L a t) ^ 2))
    exact ⟨s, hs.trans (by
      rw [← avgR_prod (fun p : G × G => projDist (L a p.1) (L a p.2) ^ 2)]
      exact hL_avg a)⟩
  let sa : G → G := fun a => Classical.choose (hs_ex a)
  have hsa : ∀ a : G, avgR (fun t => projDist (L a (sa a)) (L a t) ^ 2) ≤ (2 * q) ^ 2 :=
    fun a => Classical.choose_spec (hs_ex a)
  let V : G → G → ℂ := fun a x => projPhase (U a) (L a (sa a)) * L a (sa a) x
  have hV : ∀ a x, ‖V a x‖ = 1 := fun a x => by
    dsimp only [V]; rw [norm_mul, norm_projPhase, hL, mul_one]
  have hVL_avg : ∀ a : G, avgR (fun t => projDist (V a) (L a t) ^ 2) ≤ (2 * q) ^ 2 := fun a => by
    have heq : (fun t => projDist (V a) (L a t) ^ 2) = (fun t => projDist (L a (sa a)) (L a t) ^ 2) := by
      ext t
      rw [projDist_mul_left_phase (hL a (sa a)) (hL a t) (norm_projPhase _ _)]
    rw [heq]; exact hsa a
  have hVU_eq : ∀ a : G, l2Norm (fun x => V a x - U a x) = projDist (V a) (U a) := fun a => by
    rw [l2Norm_neg_sub]
    have h1 : l2Norm (fun x => U a x - V a x) = projDist (U a) (L a (sa a)) := rfl
    rw [h1, projDist_symm (hU a) (hL a (sa a)),
        projDist_mul_left_phase (hL a (sa a)) (hU a) (norm_projPhase _ _)]
  have hVU_avg : Real.sqrt (avgR (fun a : G => l2Sq (fun x => V a x - U a x))) ≤ 3 * q := by
    have hpt : ∀ a t : G, l2Norm (fun x => V a x - U a x) ≤ projDist (V a) (L a t) + err a t := by
      intro a t
      rw [hVU_eq a]
      have htri := projDist_triangle (hV a) (hL a t) (hU a)
      have hLU_dist : projDist (L a t) (U a) ≤ err a t := by
        rw [← projDist_mulPhase_right a (hL a t) (hU a) (hU t), hLU a t,
            projDist_symm (hU (a + t)) (norm_mulPhase a (hU a) (hU t))]
        exact hproj_U_le a t
      linarith
    have hsq1 : avgR (fun a : G => l2Sq (fun x => V a x - U a x)) ≤
        avgR (fun p : G × G => (projDist (V p.1) (L p.1 p.2) + err p.1 p.2) ^ 2) := by
      have hconst : avgR (fun a : G => l2Sq (fun x => V a x - U a x)) =
          avgR (fun p : G × G => l2Norm (fun x => V p.1 x - U p.1 x) ^ 2) := by
        rw [avgR_prod]
        congr 1; ext a; dsimp only
        rw [avgR_const, l2Norm_sq]
      rw [hconst]
      exact avgR_mono fun p => pow_le_pow_left₀ (l2Norm_nonneg _) (hpt p.1 p.2) 2
    have hrt := sqrt_avgR_sq_add_le (f := fun p : G × G => projDist (V p.1) (L p.1 p.2))
      (g := fun p : G × G => err p.1 p.2) (fun _ => projDist_nonneg _ _) (fun _ => herr_nn _ _)
    have hterm1 : Real.sqrt (avgR (fun p : G × G => projDist (V p.1) (L p.1 p.2) ^ 2)) ≤ 2 * q := by
      rw [avgR_prod]
      calc Real.sqrt (avgR (fun a : G => avgR (fun t : G => projDist (V a) (L a t) ^ 2)))
          ≤ Real.sqrt (avgR (fun _ : G => (2 * q) ^ 2)) :=
            Real.sqrt_le_sqrt (avgR_mono fun a => hVL_avg a)
        _ = 2 * q := by rw [avgR_const, Real.sqrt_sq (by linarith)]
    have hterm2 : Real.sqrt (avgR (fun p : G × G => err p.1 p.2 ^ 2)) = q := by
      rw [havg_err_sq, Real.sqrt_sq hq_nn]
    calc Real.sqrt (avgR (fun a : G => l2Sq (fun x => V a x - U a x)))
        ≤ Real.sqrt (avgR (fun p : G × G => (projDist (V p.1) (L p.1 p.2) + err p.1 p.2) ^ 2)) :=
          Real.sqrt_le_sqrt hsq1
      _ ≤ Real.sqrt (avgR (fun p : G × G => projDist (V p.1) (L p.1 p.2) ^ 2)) +
          Real.sqrt (avgR (fun p : G × G => err p.1 p.2 ^ 2)) := hrt
      _ ≤ 2 * q + q := by linarith
      _ = 3 * q := by ring

  have hVV_dist : ∀ a b : G, projDist (mulPhase a (V a) (V b)) (V (a + b)) ≤ 6 * q := by
    intro a b
    have hpt : ∀ t : G, projDist (mulPhase a (V a) (V b)) (V (a + b)) ≤
        projDist (V a) (L a (b + t)) + projDist (V b) (L b t) + projDist (V (a + b)) (L (a + b) t) := by
      intro t
      have ht1 := projDist_triangle (norm_mulPhase a (hV a) (hV b))
        (norm_mulPhase a (hL a (b + t)) (hV b)) (hV (a + b))
      have ht2 := projDist_triangle (norm_mulPhase a (hL a (b + t)) (hV b))
        (norm_mulPhase a (hL a (b + t)) (hL b t)) (hV (a + b))
      have he1 : projDist (mulPhase a (V a) (V b)) (mulPhase a (L a (b + t)) (V b)) =
          projDist (V a) (L a (b + t)) :=
        projDist_mulPhase_right a (hV a) (hL a (b + t)) (hV b)
      have he2 : projDist (mulPhase a (L a (b + t)) (V b)) (mulPhase a (L a (b + t)) (L b t)) =
          projDist (V b) (L b t) :=
        projDist_mulPhase_left a (hL a (b + t)) (hV b) (hL b t)
      have he3 : projDist (mulPhase a (L a (b + t)) (L b t)) (V (a + b)) =
          projDist (V (a + b)) (L (a + b) t) := by
        rw [hL_comp a b t, projDist_symm (hL (a + b) t) (hV (a + b))]
      linarith
    have havg_one : ∀ c : G, avgR (fun t : G => projDist (V c) (L c t)) ≤ 2 * q := fun c => by
      calc avgR (fun t : G => projDist (V c) (L c t))
          ≤ Real.sqrt (avgR (fun t : G => projDist (V c) (L c t) ^ 2)) := avgR_le_sqrt_avgR_sq _
        _ ≤ Real.sqrt ((2 * q) ^ 2) := Real.sqrt_le_sqrt (hVL_avg c)
        _ = 2 * q := Real.sqrt_sq (by linarith)
    have havg_shift : avgR (fun t : G => projDist (V a) (L a (b + t))) ≤ 2 * q := by
      have hs : avgR (fun t : G => projDist (V a) (L a (b + t))) =
          avgR (fun t : G => projDist (V a) (L a t)) := by
        have hcomm : (fun t : G => projDist (V a) (L a (b + t))) =
            (fun t : G => projDist (V a) (L a (t + b))) := by ext t; rw [add_comm]
        rw [hcomm]; exact avgR_shift b (fun t => projDist (V a) (L a t))
      rw [hs]; exact havg_one a
    calc projDist (mulPhase a (V a) (V b)) (V (a + b))
        = avgR (fun _ : G => projDist (mulPhase a (V a) (V b)) (V (a + b))) := (avgR_const _).symm
      _ ≤ avgR (fun t : G =>
            projDist (V a) (L a (b + t)) + projDist (V b) (L b t) + projDist (V (a + b)) (L (a + b) t)) :=
          avgR_mono hpt
      _ = avgR (fun t => projDist (V a) (L a (b + t))) + avgR (fun t => projDist (V b) (L b t)) +
          avgR (fun t => projDist (V (a + b)) (L (a + b) t)) := by simp only [avgR_add]
      _ ≤ 2 * q + 2 * q + 2 * q := by linarith [havg_shift, havg_one b, havg_one (a + b)]
      _ = 6 * q := by ring

  let lam : G × G → ℂ := fun p => projPhase (mulPhase p.1 (V p.1) (V p.2)) (V (p.1 + p.2))
  have hlam_norm : ∀ p : G × G, ‖lam p‖ = 1 := fun p => norm_projPhase _ _
  have hlam_unif : ∀ a b : G,
      l2Norm (fun x => mulPhase a (V a) (V b) x - lam (a, b) * V (a + b) x) ≤ 6 * q :=
    fun a b => hVV_dist a b
  have hlam_F : l2Norm (fun p : G × G => lam p - F p) ≤ 16 * q := by
    let d : G → ℝ := fun a => l2Norm (fun x => V a x - U a x)
    have hd_nn : ∀ a, 0 ≤ d a := fun a => l2Norm_nonneg _
    have hpt : ∀ a b : G,
        ‖lam (a, b) - F (a, b)‖ ≤ 6 * q + d a + d b + err a b + d (a + b) := by
      intro a b
      have h0 : ‖lam (a, b) - F (a, b)‖ =
          l2Norm (fun x => lam (a, b) * V (a + b) x - F (a, b) * V (a + b) x) := by
        have heq : (fun x => lam (a, b) * V (a + b) x - F (a, b) * V (a + b) x) =
            (fun x => (lam (a, b) - F (a, b)) * V (a + b) x) := by ext x; ring
        rw [heq, l2Norm_const_unit_mul _ _ (hV (a + b))]
      rw [h0]
      have ht1 := l2Norm_sub_trans (fun x => lam (a, b) * V (a + b) x)
        (mulPhase a (V a) (V b)) (fun x => F (a, b) * V (a + b) x)
      have ht2 := l2Norm_sub_trans (mulPhase a (V a) (V b))
        (mulPhase a (U a) (V b)) (fun x => F (a, b) * V (a + b) x)
      have ht3 := l2Norm_sub_trans (mulPhase a (U a) (V b))
        (mulPhase a (U a) (U b)) (fun x => F (a, b) * V (a + b) x)
      have ht4 := l2Norm_sub_trans (mulPhase a (U a) (U b))
        (fun x => F (a, b) * U (a + b) x) (fun x => F (a, b) * V (a + b) x)
      have he1 : l2Norm (fun x => lam (a, b) * V (a + b) x - mulPhase a (V a) (V b) x) ≤ 6 * q := by
        rw [l2Norm_neg_sub]; exact hlam_unif a b
      have he2 : l2Norm (fun x => mulPhase a (V a) (V b) x - mulPhase a (U a) (V b) x) = d a :=
        l2Norm_mulPhase_right a (hV b)
      have he3 : l2Norm (fun x => mulPhase a (U a) (V b) x - mulPhase a (U a) (U b) x) = d b :=
        l2Norm_mulPhase_left a (hU a)
      have he4 : l2Norm (fun x => mulPhase a (U a) (U b) x - F (a, b) * U (a + b) x) = err a b := rfl
      have he5 : l2Norm (fun x => F (a, b) * U (a + b) x - F (a, b) * V (a + b) x) = d (a + b) := by
        have hf1 : (fun x => F (a, b) * U (a + b) x - F (a, b) * V (a + b) x) =
            (fun x => F (a, b) * (U (a + b) x - V (a + b) x)) := by ext x; ring
        rw [hf1, l2Norm_mul_left_unit _ (hF (a, b)), l2Norm_neg_sub]
      linarith
    have hsq1 : l2Sq (fun p : G × G => lam p - F p) ≤
        avgR (fun p : G × G => (6 * q + d p.1 + d p.2 + err p.1 p.2 + d (p.1 + p.2)) ^ 2) :=
      avgR_mono fun p => pow_le_pow_left₀ (norm_nonneg _) (hpt p.1 p.2) 2
    have hrt1 := sqrt_avgR_sq_add_le
      (f := fun p : G × G => 6 * q + d p.1 + d p.2 + err p.1 p.2)
      (g := fun p : G × G => d (p.1 + p.2))
      (fun p => by linarith [hq_nn, hd_nn p.1, hd_nn p.2, herr_nn p.1 p.2]) (fun p => hd_nn _)
    have hrt2 := sqrt_avgR_sq_add_le
      (f := fun p : G × G => 6 * q + d p.1 + d p.2)
      (g := fun p : G × G => err p.1 p.2)
      (fun p => by linarith [hq_nn, hd_nn p.1, hd_nn p.2]) (fun p => herr_nn _ _)
    have hrt3 := sqrt_avgR_sq_add_le
      (f := fun p : G × G => 6 * q + d p.1)
      (g := fun p : G × G => d p.2)
      (fun p => by linarith [hq_nn, hd_nn p.1]) (fun p => hd_nn _)
    have hrt4 := sqrt_avgR_sq_add_le
      (f := fun _ : G × G => 6 * q)
      (g := fun p : G × G => d p.1)
      (fun _ => by linarith [hq_nn]) (fun p => hd_nn _)
    have hb0 : Real.sqrt (avgR (fun _ : G × G => (6 * q) ^ 2)) = 6 * q := by
      rw [avgR_const, Real.sqrt_sq (by linarith)]
    have hb1 : Real.sqrt (avgR (fun p : G × G => d p.1 ^ 2)) ≤ 3 * q := by
      rw [avgR_prod]
      have heq : (fun a : G => avgR (fun _ : G => d a ^ 2)) =
          (fun a : G => l2Sq (fun x => V a x - U a x)) := by
        ext a; rw [avgR_const]; exact l2Norm_sq _
      rw [heq]; exact hVU_avg
    have hb2 : Real.sqrt (avgR (fun p : G × G => d p.2 ^ 2)) ≤ 3 * q := by
      rw [avgR_prod, avgR_comm]
      have heq : (fun b : G => avgR (fun _ : G => d b ^ 2)) =
          (fun b : G => l2Sq (fun x => V b x - U b x)) := by
        ext b; rw [avgR_const]; exact l2Norm_sq _
      rw [heq]; exact hVU_avg
    have hb3 : Real.sqrt (avgR (fun p : G × G => err p.1 p.2 ^ 2)) = q := by
      rw [havg_err_sq, Real.sqrt_sq hq_nn]
    have hb4 : Real.sqrt (avgR (fun p : G × G => d (p.1 + p.2) ^ 2)) ≤ 3 * q := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => by ext <;> dsimp; abel
          right_inv := fun p => by ext <;> dsimp; abel }
      have heq : avgR (fun p : G × G => d (p.1 + p.2) ^ 2) = avgR (fun p : G × G => d p.1 ^ 2) :=
        avgR_equiv e (fun p : G × G => d p.1 ^ 2)
      rw [heq]; exact hb1
    have hstep := Real.sqrt_le_sqrt hsq1
    unfold l2Norm
    linarith

  have hcob_lam : ∀ a b c : G, ‖1 - coboundary lam a b c‖ ≤ 24 * q := by
    intro a b c
    have hnorm1 : ‖1 - coboundary lam a b c‖ =
        ‖lam (a, b) * lam (a + b, c) - lam (b, c) * lam (a, b + c)‖ := by
      have hfac : lam (a, b) * lam (a + b, c) - lam (b, c) * lam (a, b + c) =
          (lam (a, b) * lam (a + b, c)) * (1 - coboundary lam a b c) := by
        dsimp only [coboundary]
        rw [mul_sub, mul_one]
        congr 1
        calc lam (b, c) * lam (a, b + c)
            = lam (b, c) * lam (a, b + c) * (lam (a + b, c) * star (lam (a + b, c))) *
                (lam (a, b) * star (lam (a, b))) := by
              rw [unit_mul_star (hlam_norm _), unit_mul_star (hlam_norm _), mul_one, mul_one]
          _ = (lam (a, b) * lam (a + b, c)) *
                (lam (b, c) * lam (a, b + c) * star (lam (a + b, c)) * star (lam (a, b))) := by ring
      rw [hfac, norm_mul, norm_mul, hlam_norm, hlam_norm, one_mul, one_mul]
    rw [hnorm1]
    have h0 : ‖lam (a, b) * lam (a + b, c) - lam (b, c) * lam (a, b + c)‖ =
        l2Norm (fun x => (lam (a, b) * lam (a + b, c)) * V (a + b + c) x -
          (lam (b, c) * lam (a, b + c)) * V (a + b + c) x) := by
      have heq : (fun x => (lam (a, b) * lam (a + b, c)) * V (a + b + c) x -
          (lam (b, c) * lam (a, b + c)) * V (a + b + c) x) =
          (fun x => (lam (a, b) * lam (a + b, c) - lam (b, c) * lam (a, b + c)) * V (a + b + c) x) := by
        ext x; ring
      rw [heq, l2Norm_const_unit_mul _ _ (hV (a + b + c))]
    rw [h0]
    let p1 : G → ℂ := fun x => (lam (a, b) * lam (a + b, c)) * V (a + b + c) x
    let p2 : G → ℂ := fun x => lam (a, b) * mulPhase (a + b) (V (a + b)) (V c) x
    let p3 : G → ℂ := mulPhase (a + b) (mulPhase a (V a) (V b)) (V c)
    let p4 : G → ℂ := fun x => lam (b, c) * mulPhase a (V a) (V (b + c)) x
    let p5 : G → ℂ := fun x => (lam (b, c) * lam (a, b + c)) * V (a + b + c) x
    have ht1 := l2Norm_sub_trans p1 p2 p5
    have ht2 := l2Norm_sub_trans p2 p3 p5
    have ht3 := l2Norm_sub_trans p3 p4 p5
    have hd1 : l2Norm (fun x => p1 x - p2 x) ≤ 6 * q := by
      have heq : (fun x => p1 x - p2 x) =
          (fun x => lam (a, b) * (lam (a + b, c) * V (a + b + c) x -
            mulPhase (a + b) (V (a + b)) (V c) x)) := by ext x; dsimp only [p1, p2]; ring
      rw [heq, l2Norm_mul_left_unit _ (hlam_norm _), l2Norm_neg_sub]
      exact hlam_unif (a + b) c
    have hd2 : l2Norm (fun x => p2 x - p3 x) ≤ 6 * q := by
      have heq : (fun x => p2 x - p3 x) =
          (fun x => mulPhase (a + b) (fun y => lam (a, b) * V (a + b) y) (V c) x -
            mulPhase (a + b) (mulPhase a (V a) (V b)) (V c) x) := by
        ext x; dsimp only [p2, p3, mulPhase]; ring
      rw [heq, l2Norm_mulPhase_right (a + b) (hV c), l2Norm_neg_sub]
      exact hlam_unif a b
    have hd3 : l2Norm (fun x => p3 x - p4 x) ≤ 6 * q := by
      have hassoc : p3 = mulPhase a (V a) (mulPhase b (V b) (V c)) := mulPhase_assoc a b _ _ _
      have heq : (fun x => p3 x - p4 x) =
          (fun x => mulPhase a (V a) (mulPhase b (V b) (V c)) x -
            mulPhase a (V a) (fun y => lam (b, c) * V (b + c) y) x) := by
        rw [hassoc]; ext x; dsimp only [p4, mulPhase]; ring
      rw [heq, l2Norm_mulPhase_left a (hV a)]
      exact hlam_unif b c
    have hd4 : l2Norm (fun x => p4 x - p5 x) ≤ 6 * q := by
      have heq : (fun x => p4 x - p5 x) =
          (fun x => lam (b, c) * (mulPhase a (V a) (V (b + c)) x -
            lam (a, b + c) * V (a + (b + c)) x)) := by
        ext x; dsimp only [p4, p5]; rw [add_assoc]; ring
      rw [heq, l2Norm_mul_left_unit _ (hlam_norm _)]
      exact hlam_unif a (b + c)
    linarith

  let r : G → G → G → ℝ := fun a b c => Complex.arg (coboundary lam a b c)
  have hr_exp : ∀ a b c : G, Complex.exp (Complex.ofReal (r a b c) * I) = coboundary lam a b c := by
    intro a b c
    have h := Complex.norm_mul_exp_arg_mul_I (coboundary lam a b c)
    rw [norm_coboundary hlam_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hr_bd : ∀ a b c : G, |r a b c| ≤ 28 * q := fun a b c => by
    have hcl : ‖1 - coboundary lam a b c‖ ≤ 3 / 4 := (hcob_lam a b c).trans (by linarith)
    have h1 := abs_arg_le_of_norm_one_sub (norm_coboundary hlam_norm a b c) hcl
    have h2 := hcob_lam a b c
    dsimp only [r]; linarith
  have hR_zero : ∀ a b c t : G,
      r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c = 0 := by
    intro a b c t
    set R : ℝ := r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c
    have hR_abs : |R| < 2 * Real.pi := by
      have htri : |R| ≤ |r b c t| + |r (a + b) c t| + |r a (b + c) t| + |r a b (c + t)| + |r a b c| := by
        dsimp only [R]
        have h1 := abs_add_le (r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t)) (r a b c)
        have h2 := abs_sub (r b c t - r (a + b) c t + r a (b + c) t) (r a b (c + t))
        have h3 := abs_add_le (r b c t - r (a + b) c t) (r a (b + c) t)
        have h4 := abs_sub (r b c t) (r (a + b) c t)
        linarith
      have h140 : |R| ≤ 140 * q := by
        linarith [hr_bd b c t, hr_bd (a + b) c t, hr_bd a (b + c) t, hr_bd a b (c + t), hr_bd a b c]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      linarith
    have hR_exp : Complex.exp (Complex.ofReal R * I) = 1 := by
      have hexp_neg : ∀ x y z : G,
          Complex.exp (Complex.ofReal (-r x y z) * I) = star (coboundary lam x y z) := fun x y z => by
        have h1 : Complex.exp (Complex.ofReal (-r x y z) * I) * Complex.exp (Complex.ofReal (r x y z) * I) = 1 := by
          rw [← Complex.exp_add]
          have : Complex.ofReal (-r x y z) * I + Complex.ofReal (r x y z) * I = 0 := by
            rw [Complex.ofReal_neg]; ring
          rw [this, Complex.exp_zero]
        rw [hr_exp] at h1
        calc Complex.exp (Complex.ofReal (-r x y z) * I)
            = Complex.exp (Complex.ofReal (-r x y z) * I) *
                (coboundary lam x y z * star (coboundary lam x y z)) := by
              rw [unit_mul_star (norm_coboundary hlam_norm x y z), mul_one]
          _ = (Complex.exp (Complex.ofReal (-r x y z) * I) * coboundary lam x y z) *
                star (coboundary lam x y z) := by ring
          _ = star (coboundary lam x y z) := by rw [h1, one_mul]
      have hsplit : Complex.ofReal R * I =
          Complex.ofReal (r b c t) * I + Complex.ofReal (-r (a + b) c t) * I +
          Complex.ofReal (r a (b + c) t) * I + Complex.ofReal (-r a b (c + t)) * I +
          Complex.ofReal (r a b c) * I := by
        dsimp only [R]; push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
          hr_exp, hexp_neg, hr_exp, hexp_neg, hr_exp]
      unfold coboundary
      simp only [star_mul', star_star, add_assoc]
      set l1 := lam (c, t); set l2 := lam (b, c + t); set l3 := lam (b + c, t)
      set l4 := lam (b, c); set l5 := lam (a + b, c + t); set l6 := lam (a + (b + c), t)
      set l7 := lam (a + b, c); set l8 := lam (a, b + (c + t)); set l9 := lam (a, b + c)
      set l10 := lam (a, b)
      have u1 := unit_mul_star (hlam_norm (c, t))
      have u2 := unit_mul_star (hlam_norm (b, c + t))
      have u3 := unit_mul_star (hlam_norm (b + c, t))
      have u4 := unit_mul_star (hlam_norm (b, c))
      have u5 := unit_mul_star (hlam_norm (a + b, c + t))
      have u6 := unit_mul_star (hlam_norm (a + (b + c), t))
      have u7 := unit_mul_star (hlam_norm (a + b, c))
      have u8 := unit_mul_star (hlam_norm (a, b + (c + t)))
      have u9 := unit_mul_star (hlam_norm (a, b + c))
      have u10 := unit_mul_star (hlam_norm (a, b))
      calc l1 * l2 * star l3 * star l4 * (star l1 * star l5 * l6 * l7) *
            (l3 * l8 * star l6 * star l9) * (star l2 * star l8 * l5 * l10) *
            (l4 * l9 * star l7 * star l10)
          = (l1 * star l1) * (l2 * star l2) * (l3 * star l3) * (l4 * star l4) *
            (l5 * star l5) * (l6 * star l6) * (l7 * star l7) * (l8 * star l8) *
            (l9 * star l9) * (l10 * star l10) := by ring
        _ = 1 := by rw [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10]; norm_num
    exact exp_ofReal_mul_I_eq_one_of_abs_lt hR_abs hR_exp

  let w : G → G → ℝ := fun a b => -avgR (fun t : G => r a b t)
  have hw_cob : ∀ a b c : G, r a b c = w b c - w (a + b) c + w a (b + c) - w a b := by
    intro a b c
    have havg : avgR (fun t : G =>
        r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c) = 0 := by
      have h0 : (fun t : G => r b c t - r (a + b) c t + r a (b + c) t - r a b (c + t) + r a b c) =
          fun _ => (0 : ℝ) := funext fun t => hR_zero a b c t
      rw [h0, avgR_const]
    have hshift : avgR (fun t : G => r a b (c + t)) = avgR (fun t : G => r a b t) := by
      have hcomm : (fun t : G => r a b (c + t)) = (fun t : G => r a b (t + c)) := by
        ext t; rw [add_comm]
      rw [hcomm]; exact avgR_shift c _
    simp only [avgR_add, avgR_sub, avgR_const, hshift] at havg
    dsimp only [w]; linarith
  have hw_bd : ∀ a b : G, |w a b| ≤ 28 * q := fun a b => by
    dsimp only [w]
    rw [abs_neg, abs_le]
    constructor
    · calc -(28 * q) = avgR (fun _ : G => -(28 * q)) := (avgR_const _).symm
        _ ≤ avgR (fun t : G => r a b t) := avgR_mono fun t => (abs_le.mp (hr_bd a b t)).1
    · calc avgR (fun t : G => r a b t)
          ≤ avgR (fun _ : G => 28 * q) := avgR_mono fun t => (abs_le.mp (hr_bd a b t)).2
        _ = 28 * q := avgR_const _
  let F₀ : G × G → ℂ := fun p => lam p * Complex.exp (Complex.ofReal (-w p.1 p.2) * I)
  have hF₀_norm : ∀ p : G × G, ‖F₀ p‖ = 1 := fun p => by
    dsimp only [F₀]; rw [norm_mul, hlam_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨F₀, hF₀_norm, ?_, ?_⟩
  · intro a b c
    have hcob1 : coboundary F₀ a b c = 1 := by
      have h1 : coboundary F₀ a b c = coboundary lam a b c *
          Complex.exp (Complex.ofReal (-w b c - w a (b + c) + w (a + b) c + w a b) * I) := by
        have hstar_exp : ∀ θ : ℝ,
            star (Complex.exp (Complex.ofReal θ * I)) = Complex.exp (Complex.ofReal (-θ) * I) := fun θ => by
          rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
              Complex.ofReal_neg]
          ring_nf
        unfold coboundary
        dsimp only [F₀]
        simp only [star_mul', hstar_exp]
        have hexp_mul :
            Complex.exp (Complex.ofReal (-w b c) * I) *
            Complex.exp (Complex.ofReal (-w a (b + c)) * I) *
            Complex.exp (Complex.ofReal (- -w (a + b) c) * I) *
            Complex.exp (Complex.ofReal (- -w a b) * I) =
            Complex.exp (Complex.ofReal (-w b c - w a (b + c) + w (a + b) c + w a b) * I) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [← hexp_mul]; ring
      rw [h1, ← hr_exp a b c, ← Complex.exp_add]
      have hzero : Complex.ofReal (r a b c) * I +
          Complex.ofReal (-w b c - w a (b + c) + w (a + b) c + w a b) * I = 0 := by
        rw [hw_cob a b c]; push_cast; ring
      rw [hzero, Complex.exp_zero]
    unfold coboundary at hcob1
    calc F₀ (a, b) * F₀ (a + b, c)
        = (F₀ (b, c) * F₀ (a, b + c) * star (F₀ (a + b, c)) * star (F₀ (a, b))) *
            (F₀ (a, b) * F₀ (a + b, c)) := by rw [hcob1, one_mul]
      _ = F₀ (b, c) * F₀ (a, b + c) * (star (F₀ (a + b, c)) * F₀ (a + b, c)) *
            (star (F₀ (a, b)) * F₀ (a, b)) := by ring
      _ = F₀ (b, c) * F₀ (a, b + c) := by
          rw [star_mul_unit (hF₀_norm _), star_mul_unit (hF₀_norm _), mul_one, mul_one]
  · have hlam_F₀ : l2Norm (fun p : G × G => lam p - F₀ p) ≤ 28 * q := by
      have hpt : ∀ p : G × G, ‖lam p - F₀ p‖ ≤ 28 * q := fun p => by
        have hfac : lam p - F₀ p = lam p * (1 - Complex.exp (Complex.ofReal (-w p.1 p.2) * I)) := by
          dsimp only [F₀]; ring
        rw [hfac, norm_mul, hlam_norm, one_mul]
        exact (norm_one_sub_exp_mul_I_le (-w p.1 p.2)).trans (by rw [abs_neg]; exact hw_bd p.1 p.2)
      unfold l2Norm l2Sq
      calc Real.sqrt (avgR (fun p : G × G => ‖lam p - F₀ p‖ ^ 2))
          ≤ Real.sqrt (avgR (fun _ : G × G => (28 * q) ^ 2)) :=
            Real.sqrt_le_sqrt (avgR_mono fun p => pow_le_pow_left₀ (norm_nonneg _) (hpt p) 2)
        _ = 28 * q := by rw [avgR_const, Real.sqrt_sq (by linarith)]
    have htri := l2Norm_sub_trans F lam F₀
    rw [l2Norm_neg_sub F lam] at htri
    linarith

private lemma exists_stdAddChar_of_pow_eq_one {p : ℕ} [Fact p.Prime] {z : ℂ} (hz : z ^ p = 1) :
    ∃ t : ZMod p, ZMod.stdAddChar t = z := by
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, zero_pow (Fact.out : p.Prime).ne_zero] at hz; exact zero_ne_one hz
  let u : ℂˣ := Units.mk0 z hz0
  have hu : u ∈ rootsOfUnity p ℂ := by
    rw [mem_rootsOfUnity']
    simpa [u] using hz
  obtain ⟨t, ht⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar p ⟨u, hu⟩
  refine ⟨t, ?_⟩
  have hval := congrArg (fun x : rootsOfUnity p ℂ => (x.val : ℂ)) ht
  simpa [ZMod.stdAddChar_apply, u] using hval

private lemma star_stdAddChar {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    star (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  have h1 : (ZMod.stdAddChar t : ℂ) * ZMod.stdAddChar (-t) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : (ZMod.stdAddChar t : ℂ) * star (ZMod.stdAddChar t : ℂ) = 1 :=
    unit_mul_star (norm_stdAddChar_eq_one t)
  have hne : (ZMod.stdAddChar t : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2; exact zero_ne_one h2
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
  have hp2 := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd
  exact hp hp2

private structure SymExt (H : Type*) (σ₁ : H → H → ℂ) where
  z : ℂ
  hz : ‖z‖ = 1
  x : H

private lemma SymExt.ext_iff {H : Type*} {σ₁ : H → H → ℂ} {a b : SymExt H σ₁} :
    a = b ↔ a.z = b.z ∧ a.x = b.x := by
  cases a; cases b; simp

lemma cocycle_classification {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (F₀ : H × H → ℂ) (hnorm : ∀ z, ‖F₀ z‖ = 1)
    (hcoc : ∀ a b c : H, F₀ (a, b) * F₀ (a + b, c) = F₀ (b, c) * F₀ (a, b + c)) :
    ∃ (c : ℂ) (v : H → ℂ) (B : H →ₗ[ZMod p] H →ₗ[ZMod p] ZMod p),
      ‖c‖ = 1 ∧ (∀ x, ‖v x‖ = 1) ∧
      ∀ a b : H, F₀ (a, b) = c * ZMod.stdAddChar (B a b) * v (a + b) * star (v a) * star (v b) := by

  let c₀ : ℂ := F₀ (0, 0)
  have hc₀ : ‖c₀‖ = 1 := hnorm (0, 0)
  have hF₀_0r : ∀ a : H, F₀ (a, 0) = c₀ := fun a => by
    have h := hcoc a 0 0
    simp only [add_zero] at h
    have hne : F₀ (a, 0) ≠ 0 := by intro hz; have := hnorm (a, 0); rw [hz, norm_zero] at this; norm_num at this
    exact mul_left_cancel₀ hne (by rw [h, mul_comm])
  have hF₀_0l : ∀ b : H, F₀ (0, b) = c₀ := fun b => by
    have h := hcoc 0 0 b
    simp only [zero_add] at h
    have hne : F₀ (0, b) ≠ 0 := by intro hz; have := hnorm (0, b); rw [hz, norm_zero] at this; norm_num at this
    exact (mul_right_cancel₀ hne h).symm
  let σ : H → H → ℂ := fun a b => F₀ (a, b) * star c₀
  have hσ_norm : ∀ a b, ‖σ a b‖ = 1 := fun a b => by
    dsimp only [σ]; rw [norm_mul, norm_star, hnorm, hc₀, mul_one]
  have hσ_0r : ∀ a, σ a 0 = 1 := fun a => by dsimp only [σ]; rw [hF₀_0r a, unit_mul_star hc₀]
  have hσ_0l : ∀ b, σ 0 b = 1 := fun b => by dsimp only [σ]; rw [hF₀_0l b, unit_mul_star hc₀]
  have hσ_coc : ∀ a b c : H, σ a b * σ (a + b) c = σ b c * σ a (b + c) := fun a b c => by
    dsimp only [σ]
    calc F₀ (a, b) * star c₀ * (F₀ (a + b, c) * star c₀)
        = (F₀ (a, b) * F₀ (a + b, c)) * (star c₀ * star c₀) := by ring
      _ = (F₀ (b, c) * F₀ (a, b + c)) * (star c₀ * star c₀) := by rw [hcoc]
      _ = F₀ (b, c) * star c₀ * (F₀ (a, b + c) * star c₀) := by ring

  let κ : H → H → ℂ := fun a b => σ a b * star (σ b a)
  have hκ_add_l : ∀ a b c : H, κ (a + b) c = κ a c * κ b c := fun a b c => by
    have h1 := hσ_coc a b c
    have h2 : σ a (b + c) = σ a c * σ (a + c) b * star (σ c b) := by
      have h := hσ_coc a c b
      rw [add_comm c b] at h
      calc σ a (b + c)
          = σ c b * σ a (b + c) * star (σ c b) := by
            rw [mul_comm (σ c b), mul_assoc, unit_mul_star (hσ_norm c b), mul_one]
        _ = σ a c * σ (a + c) b * star (σ c b) := by rw [← h]
    have h3 : σ (a + c) b = σ a b * σ c (a + b) * star (σ c a) := by
      have h := hσ_coc c a b
      rw [add_comm c a] at h
      calc σ (a + c) b
          = σ c a * σ (a + c) b * star (σ c a) := by
            rw [mul_comm (σ c a), mul_assoc, unit_mul_star (hσ_norm c a), mul_one]
        _ = σ a b * σ c (a + b) * star (σ c a) := by rw [h]
    have hmul : σ a b * σ (a + b) c =
        σ a b * (σ a c * star (σ c a) * σ b c * star (σ c b) * σ c (a + b)) := by
      rw [h1, h2, h3]; ring
    have hne : σ a b ≠ 0 := by
      intro hz; have := hσ_norm a b; rw [hz, norm_zero] at this; norm_num at this
    have hcancel := mul_left_cancel₀ hne hmul
    dsimp only [κ]
    calc σ (a + b) c * star (σ c (a + b))
        = (σ a c * star (σ c a) * σ b c * star (σ c b)) * (σ c (a + b) * star (σ c (a + b))) := by
          rw [hcancel]; ring
      _ = σ a c * star (σ c a) * (σ b c * star (σ c b)) := by
          rw [unit_mul_star (hσ_norm c (a + b)), mul_one]; ring
  have hκ_sym : ∀ a b : H, κ b a = star (κ a b) := fun a b => by
    dsimp only [κ]
    conv_rhs => rw [star_mul', star_star, mul_comm]
  have hκ_self : ∀ a : H, κ a a = 1 := fun a => unit_mul_star (hσ_norm a a)
  have hκ_add_r : ∀ a b c : H, κ a (b + c) = κ a b * κ a c := fun a b c => by
    rw [← star_star (κ a (b + c)), ← hκ_sym, hκ_add_l, star_mul', ← hκ_sym, ← hκ_sym, mul_comm]
  have hκ_0l : ∀ b : H, κ 0 b = 1 := fun b => by dsimp only [κ]; rw [hσ_0l, hσ_0r, star_one, mul_one]
  have hκ_nsmul : ∀ (k : ℕ) (a b : H), κ (k • a) b = (κ a b) ^ k := fun k a b => by
    induction k with
    | zero => simp [hκ_0l]
    | succ m ih => rw [succ_nsmul, hκ_add_l, ih, pow_succ]
  have hp_smul_zero : ∀ a : H, p • a = 0 := fun a => by
    calc p • a = (p : ZMod p) • a := (Nat.cast_smul_eq_nsmul (ZMod p) p a).symm
      _ = (0 : ZMod p) • a := by rw [ZMod.natCast_self]
      _ = 0 := zero_smul _ _
  have hκ_pow_p : ∀ a b : H, (κ a b) ^ p = 1 := fun a b => by
    rw [← hκ_nsmul, hp_smul_zero, hκ_0l]

  let Afun : H → H → ZMod p := fun a b => Classical.choose (exists_stdAddChar_of_pow_eq_one (hκ_pow_p a b))
  have hA_eq : ∀ a b : H, ZMod.stdAddChar (Afun a b) = κ a b :=
    fun a b => Classical.choose_spec (exists_stdAddChar_of_pow_eq_one (hκ_pow_p a b))
  have hA_add_l : ∀ a b c : H, Afun (a + b) c = Afun a c + Afun b c := fun a b c => by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul, hA_eq, hA_eq, hA_eq, hκ_add_l]
  have hA_add_r : ∀ a b c : H, Afun a (b + c) = Afun a b + Afun a c := fun a b c => by
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul, hA_eq, hA_eq, hA_eq, hκ_add_r]
  have hA_antisym : ∀ a b : H, Afun b a = -Afun a b := fun a b => by
    apply ZMod.injective_stdAddChar
    rw [hA_eq, ← star_stdAddChar, hA_eq, hκ_sym]
  have hsmul_add : ∀ (φ : H → ZMod p), (∀ x y, φ (x + y) = φ x + φ y) →
      ∀ (r : ZMod p) (x : H), φ (r • x) = r * φ x := by
    intro φ hφ r x
    have h0 : φ 0 = 0 := by
      have h := hφ 0 0; rw [add_zero] at h
      exact add_left_cancel (h.symm.trans (add_zero (φ 0)).symm)
    have hns : ∀ k : ℕ, φ (k • x) = (k : ZMod p) * φ x := fun k => by
      induction k with
      | zero => simp [h0]
      | succ m ih => rw [succ_nsmul, hφ, ih, Nat.cast_succ]; ring
    have hr : r • x = r.val • x := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    rw [hr, hns r.val, ZMod.natCast_zmod_val]
  let B : H →ₗ[ZMod p] H →ₗ[ZMod p] ZMod p :=
    { toFun := fun a =>
        { toFun := fun b => (2 : ZMod p)⁻¹ * Afun a b
          map_add' := fun b c => by rw [hA_add_r, mul_add]
          map_smul' := fun r b => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [hsmul_add (Afun a) (hA_add_r a) r b]; ring }
      map_add' := fun a b => by
        ext c; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hA_add_l, mul_add]
      map_smul' := fun r a => by
        ext c; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [hsmul_add (fun x => Afun x c) (fun x y => hA_add_l x y c) r a]; ring }
  have hB_diff : ∀ a b : H, B a b - B b a = Afun a b := fun a b => by
    change (2 : ZMod p)⁻¹ * Afun a b - (2 : ZMod p)⁻¹ * Afun b a = Afun a b
    rw [hA_antisym a b]
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
    have h1 : (2 : ZMod p)⁻¹ * Afun a b - (2 : ZMod p)⁻¹ * -Afun a b =
        ((2 : ZMod p)⁻¹ * (2 : ZMod p)) * Afun a b := by ring
    rw [h1, inv_mul_cancel₀ h2, one_mul]

  let σ₁ : H → H → ℂ := fun a b => σ a b * star (ZMod.stdAddChar (B a b))
  have hσ₁_norm : ∀ a b, ‖σ₁ a b‖ = 1 := fun a b => by
    dsimp only [σ₁]; rw [norm_mul, norm_star, hσ_norm, norm_stdAddChar_eq_one, mul_one]
  have hσ₁_0l : ∀ b, σ₁ 0 b = 1 := fun b => by
    dsimp only [σ₁]; rw [hσ_0l, map_zero, LinearMap.zero_apply, AddChar.map_zero_eq_one, star_one, mul_one]
  have hσ₁_0r : ∀ a, σ₁ a 0 = 1 := fun a => by
    dsimp only [σ₁]; rw [hσ_0r, map_zero, AddChar.map_zero_eq_one, star_one, mul_one]
  have hσ₁_coc : ∀ a b c : H, σ₁ a b * σ₁ (a + b) c = σ₁ b c * σ₁ a (b + c) := fun a b c => by
    dsimp only [σ₁]
    have hbil : B a b + B (a + b) c = B b c + B a (b + c) := by
      simp only [map_add, LinearMap.add_apply]; ring
    have hch : star (ZMod.stdAddChar (B a b) : ℂ) * star (ZMod.stdAddChar (B (a + b) c) : ℂ) =
        star (ZMod.stdAddChar (B b c) : ℂ) * star (ZMod.stdAddChar (B a (b + c)) : ℂ) := by
      rw [← star_mul', ← star_mul', ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hbil]
    calc σ a b * star (ZMod.stdAddChar (B a b)) * (σ (a + b) c * star (ZMod.stdAddChar (B (a + b) c)))
        = (σ a b * σ (a + b) c) * (star (ZMod.stdAddChar (B a b)) * star (ZMod.stdAddChar (B (a + b) c))) := by ring
      _ = (σ b c * σ a (b + c)) * (star (ZMod.stdAddChar (B b c)) * star (ZMod.stdAddChar (B a (b + c)))) := by
          rw [hσ_coc, hch]
      _ = σ b c * star (ZMod.stdAddChar (B b c)) * (σ a (b + c) * star (ZMod.stdAddChar (B a (b + c)))) := by ring
  have hσ₁_sym : ∀ a b : H, σ₁ a b = σ₁ b a := fun a b => by
    have h1 : σ₁ a b * star (σ₁ b a) = 1 := by
      dsimp only [σ₁]
      rw [star_mul', star_star]
      calc σ a b * star (ZMod.stdAddChar (B a b)) * (star (σ b a) * ZMod.stdAddChar (B b a))
          = κ a b * (star (ZMod.stdAddChar (B a b)) * ZMod.stdAddChar (B b a)) := by
            dsimp only [κ]; ring
        _ = ZMod.stdAddChar (Afun a b) * (ZMod.stdAddChar (-B a b) * ZMod.stdAddChar (B b a)) := by
            rw [hA_eq, star_stdAddChar]
        _ = ZMod.stdAddChar (Afun a b + (-B a b + B b a)) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        _ = 1 := by
            have hz : Afun a b + (-B a b + B b a) = 0 := by
              rw [← hB_diff a b]; ring
            rw [hz, AddChar.map_zero_eq_one]
    calc σ₁ a b = σ₁ a b * (star (σ₁ b a) * σ₁ b a) := by
            rw [star_mul_unit (hσ₁_norm b a), mul_one]
      _ = (σ₁ a b * star (σ₁ b a)) * σ₁ b a := by ring
      _ = σ₁ b a := by rw [h1, one_mul]

  let : CommMonoid (SymExt H σ₁) :=
    { one := ⟨1, by simp, 0⟩
      mul := fun a b => ⟨a.z * b.z * σ₁ a.x b.x, by simp [a.hz, b.hz, hσ₁_norm], a.x + b.x⟩
      mul_assoc := fun a b c => by
        rw [SymExt.ext_iff]
        refine ⟨?_, add_assoc _ _ _⟩
        change a.z * b.z * σ₁ a.x b.x * c.z * σ₁ (a.x + b.x) c.x =
          a.z * (b.z * c.z * σ₁ b.x c.x) * σ₁ a.x (b.x + c.x)
        calc a.z * b.z * σ₁ a.x b.x * c.z * σ₁ (a.x + b.x) c.x
            = a.z * b.z * c.z * (σ₁ a.x b.x * σ₁ (a.x + b.x) c.x) := by ring
          _ = a.z * b.z * c.z * (σ₁ b.x c.x * σ₁ a.x (b.x + c.x)) := by rw [hσ₁_coc]
          _ = a.z * (b.z * c.z * σ₁ b.x c.x) * σ₁ a.x (b.x + c.x) := by ring
      one_mul := fun a => by
        rw [SymExt.ext_iff]
        exact ⟨by change 1 * a.z * σ₁ 0 a.x = a.z; rw [one_mul, hσ₁_0l, mul_one], zero_add a.x⟩
      mul_one := fun a => by
        rw [SymExt.ext_iff]
        exact ⟨by change a.z * 1 * σ₁ a.x 0 = a.z; rw [mul_one, hσ₁_0r, mul_one], add_zero a.x⟩
      mul_comm := fun a b => by
        rw [SymExt.ext_iff]
        refine ⟨?_, add_comm _ _⟩
        change a.z * b.z * σ₁ a.x b.x = b.z * a.z * σ₁ b.x a.x
        rw [hσ₁_sym a.x b.x]; ring }
  have hpow_x : ∀ (g : SymExt H σ₁) (k : ℕ), (g ^ k).x = k • g.x := fun g k => by
    induction k with
    | zero => rw [pow_zero, zero_smul]; rfl
    | succ m ih =>
      rw [pow_succ, succ_nsmul]
      change (g ^ m).x + g.x = m • g.x + g.x
      rw [ih]
  have hscalar_pow : ∀ (u : ℂ) (hu : ‖u‖ = 1) (k : ℕ),
      (⟨u, hu, (0 : H)⟩ : SymExt H σ₁) ^ k = ⟨u ^ k, by rw [norm_pow, hu, one_pow], 0⟩ := by
    intro u hu k
    induction k with
    | zero => rw [pow_zero, SymExt.ext_iff]; exact ⟨(pow_zero u).symm, rfl⟩
    | succ m ih =>
      rw [pow_succ, ih, SymExt.ext_iff]
      refine ⟨?_, add_zero 0⟩
      change u ^ m * u * σ₁ 0 0 = u ^ (m + 1)
      rw [hσ₁_0l, mul_one, pow_succ]
  let b := Module.Basis.ofVectorSpace (ZMod p) H
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) H
  let : Fintype ι := Fintype.ofFinite ι
  have hprod_x : ∀ (f : ι → SymExt H σ₁), (∏ i : ι, f i).x = ∑ i : ι, (f i).x := by
    intro f
    refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
    · rfl
    · intro a s has ih
      rw [Finset.prod_insert has, Finset.sum_insert has]
      change (f a).x + (∏ i ∈ s, f i).x = (f a).x + ∑ i ∈ s, (f i).x
      rw [ih]
  let g0 : ι → SymExt H σ₁ := fun i => ⟨1, by simp, b i⟩
  let u_i : ι → ℂ := fun i =>
    Complex.exp (Complex.ofReal (-Complex.arg ((g0 i) ^ p).z / (p : ℝ)) * I)
  have hu_norm : ∀ i : ι, ‖u_i i‖ = 1 := fun i => Complex.norm_exp_ofReal_mul_I _
  have hu_pow : ∀ i : ι, (u_i i) ^ p * ((g0 i) ^ p).z = 1 := fun i => by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpow : (u_i i) ^ p = Complex.exp (Complex.ofReal (-Complex.arg ((g0 i) ^ p).z) * I) := by
      dsimp only [u_i]
      rw [← Complex.exp_nat_mul]
      congr 1
      rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast]
      have hp_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp_ne
      field_simp [hp_c]
    have harg : ((g0 i) ^ p).z = Complex.exp (Complex.ofReal (Complex.arg ((g0 i) ^ p).z) * I) := by
      have h := Complex.norm_mul_exp_arg_mul_I ((g0 i) ^ p).z
      rw [((g0 i) ^ p).hz, Complex.ofReal_one, one_mul] at h
      exact h.symm
    calc (u_i i) ^ p * ((g0 i) ^ p).z
        = Complex.exp (Complex.ofReal (-Complex.arg ((g0 i) ^ p).z) * I) *
            Complex.exp (Complex.ofReal (Complex.arg ((g0 i) ^ p).z) * I) := by
          rw [hpow]; congr 1
      _ = Complex.exp (Complex.ofReal (-Complex.arg ((g0 i) ^ p).z) * I +
            Complex.ofReal (Complex.arg ((g0 i) ^ p).z) * I) := (Complex.exp_add _ _).symm
      _ = Complex.exp 0 := by congr 1; rw [Complex.ofReal_neg]; ring
      _ = 1 := Complex.exp_zero
  let lift : ι → SymExt H σ₁ := fun i => ⟨u_i i, hu_norm i, b i⟩
  have hlift_pow_p : ∀ i : ι, (lift i) ^ p = 1 := fun i => by
    have hfac : lift i = (⟨u_i i, hu_norm i, 0⟩ : SymExt H σ₁) * g0 i := by
      rw [SymExt.ext_iff]
      refine ⟨?_, (zero_add _).symm⟩
      change u_i i = u_i i * 1 * σ₁ 0 (b i)
      rw [mul_one, hσ₁_0l, mul_one]
    rw [hfac, mul_pow, hscalar_pow (u_i i) (hu_norm i) p, SymExt.ext_iff]
    have hx0 : ((g0 i) ^ p).x = 0 := by
      rw [hpow_x]; exact hp_smul_zero (b i)
    refine ⟨?_, ?_⟩
    · change (u_i i) ^ p * ((g0 i) ^ p).z * σ₁ 0 ((g0 i) ^ p).x = 1
      rw [hx0, hσ₁_0l, mul_one, hu_pow i]
    · change 0 + ((g0 i) ^ p).x = 0
      rw [zero_add, hx0]
  have hlift_mod : ∀ (i : ι) (m : ℕ), (lift i) ^ (m % p) = (lift i) ^ m := fun i m => by
    conv_rhs => rw [← Nat.div_add_mod m p]
    rw [pow_add, pow_mul, hlift_pow_p i, one_pow, one_mul]
  let sec : H → SymExt H σ₁ := fun a => ∏ i : ι, (lift i) ^ (b.repr a i).val
  have hsec_x : ∀ a : H, (sec a).x = a := fun a => by
    dsimp only [sec]
    rw [hprod_x]
    have hterm : ∀ i : ι, ((lift i) ^ (b.repr a i).val).x = (b.repr a i) • b i := fun i => by
      rw [hpow_x]
      change (b.repr a i).val • b i = (b.repr a i) • b i
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
    simp_rw [hterm]
    exact b.sum_repr a
  have hsec_add : ∀ a₁ a₂ : H, sec (a₁ + a₂) = sec a₁ * sec a₂ := fun a₁ a₂ => by
    dsimp only [sec]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, Finsupp.add_apply, ZMod.val_add, hlift_mod, pow_add]
  let v : H → ℂ := fun a => (sec a).z
  have hv_norm : ∀ a : H, ‖v a‖ = 1 := fun a => (sec a).hz
  have hσ₁_split : ∀ a₁ a₂ : H, σ₁ a₁ a₂ = v (a₁ + a₂) * star (v a₁) * star (v a₂) := fun a₁ a₂ => by
    have hz := congrArg SymExt.z (hsec_add a₁ a₂)
    change v (a₁ + a₂) = v a₁ * v a₂ * σ₁ (sec a₁).x (sec a₂).x at hz
    rw [hsec_x a₁, hsec_x a₂] at hz
    calc σ₁ a₁ a₂
        = (v a₁ * v a₂ * σ₁ a₁ a₂) * star (v a₁) * star (v a₂) := by
          calc σ₁ a₁ a₂ = σ₁ a₁ a₂ * (v a₁ * star (v a₁)) * (v a₂ * star (v a₂)) := by
                rw [unit_mul_star (hv_norm a₁), unit_mul_star (hv_norm a₂), mul_one, mul_one]
            _ = (v a₁ * v a₂ * σ₁ a₁ a₂) * star (v a₁) * star (v a₂) := by ring
      _ = v (a₁ + a₂) * star (v a₁) * star (v a₂) := by rw [← hz]
  refine ⟨c₀, v, B, hc₀, hv_norm, fun a₁ a₂ => ?_⟩
  have hback1 : F₀ (a₁, a₂) = c₀ * σ a₁ a₂ := by
    dsimp only [σ]
    calc F₀ (a₁, a₂) = F₀ (a₁, a₂) * (c₀ * star c₀) := by rw [unit_mul_star hc₀, mul_one]
      _ = c₀ * (F₀ (a₁, a₂) * star c₀) := by ring
  have hback2 : σ a₁ a₂ = ZMod.stdAddChar (B a₁ a₂) * σ₁ a₁ a₂ := by
    dsimp only [σ₁]
    calc σ a₁ a₂ = σ a₁ a₂ * (ZMod.stdAddChar (B a₁ a₂) * star (ZMod.stdAddChar (B a₁ a₂))) := by
          rw [unit_mul_star (norm_stdAddChar_eq_one _), mul_one]
      _ = ZMod.stdAddChar (B a₁ a₂) * (σ a₁ a₂ * star (ZMod.stdAddChar (B a₁ a₂))) := by ring
  rw [hback1, hback2, hσ₁_split a₁ a₂]
  ring

private def cubeProd {H : Type*} [AddCommGroup H] (f : H × H → ℂ)
    (w : H × ((H × H) × (H × H))) : ℂ :=
  let h := w.1; let x₁ := w.2.1.1; let x₂ := w.2.1.2; let y₁ := w.2.2.1; let y₂ := w.2.2.2
  f (x₁, y₁) * star (f (x₁ + h, y₁ + h)) *
  star (f (x₁, y₂)) * f (x₁ + h, y₂ + h) *
  star (f (x₂, y₁)) * f (x₂ + h, y₁ + h) *
  f (x₂, y₂) * star (f (x₂ + h, y₂ + h))

private lemma betaVal_eq_avgR_cubeProd {H : Type*} [Fintype H] [AddCommGroup H] (f : H × H → ℂ) :
    betaVal f = avgR (fun w : H × ((H × H) × (H × H)) => (cubeProd f w).re) := by
  unfold betaVal box4
  rw [avgR_prod]
  congr 1; ext h
  rw [avg_re]
  congr 1; ext w
  dsimp only [rectProd, Tshift, cubeProd]
  congr 1
  simp only [star_mul', star_star]
  ring

private def rectRefl {H : Type*} [AddCommGroup H] (g : H × H → ℂ) (X Y : H) (p : H × H) : ℂ :=
  g (X + p.1, Y - p.2) * g (X, Y) * star (g (X + p.1, Y)) * star (g (X, Y - p.2))

private lemma norm_rectRefl {H : Type*} [AddCommGroup H] {g : H × H → ℂ}
    (hg : ∀ z, ‖g z‖ = 1) (X Y : H) (p : H × H) : ‖rectRefl g X Y p‖ = 1 := by
  unfold rectRefl
  simp only [norm_mul, norm_star, hg, mul_one]

private lemma coboundary_rectRefl {H : Type*} [AddCommGroup H] {g : H × H → ℂ}
    (hg : ∀ z, ‖g z‖ = 1) (X Y a b c : H) :
    coboundary (rectRefl g X Y) a b c =
      cubeProd g (b, ((X, X + a), (Y - b, Y - b - c))) := by
  unfold coboundary rectRefl cubeProd
  simp only [star_mul', star_star]
  have h1 : Y - (b + c) = Y - b - c := (sub_sub Y b c).symm
  have h2 : X + (a + b) = X + a + b := (add_assoc X a b).symm
  have h3 : Y - b + b = Y := sub_add_cancel Y b
  have h4 : Y - b - c + b = Y - c := by abel
  rw [h1, h2, h3, h4]
  set g00 := g (X, Y)
  set g0c := g (X, Y - c)
  set ga0 := g (X + a, Y)
  set gb0 := g (X + b, Y)
  set gbc := g (X + b, Y - c)
  set g0b := g (X, Y - b)
  set g0bc := g (X, Y - b - c)
  set gab := g (X + a, Y - b)
  set gabc := g (X + a, Y - b - c)
  set gab0 := g (X + a + b, Y)
  set gabc' := g (X + a + b, Y - c)
  have u00 := unit_mul_star (hg (X, Y))
  have u0c := unit_mul_star (hg (X, Y - c))
  have ua0 := unit_mul_star (hg (X + a, Y))
  calc (gbc * g00 * star gb0 * star g0c) * (gabc * g00 * star ga0 * star g0bc) *
        (star gabc' * star g00 * gab0 * g0c) * (star gab * star g00 * ga0 * g0b)
      = (g00 * star g00) * (g00 * star g00) * (g0c * star g0c) * (ga0 * star ga0) *
        (g0b * star gb0 * star g0bc * gbc * star gab * gab0 * gabc * star gabc') := by ring
    _ = g0b * star gb0 * star g0bc * gbc * star gab * gab0 * gabc * star gabc' := by
        rw [u00, u0c, ua0]; ring

lemma near_stability_subspace {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (f : H × H → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∃ (u v w : H → ℂ) (B : H →ₗ[ZMod p] H →ₗ[ZMod p] ZMod p),
      (∀ x, ‖u x‖ = 1) ∧ (∀ y, ‖v y‖ = 1) ∧ (∀ d, ‖w d‖ = 1) ∧
      l2Sq (fun z : H × H =>
        f z - u z.1 * v z.2 * w (z.1 - z.2) * ZMod.stdAddChar (B z.1 z.2)) ≤
        8192 * (1 - betaVal f) := by
  set ε : ℝ := 1 - betaVal f
  have hε_nn : 0 ≤ ε := by linarith [betaVal_le_one hf]
  by_cases hbig : 1 / 4096 ≤ ε
  ·
    let α : ℂ := optPhase (avg f)
    have hα : ‖α‖ = 1 := norm_optPhase _
    refine ⟨fun _ => α, fun _ => 1, fun _ => 1, 0,
      fun _ => hα, fun _ => norm_one, fun _ => norm_one, ?_⟩
    simp only [LinearMap.zero_apply, AddChar.map_zero_eq_one, mul_one]
    have hsq : l2Sq (fun z : H × H => f z - α) ≤ 2 := by
      unfold l2Sq
      have hpt : ∀ z : H × H, ‖f z - α‖ ^ 2 = ‖f z‖ ^ 2 + 1 - 2 * (star α * f z).re := fun z => by
        rw [norm_sub_sq_eq, hα, one_pow]
        have : f z * star α = star α * f z := mul_comm _ _
        rw [this]
      simp_rw [hpt]
      rw [avgR_sub, avgR_add, avgR_const, avgR_mul_left, ← avg_re, avg_mul_left]
      have hre : (star α * avg f).re = ‖avg f‖ := by
        dsimp only [α]; rw [star_optPhase_mul, Complex.ofReal_re]
      have hf2 : avgR (fun z : H × H => ‖f z‖ ^ 2) ≤ 1 :=
        avgR_le_const fun z => by nlinarith [hf z, norm_nonneg (f z)]
      linarith [norm_nonneg (avg f)]
    linarith
  ·
    push Not at hbig
    let g : H × H → ℂ := fun z => optPhase (f z)
    have hg : ∀ z, ‖g z‖ = 1 := fun z => norm_optPhase (f z)
    have hfg : ∀ z, f z = Complex.ofReal ‖f z‖ * g z := fun z => (norm_mul_optPhase (f z)).symm
    have hfg_dist : ∀ z, ‖f z - g z‖ = 1 - ‖f z‖ := fun z => norm_sub_optPhase (hf z)

    let W := H × ((H × H) × (H × H))
    let m : W → ℝ := fun w =>
      let h := w.1; let x₁ := w.2.1.1; let x₂ := w.2.1.2; let y₁ := w.2.2.1; let y₂ := w.2.2.2
      ‖f (x₁, y₁)‖ * ‖f (x₁ + h, y₁ + h)‖ * ‖f (x₁, y₂)‖ * ‖f (x₁ + h, y₂ + h)‖ *
      ‖f (x₂, y₁)‖ * ‖f (x₂ + h, y₁ + h)‖ * ‖f (x₂, y₂)‖ * ‖f (x₂ + h, y₂ + h)‖
    have hm_nn : ∀ w : W, 0 ≤ m w := fun w => by dsimp only [m]; positivity
    have hm_le_first : ∀ w : W, m w ≤ ‖f (w.2.1.1, w.2.2.1)‖ := fun w => by
      dsimp only [m]
      have h7 : ‖f (w.2.1.1 + w.1, w.2.2.1 + w.1)‖ * ‖f (w.2.1.1, w.2.2.2)‖ *
          ‖f (w.2.1.1 + w.1, w.2.2.2 + w.1)‖ * ‖f (w.2.1.2, w.2.2.1)‖ *
          ‖f (w.2.1.2 + w.1, w.2.2.1 + w.1)‖ * ‖f (w.2.1.2, w.2.2.2)‖ *
          ‖f (w.2.1.2 + w.1, w.2.2.2 + w.1)‖ ≤ 1 := by
        refine mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀
          (hf _) (norm_nonneg _) (hf _)) (by positivity) (hf _)) (by positivity) (hf _))
          (by positivity) (hf _)) (by positivity) (hf _)) (by positivity) (hf _)
      calc ‖f (w.2.1.1, w.2.2.1)‖ * ‖f (w.2.1.1 + w.1, w.2.2.1 + w.1)‖ * ‖f (w.2.1.1, w.2.2.2)‖ *
            ‖f (w.2.1.1 + w.1, w.2.2.2 + w.1)‖ * ‖f (w.2.1.2, w.2.2.1)‖ *
            ‖f (w.2.1.2 + w.1, w.2.2.1 + w.1)‖ * ‖f (w.2.1.2, w.2.2.2)‖ *
            ‖f (w.2.1.2 + w.1, w.2.2.2 + w.1)‖
          = ‖f (w.2.1.1, w.2.2.1)‖ * (‖f (w.2.1.1 + w.1, w.2.2.1 + w.1)‖ * ‖f (w.2.1.1, w.2.2.2)‖ *
            ‖f (w.2.1.1 + w.1, w.2.2.2 + w.1)‖ * ‖f (w.2.1.2, w.2.2.1)‖ *
            ‖f (w.2.1.2 + w.1, w.2.2.1 + w.1)‖ * ‖f (w.2.1.2, w.2.2.2)‖ *
            ‖f (w.2.1.2 + w.1, w.2.2.2 + w.1)‖) := by ring
        _ ≤ ‖f (w.2.1.1, w.2.2.1)‖ * 1 := mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
        _ = ‖f (w.2.1.1, w.2.2.1)‖ := mul_one _
    have hm_le_one : ∀ w : W, m w ≤ 1 := fun w => (hm_le_first w).trans (hf _)
    have hcube_fac : ∀ w : W, cubeProd f w = Complex.ofReal (m w) * cubeProd g w := fun w => by
      dsimp only [cubeProd, m]
      have hstar : ∀ z : H × H, star (f z) = Complex.ofReal ‖f z‖ * star (g z) := fun z => by
        conv_lhs => rw [hfg z]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
      conv_lhs =>
        rw [hfg (w.2.1.1, w.2.2.1), hstar (w.2.1.1 + w.1, w.2.2.1 + w.1),
            hstar (w.2.1.1, w.2.2.2), hfg (w.2.1.1 + w.1, w.2.2.2 + w.1),
            hstar (w.2.1.2, w.2.2.1), hfg (w.2.1.2 + w.1, w.2.2.1 + w.1),
            hfg (w.2.1.2, w.2.2.2), hstar (w.2.1.2 + w.1, w.2.2.2 + w.1)]
      push_cast; ring
    have hC_norm : ∀ w : W, ‖cubeProd g w‖ = 1 := fun w => by
      dsimp only [cubeProd]; simp only [norm_mul, norm_star, hg, mul_one]
    have hcube_re : ∀ w : W, (cubeProd f w).re = m w * (cubeProd g w).re := fun w => by
      rw [hcube_fac w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have havg_m : avgR (fun w : W => 1 - m w) ≤ ε := by
      have h1 : ε = avgR (fun w : W => 1 - (cubeProd f w).re) := by
        dsimp only [ε]; rw [betaVal_eq_avgR_cubeProd, avgR_sub, avgR_const]
      rw [h1]
      refine avgR_mono fun w => ?_
      rw [hcube_re w]
      have hcre : (cubeProd g w).re ≤ 1 := (Complex.re_le_norm _).trans_eq (hC_norm w)
      nlinarith [hm_nn w]
    have havg_norm_f : avgR (fun z : H × H => 1 - ‖f z‖) ≤ ε := by
      have hproj : avgR (fun z : H × H => 1 - ‖f z‖) =
          avgR (fun w : W => 1 - ‖f (w.2.1.1, w.2.2.1)‖) := by
        let e : W ≃ (H × H) × (H × H × H) :=
          { toFun := fun w => ((w.2.1.1, w.2.2.1), (w.1, w.2.1.2, w.2.2.2))
            invFun := fun p => (p.2.1, ((p.1.1, p.2.2.1), (p.1.2, p.2.2.2)))
            left_inv := fun w => by rcases w with ⟨h, ⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩; rfl
            right_inv := fun p => by rcases p with ⟨⟨x₁, y₁⟩, ⟨h, x₂, y₂⟩⟩; rfl }
        calc avgR (fun z : H × H => 1 - ‖f z‖)
            = avgR (fun p : (H × H) × (H × H × H) => 1 - ‖f p.1‖) := by
              rw [avgR_prod (fun p : (H × H) × (H × H × H) => 1 - ‖f p.1‖)]
              dsimp only; simp_rw [avgR_const]
          _ = avgR (fun w : W => 1 - ‖f (e w).1‖) :=
              (avgR_equiv e (fun p : (H × H) × (H × H × H) => 1 - ‖f p.1‖)).symm
          _ = avgR (fun w : W => 1 - ‖f (w.2.1.1, w.2.2.1)‖) := rfl
      rw [hproj]
      exact (avgR_mono fun w => by linarith [hm_le_first w]).trans havg_m
    have havg_C : avgR (fun w : W => ‖1 - cubeProd g w‖ ^ 2) ≤ 4 * ε := by
      have hpt : ∀ w : W, 1 - (cubeProd g w).re ≤ (1 - (cubeProd f w).re) + (1 - m w) := fun w => by
        rw [hcube_re w]
        have hcre : -1 ≤ (cubeProd g w).re := by
          have := (Complex.abs_re_le_norm (cubeProd g w)).trans_eq (hC_norm w)
          exact (abs_le.mp this).1
        nlinarith [hm_le_one w]
      have hre_avg : avgR (fun w : W => 1 - (cubeProd g w).re) ≤ 2 * ε := by
        calc avgR (fun w : W => 1 - (cubeProd g w).re)
            ≤ avgR (fun w : W => (1 - (cubeProd f w).re) + (1 - m w)) := avgR_mono hpt
          _ = avgR (fun w : W => 1 - (cubeProd f w).re) + avgR (fun w : W => 1 - m w) := avgR_add _ _
          _ ≤ ε + ε := by
              have h1 : avgR (fun w : W => 1 - (cubeProd f w).re) = ε := by
                dsimp only [ε]; rw [betaVal_eq_avgR_cubeProd, avgR_sub, avgR_const]
              linarith
          _ = 2 * ε := by ring
      have hsq_eq : (fun w : W => ‖1 - cubeProd g w‖ ^ 2) = fun w => 2 * (1 - (cubeProd g w).re) := by
        ext w; exact norm_one_sub_sq_unit (hC_norm w)
      rw [hsq_eq, avgR_mul_left]
      linarith

    have hXY_ex : ∃ xy : H × H,
        l2Sq (fun abc : H × H × H => 1 - coboundary (rectRefl g xy.1 xy.2) abc.1 abc.2.1 abc.2.2) ≤ 4 * ε := by
      let e : (H × H) × (H × H × H) ≃ W :=
        { toFun := fun p => (p.2.2.1, ((p.1.1, p.1.1 + p.2.1), (p.1.2 - p.2.2.1, p.1.2 - p.2.2.1 - p.2.2.2)))
          invFun := fun w =>
            ((w.2.1.1, w.2.2.1 + w.1), (w.2.1.2 - w.2.1.1, w.1, w.2.2.1 - w.2.2.2))
          left_inv := fun p => by
            rcases p with ⟨⟨X, Y⟩, ⟨a, b, c⟩⟩
            exact Prod.ext (Prod.ext rfl (sub_add_cancel Y b))
              (Prod.ext (add_sub_cancel_left X a) (Prod.ext rfl (sub_sub_cancel (Y - b) c)))
          right_inv := fun w => by
            rcases w with ⟨h, ⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
            exact Prod.ext rfl
              (Prod.ext (Prod.ext rfl (add_sub_cancel x₁ x₂))
                (Prod.ext (add_sub_cancel_right y₁ h) (by dsimp only; rw [add_sub_cancel_right, sub_sub_cancel]))) }
      have havg_eq : avgR (fun xy : H × H =>
          l2Sq (fun abc : H × H × H => 1 - coboundary (rectRefl g xy.1 xy.2) abc.1 abc.2.1 abc.2.2)) =
          avgR (fun w : W => ‖1 - cubeProd g w‖ ^ 2) := by
        unfold l2Sq
        rw [← avgR_prod (fun p : (H × H) × (H × H × H) =>
          ‖1 - coboundary (rectRefl g p.1.1 p.1.2) p.2.1 p.2.2.1 p.2.2.2‖ ^ 2)]
        have hcomp : (fun p : (H × H) × (H × H × H) =>
            ‖1 - coboundary (rectRefl g p.1.1 p.1.2) p.2.1 p.2.2.1 p.2.2.2‖ ^ 2) =
            (fun p => ‖1 - cubeProd g (e p)‖ ^ 2) := by
          ext ⟨⟨X, Y⟩, ⟨a, b, c⟩⟩
          exact congrArg (fun z => ‖1 - z‖ ^ 2) (coboundary_rectRefl hg X Y a b c)
        rw [hcomp]
        exact avgR_equiv e (fun w : W => ‖1 - cubeProd g w‖ ^ 2)
      obtain ⟨xy, hxy⟩ := exists_le_avgR (fun xy : H × H =>
        l2Sq (fun abc : H × H × H => 1 - coboundary (rectRefl g xy.1 xy.2) abc.1 abc.2.1 abc.2.2))
      exact ⟨xy, hxy.trans (havg_eq ▸ havg_C)⟩
    obtain ⟨⟨X, Y⟩, hXY⟩ := hXY_ex
    set F : H × H → ℂ := rectRefl g X Y
    set q : ℝ := l2Norm (fun abc : H × H × H => 1 - coboundary F abc.1 abc.2.1 abc.2.2)
    have hq_sq : q ^ 2 ≤ 4 * ε := by rw [l2Norm_sq]; exact hXY
    have hq_le : q ≤ 1 / 32 := by
      have hlt : q ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by linarith
      nlinarith [l2Norm_nonneg (fun abc : H × H × H => 1 - coboundary F abc.1 abc.2.1 abc.2.2)]

    obtain ⟨F₀, hF₀_norm, hF₀_coc, hF₀_dist⟩ := cocycle_repair F (norm_rectRefl hg X Y) hq_le
    obtain ⟨c₀, v₀, B₀, hc₀, hv₀, hF₀_form⟩ := cocycle_classification hp F₀ hF₀_norm hF₀_coc

    let uH : H → ℂ := fun x =>
      c₀ * g (x, Y) * star (g (X, Y)) * star (v₀ (x - X)) *
      ZMod.stdAddChar (B₀ x Y) * ZMod.stdAddChar (-B₀ X Y)
    let vH : H → ℂ := fun y =>
      g (X, y) * star (v₀ (Y - y)) * ZMod.stdAddChar (B₀ X y)
    let wH : H → ℂ := fun d => v₀ (d + (Y - X))
    let BH : H →ₗ[ZMod p] H →ₗ[ZMod p] ZMod p := -B₀
    have huH : ∀ x, ‖uH x‖ = 1 := fun x => by
      dsimp only [uH]
      simp only [norm_mul, norm_star, hc₀, hg, hv₀, norm_stdAddChar_eq_one, mul_one]
    have hvH : ∀ y, ‖vH y‖ = 1 := fun y => by
      dsimp only [vH]
      simp only [norm_mul, norm_star, hg, hv₀, norm_stdAddChar_eq_one, mul_one]
    have hwH : ∀ d, ‖wH d‖ = 1 := fun d => hv₀ _
    let s₀ : H × H → ℂ := fun z =>
      uH z.1 * vH z.2 * wH (z.1 - z.2) * ZMod.stdAddChar (BH z.1 z.2)
    have hs₀_norm : ∀ z, ‖s₀ z‖ = 1 := fun z => by
      dsimp only [s₀]
      simp only [norm_mul, huH, hvH, hwH, norm_stdAddChar_eq_one, mul_one]
    have hs₀_eq : ∀ a b : H,
        s₀ (X + a, Y - b) = F₀ (a, b) * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
      intro a b
      dsimp only [s₀, uH, vH, wH, BH]
      rw [hF₀_form a b]
      have h1 : X + a - X = a := add_sub_cancel_left X a
      have h2 : Y - (Y - b) = b := sub_sub_cancel Y b
      have h3 : (X + a) - (Y - b) + (Y - X) = a + b := by abel
      have h4 : B₀ (X + a) Y + (-B₀ X Y) + B₀ X (Y - b) + (-B₀ (X + a) (Y - b)) = B₀ a b := by
        simp only [map_add, map_sub, LinearMap.add_apply]; ring
      rw [h1, h2, h3]
      simp only [LinearMap.neg_apply]
      calc c₀ * g (X + a, Y) * star (g (X, Y)) * star (v₀ a) *
              ZMod.stdAddChar (B₀ (X + a) Y) * ZMod.stdAddChar (-B₀ X Y) *
              (g (X, Y - b) * star (v₀ b) * ZMod.stdAddChar (B₀ X (Y - b))) *
              v₀ (a + b) * ZMod.stdAddChar (-B₀ (X + a) (Y - b))
          = (c₀ * v₀ (a + b) * star (v₀ a) * star (v₀ b) * g (X + a, Y) * g (X, Y - b) * star (g (X, Y))) *
              (ZMod.stdAddChar (B₀ (X + a) Y) * ZMod.stdAddChar (-B₀ X Y) *
               ZMod.stdAddChar (B₀ X (Y - b)) * ZMod.stdAddChar (-B₀ (X + a) (Y - b))) := by ring
        _ = (c₀ * v₀ (a + b) * star (v₀ a) * star (v₀ b) * g (X + a, Y) * g (X, Y - b) * star (g (X, Y))) *
              ZMod.stdAddChar (B₀ (X + a) Y + (-B₀ X Y) + B₀ X (Y - b) + (-B₀ (X + a) (Y - b))) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        _ = c₀ * ZMod.stdAddChar (B₀ a b) * v₀ (a + b) * star (v₀ a) * star (v₀ b) *
              g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by rw [h4]; ring
    have hg_s₀_sq : l2Sq (fun z : H × H => g z - s₀ z) ≤ 7744 * ε := by
      let e : H × H ≃ H × H :=
        { toFun := fun p => (X + p.1, Y - p.2)
          invFun := fun z => (z.1 - X, Y - z.2)
          left_inv := fun p => by ext <;> dsimp <;> abel
          right_inv := fun z => by ext <;> dsimp <;> abel }
      have heq : l2Sq (fun z : H × H => g z - s₀ z) = l2Sq (fun p : H × H => F p - F₀ p) := by
        unfold l2Sq
        rw [← avgR_equiv e (fun z : H × H => ‖g z - s₀ z‖ ^ 2)]
        congr 1; ext ⟨a, b⟩
        change ‖g (X + a, Y - b) - s₀ (X + a, Y - b)‖ ^ 2 = ‖F (a, b) - F₀ (a, b)‖ ^ 2
        rw [hs₀_eq a b]
        have hg_fac : g (X + a, Y - b) =
            F (a, b) * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by
          dsimp only [F, rectRefl]
          calc g (X + a, Y - b)
              = g (X + a, Y - b) * (g (X, Y) * star (g (X, Y))) *
                  (star (g (X + a, Y)) * g (X + a, Y)) * (star (g (X, Y - b)) * g (X, Y - b)) := by
                rw [unit_mul_star (hg _), star_mul_unit (hg _), star_mul_unit (hg _),
                    mul_one, mul_one, mul_one]
            _ = g (X + a, Y - b) * g (X, Y) * star (g (X + a, Y)) * star (g (X, Y - b)) *
                  g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) := by ring
        rw [hg_fac]
        have hdiff : F (a, b) * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) -
            F₀ (a, b) * g (X + a, Y) * g (X, Y - b) * star (g (X, Y)) =
            (F (a, b) - F₀ (a, b)) * (g (X + a, Y) * g (X, Y - b) * star (g (X, Y))) := by ring
        rw [hdiff, norm_mul, norm_mul, norm_mul, norm_star, hg, hg, hg, mul_one, mul_one, mul_one]
      rw [heq, ← l2Norm_sq]
      have hsq44 : (l2Norm (fun p : H × H => F p - F₀ p)) ^ 2 ≤ (44 * q) ^ 2 :=
        pow_le_pow_left₀ (l2Norm_nonneg _) hF₀_dist 2
      nlinarith

    have hre_gs : 1 - 3872 * ε ≤ avgR (fun z : H × H => (g z * star (s₀ z)).re) := by
      have heq : l2Sq (fun z : H × H => g z - s₀ z) =
          2 - 2 * avgR (fun z : H × H => (g z * star (s₀ z)).re) := by
        unfold l2Sq
        have hpt : ∀ z : H × H, ‖g z - s₀ z‖ ^ 2 = 2 - 2 * (g z * star (s₀ z)).re := fun z => by
          rw [norm_sub_sq_eq, hg z, hs₀_norm z]; ring
        simp_rw [hpt]
        rw [avgR_sub, avgR_const, avgR_mul_left]
      linarith
    have hre_fs : 1 - 4096 * ε ≤ avgR (fun z : H × H => (f z * star (s₀ z)).re) := by
      have hpt : ∀ z : H × H, (g z * star (s₀ z)).re - (f z * star (s₀ z)).re ≤ 1 - ‖f z‖ := fun z => by
        rw [← Complex.sub_re]
        have h1 : g z * star (s₀ z) - f z * star (s₀ z) = (g z - f z) * star (s₀ z) := by ring
        rw [h1]
        calc ((g z - f z) * star (s₀ z)).re
            ≤ ‖(g z - f z) * star (s₀ z)‖ := Complex.re_le_norm _
          _ = ‖f z - g z‖ := by rw [norm_mul, norm_star, hs₀_norm z, mul_one, norm_sub_rev]
          _ = 1 - ‖f z‖ := hfg_dist z
      have hdiff : avgR (fun z : H × H => (g z * star (s₀ z)).re) -
          avgR (fun z : H × H => (f z * star (s₀ z)).re) ≤ ε := by
        rw [← avgR_sub]
        exact (avgR_mono hpt).trans havg_norm_f
      linarith
    refine ⟨uH, vH, wH, BH, huH, hvH, hwH, ?_⟩
    have hfinal : l2Sq (fun z : H × H => f z - s₀ z) ≤
        2 - 2 * avgR (fun z : H × H => (f z * star (s₀ z)).re) := by
      unfold l2Sq
      have hpt : ∀ z : H × H, ‖f z - s₀ z‖ ^ 2 ≤ 2 - 2 * (f z * star (s₀ z)).re := fun z => by
        rw [norm_sub_sq_eq, hs₀_norm z]
        have h1 : ‖f z‖ ^ 2 ≤ 1 := by nlinarith [hf z, norm_nonneg (f z)]
        linarith
      calc avgR (fun z : H × H => ‖f z - s₀ z‖ ^ 2)
          ≤ avgR (fun z : H × H => 2 - 2 * (f z * star (s₀ z)).re) := avgR_mono hpt
        _ = 2 - 2 * avgR (fun z : H × H => (f z * star (s₀ z)).re) := by
            rw [avgR_sub, avgR_const, avgR_mul_left]
    change l2Sq (fun z : H × H => f z - s₀ z) ≤ 8192 * ε
    linarith

theorem near_cosets (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : NearCosetsProp p := by
  intro n H a₀ b₀ g hg
  let f : H × H → ℂ := fun z => g (a₀ + z.1.1, b₀ + z.2.1)
  have hf : ∀ z : H × H, ‖f z‖ ≤ 1 := fun z => hg z.1 z.2
  obtain ⟨uH, vH, wH, BH, huH, hvH, hwH, herr⟩ := near_stability_subspace hp f hf

  obtain ⟨K, hK⟩ := Submodule.exists_isCompl H
  let proj : 𝔽 p n →ₗ[ZMod p] H := LinearMap.ofIsCompl hK LinearMap.id 0
  have hproj : ∀ x : H, proj x.1 = x := fun x => LinearMap.ofIsCompl_apply_left hK x
  let M : Fin n → Fin n → ZMod p := fun i j => BH (proj (Pi.single i 1)) (proj (Pi.single j 1))
  have hM_eval : ∀ a b : 𝔽 p n,
      (∑ i : Fin n, ∑ j : Fin n, a i * M i j * b j) = BH (proj a) (proj b) := by
    intro a b
    have hdecomp : ∀ x : 𝔽 p n, x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod p) := fun x => by
      ext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp a, hdecomp b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [M]; ring
  let u : 𝔽 p n → ℂ := fun a =>
    uH (proj (a - a₀)) * ZMod.stdAddChar (-BH (proj a) (proj b₀) + BH (proj a₀) (proj b₀))
  let v : 𝔽 p n → ℂ := fun b =>
    vH (proj (b - b₀)) * ZMod.stdAddChar (-BH (proj a₀) (proj b))
  let w : 𝔽 p n → ℂ := fun d => wH (proj (d - (a₀ - b₀)))
  have hu_bd : ∀ a, ‖u a‖ ≤ 1 := fun a => by
    dsimp only [u]; rw [norm_mul, huH, norm_stdAddChar_eq_one, mul_one]
  have hv_bd : ∀ b, ‖v b‖ ≤ 1 := fun b => by
    dsimp only [v]; rw [norm_mul, hvH, norm_stdAddChar_eq_one, mul_one]
  have hw_bd : ∀ d, ‖w d‖ ≤ 1 := fun d => le_of_eq (hwH _)
  refine ⟨TestPhase u v w M, ⟨u, v, w, M, hu_bd, hv_bd, hw_bd, rfl⟩, ?_⟩
  have hagree : ∀ z : H × H,
      TestPhase u v w M (a₀ + z.1.1, b₀ + z.2.1) =
        uH z.1 * vH z.2 * wH (z.1 - z.2) * ZMod.stdAddChar (BH z.1 z.2) := by
    rintro ⟨x, y⟩
    unfold TestPhase
    dsimp only [u, v, w]
    rw [hM_eval]
    have hpx : proj (a₀ + x.1 - a₀) = x := by rw [add_sub_cancel_left]; exact hproj x
    have hpy : proj (b₀ + y.1 - b₀) = y := by rw [add_sub_cancel_left]; exact hproj y
    have hpd : proj ((a₀ + x.1) - (b₀ + y.1) - (a₀ - b₀)) = x - y := by
      have h1 : (a₀ + x.1) - (b₀ + y.1) - (a₀ - b₀) = (x - y).1 := by
        change (a₀ + x.1) - (b₀ + y.1) - (a₀ - b₀) = x.1 - y.1; abel
      rw [h1]; exact hproj (x - y)
    have hpa : proj (a₀ + x.1) = proj a₀ + x := by rw [map_add, hproj]
    have hpb : proj (b₀ + y.1) = proj b₀ + y := by rw [map_add, hproj]
    have hB_id : (-BH (proj a₀ + x) (proj b₀) + BH (proj a₀) (proj b₀)) +
        (-BH (proj a₀) (proj b₀ + y)) + BH (proj a₀ + x) (proj b₀ + y) = BH x y := by
      simp only [map_add, LinearMap.add_apply]; ring
    rw [hpx, hpy, hpd, hpa, hpb]
    calc uH x * ZMod.stdAddChar (-BH (proj a₀ + x) (proj b₀) + BH (proj a₀) (proj b₀)) *
            (vH y * ZMod.stdAddChar (-BH (proj a₀) (proj b₀ + y))) * wH (x - y) *
            ZMod.stdAddChar (BH (proj a₀ + x) (proj b₀ + y))
        = uH x * vH y * wH (x - y) *
            (ZMod.stdAddChar (-BH (proj a₀ + x) (proj b₀) + BH (proj a₀) (proj b₀)) *
             ZMod.stdAddChar (-BH (proj a₀) (proj b₀ + y)) *
             ZMod.stdAddChar (BH (proj a₀ + x) (proj b₀ + y))) := by ring
      _ = uH x * vH y * wH (x - y) *
            ZMod.stdAddChar ((-BH (proj a₀ + x) (proj b₀) + BH (proj a₀) (proj b₀)) +
              (-BH (proj a₀) (proj b₀ + y)) + BH (proj a₀ + x) (proj b₀ + y)) := by
          rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      _ = uH x * vH y * wH (x - y) * ZMod.stdAddChar (BH x y) := by rw [hB_id]
  have hfun : (fun z : H × H => g (a₀ + z.1.1, b₀ + z.2.1) - TestPhase u v w M (a₀ + z.1.1, b₀ + z.2.1)) =
      (fun z : H × H => f z - uH z.1 * vH z.2 * wH (z.1 - z.2) * ZMod.stdAddChar (BH z.1 z.2)) := by
    ext z; rw [hagree z]
  rw [hfun]
  exact herr

end M3_Stability

section M4_ScalarApprox

private lemma real_cosh_le_exp_sq_half (r : ℝ) : Real.cosh r ≤ Real.exp (r ^ 2 / 2) := by
  suffices hnn : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 r with hr | hr
    · exact hnn r hr
    · have h1 := hnn (-r) (by linarith)
      rw [Real.cosh_neg, neg_sq] at h1
      exact h1
  intro x hx
  have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t => by
      have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 : HasDerivAt f (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
        h1.sub (Real.hasDerivAt_sinh t)
      rwa [show 1 * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t by ring] at h2
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0))
    intro t ht
    have h0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [f, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2) / 2) * Real.cosh t
  have hgderiv : ∀ t : ℝ, HasDerivAt g (Real.exp (-(t ^ 2) / 2) * (Real.sinh t - t * Real.cosh t)) t :=
    fun t => by
      have harg : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t :=
          hasDerivAt_pow 2 t
        have hdiv : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-((2 : ℕ) * t ^ (2 - 1)) / 2) t :=
          hsq.neg.div_const 2
        rwa [show -((2 : ℕ) * t ^ (2 - 1)) / 2 = -t by norm_num; ring] at hdiv
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2) / 2))
          (Real.exp (-(t ^ 2) / 2) * (-t)) t := harg.exp
      have hprod : HasDerivAt g
          (Real.exp (-(t ^ 2) / 2) * (-t) * Real.cosh t + Real.exp (-(t ^ 2) / 2) * Real.sinh t) t :=
        hexp.mul (Real.hasDerivAt_cosh t)
      rwa [show Real.exp (-(t ^ 2) / 2) * (-t) * Real.cosh t + Real.exp (-(t ^ 2) / 2) * Real.sinh t =
          Real.exp (-(t ^ 2) / 2) * (Real.sinh t - t * Real.cosh t) by ring] at hprod
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hgderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hgderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hgderiv t).deriv]
        have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
        have hle := hsinh_le t ht0
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
  have hgx : g x ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
    Real.cosh_zero, mul_one] at hgx
  have hmul := mul_le_mul_of_nonneg_left hgx (Real.exp_pos (x ^ 2 / 2)).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add] at hmul
  have hzero : x ^ 2 / 2 + -(x ^ 2) / 2 = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul] at hmul
  exact hmul

private lemma exp_chord_bound {r u : ℝ} (hr : 0 < r) (hu : |u| ≤ r) :
    Real.exp u ≤ ((r + u) / (2 * r)) * Real.exp r + ((r - u) / (2 * r)) * Real.exp (-r) := by
  have habs := abs_le.mp hu
  have h1 : 0 ≤ (r + u) / (2 * r) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (r - u) / (2 * r) := div_nonneg (by linarith) (by linarith)
  have hsum : (r + u) / (2 * r) + (r - u) / (2 * r) = 1 := by field_simp [hr.ne']; ring
  have hcomb : ((r + u) / (2 * r)) • r + ((r - u) / (2 * r)) • (-r) = u := by
    simp only [smul_eq_mul]; field_simp [hr.ne']; ring
  have hconv := convexOn_exp.2 (Set.mem_univ r) (Set.mem_univ (-r)) h1 h2 hsum
  rw [hcomb] at hconv
  simpa only [smul_eq_mul] using hconv

private lemma stdAddChar_one_ne_one {p : ℕ} [Fact p.Prime] :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ≠ 1 := by
  intro h
  have h1 : (1 : ZMod p) = ((1 : ℤ) : ZMod p) := by simp
  rw [h1, ZMod.stdAddChar_coe] at h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpi : (2 * ↑Real.pi * I : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.I_ne_zero
  have hdiv : (1 : ℂ) / (p : ℂ) = (k : ℂ) := by
    have hmul : (2 * ↑Real.pi * I : ℂ) * ((1 : ℂ) / (p : ℂ)) = (2 * ↑Real.pi * I : ℂ) * (k : ℂ) := by
      calc (2 * ↑Real.pi * I : ℂ) * ((1 : ℂ) / (p : ℂ))
          = 2 * ↑Real.pi * I * ↑(1 : ℤ) / ↑p := by push_cast; ring
        _ = ↑k * (2 * ↑Real.pi * I) := hk
        _ = (2 * ↑Real.pi * I : ℂ) * (k : ℂ) := by ring
    exact mul_left_cancel₀ hpi hmul
  have hre := congrArg Complex.re hdiv
  have hre' : (1 : ℝ) / (p : ℝ) = (k : ℝ) := by
    have hcast : ((1 : ℂ) / (p : ℂ)) = Complex.ofReal ((1 : ℝ) / (p : ℝ)) := by
      simp
    rw [hcast, Complex.ofReal_re, Complex.intCast_re] at hre
    exact hre
  have hk_gt : (0 : ℝ) < (k : ℝ) := by rw [← hre']; positivity
  have hk_lt : (k : ℝ) < 1 := by
    rw [← hre', div_lt_one hp_pos]; linarith
  have hk_int_pos : (0 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_int_lt : k < (1 : ℤ) := by exact_mod_cast hk_lt
  omega

private lemma stdAddChar_ne_one_of_ne_zero {p : ℕ} [Fact p.Prime] {t : ZMod p} (ht : t ≠ 0) :
    (ZMod.stdAddChar t : ℂ) ≠ 1 := by
  intro h
  have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  have hval : (t⁻¹.val : ZMod p) = t⁻¹ := ZMod.natCast_zmod_val t⁻¹
  have hpow : (ZMod.stdAddChar (1 : ZMod p) : ℂ) = 1 := by
    calc (ZMod.stdAddChar (1 : ZMod p) : ℂ)
        = ZMod.stdAddChar (t⁻¹ * t) := by rw [hinv]
      _ = ZMod.stdAddChar ((t⁻¹.val : ℕ) • t) := by rw [nsmul_eq_mul, hval]
      _ = (ZMod.stdAddChar t : ℂ) ^ t⁻¹.val := AddChar.map_nsmul_eq_pow _ _ _
      _ = 1 ^ t⁻¹.val := by rw [h]
      _ = 1 := one_pow _
  exact stdAddChar_one_ne_one hpow

private lemma avg_stdAddChar_eq_zero {p : ℕ} [Fact p.Prime] :
    avg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ)) = 0 := by
  have hshift := avg_shift (1 : ZMod p) (fun t : ZMod p => (ZMod.stdAddChar t : ℂ))
  have hmul : (ZMod.stdAddChar (1 : ZMod p) : ℂ) * avg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ)) =
      avg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ)) := by
    rw [← avg_mul_left]
    convert hshift using 2
    ext t
    rw [← AddChar.map_add_eq_mul, add_comm]
  have hsub : ((ZMod.stdAddChar (1 : ZMod p) : ℂ) - 1) *
      avg (fun t : ZMod p => (ZMod.stdAddChar t : ℂ)) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr stdAddChar_one_ne_one)

private lemma avgR_exp_le_of_mean_zero {p : ℕ} [Fact p.Prime] {U : ZMod p → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hmean : avgR U = 0) (hbd : ∀ t, |U t| ≤ r) :
    avgR (fun t : ZMod p => Real.exp (U t)) ≤ Real.exp (r ^ 2 / 2) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hU0 : ∀ t, U t = 0 := fun t => abs_nonpos_iff.mp (hbd t)
    simp_rw [hU0, Real.exp_zero, avgR_const]
    norm_num
  · have hpt : ∀ t : ZMod p,
        Real.exp (U t) ≤ ((r + U t) / (2 * r)) * Real.exp r +
          ((r - U t) / (2 * r)) * Real.exp (-r) := fun t => exp_chord_bound hrpos (hbd t)
    calc avgR (fun t : ZMod p => Real.exp (U t))
        ≤ avgR (fun t : ZMod p =>
            ((r + U t) / (2 * r)) * Real.exp r + ((r - U t) / (2 * r)) * Real.exp (-r)) :=
          avgR_mono hpt
      _ = avgR (fun t : ZMod p =>
            (Real.exp r + Real.exp (-r)) / 2 +
              ((Real.exp r - Real.exp (-r)) / (2 * r)) * U t) := by
          congr 1; ext t; field_simp [hrpos.ne']; ring
      _ = (Real.exp r + Real.exp (-r)) / 2 +
            ((Real.exp r - Real.exp (-r)) / (2 * r)) * avgR U := by
          rw [avgR_add, avgR_const, avgR_mul_left]
      _ = Real.cosh r := by rw [hmean, mul_zero, add_zero, Real.cosh_eq]
      _ ≤ Real.exp (r ^ 2 / 2) := real_cosh_le_exp_sq_half r

private noncomputable def normPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.ofReal (‖z‖⁻¹) * z

private lemma norm_normPhase (z : ℂ) : ‖normPhase z‖ = 1 := by
  unfold normPhase
  split_ifs with hz
  · simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']

private lemma normPhase_mul_star (z : ℂ) : normPhase z * star (normPhase z) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_normPhase, one_pow,
      Complex.ofReal_one]

private lemma norm_normPhase_sub_le_of_le {r : ℝ} (hr : 0 < r) {x y : ℂ} (hx : r ≤ ‖x‖) :
    ‖normPhase x - normPhase y‖ ≤ (2 / r) * ‖x - y‖ := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx; linarith
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  by_cases hy0 : y = 0
  · subst hy0
    have h2 : ‖normPhase x - normPhase 0‖ ≤ 2 := by
      calc ‖normPhase x - normPhase 0‖ ≤ ‖normPhase x‖ + ‖normPhase 0‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_normPhase, norm_normPhase]; norm_num
    rw [sub_zero]
    have hmul : 2 ≤ (2 / r) * ‖x‖ := by
      calc (2 : ℝ) = (2 / r) * r := by field_simp [hr.ne']
        _ ≤ (2 / r) * ‖x‖ := mul_le_mul_of_nonneg_left hx (by positivity)
    exact h2.trans hmul
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    unfold normPhase
    rw [if_neg hx0, if_neg hy0]
    have hsplit : Complex.ofReal (‖x‖⁻¹) * x - Complex.ofReal (‖y‖⁻¹) * y =
        Complex.ofReal (‖x‖⁻¹) * (x - y) + Complex.ofReal (‖x‖⁻¹ - ‖y‖⁻¹) * y := by
      rw [Complex.ofReal_sub]; ring
    rw [hsplit]
    have hinv_diff : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| * ‖x‖⁻¹ := by
      have h1 : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) * (‖x‖⁻¹ * ‖y‖⁻¹) := by
        field_simp [hxpos.ne', hypos.ne']
      rw [h1, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos), abs_of_pos (inv_pos.mpr hypos)]
      field_simp [hypos.ne']
    have h2x : ‖Complex.ofReal (‖x‖⁻¹) * (x - y) + Complex.ofReal (‖x‖⁻¹ - ‖y‖⁻¹) * y‖ ≤
        2 * ‖x‖⁻¹ * ‖x - y‖ := by
      calc ‖Complex.ofReal (‖x‖⁻¹) * (x - y) + Complex.ofReal (‖x‖⁻¹ - ‖y‖⁻¹) * y‖
          ≤ ‖Complex.ofReal (‖x‖⁻¹) * (x - y)‖ + ‖Complex.ofReal (‖x‖⁻¹ - ‖y‖⁻¹) * y‖ :=
            norm_add_le _ _
        _ = ‖x‖⁻¹ * ‖x - y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hxpos)]
        _ = ‖x‖⁻¹ * ‖x - y‖ + |‖y‖ - ‖x‖| * ‖x‖⁻¹ := by rw [hinv_diff]
        _ ≤ ‖x‖⁻¹ * ‖x - y‖ + ‖y - x‖ * ‖x‖⁻¹ := by
            gcongr; exact abs_norm_sub_norm_le y x
        _ = 2 * ‖x‖⁻¹ * ‖x - y‖ := by rw [norm_sub_rev]; ring
    have hinv_le : ‖x‖⁻¹ ≤ r⁻¹ := (inv_le_inv₀ hxpos hr).mpr hx
    calc _ ≤ 2 * ‖x‖⁻¹ * ‖x - y‖ := h2x
      _ ≤ 2 * r⁻¹ * ‖x - y‖ := by gcongr
      _ = (2 / r) * ‖x - y‖ := by ring

private lemma norm_sub_normPhase_le {z w : ℂ} (hz : ‖z‖ = 1) :
    ‖z - normPhase w‖ ≤ 2 * ‖z - w‖ := by
  by_cases hw : w = 0
  · subst hw
    rw [sub_zero, hz]
    calc ‖z - normPhase 0‖ ≤ ‖z‖ + ‖normPhase 0‖ := norm_sub_le _ _
      _ = 2 * 1 := by rw [hz, norm_normPhase]; norm_num
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hdist : ‖w - normPhase w‖ = |‖w‖ - 1| := by
      unfold normPhase
      rw [if_neg hw]
      have hfac : w - Complex.ofReal (‖w‖⁻¹) * w = Complex.ofReal (1 - ‖w‖⁻¹) * w := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |1 - ‖w‖⁻¹| * ‖w‖ = |(1 - ‖w‖⁻¹) * ‖w‖| := by
        rw [abs_mul, abs_of_pos hwpos]
      rw [h1]
      congr 1
      field_simp [hwpos.ne']
    have habs : |‖w‖ - 1| ≤ ‖z - w‖ := by
      rw [← hz, abs_sub_comm]
      exact abs_norm_sub_norm_le z w
    calc ‖z - normPhase w‖ = ‖(z - w) + (w - normPhase w)‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w - normPhase w‖ := norm_add_le _ _
      _ = ‖z - w‖ + |‖w‖ - 1| := by rw [hdist]
      _ ≤ ‖z - w‖ + ‖z - w‖ := by linarith
      _ = 2 * ‖z - w‖ := by ring

private lemma double_markov_avgR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (good : Ω → Prop) [DecidablePred good] (f₁ f₂ : Ω → ℝ)
    (hf₁ : ∀ ω, 0 ≤ f₁ ω) (hf₂ : ∀ ω, 0 ≤ f₂ ω)
    {μ B₁ B₂ : ℝ} (hμ : 0 < μ) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hgood : μ ≤ avgR (fun ω => if good ω then (1 : ℝ) else 0))
    (h1 : avgR (fun ω => if good ω then f₁ ω else 0) ≤ B₁)
    (h2 : avgR (fun ω => if good ω then f₂ ω else 0) ≤ B₂) :
    ∃ ω : Ω, good ω ∧ f₁ ω ≤ 3 * B₁ / μ ∧ f₂ ω ≤ 3 * B₂ / μ := by
  by_contra hall
  push Not at hall
  have hpt : ∀ ω : Ω,
      (if good ω then (1 : ℝ) else 0) ≤
        (μ / (3 * B₁)) * (if good ω then f₁ ω else 0) +
        (μ / (3 * B₂)) * (if good ω then f₂ ω else 0) := by
    intro ω
    by_cases hg : good ω
    · rw [if_pos hg, if_pos hg, if_pos hg]
      have hbad := hall ω hg
      by_cases hle1 : f₁ ω ≤ 3 * B₁ / μ
      · have hgt2 := hbad hle1
        have hterm2 : 1 ≤ (μ / (3 * B₂)) * f₂ ω := by
          have : 3 * B₂ < f₂ ω * μ := (div_lt_iff₀ hμ).mp hgt2
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          linarith
        have hterm1 : 0 ≤ (μ / (3 * B₁)) * f₁ ω := mul_nonneg (by positivity) (hf₁ ω)
        linarith
      · push Not at hle1
        have hterm1 : 1 ≤ (μ / (3 * B₁)) * f₁ ω := by
          have : 3 * B₁ < f₁ ω * μ := (div_lt_iff₀ hμ).mp hle1
          rw [div_mul_eq_mul_div, one_le_div (by positivity)]
          linarith
        have hterm2 : 0 ≤ (μ / (3 * B₂)) * f₂ ω := mul_nonneg (by positivity) (hf₂ ω)
        linarith
    · simp [hg]
  have havg := avgR_mono hpt
  rw [avgR_add, avgR_mul_left, avgR_mul_left] at havg
  have hbound : (μ / (3 * B₁)) * avgR (fun ω => if good ω then f₁ ω else 0) +
      (μ / (3 * B₂)) * avgR (fun ω => if good ω then f₂ ω else 0) ≤ 2 * μ / 3 := by
    have ha : (μ / (3 * B₁)) * avgR (fun ω => if good ω then f₁ ω else 0) ≤ μ / 3 := by
      calc (μ / (3 * B₁)) * avgR (fun ω => if good ω then f₁ ω else 0)
          ≤ (μ / (3 * B₁)) * B₁ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = μ / 3 := by field_simp [hB₁.ne']
    have hb : (μ / (3 * B₂)) * avgR (fun ω => if good ω then f₂ ω else 0) ≤ μ / 3 := by
      calc (μ / (3 * B₂)) * avgR (fun ω => if good ω then f₂ ω else 0)
          ≤ (μ / (3 * B₂)) * B₂ := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = μ / 3 := by field_simp [hB₂.ne']
    linarith
  linarith

private lemma l2Norm_sub_rev {α : Type*} [Fintype α] (f g : α → ℂ) :
    l2Norm (fun x => f x - g x) = l2Norm (fun x => g x - f x) := by
  unfold l2Norm l2Sq
  congr 1; congr 1; ext x; rw [norm_sub_rev]

private lemma l2Norm_mono {α : Type*} [Fintype α] {f g : α → ℂ} (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    l2Norm f ≤ l2Norm g := by
  unfold l2Norm l2Sq
  exact Real.sqrt_le_sqrt (avgR_mono fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

private lemma l2Norm_smul_real {α : Type*} [Fintype α] {c : ℝ} (hc : 0 ≤ c) (f : α → ℂ) :
    l2Norm (fun x => Complex.ofReal c * f x) = c * l2Norm f := by
  unfold l2Norm l2Sq
  have heq : avgR (fun x => ‖Complex.ofReal c * f x‖ ^ 2) = c ^ 2 * avgR (fun x => ‖f x‖ ^ 2) := by
    rw [← avgR_mul_left]
    congr 1; ext x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  rw [heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma l2Norm_avg_le {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (F : α → β → ℂ) :
    l2Norm (fun x => avg (fun y => F x y)) ≤ Real.sqrt (avgR (fun y => l2Sq (fun x => F x y))) := by
  unfold l2Norm
  apply Real.sqrt_le_sqrt
  unfold l2Sq
  calc avgR (fun x => ‖avg (fun y => F x y)‖ ^ 2)
      ≤ avgR (fun x => avgR (fun y => ‖F x y‖ ^ 2)) :=
        avgR_mono fun x => norm_avg_sq_le_l2Sq (fun y => F x y)
    _ = avgR (fun y => avgR (fun x => ‖F x y‖ ^ 2)) := avgR_comm _

private lemma l2Norm_fin_sum_le {α : Type*} [Fintype α] {k : ℕ} (F : Fin k → α → ℂ) :
    l2Norm (fun x => ∑ i : Fin k, F i x) ≤ ∑ i : Fin k, l2Norm (F i) := by
  induction k with
  | zero => unfold l2Norm l2Sq avgR; simp
  | succ m ih =>
    simp_rw [Fin.sum_univ_succ]
    have h1 := l2Norm_add_le (F 0) (fun x => ∑ i : Fin m, F i.succ x)
    have h2 := ih (fun i => F i.succ)
    linarith

private lemma real_four_prod_le_avg {t a b c d : ℝ}
    (_ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : t ^ 4 ≤ a * b * c * d) :
    t ≤ (a + b + c + d) / 4 := by
  have hab : a * b ≤ ((a + b) / 2) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hcd : c * d ≤ ((c + d) / 2) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h1 : a * b * c * d ≤ (((a + b) / 2) * ((c + d) / 2)) ^ 2 := by
    have hmul := mul_le_mul hab hcd (mul_nonneg hc hd) (sq_nonneg _)
    linarith [show (((a + b) / 2) * ((c + d) / 2)) ^ 2 = ((a + b) / 2) ^ 2 * ((c + d) / 2) ^ 2 by ring,
              show a * b * c * d = (a * b) * (c * d) by ring]
  have h2 : ((a + b) / 2) * ((c + d) / 2) ≤ ((a + b + c + d) / 4) ^ 2 := by
    nlinarith [sq_nonneg ((a + b) / 2 - (c + d) / 2)]
  have h3 : (((a + b) / 2) * ((c + d) / 2)) ^ 2 ≤ ((a + b + c + d) / 4) ^ 4 := by
    have hnn : 0 ≤ ((a + b) / 2) * ((c + d) / 2) := by positivity
    calc (((a + b) / 2) * ((c + d) / 2)) ^ 2
        ≤ (((a + b + c + d) / 4) ^ 2) ^ 2 := pow_le_pow_left₀ hnn h2 2
      _ = ((a + b + c + d) / 4) ^ 4 := by ring
  have h4 : t ^ 4 ≤ ((a + b + c + d) / 4) ^ 4 := h.trans (h1.trans h3)
  by_contra hgt
  push Not at hgt
  have hlt : ((a + b + c + d) / 4) ^ 4 < t ^ 4 :=
    pow_lt_pow_left₀ hgt (by linarith) (by norm_num)
  linarith

private lemma box4_le_avg_coset_box4 {p : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (H' : Submodule (ZMod p) H) (F : H × H → ℂ) :
    box4 F ≤ avgR (fun q : H × H =>
      box4 (fun z : H' × H' => F (q.1 + z.1.1, q.2 + z.2.1))) := by
  have hlhs : box4 F = avgR (fun w : (H × H) × (H × H) =>
      (avg (fun u : (H' × H') × (H' × H') =>
        rectProd F (w.1.1 + u.1.1.1) (w.1.2 + u.1.2.1)
                   (w.2.1 + u.2.1.1) (w.2.2 + u.2.2.1))).re) := by
    simp_rw [avg_re]
    rw [avgR_comm]
    have hshift : ∀ u : (H' × H') × (H' × H'),
        avgR (fun w : (H × H) × (H × H) =>
          (rectProd F (w.1.1 + u.1.1.1) (w.1.2 + u.1.2.1)
                      (w.2.1 + u.2.1.1) (w.2.2 + u.2.2.1)).re) = box4 F := fun u => by
      let e : ((H × H) × (H × H)) ≃ ((H × H) × (H × H)) :=
        { toFun := fun w => ((w.1.1 + u.1.1.1, w.1.2 + u.1.2.1),
                             (w.2.1 + u.2.1.1, w.2.2 + u.2.2.1))
          invFun := fun w => ((w.1.1 - u.1.1.1, w.1.2 - u.1.2.1),
                              (w.2.1 - u.2.1.1, w.2.2 - u.2.2.1))
          left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by simp
          right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by simp }
      have := avgR_equiv e (fun w => (rectProd F w.1.1 w.1.2 w.2.1 w.2.2).re)
      unfold box4
      rw [avg_re]
      exact this
    simp_rw [hshift]
    rw [avgR_const]
  have hpt : ∀ w : (H × H) × (H × H),
      (avg (fun u : (H' × H') × (H' × H') =>
        rectProd F (w.1.1 + u.1.1.1) (w.1.2 + u.1.2.1)
                   (w.2.1 + u.2.1.1) (w.2.2 + u.2.2.1))).re ≤
      (box4 (fun z : H' × H' => F (w.1.1 + z.1.1, w.2.1 + z.2.1)) +
       box4 (fun z : H' × H' => F (w.1.1 + z.1.1, w.2.2 + z.2.1)) +
       box4 (fun z : H' × H' => F (w.1.2 + z.1.1, w.2.1 + z.2.1)) +
       box4 (fun z : H' × H' => F (w.1.2 + z.1.1, w.2.2 + z.2.1))) / 4 := fun w => by
    have hcs := rect_cauchy_schwarz
      (fun z : H' × H' => F (w.1.1 + z.1.1, w.2.1 + z.2.1))
      (fun z : H' × H' => F (w.1.1 + z.1.1, w.2.2 + z.2.1))
      (fun z : H' × H' => F (w.1.2 + z.1.1, w.2.1 + z.2.1))
      (fun z : H' × H' => F (w.1.2 + z.1.1, w.2.2 + z.2.1))
    have hnorm := real_four_prod_le_avg (norm_nonneg _) (box4_nonneg _) (box4_nonneg _)
      (box4_nonneg _) (box4_nonneg _) hcs
    exact (Complex.re_le_norm _).trans hnorm
  have havg := avgR_mono hpt
  rw [← hlhs] at havg
  have hmarg : ∀ (f : H × H → ℝ),
      avgR (fun w : (H × H) × (H × H) => (f (w.1.1, w.2.1) + f (w.1.1, w.2.2) +
          f (w.1.2, w.2.1) + f (w.1.2, w.2.2)) / 4) = avgR f := fun f => by
    have h1 : avgR (fun w : (H × H) × (H × H) => f (w.1.1, w.2.1)) = avgR f := by
      rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
    have h2 : avgR (fun w : (H × H) × (H × H) => f (w.1.1, w.2.2)) = avgR f := by
      rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
    have h3 : avgR (fun w : (H × H) × (H × H) => f (w.1.2, w.2.1)) = avgR f := by
      rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
    have h4 : avgR (fun w : (H × H) × (H × H) => f (w.1.2, w.2.2)) = avgR f := by
      rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
    have hdiv : (fun w : (H × H) × (H × H) => (f (w.1.1, w.2.1) + f (w.1.1, w.2.2) +
        f (w.1.2, w.2.1) + f (w.1.2, w.2.2)) / 4) =
        (fun w => (4 : ℝ)⁻¹ * (f (w.1.1, w.2.1) + f (w.1.1, w.2.2) +
          f (w.1.2, w.2.1) + f (w.1.2, w.2.2))) := by ext w; ring
    rw [hdiv, avgR_mul_left, avgR_add, avgR_add, avgR_add, h1, h2, h3, h4]
    ring
  exact havg.trans_eq (hmarg (fun q : H × H => box4 (fun z : H' × H' => F (q.1 + z.1.1, q.2 + z.2.1))))

private lemma hasTestApprox_eq_sum_of_zero {p n : ℕ} [NeZero p]
    {F : 𝔽 p n × 𝔽 p n → ℂ} {cost : ℝ} (h : HasTestApprox F 0 cost) :
    ∃ (m : ℕ) (coeff : Fin m → ℂ) (tests : Fin m → 𝔽 p n × 𝔽 p n → ℂ),
      (∀ i, IsTest (tests i)) ∧
      (∑ i : Fin m, ‖coeff i‖) ≤ cost ∧
      ∀ z, F z = ∑ i : Fin m, coeff i * tests i z := by
  rcases h with ⟨m, coeff, tests, ht, hcost, herr⟩
  refine ⟨m, coeff, tests, ht, hcost, fun z => ?_⟩
  have hsq0 : l2Sq (fun w => F w - ∑ i : Fin m, coeff i * tests i w) = 0 := by
    have hnn := l2Sq_nonneg (fun w => F w - ∑ i : Fin m, coeff i * tests i w)
    have hle : l2Sq (fun w => F w - ∑ i : Fin m, coeff i * tests i w) ≤ 0 := by
      have h0 : l2Norm (fun w => F w - ∑ i : Fin m, coeff i * tests i w) = 0 :=
        le_antisymm herr (l2Norm_nonneg _)
      rw [← l2Norm_sq, h0, sq, mul_zero]
    exact le_antisymm hle hnn
  have hterm : ‖F z - ∑ i : Fin m, coeff i * tests i z‖ ^ 2 = 0 := by
    have hle : (Fintype.card (𝔽 p n × 𝔽 p n) : ℝ)⁻¹ * ‖F z - ∑ i : Fin m, coeff i * tests i z‖ ^ 2 ≤
        l2Sq (fun w => F w - ∑ i : Fin m, coeff i * tests i w) := by
      unfold l2Sq avgR
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun w => ‖F w - ∑ i : Fin m, coeff i * tests i w‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ z))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [hsq0] at hle
    have hpos : (0 : ℝ) < (Fintype.card (𝔽 p n × 𝔽 p n) : ℝ)⁻¹ :=
      inv_pos.mpr (card_pos_real (α := 𝔽 p n × 𝔽 p n))
    have hle0 : ‖F z - ∑ i : Fin m, coeff i * tests i z‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hpos
    exact le_antisymm hle0 (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm))

private lemma hasTestApprox_smul {p n : ℕ} [NeZero p] {F : 𝔽 p n × 𝔽 p n → ℂ} {err cost : ℝ}
    (c : ℂ) (h : HasTestApprox F err cost) :
    HasTestApprox (fun z => c * F z) (‖c‖ * err) (‖c‖ * cost) := by
  rcases h with ⟨m, coeff, tests, ht, hcost, herr⟩
  refine ⟨m, fun i => c * coeff i, tests, ht, ?_, ?_⟩
  · simp_rw [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcost (norm_nonneg c)
  · have hfun : (fun z => c * F z - ∑ i : Fin m, (c * coeff i) * tests i z) =
        (fun z => c * (F z - ∑ i : Fin m, coeff i * tests i z)) := by
      ext z; rw [mul_sub, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfun]
    have hl2 : l2Norm (fun z => c * (F z - ∑ i : Fin m, coeff i * tests i z)) =
        ‖c‖ * l2Norm (fun z => F z - ∑ i : Fin m, coeff i * tests i z) := by
      unfold l2Norm l2Sq
      have heq : avgR (fun z => ‖c * (F z - ∑ i : Fin m, coeff i * tests i z)‖ ^ 2) =
          ‖c‖ ^ 2 * avgR (fun z => ‖F z - ∑ i : Fin m, coeff i * tests i z‖ ^ 2) := by
        rw [← avgR_mul_left]; congr 1; ext z; rw [norm_mul, mul_pow]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
    rw [hl2]
    exact mul_le_mul_of_nonneg_left herr (norm_nonneg c)

private lemma hasTestApprox_translate {p n : ℕ} [Fact p.Prime] {F : 𝔽 p n × 𝔽 p n → ℂ} {cost : ℝ}
    (h : HasTestApprox F 0 cost) (k : 𝔽 p n) :
    HasTestApprox (fun z => F (Tshift k z)) 0 cost := by
  obtain ⟨m, coeff, tests, ht, hcost, heq⟩ := hasTestApprox_eq_sum_of_zero h
  refine ⟨m, coeff, fun i z => tests i (Tshift k z), fun i => isTest_translate (ht i) k, hcost, ?_⟩
  have hz : (fun z => F (Tshift k z) - ∑ i : Fin m, coeff i * tests i (Tshift k z)) = 0 := by
    ext z; simp [heq (Tshift k z)]
  rw [hz]; unfold l2Norm l2Sq avgR; simp

private lemma hasTestApprox_mul_diag {p n : ℕ} [NeZero p] {F : 𝔽 p n × 𝔽 p n → ℂ} {cost : ℝ}
    {q : 𝔽 p n → ℂ} (hq : ∀ d, ‖q d‖ ≤ 1) (h : HasTestApprox F 0 cost) :
    HasTestApprox (fun z => q (z.1 - z.2) * F z) 0 cost := by
  obtain ⟨m, coeff, tests, ht, hcost, heq⟩ := hasTestApprox_eq_sum_of_zero h
  refine ⟨m, coeff, fun i z => q (z.1 - z.2) * tests i z,
    fun i => isTest_mul_diag (ht i) hq, hcost, ?_⟩
  have hz : (fun z => q (z.1 - z.2) * F z - ∑ i : Fin m, coeff i * (q (z.1 - z.2) * tests i z)) = 0 := by
    ext z
    rw [heq z, Finset.mul_sum]
    have hsum : ∑ i : Fin m, q (z.1 - z.2) * (coeff i * tests i z) =
        ∑ i : Fin m, coeff i * (q (z.1 - z.2) * tests i z) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, sub_self]; rfl
  rw [hz]; unfold l2Norm l2Sq avgR; simp

private lemma hasTestApprox_mul_isStep {p n K : ℕ} [NeZero p]
    {h F : 𝔽 p n × 𝔽 p n → ℂ} {cost : ℝ}
    (hh_bd : ∀ z, ‖h z‖ ≤ 1) (hh_step : IsStep K h) (hF : HasTestApprox F 0 cost) :
    HasTestApprox (fun z => h z * F z) 0 ((K : ℝ) * cost) := by
  obtain ⟨m, coeff, tests, ht, hcost, heq⟩ := hasTestApprox_eq_sum_of_zero hF
  have hterm : ∀ i : Fin m,
      HasTestApprox (fun z => coeff i * (h z * tests i z)) 0 (‖coeff i‖ * (K : ℝ)) := fun i => by
    have h1 := hasTestApprox_smul (coeff i) (isStep_mul_isTest_hasTestApprox hh_bd hh_step (ht i))
    simpa only [mul_zero] using h1
  have hsum := hasTestApprox_sum hterm
  have hfun : (fun z => ∑ i : Fin m, coeff i * (h z * tests i z)) = (fun z => h z * F z) := by
    ext z; rw [heq z, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfun, Finset.sum_const_zero] at hsum
  refine hasTestApprox_mono hsum le_rfl ?_
  rw [← Finset.sum_mul, mul_comm (K : ℝ) cost]
  exact mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg K)

private lemma hasTestApprox_avg {p n : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : ι → 𝔽 p n × 𝔽 p n → ℂ} {cost : ℝ}
    (h : ∀ j : ι, HasTestApprox (F j) 0 cost) :
    HasTestApprox (fun z => avg (fun j => F j z)) 0 cost := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hsum := hasTestApprox_sum (fun k : Fin (Fintype.card ι) => h (e k))
  rw [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hsmul := hasTestApprox_smul (Complex.ofReal ((Fintype.card ι : ℝ)⁻¹)) hsum
  have hfun : (fun z => Complex.ofReal ((Fintype.card ι : ℝ)⁻¹) *
      ∑ k : Fin (Fintype.card ι), F (e k) z) = (fun z => avg (fun j => F j z)) := by
    ext z; unfold avg; congr 1; exact Equiv.sum_comp e (fun j => F j z)
  rw [hfun, mul_zero] at hsmul
  refine hasTestApprox_mono hsmul le_rfl ?_
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := card_pos_real (α := ι)
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]

private lemma hasTestApprox_of_l2Norm_le {p n : ℕ} [NeZero p]
    {F G : 𝔽 p n × 𝔽 p n → ℂ} {err cost : ℝ}
    (hG : HasTestApprox G 0 cost) (herr : l2Norm (fun z => F z - G z) ≤ err) :
    HasTestApprox F err cost := by
  obtain ⟨m, coeff, tests, ht, hcost, heq⟩ := hasTestApprox_eq_sum_of_zero hG
  refine ⟨m, coeff, tests, ht, hcost, ?_⟩
  have hfun : (fun z => F z - ∑ i : Fin m, coeff i * tests i z) = (fun z => F z - G z) := by
    ext z; rw [heq z]
  rw [hfun]; exact herr

private noncomputable def condCharAvg {p : ℕ} [Fact p.Prime] {H : Type*}
    [AddCommGroup H] [Module (ZMod p) H]
    (C : Finset H) (ξ : H →ₗ[ZMod p] ZMod p) : ℂ :=
  Complex.ofReal ((C.card : ℝ)⁻¹) * ∑ x ∈ C, (ZMod.stdAddChar (ξ x) : ℂ)

private noncomputable def partSpecSq {p K : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H]
    (P : H → Fin K) (ξ : H →ₗ[ZMod p] ZMod p) : ℝ :=
  ∑ c : Fin K,
    ((Finset.univ.filter (fun x : H => P x = c)).card : ℝ) / (Fintype.card H : ℝ) *
      ‖condCharAvg (Finset.univ.filter (fun x : H => P x = c)) ξ‖ ^ 2

private lemma eval_surjective_of_linearIndependent {p : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (Λ : Finset (H →ₗ[ZMod p] ZMod p))
    (hli : LinearIndependent (ZMod p) (fun ξ : Λ => ξ.1)) :
    Function.Surjective (fun (x : H) (ξ : Λ) => ξ.1 x) := by
  let ev : H →ₗ[ZMod p] (Λ → ZMod p) :=
    { toFun := fun x ξ => ξ.1 x
      map_add' := fun x y => by ext ξ; exact map_add ξ.1 x y
      map_smul' := fun r x => by ext ξ; exact map_smul ξ.1 r x }
  let Ψ : (Λ → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (LinearMap.range ev) :=
    { toFun := fun c =>
        { toFun := fun w => ∑ ξ : Λ, c ξ * w.1 ξ
          map_add' := fun u v => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r u => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => by ring }
      map_add' := fun c₁ c₂ => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => by ring }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hlin : ∑ ξ : Λ, c ξ • ξ.1 = 0 := by
      ext x
      have h0 : Ψ c ⟨ev x, ⟨x, rfl⟩⟩ = 0 := by rw [hc]; rfl
      simpa only [Ψ, ev, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using h0
    ext ξ
    exact Fintype.linearIndependent_iff.mp hli c hlin ξ
  have hle1 : Module.finrank (ZMod p) (Λ → ZMod p) ≤
      Module.finrank (ZMod p) (Module.Dual (ZMod p) (LinearMap.range ev)) :=
    LinearMap.finrank_le_finrank_of_injective hΨ_inj
  rw [Subspace.dual_finrank_eq] at hle1
  have hle2 : Module.finrank (ZMod p) (LinearMap.range ev) ≤
      Module.finrank (ZMod p) (Λ → ZMod p) := Submodule.finrank_le _
  have htop : LinearMap.range ev = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm hle2 hle1)
  intro y
  have hy : y ∈ LinearMap.range ev := by rw [htop]; trivial
  exact hy

private lemma avgR_prod_of_linearIndependent {p : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (Λ : Finset (H →ₗ[ZMod p] ZMod p))
    (hli : LinearIndependent (ZMod p) (fun ξ : Λ => ξ.1))
    (f : Λ → ZMod p → ℝ) :
    avgR (fun x : H => ∏ ξ : Λ, f ξ (ξ.1 x)) = ∏ ξ : Λ, avgR (f ξ) := by
  let ev : H →ₗ[ZMod p] (Λ → ZMod p) :=
    { toFun := fun x ξ => ξ.1 x
      map_add' := fun x y => by ext ξ; exact map_add ξ.1 x y
      map_smul' := fun r x => by ext ξ; exact map_smul ξ.1 r x }
  have hsurj : Function.Surjective ev := eval_surjective_of_linearIndependent Λ hli
  let sec : (Λ → ZMod p) → H := Function.surjInv hsurj
  have hsec : ∀ y, ev (sec y) = y := Function.surjInv_eq hsurj
  let eqv : H ≃ (Λ → ZMod p) × LinearMap.ker ev :=
    { toFun := fun x => (ev x, ⟨x - sec (ev x), by
        rw [LinearMap.mem_ker, map_sub, hsec, sub_self]⟩)
      invFun := fun p => sec p.1 + p.2.1
      left_inv := fun x => by simp
      right_inv := fun ⟨y, k⟩ => by
        ext
        · have hk : ev k.1 = 0 := k.2
          simp [map_add, hsec, hk]
        · have hk : ev k.1 = 0 := k.2
          simp [map_add, hsec, hk] }
  have hpull : avgR (fun x : H => ∏ ξ : Λ, f ξ (ξ.1 x)) =
      avgR (fun y : Λ → ZMod p => ∏ ξ : Λ, f ξ (y ξ)) := by
    rw [← avgR_equiv eqv.symm]
    have hcomp : (fun q : (Λ → ZMod p) × LinearMap.ker ev =>
        ∏ ξ : Λ, f ξ (ξ.1 (eqv.symm q))) = (fun q => ∏ ξ : Λ, f ξ (q.1 ξ)) := by
      ext ⟨y, k⟩
      refine Finset.prod_congr rfl fun ξ _ => ?_
      have hk : ev k.1 = 0 := k.2
      have h1 : ξ.1 (sec y + k.1) = y ξ := by
        have := congrFun (show ev (sec y + k.1) = y by rw [map_add, hsec, hk, add_zero]) ξ
        exact this
      simp only [eqv, Equiv.coe_fn_symm_mk, h1]
    rw [hcomp, avgR_prod]
    simp_rw [avgR_const]
  rw [hpull]
  unfold avgR
  dsimp only
  rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow, ← Fintype.prod_sum,
      ← Finset.card_univ (α := Λ), ← Finset.prod_const, ← Finset.prod_mul_distrib]

lemma scalar_spectrum {p K : ℕ} [Fact p.Prime] (hK : 1 ≤ K)
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (P : H → Fin K)
    (Λ : Finset (H →ₗ[ZMod p] ZMod p))
    (hli : LinearIndependent (ZMod p) (fun ξ : Λ => ξ.1)) :
    ∑ ξ ∈ Λ, partSpecSq P ξ ≤ 2 * Real.log (K : ℝ) := by
  let C : Fin K → Finset H := fun c => Finset.univ.filter (fun x : H => P x = c)
  let θ : Fin K → ℝ := fun c => ((C c).card : ℝ) / (Fintype.card H : ℝ)
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := card_pos_real (α := H)
  have hsum_θ : ∑ c : Fin K, θ c = 1 := by
    have hpart : ∑ c : Fin K, (C c).card = Fintype.card H := by
      rw [← Finset.card_biUnion]
      · have hun : (Finset.univ.biUnion C) = Finset.univ := by
          ext x; simp [C]
        rw [hun, Finset.card_univ]
      · intro c₁ _ c₂ _ hne
        change Disjoint (C c₁) (C c₂)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    dsimp only [θ]
    rw [← Finset.sum_div, ← Nat.cast_sum, hpart, div_self hH_pos.ne']
  have hclass : ∀ c : Fin K, 0 < (C c).card →
      ∑ ξ ∈ Λ, ‖condCharAvg (C c) ξ‖ ^ 2 ≤ 2 * Real.log ((θ c)⁻¹) := by
    intro c hc_pos
    have hc_real : (0 : ℝ) < ((C c).card : ℝ) := Nat.cast_pos.mpr hc_pos
    have hθ_pos : 0 < θ c := div_pos hc_real hH_pos
    let z : (H →ₗ[ZMod p] ZMod p) → ℂ := fun ξ => condCharAvg (C c) ξ
    let M : ℝ := ∑ ξ ∈ Λ, ‖z ξ‖ ^ 2
    let Y : H → ℝ := fun x => ∑ ξ ∈ Λ, (star (z ξ) * (ZMod.stdAddChar (ξ x) : ℂ)).re
    have hmeanY : ((C c).card : ℝ)⁻¹ * ∑ x ∈ C c, Y x = M := by
      dsimp only [Y, M]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← Complex.re_sum, ← Finset.mul_sum]
      have hre : ((C c).card : ℝ)⁻¹ * (star (z ξ) * ∑ x ∈ C c, (ZMod.stdAddChar (ξ x) : ℂ)).re =
          (star (z ξ) * z ξ).re := by
        have h1 : star (z ξ) * z ξ =
            Complex.ofReal (((C c).card : ℝ)⁻¹) *
              (star (z ξ) * ∑ x ∈ C c, (ZMod.stdAddChar (ξ x) : ℂ)) := by
          dsimp only [z, condCharAvg]; ring
        conv_rhs => rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hjensen : Real.exp M ≤ ((C c).card : ℝ)⁻¹ * ∑ x ∈ C c, Real.exp (Y x) := by
      have hpt : ∀ x ∈ C c, Real.exp M * (1 + (Y x - M)) ≤ Real.exp (Y x) := fun x _ => by
        have h1 := Real.add_one_le_exp (Y x - M)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos M).le
        rw [← Real.exp_add, show M + (Y x - M) = Y x by ring] at h2
        linarith
      have hsum := Finset.sum_le_sum hpt
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc_real.le)
      have hlhs : ((C c).card : ℝ)⁻¹ * ∑ x ∈ C c, Real.exp M * (1 + (Y x - M)) = Real.exp M := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
        have hsumY : ∑ x ∈ C c, Y x = ((C c).card : ℝ) * M := by
          have := congrArg (fun t => ((C c).card : ℝ) * t) hmeanY
          rw [← mul_assoc, mul_inv_cancel₀ hc_real.ne', one_mul] at this
          exact this
        rw [hsumY]
        field_simp [hc_real.ne']
        ring
      linarith
    have hdom : ((C c).card : ℝ)⁻¹ * ∑ x ∈ C c, Real.exp (Y x) ≤
        (θ c)⁻¹ * avgR (fun x : H => Real.exp (Y x)) := by
      have hle : ∑ x ∈ C c, Real.exp (Y x) ≤ ∑ x : H, Real.exp (Y x) :=
        Finset.sum_le_univ_sum_of_nonneg fun x => (Real.exp_pos _).le
      unfold avgR
      dsimp only [θ]
      rw [inv_div]
      calc ((C c).card : ℝ)⁻¹ * ∑ x ∈ C c, Real.exp (Y x)
          ≤ ((C c).card : ℝ)⁻¹ * ∑ x : H, Real.exp (Y x) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc_real.le)
        _ = ((Fintype.card H : ℝ) / ((C c).card : ℝ)) *
              ((Fintype.card H : ℝ)⁻¹ * ∑ x : H, Real.exp (Y x)) := by
            field_simp [hH_pos.ne', hc_real.ne']
    have hind : avgR (fun x : H => Real.exp (Y x)) ≤ Real.exp (M / 2) := by
      have hprod : (fun x : H => Real.exp (Y x)) =
          (fun x : H => ∏ ξ : Λ, Real.exp ((star (z ξ.1) * (ZMod.stdAddChar (ξ.1 x) : ℂ)).re)) := by
        ext x; dsimp only [Y]; rw [Real.exp_sum, ← Finset.prod_coe_sort]
      rw [hprod, avgR_prod_of_linearIndependent Λ hli
        (fun ξ t => Real.exp ((star (z ξ.1) * (ZMod.stdAddChar t : ℂ)).re))]
      have hfac : ∀ ξ : Λ,
          avgR (fun t : ZMod p => Real.exp ((star (z ξ.1) * (ZMod.stdAddChar t : ℂ)).re)) ≤
            Real.exp (‖z ξ.1‖ ^ 2 / 2) := fun ξ => by
        refine avgR_exp_le_of_mean_zero (norm_nonneg _) ?_ ?_
        · rw [← avg_re, avg_mul_left, avg_stdAddChar_eq_zero, mul_zero, Complex.zero_re]
        · intro t
          calc |(star (z ξ.1) * (ZMod.stdAddChar t : ℂ)).re|
              ≤ ‖star (z ξ.1) * (ZMod.stdAddChar t : ℂ)‖ := Complex.abs_re_le_norm _
            _ = ‖z ξ.1‖ := by rw [norm_mul, norm_star, norm_stdAddChar_eq_one, mul_one]
      calc ∏ ξ : Λ, avgR (fun t : ZMod p => Real.exp ((star (z ξ.1) * (ZMod.stdAddChar t : ℂ)).re))
          ≤ ∏ ξ : Λ, Real.exp (‖z ξ.1‖ ^ 2 / 2) :=
            Finset.prod_le_prod (fun ξ _ => avgR_nonneg fun _ => (Real.exp_pos _).le)
              (fun ξ _ => hfac ξ)
        _ = Real.exp (∑ ξ : Λ, ‖z ξ.1‖ ^ 2 / 2) := (Real.exp_sum _ _).symm
        _ = Real.exp (M / 2) := by
            congr 1; dsimp only [M]; rw [Finset.sum_div]
            exact Finset.sum_coe_sort Λ (fun ξ => ‖z ξ‖ ^ 2 / 2)
    have hexp_le : Real.exp M ≤ (θ c)⁻¹ * Real.exp (M / 2) :=
      hjensen.trans (hdom.trans (mul_le_mul_of_nonneg_left hind (inv_nonneg.mpr hθ_pos.le)))
    have hexp_half : Real.exp (M / 2) ≤ (θ c)⁻¹ := by
      have hsplit : Real.exp M = Real.exp (M / 2) * Real.exp (M / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsplit] at hexp_le
      exact le_of_mul_le_mul_right hexp_le (Real.exp_pos (M / 2))
    have hlog : M / 2 ≤ Real.log ((θ c)⁻¹) := by
      rw [← Real.log_exp (M / 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp_half
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hswap : ∑ ξ ∈ Λ, partSpecSq P ξ = ∑ c : Fin K, θ c * ∑ ξ ∈ Λ, ‖condCharAvg (C c) ξ‖ ^ 2 := by
    unfold partSpecSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  let Spos : Finset (Fin K) := Finset.univ.filter (fun c : Fin K => 0 < (C c).card)
  have hsum_pos : ∑ c : Fin K, θ c * ∑ ξ ∈ Λ, ‖condCharAvg (C c) ξ‖ ^ 2 =
      ∑ c ∈ Spos, θ c * ∑ ξ ∈ Λ, ‖condCharAvg (C c) ξ‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    have hc0 : (C c).card = 0 := by
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
      exact hc
    simp [θ, hc0]
  rw [hsum_pos]
  have hbound1 : ∑ c ∈ Spos, θ c * ∑ ξ ∈ Λ, ‖condCharAvg (C c) ξ‖ ^ 2 ≤
      2 * ∑ c ∈ Spos, θ c * Real.log ((θ c)⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    have hc_pos : 0 < (C c).card := (Finset.mem_filter.mp hc).2
    have hθ_nn : 0 ≤ θ c := div_nonneg (Nat.cast_nonneg _) hH_pos.le
    calc θ c * ∑ ξ ∈ Λ, ‖condCharAvg (C c) ξ‖ ^ 2
        ≤ θ c * (2 * Real.log ((θ c)⁻¹)) := mul_le_mul_of_nonneg_left (hclass c hc_pos) hθ_nn
      _ = 2 * (θ c * Real.log ((θ c)⁻¹)) := by ring
  have hsum_θ_pos : ∑ c ∈ Spos, θ c = 1 := by
    rw [← hsum_θ]
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
    have hc0 : (C c).card = 0 := by
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hc
      exact hc
    simp [θ, hc0]
  have hentropy : ∑ c ∈ Spos, θ c * Real.log ((θ c)⁻¹) ≤ Real.log (K : ℝ) := by
    have hterm : ∀ c ∈ Spos,
        θ c * Real.log ((θ c)⁻¹) - θ c * Real.log (K : ℝ) ≤ (K : ℝ)⁻¹ - θ c := fun c hc => by
      have hc_pos : 0 < (C c).card := (Finset.mem_filter.mp hc).2
      have hθ_pos : 0 < θ c := div_pos (Nat.cast_pos.mpr hc_pos) hH_pos
      have hprod_pos : 0 < ((K : ℝ) * θ c)⁻¹ := inv_pos.mpr (mul_pos hK_pos hθ_pos)
      have hlog_le := Real.log_le_sub_one_of_pos hprod_pos
      have hlog_eq : Real.log (((K : ℝ) * θ c)⁻¹) = Real.log ((θ c)⁻¹) - Real.log (K : ℝ) := by
        rw [mul_inv, Real.log_mul (inv_ne_zero hK_pos.ne') (inv_ne_zero hθ_pos.ne'),
            Real.log_inv]
        ring
      rw [hlog_eq] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hθ_pos.le
      have hrhs : θ c * (((K : ℝ) * θ c)⁻¹ - 1) = (K : ℝ)⁻¹ - θ c := by
        field_simp [hK_pos.ne', hθ_pos.ne']
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_θ_pos, one_mul,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_θ_pos] at hsum
    have hcard_le : (Spos.card : ℝ) * (K : ℝ)⁻¹ ≤ 1 := by
      have hle : Spos.card ≤ K := by
        calc Spos.card ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_le_univ Spos
          _ = K := Fintype.card_fin K
      calc (Spos.card : ℝ) * (K : ℝ)⁻¹ ≤ (K : ℝ) * (K : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (inv_nonneg.mpr hK_pos.le)
        _ = 1 := mul_inv_cancel₀ hK_pos.ne'
    linarith
  linarith

private noncomputable local instance instFintypeDualZMod {p : ℕ} [Fact p.Prime] {H : Type*}
    [Fintype H] [AddCommGroup H] [Module (ZMod p) H] : Fintype (H →ₗ[ZMod p] ZMod p) :=
  Fintype.ofInjective (fun f : H →ₗ[ZMod p] ZMod p => (f : H → ZMod p)) DFunLike.coe_injective

private noncomputable def charVec {p : ℕ} [Fact p.Prime] {H : Type*}
    [AddCommGroup H] [Module (ZMod p) H] {ι : Type*} [Fintype ι]
    (ξ : ι → (H →ₗ[ZMod p] ZMod p)) (x : ι → H) : ℂ :=
  ∏ i : ι, (ZMod.stdAddChar (ξ i (x i)) : ℂ)

private noncomputable def fhat {p : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → H) → ℂ) (ξ : ι → (H →ₗ[ZMod p] ZMod p)) : ℂ :=
  avg (fun x : ι → H => F x * star (charVec ξ x))

private lemma charVec_add {p : ℕ} [Fact p.Prime] {H : Type*}
    [AddCommGroup H] [Module (ZMod p) H] {ι : Type*} [Fintype ι]
    (ξ : ι → (H →ₗ[ZMod p] ZMod p)) (x y : ι → H) :
    charVec ξ (fun i => x i + y i) = charVec ξ x * charVec ξ y := by
  unfold charVec
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_add, AddChar.map_add_eq_mul]

private lemma star_charVec {p : ℕ} [Fact p.Prime] {H : Type*}
    [AddCommGroup H] [Module (ZMod p) H] {ι : Type*} [Fintype ι]
    (ξ : ι → (H →ₗ[ZMod p] ZMod p)) (x : ι → H) :
    star (charVec ξ x) = charVec ξ (fun i => -x i) := by
  unfold charVec
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_neg]
  have hmul : (ZMod.stdAddChar (ξ i (x i)) : ℂ) * (ZMod.stdAddChar (-(ξ i (x i))) : ℂ) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hstar : (ZMod.stdAddChar (ξ i (x i)) : ℂ) * star (ZMod.stdAddChar (ξ i (x i)) : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_stdAddChar_eq_one, one_pow, Complex.ofReal_one]
  have hne : (ZMod.stdAddChar (ξ i (x i)) : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hstar.trans hmul.symm)

private lemma avg_char_linearMap {p : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H] (ξ : H →ₗ[ZMod p] ZMod p) :
    avg (fun x : H => (ZMod.stdAddChar (ξ x) : ℂ)) = if ξ = 0 then 1 else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [LinearMap.zero_apply, AddChar.map_zero_eq_one, ite_true]
    exact avg_const 1
  · rw [if_neg hξ]
    have hex : ∃ x₀ : H, ξ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hξ (LinearMap.ext hall)
    rcases hex with ⟨x₀, hx₀⟩
    have hshift := avg_shift x₀ (fun x : H => (ZMod.stdAddChar (ξ x) : ℂ))
    have hmul : (ZMod.stdAddChar (ξ x₀) : ℂ) * avg (fun x : H => (ZMod.stdAddChar (ξ x) : ℂ)) =
        avg (fun x : H => (ZMod.stdAddChar (ξ x) : ℂ)) := by
      rw [← avg_mul_left]
      convert hshift using 2
      ext x
      rw [map_add, AddChar.map_add_eq_mul, mul_comm]
    have hsub : ((ZMod.stdAddChar (ξ x₀) : ℂ) - 1) *
        avg (fun x : H => (ZMod.stdAddChar (ξ x) : ℂ)) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (stdAddChar_ne_one_of_ne_zero hx₀))

private lemma avg_charVec {p : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ξ : ι → (H →ₗ[ZMod p] ZMod p)) :
    avg (fun x : ι → H => charVec ξ x) = if ξ = 0 then 1 else 0 := by
  have hprod : avg (fun x : ι → H => charVec ξ x) =
      ∏ i : ι, avg (fun y : H => (ZMod.stdAddChar (ξ i y) : ℂ)) := by
    unfold avg charVec
    dsimp only
    rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow, Complex.ofReal_pow,
        show (∑ x : ι → H, ∏ i : ι, (ZMod.stdAddChar (ξ i (x i)) : ℂ)) =
          ∏ i : ι, ∑ y : H, (ZMod.stdAddChar (ξ i y) : ℂ) from
          (Fintype.prod_sum (fun i y => (ZMod.stdAddChar (ξ i y) : ℂ))).symm,
        ← Finset.card_univ (α := ι), ← Finset.prod_const, ← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [avg_char_linearMap]
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [if_neg hξ]
    have hex : ∃ i : ι, ξ i ≠ 0 := by
      by_contra hall; push Not at hall; exact hξ (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma exists_dual_ne_zero {p : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H] {x : H} (hx : x ≠ 0) :
    ∃ ξ : H →ₗ[ZMod p] ZMod p, ξ x ≠ 0 := by
  let b := Module.Basis.ofVectorSpace (ZMod p) H
  have hex : ∃ i, b.repr x i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hr0 : b.repr x = 0 := Finsupp.ext hall
    exact hx (b.repr.map_eq_zero_iff.mp hr0)
  rcases hex with ⟨i, hi⟩
  exact ⟨(Finsupp.lapply i).comp b.repr.toLinearMap, hi⟩

private lemma sum_dual_char {p : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H] (x : H) :
    (∑ ξ : H →ₗ[ZMod p] ZMod p, (ZMod.stdAddChar (ξ x) : ℂ)) =
      if x = 0 then (Fintype.card H : ℂ) else 0 := by
  have hcard : Fintype.card (H →ₗ[ZMod p] ZMod p) = Fintype.card H := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := H →ₗ[ZMod p] ZMod p),
        Module.card_eq_pow_finrank (K := ZMod p) (V := H)]
    congr 1
    exact Subspace.dual_finrank_eq
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hcard, ite_true]
  · rw [if_neg hx]
    obtain ⟨ξ₀, hξ₀⟩ := exists_dual_ne_zero (p := p) hx
    have hshift : ∑ ξ : H →ₗ[ZMod p] ZMod p, (ZMod.stdAddChar ((ξ + ξ₀) x) : ℂ) =
        ∑ ξ : H →ₗ[ZMod p] ZMod p, (ZMod.stdAddChar (ξ x) : ℂ) :=
      Equiv.sum_comp (Equiv.addRight ξ₀) (fun ξ => (ZMod.stdAddChar (ξ x) : ℂ))
    have hmul : (ZMod.stdAddChar (ξ₀ x) : ℂ) *
        (∑ ξ : H →ₗ[ZMod p] ZMod p, (ZMod.stdAddChar (ξ x) : ℂ)) =
        ∑ ξ : H →ₗ[ZMod p] ZMod p, (ZMod.stdAddChar (ξ x) : ℂ) := by
      rw [Finset.mul_sum, ← hshift]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [LinearMap.add_apply, AddChar.map_add_eq_mul, mul_comm]
    have hsub : ((ZMod.stdAddChar (ξ₀ x) : ℂ) - 1) *
        (∑ ξ : H →ₗ[ZMod p] ZMod p, (ZMod.stdAddChar (ξ x) : ℂ)) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (stdAddChar_ne_one_of_ne_zero hξ₀))

private lemma fourier_inversion {p : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → H) → ℂ) (x : ι → H) :
    ∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), fhat F ξ * charVec ξ x = F x := by
  unfold fhat
  have hexp : ∑ ξ : ι → (H →ₗ[ZMod p] ZMod p),
        avg (fun y : ι → H => F y * star (charVec ξ y)) * charVec ξ x =
      avg (fun y : ι → H => F y * ∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), charVec ξ (fun i => x i - y i)) := by
    unfold avg
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hsub : star (charVec ξ y) * charVec ξ x = charVec ξ (fun i => x i - y i) := by
      rw [star_charVec, mul_comm, ← charVec_add]
      congr 1; ext i; abel
    rw [mul_assoc, hsub]
  rw [hexp]
  have hdelta : ∀ y : ι → H,
      ∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), charVec ξ (fun i => x i - y i) =
        if y = x then (Fintype.card (ι → H) : ℂ) else 0 := fun y => by
    unfold charVec
    dsimp only
    rw [show (∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), ∏ i : ι, (ZMod.stdAddChar (ξ i (x i - y i)) : ℂ)) =
          ∏ i : ι, ∑ φ : H →ₗ[ZMod p] ZMod p, (ZMod.stdAddChar (φ (x i - y i)) : ℂ) from
          (Fintype.prod_sum (fun (i : ι) (φ : H →ₗ[ZMod p] ZMod p) =>
            (ZMod.stdAddChar (φ (x i - y i)) : ℂ))).symm]
    simp_rw [sum_dual_char]
    by_cases hyx : y = x
    · subst hyx
      simp
    · rw [if_neg hyx]
      have hex : ∃ i : ι, x i - y i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hyx (funext fun i => (sub_eq_zero.mp (hall i)).symm)
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp_rw [hdelta]
  unfold avg
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hpos : (0 : ℝ) < (Fintype.card (ι → H) : ℝ) := card_pos_real (α := ι → H)
  have h1 : Complex.ofReal ((Fintype.card (ι → H) : ℝ)⁻¹) * (Fintype.card (ι → H) : ℂ) = 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  calc Complex.ofReal ((Fintype.card (ι → H) : ℝ)⁻¹) * (F x * (Fintype.card (ι → H) : ℂ))
      = (Complex.ofReal ((Fintype.card (ι → H) : ℝ)⁻¹) * (Fintype.card (ι → H) : ℂ)) * F x := by ring
    _ = F x := by rw [h1, one_mul]

private lemma parseval_l2Sq {p : ℕ} [Fact p.Prime] {H : Type*} [Fintype H]
    [AddCommGroup H] [Module (ZMod p) H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → H) → ℂ) :
    l2Sq F = ∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), ‖fhat F ξ‖ ^ 2 := by
  have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hlhs : l2Sq F = (avg (fun x : ι → H => F x * star (F x))).re := by
    unfold l2Sq; rw [avg_re]; congr 1; ext x; exact hns (F x)
  rw [hlhs]
  have hinv : avg (fun x : ι → H => F x * star (F x)) =
      ∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), fhat F ξ * star (fhat F ξ) := by
    have hpt : ∀ x : ι → H, F x * star (F x) =
        (∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), fhat F ξ * charVec ξ x) * star (F x) := fun x => by
      rw [fourier_inversion (p := p)]
    simp_rw [hpt]
    have hpull : avg (fun x : ι → H =>
          (∑ ξ : ι → (H →ₗ[ZMod p] ZMod p), fhat F ξ * charVec ξ x) * star (F x)) =
        ∑ ξ : ι → (H →ₗ[ZMod p] ZMod p),
          fhat F ξ * avg (fun x : ι → H => charVec ξ x * star (F x)) := by
      unfold avg
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    rw [hpull]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    congr 1
    unfold fhat
    rw [avg_conj]
    congr 1; ext x
    rw [star_mul', star_star, mul_comm]
  rw [hinv, Complex.re_sum]
  refine Finset.sum_congr rfl fun ξ _ => (hns (fhat F ξ)).symm

private lemma partSpecSq_cauchy_schwarz {p K : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (P : H → Fin K) (g : Fin K → ℂ) (ξ : H →ₗ[ZMod p] ZMod p) :
    ‖avg (fun x : H => g (P x) * star (ZMod.stdAddChar (ξ x) : ℂ))‖ ^ 2 ≤
      partSpecSq P ξ * l2Sq (fun x : H => g (P x)) := by
  let C : Fin K → Finset H := fun c => Finset.univ.filter (fun x : H => P x = c)
  let θ : Fin K → ℝ := fun c => ((C c).card : ℝ) / (Fintype.card H : ℝ)
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := card_pos_real (α := H)
  have hθ_nn : ∀ c, 0 ≤ θ c := fun c => div_nonneg (Nat.cast_nonneg _) hH_pos.le
  have hpart_sum : ∀ h : H → ℂ, ∑ x : H, h x = ∑ c : Fin K, ∑ x ∈ C c, h x := fun h => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext x; simp [C]
    · intro c₁ _ c₂ _ hne
      change Disjoint (C c₁) (C c₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hpart_sumR : ∀ h : H → ℝ, ∑ x : H, h x = ∑ c : Fin K, ∑ x ∈ C c, h x := fun h => by
    rw [← Finset.sum_biUnion]
    · congr 1; ext x; simp [C]
    · intro c₁ _ c₂ _ hne
      change Disjoint (C c₁) (C c₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have havg_eq : avg (fun x : H => g (P x) * star (ZMod.stdAddChar (ξ x) : ℂ)) =
      ∑ c : Fin K, Complex.ofReal (θ c) * g c * star (condCharAvg (C c) ξ) := by
    unfold avg
    rw [hpart_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∑ x ∈ C c, g (P x) * star (ZMod.stdAddChar (ξ x) : ℂ) =
        g c * ∑ x ∈ C c, star (ZMod.stdAddChar (ξ x) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hconst]
    by_cases hc : (C c).card = 0
    · have hce : C c = ∅ := Finset.card_eq_zero.mp hc
      simp [θ, hce, condCharAvg]
    · have hc_pos : (0 : ℝ) < ((C c).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      dsimp only [condCharAvg, θ]
      rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_div]
      have hcast : Complex.ofReal ((C c).card : ℝ) * Complex.ofReal (((C c).card : ℝ)⁻¹) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one]
      have hdiv : Complex.ofReal ((C c).card : ℝ) / Complex.ofReal (Fintype.card H : ℝ) =
          Complex.ofReal ((Fintype.card H : ℝ)⁻¹) * Complex.ofReal ((C c).card : ℝ) := by
        rw [div_eq_mul_inv, Complex.ofReal_inv, mul_comm]
      rw [hdiv]
      calc Complex.ofReal ((Fintype.card H : ℝ)⁻¹) * (g c * ∑ x ∈ C c, star (ZMod.stdAddChar (ξ x) : ℂ))
          = Complex.ofReal ((Fintype.card H : ℝ)⁻¹) *
              (Complex.ofReal ((C c).card : ℝ) * Complex.ofReal (((C c).card : ℝ)⁻¹)) *
              (g c * ∑ x ∈ C c, star (ZMod.stdAddChar (ξ x) : ℂ)) := by rw [hcast, mul_one]
        _ = Complex.ofReal ((Fintype.card H : ℝ)⁻¹) * Complex.ofReal ((C c).card : ℝ) * g c *
              (Complex.ofReal (((C c).card : ℝ)⁻¹) *
                ∑ x ∈ C c, (starRingEnd ℂ) (ZMod.stdAddChar (ξ x) : ℂ)) := by
            simp only [Complex.star_def]; ring
  have hl2_eq : l2Sq (fun x : H => g (P x)) = ∑ c : Fin K, θ c * ‖g c‖ ^ 2 := by
    unfold l2Sq avgR
    rw [hpart_sumR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∑ x ∈ C c, ‖g (P x)‖ ^ 2 = ((C c).card : ℝ) * ‖g c‖ ^ 2 := by
      have : ∀ x ∈ C c, ‖g (P x)‖ ^ 2 = ‖g c‖ ^ 2 := fun x hx => by
        rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    dsimp only [θ]; ring
  rw [havg_eq, hl2_eq]
  have htri : ‖∑ c : Fin K, Complex.ofReal (θ c) * g c * star (condCharAvg (C c) ξ)‖ ≤
      ∑ c : Fin K, (Real.sqrt (θ c) * ‖condCharAvg (C c) ξ‖) * (Real.sqrt (θ c) * ‖g c‖) := by
    calc ‖∑ c : Fin K, Complex.ofReal (θ c) * g c * star (condCharAvg (C c) ξ)‖
        ≤ ∑ c : Fin K, ‖Complex.ofReal (θ c) * g c * star (condCharAvg (C c) ξ)‖ :=
          norm_sum_le _ _
      _ = ∑ c : Fin K, (Real.sqrt (θ c) * ‖condCharAvg (C c) ξ‖) * (Real.sqrt (θ c) * ‖g c‖) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hθ_nn c), norm_star]
          have hsq : Real.sqrt (θ c) * Real.sqrt (θ c) = θ c := Real.mul_self_sqrt (hθ_nn c)
          calc θ c * ‖g c‖ * ‖condCharAvg (C c) ξ‖
              = (Real.sqrt (θ c) * Real.sqrt (θ c)) * ‖g c‖ * ‖condCharAvg (C c) ξ‖ := by rw [hsq]
            _ = (Real.sqrt (θ c) * ‖condCharAvg (C c) ξ‖) * (Real.sqrt (θ c) * ‖g c‖) := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
    (fun c => Real.sqrt (θ c) * ‖condCharAvg (C c) ξ‖)
    (fun c => Real.sqrt (θ c) * ‖g c‖)
  have hl1 : ∑ c : Fin K, (Real.sqrt (θ c) * ‖condCharAvg (C c) ξ‖) ^ 2 = partSpecSq P ξ := by
    unfold partSpecSq
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, Real.sq_sqrt (hθ_nn c)]
  have hl2 : ∑ c : Fin K, (Real.sqrt (θ c) * ‖g c‖) ^ 2 = ∑ c : Fin K, θ c * ‖g c‖ ^ 2 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_pow, Real.sq_sqrt (hθ_nn c)]
  rw [hl1, hl2] at hcs
  exact hsq.trans hcs

private noncomputable def commonShiftAvg {H : Type*} [Fintype H] [AddCommGroup H] {k : ℕ}
    (F : (Fin k → H) → ℂ) (x : Fin k → H) : ℂ :=
  avg (fun h : H => F (fun i => x i + h))

private lemma stdAddChar_sum {p : ℕ} [Fact p.Prime] {α : Type*} (s : Finset α) (f : α → ZMod p) :
    (ZMod.stdAddChar (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ZMod.stdAddChar (f i) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma fhat_commonShiftAvg {p k : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (F : (Fin k → H) → ℂ) (ξ : Fin k → (H →ₗ[ZMod p] ZMod p)) :
    fhat (commonShiftAvg F) ξ = if (∑ i : Fin k, ξ i) = 0 then fhat F ξ else 0 := by
  unfold fhat commonShiftAvg
  have hpull : avg (fun x : Fin k → H => avg (fun h : H => F (fun i => x i + h)) * star (charVec ξ x)) =
      avg (fun h : H => avg (fun x : Fin k → H => F (fun i => x i + h) * star (charVec ξ x))) := by
    rw [← avg_comm]
    congr 1; ext x; rw [avg_mul_right]
  rw [hpull]
  have hinner : ∀ h : H,
      avg (fun x : Fin k → H => F (fun i => x i + h) * star (charVec ξ x)) =
        (ZMod.stdAddChar ((∑ i : Fin k, ξ i) h) : ℂ) * avg (fun x : Fin k → H => F x * star (charVec ξ x)) :=
    fun h => by
      let e : (Fin k → H) ≃ (Fin k → H) :=
        { toFun := fun x i => x i + h
          invFun := fun y i => y i - h
          left_inv := fun x => by ext i; simp
          right_inv := fun y => by ext i; simp }
      rw [← avg_equiv e.symm]
      have hcomp : (fun y : Fin k → H => F (fun i => e.symm y i + h) * star (charVec ξ (e.symm y))) =
          (fun y => (ZMod.stdAddChar ((∑ i : Fin k, ξ i) h) : ℂ) * (F y * star (charVec ξ y))) := by
        ext y
        have h1 : (fun i => e.symm y i + h) = y := by ext i; simp [e]
        rw [h1]
        have h2 : star (charVec ξ (e.symm y)) =
            (ZMod.stdAddChar ((∑ i : Fin k, ξ i) h) : ℂ) * star (charVec ξ y) := by
          rw [star_charVec, star_charVec]
          have hneg : (fun i => -(e.symm y i)) = (fun i => -y i + h) := by
            ext i; simp [e, sub_eq_add_neg, add_comm]
          rw [hneg, charVec_add, mul_comm]
          congr 1
          unfold charVec
          rw [LinearMap.sum_apply, stdAddChar_sum]
        rw [h2]; ring
      rw [hcomp, avg_mul_left]
  simp_rw [hinner]
  rw [avg_mul_right, avg_char_linearMap]
  split_ifs <;> simp

private lemma fhat_cosetAvg {p k : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (H' : Submodule (ZMod p) H) (G : (Fin k → H) → ℂ) (ξ : Fin k → (H →ₗ[ZMod p] ZMod p)) :
    fhat (fun x => avg (fun u : Fin k → H' => G (fun i => x i + (u i).1))) ξ =
      (∏ i : Fin k, avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ))) * fhat G ξ := by
  unfold fhat
  have hpull : avg (fun x : Fin k → H =>
        avg (fun u : Fin k → H' => G (fun i => x i + (u i).1)) * star (charVec ξ x)) =
      avg (fun u : Fin k → H' =>
        avg (fun x : Fin k → H => G (fun i => x i + (u i).1) * star (charVec ξ x))) := by
    rw [← avg_comm]
    congr 1; ext x; rw [avg_mul_right]
  rw [hpull]
  have hinner : ∀ u : Fin k → H',
      avg (fun x : Fin k → H => G (fun i => x i + (u i).1) * star (charVec ξ x)) =
        charVec ξ (fun i => (u i).1) * avg (fun x : Fin k → H => G x * star (charVec ξ x)) := fun u => by
    let e : (Fin k → H) ≃ (Fin k → H) :=
      { toFun := fun x i => x i + (u i).1
        invFun := fun y i => y i - (u i).1
        left_inv := fun x => by ext i; simp
        right_inv := fun y => by ext i; simp }
    rw [← avg_equiv e.symm]
    have hcomp : (fun y : Fin k → H =>
          G (fun i => e.symm y i + (u i).1) * star (charVec ξ (e.symm y))) =
        (fun y => charVec ξ (fun i => (u i).1) * (G y * star (charVec ξ y))) := by
      ext y
      have h1 : (fun i => e.symm y i + (u i).1) = y := by ext i; simp [e]
      rw [h1]
      have h2 : star (charVec ξ (e.symm y)) =
          charVec ξ (fun i => (u i).1) * star (charVec ξ y) := by
        rw [star_charVec, star_charVec]
        have hneg : (fun i => -(e.symm y i)) = (fun i => -y i + (u i).1) := by
          ext i; simp [e, sub_eq_add_neg, add_comm]
        rw [hneg, charVec_add, mul_comm]
      rw [h2]; ring
    rw [hcomp, avg_mul_left]
  simp_rw [hinner]
  rw [avg_mul_right]
  congr 1
  unfold avg charVec
  dsimp only
  rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow, Complex.ofReal_pow,
      show (∑ u : Fin k → H', ∏ i : Fin k, (ZMod.stdAddChar (ξ i (u i).1) : ℂ)) =
        ∏ i : Fin k, ∑ h : H', (ZMod.stdAddChar (ξ i h.1) : ℂ) from
        (Fintype.prod_sum (fun (i : Fin k) (h : H') => (ZMod.stdAddChar (ξ i h.1) : ℂ))).symm,
      ← Finset.card_univ (α := Fin k), ← Finset.prod_const, ← Finset.prod_mul_distrib]

private lemma scalar_fourier_slot_bound {p k K : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (F : (Fin k → H) → ℂ) (hF_bd : ∀ x, ‖F x‖ ≤ 1)
    (P : Fin k → H → Fin K) (tbl : (Fin k → Fin K) → ℂ)
    (htbl : ∀ x : Fin k → H, F x = tbl (fun i => P i (x i)))
    (V : Submodule (ZMod p) (H →ₗ[ZMod p] ZMod p))
    {thresh : ℝ} (hthresh : 0 ≤ thresh)
    (i : Fin k) (hV : ∀ ξ : H →ₗ[ZMod p] ZMod p, ξ ∉ V → partSpecSq (P i) ξ ≤ thresh) :
    (∑ ξ : Fin k → (H →ₗ[ZMod p] ZMod p),
      if (∑ j : Fin k, ξ j) = 0 ∧ ξ i ∉ V then ‖fhat F ξ‖ ^ 2 else 0) ≤ thresh := by
  let ι' := {j : Fin k // j ≠ i}
  let extF : (ι' → (H →ₗ[ZMod p] ZMod p)) → (Fin k → (H →ₗ[ZMod p] ZMod p)) :=
    fun η j => if hj : j = i then -∑ r : ι', η r else η ⟨j, hj⟩
  let upd : H → (ι' → H) → (Fin k → H) :=
    fun a y j => if hj : j = i then a else y ⟨j, hj⟩
  let heqvH : (Fin k → H) ≃ H × (ι' → H) :=
    { toFun := fun x => (x i, fun r => x r.1)
      invFun := fun p => upd p.1 p.2
      left_inv := fun x => by ext j; dsimp only [upd]; split_ifs with hj <;> [subst hj; skip] <;> rfl
      right_inv := fun ⟨a, y⟩ => by
        ext
        · simp [upd]
        · rename_i r; simp [upd, r.2] }
  have hsum_param :
      (∑ ξ : Fin k → (H →ₗ[ZMod p] ZMod p),
        if (∑ j : Fin k, ξ j) = 0 ∧ ξ i ∉ V then ‖fhat F ξ‖ ^ 2 else 0) =
      ∑ η : ι' → (H →ₗ[ZMod p] ZMod p),
        if (-∑ r : ι', η r) ∉ V then ‖fhat F (extF η)‖ ^ 2 else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine (Finset.sum_bij (fun η _ => extF η) ?_ ?_ ?_ ?_).symm
    · intro η hη
      have hη' : (-∑ r : ι', η r) ∉ V := (Finset.mem_filter.mp hη).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, by simp [extF, hη']⟩
      have hsplit : ∑ j : Fin k, extF η j = extF η i + ∑ j ∈ Finset.univ.erase i, extF η j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [hsplit]
      have herase : ∑ j ∈ Finset.univ.erase i, extF η j = ∑ r : ι', η r := by
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [extF, (Finset.mem_erase.mp hj).1])
      rw [herase]; simp [extF]
    · intro η₁ _ η₂ _ heq
      funext r
      have := congrFun heq r.1
      simpa [extF, r.2] using this
    · intro ξ hξ
      obtain ⟨hsum0, hnotV⟩ := (Finset.mem_filter.mp hξ).2
      let η : ι' → (H →ₗ[ZMod p] ZMod p) := fun r => ξ r.1
      have hξi : ξ i = -∑ r : ι', η r := by
        have hsplit : ∑ j : Fin k, ξ j = ξ i + ∑ j ∈ Finset.univ.erase i, ξ j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        have herase : ∑ j ∈ Finset.univ.erase i, ξ j = ∑ r : ι', η r := by
          refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hsplit, herase] at hsum0
        exact eq_neg_of_add_eq_zero_left hsum0
      refine ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hξi]⟩, ?_⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [extF, hξi]
      · simp [extF, hj, η]
    · intro _ _; rfl
  rw [hsum_param]
  let f_part : (ι' → (H →ₗ[ZMod p] ZMod p)) → H → ℂ := fun η a =>
    avg (fun y : ι' → H => F (upd a y) * star (charVec η y))
  have hfhat_split : ∀ η : ι' → (H →ₗ[ZMod p] ZMod p),
      fhat F (extF η) =
        avg (fun a : H => f_part η a * star (ZMod.stdAddChar ((-∑ r : ι', η r) a) : ℂ)) :=
    fun η => by
      unfold fhat
      rw [← avg_equiv heqvH.symm, avg_prod]
      refine congrArg avg (funext fun a => ?_)
      dsimp only [f_part]
      rw [← avg_mul_right]
      refine congrArg avg (funext fun y => ?_)
      have hchar : charVec (extF η) (upd a y) =
          charVec η y * (ZMod.stdAddChar ((-∑ r : ι', η r) a) : ℂ) := by
        unfold charVec
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
        congr 1
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun u _ v _ h => congrArg Subtype.val h)
            (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
            (fun j hj => by simp [extF, upd, (Finset.mem_erase.mp hj).1])
        · simp [extF, upd]
      have heq : heqvH.symm (a, y) = upd a y := rfl
      rw [heq, hchar, star_mul']; ring
  have hpart_factor : ∀ η : ι' → (H →ₗ[ZMod p] ZMod p),
      ∃ g : Fin K → ℂ, ∀ a : H, f_part η a = g (P i a) := fun η => by
    refine ⟨fun c => avg (fun y : ι' → H =>
        tbl (fun j => if hj : j = i then c else P j (y ⟨j, hj⟩)) * star (charVec η y)),
      fun a => ?_⟩
    dsimp only [f_part]
    refine congrArg avg (funext fun y => ?_)
    rw [htbl (upd a y)]
    congr 2; ext j
    dsimp only [upd]
    split_ifs with hj
    · subst hj; rfl
    · rfl
  have hterm_le : ∀ η : ι' → (H →ₗ[ZMod p] ZMod p),
      (if (-∑ r : ι', η r) ∉ V then ‖fhat F (extF η)‖ ^ 2 else 0) ≤
        thresh * l2Sq (f_part η) := fun η => by
    by_cases hnotV : (-∑ r : ι', η r) ∉ V
    · rw [if_pos hnotV]
      obtain ⟨g, hg⟩ := hpart_factor η
      have hcs := partSpecSq_cauchy_schwarz (P i) g (-∑ r : ι', η r)
      have hfn : (fun a : H => g (P i a)) = f_part η := funext fun a => (hg a).symm
      simp_rw [← hg] at hcs
      rw [hfhat_split η]
      exact hcs.trans (mul_le_mul_of_nonneg_right (hV _ hnotV) (l2Sq_nonneg _))
    · rw [if_neg hnotV]
      exact mul_nonneg hthresh (l2Sq_nonneg _)
  have hparseval_sum : ∑ η : ι' → (H →ₗ[ZMod p] ZMod p), l2Sq (f_part η) = l2Sq F := by
    have hswap : ∑ η : ι' → (H →ₗ[ZMod p] ZMod p), l2Sq (f_part η) =
        avgR (fun a : H => ∑ η : ι' → (H →ₗ[ZMod p] ZMod p), ‖f_part η a‖ ^ 2) := by
      unfold l2Sq avgR
      dsimp only
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [hswap]
    have hinner : ∀ a : H,
        ∑ η : ι' → (H →ₗ[ZMod p] ZMod p), ‖f_part η a‖ ^ 2 = l2Sq (fun y : ι' → H => F (upd a y)) :=
      fun a => (parseval_l2Sq (p := p) (fun y : ι' → H => F (upd a y))).symm
    simp_rw [hinner]
    unfold l2Sq
    dsimp only
    exact (avgR_prod (fun q : H × (ι' → H) => ‖F (heqvH.symm q)‖ ^ 2)).symm.trans
      (avgR_equiv heqvH.symm (fun x => ‖F x‖ ^ 2))
  calc (∑ η : ι' → (H →ₗ[ZMod p] ZMod p),
          if (-∑ r : ι', η r) ∉ V then ‖fhat F (extF η)‖ ^ 2 else 0)
      ≤ ∑ η : ι' → (H →ₗ[ZMod p] ZMod p), thresh * l2Sq (f_part η) :=
        Finset.sum_le_sum fun η _ => hterm_le η
    _ = thresh * ∑ η : ι' → (H →ₗ[ZMod p] ZMod p), l2Sq (f_part η) := (Finset.mul_sum ..).symm
    _ = thresh * l2Sq F := by rw [hparseval_sum]
    _ ≤ thresh * 1 := mul_le_mul_of_nonneg_left
        (avgR_le_const fun x => by nlinarith [hF_bd x, norm_nonneg (F x)]) hthresh
    _ = thresh := mul_one _

lemma scalar_fourier {p k K : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hK : 1 ≤ K)
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (F : (Fin k → H) → ℂ) (hF_bd : ∀ x, ‖F x‖ ≤ 1)
    (P : Fin k → H → Fin K)
    (hF_label : ∃ tbl : (Fin k → Fin K) → ℂ, ∀ x : Fin k → H, F x = tbl (fun i => P i (x i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H' : Submodule (ZMod p) H),
      ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H' : ℕ) : ℝ) ≤
        2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 * (K : ℝ)) ∧
      let L : (Fin k → H) → ℂ := fun x =>
        avg (fun u : Fin k → H' => commonShiftAvg F (fun i => x i + (u i).1))
      (∀ x, ‖L x‖ ≤ 1) ∧
      (∀ x (u : Fin k → H'), L (fun i => x i + (u i).1) = L x) ∧
      l2Norm (fun x => commonShiftAvg F x - L x) ≤ ε ∧
      ((∀ x, (F x).im = 0 ∧ 0 ≤ (F x).re ∧ (F x).re ≤ 1) →
        ∀ x, (L x).im = 0 ∧ 0 ≤ (L x).re ∧ (L x).re ≤ 1) := by
  obtain ⟨tbl, htbl⟩ := hF_label
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let thresh : ℝ := ε ^ 2 / (k : ℝ)
  have hthresh_pos : 0 < thresh := div_pos (sq_pos_of_pos hε) hk_pos
  let Sset : Fin k → Set (H →ₗ[ZMod p] ZMod p) :=
    fun i => {ξ | thresh < partSpecSq (P i) ξ}
  have hex_li : ∀ i : Fin k, ∃ Λ : Finset (H →ₗ[ZMod p] ZMod p),
      (↑Λ : Set (H →ₗ[ZMod p] ZMod p)) ⊆ Sset i ∧
      Submodule.span (ZMod p) (↑Λ : Set (H →ₗ[ZMod p] ZMod p)) =
        Submodule.span (ZMod p) (Sset i) ∧
      LinearIndependent (ZMod p) (fun ξ : Λ => ξ.1) := fun i => by
    obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent (ZMod p) (Sset i)
    let Λ : Finset (H →ₗ[ZMod p] ZMod p) := Set.toFinset b
    refine ⟨Λ, ?_, ?_, ?_⟩
    · intro ξ hξ; exact hb_sub (Set.mem_toFinset.mp hξ)
    · rw [Set.coe_toFinset]; exact hb_span
    · have heq : (fun ξ : Λ => ξ.1) =
          (fun ξ : b => ξ.1) ∘ (fun ξ : Λ => ⟨ξ.1, Set.mem_toFinset.mp ξ.2⟩) := rfl
      rw [heq]
      exact hb_li.comp _ (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  choose Λ hΛ_sub hΛ_span hΛ_li using hex_li
  have hΛ_card : ∀ i : Fin k, ((Λ i).card : ℝ) ≤ 2 * (k : ℝ) * ε⁻¹ ^ 2 * Real.log (K : ℝ) := by
    intro i
    have hspec := scalar_spectrum hK (P i) (Λ i) (hΛ_li i)
    have hlb : ((Λ i).card : ℝ) * thresh ≤ ∑ ξ ∈ Λ i, partSpecSq (P i) ξ := by
      calc ((Λ i).card : ℝ) * thresh = ∑ _ξ ∈ Λ i, thresh := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ξ ∈ Λ i, partSpecSq (P i) ξ :=
            Finset.sum_le_sum fun ξ hξ => (hΛ_sub i hξ).le
    have h1 : ((Λ i).card : ℝ) * thresh ≤ 2 * Real.log (K : ℝ) := hlb.trans hspec
    calc ((Λ i).card : ℝ)
        ≤ (2 * Real.log (K : ℝ)) / thresh := (le_div_iff₀ hthresh_pos).mpr h1
      _ = 2 * (k : ℝ) * ε⁻¹ ^ 2 * Real.log (K : ℝ) := by
          dsimp only [thresh]; field_simp [hε.ne', hk_pos.ne']
  let B : Finset (H →ₗ[ZMod p] ZMod p) := Finset.univ.biUnion Λ
  let evB : H →ₗ[ZMod p] (B → ZMod p) :=
    { toFun := fun x ξ => ξ.1 x
      map_add' := fun x y => by ext ξ; exact map_add ξ.1 x y
      map_smul' := fun r x => by ext ξ; exact map_smul ξ.1 r x }
  let H' : Submodule (ZMod p) H := LinearMap.ker evB
  let V : Submodule (ZMod p) (H →ₗ[ZMod p] ZMod p) :=
    Submodule.span (ZMod p) (↑B : Set (H →ₗ[ZMod p] ZMod p))
  have hV_vanish : ∀ ξ ∈ V, ∀ h : H', ξ h.1 = 0 := by
    intro ξ hξ h
    refine Submodule.span_induction
      (p := fun φ _ => φ h.1 = 0) ?_ ?_ ?_ ?_ hξ
    · intro φ hφ
      have hk : evB h.1 = 0 := h.2
      exact congrFun hk ⟨φ, hφ⟩
    · simp
    · intro φ₁ φ₂ _ _ h1 h2; simp [h1, h2]
    · intro r φ _ h1; simp [h1]
  have hS_le_V : ∀ i : Fin k, ∀ ξ ∈ Sset i, ξ ∈ V := by
    intro i ξ hξ
    have hmem : ξ ∈ Submodule.span (ZMod p) (↑(Λ i) : Set (H →ₗ[ZMod p] ZMod p)) := by
      rw [hΛ_span i]; exact Submodule.subset_span hξ
    exact Submodule.span_mono (by
      intro φ hφ
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hφ⟩)) hmem
  have hcodim : ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H' : ℕ) : ℝ) ≤
      2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 * (K : ℝ)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evB
    have hsub : Module.finrank (ZMod p) H - Module.finrank (ZMod p) H' =
        Module.finrank (ZMod p) (LinearMap.range evB) := by
      dsimp only [H']; omega
    have hleB : Module.finrank (ZMod p) (LinearMap.range evB) ≤ B.card := by
      calc Module.finrank (ZMod p) (LinearMap.range evB)
          ≤ Module.finrank (ZMod p) (B → ZMod p) := Submodule.finrank_le _
        _ = Fintype.card B := Module.finrank_pi (ZMod p)
        _ = B.card := Fintype.card_coe B
    have hB_le : (B.card : ℝ) ≤ ∑ i : Fin k, ((Λ i).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr Finset.card_biUnion_le
    have hlog_le : Real.log (K : ℝ) ≤ Real.log (2 * (K : ℝ)) :=
      Real.log_le_log hK_pos (by linarith)
    calc ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H' : ℕ) : ℝ)
        ≤ (B.card : ℝ) := by rw [hsub]; exact Nat.cast_le.mpr hleB
      _ ≤ ∑ i : Fin k, ((Λ i).card : ℝ) := hB_le
      _ ≤ ∑ _i : Fin k, (2 * (k : ℝ) * ε⁻¹ ^ 2 * Real.log (K : ℝ)) :=
          Finset.sum_le_sum fun i _ => hΛ_card i
      _ = 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (K : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * (k : ℝ) ^ 2 * ε⁻¹ ^ 2 * Real.log (2 * (K : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  refine ⟨H', hcodim, ?_, ?_, ?_, ?_⟩
  · intro x
    calc ‖avg (fun u : Fin k → H' => commonShiftAvg F (fun i => x i + (u i).1))‖
        ≤ avgR (fun u : Fin k → H' => ‖commonShiftAvg F (fun i => x i + (u i).1)‖) :=
          norm_avg_le _
      _ ≤ 1 := avgR_le_const fun u => by
          calc ‖commonShiftAvg F (fun i => x i + (u i).1)‖
              ≤ avgR (fun h : H => ‖F (fun i => x i + (u i).1 + h)‖) := norm_avg_le _
            _ ≤ 1 := avgR_le_const fun h => hF_bd _
  · intro x u
    dsimp only
    let e : (Fin k → H') ≃ (Fin k → H') := Equiv.addRight u
    have hshift := avg_equiv e (fun v : Fin k → H' => commonShiftAvg F (fun i => x i + (v i).1))
    rw [← hshift]
    congr 1; ext v; congr 1; ext i
    change x i + (u i).1 + (v i).1 = x i + ((v i).1 + (u i).1)
    abel
  · let G := commonShiftAvg F
    let L : (Fin k → H) → ℂ := fun x => avg (fun u : Fin k → H' => G (fun i => x i + (u i).1))
    have hdiff_coeff : ∀ ξ : Fin k → (H →ₗ[ZMod p] ZMod p),
        ‖fhat (fun x => G x - L x) ξ‖ ^ 2 ≤
          if (∑ i : Fin k, ξ i) = 0 ∧ ∃ i : Fin k, ξ i ∉ V then ‖fhat F ξ‖ ^ 2 else 0 := fun ξ => by
      have hlin : fhat (fun x => G x - L x) ξ = fhat G ξ - fhat L ξ := by
        unfold fhat
        have : (fun x => (G x - L x) * star (charVec ξ x)) =
            (fun x => G x * star (charVec ξ x) - L x * star (charVec ξ x)) := by ext x; ring
        rw [this, avg_sub]
      rw [hlin, fhat_cosetAvg H' G ξ]
      have hfac : fhat G ξ - (∏ i : Fin k, avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ))) * fhat G ξ =
          (1 - ∏ i : Fin k, avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ))) * fhat G ξ := by ring
      rw [hfac, fhat_commonShiftAvg F ξ]
      by_cases hsum0 : (∑ i : Fin k, ξ i) = 0
      · rw [if_pos hsum0]
        by_cases hallV : ∀ i : Fin k, ξ i ∈ V
        · have hnot : ¬ (∑ i : Fin k, ξ i = 0 ∧ ∃ i : Fin k, ξ i ∉ V) := by
            rintro ⟨_, i, hi⟩; exact hi (hallV i)
          rw [if_neg hnot]
          have hprod1 : ∏ i : Fin k, avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ)) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            have h0 : ∀ h : H', ξ i h.1 = 0 := hV_vanish (ξ i) (hallV i)
            simp_rw [h0, AddChar.map_zero_eq_one, avg_const]
          rw [hprod1, sub_self, zero_mul, norm_zero, sq, mul_zero]
        · push Not at hallV
          rw [if_pos ⟨hsum0, hallV⟩]
          have h01 : ∀ i : Fin k,
              avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ)) = 0 ∨
              avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ)) = 1 := fun i => by
            let φ : H' →ₗ[ZMod p] ZMod p := (ξ i).comp H'.subtype
            have heq := avg_char_linearMap φ
            change avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ)) =
              if φ = 0 then 1 else 0 at heq
            rw [heq]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
          have hprod01 : (∏ i : Fin k, avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ))) = 0 ∨
              (∏ i : Fin k, avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ))) = 1 := by
            by_cases hex0 : ∃ i : Fin k, avg (fun h : H' => (ZMod.stdAddChar (ξ i h.1) : ℂ)) = 0
            · rcases hex0 with ⟨i, hi⟩
              exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
            · push Not at hex0
              refine Or.inr (Finset.prod_eq_one fun i _ => (h01 i).resolve_left (hex0 i))
          rcases hprod01 with h0 | h1
          · rw [h0, sub_zero, one_mul]
          · rw [h1, sub_self, zero_mul, norm_zero, sq, mul_zero]; exact sq_nonneg _
      · rw [if_neg hsum0, mul_zero, norm_zero, sq, mul_zero,
            if_neg (fun hc => hsum0 hc.1)]
    have hl2sq : l2Sq (fun x => G x - L x) ≤ ε ^ 2 := by
      rw [parseval_l2Sq (p := p)]
      calc ∑ ξ : Fin k → (H →ₗ[ZMod p] ZMod p), ‖fhat (fun x => G x - L x) ξ‖ ^ 2
          ≤ ∑ ξ : Fin k → (H →ₗ[ZMod p] ZMod p),
              if (∑ i : Fin k, ξ i) = 0 ∧ ∃ i : Fin k, ξ i ∉ V then ‖fhat F ξ‖ ^ 2 else 0 :=
            Finset.sum_le_sum fun ξ _ => hdiff_coeff ξ
        _ ≤ ∑ ξ : Fin k → (H →ₗ[ZMod p] ZMod p),
              ∑ i : Fin k, if (∑ j : Fin k, ξ j) = 0 ∧ ξ i ∉ V then ‖fhat F ξ‖ ^ 2 else 0 := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            split_ifs with h
            · rcases h with ⟨hsum0, i₀, hi₀⟩
              have hle := Finset.single_le_sum
                (f := fun i : Fin k => if (∑ j : Fin k, ξ j) = 0 ∧ ξ i ∉ V then ‖fhat F ξ‖ ^ 2 else 0)
                (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀)
              simpa [hsum0, hi₀] using hle
            · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        _ = ∑ i : Fin k, ∑ ξ : Fin k → (H →ₗ[ZMod p] ZMod p),
              if (∑ j : Fin k, ξ j) = 0 ∧ ξ i ∉ V then ‖fhat F ξ‖ ^ 2 else 0 := Finset.sum_comm
        _ ≤ ∑ _i : Fin k, thresh := Finset.sum_le_sum fun i _ =>
            scalar_fourier_slot_bound F hF_bd P tbl htbl V hthresh_pos.le i (fun ξ hnotV => by
              have hnotS : ξ ∉ Sset i := fun hmem => hnotV (hS_le_V i ξ hmem)
              simpa [Sset, not_lt] using hnotS)
        _ = (k : ℝ) * thresh := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε ^ 2 := by dsimp only [thresh]; field_simp [hk_pos.ne']
    calc l2Norm (fun x => G x - L x) = Real.sqrt (l2Sq (fun x => G x - L x)) := rfl
      _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hl2sq
      _ = ε := Real.sqrt_sq hε.le
  · intro hreal x
    have hG : ∀ y, (commonShiftAvg F y).im = 0 ∧ 0 ≤ (commonShiftAvg F y).re ∧
        (commonShiftAvg F y).re ≤ 1 := fun y => by
      unfold commonShiftAvg
      refine ⟨?_, ?_, ?_⟩
      · unfold avg
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.im_sum, Finset.sum_eq_zero (fun h _ => (hreal _).1), mul_zero]
      · rw [avg_re]; exact avgR_nonneg fun h => (hreal _).2.1
      · rw [avg_re]; exact avgR_le_const fun h => (hreal _).2.2
    refine ⟨?_, ?_, ?_⟩
    · unfold avg
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.im_sum, Finset.sum_eq_zero (fun u _ => (hG _).1), mul_zero]
    · rw [avg_re]; exact avgR_nonneg fun u => (hG _).2.1
    · rw [avg_re]; exact avgR_le_const fun u => (hG _).2.2

private noncomputable def spAlpha (s α₀ : ℝ) : ℝ := min α₀ (s ^ 8 / 8 ^ 4)
private noncomputable def spU (s α₀ : ℝ) : ℝ := spAlpha s α₀ / 8
private noncomputable def spT (s α₀ : ℝ) : ℝ := (spAlpha s α₀ / (2 : ℝ) ^ 60) ^ 64
private noncomputable def spE (s α₀ : ℝ) : ℝ := (spT s α₀) ^ 16

private lemma spAlpha_pos {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) : 0 < spAlpha s α₀ := by
  unfold spAlpha; exact lt_min hα₀ (by positivity)

private lemma spAlpha_le_one {s α₀ : ℝ} (hα₀1 : α₀ ≤ 1) : spAlpha s α₀ ≤ 1 :=
  (min_le_left _ _).trans hα₀1

private lemma spAlpha_le_s8 {s α₀ : ℝ} : spAlpha s α₀ ≤ s ^ 8 / 8 ^ 4 :=
  min_le_right _ _

private lemma spT_pos {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) : 0 < spT s α₀ := by
  unfold spT; have := spAlpha_pos hs hα₀; positivity

private lemma spE_pos {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) : 0 < spE s α₀ := by
  unfold spE; have := spT_pos hs hα₀; positivity

private lemma spT_mul_pow_le {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    spT s α₀ * (2 : ℝ) ^ 120 ≤ (spAlpha s α₀) ^ 8 := by
  set α := spAlpha s α₀
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have hα1 : α ≤ 1 := spAlpha_le_one hα₀1
  have hq_nn : 0 ≤ α / (2 : ℝ) ^ 60 := by positivity
  have hq_le1 : α / (2 : ℝ) ^ 60 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
  have hpow56 : (α / (2 : ℝ) ^ 60) ^ 56 ≤ 1 := pow_le_one₀ hq_nn hq_le1
  have hsplit : spT s α₀ = (α / (2 : ℝ) ^ 60) ^ 8 * (α / (2 : ℝ) ^ 60) ^ 56 := by
    unfold spT; rw [← pow_add]
  have hle : spT s α₀ ≤ (α / (2 : ℝ) ^ 60) ^ 8 := by
    rw [hsplit]; calc (α / (2 : ℝ) ^ 60) ^ 8 * (α / (2 : ℝ) ^ 60) ^ 56
        ≤ (α / (2 : ℝ) ^ 60) ^ 8 * 1 := mul_le_mul_of_nonneg_left hpow56 (pow_nonneg hq_nn 8)
      _ = (α / (2 : ℝ) ^ 60) ^ 8 := mul_one _
  have h2le : (2 : ℝ) ^ 120 ≤ ((2 : ℝ) ^ 60) ^ 8 := by
    have h120 : (2 : ℝ) ^ 120 = ((2 : ℝ) ^ 60) ^ 2 := by ring
    rw [h120]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 60) (by norm_num : 2 ≤ 8)
  calc spT s α₀ * (2 : ℝ) ^ 120
      ≤ (α / (2 : ℝ) ^ 60) ^ 8 * ((2 : ℝ) ^ 60) ^ 8 :=
        mul_le_mul hle h2le (by positivity) (pow_nonneg hq_nn 8)
    _ = α ^ 8 := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

private lemma spT_le_one {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    spT s α₀ ≤ 1 / (2 : ℝ) ^ 120 := by
  have h := spT_mul_pow_le hs hα₀ hα₀1
  have hα1 : (spAlpha s α₀) ^ 8 ≤ 1 := pow_le_one₀ (spAlpha_pos hs hα₀).le (spAlpha_le_one hα₀1)
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma spE_le_spT {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    spE s α₀ ≤ spT s α₀ := by
  have ht_pos : 0 < spT s α₀ := spT_pos hs hα₀
  have ht1 : spT s α₀ ≤ 1 := (spT_le_one hs hα₀ hα₀1).trans (by norm_num)
  unfold spE
  have hpow : (spT s α₀) ^ 16 = spT s α₀ * (spT s α₀) ^ 15 := by ring
  rw [hpow]
  calc spT s α₀ * (spT s α₀) ^ 15 ≤ spT s α₀ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le ht1) ht_pos.le
    _ = spT s α₀ := mul_one _

private lemma spE_le_half {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    spE s α₀ ≤ 1 / 2 :=
  (spE_le_spT hs hα₀ hα₀1).trans ((spT_le_one hs hα₀ hα₀1).trans (by norm_num))

private lemma spE_le_s_div_4 {s α₀ : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) : spE s α₀ ≤ s / 4 := by
  have h1 := spE_le_spT hs hα₀ hα₀1
  have h2 := spT_mul_pow_le hs hα₀ hα₀1
  have hα_pos : 0 < spAlpha s α₀ := spAlpha_pos hs hα₀
  have hα1 : spAlpha s α₀ ≤ 1 := spAlpha_le_one hα₀1
  have hα8_le : (spAlpha s α₀) ^ 8 ≤ spAlpha s α₀ := by
    have : (spAlpha s α₀) ^ 8 = spAlpha s α₀ * (spAlpha s α₀) ^ 7 := by ring
    rw [this]
    have h7 : (spAlpha s α₀) ^ 7 ≤ 1 := pow_le_one₀ hα_pos.le hα1
    nlinarith
  have hs8_le : s ^ 8 ≤ s := by
    have : s ^ 8 = s * s ^ 7 := by ring
    rw [this]
    have h7 : s ^ 7 ≤ 1 := pow_le_one₀ hs.le hs1.le
    nlinarith
  have hα_le_s : spAlpha s α₀ ≤ s := by
    calc spAlpha s α₀ ≤ s ^ 8 / 8 ^ 4 := spAlpha_le_s8
      _ ≤ s / 8 ^ 4 := div_le_div_of_nonneg_right hs8_le (by norm_num)
      _ ≤ s := by linarith
  have h3 : spT s α₀ * (2 : ℝ) ^ 120 ≤ s := h2.trans (hα8_le.trans hα_le_s)
  have h4 : spT s α₀ ≤ s / 4 := by
    have h2ge : (4 : ℝ) ≤ (2 : ℝ) ^ 120 := by norm_num
    have ht_nn : 0 ≤ spT s α₀ := (spT_pos hs hα₀).le
    have hmul : spT s α₀ * 4 ≤ spT s α₀ * (2 : ℝ) ^ 120 := mul_le_mul_of_nonneg_left h2ge ht_nn
    linarith
  exact h1.trans h4

private lemma sp_Umass_num {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    3 * spAlpha s α₀ / 4 ≤
      spAlpha s α₀ - (spU s α₀) ^ 2 - (38 * spE s α₀ / (spU s α₀) ^ 2) ^ 2 := by
  set α := spAlpha s α₀
  set u := spU s α₀
  set e := spE s α₀
  have hu_eq : u = α / 8 := rfl
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have hα1 : α ≤ 1 := spAlpha_le_one hα₀1
  have hu2 : u ^ 2 ≤ α / 64 := by
    have : u ^ 2 = α ^ 2 / 64 := by rw [hu_eq]; ring
    rw [this]; nlinarith
  have he_le : e * (2 : ℝ) ^ 120 ≤ α ^ 3 := by
    have h1 : e ≤ spT s α₀ := spE_le_spT hs hα₀ hα₀1
    have h2 : spT s α₀ * (2 : ℝ) ^ 120 ≤ α ^ 8 := spT_mul_pow_le hs hα₀ hα₀1
    have h3 : α ^ 8 ≤ α ^ 3 := by
      have : α ^ 8 = α ^ 3 * α ^ 5 := by ring
      rw [this]
      have h5 : α ^ 5 ≤ 1 := pow_le_one₀ hα_pos.le hα1
      nlinarith [pow_nonneg hα_pos.le 3]
    have h4 : e * (2 : ℝ) ^ 120 ≤ spT s α₀ * (2 : ℝ) ^ 120 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    exact h4.trans (h2.trans h3)
  have hterm : 38 * e / u ^ 2 ≤ α / 8 := by
    have heq : 38 * e / u ^ 2 = 2432 * e / α ^ 2 := by
      rw [hu_eq]; field_simp [hα_pos.ne']; ring
    rw [heq, div_le_iff₀ (sq_pos_of_pos hα_pos)]
    have he_nn : 0 ≤ e := (spE_pos hs hα₀).le
    have hc : (2432 : ℝ) * 8 ≤ (2 : ℝ) ^ 120 := by norm_num
    have hmul : 2432 * 8 * e ≤ (2 : ℝ) ^ 120 * e := mul_le_mul_of_nonneg_right hc he_nn
    linarith [show α / 8 * α ^ 2 = α ^ 3 / 8 by ring]
  have hterm_nn : 0 ≤ 38 * e / u ^ 2 := by
    have := spE_pos hs hα₀
    have : 0 < u := by rw [hu_eq]; positivity
    positivity
  have hsq : (38 * e / u ^ 2) ^ 2 ≤ α / 64 := by
    calc (38 * e / u ^ 2) ^ 2 ≤ (α / 8) ^ 2 := pow_le_pow_left₀ hterm_nn hterm 2
      _ = α ^ 2 / 64 := by ring
      _ ≤ α / 64 := by nlinarith
  linarith

private lemma sp_psierr_num {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    let α := spAlpha s α₀
    let u := spU s α₀
    let t := spT s α₀
    let e := spE s α₀
    let E0 := 12 * α⁻¹ * ((76 * e / u ^ 2) ^ 2 + 81 * e ^ 2)
    (2 + 4 / u) * Real.sqrt E0 ≤ t := by
  intro α u t e E0
  have hu_eq : u = α / 8 := rfl
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have hα1 : α ≤ 1 := spAlpha_le_one hα₀1
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have ht_pos : 0 < t := spT_pos hs hα₀
  have he_pos : 0 < e := spE_pos hs hα₀
  have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; positivity
  have hfac : 2 + 4 / u ≤ 34 / α := by
    have : 2 + 4 / u = (2 * α + 32) / α := by rw [hu_eq]; field_simp [hα_pos.ne']; ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith) hα_pos.le
  have hinner : (76 * e / u ^ 2) ^ 2 + 81 * e ^ 2 ≤ (2 : ℝ) ^ 25 * e ^ 2 / α ^ 4 := by
    have heq : (76 * e / u ^ 2) ^ 2 = 4864 ^ 2 * e ^ 2 / α ^ 4 := by
      rw [hu_eq]; field_simp [hα_pos.ne']; ring
    rw [heq]
    have h81 : 81 * e ^ 2 ≤ 81 * e ^ 2 / α ^ 4 := by
      rw [le_div_iff₀ (pow_pos hα_pos 4)]
      have hα4 : α ^ 4 ≤ 1 := pow_le_one₀ hα_pos.le hα1
      nlinarith [sq_nonneg e]
    have hc : (4864 : ℝ) ^ 2 + 81 ≤ (2 : ℝ) ^ 25 := by norm_num
    have hsum : 4864 ^ 2 * e ^ 2 / α ^ 4 + 81 * e ^ 2 / α ^ 4 =
        (4864 ^ 2 + 81) * e ^ 2 / α ^ 4 := by ring
    have hle : (4864 ^ 2 + 81) * e ^ 2 / α ^ 4 ≤ (2 : ℝ) ^ 25 * e ^ 2 / α ^ 4 := by
      gcongr
    linarith
  have hE0_le : E0 ≤ 12 * (2 : ℝ) ^ 25 * e ^ 2 / α ^ 5 := by
    dsimp only [E0]
    calc 12 * α⁻¹ * ((76 * e / u ^ 2) ^ 2 + 81 * e ^ 2)
        ≤ 12 * α⁻¹ * ((2 : ℝ) ^ 25 * e ^ 2 / α ^ 4) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 12 * (2 : ℝ) ^ 25 * e ^ 2 / α ^ 5 := by field_simp [hα_pos.ne']
  have hsq : ((2 + 4 / u) * Real.sqrt E0) ^ 2 ≤ t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hE0_nn]
    have hfac2 : (2 + 4 / u) ^ 2 ≤ (34 / α) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hfac 2
    have hprod : (2 + 4 / u) ^ 2 * E0 ≤ (34 ^ 2 * 12 * (2 : ℝ) ^ 25) * e ^ 2 / α ^ 7 := by
      calc (2 + 4 / u) ^ 2 * E0
          ≤ (34 / α) ^ 2 * (12 * (2 : ℝ) ^ 25 * e ^ 2 / α ^ 5) :=
            mul_le_mul hfac2 hE0_le hE0_nn (by positivity)
        _ = (34 ^ 2 * 12 * (2 : ℝ) ^ 25) * e ^ 2 / α ^ 7 := by field_simp [hα_pos.ne']
    have he2_le : e ^ 2 ≤ t ^ 2 * t := by
      have ht1 : t ≤ 1 := (spT_le_one hs hα₀ hα₀1).trans (by norm_num)
      have hpow : e ^ 2 = t ^ 2 * t * t ^ 29 := by dsimp only [e, spE]; ring
      rw [hpow]
      have h29 : t ^ 29 ≤ 1 := pow_le_one₀ ht_pos.le ht1
      nlinarith [mul_nonneg (sq_nonneg t) ht_pos.le]
    have ht_le_α7 : t * (2 : ℝ) ^ 120 ≤ α ^ 7 := by
      have h1 : t * (2 : ℝ) ^ 120 ≤ α ^ 8 := spT_mul_pow_le hs hα₀ hα₀1
      have h2 : α ^ 8 ≤ α ^ 7 := by
        have h7 : α ^ 8 = α ^ 7 * α := by ring
        rw [h7]
        calc α ^ 7 * α ≤ α ^ 7 * 1 := mul_le_mul_of_nonneg_left hα1 (pow_nonneg hα_pos.le 7)
          _ = α ^ 7 := mul_one _
      exact h1.trans h2
    have hc : (34 : ℝ) ^ 2 * 12 * (2 : ℝ) ^ 25 ≤ (2 : ℝ) ^ 120 := by norm_num
    calc (2 + 4 / u) ^ 2 * E0
        ≤ (34 ^ 2 * 12 * (2 : ℝ) ^ 25) * e ^ 2 / α ^ 7 := hprod
      _ ≤ (2 : ℝ) ^ 120 * (t ^ 2 * t) / α ^ 7 := by gcongr
      _ = t ^ 2 * ((t * (2 : ℝ) ^ 120) / α ^ 7) := by ring
      _ ≤ t ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
          rw [div_le_one (pow_pos hα_pos 7)]
          exact ht_le_α7
      _ = t ^ 2 := mul_one _
  nlinarith [ht_pos, mul_nonneg (show (0 : ℝ) ≤ 2 + 4 / u by positivity) (Real.sqrt_nonneg E0)]

private lemma sp_transporterr_num {s α₀ : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    let α := spAlpha s α₀
    let t := spT s α₀
    let e := spE s α₀
    (4 / α) * (2 * 10 ^ 9 * t / α + 600 * e / α ^ 2) ≤ s ^ 2 / 16 := by
  intro α t e
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have hα1 : α ≤ 1 := spAlpha_le_one hα₀1
  have ht_pos : 0 < t := spT_pos hs hα₀
  have he_le : e ≤ t := spE_le_spT hs hα₀ hα₀1
  have h1 : 2 * 10 ^ 9 * t / α ≤ 2 * 10 ^ 9 * t / α ^ 2 := by
    have : 2 * 10 ^ 9 * t / α = (2 * 10 ^ 9 * t * α) / α ^ 2 := by field_simp [hα_pos.ne']
    rw [this]; apply div_le_div_of_nonneg_right _ (sq_nonneg α); nlinarith
  have h2 : 600 * e / α ^ 2 ≤ 600 * t / α ^ 2 := by gcongr
  have h3 : (4 / α) * (2 * 10 ^ 9 * t / α + 600 * e / α ^ 2) ≤
      (8 * 10 ^ 9 + 2400) * t / α ^ 3 := by
    calc (4 / α) * (2 * 10 ^ 9 * t / α + 600 * e / α ^ 2)
        ≤ (4 / α) * (2 * 10 ^ 9 * t / α ^ 2 + 600 * t / α ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (8 * 10 ^ 9 + 2400) * t / α ^ 3 := by field_simp [hα_pos.ne']; ring
  have ht_le_α4 : t * (2 : ℝ) ^ 120 ≤ α ^ 4 := by
    have ha : t * (2 : ℝ) ^ 120 ≤ α ^ 8 := spT_mul_pow_le hs hα₀ hα₀1
    have hb : α ^ 8 ≤ α ^ 4 := by
      have : α ^ 8 = α ^ 4 * α ^ 4 := by ring
      rw [this]
      have h4 : α ^ 4 ≤ 1 := pow_le_one₀ hα_pos.le hα1
      nlinarith [pow_nonneg hα_pos.le 4]
    exact ha.trans hb
  have h4 : (8 * 10 ^ 9 + 2400) * t / α ^ 3 ≤ α := by
    rw [div_le_iff₀ (pow_pos hα_pos 3)]
    have hc : (8 * 10 ^ 9 + 2400 : ℝ) ≤ (2 : ℝ) ^ 120 := by norm_num
    have hmul : (8 * 10 ^ 9 + 2400) * t ≤ t * (2 : ℝ) ^ 120 := by
      rw [mul_comm t]; exact mul_le_mul_of_nonneg_right hc ht_pos.le
    calc (8 * 10 ^ 9 + 2400) * t ≤ t * (2 : ℝ) ^ 120 := hmul
      _ ≤ α ^ 4 := ht_le_α4
      _ = α * α ^ 3 := by ring
  have h5 : α ≤ s ^ 2 / 16 := by
    have hs8 : s ^ 8 ≤ s ^ 2 := by
      have : s ^ 8 = s ^ 2 * s ^ 6 := by ring
      rw [this]
      have h6 : s ^ 6 ≤ 1 := pow_le_one₀ hs.le hs1.le
      nlinarith [sq_nonneg s]
    calc α ≤ s ^ 8 / 8 ^ 4 := spAlpha_le_s8
      _ ≤ s ^ 2 / 8 ^ 4 := div_le_div_of_nonneg_right hs8 (by norm_num)
      _ ≤ s ^ 2 / 16 := by linarith [sq_nonneg s]
  exact h3.trans (h4.trans h5)

private lemma approx_rect_sample {p n K : ℕ} [Fact p.Prime] (_hK : 2 ≤ K)
    (phi c c' : 𝔽 p n × 𝔽 p n → ℂ) (g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ)
    (hphi : ∀ z, ‖phi z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1)
    (hc'_bd : ∀ z, ‖c' z‖ ≤ 1) (hc'_step : IsStep K c')
    (hg_bd : ∀ h z, ‖g h z‖ ≤ 1) (hg_step : ∀ h, IsStep K (g h))
    {e : ℝ} (he : 0 < e)
    (hc'_err : l2Norm (fun z => c z - c' z) ≤ e)
    (hg_err : Real.sqrt (avgR (fun h =>
      l2Sq (fun z => phi z * star (phi (Tshift h z)) - g h z))) ≤ e) :
    let G := 𝔽 p n
    let Q := max 1 (Nat.ceil (e⁻¹ ^ 2))
    let S := K ^ (2 * Q)
    let A : (G × G) × (G × G) → ℂ := fun w =>
      rectProd phi w.1.1 w.1.2 w.2.1 w.2.2 *
        star (diagAvgRect (fun w' => rectProd (fun z => c z * phi z) w'.1.1 w'.1.2 w'.2.1 w'.2.2) w)
    ∃ (A' : (G × G) × (G × G) → ℂ) (pA pB : G → Fin S)
      (tbl : Fin S → Fin S → Fin S → Fin S → ℂ),
      (∀ w, ‖A' w‖ ≤ 1) ∧
      (∀ a₀ a₁ b₀ b₁, A' ((a₀, a₁), (b₀, b₁)) = tbl (pA a₀) (pA a₁) (pB b₀) (pB b₁)) ∧
      l2Norm (fun w => A w - A' w) ≤ 9 * e := by
  intro G Q S A
  let rho : G → G × G → ℂ := fun h z => phi z * star (phi (Tshift h z))
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_ge : e⁻¹ ^ 2 ≤ (Q : ℝ) :=
    (Nat.le_ceil (e⁻¹ ^ 2)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let Bex : G → (G × G) × (G × G) → ℂ := fun h w =>
    rectProd (fun z => rho h z * star (c (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2
  let Bap : G → (G × G) × (G × G) → ℂ := fun h w =>
    rectProd (fun z => g h z * star (c' (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2
  have hA_eq : ∀ w, A w = avg (fun h : G => Bex h w) := fun w => by
    dsimp only [A, Bex, diagAvgRect]
    rw [avg_conj, ← avg_mul_left]
    refine congrArg avg (funext fun h => ?_)
    unfold rectProd rectShift rho Tshift
    simp only [star_mul', star_star]
    ring
  have hrho_norm : ∀ h z, ‖rho h z‖ = 1 := fun h z => by
    dsimp only [rho]; rw [norm_mul, norm_star, hphi, hphi, mul_one]
  have hBap_bd : ∀ h w, ‖Bap h w‖ ≤ 1 := fun h w => by
    dsimp only [Bap, rectProd]
    have hb : ∀ z, ‖g h z * star (c' (Tshift h z))‖ ≤ 1 := fun z => by
      rw [norm_mul, norm_star]; exact mul_le_one₀ (hg_bd h z) (norm_nonneg _) (hc'_bd _)
    rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hb _) (norm_nonneg _) (hb _))
      (norm_nonneg _) (hb _)) (norm_nonneg _) (hb _)

  have h8e : l2Norm (fun w => A w - avg (fun h : G => Bap h w)) ≤ 8 * e := by
    have hdiff : (fun w => A w - avg (fun h : G => Bap h w)) =
        (fun w => avg (fun h : G => Bex h w - Bap h w)) := by
      ext w; rw [hA_eq w, avg_sub]
    rw [hdiff]
    have havg := l2Norm_avg_le (fun w h => Bex h w - Bap h w)
    have hprod_eq : Real.sqrt (avgR (fun h : G => l2Sq (fun w => Bex h w - Bap h w))) =
        l2Norm (fun p : G × ((G × G) × (G × G)) => Bex p.1 p.2 - Bap p.1 p.2) := by
      unfold l2Norm l2Sq; rw [avgR_prod]
    rw [hprod_eq] at havg
    let corner : Fin 4 → (G × G) × (G × G) → G × G
      | ⟨0, _⟩ => fun w => (w.1.1, w.2.1)
      | ⟨1, _⟩ => fun w => (w.1.1, w.2.2)
      | ⟨2, _⟩ => fun w => (w.1.2, w.2.1)
      | ⟨3, _⟩ => fun w => (w.1.2, w.2.2)
    have htele : ∀ p : G × ((G × G) × (G × G)),
        ‖Bex p.1 p.2 - Bap p.1 p.2‖ ≤
          ∑ j : Fin 4, (‖rho p.1 (corner j p.2) - g p.1 (corner j p.2)‖ +
            ‖c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))‖) := fun ⟨h, w⟩ => by
      let x : Fin 8 → ℂ
        | ⟨0, _⟩ => rho h (w.1.1, w.2.1)
        | ⟨1, _⟩ => star (c (Tshift h (w.1.1, w.2.1)))
        | ⟨2, _⟩ => star (rho h (w.1.1, w.2.2))
        | ⟨3, _⟩ => c (Tshift h (w.1.1, w.2.2))
        | ⟨4, _⟩ => star (rho h (w.1.2, w.2.1))
        | ⟨5, _⟩ => c (Tshift h (w.1.2, w.2.1))
        | ⟨6, _⟩ => rho h (w.1.2, w.2.2)
        | ⟨7, _⟩ => star (c (Tshift h (w.1.2, w.2.2)))
      let y : Fin 8 → ℂ
        | ⟨0, _⟩ => g h (w.1.1, w.2.1)
        | ⟨1, _⟩ => star (c' (Tshift h (w.1.1, w.2.1)))
        | ⟨2, _⟩ => star (g h (w.1.1, w.2.2))
        | ⟨3, _⟩ => c' (Tshift h (w.1.1, w.2.2))
        | ⟨4, _⟩ => star (g h (w.1.2, w.2.1))
        | ⟨5, _⟩ => c' (Tshift h (w.1.2, w.2.1))
        | ⟨6, _⟩ => g h (w.1.2, w.2.2)
        | ⟨7, _⟩ => star (c' (Tshift h (w.1.2, w.2.2)))
      have hx_prod : (∏ i : Fin 8, x i) = Bex h w := by
        rw [Fin.prod_univ_eight]
        dsimp only [x, Bex, rectProd]
        simp only [star_mul', star_star]; ring
      have hy_prod : (∏ i : Fin 8, y i) = Bap h w := by
        rw [Fin.prod_univ_eight]
        dsimp only [y, Bap, rectProd]
        simp only [star_mul', star_star]; ring
      have hxb : ∀ i : Fin 8, ‖x i‖ ≤ 1 := fun i => by
        fin_cases i <;> simp [x, hrho_norm, hc]
      have hyb : ∀ i : Fin 8, ‖y i‖ ≤ 1 := fun i => by
        fin_cases i <;> simp [y, hg_bd, hc'_bd]
      have hbd := norm_fin_prod_sub_le x y hxb hyb
      rw [hx_prod, hy_prod, Fin.sum_univ_eight] at hbd
      rw [Fin.sum_univ_four]
      dsimp only [x, y, corner] at hbd ⊢
      have hst : ∀ u v : ℂ, ‖star u - star v‖ = ‖u - v‖ := fun u v => by
        rw [← star_sub, norm_star]
      simp only [hst] at hbd
      linarith
    have hmarg_z : ∀ (j : Fin 4) (F : G × G → ℝ),
        avgR (fun w : (G × G) × (G × G) => F (corner j w)) = avgR F := fun j F => by
      fin_cases j <;> dsimp only [corner] <;> rw [avgR_prod] <;> simp_rw [avgR_prod, avgR_const]
    have hrho_term : ∀ j : Fin 4,
        l2Norm (fun p : G × ((G × G) × (G × G)) =>
          rho p.1 (corner j p.2) - g p.1 (corner j p.2)) ≤ e := fun j => by
      unfold l2Norm l2Sq
      rw [avgR_prod]
      have heq : (fun h : G => avgR (fun w : (G × G) × (G × G) =>
            ‖rho h (corner j w) - g h (corner j w)‖ ^ 2)) =
          (fun h : G => l2Sq (fun z => rho h z - g h z)) := by
        ext h; exact hmarg_z j (fun z => ‖rho h z - g h z‖ ^ 2)
      rw [heq]; exact hg_err
    have hc_term : ∀ j : Fin 4,
        l2Norm (fun p : G × ((G × G) × (G × G)) =>
          c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))) ≤ e := fun j => by
      unfold l2Norm l2Sq
      rw [avgR_prod]
      have heq : (fun h : G => avgR (fun w : (G × G) × (G × G) =>
            ‖c (Tshift h (corner j w)) - c' (Tshift h (corner j w))‖ ^ 2)) =
          (fun _ : G => l2Sq (fun z => c z - c' z)) := by
        ext h
        rw [hmarg_z j (fun z => ‖c (Tshift h z) - c' (Tshift h z)‖ ^ 2)]
        let eT : (G × G) ≃ (G × G) :=
          { toFun := Tshift h
            invFun := Tshift (-h)
            left_inv := fun z => by apply Prod.ext <;> dsimp [Tshift] <;> abel
            right_inv := fun z => by apply Prod.ext <;> dsimp [Tshift] <;> abel }
        exact avgR_equiv eT (fun z => ‖c z - c' z‖ ^ 2)
      rw [heq, avgR_const]; exact hc'_err
    let Gsum : G × ((G × G) × (G × G)) → ℂ := fun p =>
      ∑ j : Fin 4, (Complex.ofReal ‖rho p.1 (corner j p.2) - g p.1 (corner j p.2)‖ +
        Complex.ofReal ‖c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))‖)
    have hpt_le : ∀ p, ‖Bex p.1 p.2 - Bap p.1 p.2‖ ≤ ‖Gsum p‖ := fun p => by
      have hre : Gsum p = Complex.ofReal (∑ j : Fin 4,
          (‖rho p.1 (corner j p.2) - g p.1 (corner j p.2)‖ +
           ‖c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))‖)) := by
        dsimp only [Gsum]; push_cast; rfl
      rw [hre, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact htele p
    have hGsum_le : l2Norm Gsum ≤ 8 * e := by
      have h1 := l2Norm_fin_sum_le (fun j : Fin 4 => fun p : G × ((G × G) × (G × G)) =>
        Complex.ofReal ‖rho p.1 (corner j p.2) - g p.1 (corner j p.2)‖ +
        Complex.ofReal ‖c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))‖)
      have h2 : ∀ j : Fin 4,
          l2Norm (fun p : G × ((G × G) × (G × G)) =>
            Complex.ofReal ‖rho p.1 (corner j p.2) - g p.1 (corner j p.2)‖ +
            Complex.ofReal ‖c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))‖) ≤ 2 * e :=
        fun j => by
          have ha := l2Norm_add_le
            (fun p : G × ((G × G) × (G × G)) => Complex.ofReal ‖rho p.1 (corner j p.2) - g p.1 (corner j p.2)‖)
            (fun p : G × ((G × G) × (G × G)) => Complex.ofReal ‖c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))‖)
          have hn1 : l2Norm (fun p : G × ((G × G) × (G × G)) =>
              Complex.ofReal ‖rho p.1 (corner j p.2) - g p.1 (corner j p.2)‖) =
              l2Norm (fun p : G × ((G × G) × (G × G)) => rho p.1 (corner j p.2) - g p.1 (corner j p.2)) := by
            unfold l2Norm l2Sq; congr 1; congr 1; ext p; simp
          have hn2 : l2Norm (fun p : G × ((G × G) × (G × G)) =>
              Complex.ofReal ‖c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))‖) =
              l2Norm (fun p : G × ((G × G) × (G × G)) =>
                c (Tshift p.1 (corner j p.2)) - c' (Tshift p.1 (corner j p.2))) := by
            unfold l2Norm l2Sq; congr 1; congr 1; ext p; simp
          linarith [hrho_term j, hc_term j]
      calc l2Norm Gsum ≤ ∑ j : Fin 4, _ := h1
        _ ≤ ∑ _j : Fin 4, (2 * e) := Finset.sum_le_sum fun j _ => h2 j
        _ = 8 * e := by simp; ring
    exact havg.trans ((l2Norm_mono hpt_le).trans hGsum_le)

  let μ : (G × G) × (G × G) → ℝ := fun _ => (Fintype.card ((G × G) × (G × G)) : ℝ)⁻¹
  have hμ : ∀ w, 0 ≤ μ w := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hBap_var : avgR (fun h : G => ∑ w, μ w * ‖Bap h w‖ ^ 2) ≤ 1 := by
    refine avgR_le_const fun h => ?_
    have heq : ∑ w, μ w * ‖Bap h w‖ ^ 2 = avgR (fun w => ‖Bap h w‖ ^ 2) := by
      unfold avgR; rw [Finset.mul_sum]
    rw [heq]
    exact avgR_le_const fun w => by nlinarith [hBap_bd h w, norm_nonneg (Bap h w)]
  obtain ⟨hs, hhs⟩ := sample_hilbert_avg μ hμ Bap hBap_var hQ1
  let A' : (G × G) × (G × G) → ℂ := fun w =>
    Complex.ofReal ((Q : ℝ)⁻¹) * ∑ q : Fin Q, Bap (hs q) w
  have hA'_bd : ∀ w, ‖A' w‖ ≤ 1 := fun w => by
    dsimp only [A']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le)]
    calc (Q : ℝ)⁻¹ * ‖∑ q : Fin Q, Bap (hs q) w‖
        ≤ (Q : ℝ)⁻¹ * ∑ q : Fin Q, ‖Bap (hs q) w‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hQ_pos.le)
      _ ≤ (Q : ℝ)⁻¹ * ∑ _q : Fin Q, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hBap_bd _ _) (inv_nonneg.mpr hQ_pos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hQ_pos.ne']
  have hA'_samp : l2Norm (fun w => avg (fun h : G => Bap h w) - A' w) ≤ e := by
    have hsq : l2Sq (fun w => avg (fun h : G => Bap h w) - A' w) ≤ e ^ 2 := by
      have heq : l2Sq (fun w => avg (fun h : G => Bap h w) - A' w) =
          ∑ w, μ w * ‖A' w - avg (fun h : G => Bap h w)‖ ^ 2 := by
        unfold l2Sq avgR; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp only [μ]; rw [norm_sub_rev]
      rw [heq]
      calc _ ≤ 1 / (Q : ℝ) := hhs
        _ ≤ e ^ 2 := by
            rw [div_le_iff₀ hQ_pos]
            have h1 := (mul_le_mul_of_nonneg_left hQ_ge (sq_nonneg e))
            rw [← mul_pow, mul_inv_cancel₀ he.ne', one_pow] at h1
            linarith
    calc l2Norm (fun w => avg (fun h : G => Bap h w) - A' w)
        = Real.sqrt (l2Sq _) := rfl
      _ ≤ Real.sqrt (e ^ 2) := Real.sqrt_le_sqrt hsq
      _ = e := Real.sqrt_sq he.le

  have hstep_pair : ∀ q : Fin Q, IsStep (K * K) (fun z : G × G => g (hs q) z * star (c' (Tshift (hs q) z))) :=
    fun q => isStep_comp (fun p : ℂ × ℂ => p.1 * star p.2)
      (isStep_pair (hg_step (hs q)) (isStep_translate (hs q) hc'_step))
  have hstep_all : IsStep ((K * K) ^ Q) (fun z : G × G => fun q : Fin Q => g (hs q) z * star (c' (Tshift (hs q) z))) :=
    isStep_pi hstep_pair
  have hS_eq : (K * K) ^ Q = S := by dsimp only [S]; rw [← sq, ← pow_mul]
  rw [hS_eq] at hstep_all
  obtain ⟨pA, pB, tblE, htblE⟩ := hstep_all
  refine ⟨A', pA, pB, fun i₀ i₁ j₀ j₁ =>
      Complex.ofReal ((Q : ℝ)⁻¹) * ∑ q : Fin Q,
        tblE i₀ j₀ q * star (tblE i₀ j₁ q) * star (tblE i₁ j₀ q) * tblE i₁ j₁ q,
    hA'_bd, fun a₀ a₁ b₀ b₁ => ?_, ?_⟩
  · dsimp only [A', Bap, rectProd]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    have h00 := congrFun (htblE a₀ b₀) q
    have h01 := congrFun (htblE a₀ b₁) q
    have h10 := congrFun (htblE a₁ b₀) q
    have h11 := congrFun (htblE a₁ b₁) q
    dsimp only at h00 h01 h10 h11
    rw [h00, h01, h10, h11]
  · have htri := l2Norm_sub_trans A (fun w => avg (fun h : G => Bap h w)) A'
    linarith

private lemma scalar_find_L {p n K : ℕ} [Fact p.Prime] (hK : 2 ≤ K)
    (phi c c' : 𝔽 p n × 𝔽 p n → ℂ) (g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ)
    (hphi : ∀ z, ‖phi z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1)
    (hc'_bd : ∀ z, ‖c' z‖ ≤ 1) (hc'_step : IsStep K c')
    (hg_bd : ∀ h z, ‖g h z‖ ≤ 1) (hg_step : ∀ h, IsStep K (g h))
    {e : ℝ} (he_pos : 0 < e)
    (hc'_err : l2Norm (fun z => c z - c' z) ≤ e)
    (hg_err : Real.sqrt (avgR (fun h =>
      l2Sq (fun z => phi z * star (phi (Tshift h z)) - g h z))) ≤ e) :
    let G := 𝔽 p n
    let Q := max 1 (Nat.ceil (e⁻¹ ^ 2))
    let S := K ^ (2 * Q)
    let A : (G × G) × (G × G) → ℂ := fun w =>
      rectProd phi w.1.1 w.1.2 w.2.1 w.2.2 *
        star (diagAvgRect (fun w' => rectProd (fun z => c z * phi z) w'.1.1 w'.1.2 w'.2.1 w'.2.2) w)
    ∃ (H : Submodule (ZMod p) G) (L : (G × G) × (G × G) → ℝ)
      (A' : (G × G) × (G × G) → ℂ) (pA pB : G → Fin S)
      (tblA' : Fin S → Fin S → Fin S → Fin S → ℂ),
      ((Module.finrank (ZMod p) G - Module.finrank (ZMod p) H : ℕ) : ℝ) ≤
        32 * e⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) ∧
      (∀ w, ‖A' w‖ ≤ 1) ∧
      (∀ a₀ a₁ b₀ b₁, A' ((a₀, a₁), (b₀, b₁)) = tblA' (pA a₀) (pA a₁) (pB b₀) (pB b₁)) ∧
      l2Norm (fun w => A w - A' w) ≤ 9 * e ∧
      (∀ w (r : (H × H) × (H × H)),
        L ((w.1.1 + r.1.1.1, w.1.2 + r.1.2.1), (w.2.1 + r.2.1.1, w.2.2 + r.2.2.1)) = L w) ∧
      avgR (fun w => (L w - ‖A w‖ ^ 2) ^ 2) ≤ (19 * e) ^ 2 := by
  intro G Q S A
  have hA_bd : ∀ w, ‖A w‖ ≤ 1 := fun w => by
    dsimp only [A]
    have hXi : ‖rectProd phi w.1.1 w.1.2 w.2.1 w.2.2‖ = 1 := by
      unfold rectProd; simp only [norm_mul, norm_star, hphi, mul_one]
    rw [norm_mul, hXi, one_mul, norm_star]
    unfold diagAvgRect
    refine (norm_avg_le _).trans (avgR_le_const fun h => ?_)
    unfold rectProd; simp only [norm_mul, norm_star, hphi, mul_one]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hc _) (norm_nonneg _) (hc _))
      (norm_nonneg _) (hc _)) (norm_nonneg _) (hc _)
  have hA_shift_norm : ∀ h w, ‖A (rectShift h w)‖ = ‖A w‖ := fun h w => by
    dsimp only [A]
    have hXi1 : ‖rectProd phi (rectShift h w).1.1 (rectShift h w).1.2 (rectShift h w).2.1 (rectShift h w).2.2‖ = 1 := by
      unfold rectProd; simp only [norm_mul, norm_star, hphi, mul_one]
    have hXi2 : ‖rectProd phi w.1.1 w.1.2 w.2.1 w.2.2‖ = 1 := by
      unfold rectProd; simp only [norm_mul, norm_star, hphi, mul_one]
    rw [norm_mul, norm_mul, hXi1, hXi2, one_mul, one_mul, norm_star, norm_star, diagAvgRect_shift]
  obtain ⟨A', pA, pB, tblA', hA'_bd, hA'_tbl, hA'_err⟩ :=
    approx_rect_sample hK phi c c' g hphi hc hc'_bd hc'_step hg_bd hg_step he_pos hc'_err hg_err
  let toVec4 : (G × G) × (G × G) ≃ (Fin 4 → G) :=
    { toFun := fun w => ![w.1.1, w.1.2, w.2.1, w.2.2]
      invFun := fun x => ((x 0, x 1), (x 2, x 3))
      left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  let F4 : (Fin 4 → G) → ℂ := fun x => Complex.ofReal (‖A' (toVec4.symm x)‖ ^ 2)
  have hF4_bd : ∀ x, ‖F4 x‖ ≤ 1 := fun x => by
    dsimp only [F4]; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hA'_bd (toVec4.symm x), norm_nonneg (A' (toVec4.symm x))]
  have hF4_real : ∀ x, (F4 x).im = 0 ∧ 0 ≤ (F4 x).re ∧ (F4 x).re ≤ 1 := fun x => by
    dsimp only [F4]
    refine ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact sq_nonneg _,
      by rw [Complex.ofReal_re]; nlinarith [hA'_bd (toVec4.symm x), norm_nonneg (A' (toVec4.symm x))]⟩
  let P4 : Fin 4 → G → Fin S
    | ⟨0, _⟩ => pA
    | ⟨1, _⟩ => pA
    | ⟨2, _⟩ => pB
    | ⟨3, _⟩ => pB
  have hF4_label : ∃ tbl : (Fin 4 → Fin S) → ℂ, ∀ x, F4 x = tbl (fun i => P4 i (x i)) := by
    refine ⟨fun v => Complex.ofReal (‖tblA' (v 0) (v 1) (v 2) (v 3)‖ ^ 2), fun x => ?_⟩
    dsimp only [F4, toVec4, P4, Equiv.coe_fn_symm_mk]
    exact congrArg (fun z => Complex.ofReal (‖z‖ ^ 2)) (hA'_tbl (x 0) (x 1) (x 2) (x 3))
  have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
  obtain ⟨H, hH_codim, _, hL4_inv, hL4_err, hL4_real⟩ :=
    scalar_fourier (p := p) (k := 4) (K := S) (by norm_num) hS1 F4 hF4_bd P4 hF4_label he_pos
  have hH_codim' : ((Module.finrank (ZMod p) G - Module.finrank (ZMod p) H : ℕ) : ℝ) ≤
      32 * e⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) := by
    have : 2 * ((4 : ℕ) : ℝ) ^ 2 * e⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) =
        32 * e⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) := by norm_num
    linarith
  let L4C : (Fin 4 → G) → ℂ := fun x =>
    avg (fun u : Fin 4 → H => commonShiftAvg F4 (fun i => x i + (u i).1))
  let L : (G × G) × (G × G) → ℝ := fun w => (L4C (toVec4 w)).re
  have hL_inv : ∀ w (r : (H × H) × (H × H)),
      L ((w.1.1 + r.1.1.1, w.1.2 + r.1.2.1), (w.2.1 + r.2.1.1, w.2.2 + r.2.2.1)) = L w := by
    intro w r
    let u : Fin 4 → H := ![r.1.1, r.1.2, r.2.1, r.2.2]
    have hvec : toVec4 ((w.1.1 + r.1.1.1, w.1.2 + r.1.2.1), (w.2.1 + r.2.1.1, w.2.2 + r.2.2.1)) =
        (fun i => toVec4 w i + (u i).1) := by ext i; fin_cases i <;> rfl
    dsimp only [L]
    rw [hvec]
    exact congrArg Complex.re (hL4_inv (toVec4 w) u)
  have hL_err : l2Norm (fun w => Complex.ofReal (L w - ‖A w‖ ^ 2)) ≤ 19 * e := by
    have hL_eq : ∀ w, Complex.ofReal (L w) = L4C (toVec4 w) := fun w => by
      have him : (L4C (toVec4 w)).im = 0 := (hL4_real hF4_real (toVec4 w)).1
      exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
    have hL4_err' : l2Norm (fun w => diagAvgRect (fun w' => Complex.ofReal (‖A' w'‖ ^ 2)) w -
        Complex.ofReal (L w)) ≤ e := by
      have hpull : l2Norm (fun w => diagAvgRect (fun w' => Complex.ofReal (‖A' w'‖ ^ 2)) w -
            Complex.ofReal (L w)) =
          l2Norm (fun x : Fin 4 → G => commonShiftAvg F4 x - L4C x) := by
        unfold l2Norm l2Sq
        rw [← avgR_equiv toVec4 (fun x => ‖commonShiftAvg F4 x - L4C x‖ ^ 2)]
        congr 1; congr 1; ext w
        dsimp only
        rw [hL_eq w]
        congr 2
      rw [hpull]; exact hL4_err
    have hA_inv : ∀ w, Complex.ofReal (‖A w‖ ^ 2) =
        diagAvgRect (fun w' => Complex.ofReal (‖A w'‖ ^ 2)) w := fun w => by
      unfold diagAvgRect
      simp_rw [hA_shift_norm]
      exact (avg_const _).symm
    have hA2_err : l2Norm (fun w => diagAvgRect (fun w' => Complex.ofReal (‖A' w'‖ ^ 2)) w -
        Complex.ofReal (‖A w‖ ^ 2)) ≤ 18 * e := by
      have hdiff : (fun w => diagAvgRect (fun w' => Complex.ofReal (‖A' w'‖ ^ 2)) w -
            Complex.ofReal (‖A w‖ ^ 2)) =
          (fun w => avg (fun h : G => Complex.ofReal (‖A' (rectShift h w)‖ ^ 2 - ‖A (rectShift h w)‖ ^ 2))) := by
        ext w; rw [hA_inv w]; unfold diagAvgRect; rw [← avg_sub]
        refine congrArg avg (funext fun h => by push_cast; rfl)
      rw [hdiff]
      have havg := l2Norm_avg_le (fun w h => Complex.ofReal (‖A' (rectShift h w)‖ ^ 2 - ‖A (rectShift h w)‖ ^ 2))
      have hshift : ∀ h : G,
          l2Sq (fun w => Complex.ofReal (‖A' (rectShift h w)‖ ^ 2 - ‖A (rectShift h w)‖ ^ 2)) =
          l2Sq (fun w => Complex.ofReal (‖A' w‖ ^ 2 - ‖A w‖ ^ 2)) := fun h => by
        let eR : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
          { toFun := rectShift h
            invFun := rectShift (-h)
            left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by
              apply Prod.ext <;> apply Prod.ext <;> dsimp [rectShift] <;> abel
            right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by
              apply Prod.ext <;> apply Prod.ext <;> dsimp [rectShift] <;> abel }
        exact avgR_equiv eR (fun w => ‖Complex.ofReal (‖A' w‖ ^ 2 - ‖A w‖ ^ 2)‖ ^ 2)
      simp_rw [hshift, avgR_const] at havg
      have hpt2 : ∀ w, ‖Complex.ofReal (‖A' w‖ ^ 2 - ‖A w‖ ^ 2)‖ ≤ ‖Complex.ofReal 2 * (A w - A' w)‖ :=
        fun w => by
          rw [Complex.norm_real (‖A' w‖ ^ 2 - ‖A w‖ ^ 2), Real.norm_eq_abs,
              norm_mul (Complex.ofReal 2), Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
          have hfac : ‖A' w‖ ^ 2 - ‖A w‖ ^ 2 = (‖A' w‖ - ‖A w‖) * (‖A' w‖ + ‖A w‖) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          have h1 : |‖A' w‖ - ‖A w‖| ≤ ‖A' w - A w‖ := abs_norm_sub_norm_le _ _
          rw [norm_sub_rev] at h1
          have h2 : ‖A' w‖ + ‖A w‖ ≤ 2 := by linarith [hA'_bd w, hA_bd w]
          calc |‖A' w‖ - ‖A w‖| * (‖A' w‖ + ‖A w‖)
              ≤ ‖A w - A' w‖ * 2 := mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            _ = 2 * ‖A w - A' w‖ := by ring
      have hle2 := (l2Norm_mono hpt2).trans_eq (l2Norm_smul_real (by norm_num) (fun w => A w - A' w))
      calc l2Norm (fun w => avg (fun h => Complex.ofReal (‖A' (rectShift h w)‖ ^ 2 - ‖A (rectShift h w)‖ ^ 2)))
          ≤ l2Norm (fun w => Complex.ofReal (‖A' w‖ ^ 2 - ‖A w‖ ^ 2)) := havg
        _ ≤ 2 * l2Norm (fun w => A w - A' w) := hle2
        _ ≤ 2 * (9 * e) := by linarith
        _ = 18 * e := by ring
    have htri := l2Norm_sub_trans (fun w => Complex.ofReal (L w))
      (fun w => diagAvgRect (fun w' => Complex.ofReal (‖A' w'‖ ^ 2)) w)
      (fun w => Complex.ofReal (‖A w‖ ^ 2))
    have hfun : (fun w => Complex.ofReal (L w - ‖A w‖ ^ 2)) =
        (fun w => Complex.ofReal (L w) - Complex.ofReal (‖A w‖ ^ 2)) := by
      ext w; push_cast; rfl
    have hL4_rev : l2Norm (fun w => Complex.ofReal (L w) -
        diagAvgRect (fun w' => Complex.ofReal (‖A' w'‖ ^ 2)) w) ≤ e := by
      rw [l2Norm_sub_rev]; exact hL4_err'
    rw [hfun]
    linarith
  have hL_sq : avgR (fun w => (L w - ‖A w‖ ^ 2) ^ 2) ≤ (19 * e) ^ 2 := by
    have h := pow_le_pow_left₀ (l2Norm_nonneg _) hL_err 2
    rw [l2Norm_sq] at h
    unfold l2Sq at h
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  exact ⟨H, L, A', pA, pB, tblA', hH_codim', hA'_bd, hA'_tbl, hA'_err, hL_inv, hL_sq⟩

private lemma normPhase_A_delta {G : Type*} [Fintype G] [AddCommGroup G]
    (phi c : G × G → ℂ) (hphi : ∀ z, ‖phi z‖ = 1) (h : G) (w : (G × G) × (G × G)) :
    let Omega : (G × G) × (G × G) → ℂ := fun w' =>
      diagAvgRect (fun u : (G × G) × (G × G) => rectProd (fun z => c z * phi z) u.1.1 u.1.2 u.2.1 u.2.2) w'
    let A : (G × G) × (G × G) → ℂ := fun w' => rectProd phi w'.1.1 w'.1.2 w'.2.1 w'.2.2 * star (Omega w')
    A w ≠ 0 →
    normPhase (A w) * star (normPhase (A (rectShift h w))) =
      rectProd (fun z => phi z * star (phi (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2 := by
  intro Omega A hAw_ne
  have hXi_norm : ∀ u : (G × G) × (G × G), ‖rectProd phi u.1.1 u.1.2 u.2.1 u.2.2‖ = 1 := fun u => by
    unfold rectProd; simp only [norm_mul, norm_star, hphi, mul_one]
  have hA_norm : ∀ u, ‖A u‖ = ‖Omega u‖ := fun u => by
    dsimp only [A]; rw [norm_mul, hXi_norm, one_mul, norm_star]
  have hA_sh : ‖A (rectShift h w)‖ = ‖A w‖ := by
    rw [hA_norm, hA_norm]; dsimp only [Omega]; rw [diagAvgRect_shift]
  have hAsh_ne : A (rectShift h w) ≠ 0 := fun h0 => by
    have : ‖A w‖ = 0 := by rw [← hA_sh, h0, norm_zero]
    exact hAw_ne (norm_eq_zero.mp this)
  have hAprod : A w * star (A (rectShift h w)) =
      Complex.ofReal (‖A w‖ ^ 2) *
        rectProd (fun z => phi z * star (phi (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2 := by
    have hOm_sh : Omega (rectShift h w) = Omega w := diagAvgRect_shift _ h w
    have hOm_sq : star (Omega w) * Omega w = Complex.ofReal (‖A w‖ ^ 2) := by
      rw [hA_norm w, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hXi_prod : rectProd phi w.1.1 w.1.2 w.2.1 w.2.2 *
        star (rectProd phi (rectShift h w).1.1 (rectShift h w).1.2
                           (rectShift h w).2.1 (rectShift h w).2.2) =
        rectProd (fun z => phi z * star (phi (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2 := by
      unfold rectProd rectShift Tshift
      simp only [star_mul', star_star]; ring
    dsimp only [A]
    rw [hOm_sh, star_mul', star_star]
    calc _ = (star (Omega w) * Omega w) *
            (rectProd phi w.1.1 w.1.2 w.2.1 w.2.2 *
              star (rectProd phi (rectShift h w).1.1 (rectShift h w).1.2
                                 (rectShift h w).2.1 (rectShift h w).2.2)) := by ring
      _ = Complex.ofReal (‖A w‖ ^ 2) *
            rectProd (fun z => phi z * star (phi (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2 := by
          rw [hOm_sq, hXi_prod]
  unfold normPhase
  rw [if_neg hAw_ne, if_neg hAsh_ne, hA_sh]
  have hnorm_pos : 0 < ‖A w‖ := norm_pos_iff.mpr hAw_ne
  have hinv : Complex.ofReal (‖A w‖⁻¹) * Complex.ofReal (‖A w‖⁻¹) * Complex.ofReal (‖A w‖ ^ 2) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : ‖A w‖⁻¹ * ‖A w‖⁻¹ * ‖A w‖ ^ 2 = 1 := by field_simp [hnorm_pos.ne']
    rw [this, Complex.ofReal_one]
  calc Complex.ofReal (‖A w‖⁻¹) * A w * star (Complex.ofReal (‖A w‖⁻¹) * A (rectShift h w))
      = Complex.ofReal (‖A w‖⁻¹) * Complex.ofReal (‖A w‖⁻¹) * (A w * star (A (rectShift h w))) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    _ = (Complex.ofReal (‖A w‖⁻¹) * Complex.ofReal (‖A w‖⁻¹) * Complex.ofReal (‖A w‖ ^ 2)) *
          rectProd (fun z => phi z * star (phi (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2 := by
        rw [hAprod]; ring
    _ = rectProd (fun z => phi z * star (phi (Tshift h z))) w.1.1 w.1.2 w.2.1 w.2.2 := by
        rw [hinv, one_mul]

private lemma scalar_choose_cosets {p n K : ℕ} [Fact p.Prime] (hK : 2 ≤ K)
    {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1)
    (phi c c' : 𝔽 p n × 𝔽 p n → ℂ) (g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ) (m' : 𝔽 p n → ℂ)
    (hphi : ∀ z, ‖phi z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1) (hm' : ∀ d, ‖m' d‖ ≤ 1)
    (hbeta : spAlpha s α₀ ≤ betaVal (fun z => c z * m' (z.1 - z.2) * phi z))
    (hc'_bd : ∀ z, ‖c' z‖ ≤ 1) (hc'_step : IsStep K c')
    (hg_bd : ∀ h z, ‖g h z‖ ≤ 1) (hg_step : ∀ h, IsStep K (g h))
    (hc'_err : l2Norm (fun z => c z - c' z) ≤ spE s α₀)
    (hg_err : Real.sqrt (avgR (fun h =>
      l2Sq (fun z => phi z * star (phi (Tshift h z)) - g h z))) ≤ spE s α₀) :
    let G := 𝔽 p n
    let α := spAlpha s α₀
    let t := spT s α₀
    let e := spE s α₀
    let Q := max 1 (Nat.ceil (e⁻¹ ^ 2))
    let S := K ^ (2 * Q)
    let rho : G → G × G → ℂ := fun h z => phi z * star (phi (Tshift h z))
    let Z : G × G → ℝ := fun z' => avgR (fun h : G => ‖g h (Tshift (-h) z') - rho h (Tshift (-h) z')‖ ^ 2)
    ∃ (H : Submodule (ZMod p) G) (a₀ a₁ b₀ b₁ : G)
      (psi psi' : (G × G) × (G × G) → ℂ)
      (pA pB : G → Fin S) (tblPsi' : Fin S → Fin S → Fin S → Fin S → ℂ),
      ((Module.finrank (ZMod p) G - Module.finrank (ZMod p) H : ℕ) : ℝ) ≤
        32 * e⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) ∧
      (∀ w, ‖psi w‖ = 1) ∧
      (∀ w, ‖psi' w‖ = 1) ∧
      (∀ x₀ x₁ y₀ y₁, psi' ((x₀, x₁), (y₀, y₁)) = tblPsi' (pA x₀) (pA x₁) (pB y₀) (pB y₁)) ∧
      α / 2 ≤ avgR (fun r : H × H => ‖m' ((a₀ + r.1.1) - (b₀ + r.2.1))‖ ^ 2) ∧
      l2Norm (fun r : (H × H) × (H × H) =>
        psi ((a₀ + r.1.1.1, a₁ + r.1.2.1), (b₀ + r.2.1.1, b₁ + r.2.2.1)) -
        psi' ((a₀ + r.1.1.1, a₁ + r.1.2.1), (b₀ + r.2.1.1, b₁ + r.2.2.1))) ≤ t ∧
      (∀ h : H, l2Norm (fun r : (H × H) × (H × H) =>
        psi ((a₀ + r.1.1.1, a₁ + r.1.2.1), (b₀ + r.2.1.1, b₁ + r.2.2.1)) *
          star (psi ((a₀ + (r.1.1 + h).1, a₁ + (r.1.2 + h).1),
                     (b₀ + (r.2.1 + h).1, b₁ + (r.2.2 + h).1))) -
        rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)) ≤ t) ∧
      avgR (fun r : H × H => Z (a₀ + r.1.1, b₀ + r.2.1)) ≤ 24 * e / α := by
  intro G α t e Q S rho Z
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have hu_pos : 0 < spU s α₀ := by unfold spU; positivity
  have he_pos : 0 < e := spE_pos hs hα₀
  have ht_pos : 0 < t := spT_pos hs hα₀
  set u := spU s α₀
  let Xi : (G × G) × (G × G) → ℂ := fun w => rectProd phi w.1.1 w.1.2 w.2.1 w.2.2
  let Omega : (G × G) × (G × G) → ℂ := fun w =>
    diagAvgRect (fun w' => rectProd (fun z => c z * phi z) w'.1.1 w'.1.2 w'.2.1 w'.2.2) w
  let A : (G × G) × (G × G) → ℂ := fun w => Xi w * star (Omega w)
  have hXi_norm : ∀ w, ‖Xi w‖ = 1 := fun w => by
    dsimp only [Xi, rectProd]; simp only [norm_mul, norm_star, hphi, mul_one]
  have hOmega_bd : ∀ w, ‖Omega w‖ ≤ 1 := fun w => by
    dsimp only [Omega, diagAvgRect]
    refine (norm_avg_le _).trans (avgR_le_const fun h => ?_)
    unfold rectProd; simp only [norm_mul, norm_star, hphi, mul_one]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hc _) (norm_nonneg _) (hc _))
      (norm_nonneg _) (hc _)) (norm_nonneg _) (hc _)
  have hA_norm : ∀ w, ‖A w‖ = ‖Omega w‖ := fun w => by
    dsimp only [A]; rw [norm_mul, hXi_norm, one_mul, norm_star]
  have hA_bd : ∀ w, ‖A w‖ ≤ 1 := fun w => (hA_norm w).le.trans (hOmega_bd w)
  have hA_shift_norm : ∀ h w, ‖A (rectShift h w)‖ = ‖A w‖ := fun h w => by
    rw [hA_norm, hA_norm]; dsimp only [Omega]; rw [diagAvgRect_shift]
  let w0 : G × G → ℝ := fun z => ‖m' (z.1 - z.2)‖ ^ 2
  have hw0_nn : ∀ z, 0 ≤ w0 z := fun _ => sq_nonneg _
  have hw0_le1 : ∀ z, w0 z ≤ 1 := fun z => by
    dsimp only [w0]; nlinarith [hm' (z.1 - z.2), norm_nonneg (m' (z.1 - z.2))]
  have hbeta_eq : betaVal (fun z => c z * m' (z.1 - z.2) * phi z) =
      avgR (fun w : (G × G) × (G × G) => ‖A w‖ ^ 2 *
        w0 (w.1.1, w.2.1) * w0 (w.1.1, w.2.2) * w0 (w.1.2, w.2.1) * w0 (w.1.2, w.2.2)) := by
    rw [betaVal_eq_l2Sq_diagAvg]
    unfold l2Sq
    congr 1; ext w
    have hpull : diagAvgRect (fun w' =>
          rectProd (fun z => c z * m' (z.1 - z.2) * phi z) w'.1.1 w'.1.2 w'.2.1 w'.2.2) w =
        rectProd (fun z => m' (z.1 - z.2)) w.1.1 w.1.2 w.2.1 w.2.2 * Omega w := by
      dsimp only [Omega]; unfold diagAvgRect
      rw [← avg_mul_left]
      refine congrArg avg (funext fun h => ?_)
      unfold rectProd rectShift
      simp only [add_sub_add_right_eq_sub, star_mul']
      ring
    rw [hpull, norm_mul, mul_pow, ← hA_norm w]
    unfold rectProd w0
    simp only [norm_mul, norm_star, mul_pow]
    ring
  have hinit_mass : α - u ^ 2 ≤
      avgR (fun w : (G × G) × (G × G) => if u ≤ ‖A w‖ then w0 (w.1.1, w.2.1) else 0) := by
    have hpt : ∀ w : (G × G) × (G × G),
        ‖A w‖ ^ 2 * w0 (w.1.1, w.2.1) * w0 (w.1.1, w.2.2) * w0 (w.1.2, w.2.1) * w0 (w.1.2, w.2.2) ≤
        (if u ≤ ‖A w‖ then w0 (w.1.1, w.2.1) else 0) + u ^ 2 := fun w => by
      have hprod : ‖A w‖ ^ 2 * w0 (w.1.1, w.2.1) * w0 (w.1.1, w.2.2) * w0 (w.1.2, w.2.1) * w0 (w.1.2, w.2.2) ≤
          ‖A w‖ ^ 2 * w0 (w.1.1, w.2.1) := by
        have h1 : w0 (w.1.1, w.2.2) * w0 (w.1.2, w.2.1) * w0 (w.1.2, w.2.2) ≤ 1 :=
          mul_le_one₀ (mul_le_one₀ (hw0_le1 _) (hw0_nn _) (hw0_le1 _)) (hw0_nn _) (hw0_le1 _)
        have hnn : 0 ≤ ‖A w‖ ^ 2 * w0 (w.1.1, w.2.1) := mul_nonneg (sq_nonneg _) (hw0_nn _)
        calc _ = (‖A w‖ ^ 2 * w0 (w.1.1, w.2.1)) *
                (w0 (w.1.1, w.2.2) * w0 (w.1.2, w.2.1) * w0 (w.1.2, w.2.2)) := by ring
          _ ≤ (‖A w‖ ^ 2 * w0 (w.1.1, w.2.1)) * 1 := mul_le_mul_of_nonneg_left h1 hnn
          _ = _ := mul_one _
      by_cases huA : u ≤ ‖A w‖
      · rw [if_pos huA]
        have hA2 : ‖A w‖ ^ 2 ≤ 1 := by nlinarith [hA_bd w, norm_nonneg (A w)]
        nlinarith [hw0_nn (w.1.1, w.2.1), sq_nonneg u]
      · rw [if_neg huA, zero_add]
        push Not at huA
        have hA2 : ‖A w‖ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huA.le 2
        nlinarith [hw0_le1 (w.1.1, w.2.1), hw0_nn (w.1.1, w.2.1), sq_nonneg (‖A w‖)]
    have havg := avgR_mono hpt
    rw [avgR_add, avgR_const, ← hbeta_eq] at havg
    linarith
  obtain ⟨H, L, A', pA, pB, tblA', hH_codim', hA'_bd, hA'_tbl, hA'_err, hL_inv, hL_sq⟩ :=
    scalar_find_L hK phi c c' g hphi hc hc'_bd hc'_step hg_bd hg_step he_pos hc'_err hg_err

  let U : Set ((G × G) × (G × G)) := {w | u ^ 2 / 2 ≤ L w}
  have hU_mass : 3 * α / 4 ≤ avgR (fun w => if w ∈ U then w0 (w.1.1, w.2.1) else 0) := by
    have hpt : ∀ w : (G × G) × (G × G),
        (if u ≤ ‖A w‖ then w0 (w.1.1, w.2.1) else 0) ≤
          (if w ∈ U then w0 (w.1.1, w.2.1) else 0) + (2 / u ^ 2) ^ 2 * (L w - ‖A w‖ ^ 2) ^ 2 := fun w => by
      by_cases hU : w ∈ U
      · rw [if_pos hU]
        by_cases huA : u ≤ ‖A w‖
        · rw [if_pos huA]; nlinarith [sq_nonneg ((2 / u ^ 2) * (L w - ‖A w‖ ^ 2))]
        · rw [if_neg huA]; linarith [hw0_nn (w.1.1, w.2.1), mul_nonneg (sq_nonneg (2 / u ^ 2)) (sq_nonneg (L w - ‖A w‖ ^ 2))]
      · rw [if_neg hU, zero_add]
        by_cases huA : u ≤ ‖A w‖
        · rw [if_pos huA]
          have hL_lt : L w < u ^ 2 / 2 := by simpa [U, not_le] using hU
          have hA2 : u ^ 2 ≤ ‖A w‖ ^ 2 := pow_le_pow_left₀ hu_pos.le huA 2
          have hgap : u ^ 2 / 2 ≤ ‖A w‖ ^ 2 - L w := by linarith
          have hsq : (u ^ 2 / 2) ^ 2 ≤ (L w - ‖A w‖ ^ 2) ^ 2 := by
            have : (L w - ‖A w‖ ^ 2) ^ 2 = (‖A w‖ ^ 2 - L w) ^ 2 := by ring
            rw [this]; exact pow_le_pow_left₀ (by positivity) hgap 2
          have h1 : (1 : ℝ) ≤ (2 / u ^ 2) ^ 2 * (L w - ‖A w‖ ^ 2) ^ 2 := by
            calc (1 : ℝ) = (2 / u ^ 2) ^ 2 * (u ^ 2 / 2) ^ 2 := by field_simp [hu_pos.ne']
              _ ≤ (2 / u ^ 2) ^ 2 * (L w - ‖A w‖ ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          exact (hw0_le1 _).trans h1
        · rw [if_neg huA]; positivity
    have havg := avgR_mono hpt
    rw [avgR_add, avgR_mul_left] at havg
    have hcheb : (2 / u ^ 2) ^ 2 * avgR (fun w => (L w - ‖A w‖ ^ 2) ^ 2) ≤ (38 * e / u ^ 2) ^ 2 := by
      calc (2 / u ^ 2) ^ 2 * avgR (fun w => (L w - ‖A w‖ ^ 2) ^ 2)
          ≤ (2 / u ^ 2) ^ 2 * (19 * e) ^ 2 := mul_le_mul_of_nonneg_left hL_sq (sq_nonneg _)
        _ = (38 * e / u ^ 2) ^ 2 := by ring
    have hnum := sp_Umass_num hs hα₀ hα₀1
    linarith
  have hU_err : avgR (fun w => if w ∈ U ∧ ‖A w‖ < u / 2 then (1 : ℝ) else 0) ≤ (76 * e / u ^ 2) ^ 2 := by
    have hpt : ∀ w : (G × G) × (G × G),
        (if w ∈ U ∧ ‖A w‖ < u / 2 then (1 : ℝ) else 0) ≤
          (4 / u ^ 2) ^ 2 * (L w - ‖A w‖ ^ 2) ^ 2 := fun w => by
      split_ifs with h
      · have hL_ge : u ^ 2 / 2 ≤ L w := h.1
        have hA2 : ‖A w‖ ^ 2 < (u / 2) ^ 2 := pow_lt_pow_left₀ h.2 (norm_nonneg _) (by norm_num)
        have hgap : u ^ 2 / 4 ≤ L w - ‖A w‖ ^ 2 := by nlinarith
        have hsq : (u ^ 2 / 4) ^ 2 ≤ (L w - ‖A w‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgap 2
        calc (1 : ℝ) = (4 / u ^ 2) ^ 2 * (u ^ 2 / 4) ^ 2 := by field_simp [hu_pos.ne']
          _ ≤ (4 / u ^ 2) ^ 2 * (L w - ‖A w‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      · positivity
    calc avgR (fun w => if w ∈ U ∧ ‖A w‖ < u / 2 then (1 : ℝ) else 0)
        ≤ avgR (fun w => (4 / u ^ 2) ^ 2 * (L w - ‖A w‖ ^ 2) ^ 2) := avgR_mono hpt
      _ = (4 / u ^ 2) ^ 2 * avgR (fun w => (L w - ‖A w‖ ^ 2) ^ 2) := avgR_mul_left _ _
      _ ≤ (4 / u ^ 2) ^ 2 * (19 * e) ^ 2 := mul_le_mul_of_nonneg_left hL_sq (sq_nonneg _)
      _ = (76 * e / u ^ 2) ^ 2 := by ring

  have hZ_avg : avgR Z ≤ 2 * e := by
    have hZeq : avgR Z = avgR (fun h : G => l2Sq (fun z => rho h z - g h z)) := by
      dsimp only [Z]
      rw [avgR_comm]
      refine congrArg avgR (funext fun h => ?_)
      let eT : (G × G) ≃ (G × G) :=
        { toFun := Tshift (-h)
          invFun := Tshift h
          left_inv := fun z => by apply Prod.ext <;> dsimp [Tshift] <;> abel
          right_inv := fun z => by apply Prod.ext <;> dsimp [Tshift] <;> abel }
      have heq1 := avgR_equiv eT (fun z => ‖g h z - rho h z‖ ^ 2)
      unfold l2Sq
      dsimp only
      exact heq1.trans (congrArg avgR (funext fun z' => by rw [norm_sub_rev]))
    have hsq : avgR (fun h : G => l2Sq (fun z => rho h z - g h z)) ≤ e ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_err 2
      rwa [Real.sq_sqrt (avgR_nonneg fun _ => l2Sq_nonneg _)] at h
    have he2 : e ^ 2 ≤ 2 * e := by nlinarith [spE_le_half hs hα₀ hα₀1]
    linarith

  let shiftR : ((G × G) × (G × G)) → ((H × H) × (H × H)) → ((G × G) × (G × G)) :=
    fun c r => ((c.1.1 + r.1.1.1, c.1.2 + r.1.2.1), (c.2.1 + r.2.1.1, c.2.2 + r.2.2.1))
  let hshift_eqv : ((H × H) × (H × H)) → Equiv.Perm ((G × G) × (G × G)) := fun r =>
    { toFun := fun c => shiftR c r
      invFun := fun c => ((c.1.1 - r.1.1.1, c.1.2 - r.1.2.1), (c.2.1 - r.2.1.1, c.2.2 - r.2.2.1))
      left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by simp [shiftR]
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by simp [shiftR] }
  let W_c : ((G × G) × (G × G)) → ℝ := fun c =>
    avgR (fun r : (H × H) × (H × H) => w0 ((shiftR c r).1.1, (shiftR c r).2.1))
  let E_c : ((G × G) × (G × G)) → ℝ := fun c =>
    avgR (fun r : (H × H) × (H × H) =>
      (if ‖A (shiftR c r)‖ < u / 2 then (1 : ℝ) else 0) + ‖A (shiftR c r) - A' (shiftR c r)‖ ^ 2)
  let Z_c : ((G × G) × (G × G)) → ℝ := fun c =>
    avgR (fun r : (H × H) × (H × H) => Z ((shiftR c r).1.1, (shiftR c r).2.1))
  have hU_shift : ∀ c r, shiftR c r ∈ U ↔ c ∈ U := fun c r => by
    show u ^ 2 / 2 ≤ L (shiftR c r) ↔ u ^ 2 / 2 ≤ L c
    rw [hL_inv c r]
  let good : ((G × G) × (G × G)) → Prop := fun c => c ∈ U ∧ α / 2 ≤ W_c c
  have hgood_mass : α / 4 ≤ avgR (fun c => if good c then (1 : ℝ) else 0) := by
    have hUW : avgR (fun c => if c ∈ U then W_c c else 0) =
        avgR (fun w => if w ∈ U then w0 (w.1.1, w.2.1) else 0) := by
      have hpush : (fun c => if c ∈ U then W_c c else 0) =
          (fun c => avgR (fun r : (H × H) × (H × H) =>
            if shiftR c r ∈ U then w0 ((shiftR c r).1.1, (shiftR c r).2.1) else 0)) := by
        ext c
        by_cases hU : c ∈ U
        · rw [if_pos hU]; dsimp only [W_c]; congr 1; ext r; rw [if_pos ((hU_shift c r).mpr hU)]
        · rw [if_neg hU]
          have h0 : ∀ r, ¬ shiftR c r ∈ U := fun r hr => hU ((hU_shift c r).mp hr)
          simp_rw [if_neg (h0 _)]; rw [avgR_const]
      rw [hpush, avgR_comm]
      have hinner : ∀ r : (H × H) × (H × H),
          avgR (fun c => if shiftR c r ∈ U then w0 ((shiftR c r).1.1, (shiftR c r).2.1) else 0) =
          avgR (fun w => if w ∈ U then w0 (w.1.1, w.2.1) else 0) := fun r =>
        avgR_equiv (hshift_eqv r) (fun w => if w ∈ U then w0 (w.1.1, w.2.1) else 0)
      simp_rw [hinner]; rw [avgR_const]
    have hpt : ∀ c, (if c ∈ U then W_c c else 0) ≤ (if good c then (1 : ℝ) else 0) + α / 2 := fun c => by
      have hWc1 : W_c c ≤ 1 := avgR_le_const fun r => hw0_le1 _
      by_cases hU : c ∈ U
      · rw [if_pos hU]
        by_cases hW : α / 2 ≤ W_c c
        · rw [if_pos ⟨hU, hW⟩]; linarith
        · rw [if_neg (fun h => hW h.2)]; push Not at hW; linarith
      · rw [if_neg hU, if_neg (fun h => hU h.1)]; linarith
    have havg := avgR_mono hpt
    rw [hUW, avgR_add, avgR_const] at havg
    linarith
  have hgood_E : avgR (fun c => if good c then E_c c else 0) ≤ (76 * e / u ^ 2) ^ 2 + 81 * e ^ 2 := by
    have hle1 : avgR (fun c => if good c then E_c c else 0) ≤ avgR (fun c => if c ∈ U then E_c c else 0) :=
      avgR_mono fun c => by
        by_cases hg : good c
        · rw [if_pos hg, if_pos hg.1]
        · rw [if_neg hg]; split_ifs
          · exact avgR_nonneg fun r => add_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
          · exact le_rfl
    have hUE : avgR (fun c => if c ∈ U then E_c c else 0) =
        avgR (fun w => if w ∈ U ∧ ‖A w‖ < u / 2 then (1 : ℝ) else 0) +
        avgR (fun w => if w ∈ U then ‖A w - A' w‖ ^ 2 else 0) := by
      have hpush : (fun c => if c ∈ U then E_c c else 0) =
          (fun c => avgR (fun r : (H × H) × (H × H) =>
            (if shiftR c r ∈ U ∧ ‖A (shiftR c r)‖ < u / 2 then (1 : ℝ) else 0) +
            (if shiftR c r ∈ U then ‖A (shiftR c r) - A' (shiftR c r)‖ ^ 2 else 0))) := by
        ext c
        by_cases hU : c ∈ U
        · rw [if_pos hU]; dsimp only [E_c]; congr 1; ext r
          simp [(hU_shift c r).mpr hU]
        · rw [if_neg hU]
          have h0 : ∀ r, ¬ shiftR c r ∈ U := fun r hr => hU ((hU_shift c r).mp hr)
          have hzero : (fun r : (H × H) × (H × H) =>
              (if shiftR c r ∈ U ∧ ‖A (shiftR c r)‖ < u / 2 then (1 : ℝ) else 0) +
              (if shiftR c r ∈ U then ‖A (shiftR c r) - A' (shiftR c r)‖ ^ 2 else 0)) = fun _ => 0 := by
            ext r; simp [h0 r]
          rw [hzero, avgR_const]
      rw [hpush, avgR_comm]
      have hinner : ∀ r : (H × H) × (H × H),
          avgR (fun c =>
            (if shiftR c r ∈ U ∧ ‖A (shiftR c r)‖ < u / 2 then (1 : ℝ) else 0) +
            (if shiftR c r ∈ U then ‖A (shiftR c r) - A' (shiftR c r)‖ ^ 2 else 0)) =
          avgR (fun w => (if w ∈ U ∧ ‖A w‖ < u / 2 then (1 : ℝ) else 0) +
            (if w ∈ U then ‖A w - A' w‖ ^ 2 else 0)) := fun r =>
        avgR_equiv (hshift_eqv r)
          (fun w => (if w ∈ U ∧ ‖A w‖ < u / 2 then (1 : ℝ) else 0) +
            (if w ∈ U then ‖A w - A' w‖ ^ 2 else 0))
      simp_rw [hinner]; rw [avgR_const, avgR_add]
    have hA'_sq : avgR (fun w => if w ∈ U then ‖A w - A' w‖ ^ 2 else 0) ≤ 81 * e ^ 2 := by
      have hle : avgR (fun w => if w ∈ U then ‖A w - A' w‖ ^ 2 else 0) ≤ l2Sq (fun w => A w - A' w) :=
        avgR_mono fun w => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hA'_err 2
      rw [l2Norm_sq] at hsq
      linarith [show (9 * e) ^ 2 = 81 * e ^ 2 by ring]
    linarith
  have hgood_Z : avgR (fun c => if good c then Z_c c else 0) ≤ 2 * e := by
    have hZ_nn : ∀ z', 0 ≤ Z z' := fun z' => avgR_nonneg fun _ => sq_nonneg _
    have hle1 : avgR (fun c => if good c then Z_c c else 0) ≤ avgR Z_c :=
      avgR_mono fun c => by split_ifs <;> [exact le_rfl; exact avgR_nonneg fun _ => hZ_nn _]
    have hZeq : avgR Z_c = avgR Z := by
      dsimp only [Z_c]
      rw [avgR_comm]
      have hinner : ∀ r : (H × H) × (H × H),
          avgR (fun c => Z ((shiftR c r).1.1, (shiftR c r).2.1)) = avgR Z := fun r => by
        have h1 : avgR (fun c => Z ((shiftR c r).1.1, (shiftR c r).2.1)) =
            avgR (fun w : (G × G) × (G × G) => Z (w.1.1, w.2.1)) :=
          avgR_equiv (hshift_eqv r) (fun w => Z (w.1.1, w.2.1))
        rw [h1, avgR_prod]; simp_rw [avgR_prod, avgR_const]
      simp_rw [hinner]; rw [avgR_const]
    linarith
  obtain ⟨c_star, hc_good, hc_E, hc_Z⟩ := double_markov_avgR good E_c Z_c
    (fun c => avgR_nonneg fun _ => add_nonneg (by split_ifs <;> norm_num) (sq_nonneg _))
    (fun c => avgR_nonneg fun _ => avgR_nonneg fun _ => sq_nonneg _)
    (by positivity : 0 < α / 4)
    (by positivity : 0 < (76 * e / u ^ 2) ^ 2 + 81 * e ^ 2)
    (by positivity : 0 < 2 * e)
    hgood_mass hgood_E hgood_Z

  let psi : (G × G) × (G × G) → ℂ := fun w => normPhase (A w)
  let psi' : (G × G) × (G × G) → ℂ := fun w => normPhase (A' w)
  let E0 : ℝ := 12 * α⁻¹ * ((76 * e / u ^ 2) ^ 2 + 81 * e ^ 2)
  have hc_E' : E_c c_star ≤ E0 := by
    have heq : 3 * ((76 * e / u ^ 2) ^ 2 + 81 * e ^ 2) / (α / 4) = E0 := by
      dsimp only [E0]; field_simp [hα_pos.ne']; ring
    rwa [heq] at hc_E
  have hc_Z' : Z_c c_star ≤ 24 * e / α := by
    have heq : 3 * (2 * e) / (α / 4) = 24 * e / α := by field_simp [hα_pos.ne']; ring
    rwa [heq] at hc_Z
  have hmarg_H : ∀ (F : H × H → ℝ),
      avgR (fun r : (H × H) × (H × H) => F (r.1.1, r.2.1)) = avgR F := fun F => by
    rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
  have hE0_nn : 0 ≤ E0 := by dsimp only [E0]; positivity
  have hpsi_num := sp_psierr_num hs hα₀ hα₀1
  have hind_le : avgR (fun r : (H × H) × (H × H) =>
      if ‖A (shiftR c_star r)‖ < u / 2 then (1 : ℝ) else 0) ≤ E0 := by
    calc avgR (fun r : (H × H) × (H × H) => if ‖A (shiftR c_star r)‖ < u / 2 then (1 : ℝ) else 0)
        ≤ E_c c_star := avgR_mono fun r => by linarith [sq_nonneg ‖A (shiftR c_star r) - A' (shiftR c_star r)‖]
      _ ≤ E0 := hc_E'
  have hdiff_le : avgR (fun r : (H × H) × (H × H) =>
      ‖A (shiftR c_star r) - A' (shiftR c_star r)‖ ^ 2) ≤ E0 := by
    calc avgR (fun r : (H × H) × (H × H) => ‖A (shiftR c_star r) - A' (shiftR c_star r)‖ ^ 2)
        ≤ E_c c_star := avgR_mono fun r => by
          have : 0 ≤ (if ‖A (shiftR c_star r)‖ < u / 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
      _ ≤ E0 := hc_E'
  refine ⟨H, c_star.1.1, c_star.1.2, c_star.2.1, c_star.2.2, psi, psi', pA, pB,
    fun i₀ i₁ j₀ j₁ => normPhase (tblA' i₀ i₁ j₀ j₁),
    hH_codim', fun w => norm_normPhase _, fun w => norm_normPhase _,
    fun x₀ x₁ y₀ y₁ => by dsimp only [psi']; rw [hA'_tbl], ?_, ?_, ?_, ?_⟩
  · have := hc_good.2
    rwa [show W_c c_star = avgR (fun r : H × H => ‖m' ((c_star.1.1 + r.1.1) - (c_star.2.1 + r.2.1))‖ ^ 2)
      from hmarg_H (fun r => w0 (c_star.1.1 + r.1.1, c_star.2.1 + r.2.1))] at this
  ·
    let f1 : (H × H) × (H × H) → ℂ := fun r =>
      Complex.ofReal (if ‖A (shiftR c_star r)‖ < u / 2 then (2 : ℝ) else 0)
    let f2 : (H × H) × (H × H) → ℂ := fun r =>
      Complex.ofReal ((4 / u) * ‖A (shiftR c_star r) - A' (shiftR c_star r)‖)
    have hpt : ∀ r : (H × H) × (H × H),
        ‖psi (shiftR c_star r) - psi' (shiftR c_star r)‖ ≤ ‖f1 r + f2 r‖ := fun r => by
      have htri_real : ‖psi (shiftR c_star r) - psi' (shiftR c_star r)‖ ≤
          (if ‖A (shiftR c_star r)‖ < u / 2 then (2 : ℝ) else 0) +
          (4 / u) * ‖A (shiftR c_star r) - A' (shiftR c_star r)‖ := by
        by_cases hlt : ‖A (shiftR c_star r)‖ < u / 2
        · rw [if_pos hlt]
          have h2 : ‖psi (shiftR c_star r) - psi' (shiftR c_star r)‖ ≤ 2 := by
            calc ‖psi (shiftR c_star r) - psi' (shiftR c_star r)‖
                ≤ ‖psi (shiftR c_star r)‖ + ‖psi' (shiftR c_star r)‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_normPhase, norm_normPhase]; norm_num
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 / u)
            (norm_nonneg (A (shiftR c_star r) - A' (shiftR c_star r)))]
        · rw [if_neg hlt, zero_add]
          push Not at hlt
          have hbd := norm_normPhase_sub_le_of_le (y := A' (shiftR c_star r)) (by positivity : 0 < u / 2) hlt
          rwa [show (2 : ℝ) / (u / 2) = 4 / u by field_simp [hu_pos.ne']; ring] at hbd
      have hnn : 0 ≤ (if ‖A (shiftR c_star r)‖ < u / 2 then (2 : ℝ) else 0) +
          (4 / u) * ‖A (shiftR c_star r) - A' (shiftR c_star r)‖ :=
        add_nonneg (by split_ifs <;> norm_num)
          (mul_nonneg (by positivity) (norm_nonneg _))
      have hsum : f1 r + f2 r = Complex.ofReal ((if ‖A (shiftR c_star r)‖ < u / 2 then (2 : ℝ) else 0) +
          (4 / u) * ‖A (shiftR c_star r) - A' (shiftR c_star r)‖) := by
        dsimp only [f1, f2]; push_cast; rfl
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact htri_real
    have hf1 : l2Norm f1 ≤ 2 * Real.sqrt E0 := by
      have hsq : l2Sq f1 ≤ 4 * E0 := by
        have heq : l2Sq f1 = 4 * avgR (fun r => if ‖A (shiftR c_star r)‖ < u / 2 then (1 : ℝ) else 0) := by
          unfold l2Sq; rw [← avgR_mul_left]; congr 1; ext r
          dsimp only [f1]; split_ifs <;> norm_num
        rw [heq]; exact mul_le_mul_of_nonneg_left hind_le (by norm_num)
      calc l2Norm f1 = Real.sqrt (l2Sq f1) := rfl
        _ ≤ Real.sqrt (4 * E0) := Real.sqrt_le_sqrt hsq
        _ = 2 * Real.sqrt E0 := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hf2 : l2Norm f2 ≤ (4 / u) * Real.sqrt E0 := by
      have hsq : l2Sq f2 ≤ (4 / u) ^ 2 * E0 := by
        have heq : l2Sq f2 = (4 / u) ^ 2 * avgR (fun r => ‖A (shiftR c_star r) - A' (shiftR c_star r)‖ ^ 2) := by
          unfold l2Sq; rw [← avgR_mul_left]; congr 1; ext r
          dsimp only [f2]
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow]
        rw [heq]; exact mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg _)
      calc l2Norm f2 = Real.sqrt (l2Sq f2) := rfl
        _ ≤ Real.sqrt ((4 / u) ^ 2 * E0) := Real.sqrt_le_sqrt hsq
        _ = (4 / u) * Real.sqrt E0 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have htri := (l2Norm_mono hpt).trans (l2Norm_add_le f1 f2)
    have hcomb : 2 * Real.sqrt E0 + (4 / u) * Real.sqrt E0 = (2 + 4 / u) * Real.sqrt E0 := by ring
    linarith
  ·
    intro h
    have hsq : l2Sq (fun r : (H × H) × (H × H) =>
        psi ((c_star.1.1 + r.1.1.1, c_star.1.2 + r.1.2.1), (c_star.2.1 + r.2.1.1, c_star.2.2 + r.2.2.1)) *
          star (psi ((c_star.1.1 + (r.1.1 + h).1, c_star.1.2 + (r.1.2 + h).1),
                     (c_star.2.1 + (r.2.1 + h).1, c_star.2.2 + (r.2.2 + h).1))) -
        rectProd (rho h.1) (c_star.1.1 + r.1.1.1) (c_star.1.2 + r.1.2.1)
                           (c_star.2.1 + r.2.1.1) (c_star.2.2 + r.2.2.1)) ≤ 4 * E0 := by
      have hpt : ∀ r : (H × H) × (H × H),
          ‖psi (shiftR c_star r) * star (psi (rectShift h.1 (shiftR c_star r))) -
            rectProd (rho h.1) (c_star.1.1 + r.1.1.1) (c_star.1.2 + r.1.2.1)
                               (c_star.2.1 + r.2.1.1) (c_star.2.2 + r.2.2.1)‖ ^ 2 ≤
          4 * (if ‖A (shiftR c_star r)‖ < u / 2 then (1 : ℝ) else 0) := fun r => by
        by_cases hlt : ‖A (shiftR c_star r)‖ < u / 2
        · rw [if_pos hlt, mul_one]
          have h2 : ‖psi (shiftR c_star r) * star (psi (rectShift h.1 (shiftR c_star r))) -
              rectProd (rho h.1) (c_star.1.1 + r.1.1.1) (c_star.1.2 + r.1.2.1)
                                 (c_star.2.1 + r.2.1.1) (c_star.2.2 + r.2.2.1)‖ ≤ 2 := by
            calc _ ≤ ‖psi (shiftR c_star r) * star (psi (rectShift h.1 (shiftR c_star r)))‖ +
                     ‖rectProd (rho h.1) (c_star.1.1 + r.1.1.1) (c_star.1.2 + r.1.2.1)
                                         (c_star.2.1 + r.2.1.1) (c_star.2.2 + r.2.2.1)‖ := norm_sub_le _ _
              _ = 2 := by
                  have h1 : ‖psi (shiftR c_star r) * star (psi (rectShift h.1 (shiftR c_star r)))‖ = 1 := by
                    rw [norm_mul, norm_star, norm_normPhase, norm_normPhase, mul_one]
                  have h2 : ‖rectProd (rho h.1) (c_star.1.1 + r.1.1.1) (c_star.1.2 + r.1.2.1)
                      (c_star.2.1 + r.2.1.1) (c_star.2.2 + r.2.2.1)‖ = 1 := by
                    unfold rectProd rho; simp only [norm_mul, norm_star, hphi, mul_one]
                  linarith
          exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (by norm_num)
        · rw [if_neg hlt, mul_zero]
          push Not at hlt
          set w := shiftR c_star r
          have hAw_ne : A w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlt; linarith
          have heq : psi w * star (psi (rectShift h.1 w)) =
              rectProd (rho h.1) w.1.1 w.1.2 w.2.1 w.2.2 :=
            normPhase_A_delta phi c hphi h.1 w hAw_ne
          rw [heq, sub_self, norm_zero, sq, mul_zero]
      have hsh_eq : ∀ r : (H × H) × (H × H),
          ((c_star.1.1 + (r.1.1 + h).1, c_star.1.2 + (r.1.2 + h).1),
           (c_star.2.1 + (r.2.1 + h).1, c_star.2.2 + (r.2.2 + h).1)) =
          rectShift h.1 (shiftR c_star r) := fun r => by
        dsimp only [rectShift, shiftR]; simp [add_assoc]
      simp_rw [hsh_eq]
      calc l2Sq (fun r => psi (shiftR c_star r) * star (psi (rectShift h.1 (shiftR c_star r))) -
              rectProd (rho h.1) (c_star.1.1 + r.1.1.1) (c_star.1.2 + r.1.2.1)
                                 (c_star.2.1 + r.2.1.1) (c_star.2.2 + r.2.2.1))
          ≤ avgR (fun r => 4 * (if ‖A (shiftR c_star r)‖ < u / 2 then (1 : ℝ) else 0)) :=
            avgR_mono hpt
        _ = 4 * avgR (fun r => if ‖A (shiftR c_star r)‖ < u / 2 then (1 : ℝ) else 0) :=
            avgR_mul_left _ _
        _ ≤ 4 * E0 := mul_le_mul_of_nonneg_left hind_le (by norm_num)
    calc l2Norm _ = Real.sqrt (l2Sq _) := rfl
      _ ≤ Real.sqrt (4 * E0) := Real.sqrt_le_sqrt hsq
      _ = 2 * Real.sqrt E0 := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      _ ≤ (2 + 4 / u) * Real.sqrt E0 := by
          have : (2 : ℝ) ≤ 2 + 4 / u := by linarith [show (0 : ℝ) < 4 / u by positivity]
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      _ ≤ t := hpsi_num
  · have := hc_Z'
    rwa [show Z_c c_star = avgR (fun r : H × H => Z (c_star.1.1 + r.1.1, c_star.2.1 + r.2.1))
      from hmarg_H (fun r => Z (c_star.1.1 + r.1.1, c_star.2.1 + r.2.1))] at this



private lemma unit_star_mul {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact unit_mul_star hz

private lemma exact_factor_unit {H : Type*} (P : (H × H) × (H × H) → ℂ) (hP : ∀ r, ‖P r‖ = 1)
    (a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' : H) :
    let RaP := P ((a₀, a₁), (b₀, b₁)) * P ((a₀', a₁'), (b₀, b₁)) *
      star (P ((a₀, a₁'), (b₀, b₁))) * star (P ((a₀', a₁), (b₀, b₁)))
    let Rb0 := P ((a₀, a₁'), (b₀, b₁)) * P ((a₀, a₁'), (b₀', b₁')) *
      star (P ((a₀, a₁'), (b₀, b₁'))) * star (P ((a₀, a₁'), (b₀', b₁)))
    let Rb1 := P ((a₀', a₁), (b₀, b₁)) * P ((a₀', a₁), (b₀', b₁')) *
      star (P ((a₀', a₁), (b₀, b₁'))) * star (P ((a₀', a₁), (b₀', b₁)))
    let Rbs := P ((a₀', a₁'), (b₀, b₁)) * P ((a₀', a₁'), (b₀', b₁')) *
      star (P ((a₀', a₁'), (b₀, b₁'))) * star (P ((a₀', a₁'), (b₀', b₁)))
    let d00 := P ((a₀, a₁'), (b₀, b₁'))
    let d01 := P ((a₀, a₁'), (b₀', b₁)) * star (P ((a₀, a₁'), (b₀', b₁')))
    let d10 := P ((a₀', a₁), (b₀, b₁')) * star (P ((a₀', a₁'), (b₀, b₁')))
    let d11 := P ((a₀', a₁), (b₀', b₁)) * P ((a₀', a₁'), (b₀', b₁')) *
      star (P ((a₀', a₁), (b₀', b₁'))) * star (P ((a₀', a₁'), (b₀', b₁)))
    RaP * Rb0 * Rb1 * star Rbs * (d00 * d01 * d10 * d11) = P ((a₀, a₁), (b₀, b₁)) := by
  intro RaP Rb0 Rb1 Rbs d00 d01 d10 d11
  set p1 := P ((a₀, a₁'), (b₀, b₁))
  set p2 := P ((a₀', a₁), (b₀, b₁))
  set p3 := P ((a₀', a₁'), (b₀, b₁))
  set p4 := P ((a₀, a₁'), (b₀, b₁'))
  set p5 := P ((a₀, a₁'), (b₀', b₁))
  set p6 := P ((a₀, a₁'), (b₀', b₁'))
  set p7 := P ((a₀', a₁), (b₀, b₁'))
  set p8 := P ((a₀', a₁), (b₀', b₁))
  set p9 := P ((a₀', a₁), (b₀', b₁'))
  set p10 := P ((a₀', a₁'), (b₀, b₁'))
  set p11 := P ((a₀', a₁'), (b₀', b₁))
  set p12 := P ((a₀', a₁'), (b₀', b₁'))
  have h1 : p1 * star p1 = 1 := unit_mul_star (hP _)
  have h2 : p2 * star p2 = 1 := unit_mul_star (hP _)
  have h3 : p3 * star p3 = 1 := unit_mul_star (hP _)
  have h4 : p4 * star p4 = 1 := unit_mul_star (hP _)
  have h5 : p5 * star p5 = 1 := unit_mul_star (hP _)
  have h6 : p6 * star p6 = 1 := unit_mul_star (hP _)
  have h7 : p7 * star p7 = 1 := unit_mul_star (hP _)
  have h8 : p8 * star p8 = 1 := unit_mul_star (hP _)
  have h9 : p9 * star p9 = 1 := unit_mul_star (hP _)
  have h10 : p10 * star p10 = 1 := unit_mul_star (hP _)
  have h11 : p11 * star p11 = 1 := unit_mul_star (hP _)
  have h12 : p12 * star p12 = 1 := unit_mul_star (hP _)
  dsimp only [RaP, Rb0, Rb1, Rbs, d00, d01, d10, d11]
  simp only [star_mul', star_star]
  calc _ = P ((a₀, a₁), (b₀, b₁)) * (p1 * star p1) * (p2 * star p2) * (p3 * star p3) *
        (p4 * star p4) * (p5 * star p5) * (p6 * star p6) * (p7 * star p7) *
        (p8 * star p8) * (p9 * star p9) * (p10 * star p10) * (p11 * star p11) * (p12 * star p12) := by
          ring
    _ = P ((a₀, a₁), (b₀, b₁)) := by
          rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]; ring

private lemma avgR_fin6_eval4 {H : Type*} [Fintype H] [Nonempty H]
    (F : (H × H) × (H × H) → ℝ) (i₀ i₁ i₂ i₃ : Fin 6)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    avgR (fun x : Fin 6 → H => F ((x i₀, x i₁), (x i₂, x i₃))) = avgR F := by
  let rest := {j : Fin 6 // j ≠ i₀ ∧ j ≠ i₁ ∧ j ≠ i₂ ∧ j ≠ i₃}
  let e : (Fin 6 → H) ≃ ((H × H) × (H × H)) × (rest → H) :=
    { toFun := fun x => (((x i₀, x i₁), (x i₂, x i₃)), fun r => x r.1)
      invFun := fun p j =>
        if h0 : j = i₀ then p.1.1.1
        else if h1 : j = i₁ then p.1.1.2
        else if h2 : j = i₂ then p.1.2.1
        else if h3 : j = i₃ then p.1.2.2
        else p.2 ⟨j, h0, h1, h2, h3⟩
      left_inv := fun x => by
        ext j
        by_cases h0 : j = i₀
        · subst h0; simp
        · by_cases h1 : j = i₁
          · subst h1; simp [h0]
          · by_cases h2 : j = i₂
            · subst h2; simp [h0, h1]
            · by_cases h3 : j = i₃
              · subst h3; simp [h0, h1, h2]
              · simp [h0, h1, h2, h3]
      right_inv := fun ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, r⟩ => by
        refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) (funext fun k => ?_)
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm]
        · simp [h03.symm, h13.symm, h23.symm]
        · simp [k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2] }
  rw [← avgR_equiv e.symm]
  have hcomp : (fun p : ((H × H) × (H × H)) × (rest → H) =>
      F ((e.symm p i₀, e.symm p i₁), (e.symm p i₂, e.symm p i₃))) =
      (fun p => F p.1) := by
    ext ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, r⟩
    simp [e, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  rw [hcomp, avgR_prod]
  simp_rw [avgR_const]

private lemma scalar_approx_quotient6 {p S : ℕ} [Fact p.Prime] (hS : 1 ≤ S)
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (Q Q' : (Fin 6 → H) → ℂ)
    (hQ_norm : ∀ x, ‖Q x‖ = 1) (hQ'_bd : ∀ x, ‖Q' x‖ ≤ 1)
    (P : Fin 6 → H → Fin S)
    (hQ'_label : ∃ tbl : (Fin 6 → Fin S) → ℂ, ∀ x, Q' x = tbl (fun i => P i (x i)))
    {t : ℝ} (ht : 0 < t)
    (hdiff : l2Norm (fun x => Q x - Q' x) ≤ 4 * t)
    (hdelta : ∀ h : H, l2Norm (fun x => Q x * star (Q (fun i => x i + h)) - 1) ≤ 4 * t) :
    ∃ (H' : Submodule (ZMod p) H) (Theta : (Fin 6 → H) → ℂ),
      ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H' : ℕ) : ℝ) ≤
        72 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) ∧
      (∀ x, ‖Theta x‖ = 1) ∧
      (∀ x (u : Fin 6 → H'), Theta (fun i => x i + (u i).1) = Theta x) ∧
      l2Norm (fun x => Q x - Theta x) ≤ 18 * t := by
  have hQ_IQ : l2Norm (fun x => Q x - commonShiftAvg Q x) ≤ 4 * t := by
    have hdiff_eq : (fun x => Q x - commonShiftAvg Q x) =
        (fun x => avg (fun h : H => Q x - Q (fun i => x i + h))) := by
      ext x; unfold commonShiftAvg; rw [avg_sub, avg_const]
    rw [hdiff_eq]
    have havg := l2Norm_avg_le (fun x (h : H) => Q x - Q (fun i => x i + h))
    have hinner : ∀ h : H, l2Sq (fun x => Q x - Q (fun i => x i + h)) ≤ (4 * t) ^ 2 := fun h => by
      have heq : l2Sq (fun x => Q x - Q (fun i => x i + h)) =
          l2Sq (fun x => Q x * star (Q (fun i => x i + h)) - 1) := by
        unfold l2Sq; congr 1; ext x
        dsimp only
        have hfac : Q x - Q (fun i => x i + h) =
            Q (fun i => x i + h) * (Q x * star (Q (fun i => x i + h)) - 1) := by
          have h1 : Q (fun i => x i + h) * star (Q (fun i => x i + h)) = 1 := unit_mul_star (hQ_norm _)
          calc Q x - Q (fun i => x i + h)
              = Q x * (Q (fun i => x i + h) * star (Q (fun i => x i + h))) - Q (fun i => x i + h) := by
                rw [h1, mul_one]
            _ = Q (fun i => x i + h) * (Q x * star (Q (fun i => x i + h)) - 1) := by ring
        rw [hfac, norm_mul, hQ_norm, one_mul]
      rw [heq]
      have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) (hdelta h) 2
      rwa [l2Norm_sq] at hsq
    calc l2Norm (fun x => avg (fun h : H => Q x - Q (fun i => x i + h)))
        ≤ Real.sqrt (avgR (fun h : H => l2Sq (fun x => Q x - Q (fun i => x i + h)))) := havg
      _ ≤ Real.sqrt ((4 * t) ^ 2) := Real.sqrt_le_sqrt (avgR_le_const hinner)
      _ = 4 * t := Real.sqrt_sq (by positivity)
  have hIQ_IQ' : l2Norm (fun x => commonShiftAvg Q x - commonShiftAvg Q' x) ≤ 4 * t := by
    have hdiff_eq : (fun x => commonShiftAvg Q x - commonShiftAvg Q' x) =
        (fun x => avg (fun h : H => Q (fun i => x i + h) - Q' (fun i => x i + h))) := by
      ext x; unfold commonShiftAvg; rw [← avg_sub]
    rw [hdiff_eq]
    have havg := l2Norm_avg_le (fun (x : Fin 6 → H) (h : H) => Q (fun i => x i + h) - Q' (fun i => x i + h))
    have hsh : ∀ h : H, l2Sq (fun x : Fin 6 → H => Q (fun i => x i + h) - Q' (fun i => x i + h)) =
        l2Sq (fun x : Fin 6 → H => Q x - Q' x) := fun h => by
      let e : (Fin 6 → H) ≃ (Fin 6 → H) :=
        { toFun := fun x i => x i + h
          invFun := fun y i => y i - h
          left_inv := fun x => by ext i; simp
          right_inv := fun y => by ext i; simp }
      exact avgR_equiv e (fun x => ‖Q x - Q' x‖ ^ 2)
    simp_rw [hsh, avgR_const] at havg
    exact havg.trans hdiff
  obtain ⟨H', hH'_codim, _, hL_inv, hL_err, _⟩ :=
    scalar_fourier (p := p) (k := 6) (K := S) (by norm_num) hS Q' hQ'_bd P hQ'_label ht
  let L : (Fin 6 → H) → ℂ := fun x => avg (fun u : Fin 6 → H' => commonShiftAvg Q' (fun i => x i + (u i).1))
  let Theta : (Fin 6 → H) → ℂ := fun x => normPhase (L x)
  have hcodim : ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H' : ℕ) : ℝ) ≤
      72 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) := by
    have : 2 * ((6 : ℕ) : ℝ) ^ 2 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) =
        72 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) := by norm_num
    linarith
  have hQ_L : l2Norm (fun x => Q x - L x) ≤ 9 * t := by
    have h1 := l2Norm_sub_trans Q (commonShiftAvg Q) (commonShiftAvg Q')
    have h2 := l2Norm_sub_trans Q (commonShiftAvg Q') L
    linarith
  have hQ_Theta : l2Norm (fun x => Q x - Theta x) ≤ 18 * t := by
    have hpt : ∀ x, ‖Q x - Theta x‖ ≤ ‖Complex.ofReal 2 * (Q x - L x)‖ := fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      exact norm_sub_normPhase_le (hQ_norm x)
    have hle := (l2Norm_mono hpt).trans_eq (l2Norm_smul_real (by norm_num) (fun x => Q x - L x))
    linarith
  refine ⟨H', Theta, hcodim, fun x => norm_normPhase _, fun x u => ?_, hQ_Theta⟩
  dsimp only [Theta]; congr 1; exact hL_inv x u

private def qRa {H : Type*} (P : (H × H) × (H × H) → ℂ) (x : Fin 6 → H) : ℂ :=
  P ((x 0, x 1), (x 2, x 3)) * P ((x 4, x 5), (x 2, x 3)) *
    star (P ((x 0, x 5), (x 2, x 3))) * star (P ((x 4, x 1), (x 2, x 3)))

private def qRb {H : Type*} (P : (H × H) × (H × H) → ℂ) (x : Fin 6 → H) : ℂ :=
  P ((x 0, x 1), (x 2, x 3)) * P ((x 0, x 1), (x 4, x 5)) *
    star (P ((x 0, x 1), (x 2, x 5))) * star (P ((x 0, x 1), (x 4, x 3)))

private lemma scalar_factor_from_thetas {p S : ℕ} [Fact p.Prime]
    {H : Type*} [Fintype H] [AddCommGroup H] [Module (ZMod p) H]
    (psiR psi'R : (H × H) × (H × H) → ℂ)
    (hpsiR_norm : ∀ r, ‖psiR r‖ = 1)
    {t : ℝ} (ht : 0 < t)
    (hpsi_diff : l2Norm (fun r => psiR r - psi'R r) ≤ t)
    (H'a H'b : Submodule (ZMod p) H) (Theta_a Theta_b : (Fin 6 → H) → ℂ)
    (hH'a_codim : ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'a : ℕ) : ℝ) ≤
      72 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)))
    (hH'b_codim : ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'b : ℕ) : ℝ) ≤
      72 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)))
    (hTa_norm : ∀ x, ‖Theta_a x‖ = 1)
    (hTa_inv : ∀ (x : Fin 6 → H) (u : Fin 6 → H'a), Theta_a (fun i => x i + (u i).1) = Theta_a x)
    (hTa_err : l2Norm (fun x => qRa psiR x - Theta_a x) ≤ 18 * t)
    (hTb_norm : ∀ x, ‖Theta_b x‖ = 1)
    (hTb_inv : ∀ (x : Fin 6 → H) (u : Fin 6 → H'b), Theta_b (fun i => x i + (u i).1) = Theta_b x)
    (hTb_err : l2Norm (fun x => qRb psiR x - Theta_b x) ≤ 18 * t) :
    ∃ (H'_sub : Submodule (ZMod p) H) (a₁' b₁' : H)
      (Theta_star : (H × H) × (H × H) → ℂ)
      (d00 d01 d10 d11 : H × H → ℂ),
      ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'_sub : ℕ) : ℝ) ≤
        144 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) ∧
      (∀ r, ‖Theta_star r‖ = 1) ∧
      (∀ (h : H'_sub) (r : (H × H) × (H × H)),
        Theta_star ((r.1.1 + h.1, r.1.2 + h.1), (r.2.1 + h.1, r.2.2 + h.1)) = Theta_star r) ∧
      (∀ q, ‖d00 q‖ = 1 ∧ ‖d01 q‖ = 1 ∧ ‖d10 q‖ = 1 ∧ ‖d11 q‖ = 1) ∧
      l2Norm (fun r => psiR r - Theta_star r *
        (d00 (r.1.1, r.2.1) * d01 (r.1.1, r.2.2) * d10 (r.1.2, r.2.1) * d11 (r.1.2, r.2.2))) ≤ 200 * t ∧
      l2Norm (fun q : H × H => d00 q - psi'R ((q.1, a₁'), (q.2, b₁'))) ≤ 50 * t := by
  have hRa_norm : ∀ x, ‖qRa psiR x‖ = 1 := fun x => by
    dsimp only [qRa]; simp only [norm_mul, norm_star, hpsiR_norm, mul_one]
  have hRb_norm : ∀ x, ‖qRb psiR x‖ = 1 := fun x => by
    dsimp only [qRb]; simp only [norm_mul, norm_star, hpsiR_norm, mul_one]
  let H'_sub : Submodule (ZMod p) H := H'a ⊓ H'b
  have hH'_codim : ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'_sub : ℕ) : ℝ) ≤
      144 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq H'a H'b
    have hleH : Module.finrank (ZMod p) (H'a ⊔ H'b : Submodule (ZMod p) H) ≤ Module.finrank (ZMod p) H :=
      Submodule.finrank_le _
    have hle_a : Module.finrank (ZMod p) H'a ≤ Module.finrank (ZMod p) H := Submodule.finrank_le _
    have hle_b : Module.finrank (ZMod p) H'b ≤ Module.finrank (ZMod p) H := Submodule.finrank_le _
    have hnat : Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'_sub ≤
        (Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'a) +
        (Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'b) := by
      dsimp only [H'_sub]; omega
    have hcast : ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'_sub : ℕ) : ℝ) ≤
        ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'a : ℕ) : ℝ) +
        ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'b : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  let err1 : (H × H) × (H × H) → ℝ := fun p' =>
    l2Sq (fun r : (H × H) × (H × H) =>
      qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
      Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2])
  let err2 : (H × H) × (H × H) → ℝ := fun p' =>
    l2Sq (fun r : (H × H) × (H × H) =>
      qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
      Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])
  let err3 : (H × H) × (H × H) → ℝ := fun p' =>
    l2Sq (fun r : (H × H) × (H × H) =>
      qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
      Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])
  let err4 : (H × H) × (H × H) → ℝ := fun p' =>
    l2Sq (fun r : (H × H) × (H × H) =>
      qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
      Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])
  let err5 : (H × H) × (H × H) → ℝ := fun p' =>
    l2Sq (fun q : H × H => psiR ((q.1, p'.1.2), (q.2, p'.2.2)) - psi'R ((q.1, p'.1.2), (q.2, p'.2.2)))
  have havg6 : ∀ (f : (Fin 6 → H) → ℝ) (e : ((H × H) × (H × H)) × ((H × H) × (H × H)) ≃ (Fin 6 → H) × (H × H)),
      avgR (fun p' : (H × H) × (H × H) => avgR (fun r : (H × H) × (H × H) => f (e (p', r)).1)) = avgR f := by
    intro f e
    have h1 := (avgR_prod (fun q : ((H × H) × (H × H)) × ((H × H) × (H × H)) => f (e q).1)).symm
    rw [h1, avgR_equiv e (fun q : (Fin 6 → H) × (H × H) => f q.1), avgR_prod]
    simp_rw [avgR_const]
  have he1 : avgR err1 ≤ (18 * t) ^ 2 := by
    let e1 : ((H × H) × (H × H)) × ((H × H) × (H × H)) ≃ (Fin 6 → H) × (H × H) :=
      { toFun := fun ⟨p', r⟩ => (![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2], (p'.2.1, p'.2.2))
        invFun := fun ⟨x, q⟩ => (((x 4, x 5), (q.1, q.2)), ((x 0, x 1), (x 2, x 3)))
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
        right_inv := fun ⟨x, ⟨_, _⟩⟩ => by ext i <;> [fin_cases i <;> rfl; rfl; rfl] }
    have heq := havg6 (fun x => ‖qRa psiR x - Theta_a x‖ ^ 2) e1
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hTa_err 2
    rw [l2Norm_sq] at hsq
    exact heq.le.trans hsq
  have he2 : avgR err2 ≤ (18 * t) ^ 2 := by
    let e2 : ((H × H) × (H × H)) × ((H × H) × (H × H)) ≃ (Fin 6 → H) × (H × H) :=
      { toFun := fun ⟨p', r⟩ => (![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2], (p'.1.1, r.1.2))
        invFun := fun ⟨x, q⟩ => (((q.1, x 1), (x 4, x 5)), ((x 0, q.2), (x 2, x 3)))
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
        right_inv := fun ⟨x, ⟨_, _⟩⟩ => by ext i <;> [fin_cases i <;> rfl; rfl; rfl] }
    have heq := havg6 (fun x => ‖qRb psiR x - Theta_b x‖ ^ 2) e2
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hTb_err 2
    rw [l2Norm_sq] at hsq
    exact heq.le.trans hsq
  have he3 : avgR err3 ≤ (18 * t) ^ 2 := by
    let e3 : ((H × H) × (H × H)) × ((H × H) × (H × H)) ≃ (Fin 6 → H) × (H × H) :=
      { toFun := fun ⟨p', r⟩ => (![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2], (r.1.1, p'.1.2))
        invFun := fun ⟨x, q⟩ => (((x 0, q.2), (x 4, x 5)), ((q.1, x 1), (x 2, x 3)))
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
        right_inv := fun ⟨x, ⟨_, _⟩⟩ => by ext i <;> [fin_cases i <;> rfl; rfl; rfl] }
    have heq := havg6 (fun x => ‖qRb psiR x - Theta_b x‖ ^ 2) e3
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hTb_err 2
    rw [l2Norm_sq] at hsq
    exact heq.le.trans hsq
  have he4 : avgR err4 ≤ (18 * t) ^ 2 := by
    let e4 : ((H × H) × (H × H)) × ((H × H) × (H × H)) ≃ (Fin 6 → H) × (H × H) :=
      { toFun := fun ⟨p', r⟩ => (![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2], (r.1.1, r.1.2))
        invFun := fun ⟨x, q⟩ => (((x 0, x 1), (x 4, x 5)), ((q.1, q.2), (x 2, x 3)))
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
        right_inv := fun ⟨x, ⟨_, _⟩⟩ => by ext i <;> [fin_cases i <;> rfl; rfl; rfl] }
    have heq := havg6 (fun x => ‖qRb psiR x - Theta_b x‖ ^ 2) e4
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hTb_err 2
    rw [l2Norm_sq] at hsq
    exact heq.le.trans hsq
  have he5 : avgR err5 ≤ t ^ 2 := by
    let e5 : ((H × H) × (H × H)) × (H × H) ≃ ((H × H) × (H × H)) × (H × H) :=
      { toFun := fun ⟨p', q⟩ => (((q.1, p'.1.2), (q.2, p'.2.2)), (p'.1.1, p'.2.1))
        invFun := fun ⟨r, u⟩ => (((u.1, r.1.2), (u.2, r.2.2)), (r.1.1, r.2.1))
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl }
    have heq : avgR err5 = l2Sq (fun r => psiR r - psi'R r) := by
      dsimp only [err5, l2Sq]
      have h1 := (avgR_prod (fun q : ((H × H) × (H × H)) × (H × H) =>
        ‖psiR (e5 q).1 - psi'R (e5 q).1‖ ^ 2)).symm
      exact h1.trans ((avgR_equiv e5 (fun q : ((H × H) × (H × H)) × (H × H) =>
        ‖psiR q.1 - psi'R q.1‖ ^ 2)).trans (by rw [avgR_prod]; simp_rw [avgR_const]))
    rw [heq]
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) hpsi_diff 2
    rwa [l2Norm_sq] at hsq
  obtain ⟨p', hp'⟩ := exists_le_avgR (fun p' => err1 p' + err2 p' + err3 p' + err4 p' + err5 p')
  have hsum_bd : err1 p' + err2 p' + err3 p' + err4 p' + err5 p' ≤ (50 * t) ^ 2 := by
    rw [avgR_add, avgR_add, avgR_add, avgR_add] at hp'
    nlinarith [sq_nonneg t]
  have hle50 : ∀ x : ℝ, 0 ≤ x → x ≤ (50 * t) ^ 2 → Real.sqrt x ≤ 50 * t := fun x _ hx =>
    (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (by positivity))
  have hnn1 : 0 ≤ err1 p' := l2Sq_nonneg _
  have hnn2 : 0 ≤ err2 p' := l2Sq_nonneg _
  have hnn3 : 0 ≤ err3 p' := l2Sq_nonneg _
  have hnn4 : 0 ≤ err4 p' := l2Sq_nonneg _
  have hnn5 : 0 ≤ err5 p' := l2Sq_nonneg _
  have h1_le : Real.sqrt (err1 p') ≤ 50 * t := hle50 _ hnn1 (by linarith)
  have h2_le : Real.sqrt (err2 p') ≤ 50 * t := hle50 _ hnn2 (by linarith)
  have h3_le : Real.sqrt (err3 p') ≤ 50 * t := hle50 _ hnn3 (by linarith)
  have h4_le : Real.sqrt (err4 p') ≤ 50 * t := hle50 _ hnn4 (by linarith)
  have h5_le : Real.sqrt (err5 p') ≤ 50 * t := hle50 _ hnn5 (by linarith)
  let Theta_star : (H × H) × (H × H) → ℂ := fun r =>
    Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] *
    Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] *
    Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] *
    star (Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])
  let d00 : H × H → ℂ := fun q => psiR ((q.1, p'.1.2), (q.2, p'.2.2))
  let d01 : H × H → ℂ := fun q => psiR ((q.1, p'.1.2), (p'.2.1, q.2)) * star (psiR ((q.1, p'.1.2), (p'.2.1, p'.2.2)))
  let d10 : H × H → ℂ := fun q => psiR ((p'.1.1, q.1), (q.2, p'.2.2)) * star (psiR ((p'.1.1, p'.1.2), (q.2, p'.2.2)))
  let d11 : H × H → ℂ := fun q =>
    psiR ((p'.1.1, q.1), (p'.2.1, q.2)) * psiR ((p'.1.1, p'.1.2), (p'.2.1, p'.2.2)) *
    star (psiR ((p'.1.1, q.1), (p'.2.1, p'.2.2))) * star (psiR ((p'.1.1, p'.1.2), (p'.2.1, q.2)))
  refine ⟨H'_sub, p'.1.2, p'.2.2, Theta_star, d00, d01, d10, d11, hH'_codim,
    fun r => by dsimp only [Theta_star]; simp only [norm_mul, norm_star, hTa_norm, hTb_norm, mul_one],
    fun h r => ?_,
    fun q => ⟨hpsiR_norm _, by dsimp only [d01]; simp only [norm_mul, norm_star, hpsiR_norm, mul_one],
      by dsimp only [d10]; simp only [norm_mul, norm_star, hpsiR_norm, mul_one],
      by dsimp only [d11]; simp only [norm_mul, norm_star, hpsiR_norm, mul_one]⟩,
    ?_, h5_le⟩
  · have ha : h.1 ∈ H'a := h.2.1
    have hb : h.1 ∈ H'b := h.2.2
    let ua : Fin 6 → H'a := ![⟨h.1, ha⟩, ⟨h.1, ha⟩, ⟨h.1, ha⟩, ⟨h.1, ha⟩, 0, 0]
    let ub1 : Fin 6 → H'b := ![⟨h.1, hb⟩, 0, ⟨h.1, hb⟩, ⟨h.1, hb⟩, 0, 0]
    let ub2 : Fin 6 → H'b := ![0, ⟨h.1, hb⟩, ⟨h.1, hb⟩, ⟨h.1, hb⟩, 0, 0]
    let ub3 : Fin 6 → H'b := ![0, 0, ⟨h.1, hb⟩, ⟨h.1, hb⟩, 0, 0]
    have hfa : ![r.1.1 + h.1, r.1.2 + h.1, r.2.1 + h.1, r.2.2 + h.1, p'.1.1, p'.1.2] =
        (fun i => ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] i + (ua i).1) := by
      ext i; fin_cases i <;> first | rfl | exact (add_zero _).symm
    have hfb1 : ![r.1.1 + h.1, p'.1.2, r.2.1 + h.1, r.2.2 + h.1, p'.2.1, p'.2.2] =
        (fun i => ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] i + (ub1 i).1) := by
      ext i; fin_cases i <;> first | rfl | exact (add_zero _).symm
    have hfb2 : ![p'.1.1, r.1.2 + h.1, r.2.1 + h.1, r.2.2 + h.1, p'.2.1, p'.2.2] =
        (fun i => ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] i + (ub2 i).1) := by
      ext i; fin_cases i <;> first | rfl | exact (add_zero _).symm
    have hfb3 : ![p'.1.1, p'.1.2, r.2.1 + h.1, r.2.2 + h.1, p'.2.1, p'.2.2] =
        (fun i => ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] i + (ub3 i).1) := by
      ext i; fin_cases i <;> first | rfl | exact (add_zero _).symm
    dsimp only [Theta_star]
    rw [hfa, hfb1, hfb2, hfb3, hTa_inv _ ua, hTb_inv _ ub1, hTb_inv _ ub2, hTb_inv _ ub3]
  · have hpt : ∀ r : (H × H) × (H × H),
        ‖psiR r - Theta_star r * (d00 (r.1.1, r.2.1) * d01 (r.1.1, r.2.2) * d10 (r.1.2, r.2.1) * d11 (r.1.2, r.2.2))‖ ≤
        ‖Complex.ofReal ‖qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
            Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]‖ +
          Complex.ofReal ‖qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
            Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
          Complex.ofReal ‖qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
            Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
          Complex.ofReal ‖qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
            Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖‖ := fun r => by
      have hex := exact_factor_unit psiR hpsiR_norm r.1.1 r.1.2 r.2.1 r.2.2 p'.1.1 p'.1.2 p'.2.1 p'.2.2
      let D := d00 (r.1.1, r.2.1) * d01 (r.1.1, r.2.2) * d10 (r.1.2, r.2.1) * d11 (r.1.2, r.2.2)
      have hD_norm : ‖D‖ = 1 := by
        dsimp only [D, d00, d01, d10, d11]; simp only [norm_mul, norm_star, hpsiR_norm, mul_one]
      let Qex := qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] *
        qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] *
        qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] *
        star (qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])
      have hpsi_eq : psiR r = Qex * D := hex.symm
      rw [hpsi_eq, ← sub_mul, norm_mul, hD_norm, mul_one]
      let u : Fin 4 → ℂ
        | ⟨0, _⟩ => qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]
        | ⟨1, _⟩ => qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]
        | ⟨2, _⟩ => qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]
        | ⟨3, _⟩ => star (qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])
      let v : Fin 4 → ℂ
        | ⟨0, _⟩ => Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]
        | ⟨1, _⟩ => Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]
        | ⟨2, _⟩ => Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]
        | ⟨3, _⟩ => star (Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])
      have hbd := norm_fin_prod_sub_le u v
        (fun i => by
          fin_cases i
          · exact (hRa_norm _).le
          · exact (hRb_norm _).le
          · exact (hRb_norm _).le
          · dsimp only [u]; rw [norm_star]; exact (hRb_norm _).le)
        (fun i => by
          fin_cases i
          · exact (hTa_norm _).le
          · exact (hTb_norm _).le
          · exact (hTb_norm _).le
          · dsimp only [v]; rw [norm_star]; exact (hTb_norm _).le)
      rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four] at hbd
      have hst : ‖star (qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]) -
          star (Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2])‖ =
          ‖qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
          Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ := by
        rw [← star_sub, norm_star]
      have hrhs : ‖Complex.ofReal ‖qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
              Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]‖ +
            Complex.ofReal ‖qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
              Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
            Complex.ofReal ‖qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
              Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
            Complex.ofReal ‖qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
              Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖‖ =
          ‖qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
            Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]‖ +
          ‖qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
            Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
          ‖qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
            Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
          ‖qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
            Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ := by
        have hcast : Complex.ofReal ‖qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
                Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]‖ +
              Complex.ofReal ‖qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
                Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
              Complex.ofReal ‖qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
                Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
              Complex.ofReal ‖qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
                Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ =
            Complex.ofReal (‖qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
                Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]‖ +
              ‖qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
                Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
              ‖qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
                Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖ +
              ‖qRb psiR ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
                Theta_b ![p'.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hrhs]
      dsimp only [Qex, Theta_star, u, v] at hbd ⊢
      linarith
    have htri := (l2Norm_mono hpt).trans (l2Norm_add_le _ _)
    have htri2 := l2Norm_add_le
      (fun r : (H × H) × (H × H) => Complex.ofReal ‖qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
          Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]‖ +
        Complex.ofReal ‖qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
          Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖)
      (fun r : (H × H) × (H × H) => Complex.ofReal ‖qRb psiR ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
          Theta_b ![p'.1.1, r.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖)
    have htri3 := l2Norm_add_le
      (fun r : (H × H) × (H × H) => Complex.ofReal ‖qRa psiR ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2] -
          Theta_a ![r.1.1, r.1.2, r.2.1, r.2.2, p'.1.1, p'.1.2]‖)
      (fun r : (H × H) × (H × H) => Complex.ofReal ‖qRb psiR ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2] -
          Theta_b ![r.1.1, p'.1.2, r.2.1, r.2.2, p'.2.1, p'.2.2]‖)
    have hofReal : ∀ f : (H × H) × (H × H) → ℂ, l2Norm (fun r => Complex.ofReal ‖f r‖) = Real.sqrt (l2Sq f) :=
      fun f => by unfold l2Norm l2Sq; congr 1; congr 1; ext r; simp
    rw [hofReal, hofReal] at htri3
    rw [hofReal] at htri2
    rw [hofReal] at htri
    linarith

private lemma scalar_factor_quotients {p n S : ℕ} [Fact p.Prime] (hS : 1 ≤ S)
    (H : Submodule (ZMod p) (𝔽 p n)) (a₀ a₁ b₀ b₁ : 𝔽 p n)
    (psiR psi'R : (H × H) × (H × H) → ℂ)
    (rho : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ) (hrho : ∀ h z, ‖rho h z‖ = 1)
    (pA pB : 𝔽 p n → Fin S) (tblPsi' : Fin S → Fin S → Fin S → Fin S → ℂ)
    (hpsiR_norm : ∀ r, ‖psiR r‖ = 1) (hpsi'R_norm : ∀ r, ‖psi'R r‖ = 1)
    (hpsi'R_tbl : ∀ r : (H × H) × (H × H),
      psi'R r = tblPsi' (pA (a₀ + r.1.1.1)) (pA (a₁ + r.1.2.1))
                        (pB (b₀ + r.2.1.1)) (pB (b₁ + r.2.2.1)))
    {t : ℝ} (ht : 0 < t)
    (hpsi_diff : l2Norm (fun r => psiR r - psi'R r) ≤ t)
    (hpsi_delta : ∀ h : H, l2Norm (fun r : (H × H) × (H × H) =>
      psiR r * star (psiR ((r.1.1 + h, r.1.2 + h), (r.2.1 + h, r.2.2 + h))) -
      rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)) ≤ t) :
    ∃ (H'_sub : Submodule (ZMod p) H) (a₁' b₁' : H)
      (Theta_star : (H × H) × (H × H) → ℂ)
      (d00 d01 d10 d11 : H × H → ℂ),
      ((Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'_sub : ℕ) : ℝ) ≤
        144 * t⁻¹ ^ 2 * Real.log (2 * (S : ℝ)) ∧
      (∀ r, ‖Theta_star r‖ = 1) ∧
      (∀ (h : H'_sub) (r : (H × H) × (H × H)),
        Theta_star ((r.1.1 + h.1, r.1.2 + h.1), (r.2.1 + h.1, r.2.2 + h.1)) = Theta_star r) ∧
      (∀ q, ‖d00 q‖ = 1 ∧ ‖d01 q‖ = 1 ∧ ‖d10 q‖ = 1 ∧ ‖d11 q‖ = 1) ∧
      l2Norm (fun r => psiR r - Theta_star r *
        (d00 (r.1.1, r.2.1) * d01 (r.1.1, r.2.2) * d10 (r.1.2, r.2.1) * d11 (r.1.2, r.2.2))) ≤ 200 * t ∧
      l2Norm (fun q : H × H => d00 q - psi'R ((q.1, a₁'), (q.2, b₁'))) ≤ 50 * t := by
  let Ra : ((H × H) × (H × H) → ℂ) → (Fin 6 → H) → ℂ := qRa
  let Rb : ((H × H) × (H × H) → ℂ) → (Fin 6 → H) → ℂ := qRb
  have hRa_norm : ∀ (P : (H × H) × (H × H) → ℂ), (∀ r, ‖P r‖ = 1) → ∀ x, ‖Ra P x‖ = 1 :=
    fun P hP x => by dsimp only [Ra, qRa]; simp only [norm_mul, norm_star, hP, mul_one]
  have hRb_norm : ∀ (P : (H × H) × (H × H) → ℂ), (∀ r, ‖P r‖ = 1) → ∀ x, ‖Rb P x‖ = 1 :=
    fun P hP x => by dsimp only [Rb, qRb]; simp only [norm_mul, norm_star, hP, mul_one]

  have hRa_sub : ∀ (P Q : (H × H) × (H × H) → ℂ), (∀ r, ‖P r‖ = 1) → (∀ r, ‖Q r‖ = 1) →
      l2Norm (fun x : Fin 6 → H => Ra P x - Ra Q x) ≤ 4 * l2Norm (fun r => P r - Q r) := by
    intro P Q hP hQ
    let idx : Fin 4 → (Fin 6 → H) → (H × H) × (H × H)
      | ⟨0, _⟩ => fun x => ((x 0, x 1), (x 2, x 3))
      | ⟨1, _⟩ => fun x => ((x 4, x 5), (x 2, x 3))
      | ⟨2, _⟩ => fun x => ((x 0, x 5), (x 2, x 3))
      | ⟨3, _⟩ => fun x => ((x 4, x 1), (x 2, x 3))
    have hpt : ∀ x : Fin 6 → H, ‖Ra P x - Ra Q x‖ ≤
        ‖∑ j : Fin 4, Complex.ofReal ‖P (idx j x) - Q (idx j x)‖‖ := fun x => by
      let u : Fin 4 → ℂ
        | ⟨0, _⟩ => P (idx 0 x)
        | ⟨1, _⟩ => P (idx 1 x)
        | ⟨2, _⟩ => star (P (idx 2 x))
        | ⟨3, _⟩ => star (P (idx 3 x))
      let v : Fin 4 → ℂ
        | ⟨0, _⟩ => Q (idx 0 x)
        | ⟨1, _⟩ => Q (idx 1 x)
        | ⟨2, _⟩ => star (Q (idx 2 x))
        | ⟨3, _⟩ => star (Q (idx 3 x))
      have hbd := norm_fin_prod_sub_le u v
        (fun i => by fin_cases i <;> simp [u, hP])
        (fun i => by fin_cases i <;> simp [v, hQ])
      rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four] at hbd
      have hst : ∀ a b : ℂ, ‖star a - star b‖ = ‖a - b‖ := fun a b => by rw [← star_sub, norm_star]
      have hsum_eq : ∑ j : Fin 4, Complex.ofReal ‖P (idx j x) - Q (idx j x)‖ =
          Complex.ofReal (∑ j : Fin 4, ‖P (idx j x) - Q (idx j x)‖) := by push_cast; rfl
      rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
          Fin.sum_univ_four]
      dsimp only [Ra, qRa, idx, u, v] at hbd ⊢
      simp only [hst] at hbd
      linarith
    have hterm : ∀ j : Fin 4,
        l2Norm (fun x : Fin 6 → H => Complex.ofReal ‖P (idx j x) - Q (idx j x)‖) =
        l2Norm (fun r => P r - Q r) := fun j => by
      unfold l2Norm l2Sq
      have hreal : ∀ x : Fin 6 → H, ‖Complex.ofReal ‖P (idx j x) - Q (idx j x)‖‖ ^ 2 =
          ‖P (idx j x) - Q (idx j x)‖ ^ 2 := fun x => by simp
      simp_rw [hreal]
      congr 1
      fin_cases j <;> dsimp only [idx]
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 4 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 0 5 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc l2Norm (fun x : Fin 6 → H => Ra P x - Ra Q x)
        ≤ l2Norm (fun x : Fin 6 → H => ∑ j : Fin 4, Complex.ofReal ‖P (idx j x) - Q (idx j x)‖) :=
          l2Norm_mono hpt
      _ ≤ ∑ j : Fin 4, l2Norm (fun x : Fin 6 → H => Complex.ofReal ‖P (idx j x) - Q (idx j x)‖) :=
          l2Norm_fin_sum_le _
      _ = 4 * l2Norm (fun r => P r - Q r) := by simp_rw [hterm]; simp
  have hRb_sub : ∀ (P Q : (H × H) × (H × H) → ℂ), (∀ r, ‖P r‖ = 1) → (∀ r, ‖Q r‖ = 1) →
      l2Norm (fun x : Fin 6 → H => Rb P x - Rb Q x) ≤ 4 * l2Norm (fun r => P r - Q r) := by
    intro P Q hP hQ
    let idx : Fin 4 → (Fin 6 → H) → (H × H) × (H × H)
      | ⟨0, _⟩ => fun x => ((x 0, x 1), (x 2, x 3))
      | ⟨1, _⟩ => fun x => ((x 0, x 1), (x 4, x 5))
      | ⟨2, _⟩ => fun x => ((x 0, x 1), (x 2, x 5))
      | ⟨3, _⟩ => fun x => ((x 0, x 1), (x 4, x 3))
    have hpt : ∀ x : Fin 6 → H, ‖Rb P x - Rb Q x‖ ≤
        ‖∑ j : Fin 4, Complex.ofReal ‖P (idx j x) - Q (idx j x)‖‖ := fun x => by
      let u : Fin 4 → ℂ
        | ⟨0, _⟩ => P (idx 0 x)
        | ⟨1, _⟩ => P (idx 1 x)
        | ⟨2, _⟩ => star (P (idx 2 x))
        | ⟨3, _⟩ => star (P (idx 3 x))
      let v : Fin 4 → ℂ
        | ⟨0, _⟩ => Q (idx 0 x)
        | ⟨1, _⟩ => Q (idx 1 x)
        | ⟨2, _⟩ => star (Q (idx 2 x))
        | ⟨3, _⟩ => star (Q (idx 3 x))
      have hbd := norm_fin_prod_sub_le u v
        (fun i => by fin_cases i <;> simp [u, hP])
        (fun i => by fin_cases i <;> simp [v, hQ])
      rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four] at hbd
      have hst : ∀ a b : ℂ, ‖star a - star b‖ = ‖a - b‖ := fun a b => by rw [← star_sub, norm_star]
      have hsum_eq : ∑ j : Fin 4, Complex.ofReal ‖P (idx j x) - Q (idx j x)‖ =
          Complex.ofReal (∑ j : Fin 4, ‖P (idx j x) - Q (idx j x)‖) := by push_cast; rfl
      rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
          Fin.sum_univ_four]
      dsimp only [Rb, qRb, idx, u, v] at hbd ⊢
      simp only [hst] at hbd
      linarith
    have hterm : ∀ j : Fin 4,
        l2Norm (fun x : Fin 6 → H => Complex.ofReal ‖P (idx j x) - Q (idx j x)‖) =
        l2Norm (fun r => P r - Q r) := fun j => by
      unfold l2Norm l2Sq
      have hreal : ∀ x : Fin 6 → H, ‖Complex.ofReal ‖P (idx j x) - Q (idx j x)‖‖ ^ 2 =
          ‖P (idx j x) - Q (idx j x)‖ ^ 2 := fun x => by simp
      simp_rw [hreal]
      congr 1
      fin_cases j <;> dsimp only [idx]
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 0 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact avgR_fin6_eval4 (fun r => ‖P r - Q r‖ ^ 2) 0 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc l2Norm (fun x : Fin 6 → H => Rb P x - Rb Q x)
        ≤ l2Norm (fun x : Fin 6 → H => ∑ j : Fin 4, Complex.ofReal ‖P (idx j x) - Q (idx j x)‖) :=
          l2Norm_mono hpt
      _ ≤ ∑ j : Fin 4, l2Norm (fun x : Fin 6 → H => Complex.ofReal ‖P (idx j x) - Q (idx j x)‖) :=
          l2Norm_fin_sum_le _
      _ = 4 * l2Norm (fun r => P r - Q r) := by simp_rw [hterm]; simp

  have hRa_rho : ∀ (h : H) (x : Fin 6 → H),
      Ra (fun r => rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)) x = 1 := by
    intro h x
    dsimp only [Ra, qRa, rectProd]
    set u00 := rho h.1 (a₀ + (x 0).1, b₀ + (x 2).1)
    set u01 := rho h.1 (a₀ + (x 0).1, b₁ + (x 3).1)
    set u10 := rho h.1 (a₁ + (x 1).1, b₀ + (x 2).1)
    set u11 := rho h.1 (a₁ + (x 1).1, b₁ + (x 3).1)
    set v00 := rho h.1 (a₀ + (x 4).1, b₀ + (x 2).1)
    set v01 := rho h.1 (a₀ + (x 4).1, b₁ + (x 3).1)
    set v10 := rho h.1 (a₁ + (x 5).1, b₀ + (x 2).1)
    set v11 := rho h.1 (a₁ + (x 5).1, b₁ + (x 3).1)
    simp only [star_mul', star_star]
    calc _ = (u00 * star u00) * (u01 * star u01) * (u10 * star u10) * (u11 * star u11) *
          (v00 * star v00) * (v01 * star v01) * (v10 * star v10) * (v11 * star v11) := by ring
      _ = 1 := by
          rw [unit_mul_star (hrho _ _), unit_mul_star (hrho _ _), unit_mul_star (hrho _ _),
              unit_mul_star (hrho _ _), unit_mul_star (hrho _ _), unit_mul_star (hrho _ _),
              unit_mul_star (hrho _ _), unit_mul_star (hrho _ _)]; ring
  have hRb_rho : ∀ (h : H) (x : Fin 6 → H),
      Rb (fun r => rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)) x = 1 := by
    intro h x
    dsimp only [Rb, qRb, rectProd]
    set u00 := rho h.1 (a₀ + (x 0).1, b₀ + (x 2).1)
    set u01 := rho h.1 (a₀ + (x 0).1, b₁ + (x 3).1)
    set u10 := rho h.1 (a₁ + (x 1).1, b₀ + (x 2).1)
    set u11 := rho h.1 (a₁ + (x 1).1, b₁ + (x 3).1)
    set v00 := rho h.1 (a₀ + (x 0).1, b₀ + (x 4).1)
    set v01 := rho h.1 (a₀ + (x 0).1, b₁ + (x 5).1)
    set v10 := rho h.1 (a₁ + (x 1).1, b₀ + (x 4).1)
    set v11 := rho h.1 (a₁ + (x 1).1, b₁ + (x 5).1)
    simp only [star_mul', star_star]
    calc _ = (u00 * star u00) * (u01 * star u01) * (u10 * star u10) * (u11 * star u11) *
          (v00 * star v00) * (v01 * star v01) * (v10 * star v10) * (v11 * star v11) := by ring
      _ = 1 := by
          rw [unit_mul_star (hrho _ _), unit_mul_star (hrho _ _), unit_mul_star (hrho _ _),
              unit_mul_star (hrho _ _), unit_mul_star (hrho _ _), unit_mul_star (hrho _ _),
              unit_mul_star (hrho _ _), unit_mul_star (hrho _ _)]; ring
  let Pa : Fin 6 → H → Fin S
    | ⟨0, _⟩ => fun u => pA (a₀ + u.1)
    | ⟨1, _⟩ => fun u => pA (a₁ + u.1)
    | ⟨2, _⟩ => fun u => pB (b₀ + u.1)
    | ⟨3, _⟩ => fun u => pB (b₁ + u.1)
    | ⟨4, _⟩ => fun u => pA (a₀ + u.1)
    | ⟨5, _⟩ => fun u => pA (a₁ + u.1)
  let Pb : Fin 6 → H → Fin S
    | ⟨0, _⟩ => fun u => pA (a₀ + u.1)
    | ⟨1, _⟩ => fun u => pA (a₁ + u.1)
    | ⟨2, _⟩ => fun u => pB (b₀ + u.1)
    | ⟨3, _⟩ => fun u => pB (b₁ + u.1)
    | ⟨4, _⟩ => fun u => pB (b₀ + u.1)
    | ⟨5, _⟩ => fun u => pB (b₁ + u.1)
  have hRa_label : ∃ tbl : (Fin 6 → Fin S) → ℂ, ∀ x, Ra psi'R x = tbl (fun i => Pa i (x i)) := by
    refine ⟨fun v => tblPsi' (v 0) (v 1) (v 2) (v 3) * tblPsi' (v 4) (v 5) (v 2) (v 3) *
        star (tblPsi' (v 0) (v 5) (v 2) (v 3)) * star (tblPsi' (v 4) (v 1) (v 2) (v 3)), fun x => ?_⟩
    dsimp only [Ra, qRa, Pa]; simp only [hpsi'R_tbl]
  have hRb_label : ∃ tbl : (Fin 6 → Fin S) → ℂ, ∀ x, Rb psi'R x = tbl (fun i => Pb i (x i)) := by
    refine ⟨fun v => tblPsi' (v 0) (v 1) (v 2) (v 3) * tblPsi' (v 0) (v 1) (v 4) (v 5) *
        star (tblPsi' (v 0) (v 1) (v 2) (v 5)) * star (tblPsi' (v 0) (v 1) (v 4) (v 3)), fun x => ?_⟩
    dsimp only [Rb, qRb, Pb]; simp only [hpsi'R_tbl]
  have hRa_delta : ∀ h : H, l2Norm (fun x : Fin 6 → H => Ra psiR x * star (Ra psiR (fun i => x i + h)) - 1) ≤ 4 * t := by
    intro h
    have hfun : (fun x : Fin 6 → H => Ra psiR x * star (Ra psiR (fun i => x i + h)) - 1) =
        (fun x : Fin 6 → H =>
          Ra (fun r => psiR r * star (psiR ((r.1.1 + h, r.1.2 + h), (r.2.1 + h, r.2.2 + h)))) x -
          Ra (fun r => rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)) x) := by
      ext x; rw [hRa_rho h x]; dsimp only [Ra, qRa]; simp only [star_mul', star_star]; ring
    rw [hfun]
    have hbd := hRa_sub
      (fun r => psiR r * star (psiR ((r.1.1 + h, r.1.2 + h), (r.2.1 + h, r.2.2 + h))))
      (fun r => rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1))
      (fun r => by rw [norm_mul, norm_star, hpsiR_norm, hpsiR_norm, mul_one])
      (fun r => by unfold rectProd; simp only [norm_mul, norm_star, hrho, mul_one])
    linarith [hpsi_delta h]
  have hRb_delta : ∀ h : H, l2Norm (fun x : Fin 6 → H => Rb psiR x * star (Rb psiR (fun i => x i + h)) - 1) ≤ 4 * t := by
    intro h
    have hfun : (fun x : Fin 6 → H => Rb psiR x * star (Rb psiR (fun i => x i + h)) - 1) =
        (fun x : Fin 6 → H =>
          Rb (fun r => psiR r * star (psiR ((r.1.1 + h, r.1.2 + h), (r.2.1 + h, r.2.2 + h)))) x -
          Rb (fun r => rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)) x) := by
      ext x; rw [hRb_rho h x]; dsimp only [Rb, qRb]; simp only [star_mul', star_star]; ring
    rw [hfun]
    have hbd := hRb_sub
      (fun r => psiR r * star (psiR ((r.1.1 + h, r.1.2 + h), (r.2.1 + h, r.2.2 + h))))
      (fun r => rectProd (rho h.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1))
      (fun r => by rw [norm_mul, norm_star, hpsiR_norm, hpsiR_norm, mul_one])
      (fun r => by unfold rectProd; simp only [norm_mul, norm_star, hrho, mul_one])
    linarith [hpsi_delta h]
  obtain ⟨H'a, Theta_a, hH'a_codim, hTa_norm, hTa_inv, hTa_err⟩ :=
    scalar_approx_quotient6 (p := p) hS (Ra psiR) (Ra psi'R) (hRa_norm psiR hpsiR_norm)
      (fun x => (hRa_norm psi'R hpsi'R_norm x).le) Pa hRa_label ht
      ((hRa_sub psiR psi'R hpsiR_norm hpsi'R_norm).trans (by linarith)) hRa_delta
  obtain ⟨H'b, Theta_b, hH'b_codim, hTb_norm, hTb_inv, hTb_err⟩ :=
    scalar_approx_quotient6 (p := p) hS (Rb psiR) (Rb psi'R) (hRb_norm psiR hpsiR_norm)
      (fun x => (hRb_norm psi'R hpsi'R_norm x).le) Pb hRb_label ht
      ((hRb_sub psiR psi'R hpsiR_norm hpsi'R_norm).trans (by linarith)) hRb_delta
  exact scalar_factor_from_thetas psiR psi'R hpsiR_norm ht hpsi_diff
    H'a H'b Theta_a Theta_b hH'a_codim hH'b_codim
    hTa_norm hTa_inv hTa_err hTb_norm hTb_inv hTb_err

private lemma betaVal_addEquiv {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (f : B × B → ℂ) :
    betaVal (fun z : A × A => f (e z.1, e z.2)) = betaVal f := by
  unfold betaVal
  rw [← avgR_equiv e.toEquiv]
  refine congrArg avgR (funext fun h => ?_)
  unfold box4
  congr 1
  let e4 : ((A × A) × (A × A)) ≃ ((B × B) × (B × B)) :=
    { toFun := fun w => ((e w.1.1, e w.1.2), (e w.2.1, e w.2.2))
      invFun := fun w => ((e.symm w.1.1, e.symm w.1.2), (e.symm w.2.1, e.symm w.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp }
  rw [← avg_equiv e4]
  refine congrArg avg (funext fun w => ?_)
  dsimp only [e4, Equiv.coe_fn_mk, rectProd, Tshift]
  simp only [map_add]; rfl

private lemma avgR_coset_indicator {p : ℕ} [Fact p.Prime] {G : Type*} [Fintype G]
    [AddCommGroup G] [Module (ZMod p) G] (H' : Submodule (ZMod p) G) (c₀ : G) (f : G → ℝ) :
    avgR (fun x : G => if x - c₀ ∈ H' then f x else 0) =
      ((Fintype.card H' : ℝ) / (Fintype.card G : ℝ)) * avgR (fun u : H' => f (c₀ + u.1)) := by
  unfold avgR
  have hsum : ∑ x : G, (if x - c₀ ∈ H' then f x else 0) = ∑ u : H', f (c₀ + u.1) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun (u : H') _ => c₀ + u.1) ?_ ?_ ?_ ?_).symm
    · intro u _
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [u.2]⟩
    · intro u₁ _ u₂ _ heq
      exact Subtype.ext (add_left_cancel heq)
    · intro x hx
      have hmem : x - c₀ ∈ H' := (Finset.mem_filter.mp hx).2
      exact ⟨⟨x - c₀, hmem⟩, Finset.mem_univ _, add_sub_cancel c₀ x⟩
    · intro _ _; rfl
  rw [hsum]
  have hH_pos : (0 : ℝ) < (Fintype.card H' : ℝ) := card_pos_real (α := H')
  field_simp [hH_pos.ne']

private lemma avg_coset_indicator {p : ℕ} [Fact p.Prime] {G : Type*} [Fintype G]
    [AddCommGroup G] [Module (ZMod p) G] (H' : Submodule (ZMod p) G) (c₀ : G) (f : G → ℂ) :
    avg (fun x : G => if x - c₀ ∈ H' then f x else 0) =
      Complex.ofReal ((Fintype.card H' : ℝ) / (Fintype.card G : ℝ)) * avg (fun u : H' => f (c₀ + u.1)) := by
  unfold avg
  have hsum : ∑ x : G, (if x - c₀ ∈ H' then f x else 0) = ∑ u : H', f (c₀ + u.1) := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_bij (fun (u : H') _ => c₀ + u.1) ?_ ?_ ?_ ?_).symm
    · intro u _
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [u.2]⟩
    · intro u₁ _ u₂ _ heq
      exact Subtype.ext (add_left_cancel heq)
    · intro x hx
      have hmem : x - c₀ ∈ H' := (Finset.mem_filter.mp hx).2
      exact ⟨⟨x - c₀, hmem⟩, Finset.mem_univ _, add_sub_cancel c₀ x⟩
    · intro _ _; rfl
  rw [hsum, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  have hH_pos : (0 : ℝ) < (Fintype.card H' : ℝ) := card_pos_real (α := H')
  congr 1
  field_simp [hH_pos.ne']

private lemma avgR_coset_prod_indicator {p : ℕ} [Fact p.Prime] {G : Type*} [Fintype G]
    [AddCommGroup G] [Module (ZMod p) G] (H' : Submodule (ZMod p) G) (a₀ b₀ : G) (F : G × G → ℝ) :
    avgR (fun z : G × G => if z.1 - a₀ ∈ H' ∧ z.2 - b₀ ∈ H' then F z else 0) =
      ((Fintype.card H' : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
        avgR (fun u : H' × H' => F (a₀ + u.1.1, b₀ + u.2.1)) := by
  rw [avgR_prod]
  have hsplit : (fun a : G => avgR (fun b : G => if a - a₀ ∈ H' ∧ b - b₀ ∈ H' then F (a, b) else 0)) =
      (fun a : G => if a - a₀ ∈ H' then
        avgR (fun b : G => if b - b₀ ∈ H' then F (a, b) else 0) else 0) := by
    ext a
    by_cases ha : a - a₀ ∈ H'
    · rw [if_pos ha]; congr 1; ext b; simp [ha]
    · rw [if_neg ha]
      have h0 : (fun b : G => if a - a₀ ∈ H' ∧ b - b₀ ∈ H' then F (a, b) else 0) = fun _ => 0 := by
        ext b; simp [ha]
      rw [h0, avgR_const]
  rw [hsplit, avgR_coset_indicator]
  simp_rw [avgR_coset_indicator, avgR_mul_left]
  rw [← avgR_prod (fun u : H' × H' => F (a₀ + u.1.1, b₀ + u.2.1))]; ring

private def sub_sub_map_equiv {p n : ℕ} [Fact p.Prime]
    (H : Submodule (ZMod p) (𝔽 p n)) (H'_sub : Submodule (ZMod p) H) :
    H'_sub ≃ₗ[ZMod p] (H'_sub.map H.subtype) :=
  { toFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
    invFun := fun v =>
      ⟨⟨v.1, by rcases v.2 with ⟨x, _, hx⟩; exact hx ▸ x.2⟩,
       by rcases v.2 with ⟨x, hx, hxeq⟩
          have : (⟨v.1, by exact hxeq ▸ x.2⟩ : H) = x := Subtype.ext hxeq.symm
          rwa [this]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private lemma scalar_box4_lb {p n : ℕ} [Fact p.Prime]
    (H : Submodule (ZMod p) (𝔽 p n)) (H'_sub : Submodule (ZMod p) H)
    (a₀ a₁ b₀ b₁ : 𝔽 p n)
    (phi : 𝔽 p n × 𝔽 p n → ℂ)
    (psiR Theta_star : (H × H) × (H × H) → ℂ)
    (d00 d01 d10 d11 : H × H → ℂ)
    (t : ℝ) (ht_small : t ≤ 1 / (2 : ℝ) ^ 120)
    (hphi : ∀ z, ‖phi z‖ = 1)
    (hpsiR_norm : ∀ r, ‖psiR r‖ = 1)
    (hT_norm : ∀ r, ‖Theta_star r‖ = 1)
    (hT_inv : ∀ (h : H'_sub) (r : (H × H) × (H × H)),
      Theta_star ((r.1.1 + h.1, r.1.2 + h.1), (r.2.1 + h.1, r.2.2 + h.1)) = Theta_star r)
    (hd_norm : ∀ q, ‖d00 q‖ = 1 ∧ ‖d01 q‖ = 1 ∧ ‖d10 q‖ = 1 ∧ ‖d11 q‖ = 1)
    (hedge_err : l2Norm (fun r => psiR r - Theta_star r *
      (d00 (r.1.1, r.2.1) * d01 (r.1.1, r.2.2) * d10 (r.1.2, r.2.1) * d11 (r.1.2, r.2.2))) ≤ 200 * t)
    (hpsi_delta_R : ∀ h : H, l2Norm (fun r : (H × H) × (H × H) =>
      psiR r * star (psiR ((r.1.1 + h, r.1.2 + h), (r.2.1 + h, r.2.2 + h))) -
      rectProd (fun z => phi z * star (phi (Tshift h.1 z)))
        (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)) ≤ t) :
    ∀ h : H'_sub,
      1 - 1604 * t ≤ box4 (fun q : H × H =>
        (phi (a₀ + q.1.1, b₀ + q.2.1) * star (d00 q)) *
        star (phi (a₀ + (q.1 + h.1).1, b₀ + (q.2 + h.1).1) * star (d00 (q.1 + h.1, q.2 + h.1)))) := by
  intro h
  let rho : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ := fun h' z => phi z * star (phi (Tshift h' z))
  let g00 : H × H → ℂ := fun q => phi (a₀ + q.1.1, b₀ + q.2.1) * star (d00 q)
  let g01 : H × H → ℂ := fun q => star (phi (a₀ + q.1.1, b₁ + q.2.1)) * star (d01 q)
  let g10 : H × H → ℂ := fun q => star (phi (a₁ + q.1.1, b₀ + q.2.1)) * star (d10 q)
  let g11 : H × H → ℂ := fun q => phi (a₁ + q.1.1, b₁ + q.2.1) * star (d11 q)
  have hg_norm : ∀ q : H × H, ‖g00 q‖ = 1 ∧ ‖g01 q‖ = 1 ∧ ‖g10 q‖ = 1 ∧ ‖g11 q‖ = 1 := fun q =>
    ⟨by dsimp only [g00]; rw [norm_mul, norm_star, hphi, (hd_norm q).1, mul_one],
     by dsimp only [g01]; rw [norm_mul, norm_star, norm_star, hphi, (hd_norm q).2.1, mul_one],
     by dsimp only [g10]; rw [norm_mul, norm_star, norm_star, hphi, (hd_norm q).2.2.1, mul_one],
     by dsimp only [g11]; rw [norm_mul, norm_star, hphi, (hd_norm q).2.2.2, mul_one]⟩
  let D : (H × H) × (H × H) → ℂ := fun r =>
    d00 (r.1.1, r.2.1) * d01 (r.1.1, r.2.2) * d10 (r.1.2, r.2.1) * d11 (r.1.2, r.2.2)
  let sh : (H × H) × (H × H) → (H × H) × (H × H) := fun r =>
    ((r.1.1 + h.1, r.1.2 + h.1), (r.2.1 + h.1, r.2.2 + h.1))
  let f00 : H × H → ℂ := fun q => g00 q * star (g00 (q.1 + h.1, q.2 + h.1))
  let f01 : H × H → ℂ := fun q => star (g01 q * star (g01 (q.1 + h.1, q.2 + h.1)))
  let f10 : H × H → ℂ := fun q => star (g10 q * star (g10 (q.1 + h.1, q.2 + h.1)))
  let f11 : H × H → ℂ := fun q => g11 q * star (g11 (q.1 + h.1, q.2 + h.1))
  have hmixed_prod : ∀ r : (H × H) × (H × H),
      f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2) =
      rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) *
        star (D r * star (D (sh r))) := fun r => by
    dsimp only [f00, f01, f10, f11, g00, g01, g10, g11, D, sh, rectProd, rho, Tshift]
    simp only [star_mul', star_star, Submodule.coe_add, add_assoc]
    ring
  have hmixed_err : l2Norm (fun r : (H × H) × (H × H) =>
      f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2) - 1) ≤
      401 * t := by
    have hD_norm : ∀ r, ‖D r‖ = 1 := fun r => by
      dsimp only [D]; simp only [norm_mul, (hd_norm _).1, (hd_norm _).2.1, (hd_norm _).2.2.1, (hd_norm _).2.2.2, mul_one]
    have hpt : ∀ r : (H × H) × (H × H),
        ‖f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2) - 1‖ ≤
        ‖Complex.ofReal ‖psiR r * star (psiR (sh r)) -
            rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)‖ +
         Complex.ofReal ‖psiR r - Theta_star r * D r‖ +
         Complex.ofReal ‖psiR (sh r) - Theta_star (sh r) * D (sh r)‖‖ := fun r => by
      rw [hmixed_prod r]
      have hstep1 : ‖rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) *
          star (D r * star (D (sh r))) - 1‖ =
          ‖rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) -
            (Theta_star r * D r) * star (Theta_star (sh r) * D (sh r))‖ := by
        have hTD : (Theta_star r * D r) * star (Theta_star (sh r) * D (sh r)) = D r * star (D (sh r)) := by
          rw [hT_inv h r, star_mul']
          calc _ = (Theta_star r * star (Theta_star r)) * (D r * star (D (sh r))) := by ring
            _ = D r * star (D (sh r)) := by rw [unit_mul_star (hT_norm r), one_mul]
        rw [hTD]
        have hDn : ‖D r * star (D (sh r))‖ = 1 := by rw [norm_mul, norm_star, hD_norm, hD_norm, mul_one]
        have hfac : rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) -
            D r * star (D (sh r)) =
            (D r * star (D (sh r))) *
              (rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) *
                star (D r * star (D (sh r))) - 1) := by
          calc _ = rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) *
                  ((D r * star (D (sh r))) * star (D r * star (D (sh r)))) - D r * star (D (sh r)) := by
                rw [unit_mul_star hDn, mul_one]
            _ = _ := by ring
        rw [hfac, norm_mul, hDn, one_mul]
      rw [hstep1]
      have htri : ‖rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) -
            (Theta_star r * D r) * star (Theta_star (sh r) * D (sh r))‖ ≤
          ‖psiR r * star (psiR (sh r)) -
            rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)‖ +
          ‖psiR r - Theta_star r * D r‖ + ‖psiR (sh r) - Theta_star (sh r) * D (sh r)‖ := by
        have h1 : ‖rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) -
              (Theta_star r * D r) * star (Theta_star (sh r) * D (sh r))‖ ≤
            ‖rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) -
              psiR r * star (psiR (sh r))‖ +
            ‖psiR r * star (psiR (sh r)) -
              (Theta_star r * D r) * star (Theta_star (sh r) * D (sh r))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hrev : ‖rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1) -
              psiR r * star (psiR (sh r))‖ =
            ‖psiR r * star (psiR (sh r)) -
              rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)‖ :=
          norm_sub_rev _ _
        have h2 : ‖psiR r * star (psiR (sh r)) -
              (Theta_star r * D r) * star (Theta_star (sh r) * D (sh r))‖ ≤
            ‖psiR r - Theta_star r * D r‖ + ‖psiR (sh r) - Theta_star (sh r) * D (sh r)‖ := by
          have hsp : psiR r * star (psiR (sh r)) - (Theta_star r * D r) * star (Theta_star (sh r) * D (sh r)) =
              (psiR r - Theta_star r * D r) * star (psiR (sh r)) +
              (Theta_star r * D r) * star (psiR (sh r) - Theta_star (sh r) * D (sh r)) := by
            rw [star_sub]; ring
          rw [hsp]
          calc _ ≤ ‖(psiR r - Theta_star r * D r) * star (psiR (sh r))‖ +
                   ‖(Theta_star r * D r) * star (psiR (sh r) - Theta_star (sh r) * D (sh r))‖ :=
                norm_add_le _ _
            _ = ‖psiR r - Theta_star r * D r‖ + ‖psiR (sh r) - Theta_star (sh r) * D (sh r)‖ := by
                simp only [norm_mul, norm_star, hpsiR_norm, hT_norm, hD_norm, mul_one, one_mul]
        linarith
      have hcast : Complex.ofReal ‖psiR r * star (psiR (sh r)) -
              rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)‖ +
            Complex.ofReal ‖psiR r - Theta_star r * D r‖ +
            Complex.ofReal ‖psiR (sh r) - Theta_star (sh r) * D (sh r)‖ =
          Complex.ofReal (‖psiR r * star (psiR (sh r)) -
              rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)‖ +
            ‖psiR r - Theta_star r * D r‖ + ‖psiR (sh r) - Theta_star (sh r) * D (sh r)‖) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact htri
    have hsh_l2 : l2Norm (fun r => psiR (sh r) - Theta_star (sh r) * D (sh r)) =
        l2Norm (fun r => psiR r - Theta_star r * D r) := by
      let eS : ((H × H) × (H × H)) ≃ ((H × H) × (H × H)) :=
        { toFun := sh
          invFun := fun r => ((r.1.1 - h.1, r.1.2 - h.1), (r.2.1 - h.1, r.2.2 - h.1))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp [sh]
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by simp [sh] }
      unfold l2Norm l2Sq
      exact congrArg Real.sqrt (avgR_equiv eS (fun r => ‖psiR r - Theta_star r * D r‖ ^ 2))
    have hofR : ∀ f : (H × H) × (H × H) → ℂ, l2Norm (fun r => Complex.ofReal ‖f r‖) = l2Norm f :=
      fun f => by unfold l2Norm l2Sq; congr 1; congr 1; ext r; simp
    have htri1 := (l2Norm_mono hpt).trans (l2Norm_add_le _ _)
    have htri2 := l2Norm_add_le
      (fun r : (H × H) × (H × H) => Complex.ofReal ‖psiR r * star (psiR (sh r)) -
        rectProd (rho h.1.1) (a₀ + r.1.1.1) (a₁ + r.1.2.1) (b₀ + r.2.1.1) (b₁ + r.2.2.1)‖)
      (fun r : (H × H) × (H × H) => Complex.ofReal ‖psiR r - Theta_star r * D r‖)
    rw [hofR, hofR] at htri2
    rw [hofR, hsh_l2] at htri1
    have hd1 := hpsi_delta_R h.1
    linarith
  have hre_lb : 1 - 401 * t ≤
      ‖avg (fun r : (H × H) × (H × H) =>
        f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2))‖ := by
    have hdiff_le : 1 - (avg (fun r : (H × H) × (H × H) =>
        f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2))).re ≤
        401 * t := by
      have h1 : 1 - (avg (fun r : (H × H) × (H × H) =>
          f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2))).re =
          (avg (fun r : (H × H) × (H × H) => 1 -
            f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2))).re := by
        rw [avg_sub, avg_const, Complex.sub_re, Complex.one_re]
      rw [h1]
      calc _ ≤ ‖avg (fun r : (H × H) × (H × H) => 1 -
              f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2))‖ :=
            Complex.re_le_norm _
        _ ≤ l2Norm (fun r : (H × H) × (H × H) => 1 -
              f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2)) :=
            norm_avg_le_l2Norm _
        _ = l2Norm (fun r : (H × H) × (H × H) =>
              f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2) - 1) :=
            l2Norm_sub_rev _ _
        _ ≤ 401 * t := hmixed_err
    linarith [Complex.re_le_norm (avg (fun r : (H × H) × (H × H) =>
      f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2)))]
  have hcs := rect_cauchy_schwarz f00 f01 f10 f11
  have hbf01 : box4 f01 ≤ 1 := box4_le_one fun q => by
    dsimp only [f01]; rw [norm_star, norm_mul, norm_star, (hg_norm _).2.1, (hg_norm _).2.1, mul_one]
  have hbf10 : box4 f10 ≤ 1 := box4_le_one fun q => by
    dsimp only [f10]; rw [norm_star, norm_mul, norm_star, (hg_norm _).2.2.1, (hg_norm _).2.2.1, mul_one]
  have hbf11 : box4 f11 ≤ 1 := box4_le_one fun q => by
    dsimp only [f11]; rw [norm_mul, norm_star, (hg_norm _).2.2.2, (hg_norm _).2.2.2, mul_one]
  have h401_nn : 0 ≤ 1 - 401 * t := by
    have : 401 * t ≤ 1 := by
      have h1 : (401 : ℝ) ≤ (2 : ℝ) ^ 120 := by norm_num
      have h2 : 401 * t ≤ 401 * (1 / (2 : ℝ) ^ 120) := mul_le_mul_of_nonneg_left ht_small (by norm_num)
      have h3 : 401 * (1 / (2 : ℝ) ^ 120) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; exact h1
      linarith
    linarith
  have hbern : 1 - 1604 * t ≤ (1 - 401 * t) ^ 4 := by
    set x := 401 * t
    have : (1 - x) ^ 4 - (1 - 4 * x) = x ^ 2 * ((x - 2) ^ 2 + 2) := by ring
    nlinarith [sq_nonneg x, sq_nonneg (x - 2)]
  have hpow : (1 - 401 * t) ^ 4 ≤ box4 f00 := by
    calc (1 - 401 * t) ^ 4
        ≤ ‖avg (fun r : (H × H) × (H × H) =>
            f00 (r.1.1, r.2.1) * star (f01 (r.1.1, r.2.2)) * star (f10 (r.1.2, r.2.1)) * f11 (r.1.2, r.2.2))‖ ^ 4 :=
          pow_le_pow_left₀ h401_nn hre_lb 4
      _ ≤ box4 f00 * box4 f01 * box4 f10 * box4 f11 := hcs
      _ ≤ box4 f00 * 1 * 1 * 1 := by
          have h0 := box4_nonneg f00
          have h1 := box4_nonneg f01
          have h2 := box4_nonneg f10
          have h3 := box4_nonneg f11
          have ha := mul_le_mul_of_nonneg_left hbf01 h0
          have hb := mul_le_mul ha hbf10 h2 (by linarith)
          exact mul_le_mul hb hbf11 h3 (by nlinarith)
      _ = box4 f00 := by ring
  exact hbern.trans hpow

private lemma scalar_local_assemble {p n S : ℕ} [Fact p.Prime]
    (hnear : NearCosetsProp p)
    (H' : Submodule (ZMod p) (𝔽 p n)) (a_star b_star : 𝔽 p n)
    (phi g00_G d00_G dtilde00 : 𝔽 p n × 𝔽 p n → ℂ)
    {α t : ℝ} (hα_pos : 0 < α) (ht_pos : 0 < t)
    (hdtilde_bd : ∀ z, ‖dtilde00 z‖ ≤ 1) (hdtilde_step : IsStep S dtilde00)
    (hg00_bd : ∀ x y : H', ‖g00_G (a_star + x.1, b_star + y.1)‖ ≤ 1)
    (hd00_norm : ∀ z : H' × H', ‖d00_G (a_star + z.1.1, b_star + z.2.1)‖ = 1)
    (hphi_eq : ∀ z : H' × H',
      phi (a_star + z.1.1, b_star + z.2.1) =
      d00_G (a_star + z.1.1, b_star + z.2.1) * g00_G (a_star + z.1.1, b_star + z.2.1))
    (hcb_le : 1 - cosetBeta H' a_star b_star g00_G ≤ 20000 * t / α)
    (hd_le : l2Sq (fun z : H' × H' =>
      d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)) ≤
      20000 * t / α) :
    ∃ v₀ : 𝔽 p n × 𝔽 p n → ℂ,
      (∀ z, ‖v₀ z‖ ≤ 1) ∧
      (∀ z, ¬ (z.1 - a_star ∈ H' ∧ z.2 - b_star ∈ H') → v₀ z = 0) ∧
      HasTestApprox v₀ 0 (S : ℝ) ∧
      l2Sq (fun z : H' × H' =>
        phi (a_star + z.1.1, b_star + z.2.1) - v₀ (a_star + z.1.1, b_star + z.2.1)) ≤
        10 ^ 9 * t / α := by
  obtain ⟨s₀, hs₀_test, hs₀_err⟩ := hnear n H' a_star b_star g00_G hg00_bd
  let v₀ : 𝔽 p n × 𝔽 p n → ℂ := fun z =>
    dtilde00 z * ((if z.1 - a_star ∈ H' then (1 : ℂ) else 0) *
                  (if z.2 - b_star ∈ H' then (1 : ℂ) else 0) * s₀ z)
  have hv₀_test : HasTestApprox v₀ 0 (S : ℝ) :=
    isStep_mul_isTest_hasTestApprox hdtilde_bd hdtilde_step
      (isTest_mul_left_right hs₀_test
        (a := fun x => if x - a_star ∈ H' then (1 : ℂ) else 0)
        (b := fun y => if y - b_star ∈ H' then (1 : ℂ) else 0)
        (fun x => by split_ifs <;> simp)
        (fun y => by split_ifs <;> simp))
  have hv₀_bd : ∀ z, ‖v₀ z‖ ≤ 1 := fun z => by
    dsimp only [v₀]
    rw [norm_mul, norm_mul, norm_mul]
    have h1 : ‖if z.1 - a_star ∈ H' then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    have h2 : ‖if z.2 - b_star ∈ H' then (1 : ℂ) else 0‖ ≤ 1 := by split_ifs <;> simp
    exact mul_le_one₀ (hdtilde_bd z) (by positivity)
      (mul_le_one₀ (mul_le_one₀ h1 (norm_nonneg _) h2) (norm_nonneg _) (isTest_norm_le_one hs₀_test z))
  have hv₀_supp : ∀ z, ¬ (z.1 - a_star ∈ H' ∧ z.2 - b_star ∈ H') → v₀ z = 0 := fun z hz => by
    dsimp only [v₀]
    by_cases h1 : z.1 - a_star ∈ H'
    · have h2 : z.2 - b_star ∉ H' := fun h2 => hz ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  have hlocal_err : l2Sq (fun z : H' × H' =>
      phi (a_star + z.1.1, b_star + z.2.1) - v₀ (a_star + z.1.1, b_star + z.2.1)) ≤
      10 ^ 9 * t / α := by
    have hsq_add : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by
      nlinarith [sq_nonneg (x - y)]
    have hpt : ∀ z : H' × H',
        ‖phi (a_star + z.1.1, b_star + z.2.1) - v₀ (a_star + z.1.1, b_star + z.2.1)‖ ^ 2 ≤
        2 * ‖g00_G (a_star + z.1.1, b_star + z.2.1) - s₀ (a_star + z.1.1, b_star + z.2.1)‖ ^ 2 +
        2 * ‖d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)‖ ^ 2 := fun z => by
      have hv0_on : v₀ (a_star + z.1.1, b_star + z.2.1) =
          dtilde00 (a_star + z.1.1, b_star + z.2.1) * s₀ (a_star + z.1.1, b_star + z.2.1) := by
        dsimp only [v₀]
        have h1 : (a_star + z.1.1) - a_star ∈ H' := by simp [z.1.2]
        have h2 : (b_star + z.2.1) - b_star ∈ H' := by simp [z.2.2]
        rw [if_pos h1, if_pos h2, one_mul, one_mul]
      have hsplit : phi (a_star + z.1.1, b_star + z.2.1) - v₀ (a_star + z.1.1, b_star + z.2.1) =
          d00_G (a_star + z.1.1, b_star + z.2.1) *
            (g00_G (a_star + z.1.1, b_star + z.2.1) - s₀ (a_star + z.1.1, b_star + z.2.1)) +
          (d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)) *
            s₀ (a_star + z.1.1, b_star + z.2.1) := by
        rw [hphi_eq z, hv0_on]; ring
      have hnorm_le : ‖phi (a_star + z.1.1, b_star + z.2.1) - v₀ (a_star + z.1.1, b_star + z.2.1)‖ ≤
          ‖g00_G (a_star + z.1.1, b_star + z.2.1) - s₀ (a_star + z.1.1, b_star + z.2.1)‖ +
          ‖d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)‖ := by
        rw [hsplit]
        calc _ ≤ ‖d00_G (a_star + z.1.1, b_star + z.2.1) *
                  (g00_G (a_star + z.1.1, b_star + z.2.1) - s₀ (a_star + z.1.1, b_star + z.2.1))‖ +
                 ‖(d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)) *
                  s₀ (a_star + z.1.1, b_star + z.2.1)‖ := norm_add_le _ _
          _ = ‖g00_G (a_star + z.1.1, b_star + z.2.1) - s₀ (a_star + z.1.1, b_star + z.2.1)‖ +
              ‖d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)‖ *
              ‖s₀ (a_star + z.1.1, b_star + z.2.1)‖ := by
              rw [norm_mul, norm_mul, hd00_norm z, one_mul]
          _ ≤ ‖g00_G (a_star + z.1.1, b_star + z.2.1) - s₀ (a_star + z.1.1, b_star + z.2.1)‖ +
              ‖d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)‖ * 1 := by
              gcongr; exact isTest_norm_le_one hs₀_test _
          _ = _ := by ring
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans (hsq_add _ _)
    have havg := avgR_mono hpt
    rw [avgR_add, avgR_mul_left, avgR_mul_left] at havg
    have hfinal : 2 * (8192 * (20000 * t / α)) + 2 * (20000 * t / α) ≤ 10 ^ 9 * t / α := by
      have : 2 * (8192 * (20000 * t / α)) + 2 * (20000 * t / α) = 327720000 * t / α := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith only [ht_pos]) hα_pos.le
    have hs₀_le : l2Sq (fun z : H' × H' =>
        g00_G (a_star + z.1.1, b_star + z.2.1) - s₀ (a_star + z.1.1, b_star + z.2.1)) ≤
        8192 * (20000 * t / α) := hs₀_err.trans (mul_le_mul_of_nonneg_left hcb_le (by norm_num))
    unfold l2Sq at hs₀_le hd_le ⊢
    linarith only [havg, hs₀_le, hd_le, hfinal]
  exact ⟨v₀, hv₀_bd, hv₀_supp, hv₀_test, hlocal_err⟩

private lemma scalar_local_approx {p n K : ℕ} [Fact p.Prime] (hK : 2 ≤ K)
    (hnear : NearCosetsProp p)
    {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1)
    (phi c c' : 𝔽 p n × 𝔽 p n → ℂ) (g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ) (m' : 𝔽 p n → ℂ)
    (hphi : ∀ z, ‖phi z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1) (hm' : ∀ d, ‖m' d‖ ≤ 1)
    (hbeta : spAlpha s α₀ ≤ betaVal (fun z => c z * m' (z.1 - z.2) * phi z))
    (hc'_bd : ∀ z, ‖c' z‖ ≤ 1) (hc'_step : IsStep K c')
    (hg_bd : ∀ h z, ‖g h z‖ ≤ 1) (hg_step : ∀ h, IsStep K (g h))
    (hc'_err : l2Norm (fun z => c z - c' z) ≤ spE s α₀)
    (hg_err : Real.sqrt (avgR (fun h =>
      l2Sq (fun z => phi z * star (phi (Tshift h z)) - g h z))) ≤ spE s α₀) :
    let G := 𝔽 p n
    let α := spAlpha s α₀
    let t := spT s α₀
    let e := spE s α₀
    let Q := max 1 (Nat.ceil (e⁻¹ ^ 2))
    let S := K ^ (2 * Q)
    let J := Nat.ceil ((32 * e⁻¹ ^ 2 + 144 * t⁻¹ ^ 2) * Real.log (2 * (S : ℝ)))
    let rho : G → G × G → ℂ := fun h z => phi z * star (phi (Tshift h z))
    let Z : G × G → ℝ := fun z' => avgR (fun h : G => ‖g h (Tshift (-h) z') - rho h (Tshift (-h) z')‖ ^ 2)
    ∃ (H' : Submodule (ZMod p) G) (a_star b_star : G) (v₀ : G × G → ℂ),
      Module.finrank (ZMod p) G - Module.finrank (ZMod p) H' ≤ J ∧
      (∀ z, ‖v₀ z‖ ≤ 1) ∧
      (∀ z, ¬ (z.1 - a_star ∈ H' ∧ z.2 - b_star ∈ H') → v₀ z = 0) ∧
      HasTestApprox v₀ 0 (S : ℝ) ∧
      α / 4 ≤ avgR (fun z : H' × H' => ‖m' ((a_star + z.1.1) - (b_star + z.2.1))‖ ^ 2) ∧
      avgR (fun z : H' × H' => Z (a_star + z.1.1, b_star + z.2.1)) ≤ 300 * e / α ^ 2 ∧
      l2Sq (fun z : H' × H' => phi (a_star + z.1.1, b_star + z.2.1) - v₀ (a_star + z.1.1, b_star + z.2.1)) ≤
        10 ^ 9 * t / α := by
  intro G α t e Q S J rho Z
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have ht_pos : 0 < t := spT_pos hs hα₀
  have he_pos : 0 < e := spE_pos hs hα₀
  have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
  have ht_small : t ≤ 1 / (2 : ℝ) ^ 120 := spT_le_one hs hα₀ hα₀1

  obtain ⟨H, a₀, a₁, b₀, b₁, psi, psi', pA, pB, tblPsi', hH_codim, hpsi_norm, hpsi'_norm,
    hpsi'_tbl, hRmass, hpsi_diff_R, hpsi_delta_R, hRZ⟩ :=
    scalar_choose_cosets hK hs hα₀ hα₀1 phi c c' g m' hphi hc hm' hbeta
      hc'_bd hc'_step hg_bd hg_step hc'_err hg_err
  let psiR : (H × H) × (H × H) → ℂ := fun r =>
    psi ((a₀ + r.1.1.1, a₁ + r.1.2.1), (b₀ + r.2.1.1, b₁ + r.2.2.1))
  let psi'R : (H × H) × (H × H) → ℂ := fun r =>
    psi' ((a₀ + r.1.1.1, a₁ + r.1.2.1), (b₀ + r.2.1.1, b₁ + r.2.2.1))
  have hrho_norm : ∀ h z, ‖rho h z‖ = 1 := fun h z => by
    dsimp only [rho]; rw [norm_mul, norm_star, hphi, hphi, mul_one]

  obtain ⟨H'_sub, a₁', b₁', Theta_star, d00, d01, d10, d11, hH'_sub_codim, hT_norm, hT_inv,
    hd_norm, hedge_err, hd00_err⟩ :=
    scalar_factor_quotients hS1 H a₀ a₁ b₀ b₁ psiR psi'R rho hrho_norm pA pB tblPsi'
      (fun r => hpsi_norm _) (fun r => hpsi'_norm _) (fun r => hpsi'_tbl _ _ _ _)
      ht_pos hpsi_diff_R hpsi_delta_R

  let g00 : H × H → ℂ := fun q => phi (a₀ + q.1.1, b₀ + q.2.1) * star (d00 q)
  have hg00_norm : ∀ q : H × H, ‖g00 q‖ = 1 := fun q => by
    dsimp only [g00]; rw [norm_mul, norm_star, hphi, (hd_norm q).1, mul_one]
  have hbox_lb : ∀ h : H'_sub,
      1 - 1604 * t ≤ box4 (fun q : H × H => g00 q * star (g00 (q.1 + h.1, q.2 + h.1))) :=
    scalar_box4_lb H H'_sub a₀ a₁ b₀ b₁ phi psiR Theta_star d00 d01 d10 d11 t ht_small
      hphi (fun r => hpsi_norm _) hT_norm hT_inv hd_norm hedge_err hpsi_delta_R

  let H' : Submodule (ZMod p) G := H'_sub.map H.subtype
  let eH' : H'_sub ≃ₗ[ZMod p] H' := sub_sub_map_equiv H H'_sub
  have hH'_codim : Module.finrank (ZMod p) G - Module.finrank (ZMod p) H' ≤ J := by
    have hfr_eq : Module.finrank (ZMod p) H' = Module.finrank (ZMod p) H'_sub :=
      LinearEquiv.finrank_eq eH'.symm
    have hle1 : Module.finrank (ZMod p) H ≤ Module.finrank (ZMod p) G := Submodule.finrank_le _
    have hle2 : Module.finrank (ZMod p) H'_sub ≤ Module.finrank (ZMod p) H := Submodule.finrank_le _
    have hadd : Module.finrank (ZMod p) G - Module.finrank (ZMod p) H' =
        (Module.finrank (ZMod p) G - Module.finrank (ZMod p) H) +
        (Module.finrank (ZMod p) H - Module.finrank (ZMod p) H'_sub) := by omega
    have hreal : ((Module.finrank (ZMod p) G - Module.finrank (ZMod p) H' : ℕ) : ℝ) ≤
        (32 * e⁻¹ ^ 2 + 144 * t⁻¹ ^ 2) * Real.log (2 * (S : ℝ)) := by
      rw [hadd, Nat.cast_add]; linarith
    exact Nat.le_ceil _ |> fun h => by
      have hcast : ((Module.finrank (ZMod p) G - Module.finrank (ZMod p) H' : ℕ) : ℝ) ≤ (J : ℝ) :=
        hreal.trans h
      exact_mod_cast hcast
  let g00_G : G × G → ℂ := fun z =>
    if h1 : z.1 - a₀ ∈ H then if h2 : z.2 - b₀ ∈ H then
      g00 (⟨z.1 - a₀, h1⟩, ⟨z.2 - b₀, h2⟩) else 0 else 0
  let d00_G : G × G → ℂ := fun z =>
    if h1 : z.1 - a₀ ∈ H then if h2 : z.2 - b₀ ∈ H then
      d00 (⟨z.1 - a₀, h1⟩, ⟨z.2 - b₀, h2⟩) else 0 else 0
  let dtilde00 : G × G → ℂ := fun z => psi' ((z.1, a₁ + a₁'.1), (z.2, b₁ + b₁'.1))
  have hg00_G_eq : ∀ (q : H × H) (z : H' × H'),
      g00_G (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1) =
      g00 (q.1 + (eH'.symm z.1).1, q.2 + (eH'.symm z.2).1) := fun q z => by
    have hz1 : z.1.1 ∈ H := by rcases z.1.2 with ⟨x, _, hx⟩; exact hx ▸ x.2
    have hz2 : z.2.1 ∈ H := by rcases z.2.2 with ⟨x, _, hx⟩; exact hx ▸ x.2
    have h1 : (a₀ + q.1.1 + z.1.1) - a₀ ∈ H := by
      have : (a₀ + q.1.1 + z.1.1) - a₀ = q.1.1 + z.1.1 := by abel
      rw [this]; exact H.add_mem q.1.2 hz1
    have h2 : (b₀ + q.2.1 + z.2.1) - b₀ ∈ H := by
      have : (b₀ + q.2.1 + z.2.1) - b₀ = q.2.1 + z.2.1 := by abel
      rw [this]; exact H.add_mem q.2.2 hz2
    dsimp only [g00_G]
    rw [dif_pos h1, dif_pos h2]
    congr 1; apply Prod.ext <;> apply Subtype.ext <;>
      · dsimp only; rw [Submodule.coe_add, add_assoc, add_sub_cancel_left]; rfl
  have hd00_G_eq : ∀ (q : H × H) (z : H' × H'),
      d00_G (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1) =
      d00 (q.1 + (eH'.symm z.1).1, q.2 + (eH'.symm z.2).1) := fun q z => by
    have hz1 : z.1.1 ∈ H := by rcases z.1.2 with ⟨x, _, hx⟩; exact hx ▸ x.2
    have hz2 : z.2.1 ∈ H := by rcases z.2.2 with ⟨x, _, hx⟩; exact hx ▸ x.2
    have h1 : (a₀ + q.1.1 + z.1.1) - a₀ ∈ H := by
      have : (a₀ + q.1.1 + z.1.1) - a₀ = q.1.1 + z.1.1 := by abel
      rw [this]; exact H.add_mem q.1.2 hz1
    have h2 : (b₀ + q.2.1 + z.2.1) - b₀ ∈ H := by
      have : (b₀ + q.2.1 + z.2.1) - b₀ = q.2.1 + z.2.1 := by abel
      rw [this]; exact H.add_mem q.2.2 hz2
    dsimp only [d00_G]
    rw [dif_pos h1, dif_pos h2]
    congr 1; apply Prod.ext <;> apply Subtype.ext <;>
      · dsimp only; rw [Submodule.coe_add, add_assoc, add_sub_cancel_left]; rfl
  have hcosetBeta_eq : ∀ q : H × H,
      cosetBeta H' (a₀ + q.1.1) (b₀ + q.2.1) g00_G =
      betaVal (fun z : H'_sub × H'_sub => g00 (q.1 + z.1.1, q.2 + z.2.1)) := fun q => by
    unfold cosetBeta
    rw [← betaVal_addEquiv eH'.toAddEquiv]
    congr 1; ext z
    have h1 := hg00_G_eq q (eH' z.1, eH' z.2)
    simpa [LinearEquiv.symm_apply_apply] using h1

  have hbeta_avg : 1 - 1604 * t ≤
      avgR (fun q : H × H => cosetBeta H' (a₀ + q.1.1) (b₀ + q.2.1) g00_G) := by
    simp_rw [hcosetBeta_eq]
    have hstep : ∀ h : H'_sub,
        1 - 1604 * t ≤ avgR (fun q : H × H =>
          box4 (fun z : H'_sub × H'_sub =>
            g00 (q.1 + z.1.1, q.2 + z.2.1) *
            star (g00 (q.1 + (z.1 + h).1, q.2 + (z.2 + h).1)))) := fun h => by
      have h1 := hbox_lb h
      have h2 := box4_le_avg_coset_box4 H'_sub
        (fun q : H × H => g00 q * star (g00 (q.1 + h.1, q.2 + h.1)))
      have heq : ∀ q : H × H,
          (fun z : H'_sub × H'_sub => g00 (q.1 + z.1.1, q.2 + z.2.1) *
            star (g00 (q.1 + z.1.1 + h.1, q.2 + z.2.1 + h.1))) =
          (fun z : H'_sub × H'_sub => g00 (q.1 + z.1.1, q.2 + z.2.1) *
            star (g00 (q.1 + (z.1 + h).1, q.2 + (z.2 + h).1))) := fun q => by
        ext z; simp [add_assoc]
      simp_rw [heq] at h2
      exact h1.trans h2
    have havg := avgR_mono hstep
    rw [avgR_const, avgR_comm] at havg
    exact havg

  let Wq : H × H → ℝ := fun q =>
    avgR (fun z : H' × H' => ‖m' ((a₀ + q.1.1 + z.1.1) - (b₀ + q.2.1 + z.2.1))‖ ^ 2)
  let F1 : H × H → ℝ := fun q =>
    (1 - cosetBeta H' (a₀ + q.1.1) (b₀ + q.2.1) g00_G) +
    l2Sq (fun z : H' × H' => d00_G (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1) -
      dtilde00 (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1))
  let F2 : H × H → ℝ := fun q =>
    avgR (fun z : H' × H' => Z (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1))
  have havg_H' : ∀ (Φ : H × H → ℝ),
      avgR (fun q : H × H => avgR (fun z : H' × H' => Φ (q.1 + (eH'.symm z.1).1, q.2 + (eH'.symm z.2).1))) =
      avgR Φ := fun Φ => by
    rw [avgR_comm]
    have hinner : ∀ z : H' × H',
        avgR (fun q : H × H => Φ (q.1 + (eH'.symm z.1).1, q.2 + (eH'.symm z.2).1)) = avgR Φ := fun z => by
      let eqv : (H × H) ≃ (H × H) :=
        { toFun := fun q => (q.1 + (eH'.symm z.1).1, q.2 + (eH'.symm z.2).1)
          invFun := fun q => (q.1 - (eH'.symm z.1).1, q.2 - (eH'.symm z.2).1)
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨_, _⟩ => by simp }
      exact avgR_equiv eqv Φ
    simp_rw [hinner]; rw [avgR_const]
  have hWq_avg : α / 2 ≤ avgR Wq := by
    have heq : avgR Wq = avgR (fun q : H × H => ‖m' ((a₀ + q.1.1) - (b₀ + q.2.1))‖ ^ 2) := by
      have hfun : Wq = fun q => avgR (fun z : H' × H' =>
          ‖m' ((a₀ + (q.1 + (eH'.symm z.1).1).1) - (b₀ + (q.2 + (eH'.symm z.2).1).1))‖ ^ 2) := by
        ext q; dsimp only [Wq]; congr 1; ext z
        have h1 : (eH'.symm z.1).1.1 = z.1.1 := rfl
        have h2 : (eH'.symm z.2).1.1 = z.2.1 := rfl
        simp [h1, h2, add_assoc]
      rw [hfun]; exact havg_H' (fun q => ‖m' ((a₀ + q.1.1) - (b₀ + q.2.1))‖ ^ 2)
    rw [heq]; exact hRmass
  let goodQ : H × H → Prop := fun q => α / 4 ≤ Wq q
  have hgoodQ_mass : α / 4 ≤ avgR (fun q : H × H => if goodQ q then (1 : ℝ) else 0) := by
    have hpt : ∀ q : H × H, Wq q ≤ (if goodQ q then (1 : ℝ) else 0) + α / 4 := fun q => by
      have hle1 : Wq q ≤ 1 := avgR_le_const fun z => by
        nlinarith [hm' ((a₀ + q.1.1 + z.1.1) - (b₀ + q.2.1 + z.2.1)),
          norm_nonneg (m' ((a₀ + q.1.1 + z.1.1) - (b₀ + q.2.1 + z.2.1)))]
      by_cases hg : goodQ q
      · rw [if_pos hg]; linarith
      · rw [if_neg hg]; dsimp only [goodQ] at hg; push Not at hg; linarith
    have havg := avgR_mono hpt
    rw [avgR_add, avgR_const] at havg
    linarith
  have hF1_nn : ∀ q : H × H, 0 ≤ F1 q := fun q => by
    dsimp only [F1]
    have hb1 : cosetBeta H' (a₀ + q.1.1) (b₀ + q.2.1) g00_G ≤ 1 := by
      rw [hcosetBeta_eq q]; exact betaVal_le_one fun _ => (hg00_norm _).le
    linarith [l2Sq_nonneg (f := fun z : H' × H' =>
      d00_G (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1) - dtilde00 (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1))]
  have hF1_avg : avgR (fun q : H × H => if goodQ q then F1 q else 0) ≤ 1605 * t := by
    have hle1 : avgR (fun q : H × H => if goodQ q then F1 q else 0) ≤ avgR F1 :=
      avgR_mono fun q => by split_ifs <;> [exact le_rfl; exact hF1_nn q]
    have hF1_eq : avgR F1 = (1 - avgR (fun q : H × H => cosetBeta H' (a₀ + q.1.1) (b₀ + q.2.1) g00_G)) +
        l2Sq (fun q : H × H => d00 q - psi'R ((q.1, a₁'), (q.2, b₁'))) := by
      dsimp only [F1]
      rw [avgR_add, avgR_sub, avgR_const]
      congr 1
      have hfun : (fun q : H × H => l2Sq (fun z : H' × H' =>
            d00_G (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1) - dtilde00 (a₀ + q.1.1 + z.1.1, b₀ + q.2.1 + z.2.1))) =
          (fun q : H × H => avgR (fun z : H' × H' =>
            ‖d00 (q.1 + (eH'.symm z.1).1, q.2 + (eH'.symm z.2).1) -
              psi'R (((q.1 + (eH'.symm z.1).1, a₁'), (q.2 + (eH'.symm z.2).1, b₁')))‖ ^ 2)) := by
        ext q; unfold l2Sq; congr 1; ext z
        dsimp only
        rw [hd00_G_eq q z]
        dsimp only [dtilde00, psi'R]
        have h1 : (eH'.symm z.1).1.1 = z.1.1 := rfl
        have h2 : (eH'.symm z.2).1.1 = z.2.1 := rfl
        simp [h1, h2, add_assoc]
      rw [hfun]; exact havg_H' (fun q => ‖d00 q - psi'R ((q.1, a₁'), (q.2, b₁'))‖ ^ 2)
    have hd_sq : l2Sq (fun q : H × H => d00 q - psi'R ((q.1, a₁'), (q.2, b₁'))) ≤ (50 * t) ^ 2 := by
      have h := pow_le_pow_left₀ (l2Norm_nonneg _) hd00_err 2
      rwa [l2Norm_sq] at h
    have h2500 : (50 * t) ^ 2 ≤ t := by
      have h1 : (2500 : ℝ) * t ≤ 1 := by
        have hc : (2500 : ℝ) ≤ (2 : ℝ) ^ 120 := by norm_num
        have h2 : 2500 * t ≤ 2500 * (1 / (2 : ℝ) ^ 120) := mul_le_mul_of_nonneg_left ht_small (by norm_num)
        have h3 : 2500 * (1 / (2 : ℝ) ^ 120) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; exact hc
        linarith
      nlinarith
    linarith
  have hF2_nn : ∀ q : H × H, 0 ≤ F2 q := fun q => avgR_nonneg fun _ => avgR_nonneg fun _ => sq_nonneg _
  have hF2_avg : avgR (fun q : H × H => if goodQ q then F2 q else 0) ≤ 24 * e / α := by
    have hle1 : avgR (fun q : H × H => if goodQ q then F2 q else 0) ≤ avgR F2 :=
      avgR_mono fun q => by split_ifs <;> [exact le_rfl; exact hF2_nn q]
    have hF2_eq : avgR F2 = avgR (fun q : H × H => Z (a₀ + q.1.1, b₀ + q.2.1)) := by
      have hfun : F2 = fun q => avgR (fun z : H' × H' =>
          Z (a₀ + (q.1 + (eH'.symm z.1).1).1, b₀ + (q.2 + (eH'.symm z.2).1).1)) := by
        ext q; dsimp only [F2]; congr 1; ext z
        have h1 : (eH'.symm z.1).1.1 = z.1.1 := rfl
        have h2 : (eH'.symm z.2).1.1 = z.2.1 := rfl
        simp [h1, h2, add_assoc]
      rw [hfun]; exact havg_H' (fun q => Z (a₀ + q.1.1, b₀ + q.2.1))
    linarith
  obtain ⟨q_star, hq_good, hq_F1, hq_F2⟩ := double_markov_avgR goodQ F1 F2 hF1_nn hF2_nn
    (by positivity : 0 < α / 4) (by positivity : 0 < 1605 * t) (by positivity : 0 < 24 * e / α)
    hgoodQ_mass hF1_avg hF2_avg
  let a_star : G := a₀ + q_star.1.1
  let b_star : G := b₀ + q_star.2.1
  have hF1_bd : F1 q_star ≤ 20000 * t / α := by
    have heq : 3 * (1605 * t) / (α / 4) = 19260 * t / α := by field_simp [hα_pos.ne']; ring
    rw [heq] at hq_F1
    have hle : 19260 * t / α ≤ 20000 * t / α :=
      div_le_div_of_nonneg_right (by linarith) hα_pos.le
    exact hq_F1.trans hle
  have hF2_bd : F2 q_star ≤ 300 * e / α ^ 2 := by
    have heq : 3 * (24 * e / α) / (α / 4) = 288 * e / α ^ 2 := by field_simp [hα_pos.ne']; ring
    rw [heq] at hq_F2
    have hle : 288 * e / α ^ 2 ≤ 300 * e / α ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg α)
    exact hq_F2.trans hle

  have hdtilde_step : IsStep S dtilde00 :=
    ⟨pA, pB, fun i j => tblPsi' i (pA (a₁ + a₁'.1)) j (pB (b₁ + b₁'.1)),
      fun a b => by dsimp only [dtilde00]; exact hpsi'_tbl a (a₁ + a₁'.1) b (b₁ + b₁'.1)⟩
  have hcb_le : 1 - cosetBeta H' a_star b_star g00_G ≤ 20000 * t / α := by
    have hnn : 0 ≤ l2Sq (fun z : H' × H' =>
        d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)) :=
      l2Sq_nonneg _
    dsimp only [F1] at hF1_bd
    dsimp only [a_star, b_star] at hnn ⊢
    linarith only [hF1_bd, hnn]
  have hd_le : l2Sq (fun z : H' × H' =>
      d00_G (a_star + z.1.1, b_star + z.2.1) - dtilde00 (a_star + z.1.1, b_star + z.2.1)) ≤
      20000 * t / α := by
    have hnn : 0 ≤ 1 - cosetBeta H' a_star b_star g00_G := by
      dsimp only [a_star, b_star]; rw [hcosetBeta_eq q_star]
      have hle1 := betaVal_le_one
        (g := fun z : H'_sub × H'_sub => g00 (q_star.1 + z.1.1, q_star.2 + z.2.1))
        (fun _ => (hg00_norm _).le)
      linarith only [hle1]
    dsimp only [F1] at hF1_bd
    dsimp only [a_star, b_star] at hnn ⊢
    linarith only [hF1_bd, hnn]
  have hphi_eq : ∀ z : H' × H',
      phi (a_star + z.1.1, b_star + z.2.1) =
      d00_G (a_star + z.1.1, b_star + z.2.1) * g00_G (a_star + z.1.1, b_star + z.2.1) := fun z => by
    dsimp only [a_star, b_star]
    rw [hg00_G_eq q_star z, hd00_G_eq q_star z]
    dsimp only [g00]
    have h1 : (eH'.symm z.1).1.1 = z.1.1 := rfl
    have h2 : (eH'.symm z.2).1.1 = z.2.1 := rfl
    have hdu := unit_mul_star (hd_norm (q_star.1 + (eH'.symm z.1).1, q_star.2 + (eH'.symm z.2).1)).1
    calc phi (a₀ + q_star.1.1 + z.1.1, b₀ + q_star.2.1 + z.2.1)
        = phi (a₀ + (q_star.1 + (eH'.symm z.1).1).1, b₀ + (q_star.2 + (eH'.symm z.2).1).1) * 1 := by
          simp [h1, h2, add_assoc]
      _ = phi (a₀ + (q_star.1 + (eH'.symm z.1).1).1, b₀ + (q_star.2 + (eH'.symm z.2).1).1) *
            (d00 (q_star.1 + (eH'.symm z.1).1, q_star.2 + (eH'.symm z.2).1) *
             star (d00 (q_star.1 + (eH'.symm z.1).1, q_star.2 + (eH'.symm z.2).1))) := by rw [hdu]
      _ = _ := by ring
  obtain ⟨v₀, hv₀_bd, hv₀_supp, hv₀_test, hlocal_err⟩ :=
    scalar_local_assemble hnear H' a_star b_star phi g00_G d00_G dtilde00 hα_pos ht_pos
      (fun z => (hpsi'_norm _).le) hdtilde_step
      (fun x y => by
        have heq := hg00_G_eq q_star (x, y)
        dsimp only [a_star, b_star]; rw [heq]; exact (hg00_norm _).le)
      (fun z => by dsimp only [a_star, b_star]; rw [hd00_G_eq q_star z]; exact (hd_norm _).1)
      hphi_eq hcb_le hd_le
  exact ⟨H', a_star, b_star, v₀, hH'_codim, hv₀_bd, hv₀_supp, hv₀_test, hq_good, hF2_bd, hlocal_err⟩

private lemma scalar_transport_step {p n K : ℕ} [Fact p.Prime] (hK : 2 ≤ K)
    (hnear : NearCosetsProp p)
    {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1)
    (phi c c' : 𝔽 p n × 𝔽 p n → ℂ) (g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ) (m' : 𝔽 p n → ℂ)
    (hphi : ∀ z, ‖phi z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1) (hm' : ∀ d, ‖m' d‖ ≤ 1)
    (hbeta : spAlpha s α₀ ≤ betaVal (fun z => c z * m' (z.1 - z.2) * phi z))
    (hc'_bd : ∀ z, ‖c' z‖ ≤ 1) (hc'_step : IsStep K c')
    (hg_bd : ∀ h z, ‖g h z‖ ≤ 1) (hg_step : ∀ h, IsStep K (g h))
    (hc'_err : l2Norm (fun z => c z - c' z) ≤ spE s α₀)
    (hg_err : Real.sqrt (avgR (fun h =>
      l2Sq (fun z => phi z * star (phi (Tshift h z)) - g h z))) ≤ spE s α₀) :
    let G := 𝔽 p n
    let α := spAlpha s α₀
    let t := spT s α₀
    let e := spE s α₀
    let Q := max 1 (Nat.ceil (e⁻¹ ^ 2))
    let S := K ^ (2 * Q)
    let J := Nat.ceil ((32 * e⁻¹ ^ 2 + 144 * t⁻¹ ^ 2) * Real.log (2 * (S : ℝ)))
    ∃ (D₀ : Set G) (q : ℝ) (v₁ : G × G → ℂ),
      ((p : ℝ) ^ J)⁻¹ ≤ q ∧ q ≤ 1 ∧
      (∀ z, ‖v₁ z‖ ≤ 1) ∧
      (∀ z, z.1 - z.2 ∉ D₀ → v₁ z = 0) ∧
      HasTestApprox (fun z => m' (z.1 - z.2) * v₁ z) 0 ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ)) ∧
      q * (α / 4) ≤ avgR (fun d : G => if d ∈ D₀ then ‖m' d‖ ^ 2 else 0) ∧
      avgR (fun z : G × G => if z.1 - z.2 ∈ D₀ then ‖phi z - v₁ z‖ ^ 2 else 0) ≤
        q * (2 * 10 ^ 9 * t / α + 600 * e / α ^ 2) := by
  intro G α t e Q S J
  obtain ⟨H', a_star, b_star, v₀, hH'_codim, hv₀_bd, hv₀_supp, hv₀_test, hC'mass, hC'Z, hC'err⟩ :=
    scalar_local_approx hK hnear hs hα₀ hα₀1 phi c c' g m' hphi hc hm' hbeta
      hc'_bd hc'_step hg_bd hg_step hc'_err hg_err
  let D₀ : Set G := {d | d - (a_star - b_star) ∈ H'}
  let q : ℝ := (Fintype.card H' : ℝ) / (Fintype.card G : ℝ)
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real (α := G)
  have hH'_pos : (0 : ℝ) < (Fintype.card H' : ℝ) := card_pos_real (α := H')
  have hq_pos : 0 < q := div_pos hH'_pos hG_pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hq_inv_le : q⁻¹ ≤ (p : ℝ) ^ J := by
    have hcG : Fintype.card G = p ^ Module.finrank (ZMod p) G := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := G), ZMod.card]
    have hcH' : Fintype.card H' = p ^ Module.finrank (ZMod p) H' := by
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := H'), ZMod.card]
    have hle : Module.finrank (ZMod p) H' ≤ Module.finrank (ZMod p) G := Submodule.finrank_le _
    have hratio : q⁻¹ = (p : ℝ) ^ (Module.finrank (ZMod p) G - Module.finrank (ZMod p) H') := by
      dsimp only [q]
      rw [inv_div, hcG, hcH', Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv,
          ← pow_sub₀ (p : ℝ) (by positivity : (p : ℝ) ≠ 0) hle]
    rw [hratio]
    exact pow_le_pow_right₀ hp_ge1 hH'_codim
  have hq_ge : ((p : ℝ) ^ J)⁻¹ ≤ q := by
    have h1 := (inv_le_inv₀ (by positivity : 0 < (p : ℝ) ^ J) (inv_pos.mpr hq_pos)).mpr hq_inv_le
    rwa [inv_inv] at h1
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]; rw [div_le_one hG_pos]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

  let v₁ : G × G → ℂ := fun z => Complex.ofReal (q⁻¹) * avg (fun h : G => g h z * v₀ (Tshift h z))
  have hT_mem : ∀ (z : G × G) (h : G),
      ((Tshift h z).1 - a_star ∈ H' ∧ (Tshift h z).2 - b_star ∈ H') ↔
      (z.1 - z.2 ∈ D₀ ∧ h - (a_star - z.1) ∈ H') := fun z h => by
    constructor
    · rintro ⟨h1, h2⟩
      dsimp only [Tshift] at h1 h2
      refine ⟨?_, ?_⟩
      · show (z.1 - z.2) - (a_star - b_star) ∈ H'
        have : (z.1 - z.2) - (a_star - b_star) = (z.1 + h - a_star) - (z.2 + h - b_star) := by abel
        rw [this]; exact H'.sub_mem h1 h2
      · have : h - (a_star - z.1) = z.1 + h - a_star := by abel
        rw [this]; exact h1
    · rintro ⟨hD, hh⟩
      have hD' : (z.1 - z.2) - (a_star - b_star) ∈ H' := hD
      dsimp only [Tshift]
      refine ⟨?_, ?_⟩
      · have : z.1 + h - a_star = h - (a_star - z.1) := by abel
        rw [this]; exact hh
      · have : z.2 + h - b_star = (h - (a_star - z.1)) - ((z.1 - z.2) - (a_star - b_star)) := by abel
        rw [this]; exact H'.sub_mem hh hD'
  have hv₁_supp : ∀ z : G × G, z.1 - z.2 ∉ D₀ → v₁ z = 0 := fun z hz => by
    dsimp only [v₁]
    have h0 : ∀ h : G, g h z * v₀ (Tshift h z) = 0 := fun h => by
      have hnot : ¬ ((Tshift h z).1 - a_star ∈ H' ∧ (Tshift h z).2 - b_star ∈ H') := fun hmem =>
        hz ((hT_mem z h).mp hmem).1
      rw [hv₀_supp (Tshift h z) hnot, mul_zero]
    simp_rw [h0, avg_const, mul_zero]
  have hv₁_on : ∀ z : G × G, z.1 - z.2 ∈ D₀ →
      v₁ z = avg (fun u : H' => g (a_star - z.1 + u.1) z * v₀ (Tshift (a_star - z.1 + u.1) z)) := fun z hz => by
    dsimp only [v₁]
    have hmask : (fun h : G => g h z * v₀ (Tshift h z)) =
        (fun h : G => if h - (a_star - z.1) ∈ H' then g h z * v₀ (Tshift h z) else 0) := by
      ext h
      by_cases hh : h - (a_star - z.1) ∈ H'
      · rw [if_pos hh]
      · rw [if_neg hh]
        have hnot : ¬ ((Tshift h z).1 - a_star ∈ H' ∧ (Tshift h z).2 - b_star ∈ H') := fun hmem =>
          hh ((hT_mem z h).mp hmem).2
        rw [hv₀_supp (Tshift h z) hnot, mul_zero]
    rw [hmask, avg_coset_indicator H' (a_star - z.1), ← mul_assoc, ← Complex.ofReal_mul]
    have h1 : q⁻¹ * ((Fintype.card H' : ℝ) / (Fintype.card G : ℝ)) = 1 := inv_mul_cancel₀ hq_pos.ne'
    rw [h1, Complex.ofReal_one, one_mul]
  have hv₁_bd : ∀ z : G × G, ‖v₁ z‖ ≤ 1 := fun z => by
    by_cases hz : z.1 - z.2 ∈ D₀
    · rw [hv₁_on z hz]
      refine (norm_avg_le _).trans (avgR_le_const fun u => ?_)
      rw [norm_mul]; exact mul_le_one₀ (hg_bd _ _) (norm_nonneg _) (hv₀_bd _)
    · rw [hv₁_supp z hz, norm_zero]; norm_num

  have hv₁_test : HasTestApprox (fun z => m' (z.1 - z.2) * v₁ z) 0 ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ)) := by
    have hstep_h : ∀ h : G, HasTestApprox (fun z => g h z * v₀ (Tshift h z)) 0 ((K : ℝ) * (S : ℝ)) :=
      fun h => hasTestApprox_mul_isStep (hg_bd h) (hg_step h) (hasTestApprox_translate hv₀_test h)
    have havg_t := hasTestApprox_avg hstep_h
    have hsmul := hasTestApprox_smul (Complex.ofReal (q⁻¹)) havg_t
    rw [mul_zero, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)] at hsmul
    have hdiag := hasTestApprox_mul_diag hm' hsmul
    refine hasTestApprox_mono hdiag le_rfl ?_
    have hKS_nn : 0 ≤ (K : ℝ) * (S : ℝ) := by positivity
    calc q⁻¹ * ((K : ℝ) * (S : ℝ)) ≤ (p : ℝ) ^ J * ((K : ℝ) * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right hq_inv_le hKS_nn
      _ = (p : ℝ) ^ J * (K : ℝ) * (S : ℝ) := by ring

  have hremoved_mass : q * (α / 4) ≤ avgR (fun d : G => if d ∈ D₀ then ‖m' d‖ ^ 2 else 0) := by
    have heq1 : avgR (fun d : G => if d ∈ D₀ then ‖m' d‖ ^ 2 else 0) =
        q * avgR (fun u : H' => ‖m' ((a_star - b_star) + u.1)‖ ^ 2) :=
      avgR_coset_indicator H' (a_star - b_star) (fun d => ‖m' d‖ ^ 2)
    have heq2 : avgR (fun u : H' => ‖m' ((a_star - b_star) + u.1)‖ ^ 2) =
        avgR (fun z : H' × H' => ‖m' ((a_star + z.1.1) - (b_star + z.2.1))‖ ^ 2) := by
      rw [avgR_prod]
      have hinner : ∀ x : H',
          avgR (fun y : H' => ‖m' ((a_star + x.1) - (b_star + y.1))‖ ^ 2) =
          avgR (fun u : H' => ‖m' ((a_star - b_star) + u.1)‖ ^ 2) := fun x => by
        let eqv : H' ≃ H' :=
          { toFun := fun y => x - y
            invFun := fun u => x - u
            left_inv := fun y => sub_sub_cancel x y
            right_inv := fun u => sub_sub_cancel x u }
        rw [← avgR_equiv eqv (fun u : H' => ‖m' ((a_star - b_star) + u.1)‖ ^ 2)]
        congr 1; ext y
        have : (a_star + x.1) - (b_star + y.1) = (a_star - b_star) + (x - y).1 := by
          simp only [AddSubgroupClass.coe_sub]; abel
        rw [this]; rfl
      simp_rw [hinner, avgR_const]
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left hC'mass hq_pos.le

  have htrans_err : avgR (fun z : G × G => if z.1 - z.2 ∈ D₀ then ‖phi z - v₁ z‖ ^ 2 else 0) ≤
      q * (2 * 10 ^ 9 * t / α + 600 * e / α ^ 2) := by
    have hpt_z : ∀ z : G × G,
        (if z.1 - z.2 ∈ D₀ then ‖phi z - v₁ z‖ ^ 2 else 0) ≤
        q⁻¹ * avgR (fun h : G =>
          if (Tshift h z).1 - a_star ∈ H' ∧ (Tshift h z).2 - b_star ∈ H' then
            ‖phi z - g h z * v₀ (Tshift h z)‖ ^ 2 else 0) := fun z => by
      by_cases hz : z.1 - z.2 ∈ D₀
      · rw [if_pos hz, hv₁_on z hz]
        have hdiff : phi z - avg (fun u : H' => g (a_star - z.1 + u.1) z * v₀ (Tshift (a_star - z.1 + u.1) z)) =
            avg (fun u : H' => phi z - g (a_star - z.1 + u.1) z * v₀ (Tshift (a_star - z.1 + u.1) z)) := by
          rw [avg_sub, avg_const]
        rw [hdiff]
        have hjens : ‖avg (fun u : H' => phi z - g (a_star - z.1 + u.1) z * v₀ (Tshift (a_star - z.1 + u.1) z))‖ ^ 2 ≤
            avgR (fun u : H' => ‖phi z - g (a_star - z.1 + u.1) z * v₀ (Tshift (a_star - z.1 + u.1) z)‖ ^ 2) :=
          norm_avg_sq_le_l2Sq _
        have hcos : avgR (fun h : G =>
              if (Tshift h z).1 - a_star ∈ H' ∧ (Tshift h z).2 - b_star ∈ H' then
                ‖phi z - g h z * v₀ (Tshift h z)‖ ^ 2 else 0) =
            q * avgR (fun u : H' => ‖phi z - g (a_star - z.1 + u.1) z * v₀ (Tshift (a_star - z.1 + u.1) z)‖ ^ 2) := by
          have hcond : (fun h : G =>
                if (Tshift h z).1 - a_star ∈ H' ∧ (Tshift h z).2 - b_star ∈ H' then
                  ‖phi z - g h z * v₀ (Tshift h z)‖ ^ 2 else 0) =
              (fun h : G => if h - (a_star - z.1) ∈ H' then ‖phi z - g h z * v₀ (Tshift h z)‖ ^ 2 else 0) := by
            ext h; simp [hT_mem z h, hz]
          rw [hcond]
          exact avgR_coset_indicator H' (a_star - z.1) (fun h => ‖phi z - g h z * v₀ (Tshift h z)‖ ^ 2)
        rw [hcos, ← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
        exact hjens
      · rw [if_neg hz]
        exact mul_nonneg (inv_nonneg.mpr hq_pos.le)
          (avgR_nonneg fun _ => by split_ifs <;> positivity)
    have hstep1 := avgR_mono hpt_z
    rw [avgR_mul_left, avgR_comm] at hstep1
    have hshift_h : ∀ h : G,
        avgR (fun z : G × G =>
          if (Tshift h z).1 - a_star ∈ H' ∧ (Tshift h z).2 - b_star ∈ H' then
            ‖phi z - g h z * v₀ (Tshift h z)‖ ^ 2 else 0) ≤
        avgR (fun z' : G × G =>
          if z'.1 - a_star ∈ H' ∧ z'.2 - b_star ∈ H' then
            2 * ‖phi z' - v₀ z'‖ ^ 2 +
            2 * ‖g h (Tshift (-h) z') - (phi (Tshift (-h) z') * star (phi (Tshift h (Tshift (-h) z'))))‖ ^ 2
          else 0) := fun h => by
      let eT : (G × G) ≃ (G × G) :=
        { toFun := Tshift h
          invFun := Tshift (-h)
          left_inv := fun z => by apply Prod.ext <;> dsimp [Tshift] <;> abel
          right_inv := fun z => by apply Prod.ext <;> dsimp [Tshift] <;> abel }
      rw [← avgR_equiv eT.symm]
      refine avgR_mono fun z' => ?_
      have hTeq : Tshift h (eT.symm z') = z' := eT.apply_symm_apply z'
      rw [hTeq]
      split_ifs with hmem
      · set z := Tshift (-h) z'
        have hTz : Tshift h z = z' := hTeq
        set rho_hz := phi z * star (phi (Tshift h z))
        have hphi_id : phi z = rho_hz * phi z' := by
          dsimp only [rho_hz]; rw [hTz]
          calc phi z = phi z * 1 := (mul_one _).symm
            _ = phi z * (star (phi z') * phi z') := by rw [unit_star_mul (hphi z')]
            _ = phi z * star (phi z') * phi z' := by ring
        have hsplit : phi z - g h z * v₀ z' =
            rho_hz * (phi z' - v₀ z') + (rho_hz - g h z) * v₀ z' := by
          rw [hphi_id]; ring
        have hrho_n : ‖rho_hz‖ = 1 := by
          dsimp only [rho_hz]; rw [norm_mul, norm_star, hphi, hphi, mul_one]
        have hnorm_le : ‖phi z - g h z * v₀ z'‖ ≤ ‖phi z' - v₀ z'‖ + ‖g h z - rho_hz‖ := by
          rw [hsplit]
          calc _ ≤ ‖rho_hz * (phi z' - v₀ z')‖ + ‖(rho_hz - g h z) * v₀ z'‖ := norm_add_le _ _
            _ = ‖phi z' - v₀ z'‖ + ‖rho_hz - g h z‖ * ‖v₀ z'‖ := by
                rw [norm_mul rho_hz, norm_mul (rho_hz - g h z), hrho_n, one_mul]
            _ ≤ ‖phi z' - v₀ z'‖ + ‖rho_hz - g h z‖ * 1 := by gcongr; exact hv₀_bd z'
            _ = ‖phi z' - v₀ z'‖ + ‖g h z - rho_hz‖ := by rw [mul_one, norm_sub_rev rho_hz (g h z)]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        have h2sq : (‖phi z' - v₀ z'‖ + ‖g h z - rho_hz‖) ^ 2 ≤
            2 * ‖phi z' - v₀ z'‖ ^ 2 + 2 * ‖g h z - rho_hz‖ ^ 2 := by
          nlinarith [sq_nonneg (‖phi z' - v₀ z'‖ - ‖g h z - rho_hz‖)]
        exact hsq.trans h2sq
      · exact le_rfl
    have hstep2 : avgR (fun z : G × G => if z.1 - z.2 ∈ D₀ then ‖phi z - v₁ z‖ ^ 2 else 0) ≤
        q⁻¹ * avgR (fun z' : G × G =>
          if z'.1 - a_star ∈ H' ∧ z'.2 - b_star ∈ H' then
            2 * ‖phi z' - v₀ z'‖ ^ 2 +
            2 * avgR (fun h : G => ‖g h (Tshift (-h) z') - (phi (Tshift (-h) z') * star (phi (Tshift h (Tshift (-h) z'))))‖ ^ 2)
          else 0) := by
      have havg2 := (avgR_mono hshift_h).trans_eq (avgR_comm _)
      have hinner_z' : ∀ z' : G × G,
          avgR (fun h : G =>
            if z'.1 - a_star ∈ H' ∧ z'.2 - b_star ∈ H' then
              2 * ‖phi z' - v₀ z'‖ ^ 2 +
              2 * ‖g h (Tshift (-h) z') - (phi (Tshift (-h) z') * star (phi (Tshift h (Tshift (-h) z'))))‖ ^ 2
            else 0) =
          if z'.1 - a_star ∈ H' ∧ z'.2 - b_star ∈ H' then
            2 * ‖phi z' - v₀ z'‖ ^ 2 +
            2 * avgR (fun h : G => ‖g h (Tshift (-h) z') - (phi (Tshift (-h) z') * star (phi (Tshift h (Tshift (-h) z'))))‖ ^ 2)
          else 0 := fun z' => by
        by_cases hmem : z'.1 - a_star ∈ H' ∧ z'.2 - b_star ∈ H'
        · simp only [if_pos hmem, avgR_add, avgR_const, avgR_mul_left]
        · simp only [if_neg hmem, avgR_const]
      simp_rw [hinner_z'] at havg2
      exact hstep1.trans (mul_le_mul_of_nonneg_left havg2 (inv_nonneg.mpr hq_pos.le))
    rw [avgR_coset_prod_indicator H' a_star b_star] at hstep2
    have hq_simp : q⁻¹ * (((Fintype.card H' : ℝ) / (Fintype.card G : ℝ)) ^ 2 *
        avgR (fun u : H' × H' =>
          2 * ‖phi (a_star + u.1.1, b_star + u.2.1) - v₀ (a_star + u.1.1, b_star + u.2.1)‖ ^ 2 +
          2 * avgR (fun h : G => ‖g h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) -
            (phi (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) *
             star (phi (Tshift h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)))))‖ ^ 2))) =
        q * (2 * l2Sq (fun u : H' × H' => phi (a_star + u.1.1, b_star + u.2.1) - v₀ (a_star + u.1.1, b_star + u.2.1)) +
          2 * avgR (fun u : H' × H' => avgR (fun h : G =>
            ‖g h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) -
              (phi (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) *
               star (phi (Tshift h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)))))‖ ^ 2))) := by
      dsimp only [l2Sq]
      rw [avgR_add, avgR_mul_left, avgR_mul_left]
      have hqq : q⁻¹ * q ^ 2 = q := by field_simp [hq_pos.ne']
      rw [← mul_assoc, hqq]
    rw [hq_simp] at hstep2
    have hbd2 : 2 * l2Sq (fun u : H' × H' => phi (a_star + u.1.1, b_star + u.2.1) - v₀ (a_star + u.1.1, b_star + u.2.1)) +
        2 * avgR (fun u : H' × H' => avgR (fun h : G =>
          ‖g h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) -
            (phi (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) *
             star (phi (Tshift h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)))))‖ ^ 2)) ≤
        2 * 10 ^ 9 * t / α + 600 * e / α ^ 2 := by
      have h1 : 2 * l2Sq (fun u : H' × H' => phi (a_star + u.1.1, b_star + u.2.1) - v₀ (a_star + u.1.1, b_star + u.2.1)) ≤
          2 * (10 ^ 9 * t / α) := mul_le_mul_of_nonneg_left hC'err (by norm_num)
      have h2 : 2 * avgR (fun u : H' × H' => avgR (fun h : G =>
          ‖g h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) -
            (phi (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)) *
             star (phi (Tshift h (Tshift (-h) (a_star + u.1.1, b_star + u.2.1)))))‖ ^ 2)) ≤
          2 * (300 * e / α ^ 2) := mul_le_mul_of_nonneg_left hC'Z (by norm_num)
      have hrew : 2 * (10 ^ 9 * t / α) + 2 * (300 * e / α ^ 2) =
          2 * 10 ^ 9 * t / α + 600 * e / α ^ 2 := by ring
      linarith
    exact hstep2.trans (mul_le_mul_of_nonneg_left hbd2 hq_pos.le)
  exact ⟨D₀, q, v₁, hq_ge, hq_le1, hv₁_bd, hv₁_supp, hv₁_test, hremoved_mass, htrans_err⟩

private lemma scalar_iterate {p n K : ℕ} [Fact p.Prime] (hK : 2 ≤ K)
    (hnear : NearCosetsProp p)
    {s α₀ : ℝ} (hs : 0 < s) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1)
    (phi c c' : 𝔽 p n × 𝔽 p n → ℂ) (omega : 𝔽 p n → ℝ)
    (g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ) (m : 𝔽 p n → ℂ)
    (hphi : ∀ z, ‖phi z‖ = 1) (hc : ∀ z, ‖c z‖ ≤ 1) (hm : ∀ d, ‖m d‖ ≤ 1)
    (hrobust : ∀ (E : Set (𝔽 p n)),
      let m' : 𝔽 p n → ℂ := fun d => if d ∈ E then m d else 0
      s / 2 ≤ Real.sqrt (avgR (fun d => (omega d * ‖m' d‖) ^ 2)) →
      α₀ ≤ betaVal (fun z => c z * m' (z.1 - z.2) * phi z))
    (hc'_bd : ∀ z, ‖c' z‖ ≤ 1) (hc'_step : IsStep K c')
    (hg_bd : ∀ h z, ‖g h z‖ ≤ 1) (hg_step : ∀ h, IsStep K (g h))
    (hc'_err : l2Norm (fun z => c z - c' z) ≤ spE s α₀)
    (hg_err : Real.sqrt (avgR (fun h =>
      l2Sq (fun z => phi z * star (phi (Tshift h z)) - g h z))) ≤ spE s α₀) :
    let G := 𝔽 p n
    let α := spAlpha s α₀
    let t := spT s α₀
    let e := spE s α₀
    let Q := max 1 (Nat.ceil (e⁻¹ ^ 2))
    let S := K ^ (2 * Q)
    let J := Nat.ceil ((32 * e⁻¹ ^ 2 + 144 * t⁻¹ ^ 2) * Real.log (2 * (S : ℝ)))
    let errRate := 2 * 10 ^ 9 * t / α + 600 * e / α ^ 2
    ∀ (N : ℕ) (E : Set G), (Finset.univ.filter (fun d : G => d ∈ E)).card ≤ N →
      ∃ (E_rem : Set G) (v : G × G → ℂ) (Q_used : ℝ) (steps : ℕ),
        E_rem ⊆ E ∧
        Real.sqrt (avgR (fun d : G => (omega d * ‖if d ∈ E_rem then m d else 0‖) ^ 2)) < s / 2 ∧
        (∀ z, ‖v z‖ ≤ 1) ∧
        (∀ z, z.1 - z.2 ∉ E \ E_rem → v z = 0) ∧
        0 ≤ Q_used ∧
        Q_used * (α / 4) ≤ avgR (fun d : G => if d ∈ E \ E_rem then ‖m d‖ ^ 2 else 0) ∧
        (steps : ℝ) * ((p : ℝ) ^ J)⁻¹ ≤ Q_used ∧
        HasTestApprox v 0 ((steps : ℝ) * ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ))) ∧
        avgR (fun z : G × G =>
          if z.1 - z.2 ∈ E \ E_rem then ‖m (z.1 - z.2) * phi z - v z‖ ^ 2 else 0) ≤
          Q_used * errRate := by
  intro G α t e Q S J errRate N
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro E hcard
    by_cases hlt : Real.sqrt (avgR (fun d : G => (omega d * ‖if d ∈ E then m d else 0‖) ^ 2)) < s / 2
    · refine ⟨E, fun _ => 0, 0, 0, Set.Subset.rfl, hlt, fun _ => by simp, fun _ _ => rfl,
        le_rfl, ?_, by simp, ?_, ?_⟩
      · simp [avgR_const]
      · simpa using (hasTestApprox_zero (p := p) (n := n))
      · simp [avgR_const]
    · push Not at hlt
      let m' : G → ℂ := fun d => if d ∈ E then m d else 0
      have hm'_bd : ∀ d, ‖m' d‖ ≤ 1 := fun d => by
        dsimp only [m']; split_ifs <;> [exact hm d; simp]
      have hbeta : α ≤ betaVal (fun z => c z * m' (z.1 - z.2) * phi z) :=
        (min_le_left α₀ _).trans (hrobust E hlt)
      obtain ⟨D₀, q, v₁, hq_ge, _, hv₁_bd, hv₁_supp, hv₁_test, hrem_mass, htr_err⟩ :=
        scalar_transport_step hK hnear hs hα₀ hα₀1 phi c c' g m' hphi hc hm'_bd hbeta
          hc'_bd hc'_step hg_bd hg_step hc'_err hg_err
      have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
      let E' : Set G := E \ D₀
      have hcard_lt : (Finset.univ.filter (fun d : G => d ∈ E')).card < N := by
        have hsub : Finset.univ.filter (fun d : G => d ∈ E') ⊂ Finset.univ.filter (fun d : G => d ∈ E) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun d hd => Finset.mem_filter.mpr ⟨Finset.mem_univ d, (Finset.mem_filter.mp hd).2.1⟩, ?_⟩
          intro heq
          have hzero : ∀ d : G, (if d ∈ D₀ then ‖m' d‖ ^ 2 else 0) = 0 := fun d => by
            by_cases hD : d ∈ D₀
            · rw [if_pos hD]
              by_cases hE : d ∈ E
              · exfalso
                have hmem : d ∈ Finset.univ.filter (fun x : G => x ∈ E) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ d, hE⟩
                rw [← heq] at hmem
                exact (Finset.mem_filter.mp hmem).2.2 hD
              · simp [m', hE]
            · rw [if_neg hD]
          have havg0 : avgR (fun d : G => if d ∈ D₀ then ‖m' d‖ ^ 2 else 0) = 0 := by
            simp_rw [hzero]; exact avgR_const 0
          linarith [mul_pos hq_pos (by positivity : 0 < α / 4)]
        exact lt_of_lt_of_le (Finset.card_lt_card hsub) hcard
      obtain ⟨E_rem, v', Q_used', steps', hE_rem_sub, hE_rem_small, hv'_bd, hv'_supp,
        hQ'_nn, hQ'_mass, hsteps'_le, hv'_test, hv'_err⟩ :=
        ih (Finset.univ.filter (fun d : G => d ∈ E')).card hcard_lt E'
          (le_of_eq (by congr 1; ext d; simp))
      have hE_rem_subE : E_rem ⊆ E := hE_rem_sub.trans Set.sdiff_subset
      have hrem_mass' : q * (α / 4) ≤ avgR (fun d : G => if d ∈ D₀ then ‖m' d‖ ^ 2 else 0) := hrem_mass
      have htr_err' : avgR (fun z : G × G => if z.1 - z.2 ∈ D₀ then ‖phi z - v₁ z‖ ^ 2 else 0) ≤
          q * errRate := htr_err
      have hv₁_test' : HasTestApprox (fun z => m' (z.1 - z.2) * v₁ z) 0 ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ)) := hv₁_test
      have hq_ge' : ((p : ℝ) ^ J)⁻¹ ≤ q := hq_ge
      let v : G × G → ℂ := fun z => m' (z.1 - z.2) * v₁ z + v' z
      have hpart : ∀ d : G, d ∈ E \ E_rem ↔ (d ∈ E ∧ d ∈ D₀) ∨ d ∈ E' \ E_rem := fun d => by
        constructor
        · rintro ⟨hE, hnrem⟩
          by_cases hD : d ∈ D₀
          · exact Or.inl ⟨hE, hD⟩
          · exact Or.inr ⟨⟨hE, hD⟩, hnrem⟩
        · rintro (⟨hE, hD⟩ | ⟨⟨hE, _⟩, hnrem⟩)
          · exact ⟨hE, fun hrem => (hE_rem_sub hrem).2 hD⟩
          · exact ⟨hE, hnrem⟩
      have hdisj : ∀ d : G, ¬ ((d ∈ E ∧ d ∈ D₀) ∧ d ∈ E' \ E_rem) := fun d ⟨⟨_, hD⟩, ⟨⟨_, hnD⟩, _⟩⟩ =>
        hnD hD
      refine ⟨E_rem, v, q + Q_used', 1 + steps', hE_rem_subE, hE_rem_small, ?_, ?_,
        by linarith, ?_, ?_, ?_, ?_⟩
      · intro z
        dsimp only [v]
        by_cases h1 : z.1 - z.2 ∈ E ∧ z.1 - z.2 ∈ D₀
        · have hv'0 : v' z = 0 := hv'_supp z (fun h2 => hdisj (z.1 - z.2) ⟨h1, h2⟩)
          rw [hv'0, add_zero, norm_mul]
          exact mul_le_one₀ (hm'_bd _) (norm_nonneg _) (hv₁_bd z)
        · have hterm1 : m' (z.1 - z.2) * v₁ z = 0 := by
            by_cases hE : z.1 - z.2 ∈ E
            · have hnD : z.1 - z.2 ∉ D₀ := fun hD => h1 ⟨hE, hD⟩
              rw [hv₁_supp z hnD, mul_zero]
            · simp [m', hE]
          rw [hterm1, zero_add]; exact hv'_bd z
      · intro z hz
        dsimp only [v]
        have hnot1 : ¬ (z.1 - z.2 ∈ E ∧ z.1 - z.2 ∈ D₀) := fun h1 => hz ((hpart _).mpr (Or.inl h1))
        have hnot2 : z.1 - z.2 ∉ E' \ E_rem := fun h2 => hz ((hpart _).mpr (Or.inr h2))
        have hterm1 : m' (z.1 - z.2) * v₁ z = 0 := by
          by_cases hE : z.1 - z.2 ∈ E
          · rw [hv₁_supp z (fun hD => hnot1 ⟨hE, hD⟩), mul_zero]
          · simp [m', hE]
        rw [hterm1, hv'_supp z hnot2, add_zero]
      · rw [add_mul]
        refine (add_le_add hrem_mass' hQ'_mass).trans_eq ?_
        rw [← avgR_add]
        congr 1; ext d
        by_cases h1 : d ∈ E ∧ d ∈ D₀
        · have hnot2 : d ∉ E' \ E_rem := fun h2 => hdisj d ⟨h1, h2⟩
          rw [if_pos ((hpart d).mpr (Or.inl h1)), if_pos h1.2, if_neg hnot2, add_zero]
          simp [m', h1.1]
        · by_cases h2 : d ∈ E' \ E_rem
          · rw [if_pos ((hpart d).mpr (Or.inr h2)), if_pos h2]
            have h0 : (if d ∈ D₀ then ‖m' d‖ ^ 2 else 0) = 0 := by
              by_cases hD : d ∈ D₀
              · exfalso; exact h2.1.2 hD
              · rw [if_neg hD]
            rw [h0, zero_add]
          · have hnot : d ∉ E \ E_rem := fun h => by
              rcases (hpart d).mp h with ha | hb <;> [exact h1 ha; exact h2 hb]
            rw [if_neg hnot, if_neg h2, add_zero]
            by_cases hD : d ∈ D₀
            · have hnE : d ∉ E := fun hE => h1 ⟨hE, hD⟩
              simp [m', hnE, hD]
            · rw [if_neg hD]
      · push_cast; rw [add_mul, one_mul]; linarith [hq_ge', hsteps'_le]
      · have hadd := hasTestApprox_add hv₁_test' hv'_test
        rw [add_zero] at hadd
        refine hasTestApprox_mono hadd le_rfl (le_of_eq (by push_cast; ring))
      · rw [add_mul]
        refine (?_ : _ ≤ _ + _).trans (add_le_add htr_err' hv'_err)
        rw [← avgR_add]
        refine avgR_mono fun z => ?_
        by_cases h1 : z.1 - z.2 ∈ E ∧ z.1 - z.2 ∈ D₀
        · have hnot2 : z.1 - z.2 ∉ E' \ E_rem := fun h2 => hdisj (z.1 - z.2) ⟨h1, h2⟩
          rw [if_pos ((hpart _).mpr (Or.inl h1)), if_pos h1.2, if_neg hnot2, add_zero]
          have hvz : v z = m (z.1 - z.2) * v₁ z := by
            dsimp only [v, m']; rw [if_pos h1.1, hv'_supp z hnot2, add_zero]
          rw [hvz, ← mul_sub, norm_mul, mul_pow]
          have hm2 : ‖m (z.1 - z.2)‖ ^ 2 ≤ 1 := by nlinarith [hm (z.1 - z.2), norm_nonneg (m (z.1 - z.2))]
          nlinarith [sq_nonneg ‖phi z - v₁ z‖]
        · by_cases h2 : z.1 - z.2 ∈ E' \ E_rem
          · rw [if_pos ((hpart _).mpr (Or.inr h2)), if_pos h2]
            have hvz : v z = v' z := by
              dsimp only [v]
              have hnD : z.1 - z.2 ∉ D₀ := h2.1.2
              rw [hv₁_supp z hnD, mul_zero, zero_add]
            rw [hvz]
            have hnn : 0 ≤ (if z.1 - z.2 ∈ D₀ then ‖phi z - v₁ z‖ ^ 2 else 0) := by
              split_ifs <;> positivity
            linarith
          · have hnot : z.1 - z.2 ∉ E \ E_rem := fun h => by
              rcases (hpart _).mp h with ha | hb <;> [exact h1 ha; exact h2 hb]
            rw [if_neg hnot, if_neg h2, add_zero]
            split_ifs <;> positivity

theorem scalar_approximation (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2)
    (hnear : NearCosetsProp p)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (α₀ : ℝ) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ e ≤ s / 4 ∧
      ∀ (K : ℕ) (_hK : 2 ≤ K),
        ∃ J_star : ℝ, 0 < J_star ∧
          ∀ (n : ℕ)
            (phi c : 𝔽 p n × 𝔽 p n → ℂ) (omega : 𝔽 p n → ℝ) (m : 𝔽 p n → ℂ),
            (∀ z, ‖phi z‖ = 1) →
            (∀ d, 0 ≤ omega d ∧ omega d ≤ 1) →
            (∀ z, ‖c z‖ ≤ omega (z.1 - z.2)) →
            (∀ d, ‖m d‖ ≤ 1) →
            (∀ (E : Set (𝔽 p n)),
              let m' : 𝔽 p n → ℂ := fun d => if d ∈ E then m d else 0
              s / 2 ≤ Real.sqrt (avgR (fun d => (omega d * ‖m' d‖) ^ 2)) →
              α₀ ≤ betaVal (fun z => c z * m' (z.1 - z.2) * phi z)) →
            (∃ c' : 𝔽 p n × 𝔽 p n → ℂ, (∀ z, ‖c' z‖ ≤ 1) ∧ IsStep K c' ∧
              l2Norm (fun z => c z - c' z) ≤ e) →
            (∃ g : 𝔽 p n → 𝔽 p n × 𝔽 p n → ℂ, (∀ h z, ‖g h z‖ ≤ 1) ∧
              (∀ h, IsStep K (g h)) ∧
              Real.sqrt (avgR (fun h => l2Sq (fun z => phi z * star (phi (Tshift h z)) - g h z))) ≤ e) →
            HasTestApprox (fun z => c z * m (z.1 - z.2) * phi z) s J_star := by
  let α := spAlpha s α₀
  let t := spT s α₀
  let e := spE s α₀
  have hα_pos : 0 < α := spAlpha_pos hs hα₀
  have he_pos : 0 < e := spE_pos hs hα₀
  have he_half : e ≤ 1 / 2 := spE_le_half hs hα₀ hα₀1
  have he_s4 : e ≤ s / 4 := spE_le_s_div_4 hs hs1 hα₀ hα₀1
  refine ⟨e, he_pos, he_half, he_s4, ?_⟩
  intro K hK
  let Q := max 1 (Nat.ceil (e⁻¹ ^ 2))
  let S := K ^ (2 * Q)
  let J := Nat.ceil ((32 * e⁻¹ ^ 2 + 144 * t⁻¹ ^ 2) * Real.log (2 * (S : ℝ)))
  let J_star : ℝ := 4 * α⁻¹ * (p : ℝ) ^ (2 * J) * (K : ℝ) ^ 2 * (S : ℝ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    have : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (by omega : 0 < S)
  refine ⟨J_star, by dsimp only [J_star]; positivity, ?_⟩
  intro n phi c omega m hphi homega hc_om hm hrobust ⟨c', hc'_bd, hc'_step, hc'_err⟩
    ⟨g, hg_bd, hg_step, hg_err⟩
  have hc_bd : ∀ z, ‖c z‖ ≤ 1 := fun z => (hc_om z).trans (homega (z.1 - z.2)).2
  obtain ⟨E_rem, v, Q_used, steps, _, hE_rem_small, hv_bd, hv_supp, hQ_nn, hQ_mass,
    hsteps_le, hv_test, hv_err⟩ :=
    scalar_iterate hK hnear hs hα₀ hα₀1 phi c c' omega g m hphi hc_bd hm hrobust
      hc'_bd hc'_step hg_bd hg_step hc'_err hg_err (Fintype.card (𝔽 p n)) Set.univ
      (Finset.card_le_univ _)

  have hQ_le : Q_used ≤ 4 / α := by
    have h2 : Q_used * (α / 4) ≤ 1 := hQ_mass.trans (avgR_le_const fun d => by
      split_ifs
      · nlinarith [hm d, norm_nonneg (m d)]
      · norm_num)
    rw [le_div_iff₀ hα_pos]; linarith
  have hsteps_bd : (steps : ℝ) ≤ 4 * (p : ℝ) ^ J / α := by
    have h1 : (steps : ℝ) * ((p : ℝ) ^ J)⁻¹ ≤ 4 / α := hsteps_le.trans hQ_le
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ J)
    rw [mul_assoc, inv_mul_cancel₀ (by positivity : ((p : ℝ) ^ J) ≠ 0), mul_one] at h2
    calc (steps : ℝ) ≤ 4 / α * (p : ℝ) ^ J := h2
      _ = 4 * (p : ℝ) ^ J / α := by ring
  have hc'v_test : HasTestApprox (fun z => c' z * v z) 0 J_star := by
    have hmul := hasTestApprox_mul_isStep hc'_bd hc'_step hv_test
    refine hasTestApprox_mono hmul le_rfl ?_
    have hcost_le : (K : ℝ) * ((steps : ℝ) * ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ))) ≤ J_star := by
      have hfac_nn : 0 ≤ (K : ℝ) * ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ)) := by positivity
      calc (K : ℝ) * ((steps : ℝ) * ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ)))
          = (steps : ℝ) * ((K : ℝ) * ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ))) := by ring
        _ ≤ (4 * (p : ℝ) ^ J / α) * ((K : ℝ) * ((p : ℝ) ^ J * (K : ℝ) * (S : ℝ))) :=
            mul_le_mul_of_nonneg_right hsteps_bd hfac_nn
        _ = J_star := by
            dsimp only [J_star]
            rw [show (p : ℝ) ^ (2 * J) = (p : ℝ) ^ J * (p : ℝ) ^ J by rw [two_mul, pow_add]]
            field_simp [hα_pos.ne']
    exact hcost_le

  have herr_total : l2Norm (fun z => c z * m (z.1 - z.2) * phi z - c' z * v z) ≤ s := by
    have htri := l2Norm_sub_trans (fun z => c z * m (z.1 - z.2) * phi z)
      (fun z => c z * v z) (fun z => c' z * v z)
    have herr_c : l2Norm (fun z => c z * v z - c' z * v z) ≤ s / 4 := by
      have hpt : ∀ z, ‖c z * v z - c' z * v z‖ ≤ ‖c z - c' z‖ := fun z => by
        rw [← sub_mul, norm_mul]
        calc ‖c z - c' z‖ * ‖v z‖ ≤ ‖c z - c' z‖ * 1 :=
              mul_le_mul_of_nonneg_left (hv_bd z) (norm_nonneg _)
          _ = ‖c z - c' z‖ := mul_one _
      exact (l2Norm_mono hpt).trans (hc'_err.trans he_s4)
    have herr_v : l2Norm (fun z => c z * m (z.1 - z.2) * phi z - c z * v z) ≤ 3 * s / 4 := by
      let f_rem : 𝔽 p n × 𝔽 p n → ℂ := fun z =>
        if z.1 - z.2 ∈ E_rem then c z * m (z.1 - z.2) * phi z - c z * v z else 0
      let f_rmv : 𝔽 p n × 𝔽 p n → ℂ := fun z =>
        if z.1 - z.2 ∈ E_rem then 0 else c z * m (z.1 - z.2) * phi z - c z * v z
      have hsplit : (fun z => c z * m (z.1 - z.2) * phi z - c z * v z) =
          (fun z => f_rem z + f_rmv z) := by
        ext z; dsimp only [f_rem, f_rmv]; split_ifs <;> simp
      rw [hsplit]
      have hrem_bd : l2Norm f_rem ≤ s / 2 := by
        have hsq : l2Sq f_rem ≤ avgR (fun d : 𝔽 p n => (omega d * ‖if d ∈ E_rem then m d else 0‖) ^ 2) := by
          have hdiag : avgR (fun z : 𝔽 p n × 𝔽 p n =>
                (omega (z.1 - z.2) * ‖if z.1 - z.2 ∈ E_rem then m (z.1 - z.2) else 0‖) ^ 2) =
              avgR (fun d : 𝔽 p n => (omega d * ‖if d ∈ E_rem then m d else 0‖) ^ 2) := by
            rw [avgR_prod, avgR_comm]
            have hinner : ∀ b : 𝔽 p n,
                avgR (fun a : 𝔽 p n =>
                  (omega (a - b) * ‖if a - b ∈ E_rem then m (a - b) else 0‖) ^ 2) =
                avgR (fun d : 𝔽 p n => (omega d * ‖if d ∈ E_rem then m d else 0‖) ^ 2) := fun b => by
              let eqv : 𝔽 p n ≃ 𝔽 p n :=
                { toFun := fun a => a - b
                  invFun := fun d => d + b
                  left_inv := fun a => sub_add_cancel a b
                  right_inv := fun d => add_sub_cancel_right d b }
              exact avgR_equiv eqv (fun d => (omega d * ‖if d ∈ E_rem then m d else 0‖) ^ 2)
            simp_rw [hinner, avgR_const]
          rw [← hdiag]
          refine avgR_mono fun z => ?_
          dsimp only [f_rem]
          by_cases hE : z.1 - z.2 ∈ E_rem
          · rw [if_pos hE, if_pos hE]
            have hv0 : v z = 0 := hv_supp z (fun h => h.2 hE)
            rw [hv0, mul_zero, sub_zero, norm_mul, norm_mul, hphi, mul_one]
            exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hc_om z) (norm_nonneg _)) 2
          · rw [if_neg hE, if_neg hE, norm_zero, sq, mul_zero, mul_zero, sq, mul_zero]
        exact (Real.sqrt_le_sqrt hsq).trans hE_rem_small.le
      have hrmv_bd : l2Norm f_rmv ≤ s / 4 := by
        have hsq : l2Sq f_rmv ≤ s ^ 2 / 16 := by
          have hnum := sp_transporterr_num hs hs1 hα₀ hα₀1
          have h2 : Q_used * (2 * 10 ^ 9 * t / α + 600 * e / α ^ 2) ≤
              (4 / α) * (2 * 10 ^ 9 * t / α + 600 * e / α ^ 2) :=
            mul_le_mul_of_nonneg_right hQ_le (by have := spT_pos hs hα₀; positivity)
          refine (avgR_mono fun z => ?_).trans (hv_err.trans (h2.trans hnum))
          dsimp only [f_rmv]
          by_cases hE : z.1 - z.2 ∈ E_rem
          · rw [if_pos hE, if_neg (fun h => h.2 hE)]; simp
          · rw [if_neg hE, if_pos ⟨Set.mem_univ _, hE⟩]
            have hfac : c z * m (z.1 - z.2) * phi z - c z * v z =
                c z * (m (z.1 - z.2) * phi z - v z) := by ring
            rw [hfac, norm_mul, mul_pow]
            have hc2 : ‖c z‖ ^ 2 ≤ 1 := by nlinarith [hc_bd z, norm_nonneg (c z)]
            nlinarith [sq_nonneg ‖m (z.1 - z.2) * phi z - v z‖]
        calc l2Norm f_rmv = Real.sqrt (l2Sq f_rmv) := rfl
          _ ≤ Real.sqrt (s ^ 2 / 16) := Real.sqrt_le_sqrt hsq
          _ = s / 4 := by
              rw [show s ^ 2 / 16 = (s / 4) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      have hadd := l2Norm_add_le f_rem f_rmv
      linarith
    linarith
  exact hasTestApprox_of_l2Norm_le hc'v_test herr_total

end M4_ScalarApprox


end OMA.Green55Proof

theorem OMA.solution : OMA.R_Green55_green_55_R1_H2_R1.H4 := by
  intro p _hp hp_odd s hs hs1 α₀ hα₀ hα₀1
  obtain ⟨e, he, he1, he_s4, hcost⟩ :=
    OMA.Green55Proof.scalar_approximation p hp_odd
      (OMA.Green55Proof.near_cosets p hp_odd) s hs hs1 α₀ hα₀ hα₀1
  refine ⟨e, he, he1, he_s4, ?_⟩
  intro K hK
  obtain ⟨J, hJ, hbody⟩ := hcost K hK
  refine ⟨J, hJ, ?_⟩
  intro n
  dsimp only
  intro φ c ω m hφ hω hc hm hnondeg hc_app hφ_app
  have hta : OMA.Green55Proof.HasTestApprox (fun z => c z * m (z.1 - z.2) * φ z) s J := by
    refine hbody n φ c ω m hφ hω hc hm ?_ ?_ ?_
    · intro E
      dsimp only
      intro hmass
      rw [OMA.Green55Proof.betaVal_eq_hyp]
      refine hnondeg E ?_
      rw [← OMA.Green55Proof.avgR_F_eq]
      have hsq := pow_le_pow_left₀ (by linarith) hmass 2
      rw [Real.sq_sqrt (OMA.Green55Proof.avgR_nonneg fun _ => sq_nonneg _)] at hsq
      linarith
    · rcases hc_app with ⟨c', hc'_bd, hc'_st, hc'_err⟩
      refine ⟨c', hc'_bd, OMA.Green55Proof.isStep_of_fin hc'_st, ?_⟩
      unfold OMA.Green55Proof.l2Norm OMA.Green55Proof.l2Sq
      rw [OMA.Green55Proof.avgR_F_prod_eq]
      exact (Real.sqrt_le_sqrt hc'_err).trans (by rw [Real.sqrt_sq he.le])
    · rcases hφ_app with ⟨g, hg_bd, hg_st, hg_err⟩
      refine ⟨g, hg_bd, fun h => OMA.Green55Proof.isStep_of_fin (hg_st h), ?_⟩
      rw [OMA.Green55Proof.avgR_F_eq]
      simp_rw [OMA.Green55Proof.l2Sq, OMA.Green55Proof.avgR_F_prod_eq]
      exact (Real.sqrt_le_sqrt hg_err).trans (by rw [Real.sqrt_sq he.le])
  rcases hta with ⟨q, coeff, tests, htests, hcost_le, hl2_le⟩
  let a : Fin q → 𝔽 p n → ℂ := fun i => Classical.choose (htests i)
  let b : Fin q → 𝔽 p n → ℂ := fun i => Classical.choose (Classical.choose_spec (htests i))
  let d : Fin q → 𝔽 p n → ℂ := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (htests i)))
  let M : Fin q → Fin n → Fin n → ZMod p := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htests i))))
  have hspec : ∀ i : Fin q,
      (∀ x, ‖a i x‖ ≤ 1) ∧ (∀ x, ‖b i x‖ ≤ 1) ∧ (∀ x, ‖d i x‖ ≤ 1) ∧
      tests i = OMA.Green55Proof.TestPhase (a i) (b i) (d i) (M i) := fun i =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htests i))))
  refine ⟨q, coeff, a, b, d, M,
    fun i x => ⟨(hspec i).1 x, (hspec i).2.1 x, (hspec i).2.2.1 x⟩, hcost_le, ?_⟩
  change ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z : 𝔽 p n × 𝔽 p n,
    ‖c z * m (z.1 - z.2) * φ z - ∑ i : Fin q, coeff i *
      (a i z.1 * b i z.2 * d i (z.1 - z.2) *
        ZMod.stdAddChar (∑ u : Fin n, ∑ v : Fin n, z.1 u * M i u v * z.2 v))‖ ^ 2 ≤ s ^ 2
  rw [← OMA.Green55Proof.avgR_F_prod_eq]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl2_le 2
  rw [Real.sq_sqrt (OMA.Green55Proof.l2Sq_nonneg _)] at hsq
  have hfun : (fun z : 𝔽 p n × 𝔽 p n =>
      ‖c z * m (z.1 - z.2) * φ z - ∑ i : Fin q, coeff i *
        (a i z.1 * b i z.2 * d i (z.1 - z.2) *
          ZMod.stdAddChar (∑ u : Fin n, ∑ v : Fin n, z.1 u * M i u v * z.2 v))‖ ^ 2) =
      (fun z : 𝔽 p n × 𝔽 p n => ‖c z * m (z.1 - z.2) * φ z - ∑ i : Fin q, coeff i * tests i z‖ ^ 2) := by
    ext z
    have hterm : ∑ i : Fin q, coeff i *
        (a i z.1 * b i z.2 * d i (z.1 - z.2) *
          ZMod.stdAddChar (∑ u : Fin n, ∑ v : Fin n, z.1 u * M i u v * z.2 v)) =
        ∑ i : Fin q, coeff i * tests i z :=
      Finset.sum_congr rfl fun i _ => by rw [(hspec i).2.2.2]; rfl
    rw [hterm]
  rw [hfun]
  exact hsq
