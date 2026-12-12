import OMAReductions.R_Green55_green_55_R1_H2_R1
import Mathlib

-- Proof of Green55.green_55.R1.H2.R1.H3
-- Credit: @Oceanswave

/-!
# Proof of `Green55.green_55.R1.H2.R1.H3` (Eigenbasis Scalarization)

Factors the bundle trivialization along the eigenbasis of a separated equivariant Hermitian field,
yielding step-approximable scalar eigenmodes and phase shift derivatives.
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

section M2_MatrixAux

lemma unitary_conjTranspose_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

lemma posSemidef_mul_conjTranspose_self {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (B : Matrix m n ℂ) : (B * Bᴴ).PosSemidef := by
  have h : B * Bᴴ = (Bᴴ)ᴴ * Bᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self Bᴴ

noncomputable def vecSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

noncomputable def vecNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  Real.sqrt (vecSq v)

noncomputable def frobSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖A i j‖ ^ 2

noncomputable def frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (frobSq A)

lemma vecSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : (vecNorm v) ^ 2 = vecSq v :=
  Real.sq_sqrt (vecSq_nonneg v)

lemma frobSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (frobNorm A) ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

lemma frobSq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] : frobSq (0 : Matrix ι κ ℂ) = 0 := by
  simp [frobSq]

lemma frobNorm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] : frobNorm (0 : Matrix ι κ ℂ) = 0 := by
  simp [frobNorm, frobSq_zero]

lemma frobSq_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    frobSq Aᴴ = frobSq A := by
  unfold frobSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

lemma frobNorm_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  unfold frobNorm; rw [frobSq_conjTranspose]

lemma frobSq_eq_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    frobSq A = (Aᴴ * A).trace.re := by
  unfold frobSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma frobSq_eq_trace_mul_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    frobSq A = (A * Aᴴ).trace.re := by
  have h := frobSq_eq_trace Aᴴ
  rw [frobSq_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

lemma vecSq_eq_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecSq v = (star v ⬝ᵥ v).re := by
  unfold vecSq dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma norm_dotProduct_le_vecNorm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖u ⬝ᵥ v‖ ≤ vecNorm u * vecNorm v := by
  unfold dotProduct vecNorm vecSq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h1 : ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
      _ = ∑ i, ‖u i‖ * ‖v i‖ := by simp_rw [norm_mul]
  have h2 : ∑ i, ‖u i‖ * ‖v i‖ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

lemma vecNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecSq (u + v) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun i => ‖u i‖) (fun i => ‖v i‖)
    have hprod : ∑ i, ‖u i‖ * ‖v i‖ ≤ vecNorm u * vecNorm v := by
      unfold vecNorm vecSq
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    have h1 : ∀ i, ‖(u + v) i‖ ^ 2 ≤ ‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2 := fun i => by
      have ht : ‖u i + v i‖ ≤ ‖u i‖ + ‖v i‖ := norm_add_le _ _
      simp only [Pi.add_apply]
      nlinarith [norm_nonneg (u i + v i), norm_nonneg (u i), norm_nonneg (v i)]
    calc vecSq (u + v)
        ≤ ∑ i, (‖u i‖ ^ 2 + 2 * (‖u i‖ * ‖v i‖) + ‖v i‖ ^ 2) := Finset.sum_le_sum fun i _ => h1 i
      _ = vecSq u + 2 * (∑ i, ‖u i‖ * ‖v i‖) + vecSq v := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, vecSq]
      _ ≤ vecSq u + 2 * (vecNorm u * vecNorm v) + vecSq v := by linarith
      _ = (vecNorm u + vecNorm v) ^ 2 := by rw [← vecNorm_sq u, ← vecNorm_sq v]; ring
  calc vecNorm (u + v) = Real.sqrt (vecSq (u + v)) := rfl
    _ ≤ Real.sqrt ((vecNorm u + vecNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = vecNorm u + vecNorm v := Real.sqrt_sq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

lemma frobNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have heq : ∀ M : Matrix ι κ ℂ, frobNorm M = vecNorm (fun p : ι × κ => M p.1 p.2) := fun M => by
    unfold frobNorm frobSq vecNorm vecSq
    rw [Fintype.sum_prod_type]
  rw [heq, heq, heq]
  exact vecNorm_add_le (fun p : ι × κ => A p.1 p.2) (fun p : ι × κ => B p.1 p.2)

lemma frobNorm_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have hneg : frobNorm (-B) = frobNorm B := by unfold frobNorm frobSq; simp
  calc frobNorm (A - B) = frobNorm (A + (-B)) := by rw [sub_eq_add_neg]
    _ ≤ frobNorm A + frobNorm (-B) := frobNorm_add_le A (-B)
    _ = frobNorm A + frobNorm B := by rw [hneg]

lemma frobNorm_sub_trans {ι κ : Type*} [Fintype ι] [Fintype κ] (A B C : Matrix ι κ ℂ) :
    frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]; exact frobNorm_add_le _ _

lemma vecNorm_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    vecNorm (c • v) = ‖c‖ * vecNorm v := by
  unfold vecNorm vecSq
  have h : (∑ i : ι, ‖(c • v) i‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : ι, ‖v i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

lemma vecNorm_mulVec_le_frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    vecNorm (A.mulVec v) ≤ frobNorm A * vecNorm v := by
  have hsq : vecSq (A.mulVec v) ≤ frobSq A * vecSq v := by
    unfold vecSq frobSq
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := norm_dotProduct_le_vecNorm (fun j => A i j) v
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, vecNorm_sq, vecNorm_sq] at h2
    exact h2
  calc vecNorm (A.mulVec v) = Real.sqrt (vecSq (A.mulVec v)) := rfl
    _ ≤ Real.sqrt (frobSq A * vecSq v) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A * vecNorm v := Real.sqrt_mul (frobSq_nonneg A) _

lemma frobNorm_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ frobSq A * frobSq B := by
    unfold frobSq
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrhs : (∑ j : κ, ‖A i j‖ ^ 2) * ∑ j : κ, ∑ k : μ, ‖B j k‖ ^ 2 =
        ∑ k : μ, (∑ j : κ, ‖A i j‖ ^ 2) * ∑ j : κ, ‖B j k‖ ^ 2 := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset μ)),
          Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcs := norm_dotProduct_le_vecNorm (fun j => A i j) (fun j => B j k)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, vecNorm_sq, vecNorm_sq] at h2
    exact h2
  calc frobNorm (A * B) = Real.sqrt (frobSq (A * B)) := rfl
    _ ≤ Real.sqrt (frobSq A * frobSq B) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A * frobNorm B := Real.sqrt_mul (frobSq_nonneg A) _

lemma frobSq_unitary_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    frobSq (U * A) = frobSq A := by
  rw [frobSq_eq_trace, frobSq_eq_trace]
  have hU1 : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU1, Matrix.one_mul]

lemma frobSq_mul_unitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    frobSq (A * U) = frobSq A := by
  rw [frobSq_eq_trace_mul_conjTranspose, frobSq_eq_trace_mul_conjTranspose]
  have hU1 : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ Aᴴ, hU1, Matrix.one_mul]

lemma frobNorm_unitary_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    frobNorm (U * A) = frobNorm A := by
  unfold frobNorm; rw [frobSq_unitary_mul hU]

lemma frobNorm_mul_unitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    frobNorm (A * U) = frobNorm A := by
  unfold frobNorm; rw [frobSq_mul_unitary A hU]

lemma vecSq_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    vecSq (U.mulVec v) = vecSq v := by
  rw [vecSq_eq_dotProduct, vecSq_eq_dotProduct]
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hstar : star (U.mulVec v) ⬝ᵥ (U.mulVec v) = star v ⬝ᵥ ((Uᴴ * U).mulVec v) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hstar, hU1, Matrix.one_mulVec]

lemma vecNorm_unitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    vecNorm (U.mulVec v) = vecNorm v := by
  unfold vecNorm; rw [vecSq_unitary_mulVec hU]

lemma frobSq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    frobSq (Matrix.diagonal d) = ∑ i : ι, ‖d i‖ ^ 2 := by
  unfold frobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

noncomputable def opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  sSup {r : ℝ | ∃ v : κ → ℂ, vecNorm v ≤ 1 ∧ r = vecNorm (A.mulVec v)}

lemma opNorm_bddAbove {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    BddAbove {r : ℝ | ∃ v : κ → ℂ, vecNorm v ≤ 1 ∧ r = vecNorm (A.mulVec v)} := by
  refine ⟨frobNorm A, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  calc vecNorm (A.mulVec v) ≤ frobNorm A * vecNorm v := vecNorm_mulVec_le_frobNorm A v
    _ ≤ frobNorm A * 1 := mul_le_mul_of_nonneg_left hv (frobNorm_nonneg A)
    _ = frobNorm A := mul_one _

lemma opNorm_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    {r : ℝ | ∃ v : κ → ℂ, vecNorm v ≤ 1 ∧ r = vecNorm (A.mulVec v)}.Nonempty :=
  ⟨0, 0, by simp [vecNorm, vecSq], by simp [vecNorm, vecSq]⟩

lemma opNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    0 ≤ opNorm A :=
  le_csSup (opNorm_bddAbove A) ⟨0, by simp [vecNorm, vecSq], by simp [vecNorm, vecSq]⟩

lemma opNorm_le_frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    opNorm A ≤ frobNorm A :=
  csSup_le (opNorm_nonempty A) fun _ ⟨v, hv, hr⟩ => by
    rw [hr]
    calc vecNorm (A.mulVec v) ≤ frobNorm A * vecNorm v := vecNorm_mulVec_le_frobNorm A v
      _ ≤ frobNorm A * 1 := mul_le_mul_of_nonneg_left hv (frobNorm_nonneg A)
      _ = frobNorm A := mul_one _

lemma opNorm_le_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) {C : ℝ} (hC : 0 ≤ C) :
    opNorm A ≤ C ↔ ∀ v : κ → ℂ, vecNorm (A.mulVec v) ≤ C * vecNorm v := by
  constructor
  · intro hle v
    by_cases hv : vecNorm v = 0
    · have hv0 : v = 0 := by
        ext j
        have hsq : vecSq v = 0 := by rw [← vecNorm_sq, hv]; norm_num
        have hj : ‖v j‖ ^ 2 = 0 := le_antisymm
          ((Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ j)).trans hsq.le)
          (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
      subst hv0; simp [vecNorm, vecSq]
    · have hvpos : 0 < vecNorm v := lt_of_le_of_ne (vecNorm_nonneg v) (Ne.symm hv)
      let w : κ → ℂ := (((vecNorm v)⁻¹ : ℝ) : ℂ) • v
      have hw : vecNorm w ≤ 1 := by
        dsimp only [w]
        rw [vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le),
            inv_mul_cancel₀ hvpos.ne']
      have hsup : vecNorm (A.mulVec w) ≤ opNorm A :=
        le_csSup (opNorm_bddAbove A) ⟨w, hw, rfl⟩
      have hscale : A.mulVec w = (((vecNorm v)⁻¹ : ℝ) : ℂ) • A.mulVec v := Matrix.mulVec_smul _ _ _
      rw [hscale, vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le)] at hsup
      have hmul := mul_le_mul_of_nonneg_left (hsup.trans hle) hvpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul] at hmul
      linarith
  · intro hbound
    refine csSup_le (opNorm_nonempty A) ?_
    rintro _ ⟨v, hv, rfl⟩
    calc vecNorm (A.mulVec v) ≤ C * vecNorm v := hbound v
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hv hC
      _ = C := mul_one C

lemma vecNorm_mulVec_le_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    vecNorm (A.mulVec v) ≤ opNorm A * vecNorm v :=
  (opNorm_le_iff A (opNorm_nonneg A)).mp le_rfl v

lemma opNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  rw [opNorm_le_iff _ (add_nonneg (opNorm_nonneg A) (opNorm_nonneg B))]
  intro v
  rw [Matrix.add_mulVec, add_mul]
  exact (vecNorm_add_le _ _).trans (add_le_add (vecNorm_mulVec_le_opNorm A v) (vecNorm_mulVec_le_opNorm B v))

lemma opNorm_mul_le {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  rw [opNorm_le_iff _ (mul_nonneg (opNorm_nonneg A) (opNorm_nonneg B))]
  intro v
  rw [← Matrix.mulVec_mulVec]
  calc vecNorm (A.mulVec (B.mulVec v))
      ≤ opNorm A * vecNorm (B.mulVec v) := vecNorm_mulVec_le_opNorm A _
    _ ≤ opNorm A * (opNorm B * vecNorm v) :=
        mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_opNorm B v) (opNorm_nonneg A)
    _ = opNorm A * opNorm B * vecNorm v := by ring

lemma opNorm_unitary_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    opNorm (U * A) = opNorm A := by
  unfold opNorm
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, hv, ?_⟩
  · rw [← Matrix.mulVec_mulVec, vecNorm_unitary_mulVec hU]
  · rw [← Matrix.mulVec_mulVec, vecNorm_unitary_mulVec hU]

lemma opNorm_mul_unitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) :
    opNorm (A * U) = opNorm A := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup κ ℂ := unitary_conjTranspose_mem hU
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  unfold opNorm
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨U.mulVec v, by rwa [vecNorm_unitary_mulVec hU], by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Uᴴ.mulVec w, by rwa [vecNorm_unitary_mulVec hUstar], ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one]

lemma frobNorm_mul_le_opNorm_left {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    frobNorm (A * B) ≤ opNorm A * frobNorm B := by
  have hsq : frobSq (A * B) ≤ (opNorm A) ^ 2 * frobSq B := by
    unfold frobSq
    rw [Finset.sum_comm]
    have hrhs : (opNorm A) ^ 2 * ∑ j : κ, ∑ k : μ, ‖B j k‖ ^ 2 =
        ∑ k : μ, (opNorm A) ^ 2 * vecSq (fun j => B j k) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset μ)),
          Finset.mul_sum]; rfl
    rw [hrhs]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcol : ∑ i : ι, ‖(A * B) i k‖ ^ 2 = vecSq (A.mulVec (fun j => B j k)) := rfl
    rw [hcol]
    have h := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_mulVec_le_opNorm A (fun j => B j k)) 2
    rwa [vecNorm_sq, mul_pow, vecNorm_sq] at h
  calc frobNorm (A * B) = Real.sqrt (frobSq (A * B)) := rfl
    _ ≤ Real.sqrt ((opNorm A) ^ 2 * frobSq B) := Real.sqrt_le_sqrt hsq
    _ = opNorm A * frobNorm B := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (opNorm_nonneg A)]; rfl

private lemma opNorm_conjTranspose_le {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ) :
    opNorm Mᴴ ≤ opNorm M := by
  rw [opNorm_le_iff _ (opNorm_nonneg M)]
  intro v
  by_cases hv : vecNorm (Mᴴ.mulVec v) = 0
  · rw [hv]; exact mul_nonneg (opNorm_nonneg M) (vecNorm_nonneg v)
  · have hpos : 0 < vecNorm (Mᴴ.mulVec v) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hv)
    let w := Mᴴ.mulVec v
    have h1 : (vecNorm w) ^ 2 = (star v ⬝ᵥ M.mulVec w).re := by
      rw [vecNorm_sq, vecSq_eq_dotProduct]
      dsimp only [w]
      have hdot : star (Mᴴ.mulVec v) ⬝ᵥ (Mᴴ.mulVec v) = star v ⬝ᵥ M.mulVec (Mᴴ.mulVec v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
      rw [hdot]
    have h2 : (vecNorm w) ^ 2 ≤ vecNorm v * (opNorm M * vecNorm w) := by
      rw [h1]
      have hre : (star v ⬝ᵥ M.mulVec w).re ≤ ‖star v ⬝ᵥ M.mulVec w‖ := Complex.re_le_norm _
      have hcs := norm_dotProduct_le_vecNorm (star v) (M.mulVec w)
      have hst : vecNorm (star v) = vecNorm v := by unfold vecNorm vecSq; simp
      rw [hst] at hcs
      calc (star v ⬝ᵥ M.mulVec w).re ≤ vecNorm v * vecNorm (M.mulVec w) := hre.trans hcs
        _ ≤ vecNorm v * (opNorm M * vecNorm w) :=
            mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_opNorm M w) (vecNorm_nonneg v)
    nlinarith

lemma opNorm_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    opNorm Aᴴ = opNorm A :=
  le_antisymm (opNorm_conjTranspose_le A) (by simpa using opNorm_conjTranspose_le Aᴴ)

lemma frobNorm_mul_le_opNorm_right {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    frobNorm (A * B) ≤ frobNorm A * opNorm B := by
  have h := frobNorm_mul_le_opNorm_left Bᴴ Aᴴ
  rw [← Matrix.conjTranspose_mul, frobNorm_conjTranspose, frobNorm_conjTranspose,
      opNorm_conjTranspose, mul_comm] at h
  exact h

noncomputable def hermMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun i => ((q (hA.eigenvalues i) : ℝ) : ℂ)) *
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

lemma hermMap_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (hermMap q hA).IsHermitian := by
  unfold hermMap Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma spectral_decomp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

lemma hermMap_id {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : hermMap id hA = A :=
  (spectral_decomp_mul hA).symm

lemma hermMap_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q₁ q₂ : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hermMap q₁ hA * hermMap q₂ hA = hermMap (fun x => q₁ x * q₂ x) hA := by
  unfold hermMap
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  let D₁ := Matrix.diagonal (fun i => ((q₁ (hA.eigenvalues i) : ℝ) : ℂ))
  let D₂ := Matrix.diagonal (fun i => ((q₂ (hA.eigenvalues i) : ℝ) : ℂ))
  change (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) = _
  calc (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ)
      = U * D₁ * (Uᴴ * U) * D₂ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => ((q₁ (hA.eigenvalues i) * q₂ (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        dsimp only [D₁, D₂]
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

lemma hermMap_eq_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d : ι → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) :
    hermMap q hA = U * Matrix.diagonal (fun i => ((q (d i) : ℝ) : ℂ)) * Uᴴ := by
  let V : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := hA.eigenvectorUnitary.2
  let W : Matrix ι ι ℂ := Vᴴ * U
  have hV1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hV2 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hcomm : Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * W =
      W * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
    have hsp := spectral_decomp_mul hA
    have heq : V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ =
        U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := hsp.symm.trans hdiag
    calc Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * W
        = Vᴴ * (V * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ) * U := by
          dsimp only [W]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV1, Matrix.one_mul]
      _ = Vᴴ * (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ) * U := by rw [heq]
      _ = W * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) := by
          dsimp only [W]; simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
  have hcomm_q : Matrix.diagonal (fun i => ((q (hA.eigenvalues i) : ℝ) : ℂ)) * W =
      W * Matrix.diagonal (fun i => ((q (d i) : ℝ) : ℂ)) := by
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℂ => M i j) hcomm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hW0 : W i j = 0
    · simp [hW0]
    · have hlam : ((hA.eigenvalues i : ℝ) : ℂ) = ((d j : ℝ) : ℂ) :=
        mul_right_cancel₀ hW0 (by simpa [mul_comm] using hij)
      have hlamR : hA.eigenvalues i = d j := Complex.ofReal_injective hlam
      rw [hlamR, mul_comm]
  unfold hermMap
  change V * Matrix.diagonal (fun i => ((q (hA.eigenvalues i) : ℝ) : ℂ)) * Vᴴ = _
  calc V * Matrix.diagonal (fun i => ((q (hA.eigenvalues i) : ℝ) : ℂ)) * Vᴴ
      = V * Matrix.diagonal (fun i => ((q (hA.eigenvalues i) : ℝ) : ℂ)) * (Vᴴ * U) * Uᴴ := by
        simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
    _ = V * (Matrix.diagonal (fun i => ((q (hA.eigenvalues i) : ℝ) : ℂ)) * W) * Uᴴ := by
        dsimp only [W]; simp only [Matrix.mul_assoc]
    _ = V * (W * Matrix.diagonal (fun i => ((q (d i) : ℝ) : ℂ))) * Uᴴ := by rw [hcomm_q]
    _ = (V * Vᴴ) * U * Matrix.diagonal (fun i => ((q (d i) : ℝ) : ℂ)) * Uᴴ := by
        dsimp only [W]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => ((q (d i) : ℝ) : ℂ)) * Uᴴ := by rw [hV2, Matrix.one_mul]

lemma hermMap_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    have hUAU : (U * A * Uᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hA.eq, Matrix.mul_assoc]
    hermMap q hUAU = U * hermMap q hA * Uᴴ := by
  intro hUAU
  have hUV : U * (hA.eigenvectorUnitary : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    Submonoid.mul_mem _ hU hA.eigenvectorUnitary.2
  have hdiag : U * A * Uᴴ = (U * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) *
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) *
      (U * (hA.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ := by
    rw [Matrix.conjTranspose_mul]
    conv_lhs => rw [spectral_decomp_mul hA]
    simp only [Matrix.mul_assoc]
  rw [hermMap_eq_of_diag q hUAU hUV hA.eigenvalues hdiag, Matrix.conjTranspose_mul]
  unfold hermMap
  simp only [Matrix.mul_assoc]

lemma hermMap_frob_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ → ℝ) {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i j : ι, |q (hA.eigenvalues i) - q (hB.eigenvalues j)| ≤ L * |hA.eigenvalues i - hB.eigenvalues j|) :
    frobNorm (hermMap q hA - hermMap q hB) ≤ L * frobNorm (A - B) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hB.eigenvectorUnitary
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := unitary_conjTranspose_mem hA.eigenvectorUnitary.2
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hV1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  let W : Matrix ι ι ℂ := Uᴴ * V
  have hdiff_q : Uᴴ * (hermMap q hA - hermMap q hB) * V =
      Matrix.diagonal (fun i => ((q (hA.eigenvalues i) : ℝ) : ℂ)) * W -
      W * Matrix.diagonal (fun j => ((q (hB.eigenvalues j) : ℝ) : ℂ)) := by
    unfold hermMap
    change Uᴴ * (U * Matrix.diagonal _ * Uᴴ - V * Matrix.diagonal _ * Vᴴ) * V = _
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · dsimp only [W]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    · dsimp only [W]; simp only [Matrix.mul_assoc, hV1, Matrix.mul_one]
  have hdiff_id : Uᴴ * (A - B) * V =
      Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * W -
      W * Matrix.diagonal (fun j => ((hB.eigenvalues j : ℝ) : ℂ)) := by
    conv_lhs => rw [spectral_decomp_mul hA, spectral_decomp_mul hB]
    change Uᴴ * (U * Matrix.diagonal _ * Uᴴ - V * Matrix.diagonal _ * Vᴴ) * V = _
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · dsimp only [W]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
    · dsimp only [W]; simp only [Matrix.mul_assoc, hV1, Matrix.mul_one]
  have hsq : frobSq (hermMap q hA - hermMap q hB) ≤ L ^ 2 * frobSq (A - B) := by
    have h1 : frobSq (hermMap q hA - hermMap q hB) = frobSq (Uᴴ * (hermMap q hA - hermMap q hB) * V) := by
      rw [frobSq_mul_unitary _ hB.eigenvectorUnitary.2, frobSq_unitary_mul hUstar]
    have h2 : frobSq (A - B) = frobSq (Uᴴ * (A - B) * V) := by
      rw [frobSq_mul_unitary _ hB.eigenvectorUnitary.2, frobSq_unitary_mul hUstar]
    rw [h1, h2, hdiff_q, hdiff_id]
    unfold frobSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hfq : ((q (hA.eigenvalues i) : ℝ) : ℂ) * W i j - W i j * ((q (hB.eigenvalues j) : ℝ) : ℂ) =
        (((q (hA.eigenvalues i) - q (hB.eigenvalues j) : ℝ) : ℂ)) * W i j := by push_cast; ring
    have hfi : ((hA.eigenvalues i : ℝ) : ℂ) * W i j - W i j * ((hB.eigenvalues j : ℝ) : ℂ) =
        (((hA.eigenvalues i - hB.eigenvalues j : ℝ) : ℂ)) * W i j := by push_cast; ring
    rw [hfq, hfi, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow]
    have hlip_sq := pow_le_pow_left₀ (abs_nonneg _) (hlip i j) 2
    rw [mul_pow] at hlip_sq
    calc ‖q (hA.eigenvalues i) - q (hB.eigenvalues j)‖ ^ 2 * ‖W i j‖ ^ 2
        ≤ (L ^ 2 * ‖hA.eigenvalues i - hB.eigenvalues j‖ ^ 2) * ‖W i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlip_sq (sq_nonneg _)
      _ = L ^ 2 * (‖hA.eigenvalues i - hB.eigenvalues j‖ ^ 2 * ‖W i j‖ ^ 2) := by ring
  calc frobNorm (hermMap q hA - hermMap q hB) = Real.sqrt (frobSq _) := rfl
    _ ≤ Real.sqrt (L ^ 2 * frobSq (A - B)) := Real.sqrt_le_sqrt hsq
    _ = L * frobNorm (A - B) := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]; rfl

noncomputable def hermTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i : ι, |hA.eigenvalues i|

lemma hermTraceNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : 0 ≤ hermTraceNorm hA :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma hermTraceNorm_le_sqrt_card_frob {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hermTraceNorm hA ≤ Real.sqrt (Fintype.card ι : ℝ) * frobNorm A := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun _ => (1 : ℝ)) (fun i => |hA.eigenvalues i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hfrob : frobSq A = ∑ i : ι, (hA.eigenvalues i) ^ 2 := by
    conv_lhs => rw [spectral_decomp_mul hA]
    have hUstar : (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ ∈ Matrix.unitaryGroup ι ℂ :=
      unitary_conjTranspose_mem hA.eigenvectorUnitary.2
    rw [frobSq_mul_unitary _ hUstar, frobSq_unitary_mul hA.eigenvectorUnitary.2, frobSq_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hfrob] at hcs
  calc hermTraceNorm hA = ∑ i : ι, |hA.eigenvalues i| := rfl
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * frobSq A) := Real.le_sqrt_of_sq_le hcs
    _ = Real.sqrt (Fintype.card ι : ℝ) * frobNorm A := Real.sqrt_mul (Nat.cast_nonneg _) _

lemma re_trace_mul_le_hermTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S X : Matrix ι ι ℂ} (hS : opNorm S ≤ 1) (hX : X.IsHermitian) :
    (S * X).trace.re ≤ hermTraceNorm hX := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.2
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := unitary_conjTranspose_mem hX.eigenvectorUnitary.2
  let T : Matrix ι ι ℂ := Uᴴ * S * U
  have hT_op : opNorm T ≤ 1 := by
    dsimp only [T]
    rw [opNorm_mul_unitary _ hX.eigenvectorUnitary.2, opNorm_unitary_mul hUstar]
    exact hS
  have htr : (S * X).trace = ∑ i : ι, T i i * ((hX.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [spectral_decomp_mul hX]
    have hcyc : (S * (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ)).trace =
        (T * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))).trace := by
      dsimp only [T]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hdiag : ‖T i i‖ ≤ 1 := by
    let e : ι → ℂ := Pi.single i 1
    have he : vecNorm e = 1 := by
      unfold vecNorm vecSq
      have h1 : (∑ j : ι, ‖e j‖ ^ 2) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hji; simp [e, Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, Real.sqrt_one]
    have hTi : ‖T i i‖ ≤ vecNorm (T.mulVec e) := by
      have hcomp : (T.mulVec e) i = T i i := by
        simp only [Matrix.mulVec, dotProduct, e]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← hcomp]
      have hsq : ‖(T.mulVec e) i‖ ^ 2 ≤ vecSq (T.mulVec e) :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖(T.mulVec e) j‖) (Finset.mem_univ i)
      exact Real.le_sqrt_of_sq_le hsq
    calc ‖T i i‖ ≤ vecNorm (T.mulVec e) := hTi
      _ ≤ opNorm T * vecNorm e := vecNorm_mulVec_le_opNorm T e
      _ ≤ 1 * 1 := by rw [he]; linarith
      _ = 1 := one_mul 1
  have hre : |(T i i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hdiag
  calc (T i i).re * hX.eigenvalues i ≤ |(T i i).re * hX.eigenvalues i| := le_abs_self _
    _ = |(T i i).re| * |hX.eigenvalues i| := abs_mul _ _
    _ ≤ 1 * |hX.eigenvalues i| := mul_le_mul_of_nonneg_right hre (abs_nonneg _)
    _ = |hX.eigenvalues i| := one_mul _

lemma psd_sqrt_frob_sq_le_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    frobSq (hermMap Real.sqrt hM.isHermitian - hermMap Real.sqrt hN.isHermitian) ≤
      hermTraceNorm (hM.isHermitian.sub hN.isHermitian) := by
  let A := hermMap Real.sqrt hM.isHermitian
  let B := hermMap Real.sqrt hN.isHermitian
  have hA_herm : A.IsHermitian := hermMap_isHermitian _ _
  have hB_herm : B.IsHermitian := hermMap_isHermitian _ _
  have hAA : A * A = M := by
    dsimp only [A]
    rw [hermMap_mul]
    have hfn : ∀ i : ι, Real.sqrt (hM.isHermitian.eigenvalues i) *
        Real.sqrt (hM.isHermitian.eigenvalues i) = hM.isHermitian.eigenvalues i := fun i =>
      Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
    unfold hermMap
    conv_rhs => rw [spectral_decomp_mul hM.isHermitian]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hfn]
  have hBB : B * B = N := by
    dsimp only [B]
    rw [hermMap_mul]
    have hfn : ∀ i : ι, Real.sqrt (hN.isHermitian.eigenvalues i) *
        Real.sqrt (hN.isHermitian.eigenvalues i) = hN.isHermitian.eigenvalues i := fun i =>
      Real.mul_self_sqrt (hN.eigenvalues_nonneg i)
    unfold hermMap
    conv_rhs => rw [spectral_decomp_mul hN.isHermitian]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hfn]
  have hA_psd : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ A.mulVec v).re := fun v => by
    let U : Matrix ι ι ℂ := hM.isHermitian.eigenvectorUnitary
    let w := Uᴴ.mulVec v
    have hcalc : star v ⬝ᵥ A.mulVec v =
        ∑ i : ι, ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ) * (star (w i) * w i) := by
      dsimp only [A, hermMap, w]
      have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ).mulVec v =
          star (Uᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal (fun i => ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ))).mulVec (Uᴴ.mulVec v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcalc, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hB_psd : ∀ v : ι → ℂ, 0 ≤ (star v ⬝ᵥ B.mulVec v).re := fun v => by
    let U : Matrix ι ι ℂ := hN.isHermitian.eigenvectorUnitary
    let w := Uᴴ.mulVec v
    have hcalc : star v ⬝ᵥ B.mulVec v =
        ∑ i : ι, ((Real.sqrt (hN.isHermitian.eigenvalues i) : ℝ) : ℂ) * (star (w i) * w i) := by
      dsimp only [B, hermMap, w]
      have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun i => ((Real.sqrt (hN.isHermitian.eigenvalues i) : ℝ) : ℂ)) * Uᴴ).mulVec v =
          star (Uᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal (fun i => ((Real.sqrt (hN.isHermitian.eigenvalues i) : ℝ) : ℂ))).mulVec (Uᴴ.mulVec v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcalc, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  let S := A - B
  have hS : S.IsHermitian := hA_herm.sub hB_herm
  let sgnS := hermMap (fun x => if 0 ≤ x then (1 : ℝ) else -1) hS
  let absS := hermMap abs hS
  have hsgn_op : opNorm sgnS ≤ 1 := by
    dsimp only [sgnS, hermMap]
    have hUstar : (hS.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ ∈ Matrix.unitaryGroup ι ℂ :=
      unitary_conjTranspose_mem hS.eigenvectorUnitary.2
    rw [opNorm_mul_unitary _ hUstar, opNorm_unitary_mul hS.eigenvectorUnitary.2,
        opNorm_le_iff _ (by norm_num)]
    intro v
    rw [one_mul]
    have hsq : vecSq ((Matrix.diagonal fun i => (((if 0 ≤ hS.eigenvalues i then (1 : ℝ) else -1) : ℝ) : ℂ)).mulVec v) ≤ vecSq v := by
      unfold vecSq
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real]
      split_ifs <;> simp
    exact Real.sqrt_le_sqrt hsq
  have htr_id : (absS * (A + B)).trace = (sgnS * (M - N)).trace := by
    have hMN : M - N = A * S + S * B := by
      rw [← hAA, ← hBB]; dsimp only [S]; noncomm_ring
    have hSA : sgnS * S = absS := by
      dsimp only [sgnS, absS]
      have h := hermMap_mul (fun x => if 0 ≤ x then (1 : ℝ) else -1) id hS
      rw [hermMap_id] at h; rw [h]
      unfold hermMap; congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq]
        split_ifs with hx
        · rw [abs_of_nonneg hx, one_mul]
        · push Not at hx; rw [abs_of_neg hx]; push_cast; ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hAS : S * sgnS = absS := by
      dsimp only [sgnS, absS]
      have h := hermMap_mul id (fun x => if 0 ≤ x then (1 : ℝ) else -1) hS
      rw [hermMap_id] at h; rw [h]
      unfold hermMap; congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq]
        split_ifs with hx
        · rw [abs_of_nonneg hx, mul_one]
        · push Not at hx; rw [abs_of_neg hx]; push_cast; ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hMN, Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add]
    have ht1 : (sgnS * (A * S)).trace = (absS * A).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (sgnS * A) S, ← Matrix.mul_assoc, hAS]
    have ht2 : (sgnS * (S * B)).trace = (absS * B).trace := by
      rw [← Matrix.mul_assoc, hSA]
    rw [ht1, ht2]
  have hle_tr : frobSq S ≤ (absS * (A + B)).trace.re := by
    let U : Matrix ι ι ℂ := hS.eigenvectorUnitary
    have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.2
    have hS_frob : frobSq S = ∑ i : ι, (hS.eigenvalues i) ^ 2 := by
      conv_lhs => rw [spectral_decomp_mul hS]
      have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := unitary_conjTranspose_mem hS.eigenvectorUnitary.2
      rw [frobSq_mul_unitary _ hUstar, frobSq_unitary_mul hS.eigenvectorUnitary.2, frobSq_diagonal]
      refine Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have htr_abs : (absS * (A + B)).trace.re =
        ∑ i : ι, |hS.eigenvalues i| * ((Uᴴ * (A + B) * U) i i).re := by
      dsimp only [absS, hermMap]
      have hcyc : (U * Matrix.diagonal (fun i => ((|hS.eigenvalues i| : ℝ) : ℂ)) * Uᴴ * (A + B)).trace =
          (Matrix.diagonal (fun i => ((|hS.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * (A + B) * U)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
        simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.diag_apply, Matrix.diagonal_mul]
    rw [hS_frob, htr_abs]
    refine Finset.sum_le_sum fun i _ => ?_
    let u : ι → ℂ := fun k => U k i
    have huA : ((Uᴴ * A * U) i i).re = (star u ⬝ᵥ A.mulVec u).re := by
      congr 1; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have huB : ((Uᴴ * B * U) i i).re = (star u ⬝ᵥ B.mulVec u).re := by
      congr 1; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have huS : ((Uᴴ * S * U) i i).re = hS.eigenvalues i := by
      have hdiag : Uᴴ * S * U = Matrix.diagonal (fun j => ((hS.eigenvalues j : ℝ) : ℂ)) := by
        conv_lhs => rw [spectral_decomp_mul hS]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, Matrix.mul_one]
      rw [hdiag, Matrix.diagonal_apply_eq, Complex.ofReal_re]
    have hadd_re : ((Uᴴ * (A + B) * U) i i).re = ((Uᴴ * A * U) i i).re + ((Uᴴ * B * U) i i).re := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re]
    have hsub_re : ((Uᴴ * S * U) i i).re = ((Uᴴ * A * U) i i).re - ((Uᴴ * B * U) i i).re := by
      dsimp only [S]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re]
    have ha_nn : 0 ≤ ((Uᴴ * A * U) i i).re := by rw [huA]; exact hA_psd u
    have hb_nn : 0 ≤ ((Uᴴ * B * U) i i).re := by rw [huB]; exact hB_psd u
    have habs : |hS.eigenvalues i| ≤ ((Uᴴ * (A + B) * U) i i).re := by
      rw [← huS, hsub_re, hadd_re, abs_le]; constructor <;> linarith
    have hsq_eq : (hS.eigenvalues i) ^ 2 = |hS.eigenvalues i| * |hS.eigenvalues i| := by
      rw [← sq_abs, sq]
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  calc frobSq S ≤ (absS * (A + B)).trace.re := hle_tr
    _ = (sgnS * (M - N)).trace.re := by rw [htr_id]
    _ ≤ hermTraceNorm (hM.isHermitian.sub hN.isHermitian) := re_trace_mul_le_hermTraceNorm hsgn_op _

lemma purification_unitary_transfer {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    (Z : Matrix m r ℂ) {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) :
    have hρ : (Z * Zᴴ).PosSemidef := posSemidef_mul_conjTranspose_self Z
    have hUρU : (U * (Z * Zᴴ) * Uᴴ).PosSemidef := by
      have heq : U * (Z * Zᴴ) * Uᴴ = (U * Z) * (U * Z)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [heq]; exact posSemidef_mul_conjTranspose_self (U * Z)
    ∃ D : Matrix r r ℂ, D ∈ Matrix.unitaryGroup r ℂ ∧
      frobSq (U * Z - Z * D) ≤ hermTraceNorm (hUρU.isHermitian.sub hρ.isHermitian) := by
  intro hρ hUρU
  have hpolar_max : ∀ (X : Matrix r r ℂ),
      ∃ D : Matrix r r ℂ, D ∈ Matrix.unitaryGroup r ℂ ∧ (X * D).PosSemidef := by
    intro X
    let hXX : (Xᴴ * X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
    let V : Matrix r r ℂ := hXX.isHermitian.eigenvectorUnitary
    have hV : V ∈ Matrix.unitaryGroup r ℂ := hXX.isHermitian.eigenvectorUnitary.2
    let σ : r → ℝ := fun j => Real.sqrt (hXX.isHermitian.eigenvalues j)
    let xv : r → (r → ℂ) := fun j => X.mulVec (fun k => V k j)
    have hxv_ip : ∀ i j : r, star (xv i) ⬝ᵥ xv j = if i = j then (((σ i) ^ 2 : ℝ) : ℂ) else 0 := by
      intro i j
      dsimp only [xv]
      have h1 : star (X.mulVec fun k => V k i) ⬝ᵥ X.mulVec (fun k => V k j) =
          (Vᴴ * (Xᴴ * X) * V) i j := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply,
                   Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [star_sum, star_mul', Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1]
      have hdiag : Vᴴ * (Xᴴ * X) * V = Matrix.diagonal (fun k => ((hXX.isHermitian.eigenvalues k : ℝ) : ℂ)) := by
        conv_lhs => rw [spectral_decomp_mul hXX.isHermitian]
        have hV1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hV1, Matrix.one_mul, Matrix.mul_one]
      rw [hdiag]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, Matrix.diagonal_apply_eq]
        dsimp only [σ]; rw [Real.sq_sqrt (hXX.eigenvalues_nonneg i)]
      · rw [if_neg hij, Matrix.diagonal_apply_ne _ hij]
    let S : Set r := {j : r | 0 < σ j}
    let eS : S → EuclideanSpace ℂ r := fun j =>
      WithLp.equiv 2 (r → ℂ) |>.symm (fun k => Complex.ofReal ((σ j.1)⁻¹) * xv j.1 k)
    have heS_ortho : Orthonormal ℂ eS := by
      rw [orthonormal_iff_ite]
      intro a b
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (fun k => Complex.ofReal ((σ a.1)⁻¹) * xv a.1 k) ⬝ᵥ
             (fun k => Complex.ofReal ((σ b.1)⁻¹) * xv b.1 k) = _
      have hpull : star (fun k => Complex.ofReal ((σ a.1)⁻¹) * xv a.1 k) ⬝ᵥ
          (fun k => Complex.ofReal ((σ b.1)⁻¹) * xv b.1 k) =
          Complex.ofReal ((σ a.1)⁻¹ * (σ b.1)⁻¹) * (star (xv a.1) ⬝ᵥ xv b.1) := by
        simp only [dotProduct, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
                   Finset.mul_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull, hxv_ip a.1 b.1]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, if_pos rfl]
        have hpos : σ a.1 ≠ 0 := a.2.ne'
        rw [← Complex.ofReal_mul]
        have : (σ a.1)⁻¹ * (σ a.1)⁻¹ * (σ a.1) ^ 2 = 1 := by field_simp [hpos]
        rw [this, Complex.ofReal_one]
      · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        rw [if_neg hne, if_neg hab, mul_zero]
    have hcard_r : Module.finrank ℂ (EuclideanSpace ℂ r) = Fintype.card r := finrank_euclideanSpace
    let v0 : r → EuclideanSpace ℂ r := fun j => if h : 0 < σ j then eS ⟨j, h⟩ else 0
    have hv0_ortho : Orthonormal ℂ (S.domRestrict v0) := by
      rw [orthonormal_iff_ite]
      intro a b
      dsimp only [Set.domRestrict_apply, v0]
      have ha : 0 < σ a.1 := a.2
      have hb : 0 < σ b.1 := b.2
      rw [dif_pos ha, dif_pos hb]
      exact (orthonormal_iff_ite.mp heS_ortho) a b
    obtain ⟨b', hb'⟩ := hv0_ortho.exists_orthonormalBasis_extension_of_card_eq hcard_r
    let W : Matrix r r ℂ := fun k j => (b' j : EuclideanSpace ℂ r) k
    have hW_mem : W ∈ Matrix.unitaryGroup r ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      change (Wᴴ * W) i j = (1 : Matrix r r ℂ) i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
      dsimp only [W]
      have hip := b'.orthonormal
      have h := (orthonormal_iff_ite.mp hip) i j
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa [dotProduct, Pi.star_apply] using h
    have hXV : X * V = W * Matrix.diagonal (fun j => Complex.ofReal (σ j)) := by
      ext k j
      simp only [Matrix.mul_diagonal]
      have hcol : (X * V) k j = xv j k := rfl
      rw [hcol]
      by_cases hpos : 0 < σ j
      · have hbj : b' j = eS ⟨j, hpos⟩ := by
          have := hb' j hpos
          simpa [v0, dif_pos hpos] using this
        have hWkj : W k j = Complex.ofReal ((σ j)⁻¹) * xv j k := by
          change (b' j : EuclideanSpace ℂ r) k = _
          rw [hbj]; rfl
        rw [hWkj, mul_comm, ← mul_assoc]
        have h1 : Complex.ofReal (σ j) * Complex.ofReal ((σ j)⁻¹) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
        rw [h1, one_mul]
      · have hσ0 : σ j = 0 := le_antisymm (not_lt.mp hpos) (Real.sqrt_nonneg _)
        have hxv0 : xv j k = 0 := by
          have hnorm0 : vecSq (xv j) = 0 := by
            rw [vecSq_eq_dotProduct, hxv_ip j j, if_pos rfl, hσ0]; simp
          have hkj : ‖xv j k‖ ^ 2 = 0 := le_antisymm
            ((Finset.single_le_sum (fun l _ => sq_nonneg ‖xv j l‖) (Finset.mem_univ k)).trans hnorm0.le)
            (sq_nonneg _)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hkj)
        rw [hxv0, hσ0]; simp
    have hWstar : Wᴴ ∈ Matrix.unitaryGroup r ℂ := unitary_conjTranspose_mem hW_mem
    let D : Matrix r r ℂ := V * Wᴴ
    have hD_mem : D ∈ Matrix.unitaryGroup r ℂ := Submonoid.mul_mem _ hV hWstar
    have hXD : X * D = W * Matrix.diagonal (fun j => Complex.ofReal (σ j)) * Wᴴ := by
      dsimp only [D]; rw [← Matrix.mul_assoc, hXV]
    refine ⟨D, hD_mem, ?_⟩
    rw [hXD]
    let Ssqrt : Matrix r r ℂ := W * Matrix.diagonal (fun j => Complex.ofReal (Real.sqrt (σ j)))
    have hfac : W * Matrix.diagonal (fun j => Complex.ofReal (σ j)) * Wᴴ = Ssqrt * Ssqrtᴴ := by
      dsimp only [Ssqrt]
      rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
      calc W * Matrix.diagonal (fun j => Complex.ofReal (σ j)) * Wᴴ
          = W * (Matrix.diagonal (fun j => Complex.ofReal (Real.sqrt (σ j))) *
                 Matrix.diagonal (star fun j => Complex.ofReal (Real.sqrt (σ j)))) * Wᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext j
            simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
            rw [Real.mul_self_sqrt (show 0 ≤ σ j from Real.sqrt_nonneg _)]
        _ = (W * Matrix.diagonal (fun j => Complex.ofReal (Real.sqrt (σ j)))) *
              (Matrix.diagonal (star fun j => Complex.ofReal (Real.sqrt (σ j))) * Wᴴ) := by
            simp only [Matrix.mul_assoc]
    rw [hfac]
    exact posSemidef_mul_conjTranspose_self Ssqrt

  let P : Matrix m m ℂ := hermMap Real.sqrt hρ.isHermitian
  let Q : Matrix m m ℂ := hermMap Real.sqrt hUρU.isHermitian
  have hQ_eq : Q = U * P * Uᴴ := hermMap_conj_unitary Real.sqrt hρ.isHermitian hU
  let Minv : Matrix m m ℂ := hermMap (fun x => if x = 0 then 0 else (Real.sqrt x)⁻¹) hρ.isHermitian
  let Pran : Matrix m m ℂ := hermMap (fun x => if x = 0 then 0 else 1) hρ.isHermitian
  have hP_Minv : P * Minv = Pran := by
    dsimp only [P, Minv, Pran]
    rw [hermMap_mul]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      by_cases h0 : hρ.isHermitian.eigenvalues i = 0
      · simp [h0]
      · have hpos : 0 < hρ.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm h0)
        simp only [if_neg h0]
        rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hPran_P : Pran * P = P := by
    dsimp only [Pran, P]
    rw [hermMap_mul]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      by_cases h0 : hρ.isHermitian.eigenvalues i = 0
      · simp [h0]
      · simp [h0]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hP_Pran : P * Pran = P := by
    dsimp only [Pran, P]
    rw [hermMap_mul]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      by_cases h0 : hρ.isHermitian.eigenvalues i = 0
      · simp [h0]
      · simp [h0]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hMinv_ρ_Minv : Minv * (Z * Zᴴ) * Minv = Pran := by
    conv_lhs => arg 1; arg 2; rw [← hermMap_id hρ.isHermitian]
    dsimp only [Minv, Pran]
    rw [hermMap_mul, hermMap_mul]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq]
      by_cases h0 : hρ.isHermitian.eigenvalues i = 0
      · simp [h0]
      · have hpos : 0 < hρ.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm h0)
        simp only [if_neg h0]
        have hsq : (Real.sqrt (hρ.isHermitian.eigenvalues i))⁻¹ * hρ.isHermitian.eigenvalues i *
            (Real.sqrt (hρ.isHermitian.eigenvalues i))⁻¹ = 1 := by
          have hs := Real.mul_self_sqrt hpos.le
          have hne : Real.sqrt (hρ.isHermitian.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp [hne]; linarith
        rw [hsq]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hPran_Z : Pran * Z = Z := by
    have h0 : frobSq ((1 - Pran) * Z) = 0 := by
      rw [frobSq_eq_trace_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Z Zᴴ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          (hermMap_isHermitian _ _).eq]
      have hkill : (1 - Pran) * (Z * Zᴴ) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul]
        have hPρ : Pran * (Z * Zᴴ) = Z * Zᴴ := by
          conv_lhs => arg 2; rw [← hermMap_id hρ.isHermitian]
          dsimp only [Pran]; rw [hermMap_mul]
          conv_rhs => rw [← hermMap_id hρ.isHermitian]
          unfold hermMap; congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq]
            by_cases hz : hρ.isHermitian.eigenvalues i = 0 <;> simp [hz]
          · simp [Matrix.diagonal_apply_ne _ hij]
        rw [hPρ, sub_self]
      rw [← Matrix.mul_assoc (1 - Pran), hkill, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    have hdiff0 : (1 - Pran) * Z = 0 := by
      let E : Matrix m r ℂ := (1 - Pran) * Z
      change E = 0
      ext i j
      have hle : ‖E i j‖ ^ 2 ≤ frobSq E := by
        unfold frobSq
        calc ‖E i j‖ ^ 2
            ≤ ∑ j' : r, ‖E i j'‖ ^ 2 :=
              Finset.single_le_sum (f := fun j' => ‖E i j'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          _ ≤ ∑ i' : m, ∑ j' : r, ‖E i' j'‖ ^ 2 :=
              Finset.single_le_sum (f := fun i' => ∑ j' : r, ‖E i' j'‖ ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [show frobSq E = 0 from h0] at hle
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hdiff0
    exact hdiff0.symm
  let V : Matrix m r ℂ := Minv * Z
  have hPV : P * V = Z := by
    dsimp only [V]; rw [← Matrix.mul_assoc, hP_Minv, hPran_Z]
  have hVV : V * Vᴴ = Pran := by
    dsimp only [V]
    rw [Matrix.conjTranspose_mul, (hermMap_isHermitian _ _).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc Z Zᴴ, ← Matrix.mul_assoc, hMinv_ρ_Minv]
  have hV_op : opNorm V ≤ 1 := by
    rw [← opNorm_conjTranspose, opNorm_le_iff _ (by norm_num)]
    intro v
    rw [one_mul]
    have hsq : vecSq (Vᴴ.mulVec v) ≤ vecSq v := by
      rw [vecSq_eq_dotProduct]
      have h1 : star (Vᴴ.mulVec v) ⬝ᵥ Vᴴ.mulVec v = star v ⬝ᵥ Pran.mulVec v := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
            ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hVV]
      rw [h1]
      let Uρ : Matrix m m ℂ := hρ.isHermitian.eigenvectorUnitary
      let w := Uρᴴ.mulVec v
      have hUρstar : Uρᴴ ∈ Matrix.unitaryGroup m ℂ :=
        unitary_conjTranspose_mem hρ.isHermitian.eigenvectorUnitary.2
      have hw : vecSq w = vecSq v := vecSq_unitary_mulVec hUρstar v
      rw [← hw]
      have hcalc : (star v ⬝ᵥ Pran.mulVec v).re =
          ∑ i : m, (if hρ.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1) * ‖w i‖ ^ 2 := by
        have hdot : star v ⬝ᵥ Pran.mulVec v =
            ∑ i : m, ((if hρ.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) * (star (w i) * w i) := by
          dsimp only [Pran, hermMap, w]
          have h2 : star v ⬝ᵥ (Uρ * Matrix.diagonal (fun i => ((if hρ.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) * Uρᴴ).mulVec v =
              star (Uρᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal (fun i => ((if hρ.isHermitian.eigenvalues i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ))).mulVec (Uρᴴ.mulVec v) := by
            rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [h2]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hdot, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hcalc]
      unfold vecSq
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> nlinarith [sq_nonneg ‖w i‖]
    exact Real.sqrt_le_sqrt hsq
  let X : Matrix r r ℂ := Zᴴ * Uᴴ * Z
  let B : Matrix r r ℂ := Vᴴ * U * V
  have hB_op : opNorm B ≤ 1 := by
    dsimp only [B]
    calc opNorm (Vᴴ * U * V)
        ≤ opNorm (Vᴴ * U) * opNorm V := opNorm_mul_le _ _
      _ = opNorm Vᴴ * opNorm V := by rw [opNorm_mul_unitary _ hU]
      _ = opNorm V * opNorm V := by rw [opNorm_conjTranspose]
      _ ≤ 1 * 1 := mul_le_mul hV_op hV_op (opNorm_nonneg V) (by norm_num)
      _ = 1 := one_mul 1
  have htr_XB : (X * B).trace = (P * Q).trace := by
    dsimp only [X, B]
    rw [← hPV, Matrix.conjTranspose_mul, (hermMap_isHermitian _ _).eq, hQ_eq]
    calc (Vᴴ * P * Uᴴ * (P * V) * (Vᴴ * U * V)).trace
        = (V * (Vᴴ * P * Uᴴ * (P * V) * (Vᴴ * U))).trace := by
          rw [← Matrix.mul_assoc (Vᴴ * P * Uᴴ * (P * V)) (Vᴴ * U) V, Matrix.trace_mul_comm]
      _ = ((V * Vᴴ) * P * Uᴴ * P * (V * Vᴴ) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (Pran * P * Uᴴ * P * Pran * U).trace := by rw [hVV]
      _ = (P * Uᴴ * P * U).trace := by rw [hPran_P, Matrix.mul_assoc (P * Uᴴ) P Pran, hP_Pran]
      _ = (U * (P * Uᴴ * P)).trace := by rw [Matrix.trace_mul_comm]
      _ = ((U * P * Uᴴ) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (U * P * Uᴴ)).trace := by rw [Matrix.trace_mul_comm]
  obtain ⟨D, hD_mem, hXD_psd⟩ := hpolar_max X
  refine ⟨D, hD_mem, ?_⟩
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hD1 : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD_mem
  have hD1' : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_mem
  have hDstar : Dᴴ ∈ Matrix.unitaryGroup r ℂ := unitary_conjTranspose_mem hD_mem
  have hDB_op : opNorm (Dᴴ * B) ≤ 1 := by
    rw [opNorm_unitary_mul hDstar]; exact hB_op
  have htr_le : (P * Q).trace.re ≤ (X * D).trace.re := by
    rw [← htr_XB]
    have hrewrite : (X * B).trace = ((Dᴴ * B) * (X * D)).trace := by
      calc (X * B).trace = (X * (D * Dᴴ) * B).trace := by rw [hD1, Matrix.mul_one]
        _ = ((X * D) * (Dᴴ * B)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Dᴴ * B) * (X * D)).trace := Matrix.trace_mul_comm _ _
    rw [hrewrite]
    have hnorm_eq : hermTraceNorm hXD_psd.isHermitian = (X * D).trace.re := by
      unfold hermTraceNorm
      have htr_eig : (X * D).trace.re = ∑ i : r, hXD_psd.isHermitian.eigenvalues i := by
        let UX : Matrix r r ℂ := hXD_psd.isHermitian.eigenvectorUnitary
        have hUX1 : UXᴴ * UX = 1 := Matrix.mem_unitaryGroup_iff'.mp hXD_psd.isHermitian.eigenvectorUnitary.2
        have h1 : (X * D).trace = (Matrix.diagonal (fun i => Complex.ofReal (hXD_psd.isHermitian.eigenvalues i))).trace := by
          conv_lhs => rw [spectral_decomp_mul hXD_psd.isHermitian]
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUX1, Matrix.one_mul]
        rw [h1, Matrix.trace_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
      rw [htr_eig]
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hXD_psd.eigenvalues_nonneg i)
    rw [← hnorm_eq]
    exact re_trace_mul_le_hermTraceNorm hDB_op hXD_psd.isHermitian

  have hfrob_UZ : frobSq (U * Z - Z * D) = 2 * (Z * Zᴴ).trace.re - 2 * (X * D).trace.re := by
    rw [frobSq_eq_trace, Matrix.conjTranspose_sub, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have ht1 : ((U * Z)ᴴ * (U * Z)).trace = (Z * Zᴴ).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
          Matrix.trace_mul_comm]
    have ht2 : ((Z * D)ᴴ * (Z * D)).trace = (Z * Zᴴ).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Dᴴ, ← Matrix.mul_assoc,
          Matrix.mul_assoc (Zᴴ * Z), hD1, Matrix.mul_one, Matrix.trace_mul_comm]
    have ht3 : ((U * Z)ᴴ * (Z * D)).trace = (X * D).trace := by
      dsimp only [X]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have ht4 : ((Z * D)ᴴ * (U * Z)).trace.re = (X * D).trace.re := by
      have hconj : ((Z * D)ᴴ * (U * Z)) = (X * D)ᴴ := by
        dsimp only [X]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [hconj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [ht1, ht2, ht3, ht4]; ring
  have hfrob_QP : frobSq (Q - P) = 2 * (Z * Zᴴ).trace.re - 2 * (P * Q).trace.re := by
    rw [frobSq_eq_trace_mul_conjTranspose, Matrix.conjTranspose_sub,
        (hermMap_isHermitian _ _).eq, (hermMap_isHermitian _ _).eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have hP2 : P * P = Z * Zᴴ := by
      dsimp only [P]; rw [hermMap_mul]
      conv_rhs => rw [← hermMap_id hρ.isHermitian]
      unfold hermMap; congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq,
          Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hQ2 : Q * Q = U * (Z * Zᴴ) * Uᴴ := by
      calc Q * Q = (U * P * Uᴴ) * (U * P * Uᴴ) := by rw [hQ_eq]
        _ = U * P * (Uᴴ * U) * P * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (P * P) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (Z * Zᴴ) * Uᴴ := by rw [hP2]
    have htQ2 : (Q * Q).trace = (Z * Zᴴ).trace := by
      rw [hQ2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
    rw [hP2, htQ2, Matrix.trace_mul_comm Q P]; ring
  calc frobSq (U * Z - Z * D)
      = 2 * (Z * Zᴴ).trace.re - 2 * (X * D).trace.re := hfrob_UZ
    _ ≤ 2 * (Z * Zᴴ).trace.re - 2 * (P * Q).trace.re := by linarith
    _ = frobSq (Q - P) := hfrob_QP.symm
    _ ≤ hermTraceNorm (hUρU.isHermitian.sub hρ.isHermitian) := psd_sqrt_frob_sq_le_traceNorm hUρU hρ

lemma hermMap_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (hermMap f hA).trace.re = ∑ i : ι, f (hA.eigenvalues i) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have htr : (hermMap f hA).trace = (Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i)))).trace := by
    unfold hermMap
    change (U * Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i))) * Uᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

lemma hermMap_frobSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    frobSq (hermMap f hA) = ∑ i : ι, (f (hA.eigenvalues i)) ^ 2 := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := unitary_conjTranspose_mem hA.eigenvectorUnitary.2
  unfold hermMap
  change frobSq (U * Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i))) * Uᴴ) = _
  rw [frobSq_mul_unitary _ hUstar, frobSq_unitary_mul hA.eigenvectorUnitary.2, frobSq_diagonal]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma hermMap_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i : ι, |f (hA.eigenvalues i)| ≤ C) :
    opNorm (hermMap f hA) ≤ C := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := unitary_conjTranspose_mem hA.eigenvectorUnitary.2
  unfold hermMap
  change opNorm (U * Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i))) * Uᴴ) ≤ C
  rw [opNorm_mul_unitary _ hUstar, opNorm_unitary_mul hA.eigenvectorUnitary.2, opNorm_le_iff _ hC]
  intro v
  have hsq : vecSq ((Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i)))).mulVec v) ≤
      C ^ 2 * vecSq v := by
    unfold vecSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf i) 2) (sq_nonneg _)
  calc vecNorm ((Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i)))).mulVec v)
      = Real.sqrt (vecSq ((Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i)))).mulVec v)) := rfl
    _ ≤ Real.sqrt (C ^ 2 * vecSq v) := Real.sqrt_le_sqrt hsq
    _ = C * vecNorm v := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]; rfl

lemma hermMap_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → ℝ} {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hf : ∀ i : ι, 0 ≤ f (hA.eigenvalues i)) :
    (hermMap f hA).PosSemidef := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let S : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (f (hA.eigenvalues i))))
  have heq : hermMap f hA = S * Sᴴ := by
    dsimp only [hermMap, S]
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    calc U * Matrix.diagonal (fun i => Complex.ofReal (f (hA.eigenvalues i))) * Uᴴ
        = U * (Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (f (hA.eigenvalues i)))) *
               Matrix.diagonal (star fun i => Complex.ofReal (Real.sqrt (f (hA.eigenvalues i))))) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                     Real.mul_self_sqrt (hf i)]
      _ = (U * Matrix.diagonal (fun i => Complex.ofReal (Real.sqrt (f (hA.eigenvalues i))))) *
            (Matrix.diagonal (star fun i => Complex.ofReal (Real.sqrt (f (hA.eigenvalues i)))) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
  rw [heq]
  exact posSemidef_mul_conjTranspose_self S

lemma norm_trace_conjTranspose_mul_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) :
    ‖(Aᴴ * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have htr : (Aᴴ * B).trace = ∑ i : m, ∑ j : n, star (A i j) * B i j := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [htr]
  have hcs : ‖∑ i : m, ∑ j : n, star (A i j) * B i j‖ ≤
      Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * Real.sqrt (∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) := by
    calc ‖∑ i : m, ∑ j : n, star (A i j) * B i j‖
        ≤ ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ := by
          calc ‖∑ i : m, ∑ j : n, star (A i j) * B i j‖
              ≤ ∑ i : m, ‖∑ j : n, star (A i j) * B i j‖ := norm_sum_le _ _
            _ ≤ ∑ i : m, ∑ j : n, ‖star (A i j) * B i j‖ :=
                Finset.sum_le_sum fun i _ => norm_sum_le _ _
            _ = ∑ i : m, ∑ j : n, ‖A i j‖ * ‖B i j‖ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [norm_mul, norm_star]
      _ = ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
          rw [Fintype.sum_prod_type]
      _ ≤ Real.sqrt (∑ p : m × n, ‖A p.1 p.2‖ ^ 2) * Real.sqrt (∑ p : m × n, ‖B p.1 p.2‖ ^ 2) := by
          have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
            (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
          have hnn : 0 ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ :=
            Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) * Real.sqrt (∑ i : m, ∑ j : n, ‖B i j‖ ^ 2) := by
          simp only [Fintype.sum_prod_type]
  exact hcs

lemma norm_trace_mul_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    ‖(A * B).trace‖ ≤ frobNorm A * frobNorm B := by
  have h := norm_trace_conjTranspose_mul_le Aᴴ B
  rwa [Matrix.conjTranspose_conjTranspose, frobNorm_conjTranspose] at h

lemma posSemidef_mul_trace_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  let S := hermMap Real.sqrt hA.isHermitian
  let T := hermMap Real.sqrt hB.isHermitian
  have hA2 : S * S = A := by
    dsimp only [S]; rw [hermMap_mul]
    conv_rhs => rw [← hermMap_id hA.isHermitian]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hB2 : T * T = B := by
    dsimp only [T]; rw [hermMap_mul]
    conv_rhs => rw [← hermMap_id hB.isHermitian]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq, Real.mul_self_sqrt (hB.eigenvalues_nonneg i)]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have htr : (A * B).trace.re = frobSq (S * T) := by
    rw [frobSq_eq_trace_mul_conjTranspose, Matrix.conjTranspose_mul,
        (hermMap_isHermitian _ _).eq, (hermMap_isHermitian _ _).eq]
    congr 1
    calc (A * B).trace = (S * S * (T * T)).trace := by rw [hA2, hB2]
      _ = (S * (S * (T * T))).trace := by rw [Matrix.mul_assoc]
      _ = ((S * (T * T)) * S).trace := Matrix.trace_mul_comm S (S * (T * T))
      _ = (S * T * (T * S)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  exact frobSq_nonneg _

lemma svd_hermMap_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) (r : ℝ → ℝ) :
    Bᴴ * hermMap r (posSemidef_mul_conjTranspose_self B).isHermitian * B =
    hermMap (fun x => x * r x) (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian := by
  let hA := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let hK := (posSemidef_mul_conjTranspose_self B).isHermitian
  let UA : Matrix n n ℂ := hA.eigenvectorUnitary
  let UK : Matrix m m ℂ := hK.eigenvectorUnitary
  have hUA1 : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hUA1' : UA * UAᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hUK1 : UKᴴ * UK = 1 := Matrix.mem_unitaryGroup_iff'.mp hK.eigenvectorUnitary.2
  have hUK1' : UK * UKᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hK.eigenvectorUnitary.2
  let M : Matrix m n ℂ := UKᴴ * B * UA
  have hMM_A : Mᴴ * M = Matrix.diagonal (fun j => Complex.ofReal (hA.eigenvalues j)) := by
    calc Mᴴ * M = (UKᴴ * B * UA)ᴴ * (UKᴴ * B * UA) := rfl
      _ = UAᴴ * Bᴴ * (UK * UKᴴ) * B * UA := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = UAᴴ * (Bᴴ * B) * UA := by rw [hUK1', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UAᴴ * (UA * Matrix.diagonal (fun j => Complex.ofReal (hA.eigenvalues j)) * UAᴴ) * UA := by
          conv_lhs => arg 1; arg 2; rw [spectral_decomp_mul hA]
      _ = (UAᴴ * UA) * Matrix.diagonal (fun j => Complex.ofReal (hA.eigenvalues j)) * (UAᴴ * UA) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => Complex.ofReal (hA.eigenvalues j)) := by
          rw [hUA1, Matrix.one_mul, Matrix.mul_one]
  have hMM_K : M * Mᴴ = Matrix.diagonal (fun i => Complex.ofReal (hK.eigenvalues i)) := by
    calc M * Mᴴ = (UKᴴ * B * UA) * (UKᴴ * B * UA)ᴴ := rfl
      _ = UKᴴ * B * (UA * UAᴴ) * Bᴴ * UK := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = UKᴴ * (B * Bᴴ) * UK := by rw [hUA1', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = UKᴴ * (UK * Matrix.diagonal (fun i => Complex.ofReal (hK.eigenvalues i)) * UKᴴ) * UK := by
          conv_lhs => arg 1; arg 2; rw [spectral_decomp_mul hK]
      _ = (UKᴴ * UK) * Matrix.diagonal (fun i => Complex.ofReal (hK.eigenvalues i)) * (UKᴴ * UK) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => Complex.ofReal (hK.eigenvalues i)) := by
          rw [hUK1, Matrix.one_mul, Matrix.mul_one]
  have hcomm : M * Matrix.diagonal (fun j => Complex.ofReal (hA.eigenvalues j)) =
      Matrix.diagonal (fun i => Complex.ofReal (hK.eigenvalues i)) * M := by
    rw [← hMM_A, ← hMM_K]; exact (Matrix.mul_assoc M Mᴴ M).symm
  have hmatch : ∀ (a : m) (b : n), M a b ≠ 0 → hK.eigenvalues a = hA.eigenvalues b := by
    intro a b hne
    have h1 := congr_fun (congr_fun hcomm a) b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have h2 : M a b * (Complex.ofReal (hA.eigenvalues b) - Complex.ofReal (hK.eigenvalues a)) = 0 := by
      linear_combination h1
    have h3 : Complex.ofReal (hA.eigenvalues b) - Complex.ofReal (hK.eigenvalues a) = 0 :=
      (mul_eq_zero.mp h2).resolve_left hne
    have h4 : Complex.ofReal (hA.eigenvalues b) = Complex.ofReal (hK.eigenvalues a) :=
      sub_eq_zero.mp h3
    exact (Complex.ofReal_injective h4).symm
  have hconj : UAᴴ * (Bᴴ * hermMap r hK * B) * UA =
      Matrix.diagonal (fun j => Complex.ofReal (hA.eigenvalues j * r (hA.eigenvalues j))) := by
    have hrewrite : UAᴴ * (Bᴴ * hermMap r hK * B) * UA =
        Mᴴ * Matrix.diagonal (fun a => Complex.ofReal (r (hK.eigenvalues a))) * M := by
      calc UAᴴ * (Bᴴ * hermMap r hK * B) * UA
          = UAᴴ * (Bᴴ * (UK * Matrix.diagonal (fun a => Complex.ofReal (r (hK.eigenvalues a))) * UKᴴ) * B) * UA := rfl
        _ = (UKᴴ * B * UA)ᴴ * Matrix.diagonal (fun a => Complex.ofReal (r (hK.eigenvalues a))) * (UKᴴ * B * UA) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
        _ = Mᴴ * Matrix.diagonal (fun a => Complex.ofReal (r (hK.eigenvalues a))) * M := rfl
    rw [hrewrite]
    ext i j
    have hterm : ∀ a : m,
        star (M a i) * (Complex.ofReal (r (hK.eigenvalues a)) * M a j) =
        Complex.ofReal (r (hA.eigenvalues i)) * (star (M a i) * M a j) := by
      intro a
      by_cases h0 : M a i = 0
      · simp [h0]
      · rw [hmatch a i h0]; ring
    have hsum : ∑ a : m, (∑ k : m, star (M k i) *
        (Matrix.diagonal (fun x => Complex.ofReal (r (hK.eigenvalues x)))) k a) * M a j =
        Complex.ofReal (r (hA.eigenvalues i)) * (Mᴴ * M) i j := by
      calc ∑ a : m, (∑ k : m, star (M k i) *
              (Matrix.diagonal (fun x => Complex.ofReal (r (hK.eigenvalues x)))) k a) * M a j
          = ∑ a : m, star (M a i) * (Complex.ofReal (r (hK.eigenvalues a)) * M a j) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · rw [Matrix.diagonal_apply_eq, mul_assoc]
            · intro k _ hka; rw [Matrix.diagonal_apply_ne _ hka, mul_zero]
            · intro ha; exact absurd (Finset.mem_univ a) ha
        _ = ∑ a : m, Complex.ofReal (r (hA.eigenvalues i)) * (star (M a i) * M a j) :=
            Finset.sum_congr rfl fun a _ => hterm a
        _ = Complex.ofReal (r (hA.eigenvalues i)) * (Mᴴ * M) i j := by
            rw [← Finset.mul_sum]; congr 1
    have hlhs : (Mᴴ * Matrix.diagonal (fun a => Complex.ofReal (r (hK.eigenvalues a))) * M) i j =
        ∑ a : m, (∑ k : m, star (M k i) *
          (Matrix.diagonal (fun x => Complex.ofReal (r (hK.eigenvalues x)))) k a) * M a j := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hlhs, hsum, hMM_A]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Complex.ofReal_mul]; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  calc Bᴴ * hermMap r hK * B
      = (UA * UAᴴ) * (Bᴴ * hermMap r hK * B) * (UA * UAᴴ) := by
        rw [hUA1', Matrix.one_mul, Matrix.mul_one]
    _ = UA * (UAᴴ * (Bᴴ * hermMap r hK * B) * UA) * UAᴴ := by simp only [Matrix.mul_assoc]
    _ = UA * Matrix.diagonal (fun j => Complex.ofReal (hA.eigenvalues j * r (hA.eigenvalues j))) * UAᴴ := by
        rw [hconj]
    _ = hermMap (fun x => x * r x) hA := rfl

lemma svd_hermMap_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℂ) {q : ℝ → ℝ} (hq0 : q 0 = 0) :
    Bᴴ * hermMap (fun x => if x = 0 then 0 else q x / x)
      (posSemidef_mul_conjTranspose_self B).isHermitian * B =
    hermMap q (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian := by
  rw [svd_hermMap_mul]
  unfold hermMap; congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    by_cases h0 : (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian.eigenvalues i = 0
    · simp [h0, hq0]
    · simp only [if_neg h0, mul_div_cancel₀ _ h0]
  · simp [Matrix.diagonal_apply_ne _ hij]

noncomputable def ordEig {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) : Fin r → ℝ :=
  hA.eigenvalues ∘ Tuple.sort hA.eigenvalues

lemma ordEig_mono {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) :
    Monotone (ordEig hA) :=
  Tuple.monotone_sort hA.eigenvalues

noncomputable def ordEigVec {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (j : Fin r) : Fin r → ℂ :=
  fun k => (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ) k (Tuple.sort hA.eigenvalues j)

noncomputable def ordProj {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (j : Fin r) : Matrix (Fin r) (Fin r) ℂ :=
  fun a b => ordEigVec hA j a * star (ordEigVec hA j b)

lemma ordEigVec_orthonormal {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (i j : Fin r) :
    star (ordEigVec hA i) ⬝ᵥ ordEigVec hA j = if i = j then 1 else 0 := by
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have h := congr_fun (congr_fun hU1 (Tuple.sort hA.eigenvalues i)) (Tuple.sort hA.eigenvalues j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  change ∑ k : Fin r, star (U k (Tuple.sort hA.eigenvalues i)) * U k (Tuple.sort hA.eigenvalues j) = _
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Tuple.sort hA.eigenvalues i ≠ Tuple.sort hA.eigenvalues j :=
      fun h' => hij ((Tuple.sort hA.eigenvalues).injective h')
    simp [hij, hne]

lemma ordEigVec_vecSq {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (j : Fin r) :
    vecSq (ordEigVec hA j) = 1 := by
  rw [vecSq_eq_dotProduct, ordEigVec_orthonormal hA j j, if_pos rfl, Complex.one_re]

lemma ordEigVec_mulVec {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (j : Fin r) :
    A.mulVec (ordEigVec hA j) = Complex.ofReal (ordEig hA j) • ordEigVec hA j := by
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hAU : A * U = U * Matrix.diagonal (fun k => Complex.ofReal (hA.eigenvalues k)) := by
    conv_lhs => rw [spectral_decomp_mul hA]
    simp only [Matrix.mul_assoc]
    rw [hU1, Matrix.mul_one]
  ext a
  have h := congr_fun (congr_fun hAU a) (Tuple.sort hA.eigenvalues j)
  simp only [Matrix.mul_diagonal] at h
  change (A * U) a (Tuple.sort hA.eigenvalues j) = _
  rw [h]
  simp only [ordEigVec, ordEig, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [mul_comm]

lemma ordEigVec_expansion {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (v : Fin r → ℂ) :
    v = ∑ j : Fin r, (star (ordEigVec hA j) ⬝ᵥ v) • ordEigVec hA j := by
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  have hU1' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, ordEigVec]
  have hperm : ∑ j : Fin r, (∑ b : Fin r, star (U b (Tuple.sort hA.eigenvalues j)) * v b) *
        U a (Tuple.sort hA.eigenvalues j) =
      ∑ k : Fin r, (∑ b : Fin r, star (U b k) * v b) * U a k :=
    Equiv.sum_comp (Tuple.sort hA.eigenvalues) (fun k => (∑ b : Fin r, star (U b k) * v b) * U a k)
  rw [hperm]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ b : Fin r, ∑ k : Fin r, star (U b k) * v b * U a k = (if a = b then 1 else 0) * v b := by
    intro b
    have h1 := congr_fun (congr_fun hU1' a) b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hinner]
  simp

lemma ordEigVec_parseval {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (v : Fin r → ℂ) :
    vecSq v = ∑ j : Fin r, ‖star (ordEigVec hA j) ⬝ᵥ v‖ ^ 2 := by
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := unitary_conjTranspose_mem hA.eigenvectorUnitary.2
  rw [← vecSq_unitary_mulVec hUstar v]
  unfold vecSq
  rw [← Equiv.sum_comp (Tuple.sort hA.eigenvalues) (fun k => ‖(Uᴴ.mulVec v) k‖ ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

lemma ordEigVec_quadForm {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (v : Fin r → ℂ) :
    (star v ⬝ᵥ A.mulVec v).re = ∑ j : Fin r, ordEig hA j * ‖star (ordEigVec hA j) ⬝ᵥ v‖ ^ 2 := by
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  let w := Uᴴ.mulVec v
  have hdot : star v ⬝ᵥ A.mulVec v =
      ∑ k : Fin r, Complex.ofReal (hA.eigenvalues k) * (star (w k) * w k) := by
    conv_lhs => arg 2; arg 1; rw [spectral_decomp_mul hA]
    have h2 : star v ⬝ᵥ (U * Matrix.diagonal (fun k => Complex.ofReal (hA.eigenvalues k)) * Uᴴ).mulVec v =
        star w ⬝ᵥ (Matrix.diagonal (fun k => Complex.ofReal (hA.eigenvalues k))).mulVec w := by
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h2]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hdot, Complex.re_sum]
  rw [← Equiv.sum_comp (Tuple.sort hA.eigenvalues)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

lemma ordProj_isHermitian {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (j : Fin r) :
    (ordProj hA j).IsHermitian := by
  ext a b
  simp [ordProj, Matrix.conjTranspose_apply, mul_comm]

lemma ordProj_mul_self {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (j : Fin r) :
    ordProj hA j * ordProj hA j = ordProj hA j := by
  ext a b
  simp only [Matrix.mul_apply, ordProj]
  have hfac : ∑ k : Fin r, ordEigVec hA j a * star (ordEigVec hA j k) *
      (ordEigVec hA j k * star (ordEigVec hA j b)) =
      ordEigVec hA j a * star (ordEigVec hA j b) * (star (ordEigVec hA j) ⬝ᵥ ordEigVec hA j) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hfac, ordEigVec_orthonormal hA j j, if_pos rfl, mul_one]

lemma ordProj_trace {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (j : Fin r) :
    (ordProj hA j).trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have h : ∑ a : Fin r, ordProj hA j a a = star (ordEigVec hA j) ⬝ᵥ ordEigVec hA j := by
    simp only [ordProj, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h, ordEigVec_orthonormal hA j j, if_pos rfl]

lemma ordProj_frobSq_sub {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : Fin r) :
    frobSq (ordProj hA i - ordProj hB j) = 2 * (1 - ‖star (ordEigVec hA i) ⬝ᵥ ordEigVec hB j‖ ^ 2) := by
  rw [frobSq_eq_trace_mul_conjTranspose, Matrix.conjTranspose_sub,
      (ordProj_isHermitian hA i).eq, (ordProj_isHermitian hB j).eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re,
      ordProj_mul_self, ordProj_mul_self, ordProj_trace, ordProj_trace, Complex.one_re,
      Matrix.trace_mul_comm (ordProj hB j) (ordProj hA i)]
  have hPQ : (ordProj hA i * ordProj hB j).trace =
      Complex.ofReal (‖star (ordEigVec hA i) ⬝ᵥ ordEigVec hB j‖ ^ 2) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    have hcalc : ∑ a : Fin r, (ordProj hA i * ordProj hB j) a a =
        (star (ordEigVec hA i) ⬝ᵥ ordEigVec hB j) * star (star (ordEigVec hA i) ⬝ᵥ ordEigVec hB j) := by
      simp only [Matrix.mul_apply, ordProj, dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
                 Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hcalc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hPQ, Complex.ofReal_re]; ring

lemma sum_ordProj {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) :
    ∑ j : Fin r, ordProj hA j = 1 := by
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  have hU1' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  ext a b
  rw [Matrix.sum_apply]
  have hperm : ∑ j : Fin r, ordProj hA j a b = ∑ k : Fin r, U a k * star (U b k) :=
    Equiv.sum_comp (Tuple.sort hA.eigenvalues) (fun k => U a k * star (U b k))
  rw [hperm]
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congr_fun (congr_fun hU1' a) b

lemma hermMap_eq_sum_ordProj {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    hermMap f hA = ∑ j : Fin r, Complex.ofReal (f (ordEig hA j)) • ordProj hA j := by
  let U : Matrix (Fin r) (Fin r) ℂ := hA.eigenvectorUnitary
  ext a b
  rw [Matrix.sum_apply]
  dsimp only [hermMap]
  change (U * Matrix.diagonal (fun k => Complex.ofReal (f (hA.eigenvalues k))) * Uᴴ) a b = _
  have hlhs : (U * Matrix.diagonal (fun k => Complex.ofReal (f (hA.eigenvalues k))) * Uᴴ) a b =
      ∑ k : Fin r, Complex.ofReal (f (hA.eigenvalues k)) * (U a k * star (U b k)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
  rw [hlhs]
  rw [← Equiv.sum_comp (Tuple.sort hA.eigenvalues)
      (fun k => Complex.ofReal (f (hA.eigenvalues k)) * (U a k * star (U b k)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ordEig, ordProj, ordEigVec, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]
  rfl

lemma ordEig_diff_le_opNorm {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin r) :
    |ordEig hA k - ordEig hB k| ≤ opNorm (A - B) := by
  have hone_side : ∀ (X Y : Matrix (Fin r) (Fin r) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian),
      ordEig hX k - ordEig hY k ≤ opNorm (X - Y) := by
    intro X Y hX hY

    let S_U : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => k ≤ i)
    let S_V : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j ≤ k)
    let U : Submodule ℂ (Fin r → ℂ) := Submodule.span ℂ (ordEigVec hX '' (S_U : Set (Fin r)))
    let V : Submodule ℂ (Fin r → ℂ) := Submodule.span ℂ (ordEigVec hY '' (S_V : Set (Fin r)))

    have hli_X : LinearIndependent ℂ (ordEigVec hX) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hdot : star (ordEigVec hX j) ⬝ᵥ (∑ i : Fin r, c i • ordEigVec hX i) = 0 := by
        rw [hc, dotProduct_zero]
      rw [dotProduct_sum] at hdot
      simp_rw [dotProduct_smul, ordEigVec_orthonormal hX] at hdot
      simpa using hdot
    have hli_Y : LinearIndependent ℂ (ordEigVec hY) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hdot : star (ordEigVec hY j) ⬝ᵥ (∑ i : Fin r, c i • ordEigVec hY i) = 0 := by
        rw [hc, dotProduct_zero]
      rw [dotProduct_sum] at hdot
      simp_rw [dotProduct_smul, ordEigVec_orthonormal hY] at hdot
      simpa using hdot
    have hrank_U : Module.finrank ℂ U = S_U.card := by
      have hli_sub : LinearIndependent ℂ (fun i : S_U => ordEigVec hX i.1) :=
        hli_X.comp (fun i : S_U => i.1) Subtype.val_injective
      have hspan : U = Submodule.span ℂ (Set.range (fun i : S_U => ordEigVec hX i.1)) := by
        dsimp only [U]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli_sub, Fintype.card_coe]
    have hrank_V : Module.finrank ℂ V = S_V.card := by
      have hli_sub : LinearIndependent ℂ (fun j : S_V => ordEigVec hY j.1) :=
        hli_Y.comp (fun j : S_V => j.1) Subtype.val_injective
      have hspan : V = Submodule.span ℂ (Set.range (fun j : S_V => ordEigVec hY j.1)) := by
        dsimp only [V]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli_sub, Fintype.card_coe]
    have hcard_sum : S_U.card + S_V.card = r + 1 := by
      have hunion : S_U ∪ S_V = Finset.univ := by
        ext i; simp only [S_U, S_V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_total k i
      have hinter : S_U ∩ S_V = {k} := by
        ext i; simp only [S_U, S_V, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
      have h := Finset.card_union_add_card_inter S_U S_V
      rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h
      exact h.symm
    have hrank_inf : 0 < Module.finrank ℂ (U ⊓ V : Submodule ℂ (Fin r → ℂ)) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq U V
      have hsup : Module.finrank ℂ (U ⊔ V : Submodule ℂ (Fin r → ℂ)) ≤ r := by
        calc Module.finrank ℂ (U ⊔ V : Submodule ℂ (Fin r → ℂ))
            ≤ Module.finrank ℂ (Fin r → ℂ) := Submodule.finrank_le _
          _ = r := by rw [Module.finrank_pi, Fintype.card_fin]
      omega
    have hne_bot : (U ⊓ V : Submodule ℂ (Fin r → ℂ)) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hrank_inf; exact lt_irrefl 0 hrank_inf
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨hvU, hvV⟩ := Submodule.mem_inf.mp hv_mem
    have hv_sq_pos : 0 < vecSq v := by
      rcases lt_or_eq_of_le (vecSq_nonneg v) with hpos | h0
      · exact hpos
      · exfalso; apply hv_ne; ext i
        have hi : ‖v i‖ ^ 2 ≤ vecSq v := by
          unfold vecSq
          exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← h0] at hi
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

    have hX_lb : ordEig hX k * vecSq v ≤ (star v ⬝ᵥ X.mulVec v).re := by
      rw [ordEigVec_quadForm hX v, ordEigVec_parseval hX v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : k ≤ i
      · exact mul_le_mul_of_nonneg_right (ordEig_mono hX hi) (sq_nonneg _)
      · have hzero : star (ordEigVec hX i) ⬝ᵥ v = 0 := by
          have hmem : v ∈ Submodule.span ℂ (ordEigVec hX '' (S_U : Set (Fin r))) := hvU
          refine Submodule.span_induction (p := fun w _ => star (ordEigVec hX i) ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hmem
          · rintro w ⟨j, hj, rfl⟩
            have hj' : k ≤ j := (Finset.mem_filter.mp hj).2
            have hij : i ≠ j := fun h => hi (h ▸ hj')
            rw [ordEigVec_orthonormal hX i j, if_neg hij]
          · rw [dotProduct_zero]
          · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
          · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
        rw [hzero, norm_zero, sq, mul_zero, mul_zero, mul_zero]

    have hY_ub : (star v ⬝ᵥ Y.mulVec v).re ≤ ordEig hY k * vecSq v := by
      rw [ordEigVec_quadForm hY v, ordEigVec_parseval hY v, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ≤ k
      · exact mul_le_mul_of_nonneg_right (ordEig_mono hY hj) (sq_nonneg _)
      · have hzero : star (ordEigVec hY j) ⬝ᵥ v = 0 := by
          have hmem : v ∈ Submodule.span ℂ (ordEigVec hY '' (S_V : Set (Fin r))) := hvV
          refine Submodule.span_induction (p := fun w _ => star (ordEigVec hY j) ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hmem
          · rintro w ⟨i, hi', rfl⟩
            have hi : i ≤ k := (Finset.mem_filter.mp hi').2
            have hji : j ≠ i := fun h => hj (h ▸ hi)
            rw [ordEigVec_orthonormal hY j i, if_neg hji]
          · rw [dotProduct_zero]
          · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
          · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
        rw [hzero, norm_zero, sq, mul_zero, mul_zero, mul_zero]
    have hdiff_ub : (star v ⬝ᵥ (X - Y).mulVec v).re ≤ opNorm (X - Y) * vecSq v := by
      have hst : vecNorm (star v) = vecNorm v := by unfold vecNorm vecSq; simp
      calc (star v ⬝ᵥ (X - Y).mulVec v).re
          ≤ ‖star v ⬝ᵥ (X - Y).mulVec v‖ := Complex.re_le_norm _
        _ ≤ vecNorm (star v) * vecNorm ((X - Y).mulVec v) := norm_dotProduct_le_vecNorm _ _
        _ = vecNorm v * vecNorm ((X - Y).mulVec v) := by rw [hst]
        _ ≤ vecNorm v * (opNorm (X - Y) * vecNorm v) :=
            mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_opNorm (X - Y) v) (vecNorm_nonneg v)
        _ = opNorm (X - Y) * vecSq v := by
            rw [← mul_assoc, mul_comm (vecNorm v), mul_assoc, ← sq, vecNorm_sq]
    have hsub_eq : (star v ⬝ᵥ (X - Y).mulVec v).re =
        (star v ⬝ᵥ X.mulVec v).re - (star v ⬝ᵥ Y.mulVec v).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have hmul : (ordEig hX k - ordEig hY k) * vecSq v ≤ opNorm (X - Y) * vecSq v := by
      linarith
    exact le_of_mul_le_mul_right hmul hv_sq_pos
  rw [abs_le]
  constructor
  · have h := hone_side B A hB hA
    have hneg : opNorm (B - A) = opNorm (A - B) := by
      have hv : ∀ v : Fin r → ℂ, vecNorm ((B - A).mulVec v) = vecNorm ((A - B).mulVec v) := fun v => by
        have hBA : B - A = -(A - B) := by abel
        rw [hBA, Matrix.neg_mulVec]; unfold vecNorm vecSq; simp
      unfold opNorm
      congr 1; ext s
      simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨v, hv1, rfl⟩ <;> exact ⟨v, hv1, by rw [hv]⟩
    linarith
  · exact hone_side A B hA hB

lemma ordProj_diff_frobNorm_le {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin r) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ i : Fin r, i ≠ j → γ ≤ |ordEig hA i - ordEig hA j|) :
    frobNorm (ordProj hA j - ordProj hB j) ≤ 6 * opNorm (A - B) / γ := by
  by_cases hsmall : opNorm (A - B) ≤ γ / 4
  · let v := ordEigVec hB j
    let μ := ordEig hB j
    let c : Fin r → ℂ := fun i => star (ordEigVec hA i) ⬝ᵥ v
    have hnorm_v : vecSq v = 1 := ordEigVec_vecSq hB j
    have hparseval : ∑ i : Fin r, ‖c i‖ ^ 2 = 1 := by
      rw [← ordEigVec_parseval hA v, hnorm_v]
    have hAv : (A - Complex.ofReal μ • (1 : Matrix (Fin r) (Fin r) ℂ)).mulVec v = (A - B).mulVec v := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          ordEigVec_mulVec hB j]
    have hvecSq_expand : vecSq ((A - Complex.ofReal μ • (1 : Matrix (Fin r) (Fin r) ℂ)).mulVec v) =
        ∑ i : Fin r, (ordEig hA i - μ) ^ 2 * ‖c i‖ ^ 2 := by
      have hexp : (A - Complex.ofReal μ • (1 : Matrix (Fin r) (Fin r) ℂ)).mulVec v =
          ∑ i : Fin r, (Complex.ofReal (ordEig hA i - μ) * c i) • ordEigVec hA i := by
        conv_lhs => rw [ordEigVec_expansion hA v]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, Matrix.sub_mulVec, ordEigVec_mulVec hA i,
            Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul,
            Complex.ofReal_sub, mul_comm]
      rw [ordEigVec_parseval hA]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hexp, dotProduct_sum]
      simp_rw [dotProduct_smul, ordEigVec_orthonormal hA]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum_le : ∑ i : Fin r, (ordEig hA i - μ) ^ 2 * ‖c i‖ ^ 2 ≤ (opNorm (A - B)) ^ 2 := by
      rw [← hvecSq_expand, hAv]
      have h1 := vecNorm_mulVec_le_opNorm (A - B) v
      have hnv : vecNorm v = 1 := by unfold vecNorm; rw [hnorm_v, Real.sqrt_one]
      rw [hnv, mul_one] at h1
      have h2 := pow_le_pow_left₀ (vecNorm_nonneg _) h1 2
      rwa [vecNorm_sq] at h2
    have hμ_diff : |μ - ordEig hA j| ≤ γ / 4 := by
      have hw := ordEig_diff_le_opNorm hA hB j
      rw [abs_sub_comm] at hw
      exact hw.trans hsmall
    have htail_le : (3 * γ / 4) ^ 2 * (1 - ‖c j‖ ^ 2) ≤ (opNorm (A - B)) ^ 2 := by
      have hsplit : 1 - ‖c j‖ ^ 2 = ∑ i ∈ Finset.univ.erase j, ‖c i‖ ^ 2 := by
        rw [← hparseval, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      rw [hsplit, Finset.mul_sum]
      calc ∑ i ∈ Finset.univ.erase j, (3 * γ / 4) ^ 2 * ‖c i‖ ^ 2
          ≤ ∑ i ∈ Finset.univ.erase j, (ordEig hA i - μ) ^ 2 * ‖c i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≠ j := Finset.ne_of_mem_erase hi
            have hdist : 3 * γ / 4 ≤ |ordEig hA i - μ| := by
              have htri : |ordEig hA i - ordEig hA j| ≤ |ordEig hA i - μ| + |μ - ordEig hA j| := by
                simpa [sub_add_sub_cancel] using abs_add_le (ordEig hA i - μ) (μ - ordEig hA j)
              have hg := hgap i hij
              linarith
            have hsq : (3 * γ / 4) ^ 2 ≤ (ordEig hA i - μ) ^ 2 := by
              rw [← sq_abs (ordEig hA i - μ)]
              exact pow_le_pow_left₀ (by linarith) hdist 2
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ ≤ ∑ i : Fin r, (ordEig hA i - μ) ^ 2 * ‖c i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
              fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        _ ≤ (opNorm (A - B)) ^ 2 := hsum_le
    have hfrob_sq : frobSq (ordProj hA j - ordProj hB j) ≤ (6 * opNorm (A - B) / γ) ^ 2 := by
      rw [ordProj_frobSq_sub]
      have hpos : 0 < (3 * γ / 4) ^ 2 := by positivity
      have h1 : 1 - ‖c j‖ ^ 2 ≤ (opNorm (A - B)) ^ 2 / (3 * γ / 4) ^ 2 :=
        (le_div_iff₀ hpos).mpr (by linarith)
      have h2 : 2 * (1 - ‖c j‖ ^ 2) ≤ 2 * ((opNorm (A - B)) ^ 2 / (3 * γ / 4) ^ 2) := by linarith
      have h3 : 2 * ((opNorm (A - B)) ^ 2 / (3 * γ / 4) ^ 2) ≤ (6 * opNorm (A - B) / γ) ^ 2 := by
        have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
        have hrew1 : 2 * ((opNorm (A - B)) ^ 2 / (3 * γ / 4) ^ 2) =
            (32 / 9) * ((opNorm (A - B)) ^ 2 / γ ^ 2) := by field_simp [hγ.ne']; ring
        have hrew2 : (6 * opNorm (A - B) / γ) ^ 2 = 36 * ((opNorm (A - B)) ^ 2 / γ ^ 2) := by
          field_simp [hγ.ne']; ring
        rw [hrew1, hrew2]
        have hnn : 0 ≤ (opNorm (A - B)) ^ 2 / γ ^ 2 := div_nonneg (sq_nonneg _) hγ2.le
        linarith
      exact h2.trans h3
    calc frobNorm (ordProj hA j - ordProj hB j)
        = Real.sqrt (frobSq (ordProj hA j - ordProj hB j)) := rfl
      _ ≤ Real.sqrt ((6 * opNorm (A - B) / γ) ^ 2) := Real.sqrt_le_sqrt hfrob_sq
      _ = 6 * opNorm (A - B) / γ :=
          Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (opNorm_nonneg _)) hγ.le)
  · push Not at hsmall
    have hfrob_le : frobSq (ordProj hA j - ordProj hB j) ≤ 2 := by
      rw [ordProj_frobSq_sub]
      nlinarith [sq_nonneg ‖star (ordEigVec hA j) ⬝ᵥ ordEigVec hB j‖]
    have hge : (3 / 2 : ℝ) ≤ 6 * opNorm (A - B) / γ := by
      rw [le_div_iff₀ hγ]; linarith
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc frobNorm (ordProj hA j - ordProj hB j)
        = Real.sqrt (frobSq (ordProj hA j - ordProj hB j)) := rfl
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hfrob_le
      _ ≤ 3 / 2 := hsq2
      _ ≤ 6 * opNorm (A - B) / γ := hge

lemma exists_unit_phase_vecSq_le_ordProj_diff {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : Fin r) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      vecSq (ordEigVec hA i - ω • ordEigVec hB j) ≤ frobSq (ordProj hA i - ordProj hB j) := by
  let u := ordEigVec hA i
  let v := ordEigVec hB j
  let z := star u ⬝ᵥ v
  let ω : ℂ := if z = 0 then 1 else star z / Complex.ofReal ‖z‖
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    split_ifs with hz
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
          div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨ω, hω_norm, ?_⟩
  have hre : (star u ⬝ᵥ (ω • v)).re = ‖z‖ := by
    rw [dotProduct_smul, smul_eq_mul]
    change (ω * z).re = ‖z‖
    dsimp only [ω]
    split_ifs with hz
    · simp [hz]
    · rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re, sq,
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz)]
  have hsq : vecSq (u - ω • v) = 2 - 2 * ‖z‖ := by
    rw [vecSq_eq_dotProduct, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have hu : (star u ⬝ᵥ u).re = 1 := by
      rw [← vecSq_eq_dotProduct]; exact ordEigVec_vecSq hA i
    have hv : (star (ω • v) ⬝ᵥ (ω • v)).re = 1 := by
      rw [← vecSq_eq_dotProduct]
      have h1 : vecSq (ω • v) = ‖ω‖ ^ 2 * vecSq v := by
        unfold vecSq; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      rw [h1, hω_norm, one_pow, one_mul, ordEigVec_vecSq hB j]
    have hconj : (star (ω • v) ⬝ᵥ u).re = (star u ⬝ᵥ (ω • v)).re := by
      have hstar : star (star u ⬝ᵥ (ω • v)) = star (ω • v) ⬝ᵥ u := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [← hstar, Complex.star_def, Complex.conj_re]
    simp only [Complex.sub_re, hu, hv, hconj, hre]; ring
  rw [hsq, ordProj_frobSq_sub]
  have hz_le : ‖z‖ ≤ 1 := by
    have hst : vecNorm (star u) = vecNorm u := by unfold vecNorm vecSq; simp
    have hcs := norm_dotProduct_le_vecNorm (star u) v
    have hnu : vecNorm u = 1 := by unfold vecNorm; rw [ordEigVec_vecSq hA i, Real.sqrt_one]
    have hnv : vecNorm v = 1 := by unfold vecNorm; rw [ordEigVec_vecSq hB j, Real.sqrt_one]
    rw [hst, hnu, hnv, mul_one] at hcs
    exact hcs
  nlinarith [norm_nonneg z]

end M2_MatrixAux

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

def actProj {r : ℕ} (m : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun j : Fin r => if j.1 < m then 1 else 0)

structure BundleData {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (f : G × G → ℂ) (δ : ℝ) (r : ℕ) (ζ : ℝ) where
  lam : ℝ
  hlam_lo : δ / 8 ≤ lam
  hlam_hi : lam ≤ δ / 4
  actDim : G → ℕ
  hactDim_le : ∀ d, actDim d ≤ r
  u : G × G → (Fin r → ℂ)
  l : G × G → (Fin r → ℂ)
  sigma : G → G × G → Matrix (Fin r) (Fin r) ℂ
  hu_bd : ∀ z, vecNorm (u z) ≤ 1
  hl_bd : ∀ z, vecNorm (l z) ≤ lam⁻¹
  hcorr : 3 * δ / 4 ≤ (avg (fun z => star (f z) * (l z ⬝ᵥ u z))).re
  hsigma_unitary : ∀ h z, sigma h z ∈ Matrix.unitaryGroup (Fin r) ℂ
  hu_cov : ∀ h z, u (Tshift h z) = (sigma h z).mulVec (u z)
  hsigma_cocycle : ∀ h k z, sigma (h + k) z = sigma h (Tshift k z) * sigma k z
  hsigma_zero : ∀ z, sigma 0 z = 1
  hu_act : ∀ z (j : Fin r), actDim (z.1 - z.2) ≤ j.1 → u z j = 0
  hl_act : ∀ z (j : Fin r), actDim (z.1 - z.2) ≤ j.1 → l z j = 0
  hsigma_act : ∀ h z (i j : Fin r),
    (actDim (z.1 - z.2) ≤ i.1 ∨ actDim (z.1 - z.2) ≤ j.1) →
    sigma h z i j = if i = j then 1 else 0
  L : ℕ
  hL_ge : 2 ≤ L
  lApprox : G × G → (Fin r → ℂ)
  hlApprox_bd : ∀ z, vecNorm (lApprox z) ≤ lam⁻¹
  hlApprox_step : IsStep L lApprox
  hlApprox_err : Real.sqrt (avgR (fun z => vecSq (l z - lApprox z))) ≤ ζ
  sigmaApprox : G → G × G → Matrix (Fin r) (Fin r) ℂ
  hsigmaApprox_unitary : ∀ h z, sigmaApprox h z ∈ Matrix.unitaryGroup (Fin r) ℂ
  hsigmaApprox_step : ∀ h, IsStep L (sigmaApprox h)
  hsigmaApprox_err :
    Real.sqrt (avgR (fun h => avgR (fun z => frobSq (sigma h z - sigmaApprox h z)))) ≤ ζ
  hnondeg : ∀ (F : G × G → Fin r → ℂ),
    (∀ z, vecNorm (F z) ≤ 1) →
    (∀ z (j : Fin r), actDim (z.1 - z.2) ≤ j.1 → F z j = 0) →
    (∀ h z, F (Tshift h z) = (sigma h z).mulVec (F z)) →
    (lam ^ 3 * avgR (fun z => vecSq (F z))) ^ 4 ≤
      betaVal (fun z => Complex.ofReal lam * (l z ⬝ᵥ F z))

namespace BundleData

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ}

def Phi (B : BundleData f δ r ζ) (z : G × G) : Matrix (Fin r) (Fin r) ℂ :=
  B.sigma z.2 (z.1 - z.2, 0)

def u0 (B : BundleData f δ r ζ) (d : G) : Fin r → ℂ :=
  B.u (d, 0)

lemma Phi_unitary (B : BundleData f δ r ζ) (z : G × G) :
    B.Phi z ∈ Matrix.unitaryGroup (Fin r) ℂ :=
  B.hsigma_unitary z.2 (z.1 - z.2, 0)

lemma Phi_cov (B : BundleData f δ r ζ) (h : G) (z : G × G) :
    B.Phi (Tshift h z) = B.sigma h z * B.Phi z := by
  unfold Phi Tshift
  have h1 : (z.1 + h) - (z.2 + h) = z.1 - z.2 := add_sub_add_right_eq_sub _ _ _
  have h2 : Tshift z.2 (z.1 - z.2, 0) = z := by
    ext <;> simp [Tshift]
  rw [h1, add_comm z.2 h, B.hsigma_cocycle h z.2 (z.1 - z.2, 0), h2]

lemma u_eq_Phi_u0 (B : BundleData f δ r ζ) (z : G × G) :
    B.u z = (B.Phi z).mulVec (B.u0 (z.1 - z.2)) := by
  have h2 : Tshift z.2 (z.1 - z.2, 0) = z := by ext <;> simp [Tshift]
  conv_lhs => rw [← h2]
  exact B.hu_cov z.2 (z.1 - z.2, 0)

lemma sigma_comm_actProj (B : BundleData f δ r ζ) (h : G) (z : G × G) :
    B.sigma h z * actProj (B.actDim (z.1 - z.2)) =
      actProj (B.actDim (z.1 - z.2)) * B.sigma h z := by
  ext i j
  simp only [actProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i.1 < B.actDim (z.1 - z.2) <;> by_cases hj : j.1 < B.actDim (z.1 - z.2)
  · simp [hi, hj]
  · have hij : i ≠ j := fun h' => hj (h' ▸ hi)
    have h0 := B.hsigma_act h z i j (Or.inr (not_lt.mp hj))
    rw [if_neg hij] at h0
    simp [hi, hj, h0]
  · have hij : i ≠ j := fun h' => hi (h' ▸ hj)
    have h0 := B.hsigma_act h z i j (Or.inl (not_lt.mp hi))
    rw [if_neg hij] at h0
    simp [hi, hj, h0]
  · simp [hi, hj]

end BundleData

noncomputable def minGap {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) : ℝ :=
  if h : ∃ p : Fin r × Fin r, p.1 < p.2 then
    ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).image
      (fun p => ordEig hA p.2 - ordEig hA p.1)).min'
      (by
        rcases h with ⟨p, hp⟩
        exact ⟨ordEig hA p.2 - ordEig hA p.1,
          Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩⟩)
  else 1

lemma minGap_nonneg {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) :
    0 ≤ minGap hA := by
  unfold minGap
  split_ifs with h
  · apply Finset.le_min'
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    linarith [ordEig_mono hA hlt.le]
  · norm_num

lemma minGap_le_diff {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    {i j : Fin r} (hij : i < j) :
    minGap hA ≤ ordEig hA j - ordEig hA i := by
  unfold minGap
  rw [dif_pos ⟨(i, j), hij⟩]
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩, rfl⟩)

lemma minGap_le_abs_diff {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian)
    {i j : Fin r} (hij : i ≠ j) :
    minGap hA ≤ |ordEig hA i - ordEig hA j| := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have h := minGap_le_diff hA hlt
    have hle : ordEig hA j - ordEig hA i ≤ |ordEig hA i - ordEig hA j| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact h.trans hle
  · have h := minGap_le_diff hA hgt
    exact h.trans (le_abs_self _)

lemma abs_minGap_sub_le {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |minGap hA - minGap hB| ≤ 2 * opNorm (A - B) := by
  have hone : ∀ (X Y : Matrix (Fin r) (Fin r) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian),
      minGap hX - minGap hY ≤ 2 * opNorm (X - Y) := by
    intro X Y hX hY
    unfold minGap
    split_ifs with h
    · have hmem := Finset.min'_mem
        ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).image
          (fun p => ordEig hY p.2 - ordEig hY p.1))
        (by rcases h with ⟨p, hp⟩
            exact ⟨ordEig hY p.2 - ordEig hY p.1,
              Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩⟩)
      rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
      have hX_le : ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).image
          (fun p => ordEig hX p.2 - ordEig hX p.1)).min' _ ≤ ordEig hX p.2 - ordEig hX p.1 :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hw1 := (abs_le.mp (ordEig_diff_le_opNorm hX hY p.1)).1
      have hw2 := (abs_le.mp (ordEig_diff_le_opNorm hX hY p.2)).2
      linarith
    · linarith [opNorm_nonneg (X - Y)]
  rw [abs_le]
  constructor
  · have h := hone B A hB hA
    have hneg : opNorm (B - A) = opNorm (A - B) := by
      have hv : ∀ v : Fin r → ℂ, vecNorm ((B - A).mulVec v) = vecNorm ((A - B).mulVec v) := fun v => by
        have hBA : B - A = -(A - B) := by abel
        rw [hBA, Matrix.neg_mulVec]; unfold vecNorm vecSq; simp
      unfold opNorm; congr 1; ext s; simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨v, hv1, rfl⟩ <;> exact ⟨v, hv1, by rw [hv]⟩
    linarith
  · exact hone A B hA hB

lemma ordEig_conj_unitary {r : ℕ} {A U : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    have hUAU : (U * A * Uᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hA.eq, Matrix.mul_assoc]
    ordEig hUAU = ordEig hA := by
  intro hUAU

  funext k
  have hone : ∀ (X V : Matrix (Fin r) (Fin r) ℂ) (hX : X.IsHermitian)
      (hV : V ∈ Matrix.unitaryGroup (Fin r) ℂ) (hVX : (V * X * Vᴴ).IsHermitian),
      ordEig hVX k ≤ ordEig hX k := by
    intro X V hX hV hVX
    have hV1 : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    have hV2 : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
    let S_U : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => k ≤ i)
    let S_W : Finset (Fin r) := Finset.univ.filter (fun j : Fin r => j ≤ k)
    let Usub : Submodule ℂ (Fin r → ℂ) := Submodule.span ℂ (ordEigVec hVX '' (S_U : Set (Fin r)))
    let Wsub : Submodule ℂ (Fin r → ℂ) :=
      Submodule.span ℂ ((fun j => V.mulVec (ordEigVec hX j)) '' (S_W : Set (Fin r)))
    have hli1 : LinearIndependent ℂ (ordEigVec hVX) := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have hdot : star (ordEigVec hVX j) ⬝ᵥ (∑ i : Fin r, c i • ordEigVec hVX i) = 0 := by
        rw [hc, dotProduct_zero]
      rw [dotProduct_sum] at hdot
      simp_rw [dotProduct_smul, ordEigVec_orthonormal hVX] at hdot; simpa using hdot
    have hli2 : LinearIndependent ℂ (fun j => V.mulVec (ordEigVec hX j)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc j
      have hdot : star (ordEigVec hX j) ⬝ᵥ Vᴴ.mulVec (∑ i : Fin r, c i • V.mulVec (ordEigVec hX i)) = 0 := by
        rw [hc, Matrix.mulVec_zero, dotProduct_zero]
      rw [Matrix.mulVec_sum] at hdot
      simp_rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec] at hdot
      rw [dotProduct_sum] at hdot
      simp_rw [dotProduct_smul, ordEigVec_orthonormal hX] at hdot; simpa using hdot
    have hr1 : Module.finrank ℂ Usub = S_U.card := by
      have hli_sub : LinearIndependent ℂ (fun i : S_U => ordEigVec hVX i.1) :=
        hli1.comp (fun i : S_U => i.1) Subtype.val_injective
      have hspan : Usub = Submodule.span ℂ (Set.range fun i : S_U => ordEigVec hVX i.1) := by
        dsimp only [Usub]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli_sub, Fintype.card_coe]
    have hr2 : Module.finrank ℂ Wsub = S_W.card := by
      have hli_sub : LinearIndependent ℂ (fun j : S_W => V.mulVec (ordEigVec hX j.1)) :=
        hli2.comp (fun j : S_W => j.1) Subtype.val_injective
      have hspan : Wsub = Submodule.span ℂ (Set.range fun j : S_W => V.mulVec (ordEigVec hX j.1)) := by
        dsimp only [Wsub]; congr 1; ext v; simp
      rw [hspan, finrank_span_eq_card hli_sub, Fintype.card_coe]
    have hcard_sum : S_U.card + S_W.card = r + 1 := by
      have hun : S_U ∪ S_W = Finset.univ := by
        ext i; simp only [S_U, S_W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_total k i
      have hin : S_U ∩ S_W = {k} := by
        ext i; simp only [S_U, S_W, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
      have h := Finset.card_union_add_card_inter S_U S_W
      rw [hun, hin, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h; exact h.symm
    have hrank_inf : 0 < Module.finrank ℂ (Usub ⊓ Wsub : Submodule ℂ (Fin r → ℂ)) := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq Usub Wsub
      have hsup : Module.finrank ℂ (Usub ⊔ Wsub : Submodule ℂ (Fin r → ℂ)) ≤ r :=
        (Submodule.finrank_le _).trans (by rw [Module.finrank_pi, Fintype.card_fin])
      omega
    have hne_bot : (Usub ⊓ Wsub : Submodule ℂ (Fin r → ℂ)) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hrank_inf; exact lt_irrefl 0 hrank_inf
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨hvU, hvW⟩ := Submodule.mem_inf.mp hv_mem
    have hv_pos : 0 < vecSq v := by
      rcases lt_or_eq_of_le (vecSq_nonneg v) with hpos | h0
      · exact hpos
      · exfalso; apply hv_ne; ext i
        have hi : ‖v i‖ ^ 2 ≤ vecSq v := by
          unfold vecSq; exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← h0] at hi; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))
    have hlb : ordEig hVX k * vecSq v ≤ (star v ⬝ᵥ (V * X * Vᴴ).mulVec v).re := by
      rw [ordEigVec_quadForm hVX v, ordEigVec_parseval hVX v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : k ≤ i
      · exact mul_le_mul_of_nonneg_right (ordEig_mono hVX hi) (sq_nonneg _)
      · have hzero : star (ordEigVec hVX i) ⬝ᵥ v = 0 := by
          refine Submodule.span_induction (p := fun w _ => star (ordEigVec hVX i) ⬝ᵥ w = 0) ?_ ?_ ?_ ?_ hvU
          · rintro w ⟨j, hj, rfl⟩
            have hj' : k ≤ j := (Finset.mem_filter.mp hj).2
            have hij : i ≠ j := fun h => hi (h ▸ hj')
            rw [ordEigVec_orthonormal hVX i j, if_neg hij]
          · rw [dotProduct_zero]
          · intro x y _ _ hx hy; rw [dotProduct_add, hx, hy, add_zero]
          · intro c x _ hx; rw [dotProduct_smul, hx, smul_zero]
        rw [hzero, norm_zero, sq, mul_zero, mul_zero, mul_zero]
    have hVstar : Vᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := unitary_conjTranspose_mem hV
    let w := Vᴴ.mulVec v
    have hw_sq : vecSq w = vecSq v := vecSq_unitary_mulVec hVstar v
    have hquad_eq : star v ⬝ᵥ (V * X * Vᴴ).mulVec v = star w ⬝ᵥ X.mulVec w := by
      dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hub : (star w ⬝ᵥ X.mulVec w).re ≤ ordEig hX k * vecSq w := by
      rw [ordEigVec_quadForm hX w, ordEigVec_parseval hX w, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ≤ k
      · exact mul_le_mul_of_nonneg_right (ordEig_mono hX hj) (sq_nonneg _)
      · have hzero : star (ordEigVec hX j) ⬝ᵥ w = 0 := by
          dsimp only [w]
          refine Submodule.span_induction (p := fun z _ => star (ordEigVec hX j) ⬝ᵥ Vᴴ.mulVec z = 0) ?_ ?_ ?_ ?_ hvW
          · rintro z ⟨i, hi', rfl⟩
            have hi : i ≤ k := (Finset.mem_filter.mp hi').2
            have hji : j ≠ i := fun h => hj (h ▸ hi)
            rw [Matrix.mulVec_mulVec, hV1, Matrix.one_mulVec,
                ordEigVec_orthonormal hX j i, if_neg hji]
          · rw [Matrix.mulVec_zero, dotProduct_zero]
          · intro x y _ _ hx hy; rw [Matrix.mulVec_add, dotProduct_add, hx, hy, add_zero]
          · intro c x _ hx; rw [Matrix.mulVec_smul, dotProduct_smul, hx, smul_zero]
        rw [hzero, norm_zero, sq, mul_zero, mul_zero, mul_zero]
    rw [hquad_eq] at hlb
    rw [hw_sq] at hub
    exact le_of_mul_le_mul_right (hlb.trans hub) hv_pos
  have h1 := hone A U hA hU hUAU
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := unitary_conjTranspose_mem hU
  have hback : Uᴴ * (U * A * Uᴴ) * Uᴴᴴ = A := by
    rw [Matrix.conjTranspose_conjTranspose]
    have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    calc Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have h2_raw := hone (U * A * Uᴴ) Uᴴ hUAU hUstar (by rwa [hback])
  have h2 : ordEig hA k ≤ ordEig hUAU k := by
    have heq : ∀ (X Y : Matrix (Fin r) (Fin r) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian),
        X = Y → ordEig hX k = ordEig hY k := by rintro X _ hX hY rfl; rfl
    rwa [heq _ _ _ hA hback] at h2_raw
  exact le_antisymm h1 h2

lemma minGap_conj_unitary {r : ℕ} {A U : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    have hUAU : (U * A * Uᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hA.eq, Matrix.mul_assoc]
    minGap hUAU = minGap hA := by
  intro hUAU
  unfold minGap
  have heig : ordEig hUAU = ordEig hA := ordEig_conj_unitary hA hU
  split_ifs with h
  · simp_rw [heig]
  · rfl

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


section MinGapBridge

private lemma minGap_le_iff_exists_eig_diff {r : ℕ} (hr : 2 ≤ r)
    {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (γ : ℝ) :
    minGap hA ≤ γ ↔ ∃ i j : Fin r, i ≠ j ∧ |hA.eigenvalues i - hA.eigenvalues j| ≤ γ := by
  let e : Equiv.Perm (Fin r) := Tuple.sort hA.eigenvalues
  have hex : ∃ p : Fin r × Fin r, p.1 < p.2 :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
  constructor
  · intro hle
    have hne : ((Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)).image
        (fun p => ordEig hA p.2 - ordEig hA p.1)).Nonempty := by
      rcases hex with ⟨p, hp⟩
      exact ⟨ordEig hA p.2 - ordEig hA p.1,
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩⟩
    have hmem := Finset.min'_mem _ hne
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hmg : minGap hA = ordEig hA p.2 - ordEig hA p.1 := by
      unfold minGap; rw [dif_pos hex]; exact hpeq.symm
    have hnn : 0 ≤ ordEig hA p.2 - ordEig hA p.1 := by linarith [ordEig_mono hA hlt.le]
    refine ⟨e p.2, e p.1, fun heq => (ne_of_gt hlt) (e.injective heq), ?_⟩
    have hdiff : hA.eigenvalues (e p.2) - hA.eigenvalues (e p.1) =
        ordEig hA p.2 - ordEig hA p.1 := rfl
    rw [hdiff, abs_of_nonneg hnn, ← hmg]
    exact hle
  · rintro ⟨i, j, hij, hdiff⟩
    have hab : e.symm i ≠ e.symm j := fun heq => hij (e.symm.injective heq)
    have h1 : ordEig hA (e.symm i) = hA.eigenvalues i := by
      change hA.eigenvalues (e (e.symm i)) = hA.eigenvalues i; simp
    have h2 : ordEig hA (e.symm j) = hA.eigenvalues j := by
      change hA.eigenvalues (e (e.symm j)) = hA.eigenvalues j; simp
    have hle := minGap_le_abs_diff hA hab
    rw [h1, h2] at hle
    exact hle.trans hdiff

end MinGapBridge

section M7_Eigen

private lemma vecNorm_neg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNorm (-v) = vecNorm v := by
  unfold vecNorm vecSq; simp

private lemma vecNorm_sub_comm {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecNorm (u - v) = vecNorm (v - u) := by
  have h : u - v = -(v - u) := by abel
  rw [h, vecNorm_neg]

private lemma vecNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  calc vecNorm (u - v) = vecNorm (u + (-v)) := by rw [sub_eq_add_neg]
    _ ≤ vecNorm u + vecNorm (-v) := vecNorm_add_le u (-v)
    _ = vecNorm u + vecNorm v := by rw [vecNorm_neg]

private lemma abs_vecNorm_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    |vecNorm u - vecNorm v| ≤ vecNorm (u - v) := by
  rw [abs_le]
  have h1 : vecNorm u ≤ vecNorm (u - v) + vecNorm v := by
    calc vecNorm u = vecNorm ((u - v) + v) := by congr 1; abel
      _ ≤ vecNorm (u - v) + vecNorm v := vecNorm_add_le _ _
  have h2 : vecNorm v ≤ vecNorm (v - u) + vecNorm u := by
    calc vecNorm v = vecNorm ((v - u) + u) := by congr 1; abel
      _ ≤ vecNorm (v - u) + vecNorm u := vecNorm_add_le _ _
  rw [vecNorm_sub_comm v u] at h2
  constructor <;> linarith

private lemma vecNorm_star {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNorm (star v) = vecNorm v := by
  unfold vecNorm vecSq; simp

private lemma frobNorm_sub_comm {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  unfold frobNorm frobSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]

private lemma vecNorm_pi_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    vecNorm (Pi.single i (1 : ℂ) : ι → ℂ) = 1 := by
  unfold vecNorm vecSq
  have h : ∑ k : ι, ‖(Pi.single i (1 : ℂ) : ι → ℂ) k‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Pi.single_eq_of_ne hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h, Real.sqrt_one]

private lemma vecNorm_normalize_sub_le {ι : Type*} [Fintype ι]
    {u v : ι → ℂ} {b : ℝ} (hb : 0 < b) (hu : b ≤ vecNorm u) (hv : b ≤ vecNorm v) :
    vecNorm (Complex.ofReal ((vecNorm u)⁻¹) • u - Complex.ofReal ((vecNorm v)⁻¹) • v) ≤
      (2 / b) * vecNorm (u - v) := by
  have hu_pos : 0 < vecNorm u := lt_of_lt_of_le hb hu
  have hv_pos : 0 < vecNorm v := lt_of_lt_of_le hb hv
  have hsplit : Complex.ofReal ((vecNorm u)⁻¹) • u - Complex.ofReal ((vecNorm v)⁻¹) • v =
      Complex.ofReal ((vecNorm u)⁻¹) • (u - v) +
      Complex.ofReal ((vecNorm u)⁻¹ - (vecNorm v)⁻¹) • v := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
    ring
  rw [hsplit]
  have h1 : vecNorm (Complex.ofReal ((vecNorm u)⁻¹) • (u - v)) = (vecNorm u)⁻¹ * vecNorm (u - v) := by
    rw [vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le)]
  have h2 : vecNorm (Complex.ofReal ((vecNorm u)⁻¹ - (vecNorm v)⁻¹) • v) =
      (vecNorm u)⁻¹ * |vecNorm v - vecNorm u| := by
    rw [vecNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hinv : (vecNorm u)⁻¹ - (vecNorm v)⁻¹ = (vecNorm v - vecNorm u) / (vecNorm u * vecNorm v) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hinv, abs_div, abs_of_pos (mul_pos hu_pos hv_pos)]
    field_simp [hu_pos.ne', hv_pos.ne']
  have habs : |vecNorm v - vecNorm u| ≤ vecNorm (u - v) := by
    rw [abs_sub_comm]; exact abs_vecNorm_sub_le u v
  have hinv_le : (vecNorm u)⁻¹ ≤ b⁻¹ := inv_anti₀ hb hu
  calc vecNorm (Complex.ofReal ((vecNorm u)⁻¹) • (u - v) +
          Complex.ofReal ((vecNorm u)⁻¹ - (vecNorm v)⁻¹) • v)
      ≤ vecNorm (Complex.ofReal ((vecNorm u)⁻¹) • (u - v)) +
        vecNorm (Complex.ofReal ((vecNorm u)⁻¹ - (vecNorm v)⁻¹) • v) := vecNorm_add_le _ _
    _ = (vecNorm u)⁻¹ * vecNorm (u - v) + (vecNorm u)⁻¹ * |vecNorm v - vecNorm u| := by rw [h1, h2]
    _ ≤ (vecNorm u)⁻¹ * vecNorm (u - v) + (vecNorm u)⁻¹ * vecNorm (u - v) := by
        gcongr
    _ = 2 * (vecNorm u)⁻¹ * vecNorm (u - v) := by ring
    _ ≤ 2 * b⁻¹ * vecNorm (u - v) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) (vecNorm_nonneg _)
    _ = (2 / b) * vecNorm (u - v) := by rw [div_eq_mul_inv]

private lemma avgR_sum {α ι : Type*} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    avgR (fun x => ∑ i : ι, f i x) = ∑ i : ι, avgR (fun x => f i x) := by
  unfold avgR
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma avgR_Tshift {G : Type*} [Fintype G] [AddCommGroup G] (h : G) (f : G × G → ℝ) :
    avgR (fun z => f (Tshift h z)) = avgR f := by
  let e : G × G ≃ G × G :=
    { toFun := Tshift h
      invFun := Tshift (-h)
      left_inv := fun z => by ext <;> simp [Tshift]
      right_inv := fun z => by ext <;> simp [Tshift] }
  exact avgR_equiv e f

private lemma l2Norm_mono_norm {α : Type*} [Fintype α] {f : α → ℂ} {g : α → ℝ}
    (hfg : ∀ x, ‖f x‖ ≤ g x) :
    l2Norm f ≤ Real.sqrt (avgR (fun x => (g x) ^ 2)) :=
  Real.sqrt_le_sqrt (avgR_mono fun x => pow_le_pow_left₀ (norm_nonneg _) (hfg x) 2)

private lemma l2Norm_star {α : Type*} [Fintype α] (f : α → ℂ) :
    l2Norm (fun x => star (f x)) = l2Norm f := by
  unfold l2Norm l2Sq; simp

private lemma exists_threshold_avgR_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {N : ℕ} (Y : Fin N → Ω → ℝ) {lo hi : ℝ} (hlo : lo < hi)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ v : ℝ, lo ≤ v ∧ v ≤ hi ∧
      ∑ i : Fin N, avgR (fun ω => if |Y i ω - v| ≤ (hi - lo) / (4 * (M : ℝ)) then (1 : ℝ) else 0) ≤
        (N : ℝ) / (M : ℝ) := by
  have hM_pos : 0 < M := by omega
  have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  set w : ℝ := (hi - lo) / (4 * (M : ℝ))
  have hw_pos : 0 < w := div_pos (sub_pos.mpr hlo) (by positivity)
  let v : Fin M → ℝ := fun t => lo + (2 * (t.1 : ℝ) + 1) * (hi - lo) / (2 * (M : ℝ))
  have hv_lo : ∀ t : Fin M, lo ≤ v t := fun t => by
    dsimp only [v]
    have hnn : 0 ≤ (2 * (t.1 : ℝ) + 1) * (hi - lo) / (2 * (M : ℝ)) := by
      exact div_nonneg (mul_nonneg (by positivity) (sub_pos.mpr hlo).le) (by positivity)
    linarith
  have hv_hi : ∀ t : Fin M, v t ≤ hi := fun t => by
    dsimp only [v]
    have ht_le : (t.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast t.2
    have hnum : (2 * (t.1 : ℝ) + 1) * (hi - lo) ≤ (2 * (M : ℝ)) * (hi - lo) :=
      mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hlo).le
    have hdiv : (2 * (t.1 : ℝ) + 1) * (hi - lo) / (2 * (M : ℝ)) ≤ hi - lo := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hv_sep : ∀ s t : Fin M, s ≠ t → 4 * w ≤ |v s - v t| := by
    intro s t hst
    have hdiff : v s - v t = ((s.1 : ℝ) - (t.1 : ℝ)) * (hi - lo) / (M : ℝ) := by
      dsimp only [v]; field_simp [hMr.ne']; ring
    have habs_idx : (1 : ℝ) ≤ |(s.1 : ℝ) - (t.1 : ℝ)| := by
      have hne : s.1 ≠ t.1 := fun h => hst (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (s.1 : ℝ) + 1 ≤ (t.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (t.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have h4w : 4 * w = (hi - lo) / (M : ℝ) := by
      dsimp only [w]; field_simp [hMr.ne']
    rw [h4w, hdiff, abs_div, abs_mul, abs_of_pos (sub_pos.mpr hlo), abs_of_pos hMr]
    have h1 : 1 * (hi - lo) ≤ |(s.1 : ℝ) - (t.1 : ℝ)| * (hi - lo) :=
      mul_le_mul_of_nonneg_right habs_idx (sub_pos.mpr hlo).le
    rw [one_mul] at h1
    exact div_le_div_of_nonneg_right h1 hMr.le
  have hsum_one : ∀ y : ℝ, (∑ t : Fin M, if |y - v t| ≤ w then (1 : ℝ) else 0) ≤ 1 := by
    intro y
    by_cases hex : ∃ t : Fin M, |y - v t| ≤ w
    · obtain ⟨t₀, ht₀⟩ := hex
      rw [Finset.sum_eq_single t₀]
      · rw [if_pos ht₀]
      · intro t _ htt₀
        have hnot : ¬(|y - v t| ≤ w) := by
          intro ht
          have hsep := hv_sep t t₀ htt₀
          have htri : |v t - v t₀| ≤ |y - v t| + |y - v t₀| := by
            calc |v t - v t₀| = |(v t - y) + (y - v t₀)| := by ring_nf
              _ ≤ |v t - y| + |y - v t₀| := abs_add_le _ _
              _ = |y - v t| + |y - v t₀| := by rw [abs_sub_comm]
          linarith
        rw [if_neg hnot]
      · intro ht₀'; exact absurd (Finset.mem_univ t₀) ht₀'
    · push Not at hex
      have h0 : (∑ t : Fin M, if |y - v t| ≤ w then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun t _ => if_neg (not_le.mpr (hex t))
      linarith
  let F : Fin M → ℝ := fun t => ∑ i : Fin N, avgR (fun ω => if |Y i ω - v t| ≤ w then (1 : ℝ) else 0)
  have havgF : avgR F ≤ (N : ℝ) / (M : ℝ) := by
    have hrew : avgR F = (M : ℝ)⁻¹ * ∑ i : Fin N,
        avgR (fun ω => ∑ t : Fin M, if |Y i ω - v t| ≤ w then (1 : ℝ) else 0) := by
      dsimp only [F]
      rw [avgR, Fintype.card_fin]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← avgR_sum]
    rw [hrew, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMr.le)
    calc ∑ i : Fin N, avgR (fun ω => ∑ t : Fin M, if |Y i ω - v t| ≤ w then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => avgR_le_const fun ω => hsum_one (Y i ω)
      _ = (N : ℝ) := by simp
  obtain ⟨t, ht⟩ := exists_le_avgR F
  exact ⟨v t, hv_lo t, hv_hi t, ht.trans havgF⟩

private lemma minGap_congr {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    minGap hA = minGap hB := by
  subst hAB; rfl

private lemma ordProj_congr {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) (j : Fin r) :
    ordProj hA j = ordProj hB j := by
  subst hAB; rfl

private lemma dotProduct_hermitian_mulVec {r : ℕ} {B : Matrix (Fin r) (Fin r) ℂ}
    (hB : B.IsHermitian) (u w : Fin r → ℂ) :
    star u ⬝ᵥ B.mulVec w = star (B.mulVec u) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : star (B i j) = B j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.eq j) i
  rw [hij]; ring

private lemma ordProj_conj_unitary {r : ℕ} {A U : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hgap : 0 < minGap hA) (j : Fin r) :
    have hUAU : (U * A * Uᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hA.eq, Matrix.mul_assoc]
    ordProj hUAU j = U * ordProj hA j * Uᴴ := by
  intro hUAU
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have heig : ordEig hUAU = ordEig hA := ordEig_conj_unitary hA hU
  let w : Fin r → ℂ := U.mulVec (ordEigVec hA j)
  have hw_eig : (U * A * Uᴴ).mulVec w = Complex.ofReal (ordEig hUAU j) • w := by
    have hmat : (U * A * Uᴴ) * U = U * A := by
      rw [Matrix.mul_assoc (U * A) Uᴴ U, hU1, Matrix.mul_one]
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec,
        ordEigVec_mulVec hA j, Matrix.mulVec_smul, heig]
  have hw_orth : ∀ i : Fin r, i ≠ j → star (ordEigVec hUAU i) ⬝ᵥ w = 0 := by
    intro i hij
    set α : ℂ := star (ordEigVec hUAU i) ⬝ᵥ w
    have h1 : star (ordEigVec hUAU i) ⬝ᵥ (U * A * Uᴴ).mulVec w =
        Complex.ofReal (ordEig hUAU j) * α := by
      rw [hw_eig, dotProduct_smul, smul_eq_mul]
    have h2 : star (ordEigVec hUAU i) ⬝ᵥ (U * A * Uᴴ).mulVec w =
        Complex.ofReal (ordEig hUAU i) * α := by
      rw [dotProduct_hermitian_mulVec hUAU, ordEigVec_mulVec hUAU i, star_smul,
          smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have hdiff : (Complex.ofReal (ordEig hUAU i) - Complex.ofReal (ordEig hUAU j)) * α = 0 := by
      linear_combination h2.symm.trans h1
    have hne : ordEig hUAU i ≠ ordEig hUAU j := by
      rw [heig]
      intro hEq
      have hle := minGap_le_abs_diff hA hij
      rw [hEq, sub_self, abs_zero] at hle
      linarith
    have hneC : Complex.ofReal (ordEig hUAU i) - Complex.ofReal (ordEig hUAU j) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    exact (mul_eq_zero.mp hdiff).resolve_left hneC
  set c : ℂ := star (ordEigVec hUAU j) ⬝ᵥ w
  have hw_eq : w = c • ordEigVec hUAU j := by
    conv_lhs => rw [ordEigVec_expansion hUAU w]
    rw [Finset.sum_eq_single j]
    · intro i _ hij; rw [hw_orth i hij, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hc_norm : ‖c‖ = 1 := by
    have h1 : vecNorm w = 1 := by
      dsimp only [w]
      rw [vecNorm_unitary_mulVec hU]
      unfold vecNorm; rw [ordEigVec_vecSq hA j, Real.sqrt_one]
    have h2 : vecNorm (c • ordEigVec hUAU j) = ‖c‖ := by
      rw [vecNorm_smul]
      unfold vecNorm; rw [ordEigVec_vecSq hUAU j, Real.sqrt_one, mul_one]
    rw [← hw_eq, h1] at h2
    exact h2.symm
  have hc_mul : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm, one_pow,
        Complex.ofReal_one]
  ext a b
  have hrhs : (U * ordProj hA j * Uᴴ) a b = w a * star (w b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ordProj, w, Matrix.mulVec, dotProduct,
               star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hrhs, hw_eq]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', ordProj]
  calc ordEigVec hUAU j a * star (ordEigVec hUAU j b)
      = (c * star c) * (ordEigVec hUAU j a * star (ordEigVec hUAU j b)) := by rw [hc_mul, one_mul]
    _ = c * ordEigVec hUAU j a * (star c * star (ordEigVec hUAU j b)) := by ring

private def diagNat (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.diagonal (fun i : Fin r => Complex.ofReal (i.1 : ℝ))

private lemma diagNat_isHermitian (r : ℕ) : (diagNat r).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [diagNat, Matrix.conjTranspose_apply]
  · simp [diagNat, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hij,
          Matrix.diagonal_apply_ne _ (Ne.symm hij)]

private lemma one_le_minGap_diagNat (r : ℕ) : 1 ≤ minGap (diagNat_isHermitian r) := by
  let hD := diagNat_isHermitian r
  have hexists : ∀ k : Fin r, ∃ j : Fin r, ordEig hD j = (k.1 : ℝ) := by
    intro k
    let q : ℝ → ℝ := fun x => if x = (k.1 : ℝ) then 1 else 0
    have hdiag : diagNat r = (1 : Matrix (Fin r) (Fin r) ℂ) *
        Matrix.diagonal (fun i : Fin r => Complex.ofReal (i.1 : ℝ)) *
        (1 : Matrix (Fin r) (Fin r) ℂ)ᴴ := by
      simp [diagNat]
    have hmap := hermMap_eq_of_diag q hD (Submonoid.one_mem _) (fun i : Fin r => (i.1 : ℝ)) hdiag
    have htr_lhs : (hermMap q hD).trace.re = ∑ j : Fin r, q (ordEig hD j) := by
      rw [hermMap_trace_re q hD]
      exact (Equiv.sum_comp (Tuple.sort hD.eigenvalues) (fun i => q (hD.eigenvalues i))).symm
    have htr_rhs : (hermMap q hD).trace.re = 1 := by
      rw [hmap]
      simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_diagonal,
                 Complex.re_sum, Complex.ofReal_re]
      rw [Finset.sum_eq_single k]
      · simp [q]
      · intro i _ hik
        have hne : (i.1 : ℝ) ≠ (k.1 : ℝ) := fun h => hik (Fin.ext (Nat.cast_injective h))
        simp [q, hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    by_contra hnone
    push Not at hnone
    have h0 : ∑ j : Fin r, q (ordEig hD j) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [q, hnone j]
    linarith
  let f : Fin r → Fin r := fun k => Classical.choose (hexists k)
  have hf_spec : ∀ k : Fin r, ordEig hD (f k) = (k.1 : ℝ) := fun k => Classical.choose_spec (hexists k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have heq : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by rw [← hf_spec k₁, ← hf_spec k₂, h]
    exact Fin.ext (Nat.cast_injective heq)
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩ |>.2
  unfold minGap
  split_ifs with h
  · apply Finset.le_min'
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨k₁, hk₁⟩ := hf_surj p.1
    obtain ⟨k₂, hk₂⟩ := hf_surj p.2
    rw [← hk₁, ← hk₂, hf_spec k₁, hf_spec k₂]
    have hle_r : (k₁.1 : ℝ) ≤ (k₂.1 : ℝ) := by
      rw [← hf_spec k₁, ← hf_spec k₂, hk₁, hk₂]
      exact ordEig_mono hD hlt.le
    have hne : k₁.1 ≠ k₂.1 := by
      intro heq
      have hk : k₁ = k₂ := Fin.ext heq
      have hp_eq : p.1 = p.2 := by rw [← hk₁, ← hk₂, hk]
      exact hlt.ne hp_eq
    have hlt_n : k₁.1 < k₂.1 := lt_of_le_of_ne (Nat.cast_le.mp hle_r) hne
    have hsucc : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt_n
    linarith
  · exact le_rfl

private noncomputable def pivNorm {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian)
    (j i : Fin r) : ℝ :=
  vecNorm ((ordProj hH j).mulVec (Pi.single i (1 : ℂ)))

private lemma ordProj_mulVec_single {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian)
    (j i : Fin r) :
    (ordProj hH j).mulVec (Pi.single i (1 : ℂ)) =
      star (ordEigVec hH j i) • ordEigVec hH j := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [ordProj, mul_comm]
  · intro b _ hbi; simp [Pi.single_eq_of_ne hbi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma pivNorm_eq_norm_coord {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ} (hH : H.IsHermitian)
    (j i : Fin r) :
    pivNorm hH j i = ‖ordEigVec hH j i‖ := by
  unfold pivNorm
  rw [ordProj_mulVec_single, vecNorm_smul, norm_star]
  unfold vecNorm
  rw [ordEigVec_vecSq hH j, Real.sqrt_one, mul_one]

private lemma pivotIdx_nonempty {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r) :
    (Finset.univ.filter (fun i : Fin r => v_p < pivNorm hH j i)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hle : ∀ i : Fin r, pivNorm hH j i ≤ v_p := by
    intro i
    by_contra hgt
    push Not at hgt
    have hmem : i ∈ Finset.univ.filter (fun i : Fin r => v_p < pivNorm hH j i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  have hsum_eq : ∑ i : Fin r, (pivNorm hH j i) ^ 2 = 1 := by
    simp_rw [pivNorm_eq_norm_coord]
    exact ordEigVec_vecSq hH j
  have hrr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsum_le : ∑ i : Fin r, (pivNorm hH j i) ^ 2 ≤ (r : ℝ) * (1 / (2 * (r : ℝ))) ^ 2 := by
    calc ∑ i : Fin r, (pivNorm hH j i) ^ 2
        ≤ ∑ _i : Fin r, (1 / (2 * (r : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (vecNorm_nonneg _) ((hle i).trans hv_p) 2
      _ = (r : ℝ) * (1 / (2 * (r : ℝ))) ^ 2 := by simp
  have hlt1 : (r : ℝ) * (1 / (2 * (r : ℝ))) ^ 2 < 1 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hsimp : (r : ℝ) * (1 / (2 * (r : ℝ))) ^ 2 = 1 / (4 * (r : ℝ)) := by
      field_simp [hr_pos.ne']; ring
    rw [hsimp, div_lt_one (by positivity)]
    linarith
  linarith

private noncomputable def pivotIdx {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r) : Fin r :=
  (Finset.univ.filter (fun i : Fin r => v_p < pivNorm hH j i)).min'
    (pivotIdx_nonempty hr hH hv_p j)

private lemma pivotIdx_gt {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r) :
    v_p < pivNorm hH j (pivotIdx hr hH hv_p j) := by
  unfold pivotIdx
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun i : Fin r => v_p < pivNorm hH j i))
    (pivotIdx_nonempty hr hH hv_p j))).2

private lemma pivotIdx_eq_of_iff {r : ℕ} (hr : 2 ≤ r) {H₁ H₂ : Matrix (Fin r) (Fin r) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {v_p : ℝ} (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r)
    (hiff : ∀ i : Fin r, v_p < pivNorm hH₁ j i ↔ v_p < pivNorm hH₂ j i) :
    pivotIdx hr hH₁ hv_p j = pivotIdx hr hH₂ hv_p j := by
  unfold pivotIdx
  congr 1
  ext i
  simp [hiff i]

private noncomputable def pivotVec {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r) : Fin r → ℂ :=
  let i := pivotIdx hr hH hv_p j
  let w := (ordProj hH j).mulVec (Pi.single i (1 : ℂ))
  Complex.ofReal ((vecNorm w)⁻¹) • w

private lemma pivotVec_eq_smul_ordEigVec {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p_pos : 0 < v_p) (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ pivotVec hr hH hv_p j = ω • ordEigVec hH j := by
  let i := pivotIdx hr hH hv_p j
  let w := (ordProj hH j).mulVec (Pi.single i (1 : ℂ))
  have hw_pos : 0 < vecNorm w := lt_trans hv_p_pos (pivotIdx_gt hr hH hv_p j)
  have hw_eq : w = star (ordEigVec hH j i) • ordEigVec hH j := ordProj_mulVec_single hH j i
  have hnorm_eq : vecNorm w = ‖ordEigVec hH j i‖ := pivNorm_eq_norm_coord hH j i
  refine ⟨Complex.ofReal ((vecNorm w)⁻¹) * star (ordEigVec hH j i), ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        norm_star, ← hnorm_eq, inv_mul_cancel₀ hw_pos.ne']
  · dsimp only [pivotVec]
    change Complex.ofReal ((vecNorm w)⁻¹) • w = _
    rw [hw_eq, smul_smul]

private lemma pivotVec_orthonormal {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p_pos : 0 < v_p) (hv_p : v_p ≤ 1 / (2 * (r : ℝ)))
    (i j : Fin r) :
    star (pivotVec hr hH hv_p i) ⬝ᵥ pivotVec hr hH hv_p j = if i = j then 1 else 0 := by
  obtain ⟨ω₁, hω₁, hu₁⟩ := pivotVec_eq_smul_ordEigVec hr hH hv_p_pos hv_p i
  obtain ⟨ω₂, hω₂, hu₂⟩ := pivotVec_eq_smul_ordEigVec hr hH hv_p_pos hv_p j
  rw [hu₁, hu₂, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ordEigVec_orthonormal hH i j]
  by_cases hij : i = j
  · subst hij
    have hω_eq : ω₁ = ω₂ := by
      have h1 : (ω₁ - ω₂) • ordEigVec hH i = 0 := by rw [sub_smul, ← hu₁, ← hu₂, sub_self]
      have h2 := congrArg vecNorm h1
      rw [vecNorm_smul] at h2
      have hnu : vecNorm (ordEigVec hH i) = 1 := by
        unfold vecNorm; rw [ordEigVec_vecSq hH i, Real.sqrt_one]
      have h0 : vecNorm (0 : Fin r → ℂ) = 0 := by simp [vecNorm, vecSq]
      rw [hnu, mul_one, h0] at h2
      exact sub_eq_zero.mp (norm_eq_zero.mp h2)
    subst hω_eq
    rw [if_pos rfl, mul_one, Complex.star_def, Complex.conj_mul', hω₁, Complex.ofReal_one, one_pow]
  · simp [hij]

private lemma pivotVec_vecNorm {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p_pos : 0 < v_p) (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r) :
    vecNorm (pivotVec hr hH hv_p j) = 1 := by
  unfold vecNorm
  rw [vecSq_eq_dotProduct, pivotVec_orthonormal hr hH hv_p_pos hv_p j j, if_pos rfl,
      Complex.one_re, Real.sqrt_one]

private lemma ordProj_eq_pivotVec {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p_pos : 0 < v_p) (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r)
    (a b : Fin r) :
    ordProj hH j a b = pivotVec hr hH hv_p j a * star (pivotVec hr hH hv_p j b) := by
  obtain ⟨ω, hω, hu⟩ := pivotVec_eq_smul_ordEigVec hr hH hv_p_pos hv_p j
  rw [hu]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', ordProj]
  have hmul : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  calc ordEigVec hH j a * star (ordEigVec hH j b)
      = (ω * star ω) * (ordEigVec hH j a * star (ordEigVec hH j b)) := by rw [hmul, one_mul]
    _ = ω * ordEigVec hH j a * (star ω * star (ordEigVec hH j b)) := by ring

private lemma ordProj_mulVec_eq_dot_pivotVec {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p_pos : 0 < v_p) (hv_p : v_p ≤ 1 / (2 * (r : ℝ)))
    (j : Fin r) (v : Fin r → ℂ) :
    (ordProj hH j).mulVec v = (star (pivotVec hr hH hv_p j) ⬝ᵥ v) • pivotVec hr hH hv_p j := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ordProj_eq_pivotVec hr hH hv_p_pos hv_p j a b]; ring

private noncomputable def pivotMat {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) : Matrix (Fin r) (Fin r) ℂ :=
  fun a j => pivotVec hr hH hv_p j a

private lemma pivotMat_unitary {r : ℕ} (hr : 2 ≤ r) {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) {v_p : ℝ} (hv_p_pos : 0 < v_p) (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) :
    pivotMat hr hH hv_p ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  change ((pivotMat hr hH hv_p)ᴴ * pivotMat hr hH hv_p) i j = (1 : Matrix (Fin r) (Fin r) ℂ) i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact pivotVec_orthonormal hr hH hv_p_pos hv_p i j

private lemma pivotVec_congr_proj {r : ℕ} (hr : 2 ≤ r) {H₁ H₂ : Matrix (Fin r) (Fin r) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {v_p : ℝ} (hv_p : v_p ≤ 1 / (2 * (r : ℝ))) (j : Fin r)
    (hP : ordProj hH₁ j = ordProj hH₂ j) :
    pivotVec hr hH₁ hv_p j = pivotVec hr hH₂ hv_p j := by
  have hpiv : ∀ i : Fin r, pivNorm hH₁ j i = pivNorm hH₂ j i := fun i => by
    unfold pivNorm; rw [hP]
  have hidx : pivotIdx hr hH₁ hv_p j = pivotIdx hr hH₂ hv_p j :=
    pivotIdx_eq_of_iff hr hH₁ hH₂ hv_p j fun i => by rw [hpiv i]
  unfold pivotVec
  rw [hidx, hP]

private lemma eigen_cell_stable {r : ℕ} (hr : 2 ≤ r)
    {γ e w_gap w_piv d_star v_star v_p : ℝ}
    (hγ : 0 < γ) (he : 0 < e) (hw_gap : 0 < w_gap) (hw_piv : 0 < w_piv)
    (hv_star_lo : γ / 2 ≤ v_star)
    (hv_p_lo : 1 / (3 * (r : ℝ)) ≤ v_p) (hv_p_hi : v_p ≤ 1 / (2 * (r : ℝ)))
    (hd_le_gap : 4 * d_star ≤ w_gap)
    (hd_le_piv : 24 * d_star / γ ≤ w_piv)
    (hd_le_vec : 144 * (r : ℝ) * d_star / γ ≤ e / 20)
    {H₁ H₂ H' : Matrix (Fin r) (Fin r) ℂ}
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hd₁ : frobNorm (H₁ - H') < d_star) (hd₂ : frobNorm (H₂ - H') < d_star)
    (hg₁ : w_gap < |minGap hH₁ - v_star|) (hg₂ : w_gap < |minGap hH₂ - v_star|)
    {M₁ M₂ : Matrix (Fin r) (Fin r) ℂ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (hM₁_eq : M₁ = if v_star < minGap hH₁ then H₁ else diagNat r)
    (hM₂_eq : M₂ = if v_star < minGap hH₂ then H₂ else diagNat r)
    (hp₁ : ∀ j i : Fin r, w_piv < |pivNorm hM₁ j i - v_p|)
    (hp₂ : ∀ j i : Fin r, w_piv < |pivNorm hM₂ j i - v_p|) :
    (v_star < minGap hH₁ ↔ v_star < minGap hH₂) ∧
    ∀ j : Fin r, vecNorm (pivotVec hr hM₁ hv_p_hi j - pivotVec hr hM₂ hv_p_hi j) ≤ e / 20 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hop_H : opNorm (H₁ - H₂) ≤ 2 * d_star := by
    calc opNorm (H₁ - H₂)
        ≤ frobNorm (H₁ - H₂) := opNorm_le_frobNorm _
      _ ≤ frobNorm (H₁ - H') + frobNorm (H' - H₂) := frobNorm_sub_trans _ _ _
      _ = frobNorm (H₁ - H') + frobNorm (H₂ - H') := by rw [frobNorm_sub_comm H' H₂]
      _ ≤ d_star + d_star := add_le_add hd₁.le hd₂.le
      _ = 2 * d_star := by ring
  have hE_iff : v_star < minGap hH₁ ↔ v_star < minGap hH₂ := by
    have hgap_diff : |minGap hH₁ - minGap hH₂| ≤ w_gap := by
      calc |minGap hH₁ - minGap hH₂|
          ≤ 2 * opNorm (H₁ - H₂) := abs_minGap_sub_le hH₁ hH₂
        _ ≤ 2 * (2 * d_star) := by linarith only [hop_H]
        _ = 4 * d_star := by ring
        _ ≤ w_gap := hd_le_gap
    constructor
    · intro h1
      by_contra h2
      push Not at h2
      rw [abs_of_pos (sub_pos.mpr h1)] at hg₁
      rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hg₂
      have h3 := (abs_le.mp hgap_diff).2
      linarith only [hg₁, hg₂, h3, hw_gap]
    · intro h2
      by_contra h1
      push Not at h1
      rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hg₁
      rw [abs_of_pos (sub_pos.mpr h2)] at hg₂
      have h3 := (abs_le.mp hgap_diff).1
      linarith only [hg₁, hg₂, h3, hw_gap]
  refine ⟨hE_iff, fun j => ?_⟩
  by_cases hE1 : v_star < minGap hH₁
  · have hE2 : v_star < minGap hH₂ := hE_iff.mp hE1
    have hA01 : M₁ = H₁ := by rw [hM₁_eq, if_pos hE1]
    have hA02 : M₂ = H₂ := by rw [hM₂_eq, if_pos hE2]
    have hP_diff : frobNorm (ordProj hM₁ j - ordProj hM₂ j) ≤ 24 * d_star / γ := by
      rw [ordProj_congr hM₁ hH₁ hA01 j, ordProj_congr hM₂ hH₂ hA02 j]
      have hgap1 : ∀ i : Fin r, i ≠ j → γ / 2 ≤ |ordEig hH₁ i - ordEig hH₁ j| := fun i hij =>
        (hv_star_lo.trans hE1.le).trans (minGap_le_abs_diff hH₁ hij)
      have hdk := ordProj_diff_frobNorm_le hH₁ hH₂ j (by linarith only [hγ] : 0 < γ / 2) hgap1
      calc frobNorm (ordProj hH₁ j - ordProj hH₂ j)
          ≤ 6 * opNorm (H₁ - H₂) / (γ / 2) := hdk
        _ = 12 * opNorm (H₁ - H₂) / γ := by field_simp [hγ.ne']; ring
        _ ≤ 12 * (2 * d_star) / γ := div_le_div_of_nonneg_right (by linarith only [hop_H]) hγ.le
        _ = 24 * d_star / γ := by ring
    have hpiv_iff : ∀ i : Fin r, v_p < pivNorm hM₁ j i ↔ v_p < pivNorm hM₂ j i := by
      intro i
      have hw_diff : |pivNorm hM₁ j i - pivNorm hM₂ j i| ≤ w_piv := by
        dsimp only [pivNorm]
        calc |vecNorm ((ordProj hM₁ j).mulVec (Pi.single i (1 : ℂ))) -
              vecNorm ((ordProj hM₂ j).mulVec (Pi.single i (1 : ℂ)))|
            ≤ vecNorm ((ordProj hM₁ j).mulVec (Pi.single i (1 : ℂ)) -
                (ordProj hM₂ j).mulVec (Pi.single i (1 : ℂ))) := abs_vecNorm_sub_le _ _
          _ = vecNorm ((ordProj hM₁ j - ordProj hM₂ j).mulVec (Pi.single i (1 : ℂ))) := by
                rw [Matrix.sub_mulVec]
          _ ≤ frobNorm (ordProj hM₁ j - ordProj hM₂ j) * vecNorm (Pi.single i (1 : ℂ)) :=
                vecNorm_mulVec_le_frobNorm _ _
          _ = frobNorm (ordProj hM₁ j - ordProj hM₂ j) := by rw [vecNorm_pi_single_one, mul_one]
          _ ≤ 24 * d_star / γ := hP_diff
          _ ≤ w_piv := hd_le_piv
      have h1i := hp₁ j i
      have h2i := hp₂ j i
      constructor
      · intro h1
        by_contra h2
        push Not at h2
        rw [abs_of_pos (sub_pos.mpr h1)] at h1i
        rw [abs_of_nonpos (sub_nonpos.mpr h2)] at h2i
        have h3 := (abs_le.mp hw_diff).2
        linarith only [h1i, h2i, h3, hw_piv]
      · intro h2
        by_contra h1
        push Not at h1
        rw [abs_of_nonpos (sub_nonpos.mpr h1)] at h1i
        rw [abs_of_pos (sub_pos.mpr h2)] at h2i
        have h3 := (abs_le.mp hw_diff).1
        linarith only [h1i, h2i, h3, hw_piv]
    have hidx_eq : pivotIdx hr hM₁ hv_p_hi j = pivotIdx hr hM₂ hv_p_hi j :=
      pivotIdx_eq_of_iff hr hM₁ hM₂ hv_p_hi j hpiv_iff
    set i₀ := pivotIdx hr hM₁ hv_p_hi j
    let w₁ := (ordProj hM₁ j).mulVec (Pi.single i₀ (1 : ℂ))
    let w₂ := (ordProj hM₂ j).mulVec (Pi.single i₀ (1 : ℂ))
    have hw1_ge : 1 / (3 * (r : ℝ)) ≤ vecNorm w₁ :=
      hv_p_lo.trans (pivotIdx_gt hr hM₁ hv_p_hi j).le
    have hw2_ge : 1 / (3 * (r : ℝ)) ≤ vecNorm w₂ := by
      have hgt := pivotIdx_gt hr hM₂ hv_p_hi j
      rw [← hidx_eq] at hgt
      exact hv_p_lo.trans hgt.le
    have hu1_eq : pivotVec hr hM₁ hv_p_hi j = Complex.ofReal ((vecNorm w₁)⁻¹) • w₁ := rfl
    have hu2_eq : pivotVec hr hM₂ hv_p_hi j = Complex.ofReal ((vecNorm w₂)⁻¹) • w₂ := by
      dsimp only [pivotVec, w₂]
      rw [← hidx_eq]
    rw [hu1_eq, hu2_eq]
    have hdiv_eq : 2 / (1 / (3 * (r : ℝ))) = 6 * (r : ℝ) := by
      field_simp [hr_pos.ne']; ring
    calc vecNorm (Complex.ofReal ((vecNorm w₁)⁻¹) • w₁ - Complex.ofReal ((vecNorm w₂)⁻¹) • w₂)
        ≤ (2 / (1 / (3 * (r : ℝ)))) * vecNorm (w₁ - w₂) :=
          vecNorm_normalize_sub_le (by positivity) hw1_ge hw2_ge
      _ = 6 * (r : ℝ) * vecNorm ((ordProj hM₁ j - ordProj hM₂ j).mulVec (Pi.single i₀ (1 : ℂ))) := by
          rw [hdiv_eq]; dsimp only [w₁, w₂]; rw [Matrix.sub_mulVec]
      _ ≤ 6 * (r : ℝ) * (frobNorm (ordProj hM₁ j - ordProj hM₂ j) * vecNorm (Pi.single i₀ (1 : ℂ))) :=
          mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_frobNorm _ _) (by positivity)
      _ = 6 * (r : ℝ) * frobNorm (ordProj hM₁ j - ordProj hM₂ j) := by
          rw [vecNorm_pi_single_one, mul_one]
      _ ≤ 6 * (r : ℝ) * (24 * d_star / γ) :=
          mul_le_mul_of_nonneg_left hP_diff (by positivity)
      _ = 144 * (r : ℝ) * d_star / γ := by ring
      _ ≤ e / 20 := hd_le_vec
  · have hE2 : ¬(v_star < minGap hH₂) := mt hE_iff.mpr hE1
    have hA01 : M₁ = diagNat r := by rw [hM₁_eq, if_neg hE1]
    have hA02 : M₂ = diagNat r := by rw [hM₂_eq, if_neg hE2]
    have hP_eq : ordProj hM₁ j = ordProj hM₂ j := by
      rw [ordProj_congr hM₁ (diagNat_isHermitian r) hA01 j,
          ordProj_congr hM₂ (diagNat_isHermitian r) hA02 j]
    rw [pivotVec_congr_proj hr hM₁ hM₂ hv_p_hi j hP_eq, sub_self]
    have h0 : vecNorm (0 : Fin r → ℂ) = 0 := by simp [vecNorm, vecSq]
    rw [h0]; linarith only [he]

private lemma eigen_approx_c {G : Type*} [Fintype G] [Nonempty G] {r L L_A : ℕ}
    {e ζ : ℝ} (he : 0 < e) (hζ : ζ ≤ e / 100)
    (E Good : G × G → Prop) (e' : G × G → Bool)
    (R R' : G × G → Fin r → ℂ)
    (hR_bd : ∀ z, vecNorm (R z) ≤ 1) (hR'_bd : ∀ z, vecNorm (R' z) ≤ 1)
    (hR'_step : IsStep L R')
    (hR'_err : Real.sqrt (avgR (fun z => vecSq (R z - R' z))) ≤ ζ)
    (U U' : G × G → Matrix (Fin r) (Fin r) ℂ)
    (hEU'_step : IsStep L_A (fun z : G × G => (e' z, U' z)))
    (j : Fin r)
    (hUcol_norm : ∀ z, vecNorm (fun k => U z k j) = 1)
    (hU'col_norm : ∀ z, vecNorm (fun k => U' z k j) = 1)
    (hbad_prob : avgR (fun z => if ¬Good z then (1 : ℝ) else 0) ≤ (e / 100) ^ 2)
    (hGood_E : ∀ z, Good z → (E z ↔ e' z = true))
    (hUcol_l2 : Real.sqrt (avgR (fun z => vecSq ((fun k => U z k j) - (fun k => U' z k j)))) ≤ e / 10) :
    ∃ c' : G × G → ℂ, (∀ z, ‖c' z‖ ≤ 1) ∧ IsStep (L * L_A) c' ∧
      l2Norm (fun z => (if E z then R z ⬝ᵥ (fun k => U z k j) else 0) - c' z) ≤ e := by
  let Ucol : G × G → Fin r → ℂ := fun z k => U z k j
  let U'col : G × G → Fin r → ℂ := fun z k => U' z k j
  let c' : G × G → ℂ := fun z => if e' z = true then R' z ⬝ᵥ U'col z else 0
  refine ⟨c', ?_, ?_, ?_⟩
  · intro z
    dsimp only [c']
    split_ifs
    · calc ‖R' z ⬝ᵥ U'col z‖
          ≤ vecNorm (R' z) * vecNorm (U'col z) := norm_dotProduct_le_vecNorm _ _
        _ ≤ 1 * 1 := by rw [hU'col_norm z]; linarith only [hR'_bd z]
        _ = 1 := one_mul 1
    · simp
  · exact isStep_comp
      (fun p : (Fin r → ℂ) × (Bool × Matrix (Fin r) (Fin r) ℂ) =>
        if p.2.1 = true then p.1 ⬝ᵥ (fun k => p.2.2 k j) else 0)
      (isStep_pair hR'_step hEU'_step)
  · let indE : G × G → ℝ := fun z => if E z then 1 else 0
    let indE' : G × G → ℝ := fun z => if e' z = true then 1 else 0
    let f₁ : G × G → ℂ := fun z => Complex.ofReal (indE z - indE' z) * (R z ⬝ᵥ Ucol z)
    let f₂ : G × G → ℂ := fun z => Complex.ofReal (indE' z) * ((R z - R' z) ⬝ᵥ Ucol z)
    let f₃ : G × G → ℂ := fun z => Complex.ofReal (indE' z) * (R' z ⬝ᵥ (Ucol z - U'col z))
    have hsplit : (fun z : G × G => (if E z then R z ⬝ᵥ Ucol z else 0) - c' z) =
        (fun z => (f₁ z + f₂ z) + f₃ z) := by
      ext z
      dsimp only [c', f₁, f₂, f₃, indE, indE']
      have h1 : (if E z then R z ⬝ᵥ Ucol z else 0) =
          Complex.ofReal (if E z then (1 : ℝ) else 0) * (R z ⬝ᵥ Ucol z) := by
        split_ifs <;> simp
      have h2 : (if e' z = true then R' z ⬝ᵥ U'col z else 0) =
          Complex.ofReal (if e' z = true then (1 : ℝ) else 0) * (R' z ⬝ᵥ U'col z) := by
        split_ifs <;> simp
      rw [h1, h2, sub_dotProduct, dotProduct_sub, Complex.ofReal_sub]
      ring
    have hf1 : l2Norm f₁ ≤ e / 100 := by
      have hnorm : ∀ z, ‖f₁ z‖ ≤ if ¬Good z then (1 : ℝ) else 0 := fun z => by
        dsimp only [f₁, indE, indE']
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hdot : ‖R z ⬝ᵥ Ucol z‖ ≤ 1 := by
          calc ‖R z ⬝ᵥ Ucol z‖
              ≤ vecNorm (R z) * vecNorm (Ucol z) := norm_dotProduct_le_vecNorm _ _
            _ ≤ 1 * 1 := by rw [hUcol_norm z]; linarith only [hR_bd z]
            _ = 1 := one_mul 1
        by_cases hgz : Good z
        · have hiff := hGood_E z hgz
          have heq : (if E z then (1 : ℝ) else 0) = (if e' z = true then (1 : ℝ) else 0) := by
            by_cases hE : E z
            · rw [if_pos hE, if_pos (hiff.mp hE)]
            · rw [if_neg hE, if_neg (mt hiff.mpr hE)]
          rw [heq, sub_self, abs_zero, zero_mul, if_neg (not_not.mpr hgz)]
        · rw [if_pos hgz]
          have habs : |(if E z then (1 : ℝ) else 0) - (if e' z = true then (1 : ℝ) else 0)| ≤ 1 := by
            split_ifs <;> norm_num
          exact mul_le_one₀ habs (norm_nonneg _) hdot
      calc l2Norm f₁
          ≤ Real.sqrt (avgR (fun z => (if ¬Good z then (1 : ℝ) else 0) ^ 2)) :=
            l2Norm_mono_norm hnorm
        _ = Real.sqrt (avgR (fun z => if ¬Good z then (1 : ℝ) else 0)) := by
            congr 1; refine congrArg avgR (funext fun z => ?_); split_ifs <;> norm_num
        _ ≤ Real.sqrt ((e / 100) ^ 2) := Real.sqrt_le_sqrt hbad_prob
        _ = e / 100 := Real.sqrt_sq (by linarith only [he])
    have hf2 : l2Norm f₂ ≤ e / 100 := by
      have hnorm : ∀ z, ‖f₂ z‖ ≤ vecNorm (R z - R' z) := fun z => by
        dsimp only [f₂, indE']
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hind : |(if e' z = true then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have hdot : ‖(R z - R' z) ⬝ᵥ Ucol z‖ ≤ vecNorm (R z - R' z) := by
          calc ‖(R z - R' z) ⬝ᵥ Ucol z‖
              ≤ vecNorm (R z - R' z) * vecNorm (Ucol z) := norm_dotProduct_le_vecNorm _ _
            _ = vecNorm (R z - R' z) := by rw [hUcol_norm z, mul_one]
        calc |(if e' z = true then (1 : ℝ) else 0)| * ‖(R z - R' z) ⬝ᵥ Ucol z‖
            ≤ 1 * vecNorm (R z - R' z) :=
              mul_le_mul hind hdot (norm_nonneg _) (by norm_num)
          _ = vecNorm (R z - R' z) := one_mul _
      calc l2Norm f₂
          ≤ Real.sqrt (avgR (fun z => (vecNorm (R z - R' z)) ^ 2)) := l2Norm_mono_norm hnorm
        _ = Real.sqrt (avgR (fun z => vecSq (R z - R' z))) := by
            congr 1; refine congrArg avgR (funext fun z => vecNorm_sq _)
        _ ≤ ζ := hR'_err
        _ ≤ e / 100 := hζ
    have hf3 : l2Norm f₃ ≤ e / 10 := by
      have hnorm : ∀ z, ‖f₃ z‖ ≤ vecNorm (Ucol z - U'col z) := fun z => by
        dsimp only [f₃, indE']
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hind : |(if e' z = true then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have hdot : ‖R' z ⬝ᵥ (Ucol z - U'col z)‖ ≤ vecNorm (Ucol z - U'col z) := by
          calc ‖R' z ⬝ᵥ (Ucol z - U'col z)‖
              ≤ vecNorm (R' z) * vecNorm (Ucol z - U'col z) := norm_dotProduct_le_vecNorm _ _
            _ ≤ 1 * vecNorm (Ucol z - U'col z) :=
                mul_le_mul_of_nonneg_right (hR'_bd z) (vecNorm_nonneg _)
            _ = vecNorm (Ucol z - U'col z) := one_mul _
        calc |(if e' z = true then (1 : ℝ) else 0)| * ‖R' z ⬝ᵥ (Ucol z - U'col z)‖
            ≤ 1 * vecNorm (Ucol z - U'col z) :=
              mul_le_mul hind hdot (norm_nonneg _) (by norm_num)
          _ = vecNorm (Ucol z - U'col z) := one_mul _
      calc l2Norm f₃
          ≤ Real.sqrt (avgR (fun z => (vecNorm (Ucol z - U'col z)) ^ 2)) :=
            l2Norm_mono_norm hnorm
        _ = Real.sqrt (avgR (fun z => vecSq (Ucol z - U'col z))) := by
            congr 1; refine congrArg avgR (funext fun z => vecNorm_sq _)
        _ ≤ e / 10 := hUcol_l2
    rw [hsplit]
    have htri1 := l2Norm_add_le (fun z => f₁ z + f₂ z) f₃
    have htri2 := l2Norm_add_le f₁ f₂
    linarith only [htri1, htri2, hf1, hf2, hf3, he]

private lemma eigen_approx_rho {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {r L L_A : ℕ} {e ζ : ℝ} (he : 0 < e) (hζ : ζ ≤ e / 100)
    (E Good : G × G → Prop) (e' : G × G → Bool)
    (sigma S : G → G × G → Matrix (Fin r) (Fin r) ℂ)
    (hsigma_u : ∀ h z, sigma h z ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hS_u : ∀ h z, S h z ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hS_step : ∀ h, IsStep L (S h))
    (hS_err : Real.sqrt (avgR (fun h => avgR (fun z => frobSq (sigma h z - S h z)))) ≤ ζ)
    (U U' : G × G → Matrix (Fin r) (Fin r) ℂ)
    (hEU'_step : IsStep L_A (fun z : G × G => (e' z, U' z)))
    (hU'_step : IsStep L_A U')
    (j : Fin r)
    (hUcol_norm : ∀ z, vecNorm (fun k => U z k j) = 1)
    (hU'col_norm : ∀ z, vecNorm (fun k => U' z k j) = 1)
    (hbad_prob : avgR (fun z => if ¬Good z then (1 : ℝ) else 0) ≤ (e / 100) ^ 2)
    (hGood_E : ∀ z, Good z → (E z ↔ e' z = true))
    (hUcol_l2 : Real.sqrt (avgR (fun z => vecSq ((fun k => U z k j) - (fun k => U' z k j)))) ≤ e / 10)
    (rho_j : G → G × G → ℂ)
    (hrho_eq : ∀ h z, rho_j h z =
      star (star (fun k => U (Tshift h z) k j) ⬝ᵥ
        (if E z then sigma h z else 1).mulVec (fun k => U z k j))) :
    ∃ rho' : G → G × G → ℂ, (∀ h z, ‖rho' h z‖ ≤ 1) ∧
      (∀ h, IsStep (L * L_A * L_A) (rho' h)) ∧
      Real.sqrt (avgR (fun h => l2Sq (fun z => rho_j h z - rho' h z))) ≤ e := by
  let Ucol : G × G → Fin r → ℂ := fun z k => U z k j
  let U'col : G × G → Fin r → ℂ := fun z k => U' z k j
  let sigma0 : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z => if E z then sigma h z else 1
  let S0 : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z => if e' z = true then S h z else 1
  have hsigma0_u : ∀ h z, sigma0 h z ∈ Matrix.unitaryGroup (Fin r) ℂ := fun h z => by
    dsimp only [sigma0]; split_ifs
    · exact hsigma_u h z
    · exact Submonoid.one_mem _
  have hS0_u : ∀ h z, S0 h z ∈ Matrix.unitaryGroup (Fin r) ℂ := fun h z => by
    dsimp only [S0]; split_ifs
    · exact hS_u h z
    · exact Submonoid.one_mem _
  let rho' : G → G × G → ℂ := fun h z =>
    star (star (U'col (Tshift h z)) ⬝ᵥ (S0 h z).mulVec (U'col z))
  refine ⟨rho', ?_, ?_, ?_⟩
  · intro h z
    dsimp only [rho']
    rw [norm_star]
    calc ‖star (U'col (Tshift h z)) ⬝ᵥ (S0 h z).mulVec (U'col z)‖
        ≤ vecNorm (star (U'col (Tshift h z))) * vecNorm ((S0 h z).mulVec (U'col z)) :=
          norm_dotProduct_le_vecNorm _ _
      _ = vecNorm (U'col (Tshift h z)) * vecNorm (U'col z) := by
          rw [vecNorm_star, vecNorm_unitary_mulVec (hS0_u h z)]
      _ = 1 := by rw [hU'col_norm (Tshift h z), hU'col_norm z, mul_one]
  · intro h
    have hpair1 : IsStep (L * L_A) (fun z : G × G => (S h z, (e' z, U' z))) :=
      isStep_pair (hS_step h) hEU'_step
    have hpair2 : IsStep (L * L_A * L_A)
        (fun z : G × G => ((S h z, (e' z, U' z)), U' (Tshift h z))) :=
      isStep_pair hpair1 (isStep_translate h hU'_step)
    exact isStep_comp
      (fun p : (Matrix (Fin r) (Fin r) ℂ × (Bool × Matrix (Fin r) (Fin r) ℂ)) ×
          Matrix (Fin r) (Fin r) ℂ =>
        star (star (fun k => p.2 k j) ⬝ᵥ
          (if p.1.2.1 = true then p.1.1 else 1).mulVec (fun k => p.1.2.2 k j)))
      hpair2
  · have hprod_eq : Real.sqrt (avgR (fun h : G =>
        l2Sq (fun z : G × G => rho_j h z - rho' h z))) =
        l2Norm (fun p : G × (G × G) => rho_j p.1 p.2 - rho' p.1 p.2) := by
      unfold l2Norm l2Sq; rw [avgR_prod]
    rw [hprod_eq]
    let g₁ : G × (G × G) → ℂ := fun p =>
      star (Ucol (Tshift p.1 p.2) - U'col (Tshift p.1 p.2)) ⬝ᵥ
        (sigma0 p.1 p.2).mulVec (Ucol p.2)
    let g₂a : G × (G × G) → ℂ := fun p =>
      if E p.2 ∧ e' p.2 = true then
        star (U'col (Tshift p.1 p.2)) ⬝ᵥ (sigma p.1 p.2 - S p.1 p.2).mulVec (Ucol p.2)
      else 0
    let g₂b : G × (G × G) → ℂ := fun p =>
      if E p.2 ↔ e' p.2 = true then 0 else
        star (U'col (Tshift p.1 p.2)) ⬝ᵥ (sigma0 p.1 p.2 - S0 p.1 p.2).mulVec (Ucol p.2)
    let g₃ : G × (G × G) → ℂ := fun p =>
      star (U'col (Tshift p.1 p.2)) ⬝ᵥ (S0 p.1 p.2).mulVec (Ucol p.2 - U'col p.2)
    have hsplit : (fun p : G × (G × G) => rho_j p.1 p.2 - rho' p.1 p.2) =
        (fun p => star (((g₁ p + g₂a p) + g₂b p) + g₃ p)) := by
      ext ⟨h, z⟩
      rw [hrho_eq h z]
      dsimp only [rho', g₁, g₂a, g₂b, g₃]
      rw [← star_sub]
      congr 1
      have hmid : star (U'col (Tshift h z)) ⬝ᵥ (sigma0 h z - S0 h z).mulVec (Ucol z) =
          (if E z ∧ e' z = true then
            star (U'col (Tshift h z)) ⬝ᵥ (sigma h z - S h z).mulVec (Ucol z)
           else 0) +
          (if E z ↔ e' z = true then 0 else
            star (U'col (Tshift h z)) ⬝ᵥ (sigma0 h z - S0 h z).mulVec (Ucol z)) := by
        by_cases hE : E z <;> by_cases he' : e' z = true
        · simp [sigma0, S0, hE, he']
        · simp [hE, he']
        · simp [hE, he']
        · simp [sigma0, S0, hE, he']
      rw [star_sub, sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
      have hmid_exp : star (U'col (Tshift h z)) ⬝ᵥ (sigma0 h z).mulVec (Ucol z) -
          star (U'col (Tshift h z)) ⬝ᵥ (S0 h z).mulVec (Ucol z) =
          star (U'col (Tshift h z)) ⬝ᵥ (sigma0 h z - S0 h z).mulVec (Ucol z) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      change star (Ucol (Tshift h z)) ⬝ᵥ (sigma0 h z).mulVec (Ucol z) -
          star (U'col (Tshift h z)) ⬝ᵥ (S0 h z).mulVec (U'col z) = _
      linear_combination hmid_exp + hmid
    have hg1 : l2Norm g₁ ≤ e / 10 := by
      have hnorm : ∀ p : G × (G × G), ‖g₁ p‖ ≤
          vecNorm (Ucol (Tshift p.1 p.2) - U'col (Tshift p.1 p.2)) := fun ⟨h, z⟩ => by
        dsimp only [g₁]
        calc ‖star (Ucol (Tshift h z) - U'col (Tshift h z)) ⬝ᵥ
                (sigma0 h z).mulVec (Ucol z)‖
            ≤ vecNorm (star (Ucol (Tshift h z) - U'col (Tshift h z))) *
              vecNorm ((sigma0 h z).mulVec (Ucol z)) := norm_dotProduct_le_vecNorm _ _
          _ = vecNorm (Ucol (Tshift h z) - U'col (Tshift h z)) := by
              rw [vecNorm_star, vecNorm_unitary_mulVec (hsigma0_u h z), hUcol_norm z, mul_one]
      calc l2Norm g₁
          ≤ Real.sqrt (avgR (fun p : G × (G × G) =>
              (vecNorm (Ucol (Tshift p.1 p.2) - U'col (Tshift p.1 p.2))) ^ 2)) :=
            l2Norm_mono_norm hnorm
        _ = Real.sqrt (avgR (fun h : G =>
              avgR (fun z : G × G => vecSq (Ucol (Tshift h z) - U'col (Tshift h z))))) := by
            congr 1; rw [avgR_prod]
            refine congrArg avgR (funext fun h => congrArg avgR (funext fun z => vecNorm_sq _))
        _ = Real.sqrt (avgR (fun z : G × G => vecSq (Ucol z - U'col z))) := by
            congr 1
            have hshift : ∀ h : G, avgR (fun z : G × G =>
                vecSq (Ucol (Tshift h z) - U'col (Tshift h z))) =
                avgR (fun z : G × G => vecSq (Ucol z - U'col z)) := fun h =>
              avgR_Tshift h (fun z => vecSq (Ucol z - U'col z))
            simp_rw [hshift]; exact avgR_const _
        _ ≤ e / 10 := hUcol_l2
    have hg2a : l2Norm g₂a ≤ e / 100 := by
      have hnorm : ∀ p : G × (G × G), ‖g₂a p‖ ≤ frobNorm (sigma p.1 p.2 - S p.1 p.2) := by
        rintro ⟨h, z⟩
        dsimp only [g₂a]
        split_ifs
        · calc ‖star (U'col (Tshift h z)) ⬝ᵥ (sigma h z - S h z).mulVec (Ucol z)‖
              ≤ vecNorm (star (U'col (Tshift h z))) *
                vecNorm ((sigma h z - S h z).mulVec (Ucol z)) := norm_dotProduct_le_vecNorm _ _
            _ ≤ 1 * (frobNorm (sigma h z - S h z) * vecNorm (Ucol z)) := by
                rw [vecNorm_star, hU'col_norm (Tshift h z)]
                exact mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_frobNorm _ _) (by norm_num)
            _ = frobNorm (sigma h z - S h z) := by rw [hUcol_norm z, mul_one, one_mul]
        · rw [norm_zero]; exact frobNorm_nonneg _
      calc l2Norm g₂a
          ≤ Real.sqrt (avgR (fun p : G × (G × G) => (frobNorm (sigma p.1 p.2 - S p.1 p.2)) ^ 2)) :=
            l2Norm_mono_norm hnorm
        _ = Real.sqrt (avgR (fun h : G => avgR (fun z : G × G => frobSq (sigma h z - S h z)))) := by
            congr 1; rw [avgR_prod]
            refine congrArg avgR (funext fun h => congrArg avgR (funext fun z => frobNorm_sq _))
        _ ≤ ζ := hS_err
        _ ≤ e / 100 := hζ
    have hg2b : l2Norm g₂b ≤ 2 * e / 100 := by
      have hnorm : ∀ p : G × (G × G), ‖g₂b p‖ ≤ if ¬Good p.2 then (2 : ℝ) else 0 := by
        rintro ⟨h, z⟩
        dsimp only [g₂b]
        by_cases hgz : Good z
        · rw [if_pos (hGood_E z hgz), if_neg (not_not.mpr hgz), norm_zero]
        · rw [if_pos hgz]
          split_ifs
          · rw [norm_zero]; norm_num
          · calc ‖star (U'col (Tshift h z)) ⬝ᵥ (sigma0 h z - S0 h z).mulVec (Ucol z)‖
                ≤ vecNorm (star (U'col (Tshift h z))) *
                  vecNorm ((sigma0 h z - S0 h z).mulVec (Ucol z)) := norm_dotProduct_le_vecNorm _ _
              _ = vecNorm ((sigma0 h z).mulVec (Ucol z) - (S0 h z).mulVec (Ucol z)) := by
                  rw [vecNorm_star, hU'col_norm (Tshift h z), one_mul, Matrix.sub_mulVec]
              _ ≤ vecNorm ((sigma0 h z).mulVec (Ucol z)) + vecNorm ((S0 h z).mulVec (Ucol z)) :=
                  vecNorm_sub_le _ _
              _ = 1 + 1 := by
                  rw [vecNorm_unitary_mulVec (hsigma0_u h z), vecNorm_unitary_mulVec (hS0_u h z),
                      hUcol_norm z]
              _ = 2 := by norm_num
      calc l2Norm g₂b
          ≤ Real.sqrt (avgR (fun p : G × (G × G) => (if ¬Good p.2 then (2 : ℝ) else 0) ^ 2)) :=
            l2Norm_mono_norm hnorm
        _ = Real.sqrt (4 * avgR (fun z : G × G => if ¬Good z then (1 : ℝ) else 0)) := by
            congr 1; rw [avgR_prod]; dsimp only
            rw [avgR_const (α := G) (avgR fun b : G × G => (if ¬Good b then (2 : ℝ) else 0) ^ 2),
                ← avgR_mul_left]
            refine congrArg avgR (funext fun z => ?_); split_ifs <;> norm_num
        _ ≤ Real.sqrt (4 * (e / 100) ^ 2) := Real.sqrt_le_sqrt (by linarith only [hbad_prob])
        _ = Real.sqrt ((2 * e / 100) ^ 2) := by congr 1; ring
        _ = 2 * e / 100 := Real.sqrt_sq (by linarith only [he])
    have hg3 : l2Norm g₃ ≤ e / 10 := by
      have hnorm : ∀ p : G × (G × G), ‖g₃ p‖ ≤ vecNorm (Ucol p.2 - U'col p.2) := by
        rintro ⟨h, z⟩
        dsimp only [g₃]
        calc ‖star (U'col (Tshift h z)) ⬝ᵥ (S0 h z).mulVec (Ucol z - U'col z)‖
            ≤ vecNorm (star (U'col (Tshift h z))) *
              vecNorm ((S0 h z).mulVec (Ucol z - U'col z)) := norm_dotProduct_le_vecNorm _ _
          _ = vecNorm (Ucol z - U'col z) := by
              rw [vecNorm_star, hU'col_norm (Tshift h z), one_mul,
                  vecNorm_unitary_mulVec (hS0_u h z)]
      calc l2Norm g₃
          ≤ Real.sqrt (avgR (fun p : G × (G × G) => (vecNorm (Ucol p.2 - U'col p.2)) ^ 2)) :=
            l2Norm_mono_norm hnorm
        _ = Real.sqrt (avgR (fun z : G × G => vecSq (Ucol z - U'col z))) := by
            congr 1; rw [avgR_prod]; dsimp only; rw [avgR_const]
            exact congrArg avgR (funext fun z => vecNorm_sq _)
        _ ≤ e / 10 := hUcol_l2
    rw [hsplit, l2Norm_star]
    have htri1 := l2Norm_add_le (fun p => (g₁ p + g₂a p) + g₂b p) g₃
    have htri2 := l2Norm_add_le (fun p => g₁ p + g₂a p) g₂b
    have htri3 := l2Norm_add_le g₁ g₂a
    linarith only [htri1, htri2, htri3, hg1, hg2a, hg2b, hg3, he]

theorem eigen_scalarization (r : ℕ) (hr : 2 ≤ r)
    (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (e : ℝ) (he : 0 < e) (he1 : e ≤ 1 / 2) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 ∧
      ∀ {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
        (η : ℝ) (_hη : 0 < η) (_hη1 : η < 1)
        (L L_A : ℕ) (_hL : 2 ≤ L) (_hLA : 2 ≤ L_A)
        (ζ : ℝ) (_hζ1 : ζ ≤ e / 100) (_hζ2 : 16 * ζ ≤ a₀)
        (sigma : G → G × G → Matrix (Fin r) (Fin r) ℂ)
        (_hsigma_u : ∀ h z, sigma h z ∈ Matrix.unitaryGroup (Fin r) ℂ)
        (_hsigma_coc : ∀ h k z, sigma (h + k) z = sigma h (Tshift k z) * sigma k z)
        (_hsigma_zero : ∀ z, sigma 0 z = 1)
        (Phi : G × G → Matrix (Fin r) (Fin r) ℂ)
        (_hPhi_u : ∀ z, Phi z ∈ Matrix.unitaryGroup (Fin r) ℂ)
        (_hPhi_cov : ∀ h z, Phi (Tshift h z) = sigma h z * Phi z)
        (R : G × G → Fin r → ℂ) (_hR_bd : ∀ z, vecNorm (R z) ≤ 1)
        (R' : G × G → Fin r → ℂ) (_hR'_bd : ∀ z, vecNorm (R' z) ≤ 1)
        (_hR'_step : IsStep L R')
        (_hR'_err : Real.sqrt (avgR (fun z => vecSq (R z - R' z))) ≤ ζ)
        (S : G → G × G → Matrix (Fin r) (Fin r) ℂ)
        (_hS_u : ∀ h z, S h z ∈ Matrix.unitaryGroup (Fin r) ℂ)
        (_hS_step : ∀ h, IsStep L (S h))
        (_hS_err : Real.sqrt (avgR (fun h => avgR (fun z => frobSq (sigma h z - S h z)))) ≤ ζ)
        (A : G × G → Matrix (Fin r) (Fin r) ℂ)
        (hA_herm : ∀ z, (A z).IsHermitian)
        (_hA_bd : ∀ z, frobNorm (A z) ≤ 1)
        (_hA_cov : ∀ h z, A (Tshift h z) = sigma h z * A z * (sigma h z)ᴴ)
        (_hA_gap : avgR (fun z => if minGap (hA_herm z) ≤ γ then (1 : ℝ) else 0) < η)
        (A' : G × G → Matrix (Fin r) (Fin r) ℂ)
        (_hA'_herm : ∀ z, (A' z).IsHermitian)
        (_hA'_bd : ∀ z, frobNorm (A' z) ≤ 1)
        (_hA'_step : IsStep L_A A')
        (_hA'_err : Real.sqrt (avgR (fun z => frobSq (A z - A' z))) ≤ a₀),
        ∃ (E : G × G → Prop)
          (U : G × G → Matrix (Fin r) (Fin r) ℂ)
          (phi : Fin r → G × G → ℂ)
          (W : G → Matrix (Fin r) (Fin r) ℂ),
          (∀ h z, E (Tshift h z) ↔ E z) ∧
          avgR (fun z => if ¬E z then (1 : ℝ) else 0) < η ∧
          (∀ z, U z ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
          (∀ j z, ‖phi j z‖ = 1) ∧
          (∀ d, W d ∈ Matrix.unitaryGroup (Fin r) ℂ) ∧
          (∀ z, E z → Phi z = U z * Matrix.diagonal (fun j => phi j z) * W (z.1 - z.2)) ∧
          (∀ j : Fin r,
            let c_j : G × G → ℂ := fun z =>
              if E z then R z ⬝ᵥ (fun k => U z k j) else 0
            let rho_j : G → G × G → ℂ := fun h z => phi j z * star (phi j (Tshift h z))
            (∃ c' : G × G → ℂ, (∀ z, ‖c' z‖ ≤ 1) ∧ IsStep (L * L_A) c' ∧
              l2Norm (fun z => c_j z - c' z) ≤ e) ∧
            (∃ rho' : G → G × G → ℂ, (∀ h z, ‖rho' h z‖ ≤ 1) ∧
              (∀ h, IsStep (L * L_A * L_A) (rho' h)) ∧
              Real.sqrt (avgR (fun h => l2Sq (fun z => rho_j h z - rho' h z))) ≤ e)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let M_gap : ℕ := max 1 (Nat.ceil (40000 / e ^ 2))
  let M_piv : ℕ := max 1 (Nat.ceil (40000 * ((r * r : ℕ) : ℝ) / e ^ 2))
  have hM_gap_ge1 : 1 ≤ M_gap := le_max_left _ _
  have hM_piv_ge1 : 1 ≤ M_piv := le_max_left _ _
  have hM_gap_pos : (0 : ℝ) < (M_gap : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_piv_pos : (0 : ℝ) < (M_piv : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_gap_bound : (1 : ℝ) / (M_gap : ℝ) ≤ e ^ 2 / 40000 := by
    have hceil : 40000 / e ^ 2 ≤ (M_gap : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : 40000 ≤ (M_gap : ℝ) * e ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos he)).mp hceil; linarith only [this]
    rw [div_le_div_iff₀ hM_gap_pos (by norm_num)]
    linarith only [hmul]
  have hM_piv_bound : ((r * r : ℕ) : ℝ) / (M_piv : ℝ) ≤ e ^ 2 / 40000 := by
    have hceil : 40000 * ((r * r : ℕ) : ℝ) / e ^ 2 ≤ (M_piv : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : 40000 * ((r * r : ℕ) : ℝ) ≤ (M_piv : ℝ) * e ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos he)).mp hceil; linarith only [this]
    rw [div_le_div_iff₀ hM_piv_pos (by norm_num)]
    linarith only [hmul]
  let w_gap : ℝ := (γ - γ / 2) / (4 * (M_gap : ℝ))
  let w_piv : ℝ := (1 / (2 * (r : ℝ)) - 1 / (3 * (r : ℝ))) / (4 * (M_piv : ℝ))
  have hw_gap_pos : 0 < w_gap := div_pos (by linarith only [hγ]) (by positivity)
  have hw_piv_pos : 0 < w_piv := by
    have hdiff : 0 < 1 / (2 * (r : ℝ)) - 1 / (3 * (r : ℝ)) := by
      have hrew : 1 / (2 * (r : ℝ)) - 1 / (3 * (r : ℝ)) = 1 / (6 * (r : ℝ)) := by
        field_simp [hr_pos.ne']; ring
      rw [hrew]; positivity
    exact div_pos hdiff (by positivity)
  let d_star : ℝ := min (w_gap / 4) (min (γ * w_piv / 24) (e * γ / (2880 * (r : ℝ))))
  have hd_pos : 0 < d_star :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd_le_gap : 4 * d_star ≤ w_gap := by
    have h := min_le_left (w_gap / 4) (min (γ * w_piv / 24) (e * γ / (2880 * (r : ℝ))))
    linarith only [h]
  have hd_le_piv : 24 * d_star / γ ≤ w_piv := by
    have h : d_star ≤ γ * w_piv / 24 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_iff₀ hγ]; linarith only [h]
  have hd_le_vec : 144 * (r : ℝ) * d_star / γ ≤ e / 20 := by
    have h : d_star ≤ e * γ / (2880 * (r : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ hγ]
    have h2 : 2880 * (r : ℝ) * d_star ≤ e * γ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2880 * (r : ℝ))).mp h
      linarith only [this]
    linarith only [h2]
  have hd_le_one : d_star ≤ 1 := by
    have hM1 : (1 : ℝ) ≤ (M_gap : ℝ) := by exact_mod_cast hM_gap_ge1
    have hwg : w_gap ≤ 1 := by
      dsimp only [w_gap]; rw [div_le_one (by positivity)]; linarith only [hγ, hγ1, hM1]
    linarith only [hd_le_gap, hwg]
  let a₀ : ℝ := e * d_star / 200
  have ha₀_pos : 0 < a₀ := by positivity
  have ha₀_le_one : a₀ ≤ 1 := by dsimp only [a₀]; nlinarith only [he, he1, hd_pos, hd_le_one]
  refine ⟨a₀, ha₀_pos, ha₀_le_one, ?_⟩
  intro G _ _ _ _ η _hη _hη1 L L_A _hL _hLA ζ _hζ1 _hζ2
    sigma _hsigma_u _hsigma_coc _hsigma_zero Phi _hPhi_u _hPhi_cov
    R _hR_bd R' _hR'_bd _hR'_step _hR'_err S _hS_u _hS_step _hS_err
    A hA_herm _hA_bd _hA_cov _hA_gap A' _hA'_herm _hA'_bd _hA'_step _hA'_err

  obtain ⟨v_star, hv_star_lo, hv_star_hi, hv_star_mass⟩ :=
    exists_threshold_avgR_le (N := 1) (fun _ (z : G × G) => minGap (hA_herm z))
      (lo := γ / 2) (hi := γ) (by linarith only [hγ]) hM_gap_ge1
  have hv_star_bd : avgR (fun z : G × G => if |minGap (hA_herm z) - v_star| ≤ w_gap then (1 : ℝ) else 0) ≤
      e ^ 2 / 40000 := by
    simp only [Fin.sum_univ_one, Nat.cast_one] at hv_star_mass
    exact hv_star_mass.trans hM_gap_bound
  let E : G × G → Prop := fun z => v_star < minGap (hA_herm z)
  have hminGap_inv : ∀ h z, minGap (hA_herm (Tshift h z)) = minGap (hA_herm z) := by
    intro h z
    have hUAU : (sigma h z * A z * (sigma h z)ᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (hA_herm z).eq, Matrix.mul_assoc]
    calc minGap (hA_herm (Tshift h z))
        = minGap hUAU := minGap_congr (hA_herm (Tshift h z)) hUAU (_hA_cov h z)
      _ = minGap (hA_herm z) := minGap_conj_unitary (hA_herm z) (_hsigma_u h z)
  have hE_inv : ∀ h z, E (Tshift h z) ↔ E z := by
    intro h z; dsimp only [E]; rw [hminGap_inv h z]
  have hE_prob : avgR (fun z => if ¬E z then (1 : ℝ) else 0) < η := by
    have hle : avgR (fun z => if ¬E z then (1 : ℝ) else 0) ≤
        avgR (fun z => if minGap (hA_herm z) ≤ γ then (1 : ℝ) else 0) := by
      refine avgR_mono fun z => ?_
      by_cases hE : E z
      · rw [if_neg (not_not.mpr hE)]; split_ifs <;> norm_num
      · have hleγ : minGap (hA_herm z) ≤ γ := by
          have h1 : minGap (hA_herm z) ≤ v_star := not_lt.mp hE
          linarith only [h1, hv_star_hi]
        rw [if_pos hE, if_pos hleγ]
    exact lt_of_le_of_lt hle _hA_gap

  let A0 : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => if E z then A z else diagNat r
  have hA0_herm : ∀ z, (A0 z).IsHermitian := fun z => by
    dsimp only [A0]; split_ifs
    · exact hA_herm z
    · exact diagNat_isHermitian r
  let sigma0 : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z => if E z then sigma h z else 1
  let Phi0 : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => if E z then Phi z else 1
  have hsigma0_u : ∀ h z, sigma0 h z ∈ Matrix.unitaryGroup (Fin r) ℂ := fun h z => by
    dsimp only [sigma0]; split_ifs
    · exact _hsigma_u h z
    · exact Submonoid.one_mem _
  have hsigma0_coc : ∀ h k z, sigma0 (h + k) z = sigma0 h (Tshift k z) * sigma0 k z := by
    intro h k z
    dsimp only [sigma0]
    by_cases hEz : E z
    · simp only [if_pos hEz, if_pos ((hE_inv k z).mpr hEz), _hsigma_coc h k z]
    · simp only [if_neg hEz, if_neg (mt (hE_inv k z).mp hEz), Matrix.one_mul]
  have hPhi0_u : ∀ z, Phi0 z ∈ Matrix.unitaryGroup (Fin r) ℂ := fun z => by
    dsimp only [Phi0]; split_ifs
    · exact _hPhi_u z
    · exact Submonoid.one_mem _
  have hPhi0_cov : ∀ h z, Phi0 (Tshift h z) = sigma0 h z * Phi0 z := by
    intro h z
    dsimp only [Phi0, sigma0]
    by_cases hEz : E z
    · simp only [if_pos hEz, if_pos ((hE_inv h z).mpr hEz), _hPhi_cov h z]
    · simp only [if_neg hEz, if_neg (mt (hE_inv h z).mp hEz), Matrix.one_mul]
  have hA0_cov : ∀ h z, A0 (Tshift h z) = sigma0 h z * A0 z * (sigma0 h z)ᴴ := by
    intro h z
    dsimp only [A0, sigma0]
    by_cases hEz : E z
    · simp only [if_pos hEz, if_pos ((hE_inv h z).mpr hEz), _hA_cov h z]
    · simp only [if_neg hEz, if_neg (mt (hE_inv h z).mp hEz), Matrix.one_mul,
                 Matrix.conjTranspose_one, Matrix.mul_one]
  have hA0_gap : ∀ z, γ / 2 ≤ minGap (hA0_herm z) := by
    intro z
    by_cases hEz : E z
    · have hEq : A0 z = A z := if_pos hEz
      rw [minGap_congr (hA0_herm z) (hA_herm z) hEq]
      have hgt : v_star < minGap (hA_herm z) := hEz
      linarith only [hv_star_lo, hgt]
    · have hEq : A0 z = diagNat r := if_neg hEz
      rw [minGap_congr (hA0_herm z) (diagNat_isHermitian r) hEq]
      linarith only [one_le_minGap_diagNat r, hγ1]

  have hv_int_lt : 1 / (3 * (r : ℝ)) < 1 / (2 * (r : ℝ)) := by
    have hdiff : 1 / (2 * (r : ℝ)) - 1 / (3 * (r : ℝ)) = 1 / (6 * (r : ℝ)) := by
      field_simp [hr_pos.ne']; ring
    have hpos : (0 : ℝ) < 1 / (6 * (r : ℝ)) := by positivity
    linarith only [hdiff, hpos]
  let eIdx : Fin r × Fin r ≃ Fin (r * r) := finProdFinEquiv
  obtain ⟨v_p, hv_p_lo, hv_p_hi, hv_p_mass⟩ :=
    exists_threshold_avgR_le (N := r * r)
      (fun idx (z : G × G) => pivNorm (hA0_herm z) (eIdx.symm idx).1 (eIdx.symm idx).2)
      hv_int_lt hM_piv_ge1
  have hv_p_pos : 0 < v_p := lt_of_lt_of_le (by positivity) hv_p_lo
  have hv_p_bd : ∑ j : Fin r, ∑ i : Fin r,
      avgR (fun z : G × G => if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0) ≤
      e ^ 2 / 40000 := by
    have hrew : ∑ idx : Fin (r * r),
          avgR (fun z : G × G => if |pivNorm (hA0_herm z) (eIdx.symm idx).1 (eIdx.symm idx).2 - v_p| ≤
            w_piv then (1 : ℝ) else 0) =
        ∑ j : Fin r, ∑ i : Fin r,
          avgR (fun z : G × G => if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0) := by
      rw [Equiv.sum_comp eIdx.symm
        (fun p : Fin r × Fin r => avgR (fun z : G × G => if |pivNorm (hA0_herm z) p.1 p.2 - v_p| ≤
          w_piv then (1 : ℝ) else 0)), Fintype.sum_prod_type]
    rw [← hrew]
    exact hv_p_mass.trans hM_piv_bound
  let U : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => pivotMat hr (hA0_herm z) hv_p_hi
  let Ucol : Fin r → G × G → Fin r → ℂ := fun j z => pivotVec hr (hA0_herm z) hv_p_hi j
  have hU_unitary : ∀ z, U z ∈ Matrix.unitaryGroup (Fin r) ℂ := fun z =>
    pivotMat_unitary hr (hA0_herm z) hv_p_pos hv_p_hi
  have hUcol_norm : ∀ j z, vecNorm (Ucol j z) = 1 := fun j z =>
    pivotVec_vecNorm hr (hA0_herm z) hv_p_pos hv_p_hi j
  let s : Fin r → G → G × G → ℂ := fun j h z =>
    star (Ucol j (Tshift h z)) ⬝ᵥ (sigma0 h z).mulVec (Ucol j z)
  have hsigma0_Ucol : ∀ j h z, (sigma0 h z).mulVec (Ucol j z) = s j h z • Ucol j (Tshift h z) := by
    intro j h z
    have hgap_pos : 0 < minGap (hA0_herm z) := lt_of_lt_of_le (by linarith only [hγ]) (hA0_gap z)
    have hUAU : (sigma0 h z * A0 z * (sigma0 h z)ᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (hA0_herm z).eq, Matrix.mul_assoc]
    have hP_cov : ordProj (hA0_herm (Tshift h z)) j =
        sigma0 h z * ordProj (hA0_herm z) j * (sigma0 h z)ᴴ := by
      calc ordProj (hA0_herm (Tshift h z)) j
          = ordProj hUAU j := ordProj_congr (hA0_herm (Tshift h z)) hUAU (hA0_cov h z) j
        _ = sigma0 h z * ordProj (hA0_herm z) j * (sigma0 h z)ᴴ :=
            ordProj_conj_unitary (hA0_herm z) (hsigma0_u h z) hgap_pos j
    have hfix_z : (ordProj (hA0_herm z) j).mulVec (Ucol j z) = Ucol j z := by
      rw [ordProj_mulVec_eq_dot_pivotVec hr (hA0_herm z) hv_p_pos hv_p_hi j (Ucol j z),
          pivotVec_orthonormal hr (hA0_herm z) hv_p_pos hv_p_hi j j, if_pos rfl, one_smul]
    have hfix_T : (ordProj (hA0_herm (Tshift h z)) j).mulVec ((sigma0 h z).mulVec (Ucol j z)) =
        (sigma0 h z).mulVec (Ucol j z) := by
      have hU1 : (sigma0 h z)ᴴ * sigma0 h z = 1 := Matrix.mem_unitaryGroup_iff'.mp (hsigma0_u h z)
      have hmat : (sigma0 h z * ordProj (hA0_herm z) j * (sigma0 h z)ᴴ) * sigma0 h z =
          sigma0 h z * ordProj (hA0_herm z) j := by
        rw [Matrix.mul_assoc (sigma0 h z * ordProj (hA0_herm z) j), hU1, Matrix.mul_one]
      rw [hP_cov, Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, hfix_z]
    rw [← hfix_T, ordProj_mulVec_eq_dot_pivotVec hr (hA0_herm (Tshift h z)) hv_p_pos hv_p_hi j]
  have hs_norm : ∀ j h z, ‖s j h z‖ = 1 := by
    intro j h z
    have h1 := congrArg vecNorm (hsigma0_Ucol j h z)
    rw [vecNorm_unitary_mulVec (hsigma0_u h z), vecNorm_smul, hUcol_norm j z,
        hUcol_norm j (Tshift h z), mul_one] at h1
    exact h1.symm
  have hs_coc : ∀ j h k z, s j (h + k) z = s j h (Tshift k z) * s j k z := by
    intro j h k z
    have h1 : (sigma0 (h + k) z).mulVec (Ucol j z) =
        (s j h (Tshift k z) * s j k z) • Ucol j (Tshift (h + k) z) := by
      rw [hsigma0_coc h k z, ← Matrix.mulVec_mulVec, hsigma0_Ucol j k z, Matrix.mulVec_smul,
          hsigma0_Ucol j h (Tshift k z), smul_smul, Tshift_add, mul_comm]
    calc s j (h + k) z
        = star (Ucol j (Tshift (h + k) z)) ⬝ᵥ (sigma0 (h + k) z).mulVec (Ucol j z) := rfl
      _ = star (Ucol j (Tshift (h + k) z)) ⬝ᵥ
            ((s j h (Tshift k z) * s j k z) • Ucol j (Tshift (h + k) z)) := by rw [h1]
      _ = (s j h (Tshift k z) * s j k z) *
            (star (Ucol j (Tshift (h + k) z)) ⬝ᵥ Ucol j (Tshift (h + k) z)) := by
          rw [dotProduct_smul, smul_eq_mul]
      _ = s j h (Tshift k z) * s j k z := by
          rw [pivotVec_orthonormal hr (hA0_herm (Tshift (h + k) z)) hv_p_pos hv_p_hi j j,
              if_pos rfl, mul_one]
  have hU_diag : ∀ h z, (U (Tshift h z))ᴴ * sigma0 h z * U z =
      Matrix.diagonal (fun j => s j h z) := by
    intro h z
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol : ∑ k : Fin r, (U (Tshift h z))ᴴ i k * (sigma0 h z * U z) k j =
        star (Ucol i (Tshift h z)) ⬝ᵥ (sigma0 h z).mulVec (Ucol j z) := rfl
    rw [hcol, hsigma0_Ucol j h z, dotProduct_smul, smul_eq_mul,
        pivotVec_orthonormal hr (hA0_herm (Tshift h z)) hv_p_pos hv_p_hi i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let V : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => (U z)ᴴ * Phi0 z
  let W : G → Matrix (Fin r) (Fin r) ℂ := fun d => V (d, 0)
  let phi : Fin r → G × G → ℂ := fun j z => s j z.2 (z.1 - z.2, 0)
  have hphi_norm : ∀ j z, ‖phi j z‖ = 1 := fun j z => hs_norm j z.2 (z.1 - z.2, 0)
  have hW_unitary : ∀ d, W d ∈ Matrix.unitaryGroup (Fin r) ℂ := fun d =>
    Submonoid.mul_mem _ (unitary_conjTranspose_mem (hU_unitary (d, 0))) (hPhi0_u (d, 0))
  have hV_cov : ∀ h z, V (Tshift h z) = Matrix.diagonal (fun j => s j h z) * V z := by
    intro h z
    have hU2 : U z * (U z)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU_unitary z)
    dsimp only [V]
    calc (U (Tshift h z))ᴴ * Phi0 (Tshift h z)
        = (U (Tshift h z))ᴴ * (sigma0 h z * Phi0 z) := by rw [hPhi0_cov h z]
      _ = ((U (Tshift h z))ᴴ * sigma0 h z * (U z * (U z)ᴴ)) * Phi0 z := by
          rw [hU2, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((U (Tshift h z))ᴴ * sigma0 h z * U z) * ((U z)ᴴ * Phi0 z) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => s j h z) * ((U z)ᴴ * Phi0 z) := by rw [hU_diag h z]
  have hPhi_fac : ∀ z, E z → Phi z = U z * Matrix.diagonal (fun j => phi j z) * W (z.1 - z.2) := by
    intro z hEz
    have hTz : Tshift z.2 (z.1 - z.2, 0) = z := by ext <;> simp [Tshift]
    have hV_eq : V z = Matrix.diagonal (fun j => phi j z) * W (z.1 - z.2) := by
      have h := hV_cov z.2 (z.1 - z.2, 0)
      rw [hTz] at h
      exact h
    have hU2 : U z * (U z)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hU_unitary z)
    calc Phi z = Phi0 z := (if_pos hEz).symm
      _ = (U z * (U z)ᴴ) * Phi0 z := by rw [hU2, Matrix.one_mul]
      _ = U z * V z := by rw [Matrix.mul_assoc]
      _ = U z * Matrix.diagonal (fun j => phi j z) * W (z.1 - z.2) := by
          rw [hV_eq, Matrix.mul_assoc]
  have hrho_eq : ∀ j h z, phi j z * star (phi j (Tshift h z)) = star (s j h z) := by
    intro j h z
    have hTz : Tshift z.2 (z.1 - z.2, 0) = z := by ext <;> simp [Tshift]
    have hphi_T : phi j (Tshift h z) = s j h z * phi j z := by
      dsimp only [phi]
      rw [Tshift_diff h z]
      change s j (z.2 + h) (z.1 - z.2, 0) = s j h z * s j z.2 (z.1 - z.2, 0)
      rw [add_comm z.2 h, hs_coc j h z.2 (z.1 - z.2, 0), hTz]
    have hmul1 : phi j z * star (phi j z) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hphi_norm j z,
          one_pow, Complex.ofReal_one]
    rw [hphi_T, star_mul']
    calc phi j z * (star (s j h z) * star (phi j z))
        = (phi j z * star (phi j z)) * star (s j h z) := by ring
      _ = star (s j h z) := by rw [hmul1, one_mul]

  let Good : G × G → Prop := fun z =>
    frobNorm (A z - A' z) < d_star ∧
    w_gap < |minGap (hA_herm z) - v_star| ∧
    ∀ j i : Fin r, w_piv < |pivNorm (hA0_herm z) j i - v_p|
  have hA'_sq : avgR (fun z => frobSq (A z - A' z)) ≤ a₀ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) _hA'_err 2
    rwa [Real.sq_sqrt (avgR_nonneg fun z => frobSq_nonneg _)] at h
  have hmarkov_A : avgR (fun z => if d_star ^ 2 ≤ frobSq (A z - A' z) then (1 : ℝ) else 0) ≤
      e ^ 2 / 40000 := by
    have hm := markov_avgR (fun z => frobSq_nonneg (A z - A' z)) (sq_pos_of_pos hd_pos)
    calc avgR (fun z => if d_star ^ 2 ≤ frobSq (A z - A' z) then (1 : ℝ) else 0)
        ≤ avgR (fun z => frobSq (A z - A' z)) / d_star ^ 2 := hm
      _ ≤ a₀ ^ 2 / d_star ^ 2 := div_le_div_of_nonneg_right hA'_sq (sq_nonneg _)
      _ = e ^ 2 / 40000 := by dsimp only [a₀]; field_simp [hd_pos.ne']; ring
  have hbad_prob : avgR (fun z => if ¬Good z then (1 : ℝ) else 0) ≤ (e / 100) ^ 2 := by
    have hpt : ∀ z : G × G,
        (if ¬Good z then (1 : ℝ) else 0) ≤
        (if d_star ^ 2 ≤ frobSq (A z - A' z) then (1 : ℝ) else 0) +
        (if |minGap (hA_herm z) - v_star| ≤ w_gap then (1 : ℝ) else 0) +
        ∑ j : Fin r, ∑ i : Fin r,
          (if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0) := by
      intro z
      have hnn1 : 0 ≤ (if d_star ^ 2 ≤ frobSq (A z - A' z) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hnn2 : 0 ≤ (if |minGap (hA_herm z) - v_star| ≤ w_gap then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hnn3 : 0 ≤ ∑ j : Fin r, ∑ i : Fin r,
          (if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      by_cases hg : Good z
      · rw [if_neg (not_not.mpr hg)]; linarith only [hnn1, hnn2, hnn3]
      · rw [if_pos hg]
        dsimp only [Good] at hg
        push Not at hg
        by_cases h1 : d_star ≤ frobNorm (A z - A' z)
        · have h1sq : d_star ^ 2 ≤ frobSq (A z - A' z) := by
            have := pow_le_pow_left₀ hd_pos.le h1 2
            rwa [frobNorm_sq] at this
          rw [if_pos h1sq]; linarith only [hnn2, hnn3]
        · push Not at h1
          have h23 := hg h1
          by_cases h2 : |minGap (hA_herm z) - v_star| ≤ w_gap
          · rw [if_pos h2]; linarith only [hnn1, hnn3]
          · push Not at h2
            obtain ⟨j₀, i₀, h3⟩ := h23 h2
            have h3_le : (1 : ℝ) ≤ ∑ j : Fin r, ∑ i : Fin r,
                (if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0) := by
              calc (1 : ℝ)
                  = (if |pivNorm (hA0_herm z) j₀ i₀ - v_p| ≤ w_piv then (1 : ℝ) else 0) :=
                      (if_pos h3).symm
                _ ≤ ∑ i : Fin r, (if |pivNorm (hA0_herm z) j₀ i - v_p| ≤ w_piv then (1 : ℝ) else 0) :=
                      Finset.single_le_sum
                        (f := fun i : Fin r => if |pivNorm (hA0_herm z) j₀ i - v_p| ≤ w_piv then (1 : ℝ) else 0)
                        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
                _ ≤ ∑ j : Fin r, ∑ i : Fin r,
                      (if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0) :=
                      Finset.single_le_sum
                        (f := fun j : Fin r => ∑ i : Fin r,
                          if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0)
                        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
                        (Finset.mem_univ j₀)
            linarith only [hnn1, hnn2, h3_le]
    calc avgR (fun z => if ¬Good z then (1 : ℝ) else 0)
        ≤ avgR (fun z =>
            (if d_star ^ 2 ≤ frobSq (A z - A' z) then (1 : ℝ) else 0) +
            (if |minGap (hA_herm z) - v_star| ≤ w_gap then (1 : ℝ) else 0) +
            ∑ j : Fin r, ∑ i : Fin r,
              (if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0)) := avgR_mono hpt
      _ = avgR (fun z => if d_star ^ 2 ≤ frobSq (A z - A' z) then (1 : ℝ) else 0) +
          avgR (fun z => if |minGap (hA_herm z) - v_star| ≤ w_gap then (1 : ℝ) else 0) +
          ∑ j : Fin r, ∑ i : Fin r,
            avgR (fun z => if |pivNorm (hA0_herm z) j i - v_p| ≤ w_piv then (1 : ℝ) else 0) := by
          rw [avgR_add, avgR_add, avgR_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => avgR_sum _
      _ ≤ e ^ 2 / 40000 + e ^ 2 / 40000 + e ^ 2 / 40000 := by
          linarith only [hmarkov_A, hv_star_bd, hv_p_bd]
      _ ≤ (e / 100) ^ 2 := by nlinarith only [he]

  obtain ⟨pA, pB, tblA, htblA⟩ := _hA'_step
  let HasGood : Fin L_A → Fin L_A → Prop := fun ia ib =>
    ∃ z : G × G, pA z.1 = ia ∧ pB z.2 = ib ∧ Good z
  let eCell : Fin L_A → Fin L_A → Bool := fun ia ib =>
    if h : HasGood ia ib then decide (E (Classical.choose h)) else false
  let UCell : Fin L_A → Fin L_A → Matrix (Fin r) (Fin r) ℂ := fun ia ib =>
    if h : HasGood ia ib then U (Classical.choose h) else 1
  let e' : G × G → Bool := fun z => eCell (pA z.1) (pB z.2)
  let U' : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => UCell (pA z.1) (pB z.2)
  let U'col : Fin r → G × G → Fin r → ℂ := fun j z => fun k => U' z k j
  have hEU'_step : IsStep L_A (fun z : G × G => (e' z, U' z)) :=
    ⟨pA, pB, fun ia ib => (eCell ia ib, UCell ia ib), fun _ _ => rfl⟩
  have hU'_step : IsStep L_A U' := ⟨pA, pB, UCell, fun _ _ => rfl⟩
  have hU'_unitary : ∀ z, U' z ∈ Matrix.unitaryGroup (Fin r) ℂ := fun z => by
    dsimp only [U', UCell]; split_ifs with h
    · exact hU_unitary (Classical.choose h)
    · exact Submonoid.one_mem _
  have hU'col_norm : ∀ j z, vecNorm (U'col j z) = 1 := by
    intro j z
    have hU1 : (U' z)ᴴ * U' z = 1 := Matrix.mem_unitaryGroup_iff'.mp (hU'_unitary z)
    have hjj := congr_fun (congr_fun hU1 j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hjj
    have hsq : vecSq (U'col j z) = 1 := by
      rw [vecSq_eq_dotProduct]
      change (∑ k : Fin r, star (U' z k j) * U' z k j).re = 1
      rw [hjj, Complex.one_re]
    unfold vecNorm; rw [hsq, Real.sqrt_one]
  have hGood_approx : ∀ z : G × G, Good z →
      (E z ↔ e' z = true) ∧ ∀ j : Fin r, vecNorm (Ucol j z - U'col j z) ≤ e / 20 := by
    intro z hgz
    have hhas : HasGood (pA z.1) (pB z.2) := ⟨z, rfl, rfl, hgz⟩
    let z0 := Classical.choose hhas
    have hz0 : pA z0.1 = pA z.1 ∧ pB z0.2 = pB z.2 ∧ Good z0 := Classical.choose_spec hhas
    have hA'eq : A' z = A' z0 := by
      rw [htblA z.1 z.2, htblA z0.1 z0.2, hz0.1, hz0.2.1]
    have hd2 : frobNorm (A z0 - A' z) < d_star := by rw [hA'eq]; exact hz0.2.2.1
    have hstab := eigen_cell_stable hr hγ he hw_gap_pos hw_piv_pos hv_star_lo hv_p_lo hv_p_hi
      hd_le_gap hd_le_piv hd_le_vec (hA_herm z) (hA_herm z0) hgz.1 hd2 hgz.2.1 hz0.2.2.2.1
      (hA0_herm z) (hA0_herm z0) rfl rfl hgz.2.2 hz0.2.2.2.2
    have he'_eq : e' z = decide (E z0) := by dsimp only [e', eCell]; exact dif_pos hhas
    have hU'_eq : U' z = U z0 := by dsimp only [U', UCell]; exact dif_pos hhas
    constructor
    · rw [he'_eq, decide_eq_true_iff]; exact hstab.1
    · intro j
      have hcol_eq : U'col j z = Ucol j z0 := by
        ext k; dsimp only [U'col]; rw [hU'_eq]; rfl
      rw [hcol_eq]
      exact hstab.2 j
  have hUcol_l2 : ∀ j : Fin r, Real.sqrt (avgR (fun z => vecSq (Ucol j z - U'col j z))) ≤ e / 10 := by
    intro j
    have hsq_le : avgR (fun z => vecSq (Ucol j z - U'col j z)) ≤ (e / 10) ^ 2 := by
      have hpt : ∀ z : G × G,
          vecSq (Ucol j z - U'col j z) ≤ (e / 20) ^ 2 + 4 * (if ¬Good z then (1 : ℝ) else 0) := by
        intro z
        by_cases hgz : Good z
        · rw [if_neg (not_not.mpr hgz), mul_zero, add_zero, ← vecNorm_sq]
          exact pow_le_pow_left₀ (vecNorm_nonneg _) ((hGood_approx z hgz).2 j) 2
        · rw [if_pos hgz, mul_one, ← vecNorm_sq]
          have h2 : vecNorm (Ucol j z - U'col j z) ≤ 2 := by
            calc vecNorm (Ucol j z - U'col j z)
                ≤ vecNorm (Ucol j z) + vecNorm (U'col j z) := vecNorm_sub_le _ _
              _ = 1 + 1 := by rw [hUcol_norm j z, hU'col_norm j z]
              _ = 2 := by norm_num
          have h4 : (vecNorm (Ucol j z - U'col j z)) ^ 2 ≤ 4 := by
            have := pow_le_pow_left₀ (vecNorm_nonneg _) h2 2; linarith only [this]
          nlinarith only [h4, sq_nonneg (e / 20)]
      calc avgR (fun z => vecSq (Ucol j z - U'col j z))
          ≤ avgR (fun z => (e / 20) ^ 2 + 4 * (if ¬Good z then (1 : ℝ) else 0)) := avgR_mono hpt
        _ = (e / 20) ^ 2 + 4 * avgR (fun z => if ¬Good z then (1 : ℝ) else 0) := by
            rw [avgR_add, avgR_const, avgR_mul_left]
        _ ≤ (e / 20) ^ 2 + 4 * (e / 100) ^ 2 := by linarith only [hbad_prob]
        _ ≤ (e / 10) ^ 2 := by nlinarith only [he]
    calc Real.sqrt (avgR (fun z => vecSq (Ucol j z - U'col j z)))
        ≤ Real.sqrt ((e / 10) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = e / 10 := Real.sqrt_sq (by linarith only [he])

  refine ⟨E, U, phi, W, hE_inv, hE_prob, hU_unitary, hphi_norm, hW_unitary, hPhi_fac, ?_⟩
  intro j
  refine ⟨eigen_approx_c he _hζ1 E Good e' R R' _hR_bd _hR'_bd _hR'_step _hR'_err U U'
            hEU'_step j (hUcol_norm j) (hU'col_norm j) (by convert hbad_prob)
            (fun z hz => (hGood_approx z hz).1) (hUcol_l2 j),
          eigen_approx_rho he _hζ1 E Good e' sigma S _hsigma_u _hS_u _hS_step _hS_err U U'
            hEU'_step hU'_step j (hUcol_norm j) (hU'col_norm j) (by convert hbad_prob)
            (fun z hz => (hGood_approx z hz).1) (hUcol_l2 j)
            (fun h z => phi j z * star (phi j (Tshift h z)))
            (fun h z => hrho_eq j h z)⟩

end M7_Eigen


end OMA.Green55Proof

theorem OMA.solution : OMA.R_Green55_green_55_R1_H2_R1.H3 := by
  classical
  intro r hr2 γ hγ hγ1 e he he1
  obtain ⟨a₀, ha₀, ha₀1, hbody⟩ := OMA.Green55Proof.eigen_scalarization r hr2 γ hγ hγ1 e he he1
  refine ⟨a₀, ha₀, ha₀1, ?_⟩
  intro p _hp n η hη hη1 L LA hL hLA ζ hζ_nn hζ_e h16ζ
  dsimp only
  intro σ S R R' A A' hA hσ_u hσ_coc hσ_zero hR hR' hR'_st hR'_err
    hS_u hS_st hS_err hA_bd hA_cov hA_gap hA'_h hA'_bd hA'_st hA'_err
  let Φ : 𝔽 p n × 𝔽 p n → Matrix (Fin r) (Fin r) ℂ := fun z => σ z.2 (z.1 - z.2, 0)
  have hΦ_u : ∀ z, Φ z ∈ Matrix.unitaryGroup (Fin r) ℂ := fun z => hσ_u z.2 (z.1 - z.2, 0)
  have hΦ_cov : ∀ h z, Φ (OMA.Green55Proof.Tshift h z) = σ h z * Φ z := fun h z => by
    dsimp only [Φ, OMA.Green55Proof.Tshift]
    have h1 : (z.1 + h) - (z.2 + h) = z.1 - z.2 := add_sub_add_right_eq_sub _ _ _
    have h2 : ((z.1 - z.2) + z.2, (0 : 𝔽 p n) + z.2) = z := by ext <;> simp
    rw [h1, add_comm z.2 h, hσ_coc h z.2 (z.1 - z.2, 0), h2]
  have hA_gap' : OMA.Green55Proof.avgR (fun z =>
      if OMA.Green55Proof.minGap (hA z) ≤ γ then (1 : ℝ) else 0) < η := by
    rw [OMA.Green55Proof.avgR_F_prod_eq]
    have hiff : ∀ z, (if OMA.Green55Proof.minGap (hA z) ≤ γ then (1 : ℝ) else 0) =
        if ∃ i j, i ≠ j ∧ |(hA z).eigenvalues i - (hA z).eigenvalues j| ≤ γ then (1 : ℝ) else 0 := fun z => by
      simp [OMA.Green55Proof.minGap_le_iff_exists_eig_diff hr2 (hA z) γ]
    simpa only [hiff] using hA_gap
  obtain ⟨E, Q, φ, W, hE_inv, hE_mass, hQ_u, hφ_norm, hW_u, hΦ_fac, hscal⟩ :=
    hbody (G := 𝔽 p n) η hη hη1 L LA hL hLA ζ hζ_e h16ζ
      σ hσ_u hσ_coc hσ_zero Φ hΦ_u hΦ_cov
      R (fun z => Real.sqrt_le_one.mpr (hR z))
      R' (fun z => Real.sqrt_le_one.mpr (hR' z))
      (OMA.Green55Proof.isStep_of_fin hR'_st)
      (by rw [OMA.Green55Proof.avgR_F_prod_eq]
          exact (Real.sqrt_le_sqrt hR'_err).trans (by rw [Real.sqrt_sq hζ_nn]))
      S hS_u (fun h => OMA.Green55Proof.isStep_of_fin (hS_st h))
      (by rw [OMA.Green55Proof.avgR_F_eq]; simp_rw [OMA.Green55Proof.avgR_F_prod_eq]
          exact (Real.sqrt_le_sqrt hS_err).trans (by rw [Real.sqrt_sq hζ_nn]))
      A hA (fun z => Real.sqrt_le_one.mpr (hA_bd z)) hA_cov hA_gap'
      A' hA'_h (fun z => Real.sqrt_le_one.mpr (hA'_bd z))
      (OMA.Green55Proof.isStep_of_fin hA'_st)
      (by rw [OMA.Green55Proof.avgR_F_prod_eq]
          exact (Real.sqrt_le_sqrt hA'_err).trans (by rw [Real.sqrt_sq ha₀.le]))
  refine ⟨E, Q, φ, W, hE_inv, ?_, hQ_u, hφ_norm, hW_u, hΦ_fac, ?_⟩
  · rw [← OMA.Green55Proof.avgR_F_prod_eq]; exact hE_mass
  · intro j
    obtain ⟨⟨c', hc'_bd, hc'_st, hc'_err⟩, ⟨ρ', hρ'_bd, hρ'_st, hρ'_err⟩⟩ := hscal j
    refine ⟨⟨c', hc'_bd, OMA.Green55Proof.isStep_to_fin hc'_st, ?_⟩,
      ⟨ρ', hρ'_bd, fun h => OMA.Green55Proof.isStep_to_fin (hρ'_st h), ?_⟩⟩
    · change ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, ‖(if E z then R z ⬝ᵥ (fun k => Q z k j) else 0) - c' z‖ ^ 2 ≤ e ^ 2
      rw [← OMA.Green55Proof.avgR_F_prod_eq]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc'_err 2
      rw [Real.sq_sqrt (OMA.Green55Proof.l2Sq_nonneg _)] at hsq
      exact hsq
    · change (p ^ n : ℝ)⁻¹ * ∑ h, ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z,
        ‖φ j z * star (φ j (z.1 + h, z.2 + h)) - ρ' h z‖ ^ 2 ≤ e ^ 2
      simp_rw [← OMA.Green55Proof.avgR_F_prod_eq]
      rw [← OMA.Green55Proof.avgR_F_eq]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hρ'_err 2
      rw [Real.sq_sqrt (OMA.Green55Proof.avgR_nonneg fun _ => OMA.Green55Proof.l2Sq_nonneg _)] at hsq
      exact hsq
