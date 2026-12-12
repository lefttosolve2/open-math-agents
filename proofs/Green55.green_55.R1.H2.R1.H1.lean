import OMAReductions.R_Green55_green_55_R1_H2_R1
import Mathlib

-- Proof of Green55.green_55.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `Green55.green_55.R1.H2.R1.H1` (Diagonal Bundle Coordinates & Nondegeneracy)

Constructs the bounded-rank diagonal unitary cocycle `σ`, covariant section `u`, dual coordinates
`l`, prescribed-accuracy step approximants `(l', S)`, and fourth-power nondegeneracy bound.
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

end M2_MatrixAux

section M0_Interfaces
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

section M5_Bundle

section KernelDefs

variable {G : Type*} [AddCommGroup G]

def rhoFn (f : G × G → ℂ) (t : G) (z : G × G) : ℂ :=
  f z * star (f (Tshift t z))

def xiFn (f : G × G → ℂ) (z : G × G) (i : G) (p : G × G) : ℂ :=
  star (f (p.1 + i, z.2 + i)) * star (f (z.1 + i, p.2 + i)) * f (p.1 + i, p.2 + i)

noncomputable def Smat (h : G) : Matrix G G ℂ :=
  fun i j => if j = i + h then 1 else 0

lemma norm_rhoFn_le_one {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (t : G) (z : G × G) :
    ‖rhoFn f t z‖ ≤ 1 := by
  unfold rhoFn
  rw [norm_mul, norm_star]
  exact mul_le_one₀ (hf z) (norm_nonneg _) (hf (Tshift t z))

lemma norm_xiFn_le_one {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) (i : G) (p : G × G) :
    ‖xiFn f z i p‖ ≤ 1 := by
  unfold xiFn
  rw [norm_mul, norm_mul, norm_star, norm_star]
  exact mul_le_one₀ (mul_le_one₀ (hf _) (norm_nonneg _) (hf _)) (norm_nonneg _) (hf _)

lemma Smat_zero [DecidableEq G] : (Smat (0 : G)) = 1 := by
  ext i j; simp [Smat, Matrix.one_apply, eq_comm]

lemma Smat_conjTranspose (h : G) : (Smat h)ᴴ = Smat (-h) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Smat]
  by_cases hij : i = j + h
  · have hji : j = i + -h := by rw [hij]; abel
    rw [if_pos hij, if_pos hji, star_one]
  · have hji : j ≠ i + -h := fun h' => hij (by rw [h']; abel)
    rw [if_neg hij, if_neg hji, star_zero]

end KernelDefs

section KernelAndShift

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def wFn (f : G × G → ℂ) (t : G) (z : G × G) : ℂ :=
  avg (fun p : G × G => rhoFn f t (p.1, z.2) * rhoFn f t (z.1, p.2) * star (rhoFn f t p))

noncomputable def xiCol (f : G × G → ℂ) (z : G × G) (i : G) : G × G → ℂ :=
  fun p => Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * xiFn f z i p

noncomputable def xiMat (f : G × G → ℂ) (z : G × G) : Matrix (G × G) G ℂ :=
  fun p i => Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * xiCol f z i p

noncomputable def Kmat (f : G × G → ℂ) (z : G × G) : Matrix G G ℂ :=
  (xiMat f z)ᴴ * xiMat f z

noncomputable def KopMat (f : G × G → ℂ) (z : G × G) : Matrix (G × G) (G × G) ℂ :=
  xiMat f z * (xiMat f z)ᴴ

noncomputable def vVec (f : G × G → ℂ) (z : G × G) : G → ℂ :=
  fun i => Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * f (Tshift i z)

lemma norm_wFn_le_one [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (t : G) (z : G × G) :
    ‖wFn f t z‖ ≤ 1 := by
  unfold wFn
  calc ‖avg (fun p : G × G => rhoFn f t (p.1, z.2) * rhoFn f t (z.1, p.2) * star (rhoFn f t p))‖
      ≤ avgR (fun p : G × G => ‖rhoFn f t (p.1, z.2) * rhoFn f t (z.1, p.2) * star (rhoFn f t p)‖) :=
        norm_avg_le _
    _ ≤ 1 := avgR_le_const fun p => by
        rw [norm_mul, norm_mul, norm_star]
        exact mul_le_one₀
          (mul_le_one₀ (norm_rhoFn_le_one hf t _) (norm_nonneg _) (norm_rhoFn_le_one hf t _))
          (norm_nonneg _) (norm_rhoFn_le_one hf t _)

lemma vecSq_xiCol_le_one [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) (i : G) :
    vecSq (xiCol f z i) ≤ 1 := by
  unfold vecSq xiCol
  have hcard : (Fintype.card (G × G) : ℝ) = (Fintype.card G : ℝ) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, sq]
  have hrew : ∑ p : G × G, ‖Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * xiFn f z i p‖ ^ 2 =
      avgR (fun p : G × G => ‖xiFn f z i p‖ ^ 2) := by
    unfold avgR
    rw [hcard, ← inv_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
  rw [hrew]
  exact avgR_le_const fun p => by nlinarith [norm_xiFn_le_one hf z i p, norm_nonneg (xiFn f z i p)]

lemma vecNorm_xiCol_le_one [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) (i : G) :
    vecNorm (xiCol f z i) ≤ 1 := by
  unfold vecNorm
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (vecSq_xiCol_le_one hf z i)

lemma xiCol_dotProduct_eq_wFn (f : G × G → ℂ) (z : G × G) (i j : G) :
    star (xiCol f z i) ⬝ᵥ xiCol f z j = wFn f (j - i) (Tshift i z) := by
  have h1 : star (xiCol f z i) ⬝ᵥ xiCol f z j =
      avg (fun p : G × G => star (xiFn f z i p) * xiFn f z j p) := by
    simp only [dotProduct, Pi.star_apply, xiCol]
    unfold avg
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h1]
  unfold wFn
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 - i, p.2 - i)
      invFun := fun p => (p.1 + i, p.2 + i)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [← avg_equiv e (fun p => star (xiFn f z i p) * xiFn f z j p)]
  congr 1; ext p
  unfold xiFn rhoFn Tshift
  have h1' : ∀ x : G, x - i + i = x := fun x => sub_add_cancel x i
  have h2' : ∀ x : G, x - i + j = x + (j - i) := fun x => by abel
  have h3' : ∀ x : G, x + j = x + i + (j - i) := fun x => by abel
  simp only [e, Equiv.coe_fn_mk, star_mul', star_star, h1', h2', h3']
  ring

lemma Kmat_apply (f : G × G → ℂ) (z : G × G) (i j : G) :
    Kmat f z i j = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * wFn f (j - i) (Tshift i z) := by
  rw [Kmat, Matrix.mul_apply]
  have h1 : ∑ p : G × G, (xiMat f z)ᴴ i p * xiMat f z p j =
      Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * (star (xiCol f z i) ⬝ᵥ xiCol f z j) := by
    simp only [Matrix.conjTranspose_apply, xiMat, star_mul', Complex.star_def, Complex.conj_ofReal,
               dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsq : Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
        Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) =
        Complex.ofReal ((Fintype.card G : ℝ)⁻¹) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * (starRingEnd ℂ) (xiCol f z i p) *
            (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * xiCol f z j p)
        = (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
            Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹))) *
            ((starRingEnd ℂ) (xiCol f z i p) * xiCol f z j p) := by ring
      _ = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * ((starRingEnd ℂ) (xiCol f z i p) * xiCol f z j p) := by
            rw [hsq]
  rw [h1, xiCol_dotProduct_eq_wFn]

lemma Kmat_posSemidef (f : G × G → ℂ) (z : G × G) : (Kmat f z).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (xiMat f z)

lemma KopMat_posSemidef [DecidableEq G] (f : G × G → ℂ) (z : G × G) : (KopMat f z).PosSemidef :=
  posSemidef_mul_conjTranspose_self (xiMat f z)

lemma KopMat_apply (f : G × G → ℂ) (z : G × G) (p q : G × G) :
    KopMat f z p q = avg (fun i : G => xiCol f z i p * star (xiCol f z i q)) := by
  rw [KopMat, Matrix.mul_apply]
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.conjTranspose_apply, xiMat, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
      Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) =
      Complex.ofReal ((Fintype.card G : ℝ)⁻¹) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * xiCol f z i p *
          (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * (starRingEnd ℂ) (xiCol f z i q))
      = (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
          Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹))) *
          (xiCol f z i p * (starRingEnd ℂ) (xiCol f z i q)) := by ring
    _ = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * (xiCol f z i p * (starRingEnd ℂ) (xiCol f z i q)) := by
          rw [hsq]

lemma Kmat_diag_re_le [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) (i : G) :
    (Kmat f z i i).re ≤ (Fintype.card G : ℝ)⁻¹ := by
  rw [Kmat_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hw : (wFn f (i - i) (Tshift i z)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_wFn_le_one hf _ _)
  have hnn : (0 : ℝ) ≤ (Fintype.card G : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  nlinarith

lemma Kmat_trace_re_le_one [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    (Kmat f z).trace.re ≤ 1 := by
  rw [Matrix.trace, Complex.re_sum]
  calc ∑ i : G, (Kmat f z i i).re
      ≤ ∑ _i : G, (Fintype.card G : ℝ)⁻¹ := Finset.sum_le_sum fun i _ => Kmat_diag_re_le hf z i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_inv_cancel₀ (card_pos_real (α := G)).ne']

lemma Kmat_eigenvalues_le_one [DecidableEq G] [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (z : G × G) (i : G) :
    (Kmat_posSemidef f z).isHermitian.eigenvalues i ≤ 1 := by
  have htr : (Kmat f z).trace.re = ∑ j : G, (Kmat_posSemidef f z).isHermitian.eigenvalues j := by
    have h := hermMap_trace_re id (Kmat_posSemidef f z).isHermitian
    simpa [hermMap_id] using h
  calc (Kmat_posSemidef f z).isHermitian.eigenvalues i
      ≤ ∑ j : G, (Kmat_posSemidef f z).isHermitian.eigenvalues j :=
        Finset.single_le_sum (fun j _ => (Kmat_posSemidef f z).eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = (Kmat f z).trace.re := htr.symm
    _ ≤ 1 := Kmat_trace_re_le_one hf z

lemma Smat_mulVec (h : G) (v : G → ℂ) (i : G) :
    (Smat h).mulVec v i = v (i + h) := by
  simp [Matrix.mulVec, dotProduct, Smat]

lemma Smat_add (h k : G) : Smat (h + k) = Smat h * Smat k := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Smat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hj : j = i + (h + k)
  · rw [if_pos hj, if_pos (by rw [hj]; abel)]
  · rw [if_neg hj, if_neg (fun h' => hj (by rw [h']; abel))]

lemma Smat_unitary [DecidableEq G] (h : G) : Smat h ∈ Matrix.unitaryGroup G ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Smat h * (Smat h)ᴴ = 1
  rw [Smat_conjTranspose, ← Smat_add, add_neg_cancel, Smat_zero]

lemma Smat_conj_apply (A : Matrix G G ℂ) (h i j : G) :
    (Smat h * A * (Smat h)ᴴ) i j = A (i + h) (j + h) := by
  rw [Smat_conjTranspose, Matrix.mul_apply]
  rw [Finset.sum_eq_single (j + h)]
  · rw [Matrix.mul_apply]
    have h2 : Smat (-h) (j + h) j = 1 := by simp [Smat]
    rw [h2, mul_one]
    simp only [Smat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro k _ hk
    have hne : j ≠ k + -h := fun h' => hk (by rw [h']; abel)
    simp [Smat, hne]
  · intro hj; exact absurd (Finset.mem_univ _) hj

lemma Kmat_Tshift (f : G × G → ℂ) (h : G) (z : G × G) :
    Kmat f (Tshift h z) = Smat h * Kmat f z * (Smat h)ᴴ := by
  ext i j
  rw [Smat_conj_apply, Kmat_apply, Kmat_apply]
  have h1 : (j + h) - (i + h) = j - i := add_sub_add_right_eq_sub j i h
  have h2 : Tshift (i + h) z = Tshift i (Tshift h z) := by rw [Tshift_add]
  rw [h1, h2]

lemma vVec_vecSq_le_one [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (z : G × G) :
    vecSq (vVec f z) ≤ 1 := by
  unfold vecSq vVec
  have hrew : ∑ i : G, ‖Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * f (Tshift i z)‖ ^ 2 =
      avgR (fun i : G => ‖f (Tshift i z)‖ ^ 2) := by
    unfold avgR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
  rw [hrew]
  exact avgR_le_const fun i => by nlinarith [hf (Tshift i z), norm_nonneg (f (Tshift i z))]

lemma vVec_Tshift (f : G × G → ℂ) (h : G) (z : G × G) :
    vVec f (Tshift h z) = (Smat h).mulVec (vVec f z) := by
  ext i
  rw [Smat_mulVec]
  unfold vVec
  rw [Tshift_add]

lemma quadForm_Kmat_eq (f g : G × G → ℂ) (z : G × G) :
    star (vVec g z) ⬝ᵥ (Kmat f z).mulVec (vVec g z) =
      avg (fun t : G => avg (fun i : G =>
        star (g (Tshift i z)) * g (Tshift t (Tshift i z)) * wFn f t (Tshift i z))) := by
  have h1 : star (vVec g z) ⬝ᵥ (Kmat f z).mulVec (vVec g z) =
      avg (fun i : G => avg (fun j : G =>
        star (g (Tshift i z)) * g (Tshift j z) * wFn f (j - i) (Tshift i z))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, vVec]
    unfold avg
    simp_rw [Kmat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
        Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) =
        Complex.ofReal ((Fintype.card G : ℝ)⁻¹) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * (starRingEnd ℂ) (g (Tshift i z)) *
            (Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * wFn f (j - i) (Tshift i z) *
              (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * g (Tshift j z)))
        = (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
            Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹))) *
            (Complex.ofReal ((Fintype.card G : ℝ)⁻¹) *
              ((starRingEnd ℂ) (g (Tshift i z)) * g (Tshift j z) * wFn f (j - i) (Tshift i z))) := by
            ring
      _ = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) *
            (Complex.ofReal ((Fintype.card G : ℝ)⁻¹) *
              ((starRingEnd ℂ) (g (Tshift i z)) * g (Tshift j z) * wFn f (j - i) (Tshift i z))) := by
            rw [hsq]
  rw [h1]
  have hshift : ∀ i : G, avg (fun j : G =>
        star (g (Tshift i z)) * g (Tshift j z) * wFn f (j - i) (Tshift i z)) =
      avg (fun t : G =>
        star (g (Tshift i z)) * g (Tshift t (Tshift i z)) * wFn f t (Tshift i z)) := fun i => by
    rw [← avg_shift i (fun j => star (g (Tshift i z)) * g (Tshift j z) * wFn f (j - i) (Tshift i z))]
    congr 1; ext t
    rw [add_sub_cancel_right, Tshift_add]
  simp_rw [hshift]
  rw [avg_comm]

lemma avg_Tshift (h : G) (F : G × G → ℂ) :
    avg (fun z : G × G => F (Tshift h z)) = avg F := by
  let e : G × G ≃ G × G :=
    { toFun := Tshift h
      invFun := Tshift (-h)
      left_inv := fun z => by rw [Tshift_add, neg_add_cancel, Tshift_zero]
      right_inv := fun z => by rw [Tshift_add, add_neg_cancel, Tshift_zero] }
  exact avg_equiv e F

lemma avgR_Tshift (h : G) (F : G × G → ℝ) :
    avgR (fun z : G × G => F (Tshift h z)) = avgR F := by
  let e : G × G ≃ G × G :=
    { toFun := Tshift h
      invFun := Tshift (-h)
      left_inv := fun z => by rw [Tshift_add, neg_add_cancel, Tshift_zero]
      right_inv := fun z => by rw [Tshift_add, add_neg_cancel, Tshift_zero] }
  exact avgR_equiv e F

lemma avg_quadForm_Kmat_eq_avg [Nonempty G] (f g : G × G → ℂ) :
    avg (fun z : G × G => star (vVec g z) ⬝ᵥ (Kmat f z).mulVec (vVec g z)) =
      avg (fun t : G => avg (fun z : G × G => star (g z) * g (Tshift t z) * wFn f t z)) := by
  simp_rw [quadForm_Kmat_eq]
  rw [avg_comm]
  congr 1; ext t
  rw [avg_comm]
  have hinner : ∀ i : G, avg (fun z : G × G =>
        star (g (Tshift i z)) * g (Tshift t (Tshift i z)) * wFn f t (Tshift i z)) =
      avg (fun z : G × G => star (g z) * g (Tshift t z) * wFn f t z) := fun i =>
    avg_Tshift i (fun z => star (g z) * g (Tshift t z) * wFn f t z)
  simp_rw [hinner]
  exact avg_const _

lemma avg_quadForm_Kmat_self_eq_betaVal [Nonempty G] (f : G × G → ℂ) :
    avgR (fun z : G × G => (star (vVec f z) ⬝ᵥ (Kmat f z).mulVec (vVec f z)).re) = betaVal f := by
  rw [← avg_re, avg_quadForm_Kmat_eq_avg, avg_re]
  unfold betaVal
  congr 1; ext t
  have hbox : (avg (fun z : G × G => star (f z) * f (Tshift t z) * wFn f t z)).re =
      box4 (fun z => f z * star (f (Tshift t z))) := by
    unfold wFn box4
    have h1 : avg (fun z : G × G => star (f z) * f (Tshift t z) *
          avg (fun p : G × G => rhoFn f t (p.1, z.2) * rhoFn f t (z.1, p.2) * star (rhoFn f t p))) =
        star (avg (fun w : (G × G) × (G × G) =>
          rectProd (fun z => f z * star (f (Tshift t z))) w.1.1 w.1.2 w.2.1 w.2.2)) := by
      rw [avg_conj]
      have hprod : avg (fun z : G × G => star (f z) * f (Tshift t z) *
            avg (fun p : G × G => rhoFn f t (p.1, z.2) * rhoFn f t (z.1, p.2) * star (rhoFn f t p))) =
          avg (fun zp : (G × G) × (G × G) =>
            star (rhoFn f t zp.1) * rhoFn f t (zp.2.1, zp.1.2) *
              rhoFn f t (zp.1.1, zp.2.2) * star (rhoFn f t zp.2)) := by
        rw [avg_prod (α := G × G) (β := G × G)]
        congr 1; ext z
        rw [← avg_mul_left]
        congr 1; ext p
        unfold rhoFn
        simp only [star_mul', star_star]
        ring
      rw [hprod]
      let e : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
        { toFun := fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2))
          invFun := fun zp => ((zp.1.1, zp.2.1), (zp.1.2, zp.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [← avg_equiv e (fun zp =>
            star (rhoFn f t zp.1) * rhoFn f t (zp.2.1, zp.1.2) *
              rhoFn f t (zp.1.1, zp.2.2) * star (rhoFn f t zp.2))]
      refine congrArg avg (funext fun w => ?_)
      unfold rectProd rhoFn
      simp only [e, Equiv.coe_fn_mk, star_mul', star_star]
      ring
    rw [h1, Complex.star_def, Complex.conj_re]
  exact hbox

lemma exists_wFn_step_approx [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (t s : G) {e : ℝ} (he : 0 < e) :
    let q : ℕ := max 1 (Nat.ceil (4 / e ^ 2))
    let M : ℕ := (Nat.ceil (32 / e) + 1) ^ 2
    ∃ h_e : G × G → ℂ,
      (∀ z, ‖h_e z‖ ≤ 1) ∧
      IsStep (M ^ q) h_e ∧
      l2Norm (fun z => wFn f t (Tshift s z) - h_e z) ≤ e := by
  intro q M
  let u : G × G → G → ℂ := fun p a => rhoFn f t (a, p.2) * star (rhoFn f t p)
  let v : G × G → G → ℂ := fun p b => rhoFn f t (p.1, b)
  have hu : ∀ p a, ‖u p a‖ ≤ 1 := fun p a => by
    dsimp only [u]; rw [norm_mul, norm_star]
    exact mul_le_one₀ (norm_rhoFn_le_one hf t _) (norm_nonneg _) (norm_rhoFn_le_one hf t _)
  have hv : ∀ p b, ‖v p b‖ ≤ 1 := fun p b => norm_rhoFn_le_one hf t _
  obtain ⟨h0, hh0_bd, hh0_step, hh0_err⟩ := approx_product_avg_step u v hu hv he
  have hw_eq : ∀ z : G × G, wFn f t z = avg (fun p : G × G => u p z.1 * v p z.2) := fun z => by
    unfold wFn; dsimp only [u, v]; congr 1; ext p; ring
  refine ⟨fun z => h0 (Tshift s z), fun z => hh0_bd _, isStep_translate s hh0_step, ?_⟩
  have hl2 : l2Sq (fun z => wFn f t (Tshift s z) - h0 (Tshift s z)) =
      l2Sq (fun z => avg (fun p : G × G => u p z.1 * v p z.2) - h0 z) := by
    unfold l2Sq
    simp_rw [hw_eq]
    exact avgR_Tshift s (fun z => ‖avg (fun p : G × G => u p z.1 * v p z.2) - h0 z‖ ^ 2)
  unfold l2Norm at hh0_err ⊢
  rw [hl2]
  exact hh0_err

end KernelAndShift

section ActProjAux

lemma actProj_conjTranspose {r : ℕ} (m : ℕ) : (actProj (r := r) m)ᴴ = actProj m := by
  ext i j
  simp only [actProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · rw [if_neg hij, if_neg (Ne.symm hij), star_zero]

lemma actProj_mul_self {r : ℕ} (m : ℕ) : actProj (r := r) m * actProj m = actProj m := by
  ext i j
  simp only [actProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp
  · simp [hij]

lemma one_sub_actProj_mul_self {r : ℕ} (m : ℕ) :
    (1 - actProj (r := r) m) * (1 - actProj m) = 1 - actProj m := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, actProj_mul_self]
  abel

end ActProjAux

section SpectralAndExactBundle

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

noncomputable def Pmat (f : G × G → ℂ) (lam : ℝ) (z : G × G) : Matrix G G ℂ :=
  hermMap (fun x => if lam < x then 1 else 0) (Kmat_posSemidef f z).isHermitian

noncomputable def Pker (f : G × G → ℂ) (lam : ℝ) (z : G × G) (i j : G) : ℂ :=
  Complex.ofReal (Fintype.card G : ℝ) * Pmat f lam z i j

noncomputable def cVec (f : G × G → ℂ) (lam : ℝ) (z : G × G) (j : G) : G → ℂ :=
  fun i => Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * Pmat f lam z i j

noncomputable def specCard (f : G × G → ℂ) (lam : ℝ) (z : G × G) : ℕ :=
  (Finset.univ.filter (fun i : G => lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i)).card

noncomputable def actDimFn (f : G × G → ℂ) (lam : ℝ) (d : G) : ℕ :=
  specCard f lam (d, 0)

lemma Pmat_isHermitian (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    (Pmat f lam z).IsHermitian :=
  hermMap_isHermitian _ _

lemma Pmat_mul_self (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    Pmat f lam z * Pmat f lam z = Pmat f lam z := by
  unfold Pmat
  rw [hermMap_mul]
  unfold hermMap; congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma Pmat_Tshift (f : G × G → ℂ) (lam : ℝ) (h : G) (z : G × G) :
    Pmat f lam (Tshift h z) = Smat h * Pmat f lam z * (Smat h)ᴴ := by
  unfold Pmat
  have h1 := hermMap_conj_unitary (fun x => if lam < x then (1 : ℝ) else 0)
    (Kmat_posSemidef f z).isHermitian (Smat_unitary h)
  have hEq : ∀ (A B : Matrix G G ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hermMap (fun x => if lam < x then (1 : ℝ) else 0) hA =
              hermMap (fun x => if lam < x then (1 : ℝ) else 0) hB := by
    rintro A _ hA hB rfl; rfl
  rw [← h1]
  exact hEq _ _ _ _ (Kmat_Tshift f h z)

lemma Pmat_trace_re_eq_specCard (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    (Pmat f lam z).trace.re = (specCard f lam z : ℝ) := by
  unfold Pmat specCard
  rw [hermMap_trace_re]
  simp [Finset.sum_boole]

lemma specCard_Tshift (f : G × G → ℂ) (lam : ℝ) (h : G) (z : G × G) :
    specCard f lam (Tshift h z) = specCard f lam z := by
  have h1 : ((specCard f lam (Tshift h z) : ℕ) : ℝ) = ((specCard f lam z : ℕ) : ℝ) := by
    rw [← Pmat_trace_re_eq_specCard, ← Pmat_trace_re_eq_specCard, Pmat_Tshift]
    have hU : (Smat h)ᴴ * Smat h = 1 := Matrix.mem_unitaryGroup_iff'.mp (Smat_unitary h)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  exact Nat.cast_injective h1

lemma specCard_eq_actDimFn (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    specCard f lam z = actDimFn f lam (z.1 - z.2) := by
  unfold actDimFn
  have hz : Tshift z.2 (z.1 - z.2, 0) = z := by ext <;> simp [Tshift]
  conv_lhs => rw [← hz]
  exact specCard_Tshift f lam z.2 (z.1 - z.2, 0)

lemma specCard_le_of_lam [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (z : G × G) :
    (specCard f lam z : ℝ) ≤ lam⁻¹ := by
  have h1 : lam * (specCard f lam z : ℝ) ≤ (Kmat f z).trace.re := by
    have htr : (Kmat f z).trace.re = ∑ i : G, (Kmat_posSemidef f z).isHermitian.eigenvalues i := by
      have h := hermMap_trace_re id (Kmat_posSemidef f z).isHermitian
      simpa [hermMap_id] using h
    rw [htr]
    unfold specCard
    calc lam * ((Finset.univ.filter (fun i : G => lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i)).card : ℝ)
        = ∑ _i ∈ Finset.univ.filter (fun i : G => lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i), lam := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : G => lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i),
            (Kmat_posSemidef f z).isHermitian.eigenvalues i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ ∑ i : G, (Kmat_posSemidef f z).isHermitian.eigenvalues i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => (Kmat_posSemidef f z).eigenvalues_nonneg i
  have h2 : lam * (specCard f lam z : ℝ) ≤ 1 := h1.trans (Kmat_trace_re_le_one hf z)
  rw [← one_div, le_div_iff₀ hlam]
  linarith

lemma hermMap_quadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (q : ℝ → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (hermMap q hA).mulVec v).re =
      ∑ i : ι, q (hA.eigenvalues i) * ‖((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ.mulVec v) i‖ ^ 2 := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let w := Uᴴ.mulVec v
  have hdot : star v ⬝ᵥ (hermMap q hA).mulVec v =
      ∑ i : ι, Complex.ofReal (q (hA.eigenvalues i)) * (star (w i) * w i) := by
    have h1 : star v ⬝ᵥ (U * Matrix.diagonal (fun i => Complex.ofReal (q (hA.eigenvalues i))) * Uᴴ).mulVec v =
        star (Uᴴ.mulVec v) ⬝ᵥ (Matrix.diagonal (fun i => Complex.ofReal (q (hA.eigenvalues i)))).mulVec (Uᴴ.mulVec v) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    change star v ⬝ᵥ (U * Matrix.diagonal (fun i => Complex.ofReal (q (hA.eigenvalues i))) * Uᴴ).mulVec v = _
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, w]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdot, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma hermMap_sub_quadForm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {q₁ q₂ : ℝ → ℝ}
    (hq : ∀ i : ι, q₁ (hA.eigenvalues i) ≤ q₂ (hA.eigenvalues i)) (v : ι → ℂ) :
    (star v ⬝ᵥ (hermMap q₁ hA).mulVec v).re ≤ (star v ⬝ᵥ (hermMap q₂ hA).mulVec v).re := by
  rw [hermMap_quadForm_eq hA q₁ v, hermMap_quadForm_eq hA q₂ v]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq i) (sq_nonneg _)

lemma Pmat_quadForm_le_Kmat (f : G × G → ℂ) {lam : ℝ} (hlam : 0 < lam) (z : G × G) (v : G → ℂ) :
    (star v ⬝ᵥ (Pmat f lam z).mulVec v).re ≤ lam⁻¹ * (star v ⬝ᵥ (Kmat f z).mulVec v).re := by
  have h := hermMap_sub_quadForm_nonneg (Kmat_posSemidef f z).isHermitian
    (q₁ := fun x => if lam < x then 1 else 0) (q₂ := fun x => lam⁻¹ * x)
    (fun i => by
      split_ifs with hx
      · have h1 : lam * lam⁻¹ ≤ (Kmat_posSemidef f z).isHermitian.eigenvalues i * lam⁻¹ :=
          mul_le_mul_of_nonneg_right hx.le (inv_nonneg.mpr hlam.le)
        rw [mul_inv_cancel₀ hlam.ne', mul_comm] at h1; exact h1
      · exact mul_nonneg (inv_nonneg.mpr hlam.le) ((Kmat_posSemidef f z).eigenvalues_nonneg i)) v
  have h2 : (star v ⬝ᵥ (hermMap (fun x => lam⁻¹ * x) (Kmat_posSemidef f z).isHermitian).mulVec v).re =
      lam⁻¹ * (star v ⬝ᵥ (Kmat f z).mulVec v).re := by
    conv_rhs => rw [← hermMap_id (Kmat_posSemidef f z).isHermitian]
    rw [hermMap_quadForm_eq, hermMap_quadForm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp only [id_eq]; ring
  rwa [h2] at h

lemma Kmat_quadForm_le_lam_add_Pmat [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (z : G × G) (v : G → ℂ) :
    (star v ⬝ᵥ (Kmat f z).mulVec v).re ≤ lam * vecSq v + (star v ⬝ᵥ (Pmat f lam z).mulVec v).re := by
  have h := hermMap_sub_quadForm_nonneg (Kmat_posSemidef f z).isHermitian
    (q₁ := id) (q₂ := fun x => lam + if lam < x then 1 else 0)
    (fun i => by
      dsimp only [id_eq]
      split_ifs with hx
      · linarith [Kmat_eigenvalues_le_one hf z i]
      · linarith) v
  rw [hermMap_id, hermMap_quadForm_eq] at h
  have hrhs : ∑ i : G, (lam + if lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i then 1 else 0) *
        ‖(((Kmat_posSemidef f z).isHermitian.eigenvectorUnitary : Matrix G G ℂ)ᴴ.mulVec v) i‖ ^ 2 =
      lam * vecSq v + (star v ⬝ᵥ (Pmat f lam z).mulVec v).re := by
    have hsplit : ∀ i : G,
        (lam + if lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i then 1 else 0) *
          ‖(((Kmat_posSemidef f z).isHermitian.eigenvectorUnitary : Matrix G G ℂ)ᴴ.mulVec v) i‖ ^ 2 =
        lam * ‖(((Kmat_posSemidef f z).isHermitian.eigenvectorUnitary : Matrix G G ℂ)ᴴ.mulVec v) i‖ ^ 2 +
        (if lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i then 1 else 0) *
          ‖(((Kmat_posSemidef f z).isHermitian.eigenvectorUnitary : Matrix G G ℂ)ᴴ.mulVec v) i‖ ^ 2 := fun i => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hUstar := unitary_conjTranspose_mem (Kmat_posSemidef f z).isHermitian.eigenvectorUnitary.2
    have hvs : ∑ i : G, ‖(((Kmat_posSemidef f z).isHermitian.eigenvectorUnitary : Matrix G G ℂ)ᴴ.mulVec v) i‖ ^ 2 =
        vecSq v := vecSq_unitary_mulVec hUstar v
    rw [hvs, Pmat, hermMap_quadForm_eq]
  linarith

lemma Pmat_quadForm_ge_lam (f : G × G → ℂ) (lam : ℝ) (z : G × G) (v : G → ℂ) :
    lam * (star v ⬝ᵥ (Pmat f lam z).mulVec v).re ≤ (star v ⬝ᵥ (Kmat f z).mulVec v).re := by
  have h := hermMap_sub_quadForm_nonneg (Kmat_posSemidef f z).isHermitian
    (q₁ := fun x => lam * (if lam < x then 1 else 0)) (q₂ := id)
    (fun i => by
      dsimp only [id_eq]
      split_ifs with hx
      · linarith
      · rw [mul_zero]; exact (Kmat_posSemidef f z).eigenvalues_nonneg i) v
  rw [hermMap_id] at h
  have hlhs : (star v ⬝ᵥ (hermMap (fun x => lam * if lam < x then 1 else 0)
        (Kmat_posSemidef f z).isHermitian).mulVec v).re =
      lam * (star v ⬝ᵥ (Pmat f lam z).mulVec v).re := by
    rw [Pmat, hermMap_quadForm_eq, hermMap_quadForm_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rwa [hlhs] at h

lemma Pmat_diag_re_le [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (z : G × G) (i : G) :
    (Pmat f lam z i i).re ≤ lam⁻¹ * (Fintype.card G : ℝ)⁻¹ := by
  let e : G → ℂ := Pi.single i 1
  have h1 := Pmat_quadForm_le_Kmat f hlam z e
  have hpe : star e ⬝ᵥ (Pmat f lam z).mulVec e = Pmat f lam z i i := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hke : star e ⬝ᵥ (Kmat f z).mulVec e = Kmat f z i i := by
    simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hpe, hke] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (Kmat_diag_re_le hf z i) (inv_nonneg.mpr hlam.le))

lemma Pmat_mulVec_cVec (f : G × G → ℂ) (lam : ℝ) (z : G × G) (j : G) :
    (Pmat f lam z).mulVec (cVec f lam z j) = cVec f lam z j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, cVec]
  have hpull : ∑ k : G, Pmat f lam z i k * (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * Pmat f lam z k j) =
      Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * (Pmat f lam z * Pmat f lam z) i j := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hpull, Pmat_mul_self]

lemma cVec_dotProduct (f : G × G → ℂ) (lam : ℝ) (z : G × G) (i j : G) :
    star (cVec f lam z i) ⬝ᵥ cVec f lam z j = Pker f lam z i j := by
  have hsq : Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
      Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) = Complex.ofReal (Fintype.card G : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h1 : star (cVec f lam z i) ⬝ᵥ cVec f lam z j =
      Complex.ofReal (Fintype.card G : ℝ) * ((Pmat f lam z)ᴴ * Pmat f lam z) i j := by
    simp only [dotProduct, Pi.star_apply, cVec]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    calc Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * (starRingEnd ℂ) (Pmat f lam z k i) *
            (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * Pmat f lam z k j)
        = (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
            Complex.ofReal (Real.sqrt (Fintype.card G : ℝ))) *
            ((starRingEnd ℂ) (Pmat f lam z k i) * Pmat f lam z k j) := by ring
      _ = Complex.ofReal (Fintype.card G : ℝ) * ((starRingEnd ℂ) (Pmat f lam z k i) * Pmat f lam z k j) := by
            rw [hsq]
  rw [h1, (Pmat_isHermitian f lam z).eq, Pmat_mul_self]
  rfl

lemma cVec_vecSq_le [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (z : G × G) (j : G) :
    vecSq (cVec f lam z j) ≤ lam⁻¹ := by
  rw [vecSq_eq_dotProduct, cVec_dotProduct]
  unfold Pker
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := Pmat_diag_re_le hf hlam z j
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real
  calc (Fintype.card G : ℝ) * (Pmat f lam z j j).re
      ≤ (Fintype.card G : ℝ) * (lam⁻¹ * (Fintype.card G : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = lam⁻¹ := by field_simp [hpos.ne']

lemma norm_Pker_le [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (z : G × G) (i j : G) :
    ‖Pker f lam z i j‖ ≤ lam⁻¹ := by
  rw [← cVec_dotProduct]
  have hcs := norm_dotProduct_le_vecNorm (star (cVec f lam z i)) (cVec f lam z j)
  have hst : vecNorm (star (cVec f lam z i)) = vecNorm (cVec f lam z i) := by
    unfold vecNorm vecSq; simp
  rw [hst] at hcs
  have hi : vecNorm (cVec f lam z i) ≤ Real.sqrt lam⁻¹ := Real.sqrt_le_sqrt (cVec_vecSq_le hf hlam z i)
  have hj : vecNorm (cVec f lam z j) ≤ Real.sqrt lam⁻¹ := Real.sqrt_le_sqrt (cVec_vecSq_le hf hlam z j)
  calc ‖star (cVec f lam z i) ⬝ᵥ cVec f lam z j‖
      ≤ vecNorm (cVec f lam z i) * vecNorm (cVec f lam z j) := hcs
    _ ≤ Real.sqrt lam⁻¹ * Real.sqrt lam⁻¹ := mul_le_mul hi hj (vecNorm_nonneg _) (Real.sqrt_nonneg _)
    _ = lam⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hlam.le)

lemma cVec_Tshift (f : G × G → ℂ) (lam : ℝ) (h : G) (z : G × G) (k : G) :
    cVec f lam (Tshift h z) k = (Smat h).mulVec (cVec f lam z (k + h)) := by
  ext i
  rw [Smat_mulVec]
  unfold cVec
  rw [Pmat_Tshift, Smat_conj_apply]

lemma cVec_avg_outer [Nonempty G] (f : G × G → ℂ) (lam : ℝ) (z : G × G) (a b : G) :
    avg (fun j : G => cVec f lam z j a * star (cVec f lam z j b)) = Pmat f lam z a b := by
  unfold avg cVec
  have hsq : Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
      Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) = Complex.ofReal (Fintype.card G : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real
  have hinv : Complex.ofReal ((Fintype.card G : ℝ)⁻¹) * Complex.ofReal (Fintype.card G : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  calc Complex.ofReal ((Fintype.card G : ℝ)⁻¹) *
        ∑ j : G, (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * Pmat f lam z a j) *
          star (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * Pmat f lam z b j)
      = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) *
          (Complex.ofReal (Fintype.card G : ℝ) * (Pmat f lam z * (Pmat f lam z)ᴴ) a b) := by
        congr 1
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        calc Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * Pmat f lam z a j *
                (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * (starRingEnd ℂ) (Pmat f lam z b j))
            = (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
                Complex.ofReal (Real.sqrt (Fintype.card G : ℝ))) *
                (Pmat f lam z a j * (starRingEnd ℂ) (Pmat f lam z b j)) := by ring
          _ = Complex.ofReal (Fintype.card G : ℝ) * (Pmat f lam z a j * (starRingEnd ℂ) (Pmat f lam z b j)) := by
                rw [hsq]
    _ = (Pmat f lam z * (Pmat f lam z)ᴴ) a b := by rw [← mul_assoc, hinv, one_mul]
    _ = Pmat f lam z a b := by rw [(Pmat_isHermitian f lam z).eq, Pmat_mul_self]

noncomputable def fallbackFrame (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    Matrix G (Fin (specCard f lam z)) ℂ :=
  let S : Finset G := Finset.univ.filter (fun i : G => lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i)
  let e : Fin (specCard f lam z) ≃ S := (S.equivFin.symm : Fin S.card ≃ S)
  fun a t => ((Kmat_posSemidef f z).isHermitian.eigenvectorUnitary : Matrix G G ℂ) a (e t).1

lemma fallbackFrame_conjTranspose_mul (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    (fallbackFrame f lam z)ᴴ * fallbackFrame f lam z = 1 := by
  let S : Finset G := Finset.univ.filter (fun i : G => lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i)
  let e : Fin (specCard f lam z) ≃ S := (S.equivFin.symm : Fin S.card ≃ S)
  let U : Matrix G G ℂ := (Kmat_posSemidef f z).isHermitian.eigenvectorUnitary
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (Kmat_posSemidef f z).isHermitian.eigenvectorUnitary.2
  ext s t
  have h := congr_fun (congr_fun hU1 (e s).1) (e t).1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h ⊢
  change ∑ a : G, star (U a (e s).1) * U a (e t).1 = _
  rw [h]
  by_cases hst : s = t
  · subst hst; simp
  · have hne : (e s).1 ≠ (e t).1 := fun h' => hst (e.injective (Subtype.ext h'))
    simp [hst, hne]

lemma fallbackFrame_mul_conjTranspose (f : G × G → ℂ) (lam : ℝ) (z : G × G) :
    fallbackFrame f lam z * (fallbackFrame f lam z)ᴴ = Pmat f lam z := by
  let S : Finset G := Finset.univ.filter (fun i : G => lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i)
  let e : Fin (specCard f lam z) ≃ S := (S.equivFin.symm : Fin S.card ≃ S)
  let U : Matrix G G ℂ := (Kmat_posSemidef f z).isHermitian.eigenvectorUnitary
  ext a b
  rw [Matrix.mul_apply]
  unfold Pmat hermMap
  change ∑ t : Fin (specCard f lam z), U a (e t).1 * star (U b (e t).1) =
    (U * Matrix.diagonal (fun i => Complex.ofReal (if lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i then 1 else 0)) * Uᴴ) a b
  have hlhs : ∑ t : Fin (specCard f lam z), U a (e t).1 * star (U b (e t).1) =
      ∑ i ∈ S, U a i * star (U b i) := by
    rw [Equiv.sum_comp e (fun i : S => U a i.1 * star (U b i.1))]
    exact Finset.sum_coe_sort S (fun i => U a i * star (U b i))
  rw [hlhs, Matrix.mul_apply]
  have hrhs : ∑ i : G, (U * Matrix.diagonal (fun k => Complex.ofReal (if lam < (Kmat_posSemidef f z).isHermitian.eigenvalues k then 1 else 0))) a i * Uᴴ i b =
      ∑ i : G, if i ∈ S then U a i * star (U b i) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    by_cases hi : i ∈ S
    · have hlt : lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i := (Finset.mem_filter.mp hi).2
      simp [hi, hlt]
    · have hlt : ¬ lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i := by
        simpa [S] using hi
      simp [hi, hlt]
  rw [hrhs, Finset.sum_ite_mem, Finset.univ_inter]

section ExactFromFrame

variable {r : ℕ} (f : G × G → ℂ) (lam : ℝ)
variable (U : G × G → Matrix G (Fin r) ℂ)

noncomputable def bundleU : G × G → Fin r → ℂ :=
  fun z => (U z)ᴴ.mulVec (vVec f z)

noncomputable def bundleL : G × G → Fin r → ℂ :=
  fun z j => Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * U z 0 j

noncomputable def bundleSigma : G → G × G → Matrix (Fin r) (Fin r) ℂ :=
  fun h z => (U (Tshift h z))ᴴ * Smat h * U z + (1 - actProj (actDimFn f lam (z.1 - z.2)))

lemma frame_mul_actProj {z : G × G}
    (hUU' : (U z)ᴴ * U z = actProj (r := r) (actDimFn f lam (z.1 - z.2))) :
    U z * actProj (r := r) (actDimFn f lam (z.1 - z.2)) = U z := by
  let Q : Matrix (Fin r) (Fin r) ℂ := actProj (actDimFn f lam (z.1 - z.2))
  have hQ_herm : Qᴴ = Q := actProj_conjTranspose _
  have hQ_sq : Q * Q = Q := actProj_mul_self _
  have h0 : frobSq (U z * (1 - Q)) = 0 := by
    rw [frobSq_eq_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        hQ_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (U z)ᴴ (U z), hUU']
    have hkill : (1 - Q) * (Q * (1 - Q)) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hQ_sq, sub_self, Matrix.mul_zero]
    rw [hkill, Matrix.trace_zero, Complex.zero_re]
  have hdiff0 : U z * (1 - Q) = 0 := by
    let E : Matrix G (Fin r) ℂ := U z * (1 - Q)
    change E = 0
    ext a j
    have hle : ‖E a j‖ ^ 2 ≤ frobSq E := by
      unfold frobSq
      calc ‖E a j‖ ^ 2
          ≤ ∑ j' : Fin r, ‖E a j'‖ ^ 2 :=
            Finset.single_le_sum (f := fun j' => ‖E a j'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ a' : G, ∑ j' : Fin r, ‖E a' j'‖ ^ 2 :=
            Finset.single_le_sum (f := fun a' => ∑ j' : Fin r, ‖E a' j'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [show frobSq E = 0 from h0] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hdiff0
  exact hdiff0.symm

lemma frame_inactive_zero {z : G × G}
    (hUU' : (U z)ᴴ * U z = actProj (r := r) (actDimFn f lam (z.1 - z.2)))
    (a : G) (j : Fin r) (hj : actDimFn f lam (z.1 - z.2) ≤ j.1) :
    U z a j = 0 := by
  have h := congr_fun (congr_fun (frame_mul_actProj f lam U hUU') a) j
  rw [actProj, Matrix.mul_diagonal, if_neg (not_lt.mpr hj), mul_zero] at h
  exact h.symm

lemma actProj_mul_frame_conjTranspose {z : G × G}
    (hUU' : (U z)ᴴ * U z = actProj (r := r) (actDimFn f lam (z.1 - z.2))) :
    actProj (r := r) (actDimFn f lam (z.1 - z.2)) * (U z)ᴴ = (U z)ᴴ := by
  have h := congrArg Matrix.conjTranspose (frame_mul_actProj f lam U hUU')
  rw [Matrix.conjTranspose_mul, actProj_conjTranspose] at h
  exact h

lemma frame_Pmat_mul {z : G × G}
    (hUU : U z * (U z)ᴴ = Pmat f lam z)
    (hUU' : (U z)ᴴ * U z = actProj (r := r) (actDimFn f lam (z.1 - z.2))) :
    Pmat f lam z * U z = U z := by
  rw [← hUU, Matrix.mul_assoc, hUU']
  exact frame_mul_actProj f lam U hUU'

lemma frame_conjTranspose_mul_Pmat {z : G × G}
    (hUU : U z * (U z)ᴴ = Pmat f lam z)
    (hUU' : (U z)ᴴ * U z = actProj (r := r) (actDimFn f lam (z.1 - z.2))) :
    (U z)ᴴ * Pmat f lam z = (U z)ᴴ := by
  rw [← hUU, ← Matrix.mul_assoc, hUU']
  exact actProj_mul_frame_conjTranspose f lam U hUU'

lemma bundleU_bd [Nonempty G] (hf : ∀ z, ‖f z‖ ≤ 1)
    (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z) (z : G × G) :
    vecNorm (bundleU f U z) ≤ 1 := by
  unfold vecNorm
  rw [← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  rw [vecSq_eq_dotProduct]
  unfold bundleU
  have h1 : star ((U z)ᴴ.mulVec (vVec f z)) ⬝ᵥ (U z)ᴴ.mulVec (vVec f z) =
      star (vVec f z) ⬝ᵥ (Pmat f lam z).mulVec (vVec f z) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hUU z]
  rw [h1]
  have hle : (star (vVec f z) ⬝ᵥ (Pmat f lam z).mulVec (vVec f z)).re ≤ vecSq (vVec f z) := by
    rw [Pmat, hermMap_quadForm_eq]
    have hUstar := unitary_conjTranspose_mem (Kmat_posSemidef f z).isHermitian.eigenvectorUnitary.2
    rw [← vecSq_unitary_mulVec hUstar (vVec f z)]
    unfold vecSq
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs <;> nlinarith [sq_nonneg ‖(((Kmat_posSemidef f z).isHermitian.eigenvectorUnitary : Matrix G G ℂ)ᴴ.mulVec (vVec f z)) i‖]
  exact hle.trans (vVec_vecSq_le_one hf z)

lemma bundleL_bd [Nonempty G] (hf : ∀ z, ‖f z‖ ≤ 1)
    {hlam : 0 < lam} (hlam1 : lam ≤ 1)
    (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z) (z : G × G) :
    vecNorm (bundleL U z) ≤ lam⁻¹ := by
  have hsq : vecSq (bundleL U z) ≤ lam⁻¹ := by
    unfold vecSq bundleL
    have h1 : ∑ j : Fin r, ‖Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * U z 0 j‖ ^ 2 =
        (Fintype.card G : ℝ) * (Pmat f lam z 0 0).re := by
      rw [← hUU z, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), Matrix.conjTranspose_apply, Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1]
    have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real
    calc (Fintype.card G : ℝ) * (Pmat f lam z 0 0).re
        ≤ (Fintype.card G : ℝ) * (lam⁻¹ * (Fintype.card G : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Pmat_diag_re_le hf hlam z 0) hpos.le
      _ = lam⁻¹ := by field_simp [hpos.ne']
  have hinv_ge_one : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam).mpr hlam1
  have hsq2 : vecSq (bundleL U z) ≤ lam⁻¹ ^ 2 := by nlinarith
  calc vecNorm (bundleL U z) = Real.sqrt (vecSq (bundleL U z)) := rfl
    _ ≤ Real.sqrt (lam⁻¹ ^ 2) := Real.sqrt_le_sqrt hsq2
    _ = lam⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hlam.le)

lemma bundleL_dotProduct_bundleU (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z) (z : G × G) :
    bundleL U z ⬝ᵥ bundleU f U z =
      Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * ((Pmat f lam z).mulVec (vVec f z) 0) := by
  unfold bundleL bundleU dotProduct
  have h1 : ∑ j : Fin r, (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * U z 0 j) *
        ((U z)ᴴ.mulVec (vVec f z)) j =
      Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * ((U z).mulVec ((U z)ᴴ.mulVec (vVec f z)) 0) := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Matrix.mulVec_mulVec, hUU z]

lemma bundle_corr [Nonempty G] {δ : ℝ} (hf : ∀ z, ‖f z‖ ≤ 1) (hbeta : betaVal f ≥ δ)
    (hlam0 : 0 ≤ lam) (hlam_hi : lam ≤ δ / 4)
    (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z) :
    3 * δ / 4 ≤ (avg (fun z => star (f z) * (bundleL U z ⬝ᵥ bundleU f U z))).re := by
  have hshift_eq : ∀ (i : G) (z : G × G),
      star (f (Tshift i z)) * (bundleL U (Tshift i z) ⬝ᵥ bundleU f U (Tshift i z)) =
      Complex.ofReal (Fintype.card G : ℝ) *
        (star (vVec f z i) * ((Pmat f lam z).mulVec (vVec f z) i)) := fun i z => by
    rw [bundleL_dotProduct_bundleU f lam U hUU, Pmat_Tshift, vVec_Tshift, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (Smat i * Pmat f lam z)]
    have hS1 : (Smat i)ᴴ * Smat i = 1 := Matrix.mem_unitaryGroup_iff'.mp (Smat_unitary i)
    rw [hS1, Matrix.mul_one, ← Matrix.mulVec_mulVec, Smat_mulVec, zero_add]
    have hfi : f (Tshift i z) = Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * vVec f z i := by
      unfold vVec
      have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hpos.le,
          mul_inv_cancel₀ hpos.ne', Real.sqrt_one, Complex.ofReal_one, one_mul]
    rw [hfi, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
        Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) = Complex.ofReal (Fintype.card G : ℝ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * (starRingEnd ℂ) (vVec f z i) *
            (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * (Pmat f lam z).mulVec (vVec f z) i)
        = (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
            Complex.ofReal (Real.sqrt (Fintype.card G : ℝ))) *
            ((starRingEnd ℂ) (vVec f z i) * (Pmat f lam z).mulVec (vVec f z) i) := by ring
      _ = Complex.ofReal (Fintype.card G : ℝ) *
            ((starRingEnd ℂ) (vVec f z i) * (Pmat f lam z).mulVec (vVec f z) i) := by rw [hsq]
  have havg_eq : avg (fun z => star (f z) * (bundleL U z ⬝ᵥ bundleU f U z)) =
      avg (fun z => star (vVec f z) ⬝ᵥ (Pmat f lam z).mulVec (vVec f z)) := by
    have h1 : avg (fun z => star (f z) * (bundleL U z ⬝ᵥ bundleU f U z)) =
        avg (fun i : G => avg (fun z => star (f (Tshift i z)) * (bundleL U (Tshift i z) ⬝ᵥ bundleU f U (Tshift i z)))) := by
      have hsh : ∀ i : G, avg (fun z => star (f (Tshift i z)) * (bundleL U (Tshift i z) ⬝ᵥ bundleU f U (Tshift i z))) =
          avg (fun z => star (f z) * (bundleL U z ⬝ᵥ bundleU f U z)) := fun i =>
        avg_Tshift i (fun z => star (f z) * (bundleL U z ⬝ᵥ bundleU f U z))
      simp_rw [hsh]
      exact (avg_const _).symm
    rw [h1, avg_comm]
    congr 1; ext z
    simp_rw [hshift_eq]
    rw [avg_mul_left]
    unfold avg dotProduct
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (card_pos_real (α := G)).ne',
        Complex.ofReal_one, one_mul]
    rfl
  rw [havg_eq, avg_re]
  have hK : avgR (fun z => (star (vVec f z) ⬝ᵥ (Kmat f z).mulVec (vVec f z)).re) ≤
      lam + avgR (fun z => (star (vVec f z) ⬝ᵥ (Pmat f lam z).mulVec (vVec f z)).re) := by
    calc avgR (fun z => (star (vVec f z) ⬝ᵥ (Kmat f z).mulVec (vVec f z)).re)
        ≤ avgR (fun z => lam * vecSq (vVec f z) + (star (vVec f z) ⬝ᵥ (Pmat f lam z).mulVec (vVec f z)).re) :=
          avgR_mono fun z => Kmat_quadForm_le_lam_add_Pmat hf hlam0 z (vVec f z)
      _ = avgR (fun z => lam * vecSq (vVec f z)) + avgR (fun z => (star (vVec f z) ⬝ᵥ (Pmat f lam z).mulVec (vVec f z)).re) :=
          avgR_add _ _
      _ ≤ lam + avgR (fun z => (star (vVec f z) ⬝ᵥ (Pmat f lam z).mulVec (vVec f z)).re) := by
          have hlamv : avgR (fun z => lam * vecSq (vVec f z)) ≤ lam := by
            refine avgR_le_const fun z => ?_
            have hv := vVec_vecSq_le_one hf z
            nlinarith
          linarith
  rw [avg_quadForm_Kmat_self_eq_betaVal] at hK
  linarith

lemma bundleSigma_unitary
    (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z)
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2)))
    (h : G) (z : G × G) :
    bundleSigma f lam U h z ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change bundleSigma f lam U h z * (bundleSigma f lam U h z)ᴴ = 1
  unfold bundleSigma
  let Q : Matrix (Fin r) (Fin r) ℂ := actProj (actDimFn f lam (z.1 - z.2))
  have hQ_herm : Qᴴ = Q := actProj_conjTranspose _
  have hQ_shift : actProj (r := r) (actDimFn f lam ((Tshift h z).1 - (Tshift h z).2)) = Q := by
    rw [Tshift_diff]
  have hUQ : U z * Q = U z := frame_mul_actProj f lam U (hUU' z)
  let A : Matrix (Fin r) (Fin r) ℂ := (U (Tshift h z))ᴴ * Smat h * U z
  have hAA' : A * Aᴴ = Q := by
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (U (Tshift h z))ᴴ * Smat h * U z * ((U z)ᴴ * ((Smat h)ᴴ * U (Tshift h z)))
        = (U (Tshift h z))ᴴ * (Smat h * (U z * (U z)ᴴ) * (Smat h)ᴴ) * U (Tshift h z) := by
          simp only [Matrix.mul_assoc]
      _ = (U (Tshift h z))ᴴ * Pmat f lam (Tshift h z) * U (Tshift h z) := by
          rw [hUU z, ← Pmat_Tshift]
      _ = (U (Tshift h z))ᴴ * U (Tshift h z) := by
          rw [frame_conjTranspose_mul_Pmat f lam U (hUU (Tshift h z)) (hUU' (Tshift h z))]
      _ = Q := by rw [hUU' (Tshift h z), hQ_shift]
  have hA_comp : A * (1 - Q) = 0 := by
    dsimp only [A]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc ((U (Tshift h z))ᴴ * Smat h) (U z) Q,
        hUQ, sub_self]
  have hcomp_A' : (1 - Q) * Aᴴ = 0 := by
    have h' := congrArg Matrix.conjTranspose hA_comp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        hQ_herm, Matrix.conjTranspose_zero] at h'
    exact h'
  have hcomp_sq : (1 - Q) * (1 - Q) = 1 - Q := one_sub_actProj_mul_self _
  change (A + (1 - Q)) * (A + (1 - Q))ᴴ = 1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_herm,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAA', hA_comp, hcomp_A', hcomp_sq]
  abel

lemma bundleU_cov
    (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z)
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2)))
    (h : G) (z : G × G) :
    bundleU f U (Tshift h z) = (bundleSigma f lam U h z).mulVec (bundleU f U z) := by
  unfold bundleU bundleSigma
  rw [Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]
  have hQU : actProj (r := r) (actDimFn f lam (z.1 - z.2)) * (U z)ᴴ = (U z)ᴴ :=
    actProj_mul_frame_conjTranspose f lam U (hUU' z)
  rw [hQU, sub_self, add_zero]
  have h1 : (U (Tshift h z))ᴴ * Smat h * U z * (U z)ᴴ = (U (Tshift h z))ᴴ * Smat h := by
    calc (U (Tshift h z))ᴴ * Smat h * U z * (U z)ᴴ
        = (U (Tshift h z))ᴴ * Smat h * Pmat f lam z := by rw [Matrix.mul_assoc, hUU z]
      _ = (U (Tshift h z))ᴴ * (Smat h * Pmat f lam z * (Smat h)ᴴ) * Smat h := by
          have hS1 : (Smat h)ᴴ * Smat h = 1 := Matrix.mem_unitaryGroup_iff'.mp (Smat_unitary h)
          simp only [Matrix.mul_assoc]; rw [hS1, Matrix.mul_one]
      _ = (U (Tshift h z))ᴴ * Pmat f lam (Tshift h z) * Smat h := by rw [← Pmat_Tshift]
      _ = (U (Tshift h z))ᴴ * Smat h := by
          rw [frame_conjTranspose_mul_Pmat f lam U (hUU (Tshift h z)) (hUU' (Tshift h z))]
  rw [h1, ← Matrix.mulVec_mulVec, ← vVec_Tshift]

lemma bundleSigma_cocycle
    (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z)
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2)))
    (h k : G) (z : G × G) :
    bundleSigma f lam U (h + k) z =
      bundleSigma f lam U h (Tshift k z) * bundleSigma f lam U k z := by
  unfold bundleSigma
  let Q : Matrix (Fin r) (Fin r) ℂ := actProj (actDimFn f lam (z.1 - z.2))
  have hQ_k : actProj (r := r) (actDimFn f lam ((Tshift k z).1 - (Tshift k z).2)) = Q := by
    rw [Tshift_diff]
  have hUQ_k : U (Tshift k z) * Q = U (Tshift k z) := by
    have := frame_mul_actProj f lam U (hUU' (Tshift k z)); rwa [hQ_k] at this
  have hQU_k : Q * (U (Tshift k z))ᴴ = (U (Tshift k z))ᴴ := by
    have := actProj_mul_frame_conjTranspose f lam U (hUU' (Tshift k z)); rwa [hQ_k] at this
  rw [hQ_k, Tshift_add]
  change (U (Tshift (h + k) z))ᴴ * Smat (h + k) * U z + (1 - Q) =
    ((U (Tshift (h + k) z))ᴴ * Smat h * U (Tshift k z) + (1 - Q)) *
    ((U (Tshift k z))ᴴ * Smat k * U z + (1 - Q))
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have hcross1 : ((U (Tshift (h + k) z))ᴴ * Smat h * U (Tshift k z)) * (1 - Q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc ((U (Tshift (h + k) z))ᴴ * Smat h) (U (Tshift k z)) Q,
        hUQ_k, sub_self]
  have hcross2 : (1 - Q) * ((U (Tshift k z))ᴴ * Smat k * U z) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQU_k, sub_self]
  have hcomp_sq : (1 - Q) * (1 - Q) = 1 - Q := one_sub_actProj_mul_self _
  have hmain : ((U (Tshift (h + k) z))ᴴ * Smat h * U (Tshift k z)) * ((U (Tshift k z))ᴴ * Smat k * U z) =
      (U (Tshift (h + k) z))ᴴ * Smat (h + k) * U z := by
    have hSk : (Smat k)ᴴ * Smat k = 1 := Matrix.mem_unitaryGroup_iff'.mp (Smat_unitary k)
    calc (U (Tshift (h + k) z))ᴴ * Smat h * U (Tshift k z) * ((U (Tshift k z))ᴴ * Smat k * U z)
        = (U (Tshift (h + k) z))ᴴ * Smat h * (U (Tshift k z) * (U (Tshift k z))ᴴ) * Smat k * U z := by
          simp only [Matrix.mul_assoc]
      _ = (U (Tshift (h + k) z))ᴴ * Smat h * (Smat k * Pmat f lam z * (Smat k)ᴴ) * Smat k * U z := by
          rw [hUU (Tshift k z), Pmat_Tshift]
      _ = (U (Tshift (h + k) z))ᴴ * (Smat h * Smat k) * (Pmat f lam z * U z) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Smat k)ᴴ (Smat k), hSk, Matrix.one_mul]
      _ = (U (Tshift (h + k) z))ᴴ * Smat (h + k) * U z := by
          rw [← Smat_add, frame_Pmat_mul f lam U (hUU z) (hUU' z), Matrix.mul_assoc]
  rw [hmain, hcross1, hcross2, hcomp_sq, add_zero, zero_add]

lemma bundleSigma_zero
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2))) (z : G × G) :
    bundleSigma f lam U 0 z = 1 := by
  unfold bundleSigma
  rw [Tshift_zero, Smat_zero, Matrix.mul_one, hUU' z]
  abel

lemma bundleU_act
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2)))
    (z : G × G) (j : Fin r) (hj : actDimFn f lam (z.1 - z.2) ≤ j.1) :
    bundleU f U z j = 0 := by
  unfold bundleU
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [frame_inactive_zero f lam U (hUU' z) a j hj, star_zero, zero_mul]

lemma bundleL_act
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2)))
    (z : G × G) (j : Fin r) (hj : actDimFn f lam (z.1 - z.2) ≤ j.1) :
    bundleL U z j = 0 := by
  unfold bundleL
  rw [frame_inactive_zero f lam U (hUU' z) 0 j hj, mul_zero]

lemma bundleSigma_act
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2)))
    (h : G) (z : G × G) (i j : Fin r)
    (hij : actDimFn f lam (z.1 - z.2) ≤ i.1 ∨ actDimFn f lam (z.1 - z.2) ≤ j.1) :
    bundleSigma f lam U h z i j = if i = j then 1 else 0 := by
  unfold bundleSigma
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  have hA0 : ((U (Tshift h z))ᴴ * Smat h * U z) i j = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases hij with hi | hj
    · have hi' : actDimFn f lam ((Tshift h z).1 - (Tshift h z).2) ≤ i.1 := by rwa [Tshift_diff]
      have hrow : ((U (Tshift h z))ᴴ * Smat h) i a = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp only [Matrix.conjTranspose_apply]
        rw [frame_inactive_zero f lam U (hUU' (Tshift h z)) b i hi', star_zero, zero_mul]
      rw [hrow, zero_mul]
    · rw [frame_inactive_zero f lam U (hUU' z) a j hj, mul_zero]
  have hQ0 : actProj (r := r) (actDimFn f lam (z.1 - z.2)) i j = 0 := by
    unfold actProj
    by_cases heq : i = j
    · subst heq
      have hi : actDimFn f lam (z.1 - z.2) ≤ i.1 := hij.elim id id
      simp [Matrix.diagonal_apply_eq, not_lt.mpr hi]
    · simp [Matrix.diagonal_apply_ne _ heq]
  rw [hA0, hQ0, zero_add, sub_zero]

lemma bundle_nondeg [Nonempty G] (hf : ∀ z, ‖f z‖ ≤ 1) (hlam : 0 ≤ lam)
    (hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z)
    (hUU' : ∀ z, (U z)ᴴ * U z = actProj (actDimFn f lam (z.1 - z.2)))
    (F : G × G → Fin r → ℂ)
    (hF_act : ∀ z (j : Fin r), actDimFn f lam (z.1 - z.2) ≤ j.1 → F z j = 0)
    (hF_cov : ∀ h z, F (Tshift h z) = (bundleSigma f lam U h z).mulVec (F z)) :
    (lam ^ 3 * avgR (fun z => vecSq (F z))) ^ 4 ≤
      betaVal (fun z => Complex.ofReal lam * (bundleL U z ⬝ᵥ F z)) := by
  let g : G × G → ℂ := fun z => Complex.ofReal lam * (bundleL U z ⬝ᵥ F z)
  have hUSigma : ∀ h z, U (Tshift h z) * bundleSigma f lam U h z = Smat h * U z := fun h z => by
    unfold bundleSigma
    let Q : Matrix (Fin r) (Fin r) ℂ := actProj (actDimFn f lam (z.1 - z.2))
    have hQ_h : actProj (r := r) (actDimFn f lam ((Tshift h z).1 - (Tshift h z).2)) = Q := by
      rw [Tshift_diff]
    have hUQ_h : U (Tshift h z) * Q = U (Tshift h z) := by
      have := frame_mul_actProj f lam U (hUU' (Tshift h z)); rwa [hQ_h] at this
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hUQ_h, sub_self, add_zero]
    have hS1 : (Smat h)ᴴ * Smat h = 1 := Matrix.mem_unitaryGroup_iff'.mp (Smat_unitary h)
    calc U (Tshift h z) * ((U (Tshift h z))ᴴ * Smat h * U z)
        = (U (Tshift h z) * (U (Tshift h z))ᴴ) * Smat h * U z := by simp only [Matrix.mul_assoc]
      _ = (Smat h * Pmat f lam z * (Smat h)ᴴ) * Smat h * U z := by rw [hUU (Tshift h z), Pmat_Tshift]
      _ = Smat h * (Pmat f lam z * U z) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (Smat h)ᴴ (Smat h), hS1, Matrix.one_mul]
      _ = Smat h * U z := by rw [frame_Pmat_mul f lam U (hUU z) (hUU' z)]
  have hvg : ∀ z : G × G, vVec g z = Complex.ofReal lam • (U z).mulVec (F z) := fun z => by
    ext h
    unfold vVec g bundleL
    rw [hF_cov h z]
    have hdot : (fun j => Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * U (Tshift h z) 0 j) ⬝ᵥ
          (bundleSigma f lam U h z).mulVec (F z) =
        Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
          ((U (Tshift h z) * bundleSigma f lam U h z).mulVec (F z) 0) := by
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [hdot, hUSigma h z, ← Matrix.mulVec_mulVec, Smat_mulVec, zero_add]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real
    have hcancel : Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
        Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne', Real.sqrt_one, Complex.ofReal_one]
    calc Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
            (Complex.ofReal lam * (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * (U z).mulVec (F z) h))
        = (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
            Complex.ofReal (Real.sqrt (Fintype.card G : ℝ))) *
            (Complex.ofReal lam * (U z).mulVec (F z) h) := by ring
      _ = Complex.ofReal lam * (U z).mulVec (F z) h := by rw [hcancel, one_mul]
  have hlb_pt : ∀ z : G × G,
      lam ^ 3 * vecSq (F z) ≤ (star (vVec g z) ⬝ᵥ (Kmat f z).mulVec (vVec g z)).re := fun z => by
    have h1 := Pmat_quadForm_ge_lam f lam z (vVec g z)
    have hPvg : (Pmat f lam z).mulVec (vVec g z) = vVec g z := by
      rw [hvg z, Matrix.mulVec_smul, Matrix.mulVec_mulVec, frame_Pmat_mul f lam U (hUU z) (hUU' z)]
    have hsq_vg : (star (vVec g z) ⬝ᵥ (Pmat f lam z).mulVec (vVec g z)).re = lam ^ 2 * vecSq (F z) := by
      rw [hPvg, ← vecSq_eq_dotProduct, hvg z]
      have hsm : vecSq (Complex.ofReal lam • (U z).mulVec (F z)) =
          lam ^ 2 * vecSq ((U z).mulVec (F z)) := by
        unfold vecSq; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam, mul_pow]
      rw [hsm]
      congr 1
      rw [vecSq_eq_dotProduct, vecSq_eq_dotProduct]
      have hQF : (actProj (actDimFn f lam (z.1 - z.2))).mulVec (F z) = F z := by
        ext j
        rw [actProj, Matrix.mulVec_diagonal]
        by_cases hj : j.1 < actDimFn f lam (z.1 - z.2)
        · simp [hj]
        · simp [hj, hF_act z j (not_lt.mp hj)]
      have hdot : star ((U z).mulVec (F z)) ⬝ᵥ (U z).mulVec (F z) = star (F z) ⬝ᵥ F z := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU' z, hQF]
      rw [hdot]
    rw [hsq_vg] at h1
    linarith
  have hub_t : ∀ t : G,
      (avg (fun z : G × G => star (g z) * g (Tshift t z) * wFn f t z)).re ≤
        Real.sqrt (Real.sqrt (box4 (fun z => g z * star (g (Tshift t z))))) := fun t => by
    have hrew : avg (fun z : G × G => star (g z) * g (Tshift t z) * wFn f t z) =
        avg (fun p : G × G => star (rhoFn f t p) *
          avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))) := by
      unfold wFn
      have h1 : ∀ z : G × G, star (g z) * g (Tshift t z) *
            avg (fun p : G × G => rhoFn f t (p.1, z.2) * rhoFn f t (z.1, p.2) * star (rhoFn f t p)) =
          avg (fun p : G × G => star (rhoFn f t p) *
            ((star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))) := fun z => by
        rw [← avg_mul_left]; congr 1; ext p; ring
      simp_rw [h1]
      rw [avg_comm]
      congr 1; ext p
      rw [avg_mul_left]
    have hnorm : ‖avg (fun z : G × G => star (g z) * g (Tshift t z) * wFn f t z)‖ ≤
        Real.sqrt (Real.sqrt (box4 (fun z => g z * star (g (Tshift t z))))) := by
      rw [hrew]
      calc ‖avg (fun p : G × G => star (rhoFn f t p) *
              avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2)))‖
          ≤ avgR (fun p : G × G => ‖star (rhoFn f t p) *
              avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))‖) :=
            norm_avg_le _
        _ ≤ Real.sqrt (Real.sqrt (box4 (fun z => g z * star (g (Tshift t z))))) := by
            refine avgR_le_const fun p => ?_
            rw [norm_mul, norm_star]
            have hpb := box4_pair_bound (fun z : G × G => star (g z) * g (Tshift t z))
              (u := fun a => rhoFn f t (a, p.2)) (v := fun b => rhoFn f t (p.1, b))
              (fun a => norm_rhoFn_le_one hf t _) (fun b => norm_rhoFn_le_one hf t _)
            have hconj : box4 (fun z : G × G => star (g z) * g (Tshift t z)) =
                box4 (fun z : G × G => g z * star (g (Tshift t z))) := by
              have hfun : (fun z : G × G => star (g z) * g (Tshift t z)) =
                  (fun z => star (g z * star (g (Tshift t z)))) := by
                ext z
                rw [star_mul (g z) (star (g (Tshift t z))), star_star, mul_comm]
              rw [hfun, box4_conj]
            rw [hconj] at hpb
            have h2 : ‖avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))‖ ^ 2 ≤
                Real.sqrt (box4 (fun z => g z * star (g (Tshift t z)))) := by
              refine Real.le_sqrt_of_sq_le ?_
              calc (‖avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))‖ ^ 2) ^ 2
                  = ‖avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))‖ ^ 4 := by ring
                _ ≤ box4 (fun z => g z * star (g (Tshift t z))) := hpb
            have h1 : ‖avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))‖ ≤
                Real.sqrt (Real.sqrt (box4 (fun z => g z * star (g (Tshift t z))))) :=
              Real.le_sqrt_of_sq_le h2
            calc ‖rhoFn f t p‖ * ‖avg (fun z : G × G => (star (g z) * g (Tshift t z)) * rhoFn f t (z.1, p.2) * rhoFn f t (p.1, z.2))‖
                ≤ 1 * Real.sqrt (Real.sqrt (box4 (fun z => g z * star (g (Tshift t z))))) :=
                  mul_le_mul (norm_rhoFn_le_one hf t p) h1 (norm_nonneg _) (by norm_num)
              _ = _ := one_mul _
    exact (Complex.re_le_norm _).trans hnorm
  have hchain : lam ^ 3 * avgR (fun z => vecSq (F z)) ≤
      avgR (fun t : G => Real.sqrt (Real.sqrt (box4 (fun z => g z * star (g (Tshift t z)))))) := by
    calc lam ^ 3 * avgR (fun z => vecSq (F z))
        = avgR (fun z => lam ^ 3 * vecSq (F z)) := (avgR_mul_left _ _).symm
      _ ≤ avgR (fun z => (star (vVec g z) ⬝ᵥ (Kmat f z).mulVec (vVec g z)).re) := avgR_mono hlb_pt
      _ = (avg (fun z => star (vVec g z) ⬝ᵥ (Kmat f z).mulVec (vVec g z))).re := (avg_re _).symm
      _ = (avg (fun t : G => avg (fun z : G × G => star (g z) * g (Tshift t z) * wFn f t z))).re := by
          rw [avg_quadForm_Kmat_eq_avg]
      _ = avgR (fun t : G => (avg (fun z : G × G => star (g z) * g (Tshift t z) * wFn f t z)).re) := avg_re _
      _ ≤ avgR (fun t : G => Real.sqrt (Real.sqrt (box4 (fun z => g z * star (g (Tshift t z)))))) :=
          avgR_mono hub_t
  let b : G → ℝ := fun t => box4 (fun z => g z * star (g (Tshift t z)))
  have hb_nn : ∀ t, 0 ≤ b t := fun t => box4_nonneg _
  have hcs1 : avgR (fun t => Real.sqrt (Real.sqrt (b t))) ≤
      Real.sqrt (avgR (fun t => Real.sqrt (b t))) := by
    have h := avgR_mul_le_sqrt (fun t => Real.sqrt (Real.sqrt (b t))) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, avgR_const, Real.sqrt_one] at h
    have hsq : ∀ t, (Real.sqrt (Real.sqrt (b t))) ^ 2 = Real.sqrt (b t) := fun t =>
      Real.sq_sqrt (Real.sqrt_nonneg _)
    simp_rw [hsq] at h; exact h
  have hcs2 : avgR (fun t => Real.sqrt (b t)) ≤ Real.sqrt (betaVal g) := by
    have h := avgR_mul_le_sqrt (fun t => Real.sqrt (b t)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, avgR_const, Real.sqrt_one] at h
    have hsq : ∀ t, (Real.sqrt (b t)) ^ 2 = b t := fun t => Real.sq_sqrt (hb_nn t)
    simp_rw [hsq] at h; exact h
  have hnn : 0 ≤ lam ^ 3 * avgR (fun z => vecSq (F z)) :=
    mul_nonneg (pow_nonneg hlam 3) (avgR_nonneg fun _ => vecSq_nonneg _)
  have hsq1 : (lam ^ 3 * avgR (fun z => vecSq (F z))) ^ 2 ≤ avgR (fun t => Real.sqrt (b t)) := by
    calc (lam ^ 3 * avgR (fun z => vecSq (F z))) ^ 2
        ≤ (Real.sqrt (avgR (fun t => Real.sqrt (b t)))) ^ 2 :=
          pow_le_pow_left₀ hnn (hchain.trans hcs1) 2
      _ = avgR (fun t => Real.sqrt (b t)) :=
          Real.sq_sqrt (avgR_nonneg fun _ => Real.sqrt_nonneg _)
  calc (lam ^ 3 * avgR (fun z => vecSq (F z))) ^ 4
      = ((lam ^ 3 * avgR (fun z => vecSq (F z))) ^ 2) ^ 2 := by ring
    _ ≤ (Real.sqrt (betaVal g)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) (hsq1.trans hcs2) 2
    _ = betaVal g := Real.sq_sqrt (betaVal_nonneg g)

end ExactFromFrame

end SpectralAndExactBundle

section CutoffAndCalculus

noncomputable def chiFn (lam v x : ℝ) : ℝ :=
  min 1 (max 0 ((x - (lam - v)) / (2 * v)))

noncomputable def psiFn (lam v x : ℝ) : ℝ :=
  if x = 0 then 0 else chiFn lam v x / x

noncomputable def phiFn (lam v x : ℝ) : ℝ :=
  if x = 0 then 0 else psiFn lam v x / x

lemma chiFn_nonneg (lam v x : ℝ) : 0 ≤ chiFn lam v x := by
  unfold chiFn; exact le_min (by norm_num) (le_max_left _ _)

lemma chiFn_le_one (lam v x : ℝ) : chiFn lam v x ≤ 1 := by
  unfold chiFn; exact min_le_left _ _

lemma chiFn_eq_zero_of_le {lam v x : ℝ} (hv : 0 < v) (hx : x ≤ lam - v) :
    chiFn lam v x = 0 := by
  unfold chiFn
  have h1 : (x - (lam - v)) / (2 * v) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left h1, min_eq_right (by norm_num)]

lemma chiFn_eq_one_of_ge {lam v x : ℝ} (hv : 0 < v) (hx : lam + v ≤ x) :
    chiFn lam v x = 1 := by
  unfold chiFn
  have h1 : 1 ≤ (x - (lam - v)) / (2 * v) := by
    rw [le_div_iff₀ (by linarith : 0 < 2 * v)]; linarith
  have h0 : 0 ≤ (x - (lam - v)) / (2 * v) := by linarith
  rw [max_eq_right h0, min_eq_left h1]

lemma chiFn_lipschitz {lam v : ℝ} (hv : 0 < v) (x y : ℝ) :
    |chiFn lam v x - chiFn lam v y| ≤ (2 * v)⁻¹ * |x - y| := by
  have hmin : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := fun a b c => by
    rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
    · rw [min_eq_left hca, min_eq_left hcb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hca, min_eq_right hbc, abs_of_nonneg (by linarith)]
      exact (by linarith : c - b ≤ a - b).trans (le_abs_self _)
    · rw [min_eq_right hac, min_eq_left hcb, abs_of_nonpos (by linarith)]
      exact (by linarith : -(a - c) ≤ -(a - b)).trans (neg_le_abs _)
    · rw [min_eq_right hac, min_eq_right hbc]
  have hmax : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := fun a b c => by
    rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
    · rw [max_eq_right hca, max_eq_right hcb]
    · rw [max_eq_right hca, max_eq_left hbc, abs_of_nonneg (by linarith)]
      exact (by linarith : a - c ≤ a - b).trans (le_abs_self _)
    · rw [max_eq_left hac, max_eq_right hcb, abs_of_nonpos (by linarith)]
      exact (by linarith : -(c - b) ≤ -(a - b)).trans (neg_le_abs _)
    · rw [max_eq_left hac, max_eq_left hbc, sub_self, abs_zero]; exact abs_nonneg _
  unfold chiFn
  calc |min 1 (max 0 ((x - (lam - v)) / (2 * v))) - min 1 (max 0 ((y - (lam - v)) / (2 * v)))|
      ≤ |max 0 ((x - (lam - v)) / (2 * v)) - max 0 ((y - (lam - v)) / (2 * v))| := hmin _ _ 1
    _ ≤ |(x - (lam - v)) / (2 * v) - (y - (lam - v)) / (2 * v)| := hmax _ _ 0
    _ = |(2 * v)⁻¹ * (x - y)| := by congr 1; ring
    _ = (2 * v)⁻¹ * |x - y| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]

lemma psiFn_eq_zero_of_le {lam v x : ℝ} (hv : 0 < v) (hx : x ≤ lam - v) :
    psiFn lam v x = 0 := by
  unfold psiFn
  split_ifs with h0
  · rfl
  · rw [chiFn_eq_zero_of_le hv hx, zero_div]

lemma phiFn_eq_zero_of_le {lam v x : ℝ} (hv : 0 < v) (hx : x ≤ lam - v) :
    phiFn lam v x = 0 := by
  unfold phiFn
  split_ifs with h0
  · rfl
  · rw [psiFn_eq_zero_of_le hv hx, zero_div]

lemma psiFn_nonneg {lam v : ℝ} (hv : 0 < v) (ha : 0 < lam - v) (x : ℝ) :
    0 ≤ psiFn lam v x := by
  by_cases hx : x ≤ lam - v
  · rw [psiFn_eq_zero_of_le hv hx]
  · push Not at hx
    unfold psiFn
    rw [if_neg (by linarith : x ≠ 0)]
    exact div_nonneg (chiFn_nonneg lam v x) (by linarith)

lemma psiFn_le {lam v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) (ha : a₀ ≤ lam - v) (x : ℝ) :
    psiFn lam v x ≤ a₀⁻¹ := by
  by_cases hx : x ≤ lam - v
  · rw [psiFn_eq_zero_of_le hv hx]; exact inv_nonneg.mpr ha₀.le
  · push Not at hx
    unfold psiFn
    rw [if_neg (by linarith : x ≠ 0)]
    have hxpos : 0 < x := by linarith
    calc chiFn lam v x / x ≤ 1 / x := div_le_div_of_nonneg_right (chiFn_le_one lam v x) hxpos.le
      _ = x⁻¹ := one_div x
      _ ≤ a₀⁻¹ := inv_anti₀ ha₀ (by linarith)

lemma phiFn_abs_le {lam v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) (ha : a₀ ≤ lam - v) (x : ℝ) :
    |phiFn lam v x| ≤ a₀⁻¹ ^ 2 := by
  by_cases hx : x ≤ lam - v
  · rw [phiFn_eq_zero_of_le hv hx, abs_zero]; exact sq_nonneg _
  · push Not at hx
    unfold phiFn
    rw [if_neg (by linarith : x ≠ 0)]
    have hxpos : 0 < x := by linarith
    have hnn : 0 ≤ psiFn lam v x / x :=
      div_nonneg (psiFn_nonneg hv (by linarith) x) hxpos.le
    rw [abs_of_nonneg hnn]
    calc psiFn lam v x / x ≤ a₀⁻¹ / x := div_le_div_of_nonneg_right (psiFn_le hv ha₀ ha x) hxpos.le
      _ = a₀⁻¹ * x⁻¹ := div_eq_mul_inv _ _
      _ ≤ a₀⁻¹ * a₀⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ ha₀ (by linarith)) (inv_nonneg.mpr ha₀.le)
      _ = a₀⁻¹ ^ 2 := (sq _).symm

lemma div_fn_lipschitz {g : ℝ → ℝ} {a a₀ M L : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ a)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hg0 : ∀ x ≤ a, g x = 0) (hg_bd : ∀ x, |g x| ≤ M)
    (hg_lip : ∀ x y, |g x - g y| ≤ L * |x - y|) (x y : ℝ) :
    |(if x = 0 then (0 : ℝ) else g x / x) - (if y = 0 then (0 : ℝ) else g y / y)| ≤
      (L * a₀⁻¹ + M * a₀⁻¹ ^ 2) * |x - y| := by
  let f : ℝ → ℝ := fun t => if t = 0 then 0 else g t / t
  change |f x - f y| ≤ (L * a₀⁻¹ + M * a₀⁻¹ ^ 2) * |x - y|
  have hf0 : ∀ t ≤ a, f t = 0 := fun t ht => by
    dsimp only [f]; split_ifs with h0
    · rfl
    · rw [hg0 t ht, zero_div]
  have hone : ∀ u w : ℝ, a ≤ u → u ≤ w →
      |f u - f w| ≤ (L * a₀⁻¹ + M * a₀⁻¹ ^ 2) * |u - w| := by
    intro u w hu huw
    have hupos : 0 < u := by linarith
    have hwpos : 0 < w := by linarith
    have hfu : f u = g u / u := if_neg hupos.ne'
    have hfw : f w = g w / w := if_neg hwpos.ne'
    rw [hfu, hfw]
    have hsplit : g u / u - g w / w = (g u - g w) / u + g w * ((w - u) / (u * w)) := by
      field_simp [hupos.ne', hwpos.ne']; ring
    rw [hsplit]
    have h1 : |(g u - g w) / u| ≤ L * a₀⁻¹ * |u - w| := by
      rw [abs_div, abs_of_pos hupos, div_eq_mul_inv]
      calc |g u - g w| * u⁻¹ ≤ (L * |u - w|) * a₀⁻¹ :=
            mul_le_mul (hg_lip u w) (inv_anti₀ ha₀ (by linarith)) (inv_nonneg.mpr hupos.le)
              (mul_nonneg hL (abs_nonneg _))
        _ = L * a₀⁻¹ * |u - w| := by ring
    have h2 : |g w * ((w - u) / (u * w))| ≤ M * a₀⁻¹ ^ 2 * |u - w| := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hupos hwpos), abs_sub_comm w u, div_eq_mul_inv]
      have hinv : (u * w)⁻¹ ≤ a₀⁻¹ ^ 2 := by
        rw [mul_inv, sq]
        exact mul_le_mul (inv_anti₀ ha₀ (by linarith)) (inv_anti₀ ha₀ (by linarith))
          (inv_nonneg.mpr hwpos.le) (inv_nonneg.mpr ha₀.le)
      calc |g w| * (|u - w| * (u * w)⁻¹)
          ≤ M * (|u - w| * a₀⁻¹ ^ 2) :=
            mul_le_mul (hg_bd w)
              (mul_le_mul_of_nonneg_left hinv (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (mul_pos hupos hwpos).le)) hM
        _ = M * a₀⁻¹ ^ 2 * |u - w| := by ring
    calc |(g u - g w) / u + g w * ((w - u) / (u * w))|
        ≤ |(g u - g w) / u| + |g w * ((w - u) / (u * w))| := abs_add_le _ _
      _ ≤ L * a₀⁻¹ * |u - w| + M * a₀⁻¹ ^ 2 * |u - w| := add_le_add h1 h2
      _ = (L * a₀⁻¹ + M * a₀⁻¹ ^ 2) * |u - w| := by ring
  have hord : ∀ u w : ℝ, u ≤ w → |f u - f w| ≤ (L * a₀⁻¹ + M * a₀⁻¹ ^ 2) * |u - w| := by
    intro u w huw
    have hK_nn : 0 ≤ L * a₀⁻¹ + M * a₀⁻¹ ^ 2 := by positivity
    by_cases hw : w ≤ a
    · rw [hf0 u (huw.trans hw), hf0 w hw, sub_self, abs_zero]
      exact mul_nonneg hK_nn (abs_nonneg _)
    · push Not at hw
      by_cases hu : a ≤ u
      · exact hone u w hu huw
      · push Not at hu
        rw [hf0 u hu.le, ← hf0 a le_rfl]
        have hstep := hone a w le_rfl hw.le
        have hdist : |a - w| ≤ |u - w| := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact hstep.trans (mul_le_mul_of_nonneg_left hdist hK_nn)
  rcases le_total x y with hxy | hyx
  · exact hord x y hxy
  · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]
    exact hord y x hyx

lemma psiFn_lipschitz {lam v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) (ha : a₀ ≤ lam - v) (x y : ℝ) :
    |psiFn lam v x - psiFn lam v y| ≤ ((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * |x - y| := by
  have h := div_fn_lipschitz (g := chiFn lam v) (a := lam - v) (a₀ := a₀)
    (M := 1) (L := (2 * v)⁻¹) ha₀ ha (by norm_num) (inv_nonneg.mpr (by linarith))
    (fun t ht => chiFn_eq_zero_of_le hv ht)
    (fun t => by rw [abs_of_nonneg (chiFn_nonneg lam v t)]; exact chiFn_le_one lam v t)
    (chiFn_lipschitz hv) x y
  simpa [psiFn, one_mul] using h

lemma phiFn_lipschitz {lam v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) (ha : a₀ ≤ lam - v) (x y : ℝ) :
    |phiFn lam v x - phiFn lam v y| ≤
      (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * |x - y| := by
  have hL_nn : 0 ≤ (2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2 := by positivity
  have h := div_fn_lipschitz (g := psiFn lam v) (a := lam - v) (a₀ := a₀)
    (M := a₀⁻¹) (L := (2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) ha₀ ha (inv_nonneg.mpr ha₀.le) hL_nn
    (fun t ht => psiFn_eq_zero_of_le hv ht)
    (fun t => by rw [abs_of_nonneg (psiFn_nonneg hv (by linarith) t)]; exact psiFn_le hv ha₀ ha t)
    (psiFn_lipschitz hv ha₀ ha) x y
  have hrhs : ((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ * a₀⁻¹ ^ 2 =
      ((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3 := by ring
  rw [hrhs] at h
  exact h

section SpectralPigeonhole

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def BadSpec (f : G × G → ℂ) (lam v : ℝ) (z : G × G) : Prop :=
  ∃ i : G, lam - v ≤ (Kmat_posSemidef f z).isHermitian.eigenvalues i ∧
           (Kmat_posSemidef f z).isHermitian.eigenvalues i ≤ lam + v

lemma exists_good_cutoff [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {r M_cut : ℕ} (hr : 8 / δ ≤ (r : ℝ)) (hM : 1 ≤ M_cut) :
    let v : ℝ := δ / (32 * (M_cut : ℝ))
    ∃ lam : ℝ,
      δ / 8 ≤ lam - v ∧ δ / 8 ≤ lam ∧ lam ≤ δ / 4 ∧
      avgR (fun z : G × G => if BadSpec f lam v z then (1 : ℝ) else 0) ≤ (r : ℝ) / (M_cut : ℝ) := by
  intro v
  have hM_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv_pos : 0 < v := div_pos hδ (by positivity)
  have : Nonempty (Fin M_cut) := ⟨⟨0, by omega⟩⟩
  let lamAt : Fin M_cut → ℝ := fun t => δ / 8 + (4 * (t.1 : ℝ) + 2) * v
  have hlo : ∀ t : Fin M_cut, δ / 8 ≤ lamAt t - v := fun t => by
    dsimp only [lamAt]
    have hnn : 0 ≤ (4 * (t.1 : ℝ) + 1) * v := by positivity
    linarith
  have hhi : ∀ t : Fin M_cut, lamAt t + v ≤ δ / 4 := fun t => by
    dsimp only [lamAt, v]
    have ht : (t.1 : ℝ) + 1 ≤ (M_cut : ℝ) := by exact_mod_cast t.2
    have h4 : (4 * (t.1 : ℝ) + 3) * (δ / (32 * (M_cut : ℝ))) ≤ (4 * (M_cut : ℝ)) * (δ / (32 * (M_cut : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le (by positivity))
    have hsimp : 4 * (M_cut : ℝ) * (δ / (32 * (M_cut : ℝ))) = δ / 8 := by
      field_simp [hM_pos.ne']; ring
    linarith
  have hdisj : ∀ t₁ t₂ : Fin M_cut, t₁ ≠ t₂ →
      ∀ x : ℝ, ¬ ((lamAt t₁ - v ≤ x ∧ x ≤ lamAt t₁ + v) ∧ (lamAt t₂ - v ≤ x ∧ x ≤ lamAt t₂ + v)) := by
    intro t₁ t₂ hne x ⟨h1, h2⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (t₁.1 : ℝ) + 1 ≤ (t₂.1 : ℝ) := by exact_mod_cast hlt
      dsimp only [lamAt] at h1 h2
      nlinarith
    · have hle : (t₂.1 : ℝ) + 1 ≤ (t₁.1 : ℝ) := by exact_mod_cast hgt
      dsimp only [lamAt] at h1 h2
      nlinarith
  have hpoint : ∀ z : G × G,
      avgR (fun t : Fin M_cut => if BadSpec f (lamAt t) v z then (1 : ℝ) else 0) ≤ (r : ℝ) / (M_cut : ℝ) := by
    intro z
    let Sz : Finset G := Finset.univ.filter (fun i : G => δ / 8 ≤ (Kmat_posSemidef f z).isHermitian.eigenvalues i)
    let Bz : Finset (Fin M_cut) := Finset.univ.filter (fun t : Fin M_cut => BadSpec f (lamAt t) v z)
    have hSz_card : (Sz.card : ℝ) ≤ (r : ℝ) := by
      have htr : (Kmat f z).trace.re = ∑ i : G, (Kmat_posSemidef f z).isHermitian.eigenvalues i := by
        have h := hermMap_trace_re id (Kmat_posSemidef f z).isHermitian
        simpa [hermMap_id] using h
      have h1 : (δ / 8) * (Sz.card : ℝ) ≤ 1 := by
        calc (δ / 8) * (Sz.card : ℝ)
            = ∑ _i ∈ Sz, (δ / 8) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ Sz, (Kmat_posSemidef f z).isHermitian.eigenvalues i :=
              Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : G, (Kmat_posSemidef f z).isHermitian.eigenvalues i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun i _ _ => (Kmat_posSemidef f z).eigenvalues_nonneg i
          _ = (Kmat f z).trace.re := htr.symm
          _ ≤ 1 := Kmat_trace_re_le_one hf z
      have h2 : (Sz.card : ℝ) ≤ 8 / δ := by
        rw [le_div_iff₀ hδ]; linarith
      exact h2.trans hr
    let pick : Fin M_cut → G := fun t =>
      if h : BadSpec f (lamAt t) v z then Classical.choose h else Classical.arbitrary G
    have hBz_le : Bz.card ≤ Sz.card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro t ht
        have hbad : BadSpec f (lamAt t) v z := (Finset.mem_filter.mp ht).2
        have hspec := Classical.choose_spec hbad
        simp only [pick, dif_pos hbad, Finset.mem_coe, Sz, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hlo t).trans hspec.1
      · intro t₁ ht₁ t₂ ht₂ heq
        by_contra hne
        have hb₁ : BadSpec f (lamAt t₁) v z := (Finset.mem_filter.mp ht₁).2
        have hb₂ : BadSpec f (lamAt t₂) v z := (Finset.mem_filter.mp ht₂).2
        have hs₁ := Classical.choose_spec hb₁
        have hs₂ := Classical.choose_spec hb₂
        simp only [pick, dif_pos hb₁, dif_pos hb₂] at heq
        rw [heq] at hs₁
        exact hdisj t₁ t₂ hne _ ⟨hs₁, hs₂⟩
    unfold avgR
    rw [Fintype.card_fin, ← div_eq_inv_mul]
    have hsum : (∑ t : Fin M_cut, if BadSpec f (lamAt t) v z then (1 : ℝ) else 0) = (Bz.card : ℝ) := by
      simp [Bz, Finset.sum_boole]
    rw [hsum]
    have hcard_le : (Bz.card : ℝ) ≤ (r : ℝ) := (Nat.cast_le.mpr hBz_le).trans hSz_card
    exact div_le_div_of_nonneg_right hcard_le hM_pos.le
  have havg : avgR (fun t : Fin M_cut => avgR (fun z : G × G => if BadSpec f (lamAt t) v z then (1 : ℝ) else 0)) ≤
      (r : ℝ) / (M_cut : ℝ) := by
    rw [avgR_comm]
    exact avgR_le_const hpoint
  obtain ⟨t₀, ht₀⟩ := exists_le_avgR
    (fun t : Fin M_cut => avgR (fun z : G × G => if BadSpec f (lamAt t) v z then (1 : ℝ) else 0))
  refine ⟨lamAt t₀, hlo t₀, by linarith [hlo t₀], by linarith [hhi t₀], ht₀.trans havg⟩

lemma Pmat_eq_hermMap_chi {f : G × G → ℂ} {lam v : ℝ} (hv : 0 < v) {z : G × G}
    (hgood : ¬ BadSpec f lam v z) :
    Pmat f lam z = hermMap (chiFn lam v) (Kmat_posSemidef f z).isHermitian := by
  unfold Pmat hermMap
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    congr 1
    by_cases hlt : lam < (Kmat_posSemidef f z).isHermitian.eigenvalues i
    · have hge : lam + v ≤ (Kmat_posSemidef f z).isHermitian.eigenvalues i := by
        by_contra hneg; push Not at hneg
        exact hgood ⟨i, by linarith, hneg.le⟩
      rw [if_pos hlt, chiFn_eq_one_of_ge hv hge]
    · have hle : (Kmat_posSemidef f z).isHermitian.eigenvalues i ≤ lam - v := by
        by_contra hneg; push Not at hneg
        exact hgood ⟨i, hneg.le, by linarith⟩
      rw [if_neg hlt, chiFn_eq_zero_of_le hv hle]
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma Pker_eq_Kop_form [Nonempty G] {f : G × G → ℂ} {lam v : ℝ} (hv : 0 < v) (ha : 0 < lam - v)
    {z : G × G} (hgood : ¬ BadSpec f lam v z) (i j : G) :
    Pker f lam z i j =
      star (xiCol f z i) ⬝ᵥ (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian).mulVec (xiCol f z j) := by
  have hchi0 : chiFn lam v 0 = 0 := chiFn_eq_zero_of_le hv ha.le
  have hsv := svd_hermMap_eq (xiMat f z) hchi0
  have hPeq : Pmat f lam z = (xiMat f z)ᴴ * hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian * xiMat f z := by
    rw [Pmat_eq_hermMap_chi hv hgood]
    exact hsv.symm
  unfold Pker
  rw [hPeq]
  have hentry : ((xiMat f z)ᴴ * hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian * xiMat f z) i j =
      Complex.ofReal ((Fintype.card G : ℝ)⁻¹) *
        (star (xiCol f z i) ⬝ᵥ (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian).mulVec (xiCol f z j)) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, xiMat,
               Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
               Finset.sum_mul, Finset.mul_sum]
    have hsq : Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
        Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) =
        Complex.ofReal ((Fintype.card G : ℝ)⁻¹) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    calc Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * (starRingEnd ℂ) (xiCol f z i p) *
            hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian p q *
            (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) * xiCol f z j q)
        = (Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹)) *
            Complex.ofReal (Real.sqrt ((Fintype.card G : ℝ)⁻¹))) *
            ((starRingEnd ℂ) (xiCol f z i p) *
              (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian p q * xiCol f z j q)) := by ring
      _ = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) *
            ((starRingEnd ℂ) (xiCol f z i p) *
              (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian p q * xiCol f z j q)) := by
            rw [hsq]
  rw [hentry, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (card_pos_real (α := G)).ne',
      Complex.ofReal_one, one_mul]

end SpectralPigeonhole

end CutoffAndCalculus

section RandomGridBasis

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

noncomputable def covMat {J : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G) (z : G × G) :
    Matrix G G ℂ :=
  fun a b => Complex.ofReal ((J : ℝ)⁻¹) * ∑ j : Fin J, cVec f lam z (k j) a * star (cVec f lam z (k j) b)

lemma exists_good_cov_shifts [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) {r J : ℕ} (hr : lam⁻¹ ≤ (r : ℝ)) (hJ : 1 ≤ J) :
    ∃ k : Fin J → G,
      avgR (fun z : G × G => frobSq (covMat f lam k z - Pmat f lam z)) ≤ (r : ℝ) ^ 2 / (J : ℝ) := by
  let μ : (G × G) × (G × G) → ℝ := fun _ => (Fintype.card (G × G) : ℝ)⁻¹
  have hμ : ∀ p, 0 ≤ μ p := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  let X : G → (G × G) × (G × G) → ℂ := fun k p => cVec f lam p.1 k p.2.1 * star (cVec f lam p.1 k p.2.2)
  have hB : avgR (fun k : G => ∑ p : (G × G) × (G × G), μ p * ‖X k p‖ ^ 2) ≤ (r : ℝ) ^ 2 := by
    refine avgR_le_const fun k => ?_
    have hrew : ∑ p : (G × G) × (G × G), μ p * ‖X k p‖ ^ 2 =
        avgR (fun z : G × G => (vecSq (cVec f lam z k)) ^ 2) := by
      rw [Fintype.sum_prod_type]
      unfold avgR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      unfold vecSq
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [X]
      rw [norm_mul, norm_star, mul_pow]
    rw [hrew]
    refine avgR_le_const fun z => ?_
    have hc := (cVec_vecSq_le hf hlam z k).trans hr
    exact pow_le_pow_left₀ (vecSq_nonneg _) hc 2
  obtain ⟨k, hk⟩ := sample_hilbert_avg μ hμ X hB hJ
  refine ⟨k, ?_⟩
  have heq : avgR (fun z : G × G => frobSq (covMat f lam k z - Pmat f lam z)) =
      ∑ p : (G × G) × (G × G),
        μ p * ‖Complex.ofReal ((J : ℝ)⁻¹) * (∑ t : Fin J, X (k t) p) - avg (fun k' => X k' p)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    unfold avgR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    unfold frobSq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have havg : avg (fun k' : G => X k' (z, (a, b))) = Pmat f lam z a b := cVec_avg_outer f lam z a b
    rw [havg]
    rfl
  rw [heq]
  exact hk

lemma goodCov_exists_large_ip {J : ℕ} (hJ : 1 ≤ J) {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {z : G × G} (hcov : frobSq (covMat f lam k z - Pmat f lam z) ≤ 1 / 4)
    {u : G → ℂ} (huP : (Pmat f lam z).mulVec u = u) (hu1 : vecSq u = 1) :
    ∃ j₀ : Fin J, 1 / Real.sqrt 2 ≤ ‖star u ⬝ᵥ cVec f lam z (k j₀)‖ := by
  have : Nonempty (Fin J) := ⟨⟨0, by omega⟩⟩
  have hnu : vecNorm u = 1 := by unfold vecNorm; rw [hu1, Real.sqrt_one]
  have hP1 : (star u ⬝ᵥ (Pmat f lam z).mulVec u).re = 1 := by
    rw [huP, ← vecSq_eq_dotProduct, hu1]
  have hdiff : |(star u ⬝ᵥ (covMat f lam k z - Pmat f lam z).mulVec u).re| ≤ 1 / 2 := by
    have hst : vecNorm (star u) = vecNorm u := by unfold vecNorm vecSq; simp
    have hfn : frobNorm (covMat f lam k z - Pmat f lam z) ≤ 1 / 2 := by
      unfold frobNorm
      have : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_le_sqrt hcov
    calc |(star u ⬝ᵥ (covMat f lam k z - Pmat f lam z).mulVec u).re|
        ≤ ‖star u ⬝ᵥ (covMat f lam k z - Pmat f lam z).mulVec u‖ := Complex.abs_re_le_norm _
      _ ≤ vecNorm (star u) * vecNorm ((covMat f lam k z - Pmat f lam z).mulVec u) :=
          norm_dotProduct_le_vecNorm _ _
      _ = vecNorm ((covMat f lam k z - Pmat f lam z).mulVec u) := by rw [hst, hnu, one_mul]
      _ ≤ frobNorm (covMat f lam k z - Pmat f lam z) * vecNorm u := vecNorm_mulVec_le_frobNorm _ _
      _ ≤ (1 / 2) * 1 := by rw [hnu]; exact mul_le_mul_of_nonneg_right hfn (by norm_num)
      _ = 1 / 2 := mul_one _
  have hlb : 1 / 2 ≤ (star u ⬝ᵥ (covMat f lam k z).mulVec u).re := by
    have hsub : (star u ⬝ᵥ (covMat f lam k z - Pmat f lam z).mulVec u).re =
        (star u ⬝ᵥ (covMat f lam k z).mulVec u).re - (star u ⬝ᵥ (Pmat f lam z).mulVec u).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have hab := (abs_le.mp hdiff).1
    linarith
  have hquad : (star u ⬝ᵥ (covMat f lam k z).mulVec u).re =
      avgR (fun j : Fin J => ‖star u ⬝ᵥ cVec f lam z (k j)‖ ^ 2) := by
    have h1 : star u ⬝ᵥ (covMat f lam k z).mulVec u =
        Complex.ofReal ((J : ℝ)⁻¹) * ∑ j : Fin J,
          (star u ⬝ᵥ cVec f lam z (k j)) * star (star u ⬝ᵥ cVec f lam z (k j)) := by
      have hlhs : star u ⬝ᵥ (covMat f lam k z).mulVec u =
          ∑ a : G, ∑ b : G, ∑ j : Fin J,
            Complex.ofReal ((J : ℝ)⁻¹) * ((star (u a) * cVec f lam z (k j) a) * (u b * star (cVec f lam z (k j) b))) := by
        simp only [dotProduct, Matrix.mulVec, covMat, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      have hrhs : Complex.ofReal ((J : ℝ)⁻¹) * ∑ j : Fin J,
            (star u ⬝ᵥ cVec f lam z (k j)) * star (star u ⬝ᵥ cVec f lam z (k j)) =
          ∑ j : Fin J, ∑ a : G, ∑ b : G,
            Complex.ofReal ((J : ℝ)⁻¹) * ((star (u a) * cVec f lam z (k j) a) * (u b * star (cVec f lam z (k j) b))) := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hlhs, hrhs]
      calc ∑ a : G, ∑ b : G, ∑ j : Fin J,
              Complex.ofReal ((J : ℝ)⁻¹) * ((star (u a) * cVec f lam z (k j) a) * (u b * star (cVec f lam z (k j) b)))
          = ∑ a : G, ∑ j : Fin J, ∑ b : G,
              Complex.ofReal ((J : ℝ)⁻¹) * ((star (u a) * cVec f lam z (k j) a) * (u b * star (cVec f lam z (k j) b))) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ j : Fin J, ∑ a : G, ∑ b : G,
              Complex.ofReal ((J : ℝ)⁻¹) * ((star (u a) * cVec f lam z (k j) a) * (u b * star (cVec f lam z (k j) b))) :=
            Finset.sum_comm
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    unfold avgR
    rw [Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hquad] at hlb
  obtain ⟨j₀, hj₀⟩ := exists_ge_avgR (fun j : Fin J => ‖star u ⬝ᵥ cVec f lam z (k j)‖ ^ 2)
  refine ⟨j₀, ?_⟩
  have hsq : (1 / Real.sqrt 2) ^ 2 ≤ ‖star u ⬝ᵥ cVec f lam z (k j₀)‖ ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    exact hlb.trans hj₀
  have h1 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  nlinarith [norm_nonneg (star u ⬝ᵥ cVec f lam z (k j₀))]

lemma exists_unit_normal (f : G × G → ℂ) (lam : ℝ) (z : G × G)
    (l : Fin (specCard f lam z))
    (others : {l' : Fin (specCard f lam z) // l' ≠ l} → G → ℂ) :
    ∃ u : G → ℂ,
      (Pmat f lam z).mulVec u = u ∧
      vecSq u = 1 ∧
      ∀ l' : {l' : Fin (specCard f lam z) // l' ≠ l}, star u ⬝ᵥ others l' = 0 := by
  let m := specCard f lam z
  let B : Matrix G (Fin m) ℂ := fallbackFrame f lam z
  let Φ : (Fin m → ℂ) →ₗ[ℂ] ({l' : Fin m // l' ≠ l} → ℂ) :=
    { toFun := fun c l' => star (others l') ⬝ᵥ B.mulVec c
      map_add' := fun c₁ c₂ => by
        ext l'; simp only [Pi.add_apply, Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun a c => by
        ext l'; simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, dotProduct_smul] }
  have hdom : Module.finrank ℂ (Fin m → ℂ) = m := by rw [Module.finrank_pi, Fintype.card_fin]
  have hcod : Module.finrank ℂ ({l' : Fin m // l' ≠ l} → ℂ) = m - 1 := by
    rw [Module.finrank_pi]
    have hcard : Fintype.card {l' : Fin m // l' ≠ l} = (Finset.univ.erase l).card := by
      rw [Fintype.card_subtype]
      congr 1; ext x; simp [Finset.mem_erase]
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 : Module.finrank ℂ (LinearMap.range Φ) ≤ m - 1 :=
      (Submodule.finrank_le _).trans hcod.le
    have hm_pos : 0 < m := Fin.pos l
    omega
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hc_pos : 0 < vecNorm c := by
    rcases lt_or_eq_of_le (vecNorm_nonneg c) with hpos | h0
    · exact hpos
    · exfalso; apply hc_ne; ext t
      have hsq : vecSq c = 0 := by rw [← vecNorm_sq, ← h0]; norm_num
      have ht : ‖c t‖ ^ 2 ≤ vecSq c :=
        Finset.single_le_sum (f := fun s => ‖c s‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
      rw [hsq] at ht
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))
  let c' : Fin m → ℂ := Complex.ofReal ((vecNorm c)⁻¹) • c
  have hc'_sq : vecSq c' = 1 := by
    have h1 : vecNorm c' = 1 := by
      dsimp only [c']
      rw [vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
          inv_mul_cancel₀ hc_pos.ne']
    rw [← vecNorm_sq, h1, one_pow]
  let u : G → ℂ := B.mulVec c'
  refine ⟨u, ?_, ?_, ?_⟩
  · dsimp only [u, B]
    rw [Matrix.mulVec_mulVec, ← fallbackFrame_mul_conjTranspose, Matrix.mul_assoc,
        fallbackFrame_conjTranspose_mul, Matrix.mul_one]
  · dsimp only [u, B]
    rw [vecSq_eq_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        fallbackFrame_conjTranspose_mul, Matrix.one_mulVec, ← vecSq_eq_dotProduct, hc'_sq]
  · intro l'
    have hΦ : Φ c' l' = 0 := by
      have hmem : c' ∈ LinearMap.ker Φ := Submodule.smul_mem _ _ hc_mem
      have h0 : Φ c' = 0 := LinearMap.mem_ker.mp hmem
      exact congr_fun h0 l'
    have hconj : star u ⬝ᵥ others l' = star (star (others l') ⬝ᵥ u) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hconj]
    change star (Φ c' l') = 0
    rw [hΦ, star_zero]

noncomputable def wCol {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) (l : Fin r) : G → ℂ :=
  fun a => Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
    ∑ j : Fin J, Complex.ofReal (((β j l).1 : ℝ) / (Q : ℝ)) * cVec f lam z (k j) a

noncomputable def Wfull {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) : Matrix G (Fin r) ℂ :=
  fun a l => wCol f lam k β z l a

noncomputable def W0mat {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) (hm : specCard f lam z ≤ r) :
    Matrix G (Fin (specCard f lam z)) ℂ :=
  fun a l => wCol f lam k β z ⟨l.1, lt_of_lt_of_le l.2 hm⟩ a

noncomputable def G0mat {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) (hm : specCard f lam z ≤ r) :
    Matrix (Fin (specCard f lam z)) (Fin (specCard f lam z)) ℂ :=
  (W0mat f lam k β z hm)ᴴ * W0mat f lam k β z hm

noncomputable def Gfull {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) : Matrix (Fin r) (Fin r) ℂ :=
  (Wfull f lam k β z)ᴴ * Wfull f lam k β z

def WellCond {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (hm : ∀ z, specCard f lam z ≤ r) (a_star : ℝ) (β : Fin J → Fin r → Fin Q) (z : G × G) : Prop :=
  ∀ x : Fin (specCard f lam z) → ℂ,
    a_star ^ 2 * vecSq x ≤ (star x ⬝ᵥ (G0mat f lam k β z (hm z)).mulVec x).re

lemma Pmat_mulVec_wCol {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) (l : Fin r) :
    (Pmat f lam z).mulVec (wCol f lam k β z l) = wCol f lam k β z l := by
  ext a
  simp only [Matrix.mulVec, dotProduct, wCol, Finset.mul_sum]
  calc ∑ b : G, ∑ j : Fin J, Pmat f lam z a b *
          (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
            (Complex.ofReal (((β j l).1 : ℝ) / (Q : ℝ)) * cVec f lam z (k j) b))
      = ∑ j : Fin J, ∑ b : G,
          Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) * Complex.ofReal (((β j l).1 : ℝ) / (Q : ℝ)) *
            (Pmat f lam z a b * cVec f lam z (k j) b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ j : Fin J, Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          (Complex.ofReal (((β j l).1 : ℝ) / (Q : ℝ)) *
            ((Pmat f lam z).mulVec (cVec f lam z (k j)) a)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, mul_assoc]; rfl
    _ = ∑ j : Fin J, Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          (Complex.ofReal (((β j l).1 : ℝ) / (Q : ℝ)) * cVec f lam z (k j) a) := by
        simp_rw [Pmat_mulVec_cVec]

lemma Pmat_mul_Wfull {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) :
    Pmat f lam z * Wfull f lam k β z = Wfull f lam k β z := by
  ext a l
  change ((Pmat f lam z).mulVec (wCol f lam k β z l)) a = wCol f lam k β z l a
  rw [Pmat_mulVec_wCol]

lemma Pmat_mul_W0mat {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) (hm : specCard f lam z ≤ r) :
    Pmat f lam z * W0mat f lam k β z hm = W0mat f lam k β z hm := by
  ext a l
  change ((Pmat f lam z).mulVec (wCol f lam k β z ⟨l.1, lt_of_lt_of_le l.2 hm⟩)) a =
    wCol f lam k β z ⟨l.1, lt_of_lt_of_le l.2 hm⟩ a
  rw [Pmat_mulVec_wCol]

lemma exists_good_beta [Nonempty G] {J r Q : ℕ} (hJ : 1 ≤ J) (hr : 1 ≤ r) (hQ : 2 ≤ Q)
    {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G} (hm : ∀ z, specCard f lam z ≤ r)
    (hcov_avg : avgR (fun z : G × G => frobSq (covMat f lam k z - Pmat f lam z)) ≤ (r : ℝ) ^ 2 / (J : ℝ)) :
    let a_star : ℝ := 1 / (4 * Real.sqrt ((r : ℝ) * (J : ℝ)) * (Q : ℝ))
    ∃ β : Fin J → Fin r → Fin Q,
      avgR (fun z : G × G => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0) ≤
        4 * (r : ℝ) ^ 2 / (J : ℝ) + (r : ℝ) / (Q : ℝ) := by
  intro a_star
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have : Nonempty (Fin J) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
  have ha_pos : 0 < a_star := by dsimp only [a_star]; positivity

  have hgood_z : ∀ z : G × G, frobSq (covMat f lam k z - Pmat f lam z) ≤ 1 / 4 →
      avgR (fun β : Fin J → Fin r → Fin Q => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0) ≤
        (r : ℝ) / (Q : ℝ) := by
    intro z hcov
    let m := specCard f lam z

    let lEmb : Fin m → Fin r := fun l => ⟨l.1, lt_of_lt_of_le l.2 (hm z)⟩
    have hlEmb_inj : Function.Injective lEmb := fun a b h => Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)

    let colFromRest (l : Fin m) (rest : Fin J → {c : Fin r // c ≠ lEmb l} → Fin Q)
        (l' : {l' : Fin m // l' ≠ l}) : G → ℂ :=
      fun a => Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
        ∑ j : Fin J, Complex.ofReal (((rest j ⟨lEmb l'.1, fun h => l'.2 (hlEmb_inj h)⟩).1 : ℝ) / (Q : ℝ)) *
          cVec f lam z (k j) a
    let uNormal (l : Fin m) (rest : Fin J → {c : Fin r // c ≠ lEmb l} → Fin Q) : G → ℂ :=
      Classical.choose (exists_unit_normal f lam z l (colFromRest l rest))
    have huNormal_spec : ∀ (l : Fin m) (rest : Fin J → {c : Fin r // c ≠ lEmb l} → Fin Q),
        (Pmat f lam z).mulVec (uNormal l rest) = uNormal l rest ∧
        vecSq (uNormal l rest) = 1 ∧
        ∀ l' : {l' : Fin m // l' ≠ l}, star (uNormal l rest) ⬝ᵥ colFromRest l rest l' = 0 :=
      fun l rest => Classical.choose_spec (exists_unit_normal f lam z l (colFromRest l rest))
    let restOf (l : Fin m) (β : Fin J → Fin r → Fin Q) : Fin J → {c : Fin r // c ≠ lEmb l} → Fin Q :=
      fun j c => β j c.1
    let BadCol (l : Fin m) (β : Fin J → Fin r → Fin Q) : Prop :=
      ‖star (uNormal l (restOf l β)) ⬝ᵥ wCol f lam k β z (lEmb l)‖ < Real.sqrt (r : ℝ) * a_star

    have hdet : ∀ β : Fin J → Fin r → Fin Q,
        (∀ l : Fin m, ¬ BadCol l β) → WellCond f lam k hm a_star β z := by
      intro β hall x
      by_cases hx0 : x = 0
      · subst hx0; simp [vecSq]
      · have hm_pos : 0 < m := by
          by_contra hm0
          have h0 : m = 0 := by omega
          apply hx0; ext l; exact absurd l.2 (by omega)
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
        obtain ⟨l, _, hl_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) (fun i => ‖x i‖ ^ 2) hne
        have hx_le : vecSq x ≤ (r : ℝ) * ‖x l‖ ^ 2 := by
          calc vecSq x = ∑ i : Fin m, ‖x i‖ ^ 2 := rfl
            _ ≤ ∑ _i : Fin m, ‖x l‖ ^ 2 := Finset.sum_le_sum fun i _ => hl_max i (Finset.mem_univ i)
            _ = (m : ℝ) * ‖x l‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (r : ℝ) * ‖x l‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm z)) (sq_nonneg _)
        let u := uNormal l (restOf l β)
        have hu_spec := huNormal_spec l (restOf l β)
        have hnotbad : Real.sqrt (r : ℝ) * a_star ≤ ‖star u ⬝ᵥ wCol f lam k β z (lEmb l)‖ :=
          not_lt.mp (hall l)
        have hdot_eq : star u ⬝ᵥ (W0mat f lam k β z (hm z)).mulVec x =
            x l * (star u ⬝ᵥ wCol f lam k β z (lEmb l)) := by
          have hexp : (W0mat f lam k β z (hm z)).mulVec x =
              ∑ l' : Fin m, x l' • wCol f lam k β z (lEmb l') := by
            ext a
            simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                       W0mat, lEmb]
            refine Finset.sum_congr rfl fun l' _ => mul_comm _ _
          rw [hexp, dotProduct_sum]
          rw [Finset.sum_eq_single l]
          · rw [dotProduct_smul, smul_eq_mul]
          · intro l' _ hl'
            rw [dotProduct_smul, smul_eq_mul]
            have h0 : star u ⬝ᵥ wCol f lam k β z (lEmb l') = 0 := hu_spec.2.2 ⟨l', hl'⟩
            rw [h0, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ l) hmem
        have hcs : ‖star u ⬝ᵥ (W0mat f lam k β z (hm z)).mulVec x‖ ≤
            vecNorm ((W0mat f lam k β z (hm z)).mulVec x) := by
          have h1 := norm_dotProduct_le_vecNorm (star u) ((W0mat f lam k β z (hm z)).mulVec x)
          have hst : vecNorm (star u) = 1 := by
            have : vecNorm (star u) = vecNorm u := by unfold vecNorm vecSq; simp
            rw [this]; unfold vecNorm; rw [hu_spec.2.1, Real.sqrt_one]
          rwa [hst, one_mul] at h1
        have hsq_lb : a_star ^ 2 * vecSq x ≤ vecSq ((W0mat f lam k β z (hm z)).mulVec x) := by
          have hnorm_sq : ‖x l‖ ^ 2 * ‖star u ⬝ᵥ wCol f lam k β z (lEmb l)‖ ^ 2 ≤
              vecSq ((W0mat f lam k β z (hm z)).mulVec x) := by
            have h2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
            rw [hdot_eq, norm_mul, mul_pow, vecNorm_sq] at h2
            exact h2
          have hbad_sq : (r : ℝ) * a_star ^ 2 ≤ ‖star u ⬝ᵥ wCol f lam k β z (lEmb l)‖ ^ 2 := by
            have h2 := pow_le_pow_left₀ (by positivity) hnotbad 2
            rwa [mul_pow, Real.sq_sqrt hr_pos.le] at h2
          calc a_star ^ 2 * vecSq x
              ≤ a_star ^ 2 * ((r : ℝ) * ‖x l‖ ^ 2) := mul_le_mul_of_nonneg_left hx_le (sq_nonneg _)
            _ = ‖x l‖ ^ 2 * ((r : ℝ) * a_star ^ 2) := by ring
            _ ≤ ‖x l‖ ^ 2 * ‖star u ⬝ᵥ wCol f lam k β z (lEmb l)‖ ^ 2 :=
                mul_le_mul_of_nonneg_left hbad_sq (sq_nonneg _)
            _ ≤ vecSq ((W0mat f lam k β z (hm z)).mulVec x) := hnorm_sq
        have hquad_eq : vecSq ((W0mat f lam k β z (hm z)).mulVec x) =
            (star x ⬝ᵥ (G0mat f lam k β z (hm z)).mulVec x).re := by
          rw [vecSq_eq_dotProduct]
          congr 1
          rw [G0mat, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        rwa [← hquad_eq]

    have hbad_col : ∀ l : Fin m,
        avgR (fun β : Fin J → Fin r → Fin Q => if BadCol l β then (1 : ℝ) else 0) ≤ (Q : ℝ)⁻¹ := by
      intro l
      let e1 : (Fin J → Fin r → Fin Q) ≃
          (Fin J → {c : Fin r // c ≠ lEmb l} → Fin Q) × (Fin J → Fin Q) :=
        { toFun := fun β => (restOf l β, fun j => β j (lEmb l))
          invFun := fun p j c => if hc : c = lEmb l then p.2 j else p.1 j ⟨c, hc⟩
          left_inv := fun β => by ext j c; by_cases hc : c = lEmb l <;> simp [hc, restOf]
          right_inv := fun p => by
            ext j c
            · simp [restOf, c.2]
            · simp }
      rw [← avgR_equiv e1.symm, avgR_prod]
      refine avgR_le_const fun rest => ?_
      let u := uNormal l rest
      have hu_spec := huNormal_spec l rest
      obtain ⟨j₀, hj₀⟩ := goodCov_exists_large_ip hJ hcov hu_spec.1 hu_spec.2.1
      let e2 : (Fin J → Fin Q) ≃ ({j : Fin J // j ≠ j₀} → Fin Q) × Fin Q :=
        { toFun := fun col => (fun j => col j.1, col j₀)
          invFun := fun p j => if hj : j = j₀ then p.2 else p.1 ⟨j, hj⟩
          left_inv := fun col => by ext j; by_cases hj : j = j₀ <;> simp [hj]
          right_inv := fun p => by
            ext j
            · simp [j.2]
            · simp }
      rw [← avgR_equiv e2.symm, avgR_prod]
      refine avgR_le_const fun colRest => ?_

      let pred : Fin Q → Prop := fun q => BadCol l (e1.symm (rest, e2.symm (colRest, q)))
      have hsub : ∀ q₁ q₂ : Fin Q, pred q₁ → pred q₂ → q₁ = q₂ := by
        intro q₁ q₂ hq₁ hq₂
        by_contra hne
        have hrest_eq : ∀ q : Fin Q, restOf l (e1.symm (rest, e2.symm (colRest, q))) = rest := fun q => by
          ext j c; simp [e1, restOf, c.2]
        have hcol_diff : star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₁))) z (lEmb l) -
            star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₂))) z (lEmb l) =
            Complex.ofReal (((q₁.1 : ℝ) - (q₂.1 : ℝ)) / ((Q : ℝ) * Real.sqrt (J : ℝ))) *
              (star u ⬝ᵥ cVec f lam z (k j₀)) := by
          rw [← dotProduct_sub]
          have hvdiff : wCol f lam k (e1.symm (rest, e2.symm (colRest, q₁))) z (lEmb l) -
              wCol f lam k (e1.symm (rest, e2.symm (colRest, q₂))) z (lEmb l) =
              Complex.ofReal (((q₁.1 : ℝ) - (q₂.1 : ℝ)) / ((Q : ℝ) * Real.sqrt (J : ℝ))) •
                cVec f lam z (k j₀) := by
            ext a
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wCol]
            rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j₀]
            · simp only [e1, e2, Equiv.coe_fn_symm_mk, dite_true]
              rw [← sub_mul, ← Complex.ofReal_sub, ← mul_assoc, ← Complex.ofReal_mul]
              congr 2
              field_simp [hQ_pos.ne', (Real.sqrt_pos.mpr hJ_pos).ne']
            · intro j _ hjj₀
              simp [e1, e2, hjj₀]
            · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
          rw [hvdiff, dotProduct_smul, smul_eq_mul]
        have hq1' : ‖star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₁))) z (lEmb l)‖ <
            Real.sqrt (r : ℝ) * a_star := by
          dsimp only [pred, BadCol] at hq₁; rwa [hrest_eq q₁] at hq₁
        have hq2' : ‖star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₂))) z (lEmb l)‖ <
            Real.sqrt (r : ℝ) * a_star := by
          dsimp only [pred, BadCol] at hq₂; rwa [hrest_eq q₂] at hq₂
        have hub : ‖star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₁))) z (lEmb l) -
            star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₂))) z (lEmb l)‖ <
            2 * Real.sqrt (r : ℝ) * a_star := by
          have htri := norm_sub_le
            (star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₁))) z (lEmb l))
            (star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₂))) z (lEmb l))
          linarith
        have hgap : (1 : ℝ) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have h1 : (q₁.1 : ℝ) + 1 ≤ (q₂.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]; linarith
          · have h1 : (q₂.1 : ℝ) + 1 ≤ (q₁.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        have hlb : 1 / (Real.sqrt 2 * (Q : ℝ) * Real.sqrt (J : ℝ)) ≤
            ‖star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₁))) z (lEmb l) -
             star u ⬝ᵥ wCol f lam k (e1.symm (rest, e2.symm (colRest, q₂))) z (lEmb l)‖ := by
          rw [hcol_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_div, abs_of_pos (mul_pos hQ_pos (Real.sqrt_pos.mpr hJ_pos))]
          have h1 : 1 / ((Q : ℝ) * Real.sqrt (J : ℝ)) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| / ((Q : ℝ) * Real.sqrt (J : ℝ)) :=
            div_le_div_of_nonneg_right hgap (mul_pos hQ_pos (Real.sqrt_pos.mpr hJ_pos)).le
          calc 1 / (Real.sqrt 2 * (Q : ℝ) * Real.sqrt (J : ℝ))
              = (1 / ((Q : ℝ) * Real.sqrt (J : ℝ))) * (1 / Real.sqrt 2) := by ring
            _ ≤ (|(q₁.1 : ℝ) - (q₂.1 : ℝ)| / ((Q : ℝ) * Real.sqrt (J : ℝ))) * ‖star u ⬝ᵥ cVec f lam z (k j₀)‖ :=
                mul_le_mul h1 hj₀ (by positivity) (by positivity)
        have hcomp : 2 * Real.sqrt (r : ℝ) * a_star < 1 / (Real.sqrt 2 * (Q : ℝ) * Real.sqrt (J : ℝ)) := by
          have ha_eq : 2 * Real.sqrt (r : ℝ) * a_star = 1 / (2 * (Q : ℝ) * Real.sqrt (J : ℝ)) := by
            dsimp only [a_star]
            rw [Real.sqrt_mul hr_pos.le]
            have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
            have hsj : Real.sqrt (J : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hJ_pos).ne'
            field_simp [hsr, hsj, hQ_pos.ne']; ring
          rw [ha_eq]
          have hsq2 : Real.sqrt 2 < 2 := by
            have h1 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith [Real.sqrt_nonneg 2]
          have hd1 : 0 < Real.sqrt 2 * (Q : ℝ) * Real.sqrt (J : ℝ) := by positivity
          have hd2 : Real.sqrt 2 * (Q : ℝ) * Real.sqrt (J : ℝ) < 2 * (Q : ℝ) * Real.sqrt (J : ℝ) := by
            have hQJ : 0 < (Q : ℝ) * Real.sqrt (J : ℝ) := by positivity
            nlinarith
          exact one_div_lt_one_div_of_lt hd1 hd2
        linarith

      have hsum_le : (∑ q : Fin Q, if pred q then (1 : ℝ) else 0) ≤ 1 := by
        by_cases hex : ∃ q₀ : Fin Q, pred q₀
        · obtain ⟨q₀, hq₀⟩ := hex
          rw [Finset.sum_eq_single q₀]
          · rw [if_pos hq₀]
          · intro q _ hne; rw [if_neg (fun hq => hne (hsub q q₀ hq hq₀))]
          · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
        · push Not at hex
          have h0 : (∑ q : Fin Q, if pred q then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun q _ => if_neg (hex q)
          rw [h0]; norm_num
      unfold avgR
      rw [Fintype.card_fin]
      calc (Q : ℝ)⁻¹ * ∑ q : Fin Q, (if pred q then (1 : ℝ) else 0)
          ≤ (Q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hQ_pos.le)
        _ = (Q : ℝ)⁻¹ := mul_one _

    have hunion : ∀ β : Fin J → Fin r → Fin Q,
        (if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0) ≤
          ∑ l : Fin m, (if BadCol l β then (1 : ℝ) else 0) := by
      intro β
      by_cases hwc : WellCond f lam k hm a_star β z
      · rw [if_neg (not_not.mpr hwc)]
        exact Finset.sum_nonneg fun l _ => by split_ifs <;> norm_num
      · rw [if_pos hwc]
        have hex : ∃ l : Fin m, BadCol l β := by
          by_contra hall; push Not at hall; exact hwc (hdet β hall)
        obtain ⟨l₀, hl₀⟩ := hex
        calc (1 : ℝ) = if BadCol l₀ β then (1 : ℝ) else 0 := (if_pos hl₀).symm
          _ ≤ ∑ l : Fin m, if BadCol l β then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun l : Fin m => if BadCol l β then (1 : ℝ) else 0)
                (fun l _ => by split_ifs <;> norm_num) (Finset.mem_univ l₀)
    have havg_sum : avgR (fun β : Fin J → Fin r → Fin Q => ∑ l : Fin m, if BadCol l β then (1 : ℝ) else 0) =
        ∑ l : Fin m, avgR (fun β : Fin J → Fin r → Fin Q => if BadCol l β then (1 : ℝ) else 0) := by
      unfold avgR; rw [Finset.sum_comm, Finset.mul_sum]
    calc avgR (fun β => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0)
        ≤ avgR (fun β => ∑ l : Fin m, if BadCol l β then (1 : ℝ) else 0) := avgR_mono hunion
      _ = ∑ l : Fin m, avgR (fun β => if BadCol l β then (1 : ℝ) else 0) := havg_sum
      _ ≤ ∑ _l : Fin m, (Q : ℝ)⁻¹ := Finset.sum_le_sum fun l _ => hbad_col l
      _ = (m : ℝ) / (Q : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ (r : ℝ) / (Q : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hm z)) hQ_pos.le

  have hpoint_all : ∀ z : G × G,
      avgR (fun β : Fin J → Fin r → Fin Q => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0) ≤
        (if 1 / 4 ≤ frobSq (covMat f lam k z - Pmat f lam z) then (1 : ℝ) else 0) + (r : ℝ) / (Q : ℝ) := by
    intro z
    by_cases hcov : frobSq (covMat f lam k z - Pmat f lam z) ≤ 1 / 4
    · have hnn : (0 : ℝ) ≤ if 1 / 4 ≤ frobSq (covMat f lam k z - Pmat f lam z) then 1 else 0 := by
        split_ifs <;> norm_num
      linarith [hgood_z z hcov]
    · push Not at hcov
      rw [if_pos hcov.le]
      have h1 : avgR (fun β : Fin J → Fin r → Fin Q => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0) ≤ 1 :=
        avgR_le_const fun _ => by split_ifs <;> norm_num
      have hrQ : 0 ≤ (r : ℝ) / (Q : ℝ) := by positivity
      linarith
  have hmarkov : avgR (fun z : G × G => if 1 / 4 ≤ frobSq (covMat f lam k z - Pmat f lam z) then (1 : ℝ) else 0) ≤
      4 * (r : ℝ) ^ 2 / (J : ℝ) := by
    have hm1 := markov_avgR (f := fun z : G × G => frobSq (covMat f lam k z - Pmat f lam z))
      (fun _ => frobSq_nonneg _) (t := 1 / 4) (by norm_num)
    have h2 : avgR (fun z : G × G => frobSq (covMat f lam k z - Pmat f lam z)) / (1 / 4) ≤
        ((r : ℝ) ^ 2 / (J : ℝ)) / (1 / 4) := div_le_div_of_nonneg_right hcov_avg (by norm_num)
    have h3 : ((r : ℝ) ^ 2 / (J : ℝ)) / (1 / 4) = 4 * (r : ℝ) ^ 2 / (J : ℝ) := by ring
    exact hm1.trans (h2.trans_eq h3)
  have htot : avgR (fun β : Fin J → Fin r → Fin Q =>
        avgR (fun z : G × G => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0)) ≤
      4 * (r : ℝ) ^ 2 / (J : ℝ) + (r : ℝ) / (Q : ℝ) := by
    rw [avgR_comm]
    calc avgR (fun z : G × G =>
            avgR (fun β : Fin J → Fin r → Fin Q => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0))
        ≤ avgR (fun z : G × G =>
            (if 1 / 4 ≤ frobSq (covMat f lam k z - Pmat f lam z) then (1 : ℝ) else 0) + (r : ℝ) / (Q : ℝ)) :=
          avgR_mono hpoint_all
      _ = avgR (fun z : G × G => if 1 / 4 ≤ frobSq (covMat f lam k z - Pmat f lam z) then (1 : ℝ) else 0) +
            (r : ℝ) / (Q : ℝ) := by rw [avgR_add, avgR_const]
      _ ≤ 4 * (r : ℝ) ^ 2 / (J : ℝ) + (r : ℝ) / (Q : ℝ) := add_le_add hmarkov le_rfl
  obtain ⟨β, hβ⟩ := exists_le_avgR (fun β : Fin J → Fin r → Fin Q =>
    avgR (fun z : G × G => if ¬ WellCond f lam k hm a_star β z then (1 : ℝ) else 0))
  exact ⟨β, hβ.trans htot⟩

noncomputable def invSqrtClamp (c x : ℝ) : ℝ :=
  if x ≤ c then (Real.sqrt c)⁻¹ else (Real.sqrt x)⁻¹

lemma invSqrtClamp_abs_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |invSqrtClamp c x| ≤ (Real.sqrt c)⁻¹ := by
  unfold invSqrtClamp
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  split_ifs with hx
  · rw [abs_of_pos (inv_pos.mpr hsc)]
  · push Not at hx
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    rw [abs_of_pos (inv_pos.mpr hsx)]
    exact inv_anti₀ hsc (Real.sqrt_le_sqrt hx.le)

lemma invSqrtClamp_lipschitz {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    |invSqrtClamp c x - invSqrtClamp c y| ≤ (2 * c * Real.sqrt c)⁻¹ * |x - y| := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hden_pos : 0 < 2 * c * Real.sqrt c := by positivity
  have hone : ∀ u w : ℝ, c ≤ u → u ≤ w →
      |invSqrtClamp c u - invSqrtClamp c w| ≤ (2 * c * Real.sqrt c)⁻¹ * |u - w| := by
    intro u w hu huw
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
    have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by linarith)
    have hvu : invSqrtClamp c u = (Real.sqrt u)⁻¹ := by
      unfold invSqrtClamp; split_ifs with h
      · have heq : u = c := le_antisymm h hu; rw [heq]
      · rfl
    have hvw : invSqrtClamp c w = (Real.sqrt w)⁻¹ := by
      unfold invSqrtClamp; split_ifs with h
      · have heq : w = c := le_antisymm h (hu.trans huw); rw [heq]
      · rfl
    rw [hvu, hvw]
    have hident : (Real.sqrt u)⁻¹ - (Real.sqrt w)⁻¹ =
        (w - u) / (Real.sqrt u * Real.sqrt w * (Real.sqrt u + Real.sqrt w)) := by
      have hsq_diff : (Real.sqrt w - Real.sqrt u) * (Real.sqrt u + Real.sqrt w) = w - u := by
        have hu2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (by linarith)
        have hw2 : (Real.sqrt w) ^ 2 = w := Real.sq_sqrt (by linarith)
        nlinarith
      have hsum_pos : 0 < Real.sqrt u + Real.sqrt w := by positivity
      field_simp [hsu.ne', hsw.ne', hsum_pos.ne']
      linarith
    rw [hident]
    have hprod_pos : 0 < Real.sqrt u * Real.sqrt w * (Real.sqrt u + Real.sqrt w) := by positivity
    rw [abs_div, abs_of_pos hprod_pos, abs_sub_comm w u, div_eq_mul_inv, mul_comm |u - w|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine inv_anti₀ hden_pos ?_
    have h1 : Real.sqrt c ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
    have h2 : Real.sqrt c ≤ Real.sqrt w := Real.sqrt_le_sqrt (hu.trans huw)
    have hc_eq : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc.le).symm
    calc 2 * c * Real.sqrt c
        = (Real.sqrt c * Real.sqrt c) * (Real.sqrt c + Real.sqrt c) := by rw [← hc_eq]; ring
      _ ≤ (Real.sqrt u * Real.sqrt w) * (Real.sqrt u + Real.sqrt w) :=
          mul_le_mul (mul_le_mul h1 h2 hsc.le hsu.le) (add_le_add h1 h2) (by positivity) (by positivity)
  have hord : ∀ u w : ℝ, u ≤ w →
      |invSqrtClamp c u - invSqrtClamp c w| ≤ (2 * c * Real.sqrt c)⁻¹ * |u - w| := by
    intro u w huw
    by_cases hw : w ≤ c
    · unfold invSqrtClamp
      rw [if_pos (huw.trans hw), if_pos hw, sub_self, abs_zero]
      exact mul_nonneg (inv_nonneg.mpr hden_pos.le) (abs_nonneg _)
    · push Not at hw
      by_cases hu : c ≤ u
      · exact hone u w hu huw
      · push Not at hu
        have huc : invSqrtClamp c u = invSqrtClamp c c := by
          unfold invSqrtClamp; rw [if_pos hu.le, if_pos le_rfl]
        rw [huc]
        have hstep := hone c w le_rfl hw.le
        have hdist : |c - w| ≤ |u - w| := by
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact hstep.trans (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hden_pos.le))
  rcases le_total x y with hxy | hyx
  · exact hord x y hxy
  · rw [abs_sub_comm x y, abs_sub_comm (invSqrtClamp c x) (invSqrtClamp c y)]
    exact hord y x hyx

noncomputable def thetaMat {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (a_star : ℝ) (z : G × G) (hm : specCard f lam z ≤ r) :
    Matrix (Fin (specCard f lam z)) (Fin (specCard f lam z)) ℂ :=
  hermMap (invSqrtClamp (a_star ^ 2)) (Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z hm)).isHermitian

lemma thetaMat_isHermitian {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (a_star : ℝ) (z : G × G) (hm : specCard f lam z ≤ r) :
    (thetaMat f lam k β a_star z hm).IsHermitian :=
  hermMap_isHermitian _ _

lemma thetaMat_frobNorm_le {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) {a_star : ℝ} (ha : 0 < a_star) (z : G × G)
    (hm : specCard f lam z ≤ r) :
    frobNorm (thetaMat f lam k β a_star z hm) ≤ Real.sqrt (r : ℝ) * a_star⁻¹ := by
  unfold frobNorm thetaMat
  rw [hermMap_frobSq]
  have hsq : ∑ i : Fin (specCard f lam z),
        (invSqrtClamp (a_star ^ 2) ((Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z hm)).isHermitian.eigenvalues i)) ^ 2 ≤
      (r : ℝ) * a_star⁻¹ ^ 2 := by
    calc ∑ i : Fin (specCard f lam z),
          (invSqrtClamp (a_star ^ 2) ((Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z hm)).isHermitian.eigenvalues i)) ^ 2
        ≤ ∑ _i : Fin (specCard f lam z), a_star⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := invSqrtClamp_abs_le (sq_pos_of_pos ha)
            ((Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z hm)).isHermitian.eigenvalues i)
          rw [Real.sqrt_sq ha.le] at h1
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (specCard f lam z : ℝ) * a_star⁻¹ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (r : ℝ) * a_star⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
  calc Real.sqrt (∑ i : Fin (specCard f lam z),
          (invSqrtClamp (a_star ^ 2) ((Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z hm)).isHermitian.eigenvalues i)) ^ 2)
      ≤ Real.sqrt ((r : ℝ) * a_star⁻¹ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (r : ℝ) * a_star⁻¹ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ha.le)]

lemma G0mat_eigenvalues_ge_of_wellCond {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} {β : Fin J → Fin r → Fin Q} {z : G × G}
    (hwc : WellCond f lam k hm a_star β z) (i : Fin (specCard f lam z)) :
    a_star ^ 2 ≤ (Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z (hm z))).isHermitian.eigenvalues i := by
  let hG := (Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z (hm z))).isHermitian
  let U : Matrix (Fin (specCard f lam z)) (Fin (specCard f lam z)) ℂ := hG.eigenvectorUnitary
  let v : Fin (specCard f lam z) → ℂ := fun t => U t i
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.2
  have hv1 : vecSq v = 1 := by
    rw [vecSq_eq_dotProduct]
    have hdot : star v ⬝ᵥ v = (Uᴴ * U) i i := by
      simp [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, v]
    rw [hdot, hU1, Matrix.one_apply_eq, Complex.one_re]
  have hquad : (star v ⬝ᵥ (G0mat f lam k β z (hm z)).mulVec v).re = hG.eigenvalues i := by
    have h1 : (G0mat f lam k β z (hm z)).mulVec v = Complex.ofReal (hG.eigenvalues i) • v := by
      have hsp := spectral_decomp_mul hG
      change ((W0mat f lam k β z (hm z))ᴴ * W0mat f lam k β z (hm z)).mulVec v = _
      conv_lhs => rw [hsp]
      have hUv : Uᴴ.mulVec v = Pi.single i 1 := by
        ext j
        have h := congr_fun (congr_fun hU1 j) i
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                   Matrix.one_apply, Pi.single_apply, v] at h ⊢
        simpa [eq_comm] using h
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv]
      ext t
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, mul_ite,
                 mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
                 Pi.smul_apply, smul_eq_mul, v]
      change U t i * Complex.ofReal (hG.eigenvalues i) = Complex.ofReal (hG.eigenvalues i) * U t i
      ring
    rw [h1, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← vecSq_eq_dotProduct, hv1, mul_one]
  have hwc_v := hwc v
  rw [hv1, mul_one, hquad] at hwc_v
  exact hwc_v

lemma thetaMat_mul_G0mat_mul_thetaMat {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} (ha : 0 < a_star) {β : Fin J → Fin r → Fin Q}
    {z : G × G} (hwc : WellCond f lam k hm a_star β z) :
    thetaMat f lam k β a_star z (hm z) * G0mat f lam k β z (hm z) * thetaMat f lam k β a_star z (hm z) = 1 := by
  let hG := (Matrix.posSemidef_conjTranspose_mul_self (W0mat f lam k β z (hm z))).isHermitian
  change hermMap (invSqrtClamp (a_star ^ 2)) hG * ((W0mat f lam k β z (hm z))ᴴ * W0mat f lam k β z (hm z)) *
    hermMap (invSqrtClamp (a_star ^ 2)) hG = 1
  conv_lhs => arg 1; arg 2; rw [← hermMap_id hG]
  rw [hermMap_mul, hermMap_mul]
  unfold hermMap
  have hdiag : Matrix.diagonal (fun i => Complex.ofReal ((invSqrtClamp (a_star ^ 2) (hG.eigenvalues i) *
        id (hG.eigenvalues i)) * invSqrtClamp (a_star ^ 2) (hG.eigenvalues i))) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, id_eq]
      have heig : a_star ^ 2 ≤ hG.eigenvalues i := G0mat_eigenvalues_ge_of_wellCond hwc i
      have hpos : 0 < hG.eigenvalues i := lt_of_lt_of_le (sq_pos_of_pos ha) heig
      have hval : invSqrtClamp (a_star ^ 2) (hG.eigenvalues i) = (Real.sqrt (hG.eigenvalues i))⁻¹ := by
        unfold invSqrtClamp
        split_ifs with hle
        · have heq : hG.eigenvalues i = a_star ^ 2 := le_antisymm hle heig
          rw [heq]
        · rfl
      rw [hval]
      have h1 : (Real.sqrt (hG.eigenvalues i))⁻¹ * hG.eigenvalues i * (Real.sqrt (hG.eigenvalues i))⁻¹ = 1 := by
        have hs := Real.mul_self_sqrt hpos.le
        have hne : Real.sqrt (hG.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]; linarith
      rw [h1, Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.2

noncomputable def polarFrame {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (a_star : ℝ) (z : G × G) (hm : specCard f lam z ≤ r) :
    Matrix G (Fin (specCard f lam z)) ℂ :=
  W0mat f lam k β z hm * thetaMat f lam k β a_star z hm

lemma polarFrame_conjTranspose_mul {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} (ha : 0 < a_star) {β : Fin J → Fin r → Fin Q}
    {z : G × G} (hwc : WellCond f lam k hm a_star β z) :
    (polarFrame f lam k β a_star z (hm z))ᴴ * polarFrame f lam k β a_star z (hm z) = 1 := by
  unfold polarFrame
  rw [Matrix.conjTranspose_mul, (thetaMat_isHermitian f lam k β a_star z (hm z)).eq]
  calc thetaMat f lam k β a_star z (hm z) * (W0mat f lam k β z (hm z))ᴴ *
          (W0mat f lam k β z (hm z) * thetaMat f lam k β a_star z (hm z))
      = thetaMat f lam k β a_star z (hm z) * ((W0mat f lam k β z (hm z))ᴴ * W0mat f lam k β z (hm z)) *
          thetaMat f lam k β a_star z (hm z) := by simp only [Matrix.mul_assoc]
    _ = 1 := thetaMat_mul_G0mat_mul_thetaMat ha hwc

lemma polarFrame_mul_conjTranspose {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} (ha : 0 < a_star) {β : Fin J → Fin r → Fin Q}
    {z : G × G} (hwc : WellCond f lam k hm a_star β z) :
    polarFrame f lam k β a_star z (hm z) * (polarFrame f lam k β a_star z (hm z))ᴴ = Pmat f lam z := by
  let U0 := polarFrame f lam k β a_star z (hm z)
  let Q' : Matrix G G ℂ := U0 * U0ᴴ
  have hU0_orth : U0ᴴ * U0 = 1 := polarFrame_conjTranspose_mul ha hwc
  have hPU0 : Pmat f lam z * U0 = U0 := by
    dsimp only [U0, polarFrame]
    rw [← Matrix.mul_assoc, Pmat_mul_W0mat]
  have hPQ' : Pmat f lam z * Q' = Q' := by
    dsimp only [Q']; rw [← Matrix.mul_assoc, hPU0]
  have hQ'_herm : Q'ᴴ = Q' := by
    dsimp only [Q']; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQ'P : Q' * Pmat f lam z = Q' := by
    have h := congrArg Matrix.conjTranspose hPQ'
    rw [Matrix.conjTranspose_mul, hQ'_herm, (Pmat_isHermitian f lam z).eq] at h
    exact h
  have hQ'sq : Q' * Q' = Q' := by
    dsimp only [Q']
    calc U0 * U0ᴴ * (U0 * U0ᴴ) = U0 * (U0ᴴ * U0) * U0ᴴ := by simp only [Matrix.mul_assoc]
      _ = U0 * U0ᴴ := by rw [hU0_orth, Matrix.mul_one]
  let D : Matrix G G ℂ := Pmat f lam z - Q'
  have hD_herm : Dᴴ = D := by
    dsimp only [D]; rw [Matrix.conjTranspose_sub, (Pmat_isHermitian f lam z).eq, hQ'_herm]
  have hD_sq : D * D = D := by
    dsimp only [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Pmat_mul_self, hPQ', hQ'P, hQ'sq]
    abel
  have htrQ' : Q'.trace.re = (specCard f lam z : ℝ) := by
    dsimp only [Q']
    rw [Matrix.trace_mul_comm, hU0_orth, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  have hfrob0 : frobSq D = 0 := by
    rw [frobSq_eq_trace, hD_herm, hD_sq]
    dsimp only [D]
    rw [Matrix.trace_sub, Complex.sub_re, Pmat_trace_re_eq_specCard, htrQ', sub_self]
  have hD0 : D = 0 := by
    ext a b
    have hle : ‖D a b‖ ^ 2 ≤ frobSq D := by
      unfold frobSq
      calc ‖D a b‖ ^ 2
          ≤ ∑ b' : G, ‖D a b'‖ ^ 2 :=
            Finset.single_le_sum (f := fun b' => ‖D a b'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        _ ≤ ∑ a' : G, ∑ b' : G, ‖D a' b'‖ ^ 2 :=
            Finset.single_le_sum (f := fun a' => ∑ b' : G, ‖D a' b'‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    rw [hfrob0] at hle
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
  exact (sub_eq_zero.mp hD0).symm

noncomputable def chosenU {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (hm : ∀ z, specCard f lam z ≤ r) (a_star : ℝ) (β : Fin J → Fin r → Fin Q)
    (z : G × G) : Matrix G (Fin r) ℂ :=
  fun a j =>
    if hj : j.1 < specCard f lam z then
      if WellCond f lam k hm a_star β z then
        polarFrame f lam k β a_star z (hm z) a ⟨j.1, hj⟩
      else
        fallbackFrame f lam z a ⟨j.1, hj⟩
    else 0

lemma chosenU_mul_conjTranspose {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} (ha : 0 < a_star) {β : Fin J → Fin r → Fin Q}
    (z : G × G) :
    chosenU f lam k hm a_star β z * (chosenU f lam k hm a_star β z)ᴴ = Pmat f lam z := by
  let m := specCard f lam z
  let F : Matrix G (Fin m) ℂ :=
    if WellCond f lam k hm a_star β z then polarFrame f lam k β a_star z (hm z) else fallbackFrame f lam z
  have hFF' : F * Fᴴ = Pmat f lam z := by
    dsimp only [F]
    split_ifs with hwc
    · exact polarFrame_mul_conjTranspose ha hwc
    · exact fallbackFrame_mul_conjTranspose f lam z
  rw [← hFF']
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hterm : ∀ j : Fin r,
      chosenU f lam k hm a_star β z a j * (chosenU f lam k hm a_star β z)ᴴ j b =
      if hj : j.1 < m then F a ⟨j.1, hj⟩ * Fᴴ ⟨j.1, hj⟩ b else 0 := fun j => by
    simp only [Matrix.conjTranspose_apply, chosenU, F]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter_of_ne (p := fun j : Fin r => j.1 < m)
    (fun j _ hj => by by_contra h; exact hj (dif_neg h))]
  refine Finset.sum_bij (fun (j : Fin r) (hj : j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m)) =>
      (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  · intro t _
    exact ⟨⟨t.1, lt_of_lt_of_le t.2 (hm z)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
  · intro j hj
    have hj' : j.1 < m := (Finset.mem_filter.mp hj).2
    rw [dif_pos hj']

lemma chosenU_conjTranspose_mul {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} (ha : 0 < a_star) {β : Fin J → Fin r → Fin Q}
    (z : G × G) :
    (chosenU f lam k hm a_star β z)ᴴ * chosenU f lam k hm a_star β z =
      actProj (r := r) (actDimFn f lam (z.1 - z.2)) := by
  rw [← specCard_eq_actDimFn f lam z]
  let F : Matrix G (Fin (specCard f lam z)) ℂ :=
    if WellCond f lam k hm a_star β z then polarFrame f lam k β a_star z (hm z) else fallbackFrame f lam z
  have hF'F : Fᴴ * F = 1 := by
    dsimp only [F]
    split_ifs with hwc
    · exact polarFrame_conjTranspose_mul ha hwc
    · exact fallbackFrame_conjTranspose_mul f lam z
  ext i j
  rw [Matrix.mul_apply]
  unfold actProj
  simp only [Matrix.diagonal_apply]
  by_cases hi : i.1 < specCard f lam z
  · by_cases hj : j.1 < specCard f lam z
    · have h1 : ∑ a : G, (chosenU f lam k hm a_star β z)ᴴ i a * chosenU f lam k hm a_star β z a j =
          (Fᴴ * F) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.conjTranspose_apply, chosenU, F, dif_pos hi, dif_pos hj]
        split_ifs <;> rfl
      rw [h1, hF'F, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · have hne : (⟨i.1, hi⟩ : Fin (specCard f lam z)) ≠ ⟨j.1, hj⟩ :=
          fun h => hij (Fin.ext (congrArg (Fin.val : Fin (specCard f lam z) → ℕ) h))
        simp [hij, hne]
    · have h0 : ∑ a : G, (chosenU f lam k hm a_star β z)ᴴ i a * chosenU f lam k hm a_star β z a j = 0 :=
        Finset.sum_eq_zero fun a _ => by simp only [chosenU, dif_neg hj, mul_zero]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [h0, if_neg hij]
  · have h0 : ∑ a : G, (chosenU f lam k hm a_star β z)ᴴ i a * chosenU f lam k hm a_star β z a j = 0 :=
      Finset.sum_eq_zero fun a _ => by simp only [Matrix.conjTranspose_apply, chosenU, dif_neg hi, star_zero, zero_mul]
    rw [h0]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · rw [if_neg hij]

lemma rank_eq_of_gram_close {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} (ha : 0 < a_star) {β : Fin J → Fin r → Fin Q}
    {z z' : G × G}
    (hwc : WellCond f lam k hm a_star β z) (hwc' : WellCond f lam k hm a_star β z')
    (hclose : frobNorm (Gfull f lam k β z - Gfull f lam k β z') < a_star ^ 2 / 2) :
    specCard f lam z = specCard f lam z' := by
  have heig_profile : ∀ w : G × G, WellCond f lam k hm a_star β w →
      let hG := (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β w)).isHermitian
      (∀ i : Fin r, i.1 < r - specCard f lam w → ordEig hG i = 0) ∧
      (∀ i : Fin r, r - specCard f lam w ≤ i.1 → a_star ^ 2 ≤ ordEig hG i) := by
    intro w hwcw
    let m := specCard f lam w
    let B : Matrix G (Fin m) ℂ := fallbackFrame f lam w
    let M : Matrix (Fin m) (Fin r) ℂ := Bᴴ * Wfull f lam k β w
    have hMM_eq : Mᴴ * M = Gfull f lam k β w := by
      dsimp only [M, Gfull]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc B Bᴴ, fallbackFrame_mul_conjTranspose, Pmat_mul_Wfull]

    let M0 : Matrix (Fin m) (Fin m) ℂ := Bᴴ * W0mat f lam k β w (hm w)
    have hM0_gram : M0ᴴ * M0 = G0mat f lam k β w (hm w) := by
      dsimp only [M0, G0mat]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc B Bᴴ, fallbackFrame_mul_conjTranspose, Pmat_mul_W0mat]
    let V : Matrix (Fin m) (Fin m) ℂ := M0 * thetaMat f lam k β a_star w (hm w)
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      change Vᴴ * V = 1
      dsimp only [V]
      rw [Matrix.conjTranspose_mul, (thetaMat_isHermitian f lam k β a_star w (hm w)).eq]
      calc thetaMat f lam k β a_star w (hm w) * M0ᴴ * (M0 * thetaMat f lam k β a_star w (hm w))
          = thetaMat f lam k β a_star w (hm w) * (M0ᴴ * M0) * thetaMat f lam k β a_star w (hm w) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hM0_gram]; exact thetaMat_mul_G0mat_mul_thetaMat ha hwcw
    have hM0_conj : V * G0mat f lam k β w (hm w) * Vᴴ = M0 * M0ᴴ := by
      dsimp only [V]
      rw [Matrix.conjTranspose_mul, (thetaMat_isHermitian f lam k β a_star w (hm w)).eq]
      calc M0 * thetaMat f lam k β a_star w (hm w) * G0mat f lam k β w (hm w) *
              (thetaMat f lam k β a_star w (hm w) * M0ᴴ)
          = M0 * (thetaMat f lam k β a_star w (hm w) * G0mat f lam k β w (hm w) *
              thetaMat f lam k β a_star w (hm w)) * M0ᴴ := by simp only [Matrix.mul_assoc]
        _ = M0 * M0ᴴ := by rw [thetaMat_mul_G0mat_mul_thetaMat ha hwcw, Matrix.mul_one]
    have hMM'_quad : ∀ v : Fin m → ℂ, a_star ^ 2 * vecSq v ≤ (star v ⬝ᵥ (M * Mᴴ).mulVec v).re := by
      intro v
      have hge1 : (star v ⬝ᵥ (M0 * M0ᴴ).mulVec v).re ≤ (star v ⬝ᵥ (M * Mᴴ).mulVec v).re := by
        have h1 : (star v ⬝ᵥ (M0 * M0ᴴ).mulVec v).re = vecSq (M0ᴴ.mulVec v) := by
          rw [vecSq_eq_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        have h2 : (star v ⬝ᵥ (M * Mᴴ).mulVec v).re = vecSq (Mᴴ.mulVec v) := by
          rw [vecSq_eq_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        rw [h1, h2]
        unfold vecSq
        have hcol : ∀ t : Fin m, (M0ᴴ.mulVec v) t = (Mᴴ.mulVec v) ⟨t.1, lt_of_lt_of_le t.2 (hm w)⟩ := fun t => by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, M0, M]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Matrix.mul_apply, W0mat, Wfull]
        simp_rw [hcol]
        calc ∑ t : Fin m, ‖(Mᴴ.mulVec v) ⟨t.1, lt_of_lt_of_le t.2 (hm w)⟩‖ ^ 2
            = ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m), ‖(Mᴴ.mulVec v) j‖ ^ 2 := by
              refine Finset.sum_bij (fun (t : Fin m) _ => (⟨t.1, lt_of_lt_of_le t.2 (hm w)⟩ : Fin r)) ?_ ?_ ?_ ?_
              · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
              · intro t₁ _ t₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
              · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
          _ ≤ ∑ j : Fin r, ‖(Mᴴ.mulVec v) j‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hge0 : a_star ^ 2 * vecSq v ≤ (star v ⬝ᵥ (M0 * M0ᴴ).mulVec v).re := by
        rw [← hM0_conj]
        let u := Vᴴ.mulVec v
        have hVstar : Vᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := unitary_conjTranspose_mem hV_unit
        have hu_sq : vecSq u = vecSq v := vecSq_unitary_mulVec hVstar v
        have hq_eq : star v ⬝ᵥ (V * G0mat f lam k β w (hm w) * Vᴴ).mulVec v =
            star u ⬝ᵥ (G0mat f lam k β w (hm w)).mulVec u := by
          dsimp only [u]
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hq_eq, ← hu_sq]
        exact hwcw u
      exact hge0.trans hge1
    have hMM'_eig : ∀ i : Fin m, a_star ^ 2 ≤ (posSemidef_mul_conjTranspose_self M).isHermitian.eigenvalues i := by
      intro i
      let hH := (posSemidef_mul_conjTranspose_self M).isHermitian
      let U : Matrix (Fin m) (Fin m) ℂ := hH.eigenvectorUnitary
      let v : Fin m → ℂ := fun t => U t i
      have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
      have hv1 : vecSq v = 1 := by
        rw [vecSq_eq_dotProduct]
        have hdot : star v ⬝ᵥ v = (Uᴴ * U) i i := by
          simp [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, v]
        rw [hdot, hU1, Matrix.one_apply_eq, Complex.one_re]
      have hquad : (star v ⬝ᵥ (M * Mᴴ).mulVec v).re = hH.eigenvalues i := by
        have h1 : (M * Mᴴ).mulVec v = Complex.ofReal (hH.eigenvalues i) • v := by
          conv_lhs => rw [spectral_decomp_mul hH]
          have hUv : Uᴴ.mulVec v = Pi.single i 1 := by
            ext j
            have h := congr_fun (congr_fun hU1 j) i
            simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                       Matrix.one_apply, Pi.single_apply, v] at h ⊢
            simpa [eq_comm] using h
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUv]
          ext t
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply, mul_ite,
                     mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
                     Pi.smul_apply, smul_eq_mul, v]
          change U t i * Complex.ofReal (hH.eigenvalues i) = Complex.ofReal (hH.eigenvalues i) * U t i
          ring
        rw [h1, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, ← vecSq_eq_dotProduct, hv1, mul_one]
      have h := hMM'_quad v
      rw [hv1, mul_one, hquad] at h
      exact h

    have hcount : ∀ q : ℝ → ℝ, q 0 = 0 → (∀ x, a_star ^ 2 ≤ x → q x = 1) →
        ∑ i : Fin r, q (ordEig (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β w)).isHermitian i) = (m : ℝ) := by
      intro q hq0 hq1
      have hsv := svd_hermMap_eq M hq0
      have htr1 : (hermMap q (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian).trace.re = (m : ℝ) := by
        rw [← hsv]
        have hcyc : (Mᴴ * hermMap (fun x => if x = 0 then 0 else q x / x) (posSemidef_mul_conjTranspose_self M).isHermitian * M).trace =
            (hermMap (fun x => if x = 0 then 0 else q x / x) (posSemidef_mul_conjTranspose_self M).isHermitian * (M * Mᴴ)).trace := by
          calc (Mᴴ * hermMap (fun x => if x = 0 then 0 else q x / x) (posSemidef_mul_conjTranspose_self M).isHermitian * M).trace
              = (M * (Mᴴ * hermMap (fun x => if x = 0 then 0 else q x / x) (posSemidef_mul_conjTranspose_self M).isHermitian)).trace :=
                Matrix.trace_mul_comm _ _
            _ = ((M * Mᴴ) * hermMap (fun x => if x = 0 then 0 else q x / x) (posSemidef_mul_conjTranspose_self M).isHermitian).trace := by
                rw [Matrix.mul_assoc M Mᴴ]
            _ = (hermMap (fun x => if x = 0 then 0 else q x / x) (posSemidef_mul_conjTranspose_self M).isHermitian * (M * Mᴴ)).trace :=
                Matrix.trace_mul_comm _ _
        have hmul : hermMap (fun x => if x = 0 then 0 else q x / x) (posSemidef_mul_conjTranspose_self M).isHermitian *
            (M * Mᴴ) = hermMap q (posSemidef_mul_conjTranspose_self M).isHermitian := by
          conv_lhs => arg 2; rw [← hermMap_id (posSemidef_mul_conjTranspose_self M).isHermitian]
          rw [hermMap_mul]
          unfold hermMap; congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, id_eq]
            by_cases h0 : (posSemidef_mul_conjTranspose_self M).isHermitian.eigenvalues i = 0
            · simp [h0, hq0]
            · simp [h0, div_mul_cancel₀ _ h0]
          · simp [Matrix.diagonal_apply_ne _ hij]
        rw [hcyc, hmul, hermMap_trace_re]
        calc ∑ i : Fin m, q ((posSemidef_mul_conjTranspose_self M).isHermitian.eigenvalues i)
            = ∑ _i : Fin m, (1 : ℝ) := Finset.sum_congr rfl fun i _ => hq1 _ (hMM'_eig i)
          _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have htr_eq : (hermMap q (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β w)).isHermitian).trace.re =
          (hermMap q (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian).trace.re := by
        have hEq : ∀ (A B : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
            A = B → (hermMap q hA).trace.re = (hermMap q hB).trace.re := by
          rintro A _ hA hB rfl; rfl
        exact hEq _ _ _ _ hMM_eq.symm
      rw [← htr1, ← htr_eq, hermMap_trace_re]
      unfold ordEig
      exact Equiv.sum_comp (Tuple.sort _) (fun j => q ((Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β w)).isHermitian.eigenvalues j))
    let hG := (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β w)).isHermitian
    have hpos_card : (Finset.univ.filter (fun i : Fin r => 0 < ordEig hG i)).card = m := by
      have h := hcount (fun x => if 0 < x then 1 else 0) (by simp)
        (fun x hx => if_pos (lt_of_lt_of_le (sq_pos_of_pos ha) hx))
      have hboole : ∑ i : Fin r, (if 0 < ordEig hG i then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun i : Fin r => 0 < ordEig hG i)).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [hboole] at h
      exact Nat.cast_injective h
    have hge_card : (Finset.univ.filter (fun i : Fin r => a_star ^ 2 ≤ ordEig hG i)).card = m := by
      have h := hcount (fun x => if a_star ^ 2 ≤ x then 1 else 0) (by simp [not_le.mpr (sq_pos_of_pos ha)])
        (fun x hx => if_pos hx)
      have hboole : ∑ i : Fin r, (if a_star ^ 2 ≤ ordEig hG i then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun i : Fin r => a_star ^ 2 ≤ ordEig hG i)).card : ℝ) := by
        simp [Finset.sum_boole]
      rw [hboole] at h
      exact Nat.cast_injective h
    have hnn : ∀ i : Fin r, 0 ≤ ordEig hG i := fun i =>
      (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β w)).eigenvalues_nonneg _

    constructor
    · intro i hi
      by_contra hne
      have hpos : 0 < ordEig hG i := lt_of_le_of_ne (hnn i) (Ne.symm hne)
      have hsub : Finset.univ.filter (fun j : Fin r => i ≤ j) ⊆
          Finset.univ.filter (fun j : Fin r => 0 < ordEig hG j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hpos (ordEig_mono hG hj)
      have hcard_ge : r - i.1 ≤ m := by
        rw [← hpos_card]
        have htail : (Finset.univ.filter (fun j : Fin r => i ≤ j)).card = r - i.1 := by
          have heq : (Finset.univ.filter (fun j : Fin r => i ≤ j)).card +
              (Finset.univ.filter (fun j : Fin r => j < i)).card = r := by
            have hun : Finset.univ.filter (fun j : Fin r => i ≤ j) ∪ Finset.univ.filter (fun j : Fin r => j < i) =
                Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact le_or_gt i j
            have hdj : Disjoint (Finset.univ.filter (fun j : Fin r => i ≤ j))
                (Finset.univ.filter (fun j : Fin r => j < i)) := by
              rw [Finset.disjoint_filter]; intro j _ h1 h2; exact not_lt.mpr h1 h2
            rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fin]
          have hlt : (Finset.univ.filter (fun j : Fin r => j < i)).card = i.1 := by
            have hbij : (Finset.univ.filter (fun j : Fin r => j < i)).card = (Finset.univ : Finset (Fin i.1)).card := by
              refine Finset.card_bij (fun (j : Fin r) (hj : j ∈ Finset.univ.filter (fun j : Fin r => j < i)) =>
                  (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin i.1)) ?_ ?_ ?_
              · intro j _; exact Finset.mem_univ _
              · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin i.1 → ℕ) h)
              · intro t _; exact ⟨⟨t.1, lt_trans t.2 i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          omega
        rw [← htail]
        exact Finset.card_le_card hsub
      omega
    · intro i hi
      by_contra hlt
      push Not at hlt
      have hsub : Finset.univ.filter (fun j : Fin r => a_star ^ 2 ≤ ordEig hG j) ⊆
          Finset.univ.filter (fun j : Fin r => i < j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hle; push Not at hle
        have := ordEig_mono hG hle
        linarith
      have hcard_lt : (Finset.univ.filter (fun j : Fin r => i < j)).card < m := by
        have htail : (Finset.univ.filter (fun j : Fin r => i < j)).card = r - (i.1 + 1) := by
          have heq : (Finset.univ.filter (fun j : Fin r => i < j)).card +
              (Finset.univ.filter (fun j : Fin r => j ≤ i)).card = r := by
            have hun : Finset.univ.filter (fun j : Fin r => i < j) ∪ Finset.univ.filter (fun j : Fin r => j ≤ i) =
                Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact lt_or_ge i j
            have hdj : Disjoint (Finset.univ.filter (fun j : Fin r => i < j))
                (Finset.univ.filter (fun j : Fin r => j ≤ i)) := by
              rw [Finset.disjoint_filter]; intro j _ h1 h2; exact not_lt.mpr h2 h1
            rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fin]
          have hle : (Finset.univ.filter (fun j : Fin r => j ≤ i)).card = i.1 + 1 := by
            have hbij : (Finset.univ.filter (fun j : Fin r => j ≤ i)).card = (Finset.univ : Finset (Fin (i.1 + 1))).card := by
              refine Finset.card_bij (fun (j : Fin r) (hj : j ∈ Finset.univ.filter (fun j : Fin r => j ≤ i)) =>
                  (⟨j.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (i.1 + 1))) ?_ ?_ ?_
              · intro j _; exact Finset.mem_univ _
              · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (i.1 + 1) → ℕ) h)
              · intro t _; exact ⟨⟨t.1, lt_of_le_of_lt (Nat.le_of_lt_succ t.2) i.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ t.2⟩, rfl⟩
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          omega
        have hm_le : m ≤ r := hm w
        omega
      have hge_le := Finset.card_le_card hsub
      omega

  have hpz := heig_profile z hwc
  have hpz' := heig_profile z' hwc'
  have hop : opNorm (Gfull f lam k β z - Gfull f lam k β z') < a_star ^ 2 / 2 :=
    lt_of_le_of_lt (opNorm_le_frobNorm _) hclose
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkr : r - specCard f lam z' < r := by have := hm z'; omega
    let idx : Fin r := ⟨r - specCard f lam z', hkr⟩
    have h0 : ordEig (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z)).isHermitian idx = 0 :=
      hpz.1 idx (by dsimp only [idx]; have := hm z; have := hm z'; omega)
    have h1 : a_star ^ 2 ≤ ordEig (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z')).isHermitian idx :=
      hpz'.2 idx le_rfl
    have hw := ordEig_diff_le_opNorm
      (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z)).isHermitian
      (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z')).isHermitian idx
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (by linarith [sq_nonneg a_star])] at hw
    change ordEig _ idx ≤ opNorm (Gfull f lam k β z - Gfull f lam k β z') at hw
    linarith [sq_pos_of_pos ha]
  · have hkr : r - specCard f lam z < r := by have := hm z; omega
    let idx : Fin r := ⟨r - specCard f lam z, hkr⟩
    have h0 : ordEig (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z')).isHermitian idx = 0 :=
      hpz'.1 idx (by dsimp only [idx]; have := hm z; have := hm z'; omega)
    have h1 : a_star ^ 2 ≤ ordEig (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z)).isHermitian idx :=
      hpz.2 idx le_rfl
    have hw := ordEig_diff_le_opNorm
      (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z)).isHermitian
      (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z')).isHermitian idx
    rw [h0, sub_zero, abs_of_nonneg (by linarith [sq_nonneg a_star])] at hw
    change ordEig _ idx ≤ opNorm (Gfull f lam k β z - Gfull f lam k β z') at hw
    linarith [sq_pos_of_pos ha]

end RandomGridBasis

section FiniteProjectionAndStability

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

noncomputable def Tmat {M : ℕ} (f : G × G → ℂ) (n : Fin M → G) (z : G × G) :
    Matrix (G × G) (Fin M) ℂ :=
  fun p l => Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * xiCol f z (n l) p

noncomputable def KopPrime {M : ℕ} (f : G × G → ℂ) (n : Fin M → G) (z : G × G) :
    Matrix (G × G) (G × G) ℂ :=
  Tmat f n z * (Tmat f n z)ᴴ

noncomputable def Dmat {M : ℕ} (f : G × G → ℂ) (n : Fin M → G) (z : G × G) :
    Matrix (Fin M) (Fin M) ℂ :=
  (Tmat f n z)ᴴ * Tmat f n z

noncomputable def aVec {M : ℕ} (f : G × G → ℂ) (n : Fin M → G) (z : G × G) (i : G) :
    Fin M → ℂ :=
  (Tmat f n z)ᴴ.mulVec (xiCol f z i)

noncomputable def Pfin {M : ℕ} (f : G × G → ℂ) (lam v : ℝ) (n : Fin M → G) (z : G × G)
    (i j : G) : ℂ :=
  star (aVec f n z i) ⬝ᵥ
    (hermMap (phiFn lam v) (Matrix.posSemidef_conjTranspose_mul_self (Tmat f n z)).isHermitian).mulVec
      (aVec f n z j)

omit [DecidableEq G] in
lemma KopPrime_apply {M : ℕ} (f : G × G → ℂ) (n : Fin M → G) (z : G × G) (p q : G × G) :
    KopPrime f n z p q =
      Complex.ofReal ((M : ℝ)⁻¹) * ∑ l : Fin M, xiCol f z (n l) p * star (xiCol f z (n l) q) := by
  rw [KopPrime, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.conjTranspose_apply, Tmat, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) =
      Complex.ofReal ((M : ℝ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  calc Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * xiCol f z (n l) p *
          (Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * (starRingEnd ℂ) (xiCol f z (n l) q))
      = (Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹)) *
          (xiCol f z (n l) p * (starRingEnd ℂ) (xiCol f z (n l) q)) := by ring
    _ = Complex.ofReal ((M : ℝ)⁻¹) * (xiCol f z (n l) p * (starRingEnd ℂ) (xiCol f z (n l) q)) := by
          rw [hsq]

omit [DecidableEq G] in
lemma Dmat_apply {M : ℕ} (f : G × G → ℂ) (n : Fin M → G) (z : G × G) (l₁ l₂ : Fin M) :
    Dmat f n z l₁ l₂ = Complex.ofReal ((M : ℝ)⁻¹) * wFn f (n l₂ - n l₁) (Tshift (n l₁) z) := by
  rw [Dmat, Matrix.mul_apply, ← xiCol_dotProduct_eq_wFn]
  simp only [Matrix.conjTranspose_apply, Tmat, dotProduct, Pi.star_apply, star_mul',
             Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  have hsq : Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) =
      Complex.ofReal ((M : ℝ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * (starRingEnd ℂ) (xiCol f z (n l₁) p) *
          (Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * xiCol f z (n l₂) p)
      = (Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹)) *
          ((starRingEnd ℂ) (xiCol f z (n l₁) p) * xiCol f z (n l₂) p) := by ring
    _ = Complex.ofReal ((M : ℝ)⁻¹) * ((starRingEnd ℂ) (xiCol f z (n l₁) p) * xiCol f z (n l₂) p) := by
          rw [hsq]

omit [DecidableEq G] in
lemma aVec_apply {M : ℕ} (f : G × G → ℂ) (n : Fin M → G) (z : G × G) (i : G) (l : Fin M) :
    aVec f n z i l = Complex.ofReal ((Real.sqrt (M : ℝ))⁻¹) * wFn f (i - n l) (Tshift (n l) z) := by
  rw [← xiCol_dotProduct_eq_wFn]
  simp only [aVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Tmat, Pi.star_apply,
             star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

omit [DecidableEq G] in
lemma aVec_vecNorm_le_one [Nonempty G] {M : ℕ} (hM : 1 ≤ M) {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    (n : Fin M → G) (z : G × G) (i : G) :
    vecNorm (aVec f n z i) ≤ 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold vecNorm
  rw [← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  unfold vecSq
  have hterm : ∀ l : Fin M, ‖aVec f n z i l‖ ^ 2 ≤ (M : ℝ)⁻¹ := fun l => by
    rw [aVec_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt hM_pos.le]
    have hw : ‖wFn f (i - n l) (Tshift (n l) z)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_wFn_le_one hf (i - n l) (Tshift (n l) z),
                 norm_nonneg (wFn f (i - n l) (Tshift (n l) z))]
    calc (M : ℝ)⁻¹ * ‖wFn f (i - n l) (Tshift (n l) z)‖ ^ 2
        ≤ (M : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hM_pos.le)
      _ = (M : ℝ)⁻¹ := mul_one _
  calc ∑ l : Fin M, ‖aVec f n z i l‖ ^ 2
      ≤ ∑ _l : Fin M, (M : ℝ)⁻¹ := Finset.sum_le_sum fun l _ => hterm l
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    mul_inv_cancel₀ hM_pos.ne']

lemma hermMap_eq_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ → ℝ)
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A = B) :
    hermMap q hA = hermMap q hB := by
  subst hAB; rfl

lemma Pfin_eq_KopPrime_form {M : ℕ} {f : G × G → ℂ} {lam v : ℝ} (hv : 0 < v) (ha : 0 < lam - v)
    (n : Fin M → G) (z : G × G) (i j : G) :
    Pfin f lam v n z i j =
      star (xiCol f z i) ⬝ᵥ
        (hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian).mulVec
          (xiCol f z j) := by
  have hpsi0 : psiFn lam v 0 = 0 := psiFn_eq_zero_of_le hv ha.le
  have hsv := svd_hermMap_eq (Tmat f n z)ᴴ hpsi0
  have hphi_eq : hermMap (fun x => if x = 0 then 0 else psiFn lam v x / x)
        (posSemidef_mul_conjTranspose_self (Tmat f n z)ᴴ).isHermitian =
      hermMap (phiFn lam v) (Matrix.posSemidef_conjTranspose_mul_self (Tmat f n z)).isHermitian := by
    refine hermMap_eq_of_eq (phiFn lam v) _ _ ?_
    rw [Matrix.conjTranspose_conjTranspose]
  have hpsi_eq : hermMap (psiFn lam v) (Matrix.posSemidef_conjTranspose_mul_self (Tmat f n z)ᴴ).isHermitian =
      hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian := by
    refine hermMap_eq_of_eq (psiFn lam v) _ _ ?_
    rw [Matrix.conjTranspose_conjTranspose]
  rw [hphi_eq, hpsi_eq] at hsv
  rw [Matrix.conjTranspose_conjTranspose] at hsv
  rw [← hsv]
  unfold Pfin aVec
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq G] in

lemma exists_proj_samples [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ n : Fin M → G,
      avgR (fun z : G × G => frobSq (KopPrime f n z - KopMat f z)) ≤ 1 / (M : ℝ) := by
  let μ : (G × G) × ((G × G) × (G × G)) → ℝ := fun _ => (Fintype.card (G × G) : ℝ)⁻¹
  have hμ : ∀ x, 0 ≤ μ x := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  let X : G → (G × G) × ((G × G) × (G × G)) → ℂ :=
    fun i x => xiCol f x.1 i x.2.1 * star (xiCol f x.1 i x.2.2)
  have hB : avgR (fun i : G => ∑ x : (G × G) × ((G × G) × (G × G)), μ x * ‖X i x‖ ^ 2) ≤ 1 := by
    refine avgR_le_const fun i => ?_
    have hrew : ∑ x : (G × G) × ((G × G) × (G × G)), μ x * ‖X i x‖ ^ 2 =
        avgR (fun z : G × G => (vecSq (xiCol f z i)) ^ 2) := by
      rw [Fintype.sum_prod_type]
      unfold avgR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      unfold vecSq
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [X]; rw [norm_mul, norm_star, mul_pow]
    rw [hrew]
    refine avgR_le_const fun z => ?_
    have hc := vecSq_xiCol_le_one hf z i
    nlinarith [vecSq_nonneg (xiCol f z i)]
  obtain ⟨n, hn⟩ := sample_hilbert_avg μ hμ X hB hM
  refine ⟨n, ?_⟩
  have heq : avgR (fun z : G × G => frobSq (KopPrime f n z - KopMat f z)) =
      ∑ x : (G × G) × ((G × G) × (G × G)),
        μ x * ‖Complex.ofReal ((M : ℝ)⁻¹) * (∑ t : Fin M, X (n t) x) - avg (fun i => X i x)‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    unfold avgR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    unfold frobSq
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.sub_apply, KopPrime_apply, KopMat_apply]
  rw [heq]
  exact hn

lemma norm_Pker_sub_Pfin_le [Nonempty G] {M : ℕ} {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam v a₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) (ha : a₀ ≤ lam - v)
    (n : Fin M → G) {z : G × G} (hgood : ¬ BadSpec f lam v z) (i j : G) :
    ‖Pker f lam z i j - Pfin f lam v n z i j‖ ≤
      ((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * frobNorm (KopPrime f n z - KopMat f z) := by
  rw [Pker_eq_Kop_form hv (by linarith) hgood, Pfin_eq_KopPrime_form hv (by linarith)]
  have hsub : star (xiCol f z i) ⬝ᵥ
        (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian).mulVec (xiCol f z j) -
      star (xiCol f z i) ⬝ᵥ
        (hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian).mulVec (xiCol f z j) =
      star (xiCol f z i) ⬝ᵥ
        (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian -
         hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian).mulVec (xiCol f z j) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [hsub]
  have hst : vecNorm (star (xiCol f z i)) = vecNorm (xiCol f z i) := by unfold vecNorm vecSq; simp
  have h1 : ‖star (xiCol f z i) ⬝ᵥ
        (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian -
         hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian).mulVec (xiCol f z j)‖ ≤
      frobNorm (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian -
                hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian) := by
    calc _ ≤ vecNorm (star (xiCol f z i)) *
            vecNorm ((hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian -
                      hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian).mulVec (xiCol f z j)) :=
          norm_dotProduct_le_vecNorm _ _
      _ ≤ 1 * (frobNorm _ * 1) := by
          rw [hst]
          refine mul_le_mul (vecNorm_xiCol_le_one hf z i) ?_ (vecNorm_nonneg _) (by norm_num)
          exact (vecNorm_mulVec_le_frobNorm _ _).trans
            (mul_le_mul_of_nonneg_left (vecNorm_xiCol_le_one hf z j) (frobNorm_nonneg _))
      _ = frobNorm _ := by ring
  have hL_nn : 0 ≤ (2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2 := by positivity
  have hlip := hermMap_frob_lipschitz (psiFn lam v)
    (KopMat_posSemidef f z).isHermitian (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian
    hL_nn (fun p q => psiFn_lipschitz hv ha₀ ha _ _)
  have hrev : frobNorm (KopMat f z - KopPrime f n z) = frobNorm (KopPrime f n z - KopMat f z) := by
    unfold frobNorm frobSq
    congr 1; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]
  calc _ ≤ frobNorm (hermMap (psiFn lam v) (KopMat_posSemidef f z).isHermitian -
                      hermMap (psiFn lam v) (posSemidef_mul_conjTranspose_self (Tmat f n z)).isHermitian) := h1
    _ ≤ ((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * frobNorm (KopMat f z - KopPrime f n z) := hlip
    _ = ((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * frobNorm (KopPrime f n z - KopMat f z) := by rw [hrev]

omit [DecidableEq G] in

lemma Pfin_perturbation [Nonempty G] {M : ℕ} (hM : 1 ≤ M) {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam v a₀ τ₀ : ℝ} (hv : 0 < v) (ha₀ : 0 < a₀) (ha : a₀ ≤ lam - v) (hτ₀ : 0 ≤ τ₀)
    (n : Fin M → G) {z z' : G × G} {i j i' j' : G}
    (hD : ∀ l₁ l₂ : Fin M,
      ‖wFn f (n l₂ - n l₁) (Tshift (n l₁) z) - wFn f (n l₂ - n l₁) (Tshift (n l₁) z')‖ ≤ τ₀)
    (ha_i : ∀ l : Fin M, ‖wFn f (i - n l) (Tshift (n l) z) - wFn f (i' - n l) (Tshift (n l) z')‖ ≤ τ₀)
    (ha_j : ∀ l : Fin M, ‖wFn f (j - n l) (Tshift (n l) z) - wFn f (j' - n l) (Tshift (n l) z')‖ ≤ τ₀) :
    ‖Pfin f lam v n z i j - Pfin f lam v n z' i' j'‖ ≤
      (2 * a₀⁻¹ ^ 2 + (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3)) * τ₀ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfD : frobNorm (Dmat f n z - Dmat f n z') ≤ τ₀ := by
    unfold frobNorm
    rw [← Real.sqrt_sq hτ₀]
    refine Real.sqrt_le_sqrt ?_
    unfold frobSq
    have hterm : ∀ l₁ l₂ : Fin M, ‖(Dmat f n z - Dmat f n z') l₁ l₂‖ ^ 2 ≤ (M : ℝ)⁻¹ ^ 2 * τ₀ ^ 2 := fun l₁ l₂ => by
      rw [Matrix.sub_apply, Dmat_apply, Dmat_apply, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hD l₁ l₂) 2) (sq_nonneg _)
    calc ∑ l₁ : Fin M, ∑ l₂ : Fin M, ‖(Dmat f n z - Dmat f n z') l₁ l₂‖ ^ 2
        ≤ ∑ _l₁ : Fin M, ∑ _l₂ : Fin M, (M : ℝ)⁻¹ ^ 2 * τ₀ ^ 2 :=
          Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum fun l₂ _ => hterm l₁ l₂
      _ = (M : ℝ) * ((M : ℝ) * ((M : ℝ)⁻¹ ^ 2 * τ₀ ^ 2)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = τ₀ ^ 2 := by field_simp [hM_pos.ne']
  have hva : ∀ (u u' : G),
      (∀ l : Fin M, ‖wFn f (u - n l) (Tshift (n l) z) - wFn f (u' - n l) (Tshift (n l) z')‖ ≤ τ₀) →
      vecNorm (aVec f n z u - aVec f n z' u') ≤ τ₀ := by
    intro u u' hu
    unfold vecNorm
    rw [← Real.sqrt_sq hτ₀]
    refine Real.sqrt_le_sqrt ?_
    unfold vecSq
    have hterm : ∀ l : Fin M, ‖(aVec f n z u - aVec f n z' u') l‖ ^ 2 ≤ (M : ℝ)⁻¹ * τ₀ ^ 2 := fun l => by
      rw [Pi.sub_apply, aVec_apply, aVec_apply, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
          Real.sq_sqrt hM_pos.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu l) 2) (inv_nonneg.mpr hM_pos.le)
    calc ∑ l : Fin M, ‖(aVec f n z u - aVec f n z' u') l‖ ^ 2
        ≤ ∑ _l : Fin M, (M : ℝ)⁻¹ * τ₀ ^ 2 := Finset.sum_le_sum fun l _ => hterm l
      _ = (M : ℝ) * ((M : ℝ)⁻¹ * τ₀ ^ 2) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = τ₀ ^ 2 := by field_simp [hM_pos.ne']
  have hvi : vecNorm (aVec f n z i - aVec f n z' i') ≤ τ₀ := hva i i' ha_i
  have hvj : vecNorm (aVec f n z j - aVec f n z' j') ≤ τ₀ := hva j j' ha_j
  let Φ := hermMap (phiFn lam v) (Matrix.posSemidef_conjTranspose_mul_self (Tmat f n z)).isHermitian
  let Φ' := hermMap (phiFn lam v) (Matrix.posSemidef_conjTranspose_mul_self (Tmat f n z')).isHermitian
  have hΦ_op : opNorm Φ ≤ a₀⁻¹ ^ 2 :=
    hermMap_opNorm_le _ (sq_nonneg _) (fun l => phiFn_abs_le hv ha₀ ha _)
  have hΦ'_op : opNorm Φ' ≤ a₀⁻¹ ^ 2 :=
    hermMap_opNorm_le _ (sq_nonneg _) (fun l => phiFn_abs_le hv ha₀ ha _)
  have hLφ_nn : 0 ≤ ((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3 := by positivity
  have hΦ_diff : opNorm (Φ - Φ') ≤ (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * τ₀ := by
    calc opNorm (Φ - Φ') ≤ frobNorm (Φ - Φ') := opNorm_le_frobNorm _
      _ ≤ (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * frobNorm (Dmat f n z - Dmat f n z') :=
          hermMap_frob_lipschitz (phiFn lam v) _ _ hLφ_nn (fun l₁ l₂ => phiFn_lipschitz hv ha₀ ha _ _)
      _ ≤ (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * τ₀ :=
          mul_le_mul_of_nonneg_left hfD hLφ_nn

  let a := aVec f n z i
  let a' := aVec f n z' i'
  let b := aVec f n z j
  let b' := aVec f n z' j'
  have htel : Pfin f lam v n z i j - Pfin f lam v n z' i' j' =
      star (a - a') ⬝ᵥ Φ.mulVec b + star a' ⬝ᵥ (Φ - Φ').mulVec b + star a' ⬝ᵥ Φ'.mulVec (b - b') := by
    unfold Pfin
    change star a ⬝ᵥ Φ.mulVec b - star a' ⬝ᵥ Φ'.mulVec b' = _
    rw [star_sub, sub_dotProduct, Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_sub, dotProduct_sub]
    ring
  have hst : ∀ x : Fin M → ℂ, vecNorm (star x) = vecNorm x := fun x => by unfold vecNorm vecSq; simp
  have ht1 : ‖star (a - a') ⬝ᵥ Φ.mulVec b‖ ≤ a₀⁻¹ ^ 2 * τ₀ := by
    calc ‖star (a - a') ⬝ᵥ Φ.mulVec b‖
        ≤ vecNorm (star (a - a')) * vecNorm (Φ.mulVec b) := norm_dotProduct_le_vecNorm _ _
      _ = vecNorm (a - a') * vecNorm (Φ.mulVec b) := by rw [hst]
      _ ≤ τ₀ * (a₀⁻¹ ^ 2 * 1) := by
          refine mul_le_mul hvi ?_ (vecNorm_nonneg _) hτ₀
          calc vecNorm (Φ.mulVec b) ≤ opNorm Φ * vecNorm b := vecNorm_mulVec_le_opNorm Φ b
            _ ≤ a₀⁻¹ ^ 2 * 1 := mul_le_mul hΦ_op (aVec_vecNorm_le_one hM hf n z j) (vecNorm_nonneg _) (sq_nonneg _)
      _ = a₀⁻¹ ^ 2 * τ₀ := by ring
  have ht2 : ‖star a' ⬝ᵥ (Φ - Φ').mulVec b‖ ≤
      (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * τ₀ := by
    calc ‖star a' ⬝ᵥ (Φ - Φ').mulVec b‖
        ≤ vecNorm (star a') * vecNorm ((Φ - Φ').mulVec b) := norm_dotProduct_le_vecNorm _ _
      _ = vecNorm a' * vecNorm ((Φ - Φ').mulVec b) := by rw [hst]
      _ ≤ 1 * ((((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * τ₀ * 1) := by
          refine mul_le_mul (aVec_vecNorm_le_one hM hf n z' i') ?_ (vecNorm_nonneg _) (by norm_num)
          calc vecNorm ((Φ - Φ').mulVec b) ≤ opNorm (Φ - Φ') * vecNorm b := vecNorm_mulVec_le_opNorm _ _
            _ ≤ (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * τ₀ * 1 :=
                mul_le_mul hΦ_diff (aVec_vecNorm_le_one hM hf n z j) (vecNorm_nonneg _)
                  (mul_nonneg hLφ_nn hτ₀)
      _ = (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * τ₀ := by ring
  have ht3 : ‖star a' ⬝ᵥ Φ'.mulVec (b - b')‖ ≤ a₀⁻¹ ^ 2 * τ₀ := by
    calc ‖star a' ⬝ᵥ Φ'.mulVec (b - b')‖
        ≤ vecNorm (star a') * vecNorm (Φ'.mulVec (b - b')) := norm_dotProduct_le_vecNorm _ _
      _ = vecNorm a' * vecNorm (Φ'.mulVec (b - b')) := by rw [hst]
      _ ≤ 1 * (a₀⁻¹ ^ 2 * τ₀) := by
          refine mul_le_mul (aVec_vecNorm_le_one hM hf n z' i') ?_ (vecNorm_nonneg _) (by norm_num)
          calc vecNorm (Φ'.mulVec (b - b')) ≤ opNorm Φ' * vecNorm (b - b') := vecNorm_mulVec_le_opNorm _ _
            _ ≤ a₀⁻¹ ^ 2 * τ₀ := mul_le_mul hΦ'_op hvj (vecNorm_nonneg _) (sq_nonneg _)
      _ = a₀⁻¹ ^ 2 * τ₀ := by ring
  rw [htel]
  calc ‖star (a - a') ⬝ᵥ Φ.mulVec b + star a' ⬝ᵥ (Φ - Φ').mulVec b + star a' ⬝ᵥ Φ'.mulVec (b - b')‖
      ≤ ‖star (a - a') ⬝ᵥ Φ.mulVec b + star a' ⬝ᵥ (Φ - Φ').mulVec b‖ + ‖star a' ⬝ᵥ Φ'.mulVec (b - b')‖ :=
        norm_add_le _ _
    _ ≤ ‖star (a - a') ⬝ᵥ Φ.mulVec b‖ + ‖star a' ⬝ᵥ (Φ - Φ').mulVec b‖ + ‖star a' ⬝ᵥ Φ'.mulVec (b - b')‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ a₀⁻¹ ^ 2 * τ₀ + (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3) * τ₀ + a₀⁻¹ ^ 2 * τ₀ := by linarith
    _ = (2 * a₀⁻¹ ^ 2 + (((2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2) * a₀⁻¹ + a₀⁻¹ ^ 3)) * τ₀ := by ring

noncomputable def tVec {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) (l : Fin r) : ℂ :=
  Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
    ∑ j : Fin J, Complex.ofReal (((β j l).1 : ℝ) / (Q : ℝ)) * Pker f lam z 0 (k j)

noncomputable def Cmat {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (h : G) (z : G × G) : Matrix (Fin r) (Fin r) ℂ :=
  (Wfull f lam k β (Tshift h z))ᴴ * Smat h * Wfull f lam k β z

lemma Gfull_apply {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (z : G × G) (l₁ l₂ : Fin r) :
    Gfull f lam k β z l₁ l₂ =
      Complex.ofReal ((J : ℝ)⁻¹) *
        ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
            Pker f lam z (k j₁) (k j₂) := by
  rw [Gfull, Matrix.mul_apply]
  have hsq : Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) =
      Complex.ofReal ((J : ℝ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [Matrix.conjTranspose_apply, Wfull, wCol, star_mul', star_sum, Complex.star_def,
             Complex.conj_ofReal]
  have hexp : ∑ a : G,
        (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          ∑ j₁ : Fin J, Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ)) * (starRingEnd ℂ) (cVec f lam z (k j₁) a)) *
        (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          ∑ j₂ : Fin J, Complex.ofReal (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) * cVec f lam z (k j₂) a) =
      ∑ a : G, ∑ j₁ : Fin J, ∑ j₂ : Fin J,
        Complex.ofReal ((J : ℝ)⁻¹) *
          (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
            ((starRingEnd ℂ) (cVec f lam z (k j₁) a) * cVec f lam z (k j₂) a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Complex.ofReal_mul]
    have hmul : Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ)) * (starRingEnd ℂ) (cVec f lam z (k j₁) a)) *
          (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
            (Complex.ofReal (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) * cVec f lam z (k j₂) a)) =
        (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹)) *
          (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ)) * Complex.ofReal (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) *
            ((starRingEnd ℂ) (cVec f lam z (k j₁) a) * cVec f lam z (k j₂) a)) := by ring
    rw [hmul, hsq]
  rw [hexp]
  calc ∑ a : G, ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          Complex.ofReal ((J : ℝ)⁻¹) *
            (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
              ((starRingEnd ℂ) (cVec f lam z (k j₁) a) * cVec f lam z (k j₂) a))
      = ∑ j₁ : Fin J, ∑ a : G, ∑ j₂ : Fin J,
          Complex.ofReal ((J : ℝ)⁻¹) *
            (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
              ((starRingEnd ℂ) (cVec f lam z (k j₁) a) * cVec f lam z (k j₂) a)) := Finset.sum_comm
    _ = ∑ j₁ : Fin J, ∑ j₂ : Fin J, ∑ a : G,
          Complex.ofReal ((J : ℝ)⁻¹) *
            (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
              ((starRingEnd ℂ) (cVec f lam z (k j₁) a) * cVec f lam z (k j₂) a)) :=
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    _ = Complex.ofReal ((J : ℝ)⁻¹) * ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
            Pker f lam z (k j₁) (k j₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [← cVec_dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum]
        rfl

lemma Cmat_apply {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (h : G) (z : G × G) (l₁ l₂ : Fin r) :
    Cmat f lam k β h z l₁ l₂ =
      Complex.ofReal ((J : ℝ)⁻¹) *
        ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
            Pker f lam z (k j₁ + h) (k j₂) := by
  have h1 : Cmat f lam k β h z l₁ l₂ =
      star (wCol f lam k β (Tshift h z) l₁) ⬝ᵥ (Smat h).mulVec (wCol f lam k β z l₂) := by
    rw [Cmat, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, Wfull]
    refine Finset.sum_congr rfl fun a _ => ?_
    rfl
  rw [h1]
  have hsq : Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) =
      Complex.ofReal ((J : ℝ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hS_w : ∀ a : G, (Smat h).mulVec (wCol f lam k β z l₂) a =
      Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
        ∑ j₂ : Fin J, Complex.ofReal (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) *
          (Smat h).mulVec (cVec f lam z (k j₂)) a := fun a => by
    rw [Smat_mulVec]; unfold wCol; simp_rw [Smat_mulVec]
  have hcip : ∀ j₁ j₂ : Fin J,
      star (cVec f lam (Tshift h z) (k j₁)) ⬝ᵥ (Smat h).mulVec (cVec f lam z (k j₂)) =
        Pker f lam z (k j₁ + h) (k j₂) := fun j₁ j₂ => by
    rw [cVec_Tshift, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have hS1 : (Smat h)ᴴ * Smat h = 1 := Matrix.mem_unitaryGroup_iff'.mp (Smat_unitary h)
    rw [hS1, Matrix.one_mulVec, cVec_dotProduct]
  simp only [dotProduct, Pi.star_apply, hS_w]
  simp only [wCol, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
  have hexp : ∑ a : G,
        (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          ∑ j₁ : Fin J, Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ)) *
            (starRingEnd ℂ) (cVec f lam (Tshift h z) (k j₁) a)) *
        (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          ∑ j₂ : Fin J, Complex.ofReal (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) *
            (Smat h).mulVec (cVec f lam z (k j₂)) a) =
      ∑ a : G, ∑ j₁ : Fin J, ∑ j₂ : Fin J,
        Complex.ofReal ((J : ℝ)⁻¹) *
          (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
            ((starRingEnd ℂ) (cVec f lam (Tshift h z) (k j₁) a) * (Smat h).mulVec (cVec f lam z (k j₂)) a)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Complex.ofReal_mul]
    have hmul : Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
          (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ)) * (starRingEnd ℂ) (cVec f lam (Tshift h z) (k j₁) a)) *
          (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) *
            (Complex.ofReal (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) * (Smat h).mulVec (cVec f lam z (k j₂)) a)) =
        (Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹) * Complex.ofReal ((Real.sqrt (J : ℝ))⁻¹)) *
          (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ)) * Complex.ofReal (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) *
            ((starRingEnd ℂ) (cVec f lam (Tshift h z) (k j₁) a) * (Smat h).mulVec (cVec f lam z (k j₂)) a)) := by ring
    rw [hmul, hsq]
  rw [hexp]
  calc ∑ a : G, ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          Complex.ofReal ((J : ℝ)⁻¹) *
            (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
              ((starRingEnd ℂ) (cVec f lam (Tshift h z) (k j₁) a) * (Smat h).mulVec (cVec f lam z (k j₂)) a))
      = ∑ j₁ : Fin J, ∑ a : G, ∑ j₂ : Fin J,
          Complex.ofReal ((J : ℝ)⁻¹) *
            (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
              ((starRingEnd ℂ) (cVec f lam (Tshift h z) (k j₁) a) * (Smat h).mulVec (cVec f lam z (k j₂)) a)) :=
        Finset.sum_comm
    _ = ∑ j₁ : Fin J, ∑ j₂ : Fin J, ∑ a : G,
          Complex.ofReal ((J : ℝ)⁻¹) *
            (Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
              ((starRingEnd ℂ) (cVec f lam (Tshift h z) (k j₁) a) * (Smat h).mulVec (cVec f lam z (k j₂)) a)) :=
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    _ = Complex.ofReal ((J : ℝ)⁻¹) * ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
            Pker f lam z (k j₁ + h) (k j₂) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [← hcip j₁ j₂, dotProduct, Finset.mul_sum, Finset.mul_sum]
        rfl

noncomputable def Gsub {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (m : ℕ) (hm : m ≤ r) (z : G × G) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => Gfull f lam k β z ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨j.1, lt_of_lt_of_le j.2 hm⟩

lemma Gsub_isHermitian {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (m : ℕ) (hm : m ≤ r) (z : G × G) :
    (Gsub f lam k β m hm z).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Gsub]
  have hG : (Gfull f lam k β z).IsHermitian :=
    (Matrix.posSemidef_conjTranspose_mul_self (Wfull f lam k β z)).isHermitian
  exact congr_fun (congr_fun hG.eq ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ⟨j.1, lt_of_lt_of_le j.2 hm⟩

noncomputable def thetaSub {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (a_star : ℝ) (m : ℕ) (hm : m ≤ r) (z : G × G) :
    Matrix (Fin m) (Fin m) ℂ :=
  hermMap (invSqrtClamp (a_star ^ 2)) (Gsub_isHermitian f lam k β m hm z)

noncomputable def Csub {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (m : ℕ) (hm : m ≤ r) (h : G) (z : G × G) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => Cmat f lam k β h z ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨j.1, lt_of_lt_of_le j.2 hm⟩

noncomputable def tSub {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) (m : ℕ) (hm : m ≤ r) (z : G × G) : Fin m → ℂ :=
  fun i => tVec f lam k β z ⟨i.1, lt_of_lt_of_le i.2 hm⟩

lemma thetaSub_frobNorm_le {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) {a_star : ℝ} (ha : 0 < a_star) (m : ℕ) (hm : m ≤ r) (z : G × G) :
    frobNorm (thetaSub f lam k β a_star m hm z) ≤ Real.sqrt (r : ℝ) * a_star⁻¹ := by
  unfold frobNorm thetaSub
  rw [hermMap_frobSq]
  have hsq : ∑ i : Fin m, (invSqrtClamp (a_star ^ 2) ((Gsub_isHermitian f lam k β m hm z).eigenvalues i)) ^ 2 ≤
      (r : ℝ) * a_star⁻¹ ^ 2 := by
    calc ∑ i : Fin m, (invSqrtClamp (a_star ^ 2) ((Gsub_isHermitian f lam k β m hm z).eigenvalues i)) ^ 2
        ≤ ∑ _i : Fin m, a_star⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := invSqrtClamp_abs_le (sq_pos_of_pos ha) ((Gsub_isHermitian f lam k β m hm z).eigenvalues i)
          rw [Real.sqrt_sq ha.le] at h1
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (m : ℝ) * a_star⁻¹ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (r : ℝ) * a_star⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
  calc Real.sqrt (∑ i : Fin m, (invSqrtClamp (a_star ^ 2) ((Gsub_isHermitian f lam k β m hm z).eigenvalues i)) ^ 2)
      ≤ Real.sqrt ((r : ℝ) * a_star⁻¹ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (r : ℝ) * a_star⁻¹ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ha.le)]

lemma thetaSub_diff_le {J r Q : ℕ} (f : G × G → ℂ) (lam : ℝ) (k : Fin J → G)
    (β : Fin J → Fin r → Fin Q) {a_star : ℝ} (ha : 0 < a_star) (m : ℕ) (hm : m ≤ r) (z z' : G × G) :
    frobNorm (thetaSub f lam k β a_star m hm z - thetaSub f lam k β a_star m hm z') ≤
      (2 * a_star ^ 3)⁻¹ * frobNorm (Gfull f lam k β z - Gfull f lam k β z') := by
  have hL : 0 ≤ (2 * a_star ^ 3)⁻¹ := by positivity
  have h1 : frobNorm (thetaSub f lam k β a_star m hm z - thetaSub f lam k β a_star m hm z') ≤
      (2 * a_star ^ 3)⁻¹ * frobNorm (Gsub f lam k β m hm z - Gsub f lam k β m hm z') := by
    refine hermMap_frob_lipschitz (invSqrtClamp (a_star ^ 2)) _ _ hL fun i j => ?_
    have hlip := invSqrtClamp_lipschitz (sq_pos_of_pos ha)
      ((Gsub_isHermitian f lam k β m hm z).eigenvalues i)
      ((Gsub_isHermitian f lam k β m hm z').eigenvalues j)
    rw [Real.sqrt_sq ha.le] at hlip
    have hpow : 2 * a_star ^ 2 * a_star = 2 * a_star ^ 3 := by ring
    rwa [hpow] at hlip
  have hsub_le : frobNorm (Gsub f lam k β m hm z - Gsub f lam k β m hm z') ≤
      frobNorm (Gfull f lam k β z - Gfull f lam k β z') := by
    refine Real.sqrt_le_sqrt ?_
    unfold frobSq
    have hrow : ∀ i : Fin m,
        ∑ j : Fin m, ‖(Gsub f lam k β m hm z - Gsub f lam k β m hm z') i j‖ ^ 2 ≤
          ∑ j : Fin r, ‖(Gfull f lam k β z - Gfull f lam k β z') ⟨i.1, lt_of_lt_of_le i.2 hm⟩ j‖ ^ 2 := by
      intro i
      calc ∑ j : Fin m, ‖(Gsub f lam k β m hm z - Gsub f lam k β m hm z') i j‖ ^ 2
          = ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m),
              ‖(Gfull f lam k β z - Gfull f lam k β z') ⟨i.1, lt_of_lt_of_le i.2 hm⟩ j‖ ^ 2 := by
            refine Finset.sum_bij (fun (j : Fin m) _ => (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin r)) ?_ ?_ ?_ ?_
            · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
            · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
            · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
        _ ≤ ∑ j : Fin r, ‖(Gfull f lam k β z - Gfull f lam k β z') ⟨i.1, lt_of_lt_of_le i.2 hm⟩ j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    calc ∑ i : Fin m, ∑ j : Fin m, ‖(Gsub f lam k β m hm z - Gsub f lam k β m hm z') i j‖ ^ 2
        ≤ ∑ i : Fin m, ∑ j : Fin r, ‖(Gfull f lam k β z - Gfull f lam k β z') ⟨i.1, lt_of_lt_of_le i.2 hm⟩ j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m),
            ∑ j : Fin r, ‖(Gfull f lam k β z - Gfull f lam k β z') i j‖ ^ 2 := by
          refine Finset.sum_bij (fun (i : Fin m) _ => (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin r)) ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
          · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
      _ ≤ ∑ i : Fin r, ∑ j : Fin r, ‖(Gfull f lam k β z - Gfull f lam k β z') i j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_left hsub_le hL)

lemma bundleL_eq_tSub_thetaSub {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} {β : Fin J → Fin r → Fin Q}
    {z : G × G} (hwc : WellCond f lam k hm a_star β z) {m : ℕ} (hm_le : m ≤ r)
    (hm_eq : specCard f lam z = m) (j : Fin r) :
    bundleL (chosenU f lam k hm a_star β) z j =
      if hj : j.1 < m then ((thetaSub f lam k β a_star m hm_le z)ᵀ.mulVec (tSub f lam k β m hm_le z)) ⟨j.1, hj⟩ else 0 := by
  subst hm_eq
  unfold bundleL chosenU
  by_cases hj : j.1 < specCard f lam z
  · rw [dif_pos hj, dif_pos hj, if_pos hwc]
    have hth : thetaMat f lam k β a_star z (hm z) = thetaSub f lam k β a_star (specCard f lam z) hm_le z := by
      unfold thetaMat thetaSub
      refine hermMap_eq_of_eq (invSqrtClamp (a_star ^ 2)) _ _ ?_
      ext s t; simp [Gsub, Gfull, Matrix.mul_apply, W0mat, Wfull]
    rw [polarFrame, hth, Matrix.mul_apply, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hW0 : Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * W0mat f lam k β z (hm z) 0 l =
        tSub f lam k β (specCard f lam z) hm_le z l := by
      unfold W0mat wCol tSub tVec cVec Pker
      rw [← mul_assoc, mul_comm (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ))), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      have hsq : Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
          Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) = Complex.ofReal (Fintype.card G : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      calc Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
              (Complex.ofReal (((β t ⟨l.1, lt_of_lt_of_le l.2 (hm z)⟩).1 : ℝ) / (Q : ℝ)) *
                (Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) * Pmat f lam z 0 (k t)))
          = Complex.ofReal (((β t ⟨l.1, lt_of_lt_of_le l.2 (hm z)⟩).1 : ℝ) / (Q : ℝ)) *
              ((Complex.ofReal (Real.sqrt (Fintype.card G : ℝ)) *
                Complex.ofReal (Real.sqrt (Fintype.card G : ℝ))) * Pmat f lam z 0 (k t)) := by ring
        _ = Complex.ofReal (((β t ⟨l.1, lt_of_lt_of_le l.2 (hm z)⟩).1 : ℝ) / (Q : ℝ)) *
              (Complex.ofReal (Fintype.card G : ℝ) * Pmat f lam z 0 (k t)) := by rw [hsq]
    rw [← mul_assoc, hW0, mul_comm]
  · rw [dif_neg hj, dif_neg hj, mul_zero]

lemma bundleSigma_eq_thetaSub_Csub {J r Q : ℕ} {f : G × G → ℂ} {lam : ℝ} {k : Fin J → G}
    {hm : ∀ z, specCard f lam z ≤ r} {a_star : ℝ} (ha : 0 < a_star) {β : Fin J → Fin r → Fin Q}
    {h : G} {z : G × G}
    (hwc : WellCond f lam k hm a_star β z) (hwc_h : WellCond f lam k hm a_star β (Tshift h z))
    {m : ℕ} (hm_le : m ≤ r) (hm_eq : specCard f lam z = m) (i j : Fin r) :
    bundleSigma f lam (chosenU f lam k hm a_star β) h z i j =
      if hi : i.1 < m then
        if hj : j.1 < m then
          (thetaSub f lam k β a_star m hm_le (Tshift h z) * Csub f lam k β m hm_le h z *
            thetaSub f lam k β a_star m hm_le z) ⟨i.1, hi⟩ ⟨j.1, hj⟩
        else 0
      else if i = j then 1 else 0 := by
  have hm_h : specCard f lam (Tshift h z) = m := (specCard_Tshift f lam h z).trans hm_eq
  have hact : actDimFn f lam (z.1 - z.2) = m := (specCard_eq_actDimFn f lam z).symm.trans hm_eq
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · rw [dif_pos hi, dif_pos hj]
      unfold bundleSigma
      rw [hact, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
      have h1Q : (if i = j then (1 : ℂ) else 0) - actProj (r := r) m i j = 0 := by
        unfold actProj; by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal_apply_eq, hi]
        · simp [hij]
      rw [h1Q, add_zero]
      have hcol_z : ∀ a : G, chosenU f lam k hm a_star β z a j =
          ∑ t : Fin m, Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩ *
            thetaSub f lam k β a_star m hm_le z t ⟨j.1, hj⟩ := by
        intro a
        have hj' : j.1 < specCard f lam z := by omega
        unfold chosenU
        rw [dif_pos hj', if_pos hwc]
        have hEq_th : ∀ (n : ℕ) (hn : n ≤ r) (heq : specCard f lam z = n) (hj_n : j.1 < n),
            polarFrame f lam k β a_star z (hm z) a ⟨j.1, hj'⟩ =
            ∑ t : Fin n, Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hn⟩ *
              thetaSub f lam k β a_star n hn z t ⟨j.1, hj_n⟩ := by
          intro n hn heq hj_n; subst heq
          have hth : thetaMat f lam k β a_star z (hm z) = thetaSub f lam k β a_star (specCard f lam z) hn z := by
            unfold thetaMat thetaSub
            refine hermMap_eq_of_eq (invSqrtClamp (a_star ^ 2)) _ _ ?_
            ext s t; simp [Gsub, Gfull, Matrix.mul_apply, W0mat, Wfull]
          rw [polarFrame, hth, Matrix.mul_apply]
          rfl
        exact hEq_th m hm_le hm_eq hj
      have hcol_h : ∀ b : G, chosenU f lam k hm a_star β (Tshift h z) b i =
          ∑ s : Fin m, Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hm_le⟩ *
            thetaSub f lam k β a_star m hm_le (Tshift h z) s ⟨i.1, hi⟩ := by
        intro b
        have hi' : i.1 < specCard f lam (Tshift h z) := by omega
        unfold chosenU
        rw [dif_pos hi', if_pos hwc_h]
        have hEq_th : ∀ (n : ℕ) (hn : n ≤ r) (heq : specCard f lam (Tshift h z) = n) (hi_n : i.1 < n),
            polarFrame f lam k β a_star (Tshift h z) (hm (Tshift h z)) b ⟨i.1, hi'⟩ =
            ∑ s : Fin n, Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hn⟩ *
              thetaSub f lam k β a_star n hn (Tshift h z) s ⟨i.1, hi_n⟩ := by
          intro n hn heq hi_n; subst heq
          have hth : thetaMat f lam k β a_star (Tshift h z) (hm (Tshift h z)) =
              thetaSub f lam k β a_star (specCard f lam (Tshift h z)) hn (Tshift h z) := by
            unfold thetaMat thetaSub
            refine hermMap_eq_of_eq (invSqrtClamp (a_star ^ 2)) _ _ ?_
            ext s t; simp [Gsub, Gfull, Matrix.mul_apply, W0mat, Wfull]
          rw [polarFrame, hth, Matrix.mul_apply]
          rfl
        exact hEq_th m hm_le hm_h hi
      have hth_h_herm : ∀ s : Fin m,
          star (thetaSub f lam k β a_star m hm_le (Tshift h z) s ⟨i.1, hi⟩) =
            thetaSub f lam k β a_star m hm_le (Tshift h z) ⟨i.1, hi⟩ s := fun s => by
        have hH := (hermMap_isHermitian (invSqrtClamp (a_star ^ 2))
          (Gsub_isHermitian f lam k β m hm_le (Tshift h z))).eq
        exact congr_fun (congr_fun hH ⟨i.1, hi⟩) s
      have hlhs : ((chosenU f lam k hm a_star β (Tshift h z))ᴴ * Smat h * chosenU f lam k hm a_star β z) i j =
          ∑ s : Fin m, ∑ t : Fin m,
            thetaSub f lam k β a_star m hm_le (Tshift h z) ⟨i.1, hi⟩ s *
              Csub f lam k β m hm_le h z s t *
              thetaSub f lam k β a_star m hm_le z t ⟨j.1, hj⟩ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hcol_z, hcol_h, star_sum, star_mul',
                   hth_h_herm]
        have hCsub : ∀ s t : Fin m,
            Csub f lam k β m hm_le h z s t =
              ∑ a : G, (∑ b : G, star (Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hm_le⟩) * Smat h b a) *
                Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩ := fun s t => by
          simp only [Csub, Cmat, Matrix.mul_apply, Matrix.conjTranspose_apply]
        simp_rw [hCsub]
        have hexp_lhs : ∑ a : G, (∑ b : G,
              (∑ s : Fin m, star (Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hm_le⟩) *
                thetaSub f lam k β a_star m hm_le (Tshift h z) ⟨i.1, hi⟩ s) * Smat h b a) *
              (∑ t : Fin m, Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩ *
                thetaSub f lam k β a_star m hm_le z t ⟨j.1, hj⟩) =
            ∑ a : G, ∑ b : G, ∑ s : Fin m, ∑ t : Fin m,
              thetaSub f lam k β a_star m hm_le (Tshift h z) ⟨i.1, hi⟩ s *
                (star (Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hm_le⟩) * Smat h b a *
                  Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩) *
                thetaSub f lam k β a_star m hm_le z t ⟨j.1, hj⟩ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by ring
        have hexp_rhs : ∑ s : Fin m, ∑ t : Fin m,
              thetaSub f lam k β a_star m hm_le (Tshift h z) ⟨i.1, hi⟩ s *
                (∑ a : G, (∑ b : G, star (Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hm_le⟩) * Smat h b a) *
                  Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩) *
                thetaSub f lam k β a_star m hm_le z t ⟨j.1, hj⟩ =
            ∑ s : Fin m, ∑ t : Fin m, ∑ a : G, ∑ b : G,
              thetaSub f lam k β a_star m hm_le (Tshift h z) ⟨i.1, hi⟩ s *
                (star (Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hm_le⟩) * Smat h b a *
                  Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩) *
                thetaSub f lam k β a_star m hm_le z t ⟨j.1, hj⟩ := by
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        calc _ = ∑ a : G, ∑ b : G, ∑ s : Fin m, ∑ t : Fin m,
                thetaSub f lam k β a_star m hm_le (Tshift h z) ⟨i.1, hi⟩ s *
                  (star (Wfull f lam k β (Tshift h z) b ⟨s.1, lt_of_lt_of_le s.2 hm_le⟩) * Smat h b a *
                    Wfull f lam k β z a ⟨t.1, lt_of_lt_of_le t.2 hm_le⟩) *
                  thetaSub f lam k β a_star m hm_le z t ⟨j.1, hj⟩ := hexp_lhs
          _ = ∑ a : G, ∑ s : Fin m, ∑ b : G, ∑ t : Fin m, _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ s : Fin m, ∑ a : G, ∑ b : G, ∑ t : Fin m, _ := Finset.sum_comm
          _ = ∑ s : Fin m, ∑ a : G, ∑ t : Fin m, ∑ b : G, _ :=
              Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ s : Fin m, ∑ t : Fin m, ∑ a : G, ∑ b : G, _ :=
              Finset.sum_congr rfl fun s _ => Finset.sum_comm
          _ = _ := hexp_rhs.symm
      rw [hlhs]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    · rw [dif_pos hi, dif_neg hj]
      have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      have hact_j : actDimFn f lam (z.1 - z.2) ≤ j.1 := by omega
      have ha_eq := bundleSigma_act f lam (chosenU f lam k hm a_star β)
        (fun w => chosenU_conjTranspose_mul ha w) h z i j (Or.inr hact_j)
      rw [if_neg hij] at ha_eq; exact ha_eq
  · rw [dif_neg hi]
    have hact_i : actDimFn f lam (z.1 - z.2) ≤ i.1 := by omega
    exact bundleSigma_act f lam (chosenU f lam k hm a_star β)
      (fun w => chosenU_conjTranspose_mul ha w) h z i j (Or.inl hact_i)

lemma beta_ratio_le_one {Q : ℕ} (q : Fin Q) : ((q.1 : ℝ) / (Q : ℝ)) ≤ 1 := by
  have hQ : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (Fin.pos q)
  rw [div_le_one hQ]
  exact Nat.cast_le.mpr q.2.le

lemma beta_ratio_nonneg {Q : ℕ} (q : Fin Q) : 0 ≤ ((q.1 : ℝ) / (Q : ℝ)) := by
  positivity

lemma tSub_vecNorm_le [Nonempty G] {J r Q : ℕ} (hJ : 1 ≤ J) (hr : 1 ≤ r)
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (hlamr : lam⁻¹ ≤ (r : ℝ))
    (k : Fin J → G) (β : Fin J → Fin r → Fin Q) (m : ℕ) (hm : m ≤ r) (z : G × G) :
    vecNorm (tSub f lam k β m hm z) ≤ (r : ℝ) ^ 2 * (J : ℝ) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hJ_ge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hsqrtJ_le : Real.sqrt (J : ℝ) ≤ (J : ℝ) := by
    have : Real.sqrt (J : ℝ) ≤ Real.sqrt ((J : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hJ_pos.le] at this
  have hcoord : ∀ l : Fin m, ‖tSub f lam k β m hm z l‖ ≤ (r : ℝ) * (J : ℝ) := fun l => by
    unfold tSub tVec
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (Real.sqrt (J : ℝ))⁻¹ * ‖∑ j : Fin J,
            Complex.ofReal (((β j ⟨l.1, lt_of_lt_of_le l.2 hm⟩).1 : ℝ) / (Q : ℝ)) * Pker f lam z 0 (k j)‖
        ≤ (Real.sqrt (J : ℝ))⁻¹ * ∑ j : Fin J,
            ‖Complex.ofReal (((β j ⟨l.1, lt_of_lt_of_le l.2 hm⟩).1 : ℝ) / (Q : ℝ)) * Pker f lam z 0 (k j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt (J : ℝ))⁻¹ * ∑ _j : Fin J, (r : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (beta_ratio_nonneg _)]
          calc ((β j ⟨l.1, lt_of_lt_of_le l.2 hm⟩).1 : ℝ) / (Q : ℝ) * ‖Pker f lam z 0 (k j)‖
              ≤ 1 * (r : ℝ) :=
                mul_le_mul (beta_ratio_le_one _) ((norm_Pker_le hf hlam z 0 (k j)).trans hlamr)
                  (norm_nonneg _) (by norm_num)
            _ = (r : ℝ) := one_mul _
      _ = Real.sqrt (J : ℝ) * (r : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsq := Real.mul_self_sqrt hJ_pos.le
          have hsne : Real.sqrt (J : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hJ_pos).ne'
          field_simp [hsne]; rw [Real.sq_sqrt hJ_pos.le]
      _ ≤ (J : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_right hsqrtJ_le (by positivity)
      _ = (r : ℝ) * (J : ℝ) := mul_comm _ _
  have hsq : vecSq (tSub f lam k β m hm z) ≤ ((r : ℝ) ^ 2 * (J : ℝ)) ^ 2 := by
    unfold vecSq
    calc ∑ l : Fin m, ‖tSub f lam k β m hm z l‖ ^ 2
        ≤ ∑ _l : Fin m, ((r : ℝ) * (J : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord l) 2
      _ = (m : ℝ) * ((r : ℝ) * (J : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (r : ℝ) * ((r : ℝ) * (J : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
      _ ≤ ((r : ℝ) ^ 2 * (J : ℝ)) ^ 2 := by
          have : (r : ℝ) * ((r : ℝ) * (J : ℝ)) ^ 2 = (r : ℝ) ^ 3 * (J : ℝ) ^ 2 := by ring
          have h2 : ((r : ℝ) ^ 2 * (J : ℝ)) ^ 2 = (r : ℝ) ^ 4 * (J : ℝ) ^ 2 := by ring
          rw [this, h2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_ge (by omega)) (sq_nonneg _)
  calc vecNorm (tSub f lam k β m hm z) = Real.sqrt (vecSq _) := rfl
    _ ≤ Real.sqrt (((r : ℝ) ^ 2 * (J : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (r : ℝ) ^ 2 * (J : ℝ) := Real.sqrt_sq (by positivity)

lemma Csub_frobNorm_le [Nonempty G] {J r Q : ℕ} (hJ : 1 ≤ J)
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (hlamr : lam⁻¹ ≤ (r : ℝ))
    (k : Fin J → G) (β : Fin J → Fin r → Fin Q) (m : ℕ) (hm : m ≤ r) (h : G) (z : G × G) :
    frobNorm (Csub f lam k β m hm h z) ≤ (r : ℝ) ^ 2 * (J : ℝ) := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hentry : ∀ i j : Fin m, ‖Csub f lam k β m hm h z i j‖ ≤ (r : ℝ) * (J : ℝ) := fun i j => by
    unfold Csub
    rw [Cmat_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hJ_pos.le)]
    calc (J : ℝ)⁻¹ * ‖∑ j₁ : Fin J, ∑ j₂ : Fin J, _‖
        ≤ (J : ℝ)⁻¹ * ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            ‖Complex.ofReal (((β j₁ ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 : ℝ) / (Q : ℝ) *
              (((β j₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1 : ℝ) / (Q : ℝ))) *
              Pker f lam z (k j₁ + h) (k j₂)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hJ_pos.le)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ (J : ℝ)⁻¹ * ∑ _j₁ : Fin J, ∑ _j₂ : Fin J, (r : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_)
            (inv_nonneg.mpr hJ_pos.le)
          rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (beta_ratio_nonneg _) (beta_ratio_nonneg _))]
          have h1 : ((β j₁ ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 : ℝ) / (Q : ℝ) *
              (((β j₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1 : ℝ) / (Q : ℝ)) ≤ 1 :=
            mul_le_one₀ (beta_ratio_le_one _) (beta_ratio_nonneg _) (beta_ratio_le_one _)
          calc _ ≤ 1 * (r : ℝ) := mul_le_mul h1 ((norm_Pker_le hf hlam z _ _).trans hlamr) (norm_nonneg _) (by norm_num)
            _ = (r : ℝ) := one_mul _
      _ = (r : ℝ) * (J : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hJ_pos.ne']
  have hsq : frobSq (Csub f lam k β m hm h z) ≤ ((r : ℝ) ^ 2 * (J : ℝ)) ^ 2 := by
    unfold frobSq
    calc ∑ i : Fin m, ∑ j : Fin m, ‖Csub f lam k β m hm h z i j‖ ^ 2
        ≤ ∑ _i : Fin m, ∑ _j : Fin m, ((r : ℝ) * (J : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = (m : ℝ) ^ 2 * ((r : ℝ) * (J : ℝ)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (r : ℝ) ^ 2 * ((r : ℝ) * (J : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) 2) (sq_nonneg _)
      _ = ((r : ℝ) ^ 2 * (J : ℝ)) ^ 2 := by ring
  calc frobNorm (Csub f lam k β m hm h z) = Real.sqrt (frobSq _) := rfl
    _ ≤ Real.sqrt (((r : ℝ) ^ 2 * (J : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (r : ℝ) ^ 2 * (J : ℝ) := Real.sqrt_sq (by positivity)

lemma tSub_diff_le {J r Q : ℕ} (hJ : 1 ≤ J) (hr : 1 ≤ r)
    {f : G × G → ℂ} {lam : ℝ} (k : Fin J → G) (β : Fin J → Fin r → Fin Q)
    (m : ℕ) (hm : m ≤ r) {z z' : G × G} {ε_P : ℝ} (hε : 0 ≤ ε_P)
    (hP : ∀ j : Fin J, ‖Pker f lam z 0 (k j) - Pker f lam z' 0 (k j)‖ ≤ ε_P) :
    vecNorm (tSub f lam k β m hm z - tSub f lam k β m hm z') ≤ (r : ℝ) * (J : ℝ) * ε_P := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ_ge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsqrtJ_le : Real.sqrt (J : ℝ) ≤ (J : ℝ) := by
    have : Real.sqrt (J : ℝ) ≤ Real.sqrt ((J : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hJ_pos.le] at this
  have hcoord : ∀ l : Fin m, ‖(tSub f lam k β m hm z - tSub f lam k β m hm z') l‖ ≤ (J : ℝ) * ε_P := fun l => by
    simp only [Pi.sub_apply, tSub, tVec]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (Real.sqrt (J : ℝ))⁻¹ * ‖∑ j : Fin J, _‖
        ≤ (Real.sqrt (J : ℝ))⁻¹ * ∑ j : Fin J,
            ‖Complex.ofReal (((β j ⟨l.1, lt_of_lt_of_le l.2 hm⟩).1 : ℝ) / (Q : ℝ)) *
              (Pker f lam z 0 (k j) - Pker f lam z' 0 (k j))‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
          have heq : ∀ j : Fin J,
              Complex.ofReal (((β j ⟨l.1, lt_of_lt_of_le l.2 hm⟩).1 : ℝ) / (Q : ℝ)) * Pker f lam z 0 (k j) -
              Complex.ofReal (((β j ⟨l.1, lt_of_lt_of_le l.2 hm⟩).1 : ℝ) / (Q : ℝ)) * Pker f lam z' 0 (k j) =
              Complex.ofReal (((β j ⟨l.1, lt_of_lt_of_le l.2 hm⟩).1 : ℝ) / (Q : ℝ)) *
                (Pker f lam z 0 (k j) - Pker f lam z' 0 (k j)) := fun j => by ring
          simp_rw [heq]; exact norm_sum_le _ _
      _ ≤ (Real.sqrt (J : ℝ))⁻¹ * ∑ _j : Fin J, ε_P := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (beta_ratio_nonneg _)]
          calc _ ≤ 1 * ε_P := mul_le_mul (beta_ratio_le_one _) (hP j) (norm_nonneg _) (by norm_num)
            _ = ε_P := one_mul _
      _ = Real.sqrt (J : ℝ) * ε_P := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsq := Real.mul_self_sqrt hJ_pos.le
          have hsne : Real.sqrt (J : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hJ_pos).ne'
          field_simp [hsne]; rw [Real.sq_sqrt hJ_pos.le]
      _ ≤ (J : ℝ) * ε_P := mul_le_mul_of_nonneg_right hsqrtJ_le hε
  have hsq : vecSq (tSub f lam k β m hm z - tSub f lam k β m hm z') ≤ ((r : ℝ) * (J : ℝ) * ε_P) ^ 2 := by
    unfold vecSq
    calc ∑ l : Fin m, ‖(tSub f lam k β m hm z - tSub f lam k β m hm z') l‖ ^ 2
        ≤ ∑ _l : Fin m, ((J : ℝ) * ε_P) ^ 2 :=
          Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord l) 2
      _ = (m : ℝ) * ((J : ℝ) * ε_P) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (r : ℝ) ^ 2 * ((J : ℝ) * ε_P) ^ 2 :=
          mul_le_mul_of_nonneg_right (by have := Nat.cast_le (α := ℝ).mpr hm; nlinarith) (sq_nonneg _)
      _ = ((r : ℝ) * (J : ℝ) * ε_P) ^ 2 := by ring
  calc vecNorm _ = Real.sqrt (vecSq _) := rfl
    _ ≤ Real.sqrt (((r : ℝ) * (J : ℝ) * ε_P) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (r : ℝ) * (J : ℝ) * ε_P := Real.sqrt_sq (by positivity)

lemma Gfull_diff_le {J r Q : ℕ} (hJ : 1 ≤ J)
    {f : G × G → ℂ} {lam : ℝ} (k : Fin J → G) (β : Fin J → Fin r → Fin Q)
    {z z' : G × G} {ε_P : ℝ} (hε : 0 ≤ ε_P)
    (hP : ∀ j₁ j₂ : Fin J, ‖Pker f lam z (k j₁) (k j₂) - Pker f lam z' (k j₁) (k j₂)‖ ≤ ε_P) :
    frobNorm (Gfull f lam k β z - Gfull f lam k β z') ≤ (r : ℝ) * (J : ℝ) * ε_P := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hentry : ∀ l₁ l₂ : Fin r, ‖(Gfull f lam k β z - Gfull f lam k β z') l₁ l₂‖ ≤ (J : ℝ) * ε_P := fun l₁ l₂ => by
    rw [Matrix.sub_apply, Gfull_apply, Gfull_apply, ← mul_sub, ← Finset.sum_sub_distrib,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hJ_pos.le)]
    have hrew : ∀ j₁ : Fin J,
        (∑ j₂ : Fin J, Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) * Pker f lam z (k j₁) (k j₂)) -
        (∑ j₂ : Fin J, Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) * Pker f lam z' (k j₁) (k j₂)) =
        ∑ j₂ : Fin J, Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
          (Pker f lam z (k j₁) (k j₂) - Pker f lam z' (k j₁) (k j₂)) := fun j₁ => by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j₂ _ => by ring
    simp_rw [hrew]
    calc (J : ℝ)⁻¹ * ‖∑ j₁ : Fin J, ∑ j₂ : Fin J, _‖
        ≤ (J : ℝ)⁻¹ * ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            ‖Complex.ofReal (((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ))) *
              (Pker f lam z (k j₁) (k j₂) - Pker f lam z' (k j₁) (k j₂))‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hJ_pos.le)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ (J : ℝ)⁻¹ * ∑ _j₁ : Fin J, ∑ _j₂ : Fin J, ε_P := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_)
            (inv_nonneg.mpr hJ_pos.le)
          rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (beta_ratio_nonneg _) (beta_ratio_nonneg _))]
          have h1 : ((β j₁ l₁).1 : ℝ) / (Q : ℝ) * (((β j₂ l₂).1 : ℝ) / (Q : ℝ)) ≤ 1 :=
            mul_le_one₀ (beta_ratio_le_one _) (beta_ratio_nonneg _) (beta_ratio_le_one _)
          calc _ ≤ 1 * ε_P := mul_le_mul h1 (hP j₁ j₂) (norm_nonneg _) (by norm_num)
            _ = ε_P := one_mul _
      _ = (J : ℝ) * ε_P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hJ_pos.ne']
  have hsq : frobSq (Gfull f lam k β z - Gfull f lam k β z') ≤ ((r : ℝ) * (J : ℝ) * ε_P) ^ 2 := by
    unfold frobSq
    calc ∑ l₁ : Fin r, ∑ l₂ : Fin r, ‖(Gfull f lam k β z - Gfull f lam k β z') l₁ l₂‖ ^ 2
        ≤ ∑ _l₁ : Fin r, ∑ _l₂ : Fin r, ((J : ℝ) * ε_P) ^ 2 :=
          Finset.sum_le_sum fun l₁ _ => Finset.sum_le_sum fun l₂ _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry l₁ l₂) 2
      _ = ((r : ℝ) * (J : ℝ) * ε_P) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc frobNorm _ = Real.sqrt (frobSq _) := rfl
    _ ≤ Real.sqrt (((r : ℝ) * (J : ℝ) * ε_P) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (r : ℝ) * (J : ℝ) * ε_P := Real.sqrt_sq (by positivity)

lemma Csub_diff_le {J r Q : ℕ} (hJ : 1 ≤ J)
    {f : G × G → ℂ} {lam : ℝ} (k : Fin J → G) (β : Fin J → Fin r → Fin Q)
    (m : ℕ) (hm : m ≤ r) (h : G) {z z' : G × G} {ε_P : ℝ} (hε : 0 ≤ ε_P)
    (hP : ∀ j₁ j₂ : Fin J, ‖Pker f lam z (k j₁ + h) (k j₂) - Pker f lam z' (k j₁ + h) (k j₂)‖ ≤ ε_P) :
    frobNorm (Csub f lam k β m hm h z - Csub f lam k β m hm h z') ≤ (r : ℝ) * (J : ℝ) * ε_P := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hentry : ∀ i j : Fin m, ‖(Csub f lam k β m hm h z - Csub f lam k β m hm h z') i j‖ ≤ (J : ℝ) * ε_P := fun i j => by
    rw [Matrix.sub_apply, Csub, Csub, Cmat_apply, Cmat_apply, ← mul_sub, ← Finset.sum_sub_distrib,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hJ_pos.le)]
    have hrew : ∀ j₁ : Fin J,
        (∑ j₂ : Fin J, Complex.ofReal (((β j₁ ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 : ℝ) / (Q : ℝ) *
          (((β j₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1 : ℝ) / (Q : ℝ))) * Pker f lam z (k j₁ + h) (k j₂)) -
        (∑ j₂ : Fin J, Complex.ofReal (((β j₁ ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 : ℝ) / (Q : ℝ) *
          (((β j₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1 : ℝ) / (Q : ℝ))) * Pker f lam z' (k j₁ + h) (k j₂)) =
        ∑ j₂ : Fin J, Complex.ofReal (((β j₁ ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 : ℝ) / (Q : ℝ) *
          (((β j₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1 : ℝ) / (Q : ℝ))) *
          (Pker f lam z (k j₁ + h) (k j₂) - Pker f lam z' (k j₁ + h) (k j₂)) := fun j₁ => by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j₂ _ => by ring
    simp_rw [hrew]
    calc (J : ℝ)⁻¹ * ‖∑ j₁ : Fin J, ∑ j₂ : Fin J, _‖
        ≤ (J : ℝ)⁻¹ * ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            ‖Complex.ofReal (((β j₁ ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 : ℝ) / (Q : ℝ) *
              (((β j₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1 : ℝ) / (Q : ℝ))) *
              (Pker f lam z (k j₁ + h) (k j₂) - Pker f lam z' (k j₁ + h) (k j₂))‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hJ_pos.le)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ (J : ℝ)⁻¹ * ∑ _j₁ : Fin J, ∑ _j₂ : Fin J, ε_P := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => ?_)
            (inv_nonneg.mpr hJ_pos.le)
          rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (beta_ratio_nonneg _) (beta_ratio_nonneg _))]
          have h1 : ((β j₁ ⟨i.1, lt_of_lt_of_le i.2 hm⟩).1 : ℝ) / (Q : ℝ) *
              (((β j₂ ⟨j.1, lt_of_lt_of_le j.2 hm⟩).1 : ℝ) / (Q : ℝ)) ≤ 1 :=
            mul_le_one₀ (beta_ratio_le_one _) (beta_ratio_nonneg _) (beta_ratio_le_one _)
          calc _ ≤ 1 * ε_P := mul_le_mul h1 (hP j₁ j₂) (norm_nonneg _) (by norm_num)
            _ = ε_P := one_mul _
      _ = (J : ℝ) * ε_P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hJ_pos.ne']
  have hsq : frobSq (Csub f lam k β m hm h z - Csub f lam k β m hm h z') ≤ ((r : ℝ) * (J : ℝ) * ε_P) ^ 2 := by
    unfold frobSq
    calc ∑ i : Fin m, ∑ j : Fin m, ‖(Csub f lam k β m hm h z - Csub f lam k β m hm h z') i j‖ ^ 2
        ≤ ∑ _i : Fin m, ∑ _j : Fin m, ((J : ℝ) * ε_P) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = (m : ℝ) ^ 2 * ((J : ℝ) * ε_P) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (r : ℝ) ^ 2 * ((J : ℝ) * ε_P) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) 2) (sq_nonneg _)
      _ = ((r : ℝ) * (J : ℝ) * ε_P) ^ 2 := by ring
  calc frobNorm _ = Real.sqrt (frobSq _) := rfl
    _ ≤ Real.sqrt (((r : ℝ) * (J : ℝ) * ε_P) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (r : ℝ) * (J : ℝ) * ε_P := Real.sqrt_sq (by positivity)

lemma frobNorm_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm frobSq
  congr 1; rw [Finset.sum_comm]; rfl

lemma bundleL_perturbation [Nonempty G] {J r Q : ℕ} (hJ : 1 ≤ J) (hr : 1 ≤ r)
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (hlamr : lam⁻¹ ≤ (r : ℝ))
    {k : Fin J → G} {hm : ∀ z, specCard f lam z ≤ r}
    {a_star : ℝ} (ha : 0 < a_star) (ha1 : a_star ≤ 1)
    {β : Fin J → Fin r → Fin Q} {z z' : G × G} {ε_P : ℝ} (hε : 0 ≤ ε_P)
    (hwc : WellCond f lam k hm a_star β z) (hwc' : WellCond f lam k hm a_star β z')
    (hsmall : (r : ℝ) * (J : ℝ) * ε_P < a_star ^ 2 / 2)
    (hP0 : ∀ j : Fin J, ‖Pker f lam z 0 (k j) - Pker f lam z' 0 (k j)‖ ≤ ε_P)
    (hPkk : ∀ j₁ j₂ : Fin J, ‖Pker f lam z (k j₁) (k j₂) - Pker f lam z' (k j₁) (k j₂)‖ ≤ ε_P) :
    vecNorm (bundleL (chosenU f lam k hm a_star β) z - bundleL (chosenU f lam k hm a_star β) z') ≤
      (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by
  have hGdiff := Gfull_diff_le hJ k β hε hPkk
  have hrank : specCard f lam z = specCard f lam z' :=
    rank_eq_of_gram_close ha hwc hwc' (lt_of_le_of_lt hGdiff hsmall)
  let m := specCard f lam z
  have hm_le : m ≤ r := hm z
  have hvec_eq : vecSq (bundleL (chosenU f lam k hm a_star β) z - bundleL (chosenU f lam k hm a_star β) z') =
      vecSq ((thetaSub f lam k β a_star m hm_le z)ᵀ.mulVec (tSub f lam k β m hm_le z) -
             (thetaSub f lam k β a_star m hm_le z')ᵀ.mulVec (tSub f lam k β m hm_le z')) := by
    unfold vecSq
    have hpt : ∀ j : Fin r,
        ‖(bundleL (chosenU f lam k hm a_star β) z - bundleL (chosenU f lam k hm a_star β) z') j‖ ^ 2 =
        if hj : j.1 < m then
          ‖((thetaSub f lam k β a_star m hm_le z)ᵀ.mulVec (tSub f lam k β m hm_le z) -
            (thetaSub f lam k β a_star m hm_le z')ᵀ.mulVec (tSub f lam k β m hm_le z')) ⟨j.1, hj⟩‖ ^ 2
        else 0 := fun j => by
      simp only [Pi.sub_apply]
      rw [bundleL_eq_tSub_thetaSub hwc hm_le rfl j, bundleL_eq_tSub_thetaSub hwc' hm_le hrank.symm j]
      by_cases hj : j.1 < m <;> simp [hj]
    simp_rw [hpt]
    rw [← Finset.sum_filter_of_ne (p := fun j : Fin r => j.1 < m)
      (fun j _ hj => by by_contra h; exact hj (dif_neg h))]
    refine Finset.sum_bij (fun (j : Fin r) (hj : j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m)) =>
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
    · intro j hj; exact dif_pos (Finset.mem_filter.mp hj).2
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hJ_ge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hsqr_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    have : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  let Θ := thetaSub f lam k β a_star m hm_le z
  let Θ' := thetaSub f lam k β a_star m hm_le z'
  let t := tSub f lam k β m hm_le z
  let t' := tSub f lam k β m hm_le z'
  have hΘ_bd : frobNorm Θ ≤ (r : ℝ) / a_star := by
    have h1 := thetaSub_frobNorm_le f lam k β ha m hm_le z
    rw [div_eq_mul_inv]
    exact h1.trans (mul_le_mul_of_nonneg_right hsqr_le (inv_nonneg.mpr ha.le))
  have hΘ_diff : frobNorm (Θ - Θ') ≤ (r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3 := by
    have h1 := thetaSub_diff_le f lam k β ha m hm_le z z'
    have h2 : (2 * a_star ^ 3)⁻¹ ≤ (a_star ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos ha 3) (by nlinarith [pow_pos ha 3])
    calc frobNorm (Θ - Θ') ≤ (2 * a_star ^ 3)⁻¹ * frobNorm (Gfull f lam k β z - Gfull f lam k β z') := h1
      _ ≤ (a_star ^ 3)⁻¹ * ((r : ℝ) * (J : ℝ) * ε_P) :=
          mul_le_mul h2 hGdiff (frobNorm_nonneg _) (inv_nonneg.mpr (pow_pos ha 3).le)
      _ = (r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3 := by rw [div_eq_mul_inv, mul_comm]
  have ht_diff : vecNorm (t - t') ≤ (r : ℝ) * (J : ℝ) * ε_P := tSub_diff_le hJ hr k β m hm_le hε hP0
  have ht'_bd : vecNorm t' ≤ (r : ℝ) ^ 2 * (J : ℝ) := tSub_vecNorm_le hJ hr hf hlam hlamr k β m hm_le z'
  have htel : Θᵀ.mulVec t - Θ'ᵀ.mulVec t' = Θᵀ.mulVec (t - t') + (Θ - Θ')ᵀ.mulVec t' := by
    rw [Matrix.mulVec_sub, Matrix.transpose_sub, Matrix.sub_mulVec]; abel
  have hnorm_le : vecNorm (Θᵀ.mulVec t - Θ'ᵀ.mulVec t') ≤ (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by
    rw [htel]
    have h1 : vecNorm (Θᵀ.mulVec (t - t')) ≤ ((r : ℝ) ^ 2 * (J : ℝ) / a_star) * ε_P := by
      calc vecNorm (Θᵀ.mulVec (t - t')) ≤ frobNorm Θᵀ * vecNorm (t - t') := vecNorm_mulVec_le_frobNorm _ _
        _ = frobNorm Θ * vecNorm (t - t') := by rw [frobNorm_transpose]
        _ ≤ ((r : ℝ) / a_star) * ((r : ℝ) * (J : ℝ) * ε_P) :=
            mul_le_mul hΘ_bd ht_diff (vecNorm_nonneg _) (by positivity)
        _ = ((r : ℝ) ^ 2 * (J : ℝ) / a_star) * ε_P := by ring
    have h2 : vecNorm ((Θ - Θ')ᵀ.mulVec t') ≤ ((r : ℝ) ^ 3 * (J : ℝ) ^ 2 / a_star ^ 3) * ε_P := by
      calc vecNorm ((Θ - Θ')ᵀ.mulVec t') ≤ frobNorm (Θ - Θ')ᵀ * vecNorm t' := vecNorm_mulVec_le_frobNorm _ _
        _ = frobNorm (Θ - Θ') * vecNorm t' := by rw [frobNorm_transpose]
        _ ≤ ((r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3) * ((r : ℝ) ^ 2 * (J : ℝ)) :=
            mul_le_mul hΘ_diff ht'_bd (vecNorm_nonneg _) (by positivity)
        _ = ((r : ℝ) ^ 3 * (J : ℝ) ^ 2 / a_star ^ 3) * ε_P := by ring
    have ha_pow3 : a_star ^ 4 ≤ a_star ^ 3 := by nlinarith [pow_pos ha 3]
    have ha_pow1 : a_star ^ 4 ≤ a_star := by
      have h2' : a_star ^ 2 ≤ 1 := by nlinarith
      have h3' : a_star ^ 3 ≤ 1 := by nlinarith
      nlinarith
    have hc1 : (r : ℝ) ^ 2 * (J : ℝ) / a_star ≤ (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4 := by
      have hnum : (r : ℝ) ^ 2 * (J : ℝ) ≤ (r : ℝ) ^ 4 * (J : ℝ) ^ 2 := by
        have hr24 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ hr_ge (by omega)
        have hJ12 : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hr24 hJ12 (by positivity) (by positivity)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ (pow_pos ha 4) ha_pow1) (inv_nonneg.mpr ha.le) (by positivity)
    have hc2 : (r : ℝ) ^ 3 * (J : ℝ) ^ 2 / a_star ^ 3 ≤ (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4 := by
      have hnum : (r : ℝ) ^ 3 * (J : ℝ) ^ 2 ≤ (r : ℝ) ^ 4 * (J : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr_ge (by omega)) (sq_nonneg _)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ (pow_pos ha 4) ha_pow3) (inv_nonneg.mpr (pow_pos ha 3).le) (by positivity)
    calc vecNorm (Θᵀ.mulVec (t - t') + (Θ - Θ')ᵀ.mulVec t')
        ≤ vecNorm (Θᵀ.mulVec (t - t')) + vecNorm ((Θ - Θ')ᵀ.mulVec t') := vecNorm_add_le _ _
      _ ≤ ((r : ℝ) ^ 2 * (J : ℝ) / a_star) * ε_P + ((r : ℝ) ^ 3 * (J : ℝ) ^ 2 / a_star ^ 3) * ε_P :=
          add_le_add h1 h2
      _ ≤ ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P + ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 hε) (mul_le_mul_of_nonneg_right hc2 hε)
      _ ≤ (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by
          have h3 : (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P =
              3 * (((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P) := by ring
          have hnn : 0 ≤ ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by positivity
          linarith
  unfold vecNorm
  rw [hvec_eq]
  exact hnorm_le

lemma bundleSigma_perturbation [Nonempty G] {J r Q : ℕ} (hJ : 1 ≤ J) (hr : 1 ≤ r)
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam) (hlamr : lam⁻¹ ≤ (r : ℝ))
    {k : Fin J → G} {hm : ∀ z, specCard f lam z ≤ r}
    {a_star : ℝ} (ha : 0 < a_star) (ha1 : a_star ≤ 1)
    {β : Fin J → Fin r → Fin Q} {h : G} {z z' : G × G} {ε_P : ℝ} (hε : 0 ≤ ε_P)
    (hwc : WellCond f lam k hm a_star β z) (hwc_h : WellCond f lam k hm a_star β (Tshift h z))
    (hwc' : WellCond f lam k hm a_star β z') (hwc'_h : WellCond f lam k hm a_star β (Tshift h z'))
    (hsmall : (r : ℝ) * (J : ℝ) * ε_P < a_star ^ 2 / 2)
    (hPkk : ∀ j₁ j₂ : Fin J, ‖Pker f lam z (k j₁) (k j₂) - Pker f lam z' (k j₁) (k j₂)‖ ≤ ε_P)
    (hPkk_h : ∀ j₁ j₂ : Fin J,
      ‖Pker f lam (Tshift h z) (k j₁) (k j₂) - Pker f lam (Tshift h z') (k j₁) (k j₂)‖ ≤ ε_P)
    (hPkhk : ∀ j₁ j₂ : Fin J,
      ‖Pker f lam z (k j₁ + h) (k j₂) - Pker f lam z' (k j₁ + h) (k j₂)‖ ≤ ε_P) :
    frobNorm (bundleSigma f lam (chosenU f lam k hm a_star β) h z -
              bundleSigma f lam (chosenU f lam k hm a_star β) h z') ≤
      (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by
  have hGdiff := Gfull_diff_le hJ k β hε hPkk
  have hGdiff_h := Gfull_diff_le hJ k β hε hPkk_h
  have hrank : specCard f lam z = specCard f lam z' :=
    rank_eq_of_gram_close ha hwc hwc' (lt_of_le_of_lt hGdiff hsmall)
  let m := specCard f lam z
  have hm_le : m ≤ r := hm z
  let A := thetaSub f lam k β a_star m hm_le (Tshift h z)
  let A' := thetaSub f lam k β a_star m hm_le (Tshift h z')
  let B := Csub f lam k β m hm_le h z
  let B' := Csub f lam k β m hm_le h z'
  let C := thetaSub f lam k β a_star m hm_le z
  let C' := thetaSub f lam k β a_star m hm_le z'
  have hfrob_eq : frobSq (bundleSigma f lam (chosenU f lam k hm a_star β) h z -
                          bundleSigma f lam (chosenU f lam k hm a_star β) h z') =
      frobSq (A * B * C - A' * B' * C') := by
    unfold frobSq
    have hrow : ∀ i : Fin r,
        ∑ j : Fin r, ‖(bundleSigma f lam (chosenU f lam k hm a_star β) h z -
                       bundleSigma f lam (chosenU f lam k hm a_star β) h z') i j‖ ^ 2 =
        if hi : i.1 < m then
          ∑ j : Fin m, ‖(A * B * C - A' * B' * C') ⟨i.1, hi⟩ j‖ ^ 2
        else 0 := fun i => by
      by_cases hi : i.1 < m
      · rw [dif_pos hi]
        have hent : ∀ j : Fin r,
            ‖(bundleSigma f lam (chosenU f lam k hm a_star β) h z -
              bundleSigma f lam (chosenU f lam k hm a_star β) h z') i j‖ ^ 2 =
            if hj : j.1 < m then ‖(A * B * C - A' * B' * C') ⟨i.1, hi⟩ ⟨j.1, hj⟩‖ ^ 2 else 0 := fun j => by
          rw [Matrix.sub_apply, bundleSigma_eq_thetaSub_Csub ha hwc hwc_h hm_le rfl i j,
              bundleSigma_eq_thetaSub_Csub ha hwc' hwc'_h hm_le hrank.symm i j, dif_pos hi, dif_pos hi]
          by_cases hj : j.1 < m <;> simp [hj, A, A', B, B', C, C']
        simp_rw [hent]
        rw [← Finset.sum_filter_of_ne (p := fun j : Fin r => j.1 < m)
          (fun j _ hj => by by_contra h; exact hj (dif_neg h))]
        refine Finset.sum_bij (fun (j : Fin r) (hj : j ∈ Finset.univ.filter (fun j : Fin r => j.1 < m)) =>
            (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
        · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
        · intro j hj; exact dif_pos (Finset.mem_filter.mp hj).2
      · rw [dif_neg hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Matrix.sub_apply, bundleSigma_eq_thetaSub_Csub ha hwc hwc_h hm_le rfl i j,
            bundleSigma_eq_thetaSub_Csub ha hwc' hwc'_h hm_le hrank.symm i j, dif_neg hi, dif_neg hi]
        simp
    simp_rw [hrow]
    rw [← Finset.sum_filter_of_ne (p := fun i : Fin r => i.1 < m)
      (fun i _ hi => by by_contra h; exact hi (dif_neg h))]
    refine Finset.sum_bij (fun (i : Fin r) (hi : i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m)) =>
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    · intro t _; exact ⟨⟨t.1, lt_of_lt_of_le t.2 hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩
    · intro i hi; exact dif_pos (Finset.mem_filter.mp hi).2
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hJ_ge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hsqr_le : Real.sqrt (r : ℝ) ≤ (r : ℝ) := by
    have : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hA'_bd : frobNorm A' ≤ (r : ℝ) / a_star := by
    rw [div_eq_mul_inv]; exact (thetaSub_frobNorm_le f lam k β ha m hm_le _).trans
      (mul_le_mul_of_nonneg_right hsqr_le (inv_nonneg.mpr ha.le))
  have hC_bd : frobNorm C ≤ (r : ℝ) / a_star := by
    rw [div_eq_mul_inv]; exact (thetaSub_frobNorm_le f lam k β ha m hm_le _).trans
      (mul_le_mul_of_nonneg_right hsqr_le (inv_nonneg.mpr ha.le))
  have hB_bd : frobNorm B ≤ (r : ℝ) ^ 2 * (J : ℝ) := Csub_frobNorm_le hJ hf hlam hlamr k β m hm_le h z
  have hB'_bd : frobNorm B' ≤ (r : ℝ) ^ 2 * (J : ℝ) := Csub_frobNorm_le hJ hf hlam hlamr k β m hm_le h z'
  have h2a : (2 * a_star ^ 3)⁻¹ ≤ (a_star ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos ha 3) (by nlinarith [pow_pos ha 3])
  have hA_diff : frobNorm (A - A') ≤ (r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3 := by
    calc frobNorm (A - A') ≤ (2 * a_star ^ 3)⁻¹ * frobNorm (Gfull f lam k β (Tshift h z) - Gfull f lam k β (Tshift h z')) :=
          thetaSub_diff_le f lam k β ha m hm_le _ _
      _ ≤ (a_star ^ 3)⁻¹ * ((r : ℝ) * (J : ℝ) * ε_P) :=
          mul_le_mul h2a hGdiff_h (frobNorm_nonneg _) (inv_nonneg.mpr (pow_pos ha 3).le)
      _ = (r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3 := by rw [div_eq_mul_inv, mul_comm]
  have hC_diff : frobNorm (C - C') ≤ (r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3 := by
    calc frobNorm (C - C') ≤ (2 * a_star ^ 3)⁻¹ * frobNorm (Gfull f lam k β z - Gfull f lam k β z') :=
          thetaSub_diff_le f lam k β ha m hm_le _ _
      _ ≤ (a_star ^ 3)⁻¹ * ((r : ℝ) * (J : ℝ) * ε_P) :=
          mul_le_mul h2a hGdiff (frobNorm_nonneg _) (inv_nonneg.mpr (pow_pos ha 3).le)
      _ = (r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3 := by rw [div_eq_mul_inv, mul_comm]
  have hB_diff : frobNorm (B - B') ≤ (r : ℝ) * (J : ℝ) * ε_P := Csub_diff_le hJ k β m hm_le h hε hPkhk
  have htel : A * B * C - A' * B' * C' =
      (A - A') * B * C + A' * (B - B') * C + A' * B' * (C - C') := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have ht1 : frobNorm ((A - A') * B * C) ≤ ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by
    calc frobNorm ((A - A') * B * C)
        ≤ frobNorm ((A - A') * B) * frobNorm C := frobNorm_mul_le _ _
      _ ≤ (frobNorm (A - A') * frobNorm B) * frobNorm C :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ ≤ (((r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3) * ((r : ℝ) ^ 2 * (J : ℝ))) * ((r : ℝ) / a_star) :=
          mul_le_mul (mul_le_mul hA_diff hB_bd (frobNorm_nonneg _) (by positivity)) hC_bd
            (frobNorm_nonneg _) (by positivity)
      _ = ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by ring
  have ht2 : frobNorm (A' * (B - B') * C) ≤ ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by
    have hstep : frobNorm (A' * (B - B') * C) ≤ ((r : ℝ) ^ 3 * (J : ℝ) / a_star ^ 2) * ε_P := by
      calc frobNorm (A' * (B - B') * C)
          ≤ frobNorm (A' * (B - B')) * frobNorm C := frobNorm_mul_le _ _
        _ ≤ (frobNorm A' * frobNorm (B - B')) * frobNorm C :=
            mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
        _ ≤ (((r : ℝ) / a_star) * ((r : ℝ) * (J : ℝ) * ε_P)) * ((r : ℝ) / a_star) :=
            mul_le_mul (mul_le_mul hA'_bd hB_diff (frobNorm_nonneg _) (by positivity)) hC_bd
              (frobNorm_nonneg _) (by positivity)
        _ = ((r : ℝ) ^ 3 * (J : ℝ) / a_star ^ 2) * ε_P := by ring
    have ha_pow2 : a_star ^ 4 ≤ a_star ^ 2 := by
      have h2' : a_star ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_pos ha 2]
    have hc : (r : ℝ) ^ 3 * (J : ℝ) / a_star ^ 2 ≤ (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4 := by
      have hnum : (r : ℝ) ^ 3 * (J : ℝ) ≤ (r : ℝ) ^ 4 * (J : ℝ) ^ 2 := by
        have hr34 : (r : ℝ) ^ 3 ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ hr_ge (by omega)
        have hJ12 : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul hr34 hJ12 (by positivity) (by positivity)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hnum (inv_anti₀ (pow_pos ha 4) ha_pow2) (inv_nonneg.mpr (pow_pos ha 2).le) (by positivity)
    exact hstep.trans (mul_le_mul_of_nonneg_right hc hε)
  have ht3 : frobNorm (A' * B' * (C - C')) ≤ ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by
    calc frobNorm (A' * B' * (C - C'))
        ≤ frobNorm (A' * B') * frobNorm (C - C') := frobNorm_mul_le _ _
      _ ≤ (frobNorm A' * frobNorm B') * frobNorm (C - C') :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ ≤ (((r : ℝ) / a_star) * ((r : ℝ) ^ 2 * (J : ℝ))) * ((r : ℝ) * (J : ℝ) * ε_P / a_star ^ 3) :=
          mul_le_mul (mul_le_mul hA'_bd hB'_bd (frobNorm_nonneg _) (by positivity)) hC_diff
            (frobNorm_nonneg _) (by positivity)
      _ = ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by ring
  unfold frobNorm
  rw [hfrob_eq]
  change frobNorm (A * B * C - A' * B' * C') ≤ _
  rw [htel]
  calc frobNorm ((A - A') * B * C + A' * (B - B') * C + A' * B' * (C - C'))
      ≤ frobNorm ((A - A') * B * C + A' * (B - B') * C) + frobNorm (A' * B' * (C - C')) :=
        frobNorm_add_le _ _
    _ ≤ frobNorm ((A - A') * B * C) + frobNorm (A' * (B - B') * C) + frobNorm (A' * B' * (C - C')) :=
        add_le_add (frobNorm_add_le _ _) le_rfl
    _ ≤ ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P +
        ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P +
        ((r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by linarith
    _ = (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P := by ring

omit [DecidableEq G] [AddCommGroup G] in
lemma exists_cell_step_approx {α : Type*} [Nonempty G]
    {L_tot : ℕ} (pA pB : G → Fin L_tot)
    (GoodCell : G × G → Prop)
    (T : G × G → α) (default : α)
    (distSq : α → α → ℝ)
    {ε_cell D_max : ℝ}
    (hgood_close : ∀ z z', GoodCell z → GoodCell z' → pA z.1 = pA z'.1 → pB z.2 = pB z'.2 →
      distSq (T z) (T z') ≤ ε_cell ^ 2)
    (hmax_bd : ∀ z y, (y = default ∨ ∃ z₀, y = T z₀) → distSq (T z) y ≤ D_max ^ 2) :
    ∃ TApprox : G × G → α,
      IsStep L_tot TApprox ∧
      (∀ z, TApprox z = default ∨ ∃ z₀, TApprox z = T z₀) ∧
      avgR (fun z => distSq (T z) (TApprox z)) ≤
        ε_cell ^ 2 + D_max ^ 2 * avgR (fun z => if ¬ GoodCell z then (1 : ℝ) else 0) := by
  let tbl : Fin L_tot → Fin L_tot → α := fun i j =>
    if h : ∃ z₀ : G × G, pA z₀.1 = i ∧ pB z₀.2 = j ∧ GoodCell z₀ then
      T (Classical.choose h)
    else default
  let TApprox : G × G → α := fun z => tbl (pA z.1) (pB z.2)
  have hval : ∀ z : G × G, TApprox z = default ∨ ∃ z₀, TApprox z = T z₀ := fun z => by
    dsimp only [TApprox, tbl]
    split_ifs with h
    · exact Or.inr ⟨Classical.choose h, rfl⟩
    · exact Or.inl rfl
  refine ⟨TApprox, ⟨pA, pB, tbl, fun _ _ => rfl⟩, hval, ?_⟩
  have hpt : ∀ z : G × G, distSq (T z) (TApprox z) ≤
      ε_cell ^ 2 + D_max ^ 2 * (if ¬ GoodCell z then (1 : ℝ) else 0) := fun z => by
    by_cases hg : GoodCell z
    · rw [if_neg (not_not.mpr hg), mul_zero, add_zero]
      have hex : ∃ z₀ : G × G, pA z₀.1 = pA z.1 ∧ pB z₀.2 = pB z.2 ∧ GoodCell z₀ := ⟨z, rfl, rfl, hg⟩
      have hspec := Classical.choose_spec hex
      have hTa : TApprox z = T (Classical.choose hex) := by dsimp only [TApprox, tbl]; rw [dif_pos hex]
      rw [hTa]
      exact hgood_close z (Classical.choose hex) hg hspec.2.2 hspec.1.symm hspec.2.1.symm
    · rw [if_pos hg, mul_one]
      have h1 := hmax_bd z (TApprox z) (hval z)
      linarith [sq_nonneg ε_cell]
  calc avgR (fun z => distSq (T z) (TApprox z))
      ≤ avgR (fun z => ε_cell ^ 2 + D_max ^ 2 * (if ¬ GoodCell z then (1 : ℝ) else 0)) := avgR_mono hpt
    _ = ε_cell ^ 2 + D_max ^ 2 * avgR (fun z => if ¬ GoodCell z then (1 : ℝ) else 0) := by
        rw [avgR_add, avgR_const, avgR_mul_left]

omit [DecidableEq G] in
lemma exists_joint_wFn_partition [Nonempty G] {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {ι : Type*} [Fintype ι] (t s : ι → G) {d₁ τ₀ : ℝ} (hd₁ : 0 < d₁) (hτ₀ : 0 < τ₀) :
    let q : ℕ := max 1 (Nat.ceil (4 / d₁ ^ 2))
    let M₀ : ℕ := (Nat.ceil (32 / d₁) + 1) ^ 2
    let L_tot : ℕ := (M₀ ^ q) ^ Fintype.card ι
    ∃ (pA pB : G → Fin L_tot) (ApproxGood : G × G → Prop),
      (∀ z z', ApproxGood z → ApproxGood z' → pA z.1 = pA z'.1 → pB z.2 = pB z'.2 →
        ∀ idx : ι, ‖wFn f (t idx) (Tshift (s idx) z) - wFn f (t idx) (Tshift (s idx) z')‖ ≤ τ₀) ∧
      avgR (fun z => if ¬ ApproxGood z then (1 : ℝ) else 0) ≤
        4 * (Fintype.card ι : ℝ) * d₁ ^ 2 / τ₀ ^ 2 := by
  intro q M₀ L_tot
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hex : ∀ j : Fin (Fintype.card ι),
      ∃ h_j : G × G → ℂ,
        IsStep (M₀ ^ q) h_j ∧
        l2Norm (fun z => wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - h_j z) ≤ d₁ := fun j => by
    obtain ⟨h_j, _, hstep, herr⟩ := exists_wFn_step_approx hf (t (e.symm j)) (s (e.symm j)) hd₁
    exact ⟨h_j, hstep, herr⟩
  let g : Fin (Fintype.card ι) → G × G → ℂ := fun j => Classical.choose (hex j)
  have hg_step : ∀ j, IsStep (M₀ ^ q) (g j) := fun j => (Classical.choose_spec (hex j)).1
  have hg_err : ∀ j, l2Norm (fun z => wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z) ≤ d₁ :=
    fun j => (Classical.choose_spec (hex j)).2
  obtain ⟨pA, pB, tbl, htbl⟩ := isStep_pi hg_step
  let ApproxGood : G × G → Prop := fun z =>
    ∀ idx : ι, ‖wFn f (t idx) (Tshift (s idx) z) - g (e idx) z‖ ≤ τ₀ / 2
  refine ⟨pA, pB, ApproxGood, ?_, ?_⟩
  · intro z z' hgz hgz' hpA hpB idx
    have hgeq : g (e idx) z = g (e idx) z' := by
      have h1 := congr_fun (htbl z.1 z.2) (e idx)
      have h2 := congr_fun (htbl z'.1 z'.2) (e idx)
      rw [hpA, hpB] at h1
      exact h1.trans h2.symm
    have htri : ‖wFn f (t idx) (Tshift (s idx) z) - wFn f (t idx) (Tshift (s idx) z')‖ ≤
        ‖wFn f (t idx) (Tshift (s idx) z) - g (e idx) z‖ +
        ‖g (e idx) z' - wFn f (t idx) (Tshift (s idx) z')‖ := by
      rw [← hgeq]
      have hsplit : wFn f (t idx) (Tshift (s idx) z) - wFn f (t idx) (Tshift (s idx) z') =
          (wFn f (t idx) (Tshift (s idx) z) - g (e idx) z) +
          (g (e idx) z - wFn f (t idx) (Tshift (s idx) z')) := by ring
      rw [hsplit]; exact norm_add_le _ _
    rw [norm_sub_rev (g (e idx) z')] at htri
    linarith [hgz idx, hgz' idx]
  · have hunion : ∀ z : G × G,
        (if ¬ ApproxGood z then (1 : ℝ) else 0) ≤
          ∑ j : Fin (Fintype.card ι),
            if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0 := by
      intro z
      by_cases hgz : ApproxGood z
      · rw [if_neg (not_not.mpr hgz)]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · rw [if_pos hgz]
        have hex_bad : ∃ idx : ι, τ₀ / 2 < ‖wFn f (t idx) (Tshift (s idx) z) - g (e idx) z‖ := by
          by_contra hall; push Not at hall; exact hgz hall
        obtain ⟨idx, hidx⟩ := hex_bad
        let j₀ := e idx
        have hj₀ : (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j₀)) (Tshift (s (e.symm j₀)) z) - g j₀ z‖ ^ 2 := by
          dsimp only [j₀]; rw [Equiv.symm_apply_apply]
          exact pow_le_pow_left₀ (by linarith) hidx.le 2
        calc (1 : ℝ) = if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j₀)) (Tshift (s (e.symm j₀)) z) - g j₀ z‖ ^ 2 then 1 else 0 :=
              (if_pos hj₀).symm
          _ ≤ ∑ j : Fin (Fintype.card ι),
                if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun j => if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j₀)
    have havg_sum : avgR (fun z : G × G => ∑ j : Fin (Fintype.card ι),
          if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0) =
        ∑ j : Fin (Fintype.card ι), avgR (fun z : G × G =>
          if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0) := by
      unfold avgR; rw [Finset.sum_comm, Finset.mul_sum]
    have hmark : ∀ j : Fin (Fintype.card ι),
        avgR (fun z : G × G => if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0) ≤
          4 * d₁ ^ 2 / τ₀ ^ 2 := fun j => by
      have hm1 := markov_avgR
        (f := fun z : G × G => ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2)
        (fun _ => sq_nonneg _) (t := (τ₀ / 2) ^ 2) (sq_pos_of_pos (by linarith))
      have hl2 : avgR (fun z : G × G => ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2) ≤ d₁ ^ 2 := by
        have hsq := pow_le_pow_left₀ (l2Norm_nonneg _) (hg_err j) 2
        rwa [l2Norm_sq] at hsq
      have h2 := div_le_div_of_nonneg_right hl2 (sq_pos_of_pos (by linarith : 0 < τ₀ / 2)).le
      have h3 : d₁ ^ 2 / (τ₀ / 2) ^ 2 = 4 * d₁ ^ 2 / τ₀ ^ 2 := by field_simp [hτ₀.ne']; ring
      exact hm1.trans (h2.trans_eq h3)
    have hstep1 : avgR (fun z => if ¬ ApproxGood z then (1 : ℝ) else 0) ≤
        ∑ j : Fin (Fintype.card ι), avgR (fun z : G × G =>
          if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0) := by
      rw [← havg_sum]
      refine avgR_mono fun z => ?_
      have hz := hunion z
      by_cases hgz : ApproxGood z <;> simp only [hgz, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hz ⊢ <;> exact hz
    have hstep2 : ∑ j : Fin (Fintype.card ι), avgR (fun z : G × G =>
          if (τ₀ / 2) ^ 2 ≤ ‖wFn f (t (e.symm j)) (Tshift (s (e.symm j)) z) - g j z‖ ^ 2 then (1 : ℝ) else 0) ≤
        4 * (Fintype.card ι : ℝ) * d₁ ^ 2 / τ₀ ^ 2 := by
      calc _ ≤ ∑ _j : Fin (Fintype.card ι), (4 * d₁ ^ 2 / τ₀ ^ 2) := Finset.sum_le_sum fun j _ => hmark j
        _ = 4 * (Fintype.card ι : ℝ) * d₁ ^ 2 / τ₀ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    refine (avgR_mono fun z => ?_).trans (hstep1.trans hstep2)
    by_cases hgz : ApproxGood z <;> simp [hgz]

end FiniteProjectionAndStability

structure BundleParams (δ ζ : ℝ) where
  r : ℕ
  hr_eq : r = max 2 (Nat.ceil (8 / δ))
  hr_ge8_real : (8 : ℝ) / δ ≤ (r : ℝ)
  hr_pos : (0 : ℝ) < (r : ℝ)
  hr1 : 1 ≤ r
  η : ℝ
  hη_def : η = ζ ^ 2 / (128 * (r : ℝ) ^ 2)
  hη_pos : 0 < η
  M_cut : ℕ
  hM_cut1 : 1 ≤ M_cut
  hM_cut_bd : (r : ℝ) / (M_cut : ℝ) ≤ η
  v : ℝ
  hv_def : v = δ / (32 * (M_cut : ℝ))
  hv_pos : 0 < v
  a₀ : ℝ
  ha₀_def : a₀ = δ / 8
  ha₀_pos : 0 < a₀
  L_psi : ℝ
  hL_psi_def : L_psi = (2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2
  hL_psi_pos : 0 < L_psi
  L_phi : ℝ
  hL_phi_def : L_phi = L_psi * a₀⁻¹ + a₀⁻¹ ^ 3
  J : ℕ
  hJ1 : 1 ≤ J
  hJ_bd : 4 * (r : ℝ) ^ 2 / (J : ℝ) ≤ η
  Q : ℕ
  hQ2 : 2 ≤ Q
  hQ_bd : (r : ℝ) / (Q : ℝ) ≤ η
  a_star : ℝ
  ha_def : a_star = 1 / (4 * Real.sqrt ((r : ℝ) * (J : ℝ)) * (Q : ℝ))
  ha_pos : 0 < a_star
  ha1 : a_star ≤ 1
  ε_proj : ℝ
  hε_proj_pos : 0 < ε_proj
  ε_P : ℝ
  hε_P_def : ε_P = 3 * ε_proj
  hε_P_pos : 0 < ε_P
  hK_εP : (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P = ζ / 2
  hsmall : (r : ℝ) * (J : ℝ) * ε_P < a_star ^ 2 / 2
  M : ℕ
  hM1 : 1 ≤ M
  hM_bd : (1 / (M : ℝ)) / (ε_proj / L_psi) ^ 2 ≤ η
  τ₀ : ℝ
  hτ₀_pos : 0 < τ₀
  hτ₀_eq : (2 * a₀⁻¹ ^ 2 + L_phi) * τ₀ = ε_proj
  N_l : ℕ
  hNl_def : N_l = M * M + (M + M * J)
  N_sig : ℕ
  hNsig_def : N_sig = M * M + (M * J + (M * J + (M * M + M * J)))
  hNl_le : N_l ≤ N_sig
  d₁ : ℝ
  hd₁_pos : 0 < d₁
  hd₁_bd : 4 * (N_sig : ℝ) * d₁ ^ 2 / τ₀ ^ 2 ≤ η
  L_bound : ℕ
  hL_ge : 2 ≤ L_bound
  hL_l : (((Nat.ceil (32 / d₁) + 1) ^ 2) ^ max 1 (Nat.ceil (4 / d₁ ^ 2))) ^ N_l ≤ L_bound
  hL_sig : (((Nat.ceil (32 / d₁) + 1) ^ 2) ^ max 1 (Nat.ceil (4 / d₁ ^ 2))) ^ N_sig ≤ L_bound

lemma exists_bundle_params (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 2) :
    Nonempty (BundleParams δ ζ) := by
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = max 2 (Nat.ceil (8 / δ)) := ⟨_, rfl⟩
  have hr_ge8_real : (8 : ℝ) / δ ≤ (r : ℝ) := by
    rw [hr_eq]
    exact (Nat.le_ceil (8 / δ)).trans (Nat.cast_le.mpr (le_max_right 2 _))
  have hr_ge8 : (8 : ℝ) ≤ (r : ℝ) := by
    have : (8 : ℝ) ≤ 8 / δ := by rw [le_div_iff₀ hδ]; linarith
    exact this.trans hr_ge8_real
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = ζ ^ 2 / (128 * (r : ℝ) ^ 2) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; exact div_pos (sq_pos_of_pos hζ) (by positivity)
  have hη_le1 : η ≤ 1 := by
    rw [hη_def, div_le_one (by positivity)]
    nlinarith only [hζ, hζ1, hr_ge8]
  obtain ⟨M_cut, hM_cut_def⟩ : ∃ M_cut : ℕ, M_cut = max 1 (Nat.ceil ((r : ℝ) / η)) := ⟨_, rfl⟩
  have hM_cut1 : 1 ≤ M_cut := by rw [hM_cut_def]; exact le_max_left _ _
  have hM_cut_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_cut_bd : (r : ℝ) / (M_cut : ℝ) ≤ η := by
    have h1 : (r : ℝ) / η ≤ (M_cut : ℝ) := by
      rw [hM_cut_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hM_cut_pos]
    have h2 := (div_le_iff₀ hη_pos).mp h1
    linarith
  obtain ⟨v, hv_def⟩ : ∃ v : ℝ, v = δ / (32 * (M_cut : ℝ)) := ⟨_, rfl⟩
  have hv_pos : 0 < v := by rw [hv_def]; exact div_pos hδ (by positivity)
  obtain ⟨a₀, ha₀_def⟩ : ∃ a₀ : ℝ, a₀ = δ / 8 := ⟨_, rfl⟩
  have ha₀_pos : 0 < a₀ := by rw [ha₀_def]; linarith
  obtain ⟨L_psi, hL_psi_def⟩ : ∃ L_psi : ℝ, L_psi = (2 * v)⁻¹ * a₀⁻¹ + a₀⁻¹ ^ 2 := ⟨_, rfl⟩
  obtain ⟨L_phi, hL_phi_def⟩ : ∃ L_phi : ℝ, L_phi = L_psi * a₀⁻¹ + a₀⁻¹ ^ 3 := ⟨_, rfl⟩
  have hL_psi_pos : 0 < L_psi := by rw [hL_psi_def]; positivity
  have hL_phi_pos : 0 < L_phi := by rw [hL_phi_def]; positivity
  obtain ⟨J, hJ_def⟩ : ∃ J : ℕ, J = max 1 (Nat.ceil (4 * (r : ℝ) ^ 2 / η)) := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J := by rw [hJ_def]; exact le_max_left _ _
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ_bd : 4 * (r : ℝ) ^ 2 / (J : ℝ) ≤ η := by
    have h1 : 4 * (r : ℝ) ^ 2 / η ≤ (J : ℝ) := by
      rw [hJ_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hJ_pos]
    have h2 := (div_le_iff₀ hη_pos).mp h1
    linarith
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, Q = max 2 (Nat.ceil ((r : ℝ) / η)) := ⟨_, rfl⟩
  have hQ2 : 2 ≤ Q := by rw [hQ_def]; exact le_max_left _ _
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ_bd : (r : ℝ) / (Q : ℝ) ≤ η := by
    have h1 : (r : ℝ) / η ≤ (Q : ℝ) := by
      rw [hQ_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hQ_pos]
    have h2 := (div_le_iff₀ hη_pos).mp h1
    linarith
  obtain ⟨a_star, ha_def⟩ : ∃ a_star : ℝ, a_star = 1 / (4 * Real.sqrt ((r : ℝ) * (J : ℝ)) * (Q : ℝ)) := ⟨_, rfl⟩
  have ha_pos : 0 < a_star := by rw [ha_def]; positivity
  have ha1 : a_star ≤ 1 := by
    rw [ha_def, div_le_one (by positivity)]
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((r : ℝ) * (J : ℝ)) := by
      rw [← Real.sqrt_one]
      have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      exact Real.sqrt_le_sqrt (by nlinarith only [hr_ge8, hJ_ge1])
    have hQ_ge2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    nlinarith only [hsqrt_ge1, hQ_ge2]
  obtain ⟨K_stab, hK_def⟩ : ∃ K_stab : ℝ, K_stab = 3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4 := ⟨_, rfl⟩
  have hK_pos : 0 < K_stab := by rw [hK_def]; positivity
  obtain ⟨ε_proj, hε_proj_def⟩ : ∃ ε_proj : ℝ, ε_proj = (ζ / 2) / (3 * K_stab) := ⟨_, rfl⟩
  have hε_proj_pos : 0 < ε_proj := by rw [hε_proj_def]; exact div_pos (by linarith) (by positivity)
  obtain ⟨ε_P, hε_P_def⟩ : ∃ ε_P : ℝ, ε_P = 3 * ε_proj := ⟨_, rfl⟩
  have hε_P_pos : 0 < ε_P := by rw [hε_P_def]; positivity
  have hK_εP0 : K_stab * ε_P = ζ / 2 := by
    rw [hε_P_def, hε_proj_def]; field_simp [hK_pos.ne']
  have hK_εP : (3 * (r : ℝ) ^ 4 * (J : ℝ) ^ 2 / a_star ^ 4) * ε_P = ζ / 2 := by
    rw [← hK_def]; exact hK_εP0
  have hsmall : (r : ℝ) * (J : ℝ) * ε_P < a_star ^ 2 / 2 := by
    have heq : (r : ℝ) * (J : ℝ) * ε_P = (ζ / 2) * a_star ^ 4 / (3 * (r : ℝ) ^ 3 * (J : ℝ)) := by
      have h1 : ε_P = (ζ / 2) / K_stab := by rw [hε_P_def, hε_proj_def]; field_simp [hK_pos.ne']
      rw [h1, hK_def]; field_simp [hr_pos.ne', hJ_pos.ne', ha_pos.ne']
    rw [heq]
    have hJ_ge1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
    have hr3_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hr_ge8])
    have hden : (3 : ℝ) ≤ 3 * (r : ℝ) ^ 3 * (J : ℝ) := by nlinarith only [hr3_ge1, hJ_ge1]
    have ha2_le1 : a_star ^ 2 ≤ 1 := by nlinarith only [ha_pos, ha1]
    have ha4_le : a_star ^ 4 ≤ a_star ^ 2 := by
      have hpow : a_star ^ 4 = a_star ^ 2 * a_star ^ 2 := by ring
      rw [hpow]; nlinarith only [ha2_le1, sq_pos_of_pos ha_pos]
    have hnum : (ζ / 2) * a_star ^ 4 ≤ (1 / 4) * a_star ^ 2 := by
      nlinarith only [hζ, hζ1, ha4_le, sq_pos_of_pos ha_pos]
    have hdiv : (ζ / 2) * a_star ^ 4 / (3 * (r : ℝ) ^ 3 * (J : ℝ)) ≤ ((1 / 4) * a_star ^ 2) / 3 := by
      calc (ζ / 2) * a_star ^ 4 / (3 * (r : ℝ) ^ 3 * (J : ℝ))
          ≤ ((1 / 4) * a_star ^ 2) / (3 * (r : ℝ) ^ 3 * (J : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((1 / 4) * a_star ^ 2) / 3 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    linarith only [hdiv, sq_pos_of_pos ha_pos]
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = max 1 (Nat.ceil (L_psi ^ 2 / (η * ε_proj ^ 2))) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_bd : (1 / (M : ℝ)) / (ε_proj / L_psi) ^ 2 ≤ η := by
    have h1 : L_psi ^ 2 / (η * ε_proj ^ 2) ≤ (M : ℝ) := by
      rw [hM_def]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : L_psi ^ 2 ≤ (M : ℝ) * (η * ε_proj ^ 2) := (div_le_iff₀ (by positivity)).mp h1
    have hrew : (1 / (M : ℝ)) / (ε_proj / L_psi) ^ 2 = L_psi ^ 2 / ((M : ℝ) * ε_proj ^ 2) := by
      field_simp [hM_pos.ne', hε_proj_pos.ne', hL_psi_pos.ne']
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨τ₀, hτ₀_def⟩ : ∃ τ₀ : ℝ, τ₀ = ε_proj / (2 * a₀⁻¹ ^ 2 + L_phi) := ⟨_, rfl⟩
  have hτ₀_pos : 0 < τ₀ := by rw [hτ₀_def]; exact div_pos hε_proj_pos (by positivity)
  have hτ₀_eq : (2 * a₀⁻¹ ^ 2 + L_phi) * τ₀ = ε_proj := by
    rw [hτ₀_def]; field_simp [(by positivity : (2 * a₀⁻¹ ^ 2 + L_phi) ≠ 0)]
  obtain ⟨N_l, hNl_def⟩ : ∃ N_l : ℕ, N_l = M * M + (M + M * J) := ⟨_, rfl⟩
  obtain ⟨N_sig, hNsig_def⟩ : ∃ N_sig : ℕ, N_sig = M * M + (M * J + (M * J + (M * M + M * J))) := ⟨_, rfl⟩
  have hNl_le : N_l ≤ N_sig := by
    rw [hNl_def, hNsig_def]
    have hMM : M ≤ M * M := Nat.le_mul_self M
    omega
  have hNsig1 : 1 ≤ N_sig := by
    rw [hNsig_def]
    have : 1 ≤ M * M := Nat.mul_pos (by omega) (by omega)
    omega
  have hNsig_pos : (0 : ℝ) < (N_sig : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨d₁, hd₁_def⟩ : ∃ d₁ : ℝ, d₁ = τ₀ * η / (4 * (N_sig : ℝ)) := ⟨_, rfl⟩
  have hd₁_pos : 0 < d₁ := by rw [hd₁_def]; exact div_pos (mul_pos hτ₀_pos hη_pos) (by positivity)
  have hd₁_bd : 4 * (N_sig : ℝ) * d₁ ^ 2 / τ₀ ^ 2 ≤ η := by
    have heq : 4 * (N_sig : ℝ) * d₁ ^ 2 / τ₀ ^ 2 = η ^ 2 / (4 * (N_sig : ℝ)) := by
      rw [hd₁_def]; field_simp [hτ₀_pos.ne', hNsig_pos.ne']
    rw [heq]
    have hN1 : (1 : ℝ) ≤ (N_sig : ℝ) := by exact_mod_cast hNsig1
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hη_pos, hη_le1, hN1]
  have hbase_pos : 1 ≤ ((Nat.ceil (32 / d₁) + 1) ^ 2) ^ max 1 (Nat.ceil (4 / d₁ ^ 2)) :=
    Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
  obtain ⟨L_bound, hL_def⟩ :
      ∃ L_bound : ℕ, L_bound = max 2 ((((Nat.ceil (32 / d₁) + 1) ^ 2) ^ max 1 (Nat.ceil (4 / d₁ ^ 2))) ^ N_sig) :=
    ⟨_, rfl⟩
  exact ⟨{
    r := r, hr_eq := hr_eq, hr_ge8_real := hr_ge8_real, hr_pos := hr_pos, hr1 := hr1
    η := η, hη_def := hη_def, hη_pos := hη_pos
    M_cut := M_cut, hM_cut1 := hM_cut1, hM_cut_bd := hM_cut_bd
    v := v, hv_def := hv_def, hv_pos := hv_pos
    a₀ := a₀, ha₀_def := ha₀_def, ha₀_pos := ha₀_pos
    L_psi := L_psi, hL_psi_def := hL_psi_def, hL_psi_pos := hL_psi_pos
    L_phi := L_phi, hL_phi_def := hL_phi_def
    J := J, hJ1 := hJ1, hJ_bd := hJ_bd
    Q := Q, hQ2 := hQ2, hQ_bd := hQ_bd
    a_star := a_star, ha_def := ha_def, ha_pos := ha_pos, ha1 := ha1
    ε_proj := ε_proj, hε_proj_pos := hε_proj_pos
    ε_P := ε_P, hε_P_def := hε_P_def, hε_P_pos := hε_P_pos, hK_εP := hK_εP, hsmall := hsmall
    M := M, hM1 := hM1, hM_bd := hM_bd
    τ₀ := τ₀, hτ₀_pos := hτ₀_pos, hτ₀_eq := hτ₀_eq
    N_l := N_l, hNl_def := hNl_def, N_sig := N_sig, hNsig_def := hNsig_def, hNl_le := hNl_le
    d₁ := d₁, hd₁_pos := hd₁_pos, hd₁_bd := hd₁_bd
    L_bound := L_bound, hL_ge := hL_def ▸ le_max_left 2 _
    hL_l := (Nat.pow_le_pow_right hbase_pos hNl_le).trans (hL_def ▸ le_max_right 2 _)
    hL_sig := hL_def ▸ le_max_right 2 _
  }⟩

lemma exists_lApprox_of_params {δ ζ : ℝ} (hζ : 0 < ζ) (P : BundleParams δ ζ)
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam_v : P.a₀ ≤ lam - P.v) (hlam_pos : 0 < lam) (hlam_le1 : lam ≤ 1)
    (hlamr : lam⁻¹ ≤ (P.r : ℝ))
    {hm : ∀ z : G × G, specCard f lam z ≤ P.r}
    (k : Fin P.J → G) (β : Fin P.J → Fin P.r → Fin P.Q) (n : Fin P.M → G)
    (GoodPt : G × G → Prop)
    (hGoodPt_wc : ∀ {z}, GoodPt z → WellCond f lam k hm P.a_star β z)
    (hGoodPt_bad : avgR (fun z => if ¬ GoodPt z then (1 : ℝ) else 0) ≤ 4 * P.η)
    (htri3 : ∀ {w w' : G × G} {i j : G}, GoodPt w → GoodPt w' →
      ‖Pfin f lam P.v n w i j - Pfin f lam P.v n w' i j‖ ≤ P.ε_proj →
      ‖Pker f lam w i j - Pker f lam w' i j‖ ≤ P.ε_P)
    (hτ_coeff : (2 * P.a₀⁻¹ ^ 2 + (((2 * P.v)⁻¹ * P.a₀⁻¹ + P.a₀⁻¹ ^ 2) * P.a₀⁻¹ + P.a₀⁻¹ ^ 3)) * P.τ₀ = P.ε_proj) :
    ∃ lApprox : G × G → Fin P.r → ℂ,
      (∀ z, vecNorm (lApprox z) ≤ lam⁻¹) ∧
      IsStep P.L_bound lApprox ∧
      Real.sqrt (avgR (fun z => vecSq (bundleL (chosenU f lam k hm P.a_star β) z - lApprox z))) ≤ ζ := by
  have hUU : ∀ z, chosenU f lam k hm P.a_star β z * (chosenU f lam k hm P.a_star β z)ᴴ = Pmat f lam z :=
    fun z => chosenU_mul_conjTranspose P.ha_pos z
  let ι_l := (Fin P.M × Fin P.M) ⊕ (Fin P.M ⊕ (Fin P.M × Fin P.J))
  let t_l : ι_l → G := Sum.elim (fun p => n p.2 - n p.1)
    (Sum.elim (fun l => 0 - n l) (fun p => k p.2 - n p.1))
  let s_l : ι_l → G := Sum.elim (fun p => n p.1) (Sum.elim (fun l => n l) (fun p => n p.1))
  have hcard_l : Fintype.card ι_l = P.N_l := by
    rw [P.hNl_def]; simp only [ι_l, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨pA_l, pB_l, ApproxGood_l, hAG_l_close, hAG_l_bad⟩ :=
    exists_joint_wFn_partition hf t_l s_l P.hd₁_pos P.hτ₀_pos
  obtain ⟨GoodCell_l, hGC_l_def⟩ :
      ∃ GoodCell_l : G × G → Prop, GoodCell_l = fun z => GoodPt z ∧ ApproxGood_l z := ⟨_, rfl⟩
  have hl_good_close : ∀ z z', GoodCell_l z → GoodCell_l z' → pA_l z.1 = pA_l z'.1 → pB_l z.2 = pB_l z'.2 →
      vecSq (bundleL (chosenU f lam k hm P.a_star β) z - bundleL (chosenU f lam k hm P.a_star β) z') ≤ (ζ / 2) ^ 2 := by
    intro z z' hgz hgz' hpA hpB
    rw [hGC_l_def] at hgz hgz'
    have hD : ∀ l₁ l₂ : Fin P.M,
        ‖wFn f (n l₂ - n l₁) (Tshift (n l₁) z) - wFn f (n l₂ - n l₁) (Tshift (n l₁) z')‖ ≤ P.τ₀ :=
      fun l₁ l₂ => hAG_l_close z z' hgz.2 hgz'.2 hpA hpB (Sum.inl (l₁, l₂))
    have ha0 : ∀ l : Fin P.M,
        ‖wFn f (0 - n l) (Tshift (n l) z) - wFn f (0 - n l) (Tshift (n l) z')‖ ≤ P.τ₀ :=
      fun l => hAG_l_close z z' hgz.2 hgz'.2 hpA hpB (Sum.inr (Sum.inl l))
    have hak : ∀ j : Fin P.J, ∀ l : Fin P.M,
        ‖wFn f (k j - n l) (Tshift (n l) z) - wFn f (k j - n l) (Tshift (n l) z')‖ ≤ P.τ₀ :=
      fun j l => hAG_l_close z z' hgz.2 hgz'.2 hpA hpB (Sum.inr (Sum.inr (l, j)))
    have hP0 : ∀ j : Fin P.J, ‖Pker f lam z 0 (k j) - Pker f lam z' 0 (k j)‖ ≤ P.ε_P := fun j => by
      refine htri3 hgz.1 hgz'.1 ?_
      have hfin := Pfin_perturbation P.hM1 hf P.hv_pos P.ha₀_pos hlam_v P.hτ₀_pos.le n hD ha0 (hak j)
      rwa [hτ_coeff] at hfin
    have hPkk : ∀ j₁ j₂ : Fin P.J, ‖Pker f lam z (k j₁) (k j₂) - Pker f lam z' (k j₁) (k j₂)‖ ≤ P.ε_P := fun j₁ j₂ => by
      refine htri3 hgz.1 hgz'.1 ?_
      have hfin := Pfin_perturbation P.hM1 hf P.hv_pos P.ha₀_pos hlam_v P.hτ₀_pos.le n hD (hak j₁) (hak j₂)
      rwa [hτ_coeff] at hfin
    have hnorm := bundleL_perturbation P.hJ1 P.hr1 hf hlam_pos hlamr P.ha_pos P.ha1 P.hε_P_pos.le
      (hGoodPt_wc hgz.1) (hGoodPt_wc hgz'.1) P.hsmall hP0 hPkk
    rw [P.hK_εP] at hnorm
    have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) hnorm 2
    rwa [vecNorm_sq] at hsq
  have hl_max_bd : ∀ z y, (y = (0 : Fin P.r → ℂ) ∨ ∃ z₀, y = bundleL (chosenU f lam k hm P.a_star β) z₀) →
      vecSq (bundleL (chosenU f lam k hm P.a_star β) z - y) ≤ (2 * (P.r : ℝ)) ^ 2 := by
    intro z y hy
    have hy_bd : vecNorm y ≤ (P.r : ℝ) := by
      rcases hy with rfl | ⟨z₀, rfl⟩
      · simp [vecNorm, vecSq]
      · exact (bundleL_bd f lam _ hf (hlam := hlam_pos) hlam_le1 hUU z₀).trans hlamr
    have hz_bd : vecNorm (bundleL (chosenU f lam k hm P.a_star β) z) ≤ (P.r : ℝ) :=
      (bundleL_bd f lam _ hf (hlam := hlam_pos) hlam_le1 hUU z).trans hlamr
    have htri : vecNorm (bundleL (chosenU f lam k hm P.a_star β) z - y) ≤ 2 * (P.r : ℝ) := by
      have hneg : vecNorm (-y) = vecNorm y := by unfold vecNorm vecSq; simp
      calc vecNorm (bundleL (chosenU f lam k hm P.a_star β) z - y)
          = vecNorm (bundleL (chosenU f lam k hm P.a_star β) z + (-y)) := by rw [sub_eq_add_neg]
        _ ≤ vecNorm (bundleL (chosenU f lam k hm P.a_star β) z) + vecNorm (-y) := vecNorm_add_le _ _
        _ = vecNorm (bundleL (chosenU f lam k hm P.a_star β) z) + vecNorm y := by rw [hneg]
        _ ≤ (P.r : ℝ) + (P.r : ℝ) := add_le_add hz_bd hy_bd
        _ = 2 * (P.r : ℝ) := by ring
    have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) htri 2
    rwa [vecNorm_sq] at hsq
  obtain ⟨lApprox, hlApprox_step0, hlApprox_val, hlApprox_avg⟩ :=
    exists_cell_step_approx pA_l pB_l GoodCell_l (bundleL (chosenU f lam k hm P.a_star β)) (0 : Fin P.r → ℂ)
      (fun x y => vecSq (x - y)) hl_good_close hl_max_bd
  have hlApprox_bd : ∀ z, vecNorm (lApprox z) ≤ lam⁻¹ := fun z => by
    rcases hlApprox_val z with h0 | ⟨z₀, hz₀⟩
    · rw [h0]; simp [vecNorm, vecSq]; exact hlam_pos.le
    · rw [hz₀]; exact bundleL_bd f lam _ hf (hlam := hlam_pos) hlam_le1 hUU z₀
  have hlApprox_step : IsStep P.L_bound lApprox := by
    refine isStep_mono ?_ hlApprox_step0
    rw [hcard_l]; exact P.hL_l
  have hlApprox_err : Real.sqrt (avgR (fun z => vecSq (bundleL (chosenU f lam k hm P.a_star β) z - lApprox z))) ≤ ζ := by
    have hbad_l : avgR (fun z => if ¬ GoodCell_l z then (1 : ℝ) else 0) ≤ 5 * P.η := by
      have hpt : ∀ z, (if ¬ GoodCell_l z then (1 : ℝ) else 0) ≤
          (if ¬ GoodPt z then (1 : ℝ) else 0) + (if ¬ ApproxGood_l z then (1 : ℝ) else 0) := fun z => by
        rw [hGC_l_def]
        by_cases h1 : GoodPt z <;> by_cases h2 : ApproxGood_l z <;> simp [h1, h2]
      calc avgR (fun z => if ¬ GoodCell_l z then (1 : ℝ) else 0)
          ≤ avgR (fun z => if ¬ GoodPt z then (1 : ℝ) else 0) +
            avgR (fun z => if ¬ ApproxGood_l z then (1 : ℝ) else 0) :=
            (avgR_mono hpt).trans_eq (avgR_add _ _)
        _ ≤ 4 * P.η + P.η := by
            have h2 : avgR (fun z => if ¬ ApproxGood_l z then (1 : ℝ) else 0) ≤ P.η := by
              have hcard_le : (Fintype.card ι_l : ℝ) ≤ (P.N_sig : ℝ) := by
                rw [hcard_l]; exact Nat.cast_le.mpr P.hNl_le
              calc avgR (fun z => if ¬ ApproxGood_l z then (1 : ℝ) else 0)
                  ≤ 4 * (Fintype.card ι_l : ℝ) * P.d₁ ^ 2 / P.τ₀ ^ 2 := hAG_l_bad
                _ ≤ 4 * (P.N_sig : ℝ) * P.d₁ ^ 2 / P.τ₀ ^ 2 := by
                    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_le (by norm_num)) (sq_nonneg _)
                _ ≤ P.η := P.hd₁_bd
            linarith
        _ = 5 * P.η := by ring
    have hsq : avgR (fun z => vecSq (bundleL (chosenU f lam k hm P.a_star β) z - lApprox z)) ≤ ζ ^ 2 := by
      have h1 : (ζ / 2) ^ 2 + (2 * (P.r : ℝ)) ^ 2 * (5 * P.η) = (52 / 128 : ℝ) * ζ ^ 2 := by
        rw [P.hη_def]; field_simp [P.hr_pos.ne']; ring
      calc avgR (fun z => vecSq (bundleL (chosenU f lam k hm P.a_star β) z - lApprox z))
          ≤ (ζ / 2) ^ 2 + (2 * (P.r : ℝ)) ^ 2 * avgR (fun z => if ¬ GoodCell_l z then (1 : ℝ) else 0) := hlApprox_avg
        _ ≤ (ζ / 2) ^ 2 + (2 * (P.r : ℝ)) ^ 2 * (5 * P.η) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_l (sq_nonneg _))
        _ = (52 / 128 : ℝ) * ζ ^ 2 := h1
        _ ≤ ζ ^ 2 := by nlinarith [sq_nonneg ζ]
    calc Real.sqrt (avgR (fun z => vecSq (bundleL (chosenU f lam k hm P.a_star β) z - lApprox z)))
        ≤ Real.sqrt (ζ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ζ := Real.sqrt_sq hζ.le
  exact ⟨lApprox, hlApprox_bd, hlApprox_step, hlApprox_err⟩

lemma exists_sigmaApprox_one_of_params {δ ζ : ℝ} (P : BundleParams δ ζ)
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1)
    {lam : ℝ} (hlam_v : P.a₀ ≤ lam - P.v) (hlam_pos : 0 < lam)
    (hlamr : lam⁻¹ ≤ (P.r : ℝ))
    {hm : ∀ z : G × G, specCard f lam z ≤ P.r}
    (k : Fin P.J → G) (β : Fin P.J → Fin P.r → Fin P.Q) (n : Fin P.M → G)
    (GoodPt : G × G → Prop)
    (hGoodPt_wc : ∀ {z}, GoodPt z → WellCond f lam k hm P.a_star β z)
    (hGoodPt_bad : avgR (fun z => if ¬ GoodPt z then (1 : ℝ) else 0) ≤ 4 * P.η)
    (htri3 : ∀ {w w' : G × G} {i j : G}, GoodPt w → GoodPt w' →
      ‖Pfin f lam P.v n w i j - Pfin f lam P.v n w' i j‖ ≤ P.ε_proj →
      ‖Pker f lam w i j - Pker f lam w' i j‖ ≤ P.ε_P)
    (hτ_coeff : (2 * P.a₀⁻¹ ^ 2 + (((2 * P.v)⁻¹ * P.a₀⁻¹ + P.a₀⁻¹ ^ 2) * P.a₀⁻¹ + P.a₀⁻¹ ^ 3)) * P.τ₀ = P.ε_proj)
    (h : G) :
    ∃ sigA : G × G → Matrix (Fin P.r) (Fin P.r) ℂ,
      (∀ z, sigA z ∈ Matrix.unitaryGroup (Fin P.r) ℂ) ∧
      IsStep P.L_bound sigA ∧
      avgR (fun z => frobSq (bundleSigma f lam (chosenU f lam k hm P.a_star β) h z - sigA z)) ≤ ζ ^ 2 := by
  have hUU : ∀ z, chosenU f lam k hm P.a_star β z * (chosenU f lam k hm P.a_star β z)ᴴ = Pmat f lam z :=
    fun z => chosenU_mul_conjTranspose P.ha_pos z
  have hUU' : ∀ z, (chosenU f lam k hm P.a_star β z)ᴴ * chosenU f lam k hm P.a_star β z =
      actProj (r := P.r) (actDimFn f lam (z.1 - z.2)) :=
    fun z => chosenU_conjTranspose_mul P.ha_pos z
  let ι_s := (Fin P.M × Fin P.M) ⊕ ((Fin P.M × Fin P.J) ⊕ ((Fin P.M × Fin P.J) ⊕ ((Fin P.M × Fin P.M) ⊕ (Fin P.M × Fin P.J))))
  let t_s : ι_s → G := Sum.elim (fun p => n p.2 - n p.1)
    (Sum.elim (fun p => k p.2 - n p.1)
      (Sum.elim (fun p => k p.2 + h - n p.1)
        (Sum.elim (fun p => n p.2 - n p.1) (fun p => k p.2 - n p.1))))
  let s_s : ι_s → G := Sum.elim (fun p => n p.1)
    (Sum.elim (fun p => n p.1)
      (Sum.elim (fun p => n p.1)
        (Sum.elim (fun p => n p.1 + h) (fun p => n p.1 + h))))
  have hcard_s : Fintype.card ι_s = P.N_sig := by
    rw [P.hNsig_def]; simp only [ι_s, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  obtain ⟨pA_s, pB_s, ApproxGood_s, hAG_s_close, hAG_s_bad⟩ :=
    exists_joint_wFn_partition hf t_s s_s P.hd₁_pos P.hτ₀_pos
  obtain ⟨GoodCell_s, hGC_s_def⟩ :
      ∃ GoodCell_s : G × G → Prop, GoodCell_s = fun z => GoodPt z ∧ GoodPt (Tshift h z) ∧ ApproxGood_s z := ⟨_, rfl⟩
  have hsig_good_close : ∀ z z', GoodCell_s z → GoodCell_s z' → pA_s z.1 = pA_s z'.1 → pB_s z.2 = pB_s z'.2 →
      frobSq (bundleSigma f lam (chosenU f lam k hm P.a_star β) h z -
              bundleSigma f lam (chosenU f lam k hm P.a_star β) h z') ≤ (ζ / 2) ^ 2 := by
    intro z z' hgz hgz' hpA hpB
    rw [hGC_s_def] at hgz hgz'
    have hD : ∀ l₁ l₂ : Fin P.M,
        ‖wFn f (n l₂ - n l₁) (Tshift (n l₁) z) - wFn f (n l₂ - n l₁) (Tshift (n l₁) z')‖ ≤ P.τ₀ :=
      fun l₁ l₂ => hAG_s_close z z' hgz.2.2 hgz'.2.2 hpA hpB (Sum.inl (l₁, l₂))
    have hak : ∀ j : Fin P.J, ∀ l : Fin P.M,
        ‖wFn f (k j - n l) (Tshift (n l) z) - wFn f (k j - n l) (Tshift (n l) z')‖ ≤ P.τ₀ :=
      fun j l => hAG_s_close z z' hgz.2.2 hgz'.2.2 hpA hpB (Sum.inr (Sum.inl (l, j)))
    have hakh : ∀ j : Fin P.J, ∀ l : Fin P.M,
        ‖wFn f (k j + h - n l) (Tshift (n l) z) - wFn f (k j + h - n l) (Tshift (n l) z')‖ ≤ P.τ₀ :=
      fun j l => hAG_s_close z z' hgz.2.2 hgz'.2.2 hpA hpB (Sum.inr (Sum.inr (Sum.inl (l, j))))
    have hD_h : ∀ l₁ l₂ : Fin P.M,
        ‖wFn f (n l₂ - n l₁) (Tshift (n l₁) (Tshift h z)) -
         wFn f (n l₂ - n l₁) (Tshift (n l₁) (Tshift h z'))‖ ≤ P.τ₀ := fun l₁ l₂ => by
      rw [Tshift_add, Tshift_add]
      exact hAG_s_close z z' hgz.2.2 hgz'.2.2 hpA hpB (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l₁, l₂)))))
    have hak_h : ∀ j : Fin P.J, ∀ l : Fin P.M,
        ‖wFn f (k j - n l) (Tshift (n l) (Tshift h z)) -
         wFn f (k j - n l) (Tshift (n l) (Tshift h z'))‖ ≤ P.τ₀ := fun j l => by
      rw [Tshift_add, Tshift_add]
      exact hAG_s_close z z' hgz.2.2 hgz'.2.2 hpA hpB (Sum.inr (Sum.inr (Sum.inr (Sum.inr (l, j)))))
    have hPkk : ∀ j₁ j₂ : Fin P.J, ‖Pker f lam z (k j₁) (k j₂) - Pker f lam z' (k j₁) (k j₂)‖ ≤ P.ε_P := fun j₁ j₂ => by
      refine htri3 hgz.1 hgz'.1 ?_
      have hfin := Pfin_perturbation P.hM1 hf P.hv_pos P.ha₀_pos hlam_v P.hτ₀_pos.le n hD (hak j₁) (hak j₂)
      rwa [hτ_coeff] at hfin
    have hPkk_h : ∀ j₁ j₂ : Fin P.J,
        ‖Pker f lam (Tshift h z) (k j₁) (k j₂) - Pker f lam (Tshift h z') (k j₁) (k j₂)‖ ≤ P.ε_P := fun j₁ j₂ => by
      refine htri3 hgz.2.1 hgz'.2.1 ?_
      have hfin := Pfin_perturbation P.hM1 hf P.hv_pos P.ha₀_pos hlam_v P.hτ₀_pos.le n hD_h (hak_h j₁) (hak_h j₂)
      rwa [hτ_coeff] at hfin
    have hPkhk : ∀ j₁ j₂ : Fin P.J,
        ‖Pker f lam z (k j₁ + h) (k j₂) - Pker f lam z' (k j₁ + h) (k j₂)‖ ≤ P.ε_P := fun j₁ j₂ => by
      refine htri3 hgz.1 hgz'.1 ?_
      have hfin := Pfin_perturbation P.hM1 hf P.hv_pos P.ha₀_pos hlam_v P.hτ₀_pos.le n hD (hakh j₁) (hak j₂)
      rwa [hτ_coeff] at hfin
    have hnorm := bundleSigma_perturbation P.hJ1 P.hr1 hf hlam_pos hlamr P.ha_pos P.ha1 P.hε_P_pos.le
      (hGoodPt_wc hgz.1) (hGoodPt_wc hgz.2.1) (hGoodPt_wc hgz'.1) (hGoodPt_wc hgz'.2.1) P.hsmall hPkk hPkk_h hPkhk
    rw [P.hK_εP] at hnorm
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) hnorm 2
    rwa [frobNorm_sq] at hsq
  have hsig_max_bd : ∀ z Y,
      (Y = (1 : Matrix (Fin P.r) (Fin P.r) ℂ) ∨ ∃ z₀, Y = bundleSigma f lam (chosenU f lam k hm P.a_star β) h z₀) →
      frobSq (bundleSigma f lam (chosenU f lam k hm P.a_star β) h z - Y) ≤ (2 * (P.r : ℝ)) ^ 2 := by
    intro z Y hY
    have hunit_frob : ∀ V : Matrix (Fin P.r) (Fin P.r) ℂ, V ∈ Matrix.unitaryGroup (Fin P.r) ℂ → frobNorm V ≤ (P.r : ℝ) := by
      intro V hV
      have hsq : frobSq V = (P.r : ℝ) := by
        rw [frobSq_eq_trace, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hV,
            Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
      unfold frobNorm; rw [hsq]
      have hr1_real : (1 : ℝ) ≤ (P.r : ℝ) := by exact_mod_cast P.hr1
      have : Real.sqrt (P.r : ℝ) ≤ Real.sqrt ((P.r : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq P.hr_pos.le] at this
    have hY_bd : frobNorm Y ≤ (P.r : ℝ) := by
      rcases hY with rfl | ⟨z₀, rfl⟩
      · exact hunit_frob 1 (Submonoid.one_mem _)
      · exact hunit_frob _ (bundleSigma_unitary f lam _ hUU hUU' h z₀)
    have hz_bd : frobNorm (bundleSigma f lam (chosenU f lam k hm P.a_star β) h z) ≤ (P.r : ℝ) :=
      hunit_frob _ (bundleSigma_unitary f lam _ hUU hUU' h z)
    have htri : frobNorm (bundleSigma f lam (chosenU f lam k hm P.a_star β) h z - Y) ≤ 2 * (P.r : ℝ) :=
      (frobNorm_sub_le _ _).trans (by linarith)
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    rwa [frobNorm_sq] at hsq
  obtain ⟨sigA, hsigA_step0, hsigA_val, hsigA_avg⟩ :=
    exists_cell_step_approx pA_s pB_s GoodCell_s (bundleSigma f lam (chosenU f lam k hm P.a_star β) h)
      (1 : Matrix (Fin P.r) (Fin P.r) ℂ) (fun X Y => frobSq (X - Y)) hsig_good_close hsig_max_bd
  have hsigA_unit : ∀ z, sigA z ∈ Matrix.unitaryGroup (Fin P.r) ℂ := fun z => by
    rcases hsigA_val z with h1 | ⟨z₀, hz₀⟩
    · rw [h1]; exact Submonoid.one_mem _
    · rw [hz₀]; exact bundleSigma_unitary f lam _ hUU hUU' h z₀
  have hsigA_step : IsStep P.L_bound sigA := by
    refine isStep_mono ?_ hsigA_step0
    rw [hcard_s]; exact P.hL_sig
  have hbad_s : avgR (fun z => if ¬ GoodCell_s z then (1 : ℝ) else 0) ≤ 9 * P.η := by
    have hpt : ∀ z, (if ¬ GoodCell_s z then (1 : ℝ) else 0) ≤
        (if ¬ GoodPt z then (1 : ℝ) else 0) +
        (if ¬ GoodPt (Tshift h z) then (1 : ℝ) else 0) +
        (if ¬ ApproxGood_s z then (1 : ℝ) else 0) := fun z => by
      rw [hGC_s_def]
      by_cases h1 : GoodPt z <;> by_cases h2 : GoodPt (Tshift h z) <;>
        by_cases h3 : ApproxGood_s z <;> simp [h1, h2, h3]
    calc avgR (fun z => if ¬ GoodCell_s z then (1 : ℝ) else 0)
        ≤ avgR (fun z => if ¬ GoodPt z then (1 : ℝ) else 0) +
          avgR (fun z => if ¬ GoodPt (Tshift h z) then (1 : ℝ) else 0) +
          avgR (fun z => if ¬ ApproxGood_s z then (1 : ℝ) else 0) :=
          (avgR_mono hpt).trans_eq (by rw [avgR_add, avgR_add])
      _ = avgR (fun z => if ¬ GoodPt z then (1 : ℝ) else 0) +
          avgR (fun z => if ¬ GoodPt z then (1 : ℝ) else 0) +
          avgR (fun z => if ¬ ApproxGood_s z then (1 : ℝ) else 0) := by
          rw [avgR_Tshift h (fun z => if ¬ GoodPt z then (1 : ℝ) else 0)]
      _ ≤ 4 * P.η + 4 * P.η + P.η := by
          have h3 : avgR (fun z => if ¬ ApproxGood_s z then (1 : ℝ) else 0) ≤ P.η := by
            rw [hcard_s] at hAG_s_bad
            exact hAG_s_bad.trans P.hd₁_bd
          linarith
      _ = 9 * P.η := by ring
  have hsq : avgR (fun z => frobSq (bundleSigma f lam (chosenU f lam k hm P.a_star β) h z - sigA z)) ≤ ζ ^ 2 := by
    have h1 : (ζ / 2) ^ 2 + (2 * (P.r : ℝ)) ^ 2 * (9 * P.η) = (68 / 128 : ℝ) * ζ ^ 2 := by
      rw [P.hη_def]; field_simp [P.hr_pos.ne']; ring
    calc avgR (fun z => frobSq (bundleSigma f lam (chosenU f lam k hm P.a_star β) h z - sigA z))
        ≤ (ζ / 2) ^ 2 + (2 * (P.r : ℝ)) ^ 2 * avgR (fun z => if ¬ GoodCell_s z then (1 : ℝ) else 0) := hsigA_avg
      _ ≤ (ζ / 2) ^ 2 + (2 * (P.r : ℝ)) ^ 2 * (9 * P.η) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad_s (sq_nonneg _))
      _ = (68 / 128 : ℝ) * ζ ^ 2 := h1
      _ ≤ ζ ^ 2 := by nlinarith [sq_nonneg ζ]
  exact ⟨sigA, hsigA_unit, hsigA_step, hsq⟩

lemma exists_bundle_data_of_params {δ ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hζ : 0 < ζ)
    (P : BundleParams δ ζ)
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    (f : G × G → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hbeta : betaVal f ≥ δ) :
    ∃ B : BundleData f δ P.r ζ, B.L ≤ P.L_bound := by

  obtain ⟨lam, hlam_v0, hlam_lo, hlam_hi, hspec_bad⟩ :=
    exists_good_cutoff hf hδ P.hr_ge8_real P.hM_cut1
  have hlam_v : P.a₀ ≤ lam - P.v := by rw [P.ha₀_def, P.hv_def]; exact hlam_v0
  have hlam_pos : 0 < lam := by linarith
  have hlam_le1 : lam ≤ 1 := by linarith
  have hlamr : lam⁻¹ ≤ (P.r : ℝ) := by
    have h1 : lam⁻¹ ≤ (δ / 8)⁻¹ := inv_anti₀ (by linarith) hlam_lo
    have h2 : (δ / 8)⁻¹ = 8 / δ := by field_simp [hδ.ne']
    rw [h2] at h1
    exact h1.trans P.hr_ge8_real
  have hm : ∀ z : G × G, specCard f lam z ≤ P.r := fun z => by
    have h1 := (specCard_le_of_lam hf hlam_pos z).trans hlamr
    exact_mod_cast h1

  obtain ⟨k, hk_cov⟩ := exists_good_cov_shifts hf hlam_pos hlamr P.hJ1
  obtain ⟨β, hβ_bad0⟩ := exists_good_beta P.hJ1 P.hr1 P.hQ2 hm hk_cov
  have hβ_bad : avgR (fun z : G × G => if ¬ WellCond f lam k hm P.a_star β z then (1 : ℝ) else 0) ≤
      4 * (P.r : ℝ) ^ 2 / (P.J : ℝ) + (P.r : ℝ) / (P.Q : ℝ) := by
    rw [P.ha_def]; exact hβ_bad0

  obtain ⟨n, hn_proj⟩ := exists_proj_samples hf P.hM1
  let U : G × G → Matrix G (Fin P.r) ℂ := chosenU f lam k hm P.a_star β
  have hUU : ∀ z, U z * (U z)ᴴ = Pmat f lam z := fun z => chosenU_mul_conjTranspose P.ha_pos z
  have hUU' : ∀ z, (U z)ᴴ * U z = actProj (r := P.r) (actDimFn f lam (z.1 - z.2)) :=
    fun z => chosenU_conjTranspose_mul P.ha_pos z
  obtain ⟨BadProj, hBadProj_def⟩ :
      ∃ BadProj : G × G → Prop, BadProj = fun z => (P.ε_proj / P.L_psi) ^ 2 ≤ frobSq (KopPrime f n z - KopMat f z) :=
    ⟨_, rfl⟩
  have hBadProj_bd : avgR (fun z : G × G => if BadProj z then (1 : ℝ) else 0) ≤ P.η := by
    have hm1 := markov_avgR (f := fun z : G × G => frobSq (KopPrime f n z - KopMat f z))
      (fun _ => frobSq_nonneg _) (t := (P.ε_proj / P.L_psi) ^ 2)
      (sq_pos_of_pos (div_pos P.hε_proj_pos P.hL_psi_pos))
    have h2 := div_le_div_of_nonneg_right hn_proj
      (sq_pos_of_pos (div_pos P.hε_proj_pos P.hL_psi_pos)).le
    refine (avgR_mono fun z => ?_).trans (hm1.trans (h2.trans P.hM_bd))
    rw [hBadProj_def]
  obtain ⟨GoodPt, hGoodPt_def⟩ :
      ∃ GoodPt : G × G → Prop, GoodPt = fun z =>
        ¬ BadSpec f lam P.v z ∧ ¬ BadProj z ∧ WellCond f lam k hm P.a_star β z := ⟨_, rfl⟩
  have hGoodPt_wc : ∀ {z}, GoodPt z → WellCond f lam k hm P.a_star β z := fun hgz => by
    rw [hGoodPt_def] at hgz; exact hgz.2.2
  have hGoodPt_bad : avgR (fun z : G × G => if ¬ GoodPt z then (1 : ℝ) else 0) ≤ 4 * P.η := by
    have hpt : ∀ z : G × G, (if ¬ GoodPt z then (1 : ℝ) else 0) ≤
        (if BadSpec f lam P.v z then (1 : ℝ) else 0) +
        (if BadProj z then (1 : ℝ) else 0) +
        (if ¬ WellCond f lam k hm P.a_star β z then (1 : ℝ) else 0) := fun z => by
      rw [hGoodPt_def]
      by_cases h1 : BadSpec f lam P.v z <;> by_cases h2 : BadProj z <;>
        by_cases h3 : WellCond f lam k hm P.a_star β z <;> simp [h1, h2, h3]
    calc avgR (fun z => if ¬ GoodPt z then (1 : ℝ) else 0)
        ≤ avgR (fun z => (if BadSpec f lam P.v z then (1 : ℝ) else 0) +
            (if BadProj z then (1 : ℝ) else 0) +
            (if ¬ WellCond f lam k hm P.a_star β z then (1 : ℝ) else 0)) := avgR_mono hpt
      _ = avgR (fun z => if BadSpec f lam P.v z then (1 : ℝ) else 0) +
          avgR (fun z => if BadProj z then (1 : ℝ) else 0) +
          avgR (fun z => if ¬ WellCond f lam k hm P.a_star β z then (1 : ℝ) else 0) := by
          rw [avgR_add, avgR_add]
      _ ≤ P.η + P.η + (P.η + P.η) := by
          have h1 : avgR (fun z => if BadSpec f lam P.v z then (1 : ℝ) else 0) ≤ P.η := by
            rw [P.hv_def]; exact hspec_bad.trans P.hM_cut_bd
          have h3 : avgR (fun z => if ¬ WellCond f lam k hm P.a_star β z then (1 : ℝ) else 0) ≤ P.η + P.η :=
            hβ_bad.trans (add_le_add P.hJ_bd P.hQ_bd)
          linarith
      _ = 4 * P.η := by ring
  have hPker_close_of_good : ∀ {z : G × G}, GoodPt z → ∀ i j : G,
      ‖Pker f lam z i j - Pfin f lam P.v n z i j‖ ≤ P.ε_proj := by
    intro z hgz i j
    rw [hGoodPt_def] at hgz
    have hnb : ¬ ((P.ε_proj / P.L_psi) ^ 2 ≤ frobSq (KopPrime f n z - KopMat f z)) := by
      have h21 := hgz.2.1; rw [hBadProj_def] at h21; exact h21
    have hfrob : frobNorm (KopPrime f n z - KopMat f z) ≤ P.ε_proj / P.L_psi := by
      have hlt : frobSq (KopPrime f n z - KopMat f z) < (P.ε_proj / P.L_psi) ^ 2 := not_le.mp hnb
      calc frobNorm (KopPrime f n z - KopMat f z) = Real.sqrt (frobSq _) := rfl
        _ ≤ Real.sqrt ((P.ε_proj / P.L_psi) ^ 2) := Real.sqrt_le_sqrt hlt.le
        _ = P.ε_proj / P.L_psi := Real.sqrt_sq (div_pos P.hε_proj_pos P.hL_psi_pos).le
    have hnorm1 := norm_Pker_sub_Pfin_le hf P.hv_pos P.ha₀_pos hlam_v n hgz.1 i j
    rw [← P.hL_psi_def] at hnorm1
    calc ‖Pker f lam z i j - Pfin f lam P.v n z i j‖
        ≤ P.L_psi * frobNorm (KopPrime f n z - KopMat f z) := hnorm1
      _ ≤ P.L_psi * (P.ε_proj / P.L_psi) := mul_le_mul_of_nonneg_left hfrob P.hL_psi_pos.le
      _ = P.ε_proj := mul_div_cancel₀ _ P.hL_psi_pos.ne'
  have htri3 : ∀ {w w' : G × G} {i j : G}, GoodPt w → GoodPt w' →
      ‖Pfin f lam P.v n w i j - Pfin f lam P.v n w' i j‖ ≤ P.ε_proj →
      ‖Pker f lam w i j - Pker f lam w' i j‖ ≤ P.ε_P := by
    intro w w' i j hgw hgw' hfin
    have h1 := hPker_close_of_good hgw i j
    have h2 := hPker_close_of_good hgw' i j
    have hsplit : Pker f lam w i j - Pker f lam w' i j =
        (Pker f lam w i j - Pfin f lam P.v n w i j) +
        (Pfin f lam P.v n w i j - Pfin f lam P.v n w' i j) +
        (Pfin f lam P.v n w' i j - Pker f lam w' i j) := by ring
    rw [hsplit]
    calc ‖_‖ ≤ ‖Pker f lam w i j - Pfin f lam P.v n w i j‖ +
              ‖Pfin f lam P.v n w i j - Pfin f lam P.v n w' i j‖ +
              ‖Pfin f lam P.v n w' i j - Pker f lam w' i j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ P.ε_proj + P.ε_proj + P.ε_proj := by rw [norm_sub_rev (Pfin f lam P.v n w' i j)]; linarith
      _ = P.ε_P := by rw [P.hε_P_def]; ring
  have hτ_coeff : (2 * P.a₀⁻¹ ^ 2 + (((2 * P.v)⁻¹ * P.a₀⁻¹ + P.a₀⁻¹ ^ 2) * P.a₀⁻¹ + P.a₀⁻¹ ^ 3)) * P.τ₀ = P.ε_proj := by
    rw [← P.hL_psi_def, ← P.hL_phi_def]; exact P.hτ₀_eq

  obtain ⟨lApprox, hlApprox_bd, hlApprox_step, hlApprox_err⟩ :=
    exists_lApprox_of_params hζ P hf hlam_v hlam_pos hlam_le1 hlamr k β n GoodPt hGoodPt_wc hGoodPt_bad htri3 hτ_coeff

  have hsig_ex : ∀ h : G, ∃ sigA : G × G → Matrix (Fin P.r) (Fin P.r) ℂ,
      (∀ z, sigA z ∈ Matrix.unitaryGroup (Fin P.r) ℂ) ∧
      IsStep P.L_bound sigA ∧
      avgR (fun z => frobSq (bundleSigma f lam U h z - sigA z)) ≤ ζ ^ 2 :=
    fun h => exists_sigmaApprox_one_of_params P hf hlam_v hlam_pos hlamr k β n GoodPt hGoodPt_wc hGoodPt_bad htri3 hτ_coeff h
  let sigmaApprox : G → G × G → Matrix (Fin P.r) (Fin P.r) ℂ := fun h => Classical.choose (hsig_ex h)
  have hsigmaApprox_unit : ∀ h z, sigmaApprox h z ∈ Matrix.unitaryGroup (Fin P.r) ℂ :=
    fun h => (Classical.choose_spec (hsig_ex h)).1
  have hsigmaApprox_step : ∀ h, IsStep P.L_bound (sigmaApprox h) :=
    fun h => (Classical.choose_spec (hsig_ex h)).2.1
  have hsigmaApprox_err : Real.sqrt (avgR (fun h => avgR (fun z => frobSq (bundleSigma f lam U h z - sigmaApprox h z)))) ≤ ζ := by
    have havg : avgR (fun h => avgR (fun z => frobSq (bundleSigma f lam U h z - sigmaApprox h z))) ≤ ζ ^ 2 :=
      avgR_le_const fun h => (Classical.choose_spec (hsig_ex h)).2.2
    calc Real.sqrt (avgR (fun h => avgR (fun z => frobSq (bundleSigma f lam U h z - sigmaApprox h z))))
        ≤ Real.sqrt (ζ ^ 2) := Real.sqrt_le_sqrt havg
      _ = ζ := Real.sqrt_sq hζ.le

  refine ⟨{
    lam := lam
    hlam_lo := hlam_lo
    hlam_hi := hlam_hi
    actDim := actDimFn f lam
    hactDim_le := fun d => hm (d, 0)
    u := bundleU f U
    l := bundleL U
    sigma := bundleSigma f lam U
    hu_bd := bundleU_bd f lam U hf hUU
    hl_bd := bundleL_bd f lam U hf (hlam := hlam_pos) hlam_le1 hUU
    hcorr := bundle_corr f lam U hf hbeta hlam_pos.le hlam_hi hUU
    hsigma_unitary := bundleSigma_unitary f lam U hUU hUU'
    hu_cov := bundleU_cov f lam U hUU hUU'
    hsigma_cocycle := bundleSigma_cocycle f lam U hUU hUU'
    hsigma_zero := bundleSigma_zero f lam U hUU'
    hu_act := bundleU_act f lam U hUU'
    hl_act := bundleL_act f lam U hUU'
    hsigma_act := bundleSigma_act f lam U hUU'
    L := P.L_bound
    hL_ge := P.hL_ge
    lApprox := lApprox
    hlApprox_bd := hlApprox_bd
    hlApprox_step := hlApprox_step
    hlApprox_err := hlApprox_err
    sigmaApprox := sigmaApprox
    hsigmaApprox_unitary := hsigmaApprox_unit
    hsigmaApprox_step := hsigmaApprox_step
    hsigmaApprox_err := hsigmaApprox_err
    hnondeg := fun F _ hF_act hF_cov => bundle_nondeg f lam U hf hlam_pos.le hUU hUU' F hF_act hF_cov
  }, le_rfl⟩

theorem exists_bundle_data (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 2) :
    ∃ L_bound : ℕ, 2 ≤ L_bound ∧
      ∀ {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
        (f : G × G → ℂ), (∀ z, ‖f z‖ ≤ 1) → betaVal f ≥ δ →
        ∃ B : BundleData f δ (max 2 (Nat.ceil (8 / δ))) ζ, B.L ≤ L_bound := by
  obtain ⟨P⟩ := exists_bundle_params δ hδ hδ1 ζ hζ hζ1
  refine ⟨P.L_bound, P.hL_ge, ?_⟩
  intro G _ _ _ _ f hf hbeta
  rw [← P.hr_eq]
  exact exists_bundle_data_of_params hδ hδ1 hζ P f hf hbeta

end M5_Bundle


end OMA.Green55Proof

theorem OMA.solution : OMA.R_Green55_green_55_R1_H2_R1.H1 := by
  intro p _hp δ hδ hδ1 ζ hζ hζ1
  obtain ⟨L, hL, hbody⟩ := OMA.Green55Proof.exists_bundle_data δ hδ hδ1 ζ hζ hζ1
  refine ⟨L, hL, ?_⟩
  intro n f hf hbound
  dsimp only
  have hbeta : OMA.Green55Proof.betaVal f ≥ δ := by
    rw [OMA.Green55Proof.betaVal_eq_hyp]; exact hbound
  obtain ⟨B, hBL⟩ := hbody (G := 𝔽 p n) f hf hbeta
  refine ⟨B.lam, B.actDim, B.u, B.l, B.lApprox, B.sigma, B.sigmaApprox,
    B.hlam_lo, B.hlam_hi, ?_, ?_, ?_, B.hsigma_unitary, B.hu_cov, B.hsigma_cocycle,
    B.hsigma_zero, B.hl_act, B.hsigma_act, ?_, ?_, ?_, B.hsigmaApprox_unitary, ?_, ?_, ?_⟩
  · intro z
    change OMA.Green55Proof.vecSq (B.u z) ≤ 1
    rw [← OMA.Green55Proof.vecNorm_sq]
    have hsq := pow_le_pow_left₀ (OMA.Green55Proof.vecNorm_nonneg _) (B.hu_bd z) 2
    simpa using hsq
  · intro z
    change OMA.Green55Proof.vecSq (B.l z) ≤ B.lam⁻¹ ^ 2
    rw [← OMA.Green55Proof.vecNorm_sq]
    exact pow_le_pow_left₀ (OMA.Green55Proof.vecNorm_nonneg _) (B.hl_bd z) 2
  · rw [← OMA.Green55Proof.avg_F_prod_re]; exact B.hcorr
  · intro z
    change OMA.Green55Proof.vecSq (B.lApprox z) ≤ B.lam⁻¹ ^ 2
    rw [← OMA.Green55Proof.vecNorm_sq]
    exact pow_le_pow_left₀ (OMA.Green55Proof.vecNorm_nonneg _) (B.hlApprox_bd z) 2
  · exact OMA.Green55Proof.isStep_to_fin (OMA.Green55Proof.isStep_mono hBL B.hlApprox_step)
  · change ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, OMA.Green55Proof.vecSq (B.l z - B.lApprox z) ≤ ζ ^ 2
    rw [← OMA.Green55Proof.avgR_F_prod_eq]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) B.hlApprox_err 2
    rw [Real.sq_sqrt (OMA.Green55Proof.avgR_nonneg fun _ => OMA.Green55Proof.vecSq_nonneg _)] at hsq
    exact hsq
  · intro h
    exact OMA.Green55Proof.isStep_to_fin (OMA.Green55Proof.isStep_mono hBL (B.hsigmaApprox_step h))
  · change (p ^ n : ℝ)⁻¹ * ∑ h, ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z,
      OMA.Green55Proof.frobSq (B.sigma h z - B.sigmaApprox h z) ≤ ζ ^ 2
    simp_rw [← OMA.Green55Proof.avgR_F_prod_eq]
    rw [← OMA.Green55Proof.avgR_F_eq]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) B.hsigmaApprox_err 2
    rw [Real.sq_sqrt (OMA.Green55Proof.avgR_nonneg fun _ =>
      OMA.Green55Proof.avgR_nonneg fun _ => OMA.Green55Proof.frobSq_nonneg _)] at hsq
    exact hsq
  · intro W hW_bd hW_act hW_cov
    have hW_norm : ∀ z, OMA.Green55Proof.vecNorm (W z) ≤ 1 := fun z =>
      Real.sqrt_le_one.mpr (hW_bd z)
    have hnd := B.hnondeg W hW_norm hW_act hW_cov
    rw [OMA.Green55Proof.betaVal_eq_hyp] at hnd
    simpa only [OMA.Green55Proof.avgR_F_prod_eq, OMA.Green55Proof.vecSq] using hnd
