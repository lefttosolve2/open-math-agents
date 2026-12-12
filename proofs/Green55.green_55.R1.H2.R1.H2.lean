import OMAReductions.R_Green55_green_55_R1_H2_R1
import Mathlib

-- Proof of Green55.green_55.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Proof of `Green55.green_55.R1.H2.R1.H2` (Equivariant Hermitian Separation)

Constructs a Frobenius-bounded equivariant Hermitian matrix field `A` with separated eigenvalue
gaps outside an `η`-small set, together with a Hermitian step approximant `A'` within `a₀`.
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
  l : G × G → (Fin r → ℂ)
  sigma : G → G × G → Matrix (Fin r) (Fin r) ℂ
  hl_bd : ∀ z, vecNorm (l z) ≤ lam⁻¹
  hsigma_unitary : ∀ h z, sigma h z ∈ Matrix.unitaryGroup (Fin r) ℂ
  hsigma_cocycle : ∀ h k z, sigma (h + k) z = sigma h (Tshift k z) * sigma k z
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

section M6_Separation

lemma frobSq_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    frobSq (c • A) = ‖c‖ ^ 2 * frobSq A := by
  unfold frobSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow]

lemma frobNorm_smul {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  unfold frobNorm
  rw [frobSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

lemma vecSq_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    vecSq (c • v) = ‖c‖ ^ 2 * vecSq v := by
  unfold vecSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_pow]

lemma frobNorm_sum_le {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix ι κ ℂ) :
    frobNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, frobNorm (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [frobNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma vecNorm_sum_le {α ι : Type*} [Fintype ι] (s : Finset α) (f : α → ι → ℂ) :
    vecNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, vecNorm (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [vecNorm, vecSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma avgR_frobNorm_le_sqrt {α ι κ : Type*} [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ]
    (f : α → Matrix ι κ ℂ) :
    avgR (fun x => frobNorm (f x)) ≤ Real.sqrt (avgR (fun x => frobSq (f x))) := by
  have h := avgR_mul_le_sqrt (fun x : α => frobNorm (f x)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, avgR_const, Real.sqrt_one, frobNorm_sq] at h
  exact h

lemma avgR_vecNorm_le_sqrt {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι]
    (f : α → ι → ℂ) :
    avgR (fun x => vecNorm (f x)) ≤ Real.sqrt (avgR (fun x => vecSq (f x))) := by
  have h := avgR_mul_le_sqrt (fun x : α => vecNorm (f x)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, avgR_const, Real.sqrt_one, vecNorm_sq] at h
  exact h

lemma sqrt_avgR_sq_add_le {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    Real.sqrt (avgR (fun x => (a x + b x) ^ 2)) ≤
      Real.sqrt (avgR (fun x => a x ^ 2)) + Real.sqrt (avgR (fun x => b x ^ 2)) := by
  have hsq : avgR (fun x => (a x + b x) ^ 2) ≤
      (Real.sqrt (avgR (fun x => a x ^ 2)) + Real.sqrt (avgR (fun x => b x ^ 2))) ^ 2 := by
    have hexp : avgR (fun x => (a x + b x) ^ 2) =
        avgR (fun x => a x ^ 2) + 2 * avgR (fun x => a x * b x) + avgR (fun x => b x ^ 2) := by
      have hpt : (fun x => (a x + b x) ^ 2) = (fun x => a x ^ 2 + 2 * (a x * b x) + b x ^ 2) := by
        ext x; ring
      rw [hpt, avgR_add, avgR_add, avgR_mul_left]
    rw [hexp]
    have hcs := avgR_mul_le_sqrt a b
    have ha2 : 0 ≤ avgR (fun x => a x ^ 2) := avgR_nonneg fun x => sq_nonneg _
    have hb2 : 0 ≤ avgR (fun x => b x ^ 2) := avgR_nonneg fun x => sq_nonneg _
    have hsqa : (Real.sqrt (avgR (fun x => a x ^ 2))) ^ 2 = avgR (fun x => a x ^ 2) := Real.sq_sqrt ha2
    have hsqb : (Real.sqrt (avgR (fun x => b x ^ 2))) ^ 2 = avgR (fun x => b x ^ 2) := Real.sq_sqrt hb2
    have _ := ha; have _ := hb
    nlinarith
  calc Real.sqrt (avgR (fun x => (a x + b x) ^ 2))
      ≤ Real.sqrt ((Real.sqrt (avgR (fun x => a x ^ 2)) + Real.sqrt (avgR (fun x => b x ^ 2))) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (avgR (fun x => a x ^ 2)) + Real.sqrt (avgR (fun x => b x ^ 2)) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma sqrt_avgR_vecSq_add_le {α ι : Type*} [Fintype α] [Fintype ι] (u v : α → ι → ℂ) :
    Real.sqrt (avgR (fun x => vecSq (u x + v x))) ≤
      Real.sqrt (avgR (fun x => vecSq (u x))) + Real.sqrt (avgR (fun x => vecSq (v x))) := by
  have h1 : avgR (fun x => vecSq (u x + v x)) ≤ avgR (fun x => (vecNorm (u x) + vecNorm (v x)) ^ 2) := by
    refine avgR_mono fun x => ?_
    rw [← vecNorm_sq]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_add_le (u x) (v x)) 2
  calc Real.sqrt (avgR (fun x => vecSq (u x + v x)))
      ≤ Real.sqrt (avgR (fun x => (vecNorm (u x) + vecNorm (v x)) ^ 2)) := Real.sqrt_le_sqrt h1
    _ ≤ Real.sqrt (avgR (fun x => (vecNorm (u x)) ^ 2)) +
          Real.sqrt (avgR (fun x => (vecNorm (v x)) ^ 2)) :=
        sqrt_avgR_sq_add_le _ _ (fun _ => vecNorm_nonneg _) (fun _ => vecNorm_nonneg _)
    _ = Real.sqrt (avgR (fun x => vecSq (u x))) + Real.sqrt (avgR (fun x => vecSq (v x))) := by
        simp_rw [vecNorm_sq]

lemma sqrt_avgR_frobSq_add_le {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (A B : α → Matrix ι κ ℂ) :
    Real.sqrt (avgR (fun x => frobSq (A x + B x))) ≤
      Real.sqrt (avgR (fun x => frobSq (A x))) + Real.sqrt (avgR (fun x => frobSq (B x))) := by
  have h1 : avgR (fun x => frobSq (A x + B x)) ≤ avgR (fun x => (frobNorm (A x) + frobNorm (B x)) ^ 2) := by
    refine avgR_mono fun x => ?_
    rw [← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_add_le (A x) (B x)) 2
  calc Real.sqrt (avgR (fun x => frobSq (A x + B x)))
      ≤ Real.sqrt (avgR (fun x => (frobNorm (A x) + frobNorm (B x)) ^ 2)) := Real.sqrt_le_sqrt h1
    _ ≤ Real.sqrt (avgR (fun x => (frobNorm (A x)) ^ 2)) +
          Real.sqrt (avgR (fun x => (frobNorm (B x)) ^ 2)) :=
        sqrt_avgR_sq_add_le _ _ (fun _ => frobNorm_nonneg _) (fun _ => frobNorm_nonneg _)
    _ = Real.sqrt (avgR (fun x => frobSq (A x))) + Real.sqrt (avgR (fun x => frobSq (B x))) := by
        simp_rw [frobNorm_sq]

lemma sqrt_avgR_vecSq_sub_trans {α ι : Type*} [Fintype α] [Fintype ι] (u v w : α → ι → ℂ) :
    Real.sqrt (avgR (fun x => vecSq (u x - w x))) ≤
      Real.sqrt (avgR (fun x => vecSq (u x - v x))) + Real.sqrt (avgR (fun x => vecSq (v x - w x))) := by
  have h : ∀ x, u x - w x = (u x - v x) + (v x - w x) := fun x => by ext i; simp
  simp_rw [h]; exact sqrt_avgR_vecSq_add_le (fun x => u x - v x) (fun x => v x - w x)

lemma sqrt_avgR_frobSq_sub_trans {α ι κ : Type*} [Fintype α] [Fintype ι] [Fintype κ]
    (A B C : α → Matrix ι κ ℂ) :
    Real.sqrt (avgR (fun x => frobSq (A x - C x))) ≤
      Real.sqrt (avgR (fun x => frobSq (A x - B x))) + Real.sqrt (avgR (fun x => frobSq (B x - C x))) := by
  have h : ∀ x, A x - C x = (A x - B x) + (B x - C x) := fun x => by ext i j; simp
  simp_rw [h]; exact sqrt_avgR_frobSq_add_le (fun x => A x - B x) (fun x => B x - C x)

lemma frobNorm_avg_le {Ω ι κ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Fintype κ]
    (M : Ω → Matrix ι κ ℂ) :
    frobNorm (fun i j => avg (fun ω => M ω i j)) ≤ avgR (fun ω => frobNorm (M ω)) := by
  have heq : (fun i j => avg (fun ω => M ω i j)) =
      Complex.ofReal ((Fintype.card Ω : ℝ)⁻¹) • ∑ ω : Ω, M ω := by
    ext i j; simp [avg, Matrix.sum_apply]
  rw [heq, frobNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  unfold avgR
  exact mul_le_mul_of_nonneg_left (frobNorm_sum_le Finset.univ M) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma vecNorm_avg_le {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (v : Ω → ι → ℂ) :
    vecNorm (fun i => avg (fun ω => v ω i)) ≤ avgR (fun ω => vecNorm (v ω)) := by
  have heq : (fun i => avg (fun ω => v ω i)) =
      Complex.ofReal ((Fintype.card Ω : ℝ)⁻¹) • ∑ ω : Ω, v ω := by
    ext i; simp [avg, Finset.sum_apply]
  rw [heq, vecNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  unfold avgR
  exact mul_le_mul_of_nonneg_left (vecNorm_sum_le Finset.univ v) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma vecSq_avg_le {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] (v : Ω → ι → ℂ) :
    vecSq (fun i => avg (fun ω => v ω i)) ≤ avgR (fun ω => vecSq (v ω)) := by
  unfold vecSq
  have h1 : ∀ i : ι, ‖avg (fun ω => v ω i)‖ ^ 2 ≤ avgR (fun ω => ‖v ω i‖ ^ 2) := fun i =>
    norm_avg_sq_le_l2Sq (fun ω => v ω i)
  calc ∑ i : ι, ‖avg (fun ω => v ω i)‖ ^ 2
      ≤ ∑ i : ι, avgR (fun ω => ‖v ω i‖ ^ 2) := Finset.sum_le_sum fun i _ => h1 i
    _ = avgR (fun ω => ∑ i : ι, ‖v ω i‖ ^ 2) := by
        unfold avgR; rw [← Finset.mul_sum, Finset.sum_comm]

lemma frobSq_avg_le {Ω ι κ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [Fintype κ]
    (M : Ω → Matrix ι κ ℂ) :
    frobSq (fun i j => avg (fun ω => M ω i j)) ≤ avgR (fun ω => frobSq (M ω)) := by
  have heq1 : frobSq (fun i j => avg (fun ω => M ω i j)) =
      vecSq (fun p : ι × κ => avg (fun ω => M ω p.1 p.2)) := by
    unfold frobSq vecSq; rw [Fintype.sum_prod_type]
  have heq2 : ∀ ω, frobSq (M ω) = vecSq (fun p : ι × κ => M ω p.1 p.2) := fun ω => by
    unfold frobSq vecSq; rw [Fintype.sum_prod_type]
  rw [heq1]
  simp_rw [heq2]
  exact vecSq_avg_le (fun ω (p : ι × κ) => M ω p.1 p.2)

lemma isHermitian_conj_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : Matrix ι ι ℂ) :
    (U * A * Uᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]

lemma isHermitian_conj_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (U : Matrix ι ι ℂ) :
    (Uᴴ * A * U).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA.eq, Matrix.mul_assoc]

lemma isHermitian_ofReal_smul {ι : Type*} (c : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (Complex.ofReal c • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

lemma isHermitian_sum {α ι : Type*} (s : Finset α) {f : α → Matrix ι ι ℂ}
    (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha => (hf a ha).eq

lemma isHermitian_avg {Ω ι : Type*} [Fintype Ω] {f : Ω → Matrix ι ι ℂ}
    (hf : ∀ ω, (f ω).IsHermitian) :
    (Matrix.of fun i j => avg (fun ω => f ω i j)).IsHermitian := by
  have heq : (Matrix.of fun i j => avg (fun ω => f ω i j)) =
      Complex.ofReal ((Fintype.card Ω : ℝ)⁻¹) • ∑ ω : Ω, f ω := by
    ext i j; simp [avg, Matrix.sum_apply]
  rw [heq]
  exact isHermitian_ofReal_smul _ (isHermitian_sum Finset.univ fun ω _ => hf ω)

lemma unitary_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hU

lemma unitary_conjTranspose_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hU

def matConj {ι κ : Type*} (M : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j => star (M i j)

lemma matConj_conjTranspose {ι κ : Type*} (M : Matrix ι κ ℂ) :
    (matConj M)ᴴ = matConj Mᴴ := by
  ext i j; simp [matConj, Matrix.conjTranspose_apply]

lemma matConj_mul {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    matConj (A * B) = matConj A * matConj B := by
  ext i j; simp [matConj, Matrix.mul_apply, star_sum, star_mul']

lemma matConj_one {ι : Type*} [DecidableEq ι] :
    matConj (1 : Matrix ι ι ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [matConj, Matrix.one_apply, h]

lemma matConj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    matConj U ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change matConj U * (matConj U)ᴴ = 1
  rw [matConj_conjTranspose, ← matConj_mul, unitary_mul_conjTranspose hU, matConj_one]

lemma matConj_mulVec_star {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℂ) (v : κ → ℂ) :
    (matConj M).mulVec (star v) = star (M.mulVec v) := by
  ext i; simp [matConj, Matrix.mulVec, dotProduct, star_sum, star_mul']

lemma frobSq_matConj {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    frobSq (matConj M) = frobSq M := by
  unfold frobSq matConj; simp

lemma frobNorm_matConj {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    frobNorm (matConj M) = frobNorm M := by
  unfold frobNorm; rw [frobSq_matConj]

lemma matConj_sub {ι κ : Type*} (A B : Matrix ι κ ℂ) :
    matConj (A - B) = matConj A - matConj B := by
  ext i j; simp [matConj]

lemma transpose_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (Uᵀ)ᴴ * Uᵀ = 1
  have h1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  ext i j
  have h1ij := congr_fun (congr_fun h1 i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
             Matrix.one_apply] at h1ij ⊢
  have hstar : ∑ x : ι, star (U i x) * U j x = star (∑ x : ι, U i x * star (U j x)) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun x _ => by simp [mul_comm]
  rw [hstar, h1ij]
  split_ifs <;> simp

lemma entry_norm_le_one_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖U i j‖ ≤ 1 := by
  have h1 : (Uᴴ * U) j j = 1 := by rw [unitary_conjTranspose_mul hU]; simp
  have hsum : ∑ k : ι, ‖U k j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

def matUnit {r : ℕ} (k l : Fin r) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => if i = k ∧ j = l then 1 else 0

lemma frobSq_matUnit {r : ℕ} (k l : Fin r) : frobSq (matUnit k l) = 1 := by
  unfold frobSq matUnit
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [hjl]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  · intro i _ hik; exact Finset.sum_eq_zero fun j _ => by simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

lemma frobNorm_matUnit {r : ℕ} (k l : Fin r) : frobNorm (matUnit k l) = 1 := by
  unfold frobNorm; rw [frobSq_matUnit, Real.sqrt_one]

lemma matUnit_conjTranspose {r : ℕ} (k l : Fin r) : (matUnit k l)ᴴ = matUnit l k := by
  ext i j; simp [matUnit, Matrix.conjTranspose_apply, and_comm]

lemma matUnit_isHermitian_diag {r : ℕ} (l : Fin r) : (matUnit l l).IsHermitian :=
  matUnit_conjTranspose l l

def outerVec {ι : Type*} (u v : ι → ℂ) : Matrix ι ι ℂ :=
  fun a b => u a * star (v b)

lemma outerVec_conjTranspose {ι : Type*} (u v : ι → ℂ) :
    (outerVec u v)ᴴ = outerVec v u := by
  ext a b; simp [outerVec, Matrix.conjTranspose_apply, mul_comm]

lemma outerVec_mul_outerVec {ι : Type*} [Fintype ι] (u₁ v₁ u₂ v₂ : ι → ℂ) :
    outerVec u₁ v₁ * outerVec u₂ v₂ = (star v₁ ⬝ᵥ u₂) • outerVec u₁ v₂ := by
  ext a b
  simp only [Matrix.mul_apply, outerVec, Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply,
             Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma outerVec_mulVec {ι : Type*} [Fintype ι] (u v x : ι → ℂ) :
    (outerVec u v).mulVec x = (star v ⬝ᵥ x) • u := by
  ext a
  simp only [Matrix.mulVec, dotProduct, outerVec, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
             Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma outerVec_trace {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (outerVec u v).trace = star v ⬝ᵥ u := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, outerVec, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

lemma outerVec_mul_matrix_mul_outerVec {ι : Type*} [Fintype ι]
    (u₁ v₁ : ι → ℂ) (M : Matrix ι ι ℂ) (u₂ v₂ : ι → ℂ) :
    outerVec u₁ v₁ * M * outerVec u₂ v₂ = (star v₁ ⬝ᵥ M.mulVec u₂) • outerVec u₁ v₂ := by
  ext a b
  simp only [Matrix.mul_apply, outerVec, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec,
             dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma frobSq_outerVec {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    frobSq (outerVec u v) = vecSq u * vecSq v := by
  unfold frobSq vecSq outerVec
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by rw [norm_mul, norm_star, mul_pow]

def IsRank2Proj {r : ℕ} (R : Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∃ u v : Fin r → ℂ,
    star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
    R = outerVec u u + outerVec v v

lemma dotProduct_star_symm_zero {ι : Type*} [Fintype ι] {u v : ι → ℂ} (h : star u ⬝ᵥ v = 0) :
    star v ⬝ᵥ u = 0 := by
  have hst : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [← hst, h, star_zero]

lemma IsRank2Proj.isHermitian {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R) :
    R.IsHermitian := by
  rcases hR with ⟨u, v, _, _, _, rfl⟩
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add, outerVec_conjTranspose, outerVec_conjTranspose]

lemma IsRank2Proj.mul_self {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R) :
    R * R = R := by
  rcases hR with ⟨u, v, hu, hv, huv, rfl⟩
  have hvu := dotProduct_star_symm_zero huv
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      outerVec_mul_outerVec, outerVec_mul_outerVec, outerVec_mul_outerVec, outerVec_mul_outerVec,
      hu, hv, huv, hvu]
  simp

lemma IsRank2Proj.trace {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R) :
    R.trace = 2 := by
  rcases hR with ⟨u, v, hu, hv, _, rfl⟩
  rw [Matrix.trace_add, outerVec_trace, outerVec_trace, hu, hv]
  norm_num

lemma IsRank2Proj.opNorm_le_one {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R) :
    opNorm R ≤ 1 := by
  rw [opNorm_le_iff R (by norm_num)]
  intro x
  rw [one_mul]
  have hsq : vecSq (R.mulVec x) ≤ vecSq x := by
    have hid : vecSq x = vecSq (R.mulVec x) + vecSq (((1 : Matrix (Fin r) (Fin r) ℂ) - R).mulVec x) := by
      rw [vecSq_eq_dotProduct, vecSq_eq_dotProduct, vecSq_eq_dotProduct]
      have h1 : star (R.mulVec x) ⬝ᵥ R.mulVec x = star x ⬝ᵥ R.mulVec x := by
        rw [Matrix.star_mulVec, hR.isHermitian.eq, ← Matrix.dotProduct_mulVec,
            Matrix.mulVec_mulVec, hR.mul_self]
      have h2 : star (((1 : Matrix (Fin r) (Fin r) ℂ) - R).mulVec x) ⬝ᵥ
            ((1 : Matrix (Fin r) (Fin r) ℂ) - R).mulVec x =
          star x ⬝ᵥ x - star x ⬝ᵥ R.mulVec x := by
        have hherm : ((1 : Matrix (Fin r) (Fin r) ℂ) - R)ᴴ = 1 - R := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hR.isHermitian.eq]
        have hidem : ((1 : Matrix (Fin r) (Fin r) ℂ) - R) * (1 - R) = 1 - R := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.one_mul, hR.mul_self]; abel
        rw [Matrix.star_mulVec, hherm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hidem,
            Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      rw [h1, h2, Complex.sub_re]; ring
    linarith [vecSq_nonneg (((1 : Matrix (Fin r) (Fin r) ℂ) - R).mulVec x)]
  exact Real.sqrt_le_sqrt hsq

noncomputable def tracelessComp {r : ℕ} (R M : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  R * M * R - (Complex.ofReal ((2 : ℝ)⁻¹) * (R * M * R).trace) • R

lemma tracelessComp_add {r : ℕ} (R A B : Matrix (Fin r) (Fin r) ℂ) :
    tracelessComp R (A + B) = tracelessComp R A + tracelessComp R B := by
  unfold tracelessComp
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, mul_add, add_smul]
  abel

lemma tracelessComp_smul {r : ℕ} (R : Matrix (Fin r) (Fin r) ℂ) (c : ℂ)
    (A : Matrix (Fin r) (Fin r) ℂ) :
    tracelessComp R (c • A) = c • tracelessComp R A := by
  unfold tracelessComp
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
  congr 2; ring

lemma tracelessComp_isHermitian {r : ℕ} {R M : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRank2Proj R) (hM : M.IsHermitian) :
    (tracelessComp R M).IsHermitian := by
  unfold tracelessComp Matrix.IsHermitian
  have hRMR : (R * M * R).IsHermitian := by
    have h := isHermitian_conj_left hM R
    rwa [hR.isHermitian.eq] at h
  have htr_real : star (R * M * R).trace = (R * M * R).trace := by
    rw [← Matrix.trace_conjTranspose, hRMR.eq]
  rw [Matrix.conjTranspose_sub, hRMR.eq, Matrix.conjTranspose_smul, hR.isHermitian.eq,
      star_mul', htr_real, Complex.star_def, Complex.conj_ofReal, mul_comm]

lemma tracelessComp_trace {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    (tracelessComp R M).trace = 0 := by
  unfold tracelessComp
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hR.trace]
  have h2 : Complex.ofReal ((2 : ℝ)⁻¹) * (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = Complex.ofReal 2 by norm_num, ← Complex.ofReal_mul]
    norm_num
  calc (R * M * R).trace - Complex.ofReal ((2 : ℝ)⁻¹) * (R * M * R).trace * 2
      = (R * M * R).trace * (1 - Complex.ofReal ((2 : ℝ)⁻¹) * 2) := by ring
    _ = 0 := by rw [h2, sub_self, mul_zero]

lemma tracelessComp_mul_left {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    R * tracelessComp R M = tracelessComp R M := by
  unfold tracelessComp
  rw [Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR.mul_self]

lemma tracelessComp_mul_right {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    tracelessComp R M * R = tracelessComp R M := by
  unfold tracelessComp
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hR.mul_self]

lemma tracelessComp_idem {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    tracelessComp R (tracelessComp R M) = tracelessComp R M := by
  have h1 : R * tracelessComp R M * R = tracelessComp R M := by
    rw [tracelessComp_mul_left hR, tracelessComp_mul_right hR]
  have hdef : tracelessComp R (tracelessComp R M) =
      R * tracelessComp R M * R - (Complex.ofReal ((2 : ℝ)⁻¹) * (R * tracelessComp R M * R).trace) • R := rfl
  rw [hdef, h1, tracelessComp_trace hR, mul_zero, zero_smul, sub_zero]

lemma trace_mul_tracelessComp_eq {r : ℕ} {R B : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRank2Proj R) (hBR : R * B * R = B) (hBtr : B.trace = 0)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    (B * tracelessComp R M).trace = (B * M).trace := by
  have hBL : R * B = B := by rw [← hBR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR.mul_self]
  have hBR' : B * R = B := by rw [← hBR, Matrix.mul_assoc, hR.mul_self]
  unfold tracelessComp
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      hBR', hBtr, mul_zero, sub_zero]
  calc (B * (R * M * R)).trace
      = ((B * R) * M * R).trace := by simp only [Matrix.mul_assoc]
    _ = (R * ((B * R) * M)).trace := Matrix.trace_mul_comm _ R
    _ = ((R * B * R) * M).trace := by simp only [Matrix.mul_assoc]
    _ = (B * M).trace := by rw [hBR]

lemma trace_conjTranspose_mul_tracelessComp {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRank2Proj R) (M : Matrix (Fin r) (Fin r) ℂ) :
    (Mᴴ * tracelessComp R M).trace.re = frobSq (tracelessComp R M) := by
  have h1 : ((tracelessComp R M)ᴴ * M).trace = ((tracelessComp R M)ᴴ * tracelessComp R M).trace := by
    have hDR : R * (tracelessComp R M)ᴴ * R = (tracelessComp R M)ᴴ := by
      have h := congrArg Matrix.conjTranspose
        (show R * tracelessComp R M * R = tracelessComp R M by
          rw [tracelessComp_mul_left hR, tracelessComp_mul_right hR])
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR.isHermitian.eq,
          ← Matrix.mul_assoc] at h
      exact h
    have htr : (tracelessComp R M)ᴴ.trace = 0 := by
      rw [Matrix.trace_conjTranspose, tracelessComp_trace hR, star_zero]
    exact (trace_mul_tracelessComp_eq hR hDR htr M).symm
  have h2 : (Mᴴ * tracelessComp R M).trace.re = ((tracelessComp R M)ᴴ * M).trace.re := by
    have hconj : ((tracelessComp R M)ᴴ * M)ᴴ = Mᴴ * tracelessComp R M := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hconj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [h2, h1, ← frobSq_eq_trace]

lemma frobSq_tracelessComp_le {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRank2Proj R) (M : Matrix (Fin r) (Fin r) ℂ) :
    frobSq (tracelessComp R M) ≤ frobSq M := by
  by_cases h0 : frobNorm (tracelessComp R M) = 0
  · rw [← frobNorm_sq, h0]; simp [frobSq_nonneg]
  · have hpos : 0 < frobNorm (tracelessComp R M) :=
      lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm h0)
    have hle : (frobNorm (tracelessComp R M)) ^ 2 ≤ frobNorm M * frobNorm (tracelessComp R M) := by
      rw [frobNorm_sq, ← trace_conjTranspose_mul_tracelessComp hR M]
      exact (Complex.re_le_norm _).trans (norm_trace_conjTranspose_mul_le M (tracelessComp R M))
    have hnorm : frobNorm (tracelessComp R M) ≤ frobNorm M := by nlinarith
    rw [← frobNorm_sq, ← frobNorm_sq]
    exact pow_le_pow_left₀ (frobNorm_nonneg _) hnorm 2

lemma frobSq_tracelessComp_basis {r : ℕ} {u v : Fin r → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    let R := outerVec u u + outerVec v v
    let a := star u ⬝ᵥ M.mulVec u
    let d := star v ⬝ᵥ M.mulVec v
    let b := star u ⬝ᵥ M.mulVec v
    let c := star v ⬝ᵥ M.mulVec u
    frobSq (tracelessComp R M) = ‖a - d‖ ^ 2 / 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  intro R a d b c
  have hvu := dotProduct_star_symm_zero huv
  have hRMR : R * M * R = a • outerVec u u + b • outerVec u v + c • outerVec v u + d • outerVec v v := by
    dsimp only [R]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        outerVec_mul_matrix_mul_outerVec, outerVec_mul_matrix_mul_outerVec,
        outerVec_mul_matrix_mul_outerVec, outerVec_mul_matrix_mul_outerVec]
    abel
  have htr : (R * M * R).trace = a + d := by
    rw [hRMR, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        outerVec_trace, outerVec_trace, outerVec_trace, outerVec_trace,
        hu, hv, huv, hvu]
    simp
  have hhalf : Complex.ofReal ((2 : ℝ)⁻¹) * (a + d) = (a + d) / 2 := by
    rw [div_eq_inv_mul]; congr 1; norm_num
  have hDR : tracelessComp R M =
      ((a - d) / 2) • outerVec u u + b • outerVec u v + c • outerVec v u + ((d - a) / 2) • outerVec v v := by
    unfold tracelessComp
    rw [htr, hRMR, hhalf]
    dsimp only [R]
    rw [smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [frobSq_eq_trace, hDR]
  have hconj : (((a - d) / 2) • outerVec u u + b • outerVec u v + c • outerVec v u +
        ((d - a) / 2) • outerVec v v)ᴴ =
      star ((a - d) / 2) • outerVec u u + star b • outerVec v u + star c • outerVec u v +
        star ((d - a) / 2) • outerVec v v := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, outerVec_conjTranspose]
  rw [hconj]

  have hpair : ∀ (x₁ y₁ x₂ y₂ : Fin r → ℂ) (α β : ℂ),
      ((α • outerVec x₁ y₁) * (β • outerVec x₂ y₂)).trace =
        α * β * (star y₁ ⬝ᵥ x₂) * (star y₂ ⬝ᵥ x₁) := fun x₁ y₁ x₂ y₂ α β => by
    rw [Matrix.smul_mul, Matrix.mul_smul, outerVec_mul_outerVec,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, outerVec_trace]
    simp only [smul_eq_mul]; ring
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hpair, hu, hv, huv, hvu,
             mul_zero, mul_one, add_zero, zero_add]
  have hns : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.add_re, hns, norm_div, norm_ofNat]
  have hrev : ‖d - a‖ = ‖a - d‖ := norm_sub_rev d a
  rw [hrev]
  ring

lemma frobSq_tracelessComp_basis_herm {r : ℕ} {u v : Fin r → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) :
    let R := outerVec u u + outerVec v v
    frobSq (tracelessComp R M) =
      ((star u ⬝ᵥ M.mulVec u).re - (star v ⬝ᵥ M.mulVec v).re) ^ 2 / 2 +
        2 * ‖star u ⬝ᵥ M.mulVec v‖ ^ 2 := by
  intro R
  rw [frobSq_tracelessComp_basis hu hv huv M]
  have hherm_swap : ∀ x y : Fin r → ℂ, star (star x ⬝ᵥ M.mulVec y) = star y ⬝ᵥ M.mulVec x := fun x y => by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
               Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hMij : star (M j i) = M i j := by
      have := congr_fun (congr_fun hM.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hMij]; ring
  have hreal : ∀ x : Fin r → ℂ, (star x ⬝ᵥ M.mulVec x).im = 0 := fun x => by
    have hst := hherm_swap x x
    have him := congrArg Complex.im hst
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  have had : ‖star u ⬝ᵥ M.mulVec u - star v ⬝ᵥ M.mulVec v‖ ^ 2 =
      ((star u ⬝ᵥ M.mulVec u).re - (star v ⬝ᵥ M.mulVec v).re) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hreal u, hreal v]; ring
  have hbc : ‖star v ⬝ᵥ M.mulVec u‖ = ‖star u ⬝ᵥ M.mulVec v‖ := by
    rw [← hherm_swap u v, norm_star]
  rw [had, hbc]; ring

lemma frobNorm_tracelessComp_matUnit_diag {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ}
    (hR : IsRank2Proj R) (l : Fin r) :
    frobNorm (tracelessComp R (matUnit l l)) = (R l l).re / Real.sqrt 2 := by
  rcases hR with ⟨u, v, hu, hv, huv, rfl⟩
  have hdot : ∀ x y : Fin r → ℂ, star x ⬝ᵥ (matUnit l l).mulVec y = star (x l) * y l := fun x y => by
    simp only [dotProduct, Matrix.mulVec, matUnit, Pi.star_apply]
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [hjl]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    · intro i _ hil
      have h0 : ∑ j : Fin r, (if i = l ∧ j = l then (1 : ℂ) else 0) * y j = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hil]
      rw [h0, mul_zero]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  have hsq : frobSq (tracelessComp (outerVec u u + outerVec v v) (matUnit l l)) =
      ((outerVec u u + outerVec v v) l l).re ^ 2 / 2 := by
    rw [frobSq_tracelessComp_basis_herm hu hv huv (matUnit_isHermitian_diag l),
        hdot u u, hdot v v, hdot u v]
    have h1 : (star (u l) * u l).re = ‖u l‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : (star (v l) * v l).re = ‖v l‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h3 : ((outerVec u u + outerVec v v) l l).re = ‖u l‖ ^ 2 + ‖v l‖ ^ 2 := by
      simp only [Matrix.add_apply, outerVec, Complex.add_re]
      rw [mul_comm (u l), mul_comm (v l), h1, h2]
    rw [h1, h2, h3, norm_mul, norm_star, mul_pow]
    ring
  have hnn : 0 ≤ ((outerVec u u + outerVec v v) l l).re := by
    simp only [Matrix.add_apply, outerVec, Complex.add_re]
    have h1 : (u l * star (u l)).re = ‖u l‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : (v l * star (v l)).re = ‖v l‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1, h2]; positivity
  unfold frobNorm
  rw [hsq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnn]

def planeUnitaryA {r : ℕ} (u v : Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  1 - outerVec u u - outerVec v v + outerVec u u - outerVec v v

def planeUnitaryB {r : ℕ} (u v : Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  1 - outerVec u u - outerVec v v + outerVec u v + outerVec v u

lemma planeUnitaryA_eq {r : ℕ} (u v : Fin r → ℂ) :
    planeUnitaryA u v = 1 - (2 : ℂ) • outerVec v v := by
  ext i j; simp [planeUnitaryA]; ring

lemma planeUnitaryA_unitary {r : ℕ} {u v : Fin r → ℂ}
    (hv : star v ⬝ᵥ v = 1) :
    planeUnitaryA u v ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, planeUnitaryA_eq]
  have hh : (1 - (2 : ℂ) • outerVec v v)ᴴ = 1 - (2 : ℂ) • outerVec v v := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        outerVec_conjTranspose]
    simp
  change (1 - (2 : ℂ) • outerVec v v) * (1 - (2 : ℂ) • outerVec v v)ᴴ = 1
  rw [hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, outerVec_mul_outerVec, hv,
      one_smul, smul_smul]
  ext i j; simp; ring

lemma planeUnitaryB_unitary {r : ℕ} {u v : Fin r → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    planeUnitaryB u v ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  have hvu := dotProduct_star_symm_zero huv
  rw [Matrix.mem_unitaryGroup_iff]
  have hh : (planeUnitaryB u v)ᴴ = planeUnitaryB u v := by
    unfold planeUnitaryB
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
               outerVec_conjTranspose]
    abel
  change planeUnitaryB u v * (planeUnitaryB u v)ᴴ = 1
  rw [hh]
  unfold planeUnitaryB
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
             Matrix.one_mul, Matrix.mul_one, outerVec_mul_outerVec,
             hu, hv, huv, hvu, one_smul, zero_smul]
  abel

lemma planeUnitaryA_comm_proj {r : ℕ} {u v : Fin r → ℂ}
    (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    let R := outerVec u u + outerVec v v
    planeUnitaryA u v * R = R * planeUnitaryA u v := by
  intro R
  have hvu := dotProduct_star_symm_zero huv
  rw [planeUnitaryA_eq]
  dsimp only [R]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
             Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
             outerVec_mul_outerVec, hv, huv, hvu, one_smul, zero_smul]
  ext i j; simp; ring

lemma planeUnitaryB_comm_proj {r : ℕ} {u v : Fin r → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    let R := outerVec u u + outerVec v v
    planeUnitaryB u v * R = R * planeUnitaryB u v := by
  intro R
  have hvu := dotProduct_star_symm_zero huv
  dsimp only [R, planeUnitaryB]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
             Matrix.one_mul, Matrix.mul_one, outerVec_mul_outerVec,
             hu, hv, huv, hvu, one_smul, zero_smul]
  abel

lemma planeUnitary_commutator_sq {r : ℕ} {u v : Fin r → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    let A := planeUnitaryA u v
    let B := planeUnitaryB u v
    let R := outerVec u u + outerVec v v
    (A * B - B * A)ᴴ * (A * B - B * A) = (4 : ℂ) • R := by
  intro A B R
  have hvu := dotProduct_star_symm_zero huv
  have hdiff : A * B - B * A = (2 : ℂ) • outerVec u v - (2 : ℂ) • outerVec v u := by
    dsimp only [A, B]
    rw [planeUnitaryA_eq]
    unfold planeUnitaryB
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
               Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
               outerVec_mul_outerVec, hv, huv, hvu, one_smul, zero_smul]
    ext i j; simp; ring
  rw [hdiff, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      outerVec_conjTranspose, outerVec_conjTranspose]
  simp only [star_ofNat, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
             outerVec_mul_outerVec, hu, hv, huv, hvu, one_smul, zero_smul]
  dsimp only [R]
  ext i j; simp; ring

lemma frobNorm_unitary_comm_proj_diff {r : ℕ} {R W : Matrix (Fin r) (Fin r) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin r) ℂ) (hcomm : W * R = R * W)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (W * (R * M * R) * Wᴴ - R * M * R) ≤ 2 * frobNorm (tracelessComp R M) := by
  have hW1 : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hWRW : W * R * Wᴴ = R := by rw [hcomm, Matrix.mul_assoc, hW1, Matrix.mul_one]
  set c : ℂ := Complex.ofReal ((2 : ℝ)⁻¹) * (R * M * R).trace
  have hdecomp : R * M * R = tracelessComp R M + c • R := by
    unfold tracelessComp; dsimp only [c]; abel
  have hdiff : W * (R * M * R) * Wᴴ - R * M * R =
      W * tracelessComp R M * Wᴴ - tracelessComp R M := by
    rw [hdecomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hWRW]
    abel
  rw [hdiff]
  have hWstar : Wᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := unitary_conjTranspose_mem hW
  calc frobNorm (W * tracelessComp R M * Wᴴ - tracelessComp R M)
      ≤ frobNorm (W * tracelessComp R M * Wᴴ) + frobNorm (tracelessComp R M) :=
        frobNorm_sub_le _ _
    _ = frobNorm (tracelessComp R M) + frobNorm (tracelessComp R M) := by
        rw [frobNorm_mul_unitary _ hWstar, frobNorm_unitary_mul hW]
    _ = 2 * frobNorm (tracelessComp R M) := by ring

noncomputable def PiField {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (z : G × G) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j => avg (fun h : G => ((B.sigma h z)ᴴ * X (Tshift h z) * B.sigma h z) i j)

noncomputable def VField {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (d : G) : Matrix (Fin r) (Fin r) ℂ :=
  PiField B X (d, 0)

lemma PiField_isHermitian {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    {X : G × G → Matrix (Fin r) (Fin r) ℂ} (hX : ∀ z, (X z).IsHermitian) (z : G × G) :
    (PiField B X z).IsHermitian :=
  isHermitian_avg fun h => isHermitian_conj_right (hX (Tshift h z)) (B.sigma h z)

lemma VField_isHermitian {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    {X : G × G → Matrix (Fin r) (Fin r) ℂ} (hX : ∀ z, (X z).IsHermitian) (d : G) :
    (VField B X d).IsHermitian :=
  PiField_isHermitian B hX (d, 0)

lemma PiField_frobNorm_le {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    {X : G × G → Matrix (Fin r) (Fin r) ℂ} {C : ℝ} (hX : ∀ z, frobNorm (X z) ≤ C) (z : G × G) :
    frobNorm (PiField B X z) ≤ C := by
  calc frobNorm (PiField B X z)
      ≤ avgR (fun h : G => frobNorm ((B.sigma h z)ᴴ * X (Tshift h z) * B.sigma h z)) :=
        frobNorm_avg_le _
    _ ≤ C := avgR_le_const fun h => by
        rw [frobNorm_mul_unitary _ (B.hsigma_unitary h z),
            frobNorm_unitary_mul (unitary_conjTranspose_mem (B.hsigma_unitary h z))]
        exact hX (Tshift h z)

lemma VField_frobNorm_le {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    {X : G × G → Matrix (Fin r) (Fin r) ℂ} {C : ℝ} (hX : ∀ z, frobNorm (X z) ≤ C) (d : G) :
    frobNorm (VField B X d) ≤ C :=
  PiField_frobNorm_le B hX (d, 0)

lemma PiField_cov {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (k : G) (z : G × G) :
    PiField B X (Tshift k z) = B.sigma k z * PiField B X z * (B.sigma k z)ᴴ := by
  have hsig : ∀ h : G, B.sigma h (Tshift k z) = B.sigma (h + k) z * (B.sigma k z)ᴴ := fun h => by
    have hcoc := B.hsigma_cocycle h k z
    have hk1 : B.sigma k z * (B.sigma k z)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (B.hsigma_unitary k z)
    calc B.sigma h (Tshift k z)
        = B.sigma h (Tshift k z) * (B.sigma k z * (B.sigma k z)ᴴ) := by rw [hk1, Matrix.mul_one]
      _ = (B.sigma h (Tshift k z) * B.sigma k z) * (B.sigma k z)ᴴ := by rw [Matrix.mul_assoc]
      _ = B.sigma (h + k) z * (B.sigma k z)ᴴ := by rw [← hcoc]
  have hterm : ∀ h : G,
      (B.sigma h (Tshift k z))ᴴ * X (Tshift h (Tshift k z)) * B.sigma h (Tshift k z) =
      B.sigma k z * ((B.sigma (h + k) z)ᴴ * X (Tshift (h + k) z) * B.sigma (h + k) z) *
        (B.sigma k z)ᴴ := fun h => by
    rw [hsig h, Tshift_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have havg_mat : ∀ (M : G → Matrix (Fin r) (Fin r) ℂ) (U V : Matrix (Fin r) (Fin r) ℂ),
      Matrix.of (fun i j => avg (fun h : G => (U * M h * V) i j)) =
        U * Matrix.of (fun i j => avg (fun h : G => M h i j)) * V := fun M U V => by
    have hL : Matrix.of (fun i j => avg (fun h : G => (U * M h * V) i j)) =
        Complex.ofReal ((Fintype.card G : ℝ)⁻¹) • ∑ h : G, U * M h * V := by
      ext i j; simp [avg, Matrix.sum_apply]
    have hR : Matrix.of (fun i j => avg (fun h : G => M h i j)) =
        Complex.ofReal ((Fintype.card G : ℝ)⁻¹) • ∑ h : G, M h := by
      ext i j; simp [avg, Matrix.sum_apply]
    rw [hL, hR, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  calc PiField B X (Tshift k z)
      = Matrix.of (fun i j => avg (fun h : G =>
          (B.sigma k z * ((B.sigma (h + k) z)ᴴ * X (Tshift (h + k) z) * B.sigma (h + k) z) *
            (B.sigma k z)ᴴ) i j)) := by
        ext i j; unfold PiField; simp only [Matrix.of_apply]; congr 1; ext h; rw [hterm h]
    _ = B.sigma k z * Matrix.of (fun i j => avg (fun h : G =>
          ((B.sigma (h + k) z)ᴴ * X (Tshift (h + k) z) * B.sigma (h + k) z) i j)) *
          (B.sigma k z)ᴴ := havg_mat _ _ _
    _ = B.sigma k z * PiField B X z * (B.sigma k z)ᴴ := by
        congr 2; ext i j
        unfold PiField; simp only [Matrix.of_apply]
        exact avg_shift k (fun h => ((B.sigma h z)ᴴ * X (Tshift h z) * B.sigma h z) i j)

lemma PiField_eq_Phi_VField {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (z : G × G) :
    PiField B X z = B.Phi z * VField B X (z.1 - z.2) * (B.Phi z)ᴴ := by
  have hz : Tshift z.2 (z.1 - z.2, 0) = z := by ext <;> simp [Tshift]
  conv_lhs => rw [← hz]
  exact PiField_cov B X z.2 (z.1 - z.2, 0)

lemma VField_eq_avg_Phi {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (X : G × G → Matrix (Fin r) (Fin r) ℂ) (d : G) :
    VField B X d = Matrix.of (fun i j => avg (fun y : G =>
      ((B.Phi (d + y, y))ᴴ * X (d + y, y) * B.Phi (d + y, y)) i j)) := by
  ext i j
  unfold VField PiField BundleData.Phi Tshift
  simp only [Matrix.of_apply]
  congr 1; ext y
  have h1 : d + y - y = d := add_sub_cancel_right d y
  have h2 : (0 : G) + y = y := zero_add y
  rw [h1, h2]

lemma VField_add {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (X Y : G × G → Matrix (Fin r) (Fin r) ℂ) (d : G) :
    VField B (fun z => X z + Y z) d = VField B X d + VField B Y d := by
  ext i j
  unfold VField PiField
  simp only [Matrix.of_apply, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, avg_add]

lemma VField_smul {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (c : ℂ) (X : G × G → Matrix (Fin r) (Fin r) ℂ) (d : G) :
    VField B (fun z => c • X z) d = c • VField B X d := by
  ext i j
  unfold VField PiField
  simp only [Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, avg_mul_left]

lemma VField_sum {G α : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (s : Finset α) (X : α → G × G → Matrix (Fin r) (Fin r) ℂ) (d : G) :
    VField B (fun z => ∑ a ∈ s, X a z) d = ∑ a ∈ s, VField B (X a) d := by
  induction s using Finset.induction_on with
  | empty =>
    ext i j; simp [VField, PiField, avg]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [VField_add, ih]

lemma VField_matUnit_inactive {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (d : G) (l : Fin r) (hl : B.actDim d ≤ l.1) :
    VField B (fun _ => matUnit l l) d = matUnit l l := by
  have hfix : ∀ h : G, (B.sigma h (d, 0))ᴴ * matUnit l l * B.sigma h (d, 0) = matUnit l l := fun h => by
    ext i j
    have hact_d : B.actDim ((d, 0).1 - (d, 0).2) ≤ l.1 := by simpa using hl
    have h1 : ∀ a, B.sigma h (d, 0) l a = if l = a then 1 else 0 := fun a =>
      B.hsigma_act h (d, 0) l a (Or.inl hact_d)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit]
    have hinner : ∀ x : Fin r,
        (∑ k : Fin r, star (B.sigma h (d, 0) k i) * if k = l ∧ x = l then 1 else 0) =
          if x = l then star (B.sigma h (d, 0) l i) else 0 := fun x => by
      by_cases hx : x = l
      · rw [if_pos hx, Finset.sum_eq_single l]
        · simp [hx]
        · intro k _ hkl; simp [hkl]
        · intro h'; exact absurd (Finset.mem_univ l) h'
      · rw [if_neg hx]
        exact Finset.sum_eq_zero fun k _ => by simp [hx]
    simp_rw [hinner]
    rw [Finset.sum_eq_single l]
    · simp only [ite_true, h1 i, h1 j]
      by_cases hi : i = l <;> by_cases hj : j = l <;>
        simp [hi, hj, Ne.symm]
    · intro x _ hxl; simp [hxl]
    · intro h'; exact absurd (Finset.mem_univ l) h'
  ext i j
  unfold VField PiField
  simp_rw [hfix]
  exact avg_const _

lemma avgR_diag_eq {G : Type*} [Fintype G] [AddCommGroup G] (F : G → ℝ) :
    avgR (fun z : G × G => F (z.1 - z.2)) = avgR F := by
  let e : G × G ≃ G × G :=
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun z => (z.1 - z.2, z.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun z => by ext <;> simp }
  rw [← avgR_equiv e (fun z : G × G => F (z.1 - z.2))]
  have hcomp : (fun p : G × G => F ((e p).1 - (e p).2)) = (fun p => F p.1) := by
    ext p; simp [e]
  rw [hcomp, avgR_prod]
  by_cases hne : IsEmpty G
  · simp [avgR]
  · have : Nonempty G := not_isEmpty_iff.mp hne
    simp_rw [avgR_const]

noncomputable def hermRe {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Complex.ofReal ((2 : ℝ)⁻¹) • (H + Hᴴ)

noncomputable def hermIm {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (Complex.ofReal ((2 : ℝ)⁻¹) * (-Complex.I)) • (H - Hᴴ)

lemma hermRe_isHermitian {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : (hermRe H).IsHermitian := by
  unfold hermRe Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

lemma hermIm_isHermitian {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) : (hermIm H).IsHermitian := by
  unfold hermIm Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have hst : star (Complex.ofReal ((2 : ℝ)⁻¹) * -Complex.I) =
      -(Complex.ofReal ((2 : ℝ)⁻¹) * -Complex.I) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I]; ring
  rw [hst, neg_smul, ← smul_neg, neg_sub]

lemma hermRe_add_I_hermIm {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    hermRe H + Complex.I • hermIm H = H := by
  unfold hermRe hermIm
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I * -Complex.I = 1 := by
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  have h2 : Complex.ofReal ((2 : ℝ)⁻¹) + Complex.ofReal ((2 : ℝ)⁻¹) = 1 := by
    rw [← Complex.ofReal_add]; norm_num
  calc Complex.ofReal ((2 : ℝ)⁻¹) * (H i j + Hᴴ i j) +
        Complex.I * (Complex.ofReal ((2 : ℝ)⁻¹) * -Complex.I * (H i j - Hᴴ i j))
      = Complex.ofReal ((2 : ℝ)⁻¹) * (H i j + Hᴴ i j) +
        Complex.ofReal ((2 : ℝ)⁻¹) * (Complex.I * -Complex.I) * (H i j - Hᴴ i j) := by ring
    _ = (Complex.ofReal ((2 : ℝ)⁻¹) + Complex.ofReal ((2 : ℝ)⁻¹)) * H i j := by rw [hI]; ring
    _ = H i j := by rw [h2, one_mul]

lemma frobNorm_hermRe_le {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (hermRe H) ≤ frobNorm H := by
  unfold hermRe
  rw [frobNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h := frobNorm_add_le H Hᴴ
  rw [frobNorm_conjTranspose] at h
  linarith

lemma frobNorm_hermIm_le {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) :
    frobNorm (hermIm H) ≤ frobNorm H := by
  unfold hermIm
  rw [frobNorm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      norm_neg, Complex.norm_I, mul_one]
  have h := frobNorm_sub_le H Hᴴ
  rw [frobNorm_conjTranspose] at h
  linarith

def TestClass {G : Type*} {r : ℕ} (K : ℕ) (X : G × G → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∃ (h : G × G → ℂ) (v w : G → ℂ) (k l : Fin r) (isIm : Bool),
    (∀ z, ‖h z‖ ≤ 1) ∧ IsStep (K ^ 3) h ∧
    (∀ a, ‖v a‖ ≤ 1) ∧ (∀ b, ‖w b‖ ≤ 1) ∧
    X = fun z =>
      let H := (h z * v z.1 * w z.2) • matUnit k l
      if isIm then hermIm H else hermRe H

lemma TestClass.isHermitian {G : Type*} {r K : ℕ} {X : G × G → Matrix (Fin r) (Fin r) ℂ}
    (hX : TestClass K X) (z : G × G) : (X z).IsHermitian := by
  rcases hX with ⟨h, v, w, k, l, isIm, _, _, _, _, rfl⟩
  dsimp only
  cases isIm
  · exact hermRe_isHermitian _
  · exact hermIm_isHermitian _

lemma TestClass.frobNorm_le_one {G : Type*} {r K : ℕ} {X : G × G → Matrix (Fin r) (Fin r) ℂ}
    (hX : TestClass K X) (z : G × G) : frobNorm (X z) ≤ 1 := by
  rcases hX with ⟨h, v, w, k, l, isIm, hh, _, hv, hw, rfl⟩
  have hH : frobNorm ((h z * v z.1 * w z.2) • matUnit k l) ≤ 1 := by
    rw [frobNorm_smul, frobNorm_matUnit, mul_one, norm_mul, norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (hh z) (norm_nonneg _) (hv z.1)) (norm_nonneg _) (hw z.2)
  dsimp only
  cases isIm
  · exact (frobNorm_hermRe_le _).trans hH
  · exact (frobNorm_hermIm_le _).trans hH

lemma matUnit_diag_mem_testClass {G : Type*} {r K : ℕ} (hK : 1 ≤ K) (l : Fin r) :
    TestClass K (fun _ : G × G => matUnit l l) := by
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K hK
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, l, l, false,
          fun _ => by simp, isStep_mono hK3 (isStep_const (1 : ℂ)),
          fun _ => by simp, fun _ => by simp, ?_⟩
  ext z i j
  simp only [mul_one, one_smul, Bool.false_eq_true, ite_false, hermRe,
             matUnit_conjTranspose, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have h2 : Complex.ofReal ((2 : ℝ)⁻¹) * (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = Complex.ofReal 2 by norm_num, ← Complex.ofReal_mul]; norm_num
  calc matUnit l l i j = 1 * matUnit l l i j := (one_mul _).symm
    _ = (Complex.ofReal ((2 : ℝ)⁻¹) * 2) * matUnit l l i j := by rw [h2]
    _ = Complex.ofReal ((2 : ℝ)⁻¹) * (matUnit l l i j + matUnit l l i j) := by ring

lemma zero_mem_testClass {G : Type*} {r K : ℕ} (hr : 0 < r) (hK : 1 ≤ K) :
    TestClass K (fun _ : G × G => (0 : Matrix (Fin r) (Fin r) ℂ)) := by
  have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow 3 K hK
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ⟨0, hr⟩, ⟨0, hr⟩, false,
          fun _ => by simp, isStep_mono hK3 (isStep_const (0 : ℂ)),
          fun _ => by simp, fun _ => by simp, ?_⟩
  ext z i j; simp [hermRe]

noncomputable def testOp {r : ℕ} (k l : Fin r) (isIm : Bool) (c : ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  if isIm then hermIm (c • matUnit k l) else hermRe (c • matUnit k l)

lemma testOp_isHermitian {r : ℕ} (k l : Fin r) (isIm : Bool) (c : ℂ) :
    (testOp k l isIm c).IsHermitian := by
  unfold testOp
  cases isIm
  · exact hermRe_isHermitian _
  · exact hermIm_isHermitian _

lemma testOp_sub {r : ℕ} (k l : Fin r) (isIm : Bool) (c₁ c₂ : ℂ) :
    testOp k l isIm c₁ - testOp k l isIm c₂ = testOp k l isIm (c₁ - c₂) := by
  unfold testOp
  cases isIm
  · simp only [Bool.false_eq_true, ite_false, hermRe, sub_smul, Matrix.conjTranspose_sub]
    ext i j; simp; ring
  · simp only [ite_true, hermIm, sub_smul, Matrix.conjTranspose_sub]
    ext i j; simp; ring

lemma testOp_frobNorm_le {r : ℕ} (k l : Fin r) (isIm : Bool) (c : ℂ) :
    frobNorm (testOp k l isIm c) ≤ ‖c‖ := by
  have hH : frobNorm (c • matUnit k l) = ‖c‖ := by rw [frobNorm_smul, frobNorm_matUnit, mul_one]
  unfold testOp
  cases isIm
  · simpa [hH] using frobNorm_hermRe_le (c • matUnit k l)
  · simpa [hH] using frobNorm_hermIm_le (c • matUnit k l)

private lemma isStep_mul_comp {G α : Type*} {L₁ L₂ : ℕ}
    {h : G × G → ℂ} {v w : G → ℂ} (op : ℂ → α)
    (hh : IsStep L₁ h) (hvw : IsStep L₂ (fun z : G × G => v z.1 * w z.2)) :
    IsStep (L₁ * L₂) (fun z : G × G => op (h z * (v z.1 * w z.2))) :=
  isStep_comp (fun p : ℂ × ℂ => op (p.1 * p.2)) (isStep_pair hh hvw)

lemma testClass_approx_step {G : Type*} {r K : ℕ} {X : G × G → Matrix (Fin r) (Fin r) ℂ}
    (hX : TestClass K X) {e : ℝ} (he : 0 < e) :
    let Lnet : ℕ := (Nat.ceil (16 / e) + 1) ^ 2
    ∃ X' : G × G → Matrix (Fin r) (Fin r) ℂ,
      (∀ z, (X' z).IsHermitian) ∧
      (∀ z, frobNorm (X' z) ≤ 1) ∧
      IsStep (K ^ 3 * Lnet) X' ∧
      (∀ z, frobNorm (X z - X' z) ≤ e) := by
  intro Lnet
  rcases hX with ⟨h, v, w, k, l, isIm, hh_bd, hh_step, hv_bd, hw_bd, rfl⟩
  obtain ⟨M, round, rep, _, hM_le, hrep_bd, hround_err⟩ := unit_disk_net (η := e / 2) (by linarith)
  have hM_le' : M ≤ Lnet := by
    have : (8 : ℝ) / (e / 2) = 16 / e := by ring
    rwa [this] at hM_le
  let v' : G → ℂ := fun a => rep (round (v a))
  let w' : G → ℂ := fun b => rep (round (w b))
  let X' : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => testOp k l isIm (h z * (v' z.1 * w' z.2))
  refine ⟨X', fun z => testOp_isHermitian k l isIm _, ?_, ?_, ?_⟩
  · intro z
    refine (testOp_frobNorm_le k l isIm _).trans ?_
    rw [norm_mul, norm_mul]
    exact mul_le_one₀ (hh_bd z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_one₀ (hrep_bd _) (norm_nonneg _) (hrep_bd _))
  · have hvw_step : IsStep Lnet (fun z : G × G => v' z.1 * w' z.2) :=
      isStep_mono hM_le' ⟨fun a => round (v a), fun b => round (w b),
        fun i j => rep i * rep j, fun a b => rfl⟩
    exact isStep_mul_comp (testOp k l isIm) hh_step hvw_step
  · intro z
    change frobNorm (testOp k l isIm (h z * v z.1 * w z.2) -
      testOp k l isIm (h z * (v' z.1 * w' z.2))) ≤ e
    rw [testOp_sub]
    refine (testOp_frobNorm_le k l isIm _).trans ?_
    have hsplit : h z * v z.1 * w z.2 - h z * (v' z.1 * w' z.2) =
        h z * ((v z.1 - v' z.1) * w z.2 + v' z.1 * (w z.2 - w' z.2)) := by ring
    rw [hsplit, norm_mul]
    have hinner : ‖(v z.1 - v' z.1) * w z.2 + v' z.1 * (w z.2 - w' z.2)‖ ≤ e := by
      calc ‖(v z.1 - v' z.1) * w z.2 + v' z.1 * (w z.2 - w' z.2)‖
          ≤ ‖(v z.1 - v' z.1) * w z.2‖ + ‖v' z.1 * (w z.2 - w' z.2)‖ := norm_add_le _ _
        _ = ‖v z.1 - v' z.1‖ * ‖w z.2‖ + ‖v' z.1‖ * ‖w z.2 - w' z.2‖ := by simp only [norm_mul]
        _ ≤ (e / 2) * 1 + 1 * (e / 2) := by
            have h1 := mul_le_mul (hround_err (v z.1) (hv_bd z.1)) (hw_bd z.2) (norm_nonneg _) (by linarith)
            have h2 := mul_le_mul (hrep_bd (round (v z.1))) (hround_err (w z.2) (hw_bd z.2))
              (norm_nonneg _) (by norm_num)
            linarith
        _ = e := by ring
    calc ‖h z‖ * ‖(v z.1 - v' z.1) * w z.2 + v' z.1 * (w z.2 - w' z.2)‖
        ≤ 1 * e := mul_le_mul (hh_bd z) hinner (norm_nonneg _) (by norm_num)
      _ = e := one_mul e

abbrev Idx4 (r : ℕ) := (Fin r × Fin r) × (Fin r × Fin r)
abbrev Idx3 (r : ℕ) := Fin r × (Fin r × Fin r)

def z00 {G : Type*} (w : (G × G) × (G × G)) : G × G := (w.1.1, w.2.1)
def z01 {G : Type*} (w : (G × G) × (G × G)) : G × G := (w.1.1, w.2.2)
def z10 {G : Type*} (w : (G × G) × (G × G)) : G × G := (w.1.2, w.2.1)
def z11 {G : Type*} (w : (G × G) × (G × G)) : G × G := (w.1.2, w.2.2)

def d00 {G : Type*} [AddCommGroup G] (w : (G × G) × (G × G)) : G := w.1.1 - w.2.1
def d01 {G : Type*} [AddCommGroup G] (w : (G × G) × (G × G)) : G := w.1.1 - w.2.2
def d10 {G : Type*} [AddCommGroup G] (w : (G × G) × (G × G)) : G := w.1.2 - w.2.1
def d11 {G : Type*} [AddCommGroup G] (w : (G × G) × (G × G)) : G := w.1.2 - w.2.2

def tensor4 {r : ℕ} (v00 v01 v10 v11 : Fin r → ℂ) : Idx4 r → ℂ :=
  fun k => v00 k.1.1 * v01 k.1.2 * v10 k.2.1 * v11 k.2.2

def tensor4Mat {r : ℕ} (M00 M01 M10 M11 : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Idx4 r) (Idx4 r) ℂ :=
  fun k l => M00 k.1.1 l.1.1 * M01 k.1.2 l.1.2 * M10 k.2.1 l.2.1 * M11 k.2.2 l.2.2

def tensor3Mat {r : ℕ} (M0 M1 M2 : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Idx3 r) (Idx3 r) ℂ :=
  fun p q => M0 p.1 q.1 * M1 p.2.1 q.2.1 * M2 p.2.2 q.2.2

lemma vecSq_tensor4 {r : ℕ} (v00 v01 v10 v11 : Fin r → ℂ) :
    vecSq (tensor4 v00 v01 v10 v11) = vecSq v00 * vecSq v01 * vecSq v10 * vecSq v11 := by
  unfold vecSq tensor4
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, norm_mul, mul_pow]
  calc ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
          ‖v00 a‖ ^ 2 * ‖v01 b‖ ^ 2 * ‖v10 c‖ ^ 2 * ‖v11 d‖ ^ 2
      = ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
          (‖v00 a‖ ^ 2 * ‖v01 b‖ ^ 2 * ‖v10 c‖ ^ 2) * ∑ d : Fin r, ‖v11 d‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => (Finset.mul_sum ..).symm
    _ = (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
          ‖v00 a‖ ^ 2 * ‖v01 b‖ ^ 2 * ‖v10 c‖ ^ 2) * ∑ d : Fin r, ‖v11 d‖ ^ 2 := by
        simp_rw [← Finset.sum_mul]
    _ = ((∑ a : Fin r, ∑ b : Fin r, ‖v00 a‖ ^ 2 * ‖v01 b‖ ^ 2) * ∑ c : Fin r, ‖v10 c‖ ^ 2) *
          ∑ d : Fin r, ‖v11 d‖ ^ 2 := by
        congr 1
        calc ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ‖v00 a‖ ^ 2 * ‖v01 b‖ ^ 2 * ‖v10 c‖ ^ 2
            = ∑ a : Fin r, ∑ b : Fin r, (‖v00 a‖ ^ 2 * ‖v01 b‖ ^ 2) * ∑ c : Fin r, ‖v10 c‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
          _ = _ := by simp_rw [← Finset.sum_mul]
    _ = ((∑ a : Fin r, ‖v00 a‖ ^ 2) * (∑ b : Fin r, ‖v01 b‖ ^ 2)) *
          (∑ c : Fin r, ‖v10 c‖ ^ 2) * ∑ d : Fin r, ‖v11 d‖ ^ 2 := by
        congr 2
        calc ∑ a : Fin r, ∑ b : Fin r, ‖v00 a‖ ^ 2 * ‖v01 b‖ ^ 2
            = ∑ a : Fin r, ‖v00 a‖ ^ 2 * ∑ b : Fin r, ‖v01 b‖ ^ 2 :=
              Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
          _ = _ := (Finset.sum_mul ..).symm

lemma vecNorm_tensor4 {r : ℕ} (v00 v01 v10 v11 : Fin r → ℂ) :
    vecNorm (tensor4 v00 v01 v10 v11) =
      vecNorm v00 * vecNorm v01 * vecNorm v10 * vecNorm v11 := by
  unfold vecNorm
  rw [vecSq_tensor4,
      Real.sqrt_mul (mul_nonneg (mul_nonneg (vecSq_nonneg _) (vecSq_nonneg _)) (vecSq_nonneg _)),
      Real.sqrt_mul (mul_nonneg (vecSq_nonneg _) (vecSq_nonneg _)),
      Real.sqrt_mul (vecSq_nonneg _)]

lemma vecNorm_tensor4_sub_le {r : ℕ} (u0 u1 u2 u3 v0 v1 v2 v3 : Fin r → ℂ)
    (hu0 : vecNorm u0 ≤ 1) (hu1 : vecNorm u1 ≤ 1) (hu2 : vecNorm u2 ≤ 1) (hu3 : vecNorm u3 ≤ 1)
    (hv0 : vecNorm v0 ≤ 1) (hv1 : vecNorm v1 ≤ 1) (hv2 : vecNorm v2 ≤ 1) (hv3 : vecNorm v3 ≤ 1) :
    vecNorm (tensor4 u0 u1 u2 u3 - tensor4 v0 v1 v2 v3) ≤
      vecNorm (u0 - v0) + vecNorm (u1 - v1) + vecNorm (u2 - v2) + vecNorm (u3 - v3) := by
  have hsplit : tensor4 u0 u1 u2 u3 - tensor4 v0 v1 v2 v3 =
      tensor4 (u0 - v0) u1 u2 u3 + tensor4 v0 (u1 - v1) u2 u3 +
      tensor4 v0 v1 (u2 - v2) u3 + tensor4 v0 v1 v2 (u3 - v3) := by
    ext k; simp only [Pi.sub_apply, Pi.add_apply, tensor4]; ring
  rw [hsplit]
  have h1 : vecNorm (tensor4 (u0 - v0) u1 u2 u3) ≤ vecNorm (u0 - v0) := by
    rw [vecNorm_tensor4]
    have hprod : vecNorm u1 * vecNorm u2 * vecNorm u3 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ hu1 (vecNorm_nonneg _) hu2) (vecNorm_nonneg _) hu3
    nlinarith [vecNorm_nonneg (u0 - v0), vecNorm_nonneg u1, vecNorm_nonneg u2, vecNorm_nonneg u3]
  have h2 : vecNorm (tensor4 v0 (u1 - v1) u2 u3) ≤ vecNorm (u1 - v1) := by
    rw [vecNorm_tensor4]
    have hprod : vecNorm v0 * vecNorm u2 * vecNorm u3 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ hv0 (vecNorm_nonneg _) hu2) (vecNorm_nonneg _) hu3
    nlinarith [vecNorm_nonneg (u1 - v1), vecNorm_nonneg v0, vecNorm_nonneg u2, vecNorm_nonneg u3]
  have h3 : vecNorm (tensor4 v0 v1 (u2 - v2) u3) ≤ vecNorm (u2 - v2) := by
    rw [vecNorm_tensor4]
    have hprod : vecNorm v0 * vecNorm v1 * vecNorm u3 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ hv0 (vecNorm_nonneg _) hv1) (vecNorm_nonneg _) hu3
    nlinarith [vecNorm_nonneg (u2 - v2), vecNorm_nonneg v0, vecNorm_nonneg v1, vecNorm_nonneg u3]
  have h4 : vecNorm (tensor4 v0 v1 v2 (u3 - v3)) ≤ vecNorm (u3 - v3) := by
    rw [vecNorm_tensor4]
    have hprod : vecNorm v0 * vecNorm v1 * vecNorm v2 ≤ 1 :=
      mul_le_one₀ (mul_le_one₀ hv0 (vecNorm_nonneg _) hv1) (vecNorm_nonneg _) hv2
    nlinarith [vecNorm_nonneg (u3 - v3), vecNorm_nonneg v0, vecNorm_nonneg v1, vecNorm_nonneg v2]
  have ht1 := vecNorm_add_le
    (tensor4 (u0 - v0) u1 u2 u3 + tensor4 v0 (u1 - v1) u2 u3 + tensor4 v0 v1 (u2 - v2) u3)
    (tensor4 v0 v1 v2 (u3 - v3))
  have ht2 := vecNorm_add_le
    (tensor4 (u0 - v0) u1 u2 u3 + tensor4 v0 (u1 - v1) u2 u3)
    (tensor4 v0 v1 (u2 - v2) u3)
  have ht3 := vecNorm_add_le
    (tensor4 (u0 - v0) u1 u2 u3)
    (tensor4 v0 (u1 - v1) u2 u3)
  have _ := hu0; have _ := hv3
  linarith

lemma sum_prod_mul_three {ι : Type*} [Fintype ι] (f0 f1 f2 : ι → ℂ) :
    (∑ k0 : ι, ∑ k1 : ι, ∑ k2 : ι, f0 k0 * f1 k1 * f2 k2) =
      (∑ k0 : ι, f0 k0) * (∑ k1 : ι, f1 k1) * (∑ k2 : ι, f2 k2) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma sum_prod_mul_four {ι : Type*} [Fintype ι] (f0 f1 f2 f3 : ι → ℂ) :
    (∑ k0 : ι, ∑ k1 : ι, ∑ k2 : ι, ∑ k3 : ι, f0 k0 * f1 k1 * f2 k2 * f3 k3) =
      (∑ k0 : ι, f0 k0) * (∑ k1 : ι, f1 k1) * (∑ k2 : ι, f2 k2) * (∑ k3 : ι, f3 k3) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  exact sum_prod_mul_three f0 f1 f2

lemma tensor4Mat_mul {r : ℕ} (A0 A1 A2 A3 B0 B1 B2 B3 : Matrix (Fin r) (Fin r) ℂ) :
    tensor4Mat A0 A1 A2 A3 * tensor4Mat B0 B1 B2 B3 =
      tensor4Mat (A0 * B0) (A1 * B1) (A2 * B2) (A3 * B3) := by
  ext ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  simp only [Matrix.mul_apply, tensor4Mat]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hre : ∀ k0 k1 k2 k3 : Fin r,
      A0 a0 k0 * A1 a1 k1 * A2 a2 k2 * A3 a3 k3 *
        (B0 k0 b0 * B1 k1 b1 * B2 k2 b2 * B3 k3 b3) =
      (A0 a0 k0 * B0 k0 b0) * (A1 a1 k1 * B1 k1 b1) *
        (A2 a2 k2 * B2 k2 b2) * (A3 a3 k3 * B3 k3 b3) := fun _ _ _ _ => by ring
  simp_rw [hre]
  exact sum_prod_mul_four (fun k0 => A0 a0 k0 * B0 k0 b0) (fun k1 => A1 a1 k1 * B1 k1 b1)
    (fun k2 => A2 a2 k2 * B2 k2 b2) (fun k3 => A3 a3 k3 * B3 k3 b3)

lemma tensor4Mat_conjTranspose {r : ℕ} (M0 M1 M2 M3 : Matrix (Fin r) (Fin r) ℂ) :
    (tensor4Mat M0 M1 M2 M3)ᴴ = tensor4Mat M0ᴴ M1ᴴ M2ᴴ M3ᴴ := by
  ext k l; simp [tensor4Mat, Matrix.conjTranspose_apply, star_mul']

lemma tensor4Mat_one {r : ℕ} :
    tensor4Mat (1 : Matrix (Fin r) (Fin r) ℂ) 1 1 1 = 1 := by
  ext ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  simp only [tensor4Mat, Matrix.one_apply, Prod.mk.injEq]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;>
    by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;> simp [h0, h1, h2, h3]

lemma tensor4Mat_unitary {r : ℕ} {M0 M1 M2 M3 : Matrix (Fin r) (Fin r) ℂ}
    (h0 : M0 ∈ Matrix.unitaryGroup (Fin r) ℂ) (h1 : M1 ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (h2 : M2 ∈ Matrix.unitaryGroup (Fin r) ℂ) (h3 : M3 ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    tensor4Mat M0 M1 M2 M3 ∈ Matrix.unitaryGroup (Idx4 r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change tensor4Mat M0 M1 M2 M3 * (tensor4Mat M0 M1 M2 M3)ᴴ = 1
  rw [tensor4Mat_conjTranspose, tensor4Mat_mul,
      unitary_mul_conjTranspose h0, unitary_mul_conjTranspose h1,
      unitary_mul_conjTranspose h2, unitary_mul_conjTranspose h3, tensor4Mat_one]

lemma tensor4Mat_mulVec_tensor4 {r : ℕ} (M0 M1 M2 M3 : Matrix (Fin r) (Fin r) ℂ)
    (v0 v1 v2 v3 : Fin r → ℂ) :
    (tensor4Mat M0 M1 M2 M3).mulVec (tensor4 v0 v1 v2 v3) =
      tensor4 (M0.mulVec v0) (M1.mulVec v1) (M2.mulVec v2) (M3.mulVec v3) := by
  ext ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  simp only [Matrix.mulVec, dotProduct, tensor4Mat, tensor4]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hre : ∀ k0 k1 k2 k3 : Fin r,
      M0 a0 k0 * M1 a1 k1 * M2 a2 k2 * M3 a3 k3 * (v0 k0 * v1 k1 * v2 k2 * v3 k3) =
      (M0 a0 k0 * v0 k0) * (M1 a1 k1 * v1 k1) * (M2 a2 k2 * v2 k2) * (M3 a3 k3 * v3 k3) :=
    fun _ _ _ _ => by ring
  simp_rw [hre]
  exact sum_prod_mul_four (fun k0 => M0 a0 k0 * v0 k0) (fun k1 => M1 a1 k1 * v1 k1)
    (fun k2 => M2 a2 k2 * v2 k2) (fun k3 => M3 a3 k3 * v3 k3)

lemma star_tensor4_dotProduct {r : ℕ} (u0 u1 u2 u3 v0 v1 v2 v3 : Fin r → ℂ) :
    star (tensor4 u0 u1 u2 u3) ⬝ᵥ tensor4 v0 v1 v2 v3 =
      (star u0 ⬝ᵥ v0) * (star u1 ⬝ᵥ v1) * (star u2 ⬝ᵥ v2) * (star u3 ⬝ᵥ v3) := by
  simp only [dotProduct, Pi.star_apply, tensor4, star_mul']
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  trans ∑ k0 : Fin r, ∑ k1 : Fin r, ∑ k2 : Fin r, ∑ k3 : Fin r,
      (star (u0 k0) * v0 k0) * (star (u1 k1) * v1 k1) *
        (star (u2 k2) * v2 k2) * (star (u3 k3) * v3 k3)
  · refine Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k1 _ =>
      Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun k3 _ => by ring
  · exact sum_prod_mul_four (fun k0 => star (u0 k0) * v0 k0) (fun k1 => star (u1 k1) * v1 k1)
      (fun k2 => star (u2 k2) * v2 k2) (fun k3 => star (u3 k3) * v3 k3)

lemma tensor3Mat_mul {r : ℕ} (A0 A1 A2 B0 B1 B2 : Matrix (Fin r) (Fin r) ℂ) :
    tensor3Mat A0 A1 A2 * tensor3Mat B0 B1 B2 =
      tensor3Mat (A0 * B0) (A1 * B1) (A2 * B2) := by
  ext ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
  simp only [Matrix.mul_apply, tensor3Mat]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hre : ∀ k0 k1 k2 : Fin r,
      A0 a0 k0 * A1 a1 k1 * A2 a2 k2 * (B0 k0 b0 * B1 k1 b1 * B2 k2 b2) =
      (A0 a0 k0 * B0 k0 b0) * (A1 a1 k1 * B1 k1 b1) * (A2 a2 k2 * B2 k2 b2) := fun _ _ _ => by ring
  simp_rw [hre]
  exact sum_prod_mul_three (fun k0 => A0 a0 k0 * B0 k0 b0) (fun k1 => A1 a1 k1 * B1 k1 b1)
    (fun k2 => A2 a2 k2 * B2 k2 b2)

lemma tensor3Mat_conjTranspose {r : ℕ} (M0 M1 M2 : Matrix (Fin r) (Fin r) ℂ) :
    (tensor3Mat M0 M1 M2)ᴴ = tensor3Mat M0ᴴ M1ᴴ M2ᴴ := by
  ext p q; simp [tensor3Mat, Matrix.conjTranspose_apply, star_mul']

lemma tensor3Mat_one {r : ℕ} :
    tensor3Mat (1 : Matrix (Fin r) (Fin r) ℂ) 1 1 = 1 := by
  ext ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
  simp only [tensor3Mat, Matrix.one_apply, Prod.mk.injEq]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> simp [h0, h1, h2]

lemma tensor3Mat_unitary {r : ℕ} {M0 M1 M2 : Matrix (Fin r) (Fin r) ℂ}
    (h0 : M0 ∈ Matrix.unitaryGroup (Fin r) ℂ) (h1 : M1 ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (h2 : M2 ∈ Matrix.unitaryGroup (Fin r) ℂ) :
    tensor3Mat M0 M1 M2 ∈ Matrix.unitaryGroup (Idx3 r) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change tensor3Mat M0 M1 M2 * (tensor3Mat M0 M1 M2)ᴴ = 1
  rw [tensor3Mat_conjTranspose, tensor3Mat_mul,
      unitary_mul_conjTranspose h0, unitary_mul_conjTranspose h1,
      unitary_mul_conjTranspose h2, tensor3Mat_one]

def lNorm {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (z : G × G) : Fin r → ℂ :=
  Complex.ofReal B.lam • B.l z

def lNormApprox {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (z : G × G) : Fin r → ℂ :=
  Complex.ofReal B.lam • B.lApprox z

lemma lNorm_vecNorm_le_one {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (hδ : 0 < δ) (B : BundleData f δ r ζ) (z : G × G) :
    vecNorm (lNorm B z) ≤ 1 := by
  have hlam : 0 < B.lam := lt_of_lt_of_le (by linarith) B.hlam_lo
  unfold lNorm
  rw [vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  calc B.lam * vecNorm (B.l z) ≤ B.lam * B.lam⁻¹ := mul_le_mul_of_nonneg_left (B.hl_bd z) hlam.le
    _ = 1 := mul_inv_cancel₀ hlam.ne'

lemma lNormApprox_vecNorm_le_one {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (hδ : 0 < δ) (B : BundleData f δ r ζ) (z : G × G) :
    vecNorm (lNormApprox B z) ≤ 1 := by
  have hlam : 0 < B.lam := lt_of_lt_of_le (by linarith) B.hlam_lo
  unfold lNormApprox
  rw [vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  calc B.lam * vecNorm (B.lApprox z) ≤ B.lam * B.lam⁻¹ :=
        mul_le_mul_of_nonneg_left (B.hlApprox_bd z) hlam.le
    _ = 1 := mul_inv_cancel₀ hlam.ne'

lemma lNorm_approx_err {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (B : BundleData f δ r ζ) :
    Real.sqrt (avgR (fun z => vecSq (lNorm B z - lNormApprox B z))) ≤ ζ := by
  have hlam_pos : 0 < B.lam := lt_of_lt_of_le (by linarith) B.hlam_lo
  have hlam_le1 : B.lam ≤ 1 := by linarith [B.hlam_hi]
  have hpt : ∀ z, vecSq (lNorm B z - lNormApprox B z) = B.lam ^ 2 * vecSq (B.l z - B.lApprox z) := fun z => by
    unfold lNorm lNormApprox
    rw [← smul_sub, vecSq_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  simp_rw [hpt]
  rw [avgR_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_pos.le]
  calc B.lam * Real.sqrt (avgR (fun z => vecSq (B.l z - B.lApprox z)))
      ≤ 1 * ζ := mul_le_mul hlam_le1 B.hlApprox_err (Real.sqrt_nonneg _) (by norm_num)
    _ = ζ := one_mul ζ

def Ccol {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : Idx4 r → ℂ :=
  tensor4 (star (lNorm B (z00 w))) (lNorm B (z01 w)) (lNorm B (z10 w)) (star (lNorm B (z11 w)))

def Gw {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : Matrix (Idx4 r) (Idx4 r) ℂ :=
  tensor4Mat (B.Phi (z00 w)) (matConj (B.Phi (z01 w))) (matConj (B.Phi (z10 w))) (B.Phi (z11 w))

def Sig4 {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (h : G) (w : (G × G) × (G × G)) : Matrix (Idx4 r) (Idx4 r) ℂ :=
  tensor4Mat (B.sigma h (z00 w)) (matConj (B.sigma h (z01 w)))
    (matConj (B.sigma h (z10 w))) (B.sigma h (z11 w))

lemma Gw_unitary {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : Gw B w ∈ Matrix.unitaryGroup (Idx4 r) ℂ :=
  tensor4Mat_unitary (B.Phi_unitary _) (matConj_unitary (B.Phi_unitary _))
    (matConj_unitary (B.Phi_unitary _)) (B.Phi_unitary _)

lemma Gw_rectShift {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (h : G) (w : (G × G) × (G × G)) :
    Gw B (rectShift h w) = Sig4 B h w * Gw B w := by
  unfold Gw Sig4
  rw [tensor4Mat_mul]
  have h00 : z00 (rectShift h w) = Tshift h (z00 w) := rfl
  have h01 : z01 (rectShift h w) = Tshift h (z01 w) := rfl
  have h10 : z10 (rectShift h w) = Tshift h (z10 w) := rfl
  have h11 : z11 (rectShift h w) = Tshift h (z11 w) := rfl
  rw [h00, h01, h10, h11, B.Phi_cov, B.Phi_cov, B.Phi_cov, B.Phi_cov,
      matConj_mul, matConj_mul]

lemma Ccol_vecNorm_le_one {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (hδ : 0 < δ) (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : vecNorm (Ccol B w) ≤ 1 := by
  unfold Ccol
  rw [vecNorm_tensor4]
  have hst : ∀ v : Fin r → ℂ, vecNorm (star v) = vecNorm v := fun v => by unfold vecNorm vecSq; simp
  rw [hst, hst]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (lNorm_vecNorm_le_one hδ B _) (vecNorm_nonneg _)
    (lNorm_vecNorm_le_one hδ B _)) (vecNorm_nonneg _) (lNorm_vecNorm_le_one hδ B _))
    (vecNorm_nonneg _) (lNorm_vecNorm_le_one hδ B _)

noncomputable def psiTens {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : Idx4 r → ℂ :=
  fun k => avg (fun h : G => ((Gw B (rectShift h w))ᴴ.mulVec (Ccol B (rectShift h w))) k)

noncomputable def Ftens {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : Idx4 r → ℂ :=
  (Gw B w).mulVec (psiTens B w)

lemma psiTens_rectShift {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (k : G) (w : (G × G) × (G × G)) :
    psiTens B (rectShift k w) = psiTens B w := by
  ext idx
  unfold psiTens
  have hshift : ∀ h : G, rectShift h (rectShift k w) = rectShift (h + k) w := fun h => by
    rcases w with ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩
    simp only [rectShift, Prod.mk.injEq]
    exact ⟨⟨by abel, by abel⟩, ⟨by abel, by abel⟩⟩
  simp_rw [hshift]
  exact avg_shift k (fun h => ((Gw B (rectShift h w))ᴴ.mulVec (Ccol B (rectShift h w))) idx)

lemma psiTens_vecNorm_le_one {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (hδ : 0 < δ) (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : vecNorm (psiTens B w) ≤ 1 := by
  calc vecNorm (psiTens B w)
      ≤ avgR (fun h : G => vecNorm ((Gw B (rectShift h w))ᴴ.mulVec (Ccol B (rectShift h w)))) :=
        vecNorm_avg_le _
    _ ≤ 1 := avgR_le_const fun h => by
        rw [vecNorm_unitary_mulVec (unitary_conjTranspose_mem (Gw_unitary B _))]
        exact Ccol_vecNorm_le_one hδ B _

lemma Ftens_vecNorm_le_one {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (hδ : 0 < δ) (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) : vecNorm (Ftens B w) ≤ 1 := by
  unfold Ftens
  rw [vecNorm_unitary_mulVec (Gw_unitary B w)]
  exact psiTens_vecNorm_le_one hδ B w

lemma Ftens_eq_avg_sigma {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (B : BundleData f δ r ζ)
    (w : (G × G) × (G × G)) :
    Ftens B w = fun idx =>
      avg (fun h : G => ((Sig4 B h w)ᴴ.mulVec (Ccol B (rectShift h w))) idx) := by
  have hmul : ∀ h : G, Gw B w * (Gw B (rectShift h w))ᴴ = (Sig4 B h w)ᴴ := fun h => by
    rw [Gw_rectShift, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
        unitary_mul_conjTranspose (Gw_unitary B w), Matrix.one_mul]
  have hlin : (Gw B w).mulVec (psiTens B w) =
      fun idx => avg (fun h : G => ((Gw B w).mulVec ((Gw B (rectShift h w))ᴴ.mulVec (Ccol B (rectShift h w)))) idx) := by
    ext idx
    have hpsi : psiTens B w = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) •
        ∑ h : G, (Gw B (rectShift h w))ᴴ.mulVec (Ccol B (rectShift h w)) := by
      ext k; simp [psiTens, avg, Finset.sum_apply]
    rw [hpsi, Matrix.mulVec_smul, Matrix.mulVec_sum]
    simp [avg, Finset.sum_apply]
  unfold Ftens
  rw [hlin]
  ext idx
  congr 1; ext h
  rw [Matrix.mulVec_mulVec, hmul h]

lemma exists_F0_approx {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (B : BundleData f δ r ζ) {L_bound : ℕ} (hL_le : B.L ≤ L_bound)
    {ε : ℝ} (hε : 0 < ε) (hζ : ζ ≤ ε / 32) :
    let q : ℕ := max 1 (Nat.ceil (16 / ε ^ 2))
    let K : ℕ := L_bound ^ (4 * q)
    ∃ (P : G → Fin K) (tbl : Fin K → Fin K → Fin K → Fin K → Idx4 r → ℂ),
      (∀ w : (G × G) × (G × G), vecNorm (tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)) ≤ 1) ∧
      Real.sqrt (avgR (fun w : (G × G) × (G × G) =>
        vecSq (Ftens B w - tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)))) ≤ ε := by
  intro q K
  have hq1 : 1 ≤ q := le_max_left _ _
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge : 16 / ε ^ 2 ≤ (q : ℝ) :=
    (Nat.le_ceil (16 / ε ^ 2)).trans (Nat.cast_le.mpr (le_max_right 1 _))

  let v00 : G → G × G → Fin r → ℂ := fun h z => (B.sigma h z)ᴴ.mulVec (star (lNorm B (Tshift h z)))
  let v01 : G → G × G → Fin r → ℂ := fun h z => (matConj (B.sigma h z))ᴴ.mulVec (lNorm B (Tshift h z))
  let v10 : G → G × G → Fin r → ℂ := fun h z => (matConj (B.sigma h z))ᴴ.mulVec (lNorm B (Tshift h z))
  let v11 : G → G × G → Fin r → ℂ := fun h z => (B.sigma h z)ᴴ.mulVec (star (lNorm B (Tshift h z)))
  let v00' : G → G × G → Fin r → ℂ := fun h z => (B.sigmaApprox h z)ᴴ.mulVec (star (lNormApprox B (Tshift h z)))
  let v01' : G → G × G → Fin r → ℂ := fun h z => (matConj (B.sigmaApprox h z))ᴴ.mulVec (lNormApprox B (Tshift h z))
  let v10' : G → G × G → Fin r → ℂ := fun h z => (matConj (B.sigmaApprox h z))ᴴ.mulVec (lNormApprox B (Tshift h z))
  let v11' : G → G × G → Fin r → ℂ := fun h z => (B.sigmaApprox h z)ᴴ.mulVec (star (lNormApprox B (Tshift h z)))
  have hst_norm : ∀ x : Fin r → ℂ, vecNorm (star x) = vecNorm x := fun x => by
    unfold vecNorm vecSq; simp
  have hv00_bd : ∀ h z, vecNorm (v00 h z) ≤ 1 := fun h z => by
    dsimp only [v00]
    rw [vecNorm_unitary_mulVec (unitary_conjTranspose_mem (B.hsigma_unitary h z)), hst_norm]
    exact lNorm_vecNorm_le_one hδ B _
  have hv01_bd : ∀ h z, vecNorm (v01 h z) ≤ 1 := fun h z => by
    dsimp only [v01]
    rw [vecNorm_unitary_mulVec (unitary_conjTranspose_mem (matConj_unitary (B.hsigma_unitary h z)))]
    exact lNorm_vecNorm_le_one hδ B _
  have hv00'_bd : ∀ h z, vecNorm (v00' h z) ≤ 1 := fun h z => by
    dsimp only [v00']
    rw [vecNorm_unitary_mulVec (unitary_conjTranspose_mem (B.hsigmaApprox_unitary h z)), hst_norm]
    exact lNormApprox_vecNorm_le_one hδ B _
  have hv01'_bd : ∀ h z, vecNorm (v01' h z) ≤ 1 := fun h z => by
    dsimp only [v01']
    rw [vecNorm_unitary_mulVec (unitary_conjTranspose_mem (matConj_unitary (B.hsigmaApprox_unitary h z)))]
    exact lNormApprox_vecNorm_le_one hδ B _

  have hdiff00 : ∀ h z, vecNorm (v00 h z - v00' h z) ≤
      frobNorm (B.sigma h z - B.sigmaApprox h z) +
        vecNorm (lNorm B (Tshift h z) - lNormApprox B (Tshift h z)) := fun h z => by
    have hsp : v00 h z - v00' h z =
        (B.sigma h z - B.sigmaApprox h z)ᴴ.mulVec (star (lNorm B (Tshift h z))) +
        (B.sigmaApprox h z)ᴴ.mulVec (star (lNorm B (Tshift h z) - lNormApprox B (Tshift h z))) := by
      dsimp only [v00, v00']
      rw [Matrix.conjTranspose_sub, Matrix.sub_mulVec, star_sub, Matrix.mulVec_sub]; abel
    rw [hsp]
    have h1 : vecNorm ((B.sigma h z - B.sigmaApprox h z)ᴴ.mulVec (star (lNorm B (Tshift h z)))) ≤
        frobNorm (B.sigma h z - B.sigmaApprox h z) := by
      calc vecNorm ((B.sigma h z - B.sigmaApprox h z)ᴴ.mulVec (star (lNorm B (Tshift h z))))
          ≤ frobNorm (B.sigma h z - B.sigmaApprox h z)ᴴ * vecNorm (star (lNorm B (Tshift h z))) :=
            vecNorm_mulVec_le_frobNorm _ _
        _ ≤ frobNorm (B.sigma h z - B.sigmaApprox h z) * 1 := by
            rw [frobNorm_conjTranspose, hst_norm]
            exact mul_le_mul_of_nonneg_left (lNorm_vecNorm_le_one hδ B _) (frobNorm_nonneg _)
        _ = frobNorm (B.sigma h z - B.sigmaApprox h z) := mul_one _
    have h2 : vecNorm ((B.sigmaApprox h z)ᴴ.mulVec (star (lNorm B (Tshift h z) - lNormApprox B (Tshift h z)))) =
        vecNorm (lNorm B (Tshift h z) - lNormApprox B (Tshift h z)) := by
      rw [vecNorm_unitary_mulVec (unitary_conjTranspose_mem (B.hsigmaApprox_unitary h z)), hst_norm]
    exact (vecNorm_add_le _ _).trans (by linarith)
  have hdiff01 : ∀ h z, vecNorm (v01 h z - v01' h z) ≤
      frobNorm (B.sigma h z - B.sigmaApprox h z) +
        vecNorm (lNorm B (Tshift h z) - lNormApprox B (Tshift h z)) := fun h z => by
    have hsp : v01 h z - v01' h z =
        (matConj (B.sigma h z - B.sigmaApprox h z))ᴴ.mulVec (lNorm B (Tshift h z)) +
        (matConj (B.sigmaApprox h z))ᴴ.mulVec (lNorm B (Tshift h z) - lNormApprox B (Tshift h z)) := by
      dsimp only [v01, v01']
      rw [matConj_sub, Matrix.conjTranspose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
    rw [hsp]
    have h1 : vecNorm ((matConj (B.sigma h z - B.sigmaApprox h z))ᴴ.mulVec (lNorm B (Tshift h z))) ≤
        frobNorm (B.sigma h z - B.sigmaApprox h z) := by
      calc vecNorm ((matConj (B.sigma h z - B.sigmaApprox h z))ᴴ.mulVec (lNorm B (Tshift h z)))
          ≤ frobNorm (matConj (B.sigma h z - B.sigmaApprox h z))ᴴ * vecNorm (lNorm B (Tshift h z)) :=
            vecNorm_mulVec_le_frobNorm _ _
        _ ≤ frobNorm (B.sigma h z - B.sigmaApprox h z) * 1 := by
            rw [frobNorm_conjTranspose, frobNorm_matConj]
            exact mul_le_mul_of_nonneg_left (lNorm_vecNorm_le_one hδ B _) (frobNorm_nonneg _)
        _ = frobNorm (B.sigma h z - B.sigmaApprox h z) := mul_one _
    have h2 : vecNorm ((matConj (B.sigmaApprox h z))ᴴ.mulVec (lNorm B (Tshift h z) - lNormApprox B (Tshift h z))) =
        vecNorm (lNorm B (Tshift h z) - lNormApprox B (Tshift h z)) :=
      vecNorm_unitary_mulVec (unitary_conjTranspose_mem (matConj_unitary (B.hsigmaApprox_unitary h z))) _
    exact (vecNorm_add_le _ _).trans (by linarith)

  let errZ : G × (G × G) → ℝ := fun hz =>
    frobNorm (B.sigma hz.1 hz.2 - B.sigmaApprox hz.1 hz.2) +
      vecNorm (lNorm B (Tshift hz.1 hz.2) - lNormApprox B (Tshift hz.1 hz.2))
  have herrZ_l2 : Real.sqrt (avgR (fun hz : G × (G × G) => (errZ hz) ^ 2)) ≤ 2 * ζ := by
    have h1 := sqrt_avgR_sq_add_le
      (fun hz : G × (G × G) => frobNorm (B.sigma hz.1 hz.2 - B.sigmaApprox hz.1 hz.2))
      (fun hz : G × (G × G) => vecNorm (lNorm B (Tshift hz.1 hz.2) - lNormApprox B (Tshift hz.1 hz.2)))
      (fun _ => frobNorm_nonneg _) (fun _ => vecNorm_nonneg _)
    have ha : Real.sqrt (avgR (fun hz : G × (G × G) =>
        (frobNorm (B.sigma hz.1 hz.2 - B.sigmaApprox hz.1 hz.2)) ^ 2)) ≤ ζ := by
      simp_rw [frobNorm_sq]
      rw [avgR_prod]
      exact B.hsigmaApprox_err
    have hb : Real.sqrt (avgR (fun hz : G × (G × G) =>
        (vecNorm (lNorm B (Tshift hz.1 hz.2) - lNormApprox B (Tshift hz.1 hz.2))) ^ 2)) ≤ ζ := by
      simp_rw [vecNorm_sq]
      rw [avgR_prod]
      have hsh : ∀ h : G, avgR (fun z : G × G => vecSq (lNorm B (Tshift h z) - lNormApprox B (Tshift h z))) =
          avgR (fun z : G × G => vecSq (lNorm B z - lNormApprox B z)) := fun h => by
        let e : G × G ≃ G × G :=
          { toFun := Tshift h
            invFun := Tshift (-h)
            left_inv := fun z => by rw [Tshift_add, neg_add_cancel, Tshift_zero]
            right_inv := fun z => by rw [Tshift_add, add_neg_cancel, Tshift_zero] }
        exact avgR_equiv e (fun z => vecSq (lNorm B z - lNormApprox B z))
      simp_rw [hsh, avgR_const]
      exact lNorm_approx_err hδ hδ1 B
    dsimp only [errZ]; linarith

  have hmarg : ∀ (proj : (G × G) × (G × G) → G × G),
      (∀ F : G × G → ℝ, avgR (fun w => F (proj w)) = avgR F) →
      Real.sqrt (avgR (fun hw : G × ((G × G) × (G × G)) => (errZ (hw.1, proj hw.2)) ^ 2)) ≤ 2 * ζ := by
    intro proj hproj
    have heq : avgR (fun hw : G × ((G × G) × (G × G)) => (errZ (hw.1, proj hw.2)) ^ 2) =
        avgR (fun hz : G × (G × G) => (errZ hz) ^ 2) := by
      rw [avgR_prod, avgR_prod]
      congr 1; ext h; exact hproj (fun z => (errZ (h, z)) ^ 2)
    rw [heq]; exact herrZ_l2
  have hmarg00 : ∀ F : G × G → ℝ, avgR (fun w : (G × G) × (G × G) => F (z00 w)) = avgR F := fun F => by
    unfold z00; rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
  have hmarg01 : ∀ F : G × G → ℝ, avgR (fun w : (G × G) × (G × G) => F (z01 w)) = avgR F := fun F => by
    unfold z01; rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
  have hmarg10 : ∀ F : G × G → ℝ, avgR (fun w : (G × G) × (G × G) => F (z10 w)) = avgR F := fun F => by
    unfold z10; rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]
  have hmarg11 : ∀ F : G × G → ℝ, avgR (fun w : (G × G) × (G × G) => F (z11 w)) = avgR F := fun F => by
    unfold z11; rw [avgR_prod]; simp_rw [avgR_prod, avgR_const]

  let Xex : G → (G × G) × (G × G) → Idx4 r → ℂ := fun h w =>
    tensor4 (v00 h (z00 w)) (v01 h (z01 w)) (v10 h (z10 w)) (v11 h (z11 w))
  let Xap : G → (G × G) × (G × G) → Idx4 r → ℂ := fun h w =>
    tensor4 (v00' h (z00 w)) (v01' h (z01 w)) (v10' h (z10 w)) (v11' h (z11 w))
  have hXex_eq : ∀ h w, Xex h w = (Sig4 B h w)ᴴ.mulVec (Ccol B (rectShift h w)) := fun h w => by
    dsimp only [Xex, Sig4, Ccol, v00, v01, v10, v11]
    rw [tensor4Mat_conjTranspose, tensor4Mat_mulVec_tensor4]; rfl
  have hXap_bd : ∀ h w, vecNorm (Xap h w) ≤ 1 := fun h w => by
    dsimp only [Xap]; rw [vecNorm_tensor4]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hv00'_bd _ _) (vecNorm_nonneg _) (hv01'_bd _ _))
      (vecNorm_nonneg _) (hv01'_bd _ _)) (vecNorm_nonneg _) (hv00'_bd _ _)
  let Fap : (G × G) × (G × G) → Idx4 r → ℂ := fun w idx => avg (fun h : G => Xap h w idx)
  have hF_Fap : Real.sqrt (avgR (fun w => vecSq (Ftens B w - Fap w))) ≤ 8 * ζ := by
    have hdiff_avg : ∀ w, Ftens B w - Fap w = fun idx => avg (fun h : G => (Xex h w - Xap h w) idx) := fun w => by
      ext idx
      rw [Pi.sub_apply, Ftens_eq_avg_sigma]
      dsimp only [Fap]
      rw [← avg_sub]
      congr 1; ext h; rw [← hXex_eq h w]; rfl
    have hjen : avgR (fun w => vecSq (Ftens B w - Fap w)) ≤
        avgR (fun hw : G × ((G × G) × (G × G)) => vecSq (Xex hw.1 hw.2 - Xap hw.1 hw.2)) := by
      conv_rhs => rw [avgR_prod, avgR_comm]
      refine avgR_mono fun w => ?_
      rw [hdiff_avg w]
      exact vecSq_avg_le (fun h => Xex h w - Xap h w)
    let e0 : G × ((G × G) × (G × G)) → ℝ := fun hw => errZ (hw.1, z00 hw.2)
    let e1 : G × ((G × G) × (G × G)) → ℝ := fun hw => errZ (hw.1, z01 hw.2)
    let e2 : G × ((G × G) × (G × G)) → ℝ := fun hw => errZ (hw.1, z10 hw.2)
    let e3 : G × ((G × G) × (G × G)) → ℝ := fun hw => errZ (hw.1, z11 hw.2)
    have herr_nn : ∀ hz, 0 ≤ errZ hz := fun hz =>
      add_nonneg (frobNorm_nonneg _) (vecNorm_nonneg _)
    have hpt_le : ∀ hw : G × ((G × G) × (G × G)),
        vecNorm (Xex hw.1 hw.2 - Xap hw.1 hw.2) ≤ (e0 hw + e1 hw) + (e2 hw + e3 hw) := fun ⟨h, w⟩ => by
      have ht := vecNorm_tensor4_sub_le
        (v00 h (z00 w)) (v01 h (z01 w)) (v10 h (z10 w)) (v11 h (z11 w))
        (v00' h (z00 w)) (v01' h (z01 w)) (v10' h (z10 w)) (v11' h (z11 w))
        (hv00_bd _ _) (hv01_bd _ _) (hv01_bd _ _) (hv00_bd _ _)
        (hv00'_bd _ _) (hv01'_bd _ _) (hv01'_bd _ _) (hv00'_bd _ _)
      have h0 := hdiff00 h (z00 w)
      have h1 := hdiff01 h (z01 w)
      have h2 := hdiff01 h (z10 w)
      have h3 := hdiff00 h (z11 w)
      dsimp only [Xex, Xap, e0, e1, e2, e3, errZ]
      linarith
    have hstep1 : Real.sqrt (avgR (fun hw : G × ((G × G) × (G × G)) =>
        vecSq (Xex hw.1 hw.2 - Xap hw.1 hw.2))) ≤
        Real.sqrt (avgR (fun hw : G × ((G × G) × (G × G)) =>
          ((e0 hw + e1 hw) + (e2 hw + e3 hw)) ^ 2)) := by
      refine Real.sqrt_le_sqrt (avgR_mono fun hw => ?_)
      rw [← vecNorm_sq]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) (hpt_le hw) 2
    have hstep2 := sqrt_avgR_sq_add_le (fun hw => e0 hw + e1 hw) (fun hw => e2 hw + e3 hw)
      (fun hw => add_nonneg (herr_nn _) (herr_nn _)) (fun hw => add_nonneg (herr_nn _) (herr_nn _))
    have hstep3a := sqrt_avgR_sq_add_le e0 e1 (fun _ => herr_nn _) (fun _ => herr_nn _)
    have hstep3b := sqrt_avgR_sq_add_le e2 e3 (fun _ => herr_nn _) (fun _ => herr_nn _)
    have hb0 : Real.sqrt (avgR (fun hw => e0 hw ^ 2)) ≤ 2 * ζ := hmarg z00 hmarg00
    have hb1 : Real.sqrt (avgR (fun hw => e1 hw ^ 2)) ≤ 2 * ζ := hmarg z01 hmarg01
    have hb2 : Real.sqrt (avgR (fun hw => e2 hw ^ 2)) ≤ 2 * ζ := hmarg z10 hmarg10
    have hb3 : Real.sqrt (avgR (fun hw => e3 hw ^ 2)) ≤ 2 * ζ := hmarg z11 hmarg11
    have hjen_sq : Real.sqrt (avgR (fun w => vecSq (Ftens B w - Fap w))) ≤
        Real.sqrt (avgR (fun hw : G × ((G × G) × (G × G)) => vecSq (Xex hw.1 hw.2 - Xap hw.1 hw.2))) :=
      Real.sqrt_le_sqrt hjen
    linarith

  let μ : ((G × G) × (G × G)) × Idx4 r → ℝ :=
    fun _ => (Fintype.card ((G × G) × (G × G)) : ℝ)⁻¹
  have hμ : ∀ p, 0 ≤ μ p := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hXap_hilb : avgR (fun h : G => ∑ p : ((G × G) × (G × G)) × Idx4 r, μ p * ‖Xap h p.1 p.2‖ ^ 2) ≤ 1 := by
    refine avgR_le_const fun h => ?_
    have heq : (∑ p : ((G × G) × (G × G)) × Idx4 r, μ p * ‖Xap h p.1 p.2‖ ^ 2) =
        avgR (fun w : (G × G) × (G × G) => vecSq (Xap h w)) := by
      rw [Fintype.sum_prod_type]
      unfold avgR vecSq μ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum ..).symm
    rw [heq]
    refine avgR_le_const fun w => ?_
    rw [← vecNorm_sq]
    nlinarith [hXap_bd h w, vecNorm_nonneg (Xap h w)]
  obtain ⟨hs, hhs⟩ := sample_hilbert_avg μ hμ (fun h p => Xap h p.1 p.2) hXap_hilb hq1
  let Fsamp : (G × G) × (G × G) → Idx4 r → ℂ := fun w idx =>
    Complex.ofReal ((q : ℝ)⁻¹) * ∑ t : Fin q, Xap (hs t) w idx
  have hFsamp_err : Real.sqrt (avgR (fun w => vecSq (Fsamp w - Fap w))) ≤ ε / 4 := by
    have hsq : avgR (fun w => vecSq (Fsamp w - Fap w)) ≤ (ε / 4) ^ 2 := by
      have heq : avgR (fun w => vecSq (Fsamp w - Fap w)) =
          ∑ p : ((G × G) × (G × G)) × Idx4 r,
            μ p * ‖Complex.ofReal ((q : ℝ)⁻¹) * (∑ t : Fin q, Xap (hs t) p.1 p.2) -
              avg (fun h : G => Xap h p.1 p.2)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        unfold avgR vecSq μ Fsamp Fap
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => Finset.mul_sum ..
      rw [heq]
      calc _ ≤ 1 / (q : ℝ) := hhs
        _ ≤ (ε / 4) ^ 2 := by
            have h1 : 16 ≤ ε ^ 2 * (q : ℝ) := by
              have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hq_ge; linarith
            rw [div_le_iff₀ hq_pos]
            nlinarith
    calc Real.sqrt (avgR (fun w => vecSq (Fsamp w - Fap w)))
        ≤ Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ε / 4 := Real.sqrt_sq (by linarith)
  have hFsamp_bd : ∀ w, vecNorm (Fsamp w) ≤ 1 := fun w => by
    have heq : Fsamp w = Complex.ofReal ((q : ℝ)⁻¹) • ∑ t : Fin q, Xap (hs t) w := by
      ext idx; simp [Fsamp, Finset.sum_apply]
    rw [heq, vecNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)]
    calc (q : ℝ)⁻¹ * vecNorm (∑ t : Fin q, Xap (hs t) w)
        ≤ (q : ℝ)⁻¹ * ∑ t : Fin q, vecNorm (Xap (hs t) w) :=
          mul_le_mul_of_nonneg_left (vecNorm_sum_le _ _) (inv_nonneg.mpr hq_pos.le)
      _ ≤ (q : ℝ)⁻¹ * ∑ _t : Fin q, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hXap_bd (hs t) w)
            (inv_nonneg.mpr hq_pos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hq_pos.ne']

  have hsig_step : ∀ t : Fin q, IsStep L_bound (B.sigmaApprox (hs t)) := fun t =>
    isStep_mono hL_le (B.hsigmaApprox_step (hs t))
  have hl_step : ∀ t : Fin q, IsStep L_bound (fun z => lNormApprox B (Tshift (hs t) z)) := fun t =>
    isStep_mono hL_le (isStep_translate (hs t) (isStep_comp (Complex.ofReal B.lam • ·) B.hlApprox_step))
  choose pA_σ pB_σ tbl_σ htbl_σ using hsig_step
  choose pA_l pB_l tbl_l htbl_l using hl_step
  let tup : G → (Fin (4 * q) → Fin L_bound) := fun x j =>
    let t : Fin q := ⟨j.1 / 4, Nat.div_lt_of_lt_mul (by omega)⟩
    if j.1 % 4 = 0 then pA_σ t x
    else if j.1 % 4 = 1 then pB_σ t x
    else if j.1 % 4 = 2 then pA_l t x
    else pB_l t x
  let eK : (Fin (4 * q) → Fin L_bound) ≃ Fin K :=
    (Fintype.equivFin (Fin (4 * q) → Fin L_bound)).trans
      (finCongr (by simp [K]))
  let P : G → Fin K := fun x => eK (tup x)
  have hget : ∀ (x : G) (t : Fin q),
      pA_σ t x = (eK.symm (P x)) ⟨4 * t.1, by omega⟩ ∧
      pB_σ t x = (eK.symm (P x)) ⟨4 * t.1 + 1, by omega⟩ ∧
      pA_l t x = (eK.symm (P x)) ⟨4 * t.1 + 2, by omega⟩ ∧
      pB_l t x = (eK.symm (P x)) ⟨4 * t.1 + 3, by omega⟩ := fun x t => by
    simp only [P, Equiv.symm_apply_apply, tup]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : (4 * t.1) / 4 = t.1 := by omega
      have h2 : (4 * t.1) % 4 = 0 := by omega
      simp [h1, h2]
    · have h1 : (4 * t.1 + 1) / 4 = t.1 := by omega
      have h2 : (4 * t.1 + 1) % 4 = 1 := by omega
      simp [h1, h2]
    · have h1 : (4 * t.1 + 2) / 4 = t.1 := by omega
      have h2 : (4 * t.1 + 2) % 4 = 2 := by omega
      simp [h1, h2]
    · have h1 : (4 * t.1 + 3) / 4 = t.1 := by omega
      have h2 : (4 * t.1 + 3) % 4 = 3 := by omega
      simp [h1, h2]

  let mk00 : Fin q → Fin K → Fin K → Fin r → ℂ := fun t ka kb =>
    let ca := eK.symm ka; let cb := eK.symm kb
    (tbl_σ t (ca ⟨4 * t.1, by omega⟩) (cb ⟨4 * t.1 + 1, by omega⟩))ᴴ.mulVec
      (star (tbl_l t (ca ⟨4 * t.1 + 2, by omega⟩) (cb ⟨4 * t.1 + 3, by omega⟩)))
  let mk01 : Fin q → Fin K → Fin K → Fin r → ℂ := fun t ka kb =>
    let ca := eK.symm ka; let cb := eK.symm kb
    (matConj (tbl_σ t (ca ⟨4 * t.1, by omega⟩) (cb ⟨4 * t.1 + 1, by omega⟩)))ᴴ.mulVec
      (tbl_l t (ca ⟨4 * t.1 + 2, by omega⟩) (cb ⟨4 * t.1 + 3, by omega⟩))
  let tbl : Fin K → Fin K → Fin K → Fin K → Idx4 r → ℂ := fun k0 k1 l0 l1 idx =>
    Complex.ofReal ((q : ℝ)⁻¹) * ∑ t : Fin q,
      tensor4 (mk00 t k0 l0) (mk01 t k0 l1) (mk01 t k1 l0) (mk00 t k1 l1) idx
  have htbl_eq : ∀ w : (G × G) × (G × G),
      tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2) = Fsamp w := fun w => by
    have hm00 : ∀ t (a b : G), mk00 t (P a) (P b) = v00' (hs t) (a, b) := fun t a b => by
      dsimp only [mk00, v00']
      rw [← (hget a t).1, ← (hget b t).2.1, ← (hget a t).2.2.1, ← (hget b t).2.2.2,
          ← htbl_σ t a b, ← htbl_l t a b]
    have hm01 : ∀ t (a b : G), mk01 t (P a) (P b) = v01' (hs t) (a, b) := fun t a b => by
      dsimp only [mk01, v01']
      rw [← (hget a t).1, ← (hget b t).2.1, ← (hget a t).2.2.1, ← (hget b t).2.2.2,
          ← htbl_σ t a b, ← htbl_l t a b]
    ext idx
    dsimp only [tbl, Fsamp, Xap]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hm00 t w.1.1 w.2.1, hm01 t w.1.1 w.2.2, hm01 t w.1.2 w.2.1, hm00 t w.1.2 w.2.2]
    rfl
  refine ⟨P, tbl, fun w => by rw [htbl_eq w]; exact hFsamp_bd w, ?_⟩
  simp_rw [htbl_eq]
  have htri := sqrt_avgR_vecSq_sub_trans (Ftens B) Fap Fsamp
  have hsym : Real.sqrt (avgR (fun w => vecSq (Fap w - Fsamp w))) =
      Real.sqrt (avgR (fun w => vecSq (Fsamp w - Fap w))) := by
    congr 1; congr 1; ext w; unfold vecSq
    exact Finset.sum_congr rfl fun idx _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  rw [hsym] at htri
  linarith

def Z01 {r : ℕ} (v : Idx4 r → ℂ) : Matrix (Idx3 r) (Fin r) ℂ :=
  fun p c => v ((p.1, c), (p.2.1, p.2.2))

def Z10 {r : ℕ} (v : Idx4 r → ℂ) : Matrix (Idx3 r) (Fin r) ℂ :=
  fun p c => v ((p.1, p.2.1), (c, p.2.2))

def Gamma01 {r : ℕ} (v : Idx4 r → ℂ) : Matrix (Idx3 r) (Idx3 r) ℂ :=
  Z01 v * (Z01 v)ᴴ

def Gamma10 {r : ℕ} (v : Idx4 r → ℂ) : Matrix (Idx3 r) (Idx3 r) ℂ :=
  Z10 v * (Z10 v)ᴴ

lemma Z01_sub {r : ℕ} (u v : Idx4 r → ℂ) : Z01 (u - v) = Z01 u - Z01 v := rfl
lemma Z10_sub {r : ℕ} (u v : Idx4 r → ℂ) : Z10 (u - v) = Z10 u - Z10 v := rfl

lemma frobSq_Z01 {r : ℕ} (v : Idx4 r → ℂ) : frobSq (Z01 v) = vecSq v := by
  unfold frobSq vecSq Z01
  rw [← Fintype.sum_prod_type']
  let e : Idx3 r × Fin r ≃ Idx4 r :=
    { toFun := fun p => ((p.1.1, p.2), (p.1.2.1, p.1.2.2))
      invFun := fun k => ((k.1.1, (k.2.1, k.2.2)), k.1.2)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  exact Equiv.sum_comp e (fun k => ‖v k‖ ^ 2)

lemma frobSq_Z10 {r : ℕ} (v : Idx4 r → ℂ) : frobSq (Z10 v) = vecSq v := by
  unfold frobSq vecSq Z10
  rw [← Fintype.sum_prod_type']
  let e : Idx3 r × Fin r ≃ Idx4 r :=
    { toFun := fun p => ((p.1.1, p.1.2.1), (p.2, p.1.2.2))
      invFun := fun k => ((k.1.1, (k.1.2, k.2.2)), k.2.1)
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  exact Equiv.sum_comp e (fun k => ‖v k‖ ^ 2)

lemma frobNorm_Z01 {r : ℕ} (v : Idx4 r → ℂ) : frobNorm (Z01 v) = vecNorm v := by
  unfold frobNorm vecNorm; rw [frobSq_Z01]

lemma frobNorm_Z10 {r : ℕ} (v : Idx4 r → ℂ) : frobNorm (Z10 v) = vecNorm v := by
  unfold frobNorm vecNorm; rw [frobSq_Z10]

lemma frobNorm_Gamma01_le {r : ℕ} (v : Idx4 r → ℂ) : frobNorm (Gamma01 v) ≤ vecSq v := by
  calc frobNorm (Gamma01 v)
      ≤ frobNorm (Z01 v) * frobNorm (Z01 v)ᴴ := frobNorm_mul_le _ _
    _ = vecNorm v * vecNorm v := by rw [frobNorm_conjTranspose, frobNorm_Z01]
    _ = vecSq v := by rw [← sq, vecNorm_sq]

lemma frobNorm_Gamma10_le {r : ℕ} (v : Idx4 r → ℂ) : frobNorm (Gamma10 v) ≤ vecSq v := by
  calc frobNorm (Gamma10 v)
      ≤ frobNorm (Z10 v) * frobNorm (Z10 v)ᴴ := frobNorm_mul_le _ _
    _ = vecNorm v * vecNorm v := by rw [frobNorm_conjTranspose, frobNorm_Z10]
    _ = vecSq v := by rw [← sq, vecNorm_sq]

lemma frobNorm_Gamma01_sub_le {r : ℕ} (u v : Idx4 r → ℂ) :
    frobNorm (Gamma01 u - Gamma01 v) ≤ (vecNorm u + vecNorm v) * vecNorm (u - v) := by
  have hsp : Gamma01 u - Gamma01 v =
      (Z01 u - Z01 v) * (Z01 u)ᴴ + Z01 v * (Z01 u - Z01 v)ᴴ := by
    unfold Gamma01; rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]; abel
  rw [hsp]
  calc frobNorm ((Z01 u - Z01 v) * (Z01 u)ᴴ + Z01 v * (Z01 u - Z01 v)ᴴ)
      ≤ frobNorm ((Z01 u - Z01 v) * (Z01 u)ᴴ) + frobNorm (Z01 v * (Z01 u - Z01 v)ᴴ) :=
        frobNorm_add_le _ _
    _ ≤ frobNorm (Z01 u - Z01 v) * frobNorm (Z01 u)ᴴ +
          frobNorm (Z01 v) * frobNorm (Z01 u - Z01 v)ᴴ :=
        add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
    _ = (vecNorm u + vecNorm v) * vecNorm (u - v) := by
        rw [frobNorm_conjTranspose, frobNorm_conjTranspose, ← Z01_sub,
            frobNorm_Z01, frobNorm_Z01, frobNorm_Z01]; ring

lemma frobNorm_Gamma10_sub_le {r : ℕ} (u v : Idx4 r → ℂ) :
    frobNorm (Gamma10 u - Gamma10 v) ≤ (vecNorm u + vecNorm v) * vecNorm (u - v) := by
  have hsp : Gamma10 u - Gamma10 v =
      (Z10 u - Z10 v) * (Z10 u)ᴴ + Z10 v * (Z10 u - Z10 v)ᴴ := by
    unfold Gamma10; rw [Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.mul_sub]; abel
  rw [hsp]
  calc frobNorm ((Z10 u - Z10 v) * (Z10 u)ᴴ + Z10 v * (Z10 u - Z10 v)ᴴ)
      ≤ frobNorm ((Z10 u - Z10 v) * (Z10 u)ᴴ) + frobNorm (Z10 v * (Z10 u - Z10 v)ᴴ) :=
        frobNorm_add_le _ _
    _ ≤ frobNorm (Z10 u - Z10 v) * frobNorm (Z10 u)ᴴ +
          frobNorm (Z10 v) * frobNorm (Z10 u - Z10 v)ᴴ :=
        add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
    _ = (vecNorm u + vecNorm v) * vecNorm (u - v) := by
        rw [frobNorm_conjTranspose, frobNorm_conjTranspose, ← Z10_sub,
            frobNorm_Z10, frobNorm_Z10, frobNorm_Z10]; ring

lemma Z01_tensor4Mat_mulVec {r : ℕ} (M0 M1 M2 M3 : Matrix (Fin r) (Fin r) ℂ) (v : Idx4 r → ℂ) :
    Z01 ((tensor4Mat M0 M1 M2 M3).mulVec v) = tensor3Mat M0 M2 M3 * Z01 v * M1ᵀ := by
  ext ⟨a0, a2, a3⟩ c
  simp only [Z01, Matrix.mulVec, dotProduct, tensor4Mat, Matrix.mul_apply, tensor3Mat,
             Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  let e : Idx4 r ≃ Fin r × Idx3 r :=
    { toFun := fun k => (k.1.2, (k.1.1, (k.2.1, k.2.2)))
      invFun := fun p => ((p.2.1, p.1), (p.2.2.1, p.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun p _ => by
    rcases p with ⟨k1, ⟨k0, k2, k3⟩⟩
    simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk]; ring

lemma Z10_tensor4Mat_mulVec {r : ℕ} (M0 M1 M2 M3 : Matrix (Fin r) (Fin r) ℂ) (v : Idx4 r → ℂ) :
    Z10 ((tensor4Mat M0 M1 M2 M3).mulVec v) = tensor3Mat M0 M1 M3 * Z10 v * M2ᵀ := by
  ext ⟨a0, a1, a3⟩ c
  simp only [Z10, Matrix.mulVec, dotProduct, tensor4Mat, Matrix.mul_apply, tensor3Mat,
             Matrix.transpose_apply]
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  let e : Idx4 r ≃ Fin r × Idx3 r :=
    { toFun := fun k => (k.2.1, (k.1.1, (k.1.2, k.2.2)))
      invFun := fun p => ((p.2.1, p.2.2.1), (p.1, p.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun p _ => by
    rcases p with ⟨k2, ⟨k0, k1, k3⟩⟩
    simp only [e, Equiv.symm_mk, Equiv.coe_fn_mk]; ring

lemma Gamma01_tensor4Mat_mulVec {r : ℕ} {M0 M1 M2 M3 : Matrix (Fin r) (Fin r) ℂ}
    (h1 : M1 ∈ Matrix.unitaryGroup (Fin r) ℂ) (v : Idx4 r → ℂ) :
    Gamma01 ((tensor4Mat M0 M1 M2 M3).mulVec v) =
      tensor3Mat M0 M2 M3 * Gamma01 v * (tensor3Mat M0 M2 M3)ᴴ := by
  unfold Gamma01
  rw [Z01_tensor4Mat_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hM1 : M1ᵀ * (M1ᵀ)ᴴ = 1 := unitary_mul_conjTranspose (transpose_unitary h1)
  calc tensor3Mat M0 M2 M3 * Z01 v * M1ᵀ * ((M1ᵀ)ᴴ * ((Z01 v)ᴴ * (tensor3Mat M0 M2 M3)ᴴ))
      = tensor3Mat M0 M2 M3 * Z01 v * (M1ᵀ * (M1ᵀ)ᴴ) * (Z01 v)ᴴ * (tensor3Mat M0 M2 M3)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = tensor3Mat M0 M2 M3 * (Z01 v * (Z01 v)ᴴ) * (tensor3Mat M0 M2 M3)ᴴ := by
        rw [hM1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma Gamma10_tensor4Mat_mulVec {r : ℕ} {M0 M1 M2 M3 : Matrix (Fin r) (Fin r) ℂ}
    (h2 : M2 ∈ Matrix.unitaryGroup (Fin r) ℂ) (v : Idx4 r → ℂ) :
    Gamma10 ((tensor4Mat M0 M1 M2 M3).mulVec v) =
      tensor3Mat M0 M1 M3 * Gamma10 v * (tensor3Mat M0 M1 M3)ᴴ := by
  unfold Gamma10
  rw [Z10_tensor4Mat_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have hM2 : M2ᵀ * (M2ᵀ)ᴴ = 1 := unitary_mul_conjTranspose (transpose_unitary h2)
  calc tensor3Mat M0 M1 M3 * Z10 v * M2ᵀ * ((M2ᵀ)ᴴ * ((Z10 v)ᴴ * (tensor3Mat M0 M1 M3)ᴴ))
      = tensor3Mat M0 M1 M3 * Z10 v * (M2ᵀ * (M2ᵀ)ᴴ) * (Z10 v)ᴴ * (tensor3Mat M0 M1 M3)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = tensor3Mat M0 M1 M3 * (Z10 v * (Z10 v)ᴴ) * (tensor3Mat M0 M1 M3)ᴴ := by
        rw [hM2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

def blockOf {r : ℕ} (Y : Matrix (Idx3 r) (Idx3 r) ℂ) (α β : Fin r × Fin r) :
    Matrix (Fin r) (Fin r) ℂ :=
  fun a c => Y (a, α) (c, β)

noncomputable def blockProj {r : ℕ} (R : Matrix (Fin r) (Fin r) ℂ)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) : Matrix (Idx3 r) (Idx3 r) ℂ :=
  fun p q => tracelessComp R (blockOf Y p.2 q.2) p.1 q.1

lemma frobSq_eq_sum_blocks {r : ℕ} (Y : Matrix (Idx3 r) (Idx3 r) ℂ) :
    frobSq Y = ∑ α : Fin r × Fin r, ∑ β : Fin r × Fin r, frobSq (blockOf Y α β) := by
  unfold frobSq blockOf
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  simp_rw [← Fintype.sum_prod_type']
  let e : Idx3 r × Idx3 r ≃ ((Fin r × Fin r) × (Fin r × Fin r)) × (Fin r × Fin r) :=
    { toFun := fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))
      invFun := fun q => ((q.2.1, q.1.1), (q.2.2, q.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  exact Equiv.sum_comp e (fun q => ‖Y (q.2.1, q.1.1) (q.2.2, q.1.2)‖ ^ 2)

lemma frobSq_blockProj {r : ℕ} (R : Matrix (Fin r) (Fin r) ℂ)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) :
    frobSq (blockProj R Y) =
      ∑ α : Fin r × Fin r, ∑ β : Fin r × Fin r, frobSq (tracelessComp R (blockOf Y α β)) := by
  rw [frobSq_eq_sum_blocks]; rfl

lemma frobSq_blockProj_le {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) :
    frobSq (blockProj R Y) ≤ frobSq Y := by
  rw [frobSq_blockProj, frobSq_eq_sum_blocks]
  exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
    frobSq_tracelessComp_le hR (blockOf Y α β)

lemma trace_conjTranspose_mul_blockProj {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) :
    (Yᴴ * blockProj R Y).trace.re = frobSq (blockProj R Y) := by
  rw [frobSq_blockProj]
  have htr : (Yᴴ * blockProj R Y).trace =
      ∑ α : Fin r × Fin r, ∑ β : Fin r × Fin r,
        ((blockOf Y α β)ᴴ * tracelessComp R (blockOf Y α β)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
               blockOf, blockProj]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    simp_rw [← Fintype.sum_prod_type']
    let e : Idx3 r × Idx3 r ≃ ((Fin r × Fin r) × (Fin r × Fin r)) × (Fin r × Fin r) :=
      { toFun := fun p => ((p.2.2, p.1.2), (p.1.1, p.2.1))
        invFun := fun q => ((q.2.1, q.1.2), (q.2.2, q.1.1))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    exact Equiv.sum_comp e (fun q =>
      star (Y (q.2.2, q.1.1) (q.2.1, q.1.2)) * tracelessComp R (fun a c => Y (a, q.1.1) (c, q.1.2)) q.2.2 q.2.1)
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun β _ => trace_conjTranspose_mul_tracelessComp hR (blockOf Y α β)

lemma trace_conj_unitary_blockProj {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    {U : Matrix (Idx3 r) (Idx3 r) ℂ} (hU : U ∈ Matrix.unitaryGroup (Idx3 r) ℂ)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) :
    ((U * Y * Uᴴ)ᴴ * (U * blockProj R Y * Uᴴ)).trace.re = frobSq (blockProj R Y) := by
  have hU1 : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have heq : ((U * Y * Uᴴ)ᴴ * (U * blockProj R Y * Uᴴ)).trace = (Yᴴ * blockProj R Y).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (U * (Yᴴ * Uᴴ) * (U * blockProj R Y * Uᴴ)).trace
        = (U * (Yᴴ * (Uᴴ * U) * blockProj R Y) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (Yᴴ * blockProj R Y) * Uᴴ).trace := by rw [hU1, Matrix.mul_one]
      _ = (Uᴴ * (U * (Yᴴ * blockProj R Y))).trace := Matrix.trace_mul_comm _ Uᴴ
      _ = ((Uᴴ * U) * (Yᴴ * blockProj R Y)).trace := by rw [Matrix.mul_assoc]
      _ = (Yᴴ * blockProj R Y).trace := by rw [hU1, Matrix.one_mul]
  rw [heq, trace_conjTranspose_mul_blockProj hR Y]

lemma blockOf_tensor3Mat_left {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) (α β : Fin r × Fin r) :
    blockOf (tensor3Mat M 1 1 * Y) α β = M * blockOf Y α β := by
  ext a c
  simp only [blockOf, Matrix.mul_apply, tensor3Mat, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single α.1]
  · rw [Finset.sum_eq_single α.2]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma blockOf_tensor3Mat_right {r : ℕ} (Y : Matrix (Idx3 r) (Idx3 r) ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) (α β : Fin r × Fin r) :
    blockOf (Y * tensor3Mat M 1 1) α β = blockOf Y α β * M := by
  ext a c
  simp only [blockOf, Matrix.mul_apply, tensor3Mat, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single β.1]
  · rw [Finset.sum_eq_single β.2]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma frobNorm_blockProj_comm_unitary {r : ℕ} {R W : Matrix (Fin r) (Fin r) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin r) ℂ) (hcomm : W * R = R * W)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) :
    let R3 := tensor3Mat R 1 1
    let W3 := tensor3Mat W 1 1
    frobNorm (W3 * (R3 * Y * R3) * W3ᴴ - R3 * Y * R3) ≤ 2 * frobNorm (blockProj R Y) := by
  intro R3 W3
  have hsq : frobSq (W3 * (R3 * Y * R3) * W3ᴴ - R3 * Y * R3) ≤ 4 * frobSq (blockProj R Y) := by
    rw [frobSq_eq_sum_blocks, frobSq_blockProj, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    have hblk : blockOf (W3 * (R3 * Y * R3) * W3ᴴ - R3 * Y * R3) α β =
        W * (R * blockOf Y α β * R) * Wᴴ - R * blockOf Y α β * R := by
      have hW3h : W3ᴴ = tensor3Mat Wᴴ 1 1 := by
        dsimp only [W3]; rw [tensor3Mat_conjTranspose, Matrix.conjTranspose_one]
      have h1 : blockOf (W3 * (R3 * Y * R3) * W3ᴴ) α β = W * (R * blockOf Y α β * R) * Wᴴ := by
        rw [hW3h, blockOf_tensor3Mat_right, blockOf_tensor3Mat_left,
            blockOf_tensor3Mat_right, blockOf_tensor3Mat_left]
      have h2 : blockOf (R3 * Y * R3) α β = R * blockOf Y α β * R := by
        rw [blockOf_tensor3Mat_right, blockOf_tensor3Mat_left]
      ext a c; change blockOf (W3 * (R3 * Y * R3) * W3ᴴ) α β a c - blockOf (R3 * Y * R3) α β a c = _
      rw [h1, h2]; rfl
    rw [hblk, ← frobNorm_sq, ← frobNorm_sq]
    have hle := frobNorm_unitary_comm_proj_diff hW hcomm (blockOf Y α β)
    have hsq2 := pow_le_pow_left₀ (frobNorm_nonneg _) hle 2
    linarith
  calc frobNorm (W3 * (R3 * Y * R3) * W3ᴴ - R3 * Y * R3)
      = Real.sqrt (frobSq (W3 * (R3 * Y * R3) * W3ᴴ - R3 * Y * R3)) := rfl
    _ ≤ Real.sqrt (4 * frobSq (blockProj R Y)) := Real.sqrt_le_sqrt hsq
    _ = 2 * frobNorm (blockProj R Y) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]; rfl

lemma trace_expand_tensor3 {r : ℕ} (M Y : Matrix (Idx3 r) (Idx3 r) ℂ)
    (Φ A C : Matrix (Fin r) (Fin r) ℂ) :
    let U := tensor3Mat Φ A C
    (Mᴴ * (U * Y * Uᴴ)).trace =
      ∑ u : Fin r, ∑ v : Fin r, ∑ ρ : Fin r × Fin r, ∑ σ : Fin r × Fin r,
      ∑ α : Fin r × Fin r, ∑ β : Fin r × Fin r,
        star (M (u, ρ) (v, σ)) *
        (A ρ.1 α.1 * C ρ.2 α.2 * star (A σ.1 β.1) * star (C σ.2 β.2)) *
        (blockOf Y α β * (Φᴴ * matUnit v u * Φ)).trace := by
  intro U
  have htr_inner : ∀ (B : Matrix (Fin r) (Fin r) ℂ) (u v : Fin r),
      (B * (Φᴴ * matUnit v u * Φ)).trace =
        ∑ a : Fin r, ∑ c : Fin r, Φ u a * B a c * star (Φ v c) := fun B u v => by
    have hE : ∀ c a : Fin r, (Φᴴ * matUnit v u * Φ) c a = star (Φ v c) * Φ u a := fun c a => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matUnit]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro k _ hkv; simp [hkv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l _ hlu
        have h0 : ∑ k : Fin r, star (Φ k c) * (if k = v ∧ l = u then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [hlu]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hE]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  simp_rw [htr_inner]

  have hlhs : (Mᴴ * (U * Y * Uᴴ)).trace =
      ∑ v : Fin r, ∑ σ : Fin r × Fin r, ∑ u : Fin r, ∑ ρ : Fin r × Fin r,
      ∑ c : Fin r, ∑ β : Fin r × Fin r, ∑ a : Fin r, ∑ α : Fin r × Fin r,
        star (M (u, ρ) (v, σ)) *
        (U (u, ρ) (a, α) * Y (a, α) (c, β) * star (U (v, σ) (c, β))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
  rw [hlhs]

  let term : Fin r → Fin r → Fin r × Fin r → Fin r × Fin r →
      Fin r × Fin r → Fin r × Fin r → Fin r → Fin r → ℂ := fun u v ρ σ α β a c =>
    star (M (u, ρ) (v, σ)) *
    (A ρ.1 α.1 * C ρ.2 α.2 * star (A σ.1 β.1) * star (C σ.2 β.2)) *
    (Φ u a * blockOf Y α β a c * star (Φ v c))
  have hterm_eq : ∀ u v ρ σ α β a c,
      star (M (u, ρ) (v, σ)) * (U (u, ρ) (a, α) * Y (a, α) (c, β) * star (U (v, σ) (c, β))) =
      term u v ρ σ α β a c := fun u v ρ σ α β a c => by
    dsimp only [U, term, tensor3Mat, blockOf]
    simp only [star_mul']
    ring
  simp_rw [hterm_eq]

  calc ∑ v, ∑ σ, ∑ u, ∑ ρ, ∑ c, ∑ β, ∑ a, ∑ α, term u v ρ σ α β a c
      = ∑ v, ∑ u, ∑ σ, ∑ ρ, ∑ c, ∑ β, ∑ a, ∑ α, term u v ρ σ α β a c :=
        Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ σ, ∑ ρ, ∑ c, ∑ β, ∑ a, ∑ α, term u v ρ σ α β a c := Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ ρ, ∑ σ, ∑ c, ∑ β, ∑ a, ∑ α, term u v ρ σ α β a c :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ ρ, ∑ σ, ∑ β, ∑ c, ∑ a, ∑ α, term u v ρ σ α β a c :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ ρ, ∑ σ, ∑ β, ∑ c, ∑ α, ∑ a, term u v ρ σ α β a c :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ ρ, ∑ σ, ∑ β, ∑ α, ∑ c, ∑ a, term u v ρ σ α β a c :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ ρ, ∑ σ, ∑ α, ∑ β, ∑ c, ∑ a, term u v ρ σ α β a c :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ ρ, ∑ σ, ∑ α, ∑ β, ∑ a, ∑ c, term u v ρ σ α β a c :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ ρ, ∑ σ, ∑ α, ∑ β,
          star (M (u, ρ) (v, σ)) *
          (A ρ.1 α.1 * C ρ.2 α.2 * star (A σ.1 β.1) * star (C σ.2 β.2)) *
          ∑ a, ∑ c, Φ u a * blockOf Y α β a c * star (Φ v c) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
          Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        dsimp only [term]
        simp_rw [← Finset.mul_sum]

private lemma detector_xi_mass
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r K : ℕ} {ζ : ℝ}
    (hr : 2 ≤ r) (hK : 1 ≤ K) (hδ : 0 < δ)
    (B : BundleData f δ r ζ)
    (Q : G → Prop) (R : G → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ d, IsRank2Proj (R d))
    {q₀ κ ν : ℝ} (hq₀_pos : 0 < q₀) (hQ : q₀ ≤ avgR (fun d => if Q d then (1 : ℝ) else 0))
    (hκ : κ ≤ (B.lam ^ 3 * (q₀ / (2 * (r : ℝ)))) ^ 4)
    (hν_small : 2 * (r : ℝ) * ν ≤ q₀)
    (hdet : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, TestClass K X →
      avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B X d)) else 0) ≤ ν) :
    κ ≤ avgR (fun w : (G × G) × (G × G) =>
      if Q (d00 w) then vecSq ((tensor4Mat (R (d00 w)) 1 1 1).mulVec (psiTens B w)) else 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < B.lam := lt_of_lt_of_le (by linarith) B.hlam_lo
  set q : ℝ := avgR (fun d => if Q d then (1 : ℝ) else 0)

  have hdiag_inact : avgR (fun d => if Q d then
      ∑ l : Fin r, if B.actDim d ≤ l.1 then (R d l l).re else 0 else 0) ≤ Real.sqrt 2 * (r : ℝ) * ν := by
    have heach : ∀ l : Fin r,
        avgR (fun d => if Q d then if B.actDim d ≤ l.1 then (R d l l).re / Real.sqrt 2 else 0 else 0) ≤ ν := by
      intro l
      calc avgR (fun d => if Q d then if B.actDim d ≤ l.1 then (R d l l).re / Real.sqrt 2 else 0 else 0)
          ≤ avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B (fun _ => matUnit l l) d)) else 0) := by
            refine avgR_mono fun d => ?_
            split_ifs with hQd hl
            · rw [VField_matUnit_inactive B d l hl, frobNorm_tracelessComp_matUnit_diag (hR d) l]
            · exact frobNorm_nonneg _
            · exact le_rfl
        _ ≤ ν := hdet (fun _ => matUnit l l) (matUnit_diag_mem_testClass hK l)
    have hsum_le : ∑ l : Fin r,
        avgR (fun d => if Q d then if B.actDim d ≤ l.1 then (R d l l).re / Real.sqrt 2 else 0 else 0) ≤
        (r : ℝ) * ν := by
      calc ∑ l : Fin r, _ ≤ ∑ _l : Fin r, ν := Finset.sum_le_sum fun l _ => heach l
        _ = (r : ℝ) * ν := by simp
    have hswap : avgR (fun d => if Q d then
          ∑ l : Fin r, if B.actDim d ≤ l.1 then (R d l l).re else 0 else 0) / Real.sqrt 2 =
        ∑ l : Fin r,
          avgR (fun d => if Q d then if B.actDim d ≤ l.1 then (R d l l).re / Real.sqrt 2 else 0 else 0) := by
      unfold avgR
      rw [div_eq_inv_mul, ← mul_assoc, mul_comm (Real.sqrt 2)⁻¹, mul_assoc, ← Finset.mul_sum,
          Finset.sum_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hQd
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs
        · rw [div_eq_inv_mul]
        · rw [mul_zero]
      · simp only [mul_zero]
        exact (Finset.sum_eq_zero fun _ _ => rfl).symm
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [mul_assoc, ← div_le_iff₀' hsq2]
    linarith

  have hact_eq : ∀ d : G,
      ∑ v : Fin r, vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) =
        2 - ∑ l : Fin r, if B.actDim d ≤ l.1 then (R d l l).re else 0 := fun d => by
    have hcol : ∑ v : Fin r, vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) =
        frobSq (actProj (B.actDim d) * R d) := by
      unfold vecSq frobSq
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
      have hmv : ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) i =
          (actProj (B.actDim d) * R d : Matrix (Fin r) (Fin r) ℂ) i v := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hjv; simp [Pi.single_eq_of_ne hjv]
        · intro hv; exact absurd (Finset.mem_univ _) hv
      rw [hmv]
    have hP_herm : (actProj (B.actDim d) : Matrix (Fin r) (Fin r) ℂ)ᴴ = actProj (B.actDim d) := by
      unfold actProj; rw [Matrix.diagonal_conjTranspose]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq, Pi.star_apply]; split_ifs <;> simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    have hP_idem : (actProj (B.actDim d) : Matrix (Fin r) (Fin r) ℂ) * actProj (B.actDim d) =
        actProj (B.actDim d) := by
      unfold actProj; rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; split_ifs <;> simp
    have hfrob : frobSq (actProj (B.actDim d) * R d) = (actProj (B.actDim d) * R d).trace.re := by
      rw [frobSq_eq_trace, Matrix.conjTranspose_mul, hP_herm, (hR d).isHermitian.eq]
      congr 1
      calc (R d * actProj (B.actDim d) * (actProj (B.actDim d) * R d)).trace
          = (R d * (actProj (B.actDim d) * actProj (B.actDim d)) * R d).trace := by
            simp only [Matrix.mul_assoc]
        _ = (R d * actProj (B.actDim d) * R d).trace := by rw [hP_idem]
        _ = ((R d * R d) * actProj (B.actDim d)).trace := by
            rw [Matrix.trace_mul_comm _ (R d)]; simp only [Matrix.mul_assoc]
        _ = (R d * actProj (B.actDim d)).trace := by rw [(hR d).mul_self]
        _ = (actProj (B.actDim d) * R d).trace := Matrix.trace_mul_comm _ _
    have htr_act : (actProj (B.actDim d) * R d).trace.re =
        ∑ l : Fin r, if l.1 < B.actDim d then (R d l l).re else 0 := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Matrix.diag_apply, actProj, Matrix.diagonal_mul]
      split_ifs <;> simp
    have htr_tot : ∑ l : Fin r, (R d l l).re = 2 := by
      have h2 := congrArg Complex.re (hR d).trace
      rw [Matrix.trace, Complex.re_sum] at h2
      simpa [Matrix.diag_apply] using h2
    have hsplit : ∑ l : Fin r, (if l.1 < B.actDim d then (R d l l).re else 0) +
        ∑ l : Fin r, (if B.actDim d ≤ l.1 then (R d l l).re else 0) = 2 := by
      rw [← Finset.sum_add_distrib, ← htr_tot]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l.1 < B.actDim d
      · have hnot : ¬ B.actDim d ≤ l.1 := not_le.mpr hl
        simp [hl, hnot]
      · have hle : B.actDim d ≤ l.1 := not_lt.mp hl
        simp [hl, hle]
    rw [hcol, hfrob, htr_act]
    linarith
  have hact_lb : q / 2 ≤ avgR (fun d => if Q d then
      ∑ v : Fin r, vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) else 0) := by
    have hrew : avgR (fun d => if Q d then
          ∑ v : Fin r, vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) else 0) =
        2 * q - avgR (fun d => if Q d then
          ∑ l : Fin r, if B.actDim d ≤ l.1 then (R d l l).re else 0 else 0) := by
      have hpt : ∀ d, (if Q d then ∑ v : Fin r, vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) else 0) =
          2 * (if Q d then (1 : ℝ) else 0) -
            (if Q d then ∑ l : Fin r, if B.actDim d ≤ l.1 then (R d l l).re else 0 else 0) := fun d => by
        split_ifs with hQd
        · rw [hact_eq d]; ring
        · ring
      simp_rw [hpt]
      rw [avgR_sub, avgR_mul_left]
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hν_nn : 0 ≤ ν := by
      have h0 := hdet (fun _ => 0) (zero_mem_testClass (by omega) hK)
      have hnn : 0 ≤ avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B (fun _ => 0) d)) else 0) :=
        avgR_nonneg fun d => by split_ifs <;> [exact frobNorm_nonneg _; exact le_rfl]
      linarith
    have hprod : Real.sqrt 2 * (r : ℝ) * ν ≤ q₀ := by
      have h1 : Real.sqrt 2 * ((r : ℝ) * ν) ≤ 2 * ((r : ℝ) * ν) :=
        mul_le_mul_of_nonneg_right hsq2 (mul_nonneg hr_pos.le hν_nn)
      linarith
    rw [hrew]; linarith

  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have havg_v : q / (2 * (r : ℝ)) ≤ avgR (fun v : Fin r =>
      avgR (fun d => if Q d then vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) else 0)) := by
    have hswap : avgR (fun v : Fin r =>
          avgR (fun d => if Q d then vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) else 0)) =
        (r : ℝ)⁻¹ * avgR (fun d => if Q d then
          ∑ v : Fin r, vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) else 0) := by
      rw [avgR_comm]
      unfold avgR
      simp only [Fintype.card_fin]
      rw [← mul_assoc, mul_comm (r : ℝ)⁻¹, mul_assoc, ← Finset.mul_sum]
      congr 1; congr 1; refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    rw [hswap, div_eq_inv_mul]
    have h1 : (2 * (r : ℝ))⁻¹ * q = (r : ℝ)⁻¹ * (q / 2) := by field_simp [hr_pos.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hact_lb (inv_nonneg.mpr hr_pos.le)
  obtain ⟨v₀, hv₀⟩ := exists_ge_avgR (fun v : Fin r =>
    avgR (fun d => if Q d then vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v 1)) else 0))
  have hv₀_lb : q₀ / (2 * (r : ℝ)) ≤
      avgR (fun d => if Q d then vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v₀ 1)) else 0) := by
    have hq_div : q₀ / (2 * (r : ℝ)) ≤ q / (2 * (r : ℝ)) :=
      div_le_div_of_nonneg_right hQ (by positivity)
    linarith

  let xR : G → Fin r → ℂ := fun d => if Q d then (R d).mulVec (Pi.single v₀ 1) else 0
  let Fcol : G × G → Fin r → ℂ := fun z =>
    (B.Phi z).mulVec ((actProj (B.actDim (z.1 - z.2))).mulVec (xR (z.1 - z.2)))
  have hP_op : ∀ m : ℕ, opNorm (actProj m : Matrix (Fin r) (Fin r) ℂ) ≤ 1 := fun m => by
    rw [opNorm_le_iff _ (by norm_num)]
    intro x; rw [one_mul]
    refine Real.sqrt_le_sqrt ?_
    unfold vecSq actProj
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    split_ifs <;> simp
  have hev₀ : vecNorm (Pi.single v₀ (1 : ℂ) : Fin r → ℂ) = 1 := by
    unfold vecNorm vecSq
    have h1 : ∑ j : Fin r, ‖(Pi.single v₀ (1 : ℂ) : Fin r → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro j _ hjv; simp [Pi.single_eq_of_ne hjv]
      · intro hv; exact absurd (Finset.mem_univ _) hv
    rw [h1, Real.sqrt_one]
  have hxR_bd : ∀ d, vecNorm (xR d) ≤ 1 := fun d => by
    dsimp only [xR]
    split_ifs
    · calc vecNorm ((R d).mulVec (Pi.single v₀ 1))
          ≤ opNorm (R d) * vecNorm (Pi.single v₀ (1 : ℂ) : Fin r → ℂ) := vecNorm_mulVec_le_opNorm _ _
        _ ≤ 1 * 1 := by rw [hev₀]; linarith [(hR d).opNorm_le_one]
        _ = 1 := one_mul 1
    · simp [vecNorm, vecSq]
  have hFcol_bd : ∀ z, vecNorm (Fcol z) ≤ 1 := fun z => by
    dsimp only [Fcol]
    rw [vecNorm_unitary_mulVec (B.Phi_unitary z)]
    calc vecNorm ((actProj (B.actDim (z.1 - z.2))).mulVec (xR (z.1 - z.2)))
        ≤ opNorm (actProj (B.actDim (z.1 - z.2)) : Matrix (Fin r) (Fin r) ℂ) * vecNorm (xR (z.1 - z.2)) :=
          vecNorm_mulVec_le_opNorm _ _
      _ ≤ 1 * 1 := mul_le_mul (hP_op _) (hxR_bd _) (vecNorm_nonneg _) (by norm_num)
      _ = 1 := one_mul 1
  have hFcol_act : ∀ z (j : Fin r), B.actDim (z.1 - z.2) ≤ j.1 → Fcol z j = 0 := fun z j hj => by
    dsimp only [Fcol]
    have hcomm : B.Phi z * actProj (B.actDim (z.1 - z.2)) =
        actProj (B.actDim (z.1 - z.2)) * B.Phi z := by
      have h := B.sigma_comm_actProj z.2 (z.1 - z.2, 0)
      simpa [BundleData.Phi] using h
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    simp [actProj, Matrix.mulVec_diagonal, not_lt.mpr hj]
  have hFcol_cov : ∀ h z, Fcol (Tshift h z) = (B.sigma h z).mulVec (Fcol z) := fun h z => by
    dsimp only [Fcol]
    rw [Tshift_diff, B.Phi_cov, ← Matrix.mulVec_mulVec]
  have hFcol_avg : avgR (fun z => vecSq (Fcol z)) =
      avgR (fun d => if Q d then vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v₀ 1)) else 0) := by
    let F_d : G → ℝ := fun d =>
      if Q d then vecSq ((actProj (B.actDim d) * R d).mulVec (Pi.single v₀ 1)) else 0
    have hpt : ∀ z : G × G, vecSq (Fcol z) = F_d (z.1 - z.2) := fun z => by
      dsimp only [Fcol, xR, F_d]
      rw [vecSq_unitary_mulVec (B.Phi_unitary z)]
      split_ifs
      · rw [Matrix.mulVec_mulVec]
      · simp [vecSq]
    simp_rw [hpt]
    exact avgR_diag_eq F_d
  have hbeta := B.hnondeg Fcol hFcol_bd hFcol_act hFcol_cov

  let g : G × G → ℂ := fun z => Complex.ofReal B.lam * (B.l z ⬝ᵥ Fcol z)
  have hg_eq : ∀ z, g z = lNorm B z ⬝ᵥ (B.Phi z).mulVec (xR (z.1 - z.2)) := fun z => by
    dsimp only [g, Fcol, lNorm]
    have hcomm : B.Phi z * actProj (B.actDim (z.1 - z.2)) =
        actProj (B.actDim (z.1 - z.2)) * B.Phi z := by
      have h := B.sigma_comm_actProj z.2 (z.1 - z.2, 0)
      simpa [BundleData.Phi] using h
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, smul_dotProduct, smul_eq_mul]
    congr 1
    simp only [dotProduct, actProj, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 < B.actDim (z.1 - z.2)
    · simp [hj]
    · simp [hj, B.hl_act z j (not_lt.mp hj)]
  have hbeta_lb : κ ≤ betaVal g := by
    have h1 : B.lam ^ 3 * (q₀ / (2 * (r : ℝ))) ≤ B.lam ^ 3 * avgR (fun z => vecSq (Fcol z)) := by
      rw [hFcol_avg]
      exact mul_le_mul_of_nonneg_left hv₀_lb (pow_nonneg hlam_pos.le 3)
    have h2 : (B.lam ^ 3 * (q₀ / (2 * (r : ℝ)))) ^ 4 ≤ (B.lam ^ 3 * avgR (fun z => vecSq (Fcol z))) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h1 4
    exact hκ.trans (h2.trans hbeta)

  let uTens : (G × G) × (G × G) → Idx4 r → ℂ := fun w =>
    tensor4 (xR (d00 w)) (star (xR (d01 w))) (star (xR (d10 w))) (xR (d11 w))
  have hrect_eq : ∀ w : (G × G) × (G × G),
      rectProd g w.1.1 w.1.2 w.2.1 w.2.2 =
        star ((Gw B w)ᴴ.mulVec (Ccol B w)) ⬝ᵥ uTens w := fun w => by
    have hadj : star ((Gw B w)ᴴ.mulVec (Ccol B w)) ⬝ᵥ uTens w =
        star (Ccol B w) ⬝ᵥ (Gw B w).mulVec (uTens w) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    rw [hadj]
    dsimp only [Ccol, Gw, uTens]
    rw [tensor4Mat_mulVec_tensor4, star_tensor4_dotProduct,
        star_star, star_star, matConj_mulVec_star, matConj_mulVec_star]
    have hst_dot : ∀ a b : Fin r → ℂ, star a ⬝ᵥ star b = star (a ⬝ᵥ b) := fun a b => by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul']
    rw [hst_dot, hst_dot]
    unfold rectProd z00 z01 z10 z11 d00 d01 d10 d11
    rw [hg_eq (w.1.1, w.2.1), hg_eq (w.1.1, w.2.2), hg_eq (w.1.2, w.2.1), hg_eq (w.1.2, w.2.2)]
  have huTens_shift : ∀ h w, uTens (rectShift h w) = uTens w := fun h w => by
    dsimp only [uTens, d00, d01, d10, d11, rectShift]
    simp only [add_sub_add_right_eq_sub]
  have hdiag_eq : ∀ w : (G × G) × (G × G),
      diagAvgRect (fun w => rectProd g w.1.1 w.1.2 w.2.1 w.2.2) w =
        star (psiTens B w) ⬝ᵥ uTens w := fun w => by
    unfold diagAvgRect
    simp_rw [hrect_eq, huTens_shift]
    have hpsi : psiTens B w = Complex.ofReal ((Fintype.card G : ℝ)⁻¹) •
        ∑ h : G, (Gw B (rectShift h w))ᴴ.mulVec (Ccol B (rectShift h w)) := by
      ext k; simp [psiTens, avg, Finset.sum_apply]
    rw [hpsi, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul,
        star_sum, sum_dotProduct, avg]
  have huTens_bd : ∀ w, vecNorm (uTens w) ≤ 1 := fun w => by
    dsimp only [uTens]
    rw [vecNorm_tensor4]
    have hst : ∀ x : Fin r → ℂ, vecNorm (star x) = vecNorm x := fun x => by unfold vecNorm vecSq; simp
    rw [hst, hst]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hxR_bd _) (vecNorm_nonneg _) (hxR_bd _))
      (vecNorm_nonneg _) (hxR_bd _)) (vecNorm_nonneg _) (hxR_bd _)
  have hpt_le : ∀ w : (G × G) × (G × G),
      ‖diagAvgRect (fun w => rectProd g w.1.1 w.1.2 w.2.1 w.2.2) w‖ ^ 2 ≤
        if Q (d00 w) then vecSq ((tensor4Mat (R (d00 w)) 1 1 1).mulVec (psiTens B w)) else 0 := fun w => by
    rw [hdiag_eq w]
    by_cases hQ0 : Q (d00 w)
    · rw [if_pos hQ0]
      let R0 : Matrix (Idx4 r) (Idx4 r) ℂ := tensor4Mat (R (d00 w)) 1 1 1
      have hR0_herm : R0ᴴ = R0 := by
        dsimp only [R0]
        rw [tensor4Mat_conjTranspose, (hR (d00 w)).isHermitian.eq, Matrix.conjTranspose_one]
      have hR0_u : R0.mulVec (uTens w) = uTens w := by
        dsimp only [R0, uTens]
        rw [tensor4Mat_mulVec_tensor4, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
        congr 1
        dsimp only [xR]; rw [if_pos hQ0, Matrix.mulVec_mulVec, (hR (d00 w)).mul_self]
      have hdot : star (psiTens B w) ⬝ᵥ uTens w = star (R0.mulVec (psiTens B w)) ⬝ᵥ uTens w := by
        rw [Matrix.star_mulVec, hR0_herm, ← Matrix.dotProduct_mulVec, hR0_u]
      rw [hdot]
      have hcs := norm_dotProduct_le_vecNorm (star (R0.mulVec (psiTens B w))) (uTens w)
      have hst : vecNorm (star (R0.mulVec (psiTens B w))) = vecNorm (R0.mulVec (psiTens B w)) := by
        unfold vecNorm vecSq; simp
      rw [hst] at hcs
      have hle : ‖star (R0.mulVec (psiTens B w)) ⬝ᵥ uTens w‖ ≤ vecNorm (R0.mulVec (psiTens B w)) := by
        calc _ ≤ vecNorm (R0.mulVec (psiTens B w)) * vecNorm (uTens w) := hcs
          _ ≤ vecNorm (R0.mulVec (psiTens B w)) * 1 :=
              mul_le_mul_of_nonneg_left (huTens_bd w) (vecNorm_nonneg _)
          _ = vecNorm (R0.mulVec (psiTens B w)) := mul_one _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [vecNorm_sq] at hsq
    · rw [if_neg hQ0]
      have hx0 : xR (d00 w) = 0 := by dsimp only [xR]; rw [if_neg hQ0]
      have hu0 : uTens w = 0 := by
        ext k; dsimp only [uTens, tensor4]; rw [hx0]; simp
      rw [hu0, dotProduct_zero, norm_zero]; norm_num
  rw [betaVal_eq_l2Sq_diagAvg] at hbeta_lb
  exact hbeta_lb.trans (avgR_mono hpt_le)

private lemma detector_trace_term_bound
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r K : ℕ} {ζ : ℝ}
    (B : BundleData f δ r ζ)
    (Q : G → Prop) (R : G → Matrix (Fin r) (Fin r) ℂ) (hR : ∀ d, IsRank2Proj (R d))
    {ν : ℝ}
    (hdet : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, TestClass K X →
      avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B X d)) else 0) ≤ ν)
    (Bblk : G → Matrix (Fin r) (Fin r) ℂ)
    (hBblk_R : ∀ d, R d * Bblk d * R d = Bblk d)
    (hBblk_tr : ∀ d, (Bblk d).trace = 0)
    (hBblk_bd : ∀ d, frobNorm (Bblk d) ≤ 1)
    (h : G × G → ℂ) (hh_bd : ∀ z, ‖h z‖ ≤ 1) (hh_step : IsStep (K ^ 3) h)
    (v w : G → ℂ) (hv_bd : ∀ a, ‖v a‖ ≤ 1) (hw_bd : ∀ b, ‖w b‖ ≤ 1)
    (k l : Fin r) :
    ‖avg (fun d : G => if Q d then
        avg (fun y : G =>
          h (d + y, y) * v (d + y) * w y *
          (Bblk d * ((B.Phi (d + y, y))ᴴ * matUnit k l * B.Phi (d + y, y))).trace)
      else 0)‖ ≤ 2 * ν := by
  let H : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => (h z * v z.1 * w z.2) • matUnit k l
  let Xre : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => hermRe (H z)
  let Xim : G × G → Matrix (Fin r) (Fin r) ℂ := fun z => hermIm (H z)
  have hXre : TestClass K Xre := ⟨h, v, w, k, l, false, hh_bd, hh_step, hv_bd, hw_bd, rfl⟩
  have hXim : TestClass K Xim := ⟨h, v, w, k, l, true, hh_bd, hh_step, hv_bd, hw_bd, rfl⟩
  have hH_decomp : ∀ z, H z = Xre z + Complex.I • Xim z := fun z => (hermRe_add_I_hermIm (H z)).symm
  have hinner : ∀ d : G,
      avg (fun y : G =>
        h (d + y, y) * v (d + y) * w y *
        (Bblk d * ((B.Phi (d + y, y))ᴴ * matUnit k l * B.Phi (d + y, y))).trace) =
      (Bblk d * tracelessComp (R d) (VField B H d)).trace := fun d => by
    rw [trace_mul_tracelessComp_eq (hR d) (hBblk_R d) (hBblk_tr d), VField_eq_avg_Phi]
    have htr_avg : ∀ M : G → Matrix (Fin r) (Fin r) ℂ,
        (Bblk d * Matrix.of (fun i j => avg (fun y : G => M y i j))).trace =
          avg (fun y : G => (Bblk d * M y).trace) := fun M => by
      have hM : Matrix.of (fun i j => avg (fun y : G => M y i j)) =
          Complex.ofReal ((Fintype.card G : ℝ)⁻¹) • ∑ y : G, M y := by
        ext i j; simp [avg, Matrix.sum_apply]
      rw [hM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum, avg]
    rw [htr_avg]
    congr 1; ext y
    dsimp only [H]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hpt : ∀ d : G,
      ‖if Q d then avg (fun y : G =>
          h (d + y, y) * v (d + y) * w y *
          (Bblk d * ((B.Phi (d + y, y))ᴴ * matUnit k l * B.Phi (d + y, y))).trace) else 0‖ ≤
      (if Q d then frobNorm (tracelessComp (R d) (VField B Xre d)) else 0) +
      (if Q d then frobNorm (tracelessComp (R d) (VField B Xim d)) else 0) := fun d => by
    split_ifs with hQd
    · rw [hinner d]
      have hVH : VField B H d = VField B Xre d + Complex.I • VField B Xim d := by
        have hf : H = fun z => Xre z + Complex.I • Xim z := funext hH_decomp
        rw [hf, VField_add, VField_smul]
      rw [hVH, tracelessComp_add, tracelessComp_smul]
      calc ‖(Bblk d * (tracelessComp (R d) (VField B Xre d) +
              Complex.I • tracelessComp (R d) (VField B Xim d))).trace‖
          ≤ frobNorm (Bblk d) * frobNorm (tracelessComp (R d) (VField B Xre d) +
              Complex.I • tracelessComp (R d) (VField B Xim d)) := norm_trace_mul_le _ _
        _ ≤ 1 * (frobNorm (tracelessComp (R d) (VField B Xre d)) +
              frobNorm (Complex.I • tracelessComp (R d) (VField B Xim d))) :=
            mul_le_mul (hBblk_bd d) (frobNorm_add_le _ _) (frobNorm_nonneg _) (by norm_num)
        _ = frobNorm (tracelessComp (R d) (VField B Xre d)) +
              frobNorm (tracelessComp (R d) (VField B Xim d)) := by
            rw [one_mul, frobNorm_smul, Complex.norm_I, one_mul]
    · simp
  calc ‖avg (fun d : G => if Q d then _ else 0)‖
      ≤ avgR (fun d : G => ‖if Q d then _ else 0‖) := norm_avg_le _
    _ ≤ avgR (fun d : G =>
          (if Q d then frobNorm (tracelessComp (R d) (VField B Xre d)) else 0) +
          (if Q d then frobNorm (tracelessComp (R d) (VField B Xim d)) else 0)) := avgR_mono hpt
    _ = avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B Xre d)) else 0) +
          avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B Xim d)) else 0) :=
        avgR_add _ _
    _ ≤ ν + ν := add_le_add (hdet Xre hXre) (hdet Xim hXim)
    _ = 2 * ν := by ring

lemma frobSq_tracelessComp_blockOf_le {r : ℕ} {R : Matrix (Fin r) (Fin r) ℂ} (hR : IsRank2Proj R)
    (Y : Matrix (Idx3 r) (Idx3 r) ℂ) (α β : Fin r × Fin r) :
    frobSq (tracelessComp R (blockOf Y α β)) ≤ frobSq Y := by
  calc frobSq (tracelessComp R (blockOf Y α β))
      ≤ frobSq (blockOf Y α β) := frobSq_tracelessComp_le hR _
    _ ≤ ∑ β' : Fin r × Fin r, frobSq (blockOf Y α β') :=
        Finset.single_le_sum (f := fun β' => frobSq (blockOf Y α β'))
          (fun _ _ => frobSq_nonneg _) (Finset.mem_univ β)
    _ ≤ ∑ α' : Fin r × Fin r, ∑ β' : Fin r × Fin r, frobSq (blockOf Y α' β') :=
        Finset.single_le_sum (f := fun α' => ∑ β' : Fin r × Fin r, frobSq (blockOf Y α' β'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => frobSq_nonneg _) (Finset.mem_univ α)
    _ = frobSq Y := (frobSq_eq_sum_blocks Y).symm

lemma entry_norm_le_frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (i : ι) (j : κ) : ‖A i j‖ ≤ frobNorm A := by
  have hsq : ‖A i j‖ ^ 2 ≤ frobSq A := by
    unfold frobSq
    calc ‖A i j‖ ^ 2
        ≤ ∑ j' : κ, ‖A i j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖A i j'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : ι, ∑ j' : κ, ‖A i' j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j' : κ, ‖A i' j'‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le hsq

private lemma detector_pairing_01
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r K : ℕ} {ζ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ)
    (B : BundleData f δ r ζ)
    (P : G → Fin K) (tbl : Fin K → Fin K → Fin K → Fin K → Idx4 r → ℂ)
    {ε : ℝ}
    (hF0_bd : ∀ w : (G × G) × (G × G), vecNorm (tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)) ≤ 1)
    (hF0_err : Real.sqrt (avgR (fun w : (G × G) × (G × G) =>
      vecSq (Ftens B w - tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)))) ≤ ε)
    (Q : G → Prop) (R : G → Matrix (Fin r) (Fin r) ℂ) (hR : ∀ d, IsRank2Proj (R d))
    {ν : ℝ}
    (hdet : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, TestClass K X →
      avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B X d)) else 0) ≤ ν) :
    avgR (fun w : (G × G) × (G × G) =>
      if Q (d00 w) then frobSq (blockProj (R (d00 w)) (Gamma01 (psiTens B w))) else 0) ≤
        2 * ε + 2 * (r : ℝ) ^ 10 * ν := by
  let F0 : (G × G) × (G × G) → Idx4 r → ℂ := fun w => tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)
  let U01 : (G × G) × (G × G) → Matrix (Idx3 r) (Idx3 r) ℂ := fun w =>
    tensor3Mat (B.Phi (z00 w)) (matConj (B.Phi (z10 w))) (B.Phi (z11 w))
  have hU01_u : ∀ w, U01 w ∈ Matrix.unitaryGroup (Idx3 r) ℂ := fun w =>
    tensor3Mat_unitary (B.Phi_unitary _) (matConj_unitary (B.Phi_unitary _)) (B.Phi_unitary _)
  have hGF : ∀ w, Gamma01 (Ftens B w) = U01 w * Gamma01 (psiTens B w) * (U01 w)ᴴ := fun w =>
    Gamma01_tensor4Mat_mulVec (matConj_unitary (B.Phi_unitary _)) (psiTens B w)
  have hP_bd : ∀ w, frobNorm (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ) ≤ 1 := fun w => by
    rw [frobNorm_mul_unitary _ (unitary_conjTranspose_mem (hU01_u w)), frobNorm_unitary_mul (hU01_u w)]
    calc frobNorm (blockProj (R (d00 w)) (Gamma01 (psiTens B w)))
        ≤ frobNorm (Gamma01 (psiTens B w)) := Real.sqrt_le_sqrt (frobSq_blockProj_le (hR _) _)
      _ ≤ vecSq (psiTens B w) := frobNorm_Gamma01_le _
      _ ≤ 1 := by
          rw [← vecNorm_sq]
          nlinarith [psiTens_vecNorm_le_one hδ B w, vecNorm_nonneg (psiTens B w)]

  have hstepA : avgR (fun w => if Q (d00 w) then frobSq (blockProj (R (d00 w)) (Gamma01 (psiTens B w))) else 0) ≤
      2 * ε + ‖avg (fun w => if Q (d00 w) then
        ((Gamma01 (F0 w))ᴴ * (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace
      else 0)‖ := by
    have hsplit : ∀ w,
        (if Q (d00 w) then frobSq (blockProj (R (d00 w)) (Gamma01 (psiTens B w))) else 0) =
        (if Q (d00 w) then
          ((Gamma01 (Ftens B w) - Gamma01 (F0 w))ᴴ *
            (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace.re else 0) +
        (if Q (d00 w) then
          ((Gamma01 (F0 w))ᴴ *
            (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace.re else 0) := fun w => by
      split_ifs with hQd
      · rw [← trace_conj_unitary_blockProj (hR (d00 w)) (hU01_u w) (Gamma01 (psiTens B w)), ← hGF w]
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]; ring
      · simp
    simp_rw [hsplit]
    rw [avgR_add]
    have hpart1 : avgR (fun w => if Q (d00 w) then
          ((Gamma01 (Ftens B w) - Gamma01 (F0 w))ᴴ *
            (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace.re else 0) ≤ 2 * ε := by
      calc avgR (fun w => if Q (d00 w) then _ else 0)
          ≤ avgR (fun w => 2 * vecNorm (Ftens B w - F0 w)) := by
            refine avgR_mono fun w => ?_
            split_ifs
            · calc ((Gamma01 (Ftens B w) - Gamma01 (F0 w))ᴴ *
                      (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace.re
                  ≤ ‖((Gamma01 (Ftens B w) - Gamma01 (F0 w))ᴴ *
                      (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace‖ :=
                    Complex.re_le_norm _
                _ ≤ frobNorm (Gamma01 (Ftens B w) - Gamma01 (F0 w)) *
                      frobNorm (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ) :=
                    norm_trace_conjTranspose_mul_le _ _
                _ ≤ ((vecNorm (Ftens B w) + vecNorm (F0 w)) * vecNorm (Ftens B w - F0 w)) * 1 :=
                    mul_le_mul (frobNorm_Gamma01_sub_le _ _) (hP_bd w) (frobNorm_nonneg _)
                      (mul_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (vecNorm_nonneg _))
                _ ≤ 2 * vecNorm (Ftens B w - F0 w) := by
                    rw [mul_one]
                    exact mul_le_mul_of_nonneg_right
                      (by linarith [Ftens_vecNorm_le_one hδ B w, hF0_bd w]) (vecNorm_nonneg _)
            · exact mul_nonneg (by norm_num) (vecNorm_nonneg _)
        _ = 2 * avgR (fun w => vecNorm (Ftens B w - F0 w)) := avgR_mul_left 2 _
        _ ≤ 2 * Real.sqrt (avgR (fun w => vecSq (Ftens B w - F0 w))) :=
            mul_le_mul_of_nonneg_left (avgR_vecNorm_le_sqrt _) (by norm_num)
        _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hF0_err (by norm_num)
    have hpart2 : avgR (fun w => if Q (d00 w) then
          ((Gamma01 (F0 w))ᴴ * (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace.re else 0) ≤
        ‖avg (fun w => if Q (d00 w) then
          ((Gamma01 (F0 w))ᴴ * (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace else 0)‖ := by
      have hre : avgR (fun w => if Q (d00 w) then
            ((Gamma01 (F0 w))ᴴ * (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace.re else 0) =
          (avg (fun w => if Q (d00 w) then
            ((Gamma01 (F0 w))ᴴ * (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace else 0)).re := by
        rw [avg_re]; congr 1; ext w; split_ifs <;> simp
      rw [hre]; exact Complex.re_le_norm _
    linarith

  let e01 : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
    { toFun := fun p => ((p.2.1 + p.2.2, p.2.2 + p.1.1), (p.2.2, p.2.2 + p.1.2))
      invFun := fun w => ((w.1.2 - w.2.1, w.2.2 - w.2.1), (w.1.1 - w.2.1, w.2.1))
      left_inv := fun ⟨⟨s, t⟩, ⟨d, y⟩⟩ => by
        ext <;> simp
      right_inv := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ => by
        ext <;> simp [add_comm] }
  let eK3 : Fin K × (Fin K × Fin K) ≃ Fin (K ^ 3) :=
    (Fintype.equivFin (Fin K × (Fin K × Fin K))).trans (finCongr (by simp; ring))
  have hK_le : K ≤ K ^ 3 := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * (K * K) := Nat.mul_le_mul_left K (by nlinarith)
      _ = K ^ 3 := by ring
  let I10 := (Fin r × Fin r) × ((Fin r × Fin r) × (Fin r × Fin r)) × ((Fin r × Fin r) × (Fin r × Fin r))
  have hcard10 : (Fintype.card I10 : ℝ) = (r : ℝ) ^ 10 := by
    dsimp only [I10]; simp [Fintype.card_prod]; ring
  let summand : I10 → (G × G) × (G × G) → ℂ := fun idx w =>
    let u := idx.1.1; let v := idx.1.2
    let ρ := idx.2.1.1; let σ := idx.2.1.2
    let α := idx.2.2.1; let β := idx.2.2.2
    let A := matConj (B.Phi (z10 w)); let C := B.Phi (z11 w)
    if Q (d00 w) then
      star (Gamma01 (F0 w) (u, ρ) (v, σ)) *
      (A ρ.1 α.1 * C ρ.2 α.2 * star (A σ.1 β.1) * star (C σ.2 β.2)) *
      (tracelessComp (R (d00 w)) (blockOf (Gamma01 (psiTens B w)) α β) *
        ((B.Phi (z00 w))ᴴ * matUnit v u * B.Phi (z00 w))).trace
    else 0
  have hexp_w : ∀ w, (if Q (d00 w) then
      ((Gamma01 (F0 w))ᴴ * (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace
    else 0) = ∑ idx : I10, summand idx w := fun w => by
    by_cases hQd : Q (d00 w)
    · rw [if_pos hQd]
      dsimp only [U01]
      rw [trace_expand_tensor3]
      dsimp only [I10, summand]
      simp_rw [if_pos hQd]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rfl
    · rw [if_neg hQd]
      symm; exact Finset.sum_eq_zero fun idx _ => by dsimp only [summand]; rw [if_neg hQd]
  have hterm_bd : ∀ idx : I10, ‖avg (fun w => summand idx w)‖ ≤ 2 * ν := fun idx => by
    let u := idx.1.1; let v := idx.1.2
    let ρ := idx.2.1.1; let σ := idx.2.1.2
    let α := idx.2.2.1; let β := idx.2.2.2
    rw [← avg_equiv e01 (fun w => summand idx w), avg_prod]
    calc ‖avg (fun st : G × G => avg (fun dy : G × G => summand idx (e01 (st, dy))))‖
        ≤ avgR (fun st : G × G => ‖avg (fun dy : G × G => summand idx (e01 (st, dy)))‖) :=
          norm_avg_le _
      _ ≤ 2 * ν := avgR_le_const fun ⟨s, t⟩ => by
          rw [avg_prod]
          let w0 : G → (G × G) × (G × G) := fun d => ((d, s), (0, t))
          let Bblk : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
            tracelessComp (R d) (blockOf (Gamma01 (psiTens B (w0 d))) α β)
          let h_fn : G × G → ℂ := fun z =>
            star (Gamma01 (tbl (P z.1) (P (z.2 + s)) (P z.2) (P (z.2 + t))) (u, ρ) (v, σ))
          let w_fn : G → ℂ := fun y =>
            let A := matConj (B.Phi (y + s, y)); let C := B.Phi (y + s, y + t)
            A ρ.1 α.1 * C ρ.2 α.2 * star (A σ.1 β.1) * star (C σ.2 β.2)
          have hsh : ∀ d y : G, e01 ((s, t), (d, y)) = rectShift y (w0 d) := fun d y => by
            ext <;> simp [e01, w0, rectShift, add_comm]
          have hmatch : ∀ d : G,
              avg (fun y : G => summand idx (e01 ((s, t), (d, y)))) =
                if Q d then
                  avg (fun y : G => h_fn (d + y, y) * 1 * w_fn y *
                    (Bblk d * ((B.Phi (d + y, y))ᴴ * matUnit v u * B.Phi (d + y, y))).trace)
                else 0 := fun d => by
            have hd00 : ∀ y : G, d00 (e01 ((s, t), (d, y))) = d := fun y => by
              simp [e01, d00]
            by_cases hQd : Q d
            · rw [if_pos hQd]
              congr 1; ext y
              dsimp only [summand]
              rw [hd00 y, if_pos hQd, hsh d y, psiTens_rectShift]
              have hz00 : z00 (rectShift y (w0 d)) = (d + y, y) := by simp [z00, w0, rectShift]
              have hz10 : z10 (rectShift y (w0 d)) = (y + s, y) := by simp [z10, w0, rectShift, add_comm]
              have hz11 : z11 (rectShift y (w0 d)) = (y + s, y + t) := by simp [z11, w0, rectShift, add_comm]
              rw [hz00, hz10, hz11]
              dsimp only [h_fn, w_fn, Bblk, F0, w0, rectShift]
              simp only [zero_add, add_comm s y, add_comm t y, mul_one]
              rfl
            · rw [if_neg hQd]
              have h0 : (fun y : G => summand idx (e01 ((s, t), (d, y)))) = fun _ => 0 := by
                ext y; dsimp only [summand]; rw [hd00 y, if_neg hQd]
              rw [h0]; exact avg_const 0
          simp_rw [hmatch]
          have hBblk_bd : ∀ d, frobNorm (Bblk d) ≤ 1 := fun d => by
            dsimp only [Bblk]
            calc frobNorm (tracelessComp (R d) (blockOf (Gamma01 (psiTens B (w0 d))) α β))
                ≤ frobNorm (Gamma01 (psiTens B (w0 d))) :=
                  Real.sqrt_le_sqrt (frobSq_tracelessComp_blockOf_le (hR d) _ α β)
              _ ≤ vecSq (psiTens B (w0 d)) := frobNorm_Gamma01_le _
              _ ≤ 1 := by rw [← vecNorm_sq]; nlinarith [psiTens_vecNorm_le_one hδ B (w0 d), vecNorm_nonneg (psiTens B (w0 d))]
          have hh_bd : ∀ z : G × G, ‖h_fn z‖ ≤ 1 := fun ⟨x, y⟩ => by
            dsimp only [h_fn]
            rw [norm_star]
            let w' : (G × G) × (G × G) := ((x, y + s), (y, y + t))
            calc ‖Gamma01 (F0 w') (u, ρ) (v, σ)‖
                ≤ frobNorm (Gamma01 (F0 w')) := entry_norm_le_frobNorm _ _ _
              _ ≤ vecSq (F0 w') := frobNorm_Gamma01_le _
              _ ≤ 1 := by rw [← vecNorm_sq]; nlinarith [hF0_bd w', vecNorm_nonneg (F0 w')]
          have hh_step : IsStep (K ^ 3) h_fn := by
            refine ⟨fun x => ⟨(P x).1, lt_of_lt_of_le (P x).2 hK_le⟩,
                    fun y => eK3 (P y, (P (y + s), P (y + t))),
                    fun i j =>
                      if hi : i.1 < K then
                        let c := eK3.symm j
                        star (Gamma01 (tbl ⟨i.1, hi⟩ c.2.1 c.1 c.2.2) (u, ρ) (v, σ))
                      else 0,
                    fun x y => ?_⟩
            dsimp only [h_fn]
            rw [dif_pos (P x).2, Equiv.symm_apply_apply]
          have hw_bd : ∀ y : G, ‖w_fn y‖ ≤ 1 := fun y => by
            dsimp only [w_fn]
            have hA := matConj_unitary (B.Phi_unitary (y + s, y))
            have hC := B.Phi_unitary (y + s, y + t)
            simp only [norm_mul, norm_star]
            exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (entry_norm_le_one_of_unitary hA _ _)
              (norm_nonneg _) (entry_norm_le_one_of_unitary hC _ _))
              (norm_nonneg _) (entry_norm_le_one_of_unitary hA _ _))
              (norm_nonneg _) (entry_norm_le_one_of_unitary hC _ _)
          exact detector_trace_term_bound B Q R hR hdet Bblk
            (fun d => by dsimp only [Bblk]; rw [tracelessComp_mul_left (hR d), tracelessComp_mul_right (hR d)])
            (fun d => tracelessComp_trace (hR d) _) hBblk_bd h_fn hh_bd hh_step
            (fun _ => 1) w_fn (fun _ => by simp) hw_bd v u
  have havg_sum : ‖avg (fun w => if Q (d00 w) then
        ((Gamma01 (F0 w))ᴴ * (U01 w * blockProj (R (d00 w)) (Gamma01 (psiTens B w)) * (U01 w)ᴴ)).trace
      else 0)‖ ≤ 2 * (r : ℝ) ^ 10 * ν := by
    simp_rw [hexp_w]
    have hpull : avg (fun w => ∑ idx : I10, summand idx w) = ∑ idx : I10, avg (fun w => summand idx w) := by
      unfold avg; rw [Finset.sum_comm, Finset.mul_sum]
    rw [hpull]
    calc ‖∑ idx : I10, avg (fun w => summand idx w)‖
        ≤ ∑ idx : I10, ‖avg (fun w => summand idx w)‖ := norm_sum_le _ _
      _ ≤ ∑ _idx : I10, (2 * ν) := Finset.sum_le_sum fun idx _ => hterm_bd idx
      _ = (Fintype.card I10 : ℝ) * (2 * ν) := by simp
      _ = 2 * (r : ℝ) ^ 10 * ν := by rw [hcard10]; ring
  linarith

private lemma detector_pairing_10
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r K : ℕ} {ζ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ)
    (B : BundleData f δ r ζ)
    (P : G → Fin K) (tbl : Fin K → Fin K → Fin K → Fin K → Idx4 r → ℂ)
    {ε : ℝ}
    (hF0_bd : ∀ w : (G × G) × (G × G), vecNorm (tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)) ≤ 1)
    (hF0_err : Real.sqrt (avgR (fun w : (G × G) × (G × G) =>
      vecSq (Ftens B w - tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)))) ≤ ε)
    (Q : G → Prop) (R : G → Matrix (Fin r) (Fin r) ℂ) (hR : ∀ d, IsRank2Proj (R d))
    {ν : ℝ}
    (hdet : ∀ X : G × G → Matrix (Fin r) (Fin r) ℂ, TestClass K X →
      avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B X d)) else 0) ≤ ν) :
    avgR (fun w : (G × G) × (G × G) =>
      if Q (d00 w) then frobSq (blockProj (R (d00 w)) (Gamma10 (psiTens B w))) else 0) ≤
        2 * ε + 2 * (r : ℝ) ^ 10 * ν := by
  let F0 : (G × G) × (G × G) → Idx4 r → ℂ := fun w => tbl (P w.1.1) (P w.1.2) (P w.2.1) (P w.2.2)
  let U10 : (G × G) × (G × G) → Matrix (Idx3 r) (Idx3 r) ℂ := fun w =>
    tensor3Mat (B.Phi (z00 w)) (matConj (B.Phi (z01 w))) (B.Phi (z11 w))
  have hU10_u : ∀ w, U10 w ∈ Matrix.unitaryGroup (Idx3 r) ℂ := fun w =>
    tensor3Mat_unitary (B.Phi_unitary _) (matConj_unitary (B.Phi_unitary _)) (B.Phi_unitary _)
  have hGF : ∀ w, Gamma10 (Ftens B w) = U10 w * Gamma10 (psiTens B w) * (U10 w)ᴴ := fun w =>
    Gamma10_tensor4Mat_mulVec (matConj_unitary (B.Phi_unitary _)) (psiTens B w)
  have hP_bd : ∀ w, frobNorm (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ) ≤ 1 := fun w => by
    rw [frobNorm_mul_unitary _ (unitary_conjTranspose_mem (hU10_u w)), frobNorm_unitary_mul (hU10_u w)]
    calc frobNorm (blockProj (R (d00 w)) (Gamma10 (psiTens B w)))
        ≤ frobNorm (Gamma10 (psiTens B w)) := Real.sqrt_le_sqrt (frobSq_blockProj_le (hR _) _)
      _ ≤ vecSq (psiTens B w) := frobNorm_Gamma10_le _
      _ ≤ 1 := by
          rw [← vecNorm_sq]
          nlinarith [psiTens_vecNorm_le_one hδ B w, vecNorm_nonneg (psiTens B w)]
  have hstepA : avgR (fun w => if Q (d00 w) then frobSq (blockProj (R (d00 w)) (Gamma10 (psiTens B w))) else 0) ≤
      2 * ε + ‖avg (fun w => if Q (d00 w) then
        ((Gamma10 (F0 w))ᴴ * (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace
      else 0)‖ := by
    have hsplit : ∀ w,
        (if Q (d00 w) then frobSq (blockProj (R (d00 w)) (Gamma10 (psiTens B w))) else 0) =
        (if Q (d00 w) then
          ((Gamma10 (Ftens B w) - Gamma10 (F0 w))ᴴ *
            (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace.re else 0) +
        (if Q (d00 w) then
          ((Gamma10 (F0 w))ᴴ *
            (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace.re else 0) := fun w => by
      split_ifs with hQd
      · rw [← trace_conj_unitary_blockProj (hR (d00 w)) (hU10_u w) (Gamma10 (psiTens B w)), ← hGF w]
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]; ring
      · simp
    simp_rw [hsplit]
    rw [avgR_add]
    have hpart1 : avgR (fun w => if Q (d00 w) then
          ((Gamma10 (Ftens B w) - Gamma10 (F0 w))ᴴ *
            (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace.re else 0) ≤ 2 * ε := by
      calc avgR (fun w => if Q (d00 w) then _ else 0)
          ≤ avgR (fun w => 2 * vecNorm (Ftens B w - F0 w)) := by
            refine avgR_mono fun w => ?_
            split_ifs
            · calc ((Gamma10 (Ftens B w) - Gamma10 (F0 w))ᴴ *
                      (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace.re
                  ≤ ‖((Gamma10 (Ftens B w) - Gamma10 (F0 w))ᴴ *
                      (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace‖ :=
                    Complex.re_le_norm _
                _ ≤ frobNorm (Gamma10 (Ftens B w) - Gamma10 (F0 w)) *
                      frobNorm (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ) :=
                    norm_trace_conjTranspose_mul_le _ _
                _ ≤ ((vecNorm (Ftens B w) + vecNorm (F0 w)) * vecNorm (Ftens B w - F0 w)) * 1 :=
                    mul_le_mul (frobNorm_Gamma10_sub_le _ _) (hP_bd w) (frobNorm_nonneg _)
                      (mul_nonneg (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (vecNorm_nonneg _))
                _ ≤ 2 * vecNorm (Ftens B w - F0 w) := by
                    rw [mul_one]
                    exact mul_le_mul_of_nonneg_right
                      (by linarith [Ftens_vecNorm_le_one hδ B w, hF0_bd w]) (vecNorm_nonneg _)
            · exact mul_nonneg (by norm_num) (vecNorm_nonneg _)
        _ = 2 * avgR (fun w => vecNorm (Ftens B w - F0 w)) := avgR_mul_left 2 _
        _ ≤ 2 * Real.sqrt (avgR (fun w => vecSq (Ftens B w - F0 w))) :=
            mul_le_mul_of_nonneg_left (avgR_vecNorm_le_sqrt _) (by norm_num)
        _ ≤ 2 * ε := mul_le_mul_of_nonneg_left hF0_err (by norm_num)
    have hpart2 : avgR (fun w => if Q (d00 w) then
          ((Gamma10 (F0 w))ᴴ * (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace.re else 0) ≤
        ‖avg (fun w => if Q (d00 w) then
          ((Gamma10 (F0 w))ᴴ * (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace else 0)‖ := by
      have hre : avgR (fun w => if Q (d00 w) then
            ((Gamma10 (F0 w))ᴴ * (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace.re else 0) =
          (avg (fun w => if Q (d00 w) then
            ((Gamma10 (F0 w))ᴴ * (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace else 0)).re := by
        rw [avg_re]; congr 1; ext w; split_ifs <;> simp
      rw [hre]; exact Complex.re_le_norm _
    linarith

  let e10 : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
    { toFun := fun p => ((p.2.1 + p.2.2, (p.2.1 + p.2.2) + p.1.1), (p.2.2, (p.2.1 + p.2.2) + p.1.2))
      invFun := fun w => ((w.1.2 - w.1.1, w.2.2 - w.1.1), (w.1.1 - w.2.1, w.2.1))
      left_inv := fun ⟨⟨s, t⟩, ⟨d, y⟩⟩ => by ext <;> simp
      right_inv := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ => by ext <;> simp [add_comm] }
  let eK3 : Fin K × (Fin K × Fin K) ≃ Fin (K ^ 3) :=
    (Fintype.equivFin (Fin K × (Fin K × Fin K))).trans (finCongr (by simp; ring))
  have hK_le : K ≤ K ^ 3 := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * (K * K) := Nat.mul_le_mul_left K (by nlinarith)
      _ = K ^ 3 := by ring
  let I10 := (Fin r × Fin r) × ((Fin r × Fin r) × (Fin r × Fin r)) × ((Fin r × Fin r) × (Fin r × Fin r))
  have hcard10 : (Fintype.card I10 : ℝ) = (r : ℝ) ^ 10 := by
    dsimp only [I10]; simp [Fintype.card_prod]; ring
  let summand : I10 → (G × G) × (G × G) → ℂ := fun idx w =>
    let u := idx.1.1; let v := idx.1.2
    let ρ := idx.2.1.1; let σ := idx.2.1.2
    let α := idx.2.2.1; let β := idx.2.2.2
    let A := matConj (B.Phi (z01 w)); let C := B.Phi (z11 w)
    if Q (d00 w) then
      star (Gamma10 (F0 w) (u, ρ) (v, σ)) *
      (A ρ.1 α.1 * C ρ.2 α.2 * star (A σ.1 β.1) * star (C σ.2 β.2)) *
      (tracelessComp (R (d00 w)) (blockOf (Gamma10 (psiTens B w)) α β) *
        ((B.Phi (z00 w))ᴴ * matUnit v u * B.Phi (z00 w))).trace
    else 0
  have hexp_w : ∀ w, (if Q (d00 w) then
      ((Gamma10 (F0 w))ᴴ * (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace
    else 0) = ∑ idx : I10, summand idx w := fun w => by
    by_cases hQd : Q (d00 w)
    · rw [if_pos hQd]
      dsimp only [U10]
      rw [trace_expand_tensor3]
      dsimp only [I10, summand]
      simp_rw [if_pos hQd]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rfl
    · rw [if_neg hQd]
      symm; exact Finset.sum_eq_zero fun idx _ => by dsimp only [summand]; rw [if_neg hQd]
  have hterm_bd : ∀ idx : I10, ‖avg (fun w => summand idx w)‖ ≤ 2 * ν := fun idx => by
    let u := idx.1.1; let v := idx.1.2
    let ρ := idx.2.1.1; let σ := idx.2.1.2
    let α := idx.2.2.1; let β := idx.2.2.2
    rw [← avg_equiv e10 (fun w => summand idx w), avg_prod]
    calc ‖avg (fun st : G × G => avg (fun dy : G × G => summand idx (e10 (st, dy))))‖
        ≤ avgR (fun st : G × G => ‖avg (fun dy : G × G => summand idx (e10 (st, dy)))‖) :=
          norm_avg_le _
      _ ≤ 2 * ν := avgR_le_const fun ⟨s, t⟩ => by
          rw [avg_prod]
          let w0 : G → (G × G) × (G × G) := fun d => ((d, d + s), (0, d + t))
          let Bblk : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
            tracelessComp (R d) (blockOf (Gamma10 (psiTens B (w0 d))) α β)
          let h_fn : G × G → ℂ := fun z =>
            star (Gamma10 (tbl (P z.1) (P (z.1 + s)) (P z.2) (P (z.1 + t))) (u, ρ) (v, σ))
          let v_fn : G → ℂ := fun x =>
            let A := matConj (B.Phi (x, x + t)); let C := B.Phi (x + s, x + t)
            A ρ.1 α.1 * C ρ.2 α.2 * star (A σ.1 β.1) * star (C σ.2 β.2)
          have hsh : ∀ d y : G, e10 ((s, t), (d, y)) = rectShift y (w0 d) := fun d y => by
            refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
              (simp only [e10, w0, rectShift, Equiv.coe_fn_mk, zero_add]; try abel)
          have hmatch : ∀ d : G,
              avg (fun y : G => summand idx (e10 ((s, t), (d, y)))) =
                if Q d then
                  avg (fun y : G => h_fn (d + y, y) * v_fn (d + y) * 1 *
                    (Bblk d * ((B.Phi (d + y, y))ᴴ * matUnit v u * B.Phi (d + y, y))).trace)
                else 0 := fun d => by
            have hd00 : ∀ y : G, d00 (e10 ((s, t), (d, y))) = d := fun y => by
              simp [e10, d00]
            by_cases hQd : Q d
            · rw [if_pos hQd]
              congr 1; ext y
              dsimp only [summand]
              rw [hd00 y, if_pos hQd, hsh d y, psiTens_rectShift]
              have hz00 : z00 (rectShift y (w0 d)) = (d + y, y) := by simp [z00, w0, rectShift]
              have hz01 : z01 (rectShift y (w0 d)) = (d + y, (d + y) + t) :=
                Prod.ext (by simp [z01, w0, rectShift]) (by simp only [z01, w0, rectShift]; abel)
              have hz11 : z11 (rectShift y (w0 d)) = ((d + y) + s, (d + y) + t) := by
                ext <;> simp only [z11, w0, rectShift] <;> abel
              rw [hz00, hz01, hz11]
              have hF0_eq : F0 (rectShift y (w0 d)) =
                  tbl (P (d + y)) (P ((d + y) + s)) (P y) (P ((d + y) + t)) := by
                dsimp only [F0, w0, rectShift]
                have h1 : d + s + y = d + y + s := by abel
                have h2 : d + t + y = d + y + t := by abel
                rw [h1, h2, zero_add]
              rw [hF0_eq]
              dsimp only [h_fn, v_fn, Bblk]
              simp only [mul_one]
              rfl
            · rw [if_neg hQd]
              have h0 : (fun y : G => summand idx (e10 ((s, t), (d, y)))) = fun _ => 0 := by
                ext y; dsimp only [summand]; rw [hd00 y, if_neg hQd]
              rw [h0]; exact avg_const 0
          simp_rw [hmatch]
          have hBblk_bd : ∀ d, frobNorm (Bblk d) ≤ 1 := fun d => by
            dsimp only [Bblk]
            calc frobNorm (tracelessComp (R d) (blockOf (Gamma10 (psiTens B (w0 d))) α β))
                ≤ frobNorm (Gamma10 (psiTens B (w0 d))) :=
                  Real.sqrt_le_sqrt (frobSq_tracelessComp_blockOf_le (hR d) _ α β)
              _ ≤ vecSq (psiTens B (w0 d)) := frobNorm_Gamma10_le _
              _ ≤ 1 := by rw [← vecNorm_sq]; nlinarith [psiTens_vecNorm_le_one hδ B (w0 d), vecNorm_nonneg (psiTens B (w0 d))]
          have hh_bd : ∀ z : G × G, ‖h_fn z‖ ≤ 1 := fun ⟨x, y⟩ => by
            dsimp only [h_fn]
            rw [norm_star]
            let w' : (G × G) × (G × G) := ((x, x + s), (y, x + t))
            calc ‖Gamma10 (F0 w') (u, ρ) (v, σ)‖
                ≤ frobNorm (Gamma10 (F0 w')) := entry_norm_le_frobNorm _ _ _
              _ ≤ vecSq (F0 w') := frobNorm_Gamma10_le _
              _ ≤ 1 := by rw [← vecNorm_sq]; nlinarith [hF0_bd w', vecNorm_nonneg (F0 w')]
          have hh_step : IsStep (K ^ 3) h_fn := by
            refine ⟨fun x => eK3 (P x, (P (x + s), P (x + t))),
                    fun y => ⟨(P y).1, lt_of_lt_of_le (P y).2 hK_le⟩,
                    fun i j =>
                      if hj : j.1 < K then
                        let c := eK3.symm i
                        star (Gamma10 (tbl c.1 c.2.1 ⟨j.1, hj⟩ c.2.2) (u, ρ) (v, σ))
                      else 0,
                    fun x y => ?_⟩
            dsimp only [h_fn]
            rw [dif_pos (P y).2, Equiv.symm_apply_apply]
          have hv_bd : ∀ x : G, ‖v_fn x‖ ≤ 1 := fun x => by
            dsimp only [v_fn]
            have hA := matConj_unitary (B.Phi_unitary (x, x + t))
            have hC := B.Phi_unitary (x + s, x + t)
            simp only [norm_mul, norm_star]
            exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (entry_norm_le_one_of_unitary hA _ _)
              (norm_nonneg _) (entry_norm_le_one_of_unitary hC _ _))
              (norm_nonneg _) (entry_norm_le_one_of_unitary hA _ _))
              (norm_nonneg _) (entry_norm_le_one_of_unitary hC _ _)
          exact detector_trace_term_bound B Q R hR hdet Bblk
            (fun d => by dsimp only [Bblk]; rw [tracelessComp_mul_left (hR d), tracelessComp_mul_right (hR d)])
            (fun d => tracelessComp_trace (hR d) _) hBblk_bd h_fn hh_bd hh_step
            v_fn (fun _ => 1) hv_bd (fun _ => by simp) v u
  have havg_sum : ‖avg (fun w => if Q (d00 w) then
        ((Gamma10 (F0 w))ᴴ * (U10 w * blockProj (R (d00 w)) (Gamma10 (psiTens B w)) * (U10 w)ᴴ)).trace
      else 0)‖ ≤ 2 * (r : ℝ) ^ 10 * ν := by
    simp_rw [hexp_w]
    have hpull : avg (fun w => ∑ idx : I10, summand idx w) = ∑ idx : I10, avg (fun w => summand idx w) := by
      unfold avg; rw [Finset.sum_comm, Finset.mul_sum]
    rw [hpull]
    calc ‖∑ idx : I10, avg (fun w => summand idx w)‖
        ≤ ∑ idx : I10, ‖avg (fun w => summand idx w)‖ := norm_sum_le _ _
      _ ≤ ∑ _idx : I10, (2 * ν) := Finset.sum_le_sum fun idx _ => hterm_bd idx
      _ = (Fintype.card I10 : ℝ) * (2 * ν) := by simp
      _ = 2 * (r : ℝ) ^ 10 * ν := by rw [hcard10]; ring
  linarith

lemma lem_detector
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r : ℕ} {ζ : ℝ}
    (hr : 2 ≤ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (B : BundleData f δ r ζ)
    {L_bound : ℕ} (hL_ge : 2 ≤ L_bound) (hL_le : B.L ≤ L_bound)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (hq₀1 : q₀ < 1)
    (hζ : ζ ≤ (((δ / 8) ^ 3 * q₀ / (2 * (r : ℝ))) ^ 4) ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3) / 32) :
    let κ : ℝ := ((δ / 8) ^ 3 * q₀ / (2 * (r : ℝ))) ^ 4
    let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
    let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
    let qF : ℕ := max 1 (Nat.ceil (16 / ε ^ 2))
    let K : ℕ := L_bound ^ (4 * qF)
    ∀ (Q : G → Prop) (R : G → Matrix (Fin r) (Fin r) ℂ),
      q₀ ≤ avgR (fun d => if Q d then (1 : ℝ) else 0) →
      (∀ d, IsRank2Proj (R d)) →
      ∃ X : G × G → Matrix (Fin r) (Fin r) ℂ,
        TestClass K X ∧
        ν < avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B X d)) else 0) := by
  intro κ ε ν qF K Q R hQ hR
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκ_pos : 0 < κ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  obtain ⟨P, tbl, hF0_bd, hF0_err⟩ := exists_F0_approx hδ hδ1 B hL_le hε_pos hζ
  by_contra hnone
  push Not at hnone
  have hκ_le : κ ≤ (B.lam ^ 3 * (q₀ / (2 * (r : ℝ)))) ^ 4 := by
    have h1 : (δ / 8) ^ 3 * q₀ / (2 * (r : ℝ)) ≤ B.lam ^ 3 * (q₀ / (2 * (r : ℝ))) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) B.hlam_lo 3) (by positivity)
    exact pow_le_pow_left₀ (by positivity) h1 4
  have hκ_lt_q₀ : κ ≤ q₀ := by
    have hbase : (δ / 8) ^ 3 * q₀ / (2 * (r : ℝ)) ≤ q₀ := by
      have h1 : (δ / 8) ^ 3 ≤ 1 := by
        have : δ / 8 ≤ 1 := by linarith
        exact pow_le_one₀ (by linarith) this
      have h2 : (1 : ℝ) ≤ 2 * (r : ℝ) := by
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      calc (δ / 8) ^ 3 * q₀ / (2 * (r : ℝ))
          ≤ 1 * q₀ / 1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 hq₀.le) (by norm_num) h2
        _ = q₀ := by ring
    calc κ = ((δ / 8) ^ 3 * q₀ / (2 * (r : ℝ))) ^ 4 := rfl
      _ ≤ q₀ ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
      _ ≤ q₀ := by
          have hq3 : q₀ ^ 3 ≤ 1 := pow_le_one₀ hq₀.le hq₀1.le
          calc q₀ ^ 4 = q₀ ^ 3 * q₀ := by ring
            _ ≤ 1 * q₀ := mul_le_mul_of_nonneg_right hq3 hq₀.le
            _ = q₀ := one_mul q₀
  have hν_small : 2 * (r : ℝ) * ν ≤ q₀ := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
    have hκ2 : κ ^ 2 ≤ q₀ := by
      calc κ ^ 2 = κ * κ := by ring
        _ ≤ 1 * q₀ := mul_le_mul (hκ_lt_q₀.trans hq₀1.le) hκ_lt_q₀ hκ_pos.le (by norm_num)
        _ = q₀ := one_mul q₀
    have hden : 2 * (r : ℝ) ≤ 2 ^ 20 * ((r : ℝ) + 1) ^ 15 := by
      have h15 : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 15 := le_self_pow₀ hr1 (by norm_num)
      nlinarith
    calc 2 * (r : ℝ) * ν
        = (2 * (r : ℝ) / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)) * κ ^ 2 := by dsimp only [ν]; ring
      _ ≤ 1 * q₀ := mul_le_mul ((div_le_one (by positivity)).mpr hden) hκ2 (sq_nonneg _) (by norm_num)
      _ = q₀ := one_mul q₀
  have hxi_mass := detector_xi_mass hr hK1 hδ B Q R hR hq₀ hQ hκ_le hν_small hnone
  have hp01 := detector_pairing_01 hK1 hδ B P tbl hF0_bd hF0_err Q R hR hnone
  have hp10 := detector_pairing_10 hK1 hδ B P tbl hF0_bd hF0_err Q R hR hnone

  have hcomb : 2 * ε + 2 * (r : ℝ) ^ 10 * ν ≤ κ ^ 2 / (2 ^ 18 * ((r : ℝ) + 1) ^ 3) := by
    have hr10 : (r : ℝ) ^ 10 ≤ ((r : ℝ) + 1) ^ 12 := by
      have h1 : (r : ℝ) ^ 10 ≤ ((r : ℝ) + 1) ^ 10 := pow_le_pow_left₀ hr_pos.le (by linarith) 10
      have h2 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      calc (r : ℝ) ^ 10 ≤ ((r : ℝ) + 1) ^ 10 := h1
        _ = ((r : ℝ) + 1) ^ 10 * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) ^ 10 * ((r : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((r : ℝ) + 1) ^ 12 := by ring
    have hterm2 : 2 * (r : ℝ) ^ 10 * ν ≤ 2 * ε := by
      dsimp only [ν, ε]
      have hfac : ((r : ℝ) + 1) ^ 15 = ((r : ℝ) + 1) ^ 12 * ((r : ℝ) + 1) ^ 3 := by ring
      rw [hfac]
      have hle : (r : ℝ) ^ 10 / (((r : ℝ) + 1) ^ 12 * ((r : ℝ) + 1) ^ 3) ≤ 1 / ((r : ℝ) + 1) ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos (show (0 : ℝ) < (r : ℝ) + 1 by linarith) 3]
      have hden1 : (2 ^ 20 * (((r : ℝ) + 1) ^ 12 * ((r : ℝ) + 1) ^ 3)) ≠ 0 := by positivity
      have hden2 : (2 ^ 20 * ((r : ℝ) + 1) ^ 3) ≠ 0 := by positivity
      calc 2 * (r : ℝ) ^ 10 * (κ ^ 2 / (2 ^ 20 * (((r : ℝ) + 1) ^ 12 * ((r : ℝ) + 1) ^ 3)))
          = (2 * κ ^ 2 / 2 ^ 20) * ((r : ℝ) ^ 10 / (((r : ℝ) + 1) ^ 12 * ((r : ℝ) + 1) ^ 3)) := by
            field_simp [hden1]
        _ ≤ (2 * κ ^ 2 / 2 ^ 20) * (1 / ((r : ℝ) + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * (κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)) := by field_simp [hden2]
    have h4 : 4 * ε = κ ^ 2 / (2 ^ 18 * ((r : ℝ) + 1) ^ 3) := by
      dsimp only [ε]; field_simp [show ((r : ℝ) + 1) ^ 3 ≠ 0 by positivity]; ring
    linarith
  have hl1_bound : ∀ (Y : (G × G) × (G × G) → Matrix (Idx3 r) (Idx3 r) ℂ),
      avgR (fun w => if Q (d00 w) then frobSq (Y w) else 0) ≤ κ ^ 2 / (2 ^ 18 * ((r : ℝ) + 1) ^ 3) →
      2 * Real.sqrt ((r : ℝ) ^ 3) * avgR (fun w => if Q (d00 w) then frobNorm (Y w) else 0) ≤ κ / 256 := by
    intro Y hY
    have hcs := avgR_mul_le_sqrt (fun w => if Q (d00 w) then frobNorm (Y w) else 0) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, avgR_const, Real.sqrt_one] at hcs
    have hsq_eq : (fun w => (if Q (d00 w) then frobNorm (Y w) else 0) ^ 2) =
        (fun w => if Q (d00 w) then frobSq (Y w) else 0) := by
      ext w; split_ifs <;> [exact frobNorm_sq _; simp]
    rw [hsq_eq] at hcs
    have hr3_le : (r : ℝ) ^ 3 ≤ ((r : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hr_pos.le (by linarith) 3
    have hrt : Real.sqrt (κ ^ 2 / (2 ^ 18 * ((r : ℝ) + 1) ^ 3)) ≤
        κ / (512 * Real.sqrt ((r : ℝ) ^ 3)) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hκ_pos.le, Real.sqrt_mul (by norm_num),
          show Real.sqrt (2 ^ 18 : ℝ) = 512 by
            rw [show (2 ^ 18 : ℝ) = 512 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact div_le_div_of_nonneg_left hκ_pos.le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr3_le) (by norm_num))
    have hsqrt_pos : 0 < Real.sqrt ((r : ℝ) ^ 3) := Real.sqrt_pos.mpr (by positivity)
    calc 2 * Real.sqrt ((r : ℝ) ^ 3) * avgR (fun w => if Q (d00 w) then frobNorm (Y w) else 0)
        ≤ 2 * Real.sqrt ((r : ℝ) ^ 3) * (κ / (512 * Real.sqrt ((r : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left (hcs.trans ((Real.sqrt_le_sqrt hY).trans hrt)) (by positivity)
      _ = κ / 256 := by field_simp [hsqrt_pos.ne']; ring

  have hR' : ∀ d, IsRank2Proj (R d) := hR
  choose uR vR huR hvR huvR hReq using hR'
  let A_R : G → Matrix (Fin r) (Fin r) ℂ := fun d => planeUnitaryA (uR d) (vR d)
  let B_R : G → Matrix (Fin r) (Fin r) ℂ := fun d => planeUnitaryB (uR d) (vR d)
  have hAR_u : ∀ d, A_R d ∈ Matrix.unitaryGroup (Fin r) ℂ := fun d => planeUnitaryA_unitary (hvR d)
  have hBR_u : ∀ d, B_R d ∈ Matrix.unitaryGroup (Fin r) ℂ := fun d =>
    planeUnitaryB_unitary (huR d) (hvR d) (huvR d)
  have hAR_comm : ∀ d, A_R d * R d = R d * A_R d := fun d => by
    rw [hReq d]; exact planeUnitaryA_comm_proj (hvR d) (huvR d)
  have hBR_comm : ∀ d, B_R d * R d = R d * B_R d := fun d => by
    rw [hReq d]; exact planeUnitaryB_comm_proj (huR d) (hvR d) (huvR d)

  let xi : (G × G) × (G × G) → Idx4 r → ℂ := fun w =>
    (tensor4Mat (R (d00 w)) 1 1 1).mulVec (psiTens B w)
  have hpt_contr : ∀ w : (G × G) × (G × G),
      4 * vecSq (xi w) ≤
        16 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockProj (R (d00 w)) (Gamma01 (psiTens B w))) +
        16 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockProj (R (d00 w)) (Gamma10 (psiTens B w))) := fun w => by
    let d := d00 w
    let A0 : Matrix (Idx4 r) (Idx4 r) ℂ := tensor4Mat (A_R d) 1 1 1
    let B0 : Matrix (Idx4 r) (Idx4 r) ℂ := tensor4Mat (B_R d) 1 1 1
    let A3 : Matrix (Idx3 r) (Idx3 r) ℂ := tensor3Mat (A_R d) 1 1
    let B3 : Matrix (Idx3 r) (Idx3 r) ℂ := tensor3Mat (B_R d) 1 1
    let R3 : Matrix (Idx3 r) (Idx3 r) ℂ := tensor3Mat (R d) 1 1
    have hA0_u : A0 ∈ Matrix.unitaryGroup (Idx4 r) ℂ :=
      tensor4Mat_unitary (hAR_u d) (Submonoid.one_mem _) (Submonoid.one_mem _) (Submonoid.one_mem _)
    have hB0_u : B0 ∈ Matrix.unitaryGroup (Idx4 r) ℂ :=
      tensor4Mat_unitary (hBR_u d) (Submonoid.one_mem _) (Submonoid.one_mem _) (Submonoid.one_mem _)
    have hA3_u : A3 ∈ Matrix.unitaryGroup (Idx3 r) ℂ :=
      tensor3Mat_unitary (hAR_u d) (Submonoid.one_mem _) (Submonoid.one_mem _)
    have hB3_u : B3 ∈ Matrix.unitaryGroup (Idx3 r) ℂ :=
      tensor3Mat_unitary (hBR_u d) (Submonoid.one_mem _) (Submonoid.one_mem _)

    obtain ⟨D01, hD01_u, hD01_le⟩ := purification_unitary_transfer (Z01 (xi w)) hA3_u
    obtain ⟨D10, hD10_u, hD10_le⟩ := purification_unitary_transfer (Z10 (xi w)) hB3_u
    let U01 : Matrix (Idx4 r) (Idx4 r) ℂ := tensor4Mat 1 D01ᵀ 1 1
    let V10 : Matrix (Idx4 r) (Idx4 r) ℂ := tensor4Mat 1 1 D10ᵀ 1
    have hU01_u : U01 ∈ Matrix.unitaryGroup (Idx4 r) ℂ :=
      tensor4Mat_unitary (Submonoid.one_mem _) (transpose_unitary hD01_u)
        (Submonoid.one_mem _) (Submonoid.one_mem _)
    have hV10_u : V10 ∈ Matrix.unitaryGroup (Idx4 r) ℂ :=
      tensor4Mat_unitary (Submonoid.one_mem _) (Submonoid.one_mem _)
        (transpose_unitary hD10_u) (Submonoid.one_mem _)
    have hcard3 : (Fintype.card (Idx3 r) : ℝ) = (r : ℝ) ^ 3 := by
      dsimp only [Idx3]; simp [Fintype.card_prod]; ring

    have hdiff01 : vecSq (A0.mulVec (xi w) - U01.mulVec (xi w)) ≤
        2 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockProj (R d) (Gamma01 (psiTens B w))) := by
      have hz_eq : Z01 (A0.mulVec (xi w) - U01.mulVec (xi w)) = A3 * Z01 (xi w) - Z01 (xi w) * D01 := by
        rw [Z01_sub]
        have h1 : Z01 (A0.mulVec (xi w)) = A3 * Z01 (xi w) := by
          dsimp only [A0, A3]; rw [Z01_tensor4Mat_mulVec, Matrix.transpose_one, Matrix.mul_one]
        have h2 : Z01 (U01.mulVec (xi w)) = Z01 (xi w) * D01 := by
          dsimp only [U01]
          rw [Z01_tensor4Mat_mulVec, tensor3Mat_one, Matrix.one_mul, Matrix.transpose_transpose]
        rw [h1, h2]
      have hrho01 : Z01 (xi w) * (Z01 (xi w))ᴴ = R3 * Gamma01 (psiTens B w) * R3 := by
        have hZ : Z01 (xi w) = R3 * Z01 (psiTens B w) := by
          dsimp only [xi, R3]; rw [Z01_tensor4Mat_mulVec, Matrix.transpose_one, Matrix.mul_one]
        have hR3h : R3ᴴ = R3 := by
          dsimp only [R3]
          rw [tensor3Mat_conjTranspose, (hR d).isHermitian.eq, Matrix.conjTranspose_one]
        rw [hZ, Matrix.conjTranspose_mul, hR3h]; unfold Gamma01; simp only [Matrix.mul_assoc]
      rw [← frobSq_Z01, hz_eq]
      calc frobSq (A3 * Z01 (xi w) - Z01 (xi w) * D01)
          ≤ hermTraceNorm _ := hD01_le
        _ ≤ Real.sqrt (Fintype.card (Idx3 r) : ℝ) *
              frobNorm (A3 * (Z01 (xi w) * (Z01 (xi w))ᴴ) * A3ᴴ - Z01 (xi w) * (Z01 (xi w))ᴴ) :=
            hermTraceNorm_le_sqrt_card_frob _
        _ = Real.sqrt ((r : ℝ) ^ 3) *
              frobNorm (A3 * (R3 * Gamma01 (psiTens B w) * R3) * A3ᴴ -
                R3 * Gamma01 (psiTens B w) * R3) := by rw [hcard3, hrho01]
        _ ≤ Real.sqrt ((r : ℝ) ^ 3) * (2 * frobNorm (blockProj (R d) (Gamma01 (psiTens B w)))) :=
            mul_le_mul_of_nonneg_left (frobNorm_blockProj_comm_unitary (hAR_u d) (hAR_comm d) _)
              (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockProj (R d) (Gamma01 (psiTens B w))) := by ring

    have hdiff10 : vecSq (B0.mulVec (xi w) - V10.mulVec (xi w)) ≤
        2 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockProj (R d) (Gamma10 (psiTens B w))) := by
      have hz_eq : Z10 (B0.mulVec (xi w) - V10.mulVec (xi w)) = B3 * Z10 (xi w) - Z10 (xi w) * D10 := by
        rw [Z10_sub]
        have h1 : Z10 (B0.mulVec (xi w)) = B3 * Z10 (xi w) := by
          dsimp only [B0, B3]; rw [Z10_tensor4Mat_mulVec, Matrix.transpose_one, Matrix.mul_one]
        have h2 : Z10 (V10.mulVec (xi w)) = Z10 (xi w) * D10 := by
          dsimp only [V10]
          rw [Z10_tensor4Mat_mulVec, tensor3Mat_one, Matrix.one_mul, Matrix.transpose_transpose]
        rw [h1, h2]
      have hrho10 : Z10 (xi w) * (Z10 (xi w))ᴴ = R3 * Gamma10 (psiTens B w) * R3 := by
        have hZ : Z10 (xi w) = R3 * Z10 (psiTens B w) := by
          dsimp only [xi, R3]; rw [Z10_tensor4Mat_mulVec, Matrix.transpose_one, Matrix.mul_one]
        have hR3h : R3ᴴ = R3 := by
          dsimp only [R3]
          rw [tensor3Mat_conjTranspose, (hR d).isHermitian.eq, Matrix.conjTranspose_one]
        rw [hZ, Matrix.conjTranspose_mul, hR3h]; unfold Gamma10; simp only [Matrix.mul_assoc]
      rw [← frobSq_Z10, hz_eq]
      calc frobSq (B3 * Z10 (xi w) - Z10 (xi w) * D10)
          ≤ hermTraceNorm _ := hD10_le
        _ ≤ Real.sqrt (Fintype.card (Idx3 r) : ℝ) *
              frobNorm (B3 * (Z10 (xi w) * (Z10 (xi w))ᴴ) * B3ᴴ - Z10 (xi w) * (Z10 (xi w))ᴴ) :=
            hermTraceNorm_le_sqrt_card_frob _
        _ = Real.sqrt ((r : ℝ) ^ 3) *
              frobNorm (B3 * (R3 * Gamma10 (psiTens B w) * R3) * B3ᴴ -
                R3 * Gamma10 (psiTens B w) * R3) := by rw [hcard3, hrho10]
        _ ≤ Real.sqrt ((r : ℝ) ^ 3) * (2 * frobNorm (blockProj (R d) (Gamma10 (psiTens B w)))) :=
            mul_le_mul_of_nonneg_left (frobNorm_blockProj_comm_unitary (hBR_u d) (hBR_comm d) _)
              (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt ((r : ℝ) ^ 3) * frobNorm (blockProj (R d) (Gamma10 (psiTens B w))) := by ring

    have hAV : A0 * V10 = V10 * A0 := by
      dsimp only [A0, V10]; rw [tensor4Mat_mul, tensor4Mat_mul]; simp
    have hBU : B0 * U01 = U01 * B0 := by
      dsimp only [B0, U01]; rw [tensor4Mat_mul, tensor4Mat_mul]; simp
    have hUV : U01 * V10 = V10 * U01 := by
      dsimp only [U01, V10]; rw [tensor4Mat_mul, tensor4Mat_mul]; simp
    have htele : (A0 * B0 - B0 * A0).mulVec (xi w) =
        A0.mulVec (B0.mulVec (xi w) - V10.mulVec (xi w)) +
        V10.mulVec (A0.mulVec (xi w) - U01.mulVec (xi w)) +
        U01.mulVec (V10.mulVec (xi w) - B0.mulVec (xi w)) +
        B0.mulVec (U01.mulVec (xi w) - A0.mulVec (xi w)) := by
      simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      rw [hAV, hBU, hUV]
      abel
    have hcomm_norm : vecNorm ((A0 * B0 - B0 * A0).mulVec (xi w)) ≤
        2 * vecNorm (A0.mulVec (xi w) - U01.mulVec (xi w)) +
        2 * vecNorm (B0.mulVec (xi w) - V10.mulVec (xi w)) := by
      rw [htele]
      have hrev1 : vecNorm (V10.mulVec (xi w) - B0.mulVec (xi w)) =
          vecNorm (B0.mulVec (xi w) - V10.mulVec (xi w)) := by
        unfold vecNorm vecSq; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
      have hrev2 : vecNorm (U01.mulVec (xi w) - A0.mulVec (xi w)) =
          vecNorm (A0.mulVec (xi w) - U01.mulVec (xi w)) := by
        unfold vecNorm vecSq; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
      have h1 := vecNorm_add_le
        (A0.mulVec (B0.mulVec (xi w) - V10.mulVec (xi w)) +
          V10.mulVec (A0.mulVec (xi w) - U01.mulVec (xi w)) +
          U01.mulVec (V10.mulVec (xi w) - B0.mulVec (xi w)))
        (B0.mulVec (U01.mulVec (xi w) - A0.mulVec (xi w)))
      have h2 := vecNorm_add_le
        (A0.mulVec (B0.mulVec (xi w) - V10.mulVec (xi w)) +
          V10.mulVec (A0.mulVec (xi w) - U01.mulVec (xi w)))
        (U01.mulVec (V10.mulVec (xi w) - B0.mulVec (xi w)))
      have h3 := vecNorm_add_le
        (A0.mulVec (B0.mulVec (xi w) - V10.mulVec (xi w)))
        (V10.mulVec (A0.mulVec (xi w) - U01.mulVec (xi w)))
      rw [vecNorm_unitary_mulVec hB0_u, hrev2] at h1
      rw [vecNorm_unitary_mulVec hU01_u, hrev1] at h2
      rw [vecNorm_unitary_mulVec hA0_u, vecNorm_unitary_mulVec hV10_u] at h3
      linarith
    have hcomm_sq : vecSq ((A0 * B0 - B0 * A0).mulVec (xi w)) = 4 * vecSq (xi w) := by
      have hAB_eq : A0 * B0 - B0 * A0 = tensor4Mat (A_R d * B_R d - B_R d * A_R d) 1 1 1 := by
        dsimp only [A0, B0]; rw [tensor4Mat_mul, tensor4Mat_mul]
        ext k l; simp only [Matrix.sub_apply, tensor4Mat, Matrix.mul_one]; ring
      have hsq_mat : (A0 * B0 - B0 * A0)ᴴ * (A0 * B0 - B0 * A0) = (4 : ℂ) • tensor4Mat (R d) 1 1 1 := by
        rw [hAB_eq, tensor4Mat_conjTranspose, Matrix.conjTranspose_one, tensor4Mat_mul,
            Matrix.one_mul]
        have h4 := planeUnitary_commutator_sq (huR d) (hvR d) (huvR d)
        rw [← hReq d] at h4
        change tensor4Mat ((A_R d * B_R d - B_R d * A_R d)ᴴ * (A_R d * B_R d - B_R d * A_R d)) 1 1 1 = _
        rw [h4]
        ext k l; simp only [tensor4Mat, Matrix.smul_apply, smul_eq_mul]; ring
      have hR0_xi : (tensor4Mat (R d) 1 1 1).mulVec (xi w) = xi w := by
        dsimp only [xi]; rw [Matrix.mulVec_mulVec, tensor4Mat_mul, (hR d).mul_self, Matrix.one_mul]
      rw [vecSq_eq_dotProduct, vecSq_eq_dotProduct, Matrix.star_mulVec,
          ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hsq_mat, Matrix.smul_mulVec, hR0_xi,
          dotProduct_smul, smul_eq_mul]
      simp [Complex.mul_re]
    have hsq_in : 4 * vecSq (xi w) ≤
        8 * vecSq (A0.mulVec (xi w) - U01.mulVec (xi w)) +
        8 * vecSq (B0.mulVec (xi w) - V10.mulVec (xi w)) := by
      rw [← hcomm_sq, ← vecNorm_sq, ← vecNorm_sq, ← vecNorm_sq]
      set a := vecNorm (A0.mulVec (xi w) - U01.mulVec (xi w))
      set b := vecNorm (B0.mulVec (xi w) - V10.mulVec (xi w))
      have h1 := pow_le_pow_left₀ (vecNorm_nonneg _) hcomm_norm 2
      nlinarith [sq_nonneg (a - b)]
    linarith
  have havg_contr : 4 * avgR (fun w => if Q (d00 w) then vecSq (xi w) else 0) ≤
      8 * (2 * Real.sqrt ((r : ℝ) ^ 3) *
            avgR (fun w => if Q (d00 w) then frobNorm (blockProj (R (d00 w)) (Gamma01 (psiTens B w))) else 0)) +
      8 * (2 * Real.sqrt ((r : ℝ) ^ 3) *
            avgR (fun w => if Q (d00 w) then frobNorm (blockProj (R (d00 w)) (Gamma10 (psiTens B w))) else 0)) := by
    rw [← avgR_mul_left, ← avgR_mul_left, ← avgR_mul_left, ← avgR_mul_left, ← avgR_mul_left, ← avgR_add]
    refine avgR_mono fun w => ?_
    split_ifs with hQd
    · have h := hpt_contr w; linarith
    · simp
  have hb01 := hl1_bound (fun w => blockProj (R (d00 w)) (Gamma01 (psiTens B w))) (hp01.trans hcomb)
  have hb10 := hl1_bound (fun w => blockProj (R (d00 w)) (Gamma10 (psiTens B w))) (hp10.trans hcomb)
  linarith

def matVec {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) : Fin r × Fin r → ℂ :=
  fun p => M p.1 p.2

lemma vecSq_matVec {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    vecSq (matVec M) = frobSq M := by
  unfold vecSq frobSq matVec; rw [Fintype.sum_prod_type]

lemma star_matVec_dotProduct {r : ℕ} (M N : Matrix (Fin r) (Fin r) ℂ) :
    star (matVec M) ⬝ᵥ matVec N = (Mᴴ * N).trace := by
  simp only [dotProduct, Pi.star_apply, matVec, Matrix.trace, Matrix.diag_apply,
             Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

lemma posSemidef_outerVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) :
    (outerVec x x).PosSemidef := by
  let B : Matrix ι Unit ℂ := fun p _ => x p
  have heq : outerVec x x = B * Bᴴ := by
    ext p q; rw [Matrix.mul_apply, Fintype.sum_unique]; rfl
  rw [heq]
  exact posSemidef_mul_conjTranspose_self B

noncomputable def potPsi {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ)
    {T : Matrix ι ι ℂ} (hT : T.PosSemidef) : ℝ :=
  (Fintype.card ι : ℝ) - t * (hermMap (fun x => (x + t)⁻¹) hT.isHermitian).trace.re

lemma potPsi_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℝ} (ht : 0 < t)
    {T : Matrix ι ι ℂ} (hT : T.PosSemidef) :
    0 ≤ potPsi t hT ∧ potPsi t hT ≤ (Fintype.card ι : ℝ) := by
  unfold potPsi
  rw [hermMap_trace_re]
  have hsum_nn : 0 ≤ ∑ i : ι, (hT.isHermitian.eigenvalues i + t)⁻¹ :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (by linarith [hT.eigenvalues_nonneg i])
  have hsum_le : t * ∑ i : ι, (hT.isHermitian.eigenvalues i + t)⁻¹ ≤ (Fintype.card ι : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ i : ι, t * (hT.isHermitian.eigenvalues i + t)⁻¹
        ≤ ∑ _i : ι, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hpos : 0 < hT.isHermitian.eigenvalues i + t := by linarith [hT.eigenvalues_nonneg i]
          rw [← div_eq_mul_inv, div_le_one hpos]
          linarith [hT.eigenvalues_nonneg i]
      _ = (Fintype.card ι : ℝ) := by simp
  constructor <;> nlinarith

lemma hermMap_add_const_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) {T : Matrix ι ι ℂ} (hT : T.IsHermitian) :
    hermMap (fun x => x + t) hT = T + Complex.ofReal t • (1 : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := hT.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := unitary_mul_conjTranspose hT.eigenvectorUnitary.2
  have hdiag : Matrix.diagonal (fun i => Complex.ofReal (hT.eigenvalues i + t)) =
      Matrix.diagonal (fun i => Complex.ofReal (hT.eigenvalues i)) +
      Complex.ofReal t • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply_eq, Complex.ofReal_add]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  unfold hermMap
  change U * Matrix.diagonal (fun i => Complex.ofReal (hT.eigenvalues i + t)) * Uᴴ = _
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU2, ← spectral_decomp_mul hT]

lemma hermMap_const_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℂ} (hT : T.IsHermitian) :
    hermMap (fun _ => (1 : ℝ)) hT = 1 := by
  let U : Matrix ι ι ℂ := hT.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := unitary_mul_conjTranspose hT.eigenvectorUnitary.2
  unfold hermMap
  change U * Matrix.diagonal (fun _ => Complex.ofReal 1) * Uᴴ = 1
  have h1 : Matrix.diagonal (fun _ : ι => Complex.ofReal 1) = (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h1, Matrix.mul_one, hU2]

lemma potPsi_rank1_increment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {T : Matrix ι ι ℂ} (hT : T.PosSemidef) (x : ι → ℂ) (hx : vecSq x ≤ 1) :
    have hT' : (T + outerVec x x).PosSemidef := hT.add (posSemidef_outerVec x)
    0 ≤ potPsi t hT' - potPsi t hT ∧
    ∀ u : ι → ℂ, vecSq u = 1 → (star u ⬝ᵥ T.mulVec u).re ≤ t →
      ‖star u ⬝ᵥ x‖ ^ 4 / 8 ≤ potPsi t hT' - potPsi t hT := by
  intro hT'
  let A : Matrix ι ι ℂ := T + Complex.ofReal t • 1
  let Ainv : Matrix ι ι ℂ := hermMap (fun lam => (lam + t)⁻¹) hT.isHermitian
  let A' : Matrix ι ι ℂ := T + outerVec x x + Complex.ofReal t • 1
  let A'inv : Matrix ι ι ℂ := hermMap (fun lam => (lam + t)⁻¹) hT'.isHermitian
  have hA_eq : A = hermMap (fun lam => lam + t) hT.isHermitian := (hermMap_add_const_one t hT.isHermitian).symm
  have hA'_eq : A' = hermMap (fun lam => lam + t) hT'.isHermitian := (hermMap_add_const_one t hT'.isHermitian).symm
  have hAAinv : A * Ainv = 1 := by
    rw [hA_eq]; dsimp only [Ainv]; rw [hermMap_mul]
    rw [← hermMap_const_one hT.isHermitian]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      have hpos : hT.isHermitian.eigenvalues i + t ≠ 0 := by linarith [hT.eigenvalues_nonneg i]
      rw [mul_inv_cancel₀ hpos]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hA'invA' : A'inv * A' = 1 := by
    rw [hA'_eq]; dsimp only [A'inv]; rw [hermMap_mul]
    rw [← hermMap_const_one hT'.isHermitian]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      have hpos : hT'.isHermitian.eigenvalues i + t ≠ 0 := by linarith [hT'.eigenvalues_nonneg i]
      rw [inv_mul_cancel₀ hpos]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hAinv_herm : Ainv.IsHermitian := hermMap_isHermitian _ _
  have hAinv_psd : Ainv.PosSemidef := hermMap_posSemidef hT.isHermitian fun i =>
    inv_nonneg.mpr (by linarith [hT.eigenvalues_nonneg i])
  have hAinv_op : opNorm Ainv ≤ t⁻¹ :=
    hermMap_opNorm_le hT.isHermitian (inv_nonneg.mpr ht.le) fun i => by
      have hpos : 0 < hT.isHermitian.eigenvalues i + t := by linarith [hT.eigenvalues_nonneg i]
      rw [abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_anti₀ ht (by linarith [hT.eigenvalues_nonneg i])
  let y : ι → ℂ := Ainv.mulVec x
  let a : ℝ := (star x ⬝ᵥ y).re
  have ha_real : star x ⬝ᵥ y = Complex.ofReal a := by
    have hst : star (star x ⬝ᵥ y) = star x ⬝ᵥ y := by
      dsimp only [y]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hM : star (Ainv j i) = Ainv i j := by
        have := congr_fun (congr_fun hAinv_herm.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hM]; ring
    apply Complex.ext
    · rfl
    · have him := congrArg Complex.im hst
      rw [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith
  have ha_nn : 0 ≤ a := by
    have hS : Ainv = (hermMap (fun lam => (Real.sqrt (lam + t))⁻¹) hT.isHermitian) *
        (hermMap (fun lam => (Real.sqrt (lam + t))⁻¹) hT.isHermitian) := by
      dsimp only [Ainv]
      rw [hermMap_mul]; unfold hermMap; congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        have hpos : 0 ≤ hT.isHermitian.eigenvalues i + t := by linarith [hT.eigenvalues_nonneg i]
        rw [← mul_inv, Real.mul_self_sqrt hpos]
      · simp [Matrix.diagonal_apply_ne _ hij]
    let Sinv := hermMap (fun lam => (Real.sqrt (lam + t))⁻¹) hT.isHermitian
    have hSinv_h : Sinv.IsHermitian := hermMap_isHermitian _ _
    have ha_eq : a = vecSq (Sinv.mulVec x) := by
      rw [vecSq_eq_dotProduct]
      dsimp only [a, y]
      congr 1
      rw [Matrix.star_mulVec, hSinv_h.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      change star x ⬝ᵥ Ainv.mulVec x = star x ⬝ᵥ (Sinv * Sinv).mulVec x
      rw [← hS]
    rw [ha_eq]; exact vecSq_nonneg _
  have ha_le : a ≤ t⁻¹ := by
    have hst : vecNorm (star x) = vecNorm x := by unfold vecNorm vecSq; simp
    have hnx : vecNorm x ≤ 1 := by
      unfold vecNorm; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    calc a ≤ ‖star x ⬝ᵥ y‖ := Complex.re_le_norm _
      _ ≤ vecNorm (star x) * vecNorm (Ainv.mulVec x) := norm_dotProduct_le_vecNorm _ _
      _ ≤ vecNorm x * (opNorm Ainv * vecNorm x) := by
          rw [hst]; exact mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_opNorm Ainv x) (vecNorm_nonneg _)
      _ = opNorm Ainv * vecSq x := by rw [← mul_assoc, mul_comm (vecNorm x), mul_assoc, ← sq, vecNorm_sq]
      _ ≤ t⁻¹ * 1 := mul_le_mul hAinv_op hx (vecSq_nonneg _) (inv_nonneg.mpr ht.le)
      _ = t⁻¹ := mul_one _

  have hSM : A'inv = Ainv - Complex.ofReal ((1 + a)⁻¹) • outerVec y y := by
    let RHS : Matrix ι ι ℂ := Ainv - Complex.ofReal ((1 + a)⁻¹) • outerVec y y
    have hA'eq : A' = A + outerVec x x := by dsimp only [A', A]; abel
    have h1 : A * outerVec y y = outerVec x y := by
      ext p q
      simp only [Matrix.mul_apply, outerVec]
      have hmul : ∑ k : ι, A p k * (y k * star (y q)) = (A.mulVec y) p * star (y q) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul]
      have hAy : A.mulVec y = x := by dsimp only [y]; rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
      rw [hAy]
    have h2 : outerVec x x * Ainv = outerVec x y := by
      ext p q
      simp only [Matrix.mul_apply, outerVec]
      have hmul : ∑ k : ι, x p * star (x k) * Ainv k q = x p * star (y q) := by
        dsimp only [y]
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hM : star (Ainv q k) = Ainv k q := by
          have := congr_fun (congr_fun hAinv_herm.eq k) q
          simpa [Matrix.conjTranspose_apply] using this
        rw [hM]; ring
      exact hmul
    have h3 : outerVec x x * outerVec y y = Complex.ofReal a • outerVec x y := by
      rw [outerVec_mul_outerVec, ha_real]
    have hprod : A' * RHS = 1 := by
      rw [hA'eq]; dsimp only [RHS]
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          hAAinv, h1, h2, h3, smul_smul]
      have hc : Complex.ofReal ((1 + a)⁻¹) + Complex.ofReal ((1 + a)⁻¹) * Complex.ofReal a = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
        have hne : (1 + a : ℝ) ≠ 0 := by linarith
        have hval : (1 + a)⁻¹ + (1 + a)⁻¹ * a = 1 := by field_simp [hne]
        rw [hval, Complex.ofReal_one]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      calc (1 : Matrix ι ι ℂ) p q - Complex.ofReal ((1 + a)⁻¹) * outerVec x y p q +
            (outerVec x y p q - Complex.ofReal ((1 + a)⁻¹) * Complex.ofReal a * outerVec x y p q)
          = (1 : Matrix ι ι ℂ) p q +
            (1 - (Complex.ofReal ((1 + a)⁻¹) + Complex.ofReal ((1 + a)⁻¹) * Complex.ofReal a)) *
              outerVec x y p q := by ring
        _ = (1 : Matrix ι ι ℂ) p q := by rw [hc, sub_self, zero_mul, add_zero]
    calc A'inv = A'inv * 1 := (Matrix.mul_one _).symm
      _ = A'inv * (A' * RHS) := by rw [hprod]
      _ = (A'inv * A') * RHS := (Matrix.mul_assoc _ _ _).symm
      _ = RHS := by rw [hA'invA', Matrix.one_mul]
  have hinc : potPsi t hT' - potPsi t hT = t * vecSq y / (1 + a) := by
    unfold potPsi
    change ((Fintype.card ι : ℝ) - t * A'inv.trace.re) - ((Fintype.card ι : ℝ) - t * Ainv.trace.re) = _
    rw [hSM, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, outerVec_trace,
        Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← vecSq_eq_dotProduct]
    field_simp [show (1 + a : ℝ) ≠ 0 by linarith]; ring
  refine ⟨by rw [hinc]; exact div_nonneg (mul_nonneg ht.le (vecSq_nonneg y)) (by linarith), ?_⟩
  intro u hu huT

  have ha2 : a ^ 2 ≤ vecSq y := by
    have hst : vecNorm (star x) = vecNorm x := by unfold vecNorm vecSq; simp
    have hnx : vecNorm x ≤ 1 := by
      unfold vecNorm; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
    have hle : a ≤ vecNorm y := by
      calc a ≤ ‖star x ⬝ᵥ y‖ := Complex.re_le_norm _
        _ ≤ vecNorm (star x) * vecNorm y := norm_dotProduct_le_vecNorm _ _
        _ ≤ 1 * vecNorm y := by rw [hst]; exact mul_le_mul_of_nonneg_right hnx (vecNorm_nonneg _)
        _ = vecNorm y := one_mul _
    rw [← vecNorm_sq]
    exact pow_le_pow_left₀ ha_nn hle 2

  have hstep2 : t ^ 2 * a ^ 2 / 2 ≤ t * vecSq y / (1 + a) := by
    have h1a : 1 + a ≤ 2 * t⁻¹ := by
      have h1t : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
      linarith
    have hpos1 : (0 : ℝ) < 1 + a := by linarith
    rw [div_le_div_iff₀ (by norm_num) hpos1]
    have hmul : t ^ 2 * (1 + a) ≤ 2 * t := by
      have := mul_le_mul_of_nonneg_left h1a (sq_nonneg t)
      have ht2 : t ^ 2 * (2 * t⁻¹) = 2 * t := by field_simp [ht.ne']
      linarith
    have hprod : t ^ 2 * a ^ 2 * (1 + a) ≤ 2 * t * a ^ 2 := by
      have := mul_le_mul_of_nonneg_right hmul (sq_nonneg a)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left ha2 ht.le]

  let S : Matrix ι ι ℂ := hermMap (fun lam => Real.sqrt (lam + t)) hT.isHermitian
  let Sinv : Matrix ι ι ℂ := hermMap (fun lam => (Real.sqrt (lam + t))⁻¹) hT.isHermitian
  have hS_h : S.IsHermitian := hermMap_isHermitian _ _
  have hSinv_h : Sinv.IsHermitian := hermMap_isHermitian _ _
  have hSS : S * S = A := by
    rw [hA_eq]; dsimp only [S]; rw [hermMap_mul]; unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      rw [Real.mul_self_sqrt (by linarith [hT.eigenvalues_nonneg i])]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hSinvSinv : Sinv * Sinv = Ainv := by
    dsimp only [Sinv, Ainv]; rw [hermMap_mul]; unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      rw [← mul_inv, Real.mul_self_sqrt (by linarith [hT.eigenvalues_nonneg i])]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hSSinv : S * Sinv = 1 := by
    dsimp only [S, Sinv]; rw [hermMap_mul, ← hermMap_const_one hT.isHermitian]
    unfold hermMap; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      have hpos : 0 < Real.sqrt (hT.isHermitian.eigenvalues i + t) :=
        Real.sqrt_pos.mpr (by linarith [hT.eigenvalues_nonneg i])
      rw [mul_inv_cancel₀ hpos.ne']
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hcs_A : ‖star u ⬝ᵥ x‖ ^ 2 ≤ 2 * t * a := by
    have hdot : star u ⬝ᵥ x = star (S.mulVec u) ⬝ᵥ Sinv.mulVec x := by
      rw [Matrix.star_mulVec, hS_h.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          hSSinv, Matrix.one_mulVec]
    have hSu : vecSq (S.mulVec u) ≤ 2 * t := by
      rw [vecSq_eq_dotProduct, Matrix.star_mulVec, hS_h.eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hSS]
      dsimp only [A]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← vecSq_eq_dotProduct, hu, mul_one]
      linarith
    have hSinvx : vecSq (Sinv.mulVec x) = a := by
      rw [vecSq_eq_dotProduct, Matrix.star_mulVec, hSinv_h.eq, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hSinvSinv]
    have hst : vecNorm (star (S.mulVec u)) = vecNorm (S.mulVec u) := by unfold vecNorm vecSq; simp
    have h1 := norm_dotProduct_le_vecNorm (star (S.mulVec u)) (Sinv.mulVec x)
    rw [hst, ← hdot] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, vecNorm_sq, vecNorm_sq, hSinvx] at h2
    calc ‖star u ⬝ᵥ x‖ ^ 2 ≤ vecSq (S.mulVec u) * a := h2
      _ ≤ (2 * t) * a := mul_le_mul_of_nonneg_right hSu ha_nn
  have hpow4 : ‖star u ⬝ᵥ x‖ ^ 4 / 8 ≤ t ^ 2 * a ^ 2 / 2 := by
    have hsq := pow_le_pow_left₀ (sq_nonneg _) hcs_A 2
    have h4 : (‖star u ⬝ᵥ x‖ ^ 2) ^ 2 = ‖star u ⬝ᵥ x‖ ^ 4 := by ring
    have hrhs : (2 * t * a) ^ 2 = 4 * (t ^ 2 * a ^ 2) := by ring
    linarith
  rw [hinc]; linarith

lemma lem_selection
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r K : ℕ} {ζ : ℝ}
    (hr : 2 ≤ r) (hK : 1 ≤ K)
    (B : BundleData f δ r ζ)
    {q₀ ν : ℝ} (_hq₀ : 0 < q₀) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hdetect : ∀ (Q : G → Prop) (R : G → Matrix (Fin r) (Fin r) ℂ),
      q₀ ≤ avgR (fun d => if Q d then (1 : ℝ) else 0) →
      (∀ d, IsRank2Proj (R d)) →
      ∃ X : G × G → Matrix (Fin r) (Fin r) ℂ,
        TestClass K X ∧
        ν < avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B X d)) else 0)) :
    let m : ℕ := Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) + 1
    ∃ Xs : Fin m → G × G → Matrix (Fin r) (Fin r) ℂ,
      (∀ i : Fin m, TestClass K (Xs i)) ∧
      avgR (fun d : G =>
        if ∃ R, IsRank2Proj R ∧ ∑ i : Fin m, frobSq (tracelessComp R (VField B (Xs i) d)) ≤ ν ^ 2
        then (1 : ℝ) else 0) < q₀ := by
  intro m
  have hr_pos : 0 < r := by omega
  have ht_pos : 0 < ν ^ 2 := sq_pos_of_pos hν
  have ht_le1 : ν ^ 2 ≤ 1 := by nlinarith

  have hstep : ∀ k : ℕ, ∃ (Xs : Fin k → G × G → Matrix (Fin r) (Fin r) ℂ),
      (∀ i : Fin k, TestClass K (Xs i)) ∧
      (avgR (fun d : G =>
          if ∃ R, IsRank2Proj R ∧ ∑ i : Fin k, frobSq (tracelessComp R (VField B (Xs i) d)) ≤ ν ^ 2
          then (1 : ℝ) else 0) < q₀ ∨
        ∃ hT : ∀ d : G, (∑ i : Fin k, outerVec (matVec (VField B (Xs i) d)) (matVec (VField B (Xs i) d))).PosSemidef,
          (k : ℝ) * (ν ^ 4 / 8) ≤ avgR (fun d : G => potPsi (ν ^ 2) (hT d))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, Or.inr ?_⟩
      refine ⟨fun d => by simpa using Matrix.PosSemidef.zero, ?_⟩
      simp only [Nat.cast_zero, zero_mul]
      exact avgR_nonneg fun d => (potPsi_bounds ht_pos _).1
    | succ n ih =>
      obtain ⟨Xs, hXs_tc, hcond⟩ := ih
      let Q : G → Prop := fun d =>
        ∃ R, IsRank2Proj R ∧ ∑ i : Fin n, frobSq (tracelessComp R (VField B (Xs i) d)) ≤ ν ^ 2
      rcases hcond with hgood | ⟨hT, hpot⟩
      ·
        let Xs' : Fin (n + 1) → G × G → Matrix (Fin r) (Fin r) ℂ :=
          Fin.snoc Xs (fun _ => 0)
        refine ⟨Xs', ?_, Or.inl ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [Xs'] using zero_mem_testClass hr_pos hK
          · intro j; simpa [Xs'] using hXs_tc j
        · refine lt_of_le_of_lt (avgR_mono fun d => ?_) hgood
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rcases h1 with ⟨R, hR, hle⟩
            refine ⟨R, hR, ?_⟩
            have hsum_le : ∑ i : Fin n, frobSq (tracelessComp R (VField B (Xs i) d)) ≤
                ∑ i : Fin (n + 1), frobSq (tracelessComp R (VField B (Xs' i) d)) := by
              rw [Fin.sum_univ_castSucc]
              have hcast : ∀ i : Fin n, Xs' i.castSucc = Xs i := fun i => by simp [Xs']
              simp_rw [hcast]
              linarith [frobSq_nonneg (tracelessComp R (VField B (Xs' (Fin.last n)) d))]
            linarith
          · norm_num
          · exact le_rfl
      ·
        by_cases hQ : avgR (fun d => if Q d then (1 : ℝ) else 0) < q₀
        · let Xs' : Fin (n + 1) → G × G → Matrix (Fin r) (Fin r) ℂ := Fin.snoc Xs (fun _ => 0)
          refine ⟨Xs', ?_, Or.inl ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [Xs'] using zero_mem_testClass hr_pos hK
            · intro j; simpa [Xs'] using hXs_tc j
          · refine lt_of_le_of_lt (avgR_mono fun d => ?_) hQ
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              rcases h1 with ⟨R, hR, hle⟩
              refine ⟨R, hR, ?_⟩
              have hsum_le : ∑ i : Fin n, frobSq (tracelessComp R (VField B (Xs i) d)) ≤
                  ∑ i : Fin (n + 1), frobSq (tracelessComp R (VField B (Xs' i) d)) := by
                rw [Fin.sum_univ_castSucc]
                have hcast : ∀ i : Fin n, Xs' i.castSucc = Xs i := fun i => by simp [Xs']
                simp_rw [hcast]
                linarith [frobSq_nonneg (tracelessComp R (VField B (Xs' (Fin.last n)) d))]
              linarith
            · norm_num
            · exact le_rfl
        ·
          push Not at hQ
          let e0 : Fin r → ℂ := Pi.single ⟨0, by omega⟩ 1
          let e1 : Fin r → ℂ := Pi.single ⟨1, by omega⟩ 1
          have hdefR : IsRank2Proj (outerVec e0 e0 + outerVec e1 e1) := by
            refine ⟨e0, e1, ?_, ?_, ?_, rfl⟩
            · unfold dotProduct
              rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
              · simp [e0]
              · intro j _ hj; simp [e0, Pi.single_eq_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ _) h
            · unfold dotProduct
              rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin r)]
              · simp [e1]
              · intro j _ hj; simp [e1, Pi.single_eq_of_ne hj]
              · intro h; exact absurd (Finset.mem_univ _) h
            · refine Finset.sum_eq_zero fun j _ => ?_
              by_cases hj : j = ⟨0, by omega⟩
              · subst hj; simp [e0, e1]
              · simp [e0, Pi.single_eq_of_ne hj]
          let R : G → Matrix (Fin r) (Fin r) ℂ := fun d =>
            if h : Q d then Classical.choose h else outerVec e0 e0 + outerVec e1 e1
          have hR_proj : ∀ d, IsRank2Proj (R d) := fun d => by
            dsimp only [R]; split_ifs with h
            · exact (Classical.choose_spec h).1
            · exact hdefR
          have hR_le : ∀ d, Q d →
              ∑ i : Fin n, frobSq (tracelessComp (R d) (VField B (Xs i) d)) ≤ ν ^ 2 := fun d hQd => by
            dsimp only [R]; rw [dif_pos hQd]; exact (Classical.choose_spec hQd).2
          obtain ⟨Xnew, hXnew_tc, hXnew_det⟩ := hdetect Q R hQ hR_proj
          let Xs' : Fin (n + 1) → G × G → Matrix (Fin r) (Fin r) ℂ := Fin.snoc Xs Xnew
          refine ⟨Xs', ?_, Or.inr ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [Xs'] using hXnew_tc
            · intro j; simpa [Xs'] using hXs_tc j
          · have hT'eq : ∀ d : G,
                (∑ i : Fin (n + 1), outerVec (matVec (VField B (Xs' i) d)) (matVec (VField B (Xs' i) d))) =
                (∑ i : Fin n, outerVec (matVec (VField B (Xs i) d)) (matVec (VField B (Xs i) d))) +
                  outerVec (matVec (VField B Xnew d)) (matVec (VField B Xnew d)) := fun d => by
              rw [Fin.sum_univ_castSucc]
              have hcast : ∀ i : Fin n, Xs' i.castSucc = Xs i := fun i => by simp [Xs']
              have hlast : Xs' (Fin.last n) = Xnew := by simp [Xs']
              simp_rw [hcast, hlast]
            have hT' : ∀ d : G,
                (∑ i : Fin (n + 1), outerVec (matVec (VField B (Xs' i) d)) (matVec (VField B (Xs' i) d))).PosSemidef := fun d => by
              rw [hT'eq d]; exact (hT d).add (posSemidef_outerVec _)
            refine ⟨hT', ?_⟩

            have hgain : ∀ d : G,
                (if Q d then frobNorm (tracelessComp (R d) (VField B Xnew d)) ^ 4 / 8 else 0) ≤
                  potPsi (ν ^ 2) (hT' d) - potPsi (ν ^ 2) (hT d) := fun d => by
              have hpot_eq : potPsi (ν ^ 2) (hT' d) =
                  potPsi (ν ^ 2) ((hT d).add (posSemidef_outerVec (matVec (VField B Xnew d)))) := by
                have hcast_pot : ∀ {M₁ M₂ : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ}
                    (h1 : M₁.PosSemidef) (h2 : M₂.PosSemidef), M₁ = M₂ →
                    potPsi (ν ^ 2) h1 = potPsi (ν ^ 2) h2 := by
                  rintro M₁ _ h1 h2 rfl; rfl
                exact hcast_pot _ _ (hT'eq d)
              rw [hpot_eq]
              have hx_bd : vecSq (matVec (VField B Xnew d)) ≤ 1 := by
                rw [vecSq_matVec, ← frobNorm_sq]
                have h1 := VField_frobNorm_le B hXnew_tc.frobNorm_le_one d
                nlinarith [frobNorm_nonneg (VField B Xnew d)]
              have hinc := potPsi_rank1_increment ht_pos ht_le1 (hT d) (matVec (VField B Xnew d)) hx_bd
              split_ifs with hQd
              · set D := tracelessComp (R d) (VField B Xnew d)
                by_cases hD0 : frobNorm D = 0
                · rw [hD0, zero_pow (by norm_num), zero_div]; exact hinc.1
                · have hDpos : 0 < frobNorm D := lt_of_le_of_ne (frobNorm_nonneg D) (Ne.symm hD0)
                  let U : Matrix (Fin r) (Fin r) ℂ := Complex.ofReal ((frobNorm D)⁻¹) • D
                  have hU_herm : U.IsHermitian :=
                    isHermitian_ofReal_smul _ (tracelessComp_isHermitian (hR_proj d)
                      (VField_isHermitian B hXnew_tc.isHermitian d))
                  have hU_sq : vecSq (matVec U) = 1 := by
                    rw [vecSq_matVec]; dsimp only [U]
                    rw [frobSq_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hDpos.le),
                        ← frobNorm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hDpos.ne')]
                  have hU_quad : (star (matVec U) ⬝ᵥ
                      (∑ i : Fin n, outerVec (matVec (VField B (Xs i) d)) (matVec (VField B (Xs i) d))).mulVec (matVec U)).re ≤
                      ν ^ 2 := by
                    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
                    have hterm : ∀ i : Fin n,
                        (star (matVec U) ⬝ᵥ (outerVec (matVec (VField B (Xs i) d)) (matVec (VField B (Xs i) d))).mulVec (matVec U)).re ≤
                          frobSq (tracelessComp (R d) (VField B (Xs i) d)) := fun i => by
                      rw [outerVec_mulVec, dotProduct_smul, smul_eq_mul]
                      have hconj : star (matVec (VField B (Xs i) d)) ⬝ᵥ matVec U =
                          star (star (matVec U) ⬝ᵥ matVec (VField B (Xs i) d)) := by
                        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
                        exact Finset.sum_congr rfl fun p _ => mul_comm _ _
                      rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
                          Complex.ofReal_re, star_matVec_dotProduct, hU_herm.eq]
                      have hU_DR : R d * U * R d = U := by
                        dsimp only [U, D]
                        rw [Matrix.mul_smul, Matrix.smul_mul,
                            tracelessComp_mul_left (hR_proj d), tracelessComp_mul_right (hR_proj d)]
                      have hU_tr : U.trace = 0 := by
                        dsimp only [U, D]; rw [Matrix.trace_smul, tracelessComp_trace (hR_proj d), smul_zero]
                      rw [← trace_mul_tracelessComp_eq (hR_proj d) hU_DR hU_tr]
                      have hcs := norm_trace_mul_le U (tracelessComp (R d) (VField B (Xs i) d))
                      have hUn : frobNorm U = 1 := by
                        unfold frobNorm; rw [← vecSq_matVec, hU_sq, Real.sqrt_one]
                      rw [hUn, one_mul] at hcs
                      rw [← frobNorm_sq]
                      exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
                    exact (Finset.sum_le_sum fun i _ => hterm i).trans (hR_le d hQd)
                  have hdot_eq : ‖star (matVec U) ⬝ᵥ matVec (VField B Xnew d)‖ = frobNorm D := by
                    rw [star_matVec_dotProduct, hU_herm.eq]
                    have hU_DR : R d * U * R d = U := by
                      dsimp only [U, D]
                      rw [Matrix.mul_smul, Matrix.smul_mul,
                          tracelessComp_mul_left (hR_proj d), tracelessComp_mul_right (hR_proj d)]
                    have hU_tr : U.trace = 0 := by
                      dsimp only [U, D]; rw [Matrix.trace_smul, tracelessComp_trace (hR_proj d), smul_zero]
                    rw [← trace_mul_tracelessComp_eq (hR_proj d) hU_DR hU_tr]
                    dsimp only [U]
                    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
                        show D * D = Dᴴ * D by
                          rw [(tracelessComp_isHermitian (hR_proj d)
                            (VField_isHermitian B hXnew_tc.isHermitian d)).eq]]
                    have htr_re : (Dᴴ * D).trace = Complex.ofReal (frobSq D) := by
                      apply Complex.ext
                      · exact (frobSq_eq_trace D).symm
                      · have hst : star (Dᴴ * D).trace = (Dᴴ * D).trace := by
                          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
                              Matrix.conjTranspose_conjTranspose]
                        have him := congrArg Complex.im hst
                        rw [Complex.star_def, Complex.conj_im] at him
                        simp only [Complex.ofReal_im]; linarith
                    rw [htr_re, ← Complex.ofReal_mul, Complex.norm_real, ← frobNorm_sq,
                        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hDpos.le) (sq_nonneg _)),
                        sq, ← mul_assoc, inv_mul_cancel₀ hDpos.ne', one_mul]
                  have hres := hinc.2 (matVec U) hU_sq hU_quad
                  rwa [hdot_eq] at hres
              · exact hinc.1

            have hjen4 : ν ^ 4 ≤ avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B Xnew d)) ^ 4 else 0) := by
              let fQ : G → ℝ := fun d => if Q d then frobNorm (tracelessComp (R d) (VField B Xnew d)) else 0
              have hfQ_nn : ∀ d, 0 ≤ fQ d := fun d => by dsimp only [fQ]; split_ifs <;> [exact frobNorm_nonneg _; exact le_rfl]
              have hcs1 := avgR_mul_le_sqrt fQ (fun _ => (1 : ℝ))
              simp only [mul_one, one_pow, avgR_const, Real.sqrt_one] at hcs1
              have hsq1 : (avgR fQ) ^ 2 ≤ avgR (fun d => fQ d ^ 2) := by
                have := pow_le_pow_left₀ (avgR_nonneg hfQ_nn) hcs1 2
                rwa [Real.sq_sqrt (avgR_nonneg fun _ => sq_nonneg _)] at this
              have hcs2 := avgR_mul_le_sqrt (fun d => fQ d ^ 2) (fun _ => (1 : ℝ))
              simp only [mul_one, one_pow, avgR_const, Real.sqrt_one] at hcs2
              have hsq2 : (avgR (fun d => fQ d ^ 2)) ^ 2 ≤ avgR (fun d => (fQ d ^ 2) ^ 2) := by
                have := pow_le_pow_left₀ (avgR_nonneg fun _ => sq_nonneg _) hcs2 2
                rwa [Real.sq_sqrt (avgR_nonneg fun _ => sq_nonneg _)] at this
              have hf4 : (fun d => (fQ d ^ 2) ^ 2) =
                  (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B Xnew d)) ^ 4 else 0) := by
                ext d; dsimp only [fQ]; split_ifs <;> ring
              rw [hf4] at hsq2
              have hν4 : ν ^ 4 ≤ (avgR fQ) ^ 4 := pow_le_pow_left₀ hν.le hXnew_det.le 4
              have hpow4 : (avgR fQ) ^ 4 = ((avgR fQ) ^ 2) ^ 2 := by ring
              calc ν ^ 4 ≤ ((avgR fQ) ^ 2) ^ 2 := by linarith
                _ ≤ (avgR (fun d => fQ d ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
                _ ≤ _ := hsq2
            have havg_gain : ν ^ 4 / 8 ≤ avgR (fun d => potPsi (ν ^ 2) (hT' d)) - avgR (fun d => potPsi (ν ^ 2) (hT d)) := by
              rw [← avgR_sub]
              calc ν ^ 4 / 8
                  ≤ avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B Xnew d)) ^ 4 else 0) / 8 :=
                    div_le_div_of_nonneg_right hjen4 (by norm_num)
                _ = avgR (fun d => if Q d then frobNorm (tracelessComp (R d) (VField B Xnew d)) ^ 4 / 8 else 0) := by
                    rw [div_eq_inv_mul, ← avgR_mul_left]
                    congr 1; ext d; split_ifs <;> ring
                _ ≤ avgR (fun d => potPsi (ν ^ 2) (hT' d) - potPsi (ν ^ 2) (hT d)) := avgR_mono hgain
            push_cast
            linarith
  obtain ⟨Xs, hXs_tc, hcond⟩ := hstep m
  refine ⟨Xs, hXs_tc, ?_⟩
  rcases hcond with hgood | ⟨hT, hpot⟩
  · exact hgood
  · exfalso
    have hcard : (Fintype.card (Fin r × Fin r) : ℝ) = (r : ℝ) ^ 2 := by simp [sq]
    have hub : avgR (fun d : G => potPsi (ν ^ 2) (hT d)) ≤ (r : ℝ) ^ 2 :=
      avgR_le_const fun d => by rw [← hcard]; exact (potPsi_bounds ht_pos (hT d)).2
    have hm_gt : 8 * (r : ℝ) ^ 2 / ν ^ 4 < (m : ℝ) := by
      have hceil : 8 * (r : ℝ) ^ 2 / ν ^ 4 ≤ (Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) : ℝ) := Nat.le_ceil _
      dsimp only [m]; push_cast; linarith
    have hmul : (r : ℝ) ^ 2 < (m : ℝ) * (ν ^ 4 / 8) := by
      have hν4 : 0 < ν ^ 4 := by positivity
      have h1 := mul_lt_mul_of_pos_right hm_gt (show (0 : ℝ) < ν ^ 4 / 8 by positivity)
      have hlhs : (8 * (r : ℝ) ^ 2 / ν ^ 4) * (ν ^ 4 / 8) = (r : ℝ) ^ 2 := by
        field_simp [hν4.ne']
      linarith
    linarith

private lemma continuous_matrix_mul {r : ℕ} :
    Continuous (fun p : Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ => p.1 * p.2) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  refine continuous_finsetSum Finset.univ fun k _ => ?_
  have h1 : Continuous (fun p : Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ => p.1 i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_fst)
  have h2 : Continuous (fun p : Matrix (Fin r) (Fin r) ℂ × Matrix (Fin r) (Fin r) ℂ => p.2 k j) :=
    (continuous_apply j).comp ((continuous_apply k).comp continuous_snd)
  exact h1.mul h2

private lemma continuous_matrix_conjTranspose {r : ℕ} :
    Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => Uᴴ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private lemma continuous_matrix_trace {r : ℕ} :
    Continuous (fun A : Matrix (Fin r) (Fin r) ℂ => A.trace) := by
  unfold Matrix.trace
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  simp only [Matrix.diag_apply]
  exact (continuous_apply i).comp (continuous_apply i)

private lemma unitaryGroup_isCompact (r : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) := by
  let Kbox : Set (Matrix (Fin r) (Fin r) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hKbox : IsCompact Kbox :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) ⊆ Kbox := by
    intro U hU i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_le_one_of_unitary hU i j
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)) =
        (fun U : Matrix (Fin r) (Fin r) ℂ => U * Uᴴ) ⁻¹' {1} := by
      ext U
      simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff,
                 Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rw [heq]
    have hcont : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U * Uᴴ) :=
      continuous_matrix_mul.comp (continuous_id.prodMk continuous_matrix_conjTranspose)
    exact isClosed_singleton.preimage hcont
  exact hKbox.of_isClosed_subset hclosed hsub

private lemma sum_eq_pair {r : ℕ} {α : Type*} [AddCommMonoid α] {j k : Fin r} (hjk : j ≠ k)
    (g : Fin r → α) (hg : ∀ l, l ≠ j → l ≠ k → g l = 0) :
    ∑ l : Fin r, g l = g j + g k := by
  rw [← Finset.sum_subset (Finset.subset_univ ({j, k} : Finset (Fin r))) (by
    intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hg l hl.1 hl.2), Finset.sum_pair hjk]

def rot2Unitary {r : ℕ} {j k : Fin r} (_hjk : j ≠ k) (c s : ℝ) (ω : ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b =>
    if a = j ∧ b = j then Complex.ofReal c
    else if a = j ∧ b = k then Complex.ofReal s * star ω
    else if a = k ∧ b = j then -(Complex.ofReal s * ω)
    else if a = k ∧ b = k then Complex.ofReal c
    else if a = b then 1
    else 0

private lemma rot2Unitary_jj {r : ℕ} {j k : Fin r} (hjk : j ≠ k) (c s : ℝ) (ω : ℂ) :
    rot2Unitary hjk c s ω j j = Complex.ofReal c := by simp [rot2Unitary]

private lemma rot2Unitary_jk {r : ℕ} {j k : Fin r} (hjk : j ≠ k) (c s : ℝ) (ω : ℂ) :
    rot2Unitary hjk c s ω j k = Complex.ofReal s * star ω := by simp [rot2Unitary, hjk.symm]

private lemma rot2Unitary_kj {r : ℕ} {j k : Fin r} (hjk : j ≠ k) (c s : ℝ) (ω : ℂ) :
    rot2Unitary hjk c s ω k j = -(Complex.ofReal s * ω) := by simp [rot2Unitary, hjk.symm]

private lemma rot2Unitary_kk {r : ℕ} {j k : Fin r} (hjk : j ≠ k) (c s : ℝ) (ω : ℂ) :
    rot2Unitary hjk c s ω k k = Complex.ofReal c := by simp [rot2Unitary, hjk.symm]

private lemma rot2Unitary_other_row {r : ℕ} {j k a b : Fin r} (hjk : j ≠ k) (c s : ℝ) (ω : ℂ)
    (haj : a ≠ j) (hak : a ≠ k) :
    rot2Unitary hjk c s ω a b = if a = b then 1 else 0 := by
  simp [rot2Unitary, haj, hak]

private lemma rot2Unitary_other_col {r : ℕ} {j k a b : Fin r} (hjk : j ≠ k) (c s : ℝ) (ω : ℂ)
    (hbj : b ≠ j) (hbk : b ≠ k) :
    rot2Unitary hjk c s ω a b = if a = b then 1 else 0 := by
  simp [rot2Unitary, hbj, hbk]

private lemma rot2Unitary_mem {r : ℕ} {j k : Fin r} (hjk : j ≠ k)
    {c s : ℝ} {ω : ℂ} (hcs : c ^ 2 + s ^ 2 = 1) (hω : ‖ω‖ = 1) :
    rot2Unitary hjk c s ω ∈ Matrix.unitaryGroup (Fin r) ℂ := by
  have hω1 : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hω, Complex.ofReal_one, one_pow]
  have hω2 : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω, Complex.ofReal_one, one_pow]
  have hcsC : Complex.ofReal c * Complex.ofReal c + Complex.ofReal s * Complex.ofReal s = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq, hcs,
        Complex.ofReal_one]
  have hstar_ofReal : ∀ t : ℝ, star (Complex.ofReal t) = Complex.ofReal t := fun t => by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  rw [Matrix.mul_apply]
  by_cases haj : a = j
  · rw [haj]
    rw [sum_eq_pair hjk _ (fun l hlj hlk => by
      rw [rot2Unitary_other_col hjk c s ω hlj hlk, if_neg hlj.symm, zero_mul])]
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply,
               rot2Unitary_jj, rot2Unitary_jk]
    by_cases hbj : b = j
    · rw [hbj, if_pos rfl, rot2Unitary_jj, rot2Unitary_jk, star_mul', star_star, hstar_ofReal, hstar_ofReal]
      calc Complex.ofReal c * Complex.ofReal c + Complex.ofReal s * star ω * (Complex.ofReal s * ω)
          = Complex.ofReal c * Complex.ofReal c + Complex.ofReal s * Complex.ofReal s * (star ω * ω) := by ring
        _ = 1 := by rw [hω2, mul_one, hcsC]
    · by_cases hbk : b = k
      · rw [hbk, if_neg hjk, rot2Unitary_kj, rot2Unitary_kk, star_neg, star_mul', hstar_ofReal, hstar_ofReal]
        ring
      · rw [if_neg (Ne.symm hbj), rot2Unitary_other_row hjk c s ω hbj hbk,
            rot2Unitary_other_row hjk c s ω hbj hbk, if_neg hbj, if_neg hbk]
        simp
  · by_cases hak : a = k
    · rw [hak]
      rw [sum_eq_pair hjk _ (fun l hlj hlk => by
        rw [rot2Unitary_other_col hjk c s ω hlj hlk, if_neg hlk.symm, zero_mul])]
      simp only [Matrix.conjTranspose_apply, Matrix.one_apply,
                 rot2Unitary_kj, rot2Unitary_kk]
      by_cases hbj : b = j
      · rw [hbj, if_neg hjk.symm, rot2Unitary_jj, rot2Unitary_jk, star_mul', star_star, hstar_ofReal, hstar_ofReal]
        ring
      · by_cases hbk : b = k
        · rw [hbk, if_pos rfl, rot2Unitary_kj, rot2Unitary_kk, star_neg, star_mul', hstar_ofReal, hstar_ofReal]
          calc -(Complex.ofReal s * ω) * -(Complex.ofReal s * star ω) + Complex.ofReal c * Complex.ofReal c
              = Complex.ofReal c * Complex.ofReal c + Complex.ofReal s * Complex.ofReal s * (ω * star ω) := by ring
            _ = 1 := by rw [hω1, mul_one, hcsC]
        · rw [if_neg (Ne.symm hbk), rot2Unitary_other_row hjk c s ω hbj hbk,
              rot2Unitary_other_row hjk c s ω hbj hbk, if_neg hbj, if_neg hbk]
          simp
    · rw [Finset.sum_eq_single a]
      · rw [rot2Unitary_other_row hjk c s ω haj hak, if_pos rfl, one_mul,
            Matrix.conjTranspose_apply, rot2Unitary_other_col hjk c s ω haj hak]
        by_cases hab : a = b
        · rw [hab]; simp
        · simp [hab, Ne.symm hab]
      · intro l _ hla
        rw [rot2Unitary_other_row hjk c s ω haj hak, if_neg hla.symm, zero_mul]
      · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma rot2Unitary_trace_sub {r : ℕ} {j k : Fin r} (hjk : j ≠ k)
    (d : Fin r → ℝ) {c s : ℝ} {ω : ℂ} (hcs : c ^ 2 + s ^ 2 = 1) (hω : ‖ω‖ = 1)
    {Y : Matrix (Fin r) (Fin r) ℂ} (hY : Y.IsHermitian) :
    let Λ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun a => Complex.ofReal (d a))
    let W : Matrix (Fin r) (Fin r) ℂ := rot2Unitary hjk c s ω
    ((Λ - W * Λ * Wᴴ) * Y).trace.re =
      (d k - d j) * (s ^ 2 * ((Y k k).re - (Y j j).re) - 2 * c * s * (ω * Y j k).re) := by
  intro Λ W
  have hω1 : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hω, Complex.ofReal_one, one_pow]
  have hω2 : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω, Complex.ofReal_one, one_pow]
  have hstar_ofReal : ∀ t : ℝ, star (Complex.ofReal t) = Complex.ofReal t := fun t => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have h1c : (1 : ℝ) - c ^ 2 = s ^ 2 := by linarith
  let ΔM : Matrix (Fin r) (Fin r) ℂ := Λ - W * Λ * Wᴴ
  have hW_entry : ∀ a b : Fin r, (W * Λ * Wᴴ) a b =
      ∑ l : Fin r, W a l * Complex.ofReal (d l) * star (W b l) := fun a b => by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Λ, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have hΔ_off : ∀ a b : Fin r, (a ≠ j ∧ a ≠ k) ∨ (b ≠ j ∧ b ≠ k) → ΔM a b = 0 := by
    intro a b hab
    dsimp only [ΔM]
    rw [Matrix.sub_apply, hW_entry]
    rcases hab with ⟨haj, hak⟩ | ⟨hbj, hbk⟩
    · rw [Finset.sum_eq_single a]
      · dsimp only [W]
        rw [rot2Unitary_other_row hjk c s ω haj hak, if_pos rfl, one_mul,
            rot2Unitary_other_col hjk c s ω haj hak]
        by_cases h : a = b
        · rw [h]; simp [Λ]
        · simp [Λ, h, Ne.symm h]
      · intro l _ hla
        dsimp only [W]
        rw [rot2Unitary_other_row hjk c s ω haj hak, if_neg hla.symm, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [Finset.sum_eq_single b]
      · dsimp only [W]
        rw [rot2Unitary_other_row hjk c s ω hbj hbk, if_pos rfl, star_one, mul_one,
            rot2Unitary_other_col hjk c s ω hbj hbk]
        by_cases h : a = b
        · rw [h]; simp [Λ]
        · simp [Λ, h]
      · intro l _ hlb
        dsimp only [W]
        rw [rot2Unitary_other_row hjk c s ω hbj hbk, if_neg hlb.symm, star_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
  have hΔ_jj : ΔM j j = Complex.ofReal (-s ^ 2 * (d k - d j)) := by
    dsimp only [ΔM]
    rw [Matrix.sub_apply, hW_entry, sum_eq_pair hjk _ (fun l hlj hlk => by
      dsimp only [W]
      rw [rot2Unitary_other_col hjk c s ω hlj hlk, if_neg hlj.symm, zero_mul, zero_mul])]
    simp only [Λ, Matrix.diagonal_apply_eq, W, rot2Unitary_jj, rot2Unitary_jk,
               star_mul', star_star, hstar_ofReal]
    have hre : Complex.ofReal (d j) -
        (Complex.ofReal c * Complex.ofReal (d j) * Complex.ofReal c +
         Complex.ofReal s * star ω * Complex.ofReal (d k) * (Complex.ofReal s * ω)) =
        Complex.ofReal (d j) - (Complex.ofReal (c ^ 2) * Complex.ofReal (d j) +
         Complex.ofReal (s ^ 2) * Complex.ofReal (d k) * (star ω * ω)) := by
      rw [Complex.ofReal_pow, Complex.ofReal_pow]; ring
    rw [hre, hω2, mul_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    congr 1; have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [hc2]; ring
  have hΔ_kk : ΔM k k = Complex.ofReal (s ^ 2 * (d k - d j)) := by
    dsimp only [ΔM]
    rw [Matrix.sub_apply, hW_entry, sum_eq_pair hjk _ (fun l hlj hlk => by
      dsimp only [W]
      rw [rot2Unitary_other_col hjk c s ω hlj hlk, if_neg hlk.symm, zero_mul, zero_mul])]
    simp only [Λ, Matrix.diagonal_apply_eq, W, rot2Unitary_kj, rot2Unitary_kk,
               star_neg, star_mul', hstar_ofReal]
    have hre : Complex.ofReal (d k) -
        (-(Complex.ofReal s * ω) * Complex.ofReal (d j) * -(Complex.ofReal s * star ω) +
         Complex.ofReal c * Complex.ofReal (d k) * Complex.ofReal c) =
        Complex.ofReal (d k) - (Complex.ofReal (s ^ 2) * Complex.ofReal (d j) * (ω * star ω) +
         Complex.ofReal (c ^ 2) * Complex.ofReal (d k)) := by
      rw [Complex.ofReal_pow, Complex.ofReal_pow]; ring
    rw [hre, hω1, mul_one]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    congr 1; have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
    rw [hc2]; ring
  have hΔ_jk : ΔM j k = -(Complex.ofReal (c * s * (d k - d j)) * star ω) := by
    dsimp only [ΔM]
    rw [Matrix.sub_apply, hW_entry, sum_eq_pair hjk _ (fun l hlj hlk => by
      dsimp only [W]
      rw [rot2Unitary_other_col hjk c s ω hlj hlk, if_neg hlj.symm, zero_mul, zero_mul])]
    simp only [Λ, Matrix.diagonal_apply_ne _ hjk, W, rot2Unitary_jj, rot2Unitary_jk,
               rot2Unitary_kj, rot2Unitary_kk, star_neg, star_mul', hstar_ofReal,
               Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hΔ_kj : ΔM k j = -(Complex.ofReal (c * s * (d k - d j)) * ω) := by
    dsimp only [ΔM]
    rw [Matrix.sub_apply, hW_entry, sum_eq_pair hjk _ (fun l hlj hlk => by
      dsimp only [W]
      rw [rot2Unitary_other_col hjk c s ω hlj hlk, if_neg hlk.symm, zero_mul, zero_mul])]
    simp only [Λ, Matrix.diagonal_apply_ne _ hjk.symm, W, rot2Unitary_jj, rot2Unitary_jk,
               rot2Unitary_kj, rot2Unitary_kk, star_mul', star_star, hstar_ofReal,
               Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have htr : (ΔM * Y).trace =
      ΔM j j * Y j j + ΔM j k * Y k j + ΔM k j * Y j k + ΔM k k * Y k k := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [sum_eq_pair hjk _ (fun a haj hak => Finset.sum_eq_zero fun b _ => by
      rw [hΔ_off a b (Or.inl ⟨haj, hak⟩), zero_mul])]
    rw [sum_eq_pair hjk _ (fun b hbj hbk => by rw [hΔ_off j b (Or.inr ⟨hbj, hbk⟩), zero_mul])]
    rw [sum_eq_pair hjk _ (fun b hbj hbk => by rw [hΔ_off k b (Or.inr ⟨hbj, hbk⟩), zero_mul])]
    ring
  have hYkj : Y k j = star (Y j k) := by
    have := congr_fun (congr_fun hY.eq k) j
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hconj_re : (star ω * Y k j).re = (ω * Y j k).re := by
    rw [hYkj, ← star_mul, Complex.star_def, Complex.conj_re, mul_comm]
  have hre_ofReal : ∀ (t : ℝ) (z : ℂ), (Complex.ofReal t * z).re = t * z.re := fun t z => by
    simp [Complex.mul_re]
  change (ΔM * Y).trace.re = _
  rw [htr, hΔ_jj, hΔ_kk, hΔ_jk, hΔ_kj]
  simp only [neg_mul, mul_assoc, Complex.add_re, Complex.neg_re, hre_ofReal]
  rw [hconj_re]
  ring

private lemma frobSq_tracelessComp_unitary_plane {r : ℕ}
    {U : Matrix (Fin r) (Fin r) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ)
    {j k : Fin r} (hjk : j ≠ k)
    {X : Matrix (Fin r) (Fin r) ℂ} (hX : X.IsHermitian) :
    let u_j : Fin r → ℂ := fun a => U a j
    let u_k : Fin r → ℂ := fun a => U a k
    let R : Matrix (Fin r) (Fin r) ℂ := outerVec u_j u_j + outerVec u_k u_k
    let Y : Matrix (Fin r) (Fin r) ℂ := Uᴴ * X * U
    IsRank2Proj R ∧
    frobSq (tracelessComp R X) = ((Y k k).re - (Y j j).re) ^ 2 / 2 + 2 * ‖Y j k‖ ^ 2 := by
  intro u_j u_k R Y
  have hU1 : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := unitary_conjTranspose_mem hU
  have hdot : ∀ a b : Fin r, star (fun p => U p a) ⬝ᵥ (fun p => U p b) = if a = b then 1 else 0 := by
    intro a b
    have h := congr_fun (congr_fun hU1 a) b
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, dotProduct, Pi.star_apply] using h
  have hRproj : IsRank2Proj R :=
    ⟨u_j, u_k, by simpa using hdot j j, by simpa using hdot k k, by simpa [hjk] using hdot j k, rfl⟩
  refine ⟨hRproj, ?_⟩
  let E : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun a : Fin r => if a = j ∨ a = k then (1 : ℂ) else 0)
  have hURU : Uᴴ * R * U = E := by
    ext a b
    have h1 : (Uᴴ * outerVec u_j u_j * U) a b = (if a = j then 1 else 0) * (if b = j then 1 else 0) := by
      rw [Matrix.mul_apply]
      have hmid : ∀ l : Fin r, (Uᴴ * outerVec u_j u_j) a l = (if a = j then 1 else 0) * star (u_j l) := fun l => by
        rw [Matrix.mul_apply]
        have hfac : ∑ p : Fin r, Uᴴ a p * outerVec u_j u_j p l =
            (star (fun p => U p a) ⬝ᵥ u_j) * star (u_j l) := by
          simp only [outerVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hfac, hdot a j]
      simp_rw [hmid, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have h2 : ∑ l : Fin r, star (u_j l) * U l b = star u_j ⬝ᵥ (fun l => U l b) := rfl
      rw [h2, hdot j b]
      by_cases hbj : b = j
      · rw [hbj]
      · simp [hbj, Ne.symm hbj]
    have h2 : (Uᴴ * outerVec u_k u_k * U) a b = (if a = k then 1 else 0) * (if b = k then 1 else 0) := by
      rw [Matrix.mul_apply]
      have hmid : ∀ l : Fin r, (Uᴴ * outerVec u_k u_k) a l = (if a = k then 1 else 0) * star (u_k l) := fun l => by
        rw [Matrix.mul_apply]
        have hfac : ∑ p : Fin r, Uᴴ a p * outerVec u_k u_k p l =
            (star (fun p => U p a) ⬝ᵥ u_k) * star (u_k l) := by
          simp only [outerVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hfac, hdot a k]
      simp_rw [hmid, mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have h2' : ∑ l : Fin r, star (u_k l) * U l b = star u_k ⬝ᵥ (fun l => U l b) := rfl
      rw [h2', hdot k b]
      by_cases hbk : b = k
      · rw [hbk]
      · simp [hbk, Ne.symm hbk]
    dsimp only [R]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, h1, h2]
    dsimp only [E]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      by_cases haj : a = j
      · subst haj; simp [hjk]
      · by_cases hak : a = k
        · subst hak; simp [hjk.symm]
        · simp [haj, hak]
    · rw [Matrix.diagonal_apply_ne _ hab]
      by_cases haj : a = j
      · subst haj; simp [hjk, Ne.symm hab]
      · by_cases hak : a = k
        · subst hak; simp [hjk.symm, Ne.symm hab]
        · simp [haj, hak]
  have hRXR : Uᴴ * (R * X * R) * U = E * Y * E := by
    have hU2 : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
    calc Uᴴ * (R * X * R) * U
        = Uᴴ * R * (U * Uᴴ) * X * (U * Uᴴ) * R * U := by
          rw [hU2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * R * U) * (Uᴴ * X * U) * (Uᴴ * R * U) := by simp only [Matrix.mul_assoc]
      _ = E * Y * E := by rw [hURU]
  have htr : (R * X * R).trace = (E * Y * E).trace := by
    have hU2 : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
    calc (R * X * R).trace = (R * X * R * (U * Uᴴ)).trace := by rw [hU2, Matrix.mul_one]
      _ = (Uᴴ * (R * X * R * U)).trace := by rw [← Matrix.mul_assoc (R * X * R) U Uᴴ, Matrix.trace_mul_comm]
      _ = (Uᴴ * (R * X * R) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (E * Y * E).trace := by rw [hRXR]
  have hconj : Uᴴ * tracelessComp R X * U = tracelessComp E Y := by
    unfold tracelessComp
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, htr, hURU, hRXR]
  have hfrob_eq : frobSq (tracelessComp R X) = frobSq (tracelessComp E Y) := by
    rw [← hconj, frobSq_mul_unitary _ hU, frobSq_unitary_mul hUstar]
  rw [hfrob_eq]
  have htrEY : (E * Y * E).trace = Y j j + Y k k := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, E, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [sum_eq_pair hjk _ (fun l hlj hlk => by simp [hlj, hlk])]
    simp
  have hY_herm : Y.IsHermitian := by
    dsimp only [Y]; unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hX.eq, Matrix.mul_assoc]
  have hY_diag_re : ∀ a : Fin r, Y a a = Complex.ofReal ((Y a a).re) := fun a => by
    have hst : star (Y a a) = Y a a := by
      have := congr_fun (congr_fun hY_herm.eq a) a
      simpa [Matrix.conjTranspose_apply] using this
    apply Complex.ext
    · rfl
    · have him := congrArg Complex.im hst
      rw [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith
  have hY_kj : ‖Y k j‖ = ‖Y j k‖ := by
    have hst : Y k j = star (Y j k) := by
      have := congr_fun (congr_fun hY_herm.eq k) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hst, norm_star]
  have hentry : ∀ a b : Fin r, tracelessComp E Y a b =
      if a = j ∧ b = j then Complex.ofReal (((Y j j).re - (Y k k).re) / 2)
      else if a = k ∧ b = k then Complex.ofReal (((Y k k).re - (Y j j).re) / 2)
      else if a = j ∧ b = k then Y j k
      else if a = k ∧ b = j then Y k j
      else 0 := fun a b => by
    unfold tracelessComp
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htrEY]
    simp only [E, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases haj : a = j
    · rw [haj]
      by_cases hbj : b = j
      · rw [hbj]
        simp only [Matrix.diagonal_apply_eq, and_self, true_or, ↓reduceIte, one_mul, mul_one]
        conv_lhs => rw [hY_diag_re j, hY_diag_re k]
        rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
        congr 1; ring
      · by_cases hbk : b = k
        · rw [hbk]
          simp only [Matrix.diagonal_apply_ne _ hjk, hjk, hjk.symm, and_self, and_false, false_and,
                     or_true, true_or, ↓reduceIte, one_mul, mul_one, mul_zero, sub_zero]
        · rw [Matrix.diagonal_apply_ne _ (Ne.symm hbj)]
          simp [hbj, hbk]
    · by_cases hak : a = k
      · rw [hak]
        by_cases hbj : b = j
        · rw [hbj]
          simp only [Matrix.diagonal_apply_ne _ hjk.symm, hjk, hjk.symm, and_self, and_false,
                     false_and, or_true, true_or, ↓reduceIte, one_mul, mul_one, mul_zero, sub_zero]
        · by_cases hbk : b = k
          · rw [hbk]
            simp only [Matrix.diagonal_apply_eq, hjk.symm, and_self, or_true,
                       ↓reduceIte, one_mul, mul_one]
            conv_lhs => rw [hY_diag_re j, hY_diag_re k]
            rw [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
            congr 1; ring
          · rw [Matrix.diagonal_apply_ne _ (Ne.symm hbk)]
            simp [hjk.symm, hbj, hbk]
      · simp [Matrix.diagonal_apply, haj, hak]
  unfold frobSq
  simp_rw [hentry]
  rw [sum_eq_pair hjk _ (fun a haj hak => Finset.sum_eq_zero fun b _ => by simp [haj, hak])]
  rw [sum_eq_pair hjk _ (fun b hbj hbk => by simp [hbj, hbk])]
  rw [sum_eq_pair hjk _ (fun b hbj hbk => by simp [hbj, hbk])]
  simp only [hjk, hjk.symm, and_self, and_false, false_and, ↓reduceIte, Complex.norm_real,
             Real.norm_eq_abs, sq_abs, hY_kj]
  ring

lemma exists_well_separated_combo {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {ν : ℝ} (_hν : 0 < ν)
    (F : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (hFherm : ∀ i, (F i).IsHermitian)
    (hFfrob : ∀ i, frobNorm (F i) ≤ 1)
    (hFspread : ∀ R, IsRank2Proj R → ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessComp R (F i))) :
    ∃ (tstar : Fin m → ℝ) (U : Matrix (Fin r) (Fin r) ℂ) (eigs : Fin r → ℝ),
      U ∈ Matrix.unitaryGroup (Fin r) ℂ ∧
      (∀ i, -1 ≤ tstar i ∧ tstar i ≤ 1) ∧
      (∑ i : Fin m, Complex.ofReal (tstar i / (m : ℝ)) • F i) =
        U * Matrix.diagonal (fun a => Complex.ofReal (eigs a)) * Uᴴ ∧
      (∀ j k : Fin r, j < k → ν ^ 2 / (4 * (m : ℝ) * (r : ℝ) ^ 2) ≤ eigs k - eigs j) := by
  let d : Fin r → ℝ := fun a => (a.1 : ℝ) + 1
  let Λ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun a => Complex.ofReal (d a))
  let obj : Matrix (Fin r) (Fin r) ℂ → ℝ := fun U =>
    ∑ i : Fin m, ((U * Λ * Uᴴ * F i).trace.re) ^ 2
  have hobj_cont : Continuous obj := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have h1 : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U * Λ * Uᴴ * F i) := by
      have hUL : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U * Λ) :=
        continuous_matrix_mul.comp (continuous_id.prodMk continuous_const)
      have hULU : Continuous (fun U : Matrix (Fin r) (Fin r) ℂ => U * Λ * Uᴴ) :=
        continuous_matrix_mul.comp (hUL.prodMk continuous_matrix_conjTranspose)
      exact continuous_matrix_mul.comp (hULU.prodMk continuous_const)
    exact (Complex.continuous_re.comp (continuous_matrix_trace.comp h1)).pow 2
  have hne : (Matrix.unitaryGroup (Fin r) ℂ : Set (Matrix (Fin r) (Fin r) ℂ)).Nonempty :=
    ⟨1, OneMemClass.one_mem _⟩
  obtain ⟨U, hU_mem, hU_max⟩ :=
    (unitaryGroup_isCompact r).exists_isMaxOn hne hobj_cont.continuousOn
  let M : Matrix (Fin r) (Fin r) ℂ := U * Λ * Uᴴ
  let H : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin m, Complex.ofReal ((M * F i).trace.re) • F i
  have hH_herm : H.IsHermitian := by
    dsimp only [H]
    refine isHermitian_sum _ fun i _ => isHermitian_ofReal_smul _ (hFherm i)
  let Htilde : Matrix (Fin r) (Fin r) ℂ := Uᴴ * H * U
  have hHtilde_herm : Htilde.IsHermitian := by
    dsimp only [Htilde]; unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH_herm.eq, Matrix.mul_assoc]

  have hopt : ∀ W ∈ Matrix.unitaryGroup (Fin r) ℂ,
      ∑ i : Fin m, (((Λ - W * Λ * Wᴴ) * (Uᴴ * F i * U)).trace.re) ^ 2 ≤
        2 * ((Λ - W * Λ * Wᴴ) * Htilde).trace.re := by
    intro W hW
    have hUW : U * W ∈ Matrix.unitaryGroup (Fin r) ℂ := Submonoid.mul_mem _ hU_mem hW
    have hle : obj (U * W) ≤ obj U := hU_max hUW
    let M' : Matrix (Fin r) (Fin r) ℂ := (U * W) * Λ * (U * W)ᴴ
    have hMsub : M - M' = U * (Λ - W * Λ * Wᴴ) * Uᴴ := by
      dsimp only [M, M']
      rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    have hcyc : ∀ X : Matrix (Fin r) (Fin r) ℂ,
        ((M - M') * X).trace = ((Λ - W * Λ * Wᴴ) * (Uᴴ * X * U)).trace := fun X => by
      rw [hMsub, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
      simp only [Matrix.mul_assoc]
    have hdiff_id : obj U - obj (U * W) =
        2 * ((M - M') * H).trace.re - ∑ i : Fin m, (((M - M') * F i).trace.re) ^ 2 := by
      have hHtr : ((M - M') * H).trace.re =
          ∑ i : Fin m, ((M - M') * F i).trace.re * (M * F i).trace.re := by
        dsimp only [H]
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
      rw [hHtr, Finset.mul_sum, ← Finset.sum_sub_distrib]
      dsimp only [obj, M, M']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : ((U * Λ * Uᴴ - U * W * Λ * (U * W)ᴴ) * F i).trace.re =
          (U * Λ * Uᴴ * F i).trace.re - (U * W * Λ * (U * W)ᴴ * F i).trace.re := by
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      rw [hsub]; ring
    have h0 : 0 ≤ obj U - obj (U * W) := sub_nonneg.mpr hle
    rw [hdiff_id, hcyc H] at h0
    have hsum_eq : ∑ i : Fin m, (((M - M') * F i).trace.re) ^ 2 =
        ∑ i : Fin m, (((Λ - W * Λ * Wᴴ) * (Uᴴ * F i * U)).trace.re) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by rw [hcyc (F i)]
    rw [hsum_eq] at h0
    linarith

  have hoff : ∀ j k : Fin r, j < k → Htilde j k = 0 := by
    intro j k hjk_lt
    have hjk : j ≠ k := ne_of_lt hjk_lt
    have hΔpos : 0 < d k - d j := by
      dsimp only [d]; have : (j.1 : ℝ) < (k.1 : ℝ) := Nat.cast_lt.mpr hjk_lt; linarith
    have hB_nonpos : ∀ ω : ℂ, ‖ω‖ = 1 → (ω * Htilde j k).re ≤ 0 := by
      intro ω hω
      by_contra hpos
      push Not at hpos
      set A : ℝ := (Htilde k k).re - (Htilde j j).re
      set B : ℝ := (ω * Htilde j k).re
      let s : ℝ := min (1 / 2) (B / (2 * (|A| + 1)))
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hpos (by positivity))
      have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
      have hs_le_B : s ≤ B / (2 * (|A| + 1)) := min_le_right _ _
      let c : ℝ := Real.sqrt (1 - s ^ 2)
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
        dsimp only [c]; rw [Real.sq_sqrt h1s]; ring
      have hc_ge : 1 / 2 ≤ c := by
        dsimp only [c]
        rw [Real.le_sqrt (by norm_num) (by nlinarith)]
        nlinarith
      have hW_opt := hopt (rot2Unitary hjk c s ω) (rot2Unitary_mem hjk hcs hω)
      have htr := rot2Unitary_trace_sub hjk d hcs hω hHtilde_herm
      have hnn : 0 ≤ ((Λ - rot2Unitary hjk c s ω * Λ * (rot2Unitary hjk c s ω)ᴴ) * Htilde).trace.re := by
        have hsum_nn : 0 ≤ ∑ i : Fin m, (((Λ - rot2Unitary hjk c s ω * Λ * (rot2Unitary hjk c s ω)ᴴ) *
            (Uᴴ * F i * U)).trace.re) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      rw [htr] at hnn
      have hlin : 0 ≤ s ^ 2 * A - 2 * c * s * B := by
        nlinarith [mul_le_mul_of_nonneg_left (show (0 : ℝ) ≤ 0 from le_rfl) hΔpos.le]
      have hdiv : 2 * c * B ≤ s * A := by nlinarith
      have h2cB : B ≤ 2 * c * B := by nlinarith
      have hsA : s * A ≤ B / 2 := by
        have h1 : s * A ≤ s * (|A| + 1) := by
          have : A ≤ |A| + 1 := by linarith [le_abs_self A]
          exact mul_le_mul_of_nonneg_left this hs_pos.le
        have h2 : s * (|A| + 1) ≤ (B / (2 * (|A| + 1))) * (|A| + 1) :=
          mul_le_mul_of_nonneg_right hs_le_B (by positivity)
        have h3 : (B / (2 * (|A| + 1))) * (|A| + 1) = B / 2 := by
          have hne' : (|A| + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne']
        linarith
      linarith
    have h1 := hB_nonpos 1 (by simp)
    have h2 := hB_nonpos (-1) (by simp)
    have h3 := hB_nonpos Complex.I (by simp)
    have h4 := hB_nonpos (-Complex.I) (by simp)
    simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re] at h1 h2 h3 h4
    apply Complex.ext
    · simp only [Complex.zero_re]; linarith
    · simp only [Complex.zero_im]; linarith
  have hHtilde_diag : Htilde = Matrix.diagonal (fun a => Complex.ofReal ((Htilde a a).re)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      have hst : star (Htilde a a) = Htilde a a := by
        have := congr_fun (congr_fun hHtilde_herm.eq a) a
        simpa [Matrix.conjTranspose_apply] using this
      apply Complex.ext
      · rfl
      · have him := congrArg Complex.im hst
        rw [Complex.star_def, Complex.conj_im] at him
        simp only [Complex.ofReal_im]; linarith
    · rw [Matrix.diagonal_apply_ne _ hab]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hoff a b hlt
      · have hst : Htilde a b = star (Htilde b a) := by
          have := congr_fun (congr_fun hHtilde_herm.eq a) b
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hst, hoff b a hgt, star_zero]

  have hgap : ∀ j k : Fin r, j < k → ν ^ 2 / 4 ≤ (Htilde k k).re - (Htilde j j).re := by
    intro j k hjk_lt
    have hjk : j ≠ k := ne_of_lt hjk_lt
    have hΔge1 : 1 ≤ d k - d j := by
      dsimp only [d]
      have hnat : j.1 + 1 ≤ k.1 := hjk_lt
      have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hnat
      linarith
    let s0 : ℝ := 1 / Real.sqrt 2
    have hcs0 : s0 ^ 2 + s0 ^ 2 = 1 := by
      dsimp only [s0]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; ring
    have hs0_sq : s0 ^ 2 = 1 / 2 := by
      dsimp only [s0]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h2s0 : 2 * s0 * s0 = 1 := by
      have : 2 * s0 * s0 = 2 * s0 ^ 2 := by ring
      rw [this, hs0_sq]; ring
    have htest : ∀ ω : ℂ, ‖ω‖ = 1 →
        ∑ i : Fin m, ((d k - d j) * ((1 / 2) * (((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) -
          (ω * (Uᴴ * F i * U) j k).re)) ^ 2 ≤
          (d k - d j) * ((Htilde k k).re - (Htilde j j).re) := by
      intro ω hω
      have hW_opt := hopt (rot2Unitary hjk s0 s0 ω) (rot2Unitary_mem hjk hcs0 hω)
      have htrH := rot2Unitary_trace_sub hjk d hcs0 hω hHtilde_herm
      rw [hs0_sq, h2s0, hoff j k hjk_lt, mul_zero, Complex.zero_re, mul_zero, sub_zero] at htrH
      rw [htrH] at hW_opt
      have hsum_eq : ∑ i : Fin m, (((Λ - rot2Unitary hjk s0 s0 ω * Λ * (rot2Unitary hjk s0 s0 ω)ᴴ) *
            (Uᴴ * F i * U)).trace.re) ^ 2 =
          ∑ i : Fin m, ((d k - d j) * ((1 / 2) * (((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) -
            (ω * (Uᴴ * F i * U) j k).re)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hYi_herm : (Uᴴ * F i * U).IsHermitian := by
          unfold Matrix.IsHermitian
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              (hFherm i).eq, Matrix.mul_assoc]
        rw [rot2Unitary_trace_sub hjk d hcs0 hω hYi_herm, hs0_sq, h2s0, one_mul]
      rw [hsum_eq] at hW_opt
      linarith
    have h1 := htest 1 (by simp)
    have h2 := htest (-1) (by simp)
    have h3 := htest Complex.I (by simp)
    have h4 := htest (-Complex.I) (by simp)
    have hsum4 : (d k - d j) ^ 2 * ∑ i : Fin m,
        ((((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) ^ 2 + 2 * ‖(Uᴴ * F i * U) j k‖ ^ 2) ≤
        4 * ((d k - d j) * ((Htilde k k).re - (Htilde j j).re)) := by
      have hlhs : (d k - d j) ^ 2 * ∑ i : Fin m,
          ((((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) ^ 2 + 2 * ‖(Uᴴ * F i * U) j k‖ ^ 2) =
          (∑ i : Fin m, ((d k - d j) * ((1 / 2) * (((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) -
            (1 * (Uᴴ * F i * U) j k).re)) ^ 2) +
          (∑ i : Fin m, ((d k - d j) * ((1 / 2) * (((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) -
            (-1 * (Uᴴ * F i * U) j k).re)) ^ 2) +
          (∑ i : Fin m, ((d k - d j) * ((1 / 2) * (((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) -
            (Complex.I * (Uᴴ * F i * U) j k).re)) ^ 2) +
          (∑ i : Fin m, ((d k - d j) * ((1 / 2) * (((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) -
            (-Complex.I * (Uᴴ * F i * U) j k).re)) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hns : ‖(Uᴴ * F i * U) j k‖ ^ 2 =
            ((Uᴴ * F i * U) j k).re ^ 2 + ((Uᴴ * F i * U) j k).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hns]
        simp only [one_mul, neg_mul, Complex.neg_re, Complex.I_mul_re]
        ring
      rw [hlhs]; linarith
    let u_j : Fin r → ℂ := fun a => U a j
    let u_k : Fin r → ℂ := fun a => U a k
    let R : Matrix (Fin r) (Fin r) ℂ := outerVec u_j u_j + outerVec u_k u_k
    have hRproj : IsRank2Proj R :=
      (frobSq_tracelessComp_unitary_plane hU_mem hjk (hFherm ⟨0, by omega⟩)).1
    have hlb : ν ^ 2 ≤ ∑ i : Fin m,
        ((((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) ^ 2 + 2 * ‖(Uᴴ * F i * U) j k‖ ^ 2) := by
      calc ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessComp R (F i)) := hFspread R hRproj
        _ = ∑ i : Fin m, ((((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re) ^ 2 / 2 +
            2 * ‖(Uᴴ * F i * U) j k‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => (frobSq_tracelessComp_unitary_plane hU_mem hjk (hFherm i)).2
        _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [sq_nonneg (((Uᴴ * F i * U) k k).re - ((Uᴴ * F i * U) j j).re)]
    have hΔ2 : (d k - d j) ^ 2 * ν ^ 2 ≤ 4 * ((d k - d j) * ((Htilde k k).re - (Htilde j j).re)) :=
      (mul_le_mul_of_nonneg_left hlb (sq_nonneg _)).trans hsum4
    have hΔpos : 0 < d k - d j := by linarith
    have hdiv : (d k - d j) * ν ^ 2 ≤ 4 * ((Htilde k k).re - (Htilde j j).re) :=
      le_of_mul_le_mul_left (by nlinarith) hΔpos
    nlinarith [sq_nonneg ν]

  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hM_frob : frobNorm M ≤ (r : ℝ) ^ 2 := by
    have hsq : frobSq M ≤ ((r : ℝ) ^ 2) ^ 2 := by
      have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := unitary_conjTranspose_mem hU_mem
      dsimp only [M]
      rw [frobSq_mul_unitary _ hUstar, frobSq_unitary_mul hU_mem, frobSq_diagonal]
      calc ∑ a : Fin r, ‖Complex.ofReal (d a)‖ ^ 2
          ≤ ∑ _a : Fin r, (r : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp only [d]; positivity)]
            have ha : d a ≤ (r : ℝ) := by
              dsimp only [d]
              have : a.1 + 1 ≤ r := a.2
              exact_mod_cast this
            exact pow_le_pow_left₀ (by dsimp only [d]; positivity) ha 2
        _ = (r : ℝ) ^ 3 := by simp [pow_succ]; ring
        _ ≤ ((r : ℝ) ^ 2) ^ 2 := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
            nlinarith [sq_nonneg (r : ℝ)]
    calc frobNorm M = Real.sqrt (frobSq M) := rfl
      _ ≤ Real.sqrt (((r : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (r : ℝ) ^ 2 := Real.sqrt_sq (sq_nonneg _)
  let tstar : Fin m → ℝ := fun i => (M * F i).trace.re / (r : ℝ) ^ 2
  let eigs : Fin r → ℝ := fun a => (Htilde a a).re / ((m : ℝ) * (r : ℝ) ^ 2)
  refine ⟨tstar, U, eigs, hU_mem, ?_, ?_, ?_⟩
  · intro i
    have habs : |(M * F i).trace.re| ≤ (r : ℝ) ^ 2 := by
      calc |(M * F i).trace.re| ≤ ‖(M * F i).trace‖ := Complex.abs_re_le_norm _
        _ ≤ frobNorm M * frobNorm (F i) := norm_trace_mul_le M (F i)
        _ ≤ (r : ℝ) ^ 2 * 1 := mul_le_mul hM_frob (hFfrob i) (frobNorm_nonneg _) (sq_nonneg _)
        _ = (r : ℝ) ^ 2 := mul_one _
    have hdiv : |tstar i| ≤ 1 := by
      dsimp only [tstar]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hr_pos), div_le_one (sq_pos_of_pos hr_pos)]
      exact habs
    exact abs_le.mp hdiv
  · have hscale : (∑ i : Fin m, Complex.ofReal (tstar i / (m : ℝ)) • F i) =
        Complex.ofReal (((m : ℝ) * (r : ℝ) ^ 2)⁻¹) • H := by
      dsimp only [H, tstar]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2; ring
    have hH_diag : H = U * Matrix.diagonal (fun a => Complex.ofReal ((Htilde a a).re)) * Uᴴ := by
      have hU2 : U * Uᴴ = 1 := unitary_mul_conjTranspose hU_mem
      calc H = (U * Uᴴ) * H * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = U * Htilde * Uᴴ := by dsimp only [Htilde]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun a => Complex.ofReal ((Htilde a a).re)) * Uᴴ := by
            conv_lhs => rw [hHtilde_diag]
    rw [hscale, hH_diag, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq, eigs,
                 ← Complex.ofReal_mul]
      congr 1; ring
    · simp [Matrix.diagonal_apply_ne _ hab]
  · intro j k hjk
    dsimp only [eigs]
    have hden : 0 < (m : ℝ) * (r : ℝ) ^ 2 := by positivity
    rw [← sub_div]
    calc ν ^ 2 / (4 * (m : ℝ) * (r : ℝ) ^ 2)
        = (ν ^ 2 / 4) / ((m : ℝ) * (r : ℝ) ^ 2) := by ring
      _ ≤ ((Htilde k k).re - (Htilde j j).re) / ((m : ℝ) * (r : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (hgap j k hjk) hden.le

noncomputable def traceGramMat {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun j k : Fin r => (A ^ (j.1 + k.1)).trace

noncomputable def traceGramDisc {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (traceGramMat A).det.re

private lemma card_pairs_lt_fin (r : ℕ) :
    2 * ∑ i : Fin r, (Finset.Ioi i).card = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.Ioi (0 : Fin (n + 1))).card = n := by
      have heq : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
        constructor
        · intro hx
          refine ⟨⟨x.1 - 1, by omega⟩, ?_⟩
          ext; simp only [Fin.val_succ]; omega
        · rintro ⟨y, rfl⟩; exact Fin.succ_pos y
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsucc : ∀ i : Fin n, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := fun i => by
      have heq : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Fin.coe_succEmb]
        constructor
        · intro hx
          have hx0 : 0 < x.1 := by
            have : i.1 + 1 < x.1 := hx; omega
          refine ⟨⟨x.1 - 1, by omega⟩, ?_, ?_⟩
          · change i.1 < x.1 - 1; have : i.1 + 1 < x.1 := hx; omega
          · ext; simp only [Fin.val_succ]; omega
        · rintro ⟨y, hy, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hy
      rw [heq, Finset.card_map]
    simp_rw [hsucc]
    rw [h0, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma traceGramDisc_eq_of_diag {r : ℕ} {A U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (d : Fin r → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun a => Complex.ofReal (d a)) * Uᴴ) :
    traceGramDisc A = (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (d j - d i)) ^ 2 := by
  have hU1 : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have hU2 : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hpow : ∀ n : ℕ, A ^ n = U * Matrix.diagonal (fun a => Complex.ofReal (d a) ^ n) * Uᴴ := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero]
      have h1 : Matrix.diagonal (fun _ : Fin r => (1 : ℂ)) = 1 := by
        ext a b; by_cases h : a = b <;> simp [h, Matrix.one_apply]
      rw [h1, Matrix.mul_one, hU2]
    | succ m ih =>
      rw [pow_succ, ih, hdiag]
      calc U * Matrix.diagonal (fun a => Complex.ofReal (d a) ^ m) * Uᴴ *
            (U * Matrix.diagonal (fun a => Complex.ofReal (d a)) * Uᴴ)
          = U * Matrix.diagonal (fun a => Complex.ofReal (d a) ^ m) * (Uᴴ * U) *
            Matrix.diagonal (fun a => Complex.ofReal (d a)) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun a => Complex.ofReal (d a) ^ m) *
            Matrix.diagonal (fun a => Complex.ofReal (d a))) * Uᴴ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun a => Complex.ofReal (d a) ^ (m + 1)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
            rfl
  have htr : ∀ n : ℕ, (A ^ n).trace = ∑ a : Fin r, Complex.ofReal (d a) ^ n := fun n => by
    rw [hpow n, Matrix.mul_assoc, Matrix.trace_mul_comm U,
        Matrix.mul_assoc (Matrix.diagonal _), hU1, Matrix.mul_one, Matrix.trace_diagonal]
  let V : Matrix (Fin r) (Fin r) ℂ := Matrix.vandermonde (fun a => Complex.ofReal (d a))
  have hG : traceGramMat A = Vᵀ * V := by
    ext j k
    simp only [traceGramMat, Matrix.of_apply]
    rw [htr]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.vandermonde_apply, pow_add]
  unfold traceGramDisc
  rw [hG, Matrix.det_mul, Matrix.det_transpose, ← sq]
  have hVdet : V.det = Complex.ofReal (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (d j - d i)) := by
    dsimp only [V]
    rw [Matrix.det_vandermonde, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sub]
  rw [hVdet, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma traceGramDisc_ge_of_gap {r : ℕ} {A U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin r) ℂ) (d : Fin r → ℝ)
    (hdiag : A = U * Matrix.diagonal (fun a => Complex.ofReal (d a)) * Uᴴ)
    {g : ℝ} (hg : 0 ≤ g) (hgap : ∀ i j : Fin r, i < j → g ≤ d j - d i) :
    g ^ (r * (r - 1)) ≤ traceGramDisc A := by
  rw [traceGramDisc_eq_of_diag hU d hdiag]
  have hprod_ge : g ^ (∑ i : Fin r, (Finset.Ioi i).card) ≤
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (d j - d i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun i _ => pow_nonneg hg _) fun i _ => ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => hg) fun j hj => hgap i j (Finset.mem_Ioi.mp hj)
  have hsq := pow_le_pow_left₀ (pow_nonneg hg _) hprod_ge 2
  rw [← pow_mul, mul_comm _ 2, card_pairs_lt_fin r] at hsq
  exact hsq

private lemma traceGramDisc_nonneg_of_herm {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) : 0 ≤ traceGramDisc A := by
  rw [traceGramDisc_eq_of_diag hA.eigenvectorUnitary.2 hA.eigenvalues (spectral_decomp_mul hA)]
  exact sq_nonneg _

private lemma traceGramDisc_le_minGap {r : ℕ} (hr : 2 ≤ r) {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.IsHermitian) (hfrob : frobNorm A ≤ 1) :
    traceGramDisc A ≤ (2 : ℝ) ^ (r * (r - 1)) * (minGap hA) ^ 2 := by
  let Uord : Matrix (Fin r) (Fin r) ℂ := fun a j => ordEigVec hA j a
  have hUord : Uord ∈ Matrix.unitaryGroup (Fin r) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    exact ordEigVec_orthonormal hA i j
  have hdiag : A = Uord * Matrix.diagonal (fun j => Complex.ofReal (ordEig hA j)) * Uordᴴ := by
    have hid := hermMap_eq_sum_ordProj hA id
    rw [hermMap_id] at hid
    conv_lhs => rw [hid]
    ext a b
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [id_eq, Matrix.smul_apply, smul_eq_mul, ordProj, Uord]
    ring
  rw [traceGramDisc_eq_of_diag hUord (ordEig hA) hdiag]
  have heig_le : ∀ a : Fin r, |ordEig hA a| ≤ 1 := fun a => by
    have h1 := vecNorm_mulVec_le_opNorm A (ordEigVec hA a)
    rw [ordEigVec_mulVec hA a, vecNorm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    have hnv : vecNorm (ordEigVec hA a) = 1 := by
      unfold vecNorm; rw [ordEigVec_vecSq hA a, Real.sqrt_one]
    rw [hnv, mul_one, mul_one] at h1
    exact h1.trans ((opNorm_le_frobNorm A).trans hfrob)
  have hdiff_le2 : ∀ i j : Fin r, i < j → ordEig hA j - ordEig hA i ≤ 2 := fun i j _ => by
    have hi := (abs_le.mp (heig_le i)).1
    have hj := (abs_le.mp (heig_le j)).2
    linarith
  have h01 : (⟨0, by omega⟩ : Fin r) < ⟨1, by omega⟩ := by change (0 : ℕ) < 1; omega
  have hex : ∃ p : Fin r × Fin r, p.1 < p.2 := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), h01⟩
  let S : Finset (Fin r × Fin r) := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
  have hS_ne : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01⟩⟩
  have hmem := Finset.min'_mem (S.image fun p => ordEig hA p.2 - ordEig hA p.1) (hS_ne.image _)
  rcases Finset.mem_image.mp hmem with ⟨p₀, hp₀S, hp₀_eq⟩
  have hmin_eq : ordEig hA p₀.2 - ordEig hA p₀.1 = minGap hA := by
    unfold minGap; rw [dif_pos hex]; exact hp₀_eq
  have hS_sigma : S = (Finset.univ.sigma (fun i : Fin r => Finset.Ioi i)).map
      ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ := by
    ext ⟨i, j⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
               Finset.mem_Ioi]
    exact ⟨fun h => ⟨⟨i, j⟩, h, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ => by cases heq; exact hab⟩
  have hprod_eq : ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (ordEig hA j - ordEig hA i) =
      ∏ p ∈ S, (ordEig hA p.2 - ordEig hA p.1) := by
    rw [hS_sigma, Finset.prod_map, Finset.prod_sigma]
    rfl
  have hS_card : S.card = ∑ i : Fin r, (Finset.Ioi i).card := by
    rw [hS_sigma, Finset.card_map, Finset.card_sigma]
  rw [hprod_eq, ← Finset.mul_prod_erase S _ hp₀S, hmin_eq]
  have hrest : ∏ p ∈ S.erase p₀, (ordEig hA p.2 - ordEig hA p.1) ≤ (2 : ℝ) ^ S.card := by
    calc ∏ p ∈ S.erase p₀, (ordEig hA p.2 - ordEig hA p.1)
        ≤ ∏ _p ∈ S.erase p₀, (2 : ℝ) := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
            linarith [ordEig_mono hA hlt.le]
          · exact hdiff_le2 p.1 p.2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
      _ = (2 : ℝ) ^ (S.erase p₀).card := Finset.prod_const _
      _ ≤ (2 : ℝ) ^ S.card := pow_le_pow_right₀ (by norm_num) (Finset.card_erase_le)
  have hprod_le : minGap hA * ∏ p ∈ S.erase p₀, (ordEig hA p.2 - ordEig hA p.1) ≤
      (2 : ℝ) ^ S.card * minGap hA := by
    rw [mul_comm ((2 : ℝ) ^ S.card)]
    exact mul_le_mul_of_nonneg_left hrest (minGap_nonneg hA)
  have hprod_nn : 0 ≤ minGap hA * ∏ p ∈ S.erase p₀, (ordEig hA p.2 - ordEig hA p.1) :=
    mul_nonneg (minGap_nonneg hA) (Finset.prod_nonneg fun p hp => by
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
      linarith [ordEig_mono hA hlt.le])
  calc (minGap hA * ∏ p ∈ S.erase p₀, (ordEig hA p.2 - ordEig hA p.1)) ^ 2
      ≤ ((2 : ℝ) ^ S.card * minGap hA) ^ 2 := pow_le_pow_left₀ hprod_nn hprod_le 2
    _ = (2 : ℝ) ^ (2 * S.card) * (minGap hA) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm S.card 2]
    _ = (2 : ℝ) ^ (r * (r - 1)) * (minGap hA) ^ 2 := by rw [hS_card, card_pairs_lt_fin r]

private lemma natDegree_finset_sum_le {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
              (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma traceGramDisc_poly_coord {r : ℕ} (A₀ B₀ : Matrix (Fin r) (Fin r) ℂ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * r ^ 2 ∧
      ∀ x : ℝ, traceGramDisc (A₀ + Complex.ofReal x • B₀) = p.eval x := by
  let Pmat : Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
    Matrix.of fun a b => Polynomial.C (A₀ a b) + Polynomial.C (B₀ a b) * Polynomial.X
  have hPdeg : ∀ n : ℕ, ∀ a b : Fin r, ((Pmat ^ n) a b).natDegree ≤ n := by
    intro n
    induction n with
    | zero =>
      intro a b
      rw [pow_zero]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    | succ m ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine natDegree_finset_sum_le Finset.univ _ (m + 1) fun k _ => ?_
      have h1 : ((Pmat ^ m) a k * Pmat k b).natDegree ≤
          ((Pmat ^ m) a k).natDegree + (Pmat k b).natDegree := Polynomial.natDegree_mul_le
      have h2 : (Pmat k b).natDegree ≤ 1 := by
        dsimp only [Pmat, Matrix.of_apply]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      linarith [ih a k]
  let Gpoly : Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
    Matrix.of fun j k => (Pmat ^ (j.1 + k.1)).trace
  have hGdeg : ∀ j k : Fin r, (Gpoly j k).natDegree ≤ 2 * r := fun j k => by
    dsimp only [Gpoly, Matrix.of_apply]
    unfold Matrix.trace
    refine natDegree_finset_sum_le Finset.univ _ (2 * r) fun a _ => ?_
    exact (hPdeg (j.1 + k.1) a a).trans (by omega)
  have hdet_deg : Gpoly.det.natDegree ≤ 2 * r ^ 2 := by
    rw [Matrix.det_apply]
    refine natDegree_finset_sum_le Finset.univ _ (2 * r ^ 2) fun σ _ => ?_
    have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin r, Gpoly (σ i) i).natDegree ≤
        (∏ i : Fin r, Gpoly (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    refine hsmul.trans ((Polynomial.natDegree_prod_le Finset.univ _).trans ?_)
    calc ∑ i : Fin r, (Gpoly (σ i) i).natDegree
        ≤ ∑ _i : Fin r, (2 * r) := Finset.sum_le_sum fun i _ => hGdeg (σ i) i
      _ = 2 * r ^ 2 := by simp [sq]; ring
  let p : Polynomial ℝ :=
    ∑ k ∈ Finset.range (2 * r ^ 2 + 1), Polynomial.C ((Gpoly.det.coeff k).re) * Polynomial.X ^ k
  refine ⟨p, ?_, ?_⟩
  · refine natDegree_finset_sum_le _ _ (2 * r ^ 2) fun k hk => ?_
    have hkle : k ≤ 2 * r ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact Polynomial.natDegree_mul_le.trans (by simp [hkle])
  · intro x
    let ev : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom (Complex.ofReal x)
    have hmapP : ev.mapMatrix Pmat = A₀ + Complex.ofReal x • B₀ := by
      ext a b
      simp only [ev, Pmat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
                 Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                 Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
                 Polynomial.eval_C, Polynomial.eval_X]
      ring
    have hmapG : ev.mapMatrix Gpoly = traceGramMat (A₀ + Complex.ofReal x • B₀) := by
      ext j k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Gpoly, traceGramMat, Matrix.of_apply,
                 Matrix.trace, Matrix.diag_apply, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpow_map : (ev.mapMatrix (Pmat ^ (j.1 + k.1))) a a =
          ((A₀ + Complex.ofReal x • B₀) ^ (j.1 + k.1)) a a := by
        rw [map_pow, hmapP]
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using hpow_map
    have hdet_eval : Polynomial.eval (Complex.ofReal x) Gpoly.det =
        (traceGramMat (A₀ + Complex.ofReal x • B₀)).det := by
      have h := ev.map_det Gpoly
      rw [hmapG] at h
      exact h
    unfold traceGramDisc
    rw [← hdet_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdet_deg), Complex.re_sum]
    dsimp only [p]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]

noncomputable def unitGrid (Q : ℕ) (j : Fin Q) : ℝ :=
  -1 + 2 * (j.1 : ℝ) / ((Q : ℝ) - 1)

private lemma unitGrid_mem_Icc {Q : ℕ} (hQ : 2 ≤ Q) (j : Fin Q) :
    -1 ≤ unitGrid Q j ∧ unitGrid Q j ≤ 1 := by
  have hden : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  have hj_le : (j.1 : ℝ) ≤ (Q : ℝ) - 1 := by
    have : j.1 + 1 ≤ Q := j.2
    have hcast : (j.1 : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast this
    linarith
  unfold unitGrid
  constructor
  · have : 0 ≤ 2 * (j.1 : ℝ) / ((Q : ℝ) - 1) := by positivity
    linarith
  · have hfrac : 2 * (j.1 : ℝ) / ((Q : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hden]; linarith
    linarith

private lemma unitGrid_sub_ge {Q : ℕ} (hQ : 2 ≤ Q) {j k : Fin Q} (hjk : j ≠ k) :
    2 / (Q : ℝ) ≤ |unitGrid Q j - unitGrid Q k| := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hden : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  unfold unitGrid
  have hdiff : (-1 + 2 * (j.1 : ℝ) / ((Q : ℝ) - 1)) - (-1 + 2 * (k.1 : ℝ) / ((Q : ℝ) - 1)) =
      2 * ((j.1 : ℝ) - (k.1 : ℝ)) / ((Q : ℝ) - 1) := by ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hden]
  have hjk1 : 1 ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast (show j.1 + 1 ≤ k.1 by omega)
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (show k.1 + 1 ≤ j.1 by omega)
      rw [abs_of_pos (by linarith)]; linarith
  calc 2 / (Q : ℝ) ≤ 2 / ((Q : ℝ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) hden (by linarith)
    _ = 2 * 1 / ((Q : ℝ) - 1) := by ring
    _ ≤ 2 * |(j.1 : ℝ) - (k.1 : ℝ)| / ((Q : ℝ) - 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hjk1 (by norm_num)) hden.le

private lemma unitGrid_injective {Q : ℕ} (hQ : 2 ≤ Q) : Function.Injective (unitGrid Q) := by
  intro j k hjk
  by_contra hne
  have h := unitGrid_sub_ge hQ hne
  rw [hjk, sub_self, abs_zero] at h
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have : (0 : ℝ) < 2 / (Q : ℝ) := div_pos (by norm_num) hQ_pos
  linarith

private lemma lagrange_anticonc_1d {D Q : ℕ} (hQ : 2 ≤ Q) (_hDQ : D + 1 ≤ Q)
    (p : Polynomial ℝ) (hdeg : p.natDegree ≤ D)
    {xstar M : ℝ} (hx1 : -1 ≤ xstar) (hx2 : xstar ≤ 1) (hM : 0 < M)
    (heval : M ≤ |p.eval xstar|) :
    let Llag : ℝ := ((D : ℝ) + 1) * (Q : ℝ) ^ D
    avgR (fun j : Fin Q => if |p.eval (unitGrid Q j)| ≤ M / (2 * Llag) then (1 : ℝ) else 0) ≤
      (D : ℝ) / (Q : ℝ) := by
  intro Llag
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hLlag_pos : 0 < Llag := by dsimp only [Llag]; positivity
  let bad : Finset (Fin Q) := Finset.univ.filter fun j => |p.eval (unitGrid Q j)| ≤ M / (2 * Llag)
  have hbad_card : bad.card ≤ D := by
    by_contra hgt
    push Not at hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    let lagPoly : Fin Q → Polynomial ℝ := fun j =>
      ∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (unitGrid Q k)) *
        Polynomial.C ((unitGrid Q j - unitGrid Q k)⁻¹)
    let q : Polynomial ℝ := p - ∑ j ∈ S, Polynomial.C (p.eval (unitGrid Q j)) * lagPoly j
    have hq_deg : q.natDegree ≤ D := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdeg ?_)
      refine natDegree_finset_sum_le S _ D fun j hj => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ k ∈ S.erase j, ((Polynomial.X - Polynomial.C (unitGrid Q k)) *
              Polynomial.C ((unitGrid Q j - unitGrid Q k)⁻¹)).natDegree
          ≤ ∑ _k ∈ S.erase j, 1 := by
            refine Finset.sum_le_sum fun k _ => Polynomial.natDegree_mul_le.trans ?_
            rw [Polynomial.natDegree_C, add_zero]
            exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
        _ = (S.erase j).card := by simp
        _ = D := by rw [Finset.card_erase_of_mem hj, hScard]; omega
    have hq_zero_on : ∀ j ∈ S, q.eval (unitGrid Q j) = 0 := by
      intro j hj
      dsimp only [q]
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Finset.sum_eq_single j]
      · rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hlag1 : (lagPoly j).eval (unitGrid Q j) = 1 := by
          dsimp only [lagPoly]
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_one fun k hk => ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hne : unitGrid Q j - unitGrid Q k ≠ 0 :=
            sub_ne_zero.mpr (fun heq => hkj (unitGrid_injective hQ heq).symm)
          simp [hne]
        rw [hlag1, mul_one, sub_self]
      · intro l hl hlj
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        have hlag0 : (lagPoly l).eval (unitGrid Q j) = 0 := by
          dsimp only [lagPoly]
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hlj, hj⟩) ?_
          simp
        rw [hlag0, mul_zero]
      · intro h; exact absurd hj h
    have hq_eq0 : q = 0 := by
      by_contra hqne
      have hsub_roots : S.image (unitGrid Q) ⊆ q.roots.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, hjS, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqne).mpr (hq_zero_on j hjS))
      have hcard_img : (S.image (unitGrid Q)).card = D + 1 := by
        rw [Finset.card_image_of_injective _ (unitGrid_injective hQ), hScard]
      have hle : D + 1 ≤ D := calc D + 1 = (S.image (unitGrid Q)).card := hcard_img.symm
        _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
        _ ≤ q.natDegree := Polynomial.card_roots' q
        _ ≤ D := hq_deg
      omega
    have hp_interp : p.eval xstar =
        ∑ j ∈ S, p.eval (unitGrid Q j) * (lagPoly j).eval xstar := by
      have h0 : q.eval xstar = 0 := by rw [hq_eq0, Polynomial.eval_zero]
      dsimp only [q] at h0
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at h0
      have hsum : ∑ j ∈ S, (Polynomial.C (p.eval (unitGrid Q j)) * lagPoly j).eval xstar =
          ∑ j ∈ S, p.eval (unitGrid Q j) * (lagPoly j).eval xstar := by
        refine Finset.sum_congr rfl fun j _ => by simp
      linarith
    have hlag_bd : ∀ j ∈ S, |(lagPoly j).eval xstar| ≤ (Q : ℝ) ^ D := by
      intro j hj
      dsimp only [lagPoly]
      rw [Polynomial.eval_prod, Finset.abs_prod]
      have hcard_e : (S.erase j).card = D := by rw [Finset.card_erase_of_mem hj, hScard]; omega
      calc ∏ k ∈ S.erase j, |((Polynomial.X - Polynomial.C (unitGrid Q k)) *
              Polynomial.C ((unitGrid Q j - unitGrid Q k)⁻¹)).eval xstar|
          ≤ ∏ _k ∈ S.erase j, (Q : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k hk => ?_
            have hkj : j ≠ k := (Finset.ne_of_mem_erase hk).symm
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                       abs_mul, abs_inv]
            have hnum : |xstar - unitGrid Q k| ≤ 2 := by
              have hkI := unitGrid_mem_Icc hQ k
              rw [abs_le]; constructor <;> linarith
            have hden_ge : 2 / (Q : ℝ) ≤ |unitGrid Q j - unitGrid Q k| := unitGrid_sub_ge hQ hkj
            have hden_pos : 0 < |unitGrid Q j - unitGrid Q k| :=
              lt_of_lt_of_le (div_pos (by norm_num) hQ_pos) hden_ge
            rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]
            have hmul := mul_le_mul_of_nonneg_left hden_ge hQ_pos.le
            have hcancel : (Q : ℝ) * (2 / (Q : ℝ)) = 2 := by field_simp [hQ_pos.ne']
            linarith
        _ = (Q : ℝ) ^ D := by rw [Finset.prod_const, hcard_e]
    have hupper : |p.eval xstar| ≤ M / 2 := by
      rw [hp_interp]
      calc |∑ j ∈ S, p.eval (unitGrid Q j) * (lagPoly j).eval xstar|
          ≤ ∑ j ∈ S, |p.eval (unitGrid Q j) * (lagPoly j).eval xstar| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ S, (M / (2 * Llag)) * (Q : ℝ) ^ D := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul]
            have hbad_j : |p.eval (unitGrid Q j)| ≤ M / (2 * Llag) :=
              (Finset.mem_filter.mp (hSsub hj)).2
            exact mul_le_mul hbad_j (hlag_bd j hj) (abs_nonneg _) (by positivity)
        _ = ((D : ℝ) + 1) * ((M / (2 * Llag)) * (Q : ℝ) ^ D) := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul]; push_cast; ring
        _ = M / 2 := by
            dsimp only [Llag]; field_simp [hQ_pos.ne', (show (D : ℝ) + 1 ≠ 0 by positivity)]
    linarith
  have havg_eq : avgR (fun j : Fin Q => if |p.eval (unitGrid Q j)| ≤ M / (2 * Llag) then (1 : ℝ) else 0) =
      (bad.card : ℝ) / (Q : ℝ) := by
    unfold avgR
    rw [Fintype.card_fin, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    conv_rhs => rw [div_eq_inv_mul]
  rw [havg_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hbad_card) hQ_pos.le

private lemma lagrange_anticonc_nd {D Q : ℕ} (hQ : 2 ≤ Q) (hDQ : D + 1 ≤ Q) :
    ∀ (m : ℕ) (P : (Fin m → ℝ) → ℝ),
      (∀ (i : Fin m) (t : Fin m → ℝ), ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
        ∀ x : ℝ, P (Function.update t i x) = p.eval x) →
      ∀ (tstar : Fin m → ℝ) (M : ℝ),
        (∀ i, -1 ≤ tstar i ∧ tstar i ≤ 1) →
        0 < M → M ≤ |P tstar| →
        let Llag : ℝ := ((D : ℝ) + 1) * (Q : ℝ) ^ D
        avgR (fun idx : Fin m → Fin Q =>
          if |P (fun i => unitGrid Q (idx i))| < M / (2 * Llag) ^ m then (1 : ℝ) else 0) ≤
          (m : ℝ) * (D : ℝ) / (Q : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro P _ tstar M _ _ hPt Llag
    have hfun : (fun idx : Fin 0 → Fin Q =>
        if |P (fun i => unitGrid Q (idx i))| < M / (2 * Llag) ^ 0 then (1 : ℝ) else 0) =
        fun _ => (0 : ℝ) := by
      ext idx
      have heq : (fun i : Fin 0 => unitGrid Q (idx i)) = tstar := funext fun i => Fin.elim0 i
      rw [heq, pow_zero, div_one, if_neg (not_lt.mpr hPt)]
    rw [hfun, avgR_const]; simp
  | succ n ih =>
    intro P hP tstar M htstar hM hPt Llag
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have hLlag_pos : 0 < Llag := by dsimp only [Llag]; positivity
    have hQne : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
    obtain ⟨p₀, hp₀_deg, hp₀_eval⟩ := hP 0 tstar
    have hp₀_at : M ≤ |p₀.eval (tstar 0)| := by
      have hupd : Function.update tstar 0 (tstar 0) = tstar := Function.update_eq_self 0 tstar
      rw [← hp₀_eval (tstar 0), hupd]
      exact hPt
    have h1d := lagrange_anticonc_1d hQ hDQ p₀ hp₀_deg (htstar 0).1 (htstar 0).2 hM hp₀_at
    let e : Fin Q × (Fin n → Fin Q) ≃ (Fin (n + 1) → Fin Q) :=
      { toFun := fun pair => Fin.cons pair.1 pair.2
        invFun := fun f => (f 0, fun k => f k.succ)
        left_inv := fun pair => by
          ext
          · simp
          · simp
        right_inv := fun f => by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← avgR_equiv e, avgR_prod]
    let M' : ℝ := M / (2 * Llag)
    have hM'_pos : 0 < M' := div_pos hM (by positivity)
    have hM'_div : M' / (2 * Llag) ^ n = M / (2 * Llag) ^ (n + 1) := by
      dsimp only [M']; rw [div_div, ← pow_succ']
    have hinner : ∀ j : Fin Q,
        avgR (fun idx' : Fin n → Fin Q =>
          if |P (fun i => unitGrid Q (e (j, idx') i))| < M / (2 * Llag) ^ (n + 1) then (1 : ℝ) else 0) ≤
          (if |p₀.eval (unitGrid Q j)| ≤ M / (2 * Llag) then (1 : ℝ) else 0) +
          (n : ℝ) * (D : ℝ) / (Q : ℝ) := fun j => by
      by_cases hj : |p₀.eval (unitGrid Q j)| ≤ M / (2 * Llag)
      · rw [if_pos hj]
        have hle1 : avgR (fun idx' : Fin n → Fin Q =>
            if |P (fun i => unitGrid Q (e (j, idx') i))| < M / (2 * Llag) ^ (n + 1) then (1 : ℝ) else 0) ≤ 1 :=
          avgR_le_const fun _ => by split_ifs <;> norm_num
        have hnn : 0 ≤ (n : ℝ) * (D : ℝ) / (Q : ℝ) := by positivity
        linarith
      · rw [if_neg hj, zero_add]
        push Not at hj
        let Pj : (Fin n → ℝ) → ℝ := fun s => P (Fin.cons (unitGrid Q j) s)
        have hPj : ∀ (k : Fin n) (s : Fin n → ℝ), ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
            ∀ x : ℝ, Pj (Function.update s k x) = p.eval x := fun k s => by
          obtain ⟨p, hpdeg, hpeval⟩ := hP k.succ (Fin.cons (unitGrid Q j) s)
          refine ⟨p, hpdeg, fun x => ?_⟩
          have hupd : Fin.cons (α := fun _ => ℝ) (unitGrid Q j) (Function.update s k x) =
              Function.update (Fin.cons (α := fun _ => ℝ) (unitGrid Q j) s) k.succ x := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
            · intro l
              by_cases hlk : l = k
              · subst hlk; simp
              · simp [hlk]
          dsimp only [Pj]; rw [hupd, hpeval x]
        have hPj_at : M' ≤ |Pj (fun k => tstar k.succ)| := by
          have hcons : Fin.cons (unitGrid Q j) (fun k : Fin n => tstar k.succ) =
              Function.update tstar 0 (unitGrid Q j) := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro l; simp
          dsimp only [Pj, M']
          rw [hcons, hp₀_eval (unitGrid Q j)]
          exact hj.le
        have hih := ih Pj hPj (fun k => tstar k.succ) M' (fun k => htstar k.succ) hM'_pos hPj_at
        have heq_fn : (fun idx' : Fin n → Fin Q =>
              if |P (fun i => unitGrid Q (e (j, idx') i))| < M / (2 * Llag) ^ (n + 1) then (1 : ℝ) else 0) =
            (fun idx' : Fin n → Fin Q =>
              if |Pj (fun k => unitGrid Q (idx' k))| < M' / (2 * Llag) ^ n then (1 : ℝ) else 0) := by
          ext idx'
          have harg : (fun i : Fin (n + 1) => unitGrid Q (e (j, idx') i)) =
              Fin.cons (unitGrid Q j) (fun k => unitGrid Q (idx' k)) := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
          dsimp only [Pj]
          rw [harg, hM'_div]
        rw [heq_fn]
        exact hih
    calc avgR (fun j : Fin Q => avgR (fun idx' : Fin n → Fin Q =>
            if |P (fun i => unitGrid Q (e (j, idx') i))| < M / (2 * Llag) ^ (n + 1) then (1 : ℝ) else 0))
        ≤ avgR (fun j : Fin Q =>
            (if |p₀.eval (unitGrid Q j)| ≤ M / (2 * Llag) then (1 : ℝ) else 0) +
            (n : ℝ) * (D : ℝ) / (Q : ℝ)) := avgR_mono hinner
      _ = avgR (fun j : Fin Q => if |p₀.eval (unitGrid Q j)| ≤ M / (2 * Llag) then (1 : ℝ) else 0) +
          (n : ℝ) * (D : ℝ) / (Q : ℝ) := by rw [avgR_add, avgR_const]
      _ ≤ (D : ℝ) / (Q : ℝ) + (n : ℝ) * (D : ℝ) / (Q : ℝ) := add_le_add h1d le_rfl
      _ = ((n + 1 : ℕ) : ℝ) * (D : ℝ) / (Q : ℝ) := by push_cast; ring

lemma lem_gap_grid (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η) :
    let D : ℕ := 2 * r ^ 2
    let Q : ℕ := max (D + 1) (Nat.ceil (4 * (m : ℝ) * (D : ℝ) / η) + 1)
    let Llag : ℝ := ((D : ℝ) + 1) * (Q : ℝ) ^ D
    let M₀ : ℝ := (ν ^ 2 / (4 * (m : ℝ) * (r : ℝ) ^ 2)) ^ (r * (r - 1))
    let M₁ : ℝ := M₀ / (2 * Llag) ^ m
    let γ : ℝ := min 1 ((1 / 2) * Real.sqrt (M₁ / (2 : ℝ) ^ (r * (r - 1))))
    2 ≤ Q ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∀ (F : Fin m → Matrix (Fin r) (Fin r) ℂ)
      (hFherm : ∀ i, (F i).IsHermitian)
      (_hFfrob : ∀ i, frobNorm (F i) ≤ 1)
      (_hFspread : ∀ R, IsRank2Proj R → ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessComp R (F i))),
      let H : (Fin m → Fin Q) → Matrix (Fin r) (Fin r) ℂ := fun idx =>
        ∑ i : Fin m, Complex.ofReal (unitGrid Q (idx i) / (m : ℝ)) • F i
      have hH_herm : ∀ idx, (H idx).IsHermitian := fun _idx =>
        isHermitian_sum _ fun i _ => isHermitian_ofReal_smul _ (hFherm i)
      avgR (fun idx : Fin m → Fin Q => if minGap (hH_herm idx) ≤ γ then (1 : ℝ) else 0) < η / 4 := by
  intro D Q Llag M₀ M₁ γ
  have hD_ge : 8 ≤ D := by dsimp only [D]; nlinarith
  have hDQ : D + 1 ≤ Q := le_max_left _ _
  have hQ2 : 2 ≤ Q := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hLlag_pos : 0 < Llag := by dsimp only [Llag]; positivity
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    refine lt_min (by norm_num) ?_
    have : 0 < M₁ / (2 : ℝ) ^ (r * (r - 1)) := by positivity
    positivity
  have hγ_le1 : γ ≤ 1 := min_le_left _ _
  refine ⟨hQ2, hγ_pos, hγ_le1, ?_⟩
  intro F hFherm hFfrob hFspread H hH_herm
  obtain ⟨tstar, U, eigs, hU_mem, htstar, hHstar_diag, hgap⟩ :=
    exists_well_separated_combo hr hm hν F hFherm hFfrob hFspread
  let P : (Fin m → ℝ) → ℝ := fun t =>
    traceGramDisc (∑ i : Fin m, Complex.ofReal (t i / (m : ℝ)) • F i)
  have hP_deg : ∀ (i : Fin m) (t : Fin m → ℝ), ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      ∀ x : ℝ, P (Function.update t i x) = p.eval x := fun i t => by
    let A₀ : Matrix (Fin r) (Fin r) ℂ :=
      ∑ j ∈ Finset.univ.erase i, Complex.ofReal (t j / (m : ℝ)) • F j
    let B₀ : Matrix (Fin r) (Fin r) ℂ := Complex.ofReal ((m : ℝ)⁻¹) • F i
    obtain ⟨p, hpdeg, hpeval⟩ := traceGramDisc_poly_coord A₀ B₀
    refine ⟨p, hpdeg, fun x => ?_⟩
    dsimp only [P]
    rw [← hpeval x]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · dsimp only [B₀]; rw [smul_smul, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hPtstar : M₀ ≤ |P tstar| := by
    have hge : M₀ ≤ P tstar := by
      dsimp only [P, M₀]
      exact traceGramDisc_ge_of_gap hU_mem eigs hHstar_diag (by positivity) hgap
    exact hge.trans (le_abs_self _)
  have hanticonc := lagrange_anticonc_nd hQ2 hDQ m P hP_deg tstar M₀ htstar hM₀_pos hPtstar
  have hH_frob : ∀ idx : Fin m → Fin Q, frobNorm (H idx) ≤ 1 := fun idx => by
    have hsum : frobNorm (H idx) ≤ ∑ i : Fin m, frobNorm (Complex.ofReal (unitGrid Q (idx i) / (m : ℝ)) • F i) :=
      frobNorm_sum_le _ _
    calc frobNorm (H idx)
        ≤ ∑ i : Fin m, frobNorm (Complex.ofReal (unitGrid Q (idx i) / (m : ℝ)) • F i) := hsum
      _ ≤ ∑ _i : Fin m, ((m : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hm_pos]
          have hgi : |unitGrid Q (idx i)| ≤ 1 := abs_le.mpr (unitGrid_mem_Icc hQ2 (idx i))
          have h1 : |unitGrid Q (idx i)| / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]; nlinarith [inv_nonneg.mpr hm_pos.le]
          calc |unitGrid Q (idx i)| / (m : ℝ) * frobNorm (F i)
              ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul h1 (hFfrob i) (frobNorm_nonneg _) (inv_nonneg.mpr hm_pos.le)
            _ = (m : ℝ)⁻¹ := mul_one _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_inv_cancel₀ hm_pos.ne']
  have hmono : avgR (fun idx : Fin m → Fin Q => if minGap (hH_herm idx) ≤ γ then (1 : ℝ) else 0) ≤
      avgR (fun idx : Fin m → Fin Q =>
        if |P (fun i => unitGrid Q (idx i))| < M₁ then (1 : ℝ) else 0) := by
    refine avgR_mono fun idx => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hdisc_nn : 0 ≤ P (fun i => unitGrid Q (idx i)) :=
        traceGramDisc_nonneg_of_herm (hH_herm idx)
      have hdisc_le : P (fun i => unitGrid Q (idx i)) ≤ (2 : ℝ) ^ (r * (r - 1)) * (minGap (hH_herm idx)) ^ 2 :=
        traceGramDisc_le_minGap hr (hH_herm idx) (hH_frob idx)
      have hγ_le2 : γ ≤ (1 / 2) * Real.sqrt (M₁ / (2 : ℝ) ^ (r * (r - 1))) := min_le_right _ _
      have hγsq : γ ^ 2 ≤ M₁ / (4 * (2 : ℝ) ^ (r * (r - 1))) := by
        have h1sq := pow_le_pow_left₀ hγ_pos.le hγ_le2 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h1sq
        have heq : (1 / 2 : ℝ) ^ 2 * (M₁ / (2 : ℝ) ^ (r * (r - 1))) =
            M₁ / (4 * (2 : ℝ) ^ (r * (r - 1))) := by ring
        linarith
      have hmg_sq : (minGap (hH_herm idx)) ^ 2 ≤ γ ^ 2 :=
        pow_le_pow_left₀ (minGap_nonneg _) h1 2
      have h2pow : (0 : ℝ) < (2 : ℝ) ^ (r * (r - 1)) := by positivity
      have hbd : (2 : ℝ) ^ (r * (r - 1)) * (minGap (hH_herm idx)) ^ 2 ≤ M₁ / 4 := by
        calc (2 : ℝ) ^ (r * (r - 1)) * (minGap (hH_herm idx)) ^ 2
            ≤ (2 : ℝ) ^ (r * (r - 1)) * (M₁ / (4 * (2 : ℝ) ^ (r * (r - 1)))) :=
              mul_le_mul_of_nonneg_left (hmg_sq.trans hγsq) h2pow.le
          _ = M₁ / 4 := by field_simp [h2pow.ne']
      rw [abs_of_nonneg hdisc_nn]
      linarith
    · norm_num
    · exact le_rfl
  have hQ_gt : 4 * (m : ℝ) * (D : ℝ) / η < (Q : ℝ) := by
    have hceil : 4 * (m : ℝ) * (D : ℝ) / η ≤ (Nat.ceil (4 * (m : ℝ) * (D : ℝ) / η) : ℝ) :=
      Nat.le_ceil _
    have hmax : (Nat.ceil (4 * (m : ℝ) * (D : ℝ) / η) + 1 : ℕ) ≤ Q := le_max_right _ _
    have hmaxR : (Nat.ceil (4 * (m : ℝ) * (D : ℝ) / η) : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hmax
    linarith
  have hfrac_lt : (m : ℝ) * (D : ℝ) / (Q : ℝ) < η / 4 := by
    rw [div_lt_iff₀ hQ_pos]
    have h1 := mul_lt_mul_of_pos_right hQ_gt hη
    have h2 : 4 * (m : ℝ) * (D : ℝ) / η * η = 4 * (m : ℝ) * (D : ℝ) := by field_simp [hη.ne']
    linarith
  exact (hmono.trans hanticonc).trans_lt hfrac_lt

private lemma isStep_pi_comp {G α β : Type*} {m L : ℕ}
    (op : (Fin m → α) → β) {Xs : Fin m → G × G → α}
    (hXs : ∀ i : Fin m, IsStep L (Xs i)) :
    IsStep (L ^ m) (fun z => op (fun i => Xs i z)) :=
  isStep_comp op (isStep_pi hXs)

private lemma isStep_pair_comp {G α β γ : Type*} {L₁ L₂ : ℕ}
    (op : α → β → γ) {f : G × G → α} {g : G × G → β}
    (hf : IsStep L₁ f) (hg : IsStep L₂ g) :
    IsStep (L₁ * L₂) (fun z => op (f z) (g z)) :=
  isStep_comp (fun p : α × β => op p.1 p.2) (isStep_pair hf hg)

private lemma frobSq_avg_mat_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r : ℕ}
    (M : Ω → Matrix (Fin r) (Fin r) ℂ) :
    frobSq (Matrix.of fun i j => avg (fun ω => M ω i j)) ≤ avgR (fun ω => frobSq (M ω)) := by
  unfold frobSq
  have hswap : avgR (fun ω => ∑ i : Fin r, ∑ j : Fin r, ‖M ω i j‖ ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r, avgR (fun ω => ‖M ω i j‖ ^ 2) := by
    unfold avgR
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simpa only [Matrix.of_apply, l2Sq] using norm_avg_sq_le_l2Sq (fun ω => M ω i j)

private lemma step_approx_PiField
    {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
    {f : G × G → ℂ} {δ : ℝ} {r K m L_bound : ℕ} {ζ a₀ : ℝ}
    (B : BundleData f δ r ζ)
    (hm : 1 ≤ m) (hL_le : B.L ≤ L_bound)
    (ha₀ : 0 < a₀) (h16ζ : 16 * ζ ≤ a₀)
    (coeff : Fin m → ℝ) (hcoeff : ∀ i, |coeff i| ≤ 1)
    (Xs : Fin m → G × G → Matrix (Fin r) (Fin r) ℂ)
    (hXs : ∀ i : Fin m, TestClass K (Xs i)) :
    let X : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
      ∑ i : Fin m, Complex.ofReal (coeff i / (m : ℝ)) • Xs i z
    let Lnet : ℕ := (Nat.ceil (16 / (a₀ / 8)) + 1) ^ 2
    let L_X : ℕ := (K ^ 3 * Lnet) ^ m
    let q_A : ℕ := max 1 (Nat.ceil (16 / a₀ ^ 2))
    let L_A : ℕ := max 2 ((L_bound * L_X) ^ q_A)
    ∃ A' : G × G → Matrix (Fin r) (Fin r) ℂ,
      (∀ z, (A' z).IsHermitian) ∧
      (∀ z, frobNorm (A' z) ≤ 1) ∧
      IsStep L_A A' ∧
      Real.sqrt (avgR (fun z => frobSq (PiField B X z - A' z))) ≤ a₀ := by
  intro X Lnet L_X q_A L_A
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hqA1 : 1 ≤ q_A := le_max_left _ _
  have hqA_pos : (0 : ℝ) < (q_A : ℝ) := by exact_mod_cast (show 0 < q_A by omega)
  have he_pos : 0 < a₀ / 8 := by linarith

  have hex_i : ∀ i : Fin m, ∃ X' : G × G → Matrix (Fin r) (Fin r) ℂ,
      (∀ z, (X' z).IsHermitian) ∧
      (∀ z, frobNorm (X' z) ≤ 1) ∧
      IsStep (K ^ 3 * Lnet) X' ∧
      (∀ z, frobNorm (Xs i z - X' z) ≤ a₀ / 8) := fun i =>
    testClass_approx_step (hXs i) he_pos
  choose Xs' hXs'_herm hXs'_frob hXs'_step hXs'_err using hex_i
  let X' : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    ∑ i : Fin m, Complex.ofReal (coeff i / (m : ℝ)) • Xs' i z
  have hX_frob : ∀ z, frobNorm (X z) ≤ 1 := fun z => by
    calc frobNorm (X z)
        ≤ ∑ i : Fin m, frobNorm (Complex.ofReal (coeff i / (m : ℝ)) • Xs i z) := frobNorm_sum_le _ _
      _ ≤ ∑ _i : Fin m, ((m : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hm_pos]
          have h1 : |coeff i| / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]; nlinarith [hcoeff i, inv_nonneg.mpr hm_pos.le]
          calc |coeff i| / (m : ℝ) * frobNorm (Xs i z)
              ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul h1 ((hXs i).frobNorm_le_one z) (frobNorm_nonneg _) (inv_nonneg.mpr hm_pos.le)
            _ = (m : ℝ)⁻¹ := mul_one _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_inv_cancel₀ hm_pos.ne']
  have hX'_herm : ∀ z, (X' z).IsHermitian := fun z =>
    isHermitian_sum _ fun i _ => isHermitian_ofReal_smul _ (hXs'_herm i z)
  have hX'_frob : ∀ z, frobNorm (X' z) ≤ 1 := fun z => by
    calc frobNorm (X' z)
        ≤ ∑ i : Fin m, frobNorm (Complex.ofReal (coeff i / (m : ℝ)) • Xs' i z) := frobNorm_sum_le _ _
      _ ≤ ∑ _i : Fin m, ((m : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hm_pos]
          have h1 : |coeff i| / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]; nlinarith [hcoeff i, inv_nonneg.mpr hm_pos.le]
          calc |coeff i| / (m : ℝ) * frobNorm (Xs' i z)
              ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul h1 (hXs'_frob i z) (frobNorm_nonneg _) (inv_nonneg.mpr hm_pos.le)
            _ = (m : ℝ)⁻¹ := mul_one _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_inv_cancel₀ hm_pos.ne']
  have hX'_step : IsStep L_X X' :=
    isStep_pi_comp
      (fun M : Fin m → Matrix (Fin r) (Fin r) ℂ => ∑ i : Fin m, Complex.ofReal (coeff i / (m : ℝ)) • M i)
      hXs'_step
  have hX_err : ∀ z, frobNorm (X z - X' z) ≤ a₀ / 8 := fun z => by
    have hsub : X z - X' z = ∑ i : Fin m, Complex.ofReal (coeff i / (m : ℝ)) • (Xs i z - Xs' i z) := by
      dsimp only [X, X']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
    rw [hsub]
    calc frobNorm (∑ i : Fin m, Complex.ofReal (coeff i / (m : ℝ)) • (Xs i z - Xs' i z))
        ≤ ∑ i : Fin m, frobNorm (Complex.ofReal (coeff i / (m : ℝ)) • (Xs i z - Xs' i z)) :=
          frobNorm_sum_le _ _
      _ ≤ ∑ _i : Fin m, ((m : ℝ)⁻¹ * (a₀ / 8)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hm_pos]
          have h1 : |coeff i| / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]; nlinarith [hcoeff i, inv_nonneg.mpr hm_pos.le]
          exact mul_le_mul h1 (hXs'_err i z) (frobNorm_nonneg _) (inv_nonneg.mpr hm_pos.le)
      _ = a₀ / 8 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]

  let Atilde : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    Matrix.of fun a b => avg (fun h : G =>
      ((B.sigmaApprox h z)ᴴ * X' (Tshift h z) * B.sigmaApprox h z) a b)
  have hErr1 : Real.sqrt (avgR (fun z => frobSq (PiField B X z - Atilde z))) ≤ a₀ / 4 := by
    let D : G → G × G → Matrix (Fin r) (Fin r) ℂ := fun h z =>
      (B.sigma h z)ᴴ * X (Tshift h z) * B.sigma h z -
      (B.sigmaApprox h z)ᴴ * X' (Tshift h z) * B.sigmaApprox h z
    have hD_frob : ∀ h z, frobNorm (D h z) ≤ 2 * frobNorm (B.sigma h z - B.sigmaApprox h z) + a₀ / 8 := by
      intro h z
      set U := B.sigma h z
      set U' := B.sigmaApprox h z
      set M := X (Tshift h z)
      set M' := X' (Tshift h z)
      have hU := B.hsigma_unitary h z
      have hU' := B.hsigmaApprox_unitary h z
      have hU'star : U'ᴴ ∈ Matrix.unitaryGroup (Fin r) ℂ := unitary_conjTranspose_mem hU'
      have hsplit : D h z =
          ((U - U')ᴴ * M * U + U'ᴴ * (M - M') * U) + U'ᴴ * M' * (U - U') := by
        dsimp only [D]
        rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.sub_mul, Matrix.mul_sub]
        abel
      have ht1 : frobNorm ((U - U')ᴴ * M * U) ≤ frobNorm (U - U') := by
        rw [frobNorm_mul_unitary _ hU]
        calc frobNorm ((U - U')ᴴ * M)
            ≤ frobNorm (U - U')ᴴ * opNorm M := frobNorm_mul_le_opNorm_right _ _
          _ ≤ frobNorm (U - U') * 1 := by
              rw [frobNorm_conjTranspose]
              exact mul_le_mul_of_nonneg_left ((opNorm_le_frobNorm M).trans (hX_frob _)) (frobNorm_nonneg _)
          _ = frobNorm (U - U') := mul_one _
      have ht2 : frobNorm (U'ᴴ * (M - M') * U) ≤ a₀ / 8 := by
        rw [frobNorm_mul_unitary _ hU, frobNorm_unitary_mul hU'star]
        exact hX_err _
      have ht3 : frobNorm (U'ᴴ * M' * (U - U')) ≤ frobNorm (U - U') := by
        rw [Matrix.mul_assoc, frobNorm_unitary_mul hU'star]
        calc frobNorm (M' * (U - U'))
            ≤ opNorm M' * frobNorm (U - U') := frobNorm_mul_le_opNorm_left _ _
          _ ≤ 1 * frobNorm (U - U') :=
              mul_le_mul_of_nonneg_right ((opNorm_le_frobNorm M').trans (hX'_frob _)) (frobNorm_nonneg _)
          _ = frobNorm (U - U') := one_mul _
      rw [hsplit]
      have h12 := frobNorm_add_le ((U - U')ᴴ * M * U + U'ᴴ * (M - M') * U) (U'ᴴ * M' * (U - U'))
      have h1 := frobNorm_add_le ((U - U')ᴴ * M * U) (U'ᴴ * (M - M') * U)
      linarith
    have havg_le : avgR (fun z => frobSq (PiField B X z - Atilde z)) ≤
        avgR (fun p : G × (G × G) => (2 * frobNorm (B.sigma p.1 p.2 - B.sigmaApprox p.1 p.2) + a₀ / 8) ^ 2) := by
      have hsub_eq : ∀ z, PiField B X z - Atilde z = Matrix.of fun a b => avg (fun h : G => D h z a b) := fun z => by
        ext a b
        simp only [PiField, Atilde, D, Matrix.sub_apply, Matrix.of_apply, avg_sub]
      calc avgR (fun z => frobSq (PiField B X z - Atilde z))
          ≤ avgR (fun z => avgR (fun h => frobSq (D h z))) :=
            avgR_mono fun z => by rw [hsub_eq z]; exact frobSq_avg_mat_le (fun h => D h z)
        _ = avgR (fun h => avgR (fun z => frobSq (D h z))) := avgR_comm _
        _ = avgR (fun p : G × (G × G) => frobSq (D p.1 p.2)) :=
            (avgR_prod (fun p : G × (G × G) => frobSq (D p.1 p.2))).symm
        _ ≤ avgR (fun p : G × (G × G) =>
              (2 * frobNorm (B.sigma p.1 p.2 - B.sigmaApprox p.1 p.2) + a₀ / 8) ^ 2) :=
            avgR_mono fun p => by
              rw [← frobNorm_sq]
              exact pow_le_pow_left₀ (frobNorm_nonneg _) (hD_frob p.1 p.2) 2
    have hmink := sqrt_avgR_sq_add_le
      (fun p : G × (G × G) => 2 * frobNorm (B.sigma p.1 p.2 - B.sigmaApprox p.1 p.2))
      (fun _ => a₀ / 8)
      (fun _ => mul_nonneg (by norm_num) (frobNorm_nonneg _)) (fun _ => he_pos.le)
    have hterm1 : Real.sqrt (avgR (fun p : G × (G × G) =>
        (2 * frobNorm (B.sigma p.1 p.2 - B.sigmaApprox p.1 p.2)) ^ 2)) ≤ 2 * ζ := by
      have heq : avgR (fun p : G × (G × G) =>
          (2 * frobNorm (B.sigma p.1 p.2 - B.sigmaApprox p.1 p.2)) ^ 2) =
          4 * avgR (fun h => avgR (fun z => frobSq (B.sigma h z - B.sigmaApprox h z))) := by
        rw [avgR_prod, ← avgR_mul_left]
        congr 1; ext h
        rw [← avgR_mul_left]
        congr 1; ext z
        rw [mul_pow, frobNorm_sq]; norm_num
      rw [heq, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith [B.hsigmaApprox_err]
    have hterm2 : Real.sqrt (avgR (fun _ : G × (G × G) => (a₀ / 8) ^ 2)) = a₀ / 8 := by
      rw [avgR_const, Real.sqrt_sq he_pos.le]
    have hsqrt := (Real.sqrt_le_sqrt havg_le).trans hmink
    rw [hterm2] at hsqrt
    linarith

  let ι := (G × G) × (Fin r × Fin r)
  let μ : ι → ℝ := fun _ => (Fintype.card (G × G) : ℝ)⁻¹
  have hμ : ∀ p : ι, 0 ≤ μ p := fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  let Y : G → ι → ℂ := fun h p =>
    ((B.sigmaApprox h p.1)ᴴ * X' (Tshift h p.1) * B.sigmaApprox h p.1) p.2.1 p.2.2
  have hY_bd : avgR (fun h : G => ∑ p : ι, μ p * ‖Y h p‖ ^ 2) ≤ 1 := by
    refine avgR_le_const fun h => ?_
    have heq : ∑ p : ι, μ p * ‖Y h p‖ ^ 2 =
        avgR (fun z : G × G => frobSq ((B.sigmaApprox h z)ᴴ * X' (Tshift h z) * B.sigmaApprox h z)) := by
      dsimp only [ι, μ, Y]
      rw [Fintype.sum_prod_type]
      unfold avgR frobSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [heq]
    refine avgR_le_const fun z => ?_
    have hU' := B.hsigmaApprox_unitary h z
    rw [frobSq_mul_unitary _ hU', frobSq_unitary_mul (unitary_conjTranspose_mem hU'), ← frobNorm_sq]
    have h1 := hX'_frob (Tshift h z)
    nlinarith [frobNorm_nonneg (X' (Tshift h z))]
  obtain ⟨hs, hhs⟩ := sample_hilbert_avg μ hμ Y hY_bd hqA1
  let A' : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    Complex.ofReal ((q_A : ℝ)⁻¹) •
      ∑ t : Fin q_A, (B.sigmaApprox (hs t) z)ᴴ * X' (Tshift (hs t) z) * B.sigmaApprox (hs t) z
  refine ⟨A', ?_, ?_, ?_, ?_⟩
  · intro z
    refine isHermitian_ofReal_smul _ (isHermitian_sum _ fun t _ => ?_)
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (hX'_herm _).eq, Matrix.mul_assoc]
  · intro z
    dsimp only [A']
    rw [frobNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hqA_pos.le)]
    calc (q_A : ℝ)⁻¹ * frobNorm (∑ t : Fin q_A, (B.sigmaApprox (hs t) z)ᴴ * X' (Tshift (hs t) z) * B.sigmaApprox (hs t) z)
        ≤ (q_A : ℝ)⁻¹ * ∑ t : Fin q_A, frobNorm ((B.sigmaApprox (hs t) z)ᴴ * X' (Tshift (hs t) z) * B.sigmaApprox (hs t) z) :=
          mul_le_mul_of_nonneg_left (frobNorm_sum_le _ _) (inv_nonneg.mpr hqA_pos.le)
      _ ≤ (q_A : ℝ)⁻¹ * ∑ _t : Fin q_A, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (inv_nonneg.mpr hqA_pos.le)
          have hU' := B.hsigmaApprox_unitary (hs t) z
          rw [frobNorm_mul_unitary _ hU', frobNorm_unitary_mul (unitary_conjTranspose_mem hU')]
          exact hX'_frob _
      _ = 1 := by simp [inv_mul_cancel₀ hqA_pos.ne']
  · have hterm_step : ∀ t : Fin q_A,
        IsStep (L_bound * L_X) (fun z => (B.sigmaApprox (hs t) z)ᴴ * X' (Tshift (hs t) z) * B.sigmaApprox (hs t) z) := fun t => by
      have hsig : IsStep L_bound (B.sigmaApprox (hs t)) := isStep_mono hL_le (B.hsigmaApprox_step (hs t))
      have hXt : IsStep L_X (fun z => X' (Tshift (hs t) z)) := isStep_translate (hs t) hX'_step
      exact isStep_pair_comp (fun U M : Matrix (Fin r) (Fin r) ℂ => Uᴴ * M * U) hsig hXt
    have hA'_step : IsStep ((L_bound * L_X) ^ q_A) A' :=
      isStep_pi_comp
        (fun Ms : Fin q_A → Matrix (Fin r) (Fin r) ℂ => Complex.ofReal ((q_A : ℝ)⁻¹) • ∑ t : Fin q_A, Ms t)
        hterm_step
    exact isStep_mono (le_max_right 2 _) hA'_step
  · have hErr2 : Real.sqrt (avgR (fun z => frobSq (Atilde z - A' z))) ≤ a₀ / 4 := by
      have hsq : avgR (fun z => frobSq (Atilde z - A' z)) ≤ (a₀ / 4) ^ 2 := by
        have heq : avgR (fun z => frobSq (Atilde z - A' z)) =
            ∑ p : ι, μ p * ‖Complex.ofReal ((q_A : ℝ)⁻¹) * (∑ t : Fin q_A, Y (hs t) p) - avg (fun h => Y h p)‖ ^ 2 := by
          dsimp only [ι, μ, Y]
          rw [Fintype.sum_prod_type]
          unfold avgR frobSq
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1
          rw [norm_sub_rev]
          congr 1
          simp only [A', Atilde, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
                     Matrix.of_apply, smul_eq_mul]
        rw [heq]
        calc _ ≤ 1 / (q_A : ℝ) := hhs
          _ ≤ (a₀ / 4) ^ 2 := by
              have hceil : 16 / a₀ ^ 2 ≤ (q_A : ℝ) :=
                (Nat.le_ceil (16 / a₀ ^ 2)).trans (Nat.cast_le.mpr (le_max_right 1 (Nat.ceil (16 / a₀ ^ 2))))
              have h16 : 16 ≤ a₀ ^ 2 * (q_A : ℝ) := by
                have := (div_le_iff₀ (sq_pos_of_pos ha₀)).mp hceil; linarith
              rw [div_le_iff₀ hqA_pos]
              nlinarith
      calc Real.sqrt (avgR (fun z => frobSq (Atilde z - A' z)))
          ≤ Real.sqrt ((a₀ / 4) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = a₀ / 4 := Real.sqrt_sq (by linarith)
    have htri := sqrt_avgR_frobSq_sub_trans (PiField B X) Atilde A'
    linarith

theorem exists_separated_field (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ (ζ_sep γ : ℝ), 0 < ζ_sep ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ (L_bound : ℕ) (_hL : 2 ≤ L_bound) (a₀ : ℝ) (_ha₀ : 0 < a₀) (_ha₀1 : a₀ ≤ 1),
        ∃ L_A : ℕ, 2 ≤ L_A ∧
          ∀ {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] [Nonempty G]
            (f : G × G → ℂ) (ζ : ℝ) (B : BundleData f δ r ζ),
            0 < ζ → ζ ≤ ζ_sep → 16 * ζ ≤ a₀ → B.L ≤ L_bound →
            ∃ (A : G × G → Matrix (Fin r) (Fin r) ℂ) (hHerm : ∀ z, (A z).IsHermitian),
              (∀ z, frobNorm (A z) ≤ 1) ∧
              (∀ h z, A (Tshift h z) = B.sigma h z * A z * (B.sigma h z)ᴴ) ∧
              avgR (fun z => if minGap (hHerm z) ≤ γ then (1 : ℝ) else 0) < η ∧
              ∃ A' : G × G → Matrix (Fin r) (Fin r) ℂ,
                (∀ z, (A' z).IsHermitian) ∧
                (∀ z, frobNorm (A' z) ≤ 1) ∧
                IsStep L_A A' ∧
                Real.sqrt (avgR (fun z => frobSq (A z - A' z))) ≤ a₀ := by
  let q₀ : ℝ := η / 2
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; linarith
  have hq₀1 : q₀ < 1 := by dsimp only [q₀]; linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let κ : ℝ := ((δ / 8) ^ 3 * q₀ / (2 * (r : ℝ))) ^ 4
  let ε : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 3)
  let ν : ℝ := κ ^ 2 / (2 ^ 20 * ((r : ℝ) + 1) ^ 15)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  have hν_le1 : ν ≤ 1 := by
    have hbase : (δ / 8) ^ 3 * q₀ / (2 * (r : ℝ)) ≤ 1 := by
      have h1 : (δ / 8) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 : (1 : ℝ) ≤ 2 * (r : ℝ) := by
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      rw [div_le_one (by positivity)]
      nlinarith
    have hκ1 : κ ≤ 1 := pow_le_one₀ (by positivity) hbase
    have hκ2 : κ ^ 2 ≤ 1 := pow_le_one₀ hκ_pos.le hκ1
    have hden1 : (1 : ℝ) ≤ 2 ^ 20 * ((r : ℝ) + 1) ^ 15 := by
      have h1 : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ 15 := one_le_pow₀ (by linarith)
      nlinarith
    dsimp only [ν]
    rw [div_le_one (by positivity)]
    linarith
  let ζ_sep : ℝ := ε / 32
  have hζ_sep : 0 < ζ_sep := by dsimp only [ζ_sep]; positivity
  let m : ℕ := Nat.ceil (8 * (r : ℝ) ^ 2 / ν ^ 4) + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  obtain ⟨hQ2, hγ_pos, hγ_le1, hgap_grid⟩ := lem_gap_grid r m hr hm1 ν hν_pos η hη
  let D : ℕ := 2 * r ^ 2
  let Q : ℕ := max (D + 1) (Nat.ceil (4 * (m : ℝ) * (D : ℝ) / η) + 1)
  let Llag : ℝ := ((D : ℝ) + 1) * (Q : ℝ) ^ D
  let M₀ : ℝ := (ν ^ 2 / (4 * (m : ℝ) * (r : ℝ) ^ 2)) ^ (r * (r - 1))
  let M₁ : ℝ := M₀ / (2 * Llag) ^ m
  let γ : ℝ := min 1 ((1 / 2) * Real.sqrt (M₁ / (2 : ℝ) ^ (r * (r - 1))))
  refine ⟨ζ_sep, γ, hζ_sep, hγ_pos, hγ_le1, ?_⟩
  intro L_bound hL_bound a₀ ha₀ _ha₀1
  let qF : ℕ := max 1 (Nat.ceil (16 / ε ^ 2))
  let K : ℕ := L_bound ^ (4 * qF)
  let Lnet : ℕ := (Nat.ceil (16 / (a₀ / 8)) + 1) ^ 2
  let L_X : ℕ := (K ^ 3 * Lnet) ^ m
  let q_A : ℕ := max 1 (Nat.ceil (16 / a₀ ^ 2))
  let L_A : ℕ := max 2 ((L_bound * L_X) ^ q_A)
  refine ⟨L_A, le_max_left 2 _, ?_⟩
  intro G _ _ _ _ f ζ B _hζ_pos hζ_le h16ζ hL_le
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hdetect := lem_detector hr hδ hδ1 B hL_bound hL_le hq₀ hq₀1 hζ_le
  obtain ⟨Xs, hXs_tc, hQbad_lt⟩ := lem_selection hr hK1 B hq₀ hν_pos hν_le1 hdetect

  let Qbad : G → Prop := fun d =>
    ∃ R, IsRank2Proj R ∧ ∑ i : Fin m, frobSq (tracelessComp R (VField B (Xs i) d)) ≤ ν ^ 2
  let H_grid : (Fin m → Fin Q) → G → Matrix (Fin r) (Fin r) ℂ := fun idx d =>
    ∑ i : Fin m, Complex.ofReal (unitGrid Q (idx i) / (m : ℝ)) • VField B (Xs i) d
  have hH_grid_herm : ∀ idx d, (H_grid idx d).IsHermitian := fun idx d =>
    isHermitian_sum _ fun i _ =>
      isHermitian_ofReal_smul _ (VField_isHermitian B (hXs_tc i).isHermitian d)
  have hIdxNe : Nonempty (Fin m → Fin Q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hd_bound : ∀ d : G,
      avgR (fun idx : Fin m → Fin Q => if minGap (hH_grid_herm idx d) ≤ γ then (1 : ℝ) else 0) ≤
        (if Qbad d then (1 : ℝ) else 0) + η / 4 := fun d => by
    by_cases hQd : Qbad d
    · rw [if_pos hQd]
      have h1 : avgR (fun idx : Fin m → Fin Q => if minGap (hH_grid_herm idx d) ≤ γ then (1 : ℝ) else 0) ≤ 1 :=
        avgR_le_const fun _ => by split_ifs <;> norm_num
      linarith
    · rw [if_neg hQd, zero_add]
      have hspread : ∀ R, IsRank2Proj R →
          ν ^ 2 ≤ ∑ i : Fin m, frobSq (tracelessComp R (VField B (Xs i) d)) := fun R hR => by
        by_contra hlt
        push Not at hlt
        exact hQd ⟨R, hR, hlt.le⟩
      have hgrid := hgap_grid
        (fun i => VField B (Xs i) d)
        (fun i => VField_isHermitian B (hXs_tc i).isHermitian d)
        (fun i => VField_frobNorm_le B (hXs_tc i).frobNorm_le_one d)
        hspread
      exact hgrid.le
  have hdouble : avgR (fun idx : Fin m → Fin Q =>
        avgR (fun d : G => if minGap (hH_grid_herm idx d) ≤ γ then (1 : ℝ) else 0)) < η := by
    rw [avgR_comm]
    calc avgR (fun d : G => avgR (fun idx : Fin m → Fin Q =>
            if minGap (hH_grid_herm idx d) ≤ γ then (1 : ℝ) else 0))
        ≤ avgR (fun d : G => (if Qbad d then (1 : ℝ) else 0) + η / 4) := avgR_mono hd_bound
      _ = avgR (fun d : G => if Qbad d then (1 : ℝ) else 0) + η / 4 := by rw [avgR_add, avgR_const]
      _ < q₀ + η / 4 := by linarith [hQbad_lt]
      _ < η := by dsimp only [q₀]; linarith
  obtain ⟨idx₀, hidx₀⟩ := exists_le_avgR (fun idx : Fin m → Fin Q =>
    avgR (fun d : G => if minGap (hH_grid_herm idx d) ≤ γ then (1 : ℝ) else 0))
  have hidx₀_lt : avgR (fun d : G => if minGap (hH_grid_herm idx₀ d) ≤ γ then (1 : ℝ) else 0) < η :=
    lt_of_le_of_lt hidx₀ hdouble

  let coeff : Fin m → ℝ := fun i => unitGrid Q (idx₀ i)
  have hcoeff : ∀ i : Fin m, |coeff i| ≤ 1 := fun i => abs_le.mpr (unitGrid_mem_Icc hQ2 (idx₀ i))
  let X : G × G → Matrix (Fin r) (Fin r) ℂ := fun z =>
    ∑ i : Fin m, Complex.ofReal (coeff i / (m : ℝ)) • Xs i z
  have hX_herm : ∀ z, (X z).IsHermitian := fun z =>
    isHermitian_sum _ fun i _ => isHermitian_ofReal_smul _ ((hXs_tc i).isHermitian z)
  have hX_frob : ∀ z, frobNorm (X z) ≤ 1 := fun z => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    calc frobNorm (X z)
        ≤ ∑ i : Fin m, frobNorm (Complex.ofReal (coeff i / (m : ℝ)) • Xs i z) := frobNorm_sum_le _ _
      _ ≤ ∑ _i : Fin m, ((m : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hm_pos]
          have h1 : |coeff i| / (m : ℝ) ≤ (m : ℝ)⁻¹ := by
            rw [div_eq_mul_inv]; nlinarith [hcoeff i, inv_nonneg.mpr hm_pos.le]
          calc |coeff i| / (m : ℝ) * frobNorm (Xs i z)
              ≤ (m : ℝ)⁻¹ * 1 := mul_le_mul h1 ((hXs_tc i).frobNorm_le_one z) (frobNorm_nonneg _) (inv_nonneg.mpr hm_pos.le)
            _ = (m : ℝ)⁻¹ := mul_one _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_inv_cancel₀ hm_pos.ne']
  let A : G × G → Matrix (Fin r) (Fin r) ℂ := PiField B X
  have hA_herm : ∀ z, (A z).IsHermitian := PiField_isHermitian B hX_herm
  have hV_eq : ∀ d : G, VField B X d = H_grid idx₀ d := fun d => by
    dsimp only [X, H_grid, coeff]
    rw [VField_sum]
    refine Finset.sum_congr rfl fun i _ => VField_smul B _ (Xs i) d
  have hgap_z : ∀ z : G × G, minGap (hA_herm z) = minGap (hH_grid_herm idx₀ (z.1 - z.2)) := fun z => by
    have hAeq : A z = B.Phi z * H_grid idx₀ (z.1 - z.2) * (B.Phi z)ᴴ := by
      dsimp only [A]; rw [PiField_eq_Phi_VField, hV_eq]
    have hconj := minGap_conj_unitary (hH_grid_herm idx₀ (z.1 - z.2)) (B.Phi_unitary z)
    have hcast : ∀ {M₁ M₂ : Matrix (Fin r) (Fin r) ℂ} (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian),
        M₁ = M₂ → minGap h1 = minGap h2 := by
      rintro M₁ _ h1 h2 rfl; rfl
    exact (hcast (hA_herm z) _ hAeq).trans hconj
  have hgap_avg : avgR (fun z : G × G => if minGap (hA_herm z) ≤ γ then (1 : ℝ) else 0) < η := by
    simp_rw [hgap_z]
    rw [avgR_diag_eq (fun d : G => if minGap (hH_grid_herm idx₀ d) ≤ γ then (1 : ℝ) else 0)]
    exact hidx₀_lt
  obtain ⟨A', hA'_herm, hA'_frob, hA'_step, hA'_err⟩ :=
    step_approx_PiField B hm1 hL_le ha₀ h16ζ coeff hcoeff Xs hXs_tc
  exact ⟨A, hA_herm, PiField_frobNorm_le B hX_frob, PiField_cov B X, hgap_avg,
         A', hA'_herm, hA'_frob, hA'_step, hA'_err⟩

end M6_Separation


end OMA.Green55Proof

theorem OMA.solution : OMA.R_Green55_green_55_R1_H2_R1.H2 := by
  intro p _hp r hr2 δ hδ hδ1 η hη hη1
  obtain ⟨ζs, γ, hζs, hγ, hγ1, hstep⟩ :=
    OMA.Green55Proof.exists_separated_field r hr2 δ hδ hδ1 η hη hη1
  refine ⟨ζs, γ, hζs, hγ, hγ1, ?_⟩
  intro L hL a₀ ha₀ ha₀1
  obtain ⟨LA, hLA, hbody⟩ := hstep L hL a₀ ha₀ ha₀1
  refine ⟨LA, hLA, ?_⟩
  intro n ζ hζ hζ_le h16ζ
  dsimp only
  intro lam act l l' σ S hlam_lo hlam_hi hl_bd hl_act
    hσ_u hσ_coc hσ_act hl'_bd hl'_st hl'_err hS_u hS_st hS_err hnondeg
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by linarith) hlam_lo
  let B : OMA.Green55Proof.BundleData (fun _ : 𝔽 p n × 𝔽 p n => (0 : ℂ)) δ r ζ :=
    { lam := lam
      hlam_lo := hlam_lo
      hlam_hi := hlam_hi
      actDim := act
      l := l
      sigma := σ
      hl_bd := fun z => by
        unfold OMA.Green55Proof.vecNorm
        exact (Real.sqrt_le_sqrt (hl_bd z)).trans (by rw [Real.sqrt_sq (inv_nonneg.mpr hlam_pos.le)])
      hsigma_unitary := hσ_u
      hsigma_cocycle := hσ_coc
      hl_act := hl_act
      hsigma_act := hσ_act
      L := L
      hL_ge := hL
      lApprox := l'
      hlApprox_bd := fun z => by
        unfold OMA.Green55Proof.vecNorm
        exact (Real.sqrt_le_sqrt (hl'_bd z)).trans (by rw [Real.sqrt_sq (inv_nonneg.mpr hlam_pos.le)])
      hlApprox_step := OMA.Green55Proof.isStep_of_fin hl'_st
      hlApprox_err := by
        rw [OMA.Green55Proof.avgR_F_prod_eq]
        exact (Real.sqrt_le_sqrt hl'_err).trans (by rw [Real.sqrt_sq hζ.le])
      sigmaApprox := S
      hsigmaApprox_unitary := hS_u
      hsigmaApprox_step := fun h => OMA.Green55Proof.isStep_of_fin (hS_st h)
      hsigmaApprox_err := by
        rw [OMA.Green55Proof.avgR_F_eq]
        simp_rw [OMA.Green55Proof.avgR_F_prod_eq]
        exact (Real.sqrt_le_sqrt hS_err).trans (by rw [Real.sqrt_sq hζ.le])
      hnondeg := fun W hW_bd hW_act hW_cov => by
        have hW_sq : ∀ z, ∑ i, ‖W z i‖ ^ 2 ≤ 1 := fun z => by
          have hsq := pow_le_pow_left₀ (OMA.Green55Proof.vecNorm_nonneg _) (hW_bd z) 2
          rw [OMA.Green55Proof.vecNorm_sq] at hsq
          simpa [OMA.Green55Proof.vecSq] using hsq
        rw [OMA.Green55Proof.betaVal_eq_hyp, OMA.Green55Proof.avgR_F_prod_eq]
        exact hnondeg W hW_sq hW_act hW_cov }
  obtain ⟨A, hA_herm, hA_frob, hA_cov, hA_gap, A', hA'_herm, hA'_frob, hA'_step, hA'_err⟩ :=
    hbody (G := 𝔽 p n) (fun _ => 0) ζ B hζ hζ_le h16ζ le_rfl
  refine ⟨A, A', hA_herm, ?_, hA_cov, ?_, hA'_herm, ?_, OMA.Green55Proof.isStep_to_fin hA'_step, ?_⟩
  · intro z
    have hsq := pow_le_pow_left₀ (OMA.Green55Proof.frobNorm_nonneg _) (hA_frob z) 2
    rw [OMA.Green55Proof.frobNorm_sq] at hsq
    simpa [OMA.Green55Proof.frobSq] using hsq
  · rw [OMA.Green55Proof.avgR_F_prod_eq] at hA_gap
    have hiff : ∀ z, (if ∃ i j, i ≠ j ∧ |(hA_herm z).eigenvalues i - (hA_herm z).eigenvalues j| ≤ γ
        then (1 : ℝ) else 0) =
        if OMA.Green55Proof.minGap (hA_herm z) ≤ γ then (1 : ℝ) else 0 := fun z => by
      simp [OMA.Green55Proof.minGap_le_iff_exists_eig_diff hr2 (hA_herm z) γ]
    simpa only [hiff] using hA_gap
  · intro z
    have hsq := pow_le_pow_left₀ (OMA.Green55Proof.frobNorm_nonneg _) (hA'_frob z) 2
    rw [OMA.Green55Proof.frobNorm_sq] at hsq
    simpa [OMA.Green55Proof.frobSq] using hsq
  · change ((p ^ n : ℝ) ^ 2)⁻¹ * ∑ z, OMA.Green55Proof.frobSq (A z - A' z) ≤ a₀ ^ 2
    rw [← OMA.Green55Proof.avgR_F_prod_eq]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA'_err 2
    rw [Real.sq_sqrt (OMA.Green55Proof.avgR_nonneg fun _ => OMA.Green55Proof.frobSq_nonneg _)] at hsq
    exact hsq
