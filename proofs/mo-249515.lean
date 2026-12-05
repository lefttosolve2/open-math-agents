import OMAStatements.S_mo_249515
import Mathlib

namespace OMA.P249515
open scoped BigOperators
open OMA.S_mo_249515

theorem energy_nonneg {I : Type*} [Fintype I] (f : I → ℝ) : 0 ≤ energy f := by
  unfold energy
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem cs {I : Type*} [Fintype I] (u w : I → ℝ) :
    (pairing u w) ^ 2 ≤ energy u * energy w := by
  unfold pairing energy
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w

theorem energy_comp {I : Type*} [Fintype I] (r : I ≃ I) (W : I → ℝ) :
    energy (W ∘ r) = energy W := by
  unfold energy
  exact Equiv.sum_comp r (fun x => W x ^ 2)

theorem abs_le_half {x a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (h : x ^ 2 ≤ β ^ 2 * (a * b)) : |x| ≤ β * (a + b) / 2 := by
  apply abs_le_of_sq_le_sq
  · nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg (a - b))]
  · positivity

theorem abs_le_self_of_sq {x e : ℝ} (he : 0 ≤ e) (h : x ^ 2 ≤ e * e) : |x| ≤ e := by
  apply abs_le_of_sq_le_sq _ he
  nlinarith

theorem final_ineq {α β a b e T1 T2 T3 T4 : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (heb : e ≤ β ^ 2 * b)
    (t1 : |T1| ≤ α * a) (t2 : T2 ^ 2 ≤ a * e) (t3 : T3 ^ 2 ≤ e * a) (t4 : T4 ^ 2 ≤ e * e) :
    |T1 + T2 + T3 + T4| ≤ (α + β + β ^ 2) * (a + b) := by
  have hae : a * e ≤ a * (β ^ 2 * b) := mul_le_mul_of_nonneg_left heb ha
  have h2 : |T2| ≤ β * (a + b) / 2 := abs_le_half ha hb hβ0 (by nlinarith)
  have h3 : |T3| ≤ β * (a + b) / 2 := abs_le_half ha hb hβ0 (by nlinarith)
  have h4 : |T4| ≤ e := abs_le_self_of_sq he t4
  obtain ⟨l1, u1⟩ := abs_le.mp t1
  obtain ⟨l2, u2⟩ := abs_le.mp h2
  obtain ⟨l3, u3⟩ := abs_le.mp h3
  obtain ⟨l4, u4⟩ := abs_le.mp h4
  have p1 : 0 ≤ α * b := mul_nonneg hα0 hb
  have p2 : 0 ≤ β ^ 2 * a := mul_nonneg (sq_nonneg β) ha
  rw [abs_le]
  constructor <;> nlinarith

theorem pairing_cloud {V P : Type*} [Fintype V] [Fintype P] (B : Matrix P P ℝ)
    (hB : ∀ i j, B i j = B j i) (F K : V × P → ℝ) :
    pairing F (cloud B K) = pairing (cloud B F) K := by
  unfold pairing cloud
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => ?_))
  rw [hB q p]
  ring

theorem cloud_decomp {V P : Type*} [Fintype P] (B : Matrix P P ℝ)
    (hrow : ∀ i, ∑ j, B i j = 1) (F D : V × P → ℝ) (g : V → ℝ)
    (hF : ∀ x, F x = g x.1 + D x) (x : V × P) :
    cloud B F x = g x.1 + cloud B D x := by
  unfold cloud
  simp only [hF, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hrow, one_mul]

theorem energy_par {V P : Type*} [Fintype V] [Fintype P] (g : V → ℝ) :
    energy (fun x : V × P => g x.1) = (Fintype.card P : ℝ) * energy g := by
  unfold energy
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp

theorem energy_decomp {V P : Type*} [Fintype V] [Fintype P] (F D : V × P → ℝ) (g : V → ℝ)
    (hD : ∀ v, ∑ p, D (v, p) = 0) (hF : ∀ x, F x = g x.1 + D x) :
    energy F = energy (fun x : V × P => g x.1) + energy D := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have h : ∀ p, F (v, p) ^ 2 = g v ^ 2 + D (v, p) ^ 2 + 2 * g v * D (v, p) := by
    intro p
    rw [hF]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hD, mul_zero, add_zero]

theorem energy_cloud_le {V P : Type*} [Fintype V] [Fintype P] (B : Matrix P P ℝ) (β : ℝ)
    (hβ : NormBound B.mulVec β) (D : V × P → ℝ) (hD : ∀ v, ∑ p, D (v, p) = 0) :
    energy (cloud B D) ≤ β ^ 2 * energy D := by
  unfold energy
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum (fun v _ => ?_)
  exact hβ (fun p => D (v, p)) (hD v)

theorem T1_bound {V P : Type*} [Fintype V] [Fintype P] [Nonempty P] (r : V × P ≃ V × P)
    (α : ℝ) (hα : RayleighBound (outer r) α) (g : V → ℝ) (hg : ∑ v, g v = 0) :
    |∑ x : V × P, g x.1 * g (r x).1| ≤ α * energy (fun x : V × P => g x.1) := by
  have hN : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have key : ∑ x : V × P, g x.1 * g (r x).1
      = (Fintype.card P : ℝ) * pairing g (outer r g) := by
    unfold pairing outer
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    dsimp only
    rw [← Finset.mul_sum]
    field_simp
  rw [key, abs_mul, abs_of_pos hN, energy_par]
  have h := hα g hg
  calc (Fintype.card P : ℝ) * |pairing g (outer r g)|
        ≤ (Fintype.card P : ℝ) * (α * energy g) := mul_le_mul_of_nonneg_left h hN.le
    _ = α * ((Fintype.card P : ℝ) * energy g) := by ring

theorem core {V P : Type*} [Fintype V] [Fintype P] [Nonempty P] (r : V × P ≃ V × P)
    (B : Matrix P P ℝ) (hsym : ∀ i j, B i j = B j i) (hrow : ∀ i, ∑ j, B i j = 1)
    (α β : ℝ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hα : RayleighBound (outer r) α)
    (hβ : NormBound B.mulVec β) (F D : V × P → ℝ) (g : V → ℝ)
    (hg : ∑ v, g v = 0) (hD : ∀ v, ∑ p, D (v, p) = 0) (hF : ∀ x, F x = g x.1 + D x) :
    |pairing F (walk r B F)| ≤ (α + β + β ^ 2) * energy F := by
  have h1 : pairing F (walk r B F) = pairing (cloud B F) (cloud B F ∘ r) :=
    pairing_cloud B hsym F (cloud B F ∘ r)
  have h2 : pairing (cloud B F) (cloud B F ∘ r)
      = ∑ x : V × P, g x.1 * g (r x).1
        + pairing (fun x : V × P => g x.1) (cloud B D ∘ r)
        + pairing (cloud B D) ((fun x : V × P => g x.1) ∘ r)
        + pairing (cloud B D) (cloud B D ∘ r) := by
    unfold pairing
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [Function.comp_apply, cloud_decomp B hrow F D g hF]
    ring
  rw [h1, h2, energy_decomp F D g hD hF]
  refine final_ineq hα0 hβ0 (energy_nonneg _) (energy_nonneg _)
    (energy_nonneg (cloud B D)) (energy_cloud_le B β hβ D hD)
    (T1_bound r α hα g hg) ?_ ?_ ?_
  · have h := cs (fun x : V × P => g x.1) (cloud B D ∘ r)
    rwa [energy_comp] at h
  · have h := cs (cloud B D) ((fun x : V × P => g x.1) ∘ r)
    rwa [energy_comp] at h
  · have h := cs (cloud B D) (cloud B D ∘ r)
    rwa [energy_comp] at h

end OMA.P249515

theorem OMA.solution : type_of% @OMA.S_mo_249515.main := by
  intro V P _ _ _ r _ B hsym _ hrow α β hα0 hβ0 hα hβ F hF
  have hN : (Fintype.card P : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
    exact this.ne'
  refine OMA.P249515.core r B hsym hrow α β hα0 hβ0 hα hβ F
    (fun x => F x - (∑ p, F (x.1, p)) / Fintype.card P)
    (fun v => (∑ p, F (v, p)) / Fintype.card P) ?_ ?_ ?_
  · rw [← Finset.sum_div, ← Fintype.sum_prod_type, hF, zero_div]
  · intro v
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · intro x
    ring
