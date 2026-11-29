import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R3_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H2.R1.H1: Gowers U^3 generalized von Neumann for 4-AP-free subsets of ZMod p
-- Credit: @sn31122

open Finset
open scoped BigOperators

namespace OMA.Proof_Erdos142_R3_U3_VN

private lemma cs_bounded {α : Type*} [Fintype α] (w a : α → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    (∑ i : α, w i * a i) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ i : α, (a i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) w a
  have hw2 : ∑ i : α, (w i) ^ 2 ≤ (Fintype.card α : ℝ) := by
    calc
      ∑ i : α, (w i) ^ 2 ≤ ∑ _i : α, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hw i
        nlinarith [sq_abs (w i), abs_nonneg (w i)]
      _ = (Fintype.card α : ℝ) := by simp
  have ha2 : 0 ≤ ∑ i : α, (a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  exact hcs.trans (mul_le_mul_of_nonneg_right hw2 ha2)

private lemma abs_mul_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
    _ = 1 := one_mul 1

private lemma step1_cs {p : ℕ} [Fact p.Prime] (f g₁ g₂ g₃ : ZMod p → ℝ)
    (hg₃ : ∀ x, |g₃ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, f x * g₁ (x + d) * g₂ (x + 2 * d) * g₃ (x + 3 * d)) ^ 2 ≤
      (p : ℝ) * ∑ a : ZMod p, ∑ v : ZMod p,
        (g₂ v * g₂ (v - a)) *
        (∑ d : ZMod p, f (v - 2 * d) * f (v - 2 * d - 3 * a) * g₁ (v - d) * g₁ (v - d - 2 * a)) := by
  have hrew :
      ∑ x : ZMod p, ∑ d : ZMod p, f x * g₁ (x + d) * g₂ (x + 2 * d) * g₃ (x + 3 * d) =
      ∑ u : ZMod p, g₃ u * ∑ d : ZMod p, f (u - 3 * d) * g₁ (u - 2 * d) * g₂ (u - d) := by
    rw [Finset.sum_comm]
    have hinner : ∀ d : ZMod p,
        ∑ x : ZMod p, f x * g₁ (x + d) * g₂ (x + 2 * d) * g₃ (x + 3 * d) =
        ∑ u : ZMod p, g₃ u * (f (u - 3 * d) * g₁ (u - 2 * d) * g₂ (u - d)) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (3 * d)) _ _ fun x => ?_
      change f x * g₁ (x + d) * g₂ (x + 2 * d) * g₃ (x + 3 * d) =
        g₃ (x + 3 * d) * (f (x + 3 * d - 3 * d) * g₁ (x + 3 * d - 2 * d) * g₂ (x + 3 * d - d))
      have e1 : x + 3 * d - 3 * d = x := by ring
      have e2 : x + 3 * d - 2 * d = x + d := by ring
      have e3 : x + 3 * d - d = x + 2 * d := by ring
      rw [e3, e1, e2]; ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  rw [hrew]
  have hcs := cs_bounded g₃ (fun u => ∑ d : ZMod p, f (u - 3 * d) * g₁ (u - 2 * d) * g₂ (u - d)) hg₃
  rw [ZMod.card p] at hcs
  refine hcs.trans_eq ?_
  congr 1
  have hexp : ∀ u : ZMod p,
      (∑ d : ZMod p, f (u - 3 * d) * g₁ (u - 2 * d) * g₂ (u - d)) ^ 2 =
      ∑ d : ZMod p, ∑ a : ZMod p,
        (g₂ (u - d) * g₂ (u - d - a)) *
        (f (u - 3 * d) * f (u - 3 * d - 3 * a) * g₁ (u - 2 * d) * g₁ (u - 2 * d - 2 * a)) := by
    intro u
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun d' => ?_
    change f (u - 3 * d) * g₁ (u - 2 * d) * g₂ (u - d) *
        (f (u - 3 * d') * g₁ (u - 2 * d') * g₂ (u - d')) =
      g₂ (u - d) * g₂ (u - d - (d' - d)) *
        (f (u - 3 * d) * f (u - 3 * d - 3 * (d' - d)) * g₁ (u - 2 * d) * g₁ (u - 2 * d - 2 * (d' - d)))
    have e1 : u - d - (d' - d) = u - d' := by ring
    have e2 : u - 3 * d - 3 * (d' - d) = u - 3 * d' := by ring
    have e3 : u - 2 * d - 2 * (d' - d) = u - 2 * d' := by ring
    rw [e3, e1, e2]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hshift : ∀ d : ZMod p,
      ∑ u : ZMod p, ∑ a : ZMod p,
        (g₂ (u - d) * g₂ (u - d - a)) *
        (f (u - 3 * d) * f (u - 3 * d - 3 * a) * g₁ (u - 2 * d) * g₁ (u - 2 * d - 2 * a)) =
      ∑ a : ZMod p, ∑ v : ZMod p,
        (g₂ v * g₂ (v - a)) *
        (f (v - 2 * d) * f (v - 2 * d - 3 * a) * g₁ (v - d) * g₁ (v - d - 2 * a)) := by
    intro d
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun u => ?_
    change g₂ (u - d) * g₂ (u - d - a) *
        (f (u - 3 * d) * f (u - 3 * d - 3 * a) * g₁ (u - 2 * d) * g₁ (u - 2 * d - 2 * a)) =
      g₂ (u - d) * g₂ (u - d - a) *
        (f (u - d - 2 * d) * f (u - d - 2 * d - 3 * a) * g₁ (u - d - d) * g₁ (u - d - d - 2 * a))
    have e1 : u - d - 2 * d = u - 3 * d := by ring
    have e2 : u - d - d = u - 2 * d := by ring
    rw [e1, e2]
  simp_rw [hshift]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm

private lemma step2_cs {p : ℕ} [Fact p.Prime] (f g₁ g₂ : ZMod p → ℝ)
    (hg₂ : ∀ x, |g₂ x| ≤ 1) :
    (∑ a : ZMod p, ∑ v : ZMod p,
      (g₂ v * g₂ (v - a)) *
      (∑ d : ZMod p, f (v - 2 * d) * f (v - 2 * d - 3 * a) * g₁ (v - d) * g₁ (v - d - 2 * a))) ^ 2 ≤
      (p : ℝ) ^ 2 * ∑ a : ZMod p, ∑ b : ZMod p, ∑ w : ZMod p,
        (g₁ w * g₁ (w - 2 * a) * g₁ (w - b) * g₁ (w - 2 * a - b)) *
        (∑ d : ZMod p, f (w - d) * f (w - d - 3 * a) * f (w - d - 2 * b) * f (w - d - 3 * a - 2 * b)) := by
  have hpair :
      ∑ a : ZMod p, ∑ v : ZMod p,
        (g₂ v * g₂ (v - a)) *
        (∑ d : ZMod p, f (v - 2 * d) * f (v - 2 * d - 3 * a) * g₁ (v - d) * g₁ (v - d - 2 * a)) =
      ∑ av : ZMod p × ZMod p,
        (g₂ av.2 * g₂ (av.2 - av.1)) *
        (∑ d : ZMod p, f (av.2 - 2 * d) * f (av.2 - 2 * d - 3 * av.1) *
          g₁ (av.2 - d) * g₁ (av.2 - d - 2 * av.1)) := by
    rw [Fintype.sum_prod_type]
  rw [hpair]
  have hw : ∀ av : ZMod p × ZMod p, |g₂ av.2 * g₂ (av.2 - av.1)| ≤ 1 := fun av =>
    abs_mul_le_one (hg₂ av.2) (hg₂ (av.2 - av.1))
  have hcs := cs_bounded (fun av : ZMod p × ZMod p => g₂ av.2 * g₂ (av.2 - av.1))
    (fun av : ZMod p × ZMod p => ∑ d : ZMod p, f (av.2 - 2 * d) * f (av.2 - 2 * d - 3 * av.1) *
      g₁ (av.2 - d) * g₁ (av.2 - d - 2 * av.1)) hw
  have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card p]; push_cast; ring
  rw [hcard] at hcs
  refine hcs.trans_eq ?_
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hexp : ∀ v : ZMod p,
      (∑ d : ZMod p, f (v - 2 * d) * f (v - 2 * d - 3 * a) * g₁ (v - d) * g₁ (v - d - 2 * a)) ^ 2 =
      ∑ d : ZMod p, ∑ b : ZMod p,
        (g₁ (v - d) * g₁ (v - d - 2 * a) * g₁ (v - d - b) * g₁ (v - d - 2 * a - b)) *
        (f (v - 2 * d) * f (v - 2 * d - 3 * a) * f (v - 2 * d - 2 * b) * f (v - 2 * d - 3 * a - 2 * b)) := by
    intro v
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun d' => ?_
    change f (v - 2 * d) * f (v - 2 * d - 3 * a) * g₁ (v - d) * g₁ (v - d - 2 * a) *
        (f (v - 2 * d') * f (v - 2 * d' - 3 * a) * g₁ (v - d') * g₁ (v - d' - 2 * a)) =
      g₁ (v - d) * g₁ (v - d - 2 * a) * g₁ (v - d - (d' - d)) * g₁ (v - d - 2 * a - (d' - d)) *
        (f (v - 2 * d) * f (v - 2 * d - 3 * a) * f (v - 2 * d - 2 * (d' - d)) *
          f (v - 2 * d - 3 * a - 2 * (d' - d)))
    have e1 : v - d - (d' - d) = v - d' := by ring
    have e2 : v - d - 2 * a - (d' - d) = v - d' - 2 * a := by ring
    have e3 : v - 2 * d - 2 * (d' - d) = v - 2 * d' := by ring
    have e4 : v - 2 * d - 3 * a - 2 * (d' - d) = v - 2 * d' - 3 * a := by ring
    rw [e1, e2, e3, e4]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hshift : ∀ d : ZMod p,
      ∑ v : ZMod p, ∑ b : ZMod p,
        (g₁ (v - d) * g₁ (v - d - 2 * a) * g₁ (v - d - b) * g₁ (v - d - 2 * a - b)) *
        (f (v - 2 * d) * f (v - 2 * d - 3 * a) * f (v - 2 * d - 2 * b) * f (v - 2 * d - 3 * a - 2 * b)) =
      ∑ b : ZMod p, ∑ w : ZMod p,
        (g₁ w * g₁ (w - 2 * a) * g₁ (w - b) * g₁ (w - 2 * a - b)) *
        (f (w - d) * f (w - d - 3 * a) * f (w - d - 2 * b) * f (w - d - 3 * a - 2 * b)) := by
    intro d
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun v => ?_
    change g₁ (v - d) * g₁ (v - d - 2 * a) * g₁ (v - d - b) * g₁ (v - d - 2 * a - b) *
        (f (v - 2 * d) * f (v - 2 * d - 3 * a) * f (v - 2 * d - 2 * b) * f (v - 2 * d - 3 * a - 2 * b)) =
      g₁ (v - d) * g₁ (v - d - 2 * a) * g₁ (v - d - b) * g₁ (v - d - 2 * a - b) *
        (f (v - d - d) * f (v - d - d - 3 * a) * f (v - d - d - 2 * b) * f (v - d - d - 3 * a - 2 * b))
    have e1 : v - d - d = v - 2 * d := by ring
    rw [e1]
  simp_rw [hshift]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm

private lemma step3_cs {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (f g₁ : ZMod p → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) :
    (∑ a : ZMod p, ∑ b : ZMod p, ∑ w : ZMod p,
      (g₁ w * g₁ (w - 2 * a) * g₁ (w - b) * g₁ (w - 2 * a - b)) *
      (∑ d : ZMod p, f (w - d) * f (w - d - 3 * a) * f (w - d - 2 * b) * f (w - d - 3 * a - 2 * b))) ^ 2 ≤
      (p : ℝ) ^ 4 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have htriple :
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ w : ZMod p,
        (g₁ w * g₁ (w - 2 * a) * g₁ (w - b) * g₁ (w - 2 * a - b)) *
        (∑ d : ZMod p, f (w - d) * f (w - d - 3 * a) * f (w - d - 2 * b) * f (w - d - 3 * a - 2 * b)) =
      ∑ t : (ZMod p × ZMod p) × ZMod p,
        (g₁ t.2 * g₁ (t.2 - 2 * t.1.1) * g₁ (t.2 - t.1.2) * g₁ (t.2 - 2 * t.1.1 - t.1.2)) *
        (∑ d : ZMod p, f (t.2 - d) * f (t.2 - d - 3 * t.1.1) * f (t.2 - d - 2 * t.1.2) *
          f (t.2 - d - 3 * t.1.1 - 2 * t.1.2)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [htriple]
  have hw : ∀ t : (ZMod p × ZMod p) × ZMod p,
      |g₁ t.2 * g₁ (t.2 - 2 * t.1.1) * g₁ (t.2 - t.1.2) * g₁ (t.2 - 2 * t.1.1 - t.1.2)| ≤ 1 := fun t =>
    abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (hg₁ _) (hg₁ _)) (hg₁ _)) (hg₁ _)
  have hcs := cs_bounded
    (fun t : (ZMod p × ZMod p) × ZMod p =>
      g₁ t.2 * g₁ (t.2 - 2 * t.1.1) * g₁ (t.2 - t.1.2) * g₁ (t.2 - 2 * t.1.1 - t.1.2))
    (fun t : (ZMod p × ZMod p) × ZMod p =>
      ∑ d : ZMod p, f (t.2 - d) * f (t.2 - d - 3 * t.1.1) * f (t.2 - d - 2 * t.1.2) *
        f (t.2 - d - 3 * t.1.1 - 2 * t.1.2)) hw
  have hcard : (Fintype.card ((ZMod p × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card p]; push_cast; ring
  rw [hcard] at hcs
  refine hcs.trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hinner : ∀ a b : ZMod p,
      ∑ w : ZMod p,
        (∑ d : ZMod p, f (w - d) * f (w - d - 3 * a) * f (w - d - 2 * b) * f (w - d - 3 * a - 2 * b)) ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + (-3 * a)) * f (x + (-2 * b)) * f (x + (-3 * a) + (-2 * b)) *
        f (x + h₃) * f (x + (-3 * a) + h₃) * f (x + (-2 * b) + h₃) * f (x + (-3 * a) + (-2 * b) + h₃) := by
    intro a b
    let F : ZMod p → ℝ := fun z =>
      f z * f (z + (-3 * a)) * f (z + (-2 * b)) * f (z + (-3 * a) + (-2 * b))
    have hF : ∀ w d : ZMod p,
        f (w - d) * f (w - d - 3 * a) * f (w - d - 2 * b) * f (w - d - 3 * a - 2 * b) = F (w - d) := by
      intro w d
      dsimp only [F]
      have e1 : w - d + (-3 * a) = w - d - 3 * a := by ring
      have e2 : w - d + (-2 * b) = w - d - 2 * b := by ring
      have e3 : w - d + (-3 * a) + (-2 * b) = w - d - 3 * a - 2 * b := by ring
      rw [e3, e1, e2]
    simp_rw [hF]
    have hsq : ∀ w : ZMod p, (∑ d : ZMod p, F (w - d)) ^ 2 =
        ∑ d : ZMod p, ∑ h₃ : ZMod p, F (w - d) * F (w - d + h₃) := by
      intro w
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subLeft d) _ _ fun d' => ?_
      change F (w - d) * F (w - d') = F (w - d) * F (w - d + (d - d'))
      have e : w - d + (d - d') = w - d' := by ring
      rw [e]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hconst : ∀ d : ZMod p,
        ∑ w : ZMod p, ∑ h₃ : ZMod p, F (w - d) * F (w - d + h₃) =
        ∑ x : ZMod p, ∑ h₃ : ZMod p, F x * F (x + h₃) := by
      intro d
      refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun w => rfl
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₃ _ => ?_
    dsimp only [F]
    have e1 : x + h₃ + (-3 * a) = x + (-3 * a) + h₃ := by ring
    have e2 : x + h₃ + (-2 * b) = x + (-2 * b) + h₃ := by ring
    have e3 : x + h₃ + (-3 * a) + (-2 * b) = x + (-3 * a) + (-2 * b) + h₃ := by ring
    rw [e3, e1, e2]; ring
  simp_rw [hinner, ← Finset.mul_sum]
  have hp4 : (p : ℝ) ^ 3 * ((p : ℝ) * ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + (-3 * a)) * f (x + (-2 * b)) * f (x + (-3 * a) + (-2 * b)) *
      f (x + h₃) * f (x + (-3 * a) + h₃) * f (x + (-2 * b) + h₃) * f (x + (-3 * a) + (-2 * b) + h₃)) =
      (p : ℝ) ^ 4 * ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + (-3 * a)) * f (x + (-2 * b)) * f (x + (-3 * a) + (-2 * b)) *
      f (x + h₃) * f (x + (-3 * a) + h₃) * f (x + (-2 * b) + h₃) * f (x + (-3 * a) + (-2 * b) + h₃) := by
    ring
  rw [hp4]
  congr 1
  have h2ne : (-2 : ZMod p) ≠ 0 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by linear_combination -h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3ne : (-3 : ZMod p) ≠ 0 := by
    intro h
    have h30 : (3 : ZMod p) = 0 := by linear_combination -h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h30)
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hscale :
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + (-3 * a)) * f (x + (-2 * b)) * f (x + (-3 * a) + (-2 * b)) *
        f (x + h₃) * f (x + (-3 * a) + h₃) * f (x + (-2 * b) + h₃) * f (x + (-3 * a) + (-2 * b) + h₃) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (-3 : ZMod p) h3ne) _ _ fun a => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (-2 : ZMod p) h2ne) _ _ fun b => ?_
    rfl
  rw [hscale]
  rw [Finset.sum_comm]
  have hswap2 : ∀ h₂ : ZMod p,
      ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := fun h₂ =>
    Finset.sum_comm
  simp_rw [hswap2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_comm

private lemma gen_vn_4ap {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (f g₁ g₂ g₃ : ZMod p → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) (hg₃ : ∀ x, |g₃ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, f x * g₁ (x + d) * g₂ (x + 2 * d) * g₃ (x + 3 * d)) ^ 8 ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  set S₀ := ∑ x : ZMod p, ∑ d : ZMod p, f x * g₁ (x + d) * g₂ (x + 2 * d) * g₃ (x + 3 * d)
  set S₁ := ∑ a : ZMod p, ∑ v : ZMod p,
    (g₂ v * g₂ (v - a)) *
    (∑ d : ZMod p, f (v - 2 * d) * f (v - 2 * d - 3 * a) * g₁ (v - d) * g₁ (v - d - 2 * a))
  set S₂ := ∑ a : ZMod p, ∑ b : ZMod p, ∑ w : ZMod p,
    (g₁ w * g₁ (w - 2 * a) * g₁ (w - b) * g₁ (w - 2 * a - b)) *
    (∑ d : ZMod p, f (w - d) * f (w - d - 3 * a) * f (w - d - 2 * b) * f (w - d - 3 * a - 2 * b))
  set U := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have h1 : S₀ ^ 2 ≤ (p : ℝ) * S₁ := step1_cs f g₁ g₂ g₃ hg₃
  have h2 : S₁ ^ 2 ≤ (p : ℝ) ^ 2 * S₂ := step2_cs f g₁ g₂ hg₂
  have h3 : S₂ ^ 2 ≤ (p : ℝ) ^ 4 * U := step3_cs hp5 f g₁ hg₁
  have hS1_nn : 0 ≤ (p : ℝ) * S₁ := le_trans (sq_nonneg S₀) h1
  have h4 : S₀ ^ 4 ≤ (p : ℝ) ^ 4 * S₂ := by
    calc
      S₀ ^ 4 = (S₀ ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * S₁) ^ 2 := pow_le_pow_left₀ (sq_nonneg S₀) h1 2
      _ = (p : ℝ) ^ 2 * S₁ ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * S₂) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (p : ℝ) ^ 4 * S₂ := by ring
  calc
    S₀ ^ 8 = (S₀ ^ 4) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 4 * S₂) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ = (p : ℝ) ^ 8 * S₂ ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * U) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (p : ℝ) ^ 12 * U := by ring

private lemma sum_shift_23_zero {p : ℕ} [Fact p.Prime] (c : ℝ) (f e : ZMod p → ℝ)
    (hf : ∑ u : ZMod p, f u = 0) :
    ∑ x : ZMod p, ∑ d : ZMod p, c * f (x + 2 * d) * e (x + 3 * d) = 0 := by
  let φ : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun xd => (xd.1 + 2 * xd.2, xd.1 + 3 * xd.2)
      invFun := fun uv => (3 * uv.1 - 2 * uv.2, uv.2 - uv.1)
      left_inv := fun xd => Prod.ext (by dsimp; ring) (by dsimp; ring)
      right_inv := fun uv => Prod.ext (by dsimp; ring) (by dsimp; ring) }
  have hbij :
      ∑ x : ZMod p, ∑ d : ZMod p, c * f (x + 2 * d) * e (x + 3 * d) =
      ∑ u : ZMod p, ∑ v : ZMod p, c * f u * e v := by
    calc
      ∑ x : ZMod p, ∑ d : ZMod p, c * f (x + 2 * d) * e (x + 3 * d)
          = ∑ xd : ZMod p × ZMod p, c * f (xd.1 + 2 * xd.2) * e (xd.1 + 3 * xd.2) :=
            (Fintype.sum_prod_type (fun xd : ZMod p × ZMod p => c * f (xd.1 + 2 * xd.2) * e (xd.1 + 3 * xd.2))).symm
      _ = ∑ uv : ZMod p × ZMod p, c * f uv.1 * e uv.2 :=
            Fintype.sum_equiv φ _ _ fun _ => rfl
      _ = ∑ u : ZMod p, ∑ v : ZMod p, c * f u * e v :=
            Fintype.sum_prod_type (fun uv : ZMod p × ZMod p => c * f uv.1 * e uv.2)
  rw [hbij]
  have hfact : ∑ u : ZMod p, ∑ v : ZMod p, c * f u * e v =
      c * (∑ u : ZMod p, f u) * (∑ v : ZMod p, e v) := by
    calc
      ∑ u : ZMod p, ∑ v : ZMod p, c * f u * e v
          = ∑ u : ZMod p, (c * f u) * ∑ v : ZMod p, e v := by
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ u : ZMod p, c * f u) * ∑ v : ZMod p, e v := (Finset.sum_mul _ _ _).symm
      _ = c * (∑ u : ZMod p, f u) * ∑ v : ZMod p, e v := by rw [← Finset.mul_sum]
  rw [hfact, hf, mul_zero, zero_mul]

end OMA.Proof_Erdos142_R3_U3_VN

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R3_H2_R2.H1 := by
  intro p _ E hfree α f hdense
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (ZMod.card p)
  have hp5 : 5 ≤ p := by
    have hE_lt : E.card < p := by
      by_contra hge
      have hcard : E.card = p := le_antisymm ((Finset.card_le_univ E).trans_eq (ZMod.card p)) (by omega)
      have huniv : E = Finset.univ := Finset.eq_univ_of_card E (by rw [ZMod.card p]; exact hcard)
      refine hfree ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
      rw [huniv]; exact Finset.mem_univ _
    have h2p : 2 * (p : ℝ) ^ 2 ≤ (E.card : ℝ) ^ 3 := by
      have h1 : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 3 * (p : ℝ) := hdense
      rw [div_pow] at h1
      have h2 : ((E.card : ℝ) ^ 3 / (p : ℝ) ^ 3) * (p : ℝ) = (E.card : ℝ) ^ 3 / (p : ℝ) ^ 2 := by
        field_simp [hp_pos.ne']
      rw [h2, le_div_iff₀ (pow_pos hp_pos 2)] at h1
      linarith
    have h2pN : 2 * p ^ 2 ≤ E.card ^ 3 := by exact_mod_cast h2p
    have hp2 : p ≠ 2 := by
      intro h; subst h; have h1 : E.card ≤ 1 := by omega
      have h2 : E.card ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left h1 3
      omega
    have hp3 : p ≠ 3 := by
      intro h; subst h; have h1 : E.card ≤ 2 := by omega
      have h2 : E.card ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left h1 3
      omega
    have hp4 : p ≠ 4 := by
      intro h; subst h; exact absurd hp_prime (by decide)
    have hpge2 : 2 ≤ p := hp_prime.two_le
    omega
  let e : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  have he_bd : ∀ x, |e x| ≤ 1 := fun x => by dsimp only [e]; split_ifs <;> norm_num
  have hc_bd : ∀ _ : ZMod p, |α| ≤ 1 := fun _ => by rw [abs_of_nonneg hα_nn]; exact hα_le1
  have hsum_e : ∑ x : ZMod p, e x = (E.card : ℝ) := by
    simp [e]
  have hsum_f : ∑ x : ZMod p, f x = 0 := by
    have hfe : ∀ x : ZMod p, f x = e x - α := fun _ => rfl
    simp_rw [hfe, Finset.sum_sub_distrib]
    rw [hsum_e, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
    dsimp only [α]
    field_simp [hp_pos.ne']
    ring
  have hTe : ∑ x : ZMod p, ∑ d : ZMod p, e x * e (x + d) * e (x + 2 * d) * e (x + 3 * d) =
      (E.card : ℝ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp only [mul_zero, add_zero]
      have h4 : ∀ x : ZMod p, e x * e x * e x * e x = e x := fun x => by
        dsimp only [e]; split_ifs <;> norm_num
      simp_rw [h4]
      exact hsum_e
    · intro d _ hd0
      refine Finset.sum_eq_zero fun x _ => ?_
      by_contra hne
      have h0 : x ∈ E := by
        dsimp only [e] at hne; by_contra hx; simp [hx] at hne
      have h1 : x + d ∈ E := by
        dsimp only [e] at hne; by_contra hx; simp [hx] at hne
      have h2 : x + 2 * d ∈ E := by
        dsimp only [e] at hne; by_contra hx; simp [hx] at hne
      have h3 : x + 3 * d ∈ E := by
        dsimp only [e] at hne; by_contra hx; simp [hx] at hne
      refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
      interval_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
    · intro h; exact (h (Finset.mem_univ 0)).elim
  have hT3 : ∑ x : ZMod p, ∑ d : ZMod p, α * α * α * f (x + 3 * d) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [← Finset.mul_sum]
    have hs : ∑ x : ZMod p, f (x + 3 * d) = 0 := by
      rw [Fintype.sum_equiv (Equiv.addRight (3 * d)) (fun x => f (x + 3 * d)) f (fun _ => rfl)]
      exact hsum_f
    rw [hs, mul_zero]
  have hT2 : ∑ x : ZMod p, ∑ d : ZMod p, α * α * f (x + 2 * d) * e (x + 3 * d) = 0 :=
    OMA.Proof_Erdos142_R3_U3_VN.sum_shift_23_zero (α * α) f e hsum_f
  have hT1_shift :
      ∑ x : ZMod p, ∑ d : ZMod p, α * f (x + d) * e (x + 2 * d) * e (x + 3 * d) =
      ∑ x : ZMod p, ∑ d : ZMod p, f x * e (x + d) * e (x + 2 * d) * α := by
    rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
    change α * f (x + d) * e (x + 2 * d) * e (x + 3 * d) =
      f (x + d) * e (x + d + d) * e (x + d + 2 * d) * α
    have e1 : x + d + d = x + 2 * d := by ring
    have e2 : x + d + 2 * d = x + 3 * d := by ring
    rw [e1, e2]; ring
  set S_a := ∑ x : ZMod p, ∑ d : ZMod p, f x * e (x + d) * e (x + 2 * d) * e (x + 3 * d)
  set S_b := ∑ x : ZMod p, ∑ d : ZMod p, f x * e (x + d) * e (x + 2 * d) * α
  have htele : (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2 = S_a + S_b := by
    have hpt : ∀ x d : ZMod p,
        e x * e (x + d) * e (x + 2 * d) * e (x + 3 * d) - α * α * α * α =
        f x * e (x + d) * e (x + 2 * d) * e (x + 3 * d) +
        α * f (x + d) * e (x + 2 * d) * e (x + 3 * d) +
        α * α * f (x + 2 * d) * e (x + 3 * d) +
        α * α * α * f (x + 3 * d) := by
      intro x d
      have hfe : ∀ z, e z = f z + α := fun z => by dsimp only [f, e]; ring
      rw [hfe x, hfe (x + d), hfe (x + 2 * d), hfe (x + 3 * d)]
      ring
    have hsum :
        ∑ x : ZMod p, ∑ d : ZMod p, (e x * e (x + d) * e (x + 2 * d) * e (x + 3 * d) - α * α * α * α) =
        S_a + (∑ x : ZMod p, ∑ d : ZMod p, α * f (x + d) * e (x + 2 * d) * e (x + 3 * d)) +
        (∑ x : ZMod p, ∑ d : ZMod p, α * α * f (x + 2 * d) * e (x + 3 * d)) +
        (∑ x : ZMod p, ∑ d : ZMod p, α * α * α * f (x + 3 * d)) := by
      dsimp only [S_a]
      simp_rw [hpt, Finset.sum_add_distrib]
    rw [hT1_shift, hT2, hT3, add_zero, add_zero] at hsum
    have hlhs :
        ∑ x : ZMod p, ∑ d : ZMod p, (e x * e (x + d) * e (x + 2 * d) * e (x + 3 * d) - α * α * α * α) =
        (E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [hTe]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
      ring
    linarith
  have hE_eq : (E.card : ℝ) = α * (p : ℝ) := by
    dsimp only [α]; field_simp [hp_pos.ne']
  have hdiff : (1 / 2 : ℝ) * α ^ 4 * (p : ℝ) ^ 2 ≤ |S_a| + |S_b| := by
    have h1 : α * (p : ℝ) ≤ (1 / 2 : ℝ) * α ^ 4 * (p : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdense (mul_nonneg hα_nn hp_pos.le)
      linarith
    have h2 : (1 / 2 : ℝ) * α ^ 4 * (p : ℝ) ^ 2 ≤ -(S_a + S_b) := by linarith
    have h3 : -(S_a + S_b) ≤ |S_a| + |S_b| := by
      have ha := neg_le_abs S_a
      have hb := neg_le_abs S_b
      linarith
    exact h2.trans h3
  set U := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hVN_a : S_a ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    OMA.Proof_Erdos142_R3_U3_VN.gen_vn_4ap hp5 f e e e he_bd he_bd he_bd
  have hVN_b : S_b ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    OMA.Proof_Erdos142_R3_U3_VN.gen_vn_4ap hp5 f e e (fun _ => α) he_bd he_bd hc_bd
  have hmax : (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ max |S_a| |S_b| := by
    have hm : |S_a| + |S_b| ≤ 2 * max |S_a| |S_b| := by
      linarith [le_max_left |S_a| |S_b|, le_max_right |S_a| |S_b|]
    have hnn : 0 ≤ α ^ 4 * (p : ℝ) ^ 2 := mul_nonneg (pow_nonneg hα_nn 4) (sq_nonneg (p : ℝ))
    linarith
  have hpow8 : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ (p : ℝ) ^ 12 * U := by
    have hnn8 : 0 ≤ (p : ℝ) ^ 2 * (α ^ 4 / 8) :=
      mul_nonneg (sq_nonneg (p : ℝ)) (div_nonneg (pow_nonneg hα_nn 4) (by norm_num))
    have h1 : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ (max |S_a| |S_b|) ^ 8 :=
      pow_le_pow_left₀ hnn8 hmax 8
    have h2 : (max |S_a| |S_b|) ^ 8 ≤ (p : ℝ) ^ 12 * U := by
      rcases le_total |S_a| |S_b| with hle | hle
      · rw [max_eq_right hle]
        have heq : |S_b| ^ 8 = S_b ^ 8 := by
          have : |S_b| ^ 8 = (|S_b| ^ 2) ^ 4 := by ring
          rw [this, sq_abs]; ring
        rw [heq]; exact hVN_b
      · rw [max_eq_left hle]
        have heq : |S_a| ^ 8 = S_a ^ 8 := by
          have : |S_a| ^ 8 = (|S_a| ^ 2) ^ 4 := by ring
          rw [this, sq_abs]; ring
        rw [heq]; exact hVN_a
    exact h1.trans h2
  have hmul : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (p : ℝ) ^ 12 * U := by
    have heq : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) = ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 := by ring
    rw [heq]; exact hpow8
  exact le_of_mul_le_mul_left hmul (pow_pos hp_pos 12)
