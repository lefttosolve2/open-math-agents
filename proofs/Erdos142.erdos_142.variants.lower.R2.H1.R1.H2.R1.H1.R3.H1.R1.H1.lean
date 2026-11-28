import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H1.R1.H1:
-- Gowers U^3 lower bound for 4-AP-free subsets of ZMod p.
-- Credit: @jktcv2kz4f-cyber

-- Credit: @jktcv2kz4f-cyber

open Finset

namespace OMA.Helpers

def diff {p : ℕ} (t : ZMod p) (f : ZMod p → ℝ) (y : ZMod p) : ℝ :=
  f y * f (y + t)

lemma abs_diff_le_one {p : ℕ} {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (t y : ZMod p) : |diff t f y| ≤ 1 := by
  dsimp [diff]
  rw [abs_mul]
  have h1 := hf y
  have h2 := hf (y + t)
  nlinarith [abs_nonneg (f y), abs_nonneg (f (y + t))]

lemma cs_elim {p : ℕ} [NeZero p] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (c : ZMod p) (K : ZMod p → ZMod p → ℝ) :
    (∑ x : ZMod p, ∑ d : ZMod p, g (x + c * d) * K x d) ^ 2 ≤
      (p : ℝ) * ∑ h : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
        K x d * K (x - c * h) (d + h) := by
  have hshift :
      (∑ x : ZMod p, ∑ d : ZMod p, g (x + c * d) * K x d) =
        ∑ u : ZMod p, g u * ∑ d : ZMod p, K (u - c * d) d := by
    rw [Finset.sum_comm]
    have h1 : ∀ d : ZMod p,
        (∑ x : ZMod p, g (x + c * d) * K x d) =
          ∑ u : ZMod p, g u * K (u - c * d) d := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (c * d)) _ _ fun x => ?_
      simp [add_sub_cancel_right]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
  rw [hshift]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p))
    g (fun u => ∑ d : ZMod p, K (u - c * d) d)
  have hg2 : (∑ u : ZMod p, g u ^ 2) ≤ (p : ℝ) := by
    calc (∑ u : ZMod p, g u ^ 2)
        ≤ ∑ _u : ZMod p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have := hg u
            nlinarith [sq_abs (g u), abs_nonneg (g u)]
      _ = (p : ℝ) := by simp [ZMod.card]
  have hsq_nonneg : 0 ≤ ∑ u : ZMod p, (∑ d : ZMod p, K (u - c * d) d) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbound : (∑ u : ZMod p, g u * ∑ d : ZMod p, K (u - c * d) d) ^ 2 ≤
      (p : ℝ) * ∑ u : ZMod p, (∑ d : ZMod p, K (u - c * d) d) ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_right hg2 hsq_nonneg)
  suffices hexp :
      (∑ u : ZMod p, (∑ d : ZMod p, K (u - c * d) d) ^ 2) =
        ∑ h : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, K x d * K (x - c * h) (d + h) by
    rwa [hexp] at hbound
  have hstep1 :
      (∑ u : ZMod p, (∑ d : ZMod p, K (u - c * d) d) ^ 2) =
        ∑ u : ZMod p, ∑ d : ZMod p, ∑ h : ZMod p,
          K (u - c * d) d * K (u - c * (d + h)) (d + h) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun h => ?_).symm
    simp
  rw [hstep1]
  trans (∑ d : ZMod p, ∑ h : ZMod p, ∑ u : ZMod p,
      K (u - c * d) d * K (u - c * (d + h)) (d + h))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
  trans (∑ d : ZMod p, ∑ h : ZMod p, ∑ x : ZMod p,
      K x d * K (x - c * h) (d + h))
  · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun h _ => ?_
    refine (Fintype.sum_equiv (Equiv.addRight (c * d)) _ _ fun x => ?_).symm
    have he1 : x + c * d - c * d = x := by ring
    have he2 : x + c * d - c * (d + h) = x - c * h := by ring
    simp [he1, he2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_comm

lemma sum_sq_le_p {p : ℕ} [NeZero p] (F : ZMod p → ℝ) :
    (∑ h : ZMod p, F h) ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p, F h ^ 2 := by
  simpa [ZMod.card] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := F)

lemma diff_shift {p : ℕ} (f : ZMod p → ℝ) (b c x d h : ZMod p) :
    f (x + b * d) * f ((x - c * h) + b * (d + h)) = diff ((b - c) * h) f (x + b * d) := by
  dsimp [diff]
  congr 2
  ring

end OMA.Helpers

private lemma gowers_u3_vn :
    ∀ (p : ℕ) [Fact p.Prime],
      ∀ (c₀ c₁ c₂ c₃ : ZMod p),
        c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      ∀ (f₀ f₁ f₂ f₃ : ZMod p → ℝ),
        (∀ x, |f₀ x| ≤ 1) → (∀ x, |f₁ x| ≤ 1) → (∀ x, |f₂ x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p,
          f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
        (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
          f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
  intro p hp c₀ c₁ c₂ c₃ _ _ h03 _ h13 h23 f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  -- Step 1: eliminate f₀
  set L : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)
  have h1 : L ^ 2 ≤ (p : ℝ) * ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
      OMA.Helpers.diff ((c₁ - c₀) * h₁) f₁ (x + c₁ * d) *
      OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂ (x + c₂ * d) *
      OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃ (x + c₃ * d) := by
    have hcs := OMA.Helpers.cs_elim f₀ hf₀ c₀
      (fun x d => f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d))
    have hL : L = ∑ x : ZMod p, ∑ d : ZMod p,
        f₀ (x + c₀ * d) * (f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hL]
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rw [← OMA.Helpers.diff_shift f₁ c₁ c₀ x d h₁,
      ← OMA.Helpers.diff_shift f₂ c₂ c₀ x d h₁,
      ← OMA.Helpers.diff_shift f₃ c₃ c₀ x d h₁]
    ring
  -- Step 2: square and eliminate f₁
  set A : ZMod p → ℝ := fun h₁ => ∑ x : ZMod p, ∑ d : ZMod p,
    OMA.Helpers.diff ((c₁ - c₀) * h₁) f₁ (x + c₁ * d) *
    OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂ (x + c₂ * d) *
    OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃ (x + c₃ * d)
  have hA_step : ∀ h₁ : ZMod p, A h₁ ^ 2 ≤ (p : ℝ) * ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
      OMA.Helpers.diff ((c₂ - c₁) * h₂) (OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂) (x + c₂ * d) *
      OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃) (x + c₃ * d) := by
    intro h₁
    have hcs := OMA.Helpers.cs_elim (OMA.Helpers.diff ((c₁ - c₀) * h₁) f₁)
      (OMA.Helpers.abs_diff_le_one hf₁ _) c₁
      (fun x d => OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂ (x + c₂ * d) *
        OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃ (x + c₃ * d))
    have hA : A h₁ = ∑ x : ZMod p, ∑ d : ZMod p,
        OMA.Helpers.diff ((c₁ - c₀) * h₁) f₁ (x + c₁ * d) *
        (OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂ (x + c₂ * d) *
         OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃ (x + c₃ * d)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hA]
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun d _ => ?_
    rw [← OMA.Helpers.diff_shift (OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂) c₂ c₁ x d h₂,
      ← OMA.Helpers.diff_shift (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃) c₃ c₁ x d h₂]
    ring
  set B : ZMod p → ZMod p → ℝ := fun h₁ h₂ => ∑ x : ZMod p, ∑ d : ZMod p,
    OMA.Helpers.diff ((c₂ - c₁) * h₂) (OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂) (x + c₂ * d) *
    OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃) (x + c₃ * d)
  have h2 : L ^ 4 ≤ (p : ℝ) ^ 4 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂ := by
    have hsq := pow_le_pow_left₀ (sq_nonneg L) h1 2
    have hpow4 : (L ^ 2) ^ 2 = L ^ 4 := by ring
    rw [hpow4, mul_pow] at hsq
    have hsum1 := OMA.Helpers.sum_sq_le_p A
    have hsum2 : (∑ h₁ : ZMod p, A h₁ ^ 2) ≤ (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h₁ _ => hA_step h₁
    calc L ^ 4 ≤ (p : ℝ) ^ 2 * (∑ h₁ : ZMod p, A h₁) ^ 2 := hsq
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ h₁ : ZMod p, A h₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum1 (sq_nonneg _)
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ((p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum2 hp0) (sq_nonneg _)
      _ = (p : ℝ) ^ 4 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂ := by ring
  -- Step 3: square and eliminate f₂
  have hB_step : ∀ h₁ h₂ : ZMod p, B h₁ h₂ ^ 2 ≤ (p : ℝ) ^ 2 * ∑ h₃ : ZMod p, ∑ x : ZMod p,
      OMA.Helpers.diff ((c₃ - c₂) * h₃)
        (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)) x := by
    intro h₁ h₂
    have hf2' : ∀ x : ZMod p,
        |OMA.Helpers.diff ((c₂ - c₁) * h₂) (OMA.Helpers.diff ((c₂ - c₀) * h₁) f₂) x| ≤ 1 :=
      OMA.Helpers.abs_diff_le_one (OMA.Helpers.abs_diff_le_one hf₂ _) _
    have hcs := OMA.Helpers.cs_elim _ hf2' c₂
      (fun x d => OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃) (x + c₃ * d))
    refine hcs.trans_eq ?_
    have hinner : ∀ h₃ : ZMod p,
        (∑ x : ZMod p, ∑ d : ZMod p,
          OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃) (x + c₃ * d) *
          OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)
            ((x - c₂ * h₃) + c₃ * (d + h₃))) =
        (p : ℝ) * ∑ x : ZMod p,
          OMA.Helpers.diff ((c₃ - c₂) * h₃)
            (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)) x := by
      intro h₃
      set F : ZMod p → ℝ :=
        OMA.Helpers.diff ((c₃ - c₂) * h₃)
          (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃))
      have heq1 : ∀ x d : ZMod p,
          OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃) (x + c₃ * d) *
          OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)
            ((x - c₂ * h₃) + c₃ * (d + h₃)) = F (x + c₃ * d) := fun x d =>
        OMA.Helpers.diff_shift _ c₃ c₂ x d h₃
      simp_rw [heq1]
      rw [Finset.sum_comm]
      have hre : ∀ d : ZMod p, (∑ x : ZMod p, F (x + c₃ * d)) = ∑ y : ZMod p, F y := fun d =>
        Fintype.sum_equiv (Equiv.addRight (c₃ * d)) _ _ (fun _ => rfl)
      simp_rw [hre]
      simp [ZMod.card]
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  have h3 : L ^ 8 ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
      OMA.Helpers.diff ((c₃ - c₂) * h₃)
        (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)) x := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ L ^ 4) h2 2
    have hpow8 : (L ^ 4) ^ 2 = L ^ 8 := by ring
    rw [hpow8, mul_pow] at hsq
    have hsum1 := OMA.Helpers.sum_sq_le_p (fun h₁ => ∑ h₂ : ZMod p, B h₁ h₂)
    have hsum2 : (∑ h₁ : ZMod p, (∑ h₂ : ZMod p, B h₁ h₂) ^ 2) ≤
        (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h₁ _ => OMA.Helpers.sum_sq_le_p (B h₁)
    have hsum3 : (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂ ^ 2) ≤
        (p : ℝ) ^ 2 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          OMA.Helpers.diff ((c₃ - c₂) * h₃)
            (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun h₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h₂ _ => hB_step h₁ h₂
    calc L ^ 8 ≤ ((p : ℝ) ^ 4) ^ 2 * (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂) ^ 2 := hsq
      _ ≤ ((p : ℝ) ^ 4) ^ 2 * ((p : ℝ) * ∑ h₁ : ZMod p, (∑ h₂ : ZMod p, B h₁ h₂) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ ≤ ((p : ℝ) ^ 4) ^ 2 * ((p : ℝ) * ((p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, B h₁ h₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum2 hp0) (by positivity)
      _ ≤ ((p : ℝ) ^ 4) ^ 2 * ((p : ℝ) * ((p : ℝ) * ((p : ℝ) ^ 2 *
            ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
              OMA.Helpers.diff ((c₃ - c₂) * h₃)
                (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)) x))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum3 hp0) hp0) (by positivity)
      _ = (p : ℝ) ^ 12 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
            OMA.Helpers.diff ((c₃ - c₂) * h₃)
              (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)) x := by ring
  -- Step 4: reindex h₁, h₂, h₃ via nonzero multipliers in the field ZMod p and move x outermost
  refine h3.trans_eq ?_
  congr 1
  have hne0 : c₃ - c₀ ≠ 0 := sub_ne_zero.mpr h03.symm
  have hne1 : c₃ - c₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have hne2 : c₃ - c₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  have hre :
      (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        OMA.Helpers.diff ((c₃ - c₂) * h₃)
          (OMA.Helpers.diff ((c₃ - c₁) * h₂) (OMA.Helpers.diff ((c₃ - c₀) * h₁) f₃)) x) =
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        OMA.Helpers.diff h₃ (OMA.Helpers.diff h₂ (OMA.Helpers.diff h₁ f₃)) x := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (c₃ - c₀) hne0) _ _ fun h₁ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (c₃ - c₁) hne1) _ _ fun h₂ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (c₃ - c₂) hne2) _ _ fun h₃ => ?_
    rfl
  rw [hre]
  have hcomm :
      (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
        OMA.Helpers.diff h₃ (OMA.Helpers.diff h₂ (OMA.Helpers.diff h₁ f₃)) x) =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        OMA.Helpers.diff h₃ (OMA.Helpers.diff h₂ (OMA.Helpers.diff h₁ f₃)) x := by
    trans (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
        OMA.Helpers.diff h₃ (OMA.Helpers.diff h₂ (OMA.Helpers.diff h₁ f₃)) x)
    · refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => Finset.sum_comm
    trans (∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        OMA.Helpers.diff h₃ (OMA.Helpers.diff h₂ (OMA.Helpers.diff h₁ f₃)) x)
    · refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ =>
    Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => ?_
  dsimp [OMA.Helpers.diff]
  have e1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
  have e2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
  have e3 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
  have e4 : x + h₂ + h₃ + h₁ = x + h₁ + h₂ + h₃ := by ring
  rw [e1, e2, e3, e4]
  ring

namespace Erdos142U3LB

lemma pow_eight_eq_abs_pow_eight (x : ℝ) : x ^ 8 = |x| ^ 8 := by
  have h : (8 : ℕ) = 2 * 4 := by norm_num
  rw [h, pow_mul, pow_mul, sq_abs]

lemma sum_four_pow_eight_le {a b c d M : ℝ}
    (ha : a ^ 8 ≤ M) (hb : b ^ 8 ≤ M) (hc : c ^ 8 ≤ M) (hd : d ^ 8 ≤ M) :
    (a + b + c + d) ^ 8 ≤ 4 ^ 8 * M := by
  set m : ℝ := max (max |a| |b|) (max |c| |d|) with hm_def
  have habs : |a + b + c + d| ≤ 4 * m := by
    have h1 := abs_add_le (a + b + c) d
    have h2 := abs_add_le (a + b) c
    have h3 := abs_add_le a b
    have ha' : |a| ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
    have hb' : |b| ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
    have hc' : |c| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hd' : |d| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hm8 : m ^ 8 ≤ M := by
    rcases max_choice (max |a| |b|) (max |c| |d|) with hL | hR
    · rcases max_choice |a| |b| with ha' | hb'
      · rw [hm_def, hL, ha', ← pow_eight_eq_abs_pow_eight]; exact ha
      · rw [hm_def, hL, hb', ← pow_eight_eq_abs_pow_eight]; exact hb
    · rcases max_choice |c| |d| with hc' | hd'
      · rw [hm_def, hR, hc', ← pow_eight_eq_abs_pow_eight]; exact hc
      · rw [hm_def, hR, hd', ← pow_eight_eq_abs_pow_eight]; exact hd
  calc (a + b + c + d) ^ 8
      = |a + b + c + d| ^ 8 := pow_eight_eq_abs_pow_eight _
    _ ≤ (4 * m) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) habs 8
    _ = 4 ^ 8 * m ^ 8 := by ring
    _ ≤ 4 ^ 8 * M := mul_le_mul_of_nonneg_left hm8 (by positivity)

lemma zmod_natCast_ne (p a b : ℕ) (ha : a < p) (hb : b < p) (hne : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro h
  have hmod := (ZMod.natCast_eq_natCast_iff' a b p).mp h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hne hmod

lemma gowers_u3_lower_bound
    (hvn : ∀ (p : ℕ) [Fact p.Prime],
      ∀ (c₀ c₁ c₂ c₃ : ZMod p),
        c₀ ≠ c₁ → c₀ ≠ c₂ → c₀ ≠ c₃ → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      ∀ (f₀ f₁ f₂ f₃ : ZMod p → ℝ),
        (∀ x, |f₀ x| ≤ 1) → (∀ x, |f₁ x| ≤ 1) → (∀ x, |f₂ x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p,
          f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
        (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
          f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃))
    {p : ℕ} [Fact p.Prime] (hp4 : 4 < p)
    (S : Finset (ZMod p))
    (hno : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ x + 3 * d ∈ S)
    (hα2 : 2 ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ 3) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  classical
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hS_le_p : (S.card : ℝ) ≤ (p : ℝ) := by
    have hcard : S.card ≤ p := (Finset.card_le_univ S).trans_eq (ZMod.card p)
    exact_mod_cast hcard
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := (div_le_one hp_pos).mpr hS_le_p
  let g : ZMod p → ℝ := fun x => if x ∈ S then (1 : ℝ) else 0
  have hg_bdd : ∀ x : ZMod p, |g x| ≤ 1 := by
    intro x; by_cases hx : x ∈ S <;> simp [g, hx]
  have hα_bdd : ∀ _ : ZMod p, |α| ≤ 1 := by
    intro _; rw [abs_of_nonneg hα_nonneg]; exact hα_le_one
  have hsum_g :
      ∑ x : ZMod p, ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) =
        (p : ℝ) * α := by
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · by_cases hx : x ∈ S <;> simp [g, hx]
      · intro d _ hd
        by_cases h0 : x ∈ S
        · by_cases h1 : x + d ∈ S
          · by_cases h2' : x + 2 * d ∈ S
            · by_cases h3 : x + 3 * d ∈ S
              · exact (hno ⟨x, d, hd, h0, h1, h2', h3⟩).elim
              · simp [g, h3]
            · simp [g, h2']
          · simp [g, h1]
        · simp [g, h0]
      · intro h0; exact (h0 (Finset.mem_univ 0)).elim
    simp_rw [hinner]
    have hsg : ∑ x : ZMod p, g x = (S.card : ℝ) := by simp [g]
    rw [hsg]; dsimp only [α]; field_simp
  have hsum_α : ∑ _x : ZMod p, ∑ _d : ZMod p, (α * α * α * α) = (p : ℝ) ^ 2 * α ^ 4 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
  let T₀ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * f (x + 0 * d)
  let T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * g (x + 2 * d) * g (x + 3 * d) * f (x + 1 * d)
  let T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * g (x + 3 * d) * f (x + 2 * d)
  let T₃ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    α * α * α * f (x + 3 * d)
  have htele : (p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4 = T₀ + T₁ + T₂ + T₃ := by
    rw [← hsum_g, ← hsum_α]
    simp only [T₀, T₁, T₂, T₃, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [f, g, zero_mul, add_zero, one_mul]; ring
  have h01 : (0 : ZMod p) ≠ 1 := by
    simpa using zmod_natCast_ne p 0 1 (by omega) (by omega) (by decide)
  have h02 : (0 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 0 2 (by omega) (by omega) (by decide)
  have h03 : (0 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 0 3 (by omega) (by omega) (by decide)
  have h12 : (1 : ZMod p) ≠ 2 := by
    simpa using zmod_natCast_ne p 1 2 (by omega) (by omega) (by decide)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 1 3 (by omega) (by omega) (by decide)
  have h23 : (2 : ZMod p) ≠ 3 := by
    simpa using zmod_natCast_ne p 2 3 (by omega) (by omega) (by decide)
  set U : ℝ :=
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hT₀ : T₀ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 1 2 3 0 h12 h13 h01.symm h23 h02.symm h03.symm g g g f hg_bdd hg_bdd hg_bdd
  have hT₁ : T₁ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 2 3 1 h02 h03 h01 h23 h12.symm h13.symm (fun _ => α) g g f hα_bdd hg_bdd hg_bdd
  have hT₂ : T₂ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 1 3 2 h01 h03 h02 h13 h12 h23.symm (fun _ => α) (fun _ => α) g f hα_bdd hα_bdd hg_bdd
  have hT₃ : T₃ ^ 8 ≤ (p : ℝ) ^ 12 * U :=
    hvn p 0 1 2 3 h01 h02 h03 h12 h13 h23 (fun _ => α) (fun _ => α) (fun _ => α) f
      hα_bdd hα_bdd hα_bdd
  have hsum8 : ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) := by
    rw [htele]; exact sum_four_pow_eight_le hT₀ hT₁ hT₂ hT₃
  have hgap : (p : ℝ) ^ 2 * α ^ 4 / 2 ≤ (p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α := by
    have hmul : 2 * ((p : ℝ) * α) ≤ (p : ℝ) ^ 2 * α ^ 4 := by
      have := mul_le_mul_of_nonneg_left hα2 (mul_nonneg hp_pos.le hα_nonneg)
      nlinarith
    linarith
  have hpow8 : ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 ≤ ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 := by
    have hneg : ((p : ℝ) * α - (p : ℝ) ^ 2 * α ^ 4) ^ 8 =
        ((p : ℝ) ^ 2 * α ^ 4 - (p : ℝ) * α) ^ 8 := by ring
    rw [hneg]
    exact pow_le_pow_left₀ (by positivity) hgap 8
  have hcomb : ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) :=
    hpow8.trans hsum8
  have hp12 : (0 : ℝ) < (p : ℝ) ^ 12 := by positivity
  have h48 : (0 : ℝ) < (4 : ℝ) ^ 8 := by positivity
  have hfinal : (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤
      (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U := by
    calc (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
        = ((p : ℝ) ^ 2 * α ^ 4 / 2) ^ 8 := by ring
      _ ≤ 4 ^ 8 * ((p : ℝ) ^ 12 * U) := hcomb
      _ = (4 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U := by ring
  exact le_of_mul_le_mul_left hfinal (mul_pos h48 hp12)

lemma prime_gt_four_of_free_and_dense {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E)
    (hα2 : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 3 * (p : ℝ)) : 4 < p := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  by_contra hle
  have hp_cases : p = 2 ∨ p = 3 := by
    have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hcube : 2 * (p : ℝ) ^ 2 ≤ (E.card : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_right hα2 (pow_pos hp_pos 2).le
    have h2 : ((E.card : ℝ) / (p : ℝ)) ^ 3 * (p : ℝ) * (p : ℝ) ^ 2 = (E.card : ℝ) ^ 3 := by
      rw [div_pow]; field_simp [hp_pos.ne']
    linarith
  have hcube_nat : 2 * p ^ 2 ≤ E.card ^ 3 := by exact_mod_cast hcube
  have hcard_ge : p ≤ E.card := by
    rcases hp_cases with rfl | rfl
    · by_contra hlt; have : E.card ≤ 1 := by omega
      have : E.card ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left this 3; omega
    · by_contra hlt; have : E.card ≤ 2 := by omega
      have : E.card ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left this 3; omega
  have huniv : E = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle_univ : E.card ≤ p := (Finset.card_le_univ E).trans_eq (ZMod.card p)
    rw [ZMod.card]; omega
  apply hfree
  refine ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
  rw [huniv]; exact Finset.mem_univ _

lemma main_u3_lb :
    ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      2 ≤ α ^ 3 * (p : ℝ) →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  intro p _ E hfree α f hα2
  have hp4 : 4 < p := prime_gt_four_of_free_and_dense E hfree hα2
  have hno : ¬ ∃ x d : ZMod p, d ≠ 0 ∧ x ∈ E ∧ x + d ∈ E ∧ x + 2 * d ∈ E ∧ x + 3 * d ∈ E := by
    rintro ⟨x, d, hd, h0, h1, h2, h3⟩
    apply hfree
    refine ⟨x, d, hd, fun i hi => ?_⟩
    interval_cases i
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using h0
    · simpa only [Nat.cast_one, one_mul] using h1
    · simpa only [Nat.cast_ofNat] using h2
    · simpa only [Nat.cast_ofNat] using h3
  have hα2' : 2 ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ 3 := by linarith
  exact gowers_u3_lower_bound gowers_u3_vn hp4 E hno hα2'

end Erdos142U3LB

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R1.H1 := Erdos142U3LB.main_u3_lb
