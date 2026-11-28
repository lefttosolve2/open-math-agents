import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R3

-- Problem: Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.R3.H1
-- Credit: @mijuny (reusing gowers_u3_von_neumann and four_ap_free_u3_lower from @Goidelg in Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R2)

namespace Aux_44319

open Finset BigOperators Real

lemma cs_bounded {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, |a i| ≤ 1) :
    (∑ i : ι, a i * b i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (b i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have ha2 : ∑ i : ι, (a i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc
      ∑ i : ι, (a i) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h1 : |a i| ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [abs_nonneg (a i), ha i]) (ha i)
        simpa [sq_abs] using h1
      _ = (Fintype.card ι : ℝ) := by simp
  have hb2 : 0 ≤ ∑ i : ι, (b i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact le_trans hcs (mul_le_mul_of_nonneg_right ha2 hb2)

lemma gowers_u3_von_neumann
    (p : ℕ) [Fact p.Prime]
    (c₀ c₁ c₂ c₃ : ZMod p)
    (h03 : c₀ ≠ c₃) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ)
    (hf₀ : ∀ x, |f₀ x| ≤ 1) (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p,
      f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
    (p : ℝ) ^ 12 * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
      f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
  have hp_card : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by simp [ZMod.card]
  set a₁ : ZMod p := c₁ - c₀
  set a₂ : ZMod p := c₂ - c₀
  set a₃ : ZMod p := c₃ - c₀
  set b₂ : ZMod p := c₂ - c₁
  set b₃ : ZMod p := c₃ - c₁
  set r : ZMod p := c₃ - c₂
  have ha₃_ne : a₃ ≠ 0 := sub_ne_zero.mpr h03.symm
  have hb₃_ne : b₃ ≠ 0 := sub_ne_zero.mpr h13.symm
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr h23.symm
  set S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
      f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)
  have hS0 : S = ∑ u : ZMod p, f₀ u *
      (∑ d : ZMod p, f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)) := by
    dsimp only [S]
    rw [Finset.sum_comm]
    have hshift : ∀ d : ZMod p,
        ∑ x : ZMod p, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d) =
        ∑ u : ZMod p, f₀ u * (f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)) := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight (c₀ * d)) _ _ (fun x => ?_)
      change f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d) =
        f₀ (x + c₀ * d) * (f₁ (x + c₀ * d + a₁ * d) * f₂ (x + c₀ * d + a₂ * d) * f₃ (x + c₀ * d + a₃ * d))
      have h1 : x + c₁ * d = x + c₀ * d + a₁ * d := by dsimp only [a₁]; ring
      have h2 : x + c₂ * d = x + c₀ * d + a₂ * d := by dsimp only [a₂]; ring
      have h3 : x + c₃ * d = x + c₀ * d + a₃ * d := by dsimp only [a₃]; ring
      rw [h1, h2, h3]
      ring
    simp_rw [hshift]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  let g₁ : ZMod p → ZMod p → ℝ := fun k₁ y => f₁ y * f₁ (y + a₁ * k₁)
  let g₂ : ZMod p → ZMod p → ℝ := fun k₁ y => f₂ y * f₂ (y + a₂ * k₁)
  let g₃ : ZMod p → ZMod p → ℝ := fun k₁ y => f₃ y * f₃ (y + a₃ * k₁)
  have hg₁_bd : ∀ k₁ y, |g₁ k₁ y| ≤ 1 := fun k₁ y => by
    dsimp only [g₁]; rw [abs_mul]
    nlinarith [hf₁ y, hf₁ (y + a₁ * k₁), abs_nonneg (f₁ y), abs_nonneg (f₁ (y + a₁ * k₁))]
  have hg₂_bd : ∀ k₁ y, |g₂ k₁ y| ≤ 1 := fun k₁ y => by
    dsimp only [g₂]; rw [abs_mul]
    nlinarith [hf₂ y, hf₂ (y + a₂ * k₁), abs_nonneg (f₂ y), abs_nonneg (f₂ (y + a₂ * k₁))]
  set T₁ : ℝ := ∑ k₁ : ZMod p, ∑ v : ZMod p,
      g₁ k₁ v * (∑ d : ZMod p, g₂ k₁ (v + b₂ * d) * g₃ k₁ (v + b₃ * d))
  have hstep1 : S ^ 2 ≤ (p : ℝ) * T₁ := by
    have hcs := cs_bounded f₀
      (fun u => ∑ d : ZMod p, f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)) hf₀
    rw [← hS0, hp_card] at hcs
    have hT1_eq : ∑ u : ZMod p,
        (∑ d : ZMod p, f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)) ^ 2 = T₁ := by
      have hexp : ∀ u : ZMod p,
          (∑ d : ZMod p, f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)) ^ 2 =
          ∑ k₁ : ZMod p, ∑ d : ZMod p,
            g₁ k₁ (u + a₁ * d) * g₂ k₁ (u + a₂ * d) * g₃ k₁ (u + a₃ * d) := by
        intro u
        rw [sq, Finset.sum_mul_sum]
        have hre : ∀ d : ZMod p,
            ∑ d' : ZMod p,
              (f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)) *
              (f₁ (u + a₁ * d') * f₂ (u + a₂ * d') * f₃ (u + a₃ * d')) =
            ∑ k₁ : ZMod p, g₁ k₁ (u + a₁ * d) * g₂ k₁ (u + a₂ * d) * g₃ k₁ (u + a₃ * d) := by
          intro d
          refine Fintype.sum_equiv (Equiv.subRight d) _ _ (fun d' => ?_)
          change (f₁ (u + a₁ * d) * f₂ (u + a₂ * d) * f₃ (u + a₃ * d)) *
              (f₁ (u + a₁ * d') * f₂ (u + a₂ * d') * f₃ (u + a₃ * d')) =
            g₁ (d' - d) (u + a₁ * d) * g₂ (d' - d) (u + a₂ * d) * g₃ (d' - d) (u + a₃ * d)
          dsimp only [g₁, g₂, g₃]
          have e1 : u + a₁ * d + a₁ * (d' - d) = u + a₁ * d' := by ring
          have e2 : u + a₂ * d + a₂ * (d' - d) = u + a₂ * d' := by ring
          have e3 : u + a₃ * d + a₃ * (d' - d) = u + a₃ * d' := by ring
          rw [e1, e2, e3]; ring
        simp_rw [hre]
        rw [Finset.sum_comm]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      dsimp only [T₁]
      apply Finset.sum_congr rfl
      intro k₁ _
      rw [Finset.sum_comm]
      have hsh : ∀ d : ZMod p,
          ∑ u : ZMod p, g₁ k₁ (u + a₁ * d) * g₂ k₁ (u + a₂ * d) * g₃ k₁ (u + a₃ * d) =
          ∑ v : ZMod p, g₁ k₁ v * (g₂ k₁ (v + b₂ * d) * g₃ k₁ (v + b₃ * d)) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight (a₁ * d)) _ _ (fun u => ?_)
        change g₁ k₁ (u + a₁ * d) * g₂ k₁ (u + a₂ * d) * g₃ k₁ (u + a₃ * d) =
          g₁ k₁ (u + a₁ * d) * (g₂ k₁ (u + a₁ * d + b₂ * d) * g₃ k₁ (u + a₁ * d + b₃ * d))
        have e2 : u + a₂ * d = u + a₁ * d + b₂ * d := by dsimp only [a₁, a₂, b₂]; ring
        have e3 : u + a₃ * d = u + a₁ * d + b₃ * d := by dsimp only [a₁, a₃, b₃]; ring
        rw [e2, e3]; ring
      simp_rw [hsh]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    rw [hT1_eq] at hcs
    exact hcs
  let H₂ : ZMod p → ZMod p → ZMod p → ℝ := fun k₁ k₂ y => g₂ k₁ y * g₂ k₁ (y + b₂ * k₂)
  let H₃ : ZMod p → ZMod p → ZMod p → ℝ := fun k₁ k₂ y => g₃ k₁ y * g₃ k₁ (y + b₃ * k₂)
  have hH₂_bd : ∀ k₁ k₂ y, |H₂ k₁ k₂ y| ≤ 1 := fun k₁ k₂ y => by
    dsimp only [H₂]; rw [abs_mul]
    nlinarith [hg₂_bd k₁ y, hg₂_bd k₁ (y + b₂ * k₂), abs_nonneg (g₂ k₁ y), abs_nonneg (g₂ k₁ (y + b₂ * k₂))]
  set T₂ : ℝ := ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ w : ZMod p,
      H₂ k₁ k₂ w * (∑ d : ZMod p, H₃ k₁ k₂ (w + r * d))
  have hstep2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * T₂ := by
    have hcs := cs_bounded (ι := ZMod p × ZMod p)
      (fun kv => g₁ kv.1 kv.2)
      (fun kv => ∑ d : ZMod p, g₂ kv.1 (kv.2 + b₂ * d) * g₃ kv.1 (kv.2 + b₃ * d))
      (fun kv => hg₁_bd kv.1 kv.2)
    have hT1_pair : ∑ kv : ZMod p × ZMod p,
        g₁ kv.1 kv.2 * (∑ d : ZMod p, g₂ kv.1 (kv.2 + b₂ * d) * g₃ kv.1 (kv.2 + b₃ * d)) = T₁ := by
      rw [Fintype.sum_prod_type]
    have hcard2 : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
      simp [ZMod.card, sq]
    rw [hT1_pair, hcard2, Fintype.sum_prod_type] at hcs
    have hT2_eq : ∑ k₁ : ZMod p, ∑ v : ZMod p,
        (∑ d : ZMod p, g₂ k₁ (v + b₂ * d) * g₃ k₁ (v + b₃ * d)) ^ 2 = T₂ := by
      dsimp only [T₂]
      apply Finset.sum_congr rfl
      intro k₁ _
      have hexp : ∀ v : ZMod p,
          (∑ d : ZMod p, g₂ k₁ (v + b₂ * d) * g₃ k₁ (v + b₃ * d)) ^ 2 =
          ∑ k₂ : ZMod p, ∑ d : ZMod p, H₂ k₁ k₂ (v + b₂ * d) * H₃ k₁ k₂ (v + b₃ * d) := by
        intro v
        rw [sq, Finset.sum_mul_sum]
        have hre : ∀ d : ZMod p,
            ∑ d' : ZMod p,
              (g₂ k₁ (v + b₂ * d) * g₃ k₁ (v + b₃ * d)) *
              (g₂ k₁ (v + b₂ * d') * g₃ k₁ (v + b₃ * d')) =
            ∑ k₂ : ZMod p, H₂ k₁ k₂ (v + b₂ * d) * H₃ k₁ k₂ (v + b₃ * d) := by
          intro d
          refine Fintype.sum_equiv (Equiv.subRight d) _ _ (fun d' => ?_)
          change (g₂ k₁ (v + b₂ * d) * g₃ k₁ (v + b₃ * d)) *
              (g₂ k₁ (v + b₂ * d') * g₃ k₁ (v + b₃ * d')) =
            H₂ k₁ (d' - d) (v + b₂ * d) * H₃ k₁ (d' - d) (v + b₃ * d)
          dsimp only [H₂, H₃]
          have e2 : v + b₂ * d + b₂ * (d' - d) = v + b₂ * d' := by ring
          have e3 : v + b₃ * d + b₃ * (d' - d) = v + b₃ * d' := by ring
          rw [e2, e3]; ring
        simp_rw [hre]
        rw [Finset.sum_comm]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k₂ _
      rw [Finset.sum_comm]
      have hsh : ∀ d : ZMod p,
          ∑ v : ZMod p, H₂ k₁ k₂ (v + b₂ * d) * H₃ k₁ k₂ (v + b₃ * d) =
          ∑ w : ZMod p, H₂ k₁ k₂ w * H₃ k₁ k₂ (w + r * d) := by
        intro d
        refine Fintype.sum_equiv (Equiv.addRight (b₂ * d)) _ _ (fun v => ?_)
        change H₂ k₁ k₂ (v + b₂ * d) * H₃ k₁ k₂ (v + b₃ * d) =
          H₂ k₁ k₂ (v + b₂ * d) * H₃ k₁ k₂ (v + b₂ * d + r * d)
        have e3 : v + b₃ * d = v + b₂ * d + r * d := by dsimp only [b₂, b₃, r]; ring
        rw [e3]
      simp_rw [hsh]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    rw [hT2_eq] at hcs
    exact hcs
  set Cube : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
      f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃)
  have hstep3 : T₂ ^ 2 ≤ (p : ℝ) ^ 4 * Cube := by
    have hcs := cs_bounded (ι := ZMod p × ZMod p × ZMod p)
      (fun t => H₂ t.1 t.2.1 t.2.2)
      (fun t => ∑ d : ZMod p, H₃ t.1 t.2.1 (t.2.2 + r * d))
      (fun t => hH₂_bd t.1 t.2.1 t.2.2)
    have hT2_trip : ∑ t : ZMod p × ZMod p × ZMod p,
        H₂ t.1 t.2.1 t.2.2 * (∑ d : ZMod p, H₃ t.1 t.2.1 (t.2.2 + r * d)) = T₂ := by
      simp only [Fintype.sum_prod_type]
      rfl
    have hcard3 : (Fintype.card (ZMod p × ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
      simp [ZMod.card]
      ring
    rw [hT2_trip, hcard3] at hcs
    have hcube_eq : ∑ t : ZMod p × ZMod p × ZMod p,
        (∑ d : ZMod p, H₃ t.1 t.2.1 (t.2.2 + r * d)) ^ 2 = (p : ℝ) * Cube := by
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ k₁ k₂ : ZMod p,
          ∑ w : ZMod p, (∑ d : ZMod p, H₃ k₁ k₂ (w + r * d)) ^ 2 =
          (p : ℝ) * ∑ k₃ : ZMod p, ∑ x : ZMod p, H₃ k₁ k₂ x * H₃ k₁ k₂ (x + r * k₃) := by
        intro k₁ k₂
        have hexp : ∀ w : ZMod p,
            (∑ d : ZMod p, H₃ k₁ k₂ (w + r * d)) ^ 2 =
            ∑ d : ZMod p, ∑ k₃ : ZMod p, H₃ k₁ k₂ (w + r * d) * H₃ k₁ k₂ (w + r * d + r * k₃) := by
          intro w
          rw [sq, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          refine Fintype.sum_equiv (Equiv.subRight d) _ _ (fun d' => ?_)
          change H₃ k₁ k₂ (w + r * d) * H₃ k₁ k₂ (w + r * d') =
            H₃ k₁ k₂ (w + r * d) * H₃ k₁ k₂ (w + r * d + r * (d' - d))
          have e : w + r * d + r * (d' - d) = w + r * d' := by ring
          rw [e]
        simp_rw [hexp]
        rw [Finset.sum_comm]
        have hconst : ∀ d : ZMod p,
            ∑ w : ZMod p, ∑ k₃ : ZMod p, H₃ k₁ k₂ (w + r * d) * H₃ k₁ k₂ (w + r * d + r * k₃) =
            ∑ k₃ : ZMod p, ∑ x : ZMod p, H₃ k₁ k₂ x * H₃ k₁ k₂ (x + r * k₃) := by
          intro d
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k₃ _
          exact Fintype.sum_equiv (Equiv.addRight (r * d)) _ _ (fun _ => rfl)
        simp_rw [hconst]
        simp [ZMod.card]
      simp_rw [hinner, ← Finset.mul_sum]
      congr 1
      let e₁ := Equiv.mulLeft₀ a₃ ha₃_ne
      let e₂ := Equiv.mulLeft₀ b₃ hb₃_ne
      let e₃ := Equiv.mulLeft₀ r hr_ne
      have hre1 : ∑ k₁ : ZMod p, ∑ k₂ : ZMod p, ∑ k₃ : ZMod p, ∑ x : ZMod p,
            H₃ k₁ k₂ x * H₃ k₁ k₂ (x + r * k₃) =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
            f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
            f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
        refine Fintype.sum_equiv e₁ _ _ (fun k₁ => ?_)
        refine Fintype.sum_equiv e₂ _ _ (fun k₂ => ?_)
        refine Fintype.sum_equiv e₃ _ _ (fun k₃ => ?_)
        apply Finset.sum_congr rfl
        intro x _
        simp only [e₁, e₂, e₃, Equiv.mulLeft₀_apply, H₃, g₃]
        have s1 : x + b₃ * k₂ + a₃ * k₁ = x + a₃ * k₁ + b₃ * k₂ := by ring
        have s2 : x + r * k₃ + a₃ * k₁ = x + a₃ * k₁ + r * k₃ := by ring
        have s3 : x + r * k₃ + b₃ * k₂ = x + b₃ * k₂ + r * k₃ := by ring
        have s4 : x + b₃ * k₂ + r * k₃ + a₃ * k₁ = x + a₃ * k₁ + b₃ * k₂ + r * k₃ := by ring
        rw [s1, s2, s3, s4]
        ring
      rw [hre1]
      dsimp only [Cube]
      calc
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
            f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
            f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃)
          = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
            f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
            f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
              apply Finset.sum_congr rfl; intro h₁ _
              apply Finset.sum_congr rfl; intro h₂ _
              exact Finset.sum_comm
        _ = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
            f₃ x * f₃ (x + h₁) * f₃ (x + h₂) * f₃ (x + h₁ + h₂) *
            f₃ (x + h₃) * f₃ (x + h₁ + h₃) * f₃ (x + h₂ + h₃) * f₃ (x + h₁ + h₂ + h₃) := by
              apply Finset.sum_congr rfl; intro h₁ _
              exact Finset.sum_comm
        _ = Cube := Finset.sum_comm
    rw [hcube_eq] at hcs
    calc
      T₂ ^ 2 ≤ (p : ℝ) ^ 3 * ((p : ℝ) * Cube) := hcs
      _ = (p : ℝ) ^ 4 * Cube := by ring
  have hS4 : S ^ 4 ≤ (p : ℝ) ^ 4 * T₂ := by
    have h1 : (S ^ 2) ^ 2 ≤ ((p : ℝ) * T₁) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg S) hstep1 2
    calc
      S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * T₁) ^ 2 := h1
      _ = (p : ℝ) ^ 2 * T₁ ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * T₂) := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
      _ = (p : ℝ) ^ 4 * T₂ := by ring
  have hS8 : S ^ 8 ≤ (p : ℝ) ^ 12 * Cube := by
    have h1 : (S ^ 4) ^ 2 ≤ ((p : ℝ) ^ 4 * T₂) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hS4 2
    calc
      S ^ 8 = (S ^ 4) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 4 * T₂) ^ 2 := h1
      _ = (p : ℝ) ^ 8 * T₂ ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * Cube) := mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = (p : ℝ) ^ 12 * Cube := by ring
  exact hS8

lemma zmod_0123_distinct {p : ℕ} (hp : 3 < p) :
    (0 : ZMod p) ≠ 1 ∧ (0 : ZMod p) ≠ 2 ∧ (0 : ZMod p) ≠ 3 ∧
    (1 : ZMod p) ≠ 2 ∧ (1 : ZMod p) ≠ 3 ∧ (2 : ZMod p) ≠ 3 := by
  have ne_cast : ∀ a b : ℕ, a < p → b < p → a ≠ b → (a : ZMod p) ≠ (b : ZMod p) := by
    intro a b ha hb hab h
    have hm := (ZMod.natCast_eq_natCast_iff' a b p).mp h
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
    exact hab hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ne_cast 0 1 (by omega) (by omega) (by omega)
  · simpa using ne_cast 0 2 (by omega) (by omega) (by omega)
  · simpa using ne_cast 0 3 (by omega) (by omega) (by omega)
  · simpa using ne_cast 1 2 (by omega) (by omega) (by omega)
  · simpa using ne_cast 1 3 (by omega) (by omega) (by omega)
  · simpa using ne_cast 2 3 (by omega) (by omega) (by omega)

lemma four_ap_free_u3_lower
    {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (S : Finset (ZMod p))
    (hfree : ∀ x d : ZMod p, d ≠ 0 → ¬ (x ∈ S ∧ x + d ∈ S ∧ x + 2 * d ∈ S ∧ x + 3 * d ∈ S))
    (hdens : (2 : ℝ) ≤ ((S.card : ℝ) / (p : ℝ)) ^ 3 * (p : ℝ)) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hα_nonneg : 0 ≤ α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    have hle : S.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S
    rw [ZMod.card] at hle
    exact_mod_cast hle
  let ind : ZMod p → ℝ := fun x => if x ∈ S then 1 else 0
  let cα : ZMod p → ℝ := fun _ => α
  have hind_bd : ∀ x, |ind x| ≤ 1 := fun x => by
    dsimp only [ind]; split_ifs <;> norm_num
  have hcα_bd : ∀ x, |cα x| ≤ 1 := fun x => by
    dsimp only [cα]; rw [abs_of_nonneg hα_nonneg]; exact hα_le1
  have hf_eq : ∀ x, ind x = cα x + f x := fun x => by
    dsimp only [ind, cα, f]; ring
  -- Count of 4-APs in S equals S.card
  have hcount : ∑ x : ZMod p, ∑ d : ZMod p,
      ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = (S.card : ℝ) := by
    have hfiber : ∀ x : ZMod p,
        ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) = ind x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · dsimp only [ind]; simp only [add_zero, mul_zero]; split_ifs <;> norm_num
      · intro d _ hd0
        have hnot := hfree x d hd0
        dsimp only [ind]
        by_cases hx0 : x ∈ S
        · by_cases hx1 : x + d ∈ S
          · by_cases hx2 : x + 2 * d ∈ S
            · have hx3 : x + 3 * d ∉ S := fun h3 => hnot ⟨hx0, hx1, hx2, h3⟩
              simp [hx0, hx1, hx2, hx3]
            · simp [hx0, hx1, hx2]
          · simp [hx0, hx1]
        · simp [hx0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hfiber]
    dsimp only [ind]
    simp
  have hconst_count : ∑ x : ZMod p, ∑ d : ZMod p,
      cα x * cα (x + d) * cα (x + 2 * d) * cα (x + 3 * d) = α ^ 4 * (p : ℝ) ^ 2 := by
    dsimp only [cα]
    simp [ZMod.card]
    ring
  -- Telescope 1_S = α + f
  set T₁ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
      ind (x + 1 * d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 0 * d)
  set T₂ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
      cα (x + 0 * d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 1 * d)
  set T₃ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
      cα (x + 0 * d) * cα (x + 1 * d) * ind (x + 3 * d) * f (x + 2 * d)
  set T₄ : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
      cα (x + 0 * d) * cα (x + 1 * d) * cα (x + 2 * d) * f (x + 3 * d)
  have htele : α ^ 4 * (p : ℝ) ^ 2 - (S.card : ℝ) = -(T₁ + T₂ + T₃ + T₄) := by
    rw [← hcount, ← hconst_count]
    dsimp only [T₁, T₂, T₃, T₄]
    have hpt : ∀ x d : ZMod p,
        cα x * cα (x + d) * cα (x + 2 * d) * cα (x + 3 * d) -
          ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d) =
        -(ind (x + 1 * d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 0 * d) +
          cα (x + 0 * d) * ind (x + 2 * d) * ind (x + 3 * d) * f (x + 1 * d) +
          cα (x + 0 * d) * cα (x + 1 * d) * ind (x + 3 * d) * f (x + 2 * d) +
          cα (x + 0 * d) * cα (x + 1 * d) * cα (x + 2 * d) * f (x + 3 * d)) := by
      intro x d
      simp only [zero_mul, add_zero, one_mul]
      rw [hf_eq x, hf_eq (x + d), hf_eq (x + 2 * d), hf_eq (x + 3 * d)]
      ring
    simp_rw [← Finset.sum_sub_distrib, hpt, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hScard_eq : (S.card : ℝ) = α * (p : ℝ) := by
    dsimp only [α]
    rw [div_mul_cancel₀ _ (ne_of_gt hp_pos)]
  have hdiff_ge : α ^ 4 * (p : ℝ) ^ 2 / 2 ≤ |T₁| + |T₂| + |T₃| + |T₄| := by
    have h1 : α * (p : ℝ) ≤ α ^ 4 * (p : ℝ) ^ 2 / 2 := by
      have h2 : (2 : ℝ) * (α * (p : ℝ)) ≤ α ^ 3 * (p : ℝ) * (α * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hdens (mul_nonneg hα_nonneg (le_of_lt hp_pos))
      linarith
    have h2 : -(T₁ + T₂ + T₃ + T₄) ≤ |T₁| + |T₂| + |T₃| + |T₄| := by
      linarith [neg_le_abs T₁, neg_le_abs T₂, neg_le_abs T₃, neg_le_abs T₄]
    linarith
  set M : ℝ := max (max |T₁| |T₂|) (max |T₃| |T₄|)
  have hM_ge : (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ M := by
    have h1 : |T₁| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : |T₂| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : |T₃| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have h4 : |T₄| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := zmod_0123_distinct hp3
  set Cube : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hT1_le : T₁ ^ 8 ≤ (p : ℝ) ^ 12 * Cube :=
    gowers_u3_von_neumann p 1 2 3 0 h01.symm h02.symm h03.symm ind ind ind f hind_bd hind_bd hind_bd
  have hT2_le : T₂ ^ 8 ≤ (p : ℝ) ^ 12 * Cube :=
    gowers_u3_von_neumann p 0 2 3 1 h01 h12.symm h13.symm cα ind ind f hcα_bd hind_bd hind_bd
  have hT3_le : T₃ ^ 8 ≤ (p : ℝ) ^ 12 * Cube :=
    gowers_u3_von_neumann p 0 1 3 2 h02 h12 h23.symm cα cα ind f hcα_bd hcα_bd hind_bd
  have hT4_le : T₄ ^ 8 ≤ (p : ℝ) ^ 12 * Cube :=
    gowers_u3_von_neumann p 0 1 2 3 h03 h13 h23 cα cα cα f hcα_bd hcα_bd hcα_bd
  have hM8_le : M ^ 8 ≤ (p : ℝ) ^ 12 * Cube := by
    have hpow : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
      have : Even (8 : ℕ) := by decide
      exact this.pow_abs x
    have hcases : M = |T₁| ∨ M = |T₂| ∨ M = |T₃| ∨ M = |T₄| := by
      dsimp only [M]
      rcases max_choice (max |T₁| |T₂|) (max |T₃| |T₄|) with h | h <;> rw [h]
      · rcases max_choice |T₁| |T₂| with h' | h' <;> simp [h']
      · rcases max_choice |T₃| |T₄| with h' | h' <;> simp [h']
    rcases hcases with h | h | h | h <;> rw [h, hpow]
    · exact hT1_le
    · exact hT2_le
    · exact hT3_le
    · exact hT4_le
  have hpow_ge : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ M ^ 8 :=
    pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hα_nonneg 4) (by norm_num))) hM_ge 8
  have hcomb : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (p : ℝ) ^ 12 * Cube := by
    have heq : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 = (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) := by
      ring
    linarith
  exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (p : ℝ) ^ 12)

end Aux_44319

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R3.H1 := by
  intro p hp E hno α f hdens
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hfree : ∀ x d : ZMod p, d ≠ 0 →
      ¬ (x ∈ E ∧ x + d ∈ E ∧ x + 2 * d ∈ E ∧ x + 3 * d ∈ E) := by
    intro x d hd ⟨h0, h1, h2, h3⟩
    apply hno
    refine ⟨x, d, hd, fun i hi => ?_⟩
    interval_cases i <;> simpa
  have hE_lt : E.card < p := by
    by_contra! hge
    have hcard_eq : E.card = Fintype.card (ZMod p) := by
      have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at hle ⊢
      omega
    have huniv : E = Finset.univ := Finset.eq_univ_of_card E hcard_eq
    apply hno
    refine ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
    rw [huniv]
    exact Finset.mem_univ _
  have hp3 : 3 < p := by
    by_contra! hle3
    have hE_le : (E.card : ℝ) ≤ (p : ℝ) - 1 := by
      have : E.card + 1 ≤ p := hE_lt
      have h1 : (E.card : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hp_le3 : (p : ℝ) ≤ 3 := by exact_mod_cast hle3
    have hα_le : α ≤ 2 / 3 := by
      dsimp only [α]
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      linarith
    have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
    have hcub : α ^ 3 * (p : ℝ) ≤ (2 / 3 : ℝ) ^ 3 * 3 :=
      mul_le_mul (pow_le_pow_left₀ hα_nn hα_le 3) hp_le3 hp_pos.le (by norm_num)
    norm_num at hcub
    linarith
  exact Aux_44319.four_ap_free_u3_lower hp3 E hfree hdens
