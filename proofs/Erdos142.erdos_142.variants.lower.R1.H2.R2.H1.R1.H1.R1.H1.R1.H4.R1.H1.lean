import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

namespace OMAGraphFourier
open Real Finset
open scoped BigOperators

private lemma phase_eq {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    Complex.exp (2 * π * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) = (ZMod.stdAddChar j : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

private lemma orth {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    ∑ x : ZMod p, (ZMod.stdAddChar (x * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p)
  simpa [ZMod.card] using h

private lemma normsq_expand {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) (r s : ZMod p) :
    ((‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : ZMod p, ∑ h' : ZMod p,
        (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun h' _ => ?_))
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma parseval {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p,
      ‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2 = (p : ℝ) ^ 3 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, normsq_expand]
  have step : ∀ r : ZMod p, ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
      (ZMod.stdAddChar (r * (h - h')) : ℂ) * (ZMod.stdAddChar (s * (ξ h - ξ h')) : ℂ) =
      ∑ h : ZMod p, ∑ h' : ZMod p, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (p : ℂ) else 0) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h' _ => ?_)
    rw [← Finset.mul_sum, orth]
  simp_rw [step]
  rw [Finset.sum_comm]
  have step2 : ∀ h : ZMod p, ∑ r : ZMod p, ∑ h' : ZMod p, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (p : ℂ) else 0) = (p : ℂ) * (p : ℂ) := by
    intro h
    rw [Finset.sum_comm]
    have hin : ∀ h' : ZMod p, ∑ r : ZMod p, (ZMod.stdAddChar (r * (h - h')) : ℂ) *
        (if ξ h - ξ h' = 0 then (p : ℂ) else 0) =
        (if h - h' = 0 then (p : ℂ) else 0) * (if ξ h - ξ h' = 0 then (p : ℂ) else 0) := by
      intro h'
      rw [← Finset.sum_mul, orth]
    simp_rw [hin]
    rw [Finset.sum_eq_single h]
    · simp
    · intro h' _ hne
      have hd : h - h' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      simp [hd]
    · intro hh; exact absurd (Finset.mem_univ h) hh
  simp_rw [step2]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  push_cast
  simp only [nsmul_eq_mul]
  ring

private lemma fourth_moment {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p,
      ‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 4 =
    (p : ℝ) ^ 2 *
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  classical
  apply Complex.ofReal_injective
  have hpow4 : ∀ r s : ZMod p,
      ((‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 4 : ℝ) : ℂ) =
      ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
        (ZMod.stdAddChar (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) : ℂ) *
        (ZMod.stdAddChar (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) : ℂ) := by
    intro r s
    have h4 : (‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 4 : ℝ) =
        (‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2) *
        (‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2) := by ring
    rw [h4, Complex.ofReal_mul, normsq_expand]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h₃ _ => ?_
    refine Finset.sum_congr rfl fun h₄ _ => ?_
    calc ((ZMod.stdAddChar (r * (h₁ - h₃)) : ℂ) * (ZMod.stdAddChar (s * (ξ h₁ - ξ h₃)) : ℂ)) *
          ((ZMod.stdAddChar (r * (h₂ - h₄)) : ℂ) * (ZMod.stdAddChar (s * (ξ h₂ - ξ h₄)) : ℂ))
        = ((ZMod.stdAddChar (r * (h₁ - h₃)) : ℂ) * (ZMod.stdAddChar (r * (h₂ - h₄)) : ℂ)) *
          ((ZMod.stdAddChar (s * (ξ h₁ - ξ h₃)) : ℂ) * (ZMod.stdAddChar (s * (ξ h₂ - ξ h₄)) : ℂ)) := by ring
      _ = (ZMod.stdAddChar (r * (h₁ - h₃) + r * (h₂ - h₄)) : ℂ) *
          (ZMod.stdAddChar (s * (ξ h₁ - ξ h₃) + s * (ξ h₂ - ξ h₄)) : ℂ) := by
            rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      _ = _ := by congr 2 <;> ring
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, hpow4]
  have step_s : ∀ r : ZMod p, ∑ s : ZMod p, ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
      (ZMod.stdAddChar (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) : ℂ) *
      (ZMod.stdAddChar (s * (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2)) : ℂ) =
      ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
        (ZMod.stdAddChar (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) : ℂ) *
        (if ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2 = 0 then (p : ℂ) else 0) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, orth]
  simp_rw [step_s]
  rw [Finset.sum_comm]
  have step_r : ∀ q : ZMod p × ZMod p × ZMod p × ZMod p,
      ∑ r : ZMod p, (ZMod.stdAddChar (r * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) : ℂ) *
        (if ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2 = 0 then (p : ℂ) else 0) =
      if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2
        then (p : ℂ) ^ 2 else 0 := by
    intro q
    rw [← Finset.sum_mul, orth]
    have he1 : (q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0) ↔ (q.1 + q.2.1 = q.2.2.1 + q.2.2.2) := by
      constructor <;> intro h <;> linear_combination h
    have he2 : (ξ q.1 + ξ q.2.1 - ξ q.2.2.1 - ξ q.2.2.2 = 0) ↔ (ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2) := by
      constructor <;> intro h <;> linear_combination h
    by_cases h1 : q.1 + q.2.1 = q.2.2.1 + q.2.2.2 <;> by_cases h2 : ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2
    · simp [he1.mpr h1, he2.mpr h2, h1, h2, sq]
    · simp [he1.mpr h1, mt he2.mp h2, h1, h2]
    · simp [mt he1.mp h1, h1, h2]
    · simp [mt he1.mp h1, h1, h2]
  simp_rw [step_r]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p),
      ∃ r₀ s₀ : ZMod p, s₀ ≠ 0 ∧
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) - (p : ℝ) ^ 2 ≤
          (p : ℝ) * ‖∑ h : ZMod p,
            Complex.exp (2 * Real.pi * Complex.I * (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  classical
  intro p hp ξ
  simp_rw [phase_eq]
  let S : ZMod p → ZMod p → ℝ := fun r s =>
    ‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2
  have hS0 : ∀ r : ZMod p, S r 0 = if r = 0 then (p : ℝ) ^ 2 else 0 := by
    intro r
    dsimp only [S]
    have hsum : ∑ h : ZMod p, (ZMod.stdAddChar (r * h + 0 * ξ h) : ℂ) =
        if r = 0 then (p : ℂ) else 0 := by
      have h1 : ∀ h : ZMod p, r * h + 0 * ξ h = h * r := fun h => by ring
      simp_rw [h1]
      exact orth r
    rw [hsum]
    split_ifs <;> simp
  have hslice0 : ∑ r : ZMod p, (S r 0) ^ 2 = (p : ℝ) ^ 4 := by
    simp_rw [hS0]
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · simp; ring
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ 0) h
  let T : Finset (ZMod p × ZMod p) := Finset.univ.filter (fun rs => rs.2 ≠ 0)
  have hTne : T.Nonempty := by
    refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero⟩⟩
  obtain ⟨⟨r₀, s₀⟩, hmem, hmax⟩ := Finset.exists_max_image T (fun rs => S rs.1 rs.2) hTne
  have hs₀ : s₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
  refine ⟨r₀, s₀, hs₀, ?_⟩
  have h4 : ∑ r : ZMod p, ∑ s : ZMod p, (S r s) ^ 2 =
      (p : ℝ) ^ 2 *
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
            ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
    have hsq : ∀ r s : ZMod p, (S r s) ^ 2 = ‖∑ h : ZMod p, (ZMod.stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 4 := by
      intro r s; dsimp only [S]; ring
    simp_rw [hsq]
    exact fourth_moment ξ
  have hsplit4 : ∑ r : ZMod p, ∑ s : ZMod p, (S r s) ^ 2 =
      (∑ r : ZMod p, (S r 0) ^ 2) + ∑ rs ∈ T, (S rs.1 rs.2) ^ 2 := by
    have hprod : ∑ r : ZMod p, ∑ s : ZMod p, (S r s) ^ 2 =
        ∑ rs : ZMod p × ZMod p, (S rs.1 rs.2) ^ 2 :=
      (Fintype.sum_prod_type (fun rs : ZMod p × ZMod p => (S rs.1 rs.2) ^ 2)).symm
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun rs : ZMod p × ZMod p => rs.2 = 0)]
    have h0eq : ∑ rs ∈ Finset.univ.filter (fun rs : ZMod p × ZMod p => rs.2 = 0), (S rs.1 rs.2) ^ 2 =
        ∑ r : ZMod p, (S r 0) ^ 2 := by
      refine Finset.sum_bij (fun rs _ => rs.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a ha b hb h1
        have ha0 := (Finset.mem_filter.mp ha).2
        have hb0 := (Finset.mem_filter.mp hb).2
        exact Prod.ext h1 (ha0.trans hb0.symm)
      · intro r _
        exact ⟨(r, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      · intro rs hrs
        rw [(Finset.mem_filter.mp hrs).2]
    rw [h0eq]
  have hT2_le : ∑ rs ∈ T, S rs.1 rs.2 ≤ (p : ℝ) ^ 3 := by
    calc ∑ rs ∈ T, S rs.1 rs.2
        ≤ ∑ rs : ZMod p × ZMod p, S rs.1 rs.2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun rs => sq_nonneg _)
      _ = ∑ r : ZMod p, ∑ s : ZMod p, S r s := Fintype.sum_prod_type _
      _ = (p : ℝ) ^ 3 := parseval ξ
  have hT4_le : ∑ rs ∈ T, (S rs.1 rs.2) ^ 2 ≤ S r₀ s₀ * (p : ℝ) ^ 3 := by
    calc ∑ rs ∈ T, (S rs.1 rs.2) ^ 2
        = ∑ rs ∈ T, S rs.1 rs.2 * S rs.1 rs.2 := by simp [sq]
      _ ≤ ∑ rs ∈ T, S r₀ s₀ * S rs.1 rs.2 :=
          Finset.sum_le_sum fun rs hrs => mul_le_mul_of_nonneg_right (hmax rs hrs) (sq_nonneg _)
      _ = S r₀ s₀ * ∑ rs ∈ T, S rs.1 rs.2 := (Finset.mul_sum _ _ _).symm
      _ ≤ S r₀ s₀ * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hT2_le (sq_nonneg _)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
  have hmain : (p : ℝ) ^ 2 *
      (((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) - (p : ℝ) ^ 2) ≤
      (p : ℝ) ^ 2 * ((p : ℝ) * S r₀ s₀) := by
    nlinarith [h4, hsplit4, hslice0, hT4_le]
  exact le_of_mul_le_mul_left hmain hp2_pos
end OMAGraphFourier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R1_H1_R1_H4_R1.H1 :=
  OMAGraphFourier.main
