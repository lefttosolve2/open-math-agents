import OMAStatements.S_mo_49624
import Mathlib

namespace OMA.MO49624P

open scoped Matrix
open OMA.S_mo_49624

lemma comb_herm {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian)
    (w : Fin k → ℝ) : (combination A w).IsHermitian := by
  unfold combination Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_smul, (hA i).eq]
  congr 1
  simp

lemma star_comb {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian)
    (w : Fin k → ℝ) : star (combination A w) = combination A w := by
  rw [Matrix.star_eq_conjTranspose]
  exact (comb_herm A hA w).eq

theorem part1 (n k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (hA : ∀ i, (A i).IsHermitian) :
    ((∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧ combination A w ∈ Matrix.unitaryGroup (Fin n) ℂ) ↔
      ∃ (w : Fin k → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ 0 < t ∧
        combination A w * combination A w = (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  constructor
  · rintro ⟨w, hw, hu⟩
    refine ⟨w, 1, hw, one_pos, ?_⟩
    rw [Matrix.mem_unitaryGroup_iff, star_comb A hA w] at hu
    rw [hu]
    simp
  · rintro ⟨w, t, hw, ht, hC⟩
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    refine ⟨fun i => w i / Real.sqrt t, fun i => div_pos (hw i) hs0, ?_⟩
    have hlin : combination A (fun i => w i / Real.sqrt t) =
        (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • combination A w := by
      unfold combination
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul]
      congr 1
      push_cast
      ring
    rw [Matrix.mem_unitaryGroup_iff, star_comb A hA, hlin, smul_mul_smul_comm, hC, smul_smul]
    have hsC : ((Real.sqrt t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
    have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    have htC : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, hst]
    have e : (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1 := by
      rw [← htC]
      push_cast
      field_simp
    rw [e, one_smul]

lemma energy_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ energy A x := by
  unfold energy
  positivity

lemma energy_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    energy A (c • x) = ‖c‖ ^ 2 * energy A x := by
  unfold energy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma energy_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    energy A x = 0 ↔ A *ᵥ x = 0 := by
  unfold energy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  constructor
  · intro h
    funext i
    have := h i (Finset.mem_univ i)
    simpa using this
  · intro h i _
    rw [h]
    simp

lemma energy_continuous {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Continuous (energy A) := by
  unfold energy
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)).norm.pow 2

theorem part2 (n p q : ℕ) (P : Matrix (Fin p) (Fin n) ℂ) (N : Matrix (Fin q) (Fin n) ℂ) :
    (∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x - energy N x) ↔
      (∀ x : Fin n → ℂ, P *ᵥ x = 0 → x = 0) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, energy N x ≤ ρ * energy P x := by
  constructor
  · intro h
    have hker : ∀ x : Fin n → ℂ, P *ᵥ x = 0 → x = 0 := by
      intro x hx
      by_contra hne
      have h1 := h x hne
      have h2 := (energy_zero_iff P x).mpr hx
      have h3 := energy_nonneg N x
      linarith
    refine ⟨hker, ?_⟩
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, le_refl 0, by norm_num, fun x => ?_⟩
      have hx : x = 0 := Subsingleton.elim x 0
      rw [hx, (energy_zero_iff N 0).mpr (Matrix.mulVec_zero N)]
      simp
    · have hS : IsCompact (Metric.sphere (0 : Fin n → ℂ) 1) := isCompact_sphere 0 1
      have hsne : ∀ x ∈ Metric.sphere (0 : Fin n → ℂ) 1, x ≠ 0 := by
        intro x hx h0
        rw [h0] at hx
        simp at hx
      have hne : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty := by
        refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, ?_⟩
        simp only [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
      have hPpos : ∀ x ∈ Metric.sphere (0 : Fin n → ℂ) 1, 0 < energy P x := by
        intro x hx
        have := h x (hsne x hx)
        linarith [energy_nonneg N x]
      have hcont : ContinuousOn (fun x => energy N x / energy P x)
          (Metric.sphere (0 : Fin n → ℂ) 1) :=
        (energy_continuous N).continuousOn.div (energy_continuous P).continuousOn
          (fun x hx => (hPpos x hx).ne')
      obtain ⟨x0, hx0, hmax⟩ := hS.exists_isMaxOn hne hcont
      have hρ0 : energy N x0 / energy P x0 < 1 := by
        rw [div_lt_one (hPpos x0 hx0)]
        linarith [h x0 (hsne x0 hx0)]
      refine ⟨max (energy N x0 / energy P x0) 0, le_max_right _ _, max_lt hρ0 one_pos,
        fun x => ?_⟩
      by_cases hx : x = 0
      · rw [hx, (energy_zero_iff N 0).mpr (Matrix.mulVec_zero N),
          (energy_zero_iff P 0).mpr (Matrix.mulVec_zero P)]
        simp
      · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
        obtain ⟨u, hu_def⟩ : ∃ u : Fin n → ℂ, u = ((‖x‖⁻¹ : ℝ) : ℂ) • x := ⟨_, rfl⟩
        have hu : u ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
          rw [hu_def]
          simp only [Metric.mem_sphere, dist_zero_right]
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
            inv_mul_cancel₀ hr.ne']
        have hxu : ((‖x‖ : ℝ) : ℂ) • u = x := by
          rw [hu_def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one,
            one_smul]
        have hN : energy N x = ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 * energy N u := by
          rw [← energy_smul, hxu]
        have hP : energy P x = ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 * energy P u := by
          rw [← energy_smul, hxu]
        have hm := (isMaxOn_iff.mp hmax) _ hu
        have hPu := hPpos _ hu
        rw [div_le_iff₀ hPu] at hm
        have hr2 : 0 ≤ ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 := by positivity
        have h1 : energy N x0 / energy P x0 * energy P u ≤
            max (energy N x0 / energy P x0) 0 * energy P u :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hPu.le
        rw [hN, hP]
        nlinarith [mul_le_mul_of_nonneg_left (hm.trans h1) hr2]
  · rintro ⟨hker, ρ, hρ0, hρ1, hρ⟩ x hx
    have hPx : P *ᵥ x ≠ 0 := fun h => hx (hker x h)
    have hpos : 0 < energy P x := by
      rcases (energy_nonneg P x).lt_or_eq with h | h
      · exact h
      · exact absurd ((energy_zero_iff P x).mp h.symm) hPx
    have := hρ x
    nlinarith

theorem solved :
    (∀ (n k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, (A i).IsHermitian) →
      ((∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧ combination A w ∈ Matrix.unitaryGroup (Fin n) ℂ) ↔
        ∃ (w : Fin k → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ 0 < t ∧
          combination A w * combination A w = (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) ∧
    (∀ (n p q : ℕ) (P : Matrix (Fin p) (Fin n) ℂ) (N : Matrix (Fin q) (Fin n) ℂ),
      (∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x - energy N x) ↔
      (∀ x : Fin n → ℂ, P *ᵥ x = 0 → x = 0) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, energy N x ≤ ρ * energy P x) :=
  ⟨fun n k A hA => part1 n k A hA, fun n p q P N => part2 n p q P N⟩

end OMA.MO49624P

theorem OMA.solution : type_of% @OMA.S_mo_49624.main := OMA.MO49624P.solved
