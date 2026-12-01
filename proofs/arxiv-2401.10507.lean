import OMAStatements.S_arxiv_2401_10507
import Mathlib

open OMA.S_arxiv_2401_10507

namespace OMA.P_arxiv_2401_10507

variable {n : ℕ}

lemma D_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < 4 + ‖x‖ ^ 2 := by positivity

lemma norm_smul_sq (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma sphere (x : EuclideanSpace ℝ (Fin n)) : (P n x).1 ^ 2 + ‖(P n x).2‖ ^ 2 = 1 := by
  have hD := D_pos x
  simp only [P]
  rw [norm_smul_sq]
  field_simp
  ring

lemma convex (x : EuclideanSpace ℝ (Fin n)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ P n x = (s * 1 + (1 - s) * (-1), s • x + (1 - s) • 0) := by
  have hD := D_pos x
  refine ⟨4 / (4 + ‖x‖ ^ 2), by positivity, ?_, ?_⟩
  · rw [div_le_one hD]; nlinarith [sq_nonneg ‖x‖]
  · simp only [P, smul_zero, add_zero, Prod.mk.injEq, and_true]
    field_simp
    ring

lemma ne_south (x : EuclideanSpace ℝ (Fin n)) : P n x ≠ (-1, 0) := by
  have hD := D_pos x
  intro h
  have h1 := congrArg Prod.fst h
  simp only [P] at h1
  rw [div_eq_iff hD.ne'] at h1
  linarith

lemma unique (x : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (h : (s * 1 + (1 - s) * (-1)) ^ 2 + ‖s • x + (1 - s) • (0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 1)
    (hne : ((s * 1 + (1 - s) * (-1), s • x + (1 - s) • 0) : ℝ × EuclideanSpace ℝ (Fin n)) ≠ (-1, 0)) :
    ((s * 1 + (1 - s) * (-1), s • x + (1 - s) • 0) : ℝ × EuclideanSpace ℝ (Fin n)) = P n x := by
  have hD := D_pos x
  simp only [smul_zero, add_zero] at h hne ⊢
  rw [norm_smul_sq] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hne
    simp
  have key : s * (4 + ‖x‖ ^ 2) = 4 := by
    have : s * (s * (4 + ‖x‖ ^ 2) - 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hs0
    · linarith
  have hs : s = 4 / (4 + ‖x‖ ^ 2) := by
    rw [eq_div_iff hD.ne']; exact key
  simp only [P, Prod.mk.injEq]
  refine ⟨?_, by rw [hs]⟩
  rw [hs]; field_simp; ring

lemma sigma_P (x : EuclideanSpace ℝ (Fin n)) : sigma n (P n x) = x := by
  have hD := D_pos x
  simp only [sigma, P, smul_smul]
  have : 2 / (1 + (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2)) * (4 / (4 + ‖x‖ ^ 2)) = 1 := by
    field_simp
    ring
  rw [this, one_smul]

lemma first_gt (y : ℝ × EuclideanSpace ℝ (Fin n)) (hy : y.1 ^ 2 + ‖y.2‖ ^ 2 = 1)
    (hne : y ≠ (-1, 0)) : 0 < 1 + y.1 := by
  rcases lt_or_ge 0 (1 + y.1) with h | h
  · exact h
  · exfalso
    have h1 : -1 ≤ y.1 := by nlinarith [sq_nonneg ‖y.2‖, sq_nonneg (y.1 + 1)]
    have h2 : y.1 = -1 := by linarith
    have h3 : ‖y.2‖ ^ 2 = 0 := by rw [h2] at hy; linarith
    have h4 : y.2 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
      exact norm_eq_zero.mp this
    exact hne (Prod.ext h2 h4)

lemma P_sigma (y : ℝ × EuclideanSpace ℝ (Fin n)) (hy : y.1 ^ 2 + ‖y.2‖ ^ 2 = 1)
    (hne : y ≠ (-1, 0)) :
    (∃ s : ℝ, ((1 : ℝ), sigma n y) = (s * y.1 + (1 - s) * (-1), s • y.2 + (1 - s) • 0)) ∧
    P n (sigma n y) = y := by
  have hp := first_gt y hy hne
  have hv : ‖y.2‖ ^ 2 = 1 - y.1 ^ 2 := by linarith
  refine ⟨⟨2 / (1 + y.1), ?_⟩, ?_⟩
  · simp only [sigma, smul_zero, add_zero, Prod.mk.injEq, and_true]
    field_simp
    ring
  · have hn : ‖sigma n y‖ ^ 2 = 4 * (1 - y.1) / (1 + y.1) := by
      simp only [sigma]
      rw [norm_smul_sq, hv]
      field_simp
      ring
    obtain ⟨a, v⟩ := y
    simp only at hp hv hn ⊢
    simp only [P, hn, Prod.mk.injEq]
    constructor
    · field_simp
      ring
    · simp only [sigma, smul_smul]
      have : 4 / (4 + 4 * (1 - a) / (1 + a)) * (2 / (1 + a)) = 1 := by
        field_simp
        ring
      rw [this, one_smul]

lemma cap (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : -1 < t) (_ht1 : t ≤ 1) :
    (P n x).1 ≤ t ↔ 4 * (1 - t) / (1 + t) ≤ ‖x‖ ^ 2 := by
  have hD := D_pos x
  have ht' : 0 < 1 + t := by linarith
  simp only [P]
  rw [div_le_iff₀ hD, div_le_iff₀ ht']
  constructor <;> intro h <;> nlinarith

end OMA.P_arxiv_2401_10507

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507.main := by
  intro n
  refine ⟨fun x => ⟨OMA.P_arxiv_2401_10507.sphere x, OMA.P_arxiv_2401_10507.convex x,
    OMA.P_arxiv_2401_10507.ne_south x, OMA.P_arxiv_2401_10507.unique x,
    OMA.P_arxiv_2401_10507.sigma_P x⟩,
    fun y hy hne => OMA.P_arxiv_2401_10507.P_sigma y hy hne,
    fun x t ht ht1 => OMA.P_arxiv_2401_10507.cap x t ht ht1⟩
