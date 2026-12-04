import OMAStatements.S_mo_291959
import Mathlib

namespace OMA.MO291959

open OMA.S_mo_291959 Matrix

lemma rho_le {γ r p q : ℝ} (hγ : 0 < γ) (h : |r| ≤ p + q) (hp0 : 0 ≤ p) (hpγ : p ≤ γ)
    (hq : 0 ≤ q) : rho γ r ≤ p ^ 2 / (2 * γ) + q := by
  unfold rho
  have hr2 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  split_ifs with hlt
  · rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity), hr2]
    by_cases hrp : |r| ≤ p
    · nlinarith [abs_nonneg r]
    · push Not at hrp
      nlinarith [abs_nonneg r]
  · push Not at hlt
    rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (p - γ)]

lemma rho_eq {γ r : ℝ} (hγ : 0 < γ) :
    rho γ r = (min |r| γ) ^ 2 / (2 * γ) + max (|r| - γ) 0 := by
  unfold rho
  split_ifs with hlt
  · rw [min_eq_left hlt.le, max_eq_right (by linarith), sq_abs]
    ring
  · push Not at hlt
    rw [min_eq_right hlt, max_eq_left (by linarith)]
    field_simp
    ring

lemma qObj_eq {m : ℕ} (γ : ℝ) (hγ : 0 < γ) (p q : Fin m → ℝ) :
    qObj γ p q = ∑ i, (p i ^ 2 / (2 * γ) + q i) - m * (γ / 2) := by
  unfold qObj
  rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ∀ i, 1 / (2 * γ) * p i ^ 2 = p i ^ 2 / (2 * γ) := fun i => by ring
  simp only [this]
  ring

/-- lower bound for feasible points -/
lemma low {m : ℕ} {γ : ℝ} (hγ : 0 < γ) {r p q : Fin m → ℝ} (h : feas γ r p q) :
    ∑ i, rho γ (r i) - m * (γ / 2) ≤ qObj γ p q := by
  rw [qObj_eq γ hγ]
  have : ∑ i, rho γ (r i) ≤ ∑ i, (p i ^ 2 / (2 * γ) + q i) := by
    apply Finset.sum_le_sum
    intro i _
    apply rho_le hγ _ (h.2.1 i).1 (h.2.1 i).2 (h.2.2 i)
    rw [abs_le]
    constructor <;> linarith [(h.1 i).1, (h.1 i).2]
  linarith

/-- witness achieving the bound -/
lemma wit {m : ℕ} {γ : ℝ} (hγ : 0 < γ) (r : Fin m → ℝ) :
    ∃ p q, feas γ r p q ∧ qObj γ p q = ∑ i, rho γ (r i) - m * (γ / 2) := by
  refine ⟨fun i => min |r i| γ, fun i => max (|r i| - γ) 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hs : min |r i| γ + max (|r i| - γ) 0 = |r i| := by
      rcases le_total |r i| γ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    constructor
    · linarith [neg_abs_le (r i)]
    · linarith [le_abs_self (r i)]
  · intro i
    exact ⟨le_min (abs_nonneg _) hγ.le, min_le_right _ _⟩
  · intro i
    exact le_max_right _ _
  · rw [qObj_eq γ hγ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [rho_eq hγ]

lemma l1_le {n : ℕ} {xp xm : Fin n → ℝ} (hp : ∀ j, 0 ≤ xp j) (hm : ∀ j, 0 ≤ xm j) :
    ∑ j, |(xp - xm) j| ≤ ∑ j, (xp j + xm j) := by
  apply Finset.sum_le_sum
  intro j _
  simp only [Pi.sub_apply]
  rw [abs_le]
  constructor <;> linarith [hp j, hm j]

end OMA.MO291959

open OMA.MO291959 OMA.S_mo_291959 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_291959.main := by
  intro m n A b γ α hγ hα
  constructor
  · intro x
    constructor
    · intro hmin
      obtain ⟨p, q, hf, heq⟩ := wit hγ (b - A *ᵥ x)
      refine ⟨p, q, hf, fun x' p' q' hf' => ?_⟩
      have h1 := low hγ hf'
      have h2 := hmin x'
      simp only [huberObj, zero_mul, add_zero] at h2
      linarith
    · rintro ⟨p, q, hf, hopt⟩ y
      obtain ⟨p', q', hf', heq'⟩ := wit hγ (b - A *ᵥ y)
      have h1 := low hγ hf
      have h2 := hopt y p' q' hf'
      simp only [huberObj, zero_mul, add_zero]
      linarith
  · intro x
    constructor
    · intro hmin
      obtain ⟨p, q, hf, heq⟩ := wit hγ (b - A *ᵥ x)
      refine ⟨fun j => max (x j) 0, fun j => max (-x j) 0, p, q, ?_, ?_,
        fun j => le_max_right _ _, fun j => le_max_right _ _, ?_⟩
      · funext j
        simp only [Pi.sub_apply]
        rw [max_zero_sub_max_neg_zero_eq_self]
      · rw [← Matrix.mulVec_sub]
        have : (fun j => max (x j) 0) - (fun j => max (-x j) 0) = x := by
          funext j
          simp only [Pi.sub_apply]
          rw [max_zero_sub_max_neg_zero_eq_self]
        rw [this]
        exact hf
      · intro xp' xm' p' q' hf' hp' hm'
        rw [← Matrix.mulVec_sub] at hf'
        have h1 := low hγ hf'
        have h2 := hmin (xp' - xm')
        have h3 := l1_le hp' hm'
        have h4 : ∑ j, (max (x j) 0 + max (-x j) 0) = ∑ j, |x j| := by
          apply Finset.sum_congr rfl
          intro j _
          rcases le_total (x j) 0 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
        simp only [huberObj] at h2
        rw [h4, heq]
        nlinarith [mul_le_mul_of_nonneg_left h3 hα]
    · rintro ⟨xp, xm, p, q, hx, hf, hp, hm, hopt⟩ y
      rw [← Matrix.mulVec_sub, ← hx] at hf
      obtain ⟨p', q', hf', heq'⟩ := wit hγ (b - A *ᵥ y)
      have hfy : feas γ (b - (A *ᵥ (fun j => max (y j) 0) - A *ᵥ (fun j => max (-y j) 0))) p' q' := by
        rw [← Matrix.mulVec_sub]
        have : (fun j => max (y j) 0) - (fun j => max (-y j) 0) = y := by
          funext j
          simp only [Pi.sub_apply]
          rw [max_zero_sub_max_neg_zero_eq_self]
        rw [this]
        exact hf'
      have h2 := hopt _ _ p' q' hfy (fun j => le_max_right _ _) (fun j => le_max_right _ _)
      have h1 := low hγ hf
      have h3 := l1_le hp hm
      rw [← hx] at h3
      have h4 : ∑ j, (max (y j) 0 + max (-y j) 0) = ∑ j, |y j| := by
        apply Finset.sum_congr rfl
        intro j _
        rcases le_total (y j) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      rw [h4, heq'] at h2
      simp only [huberObj]
      nlinarith [mul_le_mul_of_nonneg_left h3 hα]
