import OMAReductions.R_oeis_a338423_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-!
Each distinct clipped trace contributes one more edge than its number of
proper cut parameters. The trace separation and closedness lemmas in
`A338423.PriorTopology` are adapted from @kent234535's accepted proof
of oeis-a338423.R1.H1, from the reduction by @nixhound.
-/

namespace A338423.PriorTopology

open OMA.S_oeis_a338423

private def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma norm_source (j : Fin 4) : ‖source j‖ = 1 := by
  fin_cases j <;> simp [source]

private lemma source_ne_zero (j : Fin 4) : source j ≠ 0 := by
  fin_cases j <;> simp [source]

private lemma source_inj : Function.Injective source := by
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals (try rfl)
  all_goals norm_num [source, Complex.ext_iff] at h

private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_direction {n : ℕ} (j : Fin 4) (k : Fin n) : ‖direction j k‖ = 1 := by
  simp only [direction, norm_mul, norm_source, norm_exp_I_ofReal, one_mul]

private lemma direction_ne_zero {n : ℕ} (j : Fin 4) (k : Fin n) : direction j k ≠ 0 := by
  intro h
  have := norm_direction j k
  rw [h, norm_zero] at this
  norm_num at this

private lemma dir_re_sq_add_im_sq {n : ℕ} (j : Fin 4) (k : Fin n) :
    (direction j k).re ^ 2 + (direction j k).im ^ 2 = 1 := by
  have h := congrArg (fun x : ℝ => x ^ 2) (norm_direction j k)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  linarith [sq (direction j k).re, sq (direction j k).im]

private lemma direction_inj {n : ℕ} (hn : 0 < n) (j : Fin 4) :
    Function.Injective (@direction n j) := by
  intro k₁ k₂ h
  simp only [direction] at h
  have hexp := mul_left_cancel₀ (source_ne_zero j) h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, add_zero, zero_add, Complex.add_im, Complex.intCast_im,
    Complex.mul_re, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
  have him' : 2 * Real.pi * (k₁.val : ℝ) / (n : ℝ) =
      2 * Real.pi * (k₂.val : ℝ) / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using him
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : (k₁.val : ℝ) / (n : ℝ) = (k₂.val : ℝ) / (n : ℝ) + (m : ℝ) := by
    have := congrArg (fun x : ℝ => x / (2 * Real.pi)) him'
    field_simp [h2pi.ne'] at this ⊢
    linarith
  have hk1 : (0 : ℝ) ≤ (k₁.val : ℝ) / (n : ℝ) ∧ (k₁.val : ℝ) / (n : ℝ) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast k₁.isLt
  have hk2 : (0 : ℝ) ≤ (k₂.val : ℝ) / (n : ℝ) ∧ (k₂.val : ℝ) / (n : ℝ) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast k₂.isLt
  have hm0 : m = 0 := by
    have hlt1 : (-1 : ℝ) < (m : ℝ) := by linarith
    have hlt2 : (m : ℝ) < 1 := by linarith
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast hlt1
    have hm2 : m < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  subst hm0
  simp only [Int.cast_zero, add_zero] at hdiv
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkeq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
    field_simp [hn0] at hdiv
    exact hdiv
  exact Fin.ext (by exact_mod_cast hkeq)

private lemma source_div_cases {i j : Fin 4} (hij : i ≠ j) :
    source i / source j = -1 ∨ source i / source j = Complex.I ∨
      source i / source j = -Complex.I := by
  fin_cases i <;> fin_cases j
  all_goals (try exact absurd rfl hij)
  all_goals norm_num [source, Complex.ext_iff, div_eq_mul_inv]

private lemma exists_source_ratio (j : Fin 4) {w : ℂ}
    (hw : w = -1 ∨ w = Complex.I ∨ w = -Complex.I) :
    ∃ i : Fin 4, i ≠ j ∧ source i / source j = w := by
  fin_cases j <;> rcases hw with rfl | rfl | rfl
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨3, by decide, by norm_num [source, Complex.ext_iff]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨1, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨0, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩
  · exact ⟨2, by decide, by norm_num [source, Complex.ext_iff, div_eq_mul_inv]⟩

private lemma exp_I_three_pi_div_four :
    Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) =
      (Complex.I - 1) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  have h3 : (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 := by ring
  rw [h3, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> (simp [div_eq_mul_inv]; try ring)

private lemma exp_I_five_pi_div_four :
    Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) =
      (-Complex.I - 1) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  have h5 : (5 * Real.pi / 4 : ℝ) = Real.pi / 4 + Real.pi := by ring
  rw [h5, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> (simp [div_eq_mul_inv]; try ring)

private lemma exp_eq_alpha_iff {n : ℕ} (hn : 0 < n) (k : Fin n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi) :
    Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (α : ℂ)) ↔
      2 * Real.pi * (k.val : ℝ) / (n : ℝ) = α := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, add_zero, zero_add, Complex.add_im, Complex.intCast_im,
      Complex.mul_re, Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
    have him' : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = α + (m : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using him
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hlo : (0 : ℝ) ≤ 2 * Real.pi * (k.val : ℝ) / (n : ℝ) := by positivity
    have hhi : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
      rw [mul_div_assoc]
      have hkn : (k.val : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one (by exact_mod_cast hn)]
        exact_mod_cast k.isLt
      nlinarith
    have hm0 : m = 0 := by
      have h1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have h2 : (m : ℝ) < 1 := by nlinarith
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast h1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hm0
    simpa using him'
  · intro h
    rw [h]

private def hitsTarget {n : ℕ} (_j : Fin 4) (k : Fin n) : Prop :=
  2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n

private instance {n : ℕ} (j : Fin 4) (k : Fin n) : Decidable (hitsTarget j k) :=
  inferInstanceAs (Decidable (2 * k.val = n ∨ 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n))

private lemma hit_iff {n : ℕ} (hn : 0 < n) (j i : Fin 4) (hij : i ≠ j)
    (k : Fin n) (u : ℝ) (hu : 0 < u) :
    source j + (u : ℂ) * direction j k = source i ↔
      ((source i / source j = -1 ∧ u = 2 ∧ 2 * k.val = n) ∨
       (source i / source j = Complex.I ∧ u = Real.sqrt 2 ∧ 8 * k.val = 3 * n) ∨
       (source i / source j = -Complex.I ∧ u = Real.sqrt 2 ∧ 8 * k.val = 5 * n)) := by
  have hsj := source_ne_zero j
  have heq : source j + (u : ℂ) * direction j k = source i ↔
      (u : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
        source i / source j - 1 := by
    simp only [direction]
    constructor
    · intro h
      have h1 : (u : ℂ) * (source j * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
          source i - source j := by linear_combination h
      have h2 := congrArg (fun z : ℂ => z / source j) h1
      simp only [sub_div, div_self hsj] at h2
      rw [mul_div_assoc, mul_comm (source j), mul_div_cancel_right₀ _ hsj] at h2
      exact h2
    · intro h
      have h1 := congrArg (fun z : ℂ => z * source j) h
      field_simp [hsj] at h1
      linear_combination h1
  rw [heq]
  have hnorm_e : ‖Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))‖ = 1 :=
    norm_exp_I_ofReal _
  have hnorm_u : ‖(u : ℂ)‖ = u := by simp [Complex.norm_real, abs_of_pos hu]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · intro h
    rcases source_div_cases hij with hw | hw | hw
    · left
      rw [hw] at h
      have hu2 : u = 2 := by
        have hnrm := congrArg norm h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one] at hnrm
        have h2 : ‖(-1 - 1 : ℂ)‖ = 2 := by norm_num
        linarith
      subst hu2
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (Real.pi : ℂ)) := by
        rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
        have h2 : (2 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) = -2 := by
          calc (2 : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ))
              = -1 - 1 := h
            _ = -2 := by norm_num
        linear_combination h2 / 2
      have hθ := (exp_eq_alpha_iff hn k hpi_pos.le (by linarith)).mp hexp
      have hkn : 2 * k.val = n := by
        have h' : 2 * (k.val : ℝ) = (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
    · right; left
      rw [hw] at h
      have hu2 : u = Real.sqrt 2 := by
        have hnrm := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnrm
        simp only [Complex.sub_re, Complex.I_re, Complex.one_re, zero_sub,
          Complex.sub_im, Complex.I_im, Complex.one_im, sub_zero] at hnrm
        have hu_sq : u ^ 2 = 2 := by linarith
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      subst hu2
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_I_three_pi_div_four]
        field_simp [hsq2]
        linear_combination h
      have hθ := (exp_eq_alpha_iff hn k (by positivity) (by linarith)).mp hexp
      have hkn : 8 * k.val = 3 * n := by
        have h' : 8 * (k.val : ℝ) = 3 * (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
    · right; right
      rw [hw] at h
      have hu2 : u = Real.sqrt 2 := by
        have hnrm := congrArg (fun z : ℂ => ‖z‖ ^ 2) h
        rw [norm_mul, hnorm_u, hnorm_e, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hnrm
        simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, Complex.one_re, neg_zero, zero_sub,
          Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.one_im, sub_zero] at hnrm
        have hu_sq : u ^ 2 = 2 := by linarith
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      subst hu2
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have hexp : Complex.exp (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((5 * Real.pi / 4 : ℝ) : ℂ)) := by
        rw [exp_I_five_pi_div_four]
        field_simp [hsq2]
        linear_combination h
      have hθ := (exp_eq_alpha_iff hn k (by positivity) (by linarith)).mp hexp
      have hkn : 8 * k.val = 5 * n := by
        have h' : 8 * (k.val : ℝ) = 5 * (n : ℝ) := by
          field_simp [hpi_pos.ne', hn_pos.ne'] at hθ ⊢
          nlinarith [hpi_pos]
        exact_mod_cast h'
      exact ⟨hw, rfl, hkn⟩
  · rintro (⟨hw, rfl, hkn⟩ | ⟨hw, rfl, hkn⟩ | ⟨hw, rfl, hkn⟩)
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = Real.pi := by
        have h' : 2 * (k.val : ℝ) = (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      norm_num
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 3 * Real.pi / 4 := by
        have h' : 8 * (k.val : ℝ) = 3 * (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, exp_I_three_pi_div_four]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq2]
    · rw [hw]
      have hθ : 2 * Real.pi * (k.val : ℝ) / (n : ℝ) = 5 * Real.pi / 4 := by
        have h' : 8 * (k.val : ℝ) = 5 * (n : ℝ) := by exact_mod_cast hkn
        field_simp [hn_pos.ne']
        nlinarith
      rw [hθ, exp_I_five_pi_div_four]
      have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hsq2]

private noncomputable def rayMap {n : ℕ} (j : Fin 4) (k : Fin n) (t : ℝ) : ℂ :=
  source j + (t : ℂ) * direction j k

private lemma rayMap_isometry {n : ℕ} (j : Fin 4) (k : Fin n) :
    Isometry (rayMap j k) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  simp only [rayMap, dist_eq_norm]
  have hsub : source j + (t₁ : ℂ) * direction j k - (source j + (t₂ : ℂ) * direction j k) =
      ((t₁ - t₂ : ℝ) : ℂ) * direction j k := by
    push_cast
    ring
  rw [hsub, norm_mul, norm_direction, mul_one, Complex.norm_real]

private lemma rayMap_inj {n : ℕ} (j : Fin 4) (k : Fin n) : Function.Injective (rayMap j k) :=
  (rayMap_isometry j k).injective

private lemma rayMap_closedEmbedding {n : ℕ} (j : Fin 4) (k : Fin n) :
    Topology.IsClosedEmbedding (rayMap j k) :=
  (rayMap_isometry j k).isClosedEmbedding

private noncomputable def rayEnd {n : ℕ} (k : Fin n) : ℝ :=
  if 2 * k.val = n then 2 else Real.sqrt 2

private lemma rayEnd_pos {n : ℕ} (k : Fin n) : 0 < rayEnd k := by
  unfold rayEnd
  split_ifs <;> positivity

private lemma trace_eq_of_hits {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : hitsTarget j k) :
    trace j k = rayMap j k '' Set.Icc 0 (rayEnd k) := by
  ext z
  simp only [trace, rayMap, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ht0, rfl, havoid⟩
    refine ⟨t, ⟨ht0, ?_⟩, rfl⟩
    by_contra hgt
    push Not at hgt
    rcases hh with h2 | h3 | h5
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inl rfl)
      have hhit := (hit_iff hn j i hij k 2 (by norm_num)).mpr (Or.inl ⟨hiw, rfl, h2⟩)
      have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      rw [hrend] at hgt
      exact havoid i 2 hij (by norm_num) hgt hhit
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inl rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inl ⟨hiw, rfl, h3⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      rw [hrend] at hgt
      exact havoid i (Real.sqrt 2) hij (by positivity) hgt hhit
    · obtain ⟨i, hij, hiw⟩ := exists_source_ratio j (Or.inr (Or.inr rfl))
      have hhit := (hit_iff hn j i hij k (Real.sqrt 2) (by positivity)).mpr
        (Or.inr (Or.inr ⟨hiw, rfl, h5⟩))
      have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      rw [hrend] at hgt
      exact havoid i (Real.sqrt 2) hij (by positivity) hgt hhit
  · rintro ⟨t, ⟨ht0, htle⟩, rfl⟩
    refine ⟨t, ht0, rfl, ?_⟩
    intro i u hij hu0 hut hbad
    have hcases := (hit_iff hn j i hij k u hu0).mp hbad
    rcases hcases with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · have hrend : rayEnd k = 2 := by simp [rayEnd, h2]
      linarith
    · have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      linarith
    · have h2ne : 2 * k.val ≠ n := by omega
      have hrend : rayEnd k = Real.sqrt 2 := by simp [rayEnd, h2ne]
      linarith

private lemma trace_eq_of_not_hits {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hh : ¬ hitsTarget j k) :
    trace j k = rayMap j k '' Set.Ici 0 := by
  ext z
  simp only [trace, rayMap, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
  constructor
  · rintro ⟨t, ht0, rfl, _⟩
    exact ⟨t, ht0, rfl⟩
  · rintro ⟨t, ht0, rfl⟩
    refine ⟨t, ht0, rfl, ?_⟩
    intro i u hij hu0 _ hbad
    have hcases := (hit_iff hn j i hij k u hu0).mp hbad
    rcases hcases with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩
    · exact hh (Or.inl h2)
    · exact hh (Or.inr (Or.inl h3))
    · exact hh (Or.inr (Or.inr h5))

private lemma isClosed_trace {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    IsClosed (trace j k) := by
  by_cases hh : hitsTarget j k
  · rw [trace_eq_of_hits hn j k hh]
    exact (rayMap_closedEmbedding j k).isClosed_iff_image_isClosed.mp isClosed_Icc
  · rw [trace_eq_of_not_hits hn j k hh]
    exact (rayMap_closedEmbedding j k).isClosed_iff_image_isClosed.mp isClosed_Ici

private lemma cross_zero_dir_cases {n : ℕ} (j j' : Fin 4) (k k' : Fin n)
    (hc : cross (direction j k) (direction j' k') = 0) :
    direction j' k' = direction j k ∨ direction j' k' = -direction j k := by
  let u := direction j k
  let v := direction j' k'
  have hu := dir_re_sq_add_im_sq j k
  have hv := dir_re_sq_add_im_sq j' k'
  have hcr : u.re * v.im - u.im * v.re = 0 := hc
  have hdot : (u.re * v.re + u.im * v.im) ^ 2 = 1 := by
    calc (u.re * v.re + u.im * v.im) ^ 2
        = (u.re * v.re + u.im * v.im) ^ 2 + (u.re * v.im - u.im * v.re) ^ 2 := by rw [hcr]; ring
      _ = (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
      _ = 1 := by rw [hu, hv]; ring
  have hpm : u.re * v.re + u.im * v.im = 1 ∨ u.re * v.re + u.im * v.im = -1 := by
    have : (u.re * v.re + u.im * v.im - 1) * (u.re * v.re + u.im * v.im + 1) = 0 := by
      linear_combination hdot
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hpm with hd | hd
  · left
    apply Complex.ext <;>
    · have hsum : (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2 = 0 := by
        calc (v.re - u.re) ^ 2 + (v.im - u.im) ^ 2
            = (v.re ^ 2 + v.im ^ 2) + (u.re ^ 2 + u.im ^ 2) - 2 * (u.re * v.re + u.im * v.im) := by ring
          _ = 0 := by rw [hv, hu, hd]; ring
      nlinarith [sq_nonneg (v.re - u.re), sq_nonneg (v.im - u.im)]
  · right
    apply Complex.ext <;>
    · have hsum : (v.re + u.re) ^ 2 + (v.im + u.im) ^ 2 = 0 := by
        calc (v.re + u.re) ^ 2 + (v.im + u.im) ^ 2
            = (v.re ^ 2 + v.im ^ 2) + (u.re ^ 2 + u.im ^ 2) + 2 * (u.re * v.re + u.im * v.im) := by ring
          _ = 0 := by rw [hv, hu, hd]; ring
      simp only [Complex.neg_re, Complex.neg_im]
      nlinarith [sq_nonneg (v.re + u.re), sq_nonneg (v.im + u.im)]

private lemma trace_eq_of_opposite_hit {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n)
    (T : ℝ) (hT : 0 < T) (hdir : direction j' k' = -direction j k)
    (hend : source j + (T : ℂ) * direction j k = source j') :
    trace j k = trace j' k' := by
  have hjne : j ≠ j' := by
    rintro rfl
    have h0 : (T : ℂ) * direction j k = 0 := by linear_combination hend
    rcases mul_eq_zero.mp h0 with h | h
    · have : T = 0 := by exact_mod_cast h
      linarith
    · exact direction_ne_zero j k h
  have hhit1 := (hit_iff hn j j' hjne.symm k T hT).mp hend
  have hh1 : hitsTarget j k := by
    rcases hhit1 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩ <;> [exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h5)]
  have hrend1 : rayEnd k = T := by
    rcases hhit1 with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · simp [rayEnd, h2]
    · have : 2 * k.val ≠ n := by omega
      simp [rayEnd, this]
    · have : 2 * k.val ≠ n := by omega
      simp [rayEnd, this]
  have hend2 : source j' + (T : ℂ) * direction j' k' = source j := by
    rw [hdir]
    linear_combination -hend
  have hhit2 := (hit_iff hn j' j hjne k' T hT).mp hend2
  have hh2 : hitsTarget j' k' := by
    rcases hhit2 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h5⟩ <;> [exact Or.inl h2; exact Or.inr (Or.inl h3); exact Or.inr (Or.inr h5)]
  have hrend2 : rayEnd k' = T := by
    rcases hhit2 with ⟨_, rfl, h2⟩ | ⟨_, rfl, h3⟩ | ⟨_, rfl, h5⟩
    · simp [rayEnd, h2]
    · have : 2 * k'.val ≠ n := by omega
      simp [rayEnd, this]
    · have : 2 * k'.val ≠ n := by omega
      simp [rayEnd, this]
  rw [trace_eq_of_hits hn j k hh1, trace_eq_of_hits hn j' k' hh2, hrend1, hrend2]
  ext z
  simp only [rayMap, Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
    refine ⟨T - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir]
    simp only [Complex.ofReal_sub]
    linear_combination -hend
  · rintro ⟨t, ⟨ht0, htT⟩, rfl⟩
    refine ⟨T - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir]
    simp only [Complex.ofReal_sub]
    linear_combination hend

theorem trace_eq_of_inter_nonvertex {n : ℕ} (hn : 0 < n) (j j' : Fin 4) (k k' : Fin n)
    {z : ℂ} (hz1 : z ∈ trace j k) (hzv : z ∉ vertices n) (hz2 : z ∈ trace j' k') :
    trace j k = trace j' k' := by
  have hc : cross (direction j k) (direction j' k') = 0 := by
    by_contra hne
    exact hzv (Set.mem_union_right _ ⟨j, j', k, k', hz1, hz2, hne⟩)
  have hz_not_src : z ∉ Set.range source := fun h => hzv (Set.mem_union_left _ h)
  rcases hz1 with ⟨t, ht0, rfl, hav1⟩
  rcases hz2 with ⟨t', ht'0, hzt', hav2⟩
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | h
    · exact False.elim (hz_not_src ⟨j, by simp⟩)
    · exact h
  have ht'_pos : 0 < t' := by
    rcases eq_or_lt_of_le ht'0 with rfl | h
    · simp at hzt'
      exact False.elim (hz_not_src ⟨j', hzt'.symm⟩)
    · exact h
  rcases cross_zero_dir_cases j j' k k' hc with hdir | hdir
  · rw [hdir] at hzt'
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · have hjne : j' ≠ j := by
        intro hjj'
        have heq0 : ((t' - t : ℝ) : ℂ) * direction j k = 0 := by
          subst hjj'
          simp only [Complex.ofReal_sub]
          linear_combination -hzt'
        rcases mul_eq_zero.mp heq0 with h | h
        · have : t' - t = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav2 j (t' - t) hjne.symm (by linarith) (by linarith) ?_
      rw [hdir]
      simp only [Complex.ofReal_sub]
      linear_combination -hzt'
    · have hs : source j = source j' := by linear_combination hzt'
      obtain rfl := source_inj hs
      obtain rfl := direction_inj hn j hdir.symm
      rfl
    · have hjne : j ≠ j' := by
        intro hjj'
        have heq0 : ((t - t' : ℝ) : ℂ) * direction j k = 0 := by
          subst hjj'
          simp only [Complex.ofReal_sub]
          linear_combination hzt'
        rcases mul_eq_zero.mp heq0 with h | h
        · have : t - t' = 0 := by exact_mod_cast h
          linarith
        · exact direction_ne_zero j k h
      exfalso
      refine hav1 j' (t - t') hjne.symm (by linarith) (by linarith) ?_
      simp only [Complex.ofReal_sub]
      linear_combination hzt'
  · have hend : source j + ((t + t' : ℝ) : ℂ) * direction j k = source j' := by
      rw [hdir] at hzt'
      push_cast
      linear_combination hzt'
    exact trace_eq_of_opposite_hit hn j j' k k' (t + t') (by linarith) hdir hend

theorem trace_clopen_in_s {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    let s := drawing n \ vertices n
    let A := trace j k \ vertices n
    IsOpen ((Subtype.val ⁻¹' A) : Set s) ∧ IsClosed ((Subtype.val ⁻¹' A) : Set s) := by
  intro s A
  constructor
  · let B : Set ℂ := ⋃ (p : {p : Fin 4 × Fin n // trace p.1 p.2 ≠ trace j k}), trace p.1.1 p.1.2
    have hB_closed : IsClosed B := isClosed_iUnion_of_finite fun p => isClosed_trace hn p.1.1 p.1.2
    have hEq : (Subtype.val ⁻¹' A : Set s) = Subtype.val ⁻¹' Bᶜ := by
      ext ⟨z, hz⟩
      rcases hz with ⟨⟨j', k', hzj'⟩, hzv⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, B, Set.mem_iUnion, not_exists,
        A, Set.mem_sdiff]
      constructor
      · intro ⟨hzj, _⟩ ⟨p, hne⟩ hzp
        exact hne (trace_eq_of_inter_nonvertex hn p.1 j p.2 k hzp hzv hzj)
      · intro hnot
        refine ⟨?_, hzv⟩
        by_contra hnot_jk
        have hne : trace j' k' ≠ trace j k := fun h => hnot_jk (h ▸ hzj')
        exact hnot ⟨(j', k'), hne⟩ hzj'
    rw [hEq]
    exact hB_closed.isOpen_compl.preimage continuous_subtype_val
  · have hEq : (Subtype.val ⁻¹' A : Set s) = Subtype.val ⁻¹' trace j k := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, A, Set.mem_sdiff, s]
      exact ⟨fun h => h.1, fun h => ⟨h, hz.2⟩⟩
    rw [hEq]
    exact (isClosed_trace hn j k).preimage continuous_subtype_val


end A338423.PriorTopology

/-! Exact candidate intersections for the four-source ray arrangement of OEIS A338423. -/
namespace A338423.Crossings
open OMA.S_oeis_a338423

def det (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

def point (A u : ℂ) (t : ℝ) : ℂ := A + (t : ℂ) * u

noncomputable def parameter (A u B v : ℂ) : ℝ := det (B-A) v / det u v

private theorem parameter_eq {A u B v : ℂ} {t s : ℝ}
    (hne : det u v ≠ 0) (h : point A u t = point B v s) :
    t = parameter A u B v := by
  apply (eq_div_iff hne).mpr
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [point, Complex.mul_re, Complex.mul_im] at hr hi
  simp [det]
  linear_combination v.im * hr - v.re * hi

private theorem transverse {u v w : ℂ} (hu : u ≠ 0) (h : det v w ≠ 0) :
    det u v ≠ 0 ∨ det u w ≠ 0 := by
  by_contra! h'
  apply h
  rcases h' with ⟨hv, hw⟩
  unfold det at *
  by_cases hr : u.re = 0
  · have hi : u.im ≠ 0 := fun h0 => hu (Complex.ext (by simpa using hr) (by simpa using h0))
    simp [hr, hi] at hv hw
    simp [hv,hw]
  · have H : u.re * (v.re*w.im - v.im*w.re) = 0 := by
      linear_combination v.re * hw - w.re * hv
    exact (mul_eq_zero.mp H).resolve_left hr

private theorem direction_nonzero {n : ℕ} (i : Fin 4) (k : Fin n) : direction i k ≠ 0 := by
  have hi : source i ≠ 0 := by fin_cases i <;> simp [source]
  exact mul_ne_zero hi (Complex.exp_ne_zero _)

/-- At a vertex on a fixed trace, one can use this trace as one of the
two transverse lines even if the vertex was defined using two other lines. -/
theorem vertex_on_trace_iff {n : ℕ} (i : Fin 4) (k : Fin n) {z : ℂ}
    (hi : z ∈ trace i k) :
    z ∈ vertices n ↔ z ∈ Set.range source ∨
      ∃ (j : Fin 4) (l : Fin n), det (direction i k) (direction j l) ≠ 0 ∧ z ∈ trace j l := by
  constructor
  · rintro (hs | ⟨j,j',l,l',hj,hj',hne⟩)
    · exact Or.inl hs
    · right
      rcases transverse (direction_nonzero i k) (show det _ _ ≠ 0 from hne) with h | h
      · exact ⟨j,l,h,hj⟩
      · exact ⟨j',l',h,hj'⟩
  · rintro (hs | ⟨j,l,h,hj⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨i,j,k,l,hi,hj,h⟩

noncomputable def cut (n : ℕ) (i j : Fin 4) (k l : Fin n) : ℝ :=
  parameter (source i) (direction i k) (source j) (direction j l)

/-- Enumerate each proper cut's parameter using labels of the other ray.
Filtering checks both clipped traces and removes starting points. -/
noncomputable def cuts {n : ℕ} (i : Fin 4) (k : Fin n) : Finset ℝ := by
  classical
  let labels : Finset (Fin 4 × Fin n) := Finset.univ.filter fun q =>
    let t := cut n i q.1 k q.2
    let z := point (source i) (direction i k) t
    det (direction i k) (direction q.1 q.2) ≠ 0 ∧
      z ∈ trace i k ∧ z ∈ trace q.1 q.2 ∧ z ∉ Set.range source
  exact labels.image (fun q => cut n i q.1 k q.2)

/-- The finite list produced by transverse pair intersections is exactly the
set of distinct geometric cuts in the interior, for every n. -/
theorem mem_cuts {n : ℕ} (i : Fin 4) (k : Fin n) (t : ℝ) :
    t ∈ cuts i k ↔
      let z := point (source i) (direction i k) t
      z ∈ trace i k ∧ z ∈ vertices n ∧ z ∉ Set.range source := by
  classical
  dsimp only
  simp only [cuts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j,l⟩,⟨hne,hi,hj,hs⟩,rfl⟩
    exact ⟨hi,(vertex_on_trace_iff i k hi).2 (Or.inr ⟨j,l,hne,hj⟩),hs⟩
  · rintro ⟨hi,hv,hs⟩
    obtain ⟨j,l,hne,hj⟩ := ((vertex_on_trace_iff i k hi).1 hv).resolve_left hs
    obtain ⟨s,hs0,he,havoid⟩ := hj
    have e : t = cut n i j k l := parameter_eq hne he
    subst t
    exact ⟨⟨j,l⟩,⟨hne,hi,⟨s,hs0,he,havoid⟩,hs⟩,rfl⟩
end A338423.Crossings

namespace A338423.Crossings
open OMA.S_oeis_a338423

def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private theorem dot_pos {u : ℂ} (hu : u ≠ 0) : 0 < dot u u := by
  obtain h | h := not_and_or.mp (show ¬ (u.re = 0 ∧ u.im = 0) from
    fun h => hu (Complex.ext (by simpa using h.1) (by simpa using h.2)))
  · unfold dot; nlinarith [sq_pos_of_ne_zero h, sq_nonneg u.im]
  · unfold dot; nlinarith [sq_pos_of_ne_zero h, sq_nonneg u.re]

private theorem direction_nonzero' {n : ℕ} (i : Fin 4) (k : Fin n) : direction i k ≠ 0 := by
  have hi : source i ≠ 0 := by fin_cases i <;> simp [source]
  exact mul_ne_zero hi (Complex.exp_ne_zero _)

/-- Collinearity and the projected parameter give an exact target-hit test. -/
theorem point_eq_iff {A u B : ℂ} (hu : u ≠ 0) (t : ℝ) :
    point A u t = B ↔ det (B-A) u = 0 ∧ t * dot u u = dot (B-A) u := by
  constructor
  · rintro rfl
    constructor <;> simp [point,det,dot,Complex.mul_re,Complex.mul_im] <;> ring
  · rintro ⟨hc, ht⟩
    simp [det] at hc
    simp [dot] at ht
    have hz := ne_of_gt (dot_pos hu)
    apply Complex.ext
    · apply (mul_left_injective₀ hz)
      simp only [point, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, dot]
      linear_combination u.re * ht - u.im * hc
    · apply (mul_left_injective₀ hz)
      simp only [point, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, dot]
      linear_combination u.im * ht + u.re * hc

/-- A finite real-arithmetic predicate for being strictly inside the clipped
trace, with all four source endpoints excluded. -/
def interiorTest {n : ℕ} (i : Fin 4) (k : Fin n) (t : ℝ) : Prop :=
  0 < t ∧ ∀ j : Fin 4, j ≠ i →
    let d := source j - source i
    let u := direction i k
    det d u = 0 → 0 < dot d u → t * dot u u < dot d u

theorem interior_iff {n : ℕ} (i : Fin 4) (k : Fin n) (t : ℝ) :
    interiorTest i k t ↔
      point (source i) (direction i k) t ∈ trace i k ∧
      point (source i) (direction i k) t ∉ Set.range source := by
  let u := direction i k
  have hu : u ≠ 0 := direction_nonzero' i k
  have hd := dot_pos hu
  constructor
  · rintro ⟨ht,avoid⟩
    constructor
    · refine ⟨t,ht.le,rfl,?_⟩
      intro j s hji hs hst he
      obtain ⟨hc, hp⟩ := (point_eq_iff (A:=source i) hu s).mp he
      have hh := avoid j hji hc (hp ▸ mul_pos hs hd)
      change t * dot u u < _ at hh
      nlinarith
    · rintro ⟨j,hj⟩
      obtain ⟨hc,hp⟩ := (point_eq_iff (A:=source i) hu t).mp hj.symm
      by_cases hji : j = i
      · subst j
        simp [dot] at hp
        exact (mul_pos ht hd).ne' (by simpa [dot] using hp)
      · exact (avoid j hji hc (hp ▸ mul_pos ht hd)).ne hp
  · rintro ⟨⟨s,hs,e,stop⟩,hsource⟩
    have he := (point_eq_iff (A:=source i) (B:=point (source i) u s) hu t).mp e
    have hss := (point_eq_iff (A:=source i) (B:=point (source i) u s) hu s).mp rfl
    have hst : t = s := by nlinarith [he.2,hss.2]
    subst s
    have ht : 0 < t := by
      rcases eq_or_lt_of_le hs with hz | h
      · subst t
        exact False.elim (hsource ⟨i, by simp [point]⟩)
      · exact h
    refine ⟨ht,?_⟩
    intro j hji
    dsimp only
    intro hc hpos
    let q := dot (source j-source i) u / dot u u
    have hq : 0 < q := div_pos hpos hd
    have hproj : q * dot u u = dot (source j-source i) u := div_mul_cancel₀ _ (ne_of_gt hd)
    have hhit := (point_eq_iff (A:=source i) hu q).mpr ⟨hc,hproj⟩
    have hqt : t < q := by
      by_contra! h
      rcases eq_or_lt_of_le h with e | e
      · exact hsource ⟨j, e ▸ hhit.symm⟩
      · exact stop j q hji hq e hhit
    exact (mul_lt_mul_of_pos_right hqt hd).trans_eq hproj
end A338423.Crossings

namespace A338423.Crossings
open OMA.S_oeis_a338423

theorem crossing_point_equal {A u B v : ℂ} (h : det u v ≠ 0) :
    point A u (parameter A u B v) = point B v (parameter B v A u) := by
  have hs : det v u = -det u v := by unfold det; ring
  apply Complex.ext
  · simp only [point, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, parameter, hs, div_neg]
    field_simp [h]
    simp only [det, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [point, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, parameter, hs, div_neg]
    field_simp [h]
    simp only [det, Complex.sub_re, Complex.sub_im]
    ring

/-- Finite real-arithmetic incidences, with no membership in the original
planar traces and no geometric point-set tests. -/
noncomputable def arithmeticCuts {n : ℕ} (i : Fin 4) (k : Fin n) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Fin 4 × Fin n)).filter fun q =>
    det (direction i k) (direction q.1 q.2) ≠ 0 ∧
    interiorTest i k (cut n i q.1 k q.2) ∧ interiorTest q.1 q.2 (cut n q.1 i q.2 k)).image
      (fun q => cut n i q.1 k q.2)

theorem cuts_eq_arithmeticCuts {n : ℕ} (i : Fin 4) (k : Fin n) :
    cuts i k = arithmeticCuts i k := by
  classical
  unfold cuts arithmeticCuts
  dsimp only
  apply congrArg (Finset.image (fun q : Fin 4 × Fin n => cut n i q.1 k q.2))
  apply Finset.filter_congr
  rintro ⟨j,l⟩ _
  dsimp only [Prod.fst,Prod.snd]
  constructor
  · rintro ⟨hn,ha,hb,hc⟩
    have e := crossing_point_equal (A:=source i) (B:=source j) hn
    change point _ _ (cut n i j k l) = point _ _ (cut n j i l k) at e
    exact ⟨hn,(interior_iff i k _).2 ⟨ha,hc⟩,(interior_iff j l _).2 (e ▸ ⟨hb,hc⟩)⟩
  · rintro ⟨hn,ha,hb⟩
    obtain ⟨ha,hc⟩ := (interior_iff _ _ _).1 ha
    obtain ⟨hb,_⟩ := (interior_iff _ _ _).1 hb
    have e := crossing_point_equal (A:=source i) (B:=source j) hn
    change point _ _ (cut n i j k l) = point _ _ (cut n j i l k) at e
    exact ⟨hn,ha,e.symm ▸ hb,hc⟩

theorem mem_arithmeticCuts {n : ℕ} (i : Fin 4) (k : Fin n) (t : ℝ) :
    t ∈ arithmeticCuts i k ↔
      let z := point (source i) (direction i k) t
      z ∈ trace i k ∧ z ∈ vertices n ∧ z ∉ Set.range source := by
  rw [← cuts_eq_arithmeticCuts]
  exact mem_cuts i k t

end A338423.Crossings

namespace A338423.Crossings
open OMA.S_oeis_a338423

noncomputable def projection (A u z : ℂ) : ℝ := dot (z - A) u / dot u u

private theorem projection_point {A u : ℂ} (hu : u ≠ 0) (t : ℝ) :
    projection A u (point A u t) = t := by
  obtain ⟨_,he⟩ := (point_eq_iff (A:=A) (B:=point A u t) hu t).mp rfl
  have hn : dot u u ≠ 0 := by
    intro hz
    unfold dot at hz
    apply hu
    apply Complex.ext <;> simp <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  exact (div_eq_iff hn).mpr he.symm

theorem component_on_trace {n : ℕ} (i : Fin 4) (k : Fin n) {z : ℂ}
    (hz : z ∈ trace i k \ vertices n) :
    connectedComponentIn (drawing n \ vertices n) z ⊆ trace i k \ vertices n := by
  let S := drawing n \ vertices n
  let A := trace i k \ vertices n
  have hAS : A ⊆ S := fun _ h => ⟨⟨i,k,h.1⟩,h.2⟩
  have h := A338423.PriorTopology.trace_clopen_in_s (n:=n) (Nat.zero_lt_of_lt k.isLt) i k
  have hc : IsClopen ((Subtype.val ⁻¹' A) : Set S) := ⟨h.2,h.1⟩
  rw [connectedComponentIn_eq_image (hAS hz)]
  rintro _ ⟨w,hw,rfl⟩
  exact hc.connectedComponent_subset (show (⟨z,hAS hz⟩ : S) ∈ Subtype.val ⁻¹' A from hz) hw

private theorem interior_between {n : ℕ} (i : Fin 4) (k : Fin n) {t r s : ℝ}
    (ht : interiorTest i k t) (hs : interiorTest i k s) (htr : t ≤ r) (hrs : r ≤ s) :
    interiorTest i k r := by
  refine ⟨lt_of_lt_of_le ht.1 htr,?_⟩
  intro j hj
  dsimp only
  intro hc hd
  refine lt_of_le_of_lt ?_ (hs.2 j hj hc hd)
  apply mul_le_mul_of_nonneg_right hrs
  unfold dot
  nlinarith [sq_nonneg (direction i k).re, sq_nonneg (direction i k).im]

theorem same_edge_iff {n : ℕ} (i : Fin 4) (k : Fin n) {t s : ℝ}
    (ht : interiorTest i k t) (hs : interiorTest i k s)
    (htc : t ∉ arithmeticCuts i k) (hsc : s ∉ arithmeticCuts i k) (hts : t ≤ s) :
    point (source i) (direction i k) s ∈
      connectedComponentIn (drawing n \ vertices n) (point (source i) (direction i k) t) ↔
      ∀ r ∈ Set.Icc t s, r ∉ arithmeticCuts i k := by
  let A := source i
  let u := direction i k
  let f := point A u
  let S := drawing n \ vertices n
  let C := connectedComponentIn S (f t)
  have hu : u ≠ 0 := by
    have sn : source i ≠ 0 := by fin_cases i <;> simp [source]
    exact mul_ne_zero sn (Complex.exp_ne_zero _)
  have dom (r : ℝ) (hr : interiorTest i k r) (hcut : r ∉ arithmeticCuts i k) :
      f r ∈ trace i k \ vertices n := by
    have h := (interior_iff i k r).mp hr
    exact ⟨h.1,fun hv => hcut ((mem_arithmeticCuts i k r).mpr ⟨h.1,hv,h.2⟩)⟩
  have ha := dom t ht htc
  have hst : f t ∈ S := ⟨⟨i,k,ha.1⟩,ha.2⟩
  constructor
  · intro hm r hr hcut
    have hC : IsPreconnected C := isPreconnected_connectedComponentIn
    have hf : Continuous (projection A u) := by
      unfold projection dot
      fun_prop
    have hp := (hC.image _ hf.continuousOn).ordConnected
    have hpt : t ∈ projection A u '' C := ⟨f t,mem_connectedComponentIn hst,projection_point hu _⟩
    have hps : s ∈ projection A u '' C := ⟨f s,hm,projection_point hu _⟩
    obtain ⟨w,hw,heq⟩ := hp.out hpt hps hr
    obtain ⟨⟨q,_,hq,_⟩,hnv⟩ := component_on_trace i k ha hw
    have he : projection A u w = q := hq ▸ projection_point hu _
    have hqr : q = r := he.symm.trans heq
    have hv := ((mem_arithmeticCuts i k q).mp (hqr ▸ hcut)).2.1
    exact hnv (hq ▸ hv)
  · intro h
    have hc : Continuous f := by unfold f point; fun_prop
    have hsub : f '' Set.Icc t s ⊆ S := by
      rintro _ ⟨r,hr,rfl⟩
      have ⟨hray,hnv⟩ := dom r (interior_between i k ht hs hr.1 hr.2) (h r hr)
      exact ⟨⟨i,k,hray⟩,hnv⟩
    exact (isPreconnected_Icc.image _ hc.continuousOn).subset_connectedComponentIn
      (Set.mem_image_of_mem f (Set.left_mem_Icc.mpr hts)) hsub
      (Set.mem_image_of_mem f (Set.right_mem_Icc.mpr hts))
end A338423.Crossings

namespace A338423.Crossings
open OMA.S_oeis_a338423

noncomputable def piece {n : ℕ} (i : Fin 4) (k : Fin n) (t : ℝ) : Set ℂ :=
  connectedComponentIn (drawing n \ vertices n) (point (source i) (direction i k) t)

private theorem eq_piece_iff {n : ℕ} (i : Fin 4) (k : Fin n) {t s : ℝ}
    (ht : interiorTest i k t) (hs : interiorTest i k s)
    (htc : t ∉ arithmeticCuts i k) (hsc : s ∉ arithmeticCuts i k) :
    piece i k t = piece i k s ↔
      ∀ q ∈ arithmeticCuts i k, q < t ↔ q < s := by
  wlog hts : t ≤ s generalizing t s
  · rw [eq_comm, this hs ht hsc htc (le_of_not_ge hts)]
    exact forall_congr' fun q => forall_congr' fun _ => Iff.comm
  have smem : point (source i) (direction i k) s ∈ piece i k s := by
    apply mem_connectedComponentIn
    obtain ⟨hr,hn⟩ := (interior_iff i k s).mp hs
    exact ⟨⟨i,k,hr⟩,fun hv => hsc ((mem_arithmeticCuts i k s).2 ⟨hr,hv,hn⟩)⟩
  have hc : piece i k t = piece i k s ↔ point (source i) (direction i k) s ∈ piece i k t :=
    ⟨fun h => h ▸ smem,fun h => connectedComponentIn_eq h⟩
  rw [hc,piece,same_edge_iff i k ht hs htc hsc hts]
  constructor
  · intro hn q hq
    refine ⟨fun h => lt_of_lt_of_le h hts,?_⟩
    intro hqs
    by_contra! h
    exact hn q ⟨h,hqs.le⟩ hq
  · intro h q hr hq
    have hne : q ≠ s := fun e => hsc (e ▸ hq)
    exact (not_lt_of_ge hr.1) ((h q hq).2 (lt_of_le_of_ne hr.2 hne))

private theorem exists_after_finite (F : Finset ℝ) (a : ℝ) :
    ∃ t, a < t ∧ ∀ b ∈ F, a < b → t < b := by
  classical
  let G := insert (a+1) (F.filter (a < ·))
  have hg : G.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  have hmin := G.min'_mem hg
  have ha : a < G.min' hg := by
    rcases (Finset.mem_insert.mp hmin) with h | h
    · linarith
    · exact (Finset.mem_filter.mp h).2
  obtain ⟨t,hat,htb⟩ := exists_between ha
  exact ⟨t,hat,fun b hb hab => lt_of_lt_of_le htb
    (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb,hab⟩)))⟩

private theorem next_sample {n : ℕ} (i : Fin 4) (k : Fin n) (a : ℝ)
    (ha : a ∈ insert 0 (arithmeticCuts i k)) :
    ∃ t : ℝ, a < t ∧ interiorTest i k t ∧ ∀ q ∈ arithmeticCuts i k, a < q → t < q := by
  classical
  let u := direction i k
  let bound (j : Fin 4) := dot (source j-source i) u / dot u u
  have hu : u ≠ 0 := by
    have sn : source i ≠ 0 := by fin_cases i <;> simp [source]
    exact mul_ne_zero sn (Complex.exp_ne_zero _)
  have hpos : 0 < dot u u := by
    unfold dot
    by_contra! hz
    exact hu (Complex.ext (by simp; nlinarith [sq_nonneg u.re,sq_nonneg u.im])
      (by simp; nlinarith [sq_nonneg u.re,sq_nonneg u.im]))
  have hstart : a = 0 ∨ interiorTest i k a := by
    rcases Finset.mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨hr,_,hns⟩ := (mem_arithmeticCuts i k a).1 h
      exact Or.inr ((interior_iff i k a).2 ⟨hr,hns⟩)
  obtain ⟨t,hat,ht⟩ := exists_after_finite (arithmeticCuts i k ∪ Finset.univ.image bound) a
  refine ⟨t,hat,⟨?_,?_⟩,fun q hq => ht q (Finset.mem_union_left _ hq)⟩
  · rcases hstart with rfl | h
    · exact hat
    · exact h.1.trans hat
  · intro j hji
    dsimp only
    intro hc hd
    have hb : a < bound j := by
      apply (lt_div_iff₀ hpos).mpr
      rcases hstart with rfl | hi
      · simpa using hd
      · exact hi.2 j hji hc hd
    exact (lt_div_iff₀ hpos).mp (ht _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hb)

noncomputable def piecesOnTrace {n : ℕ} (i : Fin 4) (k : Fin n) : Set (Set ℂ) :=
  connectedComponentIn (drawing n \ vertices n) '' (trace i k \ vertices n)

theorem piecesOnTrace_card {n : ℕ} (i : Fin 4) (k : Fin n) :
    (piecesOnTrace i k).ncard = (arithmeticCuts i k).card + 1 := by
  classical
  let S := arithmeticCuts i k
  let L := insert (0:ℝ) S
  choose sample hgt hint hlt using (fun a : L => next_sample i k a.val a.property)
  have hnot (a : L) : sample a ∉ S :=
    fun h => (lt_irrefl _) (hlt a _ h (hgt a))
  have hclass (a : L) (q : ℝ) (hq : q ∈ S) : q < sample a ↔ q ≤ a.val := by
    constructor
    · intro h
      by_contra! ha
      exact (hlt a q hq ha).not_gt h
    · exact fun h => h.trans_lt (hgt a)
  have hzero : (0:ℝ) ∉ S := by
    intro h
    obtain ⟨hr,_,hns⟩ := (mem_arithmeticCuts i k 0).1 h
    exact hns ⟨i, by simp [point]⟩
  let g (a : L) := piece i k (sample a)
  have hinj : Function.Injective g := by
    intro a b he
    have same := (eq_piece_iff i k (hint a) (hint b) (hnot a) (hnot b)).1 he
    have iffval (q) (h : q ∈ S) : q ≤ a.val ↔ q ≤ b.val := by
      rw [← hclass a q h,← hclass b q h]
      exact same q h
    have nonneg (a : L) : 0 ≤ a.val := by
      rcases Finset.mem_insert.mp a.property with h | h
      · exact h.ge
      · obtain ⟨ht,_,hs⟩ := (mem_arithmeticCuts i k a.val).mp h
        exact ((interior_iff i k _).mpr ⟨ht,hs⟩).1.le
    apply Subtype.ext
    apply le_antisymm
    · rcases Finset.mem_insert.mp a.property with h | h
      · simpa [h] using nonneg b
      · exact (iffval _ h).1 le_rfl
    · rcases Finset.mem_insert.mp b.property with h | h
      · simpa [h] using nonneg a
      · exact (iffval _ h).2 le_rfl
  have hset : piecesOnTrace i k = Set.range g := by
    ext E; constructor
    · rintro ⟨z,⟨hr,hv⟩,rfl⟩
      obtain ⟨t,hpos,he,_⟩ := hr
      have hz : z ∉ Set.range source := fun h => hv (Or.inl h)
      have hr' : z ∈ trace i k := by exact ⟨t,hpos,he,by assumption⟩
      change z = point (source i) (direction i k) t at he
      have hdom := (interior_iff i k t).2 (he ▸ (show z ∈ trace i k ∧ z ∉ Set.range source from ⟨hr',hz⟩))
      have hnc : t ∉ S := fun h => hv (he ▸ ((mem_arithmeticCuts i k t).1 h).2.1)
      let F := L.filter (· < t)
      have h0 : F.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hdom.1⟩⟩
      let a := F.max' h0
      have ham := Finset.mem_filter.mp (F.max'_mem h0)
      let aa : L := ⟨a,ham.1⟩
      refine ⟨aa,?_⟩
      change piece i k (sample aa) = connectedComponentIn _ z
      rw [he]
      apply (eq_piece_iff i k (hint aa) hdom (hnot aa) hnc).2
      intro q hq
      rw [hclass aa q hq]
      exact ⟨fun h => h.trans_lt ham.2, fun h => F.le_max' q
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hq,h⟩)⟩
    · rintro ⟨a,rfl⟩
      have h := (interior_iff i k _).1 (hint a)
      refine ⟨_,⟨h.1,fun hv => hnot a ((mem_arithmeticCuts i k _).2 ⟨h.1,hv,h.2⟩)⟩,rfl⟩
  rw [hset, Set.ncard_range_of_injective hinj]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Finset.card_insert_of_notMem hzero
end A338423.Crossings

namespace A338423.Crossings
open OMA.S_oeis_a338423

abbrev RayLabel (n : ℕ) := Fin 4 × Fin n
def labeledTrace {n : ℕ} (a : RayLabel n) := trace a.1 a.2

/-- Count the actual ray edges, summing once for each distinct geometric trace.
This permits any choice of one generating label for each trace. -/
theorem rayEdges_card {n : ℕ} (F : Finset (RayLabel n))
    (cover : ∀ a : RayLabel n, ∃ b ∈ F, labeledTrace a = labeledTrace b)
    (unique : Set.InjOn labeledTrace (F : Set (RayLabel n))) :
    (rayEdges n).ncard = ∑ a ∈ F, ((arithmeticCuts a.1 a.2).card + 1) := by
  classical
  let parts (a : RayLabel n) := piecesOnTrace a.1 a.2
  have hus : rayEdges n = ⋃ a ∈ (F : Set (RayLabel n)), parts a := by
    ext E
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z,⟨⟨i,k,hz⟩,hv⟩,rfl⟩
      obtain ⟨a,ha,hte⟩ := cover (i,k)
      exact ⟨a,ha,z,⟨(show z ∈ labeledTrace a from hte ▸ hz),hv⟩,rfl⟩
    · rintro ⟨a,_,z,⟨hr,hv⟩,rfl⟩
      exact ⟨z,⟨⟨a.1,a.2,hr⟩,hv⟩,rfl⟩
  have hdis : (F : Set (RayLabel n)).PairwiseDisjoint parts := by
    intro a ha b hb hab
    apply Set.disjoint_left.mpr
    rintro E ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have hz' : z ∈ connectedComponentIn (drawing n \ vertices n) z :=
      mem_connectedComponentIn ⟨⟨a.1,a.2,hz.1⟩,hz.2⟩
    have hb' := component_on_trace b.1 b.2 hw (he ▸ hz')
    exact hab (unique ha hb (A338423.PriorTopology.trace_eq_of_inter_nonvertex
      (Nat.zero_lt_of_lt a.2.isLt) _ _ _ _ hz.1 hz.2 hb'.1))
  have hfinite (a : RayLabel n) : (parts a).Finite :=
    Set.finite_of_ncard_pos (show 0 < (piecesOnTrace a.1 a.2).ncard by rw [piecesOnTrace_card]; omega)
  rw [hus, F.finite_toSet.ncard_biUnion (fun a _ => hfinite a) hdis, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun a _ => piecesOnTrace_card a.1 a.2
end A338423.Crossings

namespace A338423.Crossings
open OMA.S_oeis_a338423

private theorem dir_ne {n : ℕ} (a : RayLabel n) : direction a.1 a.2 ≠ 0 := by
  have si : source a.1 ≠ 0 := by rcases a with ⟨i,k⟩; fin_cases i <;> simp [source]
  exact mul_ne_zero si (Complex.exp_ne_zero _)

private theorem norm_pos {n : ℕ} (a : RayLabel n) :
    0 < dot (direction a.1 a.2) (direction a.1 a.2) := by
  let u := direction a.1 a.2
  have hu : u ≠ 0 := dir_ne a
  change 0 < u.re*u.re + u.im*u.im
  by_contra! h
  exact hu (Complex.ext (by simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im])
    (by simp; nlinarith [sq_nonneg u.re, sq_nonneg u.im]))

/-- A point strictly before even the first cut or possible stopping source. -/
noncomputable def marker {n : ℕ} (a : RayLabel n) : ℝ := by
  classical
  let caps := (Finset.univ : Finset (Fin 4)).image fun j =>
    projection (source a.1) (direction a.1 a.2) (source j)
  let F := insert (1:ℝ) ((arithmeticCuts a.1 a.2 ∪ caps).filter (0 < ·))
  exact F.min' ⟨1,Finset.mem_insert_self _ _⟩ / 2

private theorem marker_spec {n : ℕ} (a : RayLabel n) :
    interiorTest a.1 a.2 (marker a) ∧ marker a ∉ arithmeticCuts a.1 a.2 := by
  classical
  let u := direction a.1 a.2
  let proj := projection (source a.1) u
  let caps := (Finset.univ : Finset (Fin 4)).image fun j => proj (source j)
  let S := arithmeticCuts a.1 a.2
  let F := insert (1:ℝ) ((S ∪ caps).filter (0 < ·))
  have ne : F.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let m := F.min' ne
  have hmin : m ∈ F := F.min'_mem ne
  have hm : 0 < m := by
    rcases Finset.mem_insert.mp hmin with h | h
    · linarith
    · exact (Finset.mem_filter.mp h).2
  have hmark : marker a = m/2 := rfl
  have ht : 0 < marker a := by rw [hmark]; positivity
  have small (q : ℝ) (hq : q ∈ S ∪ caps) (hpos : 0 < q) : marker a < q := by
    have leq : m ≤ q := F.min'_le q (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,hpos⟩))
    linarith
  refine ⟨⟨ht,?_⟩,fun h => (lt_irrefl _) (small _ (Finset.mem_union_left _ h) ht)⟩
  intro j hj
  dsimp only
  intro _ hd
  apply (lt_div_iff₀ (norm_pos a)).mp
  apply small (proj (source j)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  exact div_pos hd (norm_pos a)

noncomputable def sameTraceTest {n : ℕ} (a b : RayLabel n) : Prop :=
  let z := point (source a.1) (direction a.1 a.2) (marker a)
  let B := source b.1
  let v := direction b.1 b.2
  det (z-B) v = 0 ∧ interiorTest b.1 b.2 (projection B v z)

theorem sameTraceTest_iff {n : ℕ} (a b : RayLabel n) :
    sameTraceTest a b ↔ labeledTrace a = labeledTrace b := by
  let z := point (source a.1) (direction a.1 a.2) (marker a)
  let B := source b.1
  let v := direction b.1 b.2
  let t := projection B v z
  have hpos := norm_pos b
  have hproj : t * dot v v = dot (z-B) v := div_mul_cancel₀ _ (ne_of_gt hpos)
  obtain ⟨ha,hnot⟩ := marker_spec a
  obtain ⟨hra,hs⟩ := (interior_iff a.1 a.2 _).1 ha
  have hv : z ∉ vertices n := fun h =>
    hnot ((mem_arithmeticCuts a.1 a.2 _).2 ⟨hra,h,hs⟩)
  change det (z-B) v = 0 ∧ interiorTest b.1 b.2 t ↔ _
  constructor
  · rintro ⟨hd,hb⟩
    have he := (point_eq_iff (A:=B) (dir_ne b) t).2 ⟨hd,hproj⟩
    have hrb : z ∈ labeledTrace b := he ▸ ((interior_iff b.1 b.2 t).1 hb).1
    exact A338423.PriorTopology.trace_eq_of_inter_nonvertex (Nat.zero_lt_of_lt a.2.isLt)
      _ _ _ _ hra hv hrb
  · intro h
    have hrb : z ∈ labeledTrace b := h ▸ hra
    obtain ⟨s,hpos',he,hstop⟩ := hrb
    change z = point B v s at he
    have ⟨hd,hsproj⟩ := (point_eq_iff (A:=B) (dir_ne b) s).1 he.symm
    have est : s = t := mul_right_cancel₀ (ne_of_gt hpos) (hsproj.trans hproj.symm)
    subst s
    exact ⟨hd, (interior_iff b.1 b.2 t).2 (he ▸ (show z ∈ trace b.1 b.2 ∧ z ∉ Set.range source
      from ⟨⟨t,hpos',he,hstop⟩,hs⟩))⟩

noncomputable def firstTraces (n : ℕ) : Finset (RayLabel n) := by
  classical
  exact Finset.univ.filter fun a => ∀ b : RayLabel n, sameTraceTest a b →
    finProdFinEquiv a ≤ finProdFinEquiv b

theorem rayEdges_card_explicit (n : ℕ) :
    (rayEdges n).ncard = ∑ a ∈ firstTraces n, ((arithmeticCuts a.1 a.2).card + 1) := by
  classical
  apply rayEdges_card
  · intro a
    let C := (Finset.univ : Finset (RayLabel n)).filter (fun b => sameTraceTest a b)
    have hmem (b : RayLabel n) : b ∈ C ↔ labeledTrace a = labeledTrace b := by
      simp [C,sameTraceTest_iff]
    obtain ⟨b,hb,hmin⟩ := C.exists_min_image (fun b => finProdFinEquiv b) ⟨a,(hmem _).2 rfl⟩
    refine ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,(hmem b).1 hb⟩
    intro x h
    exact hmin x ((hmem x).2 (((hmem b).1 hb).trans ((sameTraceTest_iff b x).1 h)))
  · intro a ha b hb h
    apply finProdFinEquiv.injective
    refine le_antisymm ?_ ?_
    · exact (Finset.mem_filter.mp ha).2 b ((sameTraceTest_iff a b).2 h)
    · exact (Finset.mem_filter.mp hb).2 a ((sameTraceTest_iff b a).2 h.symm)

end A338423.Crossings

open A338423.Crossings OMA.S_oeis_a338423

theorem OMA.solution : OMA.R_oeis_a338423_R1_H2_R2.H1 := by
  intro n
  intro L A U D P T inside cuts proj marker labels count
  have hc (a : L) : cuts a = arithmeticCuts a.1 a.2 := by
    ext x
    simp only [cuts, arithmeticCuts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hm (a : L) : marker a = A338423.Crossings.marker a := by
    unfold marker A338423.Crossings.marker
    dsimp only
    congr 1
    apply (show ∀ {S R : Finset ℝ} (h : S = R) (hs : S.Nonempty) (hr : R.Nonempty),
      S.min' hs = R.min' hr from by rintro _ _ rfl _ _; rfl)
    rw [hc]
    rfl
  have hl : labels = firstTraces n := by
    classical
    ext a
    unfold labels firstTraces
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'
    intro b
    rw [hm]
    rfl
  change _ = ∑ a ∈ labels, ((cuts a).card + 1)
  simp_rw [hc]
  rw [hl]
  exact rayEdges_card_explicit n

