import OMAStatements.S_mo_161453
import Mathlib

-- Problem: mo-161453
-- Upstream: https://mathoverflow.net/questions/161453
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section

noncomputable section
namespace OMA.Aux_mo_161453

open OMA.S_mo_161453

lemma det_factor (y : V) (u v : ℝ) : detG y u v = u * radial y u v := by
  unfold detG radial energy
  ring

lemma inverses (y : V) (u v : ℝ) (hd : detG y u v ≠ 0) (a : V) :
    G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a := by
  constructor <;> apply Prod.ext <;> simp only [G, H, dot] <;>
    field_simp [hd] <;> unfold detG dot <;> ring

lemma dot_symm (a b : V) : dot a b = dot b a := by
  unfold dot
  ring

lemma dot_G_symm (y : V) (u v : ℝ) (a b : V) :
    dot (G y u v a) b = dot (G y u v b) a := by
  simp only [G, dot]
  ring

lemma dot_H_symm (y : V) (u v : ℝ) (a b : V) :
    dot (H y u v a) b = dot (H y u v b) a := by
  simp only [H, dot]
  ring

lemma dot_neg_left (a b : V) : dot (-a) b = -dot a b := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]
  ring

lemma dot_neg_right (a b : V) : dot a (-b) = -dot a b := by
  rw [dot_symm a, dot_neg_left, dot_symm b]

lemma G_neg (y : V) (u v : ℝ) (a : V) : G y u v (-a) = -G y u v a := by
  apply Prod.ext <;> simp only [G, dot, Prod.fst_neg, Prod.snd_neg] <;> ring

lemma H_neg (y : V) (u v : ℝ) (a : V) : H y u v (-a) = -H y u v a := by
  apply Prod.ext <;> simp only [H, Prod.fst_neg, Prod.snd_neg] <;> ring

lemma norm_pos (a : V) (ha : a ≠ 0) : 0 < dot a a := by
  have hn : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (Prod.ext h.1 h.2)
  unfold dot
  rcases hn with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)

lemma G_pos (y : V) (u v : ℝ) (hu : 0 < u) (hr : 0 < radial y u v)
    (a : V) (ha : a ≠ 0) : 0 < dot (G y u v a) a := by
  rcases le_or_gt 0 v with hv | hv
  · have eq : dot (G y u v a) a = u * dot a a + v * (dot y a)^2 := by
      simp only [dot, G]
      ring
    rw [eq]
    exact add_pos_of_pos_of_nonneg (mul_pos hu (norm_pos a ha)) (mul_nonneg hv (sq_nonneg _))
  · have eq : dot (G y u v a) a =
        radial y u v * dot a a + (-v) * (y.1*a.2-y.2*a.1)^2 := by
      simp only [dot, G, radial, energy]
      ring
    rw [eq]
    exact add_pos_of_pos_of_nonneg (mul_pos hr (norm_pos a ha))
      (mul_nonneg (neg_nonneg.mpr hv.le) (sq_nonneg _))

lemma G_zero (y : V) (u v : ℝ) : G y u v 0 = 0 := by
  simp [G, dot]

lemma H_zero (y : V) (u v : ℝ) : H y u v 0 = 0 := by
  simp [H]

lemma metric_pos (y : V) (u v : ℝ) (hu : 0 < u) (hr : 0 < radial y u v)
    (hd : detG y u v ≠ 0) (a : W) (ha : a ≠ 0) : 0 < metric y u v a a := by
  have g : a.1 ≠ 0 → 0 < dot (G y u v a.1) a.1 := G_pos y u v hu hr _
  have h : a.2 ≠ 0 → 0 < dot (H y u v a.2) a.2 := by
    intro hn
    have hg := (inverses y u v hd a.2).1
    have hh : H y u v a.2 ≠ 0 := by
      intro hz
      rw [hz, G_zero] at hg
      exact hn hg.symm
    rw [dot_symm]
    simpa only [hg] using G_pos y u v hu hr _ hh
  unfold metric
  by_cases h₁ : a.1 = 0
  · have h₂ : a.2 ≠ 0 := fun hz => ha (Prod.ext h₁ hz)
    simpa [h₁, G_zero, dot] using h h₂
  · by_cases h₂ : a.2 = 0
    · simpa [h₂, H_zero, dot] using g h₁
    · exact add_pos (g h₁) (h h₂)

lemma fundamental (y : V) (u v : ℝ) (hd : detG y u v ≠ 0) (a b : W) :
    metric y u v (J y u v a) b = dot a.1 b.2 - dot a.2 b.1 := by
  simp only [metric, J, G_neg, dot_neg_left,
    (inverses y u v hd a.2).1, (inverses y u v hd a.1).2]
  ring

lemma energy_line (y a : V) : HasDerivAt (fun s : ℝ => energy (y + s • a)) (dot y a) 0 := by
  have h₁ : HasDerivAt (fun s : ℝ => y.1 + s * a.1) a.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a.1).const_add y.1
  have h₂ : HasDerivAt (fun s : ℝ => y.2 + s * a.2) a.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a.2).const_add y.2
  convert ((h₁.mul h₁).add (h₂.mul h₂)).div_const 2 using 1 <;> first | rfl | (simp [dot]; ring)

lemma first_line (y a : V) : HasDerivAt (fun s : ℝ => (y + s • a).1) a.1 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a.1).const_add y.1

lemma second_line (y a : V) : HasDerivAt (fun s : ℝ => (y + s • a).2) a.2 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a.2).const_add y.2

lemma profile_line (f : ℝ → ℝ) (y a : V) (d : ℝ) (hf : HasDerivAt f d (energy y)) :
    HasDerivAt (fun s : ℝ => f (energy (y + s • a))) (d * dot y a) 0 :=
  hf.comp_of_eq 0 (energy_line y a) (by simp)

lemma column_line (f g : ℝ → ℝ) (y a b : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    along (column f g b) y a =
      (d * dot y a * b.1 +
        (e * dot y a * dot y b + g (energy y) * dot a b) * y.1 +
        g (energy y) * dot y b * a.1,
       d * dot y a * b.2 +
        (e * dot y a * dot y b + g (energy y) * dot a b) * y.2 +
        g (energy y) * dot y b * a.2) := by
  have hdot : HasDerivAt (fun s : ℝ => dot (y + s • a) b) (dot a b) 0 :=
    ((first_line y a).mul_const b.1).add ((second_line y a).mul_const b.2)
  have hprod := (profile_line g y a e hg).mul hdot
  have h₁ := ((profile_line f y a d hf).mul_const b.1).add (hprod.mul (first_line y a))
  have h₂ := ((profile_line f y a d hf).mul_const b.2).add (hprod.mul (second_line y a))
  unfold along
  simpa [column, G, add_comm, add_left_comm, add_assoc] using (h₁.prodMk h₂).deriv

lemma bracket_formula (f g : ℝ → ℝ) (y : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y)) :
    bracket f g y =
      (-y.2 * (f (energy y) * d + (2 * energy y * d - f (energy y)) * g (energy y)),
        y.1 * (f (energy y) * d + (2 * energy y * d - f (energy y)) * g (energy y))) := by
  unfold bracket
  rw [column_line _ _ _ _ _ _ _ hf hg, column_line _ _ _ _ _ _ _ hf hg]
  simp only [column]
  generalize hu : f (energy y) = u
  generalize hv : g (energy y) = v
  apply Prod.ext <;> simp only [G, energy, dot, Prod.fst_sub, Prod.snd_sub] <;> ring

lemma bracket_iff (f g : ℝ → ℝ) (y : V) (d e : ℝ)
    (hf : HasDerivAt f d (energy y)) (hg : HasDerivAt g e (energy y))
    (hu : 0 < f (energy y)) :
    bracket f g y = 0 ↔ y = 0 ∨
      (2 * energy y * d - f (energy y) ≠ 0 ∧
        g (energy y) = prescription (energy y) (f (energy y)) d) := by
  rw [bracket_formula f g y d e hf hg]
  set t := energy y
  set u := f t
  set v := g t
  set k := 2*t*d-u
  change 0 < u at hu
  constructor
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · right
      have hzero : u*d+k*v = 0 := by
        have h₁ : -y.2 * (u*d+k*v) = 0 := congrArg Prod.fst h
        have h₂ : y.1 * (u*d+k*v) = 0 := congrArg Prod.snd h
        by_contra hc
        exact hy (Prod.ext ((mul_eq_zero.mp h₂).resolve_right hc)
          (neg_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hc)))
      have hk : k ≠ 0 := by
        intro hk
        have hd : d = 0 := by
          rw [hk, zero_mul, add_zero, mul_eq_zero] at hzero
          exact hzero.resolve_left hu.ne'
        dsimp [k] at hk
        simp [hd, hu.ne'] at hk
      refine ⟨hk, (eq_div_iff hk).2 ?_⟩
      linarith only [hzero]
  · rintro (rfl | ⟨hk, hv⟩)
    · apply Prod.ext <;> simp
    · have hzero : u*d+k*v = 0 := by
        have hv' : v*k = -u*d := (eq_div_iff hk).1 hv
        linarith only [hv']
      exact Prod.ext (by simp [hzero]) (by simp [hzero])

lemma radial_prescribed (y : V) (u d : ℝ) (hk : 2 * energy y * d - u ≠ 0) :
    radial y u (prescription (energy y) u d) = -(u^2) / (2 * energy y * d - u) := by
  unfold radial prescription
  field_simp [hk]
  ring

lemma radial_criterion (y : V) (u d : ℝ) (hu : 0 < u) (hk : 2 * energy y * d - u ≠ 0) :
    0 < radial y u (prescription (energy y) u d) ↔ 2 * energy y * d < u := by
  rw [radial_prescribed y u d hk]
  have hnum : -(u^2) < 0 := neg_neg_of_pos (pow_pos hu 2)
  constructor
  · intro h
    rcases (div_pos_iff.mp h) with hpos | hneg
    · exact (not_lt_of_ge hnum.le hpos.1).elim
    · exact sub_neg.mp hneg.2
  · intro h
    exact div_pos_of_neg_of_neg hnum (sub_neg.mpr h)

lemma det_prescribed_ne_zero (y : V) (u d : ℝ) (hu : u ≠ 0)
    (hk : 2 * energy y * d - u ≠ 0) : detG y u (prescription (energy y) u d) ≠ 0 := by
  rw [det_factor, radial_prescribed y u d hk]
  exact mul_ne_zero hu (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hu)) hk)

lemma prescribed_derivative (y a : V) (u d : ℝ) (hu : u ≠ 0)
    (hk : 2 * energy y * d - u ≠ 0) :
    H y u (prescription (energy y) u d) a =
      ((a.1*u-y.1*(d*dot y a))/u^2, (a.2*u-y.2*(d*dot y a))/u^2) := by
  let v := prescription (energy y) u d
  let b : V := ((a.1*u-y.1*(d*dot y a))/u^2, (a.2*u-y.2*(d*dot y a))/u^2)
  have hd : detG y u v ≠ 0 := det_prescribed_ne_zero y u d hu hk
  have hg : G y u v b = a := by
    apply Prod.ext <;> simp only [G, v, b, prescription, dot]
    all_goals
      generalize hden : 2 * energy y * d - u = k at hk ⊢
      field_simp [hu, hk]
      rw [← hden]
      simp only [energy, dot]
      ring
  change H y u v a = b
  rw [← hg]
  exact (inverses y u v hd b).2

lemma imag_line (f : ℝ → ℝ) (y a : V) (d : ℝ) (hf : HasDerivAt f d (energy y))
    (hu : f (energy y) ≠ 0) (hk : 2 * energy y * d - f (energy y) ≠ 0) :
    HasDerivAt (fun s : ℝ => imag f (y + s • a))
      (H y (f (energy y)) (prescription (energy y) (f (energy y)) d) a) 0 := by
  rw [prescribed_derivative y a _ d hu hk]
  have hu₀ : f (energy (y + (0 : ℝ) • a)) ≠ 0 := by simpa using hu
  have h₁ := (first_line y a).div (profile_line f y a d hf) hu₀
  have h₂ := (second_line y a).div (profile_line f y a d hf) hu₀
  simpa [imag] using h₁.prodMk h₂

lemma tangent_bijective (y : V) (u v : ℝ) (hd : detG y u v ≠ 0) :
    Function.Bijective (tangent y u v) := by
  let inv : W → W := fun a => (a.1, G y u v a.2)
  have hl : Function.LeftInverse inv (tangent y u v) := by
    intro a
    exact Prod.ext rfl (inverses y u v hd a.2).1
  have hr : Function.RightInverse inv (tangent y u v) := by
    intro a
    exact Prod.ext rfl (inverses y u v hd a.2).2
  exact ⟨hl.injective, hr.surjective⟩

lemma tangent_intertwines (y : V) (u v : ℝ) (hd : detG y u v ≠ 0) (a : W) :
    tangent y u v (J y u v a) = standard (tangent y u v a) :=
  Prod.ext rfl (inverses y u v hd a.1).2

lemma G_one_zero (y a : V) : G y 1 0 a = a := by
  simp [G]

lemma H_one_zero (y a : V) : H y 1 0 a = a := by
  simp [H, detG]

end OMA.Aux_mo_161453

open OMA.S_mo_161453 OMA.Aux_mo_161453 in
theorem OMA.solution : type_of% @OMA.S_mo_161453.main := by
  refine ⟨?_, bracket_iff, ?_, ?_, ?_⟩
  · intro y u v hu hr
    have hd : 0 < detG y u v := by rw [det_factor]; exact mul_pos hu hr
    refine ⟨hd, inverses y u v hd.ne', metric_pos y u v hu hr hd.ne', ?_⟩
    intro a b
    refine ⟨?_, ?_, ?_, fundamental y u v hd.ne' a b⟩
    · unfold metric
      rw [dot_G_symm y u v a.1 b.1, dot_H_symm y u v a.2 b.2]
    · apply Prod.ext
      · exact congrArg Neg.neg (inverses y u v hd.ne' a.1).2
      · change G y u v (-H y u v a.2) = -a.2
        rw [G_neg, (inverses y u v hd.ne' a.2).1]
    · rw [fundamental y u v hd.ne']
      change dot a.1 (G y u v b.1) - dot a.2 (-H y u v b.2) = metric y u v a b
      rw [dot_neg_right, sub_neg_eq_add, dot_symm a.1, dot_symm a.2,
        dot_G_symm y u v b.1 a.1, dot_H_symm y u v b.2 a.2]
      rfl
  · intro f y d v hf hu hk hv
    subst v
    have hd := det_prescribed_ne_zero y (f (energy y)) d hu.ne' hk
    exact ⟨radial_criterion y _ d hu hk, fun a => imag_line f y a d hf hu.ne' hk,
      tangent_bijective y _ _ hd, tangent_intertwines y _ _ hd⟩
  · intro y
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using (hasDerivAt_id (energy y)).const_mul (2 : ℝ)
    · unfold energy dot
      ring
    · rintro rfl
      norm_num [energy, dot]
    · intro hy
      have ht : 0 < energy y := div_pos (norm_pos y hy) (by norm_num)
      have hk : 2 * energy y * 2 - 2 * energy y ≠ 0 := by
        exact ne_of_gt (by linarith)
      refine ⟨hk, ?_, ?_, ?_⟩
      · unfold prescription
        apply (div_eq_iff hk).2
        ring
      · unfold radial
        linarith
      · unfold radial
        ring
  · intro y
    refine ⟨hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
    · simp [prescription]
    · simp [radial]
    · funext a
      simp only [J, standard, G_one_zero, H_one_zero]
    · intro a b
      simp only [metric, G_one_zero, H_one_zero]
