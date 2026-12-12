import OMAStatements.S_mo_161453
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_161453

namespace OMA.X161453

theorem detG_eq (y : V) (u v : ℝ) : detG y u v = u * radial y u v := by
  simp only [detG, radial, energy, dot]; ring

theorem GH (y : V) (u v : ℝ) (hD : detG y u v ≠ 0) (a : V) : G y u v (H y u v a) = a := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨a1, a2⟩ := a
  simp only [G, H, dot]
  ext <;> dsimp only <;> field_simp <;> simp only [detG, dot] <;> ring

theorem HG (y : V) (u v : ℝ) (hD : detG y u v ≠ 0) (a : V) : H y u v (G y u v a) = a := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨a1, a2⟩ := a
  simp only [G, H, dot]
  ext <;> dsimp only <;> field_simp <;> simp only [detG, dot] <;> ring

theorem qpos (u v y1 y2 b1 b2 c : ℝ) (hu : 0 < u) (hR : 0 < u + v * (y1 ^ 2 + y2 ^ 2))
    (hc : c ^ 2 ≤ (y1 ^ 2 + y2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) :
    0 ≤ u * (b1 ^ 2 + b2 ^ 2) + v * c ^ 2 ∧
      (0 < b1 ^ 2 + b2 ^ 2 → 0 < u * (b1 ^ 2 + b2 ^ 2) + v * c ^ 2) := by
  rcases le_or_gt 0 v with hv | hv
  · constructor
    · positivity
    · intro hb; have := mul_nonneg hv (sq_nonneg c); nlinarith
  · have h1 : v * c ^ 2 ≥ v * ((y1 ^ 2 + y2 ^ 2) * (b1 ^ 2 + b2 ^ 2)) :=
      mul_le_mul_of_nonpos_left hc hv.le
    have h2 : 0 ≤ b1 ^ 2 + b2 ^ 2 := by positivity
    constructor
    · nlinarith
    · intro hb; nlinarith

theorem dotG (y : V) (u v : ℝ) (b : V) :
    dot (G y u v b) b = u * (b.1 ^ 2 + b.2 ^ 2) + v * (y.1 * b.1 + y.2 * b.2) ^ 2 := by
  simp only [G, dot]; ring

theorem dotH (y : V) (u v : ℝ) (b : V) :
    dot (H y u v b) b = (u * (b.1 ^ 2 + b.2 ^ 2) + v * (y.2 * b.1 - y.1 * b.2) ^ 2) /
      detG y u v := by
  simp only [H, dot]; ring

theorem metric_pos (y : V) (u v : ℝ) (hu : 0 < u) (hR : 0 < radial y u v) (a : W)
    (ha : a ≠ 0) : 0 < metric y u v a a := by
  have hR' : 0 < u + v * (y.1 ^ 2 + y.2 ^ 2) := by
    simp only [radial, energy, dot] at hR; nlinarith
  have hD : 0 < detG y u v := by rw [detG_eq]; positivity
  have c1 : (y.1 * a.1.1 + y.2 * a.1.2) ^ 2 ≤ (y.1 ^ 2 + y.2 ^ 2) * (a.1.1 ^ 2 + a.1.2 ^ 2) := by
    nlinarith [sq_nonneg (y.1 * a.1.2 - y.2 * a.1.1)]
  have c2 : (y.2 * a.2.1 - y.1 * a.2.2) ^ 2 ≤ (y.1 ^ 2 + y.2 ^ 2) * (a.2.1 ^ 2 + a.2.2 ^ 2) := by
    nlinarith [sq_nonneg (y.1 * a.2.1 + y.2 * a.2.2)]
  have q1 := qpos u v y.1 y.2 a.1.1 a.1.2 _ hu hR' c1
  have q2 := qpos u v y.1 y.2 a.2.1 a.2.2 _ hu hR' c2
  simp only [metric]
  rw [dotG, dotH]
  have hne : 0 < a.1.1 ^ 2 + a.1.2 ^ 2 ∨ 0 < a.2.1 ^ 2 + a.2.2 ^ 2 := by
    by_contra hc
    push Not at hc
    apply ha
    obtain ⟨⟨a11, a12⟩, ⟨a21, a22⟩⟩ := a
    dsimp only at hc
    have e1 : a11 = 0 := by nlinarith [sq_nonneg a11, sq_nonneg a12]
    have e2 : a12 = 0 := by nlinarith [sq_nonneg a11, sq_nonneg a12]
    have e3 : a21 = 0 := by nlinarith [sq_nonneg a21, sq_nonneg a22]
    have e4 : a22 = 0 := by nlinarith [sq_nonneg a21, sq_nonneg a22]
    subst e1 e2 e3 e4; rfl
  rcases hne with h | h
  · have := q1.2 h
    have : 0 ≤ (u * (a.2.1 ^ 2 + a.2.2 ^ 2) + v * (y.2 * a.2.1 - y.1 * a.2.2) ^ 2) / detG y u v :=
      div_nonneg q2.1 hD.le
    linarith
  · have := q2.2 h
    have : 0 < (u * (a.2.1 ^ 2 + a.2.2 ^ 2) + v * (y.2 * a.2.1 - y.1 * a.2.2) ^ 2) / detG y u v :=
      div_pos this hD
    linarith [q1.1]

theorem G_neg (y : V) (u v : ℝ) (a : V) : G y u v (-a) = -G y u v a := by
  simp only [G, dot, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]; ext <;> dsimp only <;> ring

theorem H_neg (y : V) (u v : ℝ) (a : V) : H y u v (-a) = -H y u v a := by
  simp only [H, Prod.fst_neg, Prod.snd_neg, Prod.neg_mk]; ext <;> dsimp only <;> ring

theorem dot_neg (a b : V) : dot (-a) b = -dot a b := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

theorem dot_neg' (a b : V) : dot a (-b) = -dot a b := by
  simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

theorem dot_G_symm (y : V) (u v : ℝ) (a b : V) : dot a (G y u v b) = dot (G y u v a) b := by
  simp only [G, dot]; ring

theorem dot_H_symm (y : V) (u v : ℝ) (a b : V) : dot a (H y u v b) = dot (H y u v a) b := by
  simp only [H, dot]; ring

theorem part1 : ∀ (y : V) (u v : ℝ), 0 < u → 0 < radial y u v →
      0 < detG y u v ∧
      (∀ a, G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a) ∧
      (∀ a, a ≠ 0 → 0 < metric y u v a a) ∧
      (∀ a b, metric y u v a b = metric y u v b a ∧
        J y u v (J y u v a) = -a ∧
        metric y u v (J y u v a) (J y u v b) = metric y u v a b ∧
        metric y u v (J y u v a) b = dot a.1 b.2 - dot a.2 b.1) := by
  intro y u v hu hR
  have hD : 0 < detG y u v := by rw [detG_eq]; positivity
  have hD' := hD.ne'
  refine ⟨hD, fun a => ⟨GH y u v hD' a, HG y u v hD' a⟩, metric_pos y u v hu hR, ?_⟩
  intro a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [metric, G, H, dot]; ring
  · simp only [J]
    rw [G_neg, GH y u v hD', HG y u v hD']
    rfl
  · simp only [metric, J]
    rw [G_neg, GH y u v hD', HG y u v hD', dot_neg, dot_neg', neg_neg, dot_G_symm,
      dot_H_symm]
    ring
  · simp only [metric, J]
    rw [G_neg, GH y u v hD', HG y u v hD']
    simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring

theorem hd_lin (c0 c1 : ℝ) : HasDerivAt (fun s : ℝ => c0 + s * c1) c1 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const c1).const_add c0

theorem hasDerivAt_energy (y a : V) :
    HasDerivAt (fun s : ℝ => energy (y + s • a)) (dot y a) 0 := by
  have h : (fun s : ℝ => energy (y + s • a)) =
      fun s => energy y + (dot y a * s + energy a * s ^ 2) := by
    funext s
    simp only [energy, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h]
  have := (((hasDerivAt_id (0:ℝ)).const_mul (dot y a)).add
    ((hasDerivAt_pow 2 (0:ℝ)).const_mul (energy a))).const_add (energy y)
  exact this.congr_deriv (by simp)

theorem along_col (f g : ℝ → ℝ) (y a e : V) (d d' : ℝ) (hf : HasDerivAt f d (energy y))
    (hg : HasDerivAt g d' (energy y)) :
    along (column f g e) y a =
      (d * dot y a * e.1 + (d' * dot y a * dot y e * y.1 +
          g (energy y) * (dot a e * y.1 + dot y e * a.1)),
       d * dot y a * e.2 + (d' * dot y a * dot y e * y.2 +
          g (energy y) * (dot a e * y.2 + dot y e * a.2))) := by
  have hE := hasDerivAt_energy y a
  have hE0 : energy (y + (0:ℝ) • a) = energy y := by simp
  have hfE : HasDerivAt (fun s : ℝ => f (energy (y + s • a))) (d * dot y a) 0 := by
    have hf' : HasDerivAt f d (energy (y + (0:ℝ) • a)) := by rw [hE0]; exact hf
    exact hf'.comp (0:ℝ) hE
  have hgE : HasDerivAt (fun s : ℝ => g (energy (y + s • a))) (d' * dot y a) 0 := by
    have hg' : HasDerivAt g d' (energy (y + (0:ℝ) • a)) := by rw [hE0]; exact hg
    exact hg'.comp (0:ℝ) hE
  have hdot : HasDerivAt (fun s : ℝ => dot (y + s • a) e) (dot a e) 0 := by
    have : (fun s : ℝ => dot (y + s • a) e) = fun s => dot y e + s * dot a e := by
      funext s; simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring
    rw [this]; exact hd_lin _ _
  have hz1 : HasDerivAt (fun s : ℝ => (y + s • a).1) a.1 0 := by
    have : (fun s : ℝ => (y + s • a).1) = fun s => y.1 + s * a.1 := by
      funext s; simp
    rw [this]; exact hd_lin _ _
  have hz2 : HasDerivAt (fun s : ℝ => (y + s • a).2) a.2 0 := by
    have : (fun s : ℝ => (y + s • a).2) = fun s => y.2 + s * a.2 := by
      funext s; simp
    rw [this]; exact hd_lin _ _
  have h1 := (hfE.mul_const e.1).add ((hgE.mul hdot).mul hz1)
  have h2 := (hfE.mul_const e.2).add ((hgE.mul hdot).mul hz2)
  have hp := h1.prodMk h2
  unfold along
  have hfun : (fun s : ℝ => column f g e (y + s • a)) = fun s =>
      (f (energy (y + s • a)) * e.1 + g (energy (y + s • a)) * dot (y + s • a) e * (y + s • a).1,
       f (energy (y + s • a)) * e.2 + g (energy (y + s • a)) * dot (y + s • a) e * (y + s • a).2) := by
    funext s; rfl
  rw [hfun]
  apply HasDerivAt.deriv
  apply hp.congr_deriv
  simp only [zero_smul, add_zero, Pi.mul_apply]
  ext <;> dsimp only <;> ring

theorem bracket_eq (f g : ℝ → ℝ) (y : V) (d d' : ℝ) (hf : HasDerivAt f d (energy y))
    (hg : HasDerivAt g d' (energy y)) :
    bracket f g y =
      ((d * (f (energy y) + 2 * energy y * g (energy y)) - g (energy y) * f (energy y)) * (-y.2),
       (d * (f (energy y) + 2 * energy y * g (energy y)) - g (energy y) * f (energy y)) * y.1) := by
  unfold bracket
  rw [along_col f g y _ (0, 1) d d' hf hg, along_col f g y _ (1, 0) d d' hf hg]
  simp only [column, G, dot, energy]
  ext <;> simp <;> ring

theorem part2 : ∀ (f g : ℝ → ℝ) (y : V) (d e : ℝ),
      HasDerivAt f d (energy y) → HasDerivAt g e (energy y) →
      0 < f (energy y) →
      (bracket f g y = 0 ↔ y = 0 ∨
        (2 * energy y * d - f (energy y) ≠ 0 ∧
          g (energy y) = prescription (energy y) (f (energy y)) d)) := by
  intro f g y d e hf hg hfpos
  rw [bracket_eq f g y d e hf hg]
  set F := f (energy y)
  set Gv := g (energy y)
  set E := energy y
  have key : d * (F + 2 * E * Gv) - Gv * F = 0 ↔
      (2 * E * d - F ≠ 0 ∧ Gv = prescription E F d) := by
    unfold prescription
    constructor
    · intro h
      have hk : 2 * E * d - F ≠ 0 := by
        intro hk
        have : d * F = 0 := by linear_combination h - Gv * hk
        rcases mul_eq_zero.1 this with h0 | h0
        · rw [h0] at hk; linarith
        · linarith
      refine ⟨hk, ?_⟩
      rw [eq_div_iff hk]
      linear_combination h
    · rintro ⟨hk, h⟩
      have h2 : Gv * (2 * E * d - F) = -F * d := by rw [h, div_mul_cancel₀ _ hk]
      linear_combination h2
  rw [← key]
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    by_cases hc : d * (F + 2 * E * Gv) - Gv * F = 0
    · exact Or.inr hc
    · left
      have a1 : -y.2 = 0 := (mul_eq_zero.1 h1).resolve_left hc
      have a2 : y.1 = 0 := (mul_eq_zero.1 h2).resolve_left hc
      ext
      · exact a2
      · simpa using a1
  · rintro (h | h)
    · subst h; simp
    · rw [h]; simp

theorem prescription_radial (y : V) (F d : ℝ) (hF : 0 < F) (hk : 2 * energy y * d - F ≠ 0) :
    radial y F (prescription (energy y) F d) = -F ^ 2 / (2 * energy y * d - F) := by
  unfold radial prescription
  field_simp
  ring

theorem part3 : ∀ (f : ℝ → ℝ) (y : V) (d v : ℝ), HasDerivAt f d (energy y) →
      0 < f (energy y) → 2 * energy y * d - f (energy y) ≠ 0 →
      v = prescription (energy y) (f (energy y)) d →
      (0 < radial y (f (energy y)) v ↔ 2 * energy y * d < f (energy y)) ∧
      (∀ a : V, HasDerivAt (fun s : ℝ => imag f (y + s • a))
        (H y (f (energy y)) v a) 0) ∧
      Function.Bijective (tangent y (f (energy y)) v) ∧
      (∀ a, tangent y (f (energy y)) v (J y (f (energy y)) v a) =
        standard (tangent y (f (energy y)) v a)) := by
  intro f y d v hf hfpos hk hv
  have hrad := prescription_radial y (f (energy y)) d hfpos hk
  rw [← hv] at hrad
  set F := f (energy y) with hFdef
  have hD : detG y F v ≠ 0 := by
    rw [detG_eq, hrad]
    have : F ^ 2 ≠ 0 := by positivity
    have := div_ne_zero (neg_ne_zero.2 this) hk
    exact mul_ne_zero hfpos.ne' this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrad]
    have hF2 : 0 < F ^ 2 := by positivity
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have hk' : 0 < 2 * energy y * d - F := lt_of_le_of_ne (by linarith) (Ne.symm hk)
      have : -F ^ 2 / (2 * energy y * d - F) < 0 := div_neg_of_neg_of_pos (by linarith) hk'
      linarith
    · intro h
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · intro a
    have hE := hasDerivAt_energy y a
    have hE0 : energy (y + (0:ℝ) • a) = energy y := by simp
    have hfE : HasDerivAt (fun s : ℝ => f (energy (y + s • a))) (d * dot y a) 0 := by
      have hf' : HasDerivAt f d (energy (y + (0:ℝ) • a)) := by rw [hE0]; exact hf
      exact hf'.comp (0:ℝ) hE
    have hz1 : HasDerivAt (fun s : ℝ => (y + s • a).1) a.1 0 := by
      have : (fun s : ℝ => (y + s • a).1) = fun s => y.1 + s * a.1 := by
        funext s; simp
      rw [this]; exact hd_lin _ _
    have hz2 : HasDerivAt (fun s : ℝ => (y + s • a).2) a.2 0 := by
      have : (fun s : ℝ => (y + s • a).2) = fun s => y.2 + s * a.2 := by
        funext s; simp
      rw [this]; exact hd_lin _ _
    have hne : f (energy (y + (0:ℝ) • a)) ≠ 0 := by rw [hE0]; exact hfpos.ne'
    have hp := (hz1.div hfE hne).prodMk (hz2.div hfE hne)
    have hfun : (fun s : ℝ => imag f (y + s • a)) = fun s =>
        ((y + s • a).1 / f (energy (y + s • a)), (y + s • a).2 / f (energy (y + s • a))) := by
      funext s; rfl
    rw [hfun]
    apply hp.congr_deriv
    have key : ∀ w, G y F v w = a → H y F v a = w := fun w hw => by rw [← hw, HG y F v hD]
    simp only [zero_smul, add_zero]
    rw [← hFdef]
    symm
    apply key
    have hF0 : F ≠ 0 := hfpos.ne'
    have hrel : v * (F - d * (y.1 * y.1 + y.2 * y.2)) = F * d := by
      rw [hv, prescription, div_mul_eq_mul_div, div_eq_iff hk]
      simp only [energy, dot]; ring
    simp only [G, dot]
    ext <;> dsimp only <;> field_simp
    · linear_combination (y.1 * (y.1 * a.1 + y.2 * a.2)) * hrel
    · linear_combination (y.2 * (y.1 * a.1 + y.2 * a.2)) * hrel
  · constructor
    · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
      simp only [tangent, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have : a2 = b2 := by rw [← GH y F v hD a2, h2, GH y F v hD b2]
      rw [h1, this]
    · rintro ⟨c1, c2⟩
      refine ⟨(c1, G y F v c2), ?_⟩
      simp only [tangent, HG y F v hD c2]
  · intro a
    simp only [tangent, J, standard, HG y F v hD]

theorem part4 : ∀ y : V, HasDerivAt (fun t : ℝ => 2*t) 2 (energy y) ∧
      2 * energy y = y.1^2 + y.2^2 ∧
      (y = 0 → 2 * energy y = 0) ∧
      (y ≠ 0 → 2 * energy y * 2 - 2 * energy y ≠ 0 ∧
        prescription (energy y) (2 * energy y) 2 = -2 ∧
        radial y (2 * energy y) (-2) < 0 ∧ radial y (2 * energy y) (-1) = 0) := by
  intro y
  have hE : 2 * energy y = y.1 ^ 2 + y.2 ^ 2 := by simp only [energy, dot]; ring
  refine ⟨?_, hE, ?_, ?_⟩
  · simpa using (hasDerivAt_id (energy y)).const_mul (2:ℝ)
  · rintro rfl; simp [energy, dot]
  · intro hy
    have hpos : 0 < y.1 ^ 2 + y.2 ^ 2 := by
      by_contra hc
      push Not at hc
      apply hy
      have e1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
      have e2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
      ext
      · exact e1
      · exact e2
    have hE' : 0 < energy y := by linarith
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · unfold prescription
      have : 2 * energy y * 2 - 2 * energy y ≠ 0 := by linarith
      field_simp
      ring
    · unfold radial; linarith
    · unfold radial; ring

theorem part5 : ∀ y : V, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 (energy y) ∧
      prescription (energy y) 1 0 = 0 ∧ 0 < radial y 1 0 ∧
      J y 1 0 = standard ∧ ∀ a b, metric y 1 0 a b = dot a.1 b.1 + dot a.2 b.2 := by
  intro y
  refine ⟨hasDerivAt_const _ _, by simp [prescription], by simp [radial], ?_, ?_⟩
  · funext a
    simp [J, standard, G, H, detG]
  · intro a b
    simp [metric, G, H, detG]

end OMA.X161453

theorem OMA.solution : type_of% @OMA.S_mo_161453.main :=
  ⟨OMA.X161453.part1, OMA.X161453.part2, OMA.X161453.part3, OMA.X161453.part4,
    OMA.X161453.part5⟩
