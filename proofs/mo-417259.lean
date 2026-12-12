import OMAStatements.S_mo_417259
import Mathlib

namespace Pre0Mo417259

theorem key1 (c s ya yb za zb : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s)
    (he : c * ya + s * za = c * yb + s * zb)
    (hlt : s * yb - c * zb < s * ya - c * za) : yb < ya := by
  have key : yb - ya = s * ((s * yb - c * zb) - (s * ya - c * za)) +
      c * ((c * yb + s * zb) - (c * ya + s * za)) := by
    linear_combination (-(yb - ya)) * hcs
  have h2 : (c * yb + s * zb) - (c * ya + s * za) = 0 := by linarith
  have h3 : s * ((s * yb - c * zb) - (s * ya - c * za)) < 0 :=
    mul_neg_of_pos_of_neg hs (by linarith)
  rw [h2, mul_zero, add_zero] at key
  linarith

theorem key2 (c s ya yb w : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (hy : yb < ya) :
    s * yb - c * ((w - c * yb) / s) < s * ya - c * ((w - c * ya) / s) := by
  have hza : s * ((w - c * ya) / s) = w - c * ya := mul_div_cancel₀ _ hs.ne'
  have hzb : s * ((w - c * yb) / s) = w - c * yb := mul_div_cancel₀ _ hs.ne'
  generalize (w - c * ya) / s = za at hza ⊢
  generalize (w - c * yb) / s = zb at hzb ⊢
  apply lt_of_mul_lt_mul_left _ hs.le
  have e1 : s * (s * yb - c * zb) = yb - c * w := by
    linear_combination (-c) * hzb + yb * hcs
  have e2 : s * (s * ya - c * za) = ya - c * w := by
    linear_combination (-c) * hza + ya * hcs
  rw [e1, e2]
  linarith

end Pre0Mo417259

theorem OMA.solution : type_of% @OMA.S_mo_417259.main := by
  intro X _ _ P Q p q c s hcs hs hP hQ hp hq hp' hq'
  constructor
  · rintro ⟨h, F, hF, h1, h2, h3, h4⟩
    have x1 : ∀ a, (F a).1 = (P a).1 := fun a => congrArg Prod.fst (h1 a)
    have y1 : ∀ a, (F a).2.1 = (P a).2 := fun a => congrArg Prod.snd (h1 a)
    have x2 : ∀ a, (F a).1 = (Q (h a)).1 := fun a => congrArg Prod.fst (h2 a)
    have y2 : ∀ a, c * (F a).2.1 + s * (F a).2.2 = (Q (h a)).2 := fun a =>
      congrArg Prod.snd (h2 a)
    refine ⟨h, ?_, ?_, ?_⟩
    · intro a
      rw [← x1 a, ← x2 a]
    · intro a b hab
      have hz := h3 a b hab
      have e : (F a).2.1 = (F b).2.1 := by rw [y1, y1, hp a b hab]
      rw [← y2 a, ← y2 b, e]
      nlinarith
    · intro a b hab
      have hlt := h4 a b hab
      have eQ := hq _ _ hab
      have he : c * (F a).2.1 + s * (F a).2.2 = c * (F b).2.1 + s * (F b).2.2 := by
        rw [y2, y2, eQ]
      rw [← y1 a, ← y1 b]
      exact Pre0Mo417259.key1 c s _ _ _ _ hcs hs he hlt
  · rintro ⟨h, g1, g2, g3⟩
    have hQh : Continuous fun a => Q (h a) := hQ.comp h.continuous
    have hcont : Continuous (fun a : X =>
        (((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s)) : ℝ × (ℝ × ℝ))) :=
      hP.fst.prodMk (hP.snd.prodMk ((hQh.snd.sub (continuous_const.mul hP.snd)).div_const s))
    have hinj : Function.Injective (fun a : X =>
        (((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s)) : ℝ × (ℝ × ℝ))) := by
      intro a b hab
      by_contra hne
      have e1 : (P a).1 = (P b).1 := congrArg (fun t : ℝ × (ℝ × ℝ) => t.1) hab
      have e2 : (P a).2 = (P b).2 := congrArg (fun t : ℝ × (ℝ × ℝ) => t.2.1) hab
      have e3 : ((Q (h a)).2 - c * (P a).2) / s = ((Q (h b)).2 - c * (P b).2) / s :=
        congrArg (fun t : ℝ × (ℝ × ℝ) => t.2.2) hab
      have e4' : (Q (h a)).2 - c * (P a).2 = (Q (h b)).2 - c * (P b).2 :=
        (div_left_inj' hs.ne').mp e3
      have eP : P a = P b := Prod.ext e1 e2
      rcases hp' a b hne eP with hh | hh
      · have := g2 a b hh
        rw [e2] at e4'
        linarith
      · have := g2 b a hh
        rw [e2] at e4'
        linarith
    refine ⟨h, fun a => ((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s)),
      (hcont.isClosedEmbedding hinj).isEmbedding, fun a => rfl, ?_, ?_, ?_⟩
    · intro a
      refine Prod.ext (g1 a) ?_
      show c * (P a).2 + s * (((Q (h a)).2 - c * (P a).2) / s) = (Q (h a)).2
      rw [mul_div_cancel₀ _ hs.ne']
      ring
    · intro a b hab
      show ((Q (h b)).2 - c * (P b).2) / s < ((Q (h a)).2 - c * (P a).2) / s
      rw [hp a b hab]
      have := g2 a b hab
      gcongr
    · intro a b hab
      show s * (P b).2 - c * (((Q (h b)).2 - c * (P b).2) / s) <
        s * (P a).2 - c * (((Q (h a)).2 - c * (P a).2) / s)
      rw [hq _ _ hab]
      exact Pre0Mo417259.key2 c s _ _ _ hcs hs (g3 a b hab)
