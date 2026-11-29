import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# An averaging inequality with a cut-off weight

Step H1 of reduction R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of Erdős
142 (reduction by @LordMike): for real functions f, φ, v on ZMod N with 0 ≤ φ ≤ 1 and v ≥ 0, ε ≥ 0
and a ≥ exp(-p): if exp(-P) < 𝔼 ((if b then 1 + φ (f/a - 1) else 1) - (1 + ε)) v, then exp(-(p +
P)) ≤ 𝔼 (f - (1 + ε) a) φ v. Elementary.

Proof. if b is false the hypothesis reads exp(-P) < -ε 𝔼 v ≤ 0, which is impossible. If b is true,
a times the integrand of the hypothesis is (φ (f - a) - ε a) v, and the integrand of the
conclusion exceeds it by ε a (1 - φ) v ≥ 0; so the conclusion's average is at least a exp(-P) ≥
exp(-p) exp(-P).
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N _ p P ε a f φ v b hε ha hφ hv h
  have hep : 0 < Real.exp (-p) := Real.exp_pos _
  have ha0 : 0 < a := lt_of_lt_of_le hep ha
  have heP : 0 < Real.exp (-P) := Real.exp_pos _
  cases b with
  | false =>
    exfalso
    have h' : Real.exp (-P)
        < Finset.univ.expect (fun z : ZMod N => ((1 : ℝ) - (1 + ε)) * v z) := h
    have h0 : 0 ≤ Finset.univ.expect (fun z : ZMod N => -(((1 : ℝ) - (1 + ε)) * v z)) :=
      Finset.expect_nonneg (fun z _ => by nlinarith [mul_nonneg hε (hv z)])
    rw [Finset.expect_neg_distrib] at h0
    linarith
  | true =>
    have h' : Real.exp (-P)
        < Finset.univ.expect (fun z : ZMod N => ((1 + φ z * (f z / a - 1)) - (1 + ε)) * v z) := h
    have key : a * Finset.univ.expect
          (fun z : ZMod N => ((1 + φ z * (f z / a - 1)) - (1 + ε)) * v z)
        ≤ Finset.univ.expect (fun z : ZMod N => (f z - (1 + ε) * a) * (φ z * v z)) := by
      rw [Finset.mul_expect]
      apply Finset.expect_le_expect
      intro z _
      have h2 := (hφ z).2
      have e : a * (((1 + φ z * (f z / a - 1)) - (1 + ε)) * v z)
          = (φ z * (f z - a) - ε * a) * v z := by
        field_simp
        ring
      rw [e]
      nlinarith [mul_nonneg (mul_nonneg hε ha0.le) (mul_nonneg (sub_nonneg.mpr h2) (hv z))]
    have e2 : Real.exp (-(p + P)) = Real.exp (-p) * Real.exp (-P) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e2]
    calc Real.exp (-p) * Real.exp (-P) ≤ a * Real.exp (-P) :=
          mul_le_mul_of_nonneg_right ha heP.le
      _ ≤ a * Finset.univ.expect
            (fun z : ZMod N => ((1 + φ z * (f z / a - 1)) - (1 + ε)) * v z) :=
          mul_le_mul_of_nonneg_left h'.le ha0.le
      _ ≤ _ := key
