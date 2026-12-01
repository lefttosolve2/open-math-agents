import OMAStatements.S_mo_310887
import Mathlib

private lemma rootGap (h D : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h0 : h 0 = 0) (hn : ∀ t, 0 ≤ h t)
    (H : ∀ t d, h t + D t * d + a^2 * d^2 ≤ h (t+d) ∧
      h (t+d) ≤ h t + D t * d + b^2 * d^2)
    (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    a * (1-r) ≤ Real.sqrt (h 1) - Real.sqrt (h r) ∧
    Real.sqrt (h 1) - Real.sqrt (h r) ≤ b * (1-r) := by
  have hs := Real.sq_sqrt (hn r)
  have he := Real.sq_sqrt (hn 1)
  have hu := le_trans (hn _) (H r (-(D r) / (2*b^2))).2
  field_simp at hu
  have hsq : (D r)^2 ≤ (2 * b * Real.sqrt (h r))^2 := by
    nlinarith [hs, mul_nonneg (sq_nonneg b) (hn r), mul_pos hb hb]
  have hDu : D r ≤ 2 * b * Real.sqrt (h r) :=
    le_of_sq_le_sq hsq (by positivity)
  have hDl : 2*a*Real.sqrt (h r) ≤ D r := by
    rcases hr.1.eq_or_lt with hz | hp
    · subst r
      simp [h0] at hsq ⊢
      nlinarith
    · have hl := (H r (-r)).1
      simp [h0] at hl
      have aux : r * (2*a*Real.sqrt (h r)) ≤ r * D r := by
        nlinarith [sq_nonneg (Real.sqrt (h r) - a*r)]
      exact (mul_le_mul_iff_right₀ hp).mp aux
  have hp : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  obtain ⟨L,U⟩ := H r (1-r)
  rw [show r + (1-r) = 1 by ring] at L U
  have L' : (Real.sqrt (h r) + a*(1-r))^2 ≤ (Real.sqrt (h 1))^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hDl hp]
  have U' : (Real.sqrt (h 1))^2 ≤ (Real.sqrt (h r) + b*(1-r))^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hDu hp]
  constructor
  · have hx := le_of_sq_le_sq L' (Real.sqrt_nonneg _)
    linarith
  · have hx := le_of_sq_le_sq U' (by positivity)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_310887.main := by
  intro E _ _ f p α β ha hab hm hd H y z r s hy hz hr hs hin hout
  let A := Real.sqrt (α/2)
  let B := Real.sqrt (β/2)
  have hA : 0 < A := Real.sqrt_pos.2 (by linarith)
  have hB : 0 < B := Real.sqrt_pos.2 (by linarith)
  have eA : A^2 = α/2 := Real.sq_sqrt (by linarith)
  have eB : B^2 = β/2 := Real.sq_sqrt (by linarith)
  let F := fun x : E => Real.sqrt (f x - f 0)
  have bounds (v : E) (hv : v ≠ 0) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      A*‖v‖*(1-t) ≤ F v - F (t • v) ∧ F v - F (t • v) ≤ B*‖v‖*(1-t) := by
    have hvp := norm_pos_iff.mpr hv
    have hh := rootGap (fun u : ℝ => f (u • v) - f 0) (fun u => p (u • v) v)
      (A*‖v‖) (B*‖v‖) (mul_pos hA hvp) (mul_pos hB hvp) (by simp)
      (fun _ => sub_nonneg.mpr (hm _)) (by
        intro u d
        obtain ⟨L,U⟩ := H (u • v) ((u+d) • v)
        rw [show (u+d) • v - u • v = d • v by rw [add_smul]; abel] at L U
        simp only [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at L U ⊢
        rw [eA,eB]
        constructor <;> linarith) t ht
    simpa [F] using hh
  have gap (v : E) (hv : v ≠ 0) (t : ℝ) (ht : t ∈ Set.Icc 0 1) : ‖v-t • v‖ / ‖v‖ = 1-t := by
    rw [show v-t • v = (1-t) • v by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    field_simp
  dsimp only
  rw [gap y hy r hr, gap z hz s hs]
  have ho : F y = F z := by simp [F,hout]
  have hi : F (r • y) = F (s • z) := by simp [F,hin]
  have full (v : E) (hv : v ≠ 0) : A*‖v‖ ≤ F v ∧ F v ≤ B*‖v‖ := by
    simpa [F] using bounds v hv 0 (by constructor <;> norm_num)
  have comp (u v : E) (t w : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (ht : t ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1)
      (eqo : F u = F v) (eqi : F (t • u) = F (w • v)) : 1-t ≤ β/α*(1-w) := by
    have n : A*‖v‖ ≤ B*‖u‖ := (full v hv).1.trans (eqo ▸ (full u hu).2)
    have j := (bounds u hu t ht).1
    rw [eqo,eqi] at j
    have k := j.trans (bounds v hv w hw).2
    have c : A^2*(1-t)*‖u‖ ≤ B^2*(1-w)*‖u‖ := by
      nlinarith [mul_le_mul_of_nonneg_left k hA.le, mul_le_mul_of_nonneg_right n (mul_nonneg hB.le (sub_nonneg.mpr hw.2))]
    have q := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hu)).mp c
    rw [eA,eB] at q
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith
  exact ⟨comp y z r s hy hz hr hs ho hi, comp z y s r hz hy hs hr ho.symm hi.symm⟩
