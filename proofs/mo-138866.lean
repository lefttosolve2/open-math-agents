import OMAStatements.S_mo_138866
import Mathlib

namespace OMA.X_mo_138866

theorem four_reals (t : Fin 4 → ℝ) (hb : ∀ i, -(Real.pi/2) < t i ∧ t i ≤ Real.pi/2)
    (hs : ∀ i j, i ≠ j → Real.pi/3 ≤ |t i - t j|) : False := by
  have h01 := hs 0 1 (by decide)
  have h02 := hs 0 2 (by decide)
  have h03 := hs 0 3 (by decide)
  have h12 := hs 1 2 (by decide)
  have h13 := hs 1 3 (by decide)
  have h23 := hs 2 3 (by decide)
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have hpi := Real.pi_pos
  rw [le_abs] at h01 h02 h03 h12 h13 h23
  rcases h01 with h01 | h01 <;> rcases h02 with h02 | h02 <;> rcases h03 with h03 | h03 <;>
  rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rcases h23 with h23 | h23 <;>
  linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

theorem arg_bounds (z : ℂ) (h : 0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)) :
    -(Real.pi/2) < Complex.arg z ∧ Complex.arg z ≤ Real.pi/2 := by
  rcases h with h | h
  · have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
    rw [abs_lt] at this
    exact ⟨this.1, this.2.le⟩
  · have := Complex.arg_eq_pi_div_two_iff.mpr h
    rw [this]; constructor <;> linarith [Real.pi_pos]

theorem sep (z w : ℂ) (d : ℝ) (hd : 0 < d) (hz : ‖z‖ = d) (hw : ‖w‖ = d) (hzw : d ≤ ‖z - w‖)
    (hb1 : -(Real.pi/2) < Complex.arg z ∧ Complex.arg z ≤ Real.pi/2)
    (hb2 : -(Real.pi/2) < Complex.arg w ∧ Complex.arg w ≤ Real.pi/2) :
    Real.pi/3 ≤ |Complex.arg z - Complex.arg w| := by
  set a := Complex.arg z
  set b := Complex.arg w
  have hzre : z.re = d * Real.cos a := by rw [← hz]; exact (Complex.norm_mul_cos_arg z).symm
  have hzim : z.im = d * Real.sin a := by rw [← hz]; exact (Complex.norm_mul_sin_arg z).symm
  have hwre : w.re = d * Real.cos b := by rw [← hw]; exact (Complex.norm_mul_cos_arg w).symm
  have hwim : w.im = d * Real.sin b := by rw [← hw]; exact (Complex.norm_mul_sin_arg w).symm
  have hsq : ‖z - w‖ ^ 2 = d^2 * (2 - 2 * Real.cos (a - b)) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hzre, hzim, hwre, hwim,
      Real.cos_sub]
    have := Real.sin_sq_add_cos_sq a
    have := Real.sin_sq_add_cos_sq b
    linear_combination (d^2) * (by assumption : Real.sin b ^ 2 + Real.cos b ^ 2 = 1) + d^2 * (Real.sin_sq_add_cos_sq a)
  have hcos : Real.cos (a - b) ≤ 1/2 := by
    have h1 : d^2 ≤ ‖z - w‖^2 := by nlinarith
    rw [hsq] at h1
    have : 0 < d^2 := by positivity
    nlinarith
  by_contra hlt
  push_neg at hlt
  have : Real.cos (Real.pi/3) < Real.cos |a - b| :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hlt
  rw [Real.cos_abs, Real.cos_pi_div_three] at this
  linarith

theorem geo (p : ℂ) (d : ℝ) (hd : 0 < d) (q : Fin 4 → ℂ)
    (hdist : ∀ i, dist p (q i) = d) (hsep : ∀ i j, i ≠ j → d ≤ dist (q i) (q j))
    (hlex : ∀ i, p.re < (q i).re ∨ (p.re = (q i).re ∧ p.im < (q i).im)) : False := by
  have hb : ∀ i, -(Real.pi/2) < Complex.arg (q i - p) ∧ Complex.arg (q i - p) ≤ Real.pi/2 := by
    intro i
    apply arg_bounds
    rcases hlex i with h | h
    · left; simp; linarith
    · right; simp; constructor <;> linarith [h.1, h.2]
  apply four_reals (fun i => Complex.arg (q i - p)) hb
  intro i j hij
  apply sep _ _ d hd _ _ _ (hb i) (hb j)
  · rw [← hdist i, dist_comm, dist_eq_norm]
  · rw [← hdist j, dist_comm, dist_eq_norm]
  · rw [show q i - p - (q j - p) = q i - q j by ring, ← dist_eq_norm]; exact hsep i j hij


theorem main' :
    ∀ (S : Finset ℂ) (d : ℝ), 0 < d →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) →
      ∃ c : ℂ → Fin 4, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → d < dist x y := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro d hd hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, by simp⟩
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun z : ℂ => toLex (z.re, z.im)) hne
  obtain ⟨c', hc'⟩ := ih (S.erase p) (Finset.erase_ssubset hp) d hd
    (fun x hx y hy hxy => hS x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
  have hfree : ∃ k : Fin 4, ∀ q ∈ S.erase p, dist p q = d → c' q ≠ k := by
    by_contra h
    push Not at h
    choose q hqS hqd hqc using h
    apply geo p d hd q hqd
    · intro i j hij
      apply hS _ (Finset.mem_of_mem_erase (hqS i)) _ (Finset.mem_of_mem_erase (hqS j))
      intro heq; apply hij; rw [← hqc i, ← hqc j, heq]
    · intro i
      have hne := Finset.ne_of_mem_erase (hqS i)
      have hle := hmin (q i) (Finset.mem_of_mem_erase (hqS i))
      rw [Prod.Lex.toLex_le_toLex] at hle
      rcases hle with h | ⟨h1, h2⟩
      · exact Or.inl h
      · right; refine ⟨h1, lt_of_le_of_ne h2 ?_⟩
        intro h3; apply hne; exact Complex.ext h1.symm h3.symm
  obtain ⟨k, hk⟩ := hfree
  refine ⟨Function.update c' p k, ?_⟩
  intro x hx y hy hxy hc
  have key : ∀ y ∈ S, y ≠ p → Function.update c' p k p = Function.update c' p k y → d < dist p y := by
    intro y hy hyp hc
    rw [Function.update_self, Function.update_of_ne hyp] at hc
    rcases (hS p hp y hy (Ne.symm hyp)).lt_or_eq with h | h
    · exact h
    · exact absurd hc.symm (hk y (Finset.mem_erase.mpr ⟨hyp, hy⟩) h.symm)
  by_cases hxp : x = p
  · subst hxp; exact key y hy (Ne.symm hxy) hc
  by_cases hyp : y = p
  · subst hyp; rw [dist_comm]; exact key x hx hxp hc.symm
  rw [Function.update_of_ne hxp, Function.update_of_ne hyp] at hc
  exact hc' x (Finset.mem_erase.mpr ⟨hxp, hx⟩) y (Finset.mem_erase.mpr ⟨hyp, hy⟩) hxy hc

end OMA.X_mo_138866

theorem OMA.solution : type_of% @OMA.S_mo_138866.main := OMA.X_mo_138866.main'
