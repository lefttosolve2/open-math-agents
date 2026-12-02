import OMAStatements.S_mo_232493
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232493.main := by
  intro f hc hf
  have inj : Function.Injective f := fun a b hab => by have := hf a; have := hf b; rw [hab] at *; linarith
  have f0 : f 0 = 0 := inj (by simpa using hf 0)
  have hg (y : ℝ) : f (f y) - 2 * f y = -(f y - 2 * y) := by rw [hf]; ring
  have hh (y : ℝ) : f (f y) + f y = 2 * (f y + y) := by rw [hf]; ring
  rcases hc.strictMono_of_inj inj with hm | ha
  · refine Or.inr fun x0 => ?_
    have surj (t : ℝ) : ∃ z, f z = t :=
      intermediate_value_univ (f (-|t|)) (f |t|) hc
        ⟨by rw [hf]; have : f (-|t|) ≤ 0 := f0 ▸ hm.monotone (neg_nonpos.mpr (abs_nonneg t)); linarith [neg_abs_le t, abs_nonneg t],
         by rw [hf]; have : 0 ≤ f |t| := f0 ▸ hm.monotone (abs_nonneg t); linarith [le_abs_self t, abs_nonneg t]⟩
    have back (n : ℕ) : ∃ y, f y + y = (f x0 + x0) / 2 ^ n ∧ |f y - 2 * y| = |f x0 - 2 * x0| := by
      induction n with
      | zero => exact ⟨x0, by simp, rfl⟩
      | succ n ih =>
        obtain ⟨y, hy1, hy2⟩ := ih; obtain ⟨z, rfl⟩ := surj y
        exact ⟨z, by rw [pow_succ, ← div_div, ← hy1, hh]; ring, by rw [← hy2, hg, abs_neg]⟩
    by_contra hne
    have hG : 0 < |f x0 - 2 * x0| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * |f x0 + x0| / |f x0 - 2 * x0|) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨y, hy1, hy2⟩ := back n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hlt : |f y + y| < |f y - 2 * y| / 2 := by
      rw [hy1, hy2, abs_div, abs_of_pos h2n, div_lt_iff₀ h2n]; rw [div_lt_iff₀ hG] at hn; nlinarith
    have hpos : 0 ≤ y * f y := by
      rcases le_total y 0 with hy | hy
      · exact mul_nonneg_of_nonpos_of_nonpos hy (f0 ▸ hm.monotone hy)
      · exact mul_nonneg hy (f0 ▸ hm.monotone hy)
    have h1 : -((f y + y) * (f y - 2 * y)) ≤ |f y + y| * |f y - 2 * y| := by rw [← abs_mul]; exact neg_le_abs _
    nlinarith [sq_abs (f y + y), sq_abs (f y - 2 * y), abs_nonneg (f y + y)]
  · refine Or.inl fun x0 => ?_
    have fwd (n : ℕ) : f (f^[n] x0) + f^[n] x0 = 2 ^ n * (f x0 + x0) ∧
        |f (f^[n] x0) - 2 * f^[n] x0| = |f x0 - 2 * x0| := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨by rw [hh, ih.1, pow_succ]; ring, by rw [hg, abs_neg, ih.2]⟩
    by_contra hne
    have hH : 0 < |f x0 + x0| := abs_pos.mpr fun h0 => hne (by linarith)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|f x0 - 2 * x0| / |f x0 + x0|) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨hy1, hy2⟩ := fwd n
    set y := f^[n] x0
    have hlt : |f y - 2 * y| < |f y + y| := by
      rw [hy1, hy2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]; rw [div_lt_iff₀ hH] at hn; linarith
    have hneg : y * f y ≤ 0 := by
      rcases le_total y 0 with hy | hy
      · exact mul_nonpos_of_nonpos_of_nonneg hy (f0 ▸ ha.antitone hy)
      · exact mul_nonpos_of_nonneg_of_nonpos hy (f0 ▸ ha.antitone hy)
    have h1 : (f y + y) * (f y - 2 * y) ≤ |f y + y| * |f y - 2 * y| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [sq_abs (f y + y), sq_abs (f y - 2 * y), abs_nonneg (f y - 2 * y)]
