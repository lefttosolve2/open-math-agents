import OMAStatements.S_mo_480767

open OMA.S_mo_480767

theorem OMA.solution : type_of% @OMA.S_mo_480767.main := by
  classical
  intro n a
  obtain ⟨s₀, hs₀, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n → Bool))
      (fun s => |signedSum a s|) ⟨fun _ => false, Finset.mem_univ _⟩
  let w : (Fin n → Bool) → ℝ := fun s => Real.exp (-|signedSum a s| / 2)
  have hW (s : Fin n → Bool) : 0 < w s := Real.exp_pos _
  have hPow : 0 < (2 : ℝ)^n := by positivity
  have hmax (s : Fin n → Bool) : w s ≤ w s₀ := by
    apply Real.exp_le_exp.mpr
    have h := hmin s (Finset.mem_univ s)
    linarith
  have hlower : w s₀ ≤ ∑ s : Fin n → Bool, w s :=
    Finset.single_le_sum (fun s _ => (hW s).le) hs₀
  have hupper : (∑ s : Fin n → Bool, w s) ≤ (2 : ℝ)^n * w s₀ := calc
    _ ≤ ∑ _s : Fin n → Bool, w s₀ := Finset.sum_le_sum (fun s _ => hmax s)
    _ = _ := by simp [Finset.sum_const, Fintype.card_fun, nsmul_eq_mul]
  refine ⟨s₀, fun s => hmin s (Finset.mem_univ s), div_pos (hW s₀) hPow, ?_, ?_, ?_⟩
  · change w s₀ / (2 : ℝ)^n ≤ (∑ s, w s) / (2 : ℝ)^n
    exact div_le_div_of_nonneg_right hlower hPow.le
  · change (∑ s, w s) / (2 : ℝ)^n ≤ w s₀
    exact (div_le_iff₀ hPow).2 (by simpa [mul_comm] using hupper)
  · change w s₀ / (w s₀ / (2 : ℝ)^n) = (2 : ℝ)^n
    field_simp [ne_of_gt (hW s₀), ne_of_gt hPow]
