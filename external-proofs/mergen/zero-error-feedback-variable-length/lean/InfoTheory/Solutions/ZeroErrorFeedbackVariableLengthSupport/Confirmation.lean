import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.Scheme

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength.Scheme

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] (G : Scheme α β)
variable {M : ℕ} {m j : Fin M} {s : State M}

private theorem sum_mark (x : α) (f : β → ℝ) (b : ℝ)
    (h : ∀ y, y ≠ G.mark → f y = b) :
    (∑ y, G.W.trans x y * f y) =
      G.W.trans x G.mark * f G.mark + (1 - G.W.trans x G.mark) * b := by
  classical
  have hrest : (∑ y ∈ Finset.univ.erase G.mark, G.W.trans x y) =
      1 - G.W.trans x G.mark := by
    have hsum := Finset.add_sum_erase Finset.univ (G.W.trans x) (Finset.mem_univ G.mark)
    rw [G.W.sum_one] at hsum
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ G.mark)]
  congr 1
  rw [← hrest, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h y (Finset.ne_of_mem_erase hy)]

private theorem reject_potential
    (hj : j ≠ m) (hp : pick s.score = some j)
    (hb : s.second = true) :
    G.potential m (G.onConfirm s j G.mark) ≤ G.base m s - G.reserve := by
  classical
  have hM : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (show 0 < M from Nat.zero_lt_of_lt j.isLt)
  let other := Finset.univ.erase m
  have hjmem : j ∈ other := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hupd : (∑ i ∈ other, Function.update s.score j 0 i) =
      ∑ i ∈ other.erase j, s.score i := by
    rw [← Finset.add_sum_erase other _ hjmem, Function.update_self, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hremove : (∑ i ∈ other, s.score i) =
      s.score j + ∑ i ∈ other.erase j, s.score i :=
    (Finset.add_sum_erase other _ hjmem).symm
  have hcharge : G.reserve ≤ G.reserve / (M : ℝ) * s.score j := by
    calc
      G.reserve = G.reserve / (M : ℝ) * (M : ℝ) :=
        (div_mul_cancel₀ _ hM.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pick_ge hp)
        (div_nonneg (by linarith [G.two_le_reserve]) hM.le)
  have htrue : Function.update s.score j 0 m = s.score m :=
    Function.update_of_ne (Ne.symm hj) _ _
  have hstate : G.onConfirm s j G.mark = ⟨Function.update s.score j 0, false, none⟩ := by
    simp [onConfirm, hb]
  rw [hstate]
  simp only [potential, Option.isSome_none, ite_false, correction, Bool.false_eq_true, add_zero,
    base, dataBudget, htrue, falseBudget]
  change G.dataBudget m s + G.reserve +
      G.reserve / (M : ℝ) * (∑ i ∈ other, Function.update s.score j 0 i) ≤
    G.dataBudget m s + G.reserve + G.reserve / (M : ℝ) * (∑ i ∈ other, s.score i) -
      G.reserve
  rw [hupd, hremove, mul_add]
  linarith

/-- The reserve and parity correction bound the expected remaining confirmation time. -/
theorem confirm_potential_step
    (hs : G.IsValid m s) (ha : s.accepted = none) (hp : pick s.score = some j) :
    1 + ∑ y, G.W.trans (G.confirmInput s j m) y * G.potential m (G.onConfirm s j y) ≤
      G.potential m s := by
  classical
  have hbase : G.reserve ≤ G.base m s := G.reserve_le_base hs
  have hpR : G.p * G.reserve = 2 := G.p_mul_reserve
  have hpBase : 2 ≤ G.p * G.base m s := by
    rw [← hpR]
    exact mul_le_mul_of_nonneg_left hbase G.p_pos.le
  have htrueHit (hb : s.second = false) :
      G.potential m (G.onConfirm s j G.mark) = 0 := by
    simp [onConfirm, hb, potential]
  have hnoHitFalse (hb : s.second = false) (y : β) (hy : y ≠ G.mark) :
      G.potential m (G.onConfirm s j y) = G.base m s + (if j = m then 1 else -1) := by
    simp [onConfirm, hy, potential, ha, base, falseBudget, dataBudget, correction, hb, hp]
  have hnoHitTrue (hb : s.second = true) (y : β) (hy : y ≠ G.mark) :
      G.potential m (G.onConfirm s j y) = G.base m s := by
    simp [onConfirm, hy, potential, ha, base, falseBudget, dataBudget, correction, hb]
  cases hb : s.second
  · rw [G.sum_mark (G.confirmInput s j m) _ _ (hnoHitFalse hb), htrueHit hb]
    by_cases hj : j = m
    · simp [confirmInput, hb, hj, potential, ha, correction]
      change 1 + ((1 - G.p) * (G.base m s + 1)) ≤ G.base m s
      nlinarith [G.p_pos]
    · simp [confirmInput, hb, hj, potential, ha, correction, G.p_zero]
  · rw [G.sum_mark (G.confirmInput s j m) _ _ (hnoHitTrue hb)]
    by_cases hj : j = m
    · simp [confirmInput, hb, hj, potential, ha, correction, hp, G.p_zero]
      linarith
    · have hrejection := G.reject_potential hj hp hb
      have hcurrent : G.potential m s = G.base m s + (-1) := by
        simp [potential, ha, correction, hb, hp, hj]
      have hin : G.confirmInput s j m = G.xPlus := by simp [confirmInput, hb, hj]
      rw [hin, hcurrent]
      change 1 + (G.p * G.potential m (G.onConfirm s j G.mark) +
        (1 - G.p) * G.base m s) ≤ G.base m s + -1
      have hpaid := mul_le_mul_of_nonneg_left hrejection G.p_pos.le
      nlinarith

end

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength.Scheme
