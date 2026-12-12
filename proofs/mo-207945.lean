import OMAStatements.S_mo_207945
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open Set OMA.S_mo_207945

private lemma decreasing {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ r ∈ Ioo a b, ∃ v, HasDerivAt f v r ∧ v ≤ 0) : f b ≤ f a := by
  have h (r : ℝ) (hr : r ∈ interior (Icc a b)) := hd r (by rwa [interior_Icc] at hr)
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc _ _
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  · intro r hr
    obtain ⟨_, hv, _⟩ := h r hr
    exact hv.differentiableAt.differentiableWithinAt
  · intro r hr
    obtain ⟨_, hv, hle⟩ := h r hr
    rwa [hv.deriv]

private lemma energy {E a : ℝ → ℝ} {s h L : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hc : ContinuousOn E (Ici s))
    (hd : ∀ r > s, 0 ≤ a r ∧ HasDerivAt E (-2*a r) r ∧
      ∃ v, HasDerivAt a v r ∧ v ≤ L * a r)
    (he : 0 ≤ E (s+h)) :
    a (s+h) ≤ ((1+L*h)/h) * E s := by
  let b := s + h/2
  have sb : s < b := by unfold b; linarith
  have bt : b < s+h := by unfold b; linarith
  have first : E b ≤ E s := by
    refine decreasing sb (hc.mono Icc_subset_Ici_self) ?_
    intro r hr
    obtain ⟨ha, hx, _⟩ := hd r hr.1
    exact ⟨_, hx, by linarith⟩
  let G (r : ℝ) := (1+L*h) * E r + 2 * (r-b) * a r
  have second : G (s+h) ≤ G b := by
    have da (r : ℝ) (hr : b ≤ r) (ht : r ≤ s+h) : ∃ v, HasDerivAt G v r ∧ v ≤ 0 := by
      obtain ⟨ha, hx, v, hv, hl⟩ := hd r (sb.trans_le hr)
      refine ⟨_, (hx.const_mul (1+L*h)).add
        ((((hasDerivAt_id' r).sub_const b).const_mul 2).mul hv), ?_⟩
      have hv' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr)
      linarith [mul_nonneg hL ha, mul_nonneg (show 0 ≤ h - (r-b) by linarith) (mul_nonneg hL ha)]
    refine decreasing bt ?_ ?_
    · intro r hr
      obtain ⟨_, hder, _⟩ := da r hr.1 hr.2
      exact hder.continuousAt.continuousWithinAt
    · exact fun r hr => da r hr.1.le hr.2.le
  unfold G b at second
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  have hw : 0 ≤ 1 + L*h := by positivity
  have h1 := mul_le_mul_of_nonneg_left first hw
  unfold b at h1
  linarith [mul_nonneg hw he]

private lemma repeatSum {m : ℕ} (hm : 0 < m) {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hs : Summable b) : Summable (fun n => b (n / m)) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hp : Summable (fun p : ℕ × Fin m => b p.1) := by
    refine (summable_prod_of_nonneg (fun p => hb p.1)).2 ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype] using hs.mul_left (m : ℝ)
  exact (Nat.divModEquiv m).summable_iff.mpr hp

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

private lemma combine {A B R S : H →L[ℂ] H} {n k : ℕ}
    (hr : LinearMap.rank R.toLinearMap ≤ n) (hs : LinearMap.rank S.toLinearMap ≤ k) :
    ∃ Q : H →L[ℂ] H, LinearMap.rank Q.toLinearMap ≤ (↑(n+k) : Cardinal) ∧
      ‖A.comp B - Q‖ ≤ ‖A-R‖ * ‖B-S‖ := by
  refine ⟨R.comp B + (A-R).comp S, ?_, ?_⟩
  · rw [Nat.cast_add]
    apply (LinearMap.rank_add_le (R.toLinearMap.comp B.toLinearMap)
      ((A-R).toLinearMap.comp S.toLinearMap)).trans
    exact add_le_add ((LinearMap.rank_comp_le_left _ _).trans hr)
      ((LinearMap.rank_comp_le_right _ _).trans hs)
  · rw [← sub_sub, ← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_sub]
    exact ContinuousLinearMap.opNorm_comp_le _ _

theorem OMA.solution : type_of% @OMA.S_mo_207945.main := by
  intro H _ _ _ U e P d m L hm hL hd hs rank init flow cont deriv proj t ht
  have pm : 0 < (m : ℝ) := by exact_mod_cast hm
  let h := t / m
  have hh : 0 < h := div_pos ht pm
  let C := Real.sqrt ((1+L*h)/h)
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  have bound (s : ℝ) (s0 : 0 ≤ s) (n : ℕ) :
      ‖U (s+h) s - (P n).comp (U (s+h) s)‖ ≤ d n * C := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hd n) hc) fun x => ?_
    have he := energy (E := fun r => ‖U r s x‖ ^ 2) (a := fun r => e r s x) hh hL
      (cont s s0 x) (fun r hr => deriv s s0 r hr x) (sq_nonneg _)
    rw [init _ s0, ContinuousLinearMap.id_apply] at he
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (hd n) hc) (norm_nonneg _))
    apply (proj s s0 (s+h) (by linarith) n x).trans
    rw [mul_pow, mul_pow, mul_assoc]
    have eq : C^2 = (1+L*h)/h := Real.sq_sqrt (by positivity)
    rw [eq]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have approx (n j : ℕ) : ∃ R : H →L[ℂ] H,
      LinearMap.rank R.toLinearMap ≤ (↑(j*n) : Cardinal) ∧
      ‖U (j*h) 0 - R‖ ≤ (d n * C)^j := by
    induction j with
    | zero =>
      refine ⟨0, ?_, ?_⟩
      · change LinearMap.rank (0 : H →ₗ[ℂ] H) ≤ _
        rw [LinearMap.rank_zero]
        exact bot_le
      · rw [Nat.cast_zero, zero_mul, init 0 le_rfl, sub_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ j ih =>
      obtain ⟨S, hS, hnorm⟩ := ih
      let s := (j:ℝ) * h
      have s0 : 0 ≤ s := by unfold s; positivity
      let A := U (s+h) s
      have r : LinearMap.rank ((P n).comp A).toLinearMap ≤ n :=
        (LinearMap.rank_comp_le_left A.toLinearMap (P n).toLinearMap).trans (rank n)
      obtain ⟨Q, hQ, hε⟩ := combine (A := A) (B := U s 0) r hS
      refine ⟨Q, ?_, ?_⟩
      · rwa [Nat.succ_mul, Nat.add_comm]
      · rw [Nat.cast_succ, add_mul, one_mul, flow 0 le_rfl s s0 _ (by unfold s; linarith),
          pow_succ']
        exact hε.trans (mul_le_mul (bound s s0 n) hnorm (norm_nonneg _)
          (mul_nonneg (hd n) hc))
  have hs' : Summable (fun n => (d n * C)^m) := by
    simpa only [mul_pow] using hs.mul_right (C^m)
  refine ⟨_, repeatSum hm (fun n => pow_nonneg (mul_nonneg (hd n) hc) m) hs', ?_⟩
  intro n
  obtain ⟨R, hr, hR⟩ := approx (n / m) m
  rw [show (m : ℝ) * h = t by unfold h; field_simp] at hR
  exact ⟨R, hr.trans (by exact_mod_cast Nat.mul_div_le n m), hR⟩
