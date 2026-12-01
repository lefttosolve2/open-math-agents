import OMAStatements.S_mo_334692
import Mathlib

/-!
Write `trigamma x = (1 + L x) / x` with `L x = ∫_{t>0} e^{-xt} K(t) dt`. The kernel satisfies
`0 < K(t) ≤ 1` for `t > 0`, so `L` is finite, nonnegative and strictly decreasing. Hence
`1 / trigamma x = x / (1 + L x)` is strictly superadditive, which is all the equivalence needs:
if `∑ R ≠ 0`, the equations give `∑ᵢ trigamma S / trigamma γᵢ = 1`, while each term is
`γᵢ (1 + L S) / (S (1 + L γᵢ)) < γᵢ / S` when `k ≥ 1`.
-/

open MeasureTheory Set OMA.S_mo_334692

namespace MO334692Proof

theorem K_pos {t : ℝ} (ht : 0 < t) : 0 < trigammaKernel t := by
  unfold trigammaKernel
  have h1 : 1 + t < Real.exp t := by linarith [Real.add_one_lt_exp ht.ne']
  have h2 : Real.exp (-t) < 1 := by
    have := Real.exp_lt_exp.2 (show -t < 0 by linarith); simpa using this
  have h3 : 0 < Real.exp (-t) := Real.exp_pos _
  have h4 : (1 + t) * Real.exp (-t) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos t)]; exact h1
  apply div_pos
  · linarith
  · have : 0 < 1 - Real.exp (-t) := by linarith
    positivity

theorem K_le_one {t : ℝ} (ht : 0 < t) : trigammaKernel t ≤ 1 := by
  unfold trigammaKernel
  have h2 : Real.exp (-t) < 1 := by
    have := Real.exp_lt_exp.2 (show -t < 0 by linarith); simpa using this
  have h3 : 0 < Real.exp (-t) := Real.exp_pos _
  have h5 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hd : 0 < (1 - Real.exp (-t)) ^ 2 := by
    have : 0 < 1 - Real.exp (-t) := by linarith
    positivity
  rw [div_le_one hd]
  nlinarith [mul_le_mul_of_nonneg_left h5 h3.le]

theorem integrableOn_L {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * t) * trigammaKernel t) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hx) ?_ ?_
  · have : Measurable fun t => Real.exp (-x * t) * trigammaKernel t := by
      unfold trigammaKernel; fun_prop
    exact this.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (K_pos ht).le)]
    calc Real.exp (-x * t) * trigammaKernel t ≤ Real.exp (-x * t) * 1 :=
          mul_le_mul_of_nonneg_left (K_le_one ht) (Real.exp_pos _).le
      _ = Real.exp (-x * t) := mul_one _

/-- `L x = ∫_{t>0} e^{-xt} K(t) dt`. -/
noncomputable def L (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-x * t) * trigammaKernel t

theorem L_nonneg (x : ℝ) : 0 ≤ L x :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.exp_pos _).le (K_pos ht).le

theorem L_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : L y < L x := by
  have hy : 0 < y := lt_trans hx hxy
  rw [← sub_pos]
  unfold L
  rw [← integral_sub (integrableOn_L hx) (integrableOn_L hy)]
  have hpos : ∀ t ∈ Ioi (0 : ℝ),
      0 < Real.exp (-x * t) * trigammaKernel t - Real.exp (-y * t) * trigammaKernel t := by
    intro t ht
    rw [← sub_mul]
    apply mul_pos _ (K_pos ht)
    rw [sub_pos, Real.exp_lt_exp]
    have : (0 : ℝ) < t := ht
    nlinarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun t => Real.exp (-x * t) * trigammaKernel t -
        Real.exp (-y * t) * trigammaKernel t) ∩ Ioi 0 = Ioi 0 := by
      ext t
      simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro ht; exact (hpos t ht).ne'
    rw [this, Real.volume_Ioi]
    simp
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht =>
      (hpos t ht).le)
  · exact (integrableOn_L hx).sub (integrableOn_L hy)

theorem trigamma_eq (x : ℝ) : trigamma x = (1 + L x) / x := rfl

theorem trigamma_pos {x : ℝ} (hx : 0 < x) : 0 < trigamma x := by
  rw [trigamma_eq]; have := L_nonneg x; positivity

end MO334692Proof

open MO334692Proof in
theorem OMA.solution : type_of% @OMA.S_mo_334692.main := by
  intro k N α γ φ _ hγ _ _
  intro S R
  have hS : 0 < S := Finset.sum_pos (fun i _ => hγ i) Finset.univ_nonempty
  refine ⟨trigamma_pos hS, ?_, ?_⟩
  · intro heq
    by_cases hk : k = 0
    · exact Or.inl hk
    right
    set T := ∑ j, R j with hTdef
    have hRi : ∀ i, trigamma (γ i) * R i = trigamma S * T := fun i => by
      linarith [heq i]
    have hlt : ∀ i, γ i < S := by
      intro i
      have hne : (Finset.univ.erase i).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
        omega
      have hpos := Finset.sum_pos (fun j _ => hγ j) hne
      have := Finset.add_sum_erase Finset.univ γ (Finset.mem_univ i)
      change γ i < ∑ j, γ j
      linarith
    have hT : T = 0 := by
      by_contra hT
      -- `∑ᵢ trigamma S / trigamma γᵢ = 1`
      have h1 : ∑ i, trigamma S / trigamma (γ i) = 1 := by
        have hRe : ∀ i, R i = trigamma S * T / trigamma (γ i) := by
          intro i
          rw [eq_div_iff (trigamma_pos (hγ i)).ne']
          linarith [hRi i]
        have h2 : T = T * ∑ i, trigamma S / trigamma (γ i) := by
          conv_lhs => rw [hTdef]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hRe i]
          ring
        have := mul_left_cancel₀ hT (h2.symm.trans (mul_one T).symm)
        exact this
      have h4 : ∀ i, trigamma S / trigamma (γ i) < γ i / S := by
        intro i
        have hgi := hγ i
        have hL := L_lt hgi (hlt i)
        have hLn := L_nonneg S
        have hLi := L_nonneg (γ i)
        have e : ((1 + L S) / S) / ((1 + L (γ i)) / γ i) =
            γ i * (1 + L S) / (S * (1 + L (γ i))) := by
          field_simp
        rw [trigamma_eq, trigamma_eq, e, div_lt_div_iff₀ (by positivity) hS]
        nlinarith [mul_lt_mul_of_pos_left hL (mul_pos hgi hS)]
      have h5 : ∑ i, trigamma S / trigamma (γ i) < ∑ i, γ i / S :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h4 i
      rw [← Finset.sum_div, div_self hS.ne', h1] at h5
      exact lt_irrefl _ h5
    refine ⟨hT, fun i => ?_⟩
    have := hRi i
    rw [hT, mul_zero] at this
    have hR0 : R i = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (trigamma_pos (hγ i)).ne'
      · exact h
    simp only [R] at hR0
    linarith
  · rintro (hk | ⟨hT, hγeq⟩)
    · subst hk
      intro i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      simp [S, Fin.sum_univ_succ]
    · intro i
      have hR0 : ∀ j, R j = 0 := fun j => by simp only [R]; rw [hγeq j]; ring
      rw [hR0 i, hT]
      ring
