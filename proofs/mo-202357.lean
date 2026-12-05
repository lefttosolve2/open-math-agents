import OMAStatements.S_mo_202357
open OMA.S_mo_202357
namespace OMAAux_S_mo_202357
open MeasureTheory
theorem main_aux : ∀ (A B C P Q : Coeff), Reg A → Reg B → Reg C → Reg P → Reg Q →
 (∀ s r t, dt C s r t - ds B s r t + dr A s r t = 0) →
 (∀ s r t, ds Q s r t - dr P s r t = 0) → (∀ s r, C s r 1 = C s r 0) →
 ∀ s r, deriv (fun z => ∫ t in (0:ℝ)..1, B z r t - Q z r t) s -
 deriv (fun z => ∫ t in (0:ℝ)..1, A s z t - P s z t) r = 0  := by
  intro A B C P Q hA hB hC hP hQ h1 h2 h3 s r
  have pd : ∀ (F : Coeff), Reg F → ∃ D : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ), Continuous D ∧
      (∀ a b c, HasDerivAt (fun z => F z b c) (D (a, b, c) (1, 0, 0)) a) ∧
      (∀ a b c, HasDerivAt (fun z => F a z c) (D (a, b, c) (0, 1, 0)) b) ∧
      (∀ a b c, HasDerivAt (F a b) (D (a, b, c) (0, 0, 1)) c) := by
    intro F hF
    refine ⟨fderiv ℝ (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2), hF.continuous_fderiv one_ne_zero, ?_, ?_, ?_⟩
    all_goals intro a b c
    all_goals have hd := ((hF.differentiable one_ne_zero) (a, b, c)).hasFDerivAt
    · have hg : HasDerivAt (fun z : ℝ => (z, b, c)) ((1:ℝ), (0:ℝ), (0:ℝ)) a :=
        (hasDerivAt_id a).prodMk (hasDerivAt_const a (b, c))
      exact hd.comp_hasDerivAt a hg
    · have hg : HasDerivAt (fun z : ℝ => (a, z, c)) ((0:ℝ), (1:ℝ), (0:ℝ)) b :=
        (hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b c))
      exact hd.comp_hasDerivAt b hg
    · have hg : HasDerivAt (fun z : ℝ => (a, b, z)) ((0:ℝ), (0:ℝ), (1:ℝ)) c :=
        (hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c))
      exact hd.comp_hasDerivAt c hg
  obtain ⟨DA, cDA, -, A2, -⟩ := pd A hA
  obtain ⟨DB, cDB, B1, -, -⟩ := pd B hB
  obtain ⟨DC, cDC, -, -, C3⟩ := pd C hC
  obtain ⟨DP, cDP, -, P2, -⟩ := pd P hP
  obtain ⟨DQ, cDQ, Q1, -, -⟩ := pd Q hQ
  have cont : ∀ F : Coeff, Reg F → ∀ a b : ℝ, Continuous (fun t => F a b t) := by
    intro F hF a b
    have : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) := hF.continuous
    exact this.comp (by fun_prop : Continuous (fun t : ℝ => (a, b, t)))
  have diff : ∀ (G : ℝ → ℝ → ℝ) (G' : ℝ → ℝ → ℝ), (∀ x, Continuous (G x)) →
      Continuous (fun p : ℝ × ℝ => G' p.1 p.2) → (∀ x t, HasDerivAt (fun z => G z t) (G' x t) x) →
      ∀ x₀, HasDerivAt (fun x => ∫ t in (0:ℝ)..1, G x t) (∫ t in (0:ℝ)..1, G' x₀ t) x₀ := by
    intro G G' hG hG' hd x₀
    have hK : IsCompact (Metric.closedBall x₀ 1 ×ˢ Set.Icc (0:ℝ) 1) :=
      (isCompact_closedBall x₀ 1).prod isCompact_Icc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG'.continuousOn
    have hG'x : ∀ x, Continuous (G' x) := fun x =>
      hG'.comp (by fun_prop : Continuous (fun t : ℝ => (x, t)))
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (bound := fun _ => M) (Metric.closedBall_mem_nhds x₀ one_pos)
      (Filter.Eventually.of_forall (fun x => (hG x).aestronglyMeasurable))
      ((hG x₀).intervalIntegrable _ _) (hG'x x₀).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t ht x hx => ?_)) intervalIntegrable_const
      (Filter.Eventually.of_forall (fun t _ x _ => hd x t))).2
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hM (x, t) ⟨hx, Set.Ioc_subset_Icc_self ht⟩
  have c1 : ∀ (D : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)), Continuous D → ∀ v : ℝ × ℝ × ℝ,
      ∀ g : ℝ × ℝ → ℝ × ℝ × ℝ, Continuous g → Continuous (fun p => D (g p) v) := by
    intro D hD v g hg
    exact (hD.comp hg).clm_apply continuous_const
  have I1 := diff (fun z t => B z r t - Q z r t)
    (fun z t => DB (z, r, t) (1, 0, 0) - DQ (z, r, t) (1, 0, 0))
    (fun x => (cont B hB x r).sub (cont Q hQ x r))
    ((c1 DB cDB _ (fun p => (p.1, r, p.2)) (by fun_prop)).sub
      (c1 DQ cDQ _ (fun p => (p.1, r, p.2)) (by fun_prop)))
    (fun x t => (B1 x r t).sub (Q1 x r t)) s
  have I2 := diff (fun z t => A s z t - P s z t)
    (fun z t => DA (s, z, t) (0, 1, 0) - DP (s, z, t) (0, 1, 0))
    (fun x => (cont A hA s x).sub (cont P hP s x))
    ((c1 DA cDA _ (fun p => (s, p.1, p.2)) (by fun_prop)).sub
      (c1 DP cDP _ (fun p => (s, p.1, p.2)) (by fun_prop)))
    (fun x t => (A2 s x t).sub (P2 s x t)) r
  rw [I1.deriv, I2.deriv]
  have cB : Continuous (fun t => DB (s, r, t) (1, 0, 0) - DQ (s, r, t) (1, 0, 0)) :=
    ((cDB.comp (by fun_prop : Continuous (fun t : ℝ => (s, r, t)))).clm_apply continuous_const).sub
      ((cDQ.comp (by fun_prop : Continuous (fun t : ℝ => (s, r, t)))).clm_apply continuous_const)
  have cA : Continuous (fun t => DA (s, r, t) (0, 1, 0) - DP (s, r, t) (0, 1, 0)) :=
    ((cDA.comp (by fun_prop : Continuous (fun t : ℝ => (s, r, t)))).clm_apply continuous_const).sub
      ((cDP.comp (by fun_prop : Continuous (fun t : ℝ => (s, r, t)))).clm_apply continuous_const)
  rw [← intervalIntegral.integral_sub (cB.intervalIntegrable _ _) (cA.intervalIntegrable _ _)]
  have key : ∀ t, (DB (s, r, t) (1, 0, 0) - DQ (s, r, t) (1, 0, 0)) -
      (DA (s, r, t) (0, 1, 0) - DP (s, r, t) (0, 1, 0)) = DC (s, r, t) (0, 0, 1) := by
    intro t
    have e1 := h1 s r t
    have e2 := h2 s r t
    unfold dt ds dr at e1 e2
    rw [(C3 s r t).deriv, (B1 s r t).deriv, (A2 s r t).deriv] at e1
    rw [(Q1 s r t).deriv, (P2 s r t).deriv] at e2
    linarith
  simp only [key]
  have cC : Continuous (fun t => DC (s, r, t) (0, 0, 1)) :=
    (cDC.comp (by fun_prop : Continuous (fun t : ℝ => (s, r, t)))).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => C3 s r t) (cC.intervalIntegrable _ _),
    h3, sub_self]
end OMAAux_S_mo_202357

theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by exact @OMAAux_S_mo_202357.main_aux
