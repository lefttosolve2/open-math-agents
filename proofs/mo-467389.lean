import OMAStatements.S_mo_467389

namespace OMA.S_mo_467389
open Filter Metric Set MeasureTheory
open scoped Topology
noncomputable section

variable {d : ℕ} {a : Fin d → ℂ} {B : Rows d}

-- In a diagonal equation the contributions of Bᵢᵢ on the two sides cancel.
private lemma diagonal (H : Rows d) (n : ℕ) (i : Fin d) :
    rhs B H n i i = (n:ℂ) * H i i - ∑ k ∈ Finset.univ.erase i, B i k * H k i := by
  unfold rhs
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  ring

private lemma next_nonzero (n : ℕ) : (n:ℂ) + 1 ≠ 0 := by
  exact_mod_cast (Nat.succ_ne_zero n)

private lemma off_eq {H : Rows d} {n : ℕ} {i j : Fin d} (hne : i ≠ j) :
    advance a B H n i j = off a B H n i j := if_neg hne

private lemma satisfies (ha : Function.Injective a) : FormalGauge a B (coeff a B) := by
  refine ⟨rfl, ?_⟩
  intro n i j
  by_cases he : i = j
  · subst j
    rw [sub_self, zero_mul, diagonal]
    cases n with
    | zero =>
      have hz (k : Fin d) (hk : k ∈ Finset.univ.erase i) : B i k * coeff a B 0 k i = 0 := by
        simp [coeff, eye, (Finset.mem_erase.mp hk).1]
      rw [Finset.sum_eq_zero hz]
      simp
    | succ n =>
      have hs : (∑ k ∈ Finset.univ.erase i, B i k * coeff a B (n+1) k i) =
          ∑ k ∈ Finset.univ.erase i, B i k * off a B (coeff a B n) n k i := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [coeff, off_eq (Finset.mem_erase.mp hk).1]
      rw [hs, coeff, advance, if_pos rfl, Nat.cast_succ,
        mul_div_cancel₀ _ (next_nonzero n), sub_self]
  rw [coeff, off_eq he, off, mul_div_cancel₀ _ (sub_ne_zero.mpr (ha.ne he))]

private lemma determined (ha : Function.Injective a) {H : ℕ → Rows d}
    (hf : FormalGauge a B H) : H = coeff a B := by
  funext n
  induction n with
  | zero => exact hf.1
  | succ n ih =>
    have ho (i j : Fin d) (hij : i ≠ j) :
        H (n+1) i j = off a B (coeff a B n) n i j := by
      have he := hf.2 n i j
      rw [ih, mul_comm] at he
      exact (eq_div_iff (sub_ne_zero.mpr (ha.ne hij))).mpr he
    funext i j
    rw [coeff, advance]
    split_ifs with he
    · subst j
      have hd := hf.2 (n+1) i i
      rw [sub_self, zero_mul, diagonal, Nat.cast_succ] at hd
      apply (eq_div_iff (next_nonzero n)).mpr
      rw [mul_comm, sub_eq_zero.mp hd.symm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ho k i (Finset.mem_erase.mp hk).1]
    exact ho i j he

-- Taylor expand the kth derivative itself. All output entries use the same
-- step length h because the derivatives are analytic on the same ball.
private lemma step {F : ℂ → ℂ} {w h : ℂ} {c : ℕ → ℂ} {δ : ℝ}
    (ha : AnalyticOnNhd ℂ F (ball w δ)) (hh : ‖h‖ < δ)
    (hc : ∀ k, c k = iteratedDeriv k F w) (k : ℕ) :
    HasSum (summand h c k) (iteratedDeriv k F (w + h)) := by
  have hd : AnalyticOnNhd ℂ (iteratedDeriv k F) (ball w δ) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using ha
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact fun y hy => (ih y hy).deriv
  have hw : w + h ∈ ball w δ := by simpa only [mem_ball_iff_norm, add_sub_cancel_left] using hh
  have e (m : ℕ) : iteratedDeriv m (iteratedDeriv k F) = iteratedDeriv (m + k) F := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  unfold summand
  simpa only [hc, add_sub_cancel_left, e] using
    Complex.hasSum_taylorSeries_on_ball hd.differentiableOn hw

private lemma recover_segment {F : ℂ → ℂ} {z : ℂ} {c : ℕ → ℂ}
    (ha : ∀ r : ℝ, r ∈ Icc 0 1 → AnalyticAt ℂ F (r * z))
    (hc : ∀ k, iteratedDeriv k F 0 = c k) : Stable c z ∧ recovered c z = F z := by
  let S := (fun r : ℝ => (r:ℂ) * z) '' Icc (0:ℝ) 1
  have hS : IsCompact S := isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
  have hs : S ⊆ {w | AnalyticAt ℂ F w} := by
    rintro _ ⟨r,hr,rfl⟩
    exact ha r hr
  -- Compactness supplies one radius for this segment, independently of
  -- the derivative order and of the location of each expansion center.
  obtain ⟨δ,hδ,ho⟩ := hS.exists_thickening_subset_open (isOpen_analyticAt ℂ F) hs
  have hfine : ∀ᶠ N : ℕ in atTop, 0 < N ∧ ‖z / (N:ℂ)‖ < δ := by
    have he : Tendsto (fun N : ℕ => ‖z‖ / (N:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simp only [norm_div, Complex.norm_natCast]
    exact (eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds hδ))
  have ht : ∀ᶠ N : ℕ in atTop, value c z N = F z ∧
      ∀ r < N, ∀ k, Summable (summand (z / N) (jet c (z / N) r) k) := by
    filter_upwards [hfine] with N hN
    let h := z / (N:ℂ)
    have ha' (r : ℕ) (hr : r ≤ N) : AnalyticOnNhd ℂ F (ball (r * h) δ) := by
      have hw : (r:ℂ) * h ∈ S := by
        refine ⟨(r:ℝ)/N, ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩, ?_⟩
        · exact (div_le_one (Nat.cast_pos.mpr hN.1)).mpr (Nat.cast_le.mpr hr)
        simp only [Complex.ofReal_div, Complex.ofReal_natCast, h]
        ring
      exact fun _ hy => ho (ball_subset_thickening hw δ hy)
    have hj (r : ℕ) (hr : r ≤ N) (k : ℕ) :
        jet c h r k = iteratedDeriv k F (r * h) := by
      induction r generalizing k with
      | zero => simp [jet, hc]
      | succ r ih =>
        rw [jet, Nat.cast_succ, add_mul, one_mul]
        exact (step (ha' r (Nat.le_of_succ_le hr)) hN.2 (ih (Nat.le_of_succ_le hr)) k).tsum_eq
    constructor
    · have he : (N:ℂ) * h = z := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.1.ne')
      simpa only [value, he, iteratedDeriv_zero] using hj N le_rfl 0
    · exact fun r hr k => (step (ha' r hr.le) hN.2 (hj r hr.le) k).summable
  have he : recovered c z = F z :=
    (Filter.EventuallyEq.tendsto (show value c z =ᶠ[atTop] fun _ => F z from
      ht.mono fun _ hy => hy.1)).limUnder_eq
  refine ⟨?_, he⟩
  unfold Stable
  rw [he]
  exact ht

end
end OMA.S_mo_467389

open OMA.S_mo_467389 Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_467389.main := by
  intro d a B ha
  refine ⟨satisfies ha, ?_⟩
  intro H t u G hh _ hG
  have eqH := determined ha hh
  subst H
  refine ⟨rfl, ?_⟩
  intro i j
  let c := fun n => coeff a B n i j
  obtain ⟨F,hF,h0,hi,hg⟩ := hG i j
  have he (x : ℝ) (hx : 0 ≤ x) : Stable c (x * u) ∧ recovered c (x * u) = F (x * u) := by
    refine recover_segment (F := F) ?_ h0
    intro r hr
    simpa only [Complex.ofReal_mul, mul_assoc] using hF (r*x) (mul_nonneg hr.1 hx)
  have heq : EqOn (laplace t u F) (laplace t u (recovered c)) (Ioi 0) := by
    intro x hx
    rw [laplace, laplace, (he x (le_of_lt hx)).2]
  exact ⟨fun x hx => (he x hx).1, hi.congr_fun heq measurableSet_Ioi,
    hg.trans (setIntegral_congr_fun measurableSet_Ioi heq)⟩
