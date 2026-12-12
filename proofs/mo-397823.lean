import OMAStatements.S_mo_397823
import Mathlib

open OMA.S_mo_397823 in
theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hx1 hx2
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨t, ht⟩ : ∃ t : Fin (2 * N + 1) → ℝ, ∀ i, t i = (((i : ℕ) : ℝ) - N) / N :=
    ⟨_, fun _ => rfl⟩
  have ht0 : t ⟨0, by omega⟩ = -1 := by
    rw [ht]
    show (((0 : ℕ) : ℝ) - N) / N = -1
    rw [Nat.cast_zero, zero_sub, neg_div, div_self hNr.ne']
  have htL : t ⟨2 * N, by omega⟩ = 1 := by
    rw [ht]
    show (((2 * N : ℕ) : ℝ) - N) / N = 1
    rw [div_eq_one_iff_eq hNr.ne']
    push_cast
    ring
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Fin (2 * N + 1) → ℝ, ∀ b i, W b i = Real.exp (e i + b * (t i - x)) :=
    ⟨_, fun _ _ => rfl⟩
  have hWpos : ∀ b i, 0 < W b i := fun b i => by rw [hW]; exact Real.exp_pos _
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ b, F b = ∑ i, W b i := ⟨_, fun _ => rfl⟩
  have hFd : ∀ b, HasDerivAt F (∑ i, W b i * (t i - x)) b := by
    intro b
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (2 * N + 1))),
        HasDerivAt (fun b : ℝ => W b i) (W b i * (t i - x)) b := by
      intro i _
      have h2 : HasDerivAt (fun b : ℝ => e i + b * (t i - x)) (t i - x) b := by
        have h3 := ((hasDerivAt_id b).mul_const (t i - x)).const_add (e i)
        simpa using h3
      have h4 := h2.exp
      have hfun : (fun b : ℝ => W b i) = fun b : ℝ => Real.exp (e i + b * (t i - x)) :=
        funext fun b => hW b i
      rw [hfun, hW]
      exact h4
    have h5 := HasDerivAt.sum h1
    have hfun : F = fun b => ∑ i, W b i := funext hF
    have h6 : (∑ i, fun b : ℝ => W b i) = fun b => ∑ i, W b i := by
      funext y
      simp [Finset.sum_apply]
    rw [hfun, ← h6]
    exact h5
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun b => (hFd b).continuousAt
  have hc1 : 0 < t ⟨2 * N, by omega⟩ - x := by rw [htL]; linarith
  have hc0 : t ⟨0, by omega⟩ - x < 0 := by rw [ht0]; linarith
  have htop : Filter.Tendsto F Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun b : ℝ => Real.exp (e ⟨2 * N, by omega⟩ + b * (t ⟨2 * N, by omega⟩ - x)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.atTop_mul_const hc1))
    refine Filter.tendsto_atTop_mono (fun b => ?_) h1
    rw [hF, ← hW]
    exact Finset.single_le_sum (f := fun i => W b i) (fun i _ => (hWpos b i).le) (Finset.mem_univ _)
  have hbot : Filter.Tendsto F Filter.atBot Filter.atTop := by
    have h1 : Filter.Tendsto (fun b : ℝ => Real.exp (e ⟨0, by omega⟩ + b * (t ⟨0, by omega⟩ - x)))
        Filter.atBot Filter.atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.atBot_mul_const_of_neg hc0))
    refine Filter.tendsto_atTop_mono (fun b => ?_) h1
    rw [hF, ← hW]
    exact Finset.single_le_sum (f := fun i => W b i) (fun i _ => (hWpos b i).le) (Finset.mem_univ _)
  have hcoc : Filter.Tendsto F (Filter.cocompact ℝ) Filter.atTop := by
    rw [cocompact_eq_atBot_atTop]
    exact Filter.Tendsto.sup hbot htop
  obtain ⟨b, hb⟩ := hcont.exists_forall_le hcoc
  have hmin : IsLocalMin F b := Filter.Eventually.of_forall hb
  have hzero : ∑ i, W b i * (t i - x) = 0 := hmin.hasDerivAt_eq_zero (hFd b)
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ i, W b i := ⟨_, rfl⟩
  have hS : 0 < S := by
    rw [hSdef]
    exact Finset.sum_pos (fun i _ => hWpos b i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin (2 * N + 1) → ℝ, ∀ i, q i = W b i / S := ⟨_, fun _ => rfl⟩
  have hqpos : ∀ i, 0 < q i := fun i => by rw [hq]; exact div_pos (hWpos b i) hS
  have hq1 : ∑ i, q i = 1 := by
    have h1 : ∑ i, q i = (∑ i, W b i) / S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => hq i
    rw [h1, ← hSdef, div_self hS.ne']
  have hqx : ∑ i, t i * q i = x := by
    have h1 : ∑ i, t i * W b i = x * S := by
      have h2 : ∑ i, W b i * (t i - x) = ∑ i, t i * W b i - x * ∑ i, W b i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hSdef]
      linarith
    have h3 : ∑ i, t i * q i = (∑ i, t i * W b i) / S := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [hq]; ring
    rw [h3, h1, mul_div_assoc, div_self hS.ne', mul_one]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(b * x) - Real.log S := ⟨_, rfl⟩
  have hform : ∀ i, q i = Real.exp (e i + a + b * t i) := by
    intro i
    have h1 : e i + a + b * t i = (e i + b * (t i - x)) - Real.log S := by rw [ha]; ring
    rw [h1, Real.exp_sub, Real.exp_log hS, hq, hW]
  have hlog : ∀ i, Real.log (q i) = e i + a + b * t i := by
    intro i
    rw [hform i, Real.log_exp]
  have hobjq : obj e q = -a - b * x := by
    unfold obj
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (2 * N + 1))),
        (e i - Real.log (q i)) * q i = -a * q i - b * (t i * q i) := by
      intro i _
      rw [hlog]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1, hqx]
    ring
  refine ⟨q, ?_, ?_, a, b, fun i => by rw [hform i, ht i]⟩
  · unfold Feasible
    refine ⟨fun i => (hqpos i).le, hq1, ?_⟩
    rw [← hqx]
    exact Finset.sum_congr rfl fun i _ => by rw [ht]
  · intro q' hq'
    obtain ⟨hq'0, hq'1, hq'x⟩ := hq'
    have hq'x' : ∑ i, t i * q' i = x := by
      rw [← hq'x]
      exact Finset.sum_congr rfl fun i _ => by rw [ht]
    have hD : ∀ i, 0 ≤ q i - q' i - (Real.log (q i) - Real.log (q' i)) * q' i ∧
        (q i - q' i - (Real.log (q i) - Real.log (q' i)) * q' i = 0 → q' i = q i) := by
      intro i
      rcases (hq'0 i).eq_or_lt with h0 | hpos
      · rw [← h0]
        simp only [mul_zero, sub_zero]
        exact ⟨(hqpos i).le, fun h => absurd h (hqpos i).ne'⟩
      · have hr : 0 < q i / q' i := div_pos (hqpos i) hpos
        have hl : Real.log (q i) - Real.log (q' i) = Real.log (q i / q' i) :=
          (Real.log_div (hqpos i).ne' hpos.ne').symm
        have h1 : Real.log (q i / q' i) ≤ q i / q' i - 1 := Real.log_le_sub_one_of_pos hr
        have h2 : (q i / q' i - 1) * q' i = q i - q' i := by
          field_simp
        rw [hl]
        constructor
        · have h3 := mul_le_mul_of_nonneg_right h1 hpos.le
          linarith
        · intro h
          by_contra hne
          have hne1 : q i / q' i ≠ 1 := by
            intro h1'
            rw [div_eq_one_iff_eq hpos.ne'] at h1'
            exact hne h1'.symm
          have h3 := Real.log_lt_sub_one_of_pos hr hne1
          have h4 := mul_lt_mul_of_pos_right h3 hpos
          linarith
    have hsumD : ∑ i, (q i - q' i - (Real.log (q i) - Real.log (q' i)) * q' i) =
        obj e q - obj e q' := by
      rw [hobjq]
      unfold obj
      have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (2 * N + 1))),
          q i - q' i - (Real.log (q i) - Real.log (q' i)) * q' i =
            q i - q' i - a * q' i - b * (t i * q' i) - (e i - Real.log (q' i)) * q' i := by
        intro i _
        rw [hlog]
        ring
      rw [Finset.sum_congr rfl h1]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hq1, hq'1, hq'x']
      ring
    have hnn : 0 ≤ ∑ i, (q i - q' i - (Real.log (q i) - Real.log (q' i)) * q' i) :=
      Finset.sum_nonneg fun i _ => (hD i).1
    refine ⟨by linarith, fun heq => ?_⟩
    have hz : ∑ i, (q i - q' i - (Real.log (q i) - Real.log (q' i)) * q' i) = 0 := by
      rw [hsumD, heq]
      ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hD i).1)).mp hz
    funext i
    exact (hD i).2 (hall i (Finset.mem_univ i))
