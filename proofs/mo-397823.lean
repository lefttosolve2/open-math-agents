import OMAStatements.S_mo_397823
import Mathlib

-- Problem: mo-397823
-- Upstream: https://mathoverflow.net/questions/397823
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux397823

open Filter

/-- existence of the tilt parameter -/
theorem exists_b {ι : Type} [Fintype ι] (e t : ι → ℝ) (x : ℝ) (i0 i1 : ι)
    (h0 : t i0 < x) (h1 : x < t i1) :
    ∃ b : ℝ, ∑ i, Real.exp (e i + b * t i) * (t i - x) = 0 := by
  let h : ℝ → ℝ := fun b => ∑ i, Real.exp (e i + b * (t i - x))
  have hcont : Continuous h := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact Real.continuous_exp.comp (by fun_prop)
  have hge : ∀ (i : ι) (b : ℝ), Real.exp (e i + b * (t i - x)) ≤ h b := fun i b =>
    Finset.single_le_sum (f := fun i => Real.exp (e i + b * (t i - x)))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hlim : Tendsto h (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop]
    refine Tendsto.sup ?_ ?_
    · refine tendsto_atTop_mono (hge i0) ?_
      refine Real.tendsto_exp_atTop.comp ?_
      refine tendsto_atTop_add_const_left _ _ ?_
      exact tendsto_id.atBot_mul_const_of_neg (by linarith)
    · refine tendsto_atTop_mono (hge i1) ?_
      refine Real.tendsto_exp_atTop.comp ?_
      refine tendsto_atTop_add_const_left _ _ ?_
      exact tendsto_id.atTop_mul_const (by linarith)
  obtain ⟨b, hb⟩ := hcont.exists_forall_le hlim
  have hmin : IsLocalMin h b := Filter.Eventually.of_forall hb
  have hd : HasDerivAt h (∑ i, Real.exp (e i + b * (t i - x)) * (1 * (t i - x))) b := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact (((hasDerivAt_id' b).mul_const (t i - x)).const_add (e i)).exp
  have hz := hmin.hasDerivAt_eq_zero hd
  refine ⟨b, ?_⟩
  have e1 : ∀ i, Real.exp (e i + b * (t i - x)) * (1 * (t i - x))
      = Real.exp (-(b * x)) * (Real.exp (e i + b * t i) * (t i - x)) := by
    intro i
    rw [one_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun i _ => e1 i, ← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.exp_pos _).ne'

theorem gibbs {ι : Type} [Fintype ι] (e t : ι → ℝ) (x : ℝ) (i0 i1 : ι)
    (h0 : t i0 < x) (h1 : x < t i1) :
    ∃ q : ι → ℝ, ((∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ ∑ i, t i * q i = x) ∧
      (∀ q' : ι → ℝ, ((∀ i, 0 ≤ q' i) ∧ ∑ i, q' i = 1 ∧ ∑ i, t i * q' i = x) →
        ∑ i, (e i - Real.log (q' i)) * q' i ≤ ∑ i, (e i - Real.log (q i)) * q i ∧
        (∑ i, (e i - Real.log (q' i)) * q' i = ∑ i, (e i - Real.log (q i)) * q i → q' = q)) ∧
      ∃ a b : ℝ, ∀ i, q i = Real.exp (e i + a + b * t i) := by
  obtain ⟨b, hb⟩ := exists_b e t x i0 i1 h0 h1
  have hZ : 0 < ∑ i, Real.exp (e i + b * t i) :=
    Finset.sum_pos' (fun i _ => (Real.exp_pos _).le) ⟨i0, Finset.mem_univ _, Real.exp_pos _⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∑ i, Real.exp (e i + b * t i) := ⟨_, rfl⟩
  rw [← hZdef] at hZ
  have hq : ∀ i, Real.exp (e i + -Real.log Z + b * t i) = Real.exp (e i + b * t i) / Z := by
    intro i
    rw [show e i + -Real.log Z + b * t i = (e i + b * t i) - Real.log Z by ring, Real.exp_sub,
      Real.exp_log hZ]
  have hqpos : ∀ i, 0 < Real.exp (e i + -Real.log Z + b * t i) := fun i => Real.exp_pos _
  have hs1 : ∑ i, Real.exp (e i + -Real.log Z + b * t i) = 1 := by
    rw [Finset.sum_congr rfl fun i _ => hq i, ← Finset.sum_div, ← hZdef, div_self hZ.ne']
  have hs2 : ∑ i, t i * Real.exp (e i + -Real.log Z + b * t i) = x := by
    have e1 : ∀ i, t i * Real.exp (e i + -Real.log Z + b * t i)
        = Real.exp (e i + b * t i) * (t i - x) / Z
          + x * Real.exp (e i + -Real.log Z + b * t i) := by
      intro i; rw [hq]; ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← Finset.sum_div, hb,
      ← Finset.mul_sum, hs1]
    simp
  have hlog : ∀ i, Real.log (Real.exp (e i + -Real.log Z + b * t i))
      = e i + -Real.log Z + b * t i := fun i => Real.log_exp _
  refine ⟨fun i => Real.exp (e i + -Real.log Z + b * t i), ⟨fun i => (hqpos i).le, hs1, hs2⟩, ?_,
    -Real.log Z, b, fun i => rfl⟩
  intro q' ⟨hq'0, hq'1, hq'2⟩
  simp only
  obtain ⟨q, hqdef⟩ : ∃ q : ι → ℝ, q = fun i => Real.exp (e i + -Real.log Z + b * t i) :=
    ⟨_, rfl⟩
  have hqi : ∀ i, Real.exp (e i + -Real.log Z + b * t i) = q i := fun i => by rw [hqdef]
  simp only [hqi] at hqpos hs1 hs2 hlog ⊢
  have hqe : (fun i => q i) = q := rfl
  -- comparison terms
  have hR : ∑ i, ((Real.log Z - b * t i) * q' i + (q i - q' i))
      = ∑ i, (e i - Real.log (q i)) * q i := by
    have e1 : ∀ i, (Real.log Z - b * t i) * q' i + (q i - q' i)
        = Real.log Z * q' i - b * (t i * q' i) + q i - q' i := fun i => by ring
    have e2 : ∀ i, (e i - Real.log (q i)) * q i = Real.log Z * q i - b * (t i * q i) := by
      intro i; rw [hlog]; ring
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs1, hs2, hq'1,
      hq'2]
    ring
  have hstrict : ∀ i, q' i ≠ q i →
      (e i - Real.log (q' i)) * q' i < (Real.log Z - b * t i) * q' i + (q i - q' i) := by
    intro i hne
    rcases (hq'0 i).eq_or_lt with h0 | hpos
    · rw [← h0]
      have := hqpos i
      simp
      exact this
    · have hr : 0 < q i / q' i := div_pos (hqpos i) hpos
      have hr1 : q i / q' i ≠ 1 := by
        intro h
        rw [div_eq_one_iff_eq hpos.ne'] at h
        exact hne h.symm
      have hlt := Real.log_lt_sub_one_of_pos hr hr1
      rw [Real.log_div (hqpos i).ne' hpos.ne', hlog] at hlt
      have h2 := mul_lt_mul_of_pos_right hlt hpos
      have h3 : (q i / q' i - 1) * q' i = q i - q' i := by field_simp
      rw [h3] at h2
      linarith
  have hle : ∀ i, (e i - Real.log (q' i)) * q' i
      ≤ (Real.log Z - b * t i) * q' i + (q i - q' i) := by
    intro i
    by_cases hne : q' i = q i
    · rw [hne, hlog]; apply le_of_eq; ring
    · exact (hstrict i hne).le
  refine ⟨?_, ?_⟩
  · rw [← hR]
    exact Finset.sum_le_sum fun i _ => hle i
  · intro heq
    by_contra hne
    have : ∃ i, q' i ≠ q i := by
      by_contra hall
      exact hne (funext fun i => not_not.mp fun h => hall ⟨i, h⟩)
    obtain ⟨i, hi⟩ := this
    have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hstrict i hi⟩
    rw [hR] at this
    linarith

end OMA.Aux397823

theorem OMA.solution : type_of% @OMA.S_mo_397823.main := by
  intro N hN e x hx1 hx2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨q, hf, hopt, a, b, hab⟩ := OMA.Aux397823.gibbs e
    (fun i : Fin (2 * N + 1) => (((i : ℕ) : ℝ) - N) / N) x 0 (Fin.last (2 * N))
    (by
      have : (-(N : ℝ)) / N = -1 := by field_simp
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub]
      rw [this]; exact hx1)
    (by
      have : (2 * (N : ℝ) - (N : ℝ)) / N = 1 := by field_simp; ring
      simp only [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat]
      rw [this]; exact hx2)
  refine ⟨q, hf, ?_, a, b, fun i => by rw [hab i]⟩
  intro q' hq'
  exact hopt q' hq'
