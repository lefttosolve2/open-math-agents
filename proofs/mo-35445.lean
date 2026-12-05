import OMAStatements.S_mo_35445

import Mathlib

open OMA.S_mo_35445 Filter
open scoped Topology Matrix.Norms.Frobenius ENNReal NNReal

private theorem isolatePower (s : Finset ℂ) (b : ℂ) (hb : b ∉ s) (r : ℝ) (hr : 0 ≤ r) :
    ∀ (a : ℂ) (w : ℂ → ℂ), a ≠ 0 → ∀ C : ℝ,
      (∀ k : ℕ, ‖a*b^k + ∑ z ∈ s, w z*z^k‖ ≤ C*r^k) → ‖b‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a w ha C h
    by_contra! hbr
    have hbpos : 0 < ‖b‖ := hr.trans_lt hbr
    have hj : Tendsto (fun k : ℕ => C * (r/‖b‖)^k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r/‖b‖) ((div_lt_one hbpos).2 hbr)).const_mul C
    apply (norm_pos_iff.mpr ha).not_ge
    apply ge_of_tendsto hj
    filter_upwards with k
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hbpos k)]
    simpa [norm_mul] using h k
  | @insert c s hc ih =>
    intro a w ha C h
    have hbc : b ≠ c := fun e => hb (by simp [e])
    have hbs : b ∉ s := fun e => hb (Finset.mem_insert_of_mem e)
    apply ih hbs (a*(b-c)) (fun z => w z*(z-c)) (mul_ne_zero ha (sub_ne_zero.mpr hbc)) (C*r+‖c‖*C)
    intro k
    let f := fun k : ℕ => a*b^k + ∑ z ∈ insert c s, w z*z^k
    have eqn : a*(b-c)*b^k + ∑ z ∈ s, w z*(z-c)*z^k = f (k+1)-c*f k := by
      simp only [f, Finset.sum_insert hc, pow_succ, mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsum : ∑ z ∈ s, w z*(z-c)*z^k =
          (∑ z ∈ s, w z*(z^k*z)) - ∑ z ∈ s, c*(w z*z^k) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z hz
        ring
      rw [hsum]
      ring
    rw [eqn]
    calc
      _ ≤ ‖f (k+1)‖ + ‖c*f k‖ := norm_sub_le _ _
      _ ≤ C*r^(k+1) + ‖c‖*(C*r^k) := by rw [norm_mul]; exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h k) (norm_nonneg _))
      _ = _ := by rw [pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_35445.main := by
  classical
  intro n A hn
  letI : NeZero n := ⟨hn.ne'⟩
  let T : Module.End ℂ (Fin n → ℂ) := A.toLin'
  let N := T.maxGenEigenspace
  have hfin : {z | N z ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep T.independent_maxGenEigenspace
  let S := hfin.toFinset
  let m := fun z => Module.finrank ℂ (N z)
  have hmem (z : ℂ) : z ∈ S ↔ z ∈ spectrum ℂ A := by
    change z ∈ hfin.toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    change T.HasUnifEigenvalue z ⊤ ↔ _
    rw [Module.End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)]
    exact Module.End.hasEigenvalue_iff_mem_spectrum.trans (by simp [T])
  have heigen (z : ℂ) : eigen n A z ↔ z ∈ spectrum ℂ A := by
    rw [← Matrix.spectrum_toLin' A, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    constructor
    · rintro ⟨v, ⟨i, hi⟩, hv⟩
      exact Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        ⟨Module.End.mem_eigenspace_iff.mpr (funext hv), fun e => hi (congrFun e i)⟩
    · intro h
      obtain ⟨v, hv⟩ := h.exists_hasUnifEigenvector
      refine ⟨v, ?_, fun i => congrFun (Module.End.mem_eigenspace_iff.mp hv.1) i⟩
      by_contra! hall
      exact hv.2 (funext hall)
  have ht (k : ℕ) : (A^k).trace = ∑ z ∈ S, (m z : ℂ) * z^k := by
    have hs := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top
    have hmap := fun z => T.mapsTo_maxGenEigenspace_of_comm ((Commute.refl T).pow_right k) z
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow]
    change LinearMap.trace ℂ _ (T ^ k) = _
    rw [LinearMap.trace_eq_sum_trace_restrict' hs hfin hmap]
    apply Finset.sum_congr rfl
    intro z hz
    let U := T.restrict (T.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) z)
    have hU : IsNilpotent (U - algebraMap ℂ _ z) := T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z
    have hrest : (T ^ k).restrict (hmap z) = U ^ k := (Module.End.pow_restrict _ _).symm
    rw [hrest]
    clear hrest hmap
    induction k with
    | zero => simp [m, U, N, LinearMap.trace_one]
    | succ k ih =>
      rw [pow_succ, Module.End.mul_eq_comp,
        LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z ((Commute.refl U).pow_left k) hU,
        ih, pow_succ]
      ring
  have msum : ∑ z ∈ S, m z = n := by
    have h := ht 0
    have hc : (n : ℂ) = ∑ z ∈ S, (m z : ℂ) := by simpa using h
    exact_mod_cast hc.symm
  obtain ⟨b, hb, hbr⟩ := spectrum.exists_nnnorm_eq_spectralRadius A
  have hmax (z : ℂ) (hz : z ∈ spectrum ℂ A) : ‖z‖ ≤ ‖b‖ := by
    have h : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := le_iSup_of_le z (le_iSup_of_le hz le_rfl)
    rw [← hbr] at h
    exact_mod_cast h
  have hrho : rho n A = ‖b‖ := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨b, (heigen _).2 hb, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax z ((heigen _).1 hz)⟩
  have hu (k : ℕ) : upper n A k = ‖A^k‖ ^ (1/(k:ℝ)) := by
    simp [upper, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Real.rpow_two]
  have hlow (k : ℕ) : lower n A k = (‖(A^k).trace‖ / n) ^ (1/(k:ℝ)) := rfl
  rw [hrho]
  refine ⟨fun k hk => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hlow, one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (norm_nonneg _) (by exact_mod_cast hk),
      Real.rpow_natCast, div_le_iff₀ (by exact_mod_cast hn), ht]
    calc
      _ ≤ ∑ z ∈ S, ‖(m z : ℂ) * z^k‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ S, (m z : ℝ) * ‖b‖^k := by
        apply Finset.sum_le_sum
        intro z hz
        simpa [norm_mul] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (hmax z ((hmem z).1 hz)) k) (Nat.cast_nonneg (m z) : (0:ℝ) ≤ _)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, msum, mul_comm]
  · obtain ⟨v, ⟨i, hi⟩, hv⟩ := (heigen b).2 hb
    let V : Mat n := fun j _ => v j
    have hV : V ≠ 0 := fun e => hi (congrFun (congrFun e i) i)
    have he : A * V = b • V := by ext j l; exact hv j
    have hep (d : ℕ) : A^d * V = b^d • V := by
      induction d with
      | zero => simp
      | succ d ih => rw [pow_succ, mul_assoc, he, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm b]
    have e := norm_mul_le (A^k) V
    rw [hep, norm_smul, norm_pow] at e
    rw [hu, one_div, Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (norm_nonneg _) (by exact_mod_cast hk), Real.rpow_natCast]
    exact le_of_mul_le_mul_right e (norm_pos_iff.mpr hV)
  · have h := (ENNReal.continuousAt_toReal (by rw [← hbr]; simp)).tendsto.comp
        (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
    rw [← hbr] at h
    have h' : Tendsto (fun k : ℕ => upper n A k) atTop (𝓝 ‖b‖) := by
      simpa [Function.comp_def, hu, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using h
    exact h'.comp (tendsto_add_atTop_nat 1)
  · intro ε hε
    by_contra! bad
    let r := max 0 (‖b‖ - ε)
    have hr : 0 ≤ r := le_max_left _ _
    have hbpos : 0 < ‖b‖ := by
      have h := bad 1 (by decide)
      have hp : 0 ≤ lower n A 1 := by rw [hlow]; positivity
      linarith
    have hrb : r < ‖b‖ := max_lt hbpos (by linarith)
    have hbS := (hmem b).2 hb
    have hm : m b ≠ 0 := by
      have hN : N b ≠ ⊥ := hfin.mem_toFinset.mp hbS
      haveI := Submodule.nontrivial_iff_ne_bot.mpr hN
      exact (Module.finrank_pos_iff.mpr inferInstance).ne'
    have hbnd (k : ℕ) : ‖(A^(k+1)).trace‖ ≤ (n:ℝ)*r^(k+1) := by
      have e := (bad (k+1) (by omega)).trans (le_max_right 0 _)
      rw [hlow, one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hr (by positivity), Real.rpow_natCast,
        div_le_iff₀ (by exact_mod_cast hn)] at e
      simpa [mul_comm] using e
    apply hrb.not_ge
    apply isolatePower (S.erase b) b (Finset.notMem_erase _ _) r hr
      ((m b : ℂ)*b) (fun z => (m z : ℂ)*z) (mul_ne_zero (by exact_mod_cast hm) (norm_pos_iff.mp hbpos)) ((n:ℝ)*r)
    intro k
    have h := hbnd k
    rw [ht, ← Finset.add_sum_erase S _ hbS] at h
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
