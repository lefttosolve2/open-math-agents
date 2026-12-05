import OMAStatements.S_mo_403768
import Mathlib

open scoped ContDiff

theorem OMA.aux403768_seg {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ∀ (n : ℕ) (b : Set.Icc (0 : ℝ) 1 → Y), b ∈ OMA.S_mo_403768.segmentCurves Y n →
      ∃ c : ℕ → Y, ∀ t : Set.Icc (0 : ℝ) 1,
        b t = ∑ k ∈ Finset.range (n + 1), t.val ^ k • c k := by
  intro n
  induction n with
  | zero =>
    intro b hb
    obtain ⟨v, rfl⟩ := hb
    exact ⟨fun _ => v, fun t => by simp⟩
  | succ n ih =>
    intro b hb
    obtain ⟨l, hl, r, hr, rfl⟩ := hb
    obtain ⟨a, ha⟩ := ih l hl
    obtain ⟨d, hd⟩ := ih r hr
    refine ⟨fun k => (if k ≤ n then a k else 0) + (if k = 0 then 0 else d (k - 1) - a (k - 1)),
      fun t => ?_⟩
    have h1 : ∑ k ∈ Finset.range (n + 1 + 1), t.val ^ k • (if k ≤ n then a k else 0)
        = ∑ k ∈ Finset.range (n + 1), t.val ^ k • a k := by
      rw [Finset.sum_range_succ, if_neg (by omega), smul_zero, add_zero]
      exact Finset.sum_congr rfl (fun k hk => by
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])
    have h2 : ∑ k ∈ Finset.range (n + 1 + 1),
          t.val ^ k • (if k = 0 then 0 else d (k - 1) - a (k - 1))
        = t.val • ∑ k ∈ Finset.range (n + 1), t.val ^ k • d k
          - t.val • ∑ k ∈ Finset.range (n + 1), t.val ^ k • a k := by
      rw [Finset.sum_range_succ', if_pos rfl, smul_zero, add_zero, Finset.smul_sum,
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [if_neg (by omega), Nat.add_sub_cancel, smul_sub, pow_succ', mul_smul, mul_smul]
    simp only [smul_add, Finset.sum_add_distrib]
    rw [h1, h2, ha t, hd t, sub_smul, one_smul]
    abel

theorem OMA.aux403768_poly {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ∀ (i m : ℕ) (c : ℕ → Y), i < m →
      iteratedDeriv i (fun t : ℝ => ∑ k ∈ Finset.range m, t ^ k • c k) 0
        = (i.factorial : ℝ) • c i := by
  intro i
  induction i with
  | zero =>
    intro m c hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp [Finset.sum_range_succ']
  | succ i ih =>
    intro m c hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hderiv : deriv (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k • c k)
        = fun t : ℝ => ∑ k ∈ Finset.range m, t ^ k • (((k : ℝ) + 1) • c (k + 1)) := by
      funext t
      have h : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), t ^ k • c k)
          (∑ k ∈ Finset.range (m + 1), (((k : ℝ) * t ^ (k - 1)) • c k)) t :=
        HasDerivAt.fun_sum (fun k _ => (hasDerivAt_pow k t).smul_const (c k))
      rw [h.deriv, Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Nat.add_sub_cancel, smul_smul]
      congr 1
      push_cast
      ring
    rw [iteratedDeriv_succ', hderiv, ih m _ (by omega), smul_smul, Nat.factorial_succ]
    congr 1
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  intro X Y _ _ _ _ n f hf hseg
  refine ⟨0, fun i => ((i.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ i f 0, fun y => ?_⟩
  have hb : (fun t : Set.Icc (0 : ℝ) 1 => (1 - t.val) • (0 : X) + t.val • y) ∈
      OMA.S_mo_403768.segmentCurves X 1 :=
    ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := OMA.aux403768_seg n _ (hseg _ hb)
  have hgt : ∀ t : ℝ, ((1 : ℝ →L[ℝ] ℝ).smulRight y) t = t • y := fun t => by simp
  have hEq : Set.EqOn (f ∘ ((1 : ℝ →L[ℝ] ℝ).smulRight y))
      (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), t ^ k • c k) (Set.Icc 0 1) := by
    intro t ht
    have := hc ⟨t, ht⟩
    simpa using this
  have hfg : ContDiff ℝ (n : ℕ∞ω) (f ∘ ((1 : ℝ →L[ℝ] ℝ).smulRight y)) :=
    hf.comp ((1 : ℝ →L[ℝ] ℝ).smulRight y).contDiff
  have hP : ContDiff ℝ (n : ℕ∞ω) (fun t : ℝ => ∑ k ∈ Finset.range (n + 1), t ^ k • c k) :=
    ContDiff.sum (fun k _ => (contDiff_id.pow k).smul contDiff_const)
  have hkey : ∀ i, i ≤ n →
      iteratedFDeriv ℝ i f 0 (fun _ => y) = (i.factorial : ℝ) • c i := by
    intro i hi
    have hi' : ((i : ℕ) : ℕ∞ω) ≤ ((n : ℕ) : ℕ∞ω) := by exact_mod_cast hi
    have h1 : iteratedDeriv i (f ∘ ((1 : ℝ →L[ℝ] ℝ).smulRight y)) 0
        = iteratedFDeriv ℝ i f 0 (fun _ => y) := by
      rw [iteratedDeriv_eq_iteratedFDeriv,
        ((1 : ℝ →L[ℝ] ℝ).smulRight y).iteratedFDeriv_comp_right hf 0 hi']
      simp
    have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc_zero_one
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    rw [← h1, ← iteratedDerivWithin_eq_iteratedDeriv hU ((hfg.of_le hi').contDiffAt) h0,
      iteratedDerivWithin_congr hEq h0,
      iteratedDerivWithin_eq_iteratedDeriv hU ((hP.of_le hi').contDiffAt) h0]
    exact OMA.aux403768_poly i (n + 1) c (by omega)
  have hfy : f y = ∑ k ∈ Finset.range (n + 1), c k := by
    have := hc ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    simpa using this
  rw [hfy]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [sub_zero, ContinuousMultilinearMap.smul_apply]
  rw [hkey i hi', smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
