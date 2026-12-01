import OMAStatements.S_mo_278445
import Mathlib

open Polynomial Filter Topology

private lemma mem_rootSet_taylor_sub {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f : K[X]} (hf : f ≠ 0) (a : K) (x : L) :
    x - algebraMap K L a ∈ (f.taylor a).rootSet L ↔ x ∈ f.rootSet L := by
  rw [mem_rootSet_of_ne ((taylor_eq_zero a f).not.mpr hf), mem_rootSet_of_ne hf]
  simp [taylor_apply, aeval_comp, map_add]

private lemma exists_translation_equiv {K : Type*} [Field K] {f : K[X]}
    (hf : f ≠ 0) (a : K) :
    ∃ e : f.SplittingField ≃ₐ[K] (f.taylor a).SplittingField,
      ∀ r : f.SplittingField, r ∈ f.rootSet f.SplittingField ↔
        e r - algebraMap K (f.taylor a).SplittingField a ∈
          (f.taylor a).rootSet (f.taylor a).SplittingField := by
  -- Translated roots generate the same algebra, since the translation is by a scalar.
  let : IsSplittingField K f.SplittingField (f.taylor a) := by
    refine ⟨?_, ?_⟩
    · rw [map_taylor]
      exact (SplittingField.splits f).comp_X_add_C _
    · apply top_unique
      rw [← SplittingField.adjoin_rootSet f]
      apply Algebra.adjoin_le
      intro x hx
      let S := Algebra.adjoin K ((f.taylor a).rootSet f.SplittingField)
      change x ∈ S
      have hx' := (mem_rootSet_taylor_sub hf a x).2 hx
      have h := S.add_mem (Algebra.subset_adjoin hx') (S.algebraMap_mem a)
      simpa only [sub_add_cancel] using h
  let e := IsSplittingField.algEquiv f.SplittingField (f.taylor a)
  refine ⟨e, fun r ↦ ?_⟩
  rw [mem_rootSet_taylor_sub hf a, mem_rootSet_of_ne hf, mem_rootSet_of_ne hf,
    aeval_algHom_apply, ← map_zero e]
  exact e.injective.eq_iff.symm

private lemma taylor_ne_self {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hf : 0 < f.natDegree) {a : K} (ha : a ≠ 0) :
    f.taylor a ≠ f := by
  intro heq
  -- The coefficient just below the leading term varies linearly with the translation.
  let k := f.natDegree - 1
  let p := f.hasseDeriv k
  have hk : 1 + k = f.natDegree := by dsimp [k]; omega
  have hp : p.natDegree ≤ 1 := by
    exact (natDegree_hasseDeriv_le f k).trans (by omega)
  have he : p.eval a = p.eval 0 := by
    rw [show p.eval a = (f.taylor a).coeff k from (taylor_coeff a f k).symm,
      show p.eval 0 = (f.taylor 0).coeff k from (taylor_coeff 0 f k).symm,
      heq, taylor_zero]
  have hlinear := congrArg (fun q : K[X] => q.eval a) (eq_X_add_C_of_natDegree_le_one hp)
  have hprod : p.coeff 1 * a = 0 := by
    simp only [eval_add, eval_mul, eval_C, eval_X] at hlinear
    rw [he, ← coeff_zero_eq_eval_zero] at hlinear
    exact add_right_cancel (hlinear.symm.trans (zero_add _).symm)
  have hcoeff : p.coeff 1 ≠ 0 := by
    change (f.hasseDeriv k).coeff 1 ≠ 0
    rw [hasseDeriv_coeff, hk, coeff_natDegree]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega))))
      (leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf))
  exact (mul_ne_zero hcoeff ha) hprod

private lemma exists_small_translation {K : Type*} [Field K] [CharZero K]
    (embedding : K →+* ℂ) (f : K[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ i : ℕ,
      ‖embedding ((f.taylor (a : K)).coeff i) - embedding (f.coeff i)‖ < ε := by
  let value (i : ℕ) (x : ℝ) : ℂ := (f.hasseDeriv i).eval₂ embedding (x : ℂ)
  have hvalue (i : ℕ) (a : ℚ) :
      value i (a : ℝ) = embedding ((f.taylor (a : K)).coeff i) := by
    rw [taylor_coeff]
    change (f.hasseDeriv i).eval₂ embedding (Complex.ofReal (a : ℝ)) = _
    rw [Complex.ofReal_ratCast, ← map_ratCast embedding, eval₂_at_apply]
  have hzero (i : ℕ) : value i 0 = embedding (f.coeff i) := by
    simpa only [Rat.cast_zero, taylor_zero] using hvalue i 0
  have hnear (i : ℕ) :
      ∀ᶠ x in 𝓝 (0 : ℝ), ‖value i x - embedding (f.coeff i)‖ < ε := by
    have hc : Continuous (value i) :=
      ((f.hasseDeriv i).continuous_eval₂ embedding).comp Complex.continuous_ofReal
    simpa only [dist_eq_norm, hzero] using
      Metric.tendsto_nhds.mp (hc.continuousAt (x := 0)) ε hε
  -- Only the coefficients up to the degree can change under translation.
  have hall := (Finset.eventually_all (Finset.range (f.natDegree + 1))).mpr (fun i _ ↦ hnear i)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨a, ha, haδ⟩ := exists_rat_btwn hδ
  refine ⟨a, by exact_mod_cast (ne_of_gt ha), fun i ↦ ?_⟩
  by_cases hi : i ≤ f.natDegree
  · have hadist : dist (a : ℝ) 0 < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos ha]
    rw [← hvalue]
    exact hball hadist i (Finset.mem_range.mpr (by omega))
  · have hlt : f.natDegree < i := Nat.lt_of_not_ge hi
    have ht : (f.taylor (a : K)).natDegree < i := by simpa only [natDegree_taylor]
    simpa only [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt ht,
      map_zero, sub_zero, norm_zero] using hε

theorem OMA.solution : type_of% @OMA.S_mo_278445.main := by
  constructor
  · intro K _ _ embedding f hf ε hε
    obtain ⟨a, ha, hclose⟩ := exists_small_translation embedding f hε
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    exact ⟨a, ha, taylor_ne_self hf (Rat.cast_ne_zero.mpr ha),
      natDegree_taylor f _, leadingCoeff_taylor _ f, hclose, exists_translation_equiv hf0 _⟩
  · intro f g hfg
    have h : ¬ ∀ i : ℕ, f.coeff i = g.coeff i := fun he ↦ hfg (Polynomial.ext he)
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨i, Int.one_le_abs (sub_ne_zero.mpr hi)⟩
