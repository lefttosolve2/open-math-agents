import OMAStatements.S_mo_296515
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Function

namespace OMA.S_mo_296515

private theorem finite_latticePoints {m n : ℕ}
    (V : Fin m → Finset (Fin n → ℤ)) (a : Fin m → Fin n → ℤ) (b : Fin m → ℕ) :
    (latticePoints V a b).Finite := by
  let f := fun x : Fin m → Fin n → ℝ => ∑ i, (b i : ℝ) • (x i - latticeCast (a i))
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    have hscalar : Continuous (fun _ : Fin m → Fin n → ℝ => (b i : ℝ)) := continuous_const
    have hvector : Continuous (fun x : Fin m → Fin n → ℝ => x i - latticeCast (a i)) :=
      (continuous_apply i).sub continuous_const
    exact hscalar.smul hvector
  have hcompact : IsCompact {x : Fin m → Fin n → ℝ | ∀ i, x i ∈ polytope (V i)} :=
    isCompact_pi_infinite fun i =>
      ((V i).finite_toSet.image latticeCast).isCompact_convexHull ℝ
  have hemb : Topology.IsClosedEmbedding (latticeCast (n := n)) :=
    Topology.IsClosedEmbedding.piMap fun _ => Real.isClosedEmbedding_intCast
  have hpre := (hemb.isCompact_preimage (hcompact.image hf)).finite_of_discrete
  refine hpre.subset ?_
  rintro z ⟨x, hx, hz⟩
  exact ⟨x, hx, hz.symm⟩

private theorem ncard_latticePoints_translate {m n : ℕ}
    (V : Fin m → Finset (Fin n → ℤ)) (a : Fin m → Fin n → ℤ) (b : Fin m → ℕ) :
    (latticePoints V a b).ncard = (latticePoints V 0 b).ncard := by
  let t : Fin n → ℤ := ∑ i, b i • a i
  have ht : latticeCast t = ∑ i, (b i : ℝ) • latticeCast (a i) := by
    ext j
    simp [t, latticeCast, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul]
  have hcasts (z : Fin n → ℤ) : latticeCast (z + t) = latticeCast z + latticeCast t := by
    ext j
    simp [latticeCast]
  have hmem (z : Fin n → ℤ) :
      z ∈ latticePoints V a b ↔ z + t ∈ latticePoints V 0 b := by
    simp only [latticePoints, Set.mem_ofPred_eq, hcasts, ht, smul_sub,
      Finset.sum_sub_distrib]
    have hz : latticeCast (0 : Fin n → ℤ) = 0 := by ext j; simp [latticeCast]
    simp only [Pi.zero_apply, hz, smul_zero, Finset.sum_const_zero, sub_zero]
    exact exists_congr fun x => and_congr_right fun _ => eq_sub_iff_add_eq
  refine Set.ncard_congr (fun z _ => z + t) (fun z hz => (hmem z).mp hz)
    (fun _ _ _ _ h => add_right_cancel h) ?_
  intro z hz
  exact ⟨z - t, (hmem _).mpr (by simpa using hz), sub_add_cancel z t⟩

private theorem latticePoints_mono {m n : ℕ}
    (V : Fin m → Finset (Fin n → ℤ)) (a : Fin m → Fin n → ℤ)
    (ha : ∀ i, a i ∈ V i) {b c : Fin m → ℕ} (hbc : b ≤ c) :
    latticePoints V a b ⊆ latticePoints V a c := by
  rintro z ⟨x, hx, hz⟩
  let y := fun i => AffineMap.lineMap (latticeCast (a i)) (x i) ((b i : ℝ) / (c i : ℝ))
  have hle (i : Fin m) : (b i : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hbc i
  refine ⟨y, ?_, hz.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · intro i
    have ha' : latticeCast (a i) ∈ polytope (V i) :=
      subset_convexHull ℝ _ ⟨a i, ha i, rfl⟩
    exact (convex_convexHull ℝ _).lineMap_mem ha' (hx i)
      ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_le_one_of_le₀ (hle i)
        (Nat.cast_nonneg _)⟩
  · simp only [y, AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul]
    by_cases hc : (c i : ℝ) = 0
    · have hb : (b i : ℝ) = 0 := le_antisymm ((hle i).trans_eq hc) (Nat.cast_nonneg _)
      simp [hc, hb]
    · rw [mul_div_cancel₀ _ hc]

private theorem sample_nonneg {m : ℕ} (k : Fin m → ℤ) {r : ℕ} (hr : 1 ≤ r)
    (i : Fin m) : 0 ≤ k i + (r : ℤ) * max 0 (-k i) := by
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have h := mul_le_mul_of_nonneg_right hr' (le_max_left 0 (-k i))
  rw [one_mul] at h
  have hm := le_max_right 0 (-k i)
  linarith

private theorem monotone_stage {m n : ℕ} (V : Fin m → Finset (Fin n → ℤ))
    (a : Fin m → Fin n → ℤ) (ha : ∀ i, a i ∈ V i) (k : Fin m → ℤ) :
    Monotone (stage V a k) := by
  apply monotone_nat_of_le_succ
  intro j
  cases j with
  | zero => exact Set.empty_subset _
  | succ j =>
    apply latticePoints_mono V a ha
    intro i
    apply Int.toNat_le_toNat
    have h := mul_le_mul_of_nonneg_right
      (show ((j + 1 : ℕ) : ℤ) ≤ ((j + 1 + 1 : ℕ) : ℤ) by omega)
      (le_max_left 0 (-k i))
    exact add_le_add_right h (k i)

private noncomputable def affineRestriction {m : ℕ} (p : MvPolynomial (Fin m) ℚ)
    (k v : Fin m → ℤ) : Polynomial ℚ :=
  p.eval₂ Polynomial.C fun i => Polynomial.C (k i : ℚ) +
    Polynomial.C (v i : ℚ) * Polynomial.X

private theorem eval_affineRestriction {m : ℕ} (p : MvPolynomial (Fin m) ℚ)
    (k v : Fin m → ℤ) (t : ℚ) :
    (affineRestriction p k v).eval t = p.eval (fun i => (k i : ℚ) + t * (v i : ℚ)) := by
  change Polynomial.evalRingHom t (affineRestriction p k v) = _
  unfold affineRestriction
  rw [MvPolynomial.eval₂_comp_left]
  have he : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℚ := by
    ext x
    simp
  rw [he, MvPolynomial.eval₂_id]
  apply congrArg (fun f : Fin m → ℚ => p.eval f)
  funext i
  simp [mul_comm]

private theorem natDegree_affineRestriction {m : ℕ} (p : MvPolynomial (Fin m) ℚ)
    (k v : Fin m → ℤ) : (affineRestriction p k v).natDegree ≤ p.totalDegree := by
  classical
  unfold affineRestriction
  rw [MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (MvPolynomial.le_totalDegree he)))
  intro i _
  refine (Polynomial.natDegree_pow_le_of_le _ ?_).trans_eq (mul_one _)
  refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private def zeroOrigin (q : Polynomial ℚ) (t : ℚ) : ℚ :=
  if t = 0 then 0 else q.eval t

private theorem extrapolate_zero (q : Polynomial ℚ) (d : ℕ) (hd : q.natDegree ≤ d) :
    q.eval 0 = ∑ j ∈ Finset.range (d + 1),
      (-1 : ℚ) ^ j * (d.choose j : ℚ) * (zeroOrigin q (j + 1) - zeroOrigin q j) := by
  let g : ℚ → ℚ := fun t => if t = 0 then q.eval 0 else 0
  have hsplit : q.eval = zeroOrigin q + g := by
    funext t
    by_cases ht : t = 0 <;> simp [zeroOrigin, g, ht]
  have hg : (fwdDiff (1 : ℚ))^[d + 1] g 0 = (-1 : ℚ) ^ (d + 1) * q.eval 0 := by
    rw [fwdDiff_iter_eq_sum_shift, Finset.sum_eq_single 0]
    · simp [g, zsmul_eq_mul]
    · intro j _ hj
      have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
      simp [g, hj']
    · simp
  have hzero := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (P := q) (Nat.lt_succ_of_le hd)) 0
  rw [hsplit, fwdDiff_iter_add, Pi.add_apply, Pi.zero_apply, hg, pow_succ] at hzero
  have hdiff : (fwdDiff (1 : ℚ))^[d + 1] (zeroOrigin q) 0 = (-1 : ℚ) ^ d * q.eval 0 := by
    linarith only [hzero]
  calc
    q.eval 0 = (-1 : ℚ) ^ d * ((fwdDiff (1 : ℚ))^[d + 1] (zeroOrigin q) 0) := by
      rw [hdiff, ← mul_assoc, ← mul_pow]
      norm_num
    _ = _ := by
      rw [Function.iterate_succ_apply, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      simp only [fwdDiff, nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_mul,
        Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      rw [← mul_assoc, ← mul_assoc, ← pow_add,
        show d + (d - j) = j + 2 * (d - j) by omega, pow_add, pow_mul]
      norm_num

private theorem count_entries {m n : ℕ} (V : Fin m → Finset (Fin n → ℤ))
    (a : Fin m → Fin n → ℤ) (k : Fin m → ℤ) (hmono : Monotone (stage V a k))
    (j : ℕ) :
    ((entryLayer V a k j).ncard : ℚ) =
      ((stage V a k (j + 1)).ncard : ℚ) - ((stage V a k j).ncard : ℚ) := by
  have h := Set.ncard_sdiff_add_ncard_of_subset (hmono (Nat.le_succ j))
    (finite_latticePoints V a (sample k (j + 1)))
  apply eq_sub_of_add_eq
  exact_mod_cast h

end OMA.S_mo_296515

open OMA.S_mo_296515 in
theorem OMA.solution : type_of% @OMA.S_mo_296515.main := by
  intro m n V hV p hp hagree
  choose a ha using hV
  refine ⟨a, ha, fun k => ?_⟩
  have hmono := monotone_stage V a ha k
  refine ⟨hmono, fun j => (finite_latticePoints V a (sample k (j + 1))).sdiff, ?_⟩
  let v := fun i => max 0 (-k i)
  let q := affineRestriction p k v
  have hq : q.natDegree ≤ n := (natDegree_affineRestriction p k v).trans hp
  have hstage (r : ℕ) : zeroOrigin q r = ((stage V a k r).ncard : ℚ) := by
    cases r with
    | zero => simp [zeroOrigin, stage]
    | succ r =>
      have hr : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [zeroOrigin, if_neg hr]
      change (affineRestriction p k v).eval ((r + 1 : ℕ) : ℚ) =
        ((latticePoints V a (sample k (r + 1))).ncard : ℚ)
      rw [eval_affineRestriction, ncard_latticePoints_translate, ← hagree]
      apply congrArg (fun f : Fin m → ℚ => p.eval f)
      funext i
      have he := Int.toNat_of_nonneg (sample_nonneg k (r := r + 1) (by omega) i)
      change ((sample k (r + 1) i : ℕ) : ℤ) = _ at he
      exact_mod_cast he.symm
  have hq0 : q.eval 0 = p.eval (fun i => (k i : ℚ)) := by
    simp [q, eval_affineRestriction]
  rw [← hq0, extrapolate_zero q n hq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [count_entries V a k hmono j, ← hstage j, ← hstage (j + 1)]
  push_cast
  rfl
