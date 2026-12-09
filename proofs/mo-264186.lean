import OMAStatements.S_mo_264186
import Mathlib

/-!
# Proof of MO 264186: Density of rays through imaginary roots in the imaginary cone

We prove that for every indecomposable generalized Cartan matrix `A` with nonempty positive
imaginary root set `Δ_+^{im}`, the open rays `ℝ_{>0} · α` (`α ∈ Δ_+^{im}`) lie inside
`Z = conv(Δ_+^{im} ∪ {0})` and are dense in `Z`.

Key ingredients:
1. A self-contained Coxeter positivity theorem for arbitrary (possibly non-symmetrizable) GCMs:
   lifting `simpleReflectionMat A` to the abstract Coxeter group `M(A).Group` and proving by
   strong induction on Coxeter length (via alternating right-descent sequences and 2D dihedral
   calculations) that `¬ cs.IsRightDescent w i → w(e_i) ≥ 0` and `w(e_i) ≠ 0`, hence
   `∀ w ∈ W(A), ∀ α ∈ K, α ≤ w α` (so `Δ_+^{im} ⊆ ℤ_{≥0}^n`).
2. A shortest-path bridging lemma: any nonzero `γ ∈ ℤ_{≥0}^n` with `A γ ≤ 0` whose support is
   disconnected can be bridged by a shortest path outside `supp γ` via `γ_m = m • γ + δ` (`m ≥ 2`),
   strictly reducing the number of zero entries while keeping `A γ_m ≤ 0`, so `γ ∈ closure R_K`.
3. Height minimization over `W(A)` on integer vectors in the `W(A)`-invariant positive cone,
   combined with rational floor approximation of convex combinations in `Z`.
-/

namespace OMA.P_mo_264186

open OMA.S_mo_264186

/-! ### Section 1: Basic properties of simple reflections and the Coxeter matrix -/

private lemma simpleReflectionMat_mulVec_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (x : Fin n → ℤ) (r : Fin n) :
    (simpleReflectionMat A i).mulVec x r =
      if r = i then x i - A.mulVec x i else x r := by
  rw [simpleReflectionMat, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma simpleReflectionMat_mulVec_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    (simpleReflectionMat A i).mulVec (Pi.single j 1) =
      Pi.single j 1 - A i j • Pi.single i 1 := by
  ext r
  rw [simpleReflectionMat_mulVec_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single,
    Matrix.col_apply, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

private lemma simpleReflectionMat_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (i : Fin n) :
    simpleReflectionMat A i * simpleReflectionMat A i = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let ej : Fin n → ℤ := Pi.single j 1
  change (simpleReflectionMat A i * simpleReflectionMat A i).mulVec ej =
    (1 : Matrix (Fin n) (Fin n) ℤ).mulVec ej
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  ext r
  rw [simpleReflectionMat_mulVec_apply]
  split_ifs with hr
  · subst hr
    have hmul : A.mulVec ((simpleReflectionMat A r).mulVec ej) r =
        -A.mulVec ej r := by
      simp only [Matrix.mulVec, dotProduct]
      calc
        ∑ c, A r c * (simpleReflectionMat A r).mulVec ej c
            = ∑ c, (A r c * ej c -
                if c = r then A r r * A.mulVec ej r else 0) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [simpleReflectionMat_mulVec_apply]
              split_ifs with hc
              · subst hc; ring
              · ring
        _ = (∑ c, A r c * ej c) - A r r * A.mulVec ej r := by
              rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ r]
              simp
        _ = -A.mulVec ej r := by
              rw [hA.1 r]
              change A.mulVec ej r - 2 * A.mulVec ej r = -A.mulVec ej r
              ring
    rw [hmul, simpleReflectionMat_mulVec_apply]
    simp
  · rw [simpleReflectionMat_mulVec_apply, if_neg hr]

private lemma weylGroup_inv_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {w : Matrix (Fin n) (Fin n) ℤ}
    (hw : w ∈ weylGroup A) :
    ∃ w' ∈ weylGroup A, w * w' = 1 ∧ w' * w = 1 := by
  induction hw using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact ⟨simpleReflectionMat A i, Submonoid.subset_closure ⟨i, rfl⟩,
      simpleReflectionMat_mul_self hA i, simpleReflectionMat_mul_self hA i⟩
  | one => exact ⟨1, one_mem _, mul_one 1, one_mul 1⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨x', hx', hxx', hx'x⟩
    rcases ihy with ⟨y', hy', hyy', hy'y⟩
    refine ⟨y' * x', mul_mem hy' hx', ?_, ?_⟩
    · calc (x * y) * (y' * x') = x * (y * y') * x' := by simp [Matrix.mul_assoc]
        _ = x * 1 * x' := by rw [hyy']
        _ = 1 := by simp [hxx']
    · calc (y' * x') * (x * y) = y' * (x' * x) * y := by simp [Matrix.mul_assoc]
        _ = y' * 1 * y := by rw [hx'x]
        _ = 1 := by simp [hy'y]

/-- The Coxeter matrix `M(A)` associated to a generalized Cartan matrix `A`. -/
private def gcmCoxeterEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : ℕ :=
  if i = j then 1
  else
    let c := A i j * A j i
    if c = 0 then 2
    else if c = 1 then 3
    else if c = 2 then 4
    else if c = 3 then 6
    else 0

private lemma gcmCoxeterEntry_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.of (gcmCoxeterEntry A)).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply, gcmCoxeterEntry]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp only [if_neg h, if_neg h', mul_comm (A i j) (A j i)]

private lemma gcmCoxeterEntry_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    Matrix.of (gcmCoxeterEntry A) i i = 1 := by
  simp [gcmCoxeterEntry]

private lemma gcmCoxeterEntry_off_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) (h : i ≠ j) :
    Matrix.of (gcmCoxeterEntry A) i j ≠ 1 := by
  simp only [Matrix.of_apply, gcmCoxeterEntry, if_neg h]
  split_ifs <;> decide

private def gcmCoxeterMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : CoxeterMatrix (Fin n) :=
  ⟨Matrix.of (gcmCoxeterEntry A), gcmCoxeterEntry_isSymm A,
    gcmCoxeterEntry_diagonal A, gcmCoxeterEntry_off_diagonal A⟩

/-! ### Section 2: 2D dihedral reflection calculations -/

/-- Action of a simple reflection on a linear combination `x • e_i + y • e_j` (for `i ≠ j`). -/
private lemma simpleReflection_span_left {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {i j : Fin n} (hij : i ≠ j) (x y : ℤ) :
    (simpleReflectionMat A i).mulVec (x • Pi.single i 1 + y • Pi.single j 1) =
      (-x - A i j * y) • Pi.single i 1 + y • Pi.single j 1 := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    simpleReflectionMat_mulVec_single, simpleReflectionMat_mulVec_single, hA.1 i]
  ext r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hri : r = i
  · subst hri; simp [hij]; ring
  · by_cases hrj : r = j
    · subst hrj; simp [hri]
    · simp [hri, hrj]

private lemma simpleReflection_span_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {i j : Fin n} (hij : i ≠ j) (x y : ℤ) :
    (simpleReflectionMat A j).mulVec (x • Pi.single i 1 + y • Pi.single j 1) =
      x • Pi.single i 1 + (-y - A j i * x) • Pi.single j 1 := by
  have h := simpleReflection_span_left hA hij.symm y x
  rw [add_comm (y • Pi.single j 1) (x • Pi.single i 1),
    add_comm ((-y - A j i * x) • Pi.single j 1) (x • Pi.single i 1)] at h
  exact h

private lemma gcm_mul_cases {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {i j : Fin n} (hij : i ≠ j) :
    (A i j = 0 ∧ A j i = 0) ∨
    (A i j = -1 ∧ A j i = -1) ∨
    (A i j = -1 ∧ A j i = -2) ∨ (A i j = -2 ∧ A j i = -1) ∨
    (A i j = -1 ∧ A j i = -3) ∨ (A i j = -3 ∧ A j i = -1) ∨
    (4 ≤ A i j * A j i ∧ A i j ≤ -1 ∧ A j i ≤ -1) := by
  have h1 : A i j ≤ 0 := hA.2.1 i j hij
  have h2 : A j i ≤ 0 := hA.2.1 j i hij.symm
  by_cases hz : A i j = 0
  · exact Or.inl ⟨hz, (hA.2.2 i j).mp hz⟩
  · have h1' : A i j ≤ -1 := by omega
    have h2z : A j i ≠ 0 := fun h => hz ((hA.2.2 i j).mpr h)
    have h2' : A j i ≤ -1 := by omega
    have hprod : 1 ≤ A i j * A j i := by nlinarith
    by_cases hp4 : 4 ≤ A i j * A j i
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp4, h1', h2'⟩)))))
    · have hp3 : A i j * A j i ≤ 3 := by omega
      have h1_ge : -3 ≤ A i j := by nlinarith
      have h2_ge : -3 ≤ A j i := by nlinarith
      interval_cases (A i j) <;> interval_cases (A j i) <;> simp_all

/-- Helper: `(s_i * s_j)^m = 1` on all basis vectors whenever `M i j = m`. -/
private lemma simpleReflection_coxeter_rel {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (i j : Fin n) :
    (simpleReflectionMat A i * simpleReflectionMat A j) ^ (gcmCoxeterMatrix A i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [(gcmCoxeterMatrix A).diagonal i, pow_one]
    exact simpleReflectionMat_mul_self hA i
  · set Si := simpleReflectionMat A i
    set Sj := simpleReflectionMat A j
    set T := Si * Sj
    have hstep : ∀ x y : ℤ,
        T.mulVec (x • Pi.single i 1 + y • Pi.single j 1) =
          ((A i j * A j i - 1) * x + A i j * y) • Pi.single i 1 +
            (-A j i * x - y) • Pi.single j 1 := by
      intro x y
      change (Si * Sj).mulVec _ = _
      rw [← Matrix.mulVec_mulVec, simpleReflection_span_right hA hij,
        simpleReflection_span_left hA hij]
      congr 1 <;> congr 1 <;> ring
    have hT_other : ∀ k : Fin n,
        T.mulVec (Pi.single k 1) =
          Pi.single k 1 +
            (A i j * A j k - A i k) • Pi.single i 1 + (-A j k) • Pi.single j 1 := by
      intro k
      change (Si * Sj).mulVec _ = _
      rw [← Matrix.mulVec_mulVec, simpleReflectionMat_mulVec_single,
        Matrix.mulVec_sub, Matrix.mulVec_smul, simpleReflectionMat_mulVec_single,
        simpleReflectionMat_mulVec_single]
      ext r
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hrk : r = k <;>
        simp_all <;> ring
    -- Apply T^m to Pi.single k 1 by writing T(v + c) = v + (T(c) + d)
    have hpow_single : ∀ (m : ℕ) (k : Fin n) (x y : ℤ),
        T.mulVec (Pi.single k 1 + (x • Pi.single i 1 + y • Pi.single j 1)) =
          Pi.single k 1 +
            (((A i j * A j i - 1) * x + A i j * y + (A i j * A j k - A i k)) • Pi.single i 1 +
             ((-A j i * x - y - A j k) • Pi.single j 1)) := by
      intro m k x y
      rw [Matrix.mulVec_add, hT_other k, hstep x y]
      ext r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hrk : r = k <;>
        simp_all <;> ring
    have hiter : ∀ (m : ℕ) (x : Fin n → ℤ),
        (T ^ (m + 1)).mulVec x = T.mulVec ((T ^ m).mulVec x) := by
      intro m x
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hpow_ext : ∀ m : ℕ,
        (∀ k : Fin n, (T ^ m).mulVec (Pi.single k 1) = Pi.single k 1) → T ^ m = 1 := by
      intro m hm
      apply Matrix.ext_of_mulVec_single
      intro k
      rw [Matrix.one_mulVec, hm k]
    rcases gcm_mul_cases hA hij with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨h4, _, _⟩
    · -- a = 0, b = 0, m = 2
      have hm : gcmCoxeterMatrix A i j = 2 := by
        simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
      rw [hm]
      refine hpow_ext 2 fun k => ?_
      have h0 : (T ^ 0).mulVec (Pi.single k 1) =
          Pi.single k 1 + ((0 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1) := by
        rw [pow_zero, Matrix.one_mulVec]; simp
      rw [hiter 1, hiter 0, h0, hpow_single 0 k, hpow_single 0 k]
      simp [ha, hb]
    · -- a = -1, b = -1, m = 3
      have hm : gcmCoxeterMatrix A i j = 3 := by
        simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
      rw [hm]
      refine hpow_ext 3 fun k => ?_
      have h0 : (T ^ 0).mulVec (Pi.single k 1) =
          Pi.single k 1 + ((0 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1) := by
        rw [pow_zero, Matrix.one_mulVec]; simp
      rw [hiter 2, hiter 1, hiter 0, h0, hpow_single 0 k, hpow_single 0 k, hpow_single 0 k]
      rw [ha, hb]
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · -- a = -1, b = -2, m = 4
      have hm : gcmCoxeterMatrix A i j = 4 := by
        simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
      rw [hm]
      refine hpow_ext 4 fun k => ?_
      have h0 : (T ^ 0).mulVec (Pi.single k 1) =
          Pi.single k 1 + ((0 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1) := by
        rw [pow_zero, Matrix.one_mulVec]; simp
      rw [hiter 3, hiter 2, hiter 1, hiter 0, h0,
        hpow_single 0 k, hpow_single 0 k, hpow_single 0 k, hpow_single 0 k]
      rw [ha, hb]
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · -- a = -2, b = -1, m = 4
      have hm : gcmCoxeterMatrix A i j = 4 := by
        simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
      rw [hm]
      refine hpow_ext 4 fun k => ?_
      have h0 : (T ^ 0).mulVec (Pi.single k 1) =
          Pi.single k 1 + ((0 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1) := by
        rw [pow_zero, Matrix.one_mulVec]; simp
      rw [hiter 3, hiter 2, hiter 1, hiter 0, h0,
        hpow_single 0 k, hpow_single 0 k, hpow_single 0 k, hpow_single 0 k]
      rw [ha, hb]
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · -- a = -1, b = -3, m = 6
      have hm : gcmCoxeterMatrix A i j = 6 := by
        simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
      rw [hm]
      refine hpow_ext 6 fun k => ?_
      have h0 : (T ^ 0).mulVec (Pi.single k 1) =
          Pi.single k 1 + ((0 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1) := by
        rw [pow_zero, Matrix.one_mulVec]; simp
      rw [hiter 5, hiter 4, hiter 3, hiter 2, hiter 1, hiter 0, h0,
        hpow_single 0 k, hpow_single 0 k, hpow_single 0 k,
        hpow_single 0 k, hpow_single 0 k, hpow_single 0 k]
      rw [ha, hb]
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · -- a = -3, b = -1, m = 6
      have hm : gcmCoxeterMatrix A i j = 6 := by
        simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
      rw [hm]
      refine hpow_ext 6 fun k => ?_
      have h0 : (T ^ 0).mulVec (Pi.single k 1) =
          Pi.single k 1 + ((0 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1) := by
        rw [pow_zero, Matrix.one_mulVec]; simp
      rw [hiter 5, hiter 4, hiter 3, hiter 2, hiter 1, hiter 0, h0,
        hpow_single 0 k, hpow_single 0 k, hpow_single 0 k,
        hpow_single 0 k, hpow_single 0 k, hpow_single 0 k]
      rw [ha, hb]
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · -- a * b >= 4, m = 0
      have hm : gcmCoxeterMatrix A i j = 0 := by
        have h0 : A i j * A j i ≠ 0 := by omega
        have h1 : A i j * A j i ≠ 1 := by omega
        have h2 : A i j * A j i ≠ 2 := by omega
        have h3 : A i j * A j i ≠ 3 := by omega
        simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, h0, h1, h2, h3]
      rw [hm, pow_zero]

/-- The representation of the abstract Coxeter group `(gcmCoxeterMatrix A).Group` as matrices
in `Matrix (Fin n) (Fin n) ℤ`. -/
private noncomputable def weylRep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) :
    (gcmCoxeterMatrix A).Group →* Matrix (Fin n) (Fin n) ℤ :=
  (gcmCoxeterMatrix A).toCoxeterSystem.lift
    ⟨simpleReflectionMat A, simpleReflection_coxeter_rel hA⟩

private lemma weylRep_simple {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (i : Fin n) :
    weylRep hA ((gcmCoxeterMatrix A).toCoxeterSystem.simple i) = simpleReflectionMat A i :=
  (gcmCoxeterMatrix A).toCoxeterSystem.lift_apply_simple _ i

private lemma weylRep_mem_weylGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (w : (gcmCoxeterMatrix A).Group) :
    weylRep hA w ∈ weylGroup A := by
  refine (gcmCoxeterMatrix A).toCoxeterSystem.simple_induction_left
    (p := fun w => weylRep hA w ∈ weylGroup A) w ?_ ?_
  · rw [map_one]; exact one_mem _
  · intro u i hu
    rw [map_mul, weylRep_simple]
    exact mul_mem (Submonoid.subset_closure ⟨i, rfl⟩) hu

private lemma exists_weylRep_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M ∈ weylGroup A) :
    ∃ w : (gcmCoxeterMatrix A).Group, weylRep hA w = M := by
  induction hM using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    exact ⟨(gcmCoxeterMatrix A).toCoxeterSystem.simple i, weylRep_simple hA i⟩
  | one => exact ⟨1, map_one _⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨wx, rfl⟩
    rcases ihy with ⟨wy, rfl⟩
    exact ⟨wx * wy, map_mul _ _ _⟩

/-! ### Section 3: Positivity of real roots and of `W · K` -/

private def IsPosVec {n : ℕ} (v : Fin n → ℤ) : Prop :=
  (∀ t, 0 ≤ v t) ∧ v ≠ 0

private lemma isPosVec_single {n : ℕ} (i : Fin n) : IsPosVec (Pi.single i (1 : ℤ)) := by
  refine ⟨fun t => ?_, ?_⟩
  · simp [Pi.single_apply]; split_ifs <;> norm_num
  · intro h
    have h1 := congr_fun h i
    simp at h1

private lemma isPosVec_add_smul {n : ℕ} {u v : Fin n → ℤ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun t => add_nonneg (mul_nonneg ha (hu.1 t)) (mul_nonneg hb (hv.1 t)), ?_⟩
  intro h0
  rcases hab with ha0 | hb0
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ⟨t, ht⟩ : ∃ t, u t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu.2 (funext hall)
    have hut : 0 < u t := lt_of_le_of_ne (hu.1 t) (Ne.symm ht)
    have hsum := congr_fun h0 t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    have hbv : 0 ≤ b * v t := mul_nonneg hb (hv.1 t)
    nlinarith
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv.2 (funext hall)
    have hvt : 0 < v t := lt_of_le_of_ne (hv.1 t) (Ne.symm ht)
    have hsum := congr_fun h0 t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    have hau : 0 ≤ a * u t := mul_nonneg ha (hu.1 t)
    nlinarith

private lemma not_isPosVec_neg {n : ℕ} {u : Fin n → ℤ} (hu : IsPosVec u) : ¬ IsPosVec (-u) := by
  intro hneg
  apply hu.2
  ext t
  have h1 := hu.1 t
  have h2 := hneg.1 t
  simp only [Pi.neg_apply] at h2
  simp only [Pi.zero_apply]
  omega

/-- Action of `alternatingWord i j r` (ending in `j`) on `Pi.single i 1`. -/
private lemma alternatingWord_pos_finite {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {i j : Fin n} (hij : i ≠ j) (r : ℕ)
    (hr : gcmCoxeterMatrix A i j ≠ 0 → r < gcmCoxeterMatrix A i j) :
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      (weylRep hA ((gcmCoxeterMatrix A).toCoxeterSystem.wordProd
        (CoxeterSystem.alternatingWord i j r))).mulVec (Pi.single i 1) =
        a • Pi.single i 1 + b • Pi.single j 1 := by
  set cs := (gcmCoxeterMatrix A).toCoxeterSystem
  have hstep_even : ∀ (m : ℕ) (x y : ℤ), Even m →
      (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j (m + 1)))).mulVec
        (Pi.single i 1) =
      (simpleReflectionMat A j).mulVec
        ((weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j m))).mulVec
          (Pi.single i 1)) := by
    intro m _ _ hm
    rw [CoxeterSystem.alternatingWord_succ', if_pos hm, CoxeterSystem.wordProd_cons,
      map_mul, weylRep_simple, ← Matrix.mulVec_mulVec]
  have hstep_odd : ∀ (m : ℕ) (x y : ℤ), ¬ Even m →
      (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j (m + 1)))).mulVec
        (Pi.single i 1) =
      (simpleReflectionMat A i).mulVec
        ((weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j m))).mulVec
          (Pi.single i 1)) := by
    intro m _ _ hm
    rw [CoxeterSystem.alternatingWord_succ', if_neg hm, CoxeterSystem.wordProd_cons,
      map_mul, weylRep_simple, ← Matrix.mulVec_mulVec]
  have h0_base : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 0))).mulVec
      (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1 := by
    rw [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil, map_one, Matrix.one_mulVec]
    simp
  rcases gcm_mul_cases hA hij with
    ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨h4, hAi, hAj⟩
  · -- a = 0, b = 0, M = 2
    have hm : gcmCoxeterMatrix A i j = 2 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    have hr2 : r < 2 := hm ▸ hr (by rw [hm]; decide)
    interval_cases r
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h0_base⟩
    · refine ⟨1, 0, by omega, by omega, Or.inl (by omega), ?_⟩
      rw [hstep_even 0 0 0 (by decide), h0_base, simpleReflection_span_right hA hij, hb]
      norm_num
  · -- a = -1, b = -1, M = 3
    have hm : gcmCoxeterMatrix A i j = 3 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    have hr3 : r < 3 := hm ▸ hr (by rw [hm]; decide)
    have h1 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 1))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 0 0 0 (by decide), h0_base, simpleReflection_span_right hA hij, hb]; norm_num
    have h2 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 2))).mulVec
        (Pi.single i 1) = (0 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_odd 1 0 0 (by decide), h1, simpleReflection_span_left hA hij, ha]; norm_num
    interval_cases r
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h0_base⟩
    · exact ⟨1, 1, by omega, by omega, Or.inl (by omega), h1⟩
    · exact ⟨0, 1, by omega, by omega, Or.inr (by omega), h2⟩
  · -- a = -1, b = -2, M = 4
    have hm : gcmCoxeterMatrix A i j = 4 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    have hr4 : r < 4 := hm ▸ hr (by rw [hm]; decide)
    have h1 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 1))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (2 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 0 0 0 (by decide), h0_base, simpleReflection_span_right hA hij, hb]; norm_num
    have h2 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 2))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (2 : ℤ) • Pi.single j 1 := by
      rw [hstep_odd 1 0 0 (by decide), h1, simpleReflection_span_left hA hij, ha]; norm_num
    have h3 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 3))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 2 0 0 (by decide), h2, simpleReflection_span_right hA hij, hb]; norm_num
    interval_cases r
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h0_base⟩
    · exact ⟨1, 2, by omega, by omega, Or.inl (by omega), h1⟩
    · exact ⟨1, 2, by omega, by omega, Or.inl (by omega), h2⟩
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h3⟩
  · -- a = -2, b = -1, M = 4
    have hm : gcmCoxeterMatrix A i j = 4 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    have hr4 : r < 4 := hm ▸ hr (by rw [hm]; decide)
    have h1 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 1))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 0 0 0 (by decide), h0_base, simpleReflection_span_right hA hij, hb]; norm_num
    have h2 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 2))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_odd 1 0 0 (by decide), h1, simpleReflection_span_left hA hij, ha]; norm_num
    have h3 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 3))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 2 0 0 (by decide), h2, simpleReflection_span_right hA hij, hb]; norm_num
    interval_cases r
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h0_base⟩
    · exact ⟨1, 1, by omega, by omega, Or.inl (by omega), h1⟩
    · exact ⟨1, 1, by omega, by omega, Or.inl (by omega), h2⟩
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h3⟩
  · -- a = -1, b = -3, M = 6
    have hm : gcmCoxeterMatrix A i j = 6 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    have hr6 : r < 6 := hm ▸ hr (by rw [hm]; decide)
    have h1 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 1))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (3 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 0 0 0 (by decide), h0_base, simpleReflection_span_right hA hij, hb]; norm_num
    have h2 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 2))).mulVec
        (Pi.single i 1) = (2 : ℤ) • Pi.single i 1 + (3 : ℤ) • Pi.single j 1 := by
      rw [hstep_odd 1 0 0 (by decide), h1, simpleReflection_span_left hA hij, ha]; norm_num
    have h3 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 3))).mulVec
        (Pi.single i 1) = (2 : ℤ) • Pi.single i 1 + (3 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 2 0 0 (by decide), h2, simpleReflection_span_right hA hij, hb]; norm_num
    have h4 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 4))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (3 : ℤ) • Pi.single j 1 := by
      rw [hstep_odd 3 0 0 (by decide), h3, simpleReflection_span_left hA hij, ha]; norm_num
    have h5 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 5))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 4 0 0 (by decide), h4, simpleReflection_span_right hA hij, hb]; norm_num
    interval_cases r
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h0_base⟩
    · exact ⟨1, 3, by omega, by omega, Or.inl (by omega), h1⟩
    · exact ⟨2, 3, by omega, by omega, Or.inl (by omega), h2⟩
    · exact ⟨2, 3, by omega, by omega, Or.inl (by omega), h3⟩
    · exact ⟨1, 3, by omega, by omega, Or.inl (by omega), h4⟩
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h5⟩
  · -- a = -3, b = -1, M = 6
    have hm : gcmCoxeterMatrix A i j = 6 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    have hr6 : r < 6 := hm ▸ hr (by rw [hm]; decide)
    have h1 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 1))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 0 0 0 (by decide), h0_base, simpleReflection_span_right hA hij, hb]; norm_num
    have h2 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 2))).mulVec
        (Pi.single i 1) = (2 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_odd 1 0 0 (by decide), h1, simpleReflection_span_left hA hij, ha]; norm_num
    have h3 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 3))).mulVec
        (Pi.single i 1) = (2 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 2 0 0 (by decide), h2, simpleReflection_span_right hA hij, hb]; norm_num
    have h4 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 4))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (1 : ℤ) • Pi.single j 1 := by
      rw [hstep_odd 3 0 0 (by decide), h3, simpleReflection_span_left hA hij, ha]; norm_num
    have h5 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 5))).mulVec
        (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1 := by
      rw [hstep_even 4 0 0 (by decide), h4, simpleReflection_span_right hA hij, hb]; norm_num
    interval_cases r
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h0_base⟩
    · exact ⟨1, 1, by omega, by omega, Or.inl (by omega), h1⟩
    · exact ⟨2, 1, by omega, by omega, Or.inl (by omega), h2⟩
    · exact ⟨2, 1, by omega, by omega, Or.inl (by omega), h3⟩
    · exact ⟨1, 1, by omega, by omega, Or.inl (by omega), h4⟩
    · exact ⟨1, 0, by omega, by omega, Or.inl (by omega), h5⟩
  · -- Infinite dihedral case: A i j * A j i >= 4
    set a := -A i j
    set b := -A j i
    have ha_pos : 1 ≤ a := by omega
    have hb_pos : 1 ≤ b := by omega
    have hab4 : 4 ≤ a * b := by dsimp [a, b]; nlinarith
    have h_ind : ∀ m : ℕ, ∃ x y : ℤ, 0 < x ∧ 0 ≤ y ∧
        (if Even m then a * y ≤ 2 * x else b * x ≤ 2 * y) ∧
        (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j m))).mulVec (Pi.single i 1) =
          x • Pi.single i 1 + y • Pi.single j 1 := by
      intro m
      induction m with
      | zero =>
        exact ⟨1, 0, by omega, by omega, by simp, h0_base⟩
      | succ m ih =>
        rcases ih with ⟨x, y, hx, hy, hineq, heq⟩
        by_cases hm : Even m
        · have hm1 : ¬ Even (m + 1) := by simp [hm, parity_simps]
          rw [if_pos hm] at hineq
          refine ⟨x, b * x - y, hx, ?_, ?_, ?_⟩
          · have : a * (b * x - y) = a * b * x - a * y := by ring
            nlinarith
          · rw [if_neg hm1]
            have : a * (2 * (b * x - y) - b * x) = (a * b - 4) * x + 2 * (2 * x - a * y) := by
              ring
            nlinarith
          · rw [hstep_even m 0 0 hm, heq, simpleReflection_span_right hA hij]
            have : -y - A j i * x = b * x - y := by dsimp [b]; ring
            rw [this]
        · have hm1 : Even (m + 1) := by simp [hm, parity_simps]
          rw [if_neg hm] at hineq
          have hy_pos : 0 < y := by nlinarith
          refine ⟨a * y - x, y, ?_, le_of_lt hy_pos, ?_, ?_⟩
          · have : b * (a * y - x) = a * b * y - b * x := by ring
            nlinarith
          · rw [if_pos hm1]
            have : b * (2 * (a * y - x) - a * y) = (a * b - 4) * y + 2 * (2 * y - b * x) := by
              ring
            nlinarith
          · rw [hstep_odd m 0 0 hm, heq, simpleReflection_span_left hA hij]
            have : -x - A i j * y = a * y - x := by dsimp [a]; ring
            rw [this]
    rcases h_ind r with ⟨x, y, hx, hy, _, heq⟩
    exact ⟨x, y, le_of_lt hx, hy, Or.inl (ne_of_gt hx), heq⟩

/-- In the finite dihedral case `M i j ≠ 0`, the braid word of length `M i j` maps `e_i` to
`-e_i` or `-e_j`. -/
private lemma braidWord_maps_to_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {i j : Fin n} (hij : i ≠ j)
    (hm0 : gcmCoxeterMatrix A i j ≠ 0) :
    let w0 := (gcmCoxeterMatrix A).toCoxeterSystem.wordProd
      (CoxeterSystem.braidWord (gcmCoxeterMatrix A) i j)
    (weylRep hA w0).mulVec (Pi.single i 1) = -Pi.single i 1 ∨
    (weylRep hA w0).mulVec (Pi.single i 1) = -Pi.single j 1 := by
  intro w0
  set cs := (gcmCoxeterMatrix A).toCoxeterSystem
  have hstep_even : ∀ m : ℕ, Even m →
      (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j (m + 1)))).mulVec
        (Pi.single i 1) =
      (simpleReflectionMat A j).mulVec
        ((weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j m))).mulVec
          (Pi.single i 1)) := by
    intro m hm
    rw [CoxeterSystem.alternatingWord_succ', if_pos hm, CoxeterSystem.wordProd_cons,
      map_mul, weylRep_simple, ← Matrix.mulVec_mulVec]
  have hstep_odd : ∀ m : ℕ, ¬ Even m →
      (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j (m + 1)))).mulVec
        (Pi.single i 1) =
      (simpleReflectionMat A i).mulVec
        ((weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j m))).mulVec
          (Pi.single i 1)) := by
    intro m hm
    rw [CoxeterSystem.alternatingWord_succ', if_neg hm, CoxeterSystem.wordProd_cons,
      map_mul, weylRep_simple, ← Matrix.mulVec_mulVec]
  have h0 : (weylRep hA (cs.wordProd (CoxeterSystem.alternatingWord i j 0))).mulVec
      (Pi.single i 1) = (1 : ℤ) • Pi.single i 1 + (0 : ℤ) • Pi.single j 1 := by
    rw [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil, map_one, Matrix.one_mulVec]
    simp
  rcases gcm_mul_cases hA hij with
    ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨h4, _, _⟩
  · have hm : gcmCoxeterMatrix A i j = 2 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    left
    change (weylRep hA (cs.wordProd
      (CoxeterSystem.alternatingWord i j (gcmCoxeterMatrix A i j)))).mulVec _ = _
    rw [hm, hstep_odd 1 (by decide), hstep_even 0 (by decide), h0,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij, ha, hb]
    simp
  · have hm : gcmCoxeterMatrix A i j = 3 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    right
    change (weylRep hA (cs.wordProd
      (CoxeterSystem.alternatingWord i j (gcmCoxeterMatrix A i j)))).mulVec _ = _
    rw [hm, hstep_even 2 (by decide), hstep_odd 1 (by decide), hstep_even 0 (by decide), h0,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij,
      simpleReflection_span_right hA hij, ha, hb]
    norm_num
  · have hm : gcmCoxeterMatrix A i j = 4 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    left
    change (weylRep hA (cs.wordProd
      (CoxeterSystem.alternatingWord i j (gcmCoxeterMatrix A i j)))).mulVec _ = _
    rw [hm, hstep_odd 3 (by decide), hstep_even 2 (by decide), hstep_odd 1 (by decide),
      hstep_even 0 (by decide), h0,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij, ha, hb]
    norm_num
  · have hm : gcmCoxeterMatrix A i j = 4 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    left
    change (weylRep hA (cs.wordProd
      (CoxeterSystem.alternatingWord i j (gcmCoxeterMatrix A i j)))).mulVec _ = _
    rw [hm, hstep_odd 3 (by decide), hstep_even 2 (by decide), hstep_odd 1 (by decide),
      hstep_even 0 (by decide), h0,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij, ha, hb]
    norm_num
  · have hm : gcmCoxeterMatrix A i j = 6 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    left
    change (weylRep hA (cs.wordProd
      (CoxeterSystem.alternatingWord i j (gcmCoxeterMatrix A i j)))).mulVec _ = _
    rw [hm, hstep_odd 5 (by decide), hstep_even 4 (by decide), hstep_odd 3 (by decide),
      hstep_even 2 (by decide), hstep_odd 1 (by decide), hstep_even 0 (by decide), h0,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij, ha, hb]
    norm_num
  · have hm : gcmCoxeterMatrix A i j = 6 := by
      simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, ha, hb]
    left
    change (weylRep hA (cs.wordProd
      (CoxeterSystem.alternatingWord i j (gcmCoxeterMatrix A i j)))).mulVec _ = _
    rw [hm, hstep_odd 5 (by decide), hstep_even 4 (by decide), hstep_odd 3 (by decide),
      hstep_even 2 (by decide), hstep_odd 1 (by decide), hstep_even 0 (by decide), h0,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij,
      simpleReflection_span_right hA hij, simpleReflection_span_left hA hij, ha, hb]
    norm_num
  · exfalso
    apply hm0
    have h0' : A i j * A j i ≠ 0 := by omega
    have h1' : A i j * A j i ≠ 1 := by omega
    have h2' : A i j * A j i ≠ 2 := by omega
    have h3' : A i j * A j i ≠ 3 := by omega
    simp [gcmCoxeterMatrix, gcmCoxeterEntry, hij, h0', h1', h2', h3']

/-- Main Coxeter positivity lemma: if `¬ cs.IsRightDescent w i`, then `w(e_i)` is nonnegative
and nonzero. -/
private lemma weylRep_pos_of_not_isRightDescent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) :
    ∀ (k : ℕ) (w : (gcmCoxeterMatrix A).Group),
      (gcmCoxeterMatrix A).toCoxeterSystem.length w = k →
      ∀ i : Fin n, ¬ (gcmCoxeterMatrix A).toCoxeterSystem.IsRightDescent w i →
        IsPosVec ((weylRep hA w).mulVec (Pi.single i 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hlen i hi
    let M := gcmCoxeterMatrix A
    let cs := M.toCoxeterSystem
    by_cases hk0 : k = 0
    · have hw1 : w = 1 := cs.length_eq_zero_iff.mp (hlen.trans hk0)
      subst hw1
      rw [map_one, Matrix.one_mulVec]
      exact isPosVec_single i
    · have hwne : w ≠ 1 := fun h => hk0 (by rw [← hlen, h, cs.length_one])
      obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hwne
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      -- Define alternating descent sequence x t = w * (s j * s i * s j * ...)
      let altL : ℕ → Fin n := fun t => if Even t then j else i
      let x : ℕ → M.Group := fun t => w * (cs.wordProd (CoxeterSystem.alternatingWord i j t))⁻¹
      have hx0 : x 0 = w := by simp [x, CoxeterSystem.alternatingWord]
      have hx_succ : ∀ t : ℕ, x (t + 1) = x t * cs.simple (altL t) := by
        intro t
        simp only [x, altL, CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons,
          mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc]
      have hx_mul_alt : ∀ t : ℕ,
          x t * cs.wordProd (CoxeterSystem.alternatingWord i j t) = w := by
        intro t
        simp [x, mul_assoc]
      -- Find maximal r such that ∀ t ≤ r, cs.length (x t) + t = k
      let Desc : ℕ → Prop := fun r => ∀ t ≤ r, cs.length (x t) + t = k
      have hDesc1 : Desc 1 := by
        intro t ht
        interval_cases t
        · simpa [hx0] using hlen
        · have hx1 : x 1 = w * cs.simple j := by
            rw [hx_succ 0, hx0]; simp [altL]
          rw [hx1]
          have hlj := (cs.isRightDescent_iff).mp hj
          change cs.length w = k at hlen
          omega
      have hDesc_bdd : ∀ r, Desc r → r ≤ k := by
        intro r hr
        have := hr r le_rfl
        omega
      -- Existential maximal r via Nat.find on ¬ Desc (r + 1)
      have hex_stop : ∃ r : ℕ, ¬ Desc (r + 1) := ⟨k, fun h => by have := hDesc_bdd (k + 1) h; omega⟩
      classical
      let r := Nat.find hex_stop
      have hr_not : ¬ Desc (r + 1) := Nat.find_spec hex_stop
      have hr_pos : 1 ≤ r := by
        by_contra hlt
        have hr0 : r = 0 := by omega
        rw [hr0] at hr_not
        exact hr_not hDesc1
      have hr_desc : Desc r := by
        by_contra hnd
        have hlt : r - 1 < r := by omega
        have := Nat.find_min hex_stop hlt
        have heq : r - 1 + 1 = r := by omega
        rw [heq] at this
        exact this hnd
      have hlen_xr : cs.length (x r) < k := by
        have := hr_desc r le_rfl
        omega
      -- Neither i nor j is a right descent of x r
      have hnot_alt_r : ¬ cs.IsRightDescent (x r) (altL r) := by
        intro hdes
        apply hr_not
        intro t ht
        by_cases htr : t ≤ r
        · exact hr_desc t htr
        · have hteq : t = r + 1 := by omega
          subst hteq
          rw [hx_succ r]
          have h1 := (cs.isRightDescent_iff).mp hdes
          have h2 := hr_desc r le_rfl
          omega
      have hnot_alt_pred : ¬ cs.IsRightDescent (x r) (altL (r - 1)) := by
        have hback : x r * cs.simple (altL (r - 1)) = x (r - 1) := by
          have hr1 : r = (r - 1) + 1 := by omega
          nth_rw 1 [hr1]
          rw [hx_succ (r - 1), cs.simple_mul_simple_cancel_right]
        rw [CoxeterSystem.IsRightDescent, hback]
        have h1 := hr_desc r le_rfl
        have h2 := hr_desc (r - 1) (by omega)
        omega
      have hnot_i_xr : ¬ cs.IsRightDescent (x r) i := by
        by_cases he : Even r
        · have ho : ¬ Even (r - 1) := by
            obtain ⟨m, hm⟩ := he
            intro ⟨m', hm'⟩
            omega
          simpa [altL, ho] using hnot_alt_pred
        · simpa [altL, he] using hnot_alt_r
      have hnot_j_xr : ¬ cs.IsRightDescent (x r) j := by
        by_cases he : Even r
        · simpa [altL, he] using hnot_alt_r
        · have he' : Even (r - 1) := by
            have ho : Odd r := Nat.not_even_iff_odd.mp he
            obtain ⟨m, hm⟩ := ho
            exact ⟨m, by omega⟩
          simpa [altL, he'] using hnot_alt_pred
      have hpos_i : IsPosVec ((weylRep hA (x r)).mulVec (Pi.single i 1)) :=
        ih (cs.length (x r)) hlen_xr (x r) rfl i hnot_i_xr
      have hpos_j : IsPosVec ((weylRep hA (x r)).mulVec (Pi.single j 1)) :=
        ih (cs.length (x r)) hlen_xr (x r) rfl j hnot_j_xr
      -- Show that if M i j ≠ 0, then r < M i j
      have hr_lt : M i j ≠ 0 → r < M i j := by
        intro hm0
        by_contra hge
        push Not at hge
        by_cases hgt : M i j < r
        · -- Subcase A: M i j < r. Let t = r - M i j >= 1.
          set m := M i j
          set t := r - m
          have ht1 : 1 ≤ t := by omega
          have htr : t ≤ r := by omega
          have hlen_xt : cs.length (x t) < k := by
            have := hr_desc t htr
            omega
          -- Letter c = altL (t - 1) is NOT a right descent of x t
          set c := altL (t - 1)
          have hnot_c : ¬ cs.IsRightDescent (x t) c := by
            have hback : x t * cs.simple c = x (t - 1) := by
              have ht' : t = (t - 1) + 1 := by omega
              nth_rw 1 [ht']
              rw [hx_succ (t - 1), cs.simple_mul_simple_cancel_right]
            rw [CoxeterSystem.IsRightDescent, hback]
            have h1 := hr_desc t htr
            have h2 := hr_desc (t - 1) (by omega)
            omega
          have hpos_c : IsPosVec ((weylRep hA (x t)).mulVec (Pi.single c 1)) :=
            ih (cs.length (x t)) hlen_xt (x t) rfl c hnot_c
          -- Express x t = x r * (braidWord i j or j i)
          have hxt_eq : x t = x r * cs.wordProd (CoxeterSystem.braidWord M i j) := by
            -- Prove x r = x t * (word of length m) by induction on d
            have hdiff : ∀ d : ℕ,
                x (t + d) *
                  cs.wordProd (if Even t then CoxeterSystem.alternatingWord i j d
                    else CoxeterSystem.alternatingWord j i d) = x t := by
              intro d
              induction d with
              | zero => simp [CoxeterSystem.alternatingWord]
              | succ d ihd =>
                rw [← add_assoc, hx_succ (t + d)]
                split_ifs with het
                · rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons]
                  have halt : altL (t + d) = if Even d then j else i := by
                    simp only [altL, Nat.even_add, het, true_iff]
                  rw [halt, ← mul_assoc, cs.simple_mul_simple_cancel_right]
                  rw [if_pos het] at ihd
                  exact ihd
                · rw [CoxeterSystem.alternatingWord_succ', CoxeterSystem.wordProd_cons]
                  have halt : altL (t + d) = if Even d then i else j := by
                    simp only [altL, Nat.even_add, het, false_iff]
                    by_cases hd : Even d <;> simp [hd]
                  rw [halt, ← mul_assoc, cs.simple_mul_simple_cancel_right]
                  rw [if_neg het] at ihd
                  exact ihd
            have hdm := hdiff m
            have htm : t + m = r := by omega
            rw [htm] at hdm
            split_ifs at hdm with het
            · exact hdm.symm
            · have hsym : m = M j i := M.symmetric i j
              rw [hsym] at hdm
              rw [show CoxeterSystem.alternatingWord j i (M j i) =
                  CoxeterSystem.braidWord M j i from rfl,
                cs.wordProd_braidWord_eq j i] at hdm
              exact hdm.symm
          -- Apply braidWord_maps_to_neg to c ∈ {i, j}
          have hneg_c : IsPosVec (-(weylRep hA (x t)).mulVec (Pi.single c 1)) := by
            rw [hxt_eq, map_mul, ← Matrix.mulVec_mulVec]
            by_cases hci : c = i
            · rw [hci]
              rcases braidWord_maps_to_neg hA hij hm0 with h1 | h2
              · rw [h1, Matrix.mulVec_neg, neg_neg]; exact hpos_i
              · rw [h2, Matrix.mulVec_neg, neg_neg]; exact hpos_j
            · have hcj : c = j := by
                dsimp [c, altL] at hci ⊢
                split_ifs at hci ⊢ <;> simp_all
              rw [hcj, cs.wordProd_braidWord_eq i j]
              have hm0' : M j i ≠ 0 := by rw [M.symmetric]; exact hm0
              rcases braidWord_maps_to_neg hA hij.symm hm0' with h1 | h2
              · rw [h1, Matrix.mulVec_neg, neg_neg]; exact hpos_j
              · rw [h2, Matrix.mulVec_neg, neg_neg]; exact hpos_i
          exact not_isPosVec_neg hpos_c hneg_c
        · -- Subcase B: r = M i j
          have hreq : r = M i j := by omega
          have hwm : w = x r * cs.wordProd (CoxeterSystem.braidWord M i j) := by
            rw [← hx_mul_alt r, hreq]
          have hwsi : w * cs.simple i =
              x r * cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)) := by
            rw [hwm, cs.wordProd_braidWord_eq i j]
            have hm_pos : 1 ≤ M i j := by omega
            have hm1 : M j i = (M i j - 1) + 1 := by rw [M.symmetric]; omega
            change x r * cs.wordProd (CoxeterSystem.alternatingWord j i (M j i)) * cs.simple i = _
            rw [hm1, CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat,
              mul_assoc, cs.simple_mul_simple_cancel_right]
          have hlen_wsi : cs.length (w * cs.simple i) < cs.length w := by
            rw [hwsi, hlen]
            have h1 := cs.length_mul_le (x r)
              (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)))
            have h2 := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j (M i j - 1))
            rw [CoxeterSystem.length_alternatingWord] at h2
            have h3 := hr_desc r le_rfl
            omega
          exact hi hlen_wsi
      -- Final step: w = x r * alternatingWord i j r with r < M i j (when M i j ≠ 0)
      obtain ⟨a, b, ha, hb, hab, heq⟩ := alternatingWord_pos_finite hA hij r hr_lt
      rw [← hx_mul_alt r, map_mul, ← Matrix.mulVec_mulVec, heq, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      exact isPosVec_add_smul hpos_i hpos_j ha hb hab

/-- Every Weyl-group translate of a vector `α ≥ 0` with `A α ≤ 0` satisfies `α ≤ w α` (hence
`0 ≤ w α`). -/
private lemma weylRep_mulVec_ge_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {α : Fin n → ℤ}
    (hα_le : ∀ i, A.mulVec α i ≤ 0) :
    ∀ (k : ℕ) (w : (gcmCoxeterMatrix A).Group),
      (gcmCoxeterMatrix A).toCoxeterSystem.length w = k →
      ∀ t, α t ≤ (weylRep hA w).mulVec α t := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hlen t
    set cs := (gcmCoxeterMatrix A).toCoxeterSystem
    by_cases hk0 : k = 0
    · have hw1 : w = 1 := cs.length_eq_zero_iff.mp (hlen.trans hk0)
      subst hw1; simp
    · have hwne : w ≠ 1 := fun h => hk0 (by rw [← hlen, h, cs.length_one])
      obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hwne
      let u := w * cs.simple i
      have hlen_u : cs.length u < k := by
        have := (cs.isRightDescent_iff).mp hi
        dsimp only [u]
        omega
      have hnot_u : ¬ cs.IsRightDescent u i := by
        rw [CoxeterSystem.IsRightDescent, show u * cs.simple i = w from
          cs.simple_mul_simple_cancel_right i]
        omega
      have hpos_ei := weylRep_pos_of_not_isRightDescent hA (cs.length u) u rfl i hnot_u
      have hu_ge := ih (cs.length u) hlen_u u rfl t
      have hw_eq : w = u * cs.simple i := (cs.simple_mul_simple_cancel_right i).symm
      rw [hw_eq, map_mul, weylRep_simple, ← Matrix.mulVec_mulVec]
      have hsi : (simpleReflectionMat A i).mulVec α = α + (-A.mulVec α i) • Pi.single i 1 := by
        ext r
        rw [simpleReflectionMat_mulVec_apply]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hr
        · subst hr; ring
        · ring
      rw [hsi, Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hneg : 0 ≤ -A.mulVec α i := by have := hα_le i; omega
      have hprod : 0 ≤ -A.mulVec α i * (weylRep hA u).mulVec (Pi.single i 1) t :=
        mul_nonneg hneg (hpos_ei.1 t)
      linarith

private lemma posImaginaryRoots_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {α : Fin n → ℤ} (hα : α ∈ posImaginaryRoots A) :
    ∀ t, 0 ≤ α t := by
  rcases hα with ⟨w, hw, hK⟩
  obtain ⟨w', hw', _, hw'w⟩ := weylGroup_inv_mem hA hw
  obtain ⟨u, rfl⟩ := exists_weylRep_eq hA hw'
  have hα_eq : α = (weylRep hA u).mulVec (w.mulVec α) := by
    rw [Matrix.mulVec_mulVec, hw'w, Matrix.one_mulVec]
  intro t
  rw [hα_eq]
  exact le_trans (hK.1 t) (weylRep_mulVec_ge_self hA hK.2.2.1 _ u rfl t)

private lemma posImaginaryRoots_weyl_invariant {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) {w : Matrix (Fin n) (Fin n) ℤ} (hw : w ∈ weylGroup A)
    {α : Fin n → ℤ} (hα : α ∈ posImaginaryRoots A) :
    w.mulVec α ∈ posImaginaryRoots A := by
  rcases hα with ⟨u, hu, hK⟩
  obtain ⟨w', hw', _, hw'w⟩ := weylGroup_inv_mem hA hw
  refine ⟨u * w', mul_mem hu hw', ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hw'w, Matrix.mul_one]
  exact hK

/-! ### Section 4: Positive scaling and `imaginaryRays A ⊆ imaginaryCone A` -/

private lemma posImaginaryRoots_nsmul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {α : Fin n → ℤ} (hα : α ∈ posImaginaryRoots A) {m : ℕ} (hm : 0 < m) :
    (m : ℤ) • α ∈ posImaginaryRoots A := by
  rcases hα with ⟨w, hw, hK⟩
  refine ⟨w, hw, ?_⟩
  rw [Matrix.mulVec_smul]
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  refine ⟨fun i => mul_nonneg (le_of_lt hmZ) (hK.1 i), ?_, ?_, ?_⟩
  · intro h0
    apply hK.2.1
    ext i
    have hi := congr_fun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (ne_of_gt hmZ)
  · intro i
    rw [Matrix.mulVec_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmZ) (hK.2.2.1 i)
  · have hsupp : { i : Fin n | ((m : ℤ) • w.mulVec α) i ≠ 0 } =
        { i : Fin n | w.mulVec α i ≠ 0 } := by
      ext i
      simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero,
        ne_of_gt hmZ, false_or]
    rw [IsConnectedSupport, hsupp]
    exact hK.2.2.2

private lemma imaginaryRays_subset_imaginaryCone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    imaginaryRays A ⊆ imaginaryCone A := by
  rintro v ⟨α, hα, t, ht, rfl⟩
  set m : ℕ := Nat.ceil t + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : t ≤ (m : ℝ) := by
    have := Nat.le_ceil t
    push_cast [m]
    linarith
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hαm : (m : ℤ) • α ∈ posImaginaryRoots A := posImaginaryRoots_nsmul hα hm_pos
  have hmem1 : realVec ((m : ℤ) • α) ∈ (realVec '' posImaginaryRoots A) ∪ {0} :=
    Or.inl ⟨(m : ℤ) • α, hαm, rfl⟩
  have hmem0 : (0 : Fin n → ℝ) ∈ (realVec '' posImaginaryRoots A) ∪ {0} :=
    Or.inr rfl
  have hconv : Convex ℝ (imaginaryCone A) := convex_convexHull ℝ _
  have hc1 : 0 ≤ t / (m : ℝ) := div_nonneg (le_of_lt ht) (le_of_lt hm_rpos)
  have hc2 : 0 ≤ 1 - t / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_rpos]
    exact hm_ge
  have hcomb := hconv (subset_convexHull ℝ _ hmem1) (subset_convexHull ℝ _ hmem0) hc1 hc2 (by ring)
  convert hcomb using 1
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero,
    realVec, Int.cast_mul, Int.cast_natCast]
  field_simp [ne_of_gt hm_rpos]

/-! ### Section 5: Shortest-path bridge lemma for disconnected support in `K_ℤ` -/

private def fundamentalRays {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Set (Fin n → ℝ) :=
  { v | ∃ α ∈ fundamentalK A, ∃ t : ℝ, 0 < t ∧ v = t • realVec α }

private lemma closure_pos_smul {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : ∀ v ∈ S, ∀ c : ℝ, 0 < c → c • v ∈ S)
    {v : Fin n → ℝ} (hv : v ∈ closure S) {c : ℝ} (hc : 0 < c) :
    c • v ∈ closure S := by
  have hcont : Continuous (fun x : Fin n → ℝ => c • x) := continuous_const_smul c
  have hsub : (fun x : Fin n → ℝ => c • x) '' closure S ⊆ closure ((fun x => c • x) '' S) :=
    image_closure_subset_closure_image hcont
  refine closure_mono ?_ (hsub ⟨v, hv, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  exact hS x hx c hc

private lemma gcmGraph_adj_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (u v : Fin n) :
    (gcmGraph A).Adj u v ↔ u ≠ v ∧ A u v ≤ -1 := by
  simp only [gcmGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · have hle := hA.2.1 u v hne; exact ⟨hne, by omega⟩
    · have hne' : A u v ≠ 0 := fun h0 => h ((hA.2.2 u v).mp h0)
      have hle := hA.2.1 u v hne; exact ⟨hne, by omega⟩
  · rintro ⟨hne, hle⟩
    exact ⟨hne, Or.inl (by omega)⟩

/-- Shortest-path bridging: any nonzero nonnegative `γ : Fin n → ℤ` with `A γ ≤ 0` lies in
`closure (fundamentalRays A)`. -/
private lemma realVec_mem_closure_fundamentalRays {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (hInd : IsIndecomposable A) :
    ∀ (k : ℕ) (γ : Fin n → ℤ),
      (Finset.univ.filter (fun i => γ i = 0)).card = k →
      (∀ i, 0 ≤ γ i) → γ ≠ 0 → (∀ i, A.mulVec γ i ≤ 0) →
      realVec γ ∈ closure (fundamentalRays A) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro γ hk hγ_nn hγ_ne hγ_le
    by_cases hconn : IsConnectedSupport A γ
    · refine subset_closure ⟨γ, ⟨hγ_nn, hγ_ne, hγ_le, hconn⟩, 1, one_pos, ?_⟩
      simp
    · -- Support of γ is nonempty and disconnected
      obtain ⟨u0, hu0⟩ : ∃ u0 : Fin n, γ u0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hγ_ne (funext hall)
      let G := gcmGraph A
      let S : Set (Fin n) := { i | γ i ≠ 0 }
      let GS := G.induce S
      -- Partition S into C (reachable from u0 in GS) and D = S \ C
      let C : Set (Fin n) := { i | ∃ hi : i ∈ S, GS.Reachable ⟨u0, hu0⟩ ⟨i, hi⟩ }
      let D : Set (Fin n) := S \ C
      have hC_ne : C.Nonempty := ⟨u0, hu0, SimpleGraph.Reachable.refl _⟩
      have hD_ne : D.Nonempty := by
        by_contra hDe
        rw [Set.not_nonempty_iff_eq_empty] at hDe
        apply hconn
        have : Nonempty ↑S := ⟨⟨u0, hu0⟩⟩
        refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
        have hxC : x ∈ C := by
          by_contra hxnc
          have : x ∈ D := ⟨hx, hxnc⟩
          rw [hDe] at this
          exact this
        have hyC : y ∈ C := by
          by_contra hync
          have : y ∈ D := ⟨hy, hync⟩
          rw [hDe] at this
          exact this
        rcases hxC with ⟨_, hrx⟩
        rcases hyC with ⟨_, hry⟩
        exact hrx.symm.trans hry
      -- Represent a walk of length L from C to D simply as f : Fin (L + 1) → Fin n
      let IsBridge (L : ℕ) (f : Fin (L + 1) → Fin n) : Prop :=
        f ⟨0, Nat.zero_lt_succ L⟩ ∈ C ∧
        f ⟨L, Nat.lt_succ_self L⟩ ∈ D ∧
        ∀ (t : ℕ) (ht : t < L), G.Adj (f ⟨t, by omega⟩) (f ⟨t + 1, by omega⟩)
      have hex_walk : ∃ L : ℕ, ∃ f : Fin (L + 1) → Fin n, IsBridge L f := by
        rcases hC_ne with ⟨u, hu⟩
        rcases hD_ne with ⟨v, hv⟩
        obtain ⟨p⟩ := hInd.preconnected u v
        refine ⟨p.length, fun s => p.getVert s.val, ?_, ?_, ?_⟩
        · simpa [SimpleGraph.Walk.getVert_zero] using hu
        · simpa [SimpleGraph.Walk.getVert_length] using hv
        · intro t ht
          exact p.adj_getVert_succ ht
      classical
      let L := Nat.find hex_walk
      obtain ⟨f, hfC, hfD, hfAdj⟩ := Nat.find_spec hex_walk
      have hmin : ∀ (L' : ℕ) (g : Fin (L' + 1) → Fin n), IsBridge L' g → L ≤ L' :=
        fun L' g hg => Nat.find_min' hex_walk ⟨g, hg⟩
      -- L >= 2 (endpoints are in disjoint C, D and cannot be adjacent in G)
      have hL2 : 2 ≤ L := by
        by_contra hlt
        have hL_cases : L = 0 ∨ L = 1 := by omega
        rcases hL_cases with hL0 | hL1
        · have heq0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
            Fin.ext hL0.symm
          exact hfD.2 (heq0 ▸ hfC)
        · have hadj : G.Adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := hfAdj 0 (by omega)
          have heq1 : (⟨1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
            Fin.ext hL1.symm
          rw [heq1] at hadj
          rcases hfC with ⟨_, hr0⟩
          have hr1 : GS.Reachable ⟨u0, hu0⟩ ⟨f ⟨L, Nat.lt_succ_self L⟩, hfD.1⟩ :=
            hr0.trans (SimpleGraph.Adj.reachable hadj)
          exact hfD.2 ⟨hfD.1, hr1⟩
      -- Minimality implies f is injective
      have hf_inj : Function.Injective f := by
        intro a b hab
        by_contra hne
        wlog hlt : a.val < b.val generalizing a b
        · have hgt : b.val < a.val :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm))
          exact this hab.symm (Ne.symm hne) hgt
        let d := b.val - a.val
        have hd_pos : 0 < d := by omega
        have hd_le : d ≤ L := by omega
        let L' := L - d
        let g : Fin (L' + 1) → Fin n := fun s =>
          if hs : s.val ≤ a.val then f ⟨s.val, by omega⟩
          else f ⟨s.val + d, by omega⟩
        have hg : IsBridge L' g := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [g, Nat.zero_le, ↓reduceDIte]
            exact hfC
          · have hlast : g ⟨L', Nat.lt_succ_self L'⟩ = f ⟨L, Nat.lt_succ_self L⟩ := by
              dsimp only [g]
              split_ifs with hs
              · have haL : a.val = L' := by omega
                have hbL : b.val = L := by omega
                have h1 : (⟨L', by omega⟩ : Fin (L + 1)) = a := Fin.ext haL.symm
                have h2 : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = b := Fin.ext hbL.symm
                rw [h1, h2, hab]
              · congr 1; apply Fin.ext; dsimp only; omega
            rw [hlast]
            exact hfD
          · intro t ht
            dsimp only [g]
            by_cases h1 : t + 1 ≤ a.val
            · have h0 : t ≤ a.val := by omega
              rw [dif_pos h0, dif_pos h1]
              exact hfAdj t (by omega)
            · by_cases h0 : t ≤ a.val
              · have hta : t = a.val := by omega
                rw [dif_pos h0, dif_neg h1]
                have hfa : f ⟨t, by omega⟩ = f b := by
                  have : (⟨t, by omega⟩ : Fin (L + 1)) = a := Fin.ext hta
                  rw [this, hab]
                rw [hfa]
                have hnext : (⟨t + 1 + d, by omega⟩ : Fin (L + 1)) = ⟨b.val + 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hnext]
                exact hfAdj b.val (by omega)
              · rw [dif_neg h0, dif_neg h1]
                have hnext : (⟨t + 1 + d, by omega⟩ : Fin (L + 1)) = ⟨t + d + 1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hnext]
                exact hfAdj (t + d) (by omega)
        have := hmin L' g hg
        omega
      -- Every strictly interior vertex of f has γ = 0
      have hint_zero : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ L - 1),
          γ (f ⟨t, by omega⟩) = 0 := by
        intro t ht1 ht2
        by_contra hne
        have htS : f ⟨t, by omega⟩ ∈ S := hne
        by_cases htC : f ⟨t, by omega⟩ ∈ C
        · -- Shorter suffix from t to L
          let g : Fin ((L - t) + 1) → Fin n := fun s => f ⟨t + s.val, by omega⟩
          have hg : IsBridge (L - t) g := by
            refine ⟨?_, ?_, ?_⟩
            · simpa [g] using htC
            · have : (⟨t + (L - t), by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
                Fin.ext (by dsimp only; omega)
              simpa [g, this] using hfD
            · intro s hs
              have : (⟨t + (s + 1), by omega⟩ : Fin (L + 1)) = ⟨(t + s) + 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              simpa [g, this] using hfAdj (t + s) (by omega)
          have := hmin (L - t) g hg
          omega
        · -- Shorter prefix from 0 to t
          have htD : f ⟨t, by omega⟩ ∈ D := ⟨htS, htC⟩
          let g : Fin (t + 1) → Fin n := fun s => f ⟨s.val, by omega⟩
          have hg : IsBridge t g := ⟨hfC, htD, fun s hs => hfAdj s (by omega)⟩
          have := hmin t g hg
          omega
      -- Define P = set of strictly interior vertices of f, and δ = indicator of P
      let idxSet : Finset (Fin (L + 1)) :=
        Finset.univ.filter (fun s => 1 ≤ s.val ∧ s.val ≤ L - 1)
      let P : Finset (Fin n) := idxSet.image f
      have hP_ne : P.Nonempty := by
        refine ⟨f ⟨1, by omega⟩, Finset.mem_image.mpr ⟨⟨1, by omega⟩, ?_, rfl⟩⟩
        simp [idxSet]; omega
      have hP_zero : ∀ i ∈ P, γ i = 0 := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨s, hs, rfl⟩
        simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact hint_zero s.val hs.1 hs.2
      let δ : Fin n → ℤ := fun i => if i ∈ P then 1 else 0
      -- Verify A.mulVec (m • γ + δ) i ≤ 0 for all m ≥ 2 and all i
      have hmul_bridge : ∀ (m : ℕ), 2 ≤ m → ∀ i : Fin n,
          A.mulVec ((m : ℤ) • γ + δ) i ≤ 0 := by
        intro m hm i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hiP : i ∈ P
        · rcases Finset.mem_image.mp hiP with ⟨s, hs, rfl⟩
          simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hδ_le2 : A.mulVec δ (f s) ≤ 2 := by
            simp only [Matrix.mulVec, dotProduct]
            calc ∑ j : Fin n, A (f s) j * δ j
                ≤ ∑ j : Fin n, if j = f s then (2 : ℤ) else 0 := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  by_cases hj : j = f s
                  · subst hj; simp [δ, hiP, hA.1]
                  · rw [if_neg hj]
                    have hAij : A (f s) j ≤ 0 := hA.2.1 (f s) j (Ne.symm hj)
                    have hδj : 0 ≤ δ j := by dsimp [δ]; split_ifs <;> omega
                    exact mul_nonpos_of_nonpos_of_nonneg hAij hδj
              _ = 2 := by simp
          -- Case 1: s.val = 1 (adjacent to f 0 ∈ supp γ)
          by_cases hs1 : s.val = 1
          · have hadj : G.Adj (f s) (f ⟨0, by omega⟩) := by
              have h0 := (hfAdj 0 (by omega)).symm
              have hs_eq : s = ⟨1, by omega⟩ := Fin.ext hs1
              rw [hs_eq]
              exact h0
            have hA_le : A (f s) (f ⟨0, by omega⟩) ≤ -1 :=
              ((gcmGraph_adj_iff hA _ _).mp hadj).2
            have hγ0_pos : 1 ≤ γ (f ⟨0, by omega⟩) := by
              have hne : γ (f ⟨0, by omega⟩) ≠ 0 := hfC.1
              have hnn := hγ_nn (f ⟨0, by omega⟩)
              omega
            have hγ_fs : γ (f s) = 0 := hP_zero (f s) hiP
            have hAγ_le : A.mulVec γ (f s) ≤ -1 := by
              simp only [Matrix.mulVec, dotProduct]
              calc ∑ j : Fin n, A (f s) j * γ j
                  ≤ ∑ j : Fin n, if j = f ⟨0, by omega⟩ then (-1 : ℤ) else 0 := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    by_cases hj : j = f ⟨0, by omega⟩
                    · subst hj; rw [if_pos rfl]; nlinarith
                    · rw [if_neg hj]
                      by_cases hjs : j = f s
                      · subst hjs; simp [hγ_fs]
                      · exact mul_nonpos_of_nonpos_of_nonneg
                          (hA.2.1 (f s) j (Ne.symm hjs)) (hγ_nn j)
                _ = -1 := by rw [Finset.sum_ite_eq' Finset.univ]; simp
            nlinarith
          · -- Case 2: s.val = L - 1 (adjacent to f L ∈ supp γ)
            by_cases hsL : s.val = L - 1
            · have hadj : G.Adj (f s) (f ⟨L, Nat.lt_succ_self L⟩) := by
                have hL := hfAdj (L - 1) (by omega)
                have hs_eq : s = ⟨L - 1, by omega⟩ := Fin.ext hsL
                have hL_eq : (⟨L - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hs_eq, ← hL_eq]
                exact hL
              have hA_le : A (f s) (f ⟨L, Nat.lt_succ_self L⟩) ≤ -1 :=
                ((gcmGraph_adj_iff hA _ _).mp hadj).2
              have hγL_pos : 1 ≤ γ (f ⟨L, Nat.lt_succ_self L⟩) := by
                have hne : γ (f ⟨L, Nat.lt_succ_self L⟩) ≠ 0 := hfD.1
                have hnn := hγ_nn (f ⟨L, Nat.lt_succ_self L⟩)
                omega
              have hγ_fs : γ (f s) = 0 := hP_zero (f s) hiP
              have hAγ_le : A.mulVec γ (f s) ≤ -1 := by
                simp only [Matrix.mulVec, dotProduct]
                calc ∑ j : Fin n, A (f s) j * γ j
                    ≤ ∑ j : Fin n, if j = f ⟨L, Nat.lt_succ_self L⟩ then (-1 : ℤ) else 0 := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      by_cases hj : j = f ⟨L, Nat.lt_succ_self L⟩
                      · subst hj; rw [if_pos rfl]; nlinarith
                      · rw [if_neg hj]
                        by_cases hjs : j = f s
                        · subst hjs; simp [hγ_fs]
                        · exact mul_nonpos_of_nonpos_of_nonneg
                            (hA.2.1 (f s) j (Ne.symm hjs)) (hγ_nn j)
                  _ = -1 := by rw [Finset.sum_ite_eq' Finset.univ]; simp
              nlinarith
            · -- Case 3: 2 ≤ s.val ≤ L - 2 (both neighbors s-1, s+1 lie in P)
              let sp : Fin (L + 1) := ⟨s.val - 1, by omega⟩
              let sn : Fin (L + 1) := ⟨s.val + 1, by omega⟩
              have hspP : f sp ∈ P :=
                Finset.mem_image.mpr ⟨sp, by simp [idxSet, sp]; omega, rfl⟩
              have hsnP : f sn ∈ P :=
                Finset.mem_image.mpr ⟨sn, by simp [idxSet, sn]; omega, rfl⟩
              have hadj_p : G.Adj (f s) (f sp) := by
                have h := (hfAdj (s.val - 1) (by omega)).symm
                have h1 : (⟨s.val - 1 + 1, by omega⟩ : Fin (L + 1)) = s :=
                  Fin.ext (by dsimp only; omega)
                rw [h1] at h
                exact h
              have hadj_n : G.Adj (f s) (f sn) := by
                have h := hfAdj s.val (by omega)
                exact h
              have hAp : A (f s) (f sp) ≤ -1 := ((gcmGraph_adj_iff hA _ _).mp hadj_p).2
              have hAn : A (f s) (f sn) ≤ -1 := ((gcmGraph_adj_iff hA _ _).mp hadj_n).2
              have hne_pn : f sp ≠ f sn := fun h => by
                have := hf_inj h
                have : sp.val = sn.val := congrArg Fin.val this
                dsimp only [sp, sn] at this
                omega
              have hne_ps : f sp ≠ f s := fun h => by
                have := hf_inj h
                have : sp.val = s.val := congrArg Fin.val this
                dsimp only [sp] at this
                omega
              have hne_ns : f sn ≠ f s := fun h => by
                have := hf_inj h
                have : sn.val = s.val := congrArg Fin.val this
                dsimp only [sn] at this
                omega
              have hAδ_le : A.mulVec δ (f s) ≤ 0 := by
                simp only [Matrix.mulVec, dotProduct]
                calc ∑ j : Fin n, A (f s) j * δ j
                    ≤ ∑ j : Fin n,
                        (if j = f s then (2 : ℤ)
                         else if j = f sp then (-1 : ℤ)
                         else if j = f sn then (-1 : ℤ)
                         else 0) := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      by_cases hjs : j = f s
                      · subst hjs; simp [δ, hiP, hA.1]
                      · rw [if_neg hjs]
                        by_cases hjp : j = f sp
                        · subst hjp; simp [δ, hspP, hAp]
                        · rw [if_neg hjp]
                          by_cases hjn : j = f sn
                          · subst hjn; simp [δ, hsnP, hAn]
                          · rw [if_neg hjn]
                            have hδj : 0 ≤ δ j := by dsimp [δ]; split_ifs <;> omega
                            exact mul_nonpos_of_nonpos_of_nonneg
                              (hA.2.1 (f s) j (Ne.symm hjs)) hδj
                  _ = 0 := by
                      have hsplit : ∀ j : Fin n,
                          (if j = f s then (2 : ℤ)
                           else if j = f sp then (-1 : ℤ)
                           else if j = f sn then (-1 : ℤ)
                           else 0) =
                          (if j = f s then (2 : ℤ) else 0) +
                          (if j = f sp then (-1 : ℤ) else 0) +
                          (if j = f sn then (-1 : ℤ) else 0) := by
                        intro j
                        by_cases hjs : j = f s
                        · subst hjs; simp [hne_ps.symm, hne_ns.symm]
                        · by_cases hjp : j = f sp
                          · subst hjp; simp [hjs, hne_pn]
                          · by_cases hjn : j = f sn
                            · subst hjn; simp [hjs, hjp]
                            · simp [hjs, hjp, hjn]
                      simp_rw [hsplit, Finset.sum_add_distrib]
                      simp
              have h1 : (m : ℤ) * A.mulVec γ (f s) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by omega) (hγ_le (f s))
              linarith
        · -- i ∉ P: δ i = 0, so A.mulVec δ i ≤ 0
          have hAδ_le : A.mulVec δ i ≤ 0 := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_nonpos fun j _ => ?_
            by_cases hji : j = i
            · subst hji; simp [δ, hiP]
            · have hδj : 0 ≤ δ j := by dsimp [δ]; split_ifs <;> omega
              exact mul_nonpos_of_nonpos_of_nonneg (hA.2.1 i j (Ne.symm hji)) hδj
          have h1 : (m : ℤ) * A.mulVec γ i ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by omega) (hγ_le i)
          linarith
      -- Now for every m ≥ 2, γ_m = m • γ + δ has strictly fewer zero entries!
      have hseq_mem : ∀ m : ℕ, 2 ≤ m →
          realVec γ + ((1 : ℝ) / (m : ℝ)) • realVec δ ∈ closure (fundamentalRays A) := by
        intro m hm
        let γm : Fin n → ℤ := (m : ℤ) • γ + δ
        have hγm_nn : ∀ i, 0 ≤ γm i := by
          intro i
          dsimp only [γm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ]
          have h1 : 0 ≤ (m : ℤ) * γ i := mul_nonneg (by omega) (hγ_nn i)
          split_ifs <;> omega
        have hγm_ne : γm ≠ 0 := by
          intro h0
          rcases hP_ne with ⟨p0, hp0⟩
          have hp := congr_fun h0 p0
          simp only [γm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, δ,
            if_pos hp0] at hp
          have h1 : 0 ≤ (m : ℤ) * γ p0 := mul_nonneg (by omega) (hγ_nn p0)
          omega
        have hcard_lt : (Finset.univ.filter (fun i => γm i = 0)).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset]
          · rcases hP_ne with ⟨p0, hp0⟩
            refine ⟨p0, ?_, ?_⟩
            · simp [hP_zero p0 hp0]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, γm, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul, δ, if_pos hp0, hP_zero p0 hp0]
              omega
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            dsimp only [γm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ] at hi
            have h1 : 0 ≤ (m : ℤ) * γ i := mul_nonneg (by omega) (hγ_nn i)
            split_ifs at hi
            · omega
            · have hm0 : (m : ℤ) ≠ 0 := by omega
              have hmul0 : (m : ℤ) * γ i = 0 := by omega
              exact (mul_eq_zero.mp hmul0).resolve_left hm0
        have hmem_m : realVec γm ∈ closure (fundamentalRays A) :=
          ih _ hcard_lt γm rfl hγm_nn hγm_ne (hmul_bridge m hm)
        have hmr_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hscale : ((1 : ℝ) / (m : ℝ)) • realVec γm ∈ closure (fundamentalRays A) :=
          closure_pos_smul
            (fun v hv c hc => by
              rcases hv with ⟨α, hα, t, ht, rfl⟩
              exact ⟨α, hα, c * t, mul_pos hc ht, by rw [mul_smul]⟩)
            hmem_m (one_div_pos.mpr hmr_pos)
        convert hscale using 1
        ext i
        simp only [γm, realVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
          Int.cast_mul, Int.cast_natCast]
        field_simp [ne_of_gt hmr_pos]
      -- Take m → ∞: realVec γ + (1 / m) • realVec δ → realVec γ
      have htend : Filter.Tendsto
          (fun m : ℕ => realVec γ + ((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) • realVec δ)
          Filter.atTop (nhds (realVec γ)) := by
        have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ))
            Filter.atTop (nhds (0 : ℝ)) := by
          have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ))
              Filter.atTop (nhds (0 : ℝ)) :=
            h1.comp (Filter.tendsto_add_atTop_nat 1)
          convert h2 using 1
          ext m; push_cast; ring
        have hsmul := h0.smul_const (realVec δ)
        simpa using tendsto_const_nhds.add hsmul
      exact isClosed_closure.mem_of_tendsto htend
        (Filter.Eventually.of_forall fun m => hseq_mem (m + 2) (by omega))

/-! ### Section 6: Height minimization and rational approximation in `Z` -/

private lemma int_vec_mem_closure_imaginaryRays {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (hInd : IsIndecomposable A)
    {β : Fin n → ℤ} (hβ_ne : β ≠ 0)
    (hβ_orbit : ∀ w ∈ weylGroup A, ∀ i, 0 ≤ w.mulVec β i) :
    realVec β ∈ closure (imaginaryRays A) := by
  -- Minimize integer height ∑ i, (w.mulVec β i) over w ∈ weylGroup A
  have hex_ht : ∃ h : ℕ, ∃ w ∈ weylGroup A, ∑ i : Fin n, w.mulVec β i = (h : ℤ) := by
    have hnn : 0 ≤ ∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) ℤ).mulVec β i :=
      Finset.sum_nonneg fun i _ => hβ_orbit 1 (one_mem _) i
    exact ⟨(∑ i, (1 : Matrix (Fin n) (Fin n) ℤ).mulVec β i).toNat, 1, one_mem _,
      (Int.toNat_of_nonneg hnn).symm⟩
  classical
  let h0 := Nat.find hex_ht
  obtain ⟨w0, hw0, hht0⟩ := Nat.find_spec hex_ht
  set γ := w0.mulVec β
  have hγ_nn : ∀ i, 0 ≤ γ i := hβ_orbit w0 hw0
  obtain ⟨w0', hw0', hw0w0', hw0'w0⟩ := weylGroup_inv_mem hA hw0
  have hγ_ne : γ ≠ 0 := by
    intro h0
    apply hβ_ne
    calc β = (w0' * w0).mulVec β := by rw [hw0'w0, Matrix.one_mulVec]
      _ = w0'.mulVec γ := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  -- At the height minimizer γ, A.mulVec γ i ≤ 0 for all i
  have hγ_le : ∀ i : Fin n, A.mulVec γ i ≤ 0 := by
    intro i
    have hsw : simpleReflectionMat A i * w0 ∈ weylGroup A :=
      mul_mem (Submonoid.subset_closure ⟨i, rfl⟩) hw0
    have hsum_nn : 0 ≤ ∑ t : Fin n, (simpleReflectionMat A i * w0).mulVec β t :=
      Finset.sum_nonneg fun t _ => hβ_orbit _ hsw t
    have hmin_le : (h0 : ℤ) ≤ ∑ t : Fin n, (simpleReflectionMat A i * w0).mulVec β t := by
      have hle := Nat.find_min' hex_ht
        ⟨simpleReflectionMat A i * w0, hsw, (Int.toNat_of_nonneg hsum_nn).symm⟩
      have hcast : (h0 : ℤ) ≤ ((∑ t, (simpleReflectionMat A i * w0).mulVec β t).toNat : ℤ) :=
        Int.ofNat_le.mpr hle
      rwa [Int.toNat_of_nonneg hsum_nn] at hcast
    have hsum_eq : ∑ t : Fin n, (simpleReflectionMat A i * w0).mulVec β t =
        (∑ t : Fin n, γ t) - A.mulVec γ i := by
      rw [← Matrix.mulVec_mulVec]
      calc ∑ t : Fin n, (simpleReflectionMat A i).mulVec γ t
          = ∑ t : Fin n, (γ t - if t = i then A.mulVec γ i else 0) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [simpleReflectionMat_mulVec_apply]
            split_ifs with ht
            · subst ht; rfl
            · ring
        _ = (∑ t : Fin n, γ t) - A.mulVec γ i := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i]
            simp
    linarith
  -- By the bridge lemma, realVec γ ∈ closure (fundamentalRays A)
  have hγ_mem : realVec γ ∈ closure (fundamentalRays A) :=
    realVec_mem_closure_fundamentalRays hA hInd _ γ rfl hγ_nn hγ_ne hγ_le
  -- Map back by the continuous linear map corresponding to w0'
  let M_real : Matrix (Fin n) (Fin n) ℝ := w0'.map (Int.cast : ℤ → ℝ)
  have hcont : Continuous (fun v : Fin n → ℝ => M_real.mulVec v) := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact continuous_const.mul (continuous_apply j)
  have hreal_mul : ∀ x : Fin n → ℤ, M_real.mulVec (realVec x) = realVec (w0'.mulVec x) := by
    intro x
    ext i
    simp only [M_real, realVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
  have hβ_eq : realVec β = M_real.mulVec (realVec γ) := by
    rw [hreal_mul, Matrix.mulVec_mulVec, hw0'w0, Matrix.one_mulVec]
  rw [hβ_eq]
  have hsub := image_closure_subset_closure_image hcont ⟨realVec γ, hγ_mem, rfl⟩
  refine closure_mono ?_ hsub
  rintro _ ⟨v, ⟨α, hαK, t, ht, rfl⟩, rfl⟩
  refine ⟨w0'.mulVec α, ?_, t, ht, ?_⟩
  · refine ⟨w0, hw0, ?_⟩
    rw [Matrix.mulVec_mulVec, hw0w0', Matrix.one_mulVec]
    exact hαK
  · dsimp only
    rw [Matrix.mulVec_smul, hreal_mul]

private lemma imaginaryCone_subset_closure_imaginaryRays {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsGeneralizedCartanMatrix A) (hInd : IsIndecomposable A)
    (hIm : (posImaginaryRoots A).Nonempty) :
    imaginaryCone A ⊆ closure (imaginaryRays A) := by
  -- First show 0 ∈ closure (imaginaryRays A)
  have h0_mem : (0 : Fin n → ℝ) ∈ closure (imaginaryRays A) := by
    rcases hIm with ⟨α0, hα0⟩
    have htend : Filter.Tendsto
        (fun k : ℕ => ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) • realVec α0)
        Filter.atTop (nhds (0 : Fin n → ℝ)) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using h1.smul_const (realVec α0)
    refine isClosed_closure.mem_of_tendsto htend (Filter.Eventually.of_forall fun k => ?_)
    refine subset_closure ⟨α0, hα0, (1 : ℝ) / ((k + 1 : ℕ) : ℝ), ?_, rfl⟩
    exact one_div_pos.mpr (by positivity)
  -- Express any z ∈ imaginaryCone A as a nonnegative finite combination of realVec α_j
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; exact h0_mem
  · rw [imaginaryCone, convexHull_eq] at hz
    rcases hz with ⟨ι, s, c, p, hc_nn, _, hp_mem, hsum_eq⟩
    -- Filter s to indices where p j ∈ realVec '' posImaginaryRoots A (dropping 0 terms)
    classical
    let s' := s.filter (fun j => p j ≠ 0)
    have hα_exists : ∀ j ∈ s', ∃ α ∈ posImaginaryRoots A, realVec α = p j := by
      intro j hj
      have hjs : j ∈ s := (Finset.mem_filter.mp hj).1
      have hj0 : p j ≠ 0 := (Finset.mem_filter.mp hj).2
      rcases hp_mem j hjs with ⟨α, hα, hαeq⟩ | hp0
      · exact ⟨α, hα, hαeq⟩
      · exact absurd hp0 hj0
    let αOf : ι → (Fin n → ℤ) := fun j =>
      if h : j ∈ s' then (hα_exists j h).choose else 0
    have hαOf_mem : ∀ j ∈ s', αOf j ∈ posImaginaryRoots A := by
      intro j hj
      simp only [αOf, dif_pos hj]
      exact (hα_exists j hj).choose_spec.1
    have hαOf_eq : ∀ j ∈ s', realVec (αOf j) = p j := by
      intro j hj
      simp only [αOf, dif_pos hj]
      exact (hα_exists j hj).choose_spec.2
    have hz_eq : z = ∑ j ∈ s', c j • realVec (αOf j) := by
      rw [← hsum_eq, Finset.centerMass_eq_of_sum_1 _ _ (by assumption)]
      have : ∑ j ∈ s, c j • p j = ∑ j ∈ s', c j • p j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjs hjns => ?_
        simp only [s', Finset.mem_filter, not_and, not_not] at hjns
        rw [hjns hjs, smul_zero]
      rw [this]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hαOf_eq j hj]
    -- Approximate z by ((1 : ℝ) / M) • realVec β_M with β_M = ∑ j ∈ s', ⌊M * c j⌋ • αOf j
    let βSeq : ℕ → (Fin n → ℤ) := fun M =>
      ∑ j ∈ s', ((Nat.floor (((M + 1 : ℕ) : ℝ) * c j) : ℕ) : ℤ) • αOf j
    let uSeq : ℕ → (Fin n → ℝ) := fun M =>
      ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) • realVec (βSeq M)
    have htend : Filter.Tendsto uSeq Filter.atTop (nhds z) := by
      have hterm : ∀ j ∈ s', Filter.Tendsto
          (fun M : ℕ => ((Nat.floor (((M + 1 : ℕ) : ℝ) * c j) : ℝ) / ((M + 1 : ℕ) : ℝ)) •
            realVec (αOf j))
          Filter.atTop (nhds (c j • realVec (αOf j))) := by
        intro j hj
        have hcj : 0 ≤ c j := hc_nn j (Finset.mem_filter.mp hj).1
        have hcoeff : Filter.Tendsto
            (fun M : ℕ => (Nat.floor (((M + 1 : ℕ) : ℝ) * c j) : ℝ) / ((M + 1 : ℕ) : ℝ))
            Filter.atTop (nhds (c j)) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (g := fun M : ℕ => c j - (1 : ℝ) / ((M + 1 : ℕ) : ℝ))
            (h := fun _ => c j) ?_ tendsto_const_nhds ?_ ?_
          · have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa using tendsto_const_nhds.sub h0
          · intro M
            have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            have hlt : ((M + 1 : ℕ) : ℝ) * c j - 1 ≤
                (Nat.floor (((M + 1 : ℕ) : ℝ) * c j) : ℝ) := by
              have := Nat.lt_floor_add_one (((M + 1 : ℕ) : ℝ) * c j)
              linarith
            rw [le_div_iff₀ hMpos]
            have : (c j - 1 / ((M + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) =
                ((M + 1 : ℕ) : ℝ) * c j - 1 := by
              field_simp [ne_of_gt hMpos]
            linarith
          · intro M
            have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
            rw [div_le_iff₀ hMpos]
            dsimp only
            rw [mul_comm (c j)]
            exact Nat.floor_le (mul_nonneg (le_of_lt hMpos) hcj)
        exact hcoeff.smul_const (realVec (αOf j))
      have hsum_tend := tendsto_finsetSum s' hterm
      rw [← hz_eq] at hsum_tend
      refine hsum_tend.congr fun M => ?_
      ext i
      simp only [uSeq, βSeq, realVec, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    -- Since z ≠ 0, uSeq M ≠ 0 (hence βSeq M ≠ 0) eventually
    have hev_ne : ∀ᶠ M in Filter.atTop, uSeq M ≠ 0 :=
      htend.eventually_ne hz0
    have hev_mem : ∀ᶠ M in Filter.atTop, uSeq M ∈ closure (imaginaryRays A) := by
      refine hev_ne.mono fun M hMne => ?_
      have hβne : βSeq M ≠ 0 := by
        intro h0
        apply hMne
        have hr0 : realVec (0 : Fin n → ℤ) = 0 := by ext i; simp [realVec]
        simp [uSeq, h0, hr0]
      have hβ_orbit : ∀ w ∈ weylGroup A, ∀ i, 0 ≤ w.mulVec (βSeq M) i := by
        intro w hw i
        have hlin : w.mulVec (βSeq M) =
            ∑ j ∈ s', ((Nat.floor (((M + 1 : ℕ) : ℝ) * c j) : ℕ) : ℤ) • w.mulVec (αOf j) := by
          simp only [βSeq, Matrix.mulVec_sum, Matrix.mulVec_smul]
        rw [hlin, Finset.sum_apply]
        refine Finset.sum_nonneg fun j hj => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        refine mul_nonneg (Int.natCast_nonneg _) ?_
        exact posImaginaryRoots_nonneg hA
          (posImaginaryRoots_weyl_invariant hA hw (hαOf_mem j hj)) i
      have hmem := int_vec_mem_closure_imaginaryRays hA hInd hβne hβ_orbit
      refine closure_pos_smul
        (fun v hv d hd => by
          rcases hv with ⟨α, hα, t, ht, rfl⟩
          exact ⟨α, hα, d * t, mul_pos hd ht, by rw [mul_smul]⟩)
        hmem (one_div_pos.mpr (by positivity))
    exact isClosed_closure.mem_of_tendsto htend hev_mem

end OMA.P_mo_264186

open OMA.S_mo_264186

theorem OMA.solution : type_of% @OMA.S_mo_264186.main := by
  intro n A hA hInd hIm
  exact ⟨OMA.P_mo_264186.imaginaryRays_subset_imaginaryCone A,
    OMA.P_mo_264186.imaginaryCone_subset_closure_imaginaryRays hA hInd hIm⟩
