import OMAReductions.R_arxiv_1807_06436_R1_H2_R1

-- Step arxiv-1807.06436.R1.H2.R1.H2: hypothesis H2 of reduction arxiv-1807.06436.R1.H2.R1
-- Credit: @alestolfo

/-!
# Proof of `OMA.R_arxiv_1807_06436_R1_H2_R1.H2`

We prove `OMA.R_arxiv_1807_06436_R1_H2_R1.H2` (SSP block-packing and flipped-cycle SMP
supergraph superadditivity, following `arXiv:1511.06705` Theorems 34, 36, 48):
1. Define the Strong Multiplicity Property `HasSMP` for real symmetric matrices and prove
   its closure under scalar shifts, reindexing, and disjoint-spectrum direct sums.
2. Construct the flipped-cycle matrix `flipCycleMat m = S + Sᵀ` for `m ≥ 3`, bound its
   distinct eigenvalue count by `m - m / 2` via Chebyshev annihilators, and prove `HasSMP`
   via the anti-periodic diagonal recurrence.
3. Combine disjoint SSP and cycle blocks (plus distinct `1 × 1` isolated eigenvalues) into a
   block-diagonal `HasSMP` matrix `M ∈ S H` on a spanning subgraph `H ≤ G`.
4. Perturb `M` into `S G` without increasing the number of distinct eigenvalues using the
   Cayley-transform submersion (`HasStrictFDerivAt.map_nhds_eq_of_surj`).
-/

namespace OMA.P_arxiv_1807_06436_R1_H2_R1_H2

open OMA.S_arxiv_1807_06436 OMA.R_arxiv_1807_06436_R1 OMA.R_arxiv_1807_06436_R1_H2_R1
open SimpleGraph Polynomial Matrix Finset

abbrev Sq (α : Type) := Matrix α α ℝ
abbrev Mℝ (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

section S1
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def HasSMP (A : Sq α) : Prop :=
  ∀ X : Sq α, X.IsSymm → (∀ i, X i i = 0) →
    (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A →
    (∀ k : ℕ, (A ^ k * X).trace = 0) → X = 0

lemma hasSMP_of_hasSSP {A : Sq α}
    (hSSP : ∀ X : Sq α, X.IsSymm → (∀ i, X i i = 0) →
      (∀ i j, A i j ≠ 0 → X i j = 0) → A * X = X * A → X = 0) : HasSMP A :=
  fun X hX hd hp hc _ => hSSP X hX hd hp hc

lemma aeval_comm {A B : Sq α} (h : A * B = B * A) (p : ℝ[X]) :
    aeval A p * B = B * aeval A p := by
  refine Polynomial.induction_on' p (fun _ _ h₁ h₂ => by rw [map_add, add_mul, mul_add, h₁, h₂])
    (fun k a => ?_)
  have hpow : A ^ k * B = B * A ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_mul_assoc, mul_smul_comm, hpow]

lemma isSymm_pow {A : Sq α} (hA : A.IsSymm) (k : ℕ) : (A ^ k).IsSymm := by
  induction k with
  | zero => exact isSymm_one
  | succ k ih =>
    change (A ^ k * A)ᵀ = A ^ k * A
    rw [transpose_mul, hA.eq, ih.eq, ← pow_succ', pow_succ]

lemma isSymm_aeval {A : Sq α} (hA : A.IsSymm) (p : ℝ[X]) : (aeval A p).IsSymm := by
  refine Polynomial.induction_on' p (fun _ _ h₁ h₂ => by rw [map_add]; exact h₁.add h₂)
    (fun k a => ?_)
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  ext i j
  simpa [Matrix.smul_apply, transpose_apply] using congrArg (a * ·) ((isSymm_pow hA k).apply i j)

omit [DecidableEq α] in
lemma trace_transpose_mul_self_eq_zero {Y : Sq α} (h : (Yᵀ * Y).trace = 0) : Y = 0 := by
  have hsum : ∑ i : α, ∑ j : α, (Y j i) ^ 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, mul_apply, sq] using h
  have h1 := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp hsum
  ext j i
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (h1 i (mem_univ i)) j (mem_univ j))

omit [DecidableEq α] in
lemma trace_mul_self_eq_zero_of_symm {X : Sq α} (hX : X.IsSymm) (h : (X * X).trace = 0) : X = 0 :=
  trace_transpose_mul_self_eq_zero (by rwa [hX.eq])

lemma trace_aeval_mul_eq_zero {A X : Sq α} (h : ∀ k : ℕ, (A ^ k * X).trace = 0) (p : ℝ[X]) :
    (aeval A p * X).trace = 0 := by
  refine Polynomial.induction_on' p
    (fun _ _ h₁ h₂ => by rw [map_add, add_mul, trace_add, h₁, h₂, add_zero]) (fun k a => ?_)
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_mul_assoc, trace_smul, h k, smul_zero]

omit [Fintype α] [DecidableEq α] in
lemma isHermitian_symm {A : Sq α} (hA : A.IsSymm) : A.IsHermitian := by
  ext i j; simpa [conjTranspose_apply] using hA.apply i j

lemma card_roots_le_of_annihilator (A : Sq α) (hA : A.IsSymm) (p : ℝ[X]) (hp : p ≠ 0)
    (hzero : aeval A p = 0) : A.charpoly.roots.toFinset.card ≤ p.natDegree := by
  have hH := isHermitian_symm hA
  have hD : aeval (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Sq α) p = 0 := by
    rw [hH.spectral_theorem, aeval_algHom_apply] at hzero
    exact (Unitary.conjStarAlgAut ℝ (Sq α) hH.eigenvectorUnitary).injective
      (by rw [map_zero]; exact hzero)
  have hroot : ∀ i, p.eval (hH.eigenvalues i) = 0 := fun i => by
    have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Sq α) =
        diagonalAlgHom ℝ (RCLike.ofReal ∘ hH.eigenvalues) := rfl
    rw [hdiag, aeval_algHom_apply, aeval_pi_apply] at hD
    simpa [diagonal_apply, aeval_def, eval₂_eq_eval_map] using congrFun (congrFun hD i) i
  have hsub : A.charpoly.roots.toFinset ⊆ p.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues] at hr
    simp only [Multiset.mem_map, mem_val, mem_univ, true_and] at hr
    obtain ⟨i, rfl⟩ := hr
    rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    exact hroot i
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))

lemma aeval_symm_eq_zero_of_eval_roots (A : Sq α) (hA : A.IsSymm) (p : ℝ[X])
    (h : ∀ r ∈ A.charpoly.roots.toFinset, p.eval r = 0) : aeval A p = 0 := by
  have hH := isHermitian_symm hA
  have hD : aeval (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Sq α) p = 0 := by
    have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Sq α) =
        diagonalAlgHom ℝ (RCLike.ofReal ∘ hH.eigenvalues) := rfl
    rw [hdiag, aeval_algHom_apply]
    ext i j
    simp only [diagonalAlgHom_apply, diagonal_apply, Matrix.zero_apply]
    split_ifs with hij
    · have hi : hH.eigenvalues i ∈ A.charpoly.roots.toFinset := by
        rw [Multiset.mem_toFinset, hH.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
      simpa [aeval_def, eval₂_eq_eval_map] using h _ hi
    · rfl
  rw [hH.spectral_theorem, aeval_algHom_apply, hD, map_zero]

lemma aeval_symm_eq_of_eval_roots (A : Sq α) (hA : A.IsSymm) (p q : ℝ[X])
    (h : ∀ r ∈ A.charpoly.roots.toFinset, p.eval r = q.eval r) : aeval A p = aeval A q := by
  have hsub := aeval_symm_eq_zero_of_eval_roots A hA (p - q) (fun r hr => by simp [h r hr])
  rwa [map_sub, sub_eq_zero] at hsub

noncomputable def lagrangePoly (S : Finset ℝ) (r : ℝ) : ℝ[X] :=
  ∏ s ∈ S.erase r, C (r - s)⁻¹ * (X - C s)

lemma eval_lagrangePoly_self (S : Finset ℝ) (r : ℝ) : (lagrangePoly S r).eval r = 1 := by
  rw [lagrangePoly, eval_prod]
  exact prod_eq_one (fun s hs => by simp [sub_ne_zero.mpr (ne_of_mem_erase hs).symm])

lemma eval_lagrangePoly_of_ne (S : Finset ℝ) {r t : ℝ} (ht : t ∈ S) (hne : t ≠ r) :
    (lagrangePoly S r).eval t = 0 := by
  rw [lagrangePoly, eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hne, ht⟩) (by simp)

noncomputable def eigProj (A : Sq α) (r : ℝ) : Sq α :=
  aeval A (lagrangePoly A.charpoly.roots.toFinset r)

lemma eigProj_isSymm {A : Sq α} (hA : A.IsSymm) (r : ℝ) : (eigProj A r).IsSymm :=
  isSymm_aeval hA _

lemma eigProj_mul_self {A : Sq α} (hA : A.IsSymm) (r : ℝ) :
    eigProj A r * eigProj A r = eigProj A r := by
  rw [eigProj, ← map_mul]
  refine aeval_symm_eq_of_eval_roots A hA _ _ (fun x hx => ?_)
  rw [eval_mul]
  by_cases hxr : x = r
  · subst hxr; simp [eval_lagrangePoly_self]
  · simp [eval_lagrangePoly_of_ne _ hx hxr]

lemma eigProj_mul_of_ne {A : Sq α} (hA : A.IsSymm) {r s : ℝ} (hrs : r ≠ s) :
    eigProj A r * eigProj A s = 0 := by
  rw [eigProj, eigProj, ← map_mul]
  refine aeval_symm_eq_zero_of_eval_roots A hA _ (fun x hx => ?_)
  rw [eval_mul]
  by_cases hxr : x = r
  · subst hxr; simp [eval_lagrangePoly_of_ne _ hx hrs]
  · simp [eval_lagrangePoly_of_ne _ hx hxr]

lemma sum_eigProj {A : Sq α} (hA : A.IsSymm) :
    ∑ r ∈ A.charpoly.roots.toFinset, eigProj A r = 1 := by
  unfold eigProj
  rw [← map_sum]
  conv_rhs => rw [← map_one (aeval (R := ℝ) A)]
  refine aeval_symm_eq_of_eval_roots A hA _ _ (fun x hx => ?_)
  rw [eval_finsetSum, eval_one, sum_eq_single x]
  · exact eval_lagrangePoly_self _ x
  · intro r _ hrx; exact eval_lagrangePoly_of_ne _ hx (Ne.symm hrx)
  · intro h; exact absurd hx h

lemma sum_smul_eigProj {A : Sq α} (hA : A.IsSymm) :
    ∑ r ∈ A.charpoly.roots.toFinset, r • eigProj A r = A := by
  have h1 : ∑ r ∈ A.charpoly.roots.toFinset, r • eigProj A r =
      aeval A (∑ r ∈ A.charpoly.roots.toFinset, C r * lagrangePoly A.charpoly.roots.toFinset r) := by
    rw [map_sum]
    exact sum_congr rfl (fun r _ => by rw [map_mul, aeval_C, Algebra.smul_def]; rfl)
  rw [h1]
  conv_rhs => rw [← aeval_X (R := ℝ) A]
  refine aeval_symm_eq_of_eval_roots A hA _ _ (fun x hx => ?_)
  rw [eval_finsetSum, eval_X, sum_eq_single x]
  · rw [eval_mul, eval_C, eval_lagrangePoly_self, mul_one]
  · intro r _ hrx; rw [eval_mul, eval_C, eval_lagrangePoly_of_ne _ hx (Ne.symm hrx), mul_zero]
  · intro h; exact absurd hx h

lemma aeval_prod_sub_smul_eigProj {A : Sq α} (hA : A.IsSymm) (f : ℝ → ℝ) :
    let D := ∑ r ∈ A.charpoly.roots.toFinset, f r • eigProj A r
    aeval D (∏ r ∈ A.charpoly.roots.toFinset, (X - C (f r))) = 0 := by
  intro D
  have hD_mul : ∀ r ∈ A.charpoly.roots.toFinset, D * eigProj A r = f r • eigProj A r := fun r hr => by
    rw [sum_mul, sum_eq_single r]
    · rw [smul_mul_assoc, eigProj_mul_self hA]
    · intro s _ hsr; rw [smul_mul_assoc, eigProj_mul_of_ne hA hsr, smul_zero]
    · intro h; exact absurd hr h
  have hcomm : ∀ (T : Finset ℝ) (r : ℝ),
      aeval D (∏ s ∈ T, (X - C (f s))) * eigProj A r =
        eigProj A r * aeval D (∏ s ∈ T, (X - C (f s))) := fun T r => by
    refine aeval_comm ?_ _
    rw [sum_mul, mul_sum]
    refine sum_congr rfl (fun s _ => ?_)
    rw [smul_mul_assoc, mul_smul_comm]
    by_cases hsr : s = r
    · subst hsr; rfl
    · rw [eigProj_mul_of_ne hA hsr, eigProj_mul_of_ne hA (Ne.symm hsr)]
  rw [← mul_one (aeval D _), ← sum_eigProj hA, mul_sum]
  refine sum_eq_zero (fun r hr => ?_)
  rw [← mul_prod_erase _ _ hr, map_mul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, mul_assoc, hcomm, ← mul_assoc,
    sub_mul, hD_mul r hr, smul_mul_assoc, one_mul, sub_self, zero_mul]

omit [Fintype α] in
lemma shift_isSymm {A : Sq α} (hA : A.IsSymm) (c : ℝ) : (A + c • (1 : Sq α)).IsSymm :=
  hA.add (IsSymm.smul isSymm_one c)

lemma shift_mem_S {n : ℕ} {K : SimpleGraph (Fin n)} {A : Mℝ n} (hA : A ∈ S K) (c : ℝ) :
    A + c • (1 : Mℝ n) ∈ S K :=
  ⟨shift_isSymm hA.1 c, fun i j hij => by simp [one_apply_ne hij, hA.2 i j hij]⟩

lemma shift_hasSMP {A : Sq α} (hSMP : HasSMP A) (c : ℝ) : HasSMP (A + c • (1 : Sq α)) := by
  intro X hX hdiag hpat hcomm htr
  refine hSMP X hX hdiag ?_ ?_ ?_
  · intro i j hAij
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · exact hpat i j (by simpa [one_apply_ne hij] using hAij)
  · rw [add_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, mul_one] at hcomm
    exact add_right_cancel hcomm
  · intro k
    have heq : A ^ k = aeval (A + c • (1 : Sq α)) ((Polynomial.X - C c) ^ k) := by
      rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, add_sub_cancel_right]
    rw [heq]; exact trace_aeval_mul_eq_zero htr _

lemma shift_charpoly_roots_toFinset {A : Sq α} (hA : A.IsSymm) (c : ℝ) :
    (A + c • (1 : Sq α)).charpoly.roots.toFinset = A.charpoly.roots.toFinset.image (· + c) := by
  have hH := isHermitian_symm hA
  have hspec : A + c • (1 : Sq α) =
      Unitary.conjStarAlgAut ℝ (Sq α) hH.eigenvectorUnitary
        (diagonal (RCLike.ofReal ∘ fun i => hH.eigenvalues i + c)) := by
    have h1 : (1 : Sq α) =
        Unitary.conjStarAlgAut ℝ (Sq α) hH.eigenvectorUnitary (diagonal (fun _ => (1 : ℝ))) := by
      rw [diagonal_one, map_one]
    conv_lhs => rw [hH.spectral_theorem, h1]
    rw [← map_smul, ← map_add]
    congr 1; ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
    split_ifs <;> ring
  have hcp : (A + c • (1 : Sq α)).charpoly =
      (diagonal (RCLike.ofReal ∘ fun i => hH.eigenvalues i + c) : Sq α).charpoly := by
    rw [hspec]
    change ((hH.eigenvectorUnitary : Sq α) *
      diagonal (RCLike.ofReal ∘ fun i => hH.eigenvalues i + c) *
      star (hH.eigenvectorUnitary : Sq α)).charpoly = _
    rw [charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  have hroots : (A + c • (1 : Sq α)).charpoly.roots =
      Multiset.map (fun i => hH.eigenvalues i + c) univ.val := by
    rw [hcp, charpoly_diagonal]
    have hnd : (∏ i : α, (X - C (hH.eigenvalues i + c))).roots =
        (univ.val.map fun i => hH.eigenvalues i + c) := by
      rw [roots_prod _ _ (prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _))]
      simp only [roots_X_sub_C, Multiset.bind_singleton]
    simpa using hnd
  ext r
  rw [Multiset.mem_toFinset, hroots, mem_image]
  simp only [Multiset.mem_map, mem_val, mem_univ, true_and, Multiset.mem_toFinset,
    hH.roots_charpoly_eq_eigenvalues]
  exact ⟨fun ⟨i, hi⟩ => ⟨hH.eigenvalues i, ⟨i, rfl⟩, hi⟩, by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩⟩

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
lemma reindex_isSymm (e : α ≃ β) {A : Sq α} (hA : A.IsSymm) : (reindex e e A).IsSymm := by
  ext i j; simpa [reindex_apply, submatrix_apply, transpose_apply] using hA.apply (e.symm i) (e.symm j)

omit [DecidableEq α] [DecidableEq β] in
lemma reindex_mul_eq (e : α ≃ β) (A B : Sq α) :
    reindex e e (A * B) = reindex e e A * reindex e e B := by
  ext i j
  simp only [reindex_apply, submatrix_apply, mul_apply]
  exact Fintype.sum_equiv e _ _ (fun k => by simp)

omit [DecidableEq α] [DecidableEq β] in
lemma trace_reindex_eq (e : α ≃ β) (A : Sq α) : (reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, reindex_apply, submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

lemma reindex_hasSMP (e : α ≃ β) {A : Sq α} (hSMP : HasSMP A) : HasSMP (reindex e e A) := by
  intro X hX hdiag hpat hcomm htr
  let X' : Sq α := reindex e.symm e.symm X
  have hX'comm : A * X' = X' * A := by
    have h1 := congrArg (reindex e.symm e.symm) hcomm
    rw [reindex_mul_eq e.symm, reindex_mul_eq e.symm] at h1
    have hA_eq : reindex e.symm e.symm (reindex e e A) = A := by
      ext i j; simp [reindex_apply, submatrix_apply]
    simpa [X', hA_eq] using h1
  have hX'tr : ∀ k : ℕ, (A ^ k * X').trace = 0 := fun k => by
    have hpow : (reindex e e A) ^ k = reindex e e (A ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← reindex_mul_eq]
    have htr' := htr k
    rw [hpow] at htr'
    have hX_eq : reindex e e X' = X := by ext i j; simp [X', reindex_apply, submatrix_apply]
    have hmul : reindex e e (A ^ k) * X = reindex e e (A ^ k * X') := by rw [reindex_mul_eq, hX_eq]
    rwa [hmul, trace_reindex_eq] at htr'
  have h0 : X' = 0 := hSMP X' (reindex_isSymm e.symm hX)
    (fun i => by simpa [X', reindex_apply, submatrix_apply] using hdiag (e i))
    (fun i j h => hpat (e i) (e j) (by simpa [reindex_apply, submatrix_apply] using h))
    hX'comm hX'tr
  ext i j
  simpa [X', reindex_apply, submatrix_apply] using congrFun (congrFun h0 (e.symm i)) (e.symm j)

end S1

/- ============================================================================
   SECTION 2: Flipped-Cycle Matrix `flipCycleMat m` — Eigenvalue Bound & SMP
   ============================================================================ -/

def negShift (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if j.1 + 1 = i.1 then 1 else if i.1 = 0 ∧ j.1 + 1 = m then -1 else 0

lemma negShift_mul_transpose {m : ℕ} (hm : 1 ≤ m) :
    negShift m * (negShift m)ᵀ = 1 := by
  have hm0 : m ≠ 0 := by omega
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : i.1 = 0
  · have hsum : ∑ k : Fin m, negShift m i k * (negShift m)ᵀ k j =
        negShift m i ⟨m - 1, by omega⟩ * negShift m j ⟨m - 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · simp [Matrix.transpose_apply]
      · intro k _ hk
        have hkm : k.1 + 1 ≠ m := by
          intro heq
          apply hk
          apply Fin.ext
          change k.1 = m - 1
          omega
        simp [negShift, hi0, hkm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp [negShift, hi0, Nat.sub_add_cancel hm, hm0]
    · have hj0 : j.1 ≠ 0 := fun h => hij (Fin.ext (by omega))
      have hjm : (m - 1) + 1 ≠ j.1 := by omega
      simp [negShift, hi0, hj0, hjm, hij]
  · have hsum : ∑ k : Fin m, negShift m i k * (negShift m)ᵀ k j =
        negShift m i ⟨i.1 - 1, by omega⟩ * negShift m j ⟨i.1 - 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [Matrix.transpose_apply]
      · intro k _ hk
        have hki : k.1 + 1 ≠ i.1 := by
          intro heq
          apply hk
          apply Fin.ext
          change k.1 = i.1 - 1
          omega
        simp [negShift, hi0, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hi1 : i.1 - 1 + 1 = i.1 := by omega
    by_cases hij : i = j
    · subst hij
      simp [negShift, hi1]
    · have hji : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have him_ne : i.1 ≠ m := by omega
      simp [negShift, hi1, hji, him_ne, hij]

lemma transpose_mul_negShift {m : ℕ} (hm : 1 ≤ m) :
    (negShift m)ᵀ * negShift m = 1 := by
  have hm0 : m ≠ 0 := by omega
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases him : i.1 + 1 = m
  · have hsum : ∑ k : Fin m, (negShift m)ᵀ i k * negShift m k j =
        negShift m ⟨0, by omega⟩ i * negShift m ⟨0, by omega⟩ j := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [Matrix.transpose_apply]
      · intro k _ hk
        have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
        have hki : i.1 + 1 ≠ k.1 := by omega
        simp [Matrix.transpose_apply, negShift, hk0, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp [negShift, him, hm0]
    · have hjm : j.1 + 1 ≠ m := fun h => hij (Fin.ext (by omega))
      simp [negShift, him, hjm, hij]
  · have hsum : ∑ k : Fin m, (negShift m)ᵀ i k * negShift m k j =
        negShift m ⟨i.1 + 1, by omega⟩ i * negShift m ⟨i.1 + 1, by omega⟩ j := by
      rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
      · simp [Matrix.transpose_apply]
      · intro k _ hk
        have hki : i.1 + 1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
        simp [Matrix.transpose_apply, negShift, him, hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp [negShift]
    · have hji : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      simp [negShift, hji, hij]

lemma negShift_pow_apply {m : ℕ} (hm : 1 ≤ m) :
    ∀ d ≤ m, ∀ i j : Fin m,
      (negShift m ^ d) i j =
        if j.1 + d = i.1 then 1 else if i.1 + m = j.1 + d then -1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  intro d
  induction d with
  | zero =>
    intro _ i j
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
      have h2 : i.1 + m ≠ j.1 := by omega
      simp [hij, hji, h2]
  | succ d ih =>
    intro hd i j
    rw [pow_succ', Matrix.mul_apply]
    by_cases hi0 : i.1 = 0
    · have hsum : ∑ k : Fin m, negShift m i k * (negShift m ^ d) k j =
          (-1) * (negShift m ^ d) ⟨m - 1, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · simp [negShift, hi0, Nat.sub_add_cancel hm, hm0]
        · intro k _ hk
          have hkm : k.1 + 1 ≠ m := by
            intro heq
            apply hk
            apply Fin.ext
            change k.1 = m - 1
            omega
          simp [negShift, hi0, hkm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, ih (by omega) ⟨m - 1, by omega⟩ j]
      have hne1 : j.1 + (d + 1) ≠ i.1 := by omega
      have hne2 : m - 1 + m ≠ j.1 + d := by omega
      by_cases hcond : i.1 + m = j.1 + (d + 1)
      · have hcond' : j.1 + d = m - 1 := by omega
        simp [hne1, hcond, hcond']
      · have hcond' : j.1 + d ≠ m - 1 := by omega
        simp [hne1, hne2, hcond, hcond']
    · have hsum : ∑ k : Fin m, negShift m i k * (negShift m ^ d) k j =
          (negShift m ^ d) ⟨i.1 - 1, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · have hi1 : i.1 - 1 + 1 = i.1 := by omega
          simp [negShift, hi1]
        · intro k _ hk
          have hki : k.1 + 1 ≠ i.1 := by
            intro heq
            apply hk
            apply Fin.ext
            change k.1 = i.1 - 1
            omega
          simp [negShift, hi0, hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, ih (by omega) ⟨i.1 - 1, by omega⟩ j]
      have hiff1 : (j.1 + d = i.1 - 1) ↔ (j.1 + (d + 1) = i.1) := by omega
      have hiff2 : (i.1 - 1 + m = j.1 + d) ↔ (i.1 + m = j.1 + (d + 1)) := by omega
      simp [hiff1, hiff2]

lemma negShift_pow_self {m : ℕ} (hm : 1 ≤ m) : negShift m ^ m = -1 := by
  have hm0 : m ≠ 0 := by omega
  ext i j
  rw [negShift_pow_apply hm m le_rfl i j, Matrix.neg_apply, Matrix.one_apply]
  have h1 : j.1 + m ≠ i.1 := by omega
  by_cases hij : i = j
  · subst hij; simp [hm0]
  · have h2 : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, h1, h2]

def flipCycleMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  negShift m + (negShift m)ᵀ

lemma flipCycleMat_isSymm (m : ℕ) : (flipCycleMat m).IsSymm := by
  unfold flipCycleMat Matrix.IsSymm
  rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

lemma flipCycleMat_apply {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    flipCycleMat m i j =
      if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 1
      else if (i.1 = 0 ∧ j.1 + 1 = m) ∨ (j.1 = 0 ∧ i.1 + 1 = m) then -1
      else 0 := by
  have hi := i.2
  have hj := j.2
  unfold flipCycleMat negShift
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

lemma flipCycleMat_ne_zero_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    flipCycleMat m i j ≠ 0 ↔
      j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m := by
  rw [flipCycleMat_apply hm]
  have hi := i.2
  have hj := j.2
  have hmod : ∀ a : Fin m, (a.1 + 1) % m = if a.1 + 1 = m then 0 else a.1 + 1 := by
    intro a
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod i, hmod j]
  split_ifs <;> norm_num <;> omega

noncomputable def chebP : ℕ → ℝ[X]
  | 0 => 2
  | 1 => Polynomial.X
  | d + 2 => Polynomial.X * chebP (d + 1) - chebP d

lemma aeval_flipCycleMat_chebP {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ, aeval (flipCycleMat m) (chebP d) = negShift m ^ d + (negShift m)ᵀ ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 =>
      simp only [chebP, map_ofNat, pow_zero]
      exact one_add_one_eq_two.symm
    | 1 =>
      simp [chebP, flipCycleMat]
    | d + 2 =>
      simp only [chebP, map_sub, map_mul, aeval_X]
      rw [ih (d + 1) (by omega), ih d (by omega)]
      set S := negShift m
      have h1 : S * Sᵀ = 1 := negShift_mul_transpose hm
      have h2 : Sᵀ * S = 1 := transpose_mul_negShift hm
      have h3 : S * Sᵀ ^ (d + 1) = Sᵀ ^ d := by
        rw [pow_succ', ← mul_assoc, h1, one_mul]
      have h4 : Sᵀ * S ^ (d + 1) = S ^ d := by
        rw [pow_succ', ← mul_assoc, h2, one_mul]
      calc (S + Sᵀ) * (S ^ (d + 1) + Sᵀ ^ (d + 1)) - (S ^ d + Sᵀ ^ d)
          = (S * S ^ (d + 1) + S * Sᵀ ^ (d + 1) + (Sᵀ * S ^ (d + 1) + Sᵀ * Sᵀ ^ (d + 1))) -
              (S ^ d + Sᵀ ^ d) := by rw [add_mul, mul_add, mul_add]
        _ = (S ^ (d + 2) + Sᵀ ^ d + (S ^ d + Sᵀ ^ (d + 2))) - (S ^ d + Sᵀ ^ d) := by
            rw [← pow_succ', ← pow_succ', h3, h4]
        _ = S ^ (d + 2) + Sᵀ ^ (d + 2) := by abel

lemma chebP_monic_and_deg : ∀ d : ℕ, (1 ≤ d → (chebP d).Monic) ∧ (chebP d).natDegree = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 =>
      refine ⟨fun h => by omega, ?_⟩
      simp [chebP]
    | 1 =>
      refine ⟨fun _ => Polynomial.monic_X, ?_⟩
      simp [chebP]
    | d + 2 =>
      have ⟨hm1, hd1⟩ := ih (d + 1) (by omega)
      have ⟨_, hd0⟩ := ih d (by omega)
      have hmon1 : (chebP (d + 1)).Monic := hm1 (by omega)
      have hmonX : (Polynomial.X * chebP (d + 1)).Monic := Polynomial.monic_X.mul hmon1
      have hdegX : (Polynomial.X * chebP (d + 1)).natDegree = d + 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hmon1.ne_zero,
          Polynomial.natDegree_X, hd1]
        omega
      have hlt : (chebP d).degree < (Polynomial.X * chebP (d + 1)).degree := by
        by_cases h0 : chebP d = 0
        · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hmonX.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmonX.ne_zero,
            hd0, hdegX]
          exact_mod_cast (by omega : d < d + 2)
      refine ⟨fun _ => hmonX.sub_of_left hlt, ?_⟩
      change (Polynomial.X * chebP (d + 1) - chebP d).natDegree = d + 2
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hd0, hdegX]; omega), hdegX]

lemma flipCycleMat_card_roots_le {m : ℕ} (hm : 3 ≤ m) :
    (flipCycleMat m).charpoly.roots.toFinset.card ≤ m - m / 2 := by
  have hm1 : 1 ≤ m := by omega
  set S := negShift m
  have hS_mul : S * Sᵀ = 1 := negShift_mul_transpose hm1
  have hS_mul' : Sᵀ * S = 1 := transpose_mul_negShift hm1
  have hSm : S ^ m = -1 := negShift_pow_self hm1
  have hcancel : ∀ b : ℕ, S ^ b * Sᵀ ^ b = 1 := by
    intro b
    induction b with
    | zero => simp
    | succ b ihb =>
      calc S ^ (b + 1) * Sᵀ ^ (b + 1)
          = S ^ b * (S * Sᵀ) * Sᵀ ^ b := by rw [pow_succ, pow_succ']; simp [mul_assoc]
        _ = S ^ b * Sᵀ ^ b := by rw [hS_mul, mul_one]
        _ = 1 := ihb
  have hpow_neg : ∀ a b : ℕ, a + b = m → S ^ a = -(Sᵀ ^ b) := by
    intro a b hab
    have h1 : S ^ a * S ^ b = -1 := by rw [← pow_add, hab, hSm]
    calc S ^ a = S ^ a * (S ^ b * Sᵀ ^ b) := by rw [hcancel b, mul_one]
      _ = (S ^ a * S ^ b) * Sᵀ ^ b := by rw [mul_assoc]
      _ = -(Sᵀ ^ b) := by rw [h1, neg_mul, one_mul]
  by_cases heven : m % 2 = 0
  · set r := m / 2
    have hr1 : 1 ≤ r := by omega
    have h2r : r + r = m := by omega
    have hzero : aeval (flipCycleMat m) (chebP r) = 0 := by
      rw [aeval_flipCycleMat_chebP hm1 r, hpow_neg r r h2r, neg_add_cancel]
    have hmon := (chebP_monic_and_deg r).1 hr1
    have hdeg := (chebP_monic_and_deg r).2
    have hle := card_roots_le_of_annihilator (flipCycleMat m) (flipCycleMat_isSymm m)
      (chebP r) hmon.ne_zero hzero
    omega
  · set r := m / 2
    have hr1 : 1 ≤ r := by omega
    have h2r : (r + 1) + r = m := by omega
    have h1 : S ^ (r + 1) = -(Sᵀ ^ r) := hpow_neg (r + 1) r h2r
    have h2 : Sᵀ ^ (r + 1) = -(S ^ r) := by
      have := congrArg Matrix.transpose h1
      simpa [Matrix.transpose_pow] using this
    have hzero : aeval (flipCycleMat m) (chebP (r + 1) + chebP r) = 0 := by
      rw [map_add, aeval_flipCycleMat_chebP hm1 (r + 1), aeval_flipCycleMat_chebP hm1 r, h1, h2]
      abel
    have hmon1 := (chebP_monic_and_deg (r + 1)).1 (by omega)
    have hdeg1 := (chebP_monic_and_deg (r + 1)).2
    have hdeg0 := (chebP_monic_and_deg r).2
    have hlt : (chebP r).degree < (chebP (r + 1)).degree := by
      rw [Polynomial.degree_eq_natDegree ((chebP_monic_and_deg r).1 hr1).ne_zero,
        Polynomial.degree_eq_natDegree hmon1.ne_zero, hdeg0, hdeg1]
      exact_mod_cast (by omega : r < r + 1)
    have hmon : (chebP (r + 1) + chebP r).Monic := hmon1.add_of_left hlt
    have hdeg : (chebP (r + 1) + chebP r).natDegree = r + 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdeg0, hdeg1]; omega), hdeg1]
    have hle := card_roots_le_of_annihilator (flipCycleMat m) (flipCycleMat_isSymm m)
      (chebP (r + 1) + chebP r) hmon.ne_zero hzero
    omega

lemma flipCycleMat_hasSMP {m : ℕ} (hm : 3 ≤ m) : HasSMP (flipCycleMat m) := by
  intro X hX hdiag hpat hcomm htr
  have hm0 : (0 : ℤ) < (m : ℤ) := by omega
  have hm1 : 1 ≤ m := by omega
  let idx : ℤ → Fin m := fun i =>
    ⟨(i % (m : ℤ)).toNat, by
      have h1 : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
      have h2 : i % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos i hm0
      omega⟩
  let sgn : ℤ → ℝ := fun i => (-1 : ℝ) ^ (i / (m : ℤ))
  let extX : ℤ → ℤ → ℝ := fun i j => sgn i * sgn j * X (idx i) (idx j)
  have hsgn_add : ∀ i : ℤ, sgn (i + (m : ℤ)) = -sgn i := by
    intro i
    change (-1 : ℝ) ^ ((i + (m : ℤ)) / (m : ℤ)) = -((-1 : ℝ) ^ (i / (m : ℤ)))
    rw [Int.add_ediv_of_dvd_right (dvd_refl (m : ℤ)), Int.ediv_self (by omega : (m : ℤ) ≠ 0),
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  have hidx_add : ∀ i : ℤ, idx (i + (m : ℤ)) = idx i := by
    intro i; apply Fin.ext; simp [idx, Int.add_emod_right]
  have hext_add_left : ∀ i j : ℤ, extX (i + (m : ℤ)) j = -extX i j := by
    intro i j
    simp only [extX, hsgn_add, hidx_add]
    ring
  have hext_add_right : ∀ i j : ℤ, extX i (j + (m : ℤ)) = -extX i j := by
    intro i j
    simp only [extX, hsgn_add, hidx_add]
    ring
  have hext_sub_left : ∀ i j : ℤ, extX (i - (m : ℤ)) j = -extX i j := by
    intro i j
    have h := hext_add_left (i - (m : ℤ)) j
    rw [sub_add_cancel] at h
    linarith
  have hext_sub_right : ∀ i j : ℤ, extX i (j - (m : ℤ)) = -extX i j := by
    intro i j
    have h := hext_add_right i (j - (m : ℤ))
    rw [sub_add_cancel] at h
    linarith
  have hext_symm : ∀ i j : ℤ, extX i j = extX j i := by
    intro i j
    simp only [extX]
    rw [hX.apply (idx j) (idx i)]
    ring
  have hext_fin : ∀ i j : Fin m, extX (i.1 : ℤ) (j.1 : ℤ) = X i j := by
    intro i j
    have hi_div : (i.1 : ℤ) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.2)
    have hj_div : (j.1 : ℤ) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.2)
    have hi_mod : idx (i.1 : ℤ) = i := Fin.ext (by
      simp only [idx]
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)]
      simp)
    have hj_mod : idx (j.1 : ℤ) = j := Fin.ext (by
      simp only [idx]
      rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)]
      simp)
    simp [extX, sgn, hi_div, hj_div, hi_mod, hj_mod]
  have hAX_fin : ∀ i j : Fin m,
      (flipCycleMat m * X) i j = extX ((i.1 : ℤ) - 1) (j.1 : ℤ) + extX ((i.1 : ℤ) + 1) (j.1 : ℤ) := by
    intro i j
    rw [Matrix.mul_apply]
    let pPrev : Fin m := ⟨if i.1 = 0 then m - 1 else i.1 - 1, by split_ifs <;> omega⟩
    let pNext : Fin m := ⟨if i.1 + 1 = m then 0 else i.1 + 1, by split_ifs <;> omega⟩
    have hpne : pPrev ≠ pNext := by
      intro h
      have := congrArg Fin.val h
      dsimp only [pPrev, pNext] at this
      split_ifs at this <;> omega
    have hsum : ∑ k : Fin m, flipCycleMat m i k * X k j =
        flipCycleMat m i pPrev * X pPrev j + flipCycleMat m i pNext * X pNext j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pPrev),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ pNext⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase pPrev).erase pNext, flipCycleMat m i k * X k j = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        have hk1 : k ≠ pPrev := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        have hk2 : k ≠ pNext := Finset.ne_of_mem_erase hk
        have hzero : flipCycleMat m i k = 0 := by
          rw [flipCycleMat_apply hm]
          split_ifs with h1 h2
          · exfalso
            rcases h1 with h1a | h1b
            · apply hk1; apply Fin.ext; dsimp only [pPrev]; split_ifs; all_goals omega
            · apply hk2; apply Fin.ext; dsimp only [pNext]; split_ifs; all_goals omega
          · exfalso
            rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · apply hk1; apply Fin.ext; dsimp only [pPrev]; split_ifs; all_goals omega
            · apply hk2; apply Fin.ext; dsimp only [pNext]; split_ifs; all_goals omega
          · rfl
        rw [hzero, zero_mul]
      rw [hrest, add_zero]
    rw [hsum]
    have h1 : flipCycleMat m i pPrev * X pPrev j = extX ((i.1 : ℤ) - 1) (j.1 : ℤ) := by
      have hi := i.2
      by_cases hi0 : i.1 = 0
      · have hpv : pPrev.1 = m - 1 := by simp [pPrev, hi0]
        have hA : flipCycleMat m i pPrev = -1 := by
          rw [flipCycleMat_apply hm, hpv]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [hA, neg_one_mul, ← hext_fin pPrev j]
        have heq : (pPrev.1 : ℤ) = ((i.1 : ℤ) - 1) + (m : ℤ) := by omega
        rw [heq, hext_add_left, neg_neg]
      · have hpv : pPrev.1 = i.1 - 1 := by simp [pPrev, hi0]
        have hA : flipCycleMat m i pPrev = 1 := by
          rw [flipCycleMat_apply hm, hpv]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [hA, one_mul, ← hext_fin pPrev j]
        have heq : (pPrev.1 : ℤ) = (i.1 : ℤ) - 1 := by omega
        rw [heq]
    have h2 : flipCycleMat m i pNext * X pNext j = extX ((i.1 : ℤ) + 1) (j.1 : ℤ) := by
      have hi := i.2
      by_cases him : i.1 + 1 = m
      · have hnv : pNext.1 = 0 := by simp [pNext, him]
        have hA : flipCycleMat m i pNext = -1 := by
          have hc1 : ¬ (0 + 1 = i.1 ∨ i.1 + 1 = 0) := by omega
          have hc2 : (i.1 = 0 ∧ 0 + 1 = m) ∨ (0 = 0 ∧ i.1 + 1 = m) := Or.inr ⟨rfl, him⟩
          rw [flipCycleMat_apply hm, hnv, if_neg hc1, if_pos hc2]
        rw [hA, neg_one_mul, ← hext_fin pNext j]
        have heq : (pNext.1 : ℤ) = ((i.1 : ℤ) + 1) - (m : ℤ) := by omega
        rw [heq, hext_sub_left, neg_neg]
      · have hnv : pNext.1 = i.1 + 1 := by simp [pNext, him]
        have hA : flipCycleMat m i pNext = 1 := by
          rw [flipCycleMat_apply hm, hnv]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [hA, one_mul, ← hext_fin pNext j]
        have heq : (pNext.1 : ℤ) = (i.1 : ℤ) + 1 := by omega
        rw [heq]
    rw [h1, h2]
  have hwave_fin : ∀ i j : Fin m,
      extX ((i.1 : ℤ) - 1) (j.1 : ℤ) + extX ((i.1 : ℤ) + 1) (j.1 : ℤ) =
        extX (i.1 : ℤ) ((j.1 : ℤ) - 1) + extX (i.1 : ℤ) ((j.1 : ℤ) + 1) := by
    intro i j
    have h1 := hAX_fin i j
    have h2 := hAX_fin j i
    have hcomm_ij := congrFun (congrFun hcomm i) j
    have hXA : (X * flipCycleMat m) i j = (flipCycleMat m * X) j i := by
      have ht : (flipCycleMat m * X)ᵀ = X * flipCycleMat m := by
        rw [Matrix.transpose_mul, hX.eq, (flipCycleMat_isSymm m).eq]
      rw [← ht]; rfl
    rw [hXA] at hcomm_ij
    rw [← h1, hcomm_ij, h2, hext_symm ((j.1 : ℤ) - 1) (i.1 : ℤ),
      hext_symm ((j.1 : ℤ) + 1) (i.1 : ℤ)]
  have hwave : ∀ i j : ℤ, extX (i - 1) j + extX (i + 1) j = extX i (j - 1) + extX i (j + 1) := by
    intro i j
    have hshift : ∀ a b : ℤ,
        extX a b = sgn a * sgn b * extX ((idx a).1 : ℤ) ((idx b).1 : ℤ) := by
      intro a b
      rw [hext_fin]
    have hsgn_shift : ∀ a b k : ℤ,
        extX (a + k * (m : ℤ)) b = (-1 : ℝ) ^ k * extX a b := by
      intro a b k
      induction k using Int.induction_on with
      | zero => simp
      | succ n ihn =>
        have : a + ((n : ℤ) + 1) * (m : ℤ) = (a + (n : ℤ) * (m : ℤ)) + (m : ℤ) := by ring
        rw [this, hext_add_left, ihn, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        ring
      | pred n ihn =>
        have : a + (-(n : ℤ) - 1) * (m : ℤ) = (a + (-(n : ℤ)) * (m : ℤ)) - (m : ℤ) := by ring
        rw [this, hext_sub_left, ihn, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        ring
    have hsgn_shift_r : ∀ a b k : ℤ,
        extX a (b + k * (m : ℤ)) = (-1 : ℝ) ^ k * extX a b := by
      intro a b k
      rw [hext_symm, hsgn_shift, hext_symm]
    have hi_eq : i = ((idx i).1 : ℤ) + (i / (m : ℤ)) * (m : ℤ) := by
      have h1 : (i % (m : ℤ)) + (m : ℤ) * (i / (m : ℤ)) = i := Int.emod_add_mul_ediv i (m : ℤ)
      have h2 : 0 ≤ i % (m : ℤ) := Int.emod_nonneg i (by omega)
      have h3 : ((idx i).1 : ℤ) = i % (m : ℤ) := by
        simp only [idx]; exact Int.toNat_of_nonneg h2
      linarith
    have hj_eq : j = ((idx j).1 : ℤ) + (j / (m : ℤ)) * (m : ℤ) := by
      have h1 : (j % (m : ℤ)) + (m : ℤ) * (j / (m : ℤ)) = j := Int.emod_add_mul_ediv j (m : ℤ)
      have h2 : 0 ≤ j % (m : ℤ) := Int.emod_nonneg j (by omega)
      have h3 : ((idx j).1 : ℤ) = j % (m : ℤ) := by
        simp only [idx]; exact Int.toNat_of_nonneg h2
      linarith
    set q1 := i / (m : ℤ)
    set q2 := j / (m : ℤ)
    have hrew1 : i - 1 = (((idx i).1 : ℤ) - 1) + q1 * (m : ℤ) := by linarith
    have hrew2 : i + 1 = (((idx i).1 : ℤ) + 1) + q1 * (m : ℤ) := by linarith
    have hrew3 : j - 1 = (((idx j).1 : ℤ) - 1) + q2 * (m : ℤ) := by linarith
    have hrew4 : j + 1 = (((idx j).1 : ℤ) + 1) + q2 * (m : ℤ) := by linarith
    calc extX (i - 1) j + extX (i + 1) j
        = (-1 : ℝ) ^ q1 * (-1 : ℝ) ^ q2 *
            (extX (((idx i).1 : ℤ) - 1) ((idx j).1 : ℤ) +
             extX (((idx i).1 : ℤ) + 1) ((idx j).1 : ℤ)) := by
          conv_lhs => rw [hrew1, hrew2, hj_eq]
          rw [hsgn_shift, hsgn_shift_r, hsgn_shift, hsgn_shift_r]; ring
      _ = (-1 : ℝ) ^ q1 * (-1 : ℝ) ^ q2 *
            (extX ((idx i).1 : ℤ) (((idx j).1 : ℤ) - 1) +
             extX ((idx i).1 : ℤ) (((idx j).1 : ℤ) + 1)) := by rw [hwave_fin]
      _ = extX i (j - 1) + extX i (j + 1) := by
          conv_rhs => rw [hi_eq, hrew3, hrew4]
          rw [hsgn_shift, hsgn_shift_r, hsgn_shift, hsgn_shift_r]; ring
  have hdiag_const : ∀ d : ℕ, ∀ i : ℤ, extX i (i + (d : ℤ)) = extX 0 (d : ℤ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      match d with
      | 0 =>
        intro i
        have h0 : ∀ a : ℤ, extX a a = 0 := fun a => by simp [extX, hdiag]
        simpa using (h0 i).trans (h0 0).symm
      | 1 =>
        intro i
        have h1 : ∀ a : ℤ, extX a (a + 1) = 0 := by
          intro a
          have hA : flipCycleMat m (idx a) (idx (a + 1)) ≠ 0 := by
            rw [flipCycleMat_ne_zero_iff hm]
            left
            have h2 : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a (by omega)
            have h3 : 0 ≤ (a + 1) % (m : ℤ) := Int.emod_nonneg (a + 1) (by omega)
            have h4 : ((a % (m : ℤ)) + 1) % (m : ℤ) = (a + 1) % (m : ℤ) := by
              rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
            dsimp only [idx]
            have hcast : (((a + 1) % (m : ℤ)).toNat : ℤ) = ((((a % (m : ℤ)).toNat + 1) % m : ℕ) : ℤ) := by
              rw [Int.toNat_of_nonneg h3, Int.natCast_emod, Nat.cast_add, Nat.cast_one,
                Int.toNat_of_nonneg h2, h4]
            exact Int.ofNat.inj hcast
          simp [extX, hpat _ _ hA]
        simpa using (h1 i).trans (h1 0).symm
      | d + 2 =>
        have hstep : ∀ a : ℤ, extX a (a + ((d + 2 : ℕ) : ℤ)) = extX (a - 1) ((a - 1) + ((d + 2 : ℕ) : ℤ)) := by
          intro a
          have hw := hwave a (a + ((d + 1 : ℕ) : ℤ))
          have hih1 : extX (a + 1) (a + ((d + 1 : ℕ) : ℤ)) = extX 0 (d : ℤ) := by
            have h := ih d (by omega) (a + 1)
            have he : (a + 1) + (d : ℤ) = a + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
            rwa [he] at h
          have hih2 : extX a (a + ((d + 1 : ℕ) : ℤ) - 1) = extX 0 (d : ℤ) := by
            have h := ih d (by omega) a
            have he : a + (d : ℤ) = a + ((d + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
            rwa [he] at h
          have he3 : (a - 1) + ((d + 2 : ℕ) : ℤ) = a + ((d + 1 : ℕ) : ℤ) := by push_cast; ring
          have he4 : a + ((d + 1 : ℕ) : ℤ) + 1 = a + ((d + 2 : ℕ) : ℤ) := by push_cast; ring
          rw [he3]
          rw [he4] at hw
          linarith
        intro i
        induction i using Int.induction_on with
        | zero => simp
        | succ n ihn =>
          have := hstep ((n : ℤ) + 1)
          rw [add_sub_cancel_right] at this
          rw [this, ihn]
        | pred n ihn =>
          have := hstep (-(n : ℤ))
          rw [← this, ihn]
  let r : ℕ := (m - 1) / 2
  let P : ℝ[X] := ∑ d ∈ Finset.Icc 1 r, Polynomial.C (extX 0 (d : ℤ)) * chebP d
  have hX_eq : X = aeval (flipCycleMat m) P := by
    have hP_eval : aeval (flipCycleMat m) P =
        ∑ d ∈ Finset.Icc 1 r, extX 0 (d : ℤ) • (negShift m ^ d + (negShift m)ᵀ ^ d) := by
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [map_mul, aeval_C, Algebra.smul_def, aeval_flipCycleMat_chebP hm1 d]
    rw [hP_eval]
    have hentry : ∀ i j : Fin m, i.1 ≤ j.1 →
        X i j = (∑ d ∈ Finset.Icc 1 r, extX 0 (d : ℤ) • (negShift m ^ d + (negShift m)ᵀ ^ d)) i j := by
      intro i j hij
      have hi_lt : i.1 < m := i.2
      have hj_lt : j.1 < m := j.2
      have hr_def : r = (m - 1) / 2 := rfl
      rw [Matrix.sum_apply]
      set k := j.1 - i.1 with hk_def
      have hk_lt : k < m := by omega
      have hterm : ∀ d ∈ Finset.Icc 1 r,
          (extX 0 (d : ℤ) • (negShift m ^ d + (negShift m)ᵀ ^ d)) i j =
            if d = k then extX 0 (d : ℤ) else if d = m - k then -extX 0 (d : ℤ) else 0 := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdr : d ≤ r := (Finset.mem_Icc.mp hd).2
        have hdm : d ≤ m := by omega
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        rw [← Matrix.transpose_pow, Matrix.transpose_apply,
          negShift_pow_apply hm1 d hdm i j, negShift_pow_apply hm1 d hdm j i]
        have hc1 : ¬ (j.1 + d = i.1) := by omega
        have hc2 : (i.1 + m = j.1 + d) ↔ d = m - k := by omega
        have hc3 : (i.1 + d = j.1) ↔ d = k := by omega
        have hc4 : ¬ (j.1 + m = i.1 + d) := by omega
        rw [if_neg hc1, if_neg hc4]
        simp only [hc2, hc3]
        by_cases hdk : d = k
        · subst hdk
          have hne : k ≠ m - k := by omega
          simp [hne]
        · by_cases hdmk : d = m - k
          · subst hdmk
            simp [hdk]
          · simp [hdk, hdmk]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk0 : k = 0
      · have hij_eq : i = j := Fin.ext (by omega)
        subst hij_eq
        rw [hdiag i]
        symm
        refine Finset.sum_eq_zero (fun d hd => ?_)
        have hd1 := (Finset.mem_Icc.mp hd).1
        have hdr := (Finset.mem_Icc.mp hd).2
        split_ifs <;> first | rfl | (exfalso; omega)
      · by_cases hkr : k ≤ r
        · rw [Finset.sum_eq_single k]
          · simp only [↓reduceIte]
            rw [← hext_fin i j, ← hdiag_const k (i.1 : ℤ)]
            have heq : (i.1 : ℤ) + (k : ℤ) = (j.1 : ℤ) := by omega
            rw [heq]
          · intro d hd hdk
            have hdr := (Finset.mem_Icc.mp hd).2
            split_ifs <;> first | rfl | (exfalso; omega)
          · intro hnk
            exact absurd (Finset.mem_Icc.mpr ⟨by omega, hkr⟩) hnk
        · by_cases hmid : 2 * k = m
          · have hsum0 : ∑ d ∈ Finset.Icc 1 r,
                (if d = k then extX 0 (d : ℤ) else if d = m - k then -extX 0 (d : ℤ) else 0) = 0 := by
              refine Finset.sum_eq_zero (fun d hd => ?_)
              have hdr := (Finset.mem_Icc.mp hd).2
              split_ifs <;> first | rfl | (exfalso; omega)
            rw [hsum0, ← hext_fin i j]
            have heq : (j.1 : ℤ) = (i.1 : ℤ) + (k : ℤ) := by omega
            rw [heq, hdiag_const k (i.1 : ℤ)]
            have hanti : extX 0 (k : ℤ) = -extX 0 (k : ℤ) := by
              calc extX 0 (k : ℤ) = extX (k : ℤ) 0 := hext_symm _ _
                _ = -extX (k : ℤ) (0 + (m : ℤ)) := by rw [hext_add_right, neg_neg]
                _ = -extX (k : ℤ) ((k : ℤ) + (k : ℤ)) := by
                    have : (0 : ℤ) + (m : ℤ) = (k : ℤ) + (k : ℤ) := by omega
                    rw [this]
                _ = -extX 0 (k : ℤ) := by rw [hdiag_const k (k : ℤ)]
            linarith
          · have hmk_mem : m - k ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [Finset.sum_eq_single (m - k)]
            · have hne : m - k ≠ k := by omega
              simp only [hne, ↓reduceIte]
              rw [← hext_fin i j]
              have heq1 : (j.1 : ℤ) = (i.1 : ℤ) + (k : ℤ) := by omega
              rw [heq1, hdiag_const k (i.1 : ℤ)]
              calc extX 0 (k : ℤ) = extX (k : ℤ) 0 := hext_symm _ _
                _ = -extX (k : ℤ) (0 + (m : ℤ)) := by rw [hext_add_right, neg_neg]
                _ = -extX (k : ℤ) ((k : ℤ) + ((m - k : ℕ) : ℤ)) := by
                    have : (0 : ℤ) + (m : ℤ) = (k : ℤ) + ((m - k : ℕ) : ℤ) := by omega
                    rw [this]
                _ = -extX 0 ((m - k : ℕ) : ℤ) := by rw [hdiag_const (m - k) (k : ℤ)]
            · intro d hd hdmk
              have hdr := (Finset.mem_Icc.mp hd).2
              split_ifs <;> first | rfl | (exfalso; omega)
            · intro h; exact absurd hmk_mem h
    ext i j
    by_cases hij : i.1 ≤ j.1
    · exact hentry i j hij
    · have hYsym : (∑ d ∈ Finset.Icc 1 r, extX 0 (d : ℤ) • (negShift m ^ d + (negShift m)ᵀ ^ d)).IsSymm := by
        rw [← hP_eval]
        exact isSymm_aeval (flipCycleMat_isSymm m) P
      rw [hX.apply j i, hYsym.apply j i]
      exact hentry j i (by omega)
  have htrXX : (X * X).trace = 0 := by
    have h1 : (aeval (flipCycleMat m) P * X).trace = 0 := trace_aeval_mul_eq_zero htr P
    rwa [← hX_eq] at h1
  exact trace_mul_self_eq_zero_of_symm hX htrXX

/- ============================================================================
   SECTION 3: Disjoint-Spectrum Block Direct Sum & Subgraph Packing Assembly
   ============================================================================ -/

lemma hasSMP_fromBlocks_zero {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Sq α} {D : Sq β} (hAsym : A.IsSymm) (hDsym : D.IsSymm)
    (hdisj : Disjoint A.charpoly.roots.toFinset D.charpoly.roots.toFinset)
    (hAsmp : HasSMP A) (hDsmp : HasSMP D) : HasSMP (fromBlocks A 0 0 D) := by
  set M := fromBlocks A 0 0 D
  have hspec : M.charpoly.roots.toFinset = A.charpoly.roots.toFinset ∪ D.charpoly.roots.toFinset := by
    rw [charpoly_fromBlocks_zero₁₂,
      roots_mul (mul_ne_zero A.charpoly_monic.ne_zero D.charpoly_monic.ne_zero), Multiset.toFinset_add]
  let pA : ℝ[X] := ∑ r ∈ A.charpoly.roots.toFinset, lagrangePoly M.charpoly.roots.toFinset r
  let pD : ℝ[X] := ∑ r ∈ D.charpoly.roots.toFinset, lagrangePoly M.charpoly.roots.toFinset r
  have hpA_A : ∀ r ∈ A.charpoly.roots.toFinset, pA.eval r = 1 := fun r hr => by
    rw [eval_finsetSum, sum_eq_single r]
    · exact eval_lagrangePoly_self _ r
    · intro s _ hsr; exact eval_lagrangePoly_of_ne _ (hspec ▸ mem_union_left _ hr) (Ne.symm hsr)
    · intro h; exact absurd hr h
  have hpA_D : ∀ r ∈ D.charpoly.roots.toFinset, pA.eval r = 0 := fun r hr => by
    rw [eval_finsetSum]
    exact sum_eq_zero (fun s hs => eval_lagrangePoly_of_ne _ (hspec ▸ mem_union_right _ hr)
      (fun h => disjoint_left.mp hdisj (h ▸ hs) hr))
  have hpD_A : ∀ r ∈ A.charpoly.roots.toFinset, pD.eval r = 0 := fun r hr => by
    rw [eval_finsetSum]
    exact sum_eq_zero (fun s hs => eval_lagrangePoly_of_ne _ (hspec ▸ mem_union_left _ hr)
      (fun h => disjoint_left.mp hdisj hr (h ▸ hs)))
  have hpD_D : ∀ r ∈ D.charpoly.roots.toFinset, pD.eval r = 1 := fun r hr => by
    rw [eval_finsetSum, sum_eq_single r]
    · exact eval_lagrangePoly_self _ r
    · intro s _ hsr; exact eval_lagrangePoly_of_ne _ (hspec ▸ mem_union_right _ hr) (Ne.symm hsr)
    · intro h; exact absurd hr h
  have hMpow : ∀ k : ℕ, M ^ k = fromBlocks (A ^ k) 0 0 (D ^ k) := fun k => by
    induction k with
    | zero => simp [fromBlocks_one]
    | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; simp [M, fromBlocks_multiply]
  have haeval_fb : ∀ p : ℝ[X], aeval M p = fromBlocks (aeval A p) 0 0 (aeval D p) := fun p => by
    refine Polynomial.induction_on' p
      (fun _ _ h₁ h₂ => by rw [map_add, map_add, map_add, h₁, h₂, fromBlocks_add, add_zero, add_zero])
      (fun k c => by
        rw [aeval_monomial, aeval_monomial, aeval_monomial,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, hMpow k,
          fromBlocks_smul, smul_zero, smul_zero])
  have hEA : aeval M pA = fromBlocks 1 0 0 0 := by
    rw [haeval_fb pA, aeval_symm_eq_zero_of_eval_roots D hDsym pA hpA_D]
    congr 1; conv_rhs => rw [← map_one (aeval (R := ℝ) A)]
    exact aeval_symm_eq_of_eval_roots A hAsym pA 1 (fun r hr => by simp [hpA_A r hr])
  have hED : aeval M pD = fromBlocks 0 0 0 1 := by
    rw [haeval_fb pD, aeval_symm_eq_zero_of_eval_roots A hAsym pD hpD_A]
    congr 1; conv_rhs => rw [← map_one (aeval (R := ℝ) D)]
    exact aeval_symm_eq_of_eval_roots D hDsym pD 1 (fun r hr => by simp [hpD_D r hr])
  intro X hX hdiag hpat hcomm htr
  have hEA_comm : fromBlocks (1 : Sq α) 0 0 (0 : Sq β) * X =
      X * fromBlocks (1 : Sq α) 0 0 (0 : Sq β) := by
    rw [← hEA]; exact aeval_comm hcomm pA
  have hX12 : ∀ (i : α) (j : β), X (Sum.inl i) (Sum.inr j) = 0 := fun i j => by
    have h := congrFun (congrFun hEA_comm (Sum.inl i)) (Sum.inr j)
    rw [← fromBlocks_toBlocks X] at h
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, fromBlocks_apply₁₂] at h
    exact h
  let X₁ : Sq α := X.toBlocks₁₁
  let X₂ : Sq β := X.toBlocks₂₂
  have hX_blocks : X = fromBlocks X₁ 0 0 X₂ := by
    ext (i | i) (j | j)
    · rfl
    · simpa using hX12 i j
    · rw [hX.apply (Sum.inl j) (Sum.inr i)]; simpa using hX12 j i
    · rfl
  have htr_blk : ∀ (P : Sq α) (Q : Sq β), (fromBlocks P 0 0 Q).trace = P.trace + Q.trace :=
    fun _ _ => by simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hX₁0 : X₁ = 0 := by
    refine hAsmp X₁ (by ext i j; exact hX.apply (Sum.inl i) (Sum.inl j))
      (fun i => hdiag (Sum.inl i)) (fun i j h => hpat (Sum.inl i) (Sum.inl j) (by simpa [M] using h))
      (by ext i j; have h := congrFun (congrFun hcomm (Sum.inl i)) (Sum.inl j); rw [hX_blocks] at h; simpa [M, fromBlocks_multiply] using h)
      (fun k => ?_)
    have htrp := trace_aeval_mul_eq_zero htr ((Polynomial.X : ℝ[X]) ^ k * pA)
    rw [map_mul, map_pow, aeval_X, hEA, hX_blocks, hMpow k] at htrp
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero] at htrp
    rwa [htr_blk, trace_zero, add_zero] at htrp
  have hX₂0 : X₂ = 0 := by
    refine hDsmp X₂ (by ext i j; exact hX.apply (Sum.inr i) (Sum.inr j))
      (fun i => hdiag (Sum.inr i)) (fun i j h => hpat (Sum.inr i) (Sum.inr j) (by simpa [M] using h))
      (by ext i j; have h := congrFun (congrFun hcomm (Sum.inr i)) (Sum.inr j); rw [hX_blocks] at h; simpa [M, fromBlocks_multiply] using h)
      (fun k => ?_)
    have htrp := trace_aeval_mul_eq_zero htr ((Polynomial.X : ℝ[X]) ^ k * pD)
    rw [map_mul, map_pow, aeval_X, hED, hX_blocks, hMpow k] at htrp
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at htrp
    rwa [htr_blk, trace_zero, zero_add] at htrp
  rw [hX_blocks, hX₁0, hX₂0]; ext (i | i) (j | j) <;> rfl

lemma exists_shift_disjoint {α : Type} [Fintype α] [DecidableEq α]
    (A : Sq α) (hA : A.IsSymm) (S₀ : Finset ℝ) :
    ∃ c : ℝ, Disjoint (A + c • (1 : Sq α)).charpoly.roots.toFinset S₀ := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (S₀.biUnion fun s => A.charpoly.roots.toFinset.image fun r => s - r)
  refine ⟨c, ?_⟩
  rw [shift_charpoly_roots_toFinset hA c, Finset.disjoint_left]
  intro x hx hxS₀
  rcases mem_image.mp hx with ⟨r, hr, rfl⟩
  exact hc (mem_biUnion.mpr ⟨r + c, hxS₀, mem_image.mpr ⟨r, hr, by ring⟩⟩)

lemma exists_block_diag_hasSMP {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (Finset (Fin n) × ℕ)) (hdisj : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hL : ∀ p ∈ L, ∃ (m : ℕ) (f : Fin m ↪ Fin n) (K : SimpleGraph (Fin m)) (A : Mℝ m),
        univ.map f = p.1 ∧ p.2 + A.charpoly.roots.toFinset.card ≤ m ∧
        (∀ i j, K.Adj i j → G.Adj (f i) (f j)) ∧ A ∈ S K ∧ HasSMP A) :
    ∃ (H : SimpleGraph (Fin n)) (M : Mℝ n),
      (∀ i j, H.Adj i j → G.Adj i j) ∧ M ∈ S H ∧ HasSMP M ∧
      M.charpoly.roots.toFinset.card + (L.map Prod.snd).sum ≤ n := by
  classical
  let cov : List (Finset (Fin n) × ℕ) → Finset (Fin n) := fun L' => (L'.map Prod.fst).foldr (· ∪ ·) ∅
  have hcov_disj : ∀ (p : Finset (Fin n) × ℕ) (L' : List (Finset (Fin n) × ℕ)),
      (∀ q ∈ L', Disjoint p.1 q.1) → Disjoint p.1 (cov L') := fun p L' h => by
    induction L' with
    | nil => simp [cov]
    | cons q t ih =>
      rw [show cov (q :: t) = q.1 ∪ cov t from rfl, disjoint_union_right]
      exact ⟨h q List.mem_cons_self, ih (fun r hr => h r (List.mem_cons_of_mem q hr))⟩
  have hbuild_cov : ∀ (L' : List (Finset (Fin n) × ℕ)),
      L'.Pairwise (fun a b => Disjoint a.1 b.1) →
      (∀ p ∈ L', ∃ (m : ℕ) (f : Fin m ↪ Fin n) (K : SimpleGraph (Fin m)) (A : Mℝ m),
          univ.map f = p.1 ∧ p.2 + A.charpoly.roots.toFinset.card ≤ m ∧
          (∀ i j, K.Adj i j → G.Adj (f i) (f j)) ∧ A ∈ S K ∧ HasSMP A) →
      ∃ M : Sq {x : Fin n // x ∈ cov L'},
        M.IsSymm ∧ (∀ i j, i ≠ j → M i j ≠ 0 → G.Adj i.1 j.1) ∧ HasSMP M ∧
        M.charpoly.roots.toFinset.card + (L'.map Prod.snd).sum ≤ (cov L').card := by
    intro L'
    induction L' with
    | nil =>
      intro _ _
      refine ⟨0, isSymm_zero, fun _ _ _ h => absurd rfl h,
        fun X _ _ _ _ _ => by ext ⟨_, hx⟩; simp [cov] at hx, ?_⟩
      have h0 : (cov []).card = 0 := by simp [cov]
      simp [h0]
    | cons p L' ih =>
      intro hpw hspec'
      rw [List.pairwise_cons] at hpw
      obtain ⟨M₂, hM₂sym, hM₂G, hM₂smp, hM₂card⟩ := ih hpw.2 (fun q hq => hspec' q (List.mem_cons_of_mem p hq))
      obtain ⟨m, f, K, A, hfmap, hAcard, hKG, hAK, hAsmp⟩ := hspec' p List.mem_cons_self
      have hdp := hcov_disj p L' hpw.1
      obtain ⟨c, hcdisj⟩ := exists_shift_disjoint A hAK.1 M₂.charpoly.roots.toFinset
      set A' := A + c • (1 : Mℝ m)
      have hA'sym : A'.IsSymm := shift_isSymm hAK.1 c
      have hA'K := shift_mem_S hAK c
      have hA'card : A'.charpoly.roots.toFinset.card = A.charpoly.roots.toFinset.card := by
        rw [shift_charpoly_roots_toFinset hAK.1 c, card_image_of_injective _ (add_left_injective c)]
      let e₁ : Fin m ≃ {x : Fin n // x ∈ p.1} :=
        { toFun := fun i => ⟨f i, hfmap ▸ mem_map.mpr ⟨i, mem_univ i, rfl⟩⟩
          invFun := fun ⟨_, hx⟩ => Classical.choose (mem_map.mp (hfmap.symm ▸ hx))
          left_inv := fun i => f.injective
            (Classical.choose_spec (mem_map.mp (hfmap.symm ▸ (hfmap ▸ mem_map.mpr ⟨i, mem_univ i, rfl⟩)))).2
          right_inv := fun ⟨_, hx⟩ => Subtype.ext (Classical.choose_spec (mem_map.mp (hfmap.symm ▸ hx))).2 }
      let e : Fin m ⊕ {x : Fin n // x ∈ cov L'} ≃ {x : Fin n // x ∈ cov (p :: L')} :=
        { toFun := fun s => match s with
            | Sum.inl i => ⟨(e₁ i).1, mem_union_left _ (e₁ i).2⟩
            | Sum.inr y => ⟨y.1, mem_union_right _ y.2⟩
          invFun := fun ⟨x, hx⟩ =>
            if h : x ∈ p.1 then Sum.inl (e₁.symm ⟨x, h⟩) else Sum.inr ⟨x, (mem_union.mp hx).resolve_left h⟩
          left_inv := fun s => by
            cases s with
            | inl i => simp [(e₁ i).2]
            | inr y => simp [disjoint_right.mp hdp y.2]
          right_inv := fun ⟨x, hx⟩ => by
            by_cases h : x ∈ p.1
            · simp only [h, ↓reduceDIte]; apply Subtype.ext; change (e₁ (e₁.symm ⟨x, h⟩)).1 = x; rw [e₁.apply_symm_apply]
            · simp [h] }
      let Mblk : Sq (Fin m ⊕ {x : Fin n // x ∈ cov L'}) := fromBlocks A' 0 0 M₂
      let M : Sq {x : Fin n // x ∈ cov (p :: L')} := reindex e e Mblk
      have hMblksym : Mblk.IsSymm := by ext (i | i) (j | j) <;> simp [Mblk, hA'sym.apply, hM₂sym.apply]
      refine ⟨M, reindex_isSymm e hMblksym, ?_,
        reindex_hasSMP e (hasSMP_fromBlocks_zero hA'sym hM₂sym hcdisj (shift_hasSMP hAsmp c) hM₂smp), ?_⟩
      · intro i j hij hMij
        change Mblk (e.symm i) (e.symm j) ≠ 0 at hMij
        cases hi : e.symm i with
        | inl a =>
          cases hj : e.symm j with
          | inl b =>
            rw [hi, hj] at hMij
            have hab : a ≠ b := fun h => hij (e.symm.injective (by rw [hi, hj, h]))
            have hfa : f a = i.1 := by have := e.apply_symm_apply i; rw [hi] at this; exact congrArg Subtype.val this
            have hfb : f b = j.1 := by have := e.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this
            rw [← hfa, ← hfb]; exact hKG a b ((hA'K.2 a b hab).mp hMij)
          | inr b => rw [hi, hj] at hMij; simp [Mblk] at hMij
        | inr a =>
          cases hj : e.symm j with
          | inl b => rw [hi, hj] at hMij; simp [Mblk] at hMij
          | inr b =>
            rw [hi, hj] at hMij
            have hab : a ≠ b := fun h => hij (e.symm.injective (by rw [hi, hj, h]))
            have ha : a.1 = i.1 := by have := e.apply_symm_apply i; rw [hi] at this; exact congrArg Subtype.val this
            have hb : b.1 = j.1 := by have := e.apply_symm_apply j; rw [hj] at this; exact congrArg Subtype.val this
            rw [← ha, ← hb]; exact hM₂G a b hab hMij
      · have hroots_le : M.charpoly.roots.toFinset.card ≤
            A'.charpoly.roots.toFinset.card + M₂.charpoly.roots.toFinset.card := by
          rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂,
            roots_mul (mul_ne_zero A'.charpoly_monic.ne_zero M₂.charpoly_monic.ne_zero),
            Multiset.toFinset_add]
          exact card_union_le _ _
        have hcard_cov : (cov (p :: L')).card = m + (cov L').card := by
          rw [show cov (p :: L') = p.1 ∪ cov L' from rfl, card_union_of_disjoint hdp, ← hfmap, card_map, card_fin]
        simp only [List.map_cons, List.sum_cons]
        omega
  obtain ⟨M₁, hM₁sym, hM₁G, hM₁smp, hM₁card⟩ := hbuild_cov L hdisj hL
  let U := cov L
  let V := (univ : Finset (Fin n)) \ U
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ r ∈ M₁.charpoly.roots.toFinset, r < B := by
    by_cases hne : M₁.charpoly.roots.toFinset.Nonempty
    · exact ⟨M₁.charpoly.roots.toFinset.max' hne + 1, fun r hr => lt_of_le_of_lt (le_max' _ r hr) (by linarith)⟩
    · exact ⟨0, fun r hr => absurd ⟨r, hr⟩ hne⟩
  let M₂ : Sq {x : Fin n // x ∈ V} := diagonal (fun x => B + (x.1.1 : ℝ))
  have hM₂sym : M₂.IsSymm := isSymm_diagonal _
  have hM₂smp : HasSMP M₂ := by
    intro X _ hdiag _ hcomm _
    ext i j
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · have h := congrFun (congrFun hcomm i) j
      simp only [M₂, diagonal_mul, mul_diagonal] at h
      have hne : B + (i.1.1 : ℝ) ≠ B + (j.1.1 : ℝ) := fun heq => hij <| Subtype.ext <| Fin.ext <| by
        have : (i.1.1 : ℝ) = (j.1.1 : ℝ) := by linarith
        exact_mod_cast this
      exact (mul_eq_zero.mp (show (B + (i.1.1 : ℝ) - (B + (j.1.1 : ℝ))) * X i j = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr hne)
  have hM₂roots : M₂.charpoly.roots.toFinset ⊆ univ.image (fun x : {x : Fin n // x ∈ V} => B + (x.1.1 : ℝ)) := by
    intro r hr
    rw [Multiset.mem_toFinset, show M₂.charpoly = _ from charpoly_diagonal _,
      roots_prod _ _ (prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _))] at hr
    simp only [Multiset.mem_bind, mem_val, mem_univ, true_and, roots_X_sub_C, Multiset.mem_singleton] at hr
    obtain ⟨x, rfl⟩ := hr
    exact mem_image.mpr ⟨x, mem_univ x, rfl⟩
  have hdisj_spec : Disjoint M₁.charpoly.roots.toFinset M₂.charpoly.roots.toFinset := by
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases mem_image.mp (hM₂roots hr₂) with ⟨x, _, rfl⟩
    have := hB _ hr₁; have : (0 : ℝ) ≤ (x.1.1 : ℝ) := Nat.cast_nonneg _; linarith
  let eAll : {x : Fin n // x ∈ U} ⊕ {x : Fin n // x ∈ V} ≃ Fin n :=
    { toFun := fun s => match s with | Sum.inl x => x.1 | Sum.inr x => x.1
      invFun := fun x => if h : x ∈ U then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, mem_sdiff.mpr ⟨mem_univ x, h⟩⟩
      left_inv := fun s => by cases s with | inl x => simp [x.2] | inr x => simp [(mem_sdiff.mp x.2).2]
      right_inv := fun x => by by_cases h : x ∈ U <;> simp [h] }
  let Mblk := fromBlocks M₁ 0 0 M₂
  let M : Mℝ n := reindex eAll eAll Mblk
  have hMsym : M.IsSymm := reindex_isSymm eAll (by ext (i | i) (j | j) <;> simp [Mblk, hM₁sym.apply, hM₂sym.apply])
  let H : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ M i j ≠ 0
      symm := ⟨fun i j ⟨hne, hnz⟩ => ⟨hne.symm, by rw [hMsym.apply i j]; exact hnz⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
  refine ⟨H, M, ?_, ⟨hMsym, fun i j hij => by simp [H, hij]⟩,
    reindex_hasSMP eAll (hasSMP_fromBlocks_zero hM₁sym hM₂sym hdisj_spec hM₁smp hM₂smp), ?_⟩
  · intro i j ⟨hij, hMij⟩
    change Mblk (eAll.symm i) (eAll.symm j) ≠ 0 at hMij
    cases hi : eAll.symm i with
    | inl a =>
      cases hj : eAll.symm j with
      | inl b =>
        rw [hi, hj] at hMij
        have hab : a ≠ b := fun h => hij (eAll.symm.injective (by rw [hi, hj, h]))
        have ha : a.1 = i := by have := eAll.apply_symm_apply i; rw [hi] at this; exact this
        have hb : b.1 = j := by have := eAll.apply_symm_apply j; rw [hj] at this; exact this
        rw [← ha, ← hb]; exact hM₁G a b hab hMij
      | inr b => rw [hi, hj] at hMij; simp [Mblk] at hMij
    | inr a =>
      cases hj : eAll.symm j with
      | inl b => rw [hi, hj] at hMij; simp [Mblk] at hMij
      | inr b =>
        rw [hi, hj] at hMij
        have hab : a ≠ b := fun h => hij (eAll.symm.injective (by rw [hi, hj, h]))
        simp [Mblk, M₂, diagonal_apply_ne _ hab] at hMij
  · have hroots_le : M.charpoly.roots.toFinset.card ≤
        M₁.charpoly.roots.toFinset.card + M₂.charpoly.roots.toFinset.card := by
      rw [charpoly_reindex, charpoly_fromBlocks_zero₁₂,
        roots_mul (mul_ne_zero M₁.charpoly_monic.ne_zero M₂.charpoly_monic.ne_zero), Multiset.toFinset_add]
      exact card_union_le _ _
    have hM₂card : M₂.charpoly.roots.toFinset.card ≤ V.card :=
      (card_le_card hM₂roots).trans (card_image_le.trans (Fintype.card_coe V).le)
    have hUV : U.card + V.card = n := by
      have hcard := card_sdiff_add_card_eq_card (subset_univ U)
      rw [card_fin] at hcard; change U.card + ((univ : Finset (Fin n)) \ U).card = n; omega
    have hU_eq : U.card = (cov L).card := rfl
    omega

/- ============================================================================
   SECTION 4: Supergraph Lemma for `HasSMP` & Final Assembly
   ============================================================================ -/

def MatF (n : ℕ) : Type := Mℝ n

namespace MatF

def ofMat {n : ℕ} (A : Mℝ n) : MatF n := A
def toMat {n : ℕ} (A : MatF n) : Mℝ n := A
def tr {n : ℕ} (A : MatF n) : MatF n := ofMat (toMat A)ᵀ

noncomputable instance instNormedRing (n : ℕ) : NormedRing (MatF n) := frobeniusNormedRing
noncomputable instance instNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (MatF n) := frobeniusNormedAlgebra
noncomputable instance instAddCommGroup (n : ℕ) : AddCommGroup (MatF n) := (instNormedRing n).toAddCommGroup
noncomputable instance instAddCommMonoid (n : ℕ) : AddCommMonoid (MatF n) := (instAddCommGroup n).toAddCommMonoid
instance instFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (MatF n) :=
  inferInstanceAs (FiniteDimensional ℝ (Mℝ n))

@[simp] lemma toMat_ofMat {n : ℕ} (A : Mℝ n) : toMat (ofMat A) = A := rfl
@[simp] lemma toMat_zero {n : ℕ} : toMat (0 : MatF n) = 0 := rfl
@[simp] lemma toMat_one {n : ℕ} : toMat (1 : MatF n) = 1 := rfl
@[simp] lemma toMat_add {n : ℕ} (A B : MatF n) : toMat (A + B) = toMat A + toMat B := rfl
@[simp] lemma toMat_sub {n : ℕ} (A B : MatF n) : toMat (A - B) = toMat A - toMat B := rfl
@[simp] lemma toMat_mul {n : ℕ} (A B : MatF n) : toMat (A * B) = toMat A * toMat B := rfl
@[simp] lemma toMat_smul {n : ℕ} (c : ℝ) (A : MatF n) : toMat (c • A) = c • toMat A := rfl
@[simp] lemma toMat_tr {n : ℕ} (A : MatF n) : toMat (tr A) = (toMat A)ᵀ := rfl
lemma ext_toMat {n : ℕ} {A B : MatF n} (h : toMat A = toMat B) : A = B := h

end MatF

section Supergraph

open MatF
open scoped Topology

lemma cayley_orth {n : ℕ} {K : Mℝ n} (hK : Kᵀ = -K) (hu : IsUnit ((1 : Mℝ n) + K)) :
    let Q := ((1 : Mℝ n) - K) * Ring.inverse ((1 : Mℝ n) + K)
    Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 := by
  intro Q
  rcases hu with ⟨u, hu_eq⟩
  let v : Mℝ n := ↑u⁻¹
  have hQ : Q = (1 - K) * v := by simp [Q, v, ← hu_eq]
  have hu1 : ((1 : Mℝ n) + K) * v = 1 := by rw [← hu_eq]; exact Units.mul_inv u
  have hu2 : v * ((1 : Mℝ n) + K) = 1 := by rw [← hu_eq]; exact Units.inv_mul u
  have hcomm1 : (1 - K) * (1 + K) = (1 + K) * (1 - K) := by noncomm_ring
  have hcomm_inv : (1 - K) * v = v * (1 - K) := by
    calc (1 - K) * v = v * (1 + K) * (1 - K) * v := by rw [hu2, one_mul]
      _ = v * ((1 + K) * (1 - K)) * v := by simp [mul_assoc]
      _ = v * ((1 - K) * (1 + K)) * v := by rw [hcomm1]
      _ = v * (1 - K) * ((1 + K) * v) := by simp [mul_assoc]
      _ = v * (1 - K) := by rw [hu1, mul_one]
  have htr_1mK : ((1 : Mℝ n) - K)ᵀ = 1 + K := by rw [transpose_sub, transpose_one, hK, sub_neg_eq_add]
  have htr_1pK : ((1 : Mℝ n) + K)ᵀ = 1 - K := by rw [transpose_add, transpose_one, hK, ← sub_eq_add_neg]
  have htr_hu1 : vᵀ * (1 - K) = 1 := by
    have := congrArg transpose hu1; rwa [transpose_mul, htr_1pK, transpose_one] at this
  have htr_hu2 : (1 - K) * vᵀ = 1 := by
    have := congrArg transpose hu2; rwa [transpose_mul, htr_1pK, transpose_one] at this
  have hQt : Qᵀ = vᵀ * (1 + K) := by rw [hQ, transpose_mul, htr_1mK]
  refine ⟨?_, ?_⟩
  · calc Q * Qᵀ = (v * (1 - K)) * (vᵀ * (1 + K)) := by rw [hQt, hQ, hcomm_inv]
      _ = v * ((1 - K) * vᵀ) * (1 + K) := by simp [mul_assoc]
      _ = 1 := by rw [htr_hu2, mul_one, hu2]
  · calc Qᵀ * Q = (vᵀ * (1 + K)) * ((1 - K) * v) := by rw [hQt, hQ]
      _ = vᵀ * ((1 + K) * (1 - K)) * v := by simp [mul_assoc]
      _ = vᵀ * ((1 - K) * (1 + K)) * v := by rw [hcomm1]
      _ = (vᵀ * (1 - K)) * ((1 + K) * v) := by simp [mul_assoc]
      _ = 1 := by rw [htr_hu1, hu1, mul_one]

lemma aeval_conj_orth {n : ℕ} {Q D : Mℝ n} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (p : ℝ[X]) :
    aeval (Q * D * Qᵀ) p = Q * aeval D p * Qᵀ := by
  refine Polynomial.induction_on' p
    (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, mul_add, add_mul]) (fun k a => ?_)
  have hpow : (Q * D * Qᵀ) ^ k = Q * D ^ k * Qᵀ := by
    induction k with
    | zero => simp [hQ1]
    | succ k ih =>
      calc (Q * D * Qᵀ) ^ (k + 1) = Q * D ^ k * Qᵀ * (Q * D * Qᵀ) := by rw [pow_succ, ih]
        _ = Q * D ^ k * (Qᵀ * Q) * D * Qᵀ := by simp [mul_assoc]
        _ = Q * D ^ (k + 1) * Qᵀ := by rw [hQ2, mul_one, pow_succ]; simp [mul_assoc]
  rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, hpow, mul_smul_comm, smul_mul_assoc]

lemma supergraph_of_hasSMP {n : ℕ} (H G : SimpleGraph (Fin n))
    (hHG : ∀ i j, H.Adj i j → G.Adj i j) (M : Mℝ n) (hMH : M ∈ S H) (hMsmp : HasSMP M) :
    ∃ M' ∈ S G, M'.charpoly.roots.toFinset.card ≤ M.charpoly.roots.toFinset.card := by
  classical
  have hMsym := hMH.1
  let specM : Finset ℝ := M.charpoly.roots.toFinset
  let Spec := { r : ℝ // r ∈ specM }
  let IZ := { p : Fin n × Fin n // p.1 < p.2 ∧ ¬ H.Adj p.1 p.2 }
  let E := MatF n × (Spec → ℝ)
  let Z := IZ → ℝ
  let Mf : MatF n := ofMat M
  let fstL := ContinuousLinearMap.fst ℝ (MatF n) (Spec → ℝ)
  let sndL := ContinuousLinearMap.snd ℝ (MatF n) (Spec → ℝ)
  let skewL : MatF n →L[ℝ] MatF n := LinearMap.toContinuousLinearMap
    { toFun := fun B => B - tr B
      map_add' := fun _ _ => ext_toMat (by simp only [toMat_sub, toMat_add, toMat_tr, transpose_add]; abel)
      map_smul' := fun _ _ => ext_toMat (by simp [transpose_smul, smul_sub]) }
  let transL : MatF n →L[ℝ] MatF n := LinearMap.toContinuousLinearMap
    { toFun := tr, map_add' := fun _ _ => ext_toMat (transpose_add _ _),
      map_smul' := fun c _ => ext_toMat (transpose_smul c _) }
  let dDL : (Spec → ℝ) →L[ℝ] MatF n := LinearMap.toContinuousLinearMap
    { toFun := fun t => ofMat (∑ r : Spec, t r • eigProj M r.1)
      map_add' := fun _ _ => ext_toMat (by simp [add_smul, sum_add_distrib])
      map_smul' := fun _ _ => ext_toMat (by simp [smul_sum, smul_smul]) }
  let projZL : MatF n →L[ℝ] Z := LinearMap.toContinuousLinearMap
    { toFun := fun Y p => toMat Y p.1.1 p.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Q : MatF n → MatF n := fun B => (1 - skewL B) * Ring.inverse (1 + skewL B)
  let D : (Spec → ℝ) → MatF n := fun t => Mf + dDL t
  let Ψ : E → MatF n := fun x => Q x.1 * D x.2 * tr (Q x.1)
  let F : E → Z := fun x => projZL (Ψ x)
  have hskew0 : skewL 0 = 0 := map_zero skewL
  have hQ0 : Q 0 = 1 := by simp [Q, hskew0]
  have hD0 : D 0 = Mf := by simp [D, map_zero]
  have hΨ0 : Ψ (0 : E) = Mf := ext_toMat (by simp [Ψ, hQ0, hD0])
  have hsub_deriv : HasStrictFDerivAt (fun B : MatF n => (1 : MatF n) - skewL B) (-skewL) 0 := by
    have h := (hasStrictFDerivAt_const (1 : MatF n) (0 : MatF n)).sub (skewL.hasStrictFDerivAt (x := 0))
    rwa [zero_sub] at h
  have hadd_deriv : HasStrictFDerivAt (fun B : MatF n => (1 : MatF n) + skewL B) skewL 0 := by
    have h := (hasStrictFDerivAt_const (1 : MatF n) (0 : MatF n)).add (skewL.hasStrictFDerivAt (x := 0))
    rwa [zero_add] at h
  have hinv_deriv : HasStrictFDerivAt (fun B : MatF n => Ring.inverse ((1 : MatF n) + skewL B)) (-skewL) 0 := by
    have h1 := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : (MatF n)ˣ)
    simp only [inv_one, Units.val_one] at h1
    have h1' : HasStrictFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ (MatF n) 1 1)
        ((1 : MatF n) + skewL 0) := by rwa [show (1 : MatF n) + skewL 0 = 1 by simp [hskew0]]
    have h2 := h1'.comp 0 hadd_deriv
    rwa [show ((-ContinuousLinearMap.mulLeftRight ℝ (MatF n) 1 1).comp skewL) = -skewL by ext B; simp] at h2
  have hQ_deriv : HasStrictFDerivAt Q ((-2 : ℝ) • skewL) 0 := by
    refine (fun {f'} (h : HasStrictFDerivAt Q f' 0) (he : f' = (-2 : ℝ) • skewL) => he ▸ h)
      (hsub_deriv.fun_mul' hinv_deriv) ?_
    apply ContinuousLinearMap.ext; intro B
    change ((1 : MatF n) - skewL 0) * (-skewL B) + (-skewL B) * Ring.inverse ((1 : MatF n) + skewL 0) = (-2 : ℝ) • skewL B
    rw [hskew0, sub_zero, add_zero, Ring.inverse_one, one_mul, mul_one, neg_smul, two_smul, neg_add]
  have hD_deriv : HasStrictFDerivAt D dDL 0 := by
    have h := (hasStrictFDerivAt_const Mf (0 : Spec → ℝ)).add (dDL.hasStrictFDerivAt (x := 0))
    rwa [zero_add] at h
  have hQ_fst : HasStrictFDerivAt (fun x : E => Q x.1) (((-2 : ℝ) • skewL).comp fstL) (0 : E) :=
    hQ_deriv.comp (0 : E) (hasStrictFDerivAt_fst (𝕜 := ℝ))
  have hQt_fst : HasStrictFDerivAt (fun x : E => tr (Q x.1)) (((2 : ℝ) • skewL).comp fstL) (0 : E) := by
    have h1 := (transL.hasStrictFDerivAt (x := Q (0 : E).1)).comp (0 : E) hQ_fst
    have heq : transL.comp (((-2 : ℝ) • skewL).comp fstL) = ((2 : ℝ) • skewL).comp fstL := by
      apply ContinuousLinearMap.ext; intro x; apply ext_toMat
      have hskt : (toMat (skewL x.1))ᵀ = -(toMat (skewL x.1)) := by
        change (toMat x.1 - (toMat x.1)ᵀ)ᵀ = -(toMat x.1 - (toMat x.1)ᵀ)
        rw [transpose_sub, transpose_transpose, neg_sub]
      change ((-2 : ℝ) • toMat (skewL x.1))ᵀ = (2 : ℝ) • toMat (skewL x.1)
      rw [transpose_smul, hskt, smul_neg, neg_smul, neg_neg]
    rwa [heq] at h1
  have hD_snd : HasStrictFDerivAt (fun x : E => D x.2) (dDL.comp sndL) (0 : E) :=
    hD_deriv.comp (0 : E) (hasStrictFDerivAt_snd (𝕜 := ℝ))
  let dΨ : E →L[ℝ] MatF n := LinearMap.toContinuousLinearMap
    { toFun := fun x => (2 : ℝ) • (Mf * skewL x.1 - skewL x.1 * Mf) + dDL x.2
      map_add' := fun x y => by
        change (2 : ℝ) • (Mf * skewL (x.1 + y.1) - skewL (x.1 + y.1) * Mf) + dDL (x.2 + y.2) =
          (2 : ℝ) • (Mf * skewL x.1 - skewL x.1 * Mf) + dDL x.2 +
            ((2 : ℝ) • (Mf * skewL y.1 - skewL y.1 * Mf) + dDL y.2)
        simp only [map_add, mul_add, add_mul, smul_sub, smul_add]; abel
      map_smul' := fun c x => by
        change (2 : ℝ) • (Mf * skewL (c • x.1) - skewL (c • x.1) * Mf) + dDL (c • x.2) =
          c • ((2 : ℝ) • (Mf * skewL x.1 - skewL x.1 * Mf) + dDL x.2)
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
        rw [smul_comm (2 : ℝ) c, smul_comm (2 : ℝ) c] }
  have hΨ_deriv : HasStrictFDerivAt Ψ dΨ (0 : E) := by
    refine (fun {f'} (h : HasStrictFDerivAt Ψ f' (0 : E)) (he : f' = dΨ) => he ▸ h)
      ((hQ_fst.fun_mul' hD_snd).fun_mul' hQt_fst) ?_
    apply ContinuousLinearMap.ext; intro x; apply ext_toMat
    change (toMat (Q 0) * toMat (D 0)) * ((2 : ℝ) • toMat (skewL x.1)) +
        (toMat (Q 0) * toMat (dDL x.2) + ((-2 : ℝ) • toMat (skewL x.1)) * toMat (D 0)) * (toMat (Q 0))ᵀ =
      (2 : ℝ) • (M * toMat (skewL x.1) - toMat (skewL x.1) * M) + toMat (dDL x.2)
    rw [hQ0, hD0]
    change ((1 : Mℝ n) * M) * ((2 : ℝ) • toMat (skewL x.1)) +
        ((1 : Mℝ n) * toMat (dDL x.2) + ((-2 : ℝ) • toMat (skewL x.1)) * M) * (1 : Mℝ n)ᵀ =
      (2 : ℝ) • (M * toMat (skewL x.1) - toMat (skewL x.1) * M) + toMat (dDL x.2)
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
      neg_smul, neg_mul, Matrix.smul_mul, smul_sub]; abel
  let dF : E →L[ℝ] Z := projZL.comp dΨ
  have hF_deriv : HasStrictFDerivAt F dF (0 : E) := (projZL.hasStrictFDerivAt (x := Ψ 0)).comp (0 : E) hΨ_deriv
  have hsurj : dF.range = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let z : Z := fun p => φ (Pi.single p (1 : ℝ))
    have hφ_eq : ∀ y : Z, φ y = ∑ p : IZ, y p * z p := fun y => by
      have hy : y = ∑ p : IZ, y p • Pi.single p (1 : ℝ) := by
        ext q; rw [Finset.sum_apply, sum_eq_single q]
        · simp
        · intro p _ hpq; simp [Pi.single_eq_of_ne (Ne.symm hpq)]
        · intro h; exact absurd (mem_univ q) h
      conv_lhs => rw [hy]
      rw [map_sum]; exact sum_congr rfl (fun p _ => by rw [map_smul, smul_eq_mul])
    have horth : ∀ x : E, ∑ p : IZ, dF x p * z p = 0 := fun x => by
      rw [← hφ_eq]; exact hφ_ker (LinearMap.mem_range_self _ x)
    let X : Mℝ n := Matrix.of fun i j =>
      if h1 : i < j ∧ ¬ H.Adj i j then z ⟨(i, j), h1⟩
      else if h2 : j < i ∧ ¬ H.Adj j i then z ⟨(j, i), h2⟩ else 0
    have hXsym : X.IsSymm := by
      ext i j; simp only [X, transpose_apply, of_apply]; split_ifs with h1 h2 h3 <;> first | rfl | omega
    have hXdiag : ∀ i : Fin n, X i i = 0 := fun i => by dsimp only [X, of_apply]; simp
    have hXpat : ∀ i j : Fin n, M i j ≠ 0 → X i j = 0 := fun i j hMij => by
      by_cases hij : i = j
      · subst hij; exact hXdiag i
      · have hH := (hMH.2 i j hij).mp hMij; simp [X, hH, hH.symm]
    have htr_eq : ∀ Y : Mℝ n, Y.IsSymm → (Y * X).trace = 2 * ∑ p : IZ, Y p.1.1 p.1.2 * z p := fun Y hY => by
      simp only [Matrix.trace, diag_apply]; simp_rw [mul_apply]; rw [← Fintype.sum_prod_type']
      let S1 := (univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2 ∧ ¬ H.Adj q.1 q.2)
      let S2 := (univ : Finset (Fin n × Fin n)).filter (fun q => q.2 < q.1 ∧ ¬ H.Adj q.2 q.1)
      have hsplit : ∑ q : Fin n × Fin n, Y q.1 q.2 * X q.2 q.1 =
          ∑ q ∈ S1, Y q.1 q.2 * X q.2 q.1 + ∑ q ∈ S2, Y q.1 q.2 * X q.2 q.1 := by
        rw [← sum_union (disjoint_left.mpr fun q h1 h2 => lt_asymm (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1)]
        symm
        refine sum_subset (subset_univ _) (fun q _ hnq => ?_)
        simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, not_or] at hnq
        have hX0 : X q.2 q.1 = 0 := by
          simp only [X, of_apply]; split_ifs with h1 h2
          · exact absurd h1 hnq.2
          · exact absurd h2 hnq.1
          · rfl
        rw [hX0, mul_zero]
      have hS2_eq : ∑ q ∈ S2, Y q.1 q.2 * X q.2 q.1 = ∑ q ∈ S1, Y q.1 q.2 * X q.2 q.1 :=
        sum_bij (fun q _ => (q.2, q.1))
          (fun _ hq => by simpa [S1, S2, mem_filter] using hq)
          (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
          (fun q hq => ⟨(q.2, q.1), by simpa [S1, S2, mem_filter] using hq, by simp⟩)
          (fun q _ => by rw [hY.apply q.2 q.1, hXsym.apply q.1 q.2])
      rw [hsplit, hS2_eq, ← two_mul]; congr 1; rw [← sum_coe_sort S1]
      refine Fintype.sum_equiv
        { toFun := fun q => ⟨q.1, (mem_filter.mp q.2).2⟩
          invFun := fun p => ⟨p.1, mem_filter.mpr ⟨mem_univ _, p.2⟩⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ (fun q => ?_)
      have hq := (mem_filter.mp q.2).2
      dsimp only [X, of_apply]; rw [dif_neg (fun h => lt_asymm hq.1 h.1), dif_pos hq]; rfl
    have htr_proj : ∀ r : Spec, (eigProj M r.1 * X).trace = 0 := fun r => by
      have h0 := horth (0, Pi.single r (1 : ℝ))
      have hdΨ_val : toMat (dΨ (0, Pi.single r (1 : ℝ))) = eigProj M r.1 := by
        change (2 : ℝ) • (M * toMat (skewL 0) - toMat (skewL 0) * M) +
          ∑ s : Spec, ((Pi.single r (1 : ℝ) : Spec → ℝ) s) • eigProj M s.1 = eigProj M r.1
        rw [hskew0, toMat_zero, mul_zero, zero_mul, sub_self, smul_zero, zero_add, sum_eq_single r]
        · simp
        · intro s _ hsr; simp [Pi.single_eq_of_ne hsr]
        · intro h; exact absurd (mem_univ r) h
      have hdF_val : ∀ p : IZ, dF (0, Pi.single r (1 : ℝ)) p = eigProj M r.1 p.1.1 p.1.2 := fun p => by
        change toMat (dΨ (0, Pi.single r (1 : ℝ))) p.1.1 p.1.2 = _; rw [hdΨ_val]
      simp_rw [hdF_val] at h0
      rw [htr_eq (eigProj M r.1) (eigProj_isSymm hMsym r.1), h0, mul_zero]
    have hXtr : ∀ k : ℕ, (M ^ k * X).trace = 0 := fun k => by
      have hMk : M ^ k = ∑ r ∈ specM, (r ^ k) • eigProj M r := by
        rw [show ∑ r ∈ specM, (r ^ k) • eigProj M r = aeval M (∑ r ∈ specM, C (r ^ k) * lagrangePoly specM r) by
              rw [map_sum]; exact sum_congr rfl (fun _ _ => by rw [map_mul, aeval_C, Algebra.smul_def]; rfl),
            show M ^ k = aeval M ((Polynomial.X : ℝ[X]) ^ k) by rw [map_pow, aeval_X]]
        refine aeval_symm_eq_of_eval_roots M hMsym _ _ (fun x hx => ?_)
        rw [eval_pow, eval_X, eval_finsetSum, sum_eq_single x]
        · rw [eval_mul, eval_C, eval_lagrangePoly_self, mul_one]
        · intro r _ hrx; rw [eval_mul, eval_C, eval_lagrangePoly_of_ne _ hx (Ne.symm hrx), mul_zero]
        · intro h; exact absurd hx h
      rw [hMk, sum_mul, trace_sum]
      exact sum_eq_zero (fun r hr => by rw [smul_mul_assoc, trace_smul, htr_proj ⟨r, hr⟩, smul_zero])
    have hXcomm : M * X = X * M := by
      let C := M * X - X * M
      have hCskew : Cᵀ = -C := by simp only [C, transpose_sub, transpose_mul, hMsym.eq, hXsym.eq, neg_sub]
      have hskewC : toMat (skewL (ofMat C)) = (2 : ℝ) • C := by
        change C - Cᵀ = (2 : ℝ) • C; rw [hCskew, sub_neg_eq_add, two_smul]
      have hdΨC : toMat (dΨ (ofMat C, 0)) = (4 : ℝ) • (M * C - C * M) := by
        change (2 : ℝ) • (M * toMat (skewL (ofMat C)) - toMat (skewL (ofMat C)) * M) + toMat (dDL 0) = _
        rw [map_zero, toMat_zero, add_zero, hskewC, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul]; norm_num
      have hdΨC_sym : (toMat (dΨ (ofMat C, 0))).IsSymm := by
        rw [hdΨC]; apply IsSymm.smul; change (M * C - C * M)ᵀ = M * C - C * M
        rw [transpose_sub, transpose_mul, transpose_mul, hMsym.eq, hCskew]
        simp [mul_neg, neg_mul, sub_eq_add_neg, add_comm]
      have htr0 : (toMat (dΨ (ofMat C, 0)) * X).trace = 0 := by
        rw [htr_eq _ hdΨC_sym]; change 2 * ∑ p : IZ, dF (ofMat C, 0) p * z p = 0
        rw [horth (ofMat C, 0), mul_zero]
      rw [hdΨC, smul_mul_assoc, trace_smul, smul_eq_mul] at htr0
      have htr2 : (Cᵀ * C).trace = 0 := by
        have hrew : ((M * C - C * M) * X).trace = (Cᵀ * C).trace := by
          rw [sub_mul, trace_sub, mul_assoc M C X, trace_mul_comm M (C * X), mul_assoc C X M,
            mul_assoc C M X, ← trace_sub, ← mul_sub, hCskew, neg_mul, trace_neg,
            show X * M - M * X = -C by simp [C], mul_neg, trace_neg]
        linarith
      exact sub_eq_zero.mp (trace_transpose_mul_self_eq_zero htr2)
    have hX0 := hMsmp X hXsym hXdiag hXpat hXcomm hXtr
    have hz0 : z = 0 := by
      ext p; have hp := congrFun (congrFun hX0 p.1.1) p.1.2
      dsimp only [X, of_apply] at hp; rwa [dif_pos p.2] at hp
    apply hφ_ne; apply LinearMap.ext; intro y; rw [hφ_eq y, hz0]
    change ∑ p : IZ, y p * (0 : ℝ) = 0; simp
  have hF0 : F (0 : E) = 0 := by
    ext p; change toMat (Ψ (0 : E)) p.1.1 p.1.2 = 0; rw [hΨ0]; change M p.1.1 p.1.2 = 0
    by_contra hne; exact p.2.2 ((hMH.2 p.1.1 p.1.2 (ne_of_lt p.2.1)).mp hne)
  let U : Set E := { x : E | IsUnit ((1 : MatF n) + skewL x.1) ∧ ∀ i j : Fin n, H.Adj i j → toMat (Ψ x) i j ≠ 0 }
  have hU_nhds : U ∈ 𝓝 (0 : E) := by
    refine Filter.inter_mem
      ((Units.isOpen.preimage (continuous_const.add (skewL.continuous.comp continuous_fst))).mem_nhds (by simp [hskew0])) ?_
    have hfin : (⋂ q ∈ (univ : Finset (Fin n × Fin n)), { x : E | H.Adj q.1 q.2 → toMat (Ψ x) q.1 q.2 ≠ 0 }) ∈ 𝓝 (0 : E) := by
      rw [Filter.biInter_finset_mem]; intro q _
      by_cases hq : H.Adj q.1 q.2
      · have hMq : toMat (Ψ (0 : E)) q.1 q.2 ≠ 0 := by rw [hΨ0]; exact (hMH.2 q.1 q.2 (H.ne_of_adj hq)).mpr hq
        let ev : MatF n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          { toFun := fun A => toMat A q.1 q.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        filter_upwards [((ev.continuous.continuousAt).comp hΨ_deriv.continuousAt).eventually_ne hMq] with x hx _; exact hx
      · exact Filter.Eventually.of_forall (fun _ h => absurd h hq)
    filter_upwards [hfin] with x hx i j hij; exact Set.mem_iInter₂.mp hx (i, j) (mem_univ _) hij
  have hFU_nhds : F '' U ∈ 𝓝 (0 : Z) := by
    rw [← hF0, ← hF_deriv.map_nhds_eq_of_surj hsurj]; exact Filter.image_mem_map hU_nhds
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hFU_nhds
  let ε : ℝ := δ / 2
  have hεpos : 0 < ε := half_pos hδpos
  let v : Z := fun p => if G.Adj p.1.1 p.1.2 then ε else 0
  have hv_ball : v ∈ Metric.ball (0 : Z) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖v‖ ≤ ε := by
      rw [pi_norm_le_iff_of_nonneg (le_of_lt hεpos)]; intro p; dsimp only [v]
      split_ifs
      · rw [Real.norm_of_nonneg (le_of_lt hεpos)]
      · simp [le_of_lt hεpos]
    dsimp only [ε] at hle; linarith
  obtain ⟨x, hxU, hFx⟩ := hball hv_ball
  have hDsym : (toMat (D x.2)).IsSymm := by
    change (M + ∑ r : Spec, x.2 r • eigProj M r.1).IsSymm
    apply hMsym.add
    have : ∀ T : Finset Spec, (∑ r ∈ T, x.2 r • eigProj M r.1).IsSymm := fun T => by
      induction T using cons_induction with
      | empty => simp [IsSymm]
      | cons a s _ ih => rw [sum_cons]; exact (IsSymm.smul (eigProj_isSymm hMsym a.1) (x.2 a)).add ih
    exact this _
  have hΨsym : (toMat (Ψ x)).IsSymm := by
    change (toMat (Q x.1) * toMat (D x.2) * (toMat (Q x.1))ᵀ)ᵀ =
      toMat (Q x.1) * toMat (D x.2) * (toMat (Q x.1))ᵀ
    rw [transpose_mul, transpose_mul, transpose_transpose, hDsym.eq, mul_assoc]
  refine ⟨toMat (Ψ x), ⟨hΨsym, fun i j hij => ?_⟩, ?_⟩
  · have hsym_iff : ∀ a b : Fin n, a < b → (toMat (Ψ x) a b ≠ 0 ↔ G.Adj a b) := fun a b hab => by
      by_cases hH : H.Adj a b
      · exact ⟨fun _ => hHG a b hH, fun _ => hxU.2 a b hH⟩
      · let p : IZ := ⟨(a, b), hab, hH⟩
        rw [show toMat (Ψ x) a b = v p from congrFun hFx p]
        dsimp only [v, p]; by_cases hG : G.Adj a b <;> simp [hG, ne_of_gt hεpos]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hsym_iff i j hlt
    · exact absurd rfl hij
    · rw [hΨsym.apply j i]; exact (hsym_iff j i hgt).trans (G.adj_comm j i)
  · have hKskew : (toMat (skewL x.1))ᵀ = -(toMat (skewL x.1)) := by
      change (toMat x.1 - (toMat x.1)ᵀ)ᵀ = -(toMat x.1 - (toMat x.1)ᵀ)
      rw [transpose_sub, transpose_transpose, neg_sub]
    obtain ⟨hQ1, hQ2⟩ := cayley_orth hKskew (hxU.1 : IsUnit ((1 : Mℝ n) + toMat (skewL x.1)))
    let f_eig : ℝ → ℝ := fun r => if hr : r ∈ specM then r + x.2 ⟨r, hr⟩ else r
    have hD_eq : toMat (D x.2) = ∑ r ∈ specM, f_eig r • eigProj M r := by
      change M + ∑ r : Spec, x.2 r • eigProj M r.1 = _
      nth_rw 1 [← sum_smul_eigProj hMsym]
      rw [← sum_coe_sort specM (fun r => r • eigProj M r), ← sum_add_distrib,
        ← sum_coe_sort specM (fun r => f_eig r • eigProj M r)]
      exact sum_congr rfl (fun r _ => by simp [f_eig, r.2, add_smul])
    let P : ℝ[X] := ∏ r ∈ specM, (Polynomial.X - C (f_eig r))
    have hPmonic : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hPdeg : P.natDegree = specM.card := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]; simp
    have hPzero : aeval (toMat (Ψ x)) P = 0 := by
      change aeval (toMat (Q x.1) * toMat (D x.2) * (toMat (Q x.1))ᵀ) P = 0
      rw [show toMat (Q x.1) = ((1 : Mℝ n) - toMat (skewL x.1)) * Ring.inverse ((1 : Mℝ n) + toMat (skewL x.1)) from rfl,
        aeval_conj_orth hQ1 hQ2 P, hD_eq, aeval_prod_sub_smul_eigProj hMsym f_eig, mul_zero, zero_mul]
    rw [← hPdeg]; exact card_roots_le_of_annihilator (toMat (Ψ x)) hΨsym P hPmonic.ne_zero hPzero

end Supergraph

end OMA.P_arxiv_1807_06436_R1_H2_R1_H2

open OMA.P_arxiv_1807_06436_R1_H2_R1_H2 OMA.S_arxiv_1807_06436 in
theorem OMA.solution : OMA.R_arxiv_1807_06436_R1_H2_R1.H2 := by
  classical
  intro n G hn L hdisj hL
  have hL_smp : ∀ p ∈ L,
      ∃ (m : ℕ) (f : Fin m ↪ Fin n) (K : SimpleGraph (Fin m)) (A : Mℝ m),
        Finset.univ.map f = p.1 ∧ p.2 + A.charpoly.roots.toFinset.card ≤ m ∧
        (∀ i j, K.Adj i j → G.Adj (f i) (f j)) ∧ A ∈ S K ∧ HasSMP A := by
    intro p hp
    rcases hL p hp with ⟨m, f, K, A, _, hfmap, hcard, hKG, hAK, hAssp⟩ | ⟨k, f, hfmap, hw, hcyc⟩
    · exact ⟨m, f, K, A, hfmap, hcard, hKG, hAK, hasSMP_of_hasSSP hAssp⟩
    · let m := k + 3
      have hm : 3 ≤ m := by omega
      let K : SimpleGraph (Fin m) :=
        { Adj := fun i j => j.1 = (i.1 + 1) % m ∨ i.1 = (j.1 + 1) % m
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun i h => by
            rcases h with h | h <;>
              (have hi := i.2
               by_cases him : i.1 + 1 = m
               · rw [him, Nat.mod_self] at h; omega
               · rw [Nat.mod_eq_of_lt (by omega)] at h; omega)⟩ }
      have hKG : ∀ i j, K.Adj i j → G.Adj (f i) (f j) := fun i j hK => by
        rcases hK with h1 | h2
        · rw [show j = ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext h1]; exact hcyc i
        · rw [show i = ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ from Fin.ext h2]; exact (hcyc j).symm
      exact ⟨m, f, K, flipCycleMat m, hfmap,
        by have := flipCycleMat_card_roots_le hm; omega, hKG,
        ⟨flipCycleMat_isSymm m, fun i j _ => flipCycleMat_ne_zero_iff hm i j⟩,
        flipCycleMat_hasSMP hm⟩
  obtain ⟨H, M, hHG, hMH, hMsmp, hMcard⟩ := exists_block_diag_hasSMP G L hdisj hL_smp
  obtain ⟨M', hM'G, hM'card⟩ := supergraph_of_hasSMP H G hHG M hMH hMsmp
  have hq_le : q G ≤ M'.charpoly.roots.toFinset.card := Nat.sInf_le ⟨M', hM'G, rfl⟩
  omega
