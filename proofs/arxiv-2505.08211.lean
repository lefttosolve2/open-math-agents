import OMAStatements.S_arxiv_2505_08211

/-!
# Proof of arxiv-2505.08211

Proves Lemma 2.10 of arXiv:2505.08211:
- When `i < j`, `braidMatrix k j z` equals the identity on all columns in `firstIndices k i`,
  so `(M * braidMatrix k j z)` and `M` share the exact same submatrix on `(I, firstIndices k i)`.
- When `j < i`, `braidMatrix k j z` vanishes outside `firstIndices k i` in columns of
  `firstIndices k i`, factoring the minor submatrix as `(M.submatrix idxI idxJ) * E` where
  `E = (braidMatrix k j z).submatrix idxJ idxJ`. Expressing `E` as the product of three
  elementary `SL`-transvections `T(p, q, z - 1) * T(q, p, 1) * T(p, q, -1)` yields `det E = 1`.
-/

namespace OMA.P_arxiv_2505_08211

open OMA.S_arxiv_2505_08211 Matrix Matrix.SpecialLinearGroup

private lemma image_orderEmbOfFin {k m : ℕ} (S : Finset (Fin k)) (h : S.card = m) :
    Finset.univ.image (S.orderEmbOfFin h) = S := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.orderEmbOfFin_mem S h p
  · rw [Finset.card_image_of_injective _ (S.orderEmbOfFin h).injective,
      Finset.card_fin, h]

private lemma braidMatrix_eq_one_of_col_ne {k j : ℕ} (z : ℂ) {r c : Fin k}
    (hc1 : c.val + 1 ≠ j) (hc2 : c.val + 1 ≠ j + 1) :
    braidMatrix k j z r c = (1 : Matrix (Fin k) (Fin k) ℂ) r c := by
  simp only [braidMatrix, hc1, hc2, and_false, ↓reduceIte]

private lemma braidMatrix_eq_one_of_row_ne {k j : ℕ} (z : ℂ) {r c : Fin k}
    (hr1 : r.val + 1 ≠ j) (hr2 : r.val + 1 ≠ j + 1) :
    braidMatrix k j z r c = (1 : Matrix (Fin k) (Fin k) ℂ) r c := by
  simp only [braidMatrix, hr1, hr2, false_and, ↓reduceIte]

private lemma transvection_coe_entry {ι A : Type*} [DecidableEq ι] [Fintype ι] [CommRing A]
    {a b : ι} (hab : a ≠ b) (c : A) (x y : ι) :
    (transvection hab c).1 x y =
      (if x = y then 1 else 0) + (if x = a ∧ y = b then c else 0) := by
  simp only [SpecialLinearGroup.transvection, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  congr 1
  simp only [@eq_comm _ a x, @eq_comm _ b y]

private lemma mul_transvection_apply {ι A : Type*} [DecidableEq ι] [Fintype ι] [CommRing A]
    {a b : ι} (hab : a ≠ b) (c : A) (M : Matrix ι ι A) (x y : ι) :
    (M * (transvection hab c).1) x y =
      M x y + if y = b then M x a * c else 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : ι,
      M x k * (transvection hab c).1 k y =
        (if k = y then M x k else 0) + (if y = b then (if k = a then M x k * c else 0) else 0) := by
    intro k
    rw [transvection_coe_entry hab c k y]
    by_cases hky : k = y <;> by_cases hka : k = a <;> by_cases hyb : y = b <;>
      simp [hky, hka, hyb, hab, hab.symm]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ k : ι, if k = y then M x k else 0) = M x y := by simp [Finset.sum_ite_eq']
  have h2 : (∑ k : ι, if y = b then (if k = a then M x k * c else 0) else 0) =
      if y = b then M x a * c else 0 := by
    by_cases hyb : y = b <;> simp [hyb, Finset.sum_ite_eq']
  rw [h1, h2]

end OMA.P_arxiv_2505_08211

open OMA.S_arxiv_2505_08211 OMA.P_arxiv_2505_08211
  Matrix Matrix.SpecialLinearGroup in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08211.main := by
  intro k i j hi hik hj hjk hij M z I hI hcard
  let idxI := I.orderEmbOfFin rfl
  let idxJ := (firstIndices k i).orderEmbOfFin hcard
  have hJimg := image_orderEmbOfFin (firstIndices k i) hcard
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hsub : (M * braidMatrix k j z).submatrix idxI idxJ = M.submatrix idxI idxJ := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      have hbmem : idxJ b ∈ firstIndices k i := Finset.orderEmbOfFin_mem _ hcard b
      have hblt : (idxJ b).val < i := by simpa [firstIndices] using hbmem
      have hc1 : (idxJ b).val + 1 ≠ j := by omega
      have hc2 : (idxJ b).val + 1 ≠ j + 1 := by omega
      have hcol : ∀ t : Fin k, braidMatrix k j z t (idxJ b) = if t = idxJ b then 1 else 0 := by
        intro t
        rw [braidMatrix_eq_one_of_col_ne z hc1 hc2, Matrix.one_apply]
      simp_rw [hcol]
      simp [Finset.sum_ite_eq']
    change ((M * braidMatrix k j z).submatrix idxI idxJ).det = (M.submatrix idxI idxJ).det
    rw [hsub]
  · have hsub : (M * braidMatrix k j z).submatrix idxI idxJ =
        M.submatrix idxI idxJ * (braidMatrix k j z).submatrix idxJ idxJ := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      have hbmem : idxJ b ∈ firstIndices k i := Finset.orderEmbOfFin_mem _ hcard b
      have hblt : (idxJ b).val < i := by simpa [firstIndices] using hbmem
      have hsplit : ∑ t : Fin k, M (idxI a) t * braidMatrix k j z t (idxJ b) =
          ∑ t ∈ firstIndices k i, M (idxI a) t * braidMatrix k j z t (idxJ b) := by
        refine (Finset.sum_subset (Finset.subset_univ (firstIndices k i)) ?_).symm
        intro t _ ht_not
        have ht_ge : i ≤ t.val := by
          by_contra hlt_i
          exact ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, by omega⟩)
        have hr1 : t.val + 1 ≠ j := by omega
        have hr2 : t.val + 1 ≠ j + 1 := by omega
        have hne : t ≠ idxJ b := by
          intro heq
          subst heq
          omega
        rw [braidMatrix_eq_one_of_row_ne z hr1 hr2, Matrix.one_apply_ne hne, mul_zero]
      rw [hsplit, ← hJimg, Finset.sum_image]
      intro u _ v _ huv
      exact idxJ.injective huv
    have hp_mem : (⟨j - 1, by omega⟩ : Fin k) ∈ firstIndices k i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j - 1 < i by omega⟩
    have hq_mem : (⟨j, by omega⟩ : Fin k) ∈ firstIndices k i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j < i by omega⟩
    rw [← hJimg] at hp_mem hq_mem
    obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp hp_mem
    obtain ⟨q, _, hq_eq⟩ := Finset.mem_image.mp hq_mem
    have hpq : p ≠ q := by
      intro heq
      have hval := congrArg (fun x : Fin k => x.val) (hp_eq.symm.trans (congrArg idxJ heq) |>.trans hq_eq)
      dsimp at hval
      omega
    let T₁ := transvection hpq (z - 1)
    let T₂ := transvection hpq.symm (1 : ℂ)
    let T₃ := transvection hpq (-1 : ℂ)
    have hE : (braidMatrix k j z).submatrix idxJ idxJ = T₁.1 * T₂.1 * T₃.1 := by
      ext r c
      rw [Matrix.submatrix_apply, mul_transvection_apply hpq (-1) (T₁.1 * T₂.1) r c,
        mul_transvection_apply hpq.symm (1 : ℂ) T₁.1 r c,
        mul_transvection_apply hpq.symm (1 : ℂ) T₁.1 r p]
      rw [transvection_coe_entry hpq (z - 1) r c, transvection_coe_entry hpq (z - 1) r q,
        transvection_coe_entry hpq (z - 1) r p]
      have hpv : (idxJ p).val = j - 1 := by rw [hp_eq]
      have hqv : (idxJ q).val = j := by rw [hq_eq]
      have hrv1 : (idxJ r).val + 1 = j ↔ r = p := by
        rw [← idxJ.injective.eq_iff, Fin.ext_iff, hpv]
        omega
      have hrv2 : (idxJ r).val + 1 = j + 1 ↔ r = q := by
        rw [← idxJ.injective.eq_iff, Fin.ext_iff, hqv]
        omega
      have hcv1 : (idxJ c).val + 1 = j ↔ c = p := by
        rw [← idxJ.injective.eq_iff, Fin.ext_iff, hpv]
        omega
      have hcv2 : (idxJ c).val + 1 = j + 1 ↔ c = q := by
        rw [← idxJ.injective.eq_iff, Fin.ext_iff, hqv]
        omega
      simp only [braidMatrix, hrv1, hrv2, hcv1, hcv2]
      by_cases hrp : r = p <;> by_cases hrq : r = q <;>
        by_cases hcp : c = p <;> by_cases hcq : c = q <;>
        simp [hrp, hrq, hcp, hcq, hpq, hpq.symm, Matrix.one_apply, idxJ.injective.eq_iff] <;> ring
    have hdetE : ((braidMatrix k j z).submatrix idxJ idxJ).det = 1 := by
      rw [hE, Matrix.det_mul, Matrix.det_mul, T₁.prop, T₂.prop, T₃.prop, mul_one, mul_one]
    change ((M * braidMatrix k j z).submatrix idxI idxJ).det = (M.submatrix idxI idxJ).det
    rw [hsub, Matrix.det_mul, hdetE, mul_one]
