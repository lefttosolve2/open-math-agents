import OMAStatements.S_mo_30976

namespace OMA.X_mo_30976

open Matrix OMA.S_mo_30976

private noncomputable def scale (n : ℕ) : ℝ := (n : ℝ)^2 / ((n : ℝ)^2 - 1)
private noncomputable def cut (n : ℕ) : ℝ := 2 / ((n : ℝ) + 1)
private noncomputable def lowScale (n : ℕ) : ℝ := scale n * (1 - cut n)

private theorem scale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < scale n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by positivity) (by nlinarith)

private theorem cut_pos (n : ℕ) : 0 < cut n := by
  unfold cut
  positivity

private theorem cut_lt_one {n : ℕ} (hn : 2 ≤ n) : cut n < 1 := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cut
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

private theorem lowScale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lowScale n :=
  mul_pos (scale_pos hn) (sub_pos.mpr (cut_lt_one hn))

private theorem swap_quadratic {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hs : S.IsHermitian) (x y : ι → ℝ) : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have ht : Sᵀ = S := (Matrix.isHermitian_iff_isSymm.mp hs).eq
  rw [← Matrix.dotProduct_transpose_mulVec S y x, ht]

private noncomputable def quad {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) (x : ι → ℝ) :=
  x ⬝ᵥ (S *ᵥ x)

private theorem quad_pos {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hs : S.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < quad S x := by
  simpa [quad] using hs.dotProduct_mulVec_pos hx

private theorem quad_nonneg {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hs : S.PosSemidef)
    (x : ι → ℝ) : 0 ≤ quad S x := by
  simpa [quad] using hs.dotProduct_mulVec_nonneg x

private theorem quadratic_cauchy {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hs : S.PosDef)
    (a x : ι → ℝ) (ha : a ≠ 0) :
    (a ⬝ᵥ (S *ᵥ x))^2 / quad S a ≤ quad S x := by
  let d := a ⬝ᵥ (S *ᵥ x)
  let c := d / quad S a
  have hp : 0 < quad S a := quad_pos hs ha
  have h := quad_nonneg hs.posSemidef (x - c • a)
  have he : quad S (x - c • a) = quad S x - d^2 / quad S a := by
    unfold quad at *
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [swap_quadratic hs.isHermitian x a]
    dsimp [c, d, quad]
    field_simp [hp.ne']
    ring
  linarith

private theorem act {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a x : Fin n → ℝ) :
    cutUpdate S a *ᵥ x =
      scale n • (S *ᵥ x - ((cut n / quad S a) * (a ⬝ᵥ (S *ᵥ x))) • (S *ᵥ a)) := by
  simp only [cutUpdate, scale, cut, quad, smul_mulVec, sub_mulVec, ← mulVec_mulVec,
    vecMulVec_mulVec, mulVec_smul, op_smul_eq_smul, smul_smul]

private theorem cut_selfAdjoint {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hs : S.IsHermitian) (a : Fin n → ℝ) : (cutUpdate S a).IsHermitian := by
  have hv : (vecMulVec a a).IsHermitian := by
    ext i j
    simp [vecMulVec, mul_comm]
  have hh : (S * vecMulVec a a * S).IsHermitian := by
    simpa only [hs.eq] using isHermitian_conjTranspose_mul_mul S hv
  exact (hs.sub (hh.smul (by simp [IsSelfAdjoint]))).smul (by simp [IsSelfAdjoint])

private theorem quad_cut {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hs : S.IsHermitian) (a x : Fin n → ℝ) :
    quad (cutUpdate S a) x =
      scale n * (quad S x - cut n * ((a ⬝ᵥ (S *ᵥ x))^2 / quad S a)) := by
  unfold quad at ⊢
  rw [act, dotProduct_smul, dotProduct_sub, dotProduct_smul, swap_quadratic hs x a]
  simp only [smul_eq_mul, quad]
  ring

private theorem cut_quad_bounds {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hs : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (x : Fin n → ℝ) :
    lowScale n * quad S x ≤ quad (cutUpdate S a) x ∧
      quad (cutUpdate S a) x ≤ scale n * quad S x := by
  rw [quad_cut hs.isHermitian, lowScale, mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (scale_pos hn).le
    have hc := mul_le_mul_of_nonneg_left (quadratic_cauchy hs a x ha) (cut_pos n).le
    linarith
  · apply mul_le_mul_of_nonneg_left _ (scale_pos hn).le
    have hd : 0 ≤ (a ⬝ᵥ (S *ᵥ x))^2 / quad S a :=
      div_nonneg (sq_nonneg _) (quad_pos hs ha).le
    exact sub_le_self _ (mul_nonneg (cut_pos n).le hd)

private theorem cut_posDef {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hs : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) : (cutUpdate S a).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (cut_selfAdjoint hs.isHermitian a) fun x hx => ?_
  have h := (mul_pos (lowScale_pos hn) (quad_pos hs hx)).trans_le (cut_quad_bounds hn hs ha x).1
  simpa [quad] using h

private theorem spectrum_finite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (spectrum ℝ A).Finite := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact Set.finite_range _

private theorem spectrum_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (spectrum ℝ A).Nonempty := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

private theorem diag_selfAdjoint {ι : Type*} [DecidableEq ι] (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ)).IsHermitian :=
  isHermitian_one.smul (by simp [IsSelfAdjoint])

private theorem min_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    sInf (spectrum ℝ A) * (x ⬝ᵥ x) ≤ quad A x := by
  let c := sInf (spectrum ℝ A)
  let B := A - c • 1
  have hB : B.IsHermitian := hA.sub (diag_selfAdjoint c)
  have hpsd : B.PosSemidef := by
    apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let r := hB.eigenvalues i
    have hr : r ∈ spectrum ℝ B := hB.eigenvalues_mem_spectrum_real i
    have hmem : r + c ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff] at hr ⊢
      convert hr using 2
      simp only [B, map_add, Algebra.algebraMap_eq_smul_one]
      abel
    have hle : c ≤ r + c := csInf_le (spectrum_finite hA).bddBelow hmem
    change 0 ≤ r
    linarith
  have hq := quad_nonneg hpsd x
  simp only [B, quad, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hq
  exact sub_nonneg.mp hq

private theorem max_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    quad A x ≤ sSup (spectrum ℝ A) * (x ⬝ᵥ x) := by
  let c := sSup (spectrum ℝ A)
  let B := c • 1 - A
  have hB : B.IsHermitian := (diag_selfAdjoint c).sub hA
  have hpsd : B.PosSemidef := by
    apply hB.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let r := hB.eigenvalues i
    have hr : r ∈ spectrum ℝ B := hB.eigenvalues_mem_spectrum_real i
    have hmem : c - r ∈ spectrum ℝ A := by
      rw [spectrum.mem_iff] at hr ⊢
      intro hh
      apply hr
      have hneg := hh.neg
      convert hneg using 2
      simp only [B, map_sub, Algebra.algebraMap_eq_smul_one]
      abel
    have hle : c - r ≤ c := le_csSup (spectrum_finite hA).bddAbove hmem
    change 0 ≤ r
    linarith
  have hq := quad_nonneg hpsd x
  simp only [B, quad, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hq
  exact sub_nonneg.mp hq

private theorem cut_spectrum_bounds {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hs : S.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) :
    lowScale n * sInf (spectrum ℝ S) ≤ sInf (spectrum ℝ (cutUpdate S a)) ∧
    sSup (spectrum ℝ (cutUpdate S a)) ≤ scale n * sSup (spectrum ℝ S) := by
  let B := cutUpdate S a
  have hB : B.IsHermitian := cut_selfAdjoint hs.isHermitian a
  have hvec (i : Fin n) :
      let x : Fin n → ℝ := hB.eigenvectorBasis i
      0 < x ⬝ᵥ x ∧ quad B x = hB.eigenvalues i * (x ⬝ᵥ x) := by
    dsimp
    constructor
    · have hx := (WithLp.ofLp_eq_zero 2).ne.2
          (hB.eigenvectorBasis.orthonormal.ne_zero i)
      simpa using dotProduct_star_self_pos_iff.mpr hx
    · unfold quad
      rw [hB.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
  constructor
  · apply le_csInf (spectrum_nonempty hB)
    rw [hB.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    let x : Fin n → ℝ := hB.eigenvectorBasis i
    have h₁ := mul_le_mul_of_nonneg_left (min_quad hs.isHermitian x) (lowScale_pos hn).le
    have h₂ := h₁.trans (cut_quad_bounds hn hs ha x).1
    rw [← mul_assoc, (hvec i).2] at h₂
    exact (mul_le_mul_iff_of_pos_right (hvec i).1).mp h₂
  · apply csSup_le (spectrum_nonempty hB)
    rw [hB.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    let x : Fin n → ℝ := hB.eigenvectorBasis i
    have h₁ := mul_le_mul_of_nonneg_left (max_quad hs.isHermitian x) (scale_pos hn).le
    have h₂ := (cut_quad_bounds hn hs ha x).2.trans h₁
    rw [← mul_assoc, (hvec i).2] at h₂
    exact (mul_le_mul_iff_of_pos_right (hvec i).1).mp h₂

private theorem min_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < sInf (spectrum ℝ A) := by
  have h := (spectrum_finite hA.isHermitian).isCompact.sInf_mem (spectrum_nonempty hA.isHermitian)
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at h ⊢
  obtain ⟨i, hi⟩ := h
  rw [← hi]
  exact hA.eigenvalues_pos i

private theorem max_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : 0 < sSup (spectrum ℝ A) := by
  have h := (spectrum_finite hA.isHermitian).isCompact.sSup_mem (spectrum_nonempty hA.isHermitian)
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at h ⊢
  obtain ⟨i, hi⟩ := h
  rw [← hi]
  exact hA.eigenvalues_pos i

private theorem shape_bounds {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hs : S.PosDef) {a : ℕ → Fin n → ℝ}
    (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    (shape S a k).PosDef ∧
      lowScale n ^ k * sInf (spectrum ℝ S) ≤ sInf (spectrum ℝ (shape S a k)) ∧
      sSup (spectrum ℝ (shape S a k)) ≤ scale n ^ k * sSup (spectrum ℝ S) := by
  induction k with
  | zero => simpa [shape] using hs
  | succ k ih =>
    rw [shape]
    have h := cut_spectrum_bounds hn ih.1 (ha k)
    refine ⟨cut_posDef hn ih.1 (ha k), ?_, ?_⟩
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih.2.1 (lowScale_pos hn).le).trans h.1
    · rw [pow_succ', mul_assoc]
      exact h.2.trans (mul_le_mul_of_nonneg_left ih.2.2 (scale_pos hn).le)

private theorem ratio {n : ℕ} (hn : 2 ≤ n) :
    scale n / lowScale n = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) + 1 ≠ 0 := by positivity
  have hm : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [lowScale, div_mul_eq_div_div, div_self (scale_pos hn).ne']
  have hc : 1 - cut n ≠ 0 := sub_ne_zero.mpr (cut_lt_one hn).ne'
  apply (div_eq_div_iff hc hm).mpr
  unfold cut
  field_simp [hp]
  ring

private theorem cut_fixed {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hs : S.PosDef)
    {a : Fin n → ℝ} (ha : a ≠ 0) : cutUpdate S a *ᵥ a = lowScale n • (S *ᵥ a) := by
  have hc : (cut n / quad S a) * (a ⬝ᵥ (S *ᵥ a)) = cut n :=
    div_mul_cancel₀ _ (quad_pos hs ha).ne'
  have hf : S *ᵥ a - cut n • (S *ᵥ a) = (1 - cut n) • (S *ᵥ a) := by
    rw [sub_smul, one_smul]
  rw [act, hc, hf, smul_smul, lowScale]

private theorem cut_perp {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {a z : Fin n → ℝ}
    (h : a ⬝ᵥ (S *ᵥ z) = 0) : cutUpdate S a *ᵥ z = scale n • (S *ᵥ z) := by
  rw [act, h, mul_zero, zero_smul, sub_zero]

private theorem eig_mem {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    {z : Fin n → ℝ} (hz : z ≠ 0) {c : ℝ} (h : S *ᵥ z = c • z) : c ∈ spectrum ℝ S := by
  rw [← spectrum_toLin']
  have hv : Module.End.HasEigenvector S.toLin' c z :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using h), hz⟩
  exact (Module.End.hasEigenvalue_of_hasEigenvector hv).mem_spectrum

private theorem exists_perp {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) :
    ∃ z : Fin n → ℝ, z ≠ 0 ∧ a ⬝ᵥ z = 0 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨j, hj⟩ := exists_ne i
  let z : Fin n → ℝ := (a i) • Pi.single j 1 - (a j) • Pi.single i 1
  refine ⟨z, ?_, ?_⟩
  · intro hz
    apply hi
    have hh := congrFun hz j
    simpa [z, Pi.single_eq_of_ne hj] using hh
  · simp only [z, dotProduct_sub, dotProduct_smul, dotProduct_single_one, smul_eq_mul]
    ring

private theorem fixed_eigenvectors {n : ℕ} [Nonempty (Fin n)] (hn : 2 ≤ n)
    {a z : Fin n → ℝ} (ha : a ≠ 0) (hz : a ⬝ᵥ z = 0) (k : ℕ) :
    shape 1 (fun _ => a) k *ᵥ a = lowScale n ^ k • a ∧
      shape 1 (fun _ => a) k *ᵥ z = scale n ^ k • z := by
  induction k with
  | zero => simp [shape]
  | succ k ih =>
    have hpos := (shape_bounds hn (S := (1 : Matrix (Fin n) (Fin n) ℝ))
      PosDef.one (a := fun _ => a) (fun _ => ha) k).1
    have hp : a ⬝ᵥ (shape 1 (fun _ => a) k *ᵥ z) = 0 := by
      rw [ih.2, dotProduct_smul, hz, smul_zero]
    constructor
    · rw [shape, cut_fixed hpos ha, ih.1, smul_smul, pow_succ']
    · rw [shape, cut_perp hp, ih.2, smul_smul, pow_succ']

private theorem spectrum_identity {n : ℕ} [Nonempty (Fin n)] :
    spectrum ℝ (1 : Matrix (Fin n) (Fin n) ℝ) = {1} := by
  rw [← Matrix.diagonal_one, spectrum_diagonal]
  ext x
  simp

theorem result : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro S hs a ha k
    have h := shape_bounds hn hs ha k
    have hd := mul_pos (pow_pos (lowScale_pos hn) k) (min_pos hs)
    unfold condNum
    calc
      _ ≤ (scale n ^ k * sSup (spectrum ℝ S)) /
          (lowScale n ^ k * sInf (spectrum ℝ S)) :=
        div_le_div₀ (mul_nonneg (pow_nonneg (scale_pos hn).le _) (max_pos hs).le) h.2.2 hd h.2.1
      _ = _ := by rw [mul_div_mul_comm, ← div_pow, ratio hn]
  · intro a ha k
    obtain ⟨z, hz, hp⟩ := exists_perp hn ha
    have hv := fixed_eigenvectors hn ha hp k
    have hb := shape_bounds hn (S := (1 : Matrix (Fin n) (Fin n) ℝ))
      PosDef.one (a := fun _ => a) (fun _ => ha) k
    have hmin := csInf_le (spectrum_finite hb.1.isHermitian).bddBelow (eig_mem ha hv.1)
    have hmax := le_csSup (spectrum_finite hb.1.isHermitian).bddAbove (eig_mem hz hv.2)
    rw [spectrum_identity] at hb
    have h₁ : sInf (spectrum ℝ (shape 1 (fun _ => a) k)) = lowScale n ^ k :=
      le_antisymm hmin (by simpa using hb.2.1)
    have h₂ : sSup (spectrum ℝ (shape 1 (fun _ => a) k)) = scale n ^ k :=
      le_antisymm (by simpa using hb.2.2) hmax
    rw [condNum, h₁, h₂, ← div_pow, ratio hn]

end OMA.X_mo_30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main := OMA.X_mo_30976.result
