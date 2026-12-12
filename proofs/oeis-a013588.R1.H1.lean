import OMAReductions.R_oeis_a013588_R1

-- Step oeis-a013588.R1.H1, hypothesis H1 of reduction oeis-a013588.R1
-- Credit: @dywsy21

/-!
For each binary order n we exhibit one missing value g and one larger determinant d.
We use the classical bordering transformation to pass to sign matrices of order
m = n + 1. The positive witnesses use triangular elimination certificates.

For the exclusions, write G for the Gram matrix of the sign matrix. Its determinant
would be (2^n g)^2. We use different kinds of rigidity according to m.

* At m = 8 and 12, a nonzero off-diagonal entry gives a two-row loss in Hadamard's
  bound. At m = 13 we use a quantitative Barba inequality. Reducing one diagonal
  entry and taking its Schur complement gives an induction with an explicit gap.
  At m = 10 and 14 this applies to the two row classes of the Ehlich-Wojtas bound.
* At m = 9, oddness of g gives a perfect matching in a bordered matrix over the
  field of two elements. The matching supplies two four-row blocks to which
  Fischer's inequality applies.
* At m = 11 and 15, sign normalization gives G = a I + 4 C - J, where a = m - 3,
  C is integral with diagonal 1 and J is all ones. The choice of g excludes two
  rows of C agreeing outside their two diagonal positions when their common entry
  is 0 or 1. A one-row Schur complement bounds each off-diagonal sum of squares dᵢ.
  We estimate log det using a cubic majorant on the spectrum of C, with different
  coefficients at each row, and handle J by a rank-one determinant formula.
  The first three local moments are controlled by the entries of C and C².
  Summing a finite table of inequalities over the pairs of rows gives a strict
  contradiction. All table checks and bounds on logarithms are proved below.

For background on the sign-matrix orders and the order-15 witness see
W. P. Orrick, The maximal {-1,1}-determinant of order 15, arXiv:math/0401179.
-/

open Matrix OMA.S_oeis_a013588
namespace SmallDet

-- Determinant comparison and a quantitative Fischer inequality

section
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α]

lemma pd_of_det {A : Matrix ι ι ℝ} (h : A.PosSemidef) (hd : 0 < A.det) :
    A.PosDef :=
  h.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne'))

lemma det_shift {A : Matrix ι ι ℝ} (h : A.PosSemidef) : 1 ≤ (1 + A).det := by
  let U := h.1.eigenvectorUnitary
  have he : 1 + A = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
      (diagonal (fun i => 1 + h.1.eigenvalues i)) := by
    rw [← diagonal_add (fun _ => (1 : ℝ)) h.1.eigenvalues, diagonal_one, map_add, map_one]
    congr 1
    exact h.1.spectral_theorem
  rw [he, Unitary.conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm,
    ← det_mul, U.2.2, det_one, one_mul, det_diagonal]
  exact Finset.one_le_prod fun i _ => le_add_of_nonneg_right (h.eigenvalues_nonneg i)

open scoped MatrixOrder in
lemma det_mono {A D : Matrix ι ι ℝ} (hA : A.PosSemidef) (h : (D - A).PosSemidef) :
    A.det ≤ D.det := by
  rcases hA.det_nonneg.eq_or_lt with hz | hz
  · have hD := h.add hA
    rw [sub_add_cancel] at hD
    exact hz ▸ hD.det_nonneg
  have hp := pd_of_det hA hz
  let := hp.isUnit.invertible
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [star_eq_conjTranspose] at hC
  have he : D = A * (1 + A⁻¹ * Cᴴ * C) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.one_mul, ← hC, add_sub_cancel]
  rw [he, det_mul, det_one_add_mul_comm, ← Matrix.mul_assoc]
  exact le_mul_of_one_le_right hz.le (det_shift (hp.inv.posSemidef.mul_mul_conjTranspose_same C))

end

lemma block_eq {ι κ α : Type} (G : Matrix α α ℝ) (hp : G.PosDef) (e : ι ⊕ κ ≃ α) :
    G.submatrix e e = fromBlocks
      (G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) (G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))
      (G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr))ᴴ (G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) := by
  ext (i | i) (j | j)
  · rfl
  · rfl
  · exact (hp.1.apply _ _).symm
  · rfl

section
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α]

lemma fischer {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {B : Matrix ι κ ℝ}
    (h : (fromBlocks A B Bᴴ D).PosDef) :
    (fromBlocks A B Bᴴ D).det ≤ A.det * D.det := by
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  let := hA.isUnit.invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  refine mul_le_mul_of_nonneg_left (det_mono ((PosDef.fromBlocks₁₁ B D hA).mp h.posSemidef) ?_)
    hA.det_pos.le
  rw [sub_sub_cancel]
  exact hA.inv.posSemidef.conjTranspose_mul_mul_same B

lemma fischer_sub (G : Matrix α α ℝ) (hp : G.PosDef) (e : ι ⊕ κ ≃ α) :
    G.det ≤ (G.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).det *
      (G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  have hs := hp.submatrix e.injective
  rw [block_eq G hp e] at hs
  rw [← det_submatrix_equiv_self e G, block_eq G hp e]
  exact fischer hs

end

lemma restrict_schur {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype α] [DecidableEq α] {A : Matrix ι ι ℝ} (hA : A.PosDef) (B : Matrix ι κ ℝ)
    {f : α → ι} (hf : Function.Injective f) :
    (Bᴴ * A⁻¹ * B - (B.submatrix f id)ᴴ * (A.submatrix f f)⁻¹ * (B.submatrix f id)).PosSemidef := by
  let := hA.isUnit.invertible
  have hp := hA.submatrix hf
  let := hp.isUnit.invertible
  let C := Bᴴ * A⁻¹ * B
  have h : (fromBlocks A B Bᴴ C).PosSemidef := by
    rw [PosDef.fromBlocks₁₁ B C hA]
    exact sub_self C ▸ PosSemidef.zero
  have hh := h.submatrix (Sum.map f (id : κ → κ))
  apply (PosDef.fromBlocks₁₁ (B.submatrix f id) C hp).mp
  have he : fromBlocks (A.submatrix f f) (B.submatrix f id) (B.submatrix f id)ᴴ C =
      (fromBlocks A B Bᴴ C).submatrix (Sum.map f id) (Sum.map f id) := by
    ext (i | i) (j | j) <;> rfl
  rw [he]
  exact hh

section
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α]

lemma fischer_restrict {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {B : Matrix ι κ ℝ}
    (h : (fromBlocks A B Bᴴ D).PosDef) {f : α → ι} (hf : Function.Injective f) :
    (fromBlocks A B Bᴴ D).det * (A.submatrix f f).det ≤
      A.det * (fromBlocks (A.submatrix f f) (B.submatrix f id) (B.submatrix f id)ᴴ D).det := by
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  let := hA.isUnit.invertible
  have hp := hA.submatrix hf
  let := hp.isUnit.invertible
  rw [det_fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv, invOf_eq_nonsing_inv,
    mul_right_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (det_mono ((PosDef.fromBlocks₁₁ B D hA).mp h.posSemidef) ?_) hp.det_pos.le) hA.det_pos.le
  rw [sub_sub_sub_cancel_left]
  exact restrict_schur hA B hf

lemma det_swap (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) :
    (fromBlocks A B Bᴴ D).det = (fromBlocks D Bᴴ B A).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumComm κ ι)]
  congr 1
  ext (i | i) (j | j) <;> rfl

lemma fischer_entry {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {B : Matrix ι κ ℝ}
    (h : (fromBlocks A B Bᴴ D).PosDef) (i : ι) (j : κ) :
    (fromBlocks A B Bᴴ D).det * A i i * D j j ≤
      A.det * D.det * (A i i * D j j - (B i j)^2) := by
  let f : Fin 1 → ι := fun _ => i
  let g : Fin 1 → κ := fun _ => j
  let T := A.submatrix f f
  let W := B.submatrix f id
  have hA : A.PosDef := h.submatrix Sum.inl_injective
  have hD : D.PosDef := h.submatrix Sum.inr_injective
  have hf : Function.Injective f := Function.injective_of_subsingleton f
  have hg : Function.Injective g := Function.injective_of_subsingleton g
  have hfst := fischer_restrict h hf
  rw [det_fin_one, det_swap T W D, ← conjTranspose_conjTranspose W] at hfst
  have hp : (fromBlocks D Wᴴ Wᴴᴴ T).PosDef := by
    let e : κ ⊕ Fin 1 → ι ⊕ κ := Sum.elim Sum.inr (Sum.inl ∘ f)
    have he : Function.Injective e := by
      rintro (x | x) (y | y) hxy <;> simp [e] at hxy ⊢
      · exact hxy
      · exact hf hxy
    have heq : fromBlocks D Wᴴ Wᴴᴴ T =
        (fromBlocks A B Bᴴ D).submatrix e e := by
      rw [conjTranspose_conjTranspose]
      ext (x | x) (y | y) <;> rfl
    rw [heq]
    exact h.submatrix he
  have hsnd := fischer_restrict hp hg
  have htwo : (fromBlocks (D.submatrix g g) (Wᴴ.submatrix g id)
      (Wᴴ.submatrix g id)ᴴ T).det = A i i * D j j - (B i j)^2 := by
    rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 1)).symm,
      Matrix.det_fin_two]
    change D j j * A i i - star (B i j) * star (star (B i j)) = _
    simp [sq, mul_comm]
  rw [htwo, det_fin_one] at hsnd
  calc
    _ ≤ A.det * ((fromBlocks D Wᴴ Wᴴᴴ T).det * D j j) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfst hD.diag_pos.le
    _ ≤ _ := by
      rw [mul_assoc A.det D.det]
      exact mul_le_mul_of_nonneg_left hsnd hA.det_pos.le

end

-- Diagonal and two-row losses, and the Barba induction

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- AM-GM on the eigenvalues, in a form that also covers the empty matrix.
lemma det_trace {A : Matrix ι ι ℝ} (hp : A.PosSemidef)
    {x : ℝ} (hx : 0 < x) (ht : A.trace ≤ Fintype.card ι * x) :
    A.det ≤ x ^ Fintype.card ι := by
  have he : A.det = ∏ i, hp.1.eigenvalues i := by
    simpa using hp.1.det_eq_prod_eigenvalues
  have hs : A.trace = ∑ i, hp.1.eigenvalues i := by
    simpa using hp.1.trace_eq_sum_eigenvalues
  have hb : ∑ i, (hp.1.eigenvalues i / x - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← hs]
    simpa using sub_nonpos.mpr ((div_le_iff₀ hx).mpr ht)
  rw [← div_le_one (by positivity), he, ← Finset.card_univ (α := ι), ← Finset.prod_const,
    ← Finset.prod_div_distrib]
  calc
    _ ≤ ∏ i, Real.exp (hp.1.eigenvalues i / x - 1) := by
      refine Finset.prod_le_prod (fun i _ => div_nonneg (hp.eigenvalues_nonneg i) hx.le) ?_
      intro i _
      simpa using Real.add_one_le_exp (hp.1.eigenvalues i / x - 1)
    _ ≤ 1 := by rw [← Real.exp_sum]; exact Real.exp_le_one_iff.mpr hb

lemma det_unit {A : Matrix ι ι ℝ} (hp : A.PosDef) (hd : ∀ i, A i i ≤ 1) :
    A.det ≤ 1 := by
  have ht : A.trace ≤ (Fintype.card ι : ℝ) * 1 := by
    simpa [Matrix.trace, Matrix.diag] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i))
  simpa using det_trace hp.posSemidef one_pos ht

lemma det_unit_diag {A : Matrix ι ι ℝ} (hp : A.PosDef) (hd : ∀ i, A i i ≤ 1)
    (i : ι) : A.det ≤ A i i := by
  let e : {j // j ≠ i} ⊕ Unit ≃ ι := Equiv.subtypeNeSumPUnit i
  have h := fischer_sub A hp e
  rw [det_unique (n := Unit)] at h
  exact h.trans (mul_le_of_le_one_left hp.diag_pos.le
    (det_unit (hp.submatrix (e.injective.comp Sum.inl_injective)) (fun k => hd _)))

lemma det_unit_pair {A : Matrix ι ι ℝ} (hp : A.PosDef) (hd : ∀ i, A i i = 1)
    {i j : ι} (hij : i ≠ j) : A.det ≤ 1 - (A i j)^2 := by
  let e : {k // k ≠ j} ⊕ Unit ≃ ι := Equiv.subtypeNeSumPUnit j
  have hh := hp.submatrix e.injective
  rw [block_eq A hp e] at hh
  have h := fischer_entry hh ⟨i,hij⟩ ()
  rw [← block_eq A hp e, det_submatrix_equiv_self, det_unique (n := Unit)] at h
  simp only [submatrix_apply, hd, mul_one] at h
  have hle := det_unit (hp.submatrix (e.injective.comp Sum.inl_injective))
    (fun k => (hd _).le)
  have hnon := (hp.submatrix (e.injective.comp Sum.inl_injective)).det_pos
  have hpos := pos_of_mul_pos_right (hp.det_pos.trans_le h) hnon.le
  exact h.trans (mul_le_of_le_one_left hpos.le hle)

lemma det_unit_gap {A : Matrix ι ι ℝ} (hp : A.PosDef) (hd : ∀ i, A i i = 1)
    {r : ℝ} (hoff : ∀ i j, i ≠ j → A i j = 0 ∨ r ≤ (A i j)^2) :
    A.det = 1 ∨ A.det ≤ 1 - r := by
  by_cases hz : ∀ i j, i ≠ j → A i j = 0
  · left
    have he : A = 1 := by
      ext i j
      by_cases h : i = j
      · subst j; simp [hd]
      · simp [hz i j h, h]
    rw [he, det_one]
  · push Not at hz
    obtain ⟨i, j, hij, hn⟩ := hz
    exact Or.inr ((det_unit_pair hp hd hij).trans
      (sub_le_sub_left ((hoff i j hij).resolve_left hn) _))

lemma corner_schur (A : Matrix ι ι ℝ) (v : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    let V : Matrix ι Unit ℝ := Matrix.of fun i _ => v i
    let T : Matrix Unit Unit ℝ := t • (1 : Matrix Unit Unit ℝ)
    let Q : Matrix ι ι ℝ := Matrix.of fun i j => A i j - v i * v j / t
    (fromBlocks A V Vᴴ T).det = t * Q.det ∧
      ((fromBlocks A V Vᴴ T).PosSemidef ↔ Q.PosSemidef) := by
  intro V T Q
  have hT : T.PosDef := PosDef.one.smul ht
  let := hT.isUnit.invertible
  let := (isUnit_iff_ne_zero.mpr ht.ne').invertible
  have hi : T⁻¹ = t⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    rw [show T = t • (1 : Matrix Unit Unit ℝ) from rfl, Matrix.inv_smul _ t
      (by rw [det_one]; exact isUnit_one), invOf_eq_inv, inv_one]
  have he : A - V * T⁻¹ * Vᴴ = Q := by
    rw [hi]
    ext i j
    simp [Q, V, Matrix.mul_apply, div_eq_mul_inv]
    ring
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, PosDef.fromBlocks₂₂ A V hT, he,
    det_unique (n := Unit)]
  simp [T]

lemma corner_affine {A : Matrix ι ι ℝ} (hp : A.PosDef) (v : ι → ℝ) (t : ℝ) :
    let V : Matrix ι Unit ℝ := Matrix.of fun i _ => v i
    let T : ℝ → Matrix Unit Unit ℝ := fun x => x • (1 : Matrix Unit Unit ℝ)
    (fromBlocks A V Vᴴ (T (1+t))).det = A.det + (fromBlocks A V Vᴴ (T t)).det ∧
      (0 < (fromBlocks A V Vᴴ (T t)).det → (fromBlocks A V Vᴴ (T t)).PosSemidef) := by
  intro V T
  let := hp.isUnit.invertible
  rw [det_fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    PosDef.fromBlocks₁₁ V (T t) hp, det_unique (n := Unit), det_unique (n := Unit)]
  constructor
  · simp [T]
    ring
  · intro h
    have hpos := pos_of_mul_pos_right h hp.det_pos.le
    let H := T t - Vᴴ * A⁻¹ * V
    have hD : H = diagonal (fun _ => H default default) := by
      ext i j
      rw [Subsingleton.elim i default, Subsingleton.elim j default, diagonal_apply_eq]
    change H.PosSemidef
    rw [hD]
    exact PosSemidef.diagonal (fun _ => hpos.le)

-- Shift a diagonal entry from 1+t down to t. The resulting Schur
-- complement has diagonal at most 1, with a quantitative gap unless its
-- entries fit the equality pattern.
lemma det_corner_gap (A : Matrix ι ι ℝ) (hp : A.PosDef) (v : ι → ℝ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hd : ∀ i, A i i = 1+t)
    (hoff : ∀ i j, i ≠ j → A i j = t ∨ A i j = -t ∨ 3*t ≤ A i j ∨ A i j ≤ -(3*t))
    (hv : ∀ i, v i = t ∨ v i = -t ∨ 3*t ≤ v i ∨ v i ≤ -(3*t)) :
    let V : Matrix ι Unit ℝ := Matrix.of fun i _ => v i
    let T := (1+t) • (1 : Matrix Unit Unit ℝ)
    (fromBlocks A V Vᴴ T).det = A.det + t ∨
      (fromBlocks A V Vᴴ T).det ≤ A.det + t - 4*t^3 := by
  intro V T
  let T' := t • (1 : Matrix Unit Unit ℝ)
  let Q : Matrix ι ι ℝ := Matrix.of fun i j => A i j - v i * v j / t
  obtain ⟨h1,h2⟩ := corner_affine hp v t
  obtain ⟨h3,h4⟩ := corner_schur A v ht
  change (fromBlocks A V Vᴴ T).det = A.det + (fromBlocks A V Vᴴ T').det at h1
  change (fromBlocks A V Vᴴ T').det = t * Q.det at h3
  rw [h1, h3]
  rcases le_or_gt Q.det 0 with h | h
  · right
    have h0 : 4*t^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h0 ht.le]
  have hpQ : Q.PosDef := pd_of_det (h4.mp (h2 (h3.symm ▸ mul_pos ht h))) h
  have hlarge (i : ι) (hi : 3*t ≤ v i ∨ v i ≤ -(3*t)) : Q i i ≤ 1 - 4*t^2 := by
    have hs : 9*t^2 ≤ v i * v i := by
      rcases hi with hi | hi
      · nlinarith [mul_self_le_mul_self (show 0 ≤ 3*t by positivity) hi]
      · nlinarith [mul_self_le_mul_self (show 0 ≤ 3*t by positivity) (show 3*t ≤ -v i by linarith)]
    have he : 9*t ≤ v i * v i / t := (le_div_iff₀ ht).mpr (by nlinarith)
    change A i i - v i * v i / t ≤ _
    rw [hd]
    nlinarith
  have hone (i : ι) (hi : v i = t ∨ v i = -t) : Q i i = 1 := by
    change A i i - v i * v i / t = _
    rcases hi with hi | hi <;> rw [hd, hi] <;> field_simp <;> ring
  have hgap : Q.det = 1 ∨ Q.det ≤ 1 - 4*t^2 := by
    by_cases small : ∀ i, v i = t ∨ v i = -t
    · apply det_unit_gap hpQ (fun i => hone i (small i))
      intro i j hij
      have hm : v i * v j / t = t ∨ v i * v j / t = -t := by
        rcases small i with hi | hi <;> rcases small j with hj | hj <;>
          rw [hi,hj] <;> simp [ht.ne', neg_div]
      have aux (x : ℝ) (hx : x = 0 ∨ 2*t ≤ x ∨ x ≤ -(2*t)) :
          x = 0 ∨ 4*t^2 ≤ x^2 := by
        rcases hx with h | h | h
        · exact Or.inl h
        · exact Or.inr (by
            nlinarith [mul_self_le_mul_self (show 0 ≤ 2*t by positivity) h])
        · exact Or.inr (by
            nlinarith [mul_self_le_mul_self (show 0 ≤ 2*t by positivity)
              (show 2*t ≤ -x by linarith)])
      apply aux
      change A i j - v i * v j / t = 0 ∨ 2*t ≤ A i j - v i * v j / t ∨
        A i j - v i * v j / t ≤ -(2*t)
      rcases hm with hm | hm <;> rw [hm] <;>
        rcases hoff i j hij with h | h | h | h <;> grind
    · right
      have hle (i : ι) : Q i i ≤ 1 := by
        rcases hv i with hi | hi | hi
        · exact (hone i (Or.inl hi)).le
        · exact (hone i (Or.inr hi)).le
        · exact (hlarge i hi).trans (by nlinarith)
      push Not at small
      obtain ⟨i,hi,hi'⟩ := small
      exact (det_unit_diag hpQ hle i).trans (hlarge i (((hv i).resolve_left hi).resolve_left hi'))
  rcases hgap with he | he
  · left; rw [he, mul_one]
  · right; linarith [mul_le_mul_of_nonneg_left he ht.le]

lemma barba_gap {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (A : Matrix ι ι ℝ) (hp : A.PosDef)
    (hd : ∀ i, A i i = 1+t)
    (hoff : ∀ i j, i ≠ j → A i j = t ∨ A i j = -t ∨ 3*t ≤ A i j ∨ A i j ≤ -(3*t)) :
    A.det = 1 + Fintype.card ι * t ∨ A.det ≤ 1 + Fintype.card ι * t - 4*t^3 := by
  generalize hn : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    left
    rw [det_eq_one_of_card_eq_zero hn]
    norm_num
  | succ n ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (hn.symm ▸ Nat.succ_pos n : 0 < Fintype.card ι)
    let e : {j // j ≠ i} ⊕ Unit ≃ ι := Equiv.subtypeNeSumPUnit i
    let R := A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    let v : {j // j ≠ i} → ℝ := fun j => A j.val i
    have hR : R.PosDef := hp.submatrix (e.injective.comp Sum.inl_injective)
    have hrd (j) : R j j = 1+t := hd _
    have hro (j k) (hjk : j ≠ k) : R j k = t ∨ R j k = -t ∨ 3*t ≤ R j k ∨ R j k ≤ -(3*t) :=
      hoff j.val k.val (fun h => hjk (Subtype.ext h))
    have hcard : Fintype.card {j // j ≠ i} = n := by
      have hc := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_unit, hn] at hc
      omega
    have hminor := ih R hR hrd hro hcard
    have step := det_corner_gap R hR v ht ht' hrd hro (fun j => hoff j.val i j.property)
    have ht1 : (A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) =
        (1+t) • (1 : Matrix Unit Unit ℝ) := by
      ext j k
      rw [Subsingleton.elim j k, submatrix_apply, hd, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have heq : A.det = (fromBlocks R (Matrix.of fun j (_ : Unit) => v j)
        (Matrix.of fun j (_ : Unit) => v j)ᴴ ((1+t) • (1 : Matrix Unit Unit ℝ))).det := by
      rw [← det_submatrix_equiv_self e A, block_eq A hp e, ht1]
      rfl
    rw [heq]
    dsimp only at step
    push_cast
    rcases hminor with hm | hm <;> rcases step with hs | hs
    · left; linarith
    all_goals right; linarith [show 0 < t^3 by positivity]

end

-- Binary matrices and integral Gram matrices

-- Bordering as in the parent reduction by @RGerhardt-Pressmind.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a013588.R1.lean (via LTS Wiki)
private lemma border {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ B.det^2 = (2^n * M.det)^2 := by
  let U : Matrix (Fin 1) (Fin n) ℤ := fun _ _ => 1
  let V : Matrix (Fin n) (Fin 1) ℤ := fun _ _ => 1
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => 1-2*M i j
  let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W
  let e : (Fin 1 ⊕ Fin n) ≃ Fin (n+1) := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨B.reindex e e, ?_, ?_⟩
  · intro i j
    change B (e.symm i) (e.symm j) = 1 ∨ B (e.symm i) (e.symm j) = -1
    generalize e.symm i = ii
    generalize e.symm j = jj
    rcases ii with a | a <;> rcases jj with c | c
    · exact Or.inl (by simp [B, one_apply, Subsingleton.elim a c])
    · exact Or.inl rfl
    · exact Or.inl rfl
    · change 1-2*M a c = 1 ∨ 1-2*M a c = -1
      rcases hM a c with h | h <;> norm_num [h]
  · have hw : W - V*U = (-2 : ℤ) • M := by
      ext i j
      change 1-2*M i j - (∑ _ : Fin 1, (1:ℤ)*1) = (-2:ℤ)*M i j
      simp
    simp only [Matrix.det_reindex_self, B, det_fromBlocks_one₁₁, hw, det_smul, Fintype.card_fin]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
    norm_num

-- For odd order choose row signs to make the row sums congruent modulo 4.
lemma normal_signs {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    ∃ A : Matrix (Fin m) (Fin m) ℤ, (∀ i j, A i j = 1 ∨ A i j = -1) ∧
      A.det ^ 2 = B.det ^ 2 ∧
      (∀ i, (∑ k, A i k) % 2 = (m : ℤ) % 2) ∧
      ((m : ℤ) % 2 = 1 → ∀ i, (∑ k, A i k) % 4 = (m : ℤ) % 4) := by
  let s (i : Fin m) : ℤ := ∑ k, B i k
  have hs (i) : s i % 2 = (m : ℤ) % 2 := by
    have h (k) : B i k % 2 = 1 := by rcases hB i k with h | h <;> simp [h]
    dsimp [s]
    rw [Finset.sum_int_mod]
    simp [h]
  let u (i : Fin m) : ℤ := if s i % 4 = (m : ℤ) % 4 then 1 else -1
  let A := diagonal u * B
  have hrow (i) : ∑ k, A i k = u i * s i := by simp [A, s, Finset.mul_sum]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [A, diagonal_mul, u]
    split <;> rcases hB i j with he | he <;> norm_num [he]
  · rw [show A = diagonal u * B from rfl, det_mul, det_diagonal, mul_pow, ← Finset.prod_pow]
    have he (i) : u i ^ 2 = 1 := by unfold u; split <;> norm_num
    simp [he]
  · intro i
    rw [hrow]
    have := hs i
    unfold u
    split <;> simp only [one_mul, neg_one_mul] <;> omega
  · intro hm i
    rw [hrow]
    have := hs i
    unfold u
    split <;> simp only [one_mul, neg_one_mul] <;> omega

lemma gram_data {n : ℕ} {g : ℤ} (hg : 0 < g) (h : IsDet01 n g) :
    ∃ (G : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (r : Fin (n+1) → ℤ),
      G.det = (2 ^ n * g) ^ 2 ∧ (G.map (fun z => (z:ℝ))).PosDef ∧
      (∀ i, G i i = (n:ℤ)+1) ∧ (∀ i j, G i j = G j i) ∧
      (∀ i j, -((n:ℤ)+1) ≤ G i j ∧ G i j ≤ (n:ℤ)+1) ∧
      (∀ i j, G i j % 4 = if r i = r j then ((n:ℤ)+1) % 4 else ((n:ℤ)+3) % 4) ∧
      (n % 2 = 0 → ∀ i j, r i = r j) ∧
      (∀ i, 0 ≤ r i ∧ r i < 4 ∧ r i % 2 = ((n:ℤ)+1) % 2) := by
  obtain ⟨M,hM,hd⟩ := h
  obtain ⟨B,hB,hb⟩ := border M hM
  obtain ⟨A,hA,ha,h2,h4⟩ := normal_signs B hB
  let G := A * Aᵀ
  let r (i : Fin (n+1)) := (∑ k, A i k) % 4
  have hdet : G.det = (2 ^ n * g) ^ 2 := by
    rw [show G = A * Aᵀ from rfl, det_mul, det_transpose, ← sq, ha, hb, hd]
  refine ⟨G, r, hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply pd_of_det
    · let R := A.map (fun z => (z:ℝ))
      have he : G.map (fun z => (z:ℝ)) = R * Rᴴ := by
        ext i j
        simp [G, R, Matrix.mul_apply]
      rw [he]
      exact posSemidef_self_mul_conjTranspose _
    · rw [← Int.cast_det, hdet]
      positivity
  · intro i
    have he (k) : A i k * A i k = 1 := by
      rcases hA i k with h | h <;> norm_num [h]
    simp [G, Matrix.mul_apply, he]
  · intro i j
    exact congrFun (congrFun (show Gᵀ = G by simp [G]) j) i
  · intro i j
    have h1 (k) : -1 ≤ A i k * A j k ∧ A i k * A j k ≤ 1 := by
      rcases hA i k with hi | hi <;> rcases hA j k with hj | hj <;> norm_num [hi,hj]
    constructor
    · simpa [G, Matrix.mul_apply] using Finset.sum_le_sum
        (s := Finset.univ) (fun k _ => (h1 k).1)
    · simpa [G, Matrix.mul_apply] using Finset.sum_le_sum
        (s := Finset.univ) (fun k _ => (h1 k).2)
  · intro i j
    have hterm (k) : (A i k * A j k) % 4 = (A i k + A j k - 1) % 4 := by
      rcases hA i k with hi | hi <;> rcases hA j k with hj | hj <;> norm_num [hi, hj]
    have he : G i j % 4 = (∑ k, (A i k + A j k - 1)) % 4 := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_int_mod, Finset.sum_int_mod (f := fun k => A i k + A j k - 1)]
      simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at he
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at he
    have hi := h2 i
    have hj := h2 j
    unfold r
    split <;> omega
  · intro hn i j
    have hm : ((n+1:ℕ):ℤ) % 2 = 1 := by omega
    exact (h4 hm i).trans (h4 hm j).symm

  · intro i
    have := h2 i
    unfold r
    omega

-- Hadamard, Barba and Ehlich-Wojtas orders

lemma product_upper {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ s) :
    4*(x*y) ≤ s^2 := by
  nlinarith [sq_nonneg (x-y), mul_self_le_mul_self (add_nonneg hx hy) hs]

-- When the order is two modulo four, split the rows by the two possible
-- congruence classes of their sums. Within a class we can use the preceding
-- bound. Between classes a single nonzero entry costs a fixed factor.
lemma two_blocks {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} {B : Matrix ι κ ℝ}
    (h : (fromBlocks A B Bᴴ D).PosDef)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hdA : ∀ i, A i i = 1+t) (hdD : ∀ i, D i i = 1+t)
    (hoA : ∀ i j, i ≠ j → A i j = t ∨ A i j = -t ∨ 3*t ≤ A i j ∨ A i j ≤ -(3*t))
    (hoD : ∀ i j, i ≠ j → D i j = t ∨ D i j = -t ∨ 3*t ≤ D i j ∨ D i j ≤ -(3*t))
    (hoB : ∀ i j, B i j = 0 ∨ 4*t^2 ≤ (B i j)^2)
    {m : ℕ} (hcard : Fintype.card ι + Fintype.card κ = m)
    {H : ℝ} (he : (fromBlocks A B Bᴴ D).det = H)
    (hgap : (2 + m*t - 4*t^3)^2 < 4*H)
    (hcross : (2 + m*t)^2 * ((1+t)^2 - 4*t^2) < 4*H*(1+t)^2)
    (hex : ∀ a b : ℕ, a+b=m → (1 + a*t)*(1 + b*t) ≠ H) : False := by
  have hpA : A.PosDef := h.submatrix Sum.inl_injective
  have hpD : D.PosDef := h.submatrix Sum.inr_injective
  have ha := barba_gap ht ht' A hpA hdA hoA
  have hd := barba_gap ht ht' D hpD hdD hoD
  have hc : (Fintype.card ι : ℝ) + (Fintype.card κ : ℝ) = m := by exact_mod_cast hcard
  have heq : 1 + Fintype.card ι * t + (1 + Fintype.card κ * t) = 2 + m*t := by
    rw [← hc]
    ring
  have hb : H ≤ A.det * D.det := he ▸ fischer h
  have hapos := hpA.det_pos.le
  have hdpos := hpD.det_pos.le
  have hsum : A.det + D.det ≤ 2 + m*t := by
    rcases ha with ha | ha <;> rcases hd with hd | hd <;> linarith [show 0 < t^3 by positivity]
  have ha' : A.det = 1 + Fintype.card ι*t ∧ D.det = 1 + Fintype.card κ*t := by
    have hnear : 2 + m*t - 4*t^3 < A.det + D.det := by
      by_contra! bad
      exact hgap.not_ge ((mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4)).trans
        (product_upper hapos hdpos bad))
    rcases ha with ha | ha <;> rcases hd with hd | hd
    · exact ⟨ha,hd⟩
    all_goals exfalso; linarith [show 0 < t^3 by positivity]
  have hz : B = 0 := by
    ext i j
    rcases hoB i j with h0 | hbig
    · exact h0
    exfalso
    have hentry := fischer_entry h i j
    rw [hdA,hdD,he] at hentry
    have hp : 0 ≤ (1+t)^2-4*t^2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right (product_upper hapos hdpos hsum) hp
    have hsmall := mul_le_mul_of_nonneg_left hbig (mul_nonneg hapos hdpos)
    linarith
  apply hex _ _ hcard
  rw [← ha'.1, ← ha'.2]
  rw [hz, det_fromBlocks_zero₁₂] at he
  exact he

lemma ehlich_order {n : ℕ} (hn : ((n:ℤ)+1) % 4 = 2)
    (g : ℤ) (hg : 0 < g) (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/4)
    (hm : u * ((n:ℝ)+1) = 1+2*u)
    (hgap : (2 + ((n:ℝ)+1)*(2*u) - 4*(2*u)^3)^2 <
      4*(u^(n+1)*(2^n * (g:ℝ))^2))
    (hcross : (2 + ((n:ℝ)+1)*(2*u))^2 * ((1+2*u)^2 - 4*(2*u)^2) <
      4*(u^(n+1)*(2^n * (g:ℝ))^2)*(1+2*u)^2)
    (hex : ∀ a b : ℕ, a+b=n+1 → (1+(a:ℝ)*(2*u))*(1+(b:ℝ)*(2*u)) ≠
      u^(n+1)*(2^n * (g:ℝ))^2) : ¬ IsDet01 n g := by
  intro hg'
  obtain ⟨G,r,hdet,hp,hd,_,_,hmod,_,hr⟩ := gram_data hg hg'
  let R := u • G.map (fun z => (z:ℝ))
  have hR : R.PosDef := hp.smul hu
  have hdR (i) : R i i = 1+2*u := by
    simpa [R, hd] using hm
  have hoR (i j) (h : r i = r j) :
      R i j = 2*u ∨ R i j = -(2*u) ∨ 3*(2*u) ≤ R i j ∨ R i j ≤ -(3*(2*u)) := by
    have he := hmod i j
    rw [if_pos h, hn] at he
    have hlist : G i j = 2 ∨ G i j = -2 ∨ 6 ≤ G i j ∨ G i j ≤ -6 := by omega
    change u * (G i j : ℝ) = _ ∨ u * (G i j : ℝ) = _ ∨ _ ≤ u * (G i j : ℝ) ∨ u * (G i j : ℝ) ≤ _
    rcases hlist with h0 | h0 | h0 | h0
    · left; rw [h0]; push_cast; ring
    · right; left; rw [h0]; push_cast; ring
    · right; right; left
      have ht : (6 : ℝ) ≤ G i j := by exact_mod_cast h0
      linarith [mul_le_mul_of_nonneg_left ht hu.le]
    · right; right; right
      have ht : (G i j : ℝ) ≤ -6 := by exact_mod_cast h0
      linarith [mul_le_mul_of_nonneg_left ht hu.le]
  let P := fun i => r i = 0
  let e := Equiv.sumCompl P
  have hc : Fintype.card {i // P i} + Fintype.card {i // ¬P i} = n+1 := by
    rw [← Fintype.card_sum, Fintype.card_congr e, Fintype.card_fin]
  have hb := hR.submatrix e.injective
  rw [block_eq R hR e] at hb
  have he : R.det = u^(n+1)*(2^n * (g:ℝ))^2 := by
    rw [show R = u • G.map (fun z => (z:ℝ)) from rfl, det_smul, Fintype.card_fin,
      ← Int.cast_det, hdet]
    push_cast
    rfl
  rw [← det_submatrix_equiv_self e R, block_eq R hR e] at he
  refine two_blocks hb (show 0 < 2*u by positivity) (by linarith)
    (fun i => hdR _) (fun i => hdR _) ?_ ?_ ?_ hc he ?_ ?_ hex
  · intro i j _
    exact hoR i.val j.val (i.property.trans j.property.symm)
  · intro i j _
    apply hoR i.val j.val
    have hi : r i.val ≠ 0 := i.property
    have hj : r j.val ≠ 0 := j.property
    have := hr i.val
    have h' := hr j.val
    omega
  · intro i j
    have hne : r i.val ≠ r j.val := by
      have hi : r i.val = 0 := i.property
      have hj : r j.val ≠ 0 := j.property
      omega
    have hm0 := hmod i.val j.val
    rw [if_neg hne] at hm0
    by_cases hz : G i.val j.val = 0
    · left
      change u * (G i.val j.val : ℝ) = 0
      simp [hz]
    right
    have hb' : (16 : ℤ) ≤ (G i.val j.val)^2 := by
      have : G i.val j.val ≤ -4 ∨ 4 ≤ G i.val j.val := by omega
      rcases this with h | h <;> nlinarith
    have hb'' : (16 : ℝ) ≤ (G i.val j.val : ℝ)^2 := by exact_mod_cast hb'
    change 4*(2*u)^2 ≤ (u*(G i.val j.val : ℝ))^2
    nlinarith only [mul_le_mul_of_nonneg_left hb'' (sq_nonneg u)]
  · simpa using hgap
  · simpa using hcross

lemma hadamard_order {n : ℕ} (hn : ((n:ℤ)+1) % 4 = 0) (g : ℤ) (hg : 0 < g)
    (u : ℝ) (hu : 0 < u) (hm : u * ((n:ℝ)+1) = 1)
    (hgap : 1 - 4*u^2 < u^(n+1)*(2^n * (g:ℝ))^2)
    (hne : u^(n+1)*(2^n * (g:ℝ))^2 ≠ 1) : ¬ IsDet01 n g := by
  intro h
  obtain ⟨G,r,hdet,hp,hd,_,_,hmod,_⟩ := gram_data hg h
  let R := u • G.map (fun z => (z:ℝ))
  have hR : R.PosDef := hp.smul hu
  have hdR (i) : R i i = 1 := by simpa [R, hd] using hm
  have he : R.det = u^(n+1)*(2^n * (g:ℝ))^2 := by
    rw [show R = u • G.map (fun z => (z:ℝ)) from rfl, det_smul, Fintype.card_fin,
      ← Int.cast_det, hdet]
    push_cast
    rfl
  have ho (i j) (_ : i ≠ j) : R i j = 0 ∨ 4*u^2 ≤ (R i j)^2 := by
    by_cases hz : G i j = 0
    · left; simp [R, hz]
    right
    have hv := hmod i j
    have h2 : G i j ≤ -2 ∨ 2 ≤ G i j := by split at hv <;> omega
    have h4 : (4 : ℤ) ≤ (G i j)^2 := by rcases h2 with h | h <;> nlinarith
    have h4' : (4 : ℝ) ≤ (G i j : ℝ)^2 := by exact_mod_cast h4
    change 4*u^2 ≤ (u*(G i j : ℝ))^2
    nlinarith only [mul_le_mul_of_nonneg_left h4' (sq_nonneg u)]
  have hc := det_unit_gap hR hdR ho
  rw [he] at hc
  exact hc.elim hne hgap.not_ge

lemma gap12 : ¬ IsDet01 12 3644 := by
  intro h
  obtain ⟨G,r,hdet,hp,hd,_,_,hmod,hr,_⟩ := gram_data (by norm_num : (0:ℤ) < 3644) h
  let R := (1/12:ℝ) • G.map (fun z => (z:ℝ))
  have hR : R.PosDef := hp.smul (by norm_num : (0:ℝ) < 1/12)
  have hdR (i) : R i i = 1 + 1/12 := by norm_num [R, hd]
  have ho (i j) (_ : i ≠ j) :
      R i j = 1/12 ∨ R i j = -(1/12) ∨ 3*(1/12) ≤ R i j ∨ R i j ≤ -(3*(1/12)) := by
    have h0 := hmod i j
    rw [if_pos (hr (by decide) i j)] at h0
    have hh : G i j = 1 ∨ G i j ≤ -3 ∨ 3 ≤ G i j := by omega
    change 1/12*(G i j : ℝ) = _ ∨ 1/12*(G i j : ℝ) = _ ∨
      _ ≤ 1/12*(G i j : ℝ) ∨ 1/12*(G i j : ℝ) ≤ _
    rcases hh with he | he | he
    · left; norm_num [he]
    · right; right; right
      have : (G i j : ℝ) ≤ -3 := by exact_mod_cast he
      linarith
    · right; right; left
      have : (3:ℝ) ≤ G i j := by exact_mod_cast he
      linarith
  have hc := barba_gap (by norm_num : (0:ℝ)< 1/12) (by norm_num) R hR hdR ho
  unfold R at hc
  rw [det_smul, ← Int.cast_det, hdet, Fintype.card_fin] at hc
  norm_num at hc

lemma gap7 : ¬ IsDet01 7 31 :=
  hadamard_order (by norm_num) 31 (by norm_num) (1/8) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma gap9 : ¬ IsDet01 9 143 := by
  refine ehlich_order (by norm_num) 143 (by norm_num) (1/8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro a b h
  have : a ≤ 10 := by omega
  rw [show b = 10-a by omega]
  interval_cases a <;> norm_num

lemma gap11 : ¬ IsDet01 11 1457 :=
  hadamard_order (by norm_num) 1457 (by norm_num) (1/12) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma gap13 : ¬ IsDet01 13 9476 := by
  refine ehlich_order (by norm_num) 9476 (by norm_num) (1/12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  intro a b h
  have : a ≤ 14 := by omega
  rw [show b = 14-a by omega]
  interval_cases a <;> norm_num

-- Order nine and a matching over the field of two elements

-- Nonsingularity in characteristic two gives a perfect matching by pairing
-- inverse permutations in the determinant expansion.
private lemma nine_pairing {α : Type} [Fintype α] [DecidableEq α]
    (D : Matrix α α (ZMod 2)) (hs : ∀ i j, D i j = D j i)
    (hd : ∀ i, D i i = 0) (hn : D.det ≠ 0) :
    ∃ p : Equiv.Perm α, Function.Involutive p ∧ (∀ i, p i ≠ i) ∧
      ∀ i, D i (p i) ≠ 0 := by
  by_contra h
  apply hn
  rw [det_apply']
  refine Finset.sum_ninvolution (fun σ => σ⁻¹) ?_ ?_ (fun _ => Finset.mem_univ _) inv_inv
  · intro σ
    have he : (∏ i, D (σ i) i) = ∏ i, D (σ⁻¹ i) i := by
      apply Fintype.prod_equiv σ
      intro i
      simpa using hs (σ i) i
    rw [Equiv.Perm.sign_inv, ← he, CharTwo.add_self_eq_zero]
  · intro σ hn he
    have hj (i : α) : D i (σ i) ≠ 0 := by
      intro hi
      apply hn
      rw [hs] at hi
      rw [Finset.prod_eq_zero (f := fun j => D (σ j) j) (Finset.mem_univ i) hi, mul_zero]
    exact h ⟨σ, fun i => by
      have heq : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
      rwa [he] at heq,
      fun i hi => hj i (by rw [hi, hd]), hj⟩

-- Delete the pair containing the border index, leaving four pairs on nine indices.
private lemma nine_unborder (p : Equiv.Perm (Unit ⊕ Fin 9))
    (hi : Function.Involutive p) (hf : ∀ i, p i ≠ i) :
    ∃ q : Fin 9 → Fin 9, ∃ r : Fin 9, Function.Involutive q ∧
      q r = r ∧ ∀ i, i ≠ r → q i ≠ i ∧ p (.inr i) = .inr (q i) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 9, p (.inl ()) = .inr r := by
    cases he : p (.inl ()) with
    | inl u => exact (hf (.inl ()) he).elim
    | inr r => exact ⟨r, rfl⟩
  let q : Fin 9 → Fin 9 := fun i => Sum.elim (fun _ => r) id (p (.inr i))
  have hpr : p (.inr r) = .inl () := by rw [← hr, hi]
  have hqr : q r = r := by simp [q, hpr]
  have he (i : Fin 9) (hir : i ≠ r) : p (.inr i) = .inr (q i) := by
    unfold q
    cases hpi : p (.inr i) with
    | inl u => exact (hir (Sum.inr.inj (p.injective (hpi.trans hpr.symm)))).elim
    | inr j => rfl
  refine ⟨q, r, ?_, hqr, fun i hi => ⟨?_, he i hi⟩⟩
  · intro i
    by_cases h : i = r
    · rw [h, hqr, hqr]
    · change Sum.elim _ id (p (.inr (q i))) = i
      rw [← he i h, hi]
      rfl
  · intro h
    exact hf (.inr i) (by rw [he i hi, h])

-- Choose the smaller index in each pair. The resulting partition is then
-- rearranged into two groups of two pairs, with one index left over.
private lemma nine_sort (q : Fin 9 → Fin 9) (r : Fin 9)
    (hi : Function.Involutive q) (hr : q r = r) (hf : ∀ i, i ≠ r → q i ≠ i) :
    ∃ e : Fin 4 ⊕ (Fin 4 ⊕ Unit) ≃ Fin 9,
      ∀ f ∈ [fun i => e (.inl i), fun i => e (.inr (.inl i))],
        f 0 ≠ r ∧ f 1 = q (f 0) ∧ f 2 ≠ r ∧ f 3 = q (f 2) := by
  let S := {i : Fin 9 // i < q i}
  let z : S ⊕ (S ⊕ Unit) → Fin 9 :=
    Sum.elim Subtype.val (Sum.elim (fun i => q i.val) (fun _ => r))
  have hlt (i : S) : i.val < q i.val := i.property
  have hgt (i : S) : q (q i.val) < q i.val := by rw [hi]; exact i.property
  have hbij : Function.Bijective z := by
    constructor
    · rintro (i | (i | u)) (j | (j | v)) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · change i.val = q j.val at h
        exact (lt_asymm (hlt i) (by rw [h]; exact hgt j)).elim
      · change i.val = r at h
        exact (lt_irrefl r (by simpa only [h, hr] using hlt i)).elim
      · change q i.val = j.val at h
        exact (lt_asymm (hlt j) (by rw [← h]; exact hgt i)).elim
      · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext (hi.injective h)))
      · change q i.val = r at h
        exact (lt_irrefl r (by simpa only [h, hr] using hgt i)).elim
      · change r = j.val at h
        exact (lt_irrefl r (by simpa only [← h, hr] using hlt j)).elim
      · change r = q j.val at h
        exact (lt_irrefl r (by simpa only [← h, hr] using hgt j)).elim
      · rfl
    · intro i
      by_cases h : i = r
      · exact ⟨.inr (.inr ()), h.symm⟩
      rcases lt_or_gt_of_ne (hf i h) with hl | hl
      · exact ⟨.inr (.inl ⟨q i, by rw [hi]; exact hl⟩), hi i⟩
      · exact ⟨.inl ⟨i, hl⟩, rfl⟩
  have hcard : Fintype.card (Fin 4) = Fintype.card S := by
    have he := Fintype.card_of_bijective hbij
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at he ⊢
    omega
  let b := Fintype.equivOfCardEq hcard
  let T := Fin 4 ⊕ (Fin 4 ⊕ Unit)
  let j : T → T := Sum.elim ![.inl 0, .inr (.inl 0), .inl 1, .inr (.inl 1)]
    (Sum.elim ![.inl 2, .inr (.inl 2), .inl 3, .inr (.inl 3)] (fun _ => .inr (.inr ())))
  have hj : Function.Injective j := by
    unfold Function.Injective
    decide
  let e := (Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)).trans
    ((Equiv.sumCongr b (Equiv.sumCongr b (Equiv.refl Unit))).trans (Equiv.ofBijective z hbij))
  have hne (i : Fin 4) : (b i).val ≠ r := by
    intro h
    exact lt_irrefl r (by simpa only [h, hr] using hlt (b i))
  refine ⟨e, ?_⟩
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨hne 0, rfl, hne 1, rfl⟩
  · exact ⟨hne 2, rfl, hne 3, rfl⟩

-- Normalize the determinant by bordering the divided differences. The new
-- matrix has even diagonal and an odd determinant.
private lemma nine_matching (Z : Matrix (Fin 9) (Fin 9) ℤ)
    (hs : ∀ i j, Z i j = Z j i) (hd : ∀ i, Z i i = 9)
    (hz : ∀ i j, Z i j % 4 = 1 ∧ -9 ≤ Z i j ∧ Z i j ≤ 9)
    (hdet : Z.det = (2 ^ 8 * 55) ^ 2) :
    ∃ e : Fin 4 ⊕ (Fin 4 ⊕ Unit) ≃ Fin 9,
      ∀ f ∈ [fun i => e (.inl i), fun i => e (.inr (.inl i))],
        Z (f 0) (f 1) ∈ [-3, 5] ∧ Z (f 2) (f 3) ∈ [-3, 5] := by
  let U : Matrix Unit (Fin 9) ℤ := fun _ _ => 1
  let V : Matrix (Fin 9) Unit ℤ := fun _ _ => 1
  let W : Matrix (Fin 9) (Fin 9) ℤ := fun i j => (1 - Z i j) / 4
  let D := fromBlocks ((4 : ℤ) • (1 : Matrix Unit Unit ℤ)) U V W
  let E := fromBlocks (1 : Matrix Unit Unit ℤ) U V ((4 : ℤ) • W)
  let L := Sum.elim (fun _ : Unit => (1 : ℤ)) (fun _ : Fin 9 => (4 : ℤ))
  let R := Sum.elim (fun _ : Unit => (4 : ℤ)) (fun _ : Fin 9 => (1 : ℤ))
  have he : diagonal L * D = E * diagonal R := by
    ext (a | i) (b | j) <;> rw [diagonal_mul, mul_diagonal]
    · change (1 : ℤ) * (4 * (if a = b then 1 else 0)) = (if a = b then 1 else 0) * 4
      ring
    · rfl
    · rfl
    · change (4 : ℤ) * W i j = (4 * W i j) * 1
      rw [mul_one]
  have hw : (4 : ℤ) • W - V * U = -Z := by
    ext i j
    change 4 * ((1 - Z i j) / 4) - (∑ _ : Unit, (1 : ℤ) * 1) = - Z i j
    simp only [Fintype.sum_unique, one_mul]
    have h := (hz i j).1
    omega
  have hE : E.det = -((2 ^ 8 * 55) ^ 2) := by
    unfold E
    rw [det_fromBlocks_one₁₁, hw, det_neg, hdet, Fintype.card_fin]
    norm_num
  have hD : D.det = -55 ^ 2 := by
    have h := congrArg Matrix.det he
    rw [det_mul, det_mul, det_diagonal, det_diagonal, Fintype.prod_sum_type,
      Fintype.prod_sum_type, hE] at h
    norm_num [L, R] at h
    omega
  let P := D.map (fun x => (x : ZMod 2))
  have hP : P.det ≠ 0 := by
    unfold P
    rw [← Int.cast_det, hD, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    decide
  have hsym : ∀ i j, P i j = P j i := by
    rintro (a | i) (b | j)
    · rfl
    · rfl
    · rfl
    · change (((1 - Z i j) / 4 : ℤ) : ZMod 2) = (((1 - Z j i) / 4 : ℤ) : ZMod 2)
      rw [hs]
  have hdiag : ∀ i, P i i = 0 := by
    rintro (a | i)
    · change ((4 * (if a = a then 1 else 0) : ℤ) : ZMod 2) = 0
      rw [if_pos rfl, ZMod.intCast_zmod_eq_zero_iff_dvd]
      decide
    · change (((1 - Z i i) / 4 : ℤ) : ZMod 2) = 0
      rw [hd, ZMod.intCast_zmod_eq_zero_iff_dvd]
      decide
  obtain ⟨p, pi, pf, ph⟩ := nine_pairing P hsym hdiag hP
  obtain ⟨q, r, qi, qr, qh⟩ := nine_unborder p pi pf
  obtain ⟨e, he⟩ := nine_sort q r qi qr (fun i h => (qh i h).1)
  have hedge (i : Fin 9) (hi : i ≠ r) : Z i (q i) ∈ [-3, 5] := by
    have h := ph (.inr i)
    rw [(qh i hi).2] at h
    change (((1 - Z i (q i)) / 4 : ℤ) : ZMod 2) ≠ 0 at h
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hu := hz i (q i)
    omega
  refine ⟨e, ?_⟩
  intro f hf
  obtain ⟨h0, h1, h2, h3⟩ := he f hf
  rw [h1, h3]
  exact ⟨hedge _ h0, hedge _ h2⟩

-- A four-row minor with two matched pairs has just 2² · 5⁴ possible
-- choices of off-diagonal entries. Check the expanded determinant over ℤ.
set_option maxHeartbeats 3000000 in
private lemma nine_four_calc (a b c d e f : ℤ)
    (ha : a ∈ [-3, 5]) (hb : b ∈ [-3, 5])
    (hc : c ∈ [-7, -3, 1, 5, 9]) (hd : d ∈ [-7, -3, 1, 5, 9])
    (he : e ∈ [-7, -3, 1, 5, 9]) (hf : f ∈ [-7, -3, 1, 5, 9]) :
    9 ^ 4 - 81 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2) +
      18 * (a*c*e + a*d*f + b*c*d + b*e*f) + (a*b - c*f - d*e)^2 - 4*c*d*e*f ≤ 4608 := by
  let pairs : List ℤ := [-3, 5]
  let entries : List ℤ := [-7, -3, 1, 5, 9]
  have h : (pairs.all fun a => pairs.all fun b =>
      entries.all fun c => entries.all fun d => entries.all fun e => entries.all fun f =>
        decide (9 ^ 4 - 81 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2) +
          18 * (a*c*e + a*d*f + b*c*d + b*e*f) + (a*b - c*f - d*e)^2 - 4*c*d*e*f ≤ 4608)) =
        true := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h a ha b hb c hc d hd e he f hf

private lemma nine_four_formula (a b c d e f : ℤ) :
    (!![9, a, c, d; a, 9, e, f; c, e, 9, b; d, f, b, 9] : Matrix (Fin 4) (Fin 4) ℤ).det =
    9 ^ 4 - 81 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2) +
      18 * (a*c*e + a*d*f + b*c*d + b*e*f) + (a*b - c*f - d*e)^2 - 4*c*d*e*f := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp only [det_fin_three, submatrix_apply]
  change 1 * 9 * (9*9*9 - 9*b*b - e*e*9 + e*b*f + f*e*b - f*9*f) +
    (-1) * a * (a*9*9 - a*b*b - e*c*9 + e*b*d + f*c*b - f*9*d) +
    1 * c * (a*e*9 - a*b*f - 9*c*9 + 9*b*d + f*c*f - f*e*d) +
    (-1) * d * (a*e*b - a*9*f - 9*c*b + 9*9*d + e*c*f - e*e*d) = _
  ring

private lemma nine_four (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 9)
    (hz : ∀ i j, M i j % 4 = 1 ∧ -9 ≤ M i j ∧ M i j ≤ 9)
    (hp : M 0 1 ∈ [-3, 5] ∧ M 2 3 ∈ [-3, 5]) : M.det ≤ 4608 := by
  have hv (i j : Fin 4) : M i j ∈ [-7, -3, 1, 5, 9] := by
    have h := hz i j
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hM : M = !![9, M 0 1, M 0 2, M 0 3; M 0 1, 9, M 1 2, M 1 3;
      M 0 2, M 1 2, 9, M 2 3; M 0 3, M 1 3, M 2 3, 9] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hd _ | exact hs _ _
  rw [hM, nine_four_formula]
  exact nine_four_calc _ _ _ _ _ _ hp.1 hp.2 (hv _ _) (hv _ _) (hv _ _) (hv _ _)

lemma not_nine (G : Matrix (Fin 9) (Fin 9) ℝ) (hp : G.PosDef) (hd : ∀ i, G i i = 9)
    (hz : ∀ i j, ∃ z : ℤ, G i j = ↑z ∧ z % 4 = 1 ∧ -9 ≤ z ∧ z ≤ 9)
    (hdet : G.det = (2 ^ 8 * 55) ^ 2) : False := by
  choose z hz' hmod using hz
  let Z : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of z
  have hG : G = Z.map (fun x => (x : ℝ)) := by ext i j; exact hz' i j
  have hZ : Z.det = (2 ^ 8 * 55) ^ 2 := by
    rw [hG, ← Int.cast_det] at hdet
    exact_mod_cast hdet
  have hs (i j : Fin 9) : Z i j = Z j i := by
    have h : G i j = G j i := by simpa using hp.isHermitian.apply j i
    rw [hz' i j, hz' j i] at h
    exact Int.cast_injective (α := ℝ) h
  have hdZ (i : Fin 9) : Z i i = 9 := by
    have h := hd i
    rw [hz' i i] at h
    change z i i = 9
    exact_mod_cast h
  obtain ⟨e, he⟩ := nine_matching Z hs hdZ hmod hZ
  let u : Fin 4 → Fin 9 := e ∘ Sum.inl
  let v : Fin 4 ⊕ Unit → Fin 9 := e ∘ Sum.inr
  let w : Fin 4 → Fin 9 := v ∘ Sum.inl
  have hfour (f : Fin 4 → Fin 9) (hf : f ∈ [u, w]) : (G.submatrix f f).det ≤ 4608 := by
    have h := nine_four (Z.submatrix f f) (fun i j => hs (f i) (f j)) (fun i => hdZ (f i))
      (fun i j => hmod (f i) (f j)) (he f hf)
    have hc : G.submatrix f f = (Z.submatrix f f).map (fun x => (x : ℝ)) := by
      rw [hG]
      rfl
    rw [hc, ← Int.cast_det]
    exact_mod_cast h
  have hv : (G.submatrix v v).PosDef := hp.submatrix (e.injective.comp Sum.inr_injective)
  have huv : G.det ≤ (G.submatrix u u).det * (G.submatrix v v).det := fischer_sub G hp e
  have hvw : (G.submatrix v v).det ≤ (G.submatrix w w).det * 9 := by
    have h := fischer_sub _ hv (Equiv.refl (Fin 4 ⊕ Unit))
    rw [det_unique (n := Unit), submatrix_apply, submatrix_apply, hd] at h
    exact h
  have hbound : G.det ≤ 4608 * (4608 * 9) := by
    refine huv.trans (mul_le_mul (hfour u (by simp)) ?_ hv.det_pos.le (by norm_num))
    exact hvw.trans (mul_le_mul_of_nonneg_right (hfour w (by simp)) (by norm_num))
  rw [hdet] at hbound
  norm_num at hbound

-- Orders eleven and fifteen, arithmetic obstructions

-- Equal rows modulo an integer force the same factor into the determinant.
private lemma row_divides {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℤ) (s : ℤ) (i j : α) (hij : i ≠ j)
    (h : ∀ k, s ∣ A i k - A j k) : s ∣ A.det := by
  choose v hv using h
  have he : A i + (-1 : ℤ) • A j = s • v := by
    funext k
    simpa [sub_eq_add_neg] using hv k
  refine ⟨(A.updateRow i v).det, ?_⟩
  rw [← det_updateRow_add_smul_self A hij (-1), he, det_updateRow_smul]

-- Border before reducing modulo a divisor of q or q+1, so the factor
-- 4^m in the original Gram determinant cannot mask the obstruction.
lemma odd_not_twins {m : ℕ} (C G : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) (q g : ℤ)
    (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (hG : ∀ i j, G i j = 4 * ((if i = j then q else 0) + C i j) - 1)
    (hdet : G.det = (2 ^ m * g) ^ 2)
    (hq : ¬q ∣ g^2) (hq' : ¬(q+1) ∣ g^2) :
    ∀ i j, i ≠ j → (C i j = 0 ∨ C i j = 1) →
      ∃ k, k ≠ i ∧ k ≠ j ∧ C i k ≠ C j k := by
  let U : Matrix Unit (Fin (m+1)) ℤ := fun _ _ => 1
  let V : Matrix (Fin (m+1)) Unit ℤ := fun _ _ => 1
  let W : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := fun i j => (if i = j then q else 0) + C i j
  let D := fromBlocks ((4 : ℤ) • (1 : Matrix Unit Unit ℤ)) U V W
  let E := fromBlocks (1 : Matrix Unit Unit ℤ) U V ((4 : ℤ) • W)
  let L := Sum.elim (fun _ : Unit => (1 : ℤ)) (fun _ : Fin (m+1) => (4 : ℤ))
  let R := Sum.elim (fun _ : Unit => (4 : ℤ)) (fun _ : Fin (m+1) => (1 : ℤ))
  have he : diagonal L * D = E * diagonal R := by
    ext (a | i) (b | j) <;> rw [diagonal_mul, mul_diagonal]
    · change (1 : ℤ) * (4 * (if a = b then 1 else 0)) = (if a = b then 1 else 0) * 4
      ring
    · rfl
    · rfl
    · change (4 : ℤ) * W i j = (4 * W i j) * 1
      rw [mul_one]
  have hw : (4 : ℤ) • W - V * U = G := by
    ext i j
    change 4 * W i j - (∑ _ : Unit, (1 : ℤ) * 1) = G i j
    rw [Fintype.sum_unique, one_mul, hG]
  have hE : E.det = (2 ^ m * g) ^ 2 := by
    unfold E
    rw [det_fromBlocks_one₁₁, hw, hdet]
  have hD : D.det = g ^ 2 := by
    have h := congrArg Matrix.det he
    rw [det_mul, det_mul, det_diagonal, det_diagonal, Fintype.prod_sum_type,
      Fintype.prod_sum_type, hE] at h
    have hm : (4 : ℤ) ^ (m + 1) * D.det = (2 ^ m * g) ^ 2 * 4 := by
      simpa [L, R] using h
    apply mul_left_cancel₀ (show (4 : ℤ) ^ (m + 1) ≠ 0 by positivity)
    rw [hm, mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul, pow_succ]
    norm_num
    ring
  intro i j hij hc
  by_contra! h
  have hdvd : q + 1 - C i j ∣ D.det := by
    apply row_divides D _ (.inr i) (.inr j) (by simpa using hij)
    rintro (u | k)
    · change _ ∣ (1 : ℤ) - 1
      simp
    · change _ ∣ W i k - W j k
      by_cases hi : k = i
      · subst k
        simp [W, hij.symm, hd, hs j i]
      by_cases hj : k = j
      · subst k
        have ha : W i j - W j j = -(q + 1 - C i j) := by
          simp [W, hij, hd]
        rw [ha]
        exact dvd_neg.mpr (dvd_refl _)
      simp [W, Ne.symm hi, Ne.symm hj, h k hi hj]
  rw [hD] at hdvd
  rcases hc with h0 | h1
  · exact hq' (by simpa [h0] using hdvd)
  · exact hq (by simpa [h1] using hdvd)

-- Bounding the sum of squares at one row

lemma odd_degree {m : ℕ} (hm : 0 < m) (C : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (G : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hp : G.PosDef) (hd : ∀ i, G i i = (m:ℝ)+1)
    (hs : ∀ i j, C i j = C j i) (hdC : ∀ i, C i i = 1)
    (he : ∀ i j, i ≠ j → G i j = 4*(C i j : ℝ) - 1)
    (N : ℤ) (x : ℝ) (hx : 0 < x)
    (hbound : ((m:ℝ)+1) - (12*((N:ℝ)+1)-3*m)/(((m:ℝ)+1)*m) ≤ x)
    (hdet : ((m:ℝ)+1) * x^m < G.det) (i : Fin (m+1)) :
    0 ≤ (C * C) i i - 1 ∧ (C * C) i i - 1 ≤ N := by
  let I := {j : Fin (m+1) // j ≠ i}
  let e : I ⊕ Unit ≃ Fin (m+1) := Equiv.subtypeNeSumPUnit i
  have hcard : Fintype.card I = m := by
    have hh := Fintype.card_congr e
    simpa using hh
  have hdeg : (C * C) i i - 1 = ∑ j : I, (C j.1 i) ^ 2 := by
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ i, hdC, one_mul,
      add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j _ => by rw [hs i j.1, sq]
  rw [hdeg]
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  by_contra! hlarge
  have hle : N + 1 ≤ ∑ j : I, (C j.1 i) ^ 2 := by omega
  have hreal : (N : ℝ) + 1 ≤ ∑ j : I, (C j.1 i : ℝ) ^ 2 := by exact_mod_cast hle
  let t : ℝ := m + 1
  have ht : 0 < t := by dsimp [t]; positivity
  let A : Matrix I I ℝ := Matrix.of fun j k => G j.1 k.1
  let v : I → ℝ := fun j => G j.1 i
  let Q : Matrix I I ℝ := Matrix.of fun j k => A j k - v j * v k / t
  have hv : 12 * ((N:ℝ)+1) - 3*m ≤ ∑ j, v j * v j := by
    calc
      _ ≤ 12 * (∑ j : I, (C j.1 i : ℝ) ^ 2) - 3*m := by gcongr
      _ = ∑ j : I, (12 * (C j.1 i : ℝ)^2 - 3) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, hcard, nsmul_eq_mul, mul_comm (m : ℝ)]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp [v]
        rw [he j.1 i j.2]
        nlinarith [sq_nonneg ((C j.1 i : ℝ) - 1)]
  have htrace : Q.trace ≤ Fintype.card I * x := by
    have hsum : Q.trace = m * t - (∑ j, v j * v j) / t := by
      simp only [Q, A, Matrix.trace, Matrix.diag, Matrix.of_apply, hd,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
        ← Finset.sum_div, t]
    rw [hsum, hcard]
    calc
      _ ≤ m * t - (12 * ((N:ℝ)+1) - 3*m) / t := by gcongr
      _ = m * (t - (12 * ((N:ℝ)+1) - 3*m) / (t*m)) := by
        have hm' : (0:ℝ) < m := by exact_mod_cast hm
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
  let V : Matrix I Unit ℝ := Matrix.of fun j _ => v j
  let T : Matrix Unit Unit ℝ := t • (1 : Matrix Unit Unit ℝ)
  have hmat : G.submatrix e e = fromBlocks A V Vᴴ T := by
    ext (j | j) (k | k)
    · rfl
    · rfl
    · change G i k.1 = star (G k.1 i)
      exact (hp.1.apply i k.1).symm
    · change G i i = T j k
      rw [Subsingleton.elim k j, hd]
      simp [T, t]
  have hps := (hp.submatrix e.injective).posSemidef
  rw [hmat] at hps
  obtain ⟨hdq, hpq⟩ := corner_schur A v ht
  have hpQ : Q.PosSemidef := hpq.mp hps
  have hq := det_trace hpQ hx htrace
  rw [hcard] at hq
  apply hdet.not_ge
  rw [← Matrix.det_submatrix_equiv_self e G, hmat]
  exact hdq.trans_le (mul_le_mul_of_nonneg_left hq ht.le)

-- A cubic estimate for the logarithm and a rank-one correction

-- Cubic majorant for log with matching slopes at zero and t.
set_option maxHeartbeats 800000 in
lemma odd_log_cubic {c t b A x : ℝ} (hc : 0 < c) (ht : 0 < t) (hb : 0 < b)
    (hA : A = c ^ 2 / (2 * (1 + c * t)) + 3 * b * t / 2)
    (hlo : 3 * b * (1 + c * t) ≤ c ^ 3) (hhi : c ^ 3 ≤ 3 * b * (1 + c * t) ^ 2)
    (hlog : Real.log (1 + c * t) ≤ c * t - A * t ^ 2 + b * t ^ 3)
    (hx : 0 < 1 + c * x) :
    Real.log (1 + c * x) ≤ c * x - A * x ^ 2 + b * x ^ 3 := by
  let F (y : ℝ) := c * y - A * y ^ 2 + b * y ^ 3 - Real.log (1 + c * y)
  let L (y : ℝ) := 3 * b * (1 + c * y) * (1 + c * t) - c ^ 3
  let d (y : ℝ) := y * (y - t) * L y / ((1 + c * y) * (1 + c * t))
  have hct : 0 < 1 + c * t := by positivity
  have hd (y : ℝ) (hy : 0 < 1 + c * y) : HasDerivAt F (d y) y := by
    have hy' := hasDerivAt_id' y
    have hl := (((hy'.const_mul c).const_add 1).log (by exact hy.ne'))
    have hpol := ((hy'.const_mul c).sub ((hy'.pow 2).const_mul A)).add ((hy'.pow 3).const_mul b)
    convert! hpol.sub hl using 1
    norm_num [d, L]
    rw [hA, div_eq_iff (mul_pos hy hct).ne', sub_mul, ← mul_assoc (_ / (1 + c * y)),
      div_mul_cancel₀ _ hy.ne']
    field_simp [hct.ne']
    ring
  have hL : Monotone L := by
    intro y z hyz
    dsimp [L]
    gcongr
  have hL0 : L 0 ≤ 0 := by simpa [L, sub_nonpos] using hlo
  have hLt : 0 ≤ L t := by simpa [L, sub_nonneg, sq, mul_assoc] using hhi
  have hmono {u v : ℝ} (huv : u ≤ v) (hu : 0 < 1 + c * u)
      (hw : ∀ y : ℝ, u ≤ y → y ≤ v → 0 ≤ y * (y - t) * L y) : F u ≤ F v := by
    have hy {y : ℝ} (h : y ∈ Set.Icc u v) : 0 < 1 + c * y :=
      hu.trans_le (by gcongr; exact h.1)
    have hm : MonotoneOn F (Set.Icc u v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v)
        (fun y h => (hd y (hy h)).continuousAt.continuousWithinAt)
        (fun y h => (hd y (hy (interior_subset h))).hasDerivWithinAt) ?_
      intro y h
      have h' : y ∈ Set.Icc u v := interior_subset h
      exact div_nonneg (hw y h'.1 h'.2) (mul_pos (hy h') hct).le
    exact hm ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  have hanti {u v : ℝ} (huv : u ≤ v) (hu : 0 < 1 + c * u)
      (hw : ∀ y : ℝ, u ≤ y → y ≤ v → y * (y - t) * L y ≤ 0) : F v ≤ F u := by
    have hy {y : ℝ} (h : y ∈ Set.Icc u v) : 0 < 1 + c * y :=
      hu.trans_le (by gcongr; exact h.1)
    have hm : AntitoneOn F (Set.Icc u v) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u v)
        (fun y h => (hd y (hy h)).continuousAt.continuousWithinAt)
        (fun y h => (hd y (hy (interior_subset h))).hasDerivWithinAt) ?_
      intro y h
      have h' : y ∈ Set.Icc u v := interior_subset h
      exact div_nonpos_of_nonpos_of_nonneg (hw y h'.1 h'.2) (mul_pos (hy h') hct).le
    exact hm ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
  have h0 : 0 ≤ F 0 := by simp [F]
  have hT : 0 ≤ F t := sub_nonneg.mpr hlog
  apply sub_nonneg.mp
  change 0 ≤ F x
  rcases le_total x 0 with h | h
  · refine h0.trans (hanti h hx fun y _ hy => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos hy (sub_nonpos.mpr (hy.trans ht.le))) ((hL hy).trans hL0)
  rcases le_total t x with h' | h'
  · refine hT.trans (hmono h' hct fun y hy _ => ?_)
    exact mul_nonneg (mul_nonneg (ht.le.trans hy) (sub_nonneg.mpr hy)) (hLt.trans (hL hy))
  rcases le_total (L x) 0 with hl | hl
  · refine h0.trans (hmono h (by simp) fun y hy hy' => ?_)
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hy (sub_nonpos.mpr (hy'.trans h'))) ((hL hy').trans hl)
  · refine hT.trans (hanti h' hx fun y hy hy' => ?_)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (h.trans hy) (sub_nonpos.mpr hy')) (hl.trans (hL hy))

-- A rank-one determinant correction, with a freely chosen test vector.
lemma odd_log_rank_one {ι : Type} [Fintype ι] [DecidableEq ι] {G K : Matrix ι ι ℝ}
    (hp : G.PosDef) (hk : K.PosDef) (he : G + of (fun _ _ => (1 : ℝ)) = K) (z : ι → ℝ) :
    Real.log (3 * G.det / K.det) ≤ 2 - 6 * (∑ i, z i) + 3 * (z ⬝ᵥ (K *ᵥ z)) := by
  let e : ι → ℝ := fun _ => 1
  obtain ⟨y, hy⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hk.isUnit) e
  have hee : replicateCol Unit e * replicateRow Unit e = of (fun _ _ => (1 : ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, e]
  have hdet : G.det = K.det * (1 - e ⬝ᵥ y) := by
    have hmat : G = K * (1 - replicateCol Unit y * replicateRow Unit e) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← replicateCol_mulVec,
        hy, hee, ← he, add_sub_cancel_right]
    rw [hmat, Matrix.det_mul, Matrix.det_one_sub_mul_comm, Matrix.det_unique (n := Unit),
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.replicateRow_mul_replicateCol_apply]
  have hsym := Matrix.dotProduct_transpose_mulVec K y z
  rw [(Matrix.isHermitian_iff_isSymm.mp hk.1).eq, hy] at hsym
  have hq := hk.posSemidef.dotProduct_mulVec_nonneg (z - y)
  simp only [star_trivial, Matrix.mulVec_sub, hy, sub_dotProduct, dotProduct_sub, hsym] at hq
  have hsum : z ⬝ᵥ e = ∑ i, z i := by simp [dotProduct, e]
  rw [hsum, dotProduct_comm y e] at hq
  have hpos : 0 < 3 * G.det / K.det :=
    div_pos (mul_pos (by norm_num) hp.det_pos) hk.det_pos
  refine (Real.log_le_sub_one_of_pos hpos).trans ?_
  have hd : 3 * G.det / K.det = 3 * (1 - e ⬝ᵥ y) := by
    rw [hdet]
    field_simp [hk.det_pos.ne']
  rw [hd]
  linarith

-- In the eigenbasis, U i j squared gives the weight of eigenvalue j in row i.
set_option maxHeartbeats 800000 in
lemma odd_log_moments {ι : Type} [Fintype ι] [DecidableEq ι] (K C : Matrix ι ι ℝ)
    (hk : K.PosDef) (hd : ∀ i, C i i = 1)
    (a c : ℝ) (ha : 0 < a) (hc : c = 4 / a)
    (hK : K = a • (1 : Matrix ι ι ℝ) + (4 : ℝ) • C)
    (b A : ι → ℝ)
    (h : ∀ i x, 0 < 1 + c * x → Real.log (1 + c * x) ≤ c * x - A i * x ^ 2 + b i * x ^ 3) :
    Real.log (K.det / a ^ Fintype.card ι) ≤ ∑ i,
      (c - A i * (C * C) i i + b i * (C * C * C) i i) := by
  let U := hk.1.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
  let x (j : ι) := (hk.1.eigenvalues j - a) / 4
  have hxe (j : ι) : 1 + c * x j = hk.1.eigenvalues j / a := by
    dsimp [x]
    rw [hc]
    field_simp
    ring
  have hxp (j : ι) : 0 < 1 + c * x j := by
    rw [hxe]
    exact div_pos (hk.eigenvalues_pos j) ha
  have hs : K = Φ (diagonal hk.1.eigenvalues) := hk.1.spectral_theorem
  have hC : C = Φ (diagonal x) := by
    have hh : diagonal x = (1 / 4 : ℝ) •
        (diagonal hk.1.eigenvalues - a • (1 : Matrix ι ι ℝ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, x]
      ring
    rw [hh, map_smul, map_sub, map_smul, map_one, ← hs, hK, add_sub_cancel_left, smul_smul]
    norm_num
  have he (f : ι → ℝ) (i : ι) :
      (Φ (diagonal f)) i i = ∑ j, U i j ^ 2 * f j := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial]
    ring
  have hw (j : ι) : ∑ i, U i j ^ 2 = 1 := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => M j j) U.2.1
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      star_trivial, Matrix.one_apply_eq, sq] using hh
  have hprod : K.det / a ^ Fintype.card ι = ∏ j, (1 + c * x j) := by
    simp_rw [hxe]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    exact congrArg (fun v : ℝ => v / a ^ Fintype.card ι) hk.1.det_eq_prod_eigenvalues
  rw [hprod, Real.log_prod (fun j _ => (hxp j).ne')]
  calc
    _ = ∑ i, ∑ j, U i j ^ 2 * Real.log (1 + c * x j) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ ∑ i, ∑ j, U i j ^ 2 * (c * x j - A i * x j ^ 2 + b i * x j ^ 3) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h i (x j) (hxp j)) (sq_nonneg _)
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : c = c * C i i := by rw [hd, mul_one]
      conv_rhs => lhs; lhs; rw [h1]
      rw [hC, ← map_mul, diagonal_mul_diagonal, ← map_mul, diagonal_mul_diagonal,
        he, he, he, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring

lemma odd_spectral {ι : Type} [Fintype ι] [DecidableEq ι] (G C : Matrix ι ι ℝ)
    (hp : G.PosDef) (hd : ∀ i, C i i = 1)
    (a c : ℝ) (ha : 0 < a) (hc : c = 4 / a)
    (hG : G + Matrix.of (fun _ _ => (1 : ℝ)) = a • (1 : Matrix ι ι ℝ) + (4 : ℝ) • C)
    (t z b A : ι → ℝ)
    (h : ∀ i, 0 < t i ∧ 0 < b i ∧
      A i = c ^ 2 / (2 * (1 + c * t i)) + 3 * b i * t i / 2 ∧
      3 * b i * (1 + c * t i) ≤ c ^ 3 ∧ c ^ 3 ≤ 3 * b i * (1 + c * t i) ^ 2 ∧
      Real.log (1 + c * t i) ≤ c * t i - A i * t i ^ 2 + b i * t i ^ 3) :
    Real.log (3 * G.det / a ^ Fintype.card ι) ≤ 2 + ∑ i,
      (c - A i * (C * C) i i + b i * (C * C * C) i i - 6 * z i +
        3 * a * (z i)^2 + 12 * ∑ j, C i j * z i * z j) := by
  let K := G + of (fun _ _ => (1 : ℝ))
  have hJ : (of (fun _ _ : ι => (1 : ℝ))).PosSemidef := by
    have hh : of (fun _ _ : ι => (1 : ℝ)) =
        vecMulVec (fun _ : ι => (1 : ℝ)) (star (fun _ : ι => (1 : ℝ))) := by
      ext i j
      simp [vecMulVec]
    rw [hh]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hk : K.PosDef := hp.add_posSemidef hJ
  have hc' : 0 < c := by rw [hc]; positivity
  have hm := odd_log_moments K C hk hd a c ha hc hG b A (by
    intro i x hx
    obtain ⟨ht, hb, hA, hlo, hhi, hlog⟩ := h i
    exact odd_log_cubic hc' ht hb hA hlo hhi hlog hx)
  have hr := odd_log_rank_one hp hk rfl z
  have hq : 3 * (z ⬝ᵥ (K *ᵥ z)) =
      ∑ i, (3 * a * (z i) ^ 2 + 12 * ∑ j, C i j * z i * z j) := by
    change K = _ at hG
    rw [hG, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : ∑ j, C i j * z i * z j = z i * ∑ j, C i j * z j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    ring
  have he : 3 * G.det / a ^ Fintype.card ι =
      (3 * G.det / K.det) * (K.det / a ^ Fintype.card ι) := by
    field_simp [hk.det_pos.ne']
  rw [he, Real.log_mul
    (div_pos (mul_pos (by norm_num) hp.det_pos) hk.det_pos).ne'
    (div_pos hk.det_pos (pow_pos ha _)).ne']
  refine (add_le_add hr hm).trans ?_
  rw [hq]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact le_of_eq (by ring)

-- Summing the local estimates over the weighted graph

section
open Finset

-- The off-diagonal square sums play the role of weighted degrees.
private lemma odd_degrees {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (d : ι → ℤ) (hdeg : ∀ i, (C * C) i i = d i + 1) (i : ι) :
    ∑ j ∈ univ.erase i, (C i j)^2 = d i := by
  have h : ∑ j, (C i j)^2 = (C * C) i i := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [hs j i, sq]
  rw [sum_erase_eq_sub (mem_univ i), h, hdeg, hd]
  ring

private lemma odd_pair {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (i j : ι) (hij : i ≠ j) :
    ∑ k ∈ (univ.erase i).erase j, C i k * C j k = (C * C) i j - 2 * C i j := by
  have h : ∑ k, C i k * C j k = (C * C) i j := by
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [hs j k]
  rw [sum_erase_eq_sub (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
    sum_erase_eq_sub (mem_univ _), h, hd, hd, hs j i]
  ring

private lemma odd_pair_data {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (ht : ∀ i j, i ≠ j → (C i j = 0 ∨ C i j = 1) →
      ∃ k, k ≠ i ∧ k ≠ j ∧ C i k ≠ C j k)
    (d : ι → ℤ) (hdeg : ∀ i, (C * C) i i = d i + 1)
    (i j : ι) (hij : i ≠ j) :
    (C i j)^2 ≤ d i ∧ (C i j)^2 ≤ d j ∧
    ((C * C) i j - 2 * C i j)^2 ≤ (d i - (C i j)^2)*(d j - (C i j)^2) ∧
    (d i = d j → C i j = 1 → (C * C) i j ≤ d i) := by
  let S := (univ.erase i).erase j
  have hi : ∑ k ∈ S, (C i k)^2 = d i - (C i j)^2 := by
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨hij.symm, mem_univ _⟩), odd_degrees C hs hd d hdeg]
  have hj : ∑ k ∈ S, (C j k)^2 = d j - (C i j)^2 := by
    unfold S
    rw [erase_right_comm, sum_erase_eq_sub (mem_erase.mpr ⟨hij, mem_univ _⟩),
      odd_degrees C hs hd d hdeg, hs j i]
  have hp : ∑ k ∈ S, C i k * C j k = (C * C) i j - 2 * C i j :=
    odd_pair C hs hd i j hij
  refine ⟨sub_nonneg.mp (hi ▸ sum_nonneg fun k _ => sq_nonneg (C i k)),
    sub_nonneg.mp (hj ▸ sum_nonneg fun k _ => sq_nonneg (C j k)), ?_, ?_⟩
  · rw [← hi, ← hj, ← hp]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  · intro he h1
    obtain ⟨k,hki,hkj,hk⟩ := ht i j hij (Or.inr h1)
    have hpos : (0:ℤ) < ∑ l ∈ S, (C i l - C j l)^2 := by
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨k, by simp [S, hki, hkj],
        sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
    have eq (l : ι) : (C i l - C j l)^2 = (C i l)^2 + (C j l)^2 - 2*(C i l*C j l) := by ring
    simp_rw [eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, hi, hj, hp, h1] at hpos
    omega

-- A positive leaf has all its off-diagonal mass at its unique neighbour.
private lemma odd_leaf {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (d : ι → ℤ) (hdeg : ∀ i, (C * C) i i = d i + 1)
    (i p : ι) (hpi : p ≠ i) (hp : d p = 1) (hip : C i p = 1)
    (k : ι) (hkp : k ≠ p) (hki : k ≠ i) : C p k = 0 := by
  have h : ∑ l ∈ (univ.erase p).erase i, (C p l)^2 = 0 := by
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨hpi.symm, mem_univ _⟩),
      odd_degrees C hs hd d hdeg, hs p i, hip, hp]
    norm_num
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h k
    (by simp [hkp, hki]))

-- For degree two, a negative charge arises only from a positive leaf.
-- There cannot be two such leaves, and the other edge offsets this charge.
private lemma odd_fee {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (ht : ∀ i j, i ≠ j → (C i j = 0 ∨ C i j = 1) →
      ∃ k, k ≠ i ∧ k ≠ j ∧ C i k ≠ C j k)
    (d : ι → ℤ) (hdeg : ∀ i, (C * C) i i = d i + 1)
    (η : ℝ) (heta : 0 ≤ η) (i : ι) :
    0 ≤ ∑ j ∈ univ.erase i, if C i j = 0 then (0 : ℝ) else
      if d i = 2 ∧ (C*C) i j = 2 * C i j then
        (if d j = 1 ∧ C i j = 1 then -η else η) else 0 := by
  by_cases hi : d i = 2
  · by_cases hex : ∃ p, p ≠ i ∧ d p = 1 ∧ C i p = 1
    · obtain ⟨p,hpi,hp,hip⟩ := hex
      have hleaf := odd_leaf C hs hd d hdeg i p hpi hp hip
      have uniq (j : ι) (hji : j ≠ i) (hjp : j ≠ p) : ¬ (d j = 1 ∧ C i j = 1) := by
        rintro ⟨hj,hij⟩
        obtain ⟨k,hkp,hkj,hk⟩ := ht p j hjp.symm (Or.inl (hleaf j hjp hji))
        apply hk
        by_cases hki : k = i
        · rw [hki, hs p i, hs j i, hip, hij]
        · rw [hleaf k hkp hki, odd_leaf C hs hd d hdeg i j hji hj hij k hkj hki]
      let S := (univ.erase i).erase p
      have hS : ∑ j ∈ S, (C i j)^2 = 1 := by
        rw [sum_erase_eq_sub (mem_erase.mpr ⟨hpi, mem_univ _⟩),
          odd_degrees C hs hd d hdeg, hi, hip]
        norm_num
      obtain ⟨q,hq,hqne⟩ := exists_ne_zero_of_sum_ne_zero (hS.trans_ne one_ne_zero)
      have hqi := ne_of_mem_erase (mem_of_mem_erase hq)
      have hqp := ne_of_mem_erase hq
      have hq0 : C i q ≠ 0 := by intro h; simp [h] at hqne
      have hrest : ∑ k ∈ S.erase q, (C i k)^2 = 0 := by
        have hn : 0 ≤ ∑ k ∈ S.erase q, (C i k)^2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [sum_erase_eq_sub hq, hS] at hn ⊢
        have := sq_pos_of_ne_zero hq0
        omega
      have hdot : (C*C) i q = 2 * C i q := by
        apply sub_eq_zero.mp
        rw [← odd_pair C hs hd i q hqi.symm]
        apply sum_eq_zero
        intro k hk
        have hki := ne_of_mem_erase (mem_of_mem_erase hk)
        have hkq := ne_of_mem_erase hk
        by_cases hkp : k = p
        · rw [hkp, hs q p, hleaf q hqp hqi, mul_zero]
        · have hz : C i k = 0 := sq_eq_zero_iff.mp
            ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrest k
              (by simp [S, hki, hkp, hkq]))
          rw [hz, zero_mul]
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hpi, mem_univ _⟩), ← add_sum_erase _ _ hq]
      have htail : 0 ≤ ∑ j ∈ S.erase q, if C i j = 0 then (0 : ℝ) else
          if d i = 2 ∧ (C*C) i j = 2 * C i j then
            (if d j = 1 ∧ C i j = 1 then -η else η) else 0 := by
        apply sum_nonneg
        intro j hj
        have hz : C i j = 0 := sq_eq_zero_iff.mp
          ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrest j hj)
        simp [hz]
      rw [if_neg hq0, if_pos (And.intro hi hdot), if_neg (uniq q hqi hqp)]
      have hfirst : -η ≤ if C i p = 0 then (0 : ℝ) else
          if d i = 2 ∧ (C*C) i p = 2 * C i p then
            (if d p = 1 ∧ C i p = 1 then -η else η) else 0 := by
        split_ifs <;> linarith
      exact le_trans (by linarith : (0:ℝ) ≤ -η + (η + 0))
        (add_le_add hfirst (add_le_add le_rfl htail))
    · apply sum_nonneg
      intro j hj
      have hu : ¬ (d j = 1 ∧ C i j = 1) := fun h => hex ⟨j, ne_of_mem_erase hj, h⟩
      rw [if_neg hu]
      split_ifs <;> first | exact heta | exact le_rfl
  · simp [hi]

-- At most one row can be isolated. Its contribution is covered by the
-- strict surplus available from all non-isolated rows.
private lemma odd_isolated {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (ht : ∀ i j, i ≠ j → (C i j = 0 ∨ C i j = 1) →
      ∃ k, k ≠ i ∧ k ≠ j ∧ C i k ≠ C j k)
    (d : ι → ℤ) (hdeg : ∀ i, (C * C) i i = d i + 1)
    (M : ℤ → ℝ) (s : ℝ) (hsur : 0 < s)
    (hzero : M 0 < (Fintype.card ι - 1 : ℝ) * s) :
    ∑ i, (if d i = 0 then M 0 else -s) < 0 := by
  by_cases hex : ∃ i, d i = 0
  · obtain ⟨i,hi⟩ := hex
    have vanish (j : ι) (hj : d j = 0) (k : ι) (hkj : k ≠ j) : C j k = 0 := by
      have h := (odd_degrees C hs hd d hdeg j).trans hj
      exact sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h k (by simp [hkj]))
    have uniq (j : ι) (hj : j ∈ univ.erase i) : d j ≠ 0 := by
      intro hz
      have hji := ne_of_mem_erase hj
      obtain ⟨k,hki,hkj,hk⟩ := ht i j hji.symm (Or.inl (vanish i hi j hji))
      exact hk ((vanish i hi k hki).trans (vanish j hz k hkj).symm)
    rw [← add_sum_erase _ _ (mem_univ i), if_pos hi,
      sum_congr rfl (fun j hj => if_neg (uniq j hj)), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub (show 1 ≤ Fintype.card ι from Fintype.card_pos), Nat.cast_one]
    linarith
  · push Not at hex
    simp only [hex, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast Fintype.card_pos (α := ι)) (by linarith)

private lemma odd_swap_sum {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → ι → ℝ) :
    (∑ i, ∑ j ∈ univ.erase i, (F i j + F j i)) =
      2 * ∑ i, ∑ j ∈ univ.erase i, F i j := by
  simp only [sum_add_distrib, sum_erase_eq_sub (mem_univ _), sum_sub_distrib, two_mul]
  rw [sum_comm (f := fun i j => F j i)]
  ring

private lemma odd_row {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (d : ι → ℤ) (hdeg : ∀ i, (C * C) i i = d i + 1)
    (M b z : ℤ → ℝ) (s : ℝ) (i : ι) :
    (∑ j ∈ univ.erase i,
      (-(M (d i) + s) / (d i : ℝ) * (C i j : ℝ)^2 +
      b (d i) * (((d i : ℝ)+1)*(C i j : ℝ)^2 - (C i j : ℝ)*((C*C) i j : ℝ)) +
      12 * (z (d i)^2 * (C i j : ℝ)^2 - (C i j : ℝ) * z (d i) * z (d j)))) =
    (if d i = 0 then M 0 else -s) -
      (M (d i) + b (d i) * (((C * C * C) i i : ℝ) - ((d i : ℝ) + 1)^2) -
      12 * ((d i : ℝ) + 1) * (z (d i))^2 +
      12 * ∑ j, (C i j : ℝ) * z (d i) * z (d j)) := by
  have hsq : ∑ j ∈ univ.erase i, (C i j : ℝ)^2 = (d i : ℝ) := by
    exact_mod_cast odd_degrees C hs hd d hdeg i
  have hcu : ∑ j ∈ univ.erase i, (C i j : ℝ)*((C*C) i j : ℝ) =
      ((C*C*C) i i : ℝ) - ((d i : ℝ) + 1) := by
    have h : ∑ j, C i j * (C*C) i j = (C*C*C) i i := by
      conv_rhs => rw [Matrix.mul_apply]
      exact sum_congr rfl fun j _ => by rw [hs j i, mul_comm]
    rw [sum_erase_eq_sub (mem_univ _), hd, hdeg]
    push_cast
    rw [one_mul]
    exact congrArg (fun x : ℝ => x - ((d i : ℝ) + 1)) (by exact_mod_cast h)
  have hz : ∑ j ∈ univ.erase i, (C i j : ℝ)*z (d i)*z (d j) =
      (∑ j, (C i j : ℝ)*z (d i)*z (d j)) - z (d i)^2 := by
    rw [sum_erase_eq_sub (mem_univ _), hd]
    simp [sq]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, hsq, hcu, hz]
  by_cases hi : d i = 0
  · simp [hi]
    ring
  · rw [if_neg hi, div_mul_cancel₀ _ (by exact_mod_cast hi : (d i : ℝ) ≠ 0)]
    ring

-- Summing both orientations of each edge recovers the matrix moments.
set_option maxHeartbeats 600000 in
lemma odd_charges {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (C : Matrix ι ι ℤ) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (ht : ∀ i j, i ≠ j → (C i j = 0 ∨ C i j = 1) →
      ∃ k, k ≠ i ∧ k ≠ j ∧ C i k ≠ C j k)
    (d : ι → ℤ) (hdeg : ∀ i, (C * C) i i = d i + 1)
    (N : ℤ) (hN : ∀ i, 0 ≤ d i ∧ d i ≤ N)
    (M b z : ℤ → ℝ) (s η : ℝ) (hsur : 0 < s) (heta : 0 ≤ η)
    (hzero : M 0 < (Fintype.card ι - 1 : ℝ) * s)
    (hedge : ∀ x y k h : ℤ, 1 ≤ x → x ≤ N → 1 ≤ y → y ≤ N → k ≠ 0 →
      k ^ 2 ≤ x → k ^ 2 ≤ y → (h - 2*k)^2 ≤ (x - k^2)*(y - k^2) →
      (x = y → k = 1 → h ≤ x) →
      (if x = 2 ∧ h = 2*k then (if y = 1 ∧ k = 1 then -η else η) else 0) +
      (if y = 2 ∧ h = 2*k then (if x = 1 ∧ k = 1 then -η else η) else 0) ≤
      - ((M x + s) / x + (M y + s) / y) * (k : ℝ)^2 +
      b x * (((x : ℝ)+1)*k^2 - (k : ℝ)*h) + b y * (((y : ℝ)+1)*k^2 - (k : ℝ)*h) +
      12 * ((z x ^ 2 + z y ^ 2) * (k : ℝ)^2 - 2*k*z x*z y)) :
    (∑ i, (M (d i) + b (d i) * (((C * C * C) i i : ℝ) - ((d i : ℝ) + 1)^2) -
      12 * ((d i : ℝ) + 1) * (z (d i))^2 +
      12 * ∑ j, (C i j : ℝ) * z (d i) * z (d j))) < 0 := by
  let F (i j : ι) : ℝ := if C i j = 0 then 0 else
    if d i = 2 ∧ (C*C) i j = 2 * C i j then
      (if d j = 1 ∧ C i j = 1 then -η else η) else 0
  let D (i j : ι) : ℝ :=
    -(M (d i) + s) / (d i : ℝ) * (C i j : ℝ)^2 +
    b (d i) * (((d i : ℝ)+1)*(C i j : ℝ)^2 - (C i j : ℝ)*((C*C) i j : ℝ)) +
    12 * (z (d i)^2 * (C i j : ℝ)^2 - (C i j : ℝ) * z (d i) * z (d j))
  have hcc (i j : ι) : (C*C) j i = (C*C) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact sum_congr rfl fun t _ => by rw [hs j t, hs t i, mul_comm]
  have hloc (i j : ι) (hij : i ≠ j) : F i j + F j i ≤ D i j + D j i := by
    dsimp only [F, D]
    rw [hs j i, hcc i j]
    by_cases hk : C i j = 0
    · simp [hk]
    · obtain ⟨hi,hj,hcs,hstrict⟩ := odd_pair_data C hs hd ht d hdeg i j hij
      have hp : (1:ℤ) ≤ (C i j)^2 := sq_pos_of_ne_zero hk
      rw [if_neg hk, if_neg hk]
      apply (hedge (d i) (d j) (C i j) ((C*C) i j) (hp.trans hi) (hN i).2
        (hp.trans hj) (hN j).2 hk hi hj hcs hstrict).trans_eq
      ring
  have hsum : (∑ i, ∑ j ∈ univ.erase i, (F i j + F j i)) ≤
      ∑ i, ∑ j ∈ univ.erase i, (D i j + D j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => hloc i j (ne_of_mem_erase hj).symm
  rw [odd_swap_sum, odd_swap_sum] at hsum
  have hfee : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, F i j :=
    sum_nonneg fun i _ => odd_fee C hs hd ht d hdeg η heta i
  have hD : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, D i j :=
    hfee.trans (le_of_mul_le_mul_left hsum (by norm_num))
  unfold D at hD
  simp_rw [odd_row C hs hd d hdeg M b z s] at hD
  rw [sum_sub_distrib] at hD
  exact lt_of_le_of_lt (sub_nonneg.mp hD) (odd_isolated C hs hd ht d hdeg M s hsur hzero)
end

-- Exact pairwise certificates

-- Each tuple (B,Z,R) encodes the cubic coefficient b = B / 10^12,
-- a test-vector entry z = Z / 10^6 and an allowance R / 10^12.
-- For d > 0 the allowance equals b (d+1) + 12 z² - (M(d) + s) / d.
-- Its use clears every denominator in the pairwise tests.

-- For fixed degrees and edge weight, the right hand side is affine in
-- the inner product. The charge changes only at its central value.
private def oddOneEdge (L : List (ℤ × ℤ × ℤ)) (E x y k : ℤ) : Bool :=
  let u := L.getD x.toNat (0,0,0)
  let v := L.getD y.toNat (0,0,0)
  let r := Int.sqrt ((x - k^2)*(y - k^2))
  let m := 2*k
  let hi := if x = y ∧ k = 1 then x else m + r
  let cost (h : ℤ) := (u.2.2 + v.2.2) * k^2 - (u.1 + v.1) * k * h - 24 * k * u.2.1 * v.2.1
  let fee := (if x = 2 then (if y = 1 ∧ k = 1 then -E else E) else 0) +
    (if y = 2 then (if x = 1 ∧ k = 1 then -E else E) else 0)
  (decide (hi < m) || decide (fee ≤ cost m)) &&
    (decide (r = 0) || (decide (0 ≤ cost (m - r)) && decide (0 ≤ cost hi)))

def oddEdgeCheck (L : List (ℤ × ℤ × ℤ)) (N : ℕ) (E : ℤ) : Bool :=
  (List.range' 1 N).all fun i => (List.range' 1 N).all fun j =>
    (List.range' 1 (Nat.sqrt (min i j))).all fun t =>
      oddOneEdge L E i j t && oddOneEdge L E i j (-(t : ℤ))

lemma odd_edge_sound (L : List (ℤ × ℤ × ℤ)) (N : ℕ) (E : ℤ)
    (hcheck : oddEdgeCheck L N E = true)
    (x y k h : ℤ) (hx : 1 ≤ x) (hxN : x ≤ (N : ℤ)) (hy : 1 ≤ y) (hyN : y ≤ (N : ℤ))
    (hk : k ≠ 0) (hkx : k ^ 2 ≤ x) (hky : k ^ 2 ≤ y)
    (hcs : (h - 2*k)^2 ≤ (x - k^2)*(y - k^2)) (ht : x = y → k = 1 → h ≤ x) :
    (if x = 2 ∧ h = 2*k then (if y = 1 ∧ k = 1 then -E else E) else 0) +
    (if y = 2 ∧ h = 2*k then (if x = 1 ∧ k = 1 then -E else E) else 0) ≤
      ((L.getD x.toNat (0,0,0)).2.2 + (L.getD y.toNat (0,0,0)).2.2) * k^2 -
      ((L.getD x.toNat (0,0,0)).1 + (L.getD y.toNat (0,0,0)).1) * k * h -
      24 * k * (L.getD x.toNat (0,0,0)).2.1 * (L.getD y.toNat (0,0,0)).2.1 := by
  have hbound : (k.natAbs : ℤ) ≤ (Nat.sqrt (min x.toNat y.toNat) : ℤ) := by
    rw [← Int.abs_eq_natAbs, ← Int.sqrt_natCast, Int.abs_le_sqrt_iff_sq_le (by positivity),
      Nat.cast_min, Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ y)]
    exact le_min hkx hky
  have h1 := List.all_eq_true.mp hcheck x.toNat (List.mem_range'_1.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 y.toNat (List.mem_range'_1.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 k.natAbs (List.mem_range'_1.mpr (by omega))
  simp only [Bool.and_eq_true] at h3
  have hc : oddOneEdge L E x y k = true := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ y)] at h3
    rcases (show (k.natAbs : ℤ) = k ∨ -(k.natAbs : ℤ) = k by omega) with hpos | hneg
    · exact hpos ▸ h3.1
    · exact hneg ▸ h3.2
  simp only [oddOneEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  let r := Int.sqrt ((x - k^2)*(y - k^2))
  have hr : |h - 2*k| ≤ r := (Int.abs_le_sqrt_iff_sq_le
    (mul_nonneg (sub_nonneg.mpr hkx) (sub_nonneg.mpr hky))).mpr hcs
  have hlo : 2*k - r ≤ h := by have := (abs_le.mp hr).1; omega
  have hhi : h ≤ if x = y ∧ k = 1 then x else 2*k + r := by
    split
    · exact ht (by tauto) (by tauto)
    · have := (abs_le.mp hr).2
      omega
  by_cases he : h = 2*k
  · subst h
    simp only [and_true]
    exact hc.1.resolve_left (not_lt_of_ge hhi)
  · simp only [he, and_false, ↓reduceIte, add_zero]
    have hr0 : r ≠ 0 := by intro hz; rw [hz, abs_nonpos_iff, sub_eq_zero] at hr; contradiction
    obtain ⟨hl,hu⟩ := hc.2.resolve_left hr0
    rcases le_total 0 (((L.getD x.toNat (0,0,0)).1 + (L.getD y.toNat (0,0,0)).1) * k)
      with hpos | hneg
    · exact le_trans hu (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left hhi hpos) _) le_rfl)
    · exact le_trans hl (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonpos_left hlo hneg) _) le_rfl)

def oddTable11 : List (ℤ × ℤ × ℤ) :=
  [(22401117117, 83333, 0),
   (14212704860, 66667, 68099219436),
   (9904168009, 50000, 55120882047),
   (7334907645, 41667, 49037939854),
   (5669998218, 35714, 44365184500),
   (4524996656, 31250, 40658317897),
   (3701483919, 27778, 37621817138),
   (3088101904, 25000, 35071566793),
   (2618199771, 22727, 32888541717),
   (2249794394, 20833, 30991783165),
   (1955317424, 19231, 29324015333),
   (1716029258, 17857, 27842388613)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma odd_edges11 : oddEdgeCheck oddTable11 11 5150000000 = true := by
  decide +kernel

def oddTable15 : List (ℤ × ℤ × ℤ) :=
  [(7967188429, 62500, 0),
   (5626427391, 50000, 37540042897),
   (4211097736, 41667, 31292429778),
   (3283721624, 35714, 27446894725),
   (2639985285, 31250, 24739713773),
   (2173287450, 27778, 22685389149),
   (1823247010, 25000, 21046709916),
   (1553432472, 22727, 19693007431),
   (1340731519, 20833, 18545661985),
   (1169869964, 19231, 17554298278),
   (1030404861, 17857, 16684019886),
   (914988527, 16667, 15911526621),
   (818322469, 15625, 15218511427),
   (736503632, 14706, 14592215127),
   (666602783, 13889, 14022181833),
   (606385062, 13158, 13500390960),
   (554120231, 12500, 13020338096),
   (508451056, 11905, 12576877090),
   (468300243, 11364, 12165510764),
   (432803503, 10870, 11782615970),
   (401260653, 10417, 11425089078)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma odd_edges15 : oddEdgeCheck oddTable15 20 1000000000 = true := by
  decide +kernel

-- Certifying the row estimates and logarithms

-- Each row of the table is indexed by an off-diagonal square sum.
-- It contains b and a per-edge allowance R scaled by 10^12, and z
-- scaled by 10^6. All checks use exact arithmetic.
def oddB (L : List (ℤ × ℤ × ℤ)) (x : ℤ) : ℚ :=
  ((L.getD x.toNat (0,0,0)).1 : ℚ) / 1000000000000

def oddZ (L : List (ℤ × ℤ × ℤ)) (x : ℤ) : ℚ :=
  ((L.getD x.toNat (0,0,0)).2.1 : ℚ) / 1000000

def oddM (L : List (ℤ × ℤ × ℤ)) (n : ℕ) (s : ℚ) (x : ℤ) : ℚ :=
  if x = 0 then n*s - 1/1000000000000 else
    (oddB L x * (x+1) + 12*(oddZ L x)^2 -
      ((L.getD x.toNat (0,0,0)).2.2 : ℚ) / 1000000000000) * x - s

def expTaylor8 (x : ℚ) : ℚ :=
  1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6/720 + x^7/5040 + x^8/40320

def oddRows (L : List (ℤ × ℤ × ℤ)) (n N : ℕ) (a w s : ℚ) : Bool :=
  (List.range (N+1)).all fun i =>
    let x : ℤ := i
    let t : ℚ := (x:ℚ) + 1
    let c := 4/a
    let b := oddB L x
    let z := oddZ L x
    let A := c^2/(2*(1+c*t)) + 3*b*t/2
    let y := c*t - A*t^2 + b*t^3
    decide (0 < b ∧ 3*b*(1+c*t) ≤ c^3 ∧ c^3 ≤ 3*b*(1+c*t)^2 ∧
      0 ≤ y ∧ 1+c*t ≤ (expTaylor8 (y/4))^4 ∧
      c - A*t + b*t^2 - 6*z + (3*a+12*t)*z^2 + w ≤ oddM L n s x)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma odd_rows11 : oddRows oddTable11 10 11 8 (-147098/1000000) (850/1000000) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma odd_rows15 : oddRows oddTable15 14 20 12 (-101801/1000000) (100/1000000) = true := by
  decide +kernel

lemma log_check {u y : ℚ} (hu : 0 < u) (hy : 0 ≤ y)
    (h : u ≤ (expTaylor8 (y/4))^4) : Real.log (u:ℝ) ≤ (y:ℝ) := by
  have hy' : (0 : ℝ) ≤ (y:ℝ)/4 := by positivity
  have h1 : ((expTaylor8 (y/4) : ℚ):ℝ) =
      ∑ i ∈ Finset.range 9, ((y:ℝ)/4)^i / (i.factorial:ℝ) := by
    unfold expTaylor8
    push_cast
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 : (u : ℝ) ≤ (Real.exp ((y:ℝ)/4))^4 := by
    have hu' := (Rat.cast_le (K := ℝ)).mpr h
    rw [Rat.cast_pow, h1] at hu'
    exact hu'.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => by positivity)
      (Real.sum_le_exp_of_nonneg hy' 9) _)
  rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ) * ((y:ℝ)/4) = (y:ℝ) by push_cast; ring] at h2
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hu : 0 < (u:ℝ))).mpr h2

lemma log_lower {r u : ℝ} (hr : 0 ≤ r/4) (hr' : r/4 ≤ 1)
    (h : ((∑ i ∈ Finset.range 10, (r/4)^i / (i.factorial:ℝ)) +
      (r/4)^10 * ((10:ℕ)+1:ℝ) / ((10:ℕ).factorial * (10:ℝ)))^4 ≤ u) :
    r ≤ Real.log u := by
  have he := Real.exp_bound' hr hr' (n := 10) (by decide)
  have h' := (pow_le_pow_left₀ (Real.exp_pos _).le he 4).trans h
  rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ) * (r/4) = r by push_cast; ring] at h'
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h')).mpr h'

lemma log11 : (2:ℝ) - (10+1)*(-147098/1000000) ≤
    Real.log (3 * (2^10*319)^2 / 8^(10+1)) := by
  apply log_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log15 : (2:ℝ) - (14+1)*(-101801/1000000) ≤
    Real.log (3 * (2^14*25513)^2 / 12^(14+1)) := by
  apply log_lower <;> norm_num [Finset.sum_range_succ, Nat.factorial]

-- Passing from rational certificates to the real inequalities

lemma odd_row_sound (L : List (ℤ × ℤ × ℤ)) (n N : ℕ) (a w s : ℚ)
    (ha : 0 < a) (hcheck : oddRows L n N a w s = true)
    (x : ℤ) (hx : 0 ≤ x ∧ x ≤ N) :
    let t := (x:ℝ) + 1
    let c := 4/(a:ℝ)
    let b := (oddB L x : ℝ)
    let z := (oddZ L x : ℝ)
    let A := c^2/(2*(1+c*t)) + 3*b*t/2
    0 < t ∧ 0 < b ∧ 3*b*(1+c*t) ≤ c^3 ∧ c^3 ≤ 3*b*(1+c*t)^2 ∧
      Real.log (1+c*t) ≤ c*t - A*t^2 + b*t^3 ∧
      c - A*t + b*t^2 - 6*z + (3*a+12*t)*z^2 + w ≤ (oddM L n s x : ℝ) := by
  have hx0 := hx.1
  have hh := List.all_eq_true.mp hcheck x.toNat (List.mem_range.mpr (by omega))
  simp only [Int.toNat_of_nonneg hx0, decide_eq_true_eq] at hh
  obtain ⟨hb,hl,hu,hy,ht,hm⟩ := hh
  have hlog := log_check (by positivity) hy ht
  rify at hb hl hu hm
  push_cast at hlog
  exact ⟨by positivity,hb,hl,hu,hlog,hm⟩

lemma odd_ratio (L : List (ℤ × ℤ × ℤ)) (n : ℕ) (s : ℚ) (x : ℤ) (hx : 1 ≤ x) :
    ((oddM L n s x : ℝ) + s) / (x : ℝ) =
      (oddB L x : ℝ) * ((x:ℝ)+1) + 12*(oddZ L x : ℝ)^2 -
        ((L.getD x.toNat (0,0,0)).2.2:ℝ)/1000000000000 := by
  unfold oddM
  rw [if_neg (show x ≠ 0 by omega)]
  push_cast
  rw [sub_add_cancel, mul_div_cancel_right₀ _ (by exact_mod_cast (show x ≠ 0 by omega) : (x:ℝ) ≠ 0)]

set_option maxHeartbeats 600000 in
lemma odd_edge_real (L : List (ℤ × ℤ × ℤ)) (n N : ℕ) (s : ℚ) (E : ℤ)
    (hcheck : oddEdgeCheck L N E = true)
    (x y k h : ℤ) (hx : 1 ≤ x) (hxN : x ≤ N) (hy : 1 ≤ y) (hyN : y ≤ N)
    (hk : k ≠ 0) (hkx : k ^ 2 ≤ x) (hky : k ^ 2 ≤ y)
    (hcs : (h - 2*k)^2 ≤ (x - k^2)*(y - k^2)) (ht : x = y → k = 1 → h ≤ x) :
    let η := (E:ℝ)/1000000000000
    let M := fun u => (oddM L n s u : ℝ)
    let b := fun u => (oddB L u : ℝ)
    let z := fun u => (oddZ L u : ℝ)
    (if x = 2 ∧ h = 2*k then (if y = 1 ∧ k = 1 then -η else η) else 0) +
    (if y = 2 ∧ h = 2*k then (if x = 1 ∧ k = 1 then -η else η) else 0) ≤
      - ((M x + s) / x + (M y + s) / y) * (k : ℝ)^2 +
      b x * (((x : ℝ)+1)*k^2 - (k : ℝ)*h) + b y * (((y : ℝ)+1)*k^2 - (k : ℝ)*h) +
      12 * ((z x ^ 2 + z y ^ 2) * (k : ℝ)^2 - 2*k*z x*z y) := by
  have h0 := odd_edge_sound L N E hcheck x y k h hx hxN hy hyN hk hkx hky hcs ht
  have h1 := (Int.cast_le (R := ℝ)).mpr h0
  push_cast [apply_ite (Int.cast (R := ℝ))] at h1
  have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 1000000000000)
  dsimp only
  rw [odd_ratio L n s x hx, odd_ratio L n s y hy]
  unfold oddB oddZ
  push_cast
  refine le_trans ?_ (le_trans h2 ?_)
  · simp only [add_div, ite_div, neg_div, zero_div, le_refl]
  · exact le_of_eq (by ring)

-- Applying the estimates to the remaining orders

-- The cubic estimates are local. Summing their diagonal contributions
-- converts the eigenvalue estimate into the weighted edge inequality.
set_option maxHeartbeats 1000000 in
lemma odd_contradiction {n : ℕ} (C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hp : G.PosDef) (hs : ∀ i j, C i j = C j i) (hd : ∀ i, C i i = 1)
    (ht : ∀ i j, i ≠ j → (C i j = 0 ∨ C i j = 1) →
      ∃ k, k ≠ i ∧ k ≠ j ∧ C i k ≠ C j k)
    (L : List (ℤ × ℤ × ℤ)) (N : ℕ) (a w s : ℚ) (E : ℤ)
    (ha : 0 < a) (hsur : 0 < s) (het : 0 ≤ E)
    (hG : G + Matrix.of (fun _ _ => (1 : ℝ)) =
      (a:ℝ) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) + (4:ℝ) • C.map (fun x => (x:ℝ)))
    (hdeg : ∀ i, 0 ≤ (C*C) i i - 1 ∧ (C*C) i i - 1 ≤ N)
    (hedge : oddEdgeCheck L N E = true) (hrow : oddRows L n N a w s = true)
    (hlog : 2 - ((n:ℝ)+1)*w ≤ Real.log (3 * G.det / (a:ℝ)^(n+1))) : False := by
  let R := C.map (fun x => (x:ℝ))
  let d (i : Fin (n+1)) := (C*C) i i - 1
  let M (x : ℤ) := (oddM L n s x : ℝ)
  let b (x : ℤ) := (oddB L x : ℝ)
  let z (x : ℤ) := (oddZ L x : ℝ)
  let c := 4/(a:ℝ)
  let t (i) := (d i : ℝ) + 1
  let A (i) := c^2/(2*(1+c*t i)) + 3*b (d i)*t i/2
  have hzero : M 0 < (Fintype.card (Fin (n+1)) - 1 : ℝ) * s := by
    simp [M, oddM]
  have sumneg := odd_charges C hs hd ht d (fun i => by simp [d]) N hdeg M b z
    (s:ℝ) ((E:ℝ)/1000000000000) (by positivity) (by positivity) hzero
    (odd_edge_real L n N s E hedge)
  have hR2 (i) : (R*R) i i = t i := by
    simp [R,t,d,Matrix.mul_apply]
  have hR3 (i) : (R*R*R) i i = ((C*C*C) i i : ℝ) := by
    simp [R, Matrix.mul_apply]
  have hv (i) := odd_row_sound L n N a w s ha hrow (d i) (hdeg i)
  have hspec := odd_spectral G R hp (fun i => by simp [R,hd]) a c (by positivity) rfl hG
      t (fun i => z (d i)) (fun i => b (d i)) A (fun i => by
        obtain ⟨ht',hb,hlo,hhi,hlog',_⟩ := hv i
        exact ⟨ht',hb,rfl,hlo,hhi,hlog'⟩)
  rw [Fintype.card_fin] at hspec
  have hstep : (∑ i, ((c - A i * (R*R) i i + b (d i) * (R*R*R) i i - 6*z (d i) +
      3*(a:ℝ)*z (d i)^2 + 12 * ∑ j, R i j * z (d i) * z (d j)) + (w:ℝ))) < 0 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) sumneg
    have hh : c - A i*t i + b (d i)*(t i)^2 - 6*z (d i) +
        (3*(a:ℝ)+12*t i)*z (d i)^2 + w ≤ M (d i) := (hv i).2.2.2.2.2
    rw [hR2, hR3]
    change _ ≤ M (d i) + b (d i) * (((C*C*C) i i : ℝ) - (t i)^2) -
      12*t i*z (d i)^2 + 12 * ∑ j, R i j * z (d i) * z (d j)
    linarith only [hh]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hstep
  linarith only [hspec,hlog,hstep]

set_option maxHeartbeats 700000 in
lemma odd_order {n : ℕ} (g q : ℤ) (hn : 0 < n) (hord : (n:ℤ)+1 = 4*q+3)
    (hg : 0 < g) (hq : ¬q ∣ g^2) (hq' : ¬(q+1) ∣ g^2)
    (L : List (ℤ × ℤ × ℤ)) (N : ℕ) (a w s : ℚ) (E : ℤ)
    (ha : 0 < a) (haq : a = 4*(q:ℚ)) (hsur : 0 < s) (het : 0 ≤ E)
    (x : ℝ) (hx : 0 < x)
    (hbound : ((n:ℝ)+1) - (12*((N:ℝ)+1)-3*n)/(((n:ℝ)+1)*n) ≤ x)
    (hdx : ((n:ℝ)+1) * x^n < (2^n * (g:ℝ))^2)
    (hedge : oddEdgeCheck L N E = true) (hrow : oddRows L n N a w s = true)
    (hlog : 2 - ((n:ℝ)+1)*w ≤ Real.log (3 * (2^n * (g:ℝ))^2 / (a:ℝ)^(n+1))) :
    ¬ IsDet01 n g := by
  intro hh
  obtain ⟨G,r,hdet,hp,hd,hs,_,hmod,hr,_⟩ := gram_data hg hh
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => (G i j + 1)/4 - (if i = j then q else 0)
  have hC (i j) : G i j = 4 * ((if i = j then q else 0) + C i j) - 1 := by
    have hv := hmod i j
    rw [if_pos (hr (by omega) i j)] at hv
    simp only [C, Matrix.of_apply]
    omega
  have hdC (i) : C i i = 1 := by simp [C, hd]; omega
  have hsC (i j) : C i j = C j i := by simp only [C, of_apply, hs i j, eq_comm]
  have ht := odd_not_twins C G q g hsC hdC hC hdet hq hq'
  let H := G.map (fun z => (z:ℝ))
  have he (i j) (h : i ≠ j) : H i j = 4*(C i j : ℝ) - 1 := by
    simp [H, hC i j, h]
  have hH : H.det = (2^n * (g:ℝ))^2 := by
    unfold H
    rw [← Int.cast_det, hdet]
    push_cast
    rfl
  have hN := odd_degree hn C H hp (fun i => by simp [H,hd]) hsC hdC he N x hx
    (by simpa using hbound) (hH.symm ▸ hdx)
  have hblock : H + Matrix.of (fun _ _ => (1 : ℝ)) =
      (a:ℝ) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) +
        (4:ℝ) • C.map (fun x => (x:ℝ)) := by
    ext i j
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    change (G i j:ℝ) + 1 = _
    rw [hC,haq]
    split_ifs <;> push_cast <;> ring
  have hlog' : 2 - ((n:ℝ)+1)*w ≤ Real.log (3 * H.det / (a:ℝ)^(n+1)) := by
    rw [hH]; exact hlog
  exact odd_contradiction C H hp hsC hdC ht L N a w s E ha hsur het hblock hN hedge hrow hlog'

lemma gap8 : ¬ IsDet01 8 55 := by
  intro h
  obtain ⟨G,r,hdet,hp,hd,_,hb,hmod,hr,_⟩ := gram_data (by norm_num : (0:ℤ)<55) h
  apply not_nine _ hp (fun i => by norm_num [hd])
  · intro i j
    have hv := hmod i j
    rw [if_pos (hr (by decide) i j)] at hv
    exact ⟨G i j, rfl, by norm_num at hv; exact hv, by simpa using hb i j⟩
  · rw [← Int.cast_det, hdet]
    norm_num

lemma gap10 : ¬ IsDet01 10 319 := by
  refine odd_order 319 2 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    oddTable11 11 8 (-147098/1000000) (850/1000000) 5150000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (548/55) (by norm_num) (by norm_num) (by norm_num)
    odd_edges11 odd_rows11 ?_
  push_cast
  simpa using log11

lemma gap14 : ¬ IsDet01 14 25513 := by
  refine odd_order 25513 3 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
    oddTable15 20 12 (-101801/1000000) (100/1000000) 1000000000 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 14 (by norm_num) (by norm_num) (by norm_num)
    odd_edges15 odd_rows15 ?_
  push_cast
  simpa using log15

-- Explicit binary witnesses

private lemma witness_sum (n : ℕ) (f : ℕ → ℤ) :
    (∑ i : Fin n, f i.val) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simp [ih]

private lemma witness_prod (n : ℕ) (f : ℕ → ℤ) :
    (∏ i : Fin n, f i.val) = ((List.range n).map f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, List.range_succ, List.map_append, List.prod_append]
    simp [ih]

-- Each row mask encodes the binary row from its least significant bit up.
-- Certify the determinant by a lower triangular change of rows L, checking
-- that L A is upper triangular and comparing the two diagonal products.
private lemma det_witness {n : ℕ} {d : ℤ} (rows : List ℕ) (lower : List (List ℤ))
    (check :
      let a (i j : ℕ) : ℤ := if (rows.getD i 0).testBit j then 1 else 0
      let l (i j : ℕ) : ℤ := if j ≤ i then (lower.getD i []).getD j 0 else 0
      let u (i j : ℕ) := ((List.range n).map fun k => l i k * a k j).sum
      let ld := ((List.range n).map fun i => l i i).prod
      ((List.range n).all fun i => (List.range i).all fun j => u i j == 0) = true ∧
      ld ≠ 0 ∧ ((List.range n).map fun i => u i i).prod = ld * d) : IsDet01 n d := by
  let a (i j : ℕ) : ℤ := if (rows.getD i 0).testBit j then 1 else 0
  let l (i j : ℕ) : ℤ := if j ≤ i then (lower.getD i []).getD j 0 else 0
  let u (i j : ℕ) := ((List.range n).map fun k => l i k * a k j).sum
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => a i.val j.val
  let L : Matrix (Fin n) (Fin n) ℤ := fun i j => l i.val j.val
  obtain ⟨hu, hne, hd⟩ := check
  have mul (i j : Fin n) : (L * A) i j = u i.val j.val := by
    rw [Matrix.mul_apply]
    exact witness_sum n (fun k => l i.val k * a k j.val)
  have lo : L.IsLowerTriangular := by
    intro i j h
    have hlt : i.val < j.val := h
    exact if_neg (not_le.mpr hlt)
  have up : (L * A).IsUpperTriangular := by
    intro i j h
    have hi := List.all_eq_true.mp hu i.val (List.mem_range.mpr i.isLt)
    rw [mul]
    exact beq_iff_eq.mp (List.all_eq_true.mp hi j.val (List.mem_range.mpr h))
  have hL : L.det = ((List.range n).map fun i => l i i).prod := by
    rw [det_of_isLowerTriangular L lo]
    exact witness_prod n (fun i => l i i)
  have hU : (L * A).det = ((List.range n).map fun i => u i i).prod := by
    rw [det_of_isUpperTriangular up]
    simp_rw [mul]
    exact witness_prod n (fun i => u i i)
  refine ⟨A, ?_, ?_⟩
  · intro i j
    change a i.val j.val = 0 ∨ a i.val j.val = 1
    unfold a
    split <;> simp
  · rw [det_mul, hL, hd] at hU
    exact mul_left_cancel₀ hne hU

-- The following normalized matrices may have their rows and columns
-- permuted to keep the elimination certificates small.
-- Sylvester matrix of order 8.
set_option maxHeartbeats 2000000 in
lemma witness7 : IsDet01 7 32 := by
  refine det_witness [75, 30, 45, 120, 51, 102, 85]
    [[1],
     [0, 1],
     [-1, 1, 1],
     [0, 0, 0, 1],
     [-1, 0, 0, 1, 1],
     [0, -1, 0, 1, 0, 1],
     [1, -1, -1, 1, -1, 1, 1]] ?_
  decide +kernel

-- Found by single-entry changes increasing the absolute determinant.
set_option maxHeartbeats 2000000 in
lemma witness8 : IsDet01 8 56 := by
  refine det_witness [179, 46, 156, 232, 117, 91, 198, 141]
    [[1],
     [0, 1],
     [0, 0, 1],
     [0, 0, 0, 1],
     [-1, 1, -2, 1, 1],
     [-1, 0, 0, -1, 0, 1],
     [0, -1, 0, 1, 0, 0, 1],
     [4, -4, 2, 3, -3, -3, 3, 2]] ?_
  decide +kernel

-- Two circulant sign matrices of order 5 with complementary autocorrelations.
set_option maxHeartbeats 2000000 in
lemma witness9 : IsDet01 9 144 := by
  refine det_witness [125, 358, 404, 314, 456, 143, 242, 417, 339]
    [[1],
     [0, 1],
     [0, 0, 1],
     [0, -1, 1, 1],
     [0, 1, -1, -1, 1],
     [-1, -1, 1, 0, 0, 1],
     [0, 0, 0, -1, 1, 0, 1],
     [-1, 0, 1, 0, 1, 0, 0, 1],
     [-1, 1, 1, 1, 1, -1, -2, 1, 1]] ?_
  decide +kernel

-- Found by single-entry changes increasing the absolute determinant.
set_option maxHeartbeats 2000000 in
lemma witness10 : IsDet01 10 320 := by
  refine det_witness [775, 94, 197, 691, 430, 372, 962, 668, 617, 409]
    [[1],
     [0, 1],
     [-1, 1, 1],
     [-2, 1, 1, 1],
     [0, -1, 0, 0, 1],
     [-1, -2, 0, 1, 2, 1],
     [-1, 0, 1, 0, 0, 0, 1],
     [0, -1, 0, 0, 0, 0, 1, 1],
     [2, -2, -2, -1, -1, 1, 2, 2, 1],
     [-1, 1, 1, 0, 1, 0, -1, -2, -1, 1]] ?_
  decide +kernel

-- Paley construction using the nonzero squares modulo 11.
set_option maxHeartbeats 2000000 in
lemma witness11 : IsDet01 11 1458 := by
  refine det_witness [371, 970, 559, 1656, 948, 1683, 221, 1449, 1254, 1861, 1310]
    [[1],
     [0, 1],
     [-1, 0, 1],
     [0, 0, 0, 1],
     [1, 0, -1, 1, 1],
     [-1, 0, 0, 0, 0, 1],
     [2, 1, -1, -1, 0, -2, 1],
     [0, 1, -1, -1, 1, 0, 0, 1],
     [-1, -1, 0, 1, -1, 1, 0, 0, 1],
     [-1, 0, 0, 1, 0, 1, -1, 0, 0, 1],
     [-1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1]] ?_
  decide +kernel

-- Cyclic projective plane from the difference set {0, 1, 3, 9} modulo 13.
set_option maxHeartbeats 2000000 in
lemma witness12 : IsDet01 12 3645 := by
  refine det_witness [757, 942, 3908, 1437, 3753, 1135, 1754, 2499, 1843, 2591, 3254, 2424]
    [[1],
     [0, 1],
     [0, 0, 1],
     [-1, 0, 0, 1],
     [0, 0, 1, -1, 1],
     [-1, -1, 0, 1, -1, 1],
     [0, -1, 2, -1, 1, 0, 1],
     [0, 1, 1, 0, 1, -2, 0, 1],
     [-1, 0, 2, 0, 1, -1, 0, 0, 1],
     [0, 0, 1, -1, 1, -1, 0, 0, 0, 1],
     [-1, -1, 1, 0, 1, 0, 0, 0, 0, 0, 1],
     [-2, -2, 2, -2, 3, -2, -2, 2, -2, 3, 3, 2]] ?_
  decide +kernel

-- Two circulant sign matrices of order 7 with complementary autocorrelations.
set_option maxHeartbeats 2000000 in
lemma witness13 : IsDet01 13 9477 := by
  refine det_witness [791, 3538, 5724, 2127, 3884, 1765, 5098, 6513, 6326, 1083, 7683, 5517, 2713]
    [[1],
     [0, 1],
     [0, 0, 1],
     [-1, 0, 0, 1],
     [0, 0, -1, 0, 1],
     [-1, 1, 0, 0, 0, 1],
     [2, -2, 0, -1, 0, -1, 1],
     [-2, 3, -2, 2, 3, -1, -3, 1],
     [0, -2, 1, 0, -2, 0, 1, 0, 1],
     [-3, 4, -2, 2, 3, 0, -4, 0, 0, 1],
     [-1, 1, 0, 0, 1, 0, -1, 0, 0, 0, 1],
     [-2, -1, 1, 0, 0, -2, 0, 2, 2, -2, 3, 1],
     [4, 7, -7, 4, 6, 6, -4, -6, -6, 4, -9, -7, 4]] ?_
  decide +kernel

-- Smith–Cohn matrix in W. P. Orrick, arXiv:math/0401179, equation (5.11).
set_option maxHeartbeats 2000000 in
lemma witness14 : IsDet01 14 25515 := by
  refine det_witness [1935, 15617, 8573, 11240, 9443, 6837, 5584, 14494, 6747, 11860, 7276, 13158, 3378, 13880]
    [[1],
     [-1, 1],
     [0, -1, 1],
     [0, 0, 0, 1],
     [-1, -1, 1, 0, 1],
     [0, 0, -1, 1, 0, 1],
     [1, 1, -3, 2, -1, 2, 1],
     [-2, 0, 3, -2, 1, -2, -2, 1],
     [2, -4, -1, 0, -1, 2, 0, -3, 2],
     [-1, 2, -1, 1, 0, 0, -1, 1, 0, 1],
     [-2, 4, -2, 1, 0, 0, -1, 2, 0, 1, 1],
     [2, -3, -1, -3, -2, 2, 4, -3, 2, -4, 3, 1],
     [0, 0, 4, 4, 4, -4, -6, 2, -4, 7, -6, -3, 1],
     [-2, 3, 1, 1, 2, -2, -2, 3, -2, 2, -3, 1, -2, 2]] ?_
  decide +kernel

end SmallDet

open SmallDet

theorem OMA.solution : OMA.R_oeis_a013588_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨31, 32, by decide, gap7, witness7, by decide⟩
  · exact ⟨55, 56, by decide, gap8, witness8, by decide⟩
  · exact ⟨143, 144, by decide, gap9, witness9, by decide⟩
  · exact ⟨319, 320, by decide, gap10, witness10, by decide⟩
  · exact ⟨1457, 1458, by decide, gap11, witness11, by decide⟩
  · exact ⟨3644, 3645, by decide, gap12, witness12, by decide⟩
  · exact ⟨9476, 9477, by decide, gap13, witness13, by decide⟩
  · exact ⟨25513, 25515, by decide, gap14, witness14, by decide⟩
