import OMAStatements.S_mo_222565

-- Problem: Inequality among domino tilings of large triomino shapes
-- Upstream: formal-conjectures statements/mo-222565.lean:0 (declaration OMA.S_mo_222565.main)

namespace OMA.MO222565

open scoped Matrix BigOperators
open OMA.S_mo_222565

instance : DecidableRel Adj := fun c d => by unfold Adj; infer_instance

section PSD

open Matrix

lemma det_one_add_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w v : ι → ℝ) :
    (1 + Matrix.of (fun i j => w i * v j)).det = 1 + dotProduct v w := by
  let : Invertible (1 : Matrix Unit Unit ℝ) := invertibleOne
  let : Invertible (1 : Matrix ι ι ℝ) := invertibleOne
  let B : Matrix Unit ι ℝ := Matrix.of (fun _ j => -v j)
  let C : Matrix ι Unit ℝ := Matrix.of (fun i _ => w i)
  have h1 := Matrix.det_fromBlocks₁₁ (1 : Matrix Unit Unit ℝ) B C (1 : Matrix ι ι ℝ)
  have h2 := Matrix.det_fromBlocks₂₂ (1 : Matrix Unit Unit ℝ) B C (1 : Matrix ι ι ℝ)
  have hM : (1 : Matrix ι ι ℝ) - C * ⅟(1 : Matrix Unit Unit ℝ) * B =
      1 + Matrix.of (fun i j => w i * v j) := by
    ext i j
    simp [B, C, Matrix.mul_apply, sub_eq_add_neg]
  have hN : (1 : Matrix Unit Unit ℝ) - B * ⅟(1 : Matrix ι ι ℝ) * C =
      Matrix.of (fun _ _ => 1 + dotProduct v w) := by
    ext i j
    simp [B, C, Matrix.mul_apply, dotProduct, sub_eq_add_neg]
  rw [hM, Matrix.det_one, one_mul] at h1
  rw [hN, Matrix.det_one, one_mul] at h2
  have hdetN : (Matrix.of (fun (_ _ : Unit) => 1 + dotProduct v w)).det = 1 + dotProduct v w := by
    rw [Matrix.det_unique]
    rfl
  rw [hdetN] at h2
  linarith

lemma posDef_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

lemma det_add_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : ℝ) (v : ι → ℝ) :
    (A + Matrix.of (fun i j => c * v i * v j)).det =
      A.det * (1 + c * dotProduct v (A⁻¹.mulVec v)) := by
  let w : ι → ℝ := A⁻¹.mulVec (c • v)
  have hAw : A.mulVec w = c • v := by
    simp [w, Matrix.mulVec_mulVec, posDef_mul_inv hA]
  have hfac : A + Matrix.of (fun i j => c * v i * v j) =
      A * (1 + Matrix.of (fun i j => w i * v j)) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply]
    have hmul : ∑ k, A i k * (w k * v j) = (A.mulVec w) i * v j := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rw [hmul, hAw]
    simp [mul_assoc]
  rw [hfac, Matrix.det_mul, det_one_add_rankOne]
  have hdot : dotProduct v w = c * dotProduct v (A⁻¹.mulVec v) := by
    simp [w, Matrix.mulVec_smul, dotProduct_smul]
  rw [hdot]

lemma posSemidef_quad_nonneg {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (x : ι → ℝ) :
    0 ≤ dotProduct x (X.mulVec x) := by
  have h := hX.2 (Finsupp.equivFunOnFinite.symm x)
  have happ : ∀ i, (Finsupp.equivFunOnFinite.symm x) i = x i :=
    fun i => congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply x) i
  have heq : (Finsupp.equivFunOnFinite.symm x).sum
      (fun i xi => (Finsupp.equivFunOnFinite.symm x).sum (fun j xj => star xi * X i j * xj)) =
      dotProduct x (X.mulVec x) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    congr 1; ext i
    rw [Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
    congr 1; ext j
    rw [happ i, happ j]; ring
  linarith

lemma quadForm_inv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B X : Matrix ι ι ℝ} (hB : B.PosDef) (hX : X.PosSemidef) (v : ι → ℝ) :
    dotProduct v ((B + X)⁻¹.mulVec v) ≤ dotProduct v (B⁻¹.mulVec v) := by
  have hBX : (B + X).PosDef := hB.add_posSemidef hX
  let u : ι → ℝ := (B + X)⁻¹.mulVec v
  let w : ι → ℝ := B⁻¹.mulVec v
  have hBw : B.mulVec w = v := by
    simp [w, Matrix.mulVec_mulVec, posDef_mul_inv hB]
  have hBXu : B.mulVec u + X.mulVec u = v := by
    have : (B + X).mulVec u = v := by
      simp [u, Matrix.mulVec_mulVec, posDef_mul_inv hBX]
    simpa [Matrix.add_mulVec] using this
  have hBsym : ∀ i j, B i j = B j i := by
    intro i j
    have h := congr_fun (congr_fun hB.1 j) i
    simpa [Matrix.conjTranspose] using h
  have h1 : 0 ≤ dotProduct (w - u) (B.mulVec (w - u)) :=
    posSemidef_quad_nonneg hB.posSemidef (w - u)
  have h2 : 0 ≤ dotProduct u (X.mulVec u) :=
    posSemidef_quad_nonneg hX u
  have hsym : dotProduct w (B.mulVec u) = dotProduct u (B.mulVec w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j
    rw [hBsym j i]; ring
  have hexp : dotProduct (w - u) (B.mulVec (w - u)) + dotProduct u (X.mulVec u) =
      dotProduct v w - dotProduct v u := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym, hBw]
    have hsum : dotProduct u (B.mulVec u) + dotProduct u (X.mulVec u) = dotProduct u v := by
      rw [← dotProduct_add, hBXu]
    have hwv : dotProduct w v = dotProduct v w := dotProduct_comm w v
    have huv : dotProduct u v = dotProduct v u := dotProduct_comm u v
    linarith
  linarith

lemma posSemidef_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) (v : ι → ℝ) :
    (Matrix.of (fun i j => c * v i * v j)).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose, mul_comm, mul_left_comm]
  · intro x
    have hcalc : x.sum (fun i xi => x.sum (fun j xj =>
        star xi * (Matrix.of (fun i j => c * v i * v j)) i j * xj)) =
        c * (x.sum (fun i xi => v i * xi)) ^ 2 := by
      simp only [Matrix.of_apply, star_trivial, sq]
      rw [Finsupp.sum_fintype _ _ (by simp)]
      rw [Finsupp.sum_fintype _ _ (by simp)]
      calc ∑ i : ι, x.sum (fun j xj => x i * (c * v i * v j) * xj)
          = ∑ i : ι, (c * (v i * x i)) * ∑ j : ι, v j * x j := by
              congr 1; ext i
              rw [Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
              congr 1; ext j; ring
        _ = c * ((∑ i : ι, v i * x i) * ∑ j : ι, v j * x j) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              ring
    rw [hcalc]
    positivity

lemma det_step_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B X : Matrix ι ι ℝ} (hB : B.PosDef) (hX : X.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (v : ι → ℝ) :
    B.det * (B + Matrix.of (fun i j => c * v i * v j) + X).det ≤
      (B + Matrix.of (fun i j => c * v i * v j)).det * (B + X).det := by
  have hBX : (B + X).PosDef := hB.add_posSemidef hX
  have hcomm : B + Matrix.of (fun i j => c * v i * v j) + X =
      (B + X) + Matrix.of (fun i j => c * v i * v j) := by
    abel
  rw [hcomm, det_add_rankOne hBX, det_add_rankOne hB]
  have hq : dotProduct v ((B + X)⁻¹.mulVec v) ≤ dotProduct v (B⁻¹.mulVec v) :=
    quadForm_inv_le hB hX v
  have hmul : 1 + c * dotProduct v ((B + X)⁻¹.mulVec v) ≤ 1 + c * dotProduct v (B⁻¹.mulVec v) := by
    linarith [mul_le_mul_of_nonneg_left hq hc]
  have hpos : 0 ≤ B.det * (B + X).det := mul_nonneg hB.det_pos.le hBX.det_pos.le
  calc B.det * ((B + X).det * (1 + c * dotProduct v ((B + X)⁻¹.mulVec v)))
      = (B.det * (B + X).det) * (1 + c * dotProduct v ((B + X)⁻¹.mulVec v)) := by ring
    _ ≤ (B.det * (B + X).det) * (1 + c * dotProduct v (B⁻¹.mulVec v)) :=
        mul_le_mul_of_nonneg_left hmul hpos
    _ = B.det * (1 + c * dotProduct v (B⁻¹.mulVec v)) * (B + X).det := by ring

lemma posSemidef_sum_rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    ∃ (c : ι → ℝ) (v : ι → ι → ℝ), (∀ k, 0 ≤ c k) ∧
      X = ∑ k : ι, Matrix.of (fun i j => c k * v k i * v k j) := by
  have hH : X.IsHermitian := hX.1
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary.1
  let c : ι → ℝ := hH.eigenvalues
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU : Uᵀ * U = 1 := by
    have hmem : star U * U = 1 := hH.eigenvectorUnitary.2.1
    rwa [hUstar] at hmem
  have hXeq : X = U * Matrix.diagonal c * Uᵀ := by
    have hspec := hH.spectral_theorem
    simpa [U, c, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_id,
      hUstar] using hspec
  refine ⟨c, fun k i => U i k, ?_, ?_⟩
  · intro k
    have hXU : X * U = U * Matrix.diagonal c := by
      calc X * U = U * Matrix.diagonal c * (Uᵀ * U) := by rw [hXeq, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = U * Matrix.diagonal c := by rw [hU, Matrix.mul_one]
    have hcol : X.mulVec (fun i => U i k) = c k • (fun i => U i k) := by
      ext i
      have := congr_fun (congr_fun hXU i) k
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using this
    have hnorm : dotProduct (fun i => U i k) (fun i => U i k) = 1 := by
      have := congr_fun (congr_fun hU k) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using this
    have hnonneg : 0 ≤ dotProduct (fun i => U i k) (X.mulVec (fun i => U i k)) :=
      posSemidef_quad_nonneg hX (fun i => U i k)
    rw [hcol, dotProduct_smul, hnorm, smul_eq_mul, mul_one] at hnonneg
    exact hnonneg
  · rw [hXeq]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.sum_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    congr 1; ext k; ring

theorem det_mul_det_add_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B₀ X₁ X₂ : Matrix ι ι ℝ}
    (hB₀ : B₀.PosDef) (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef) :
    B₀.det * (B₀ + X₁ + X₂).det ≤ (B₀ + X₁).det * (B₀ + X₂).det := by
  rcases posSemidef_sum_rankOne hX₁ with ⟨c, v, hc, rfl⟩
  let R : ι → Matrix ι ι ℝ := fun k => Matrix.of (fun i j => c k * v k i * v k j)
  have hR : ∀ k, (R k).PosSemidef := fun k => posSemidef_rankOne (hc k) (v k)
  suffices ∀ s : Finset ι,
      B₀.det * (B₀ + ∑ k ∈ s, R k + X₂).det ≤ (B₀ + ∑ k ∈ s, R k).det * (B₀ + X₂).det by
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let S : Matrix ι ι ℝ := ∑ k ∈ s, R k
    have hS : S.PosSemidef := by
      have : ∀ t : Finset ι, (∑ k ∈ t, R k).PosSemidef := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [Matrix.PosSemidef.zero]
        | @insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact (hR b).add iht
      exact this s
    have hBS : (B₀ + S).PosDef := hB₀.add_posSemidef hS
    have hBSX : (B₀ + S + X₂).PosDef := hBS.add_posSemidef hX₂
    have hstep := det_step_rankOne hBS hX₂ (hc a) (v a)
    have hcomm1 : B₀ + (R a + S) + X₂ = B₀ + S + R a + X₂ := by abel
    have hcomm2 : B₀ + (R a + S) = B₀ + S + R a := by abel
    rw [hcomm1, hcomm2]
    have hmul := mul_le_mul ih hstep
      (mul_nonneg hBS.det_pos.le ((hBS.add_posSemidef (hR a)).add_posSemidef hX₂).det_pos.le)
      (mul_nonneg hBS.det_pos.le (hB₀.add_posSemidef hX₂).det_pos.le)
    have hcancel : 0 < (B₀ + S).det * (B₀ + S + X₂).det :=
      mul_pos hBS.det_pos hBSX.det_pos
    nlinarith

end PSD

section Kasteleyn

/-- A downward-closed finite grid region whose rows all have even length. -/
def IsYoungEven (R : Finset (ℕ × ℕ)) : Prop :=
  (∀ x y, (x, y) ∈ R → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ R) ∧
  (∀ x y, (2 * x, y) ∈ R ↔ (2 * x + 1, y) ∈ R)

lemma adj_symm {c d : ℕ × ℕ} (h : Adj c d) : Adj d c := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma adj_parity {c d : ℕ × ℕ} (h : Adj c d) : (c.1 + c.2) % 2 ≠ (d.1 + d.2) % 2 := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega

abbrev White (R : Finset (ℕ × ℕ)) := {c : R // (c.1.1 + c.1.2) % 2 = 0}
abbrev Black (R : Finset (ℕ × ℕ)) := {c : R // (c.1.1 + c.1.2) % 2 = 1}

/-- The horizontal reference tiling pairing `(2k, y)` with `(2k + 1, y)`. -/
def refFun (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (c : R) : R :=
  if h : c.1.1 % 2 = 0 then
    ⟨(c.1.1 + 1, c.1.2), by
      have h1 : (2 * (c.1.1 / 2), c.1.2) ∈ R := by
        have heq : 2 * (c.1.1 / 2) = c.1.1 := by omega
        rw [heq]; exact c.2
      have h2 := (hR.2 (c.1.1 / 2) c.1.2).mp h1
      have heq : 2 * (c.1.1 / 2) + 1 = c.1.1 + 1 := by omega
      rwa [heq] at h2⟩
  else
    ⟨(c.1.1 - 1, c.1.2), by
      have h1 : (2 * (c.1.1 / 2) + 1, c.1.2) ∈ R := by
        have heq : 2 * (c.1.1 / 2) + 1 = c.1.1 := by omega
        rw [heq]; exact c.2
      have h2 := (hR.2 (c.1.1 / 2) c.1.2).mpr h1
      have heq : 2 * (c.1.1 / 2) = c.1.1 - 1 := by omega
      rwa [heq] at h2⟩

lemma refFun_invol (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (c : R) :
    refFun R hR (refFun R hR c) = c := by
  ext1
  unfold refFun
  by_cases h : c.1.1 % 2 = 0
  · simp only [h, ↓reduceDIte]
    have h' : ¬ (c.1.1 + 1) % 2 = 0 := by omega
    simp only [h', ↓reduceDIte]
    exact Prod.ext (by omega) rfl
  · simp only [h, ↓reduceDIte]
    have h' : (c.1.1 - 1) % 2 = 0 := by omega
    simp only [h', ↓reduceDIte]
    exact Prod.ext (by omega) rfl

lemma refFun_adj (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (c : R) :
    Adj (refFun R hR c).1 c.1 := by
  unfold refFun
  by_cases h : c.1.1 % 2 = 0
  · simp only [h, ↓reduceDIte]
    exact Or.inr ⟨rfl, Or.inr rfl⟩
  · simp only [h, ↓reduceDIte]
    exact Or.inr ⟨rfl, Or.inl (by omega)⟩

def refTiling (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) : Tilings R :=
  ⟨refFun R hR, fun c => ⟨refFun_adj R hR c, refFun_invol R hR c⟩⟩

def refEquiv (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) : White R ≃ Black R where
  toFun w := ⟨refFun R hR w.1, by
    have h := adj_parity (refFun_adj R hR w.1)
    have hw := w.2
    omega⟩
  invFun b := ⟨refFun R hR b.1, by
    have h := adj_parity (refFun_adj R hR b.1)
    have hb := b.2
    omega⟩
  left_inv w := Subtype.ext (refFun_invol R hR w.1)
  right_inv b := Subtype.ext (refFun_invol R hR b.1)

/-- Bipartite Kasteleyn edge weight: 1 on horizontal edges, I on vertical edges, 0 otherwise. -/
noncomputable def kWeight (c d : ℕ × ℕ) : ℂ :=
  if c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1) then 1
  else if c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2) then Complex.I
  else 0

lemma kWeight_eq_zero_of_not_adj {c d : ℕ × ℕ} (h : ¬ Adj c d) : kWeight c d = 0 := by
  unfold kWeight
  have h1 : ¬ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1)) := fun hc => h (Or.inr hc)
  have h2 : ¬ (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) := fun hc => h (Or.inl hc)
  simp [h1, h2]

lemma kWeight_horiz {c d : ℕ × ℕ} (h : c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1)) :
    kWeight c d = 1 := by
  unfold kWeight
  simp [h]

lemma kWeight_vert {c d : ℕ × ℕ} (h : c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) :
    kWeight c d = Complex.I := by
  unfold kWeight
  have hnot : ¬ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1)) := by omega
  rw [if_neg hnot, if_pos h]

/-- The Kasteleyn matrix of `R`, indexed by white cells using `refEquiv` to match columns. -/
noncomputable def KMat (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) :
    Matrix (White R) (White R) ℂ :=
  Matrix.of fun w w' => kWeight w.1.1 (refEquiv R hR w').1.1

/-- Permutation of `White R` induced by a domino tiling `f`. -/
def permOfTiling (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (f : Tilings R) :
    Equiv.Perm (White R) where
  toFun w := (refEquiv R hR).symm ⟨f.1 w.1, by
    have h := adj_parity (f.2 w.1).1
    have hw := w.2
    omega⟩
  invFun w := ⟨f.1 (refEquiv R hR w).1, by
    have h := adj_parity (f.2 (refEquiv R hR w).1).1
    have hb := (refEquiv R hR w).2
    omega⟩
  left_inv w := by
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    exact (f.2 w.1).2
  right_inv w := by
    apply (refEquiv R hR).injective
    apply Subtype.ext
    simp only [Equiv.apply_symm_apply]
    exact (f.2 (refEquiv R hR w).1).2

lemma refEquiv_permOfTiling (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (f : Tilings R)
    (w : White R) : (refEquiv R hR (permOfTiling R hR f w)).1 = f.1 w.1 := by
  simp [permOfTiling]

lemma permOfTiling_refTiling (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) :
    permOfTiling R hR (refTiling R hR) = 1 := by
  apply Equiv.ext; intro w
  apply (refEquiv R hR).injective
  apply Subtype.ext
  rw [refEquiv_permOfTiling]
  rfl

def ValidPerm (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (σ : Equiv.Perm (White R)) : Prop :=
  ∀ w : White R, Adj w.1.1 (refEquiv R hR (σ w)).1.1

def tilingEquivValidPerm (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) :
    Tilings R ≃ {σ : Equiv.Perm (White R) // ValidPerm R hR σ} where
  toFun f := ⟨permOfTiling R hR f, fun w => by
    rw [refEquiv_permOfTiling]
    exact adj_symm (f.2 w.1).1⟩
  invFun s :=
    ⟨fun c =>
      if h : (c.1.1 + c.1.2) % 2 = 0 then
        (refEquiv R hR (s.1 ⟨c, h⟩)).1
      else
        (s.1.symm ((refEquiv R hR).symm ⟨c, by omega⟩)).1,
    by
      intro c
      by_cases h : (c.1.1 + c.1.2) % 2 = 0
      · simp only [h, ↓reduceDIte]
        have hpar : ((refEquiv R hR (s.1 ⟨c, h⟩)).1.1.1 +
            (refEquiv R hR (s.1 ⟨c, h⟩)).1.1.2) % 2 = 1 := (refEquiv R hR (s.1 ⟨c, h⟩)).2
        have hne : ¬ ((refEquiv R hR (s.1 ⟨c, h⟩)).1.1.1 +
            (refEquiv R hR (s.1 ⟨c, h⟩)).1.1.2) % 2 = 0 := by omega
        refine ⟨adj_symm (s.2 ⟨c, h⟩), ?_⟩
        simp only [hne, ↓reduceDIte]
        have hsub : (⟨(refEquiv R hR (s.1 ⟨c, h⟩)).1, hpar⟩ : Black R) =
            refEquiv R hR (s.1 ⟨c, h⟩) := rfl
        rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · simp only [h, ↓reduceDIte]
        have h1 : (c.1.1 + c.1.2) % 2 = 1 := by omega
        let w : White R := s.1.symm ((refEquiv R hR).symm ⟨c, h1⟩)
        have hw : (w.1.1.1 + w.1.1.2) % 2 = 0 := w.2
        have hback : (refEquiv R hR (s.1 w)).1 = c := by
          dsimp only [w]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        refine ⟨?_, ?_⟩
        · have hadj := s.2 w
          rwa [hback] at hadj
        · change (if h' : (w.1.1.1 + w.1.1.2) % 2 = 0 then (refEquiv R hR (s.1 ⟨w.1, h'⟩)).1 else _) = c
          simp only [hw, ↓reduceDIte]
          exact hback⟩
  left_inv f := by
    apply Subtype.ext; funext c
    dsimp only
    by_cases h : (c.1.1 + c.1.2) % 2 = 0
    · simp only [h, ↓reduceDIte, refEquiv_permOfTiling]
    · simp only [h, ↓reduceDIte]
      have h1 : (c.1.1 + c.1.2) % 2 = 1 := by omega
      show (f.1 (refEquiv R hR ((refEquiv R hR).symm ⟨c, h1⟩)).1) = f.1 c
      rw [Equiv.apply_symm_apply]
  right_inv s := by
    apply Subtype.ext; apply Equiv.ext; intro w
    apply (refEquiv R hR).injective
    apply Subtype.ext
    have hw : (w.1.1.1 + w.1.1.2) % 2 = 0 := w.2
    rw [refEquiv_permOfTiling]
    dsimp only
    simp [hw]

/-- Signed Kasteleyn term of a tiling `f`. -/
noncomputable def tilingSign (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (f : Tilings R) : ℂ :=
  (Equiv.Perm.sign (permOfTiling R hR f) : ℂ) * ∏ w : White R, kWeight w.1.1 (f.1 w.1).1

lemma tilingSign_refTiling (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) :
    tilingSign R hR (refTiling R hR) = 1 := by
  unfold tilingSign
  rw [permOfTiling_refTiling, map_one]
  simp only [Units.val_one, Int.cast_one, one_mul]
  apply Finset.prod_eq_one
  intro w _
  apply kWeight_horiz
  change (w.1.1.2 = (refFun R hR w.1).1.2 ∧
    (w.1.1.1 + 1 = (refFun R hR w.1).1.1 ∨ (refFun R hR w.1).1.1 + 1 = w.1.1.1))
  unfold refFun
  by_cases h : w.1.1.1 % 2 = 0
  · simp [h]
  · simp only [h, ↓reduceDIte, true_and]
    right; omega

/-- A `2 × 2` flip preserves `tilingSign`. -/
lemma tilingSign_eq_of_square_flip (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R)
    (f f' : Tilings R) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : (x, y) ∈ R)
    (hH : f.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
            ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ ∧
          f.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ = ⟨(x, y), hxy⟩)
    (hV : f'.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
            ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ ∧
          f'.1 ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ = ⟨(x, y), hxy⟩)
    (hout : ∀ c : R, c.1 ≠ (x - 1, y - 1) → c.1 ≠ (x, y - 1) → c.1 ≠ (x - 1, y) → c.1 ≠ (x, y) →
        f'.1 c = f.1 c) :
    tilingSign R hR f' = tilingSign R hR f := by
  let c00 : R := ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩
  let c10 : R := ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩
  let c01 : R := ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩
  let c11 : R := ⟨(x, y), hxy⟩
  have hf00 : f.1 c00 = c10 := hH.1
  have hf01 : f.1 c01 = c11 := hH.2
  have hf'00 : f'.1 c00 = c01 := hV.1
  have hf'10 : f'.1 c10 = c11 := hV.2
  have hf10 : f.1 c10 = c00 := by rw [← hf00, (f.2 c00).2]
  have hf11 : f.1 c11 = c01 := by rw [← hf01, (f.2 c01).2]
  have hf'01 : f'.1 c01 = c00 := by rw [← hf'00, (f'.2 c00).2]
  have hf'11 : f'.1 c11 = c10 := by rw [← hf'10, (f'.2 c10).2]
  have hmain : ∀ (w₁ w₂ : White R), w₁ ≠ w₂ →
      (∀ w : White R, w ≠ w₁ → w ≠ w₂ → f'.1 w.1 = f.1 w.1) →
      f'.1 w₁.1 = f.1 w₂.1 → f'.1 w₂.1 = f.1 w₁.1 →
      kWeight w₁.1.1 (f.1 w₁.1).1 = 1 → kWeight w₂.1.1 (f.1 w₂.1).1 = 1 →
      kWeight w₁.1.1 (f'.1 w₁.1).1 = Complex.I → kWeight w₂.1.1 (f'.1 w₂.1).1 = Complex.I →
      tilingSign R hR f' = tilingSign R hR f := by
    intro w₁ w₂ hne hrest hsw1 hsw2 hk1 hk2 hk1' hk2'
    have hperm : permOfTiling R hR f' = permOfTiling R hR f * Equiv.swap w₁ w₂ := by
      apply Equiv.ext; intro w
      apply (refEquiv R hR).injective
      apply Subtype.ext
      rw [refEquiv_permOfTiling, Equiv.Perm.mul_apply, refEquiv_permOfTiling]
      by_cases h1 : w = w₁
      · subst h1; simp [Equiv.swap_apply_left, hsw1]
      · by_cases h2 : w = w₂
        · subst h2; simp [Equiv.swap_apply_right, hsw2]
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hrest w h1 h2]
    unfold tilingSign
    rw [hperm, map_mul, Equiv.Perm.sign_swap hne]
    push_cast
    have hprod : ∏ w : White R, kWeight w.1.1 (f'.1 w.1).1 =
        -(∏ w : White R, kWeight w.1.1 (f.1 w.1).1) := by
      have hw₂_mem : w₂ ∈ Finset.univ.erase w₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₁),
          ← Finset.mul_prod_erase (Finset.univ.erase w₁) _ hw₂_mem]
      rw [← Finset.mul_prod_erase Finset.univ (fun w => kWeight w.1.1 (f.1 w.1).1) (Finset.mem_univ w₁),
          ← Finset.mul_prod_erase (Finset.univ.erase w₁) (fun w => kWeight w.1.1 (f.1 w.1).1) hw₂_mem]
      have hsame : ∏ w ∈ (Finset.univ.erase w₁).erase w₂, kWeight w.1.1 (f'.1 w.1).1 =
          ∏ w ∈ (Finset.univ.erase w₁).erase w₂, kWeight w.1.1 (f.1 w.1).1 := by
        apply Finset.prod_congr rfl
        intro w hw
        have hne2 : w ≠ w₂ := (Finset.mem_erase.mp hw).1
        have hne1 : w ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        rw [hrest w hne1 hne2]
      rw [hsame, hk1, hk2, hk1', hk2']
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hprod]
    ring
  by_cases hpar : (x + y) % 2 = 0
  · let w₁ : White R := ⟨c00, by dsimp [c00]; omega⟩
    let w₂ : White R := ⟨c11, by dsimp [c11]; omega⟩
    apply hmain w₁ w₂
    · intro heq
      have := congr_arg (fun w : White R => w.1.1.1) heq
      dsimp [w₁, w₂, c00, c11] at this
      omega
    · intro w h1 h2
      apply hout w.1
      · intro h; apply h1; exact Subtype.ext (Subtype.ext h)
      · intro h; have := w.2; rw [h] at this; dsimp at this; omega
      · intro h; have := w.2; rw [h] at this; dsimp at this; omega
      · intro h; apply h2; exact Subtype.ext (Subtype.ext h)
    · change f'.1 c00 = f.1 c11; rw [hf'00, hf11]
    · change f'.1 c11 = f.1 c00; rw [hf'11, hf00]
    · change kWeight c00.1 (f.1 c00).1 = 1; rw [hf00]; exact kWeight_horiz ⟨rfl, Or.inl (by dsimp [c00, c10]; omega)⟩
    · change kWeight c11.1 (f.1 c11).1 = 1; rw [hf11]; exact kWeight_horiz ⟨rfl, Or.inr (by dsimp [c11, c01]; omega)⟩
    · change kWeight c00.1 (f'.1 c00).1 = Complex.I; rw [hf'00]; exact kWeight_vert ⟨rfl, Or.inl (by dsimp [c00, c01]; omega)⟩
    · change kWeight c11.1 (f'.1 c11).1 = Complex.I; rw [hf'11]; exact kWeight_vert ⟨rfl, Or.inr (by dsimp [c11, c10]; omega)⟩
  · let w₁ : White R := ⟨c10, by dsimp [c10]; omega⟩
    let w₂ : White R := ⟨c01, by dsimp [c01]; omega⟩
    apply hmain w₁ w₂
    · intro heq
      have := congr_arg (fun w : White R => w.1.1.1) heq
      dsimp [w₁, w₂, c10, c01] at this
      omega
    · intro w h1 h2
      apply hout w.1
      · intro h; have := w.2; rw [h] at this; dsimp at this; omega
      · intro h; apply h1; exact Subtype.ext (Subtype.ext h)
      · intro h; apply h2; exact Subtype.ext (Subtype.ext h)
      · intro h; have := w.2; rw [h] at this; dsimp at this; omega
    · change f'.1 c10 = f.1 c01; rw [hf'10, hf01]
    · change f'.1 c01 = f.1 c10; rw [hf'01, hf10]
    · change kWeight c10.1 (f.1 c10).1 = 1; rw [hf10]; exact kWeight_horiz ⟨rfl, Or.inr (by dsimp [c10, c00]; omega)⟩
    · change kWeight c01.1 (f.1 c01).1 = 1; rw [hf01]; exact kWeight_horiz ⟨rfl, Or.inl (by dsimp [c01, c11]; omega)⟩
    · change kWeight c10.1 (f'.1 c10).1 = Complex.I; rw [hf'10]; exact kWeight_vert ⟨rfl, Or.inl (by dsimp [c10, c11]; omega)⟩
    · change kWeight c01.1 (f'.1 c01).1 = Complex.I; rw [hf'01]; exact kWeight_vert ⟨rfl, Or.inr (by dsimp [c01, c00]; omega)⟩

-- ============================================================
-- Thurston Height Function and 2x2 Flip Connectivity
-- ============================================================

def hDom {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) : Bool :=
  if h : (x, y) ∈ R then decide ((f.1 ⟨(x, y), h⟩).1 = (x + 1, y)) else false

def vDom {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) : Bool :=
  if h : (x, y) ∈ R then decide ((f.1 ⟨(x, y), h⟩).1 = (x, y + 1)) else false

lemma hDom_true_iff {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) :
    hDom f x y = true ↔ ∃ h : (x, y) ∈ R, (f.1 ⟨(x, y), h⟩).1 = (x + 1, y) := by
  unfold hDom
  by_cases h : (x, y) ∈ R <;> simp [h]

lemma vDom_true_iff {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) :
    vDom f x y = true ↔ ∃ h : (x, y) ∈ R, (f.1 ⟨(x, y), h⟩).1 = (x, y + 1) := by
  unfold vDom
  by_cases h : (x, y) ∈ R <;> simp [h]

lemma hDom_eq_true_of_right {R : Finset (ℕ × ℕ)} (f : Tilings R) {x y : ℕ}
    (hx : 0 < x) (h : (x, y) ∈ R) (hf : (f.1 ⟨(x, y), h⟩).1 = (x - 1, y)) :
    hDom f (x - 1) y = true := by
  have hmem : (x - 1, y) ∈ R := by
    rw [← hf]; exact (f.1 ⟨(x, y), h⟩).2
  rw [hDom_true_iff]
  refine ⟨hmem, ?_⟩
  have heq : (⟨(x - 1, y), hmem⟩ : R) = f.1 ⟨(x, y), h⟩ := Subtype.ext hf.symm
  rw [heq, (f.2 _).2]
  exact Prod.ext (by dsimp; omega) rfl

lemma vDom_eq_true_of_up {R : Finset (ℕ × ℕ)} (f : Tilings R) {x y : ℕ}
    (hy : 0 < y) (h : (x, y) ∈ R) (hf : (f.1 ⟨(x, y), h⟩).1 = (x, y - 1)) :
    vDom f x (y - 1) = true := by
  have hmem : (x, y - 1) ∈ R := by
    rw [← hf]; exact (f.1 ⟨(x, y), h⟩).2
  rw [vDom_true_iff]
  refine ⟨hmem, ?_⟩
  have heq : (⟨(x, y - 1), hmem⟩ : R) = f.1 ⟨(x, y), h⟩ := Subtype.ext hf.symm
  rw [heq, (f.2 _).2]
  exact Prod.ext rfl (by dsimp; omega)

lemma hDom_right_partner {R : Finset (ℕ × ℕ)} (f : Tilings R) {x y : ℕ}
    (hx : 0 < x) (hd : hDom f (x - 1) y = true) :
    ∃ h : (x, y) ∈ R, (f.1 ⟨(x, y), h⟩).1 = (x - 1, y) := by
  rcases (hDom_true_iff f (x - 1) y).mp hd with ⟨hmem, hf⟩
  have h1 : x - 1 + 1 = x := by omega
  rw [h1] at hf
  have hmem' : (x, y) ∈ R := by rw [← hf]; exact (f.1 ⟨(x - 1, y), hmem⟩).2
  refine ⟨hmem', ?_⟩
  have heq : (⟨(x, y), hmem'⟩ : R) = f.1 ⟨(x - 1, y), hmem⟩ := Subtype.ext hf.symm
  rw [heq, (f.2 _).2]

lemma vDom_up_partner {R : Finset (ℕ × ℕ)} (f : Tilings R) {x y : ℕ}
    (hy : 0 < y) (hd : vDom f x (y - 1) = true) :
    ∃ h : (x, y) ∈ R, (f.1 ⟨(x, y), h⟩).1 = (x, y - 1) := by
  rcases (vDom_true_iff f x (y - 1)).mp hd with ⟨hmem, hf⟩
  have h1 : y - 1 + 1 = y := by omega
  rw [h1] at hf
  have hmem' : (x, y) ∈ R := by rw [← hf]; exact (f.1 ⟨(x, y - 1), hmem⟩).2
  refine ⟨hmem', ?_⟩
  have heq : (⟨(x, y), hmem'⟩ : R) = f.1 ⟨(x, y - 1), hmem⟩ := Subtype.ext hf.symm
  rw [heq, (f.2 _).2]

def paritySign (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

lemma paritySign_succ (n : ℕ) : paritySign (n + 1) = - paritySign n := by
  unfold paritySign
  split_ifs <;> omega

def hStep {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) : ℤ :=
  paritySign (x + y) * (if 0 < y ∧ vDom f x (y - 1) = true then -3 else 1)

def vStep {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) : ℤ :=
  - paritySign (x + y) * (if 0 < x ∧ hDom f (x - 1) y = true then -3 else 1)

lemma hStep_zero {R : Finset (ℕ × ℕ)} (f : Tilings R) (x : ℕ) :
    hStep f x 0 = paritySign x := by
  simp [hStep]

lemma vStep_zero {R : Finset (ℕ × ℕ)} (f : Tilings R) (y : ℕ) :
    vStep f 0 y = - paritySign y := by
  simp [vStep]

lemma hStep_eq_of_not_mem {R : Finset (ℕ × ℕ)} (f : Tilings R) {x y : ℕ} (h : (x, y) ∉ R) :
    hStep f x y = paritySign (x + y) := by
  unfold hStep
  have hno : ¬ (0 < y ∧ vDom f x (y - 1) = true) := by
    rintro ⟨hy, hv⟩
    rcases vDom_up_partner f hy hv with ⟨hm, _⟩
    exact h hm
  simp [hno]

lemma vStep_eq_of_not_mem {R : Finset (ℕ × ℕ)} (f : Tilings R) {x y : ℕ} (h : (x, y) ∉ R) :
    vStep f x y = - paritySign (x + y) := by
  unfold vStep
  have hno : ¬ (0 < x ∧ hDom f (x - 1) y = true) := by
    rintro ⟨hx, hh⟩
    rcases hDom_right_partner f hx hh with ⟨hm, _⟩
    exact h hm
  simp [hno]

/-- Curl around cell `(x, y)` is `0` if `(x, y) ∈ R`, and `4 * paritySign (x + y)` otherwise. -/
lemma curl_eq {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) :
    hStep f x y + vStep f (x + 1) y - hStep f x (y + 1) - vStep f x y =
      if (x, y) ∈ R then 0 else 4 * paritySign (x + y) := by
  have hps1 : paritySign (x + 1 + y) = - paritySign (x + y) := by
    have : x + 1 + y = x + y + 1 := by omega
    rw [this, paritySign_succ]
  have hps2 : paritySign (x + (y + 1)) = - paritySign (x + y) := by
    have : x + (y + 1) = x + y + 1 := by omega
    rw [this, paritySign_succ]
  unfold hStep vStep
  rw [hps1, hps2]
  simp only [Nat.add_sub_cancel, Nat.succ_pos, true_and]
  by_cases hm : (x, y) ∈ R
  · simp only [hm, ↓reduceIte]
    have hadj : Adj (f.1 ⟨(x, y), hm⟩).1 (x, y) := (f.2 ⟨(x, y), hm⟩).1
    set d := (f.1 ⟨(x, y), hm⟩).1 with hd_def
    have hcases : (d = (x + 1, y)) ∨ (0 < x ∧ d = (x - 1, y)) ∨
        (d = (x, y + 1)) ∨ (0 < y ∧ d = (x, y - 1)) := by
      rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · right; right; right; exact ⟨by omega, Prod.ext h1 (by omega)⟩
      · right; right; left; exact Prod.ext h1 (by omega)
      · right; left; exact ⟨by omega, Prod.ext (by omega) h1⟩
      · left; exact Prod.ext (by omega) h1
    have h1 : hDom f x y = true ↔ d = (x + 1, y) := by
      rw [hDom_true_iff]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm, h⟩⟩
    have h2 : vDom f x y = true ↔ d = (x, y + 1) := by
      rw [vDom_true_iff]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hm, h⟩⟩
    have h3 : (0 < x ∧ hDom f (x - 1) y = true) ↔ (0 < x ∧ d = (x - 1, y)) := by
      constructor
      · rintro ⟨hx, hh⟩
        rcases hDom_right_partner f hx hh with ⟨_, h⟩
        exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        exact ⟨hx, hDom_eq_true_of_right f hx hm h⟩
    have h4 : (0 < y ∧ vDom f x (y - 1) = true) ↔ (0 < y ∧ d = (x, y - 1)) := by
      constructor
      · rintro ⟨hy, hv⟩
        rcases vDom_up_partner f hy hv with ⟨_, h⟩
        exact ⟨hy, h⟩
      · rintro ⟨hy, h⟩
        exact ⟨hy, vDom_eq_true_of_up f hy hm h⟩
    simp only [h1, h2, h3, h4]
    rcases hcases with hd | ⟨hx, hd⟩ | hd | ⟨hy, hd⟩
    · have c1 : d = (x + 1, y) := hd
      have c2 : d ≠ (x, y + 1) := by rw [hd]; intro h; have := congr_arg Prod.fst h; omega
      have c3 : ¬ (0 < x ∧ d = (x - 1, y)) := by rw [hd]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
      have c4 : ¬ (0 < y ∧ d = (x, y - 1)) := by rw [hd]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
      rw [if_neg c4, if_pos c1, if_neg c2, if_neg c3]; ring
    · have c1 : d ≠ (x + 1, y) := by rw [hd]; intro h; have := congr_arg Prod.fst h; omega
      have c2 : d ≠ (x, y + 1) := by rw [hd]; intro h; have := congr_arg Prod.fst h; omega
      have c3 : 0 < x ∧ d = (x - 1, y) := ⟨hx, hd⟩
      have c4 : ¬ (0 < y ∧ d = (x, y - 1)) := by rw [hd]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
      rw [if_neg c4, if_neg c1, if_neg c2, if_pos c3]; ring
    · have c1 : d ≠ (x + 1, y) := by rw [hd]; intro h; have := congr_arg Prod.fst h; omega
      have c2 : d = (x, y + 1) := hd
      have c3 : ¬ (0 < x ∧ d = (x - 1, y)) := by rw [hd]; rintro ⟨_, h⟩; have := congr_arg Prod.snd h; omega
      have c4 : ¬ (0 < y ∧ d = (x, y - 1)) := by rw [hd]; rintro ⟨_, h⟩; have := congr_arg Prod.snd h; omega
      rw [if_neg c4, if_neg c1, if_pos c2, if_neg c3]; ring
    · have c1 : d ≠ (x + 1, y) := by rw [hd]; intro h; have := congr_arg Prod.fst h; omega
      have c2 : d ≠ (x, y + 1) := by rw [hd]; intro h; have := congr_arg Prod.snd h; omega
      have c3 : ¬ (0 < x ∧ d = (x - 1, y)) := by rw [hd]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
      have c4 : 0 < y ∧ d = (x, y - 1) := ⟨hy, hd⟩
      rw [if_pos c4, if_neg c1, if_neg c2, if_neg c3]; ring
  · simp only [hm, ↓reduceIte]
    have n1 : hDom f x y ≠ true := fun h => by
      rcases (hDom_true_iff f x y).mp h with ⟨h', _⟩; exact hm h'
    have n2 : vDom f x y ≠ true := fun h => by
      rcases (vDom_true_iff f x y).mp h with ⟨h', _⟩; exact hm h'
    have n3 : ¬ (0 < x ∧ hDom f (x - 1) y = true) := by
      rintro ⟨hx, hh⟩; rcases hDom_right_partner f hx hh with ⟨h, _⟩; exact hm h
    have n4 : ¬ (0 < y ∧ vDom f x (y - 1) = true) := by
      rintro ⟨hy, hv⟩; rcases vDom_up_partner f hy hv with ⟨h, _⟩; exact hm h
    simp [n1, n2, n3, n4]; ring

def height {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) : ℤ :=
  (∑ i ∈ Finset.range x, hStep f i 0) + (∑ j ∈ Finset.range y, vStep f x j)

lemma height_succ_y {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ) :
    height f x (y + 1) = height f x y + vStep f x y := by
  unfold height
  rw [Finset.sum_range_succ]
  ring

lemma height_succ_x {R : Finset (ℕ × ℕ)} (f : Tilings R) (x y : ℕ)
    (hcol : ∀ j < y, (x, j) ∈ R) :
    height f (x + 1) y = height f x y + hStep f x y := by
  induction y with
  | zero =>
    unfold height
    simp [Finset.sum_range_succ]
  | succ y ih =>
    have hprev := ih (fun j hj => hcol j (Nat.lt_succ_of_lt hj))
    have hmem : (x, y) ∈ R := hcol y (Nat.lt_succ_self y)
    have hcurl := curl_eq f x y
    simp only [hmem, ↓reduceIte] at hcurl
    rw [height_succ_y, height_succ_y, hprev]
    linarith

lemma height_eq_of_x_zero {R : Finset (ℕ × ℕ)} (f g : Tilings R) (y : ℕ) :
    height f 0 y = height g 0 y := by
  simp [height, vStep_zero]

lemma height_eq_of_y_zero {R : Finset (ℕ × ℕ)} (f g : Tilings R) (x : ℕ) :
    height f x 0 = height g x 0 := by
  simp [height, hStep_zero]

lemma height_eq_of_not_mem {R : Finset (ℕ × ℕ)} (hR : IsYoungEven R)
    (f g : Tilings R) {x y : ℕ} (hnot : (x, y) ∉ R) :
    height f x y = height g x y := by
  unfold height
  have hbot : ∑ i ∈ Finset.range x, hStep f i 0 = ∑ i ∈ Finset.range x, hStep g i 0 := by
    simp [hStep_zero]
  rw [hbot]
  congr 1
  let M : ℕ := max x (R.sup Prod.fst + 1)
  have hxM : x ≤ M := le_max_left _ _
  have hMnot : ∀ j, (M, j) ∉ R := by
    intro j hm
    have hle : M ≤ R.sup Prod.fst := Finset.le_sup (f := Prod.fst) hm
    have : R.sup Prod.fst + 1 ≤ M := le_max_right _ _
    omega
  have hsum_zero : ∑ a ∈ Finset.Ico x M, ∑ j ∈ Finset.range y,
      ((hStep f a j - hStep f a (j + 1)) - (hStep g a j - hStep g a (j + 1)) +
       ((vStep f (a + 1) j - vStep f a j) - (vStep g (a + 1) j - vStep g a j))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro j _
    have hcf := curl_eq f a j
    have hcg := curl_eq g a j
    linarith
  have hsplit : ∑ a ∈ Finset.Ico x M, ∑ j ∈ Finset.range y,
      ((hStep f a j - hStep f a (j + 1)) - (hStep g a j - hStep g a (j + 1)) +
       ((vStep f (a + 1) j - vStep f a j) - (vStep g (a + 1) j - vStep g a j))) =
      (∑ a ∈ Finset.Ico x M, ∑ j ∈ Finset.range y,
        ((hStep f a j - hStep f a (j + 1)) - (hStep g a j - hStep g a (j + 1)))) +
      (∑ j ∈ Finset.range y, ∑ a ∈ Finset.Ico x M,
        ((vStep f (a + 1) j - vStep f a j) - (vStep g (a + 1) j - vStep g a j))) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hsplit] at hsum_zero
  have htele : ∀ (u : ℕ → ℤ) (a b : ℕ), a ≤ b →
      ∑ k ∈ Finset.Ico a b, (u (k + 1) - u k) = u b - u a := by
    intro u a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; simp
    | succ b ih =>
      by_cases h : a ≤ b
      · rw [Finset.sum_Ico_succ_top h, ih h]; ring
      · have : a = b + 1 := by omega
        subst this; simp
  have hpart1 : ∑ a ∈ Finset.Ico x M, ∑ j ∈ Finset.range y,
      ((hStep f a j - hStep f a (j + 1)) - (hStep g a j - hStep g a (j + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have hax : x ≤ a := (Finset.mem_Ico.mp ha).1
    have hanot : (a, y) ∉ R := fun hm => hnot (hR.1 a y hm x hax y le_rfl)
    have h1 : ∑ j ∈ Finset.range y, (hStep f a j - hStep f a (j + 1)) =
        hStep f a 0 - hStep f a y := by
      have := htele (fun j => - hStep f a j) 0 y (Nat.zero_le y)
      rw [Nat.Ico_zero_eq_range] at this
      simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using this
    have h2 : ∑ j ∈ Finset.range y, (hStep g a j - hStep g a (j + 1)) =
        hStep g a 0 - hStep g a y := by
      have := htele (fun j => - hStep g a j) 0 y (Nat.zero_le y)
      rw [Nat.Ico_zero_eq_range] at this
      simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using this
    rw [Finset.sum_sub_distrib, h1, h2, hStep_zero, hStep_zero,
        hStep_eq_of_not_mem f hanot, hStep_eq_of_not_mem g hanot]
    ring
  have hpart2 : ∑ j ∈ Finset.range y, ∑ a ∈ Finset.Ico x M,
      ((vStep f (a + 1) j - vStep f a j) - (vStep g (a + 1) j - vStep g a j)) =
      (∑ j ∈ Finset.range y, vStep g x j) - (∑ j ∈ Finset.range y, vStep f x j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_sub_distrib, htele (fun a => vStep f a j) x M hxM,
        htele (fun a => vStep g a j) x M hxM,
        vStep_eq_of_not_mem f (hMnot j), vStep_eq_of_not_mem g (hMnot j)]
    ring
  rw [hpart1, zero_add, hpart2] at hsum_zero
  linarith

lemma vStep_mod_four {R : Finset (ℕ × ℕ)} (f g : Tilings R) (x y : ℕ) :
    (vStep f x y - vStep g x y) % 4 = 0 := by
  unfold vStep paritySign
  split_ifs <;> omega

lemma height_mod_four {R : Finset (ℕ × ℕ)} (f g : Tilings R) (x y : ℕ) :
    (height f x y - height g x y) % 4 = 0 := by
  unfold height
  have hbot : ∑ i ∈ Finset.range x, hStep f i 0 = ∑ i ∈ Finset.range x, hStep g i 0 := by
    simp [hStep_zero]
  rw [hbot]
  have hsub : ((∑ i ∈ Finset.range x, hStep g i 0) + ∑ j ∈ Finset.range y, vStep f x j) -
      ((∑ i ∈ Finset.range x, hStep g i 0) + ∑ j ∈ Finset.range y, vStep g x j) =
      ∑ j ∈ Finset.range y, (vStep f x j - vStep g x j) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub]
  clear hbot hsub
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.sum_range_succ]
    have hv := vStep_mod_four f g x y
    omega

lemma tiling_eq_of_height_eq {R : Finset (ℕ × ℕ)} (hR : IsYoungEven R)
    (f g : Tilings R) (hh : ∀ x y, height f x y = height g x y) : f = g := by
  apply Subtype.ext; funext c
  rcases c with ⟨⟨x, y⟩, hm⟩
  have hvStep : ∀ a b, vStep f a b = vStep g a b := by
    intro a b
    have h1 := height_succ_y f a b
    have h2 := height_succ_y g a b
    rw [hh a (b + 1), hh a b] at h1
    linarith
  have hhStep : ∀ a b, (∀ j < b, (a, j) ∈ R) → hStep f a b = hStep g a b := by
    intro a b hcol
    have h1 := height_succ_x f a b hcol
    have h2 := height_succ_x g a b hcol
    rw [hh (a + 1) b, hh a b] at h1
    linarith
  have hhDom_eq : ∀ a b, hDom f a b = hDom g a b := by
    intro a b
    have h := hvStep (a + 1) b
    unfold vStep paritySign at h
    cases hfa : hDom f a b <;> cases hga : hDom g a b <;> simp_all <;> split_ifs at h <;> omega
  have hvDom_eq : ∀ a b, (a, b) ∈ R → vDom f a b = vDom g a b := by
    intro a b hab
    have hcol : ∀ j < b + 1, (a, j) ∈ R := fun j hj => hR.1 a b hab a le_rfl j (by omega)
    have h := hhStep a (b + 1) hcol
    unfold hStep paritySign at h
    cases hfa : vDom f a b <;> cases hga : vDom g a b <;> simp_all <;> split_ifs at h <;> omega
  have hadj : Adj (f.1 ⟨(x, y), hm⟩).1 (x, y) := (f.2 ⟨(x, y), hm⟩).1
  set d := (f.1 ⟨(x, y), hm⟩).1 with hd_def
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have hy : 0 < y := by omega
    have hdf : d = (x, y - 1) := Prod.ext h1 (by omega)
    have hvd : vDom f x (y - 1) = true := vDom_eq_true_of_up f hy hm hdf
    have hmem' : (x, y - 1) ∈ R := hR.1 x y hm x le_rfl (y - 1) (by omega)
    rw [hvDom_eq x (y - 1) hmem'] at hvd
    rcases vDom_up_partner g hy hvd with ⟨_, hg⟩
    exact Subtype.ext (hdf.trans hg.symm)
  · have hdf : d = (x, y + 1) := Prod.ext h1 (by omega)
    have hvd : vDom f x y = true := (vDom_true_iff f x y).mpr ⟨hm, hdf⟩
    rw [hvDom_eq x y hm] at hvd
    rcases (vDom_true_iff g x y).mp hvd with ⟨_, hg⟩
    exact Subtype.ext (hdf.trans hg.symm)
  · have hx : 0 < x := by omega
    have hdf : d = (x - 1, y) := Prod.ext (by omega) h1
    have hhd : hDom f (x - 1) y = true := hDom_eq_true_of_right f hx hm hdf
    rw [hhDom_eq (x - 1) y] at hhd
    rcases hDom_right_partner g hx hhd with ⟨_, hg⟩
    exact Subtype.ext (hdf.trans hg.symm)
  · have hdf : d = (x + 1, y) := Prod.ext (by omega) h1
    have hhd : hDom f x y = true := (hDom_true_iff f x y).mpr ⟨hm, hdf⟩
    rw [hhDom_eq x y] at hhd
    rcases (hDom_true_iff g x y).mp hhd with ⟨_, hg⟩
    exact Subtype.ext (hdf.trans hg.symm)

/-- Construct the flipped tiling from an H-pair `(c00-c10, c01-c11)` to a V-pair `(c00-c01, c10-c11)`. -/
def flipHtoV {R : Finset (ℕ × ℕ)} (hR : IsYoungEven R) (f : Tilings R)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : (x, y) ∈ R)
    (hH : f.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
            ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ ∧
          f.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ = ⟨(x, y), hxy⟩) :
    Tilings R :=
  let c00 : R := ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩
  let c10 : R := ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩
  let c01 : R := ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩
  let c11 : R := ⟨(x, y), hxy⟩
  ⟨fun c =>
    if c = c00 then c01
    else if c = c01 then c00
    else if c = c10 then c11
    else if c = c11 then c10
    else f.1 c,
  by
    have hf00 : f.1 c00 = c10 := hH.1
    have hf01 : f.1 c01 = c11 := hH.2
    have hf10 : f.1 c10 = c00 := by rw [← hf00, (f.2 c00).2]
    have hf11 : f.1 c11 = c01 := by rw [← hf01, (f.2 c01).2]
    have d00_01 : c00 ≠ c01 := by intro h; have := congr_arg (fun c : R => c.1.2) h; dsimp [c00, c01] at this; omega
    have d00_10 : c00 ≠ c10 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c00, c10] at this; omega
    have d00_11 : c00 ≠ c11 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c00, c11] at this; omega
    have d01_10 : c01 ≠ c10 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c01, c10] at this; omega
    have d01_11 : c01 ≠ c11 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c01, c11] at this; omega
    have d10_11 : c10 ≠ c11 := by intro h; have := congr_arg (fun c : R => c.1.2) h; dsimp [c10, c11] at this; omega
    intro c
    by_cases h00 : c = c00
    · subst h00
      refine ⟨?_, ?_⟩
      · simp only [↓reduceIte]; exact Or.inl ⟨rfl, Or.inr (by dsimp [c00, c01]; omega)⟩
      · simp [d00_01.symm]
    · by_cases h01 : c = c01
      · subst h01
        refine ⟨?_, ?_⟩
        · simp only [h00, ↓reduceIte]; exact Or.inl ⟨rfl, Or.inl (by dsimp [c00, c01]; omega)⟩
        · simp [d00_01.symm]
      · by_cases h10 : c = c10
        · subst h10
          refine ⟨?_, ?_⟩
          · simp only [h00, h01, ↓reduceIte]; exact Or.inl ⟨rfl, Or.inr (by dsimp [c10, c11]; omega)⟩
          · simp [d00_10.symm, d01_10.symm, d10_11.symm, d00_11.symm, d01_11.symm]
        · by_cases h11 : c = c11
          · subst h11
            refine ⟨?_, ?_⟩
            · simp only [h00, h01, h10, ↓reduceIte]; exact Or.inl ⟨rfl, Or.inl (by dsimp [c10, c11]; omega)⟩
            · simp [d00_11.symm, d01_11.symm, d10_11.symm, d00_10.symm, d01_10.symm]
          · simp only [h00, h01, h10, h11, ↓reduceIte]
            have hfc00 : f.1 c ≠ c00 := fun h => h10 (by rw [← (f.2 c).2, h, hf00])
            have hfc01 : f.1 c ≠ c01 := fun h => h11 (by rw [← (f.2 c).2, h, hf01])
            have hfc10 : f.1 c ≠ c10 := fun h => h00 (by rw [← (f.2 c).2, h, hf10])
            have hfc11 : f.1 c ≠ c11 := fun h => h01 (by rw [← (f.2 c).2, h, hf11])
            simp only [hfc00, hfc01, hfc10, hfc11, ↓reduceIte]
            exact f.2 c⟩

/-- Construct the flipped tiling from a V-pair `(c00-c01, c10-c11)` to an H-pair `(c00-c10, c01-c11)`. -/
def flipVtoH {R : Finset (ℕ × ℕ)} (hR : IsYoungEven R) (f : Tilings R)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : (x, y) ∈ R)
    (hV : f.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
            ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ ∧
          f.1 ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ = ⟨(x, y), hxy⟩) :
    Tilings R :=
  let c00 : R := ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩
  let c10 : R := ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩
  let c01 : R := ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩
  let c11 : R := ⟨(x, y), hxy⟩
  ⟨fun c =>
    if c = c00 then c10
    else if c = c10 then c00
    else if c = c01 then c11
    else if c = c11 then c01
    else f.1 c,
  by
    have hf00 : f.1 c00 = c01 := hV.1
    have hf10 : f.1 c10 = c11 := hV.2
    have hf01 : f.1 c01 = c00 := by rw [← hf00, (f.2 c00).2]
    have hf11 : f.1 c11 = c10 := by rw [← hf10, (f.2 c10).2]
    have d00_01 : c00 ≠ c01 := by intro h; have := congr_arg (fun c : R => c.1.2) h; dsimp [c00, c01] at this; omega
    have d00_10 : c00 ≠ c10 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c00, c10] at this; omega
    have d00_11 : c00 ≠ c11 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c00, c11] at this; omega
    have d01_10 : c01 ≠ c10 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c01, c10] at this; omega
    have d01_11 : c01 ≠ c11 := by intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp [c01, c11] at this; omega
    have d10_11 : c10 ≠ c11 := by intro h; have := congr_arg (fun c : R => c.1.2) h; dsimp [c10, c11] at this; omega
    intro c
    by_cases h00 : c = c00
    · subst h00
      refine ⟨?_, ?_⟩
      · simp only [↓reduceIte]; exact Or.inr ⟨rfl, Or.inr (by dsimp [c00, c10]; omega)⟩
      · simp [d00_10.symm]
    · by_cases h10 : c = c10
      · subst h10
        refine ⟨?_, ?_⟩
        · simp only [h00, ↓reduceIte]; exact Or.inr ⟨rfl, Or.inl (by dsimp [c00, c10]; omega)⟩
        · simp [d00_10.symm]
      · by_cases h01 : c = c01
        · subst h01
          refine ⟨?_, ?_⟩
          · simp only [h00, h10, ↓reduceIte]; exact Or.inr ⟨rfl, Or.inr (by dsimp [c01, c11]; omega)⟩
          · simp [d00_01.symm, d01_10, d01_11.symm, d00_11.symm, d10_11.symm]
        · by_cases h11 : c = c11
          · subst h11
            refine ⟨?_, ?_⟩
            · simp only [h00, h10, h01, ↓reduceIte]; exact Or.inr ⟨rfl, Or.inl (by dsimp [c01, c11]; omega)⟩
            · simp [d00_11.symm, d10_11.symm, d01_11.symm, d00_01.symm, d01_10]
          · simp only [h00, h10, h01, h11, ↓reduceIte]
            have hfc00 : f.1 c ≠ c00 := fun h => h01 (by rw [← (f.2 c).2, h, hf00])
            have hfc10 : f.1 c ≠ c10 := fun h => h11 (by rw [← (f.2 c).2, h, hf10])
            have hfc01 : f.1 c ≠ c01 := fun h => h00 (by rw [← (f.2 c).2, h, hf01])
            have hfc11 : f.1 c ≠ c11 := fun h => h10 (by rw [← (f.2 c).2, h, hf11])
            simp only [hfc00, hfc10, hfc01, hfc11, ↓reduceIte]
            exact f.2 c⟩

lemma height_of_square_flip {R : Finset (ℕ × ℕ)} (hR : IsYoungEven R)
    (f f' : Tilings R) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : (x, y) ∈ R)
    (hH : f.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
            ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ ∧
          f.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ = ⟨(x, y), hxy⟩)
    (hV : f'.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
            ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ ∧
          f'.1 ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ = ⟨(x, y), hxy⟩)
    (hout : ∀ c : R, c.1 ≠ (x - 1, y - 1) → c.1 ≠ (x, y - 1) → c.1 ≠ (x - 1, y) → c.1 ≠ (x, y) →
        f'.1 c = f.1 c)
    (a b : ℕ) :
    height f' a b = height f a b + if a = x ∧ b = y then 4 * paritySign (x + y) else 0 := by
  unfold height
  have hbot : ∑ i ∈ Finset.range a, hStep f' i 0 = ∑ i ∈ Finset.range a, hStep f i 0 := by
    simp [hStep_zero]
  rw [hbot]
  have hv_other : ∀ j, a ≠ x ∨ (j ≠ y - 1 ∧ j ≠ y) → vStep f' a j = vStep f a j := by
    intro j hj
    unfold vStep
    congr 1
    by_cases ha : 0 < a
    · simp only [ha, true_and]
      have hh : hDom f' (a - 1) j = hDom f (a - 1) j := by
        unfold hDom
        by_cases hm : (a - 1, j) ∈ R
        · simp only [hm, ↓reduceDIte]
          have hne00 : (a - 1, j) ≠ (x - 1, y - 1) := by intro h; injection h; omega
          have hne01 : (a - 1, j) ≠ (x - 1, y) := by intro h; injection h; omega
          by_cases h10 : (a - 1, j) = (x, y - 1)
          · have hax1 : a - 1 = x := congr_arg Prod.fst h10
            have hj1 : j = y - 1 := congr_arg Prod.snd h10
            have hf_val : (f.1 ⟨(a - 1, j), hm⟩).1 = (x - 1, y - 1) := by
              have hsub : (⟨(a - 1, j), hm⟩ : R) = ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ :=
                Subtype.ext h10
              rw [hsub, ← hH.1, (f.2 _).2]
            have hf'_val : (f'.1 ⟨(a - 1, j), hm⟩).1 = (x, y) := by
              have hsub : (⟨(a - 1, j), hm⟩ : R) = ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ :=
                Subtype.ext h10
              rw [hsub, hV.2]
            rw [hf_val, hf'_val]
            have e1 : ¬ ((x, y) = (a - 1 + 1, j)) := by intro h; injection h; omega
            have e2 : ¬ ((x - 1, y - 1) = (a - 1 + 1, j)) := by intro h; injection h; omega
            simp [e1, e2]
          · by_cases h11 : (a - 1, j) = (x, y)
            · have hax1 : a - 1 = x := congr_arg Prod.fst h11
              have hj1 : j = y := congr_arg Prod.snd h11
              have hf_val : (f.1 ⟨(a - 1, j), hm⟩).1 = (x - 1, y) := by
                have hsub : (⟨(a - 1, j), hm⟩ : R) = ⟨(x, y), hxy⟩ := Subtype.ext h11
                rw [hsub, ← hH.2, (f.2 _).2]
              have hf'_val : (f'.1 ⟨(a - 1, j), hm⟩).1 = (x, y - 1) := by
                have hsub : (⟨(a - 1, j), hm⟩ : R) = ⟨(x, y), hxy⟩ := Subtype.ext h11
                rw [hsub, ← hV.2, (f'.2 _).2]
              rw [hf_val, hf'_val]
              have e1 : ¬ ((x, y - 1) = (a - 1 + 1, j)) := by intro h; injection h; omega
              have e2 : ¬ ((x - 1, y) = (a - 1 + 1, j)) := by intro h; injection h; omega
              simp [e1, e2]
            · rw [hout ⟨(a - 1, j), hm⟩ hne00 h10 hne01 h11]
        · simp [hm]
      rw [hh]
    · simp [ha]
  have hv_ym1 : vStep f' x (y - 1) - vStep f x (y - 1) = 4 * paritySign (x + y) := by
    have h1 : hDom f (x - 1) (y - 1) = true := by
      rw [hDom_true_iff]
      refine ⟨hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega), ?_⟩
      rw [hH.1]; exact Prod.ext (by dsimp; omega) rfl
    have h2 : hDom f' (x - 1) (y - 1) = false := by
      by_contra hc
      have ht : hDom f' (x - 1) (y - 1) = true := by cases h : hDom f' (x - 1) (y - 1) <;> simp_all
      rcases (hDom_true_iff f' (x - 1) (y - 1)).mp ht with ⟨_, h⟩
      rw [hV.1] at h; dsimp at h; injection h; omega
    unfold vStep
    have hps : paritySign (x + (y - 1)) = - paritySign (x + y) := by
      have : x + y = (x + (y - 1)) + 1 := by omega
      rw [this, paritySign_succ]; ring
    simp [hx, h1, h2, hps]; ring
  have hv_y : vStep f' x y - vStep f x y = - (4 * paritySign (x + y)) := by
    have h1 : hDom f (x - 1) y = true := by
      rw [hDom_true_iff]
      refine ⟨hR.1 x y hxy (x - 1) (by omega) y le_rfl, ?_⟩
      rw [hH.2]; exact Prod.ext (by dsimp; omega) rfl
    have h2 : hDom f' (x - 1) y = false := by
      by_contra hc
      have ht : hDom f' (x - 1) y = true := by cases h : hDom f' (x - 1) y <;> simp_all
      rcases (hDom_true_iff f' (x - 1) y).mp ht with ⟨_, h⟩
      have hf'01 : f'.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ =
          ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ := by
        rw [← hV.1, (f'.2 _).2]
      rw [hf'01] at h; dsimp at h; injection h; omega
    unfold vStep
    simp [hx, h1, h2]; ring
  have hdiff : (∑ j ∈ Finset.range b, vStep f' a j) - (∑ j ∈ Finset.range b, vStep f a j) =
      if a = x ∧ b = y then 4 * paritySign (x + y) else 0 := by
    rw [← Finset.sum_sub_distrib]
    by_cases hax : a = x
    · subst hax
      by_cases hby : b < y
      · have hne : b ≠ y := by omega
        simp only [true_and, hne, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < b := Finset.mem_range.mp hj
        have : vStep f' a j = vStep f a j := hv_other j (Or.inr ⟨by omega, by omega⟩)
        linarith
      · by_cases hbeq : b = y
        · subst hbeq
          simp only [and_self, ↓reduceIte]
          have hmem : b - 1 ∈ Finset.range b := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ j ∈ (Finset.range b).erase (b - 1), (vStep f' a j - vStep f a j) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hne1 : j ≠ b - 1 := (Finset.mem_erase.mp hj).1
            have hjlt : j < b := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
            have : vStep f' a j = vStep f a j := hv_other j (Or.inr ⟨hne1, by omega⟩)
            linarith
          rw [hrest, add_zero, hv_ym1]
        · have hgt : y < b := by omega
          simp only [true_and, hbeq, ↓reduceIte]
          have hm1 : y - 1 ∈ Finset.range b := Finset.mem_range.mpr (by omega)
          have hm2 : y ∈ (Finset.range b).erase (y - 1) :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hgt⟩
          rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
          have hrest : ∑ j ∈ ((Finset.range b).erase (y - 1)).erase y, (vStep f' a j - vStep f a j) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hne2 : j ≠ y := (Finset.mem_erase.mp hj).1
            have hne1 : j ≠ y - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have : vStep f' a j = vStep f a j := hv_other j (Or.inr ⟨hne1, hne2⟩)
            linarith
          rw [hrest, add_zero, hv_ym1, hv_y]; ring
    · have hne : ¬ (a = x ∧ b = y) := fun h => hax h.1
      simp only [hne, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      have : vStep f' a j = vStep f a j := hv_other j (Or.inl hax)
      linarith
  linarith

/-- Every tiling of a downward-closed even-row region has `tilingSign = 1`. -/
lemma tilingSign_eq_one (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) (f : Tilings R) :
    tilingSign R hR f = 1 := by
  let f₀ := refTiling R hR
  let pot : Tilings R → ℕ := fun g => ∑ p ∈ R, (height g p.1 p.2 - height f₀ p.1 p.2).natAbs
  suffices ∀ k : ℕ, ∀ g : Tilings R, pot g = k → tilingSign R hR g = 1 by
    exact this (pot f) f rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hg
    by_cases hzero : k = 0
    · have heq_on_R : ∀ p ∈ R, height g p.1 p.2 = height f₀ p.1 p.2 := by
        intro p hp
        have hsum0 : ∑ q ∈ R, (height g q.1 q.2 - height f₀ q.1 q.2).natAbs = 0 := hg.trans hzero
        have hterm0 := (Finset.sum_eq_zero_iff.mp hsum0) p hp
        have : height g p.1 p.2 - height f₀ p.1 p.2 = 0 := Int.natAbs_eq_zero.mp hterm0
        linarith
      have hall : ∀ x y, height g x y = height f₀ x y := by
        intro x y
        by_cases hm : (x, y) ∈ R
        · exact heq_on_R (x, y) hm
        · exact height_eq_of_not_mem hR g f₀ hm
      have hgf : g = f₀ := tiling_eq_of_height_eq hR g f₀ hall
      rw [hgf]
      exact tilingSign_refTiling R hR
    · let Spos := R.filter (fun p => height f₀ p.1 p.2 < height g p.1 p.2)
      let Sneg := R.filter (fun p => height g p.1 p.2 < height f₀ p.1 p.2)
      have hstep_pos : ∀ s_g s_0 : ℤ,
          ((s_g = 1 ∨ s_g = -3) ∧ (s_0 = 1 ∨ s_0 = -3)) ∨
          ((s_g = -1 ∨ s_g = 3) ∧ (s_0 = -1 ∨ s_0 = 3)) →
          0 ≤ s_g → s_0 ≤ s_g := by
        intro s_g s_0 h hpos
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hstep_neg : ∀ s_g s_0 : ℤ,
          ((s_g = 1 ∨ s_g = -3) ∧ (s_0 = 1 ∨ s_0 = -3)) ∨
          ((s_g = -1 ∨ s_g = 3) ∧ (s_0 = -1 ∨ s_0 = 3)) →
          s_g ≤ 0 → s_g ≤ s_0 := by
        intro s_g s_0 h hneg
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hHstep_dich : ∀ a b,
          ((hStep g a b = 1 ∨ hStep g a b = -3) ∧ (hStep f₀ a b = 1 ∨ hStep f₀ a b = -3)) ∨
          ((hStep g a b = -1 ∨ hStep g a b = 3) ∧ (hStep f₀ a b = -1 ∨ hStep f₀ a b = 3)) := by
        intro a b; unfold hStep paritySign; split_ifs <;> simp
      have hVstep_dich : ∀ a b,
          ((vStep g a b = 1 ∨ vStep g a b = -3) ∧ (vStep f₀ a b = 1 ∨ vStep f₀ a b = -3)) ∨
          ((vStep g a b = -1 ∨ vStep g a b = 3) ∧ (vStep f₀ a b = -1 ∨ vStep f₀ a b = 3)) := by
        intro a b; unfold vStep paritySign; split_ifs <;> simp
      have hHstep_dich_neg : ∀ a b,
          ((-hStep g a b = 1 ∨ -hStep g a b = -3) ∧ (-hStep f₀ a b = 1 ∨ -hStep f₀ a b = -3)) ∨
          ((-hStep g a b = -1 ∨ -hStep g a b = 3) ∧ (-hStep f₀ a b = -1 ∨ -hStep f₀ a b = 3)) := by
        intro a b; unfold hStep paritySign; split_ifs <;> simp
      have hVstep_dich_neg : ∀ a b,
          ((-vStep g a b = 1 ∨ -vStep g a b = -3) ∧ (-vStep f₀ a b = 1 ∨ -vStep f₀ a b = -3)) ∨
          ((-vStep g a b = -1 ∨ -vStep g a b = 3) ∧ (-vStep f₀ a b = -1 ∨ -vStep f₀ a b = 3)) := by
        intro a b; unfold vStep paritySign; split_ifs <;> simp
      by_cases hpos_ne : Spos.Nonempty
      · obtain ⟨p, hp_mem, hp_max⟩ := Spos.exists_max_image (fun p => height g p.1 p.2) hpos_ne
        rcases p with ⟨x, y⟩
        have hxy : (x, y) ∈ R := (Finset.mem_filter.mp hp_mem).1
        have hgt : height f₀ x y < height g x y := (Finset.mem_filter.mp hp_mem).2
        have hx : 0 < x := by
          by_contra hx0; have : x = 0 := by omega
          subst this; linarith [height_eq_of_x_zero g f₀ y]
        have hy : 0 < y := by
          by_contra hy0; have : y = 0 := by omega
          subst this; linarith [height_eq_of_y_zero g f₀ x]
        have hge4 : height f₀ x y + 4 ≤ height g x y := by
          have hmod := height_mod_four g f₀ x y; omega
        have hcol_x : ∀ j < y, (x, j) ∈ R := fun j hj => hR.1 x y hxy x le_rfl j (by omega)
        have hcol_xm1 : ∀ j < y, (x - 1, j) ∈ R := fun j hj => hR.1 x y hxy (x - 1) (by omega) j (by omega)
        have hE : hStep g x y < 0 := by
          by_contra hge
          have hge' : 0 ≤ hStep g x y := by omega
          have hle := hstep_pos _ _ (hHstep_dich x y) hge'
          have h1 := height_succ_x g x y hcol_x
          have h2 := height_succ_x f₀ x y hcol_x
          have hqgt : height f₀ (x + 1) y < height g (x + 1) y := by linarith
          have hqR : (x + 1, y) ∈ R := by
            by_contra hn; linarith [height_eq_of_not_mem hR g f₀ hn]
          have hqS : (x + 1, y) ∈ Spos := Finset.mem_filter.mpr ⟨hqR, hqgt⟩
          have hmax : height g (x + 1) y ≤ height g x y := hp_max (x + 1, y) hqS
          have hne0 : hStep g x y ≠ 0 := by unfold hStep paritySign; split_ifs <;> omega
          omega
        have hW : - hStep g (x - 1) y < 0 := by
          by_contra hge
          have hge' : 0 ≤ - hStep g (x - 1) y := by omega
          have hle := hstep_pos _ _ (hHstep_dich_neg (x - 1) y) hge'
          have h1 := height_succ_x g (x - 1) y hcol_xm1
          have h2 := height_succ_x f₀ (x - 1) y hcol_xm1
          have hx1 : x - 1 + 1 = x := by omega
          rw [hx1] at h1 h2
          have hqgt : height f₀ (x - 1) y < height g (x - 1) y := by linarith
          have hqR : (x - 1, y) ∈ R := hR.1 x y hxy (x - 1) (by omega) y le_rfl
          have hqS : (x - 1, y) ∈ Spos := Finset.mem_filter.mpr ⟨hqR, hqgt⟩
          have hmax : height g (x - 1) y ≤ height g x y := hp_max (x - 1, y) hqS
          have hne0 : hStep g (x - 1) y ≠ 0 := by unfold hStep paritySign; split_ifs <;> omega
          omega
        have hN : vStep g x y < 0 := by
          by_contra hge
          have hge' : 0 ≤ vStep g x y := by omega
          have hle := hstep_pos _ _ (hVstep_dich x y) hge'
          have h1 := height_succ_y g x y
          have h2 := height_succ_y f₀ x y
          have hqgt : height f₀ x (y + 1) < height g x (y + 1) := by linarith
          have hqR : (x, y + 1) ∈ R := by
            by_contra hn; linarith [height_eq_of_not_mem hR g f₀ hn]
          have hqS : (x, y + 1) ∈ Spos := Finset.mem_filter.mpr ⟨hqR, hqgt⟩
          have hmax : height g x (y + 1) ≤ height g x y := hp_max (x, y + 1) hqS
          have hne0 : vStep g x y ≠ 0 := by unfold vStep paritySign; split_ifs <;> omega
          omega
        have hS : - vStep g x (y - 1) < 0 := by
          by_contra hge
          have hge' : 0 ≤ - vStep g x (y - 1) := by omega
          have hle := hstep_pos _ _ (hVstep_dich_neg x (y - 1)) hge'
          have h1 := height_succ_y g x (y - 1)
          have h2 := height_succ_y f₀ x (y - 1)
          have hy1 : y - 1 + 1 = y := by omega
          rw [hy1] at h1 h2
          have hqgt : height f₀ x (y - 1) < height g x (y - 1) := by linarith
          have hqR : (x, y - 1) ∈ R := hR.1 x y hxy x le_rfl (y - 1) (by omega)
          have hqS : (x, y - 1) ∈ Spos := Finset.mem_filter.mpr ⟨hqR, hqgt⟩
          have hmax : height g x (y - 1) ≤ height g x y := hp_max (x, y - 1) hqS
          have hne0 : vStep g x (y - 1) ≠ 0 := by unfold vStep paritySign; split_ifs <;> omega
          omega
        by_cases hpar : (x + y) % 2 = 0
        · have hv1 : vDom g x (y - 1) = true := by
            unfold hStep paritySign at hE
            simp only [hpar, ↓reduceIte, hy, true_and] at hE
            by_contra hc; simp [hc] at hE
          have hv2 : vDom g (x - 1) (y - 1) = true := by
            unfold hStep paritySign at hW
            have hpar' : ¬ (x - 1 + y) % 2 = 0 := by omega
            simp only [hpar', ↓reduceIte, hy, true_and] at hW
            by_contra hc; simp [hc] at hW
          have hV : g.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ ∧
              g.1 ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ = ⟨(x, y), hxy⟩ := by
            rcases (vDom_true_iff g (x - 1) (y - 1)).mp hv2 with ⟨_, h2⟩
            rcases (vDom_true_iff g x (y - 1)).mp hv1 with ⟨_, h1⟩
            constructor <;> apply Subtype.ext
            · rw [h2]; exact Prod.ext rfl (by dsimp; omega)
            · rw [h1]; exact Prod.ext rfl (by dsimp; omega)
          let g' := flipVtoH hR g hx hy hxy hV
          have hH' : g'.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ ∧
              g'.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ = ⟨(x, y), hxy⟩ := by
            dsimp [g', flipVtoH]
            have d1 : (⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ : R) ≠
                ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.2) h; dsimp at this; omega
            have d2 : (⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ : R) ≠
                ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp at this; omega
            simp [d1, d2]
          have hout' : ∀ c : R, c.1 ≠ (x - 1, y - 1) → c.1 ≠ (x, y - 1) → c.1 ≠ (x - 1, y) → c.1 ≠ (x, y) →
              g.1 c = g'.1 c := by
            intro c h1 h2 h3 h4
            dsimp [g', flipVtoH]
            have n1 : c ≠ ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ :=
              fun h => h1 (congr_arg Subtype.val h)
            have n2 : c ≠ ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ :=
              fun h => h2 (congr_arg Subtype.val h)
            have n3 : c ≠ ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ :=
              fun h => h3 (congr_arg Subtype.val h)
            have n4 : c ≠ ⟨(x, y), hxy⟩ := fun h => h4 (congr_arg Subtype.val h)
            simp [n1, n2, n3, n4]
          have hsign := tilingSign_eq_of_square_flip R hR g' g hx hy hxy hH' hV hout'
          have hht : ∀ a b, height g' a b = height g a b - if a = x ∧ b = y then 4 else 0 := by
            intro a b
            have := height_of_square_flip hR g' g hx hy hxy hH' hV hout' a b
            have hps : paritySign (x + y) = 1 := by simp [paritySign, hpar]
            rw [hps, mul_one] at this
            linarith
          have hpot_lt : pot g' < k := by
            rw [← hg]
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ hxy, ← Finset.add_sum_erase _ _ hxy]
            have hsame : ∑ p ∈ R.erase (x, y), (height g' p.1 p.2 - height f₀ p.1 p.2).natAbs =
                ∑ p ∈ R.erase (x, y), (height g p.1 p.2 - height f₀ p.1 p.2).natAbs := by
              apply Finset.sum_congr rfl
              intro q hq
              have hne : ¬ (q.1 = x ∧ q.2 = y) := by
                rintro ⟨rfl, rfl⟩; exact (Finset.mem_erase.mp hq).1 rfl
              rw [hht q.1 q.2, if_neg hne, sub_zero]
            rw [hsame]
            dsimp only
            rw [hht x y, if_pos ⟨rfl, rfl⟩]
            omega
          rw [hsign]
          exact ih (pot g') hpot_lt g' rfl
        · have hh1 : hDom g (x - 1) y = true := by
            unfold vStep paritySign at hN
            simp only [hpar, ↓reduceIte, hx, true_and] at hN
            by_contra hc; simp [hc] at hN
          have hh2 : hDom g (x - 1) (y - 1) = true := by
            unfold vStep paritySign at hS
            have hpar' : (x + (y - 1)) % 2 = 0 := by omega
            simp only [hpar', ↓reduceIte, hx, true_and] at hS
            by_contra hc; simp [hc] at hS
          have hH : g.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ ∧
              g.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ = ⟨(x, y), hxy⟩ := by
            rcases (hDom_true_iff g (x - 1) (y - 1)).mp hh2 with ⟨_, h2⟩
            rcases (hDom_true_iff g (x - 1) y).mp hh1 with ⟨_, h1⟩
            constructor <;> apply Subtype.ext
            · rw [h2]; exact Prod.ext (by dsimp; omega) rfl
            · rw [h1]; exact Prod.ext (by dsimp; omega) rfl
          let g' := flipHtoV hR g hx hy hxy hH
          have hV' : g'.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ ∧
              g'.1 ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ = ⟨(x, y), hxy⟩ := by
            dsimp [g', flipHtoV]
            have d1 : (⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ : R) ≠
                ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp at this; omega
            have d2 : (⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ : R) ≠
                ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp at this; omega
            simp [d1, d2]
          have hout' : ∀ c : R, c.1 ≠ (x - 1, y - 1) → c.1 ≠ (x, y - 1) → c.1 ≠ (x - 1, y) → c.1 ≠ (x, y) →
              g'.1 c = g.1 c := by
            intro c h1 h2 h3 h4
            dsimp [g', flipHtoV]
            have n1 : c ≠ ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ :=
              fun h => h1 (congr_arg Subtype.val h)
            have n2 : c ≠ ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ :=
              fun h => h2 (congr_arg Subtype.val h)
            have n3 : c ≠ ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ :=
              fun h => h3 (congr_arg Subtype.val h)
            have n4 : c ≠ ⟨(x, y), hxy⟩ := fun h => h4 (congr_arg Subtype.val h)
            simp [n1, n2, n3, n4]
          have hsign := tilingSign_eq_of_square_flip R hR g g' hx hy hxy hH hV' hout'
          have hht : ∀ a b, height g' a b = height g a b - if a = x ∧ b = y then 4 else 0 := by
            intro a b
            have := height_of_square_flip hR g g' hx hy hxy hH hV' hout' a b
            have hps : paritySign (x + y) = -1 := by simp [paritySign, hpar]
            rw [hps] at this
            split_ifs at this ⊢ <;> linarith
          have hpot_lt : pot g' < k := by
            rw [← hg]
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ hxy, ← Finset.add_sum_erase _ _ hxy]
            have hsame : ∑ p ∈ R.erase (x, y), (height g' p.1 p.2 - height f₀ p.1 p.2).natAbs =
                ∑ p ∈ R.erase (x, y), (height g p.1 p.2 - height f₀ p.1 p.2).natAbs := by
              apply Finset.sum_congr rfl
              intro q hq
              have hne : ¬ (q.1 = x ∧ q.2 = y) := by
                rintro ⟨rfl, rfl⟩; exact (Finset.mem_erase.mp hq).1 rfl
              rw [hht q.1 q.2, if_neg hne, sub_zero]
            rw [hsame]
            dsimp only
            rw [hht x y, if_pos ⟨rfl, rfl⟩]
            omega
          rw [← hsign]
          exact ih (pot g') hpot_lt g' rfl
      · have hneg_ne : Sneg.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [Finset.not_nonempty_iff_eq_empty] at hpos_ne
          apply hzero
          rw [← hg]
          dsimp only [pot]
          apply Finset.sum_eq_zero
          intro p hp
          have h1 : ¬ (height f₀ p.1 p.2 < height g p.1 p.2) := by
            intro hlt
            have : p ∈ Spos := Finset.mem_filter.mpr ⟨hp, hlt⟩
            rw [hpos_ne] at this; exact Finset.notMem_empty p this
          have h2 : ¬ (height g p.1 p.2 < height f₀ p.1 p.2) := by
            intro hlt
            have : p ∈ Sneg := Finset.mem_filter.mpr ⟨hp, hlt⟩
            rw [hne] at this; exact Finset.notMem_empty p this
          have : height g p.1 p.2 - height f₀ p.1 p.2 = 0 := by omega
          simp [this]
        obtain ⟨p, hp_mem, hp_min⟩ := Sneg.exists_min_image (fun p => height g p.1 p.2) hneg_ne
        rcases p with ⟨x, y⟩
        have hxy : (x, y) ∈ R := (Finset.mem_filter.mp hp_mem).1
        have hlt : height g x y < height f₀ x y := (Finset.mem_filter.mp hp_mem).2
        have hx : 0 < x := by
          by_contra hx0; have : x = 0 := by omega
          subst this; linarith [height_eq_of_x_zero g f₀ y]
        have hy : 0 < y := by
          by_contra hy0; have : y = 0 := by omega
          subst this; linarith [height_eq_of_y_zero g f₀ x]
        have hle4 : height g x y + 4 ≤ height f₀ x y := by
          have hmod := height_mod_four g f₀ x y; omega
        have hcol_x : ∀ j < y, (x, j) ∈ R := fun j hj => hR.1 x y hxy x le_rfl j (by omega)
        have hcol_xm1 : ∀ j < y, (x - 1, j) ∈ R := fun j hj => hR.1 x y hxy (x - 1) (by omega) j (by omega)
        have hE : 0 < hStep g x y := by
          by_contra hle
          have hle' : hStep g x y ≤ 0 := by omega
          have h2le := hstep_neg _ _ (hHstep_dich x y) hle'
          have h1 := height_succ_x g x y hcol_x
          have h2 := height_succ_x f₀ x y hcol_x
          have hqlt : height g (x + 1) y < height f₀ (x + 1) y := by linarith
          have hqR : (x + 1, y) ∈ R := by
            by_contra hn; linarith [height_eq_of_not_mem hR g f₀ hn]
          have hqS : (x + 1, y) ∈ Sneg := Finset.mem_filter.mpr ⟨hqR, hqlt⟩
          have hmin : height g x y ≤ height g (x + 1) y := hp_min (x + 1, y) hqS
          have hne0 : hStep g x y ≠ 0 := by unfold hStep paritySign; split_ifs <;> omega
          omega
        have hW : 0 < - hStep g (x - 1) y := by
          by_contra hle
          have hle' : - hStep g (x - 1) y ≤ 0 := by omega
          have h2le := hstep_neg _ _ (hHstep_dich_neg (x - 1) y) hle'
          have h1 := height_succ_x g (x - 1) y hcol_xm1
          have h2 := height_succ_x f₀ (x - 1) y hcol_xm1
          have hx1 : x - 1 + 1 = x := by omega
          rw [hx1] at h1 h2
          have hqlt : height g (x - 1) y < height f₀ (x - 1) y := by linarith
          have hqR : (x - 1, y) ∈ R := hR.1 x y hxy (x - 1) (by omega) y le_rfl
          have hqS : (x - 1, y) ∈ Sneg := Finset.mem_filter.mpr ⟨hqR, hqlt⟩
          have hmin : height g x y ≤ height g (x - 1) y := hp_min (x - 1, y) hqS
          have hne0 : hStep g (x - 1) y ≠ 0 := by unfold hStep paritySign; split_ifs <;> omega
          omega
        have hN : 0 < vStep g x y := by
          by_contra hle
          have hle' : vStep g x y ≤ 0 := by omega
          have h2le := hstep_neg _ _ (hVstep_dich x y) hle'
          have h1 := height_succ_y g x y
          have h2 := height_succ_y f₀ x y
          have hqlt : height g x (y + 1) < height f₀ x (y + 1) := by linarith
          have hqR : (x, y + 1) ∈ R := by
            by_contra hn; linarith [height_eq_of_not_mem hR g f₀ hn]
          have hqS : (x, y + 1) ∈ Sneg := Finset.mem_filter.mpr ⟨hqR, hqlt⟩
          have hmin : height g x y ≤ height g x (y + 1) := hp_min (x, y + 1) hqS
          have hne0 : vStep g x y ≠ 0 := by unfold vStep paritySign; split_ifs <;> omega
          omega
        have hS : 0 < - vStep g x (y - 1) := by
          by_contra hle
          have hle' : - vStep g x (y - 1) ≤ 0 := by omega
          have h2le := hstep_neg _ _ (hVstep_dich_neg x (y - 1)) hle'
          have h1 := height_succ_y g x (y - 1)
          have h2 := height_succ_y f₀ x (y - 1)
          have hy1 : y - 1 + 1 = y := by omega
          rw [hy1] at h1 h2
          have hqlt : height g x (y - 1) < height f₀ x (y - 1) := by linarith
          have hqR : (x, y - 1) ∈ R := hR.1 x y hxy x le_rfl (y - 1) (by omega)
          have hqS : (x, y - 1) ∈ Sneg := Finset.mem_filter.mpr ⟨hqR, hqlt⟩
          have hmin : height g x y ≤ height g x (y - 1) := hp_min (x, y - 1) hqS
          have hne0 : vStep g x (y - 1) ≠ 0 := by unfold vStep paritySign; split_ifs <;> omega
          omega
        by_cases hpar : (x + y) % 2 = 0
        · have hh1 : hDom g (x - 1) y = true := by
            unfold vStep paritySign at hN
            simp only [hpar, ↓reduceIte, hx, true_and] at hN
            by_contra hc; simp [hc] at hN
          have hh2 : hDom g (x - 1) (y - 1) = true := by
            unfold vStep paritySign at hS
            have hpar' : ¬ (x + (y - 1)) % 2 = 0 := by omega
            simp only [hpar', ↓reduceIte, hx, true_and] at hS
            by_contra hc; simp [hc] at hS
          have hH : g.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ ∧
              g.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ = ⟨(x, y), hxy⟩ := by
            rcases (hDom_true_iff g (x - 1) (y - 1)).mp hh2 with ⟨_, h2⟩
            rcases (hDom_true_iff g (x - 1) y).mp hh1 with ⟨_, h1⟩
            constructor <;> apply Subtype.ext
            · rw [h2]; exact Prod.ext (by dsimp; omega) rfl
            · rw [h1]; exact Prod.ext (by dsimp; omega) rfl
          let g' := flipHtoV hR g hx hy hxy hH
          have hV' : g'.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ ∧
              g'.1 ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ = ⟨(x, y), hxy⟩ := by
            dsimp [g', flipHtoV]
            have d1 : (⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ : R) ≠
                ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp at this; omega
            have d2 : (⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ : R) ≠
                ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp at this; omega
            simp [d1, d2]
          have hout' : ∀ c : R, c.1 ≠ (x - 1, y - 1) → c.1 ≠ (x, y - 1) → c.1 ≠ (x - 1, y) → c.1 ≠ (x, y) →
              g'.1 c = g.1 c := by
            intro c h1 h2 h3 h4
            dsimp [g', flipHtoV]
            have n1 : c ≠ ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ :=
              fun h => h1 (congr_arg Subtype.val h)
            have n2 : c ≠ ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ :=
              fun h => h2 (congr_arg Subtype.val h)
            have n3 : c ≠ ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ :=
              fun h => h3 (congr_arg Subtype.val h)
            have n4 : c ≠ ⟨(x, y), hxy⟩ := fun h => h4 (congr_arg Subtype.val h)
            simp [n1, n2, n3, n4]
          have hsign := tilingSign_eq_of_square_flip R hR g g' hx hy hxy hH hV' hout'
          have hht : ∀ a b, height g' a b = height g a b + if a = x ∧ b = y then 4 else 0 := by
            intro a b
            have := height_of_square_flip hR g g' hx hy hxy hH hV' hout' a b
            have hps : paritySign (x + y) = 1 := by simp [paritySign, hpar]
            rw [hps, mul_one] at this
            exact this
          have hpot_lt : pot g' < k := by
            rw [← hg]
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ hxy, ← Finset.add_sum_erase _ _ hxy]
            have hsame : ∑ p ∈ R.erase (x, y), (height g' p.1 p.2 - height f₀ p.1 p.2).natAbs =
                ∑ p ∈ R.erase (x, y), (height g p.1 p.2 - height f₀ p.1 p.2).natAbs := by
              apply Finset.sum_congr rfl
              intro q hq
              have hne : ¬ (q.1 = x ∧ q.2 = y) := by
                rintro ⟨rfl, rfl⟩; exact (Finset.mem_erase.mp hq).1 rfl
              rw [hht q.1 q.2, if_neg hne, add_zero]
            rw [hsame]
            dsimp only
            rw [hht x y, if_pos ⟨rfl, rfl⟩]
            omega
          rw [← hsign]
          exact ih (pot g') hpot_lt g' rfl
        · have hv1 : vDom g x (y - 1) = true := by
            unfold hStep paritySign at hE
            simp only [hpar, ↓reduceIte, hy, true_and] at hE
            by_contra hc; simp [hc] at hE
          have hv2 : vDom g (x - 1) (y - 1) = true := by
            unfold hStep paritySign at hW
            have hpar' : (x - 1 + y) % 2 = 0 := by omega
            simp only [hpar', ↓reduceIte, hy, true_and] at hW
            by_contra hc; simp [hc] at hW
          have hV : g.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ ∧
              g.1 ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ = ⟨(x, y), hxy⟩ := by
            rcases (vDom_true_iff g (x - 1) (y - 1)).mp hv2 with ⟨_, h2⟩
            rcases (vDom_true_iff g x (y - 1)).mp hv1 with ⟨_, h1⟩
            constructor <;> apply Subtype.ext
            · rw [h2]; exact Prod.ext rfl (by dsimp; omega)
            · rw [h1]; exact Prod.ext rfl (by dsimp; omega)
          let g' := flipVtoH hR g hx hy hxy hV
          have hH' : g'.1 ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ =
              ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ ∧
              g'.1 ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ = ⟨(x, y), hxy⟩ := by
            dsimp [g', flipVtoH]
            have d1 : (⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ : R) ≠
                ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.2) h; dsimp at this; omega
            have d2 : (⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ : R) ≠
                ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ := by
              intro h; have := congr_arg (fun c : R => c.1.1) h; dsimp at this; omega
            simp [d1, d2]
          have hout' : ∀ c : R, c.1 ≠ (x - 1, y - 1) → c.1 ≠ (x, y - 1) → c.1 ≠ (x - 1, y) → c.1 ≠ (x, y) →
              g.1 c = g'.1 c := by
            intro c h1 h2 h3 h4
            dsimp [g', flipVtoH]
            have n1 : c ≠ ⟨(x - 1, y - 1), hR.1 x y hxy (x - 1) (by omega) (y - 1) (by omega)⟩ :=
              fun h => h1 (congr_arg Subtype.val h)
            have n2 : c ≠ ⟨(x, y - 1), hR.1 x y hxy x le_rfl (y - 1) (by omega)⟩ :=
              fun h => h2 (congr_arg Subtype.val h)
            have n3 : c ≠ ⟨(x - 1, y), hR.1 x y hxy (x - 1) (by omega) y le_rfl⟩ :=
              fun h => h3 (congr_arg Subtype.val h)
            have n4 : c ≠ ⟨(x, y), hxy⟩ := fun h => h4 (congr_arg Subtype.val h)
            simp [n1, n2, n3, n4]
          have hsign := tilingSign_eq_of_square_flip R hR g' g hx hy hxy hH' hV hout'
          have hht : ∀ a b, height g' a b = height g a b + if a = x ∧ b = y then 4 else 0 := by
            intro a b
            have := height_of_square_flip hR g' g hx hy hxy hH' hV hout' a b
            have hps : paritySign (x + y) = -1 := by simp [paritySign, hpar]
            rw [hps] at this
            split_ifs at this ⊢ <;> linarith
          have hpot_lt : pot g' < k := by
            rw [← hg]
            dsimp only [pot]
            rw [← Finset.add_sum_erase _ _ hxy, ← Finset.add_sum_erase _ _ hxy]
            have hsame : ∑ p ∈ R.erase (x, y), (height g' p.1 p.2 - height f₀ p.1 p.2).natAbs =
                ∑ p ∈ R.erase (x, y), (height g p.1 p.2 - height f₀ p.1 p.2).natAbs := by
              apply Finset.sum_congr rfl
              intro q hq
              have hne : ¬ (q.1 = x ∧ q.2 = y) := by
                rintro ⟨rfl, rfl⟩; exact (Finset.mem_erase.mp hq).1 rfl
              rw [hht q.1 q.2, if_neg hne, add_zero]
            rw [hsame]
            dsimp only
            rw [hht x y, if_pos ⟨rfl, rfl⟩]
            omega
          rw [hsign]
          exact ih (pot g') hpot_lt g' rfl

/-- Kasteleyn's theorem for downward-closed even-row regions: `det (KMat R) = numTilings R`. -/
theorem det_KMat (R : Finset (ℕ × ℕ)) (hR : IsYoungEven R) :
    (KMat R hR).det = (numTilings R : ℂ) := by
  classical
  rw [Matrix.det_apply]
  have hsum : ∑ σ : Equiv.Perm (White R),
      (Equiv.Perm.sign σ : ℂ) * ∏ w : White R, KMat R hR (σ w) w =
      ∑ σ : Equiv.Perm (White R),
      (Equiv.Perm.sign σ : ℂ) * ∏ w : White R, KMat R hR w (σ w) := by
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (White R)))]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
    congr 1
    rw [← Equiv.prod_comp σ]
    apply Finset.prod_congr rfl
    intro w _
    simp
  have hdet_eq : ∑ σ : Equiv.Perm (White R),
      Equiv.Perm.sign σ • ∏ w : White R, KMat R hR (σ w) w =
      ∑ σ : Equiv.Perm (White R),
      (Equiv.Perm.sign σ : ℂ) * ∏ w : White R, KMat R hR w (σ w) := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hfilt : ∑ σ : Equiv.Perm (White R),
      (Equiv.Perm.sign σ : ℂ) * ∏ w : White R, KMat R hR w (σ w) =
      ∑ σ ∈ Finset.univ.filter (ValidPerm R hR),
      (Equiv.Perm.sign σ : ℂ) * ∏ w : White R, KMat R hR w (σ w) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hv : ValidPerm R hR σ
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      unfold ValidPerm at hv
      push Not at hv
      rcases hv with ⟨w, hnot⟩
      have h0 : KMat R hR w (σ w) = 0 := kWeight_eq_zero_of_not_adj hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ w) h0, mul_zero]
  rw [hfilt]
  have hone : ∀ σ ∈ Finset.univ.filter (ValidPerm R hR),
      (Equiv.Perm.sign σ : ℂ) * ∏ w : White R, KMat R hR w (σ w) = 1 := by
    intro σ hσ
    have hv : ValidPerm R hR σ := (Finset.mem_filter.mp hσ).2
    let f : Tilings R := (tilingEquivValidPerm R hR).symm ⟨σ, hv⟩
    have hpf : permOfTiling R hR f = σ := by
      have := (tilingEquivValidPerm R hR).apply_symm_apply ⟨σ, hv⟩
      exact congr_arg Subtype.val this
    have ht := tilingSign_eq_one R hR f
    unfold tilingSign at ht
    rw [← ht, hpf]
    congr 1
    apply Finset.prod_congr rfl
    intro w _
    dsimp [KMat]
    rw [← hpf, refEquiv_permOfTiling]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold numTilings
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (tilingEquivValidPerm R hR),
      Fintype.card_subtype]

end Kasteleyn

section Factor

open Matrix

def L₀ (G : Finset (ℕ × ℕ)) : Matrix G G ℝ :=
  Matrix.of fun u v =>
    if u = v then
      2 + (if 0 < u.1.1 then 1 else 0) + (if 0 < u.1.2 then 1 else 0)
    else if Adj u.1 v.1 then -1
    else 0

def L₁ (G : Finset (ℕ × ℕ)) : Matrix G G ℝ :=
  Matrix.of fun u v =>
    if u = v then
      2 + (if (u.1.1 + 1, u.1.2) ∈ G then 1 else 0) + (if (u.1.1, u.1.2 + 1) ∈ G then 1 else 0)
    else if Adj u.1 v.1 then -1
    else 0

lemma kWeight_zero {c d : ℕ × ℕ} (h : ¬ Adj c d) : kWeight c d = 0 := by
  unfold kWeight
  have h1 : ¬ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1)) := fun hc => h (Or.inr hc)
  have h2 : ¬ (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) := fun hc => h (Or.inl hc)
  simp [h1, h2]

def whiteEquiv (R G : Finset (ℕ × ℕ)) (hRG : ∀ x y, (x, y) ∈ R ↔ (x / 2, y / 2) ∈ G) :
    G ⊕ G ≃ White R where
  toFun
    | Sum.inl u => ⟨⟨(2 * u.1.1, 2 * u.1.2), by
        rw [hRG]
        have h1 : (2 * u.1.1) / 2 = u.1.1 := by omega
        have h2 : (2 * u.1.2) / 2 = u.1.2 := by omega
        rw [h1, h2]; exact u.2⟩, by dsimp; omega⟩
    | Sum.inr u => ⟨⟨(2 * u.1.1 + 1, 2 * u.1.2 + 1), by
        rw [hRG]
        have h1 : (2 * u.1.1 + 1) / 2 = u.1.1 := by omega
        have h2 : (2 * u.1.2 + 1) / 2 = u.1.2 := by omega
        rw [h1, h2]; exact u.2⟩, by dsimp; omega⟩
  invFun w :=
    if h : w.1.1.1 % 2 = 0 then
      Sum.inl ⟨(w.1.1.1 / 2, w.1.1.2 / 2), (hRG w.1.1.1 w.1.1.2).mp w.1.2⟩
    else
      Sum.inr ⟨(w.1.1.1 / 2, w.1.1.2 / 2), (hRG w.1.1.1 w.1.1.2).mp w.1.2⟩
  left_inv z := by
    rcases z with ⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩
    · have h1 : (2 * a) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
    · have h1 : ¬ (2 * a + 1) % 2 = 0 := by omega
      simp only [h1, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  right_inv w := by
    rcases w with ⟨⟨⟨x, y⟩, h⟩, hw⟩
    have hw' : (x + y) % 2 = 0 := hw
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceDIte]
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
    · simp only [hx, ↓reduceDIte]
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega

lemma kWeight_inner (R : Finset (ℕ × ℕ)) (w₁ w₂ : White R) :
    ∑ b : Black R, kWeight w₁.1.1 b.1.1 * star (kWeight w₂.1.1 b.1.1) =
      (if (w₁.1.1.1 + 1, w₁.1.1.2) ∈ R then
        kWeight w₁.1.1 (w₁.1.1.1 + 1, w₁.1.1.2) * star (kWeight w₂.1.1 (w₁.1.1.1 + 1, w₁.1.1.2)) else 0) +
      (if 0 < w₁.1.1.1 ∧ (w₁.1.1.1 - 1, w₁.1.1.2) ∈ R then
        kWeight w₁.1.1 (w₁.1.1.1 - 1, w₁.1.1.2) * star (kWeight w₂.1.1 (w₁.1.1.1 - 1, w₁.1.1.2)) else 0) +
      (if (w₁.1.1.1, w₁.1.1.2 + 1) ∈ R then
        kWeight w₁.1.1 (w₁.1.1.1, w₁.1.1.2 + 1) * star (kWeight w₂.1.1 (w₁.1.1.1, w₁.1.1.2 + 1)) else 0) +
      (if 0 < w₁.1.1.2 ∧ (w₁.1.1.1, w₁.1.1.2 - 1) ∈ R then
        kWeight w₁.1.1 (w₁.1.1.1, w₁.1.1.2 - 1) * star (kWeight w₂.1.1 (w₁.1.1.1, w₁.1.1.2 - 1)) else 0) := by
  rcases w₁ with ⟨⟨⟨x, y⟩, hw1m⟩, hw1p⟩
  have hw1p' : (x + y) % 2 = 0 := hw1p
  let f : ℕ × ℕ → ℂ := fun p => kWeight (x, y) p * star (kWeight w₂.1.1 p)
  have hterm : ∀ b : Black R, f b.1.1 =
      (if b.1.1 = (x + 1, y) then f (x + 1, y) else 0) +
      (if 0 < x ∧ b.1.1 = (x - 1, y) then f (x - 1, y) else 0) +
      (if b.1.1 = (x, y + 1) then f (x, y + 1) else 0) +
      (if 0 < y ∧ b.1.1 = (x, y - 1) then f (x, y - 1) else 0) := by
    intro b
    by_cases ha : Adj (x, y) b.1.1
    · rcases ha with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have hb : b.1.1 = (x, y + 1) := Prod.ext h1.symm h2.symm
        have n1 : b.1.1 ≠ (x + 1, y) := by rw [hb]; intro h; have := congr_arg Prod.fst h; omega
        have n2 : ¬ (0 < x ∧ b.1.1 = (x - 1, y)) := by rw [hb]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n4 : ¬ (0 < y ∧ b.1.1 = (x, y - 1)) := by rw [hb]; rintro ⟨_, h⟩; have := congr_arg Prod.snd h; omega
        rw [if_neg n1, if_neg n2, if_pos hb, if_neg n4, hb]; ring
      · have hy : 0 < y := by omega
        have hb : b.1.1 = (x, y - 1) := Prod.ext h1.symm (by omega)
        have n1 : b.1.1 ≠ (x + 1, y) := by rw [hb]; intro h; have := congr_arg Prod.fst h; omega
        have n2 : ¬ (0 < x ∧ b.1.1 = (x - 1, y)) := by rw [hb]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n3 : b.1.1 ≠ (x, y + 1) := by rw [hb]; intro h; have := congr_arg Prod.snd h; omega
        rw [if_neg n1, if_neg n2, if_neg n3, if_pos ⟨hy, hb⟩, hb]; ring
      · have hb : b.1.1 = (x + 1, y) := Prod.ext h2.symm h1.symm
        have n2 : ¬ (0 < x ∧ b.1.1 = (x - 1, y)) := by rw [hb]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n3 : b.1.1 ≠ (x, y + 1) := by rw [hb]; intro h; have := congr_arg Prod.fst h; omega
        have n4 : ¬ (0 < y ∧ b.1.1 = (x, y - 1)) := by rw [hb]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        rw [if_pos hb, if_neg n2, if_neg n3, if_neg n4, hb]; ring
      · have hx : 0 < x := by omega
        have hb : b.1.1 = (x - 1, y) := Prod.ext (by omega) h1.symm
        have n1 : b.1.1 ≠ (x + 1, y) := by rw [hb]; intro h; have := congr_arg Prod.fst h; omega
        have n3 : b.1.1 ≠ (x, y + 1) := by rw [hb]; intro h; have := congr_arg Prod.fst h; omega
        have n4 : ¬ (0 < y ∧ b.1.1 = (x, y - 1)) := by rw [hb]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        rw [if_neg n1, if_pos ⟨hx, hb⟩, if_neg n3, if_neg n4, hb]; ring
    · have n1 : b.1.1 ≠ (x + 1, y) := fun hb => ha (hb ▸ Or.inr ⟨rfl, Or.inl rfl⟩)
      have n2 : ¬ (0 < x ∧ b.1.1 = (x - 1, y)) := fun ⟨hx, hb⟩ => ha (hb ▸ Or.inr ⟨rfl, Or.inr (by omega)⟩)
      have n3 : b.1.1 ≠ (x, y + 1) := fun hb => ha (hb ▸ Or.inl ⟨rfl, Or.inl rfl⟩)
      have n4 : ¬ (0 < y ∧ b.1.1 = (x, y - 1)) := fun ⟨hy, hb⟩ => ha (hb ▸ Or.inl ⟨rfl, Or.inr (by omega)⟩)
      rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4]
      simp [f, kWeight_zero ha]
  change ∑ b : Black R, f b.1.1 = _
  simp_rw [hterm, Finset.sum_add_distrib]
  have hpick : ∀ p : ℕ × ℕ, (p.1 + p.2) % 2 = 1 →
      (∑ b : Black R, if b.1.1 = p then f p else 0) = if p ∈ R then f p else 0 := by
    intro p hp
    by_cases hm : p ∈ R
    · simp only [hm, ↓reduceIte]
      let b0 : Black R := ⟨⟨p, hm⟩, hp⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
      have h0 : ∑ b ∈ Finset.univ.erase b0, (if b.1.1 = p then f p else 0) = 0 := by
        apply Finset.sum_eq_zero; intro b hb
        have : b.1.1 ≠ p := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext (Subtype.ext h))
        simp [this]
      rw [h0, add_zero]; simp [b0]
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero; intro b _
      have : b.1.1 ≠ p := fun h => hm (h ▸ b.1.2)
      simp [this]
  have h1 := hpick (x + 1, y) (by dsimp; omega)
  have h3 := hpick (x, y + 1) (by dsimp; omega)
  have h2 : (∑ b : Black R, if 0 < x ∧ b.1.1 = (x - 1, y) then f (x - 1, y) else 0) =
      if 0 < x ∧ (x - 1, y) ∈ R then f (x - 1, y) else 0 := by
    by_cases hx : 0 < x
    · simp only [hx, true_and]; exact hpick (x - 1, y) (by dsimp; omega)
    · simp [hx]
  have h4 : (∑ b : Black R, if 0 < y ∧ b.1.1 = (x, y - 1) then f (x, y - 1) else 0) =
      if 0 < y ∧ (x, y - 1) ∈ R then f (x, y - 1) else 0 := by
    by_cases hy : 0 < y
    · simp only [hy, true_and]; exact hpick (x, y - 1) (by dsimp; omega)
    · simp [hy]
  rw [h1, h2, h3, h4]

theorem kasteleyn_det_sq_eq_laplacian_prod
    (R G : Finset (ℕ × ℕ)) (e : White R ≃ Black R)
    (hRG : ∀ x y, (x, y) ∈ R ↔ (x / 2, y / 2) ∈ G)
    (hG : ∀ x y, (x, y) ∈ G → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G) :
    let M : Matrix (White R) (White R) ℂ := Matrix.of fun w w' => kWeight w.1.1 (e w').1.1
    M.det * star M.det = (((L₀ G).det * (L₁ G).det : ℝ) : ℂ) := by
  intro M
  let we := whiteEquiv R G hRG
  let sgn : G ⊕ G → ℂ := Sum.elim (fun u => (-1 : ℂ) ^ (u.1.1 + u.1.2)) (fun u => (-1 : ℂ) ^ (u.1.1 + u.1.2))
  let S : Matrix (G ⊕ G) (G ⊕ G) ℂ := Matrix.diagonal sgn
  have hSsq : S * S = 1 := by
    ext z₁ z₂
    simp only [S, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : z₁ = z₂
    · subst h; rcases z₁ with u | u <;> simp [sgn, ← pow_add, ← two_mul, pow_mul]
    · simp [h]
  let A : Matrix (G ⊕ G) (G ⊕ G) ℂ := S * ((M * Mᴴ).submatrix we we) * S
  have hAdet : A.det = M.det * star M.det := by
    dsimp only [A]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self,
        Matrix.det_mul, Matrix.det_conjTranspose]
    have hSdet : S.det * S.det = 1 := by rw [← Matrix.det_mul, hSsq, Matrix.det_one]
    calc S.det * (M.det * star M.det) * S.det
        = (S.det * S.det) * (M.det * star M.det) := by ring
      _ = M.det * star M.det := by rw [hSdet, one_mul]
  have hAentry : ∀ z₁ z₂ : G ⊕ G, A z₁ z₂ =
      sgn z₁ * sgn z₂ * ∑ b : Black R, kWeight (we z₁).1.1 b.1.1 * star (kWeight (we z₂).1.1 b.1.1) := by
    intro z₁ z₂
    dsimp only [A, S]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, M]
    rw [← Equiv.sum_comp e]
    ring
  have hAeq : A = Matrix.fromBlocks ((L₀ G).map Complex.ofReal) 0 0 ((L₁ G).map Complex.ofReal) := by
    ext z₁ z₂
    have hinner : ∀ u₁ u₂ : G,
        sgn (Sum.inl u₁) * sgn (Sum.inr u₂) *
          ∑ b : Black R, kWeight (we (Sum.inl u₁)).1.1 b.1.1 * star (kWeight (we (Sum.inr u₂)).1.1 b.1.1) = 0 := by
      intro u₁ u₂
      rcases u₁ with ⟨⟨a, b⟩, hu1⟩
      rcases u₂ with ⟨⟨c, d⟩, hu2⟩
      rw [kWeight_inner]
      dsimp only [we, whiteEquiv, Equiv.coe_fn_mk]
      have hm1 : (2 * a + 1, 2 * b) ∈ R := by
        rw [hRG]
        have h1 : (2 * a + 1) / 2 = a := by omega
        have h2 : (2 * b) / 2 = b := by omega
        rw [h1, h2]; exact hu1
      have hm3 : (2 * a, 2 * b + 1) ∈ R := by
        rw [hRG]
        have h1 : (2 * a) / 2 = a := by omega
        have h2 : (2 * b + 1) / 2 = b := by omega
        rw [h1, h2]; exact hu1
      have hm2 : 0 < 2 * a ∧ (2 * a - 1, 2 * b) ∈ R ↔ 0 < a := by
        constructor
        · rintro ⟨h, _⟩; omega
        · intro ha; refine ⟨by omega, ?_⟩
          rw [hRG]
          have h1 : (2 * a - 1) / 2 = a - 1 := by omega
          have h2 : (2 * b) / 2 = b := by omega
          rw [h1, h2]; exact hG a b hu1 (a - 1) (by omega) b le_rfl
      have hm4 : 0 < 2 * b ∧ (2 * a, 2 * b - 1) ∈ R ↔ 0 < b := by
        constructor
        · rintro ⟨h, _⟩; omega
        · intro hb; refine ⟨by omega, ?_⟩
          rw [hRG]
          have h1 : (2 * a) / 2 = a := by omega
          have h2 : (2 * b - 1) / 2 = b - 1 := by omega
          rw [h1, h2]; exact hG a b hu1 a le_rfl (b - 1) (by omega)
      simp only [hm1, hm3, hm2, hm4, ↓reduceIte]
      have kw1 : kWeight (2 * a, 2 * b) (2 * a + 1, 2 * b) = 1 := kWeight_horiz ⟨rfl, Or.inl rfl⟩
      have kw3 : kWeight (2 * a, 2 * b) (2 * a, 2 * b + 1) = Complex.I := kWeight_vert ⟨rfl, Or.inl rfl⟩
      rw [kw1, kw3, one_mul]
      have t1 : star (kWeight (2 * c + 1, 2 * d + 1) (2 * a + 1, 2 * b)) =
          if c = a ∧ (d = b ∨ b = d + 1) then -Complex.I else 0 := by
        by_cases hc : c = a ∧ (d = b ∨ b = d + 1)
        · rw [if_pos hc, kWeight_vert (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1, 2 * b)) (by dsimp; omega)]; simp
        · rw [if_neg hc, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1, 2 * b)) (by unfold Adj; dsimp; omega)]; simp
      have t2 : (if 0 < a then kWeight (2 * a, 2 * b) (2 * a - 1, 2 * b) *
          star (kWeight (2 * c + 1, 2 * d + 1) (2 * a - 1, 2 * b)) else 0) =
          if a = c + 1 ∧ (d = b ∨ b = d + 1) then -Complex.I else 0 := by
        by_cases hc : a = c + 1 ∧ (d = b ∨ b = d + 1)
        · have ha : 0 < a := by omega
          rw [if_pos ha, if_pos hc,
              kWeight_horiz (c := (2 * a, 2 * b)) (d := (2 * a - 1, 2 * b)) ⟨rfl, Or.inr (by dsimp; omega)⟩,
              kWeight_vert (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a - 1, 2 * b)) (by dsimp; omega)]; simp
        · rw [if_neg hc]
          by_cases ha : 0 < a
          · rw [if_pos ha, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a - 1, 2 * b)) (by unfold Adj; dsimp; omega)]; simp
          · rw [if_neg ha]
      have t3 : Complex.I * star (kWeight (2 * c + 1, 2 * d + 1) (2 * a, 2 * b + 1)) =
          if d = b ∧ (c = a ∨ a = c + 1) then Complex.I else 0 := by
        by_cases hc : d = b ∧ (c = a ∨ a = c + 1)
        · rw [if_pos hc, kWeight_horiz (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a, 2 * b + 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a, 2 * b + 1)) (by unfold Adj; dsimp; omega)]; simp
      have t4 : (if 0 < b then kWeight (2 * a, 2 * b) (2 * a, 2 * b - 1) *
          star (kWeight (2 * c + 1, 2 * d + 1) (2 * a, 2 * b - 1)) else 0) =
          if b = d + 1 ∧ (c = a ∨ a = c + 1) then Complex.I else 0 := by
        by_cases hc : b = d + 1 ∧ (c = a ∨ a = c + 1)
        · have hb : 0 < b := by omega
          rw [if_pos hb, if_pos hc,
              kWeight_vert (c := (2 * a, 2 * b)) (d := (2 * a, 2 * b - 1)) ⟨rfl, Or.inr (by dsimp; omega)⟩,
              kWeight_horiz (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a, 2 * b - 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc]
          by_cases hb : 0 < b
          · rw [if_pos hb, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a, 2 * b - 1)) (by unfold Adj; dsimp; omega)]; simp
          · rw [if_neg hb]
      rw [t1, t2, t3, t4]
      by_cases hca : c = a
      · subst hca
        have hnot2 : ¬ (c = c + 1 ∧ (d = b ∨ b = d + 1)) := by omega
        by_cases hdb : d = b
        · subst hdb
          have c1 : c = c ∧ (d = d ∨ d = d + 1) := ⟨rfl, Or.inl rfl⟩
          have c3 : d = d ∧ (c = c ∨ c = c + 1) := ⟨rfl, Or.inl rfl⟩
          have c4 : ¬ (d = d + 1 ∧ (c = c ∨ c = c + 1)) := by omega
          rw [if_pos c1, if_neg hnot2, if_pos c3, if_neg c4]; ring
        · by_cases hdb2 : b = d + 1
          · subst hdb2
            have c1 : c = c ∧ (d = d + 1 ∨ d + 1 = d + 1) := ⟨rfl, Or.inr rfl⟩
            have c3 : ¬ (d = d + 1 ∧ (c = c ∨ c = c + 1)) := by omega
            have c4 : d + 1 = d + 1 ∧ (c = c ∨ c = c + 1) := ⟨rfl, Or.inl rfl⟩
            rw [if_pos c1, if_neg hnot2, if_neg c3, if_pos c4]; ring
          · have c1 : ¬ (c = c ∧ (d = b ∨ b = d + 1)) := by omega
            have c3 : ¬ (d = b ∧ (c = c ∨ c = c + 1)) := by omega
            have c4 : ¬ (b = d + 1 ∧ (c = c ∨ c = c + 1)) := by omega
            rw [if_neg c1, if_neg hnot2, if_neg c3, if_neg c4]; ring
      · by_cases hac : a = c + 1
        · subst hac
          have hnot1 : ¬ (c = c + 1 ∧ (d = b ∨ b = d + 1)) := by omega
          by_cases hdb : d = b
          · subst hdb
            have c2 : c + 1 = c + 1 ∧ (d = d ∨ d = d + 1) := ⟨rfl, Or.inl rfl⟩
            have c3 : d = d ∧ (c = c + 1 ∨ c + 1 = c + 1) := ⟨rfl, Or.inr rfl⟩
            have c4 : ¬ (d = d + 1 ∧ (c = c + 1 ∨ c + 1 = c + 1)) := by omega
            rw [if_neg hnot1, if_pos c2, if_pos c3, if_neg c4]; ring
          · by_cases hdb2 : b = d + 1
            · subst hdb2
              have c2 : c + 1 = c + 1 ∧ (d = d + 1 ∨ d + 1 = d + 1) := ⟨rfl, Or.inr rfl⟩
              have c3 : ¬ (d = d + 1 ∧ (c = c + 1 ∨ c + 1 = c + 1)) := by omega
              have c4 : d + 1 = d + 1 ∧ (c = c + 1 ∨ c + 1 = c + 1) := ⟨rfl, Or.inr rfl⟩
              rw [if_neg hnot1, if_pos c2, if_neg c3, if_pos c4]; ring
            · have c2 : ¬ (c + 1 = c + 1 ∧ (d = b ∨ b = d + 1)) := by omega
              have c3 : ¬ (d = b ∧ (c = c + 1 ∨ c + 1 = c + 1)) := by omega
              have c4 : ¬ (b = d + 1 ∧ (c = c + 1 ∨ c + 1 = c + 1)) := by omega
              rw [if_neg hnot1, if_neg c2, if_neg c3, if_neg c4]; ring
        · have c1 : ¬ (c = a ∧ (d = b ∨ b = d + 1)) := by omega
          have c2 : ¬ (a = c + 1 ∧ (d = b ∨ b = d + 1)) := by omega
          have c3 : ¬ (d = b ∧ (c = a ∨ a = c + 1)) := by omega
          have c4 : ¬ (b = d + 1 ∧ (c = a ∨ a = c + 1)) := by omega
          rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]; ring
    rcases z₁ with u₁ | u₁ <;> rcases z₂ with u₂ | u₂
    · -- (inl u₁, inl u₂) -> L₀ G
      rw [hAentry]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, L₀, Matrix.of_apply]
      rcases u₁ with ⟨⟨a, b⟩, hu1⟩
      rcases u₂ with ⟨⟨c, d⟩, hu2⟩
      rw [kWeight_inner]
      dsimp only [we, whiteEquiv, Equiv.coe_fn_mk, sgn, Sum.elim_inl]
      have hm1 : (2 * a + 1, 2 * b) ∈ R := by
        rw [hRG]
        have h1 : (2 * a + 1) / 2 = a := by omega
        have h2 : (2 * b) / 2 = b := by omega
        rw [h1, h2]; exact hu1
      have hm3 : (2 * a, 2 * b + 1) ∈ R := by
        rw [hRG]
        have h1 : (2 * a) / 2 = a := by omega
        have h2 : (2 * b + 1) / 2 = b := by omega
        rw [h1, h2]; exact hu1
      have hm2 : 0 < 2 * a ∧ (2 * a - 1, 2 * b) ∈ R ↔ 0 < a := by
        constructor
        · rintro ⟨h, _⟩; omega
        · intro ha; refine ⟨by omega, ?_⟩
          rw [hRG]
          have h1 : (2 * a - 1) / 2 = a - 1 := by omega
          have h2 : (2 * b) / 2 = b := by omega
          rw [h1, h2]; exact hG a b hu1 (a - 1) (by omega) b le_rfl
      have hm4 : 0 < 2 * b ∧ (2 * a, 2 * b - 1) ∈ R ↔ 0 < b := by
        constructor
        · rintro ⟨h, _⟩; omega
        · intro hb; refine ⟨by omega, ?_⟩
          rw [hRG]
          have h1 : (2 * a) / 2 = a := by omega
          have h2 : (2 * b - 1) / 2 = b - 1 := by omega
          rw [h1, h2]; exact hG a b hu1 a le_rfl (b - 1) (by omega)
      simp only [hm1, hm3, hm2, hm4, ↓reduceIte]
      have kw1 : kWeight (2 * a, 2 * b) (2 * a + 1, 2 * b) = 1 := kWeight_horiz ⟨rfl, Or.inl rfl⟩
      have kw3 : kWeight (2 * a, 2 * b) (2 * a, 2 * b + 1) = Complex.I := kWeight_vert ⟨rfl, Or.inl rfl⟩
      rw [kw1, kw3, one_mul]
      have t1 : star (kWeight (2 * c, 2 * d) (2 * a + 1, 2 * b)) =
          if d = b ∧ (c = a ∨ c = a + 1) then 1 else 0 := by
        by_cases hc : d = b ∧ (c = a ∨ c = a + 1)
        · rw [if_pos hc, kWeight_horiz (c := (2 * c, 2 * d)) (d := (2 * a + 1, 2 * b)) (by dsimp; omega)]; simp
        · rw [if_neg hc, kWeight_zero (c := (2 * c, 2 * d)) (d := (2 * a + 1, 2 * b)) (by unfold Adj; dsimp; omega)]; simp
      have t2 : (if 0 < a then kWeight (2 * a, 2 * b) (2 * a - 1, 2 * b) *
          star (kWeight (2 * c, 2 * d) (2 * a - 1, 2 * b)) else 0) =
          if 0 < a ∧ d = b ∧ (c = a ∨ a = c + 1) then 1 else 0 := by
        by_cases hc : 0 < a ∧ d = b ∧ (c = a ∨ a = c + 1)
        · rw [if_pos hc.1, if_pos hc,
              kWeight_horiz (c := (2 * a, 2 * b)) (d := (2 * a - 1, 2 * b)) ⟨rfl, Or.inr (by dsimp; omega)⟩,
              kWeight_horiz (c := (2 * c, 2 * d)) (d := (2 * a - 1, 2 * b)) (by dsimp; omega)]; simp
        · rw [if_neg hc]
          by_cases ha : 0 < a
          · rw [if_pos ha, kWeight_zero (c := (2 * c, 2 * d)) (d := (2 * a - 1, 2 * b)) (by unfold Adj; dsimp; omega)]; simp
          · rw [if_neg ha]
      have t3 : Complex.I * star (kWeight (2 * c, 2 * d) (2 * a, 2 * b + 1)) =
          if c = a ∧ (d = b ∨ d = b + 1) then 1 else 0 := by
        by_cases hc : c = a ∧ (d = b ∨ d = b + 1)
        · rw [if_pos hc, kWeight_vert (c := (2 * c, 2 * d)) (d := (2 * a, 2 * b + 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc, kWeight_zero (c := (2 * c, 2 * d)) (d := (2 * a, 2 * b + 1)) (by unfold Adj; dsimp; omega)]; simp
      have t4 : (if 0 < b then kWeight (2 * a, 2 * b) (2 * a, 2 * b - 1) *
          star (kWeight (2 * c, 2 * d) (2 * a, 2 * b - 1)) else 0) =
          if 0 < b ∧ c = a ∧ (d = b ∨ b = d + 1) then 1 else 0 := by
        by_cases hc : 0 < b ∧ c = a ∧ (d = b ∨ b = d + 1)
        · rw [if_pos hc.1, if_pos hc,
              kWeight_vert (c := (2 * a, 2 * b)) (d := (2 * a, 2 * b - 1)) ⟨rfl, Or.inr (by dsimp; omega)⟩,
              kWeight_vert (c := (2 * c, 2 * d)) (d := (2 * a, 2 * b - 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc]
          by_cases hb : 0 < b
          · rw [if_pos hb, kWeight_zero (c := (2 * c, 2 * d)) (d := (2 * a, 2 * b - 1)) (by unfold Adj; dsimp; omega)]; simp
          · rw [if_neg hb]
      rw [t1, t2, t3, t4]
      by_cases heq : (⟨(a, b), hu1⟩ : G) = ⟨(c, d), hu2⟩
      · have hac : a = c := congr_arg (fun u : G => u.1.1) heq
        have hbd : b = d := congr_arg (fun u : G => u.1.2) heq
        subst hac; subst hbd
        rw [if_pos rfl]
        have hs : (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ (a + b) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hs, one_mul]
        have c1 : b = b ∧ (a = a ∨ a = a + 1) := ⟨rfl, Or.inl rfl⟩
        have c3 : a = a ∧ (b = b ∨ b = b + 1) := ⟨rfl, Or.inl rfl⟩
        rw [if_pos c1, if_pos c3]
        by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb] <;> ring
      · rw [if_neg heq]
        have hne : ¬ (a = c ∧ b = d) := fun ⟨h1, h2⟩ => heq (Subtype.ext (Prod.ext h1 h2))
        by_cases hadj : Adj (a, b) (c, d)
        · rw [if_pos hadj]
          have hpar : (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ (c + d) = -1 := by
            rw [← pow_add]
            have hodd : Odd (a + b + (c + d)) := by
              rw [Nat.odd_iff]
              rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> dsimp at h1 h2 <;> omega
            exact Odd.neg_one_pow hodd
          rw [hpar]
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · dsimp at h1 h2; subst h1; subst h2
            have n1 : ¬ (b + 1 = b ∧ (a = a ∨ a = a + 1)) := by omega
            have n2 : ¬ (0 < a ∧ b + 1 = b ∧ (a = a ∨ a = a + 1)) := by omega
            have p3 : a = a ∧ (b + 1 = b ∨ b + 1 = b + 1) := ⟨rfl, Or.inr rfl⟩
            have n4 : ¬ (0 < b ∧ a = a ∧ (b + 1 = b ∨ b = b + 1 + 1)) := by omega
            rw [if_neg n1, if_neg n2, if_pos p3, if_neg n4]; push_cast; ring
          · dsimp at h1 h2; subst h1; subst h2
            have n1 : ¬ (d = d + 1 ∧ (a = a ∨ a = a + 1)) := by omega
            have n2 : ¬ (0 < a ∧ d = d + 1 ∧ (a = a ∨ a = a + 1)) := by omega
            have n3 : ¬ (a = a ∧ (d = d + 1 ∨ d = d + 1 + 1)) := by omega
            have p4 : 0 < d + 1 ∧ a = a ∧ (d = d + 1 ∨ d + 1 = d + 1) := ⟨by omega, rfl, Or.inr rfl⟩
            rw [if_neg n1, if_neg n2, if_neg n3, if_pos p4]; push_cast; ring
          · dsimp at h1 h2; subst h1; subst h2
            have p1 : b = b ∧ (a + 1 = a ∨ a + 1 = a + 1) := ⟨rfl, Or.inr rfl⟩
            have n2 : ¬ (0 < a ∧ b = b ∧ (a + 1 = a ∨ a = a + 1 + 1)) := by omega
            have n3 : ¬ (a + 1 = a ∧ (b = b ∨ b = b + 1)) := by omega
            have n4 : ¬ (0 < b ∧ a + 1 = a ∧ (b = b ∨ b = b + 1)) := by omega
            rw [if_pos p1, if_neg n2, if_neg n3, if_neg n4]; push_cast; ring
          · dsimp at h1 h2; subst h1; subst h2
            have n1 : ¬ (b = b ∧ (c = c + 1 ∨ c = c + 1 + 1)) := by omega
            have p2 : 0 < c + 1 ∧ b = b ∧ (c = c + 1 ∨ c + 1 = c + 1) := ⟨by omega, rfl, Or.inr rfl⟩
            have n3 : ¬ (c = c + 1 ∧ (b = b ∨ b = b + 1)) := by omega
            have n4 : ¬ (0 < b ∧ c = c + 1 ∧ (b = b ∨ b = b + 1)) := by omega
            rw [if_neg n1, if_pos p2, if_neg n3, if_neg n4]; push_cast; ring
        · rw [if_neg hadj]
          push_cast
          have h0 : ¬ (d = b ∧ (c = a ∨ c = a + 1)) := by
            rintro ⟨rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inr ⟨rfl, Or.inl rfl⟩)
          have h1 : ¬ (0 < a ∧ d = b ∧ (c = a ∨ a = c + 1)) := by
            rintro ⟨_, rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inr ⟨rfl, Or.inr rfl⟩)
          have h2 : ¬ (c = a ∧ (d = b ∨ d = b + 1)) := by
            rintro ⟨rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inl ⟨rfl, Or.inl rfl⟩)
          have h3 : ¬ (0 < b ∧ c = a ∧ (d = b ∨ b = d + 1)) := by
            rintro ⟨_, rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inl ⟨rfl, Or.inr rfl⟩)
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]; ring
    · -- (inl u₁, inr u₂) -> 0
      rw [hAentry]
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hinner u₁ u₂
    · -- (inr u₁, inl u₂) -> 0
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hconj : A (Sum.inr u₁) (Sum.inl u₂) = star (A (Sum.inl u₂) (Sum.inr u₁)) := by
        rw [hAentry, hAentry, star_mul, star_mul]
        have hs1 : star (sgn (Sum.inl u₂)) = sgn (Sum.inl u₂) := by simp [sgn]
        have hs2 : star (sgn (Sum.inr u₁)) = sgn (Sum.inr u₁) := by simp [sgn]
        rw [hs1, hs2, star_sum]
        have hsum : ∑ b : Black R, star (kWeight (we (Sum.inl u₂)).1.1 b.1.1 *
            star (kWeight (we (Sum.inr u₁)).1.1 b.1.1)) =
            ∑ b : Black R, kWeight (we (Sum.inr u₁)).1.1 b.1.1 *
            star (kWeight (we (Sum.inl u₂)).1.1 b.1.1) := by
          apply Finset.sum_congr rfl; intro b _
          rw [star_mul, star_star]
        rw [hsum]; ring
      rw [hconj, hAentry, hinner u₂ u₁, star_zero]
    · -- (inr u₁, inr u₂) -> L₁ G
      rw [hAentry]
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.map_apply, L₁, Matrix.of_apply]
      rcases u₁ with ⟨⟨a, b⟩, hu1⟩
      rcases u₂ with ⟨⟨c, d⟩, hu2⟩
      rw [kWeight_inner]
      dsimp only [we, whiteEquiv, Equiv.coe_fn_mk, sgn, Sum.elim_inr]
      have hm1 : (2 * a + 1 + 1, 2 * b + 1) ∈ R ↔ (a + 1, b) ∈ G := by
        rw [hRG]
        have h1 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
        have h2 : (2 * b + 1) / 2 = b := by omega
        rw [h1, h2]
      have hm3 : (2 * a + 1, 2 * b + 1 + 1) ∈ R ↔ (a, b + 1) ∈ G := by
        rw [hRG]
        have h1 : (2 * a + 1) / 2 = a := by omega
        have h2 : (2 * b + 1 + 1) / 2 = b + 1 := by omega
        rw [h1, h2]
      have hm2 : 0 < 2 * a + 1 ∧ (2 * a + 1 - 1, 2 * b + 1) ∈ R := by
        refine ⟨by omega, ?_⟩
        rw [hRG]
        have h1 : (2 * a + 1 - 1) / 2 = a := by omega
        have h2 : (2 * b + 1) / 2 = b := by omega
        rw [h1, h2]; exact hu1
      have hm4 : 0 < 2 * b + 1 ∧ (2 * a + 1, 2 * b + 1 - 1) ∈ R := by
        refine ⟨by omega, ?_⟩
        rw [hRG]
        have h1 : (2 * a + 1) / 2 = a := by omega
        have h2 : (2 * b + 1 - 1) / 2 = b := by omega
        rw [h1, h2]; exact hu1
      simp only [hm1, hm2, hm3, hm4, and_self, ↓reduceIte]
      have kw2 : kWeight (2 * a + 1, 2 * b + 1) (2 * a + 1 - 1, 2 * b + 1) = 1 :=
        kWeight_horiz ⟨rfl, Or.inr (by omega)⟩
      have kw4 : kWeight (2 * a + 1, 2 * b + 1) (2 * a + 1, 2 * b + 1 - 1) = Complex.I :=
        kWeight_vert ⟨rfl, Or.inr (by omega)⟩
      rw [kw2, kw4, one_mul]
      have t1 : (if (a + 1, b) ∈ G then kWeight (2 * a + 1, 2 * b + 1) (2 * a + 1 + 1, 2 * b + 1) *
          star (kWeight (2 * c + 1, 2 * d + 1) (2 * a + 1 + 1, 2 * b + 1)) else 0) =
          if (a + 1, b) ∈ G ∧ d = b ∧ (c = a ∨ c = a + 1) then 1 else 0 := by
        by_cases hc : (a + 1, b) ∈ G ∧ d = b ∧ (c = a ∨ c = a + 1)
        · rw [if_pos hc.1, if_pos hc,
              kWeight_horiz (c := (2 * a + 1, 2 * b + 1)) (d := (2 * a + 1 + 1, 2 * b + 1)) ⟨rfl, Or.inl rfl⟩,
              kWeight_horiz (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1 + 1, 2 * b + 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc]
          by_cases hm : (a + 1, b) ∈ G
          · rw [if_pos hm, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1 + 1, 2 * b + 1)) (by
              have : ¬ (d = b ∧ (c = a ∨ c = a + 1)) := fun h => hc ⟨hm, h⟩
              unfold Adj; dsimp; omega)]; simp
          · rw [if_neg hm]
      have t2 : star (kWeight (2 * c + 1, 2 * d + 1) (2 * a + 1 - 1, 2 * b + 1)) =
          if d = b ∧ (c = a ∨ a = c + 1) then 1 else 0 := by
        by_cases hc : d = b ∧ (c = a ∨ a = c + 1)
        · rw [if_pos hc, kWeight_horiz (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1 - 1, 2 * b + 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1 - 1, 2 * b + 1)) (by unfold Adj; dsimp; omega)]; simp
      have t3 : (if (a, b + 1) ∈ G then kWeight (2 * a + 1, 2 * b + 1) (2 * a + 1, 2 * b + 1 + 1) *
          star (kWeight (2 * c + 1, 2 * d + 1) (2 * a + 1, 2 * b + 1 + 1)) else 0) =
          if (a, b + 1) ∈ G ∧ c = a ∧ (d = b ∨ d = b + 1) then 1 else 0 := by
        by_cases hc : (a, b + 1) ∈ G ∧ c = a ∧ (d = b ∨ d = b + 1)
        · rw [if_pos hc.1, if_pos hc,
              kWeight_vert (c := (2 * a + 1, 2 * b + 1)) (d := (2 * a + 1, 2 * b + 1 + 1)) ⟨rfl, Or.inl rfl⟩,
              kWeight_vert (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1, 2 * b + 1 + 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc]
          by_cases hm : (a, b + 1) ∈ G
          · rw [if_pos hm, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1, 2 * b + 1 + 1)) (by
              have : ¬ (c = a ∧ (d = b ∨ d = b + 1)) := fun h => hc ⟨hm, h⟩
              unfold Adj; dsimp; omega)]; simp
          · rw [if_neg hm]
      have t4 : Complex.I * star (kWeight (2 * c + 1, 2 * d + 1) (2 * a + 1, 2 * b + 1 - 1)) =
          if c = a ∧ (d = b ∨ b = d + 1) then 1 else 0 := by
        by_cases hc : c = a ∧ (d = b ∨ b = d + 1)
        · rw [if_pos hc, kWeight_vert (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1, 2 * b + 1 - 1)) (by dsimp; omega)]; simp
        · rw [if_neg hc, kWeight_zero (c := (2 * c + 1, 2 * d + 1)) (d := (2 * a + 1, 2 * b + 1 - 1)) (by unfold Adj; dsimp; omega)]; simp
      rw [t1, t2, t3, t4]
      by_cases heq : (⟨(a, b), hu1⟩ : G) = ⟨(c, d), hu2⟩
      · have hac : a = c := congr_arg (fun u : G => u.1.1) heq
        have hbd : b = d := congr_arg (fun u : G => u.1.2) heq
        subst hac; subst hbd
        rw [if_pos rfl]
        have hs : (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ (a + b) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        rw [hs, one_mul]
        have c2 : b = b ∧ (a = a ∨ a = a + 1) := ⟨rfl, Or.inl rfl⟩
        have c4 : a = a ∧ (b = b ∨ b = b + 1) := ⟨rfl, Or.inl rfl⟩
        rw [if_pos c2, if_pos c4]
        by_cases h1 : (a + 1, b) ∈ G <;> by_cases h2 : (a, b + 1) ∈ G <;> simp [h1, h2] <;> ring
      · rw [if_neg heq]
        have hne : ¬ (a = c ∧ b = d) := fun ⟨h1, h2⟩ => heq (Subtype.ext (Prod.ext h1 h2))
        by_cases hadj : Adj (a, b) (c, d)
        · rw [if_pos hadj]
          have hpar : (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ (c + d) = -1 := by
            rw [← pow_add]
            have hodd : Odd (a + b + (c + d)) := by
              rw [Nat.odd_iff]
              rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> dsimp at h1 h2 <;> omega
            exact Odd.neg_one_pow hodd
          rw [hpar]
          rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
          · dsimp at h1 h2; subst h1; subst h2
            have n1 : ¬ ((a + 1, b) ∈ G ∧ b + 1 = b ∧ (a = a ∨ a = a + 1)) := by omega
            have n2 : ¬ (b + 1 = b ∧ (a = a ∨ a = a + 1)) := by omega
            have p3 : (a, b + 1) ∈ G ∧ a = a ∧ (b + 1 = b ∨ b + 1 = b + 1) := ⟨hu2, rfl, Or.inr rfl⟩
            have n4 : ¬ (a = a ∧ (b + 1 = b ∨ b = b + 1 + 1)) := by omega
            rw [if_neg n1, if_neg n2, if_pos p3, if_neg n4]; push_cast; ring
          · dsimp at h1 h2; subst h1; subst h2
            have n1 : ¬ ((a + 1, d + 1) ∈ G ∧ d = d + 1 ∧ (a = a ∨ a = a + 1)) := by omega
            have n2 : ¬ (d = d + 1 ∧ (a = a ∨ a = a + 1)) := by omega
            have n3 : ¬ ((a, d + 1 + 1) ∈ G ∧ a = a ∧ (d = d + 1 ∨ d = d + 1 + 1)) := by omega
            have p4 : a = a ∧ (d = d + 1 ∨ d + 1 = d + 1) := ⟨rfl, Or.inr rfl⟩
            rw [if_neg n1, if_neg n2, if_neg n3, if_pos p4]; push_cast; ring
          · dsimp at h1 h2; subst h1; subst h2
            have p1 : (a + 1, b) ∈ G ∧ b = b ∧ (a + 1 = a ∨ a + 1 = a + 1) := ⟨hu2, rfl, Or.inr rfl⟩
            have n2 : ¬ (b = b ∧ (a + 1 = a ∨ a = a + 1 + 1)) := by omega
            have n3 : ¬ ((a, b + 1) ∈ G ∧ a + 1 = a ∧ (b = b ∨ b = b + 1)) := by omega
            have n4 : ¬ (a + 1 = a ∧ (b = b ∨ b = b + 1)) := by omega
            rw [if_pos p1, if_neg n2, if_neg n3, if_neg n4]; push_cast; ring
          · dsimp at h1 h2; subst h1; subst h2
            have n1 : ¬ ((c + 1 + 1, b) ∈ G ∧ b = b ∧ (c = c + 1 ∨ c = c + 1 + 1)) := by omega
            have p2 : b = b ∧ (c = c + 1 ∨ c + 1 = c + 1) := ⟨rfl, Or.inr rfl⟩
            have n3 : ¬ ((c + 1, b + 1) ∈ G ∧ c = c + 1 ∧ (b = b ∨ b = b + 1)) := by omega
            have n4 : ¬ (c = c + 1 ∧ (b = b ∨ b = b + 1)) := by omega
            rw [if_neg n1, if_pos p2, if_neg n3, if_neg n4]; push_cast; ring
        · rw [if_neg hadj]
          push_cast
          have h0 : ¬ ((a + 1, b) ∈ G ∧ d = b ∧ (c = a ∨ c = a + 1)) := by
            rintro ⟨_, rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inr ⟨rfl, Or.inl rfl⟩)
          have h1 : ¬ (d = b ∧ (c = a ∨ a = c + 1)) := by
            rintro ⟨rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inr ⟨rfl, Or.inr rfl⟩)
          have h2 : ¬ ((a, b + 1) ∈ G ∧ c = a ∧ (d = b ∨ d = b + 1)) := by
            rintro ⟨_, rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inl ⟨rfl, Or.inl rfl⟩)
          have h3 : ¬ (c = a ∧ (d = b ∨ b = d + 1)) := by
            rintro ⟨rfl, rfl | rfl⟩; exact hne ⟨rfl, rfl⟩; exact hadj (Or.inl ⟨rfl, Or.inr rfl⟩)
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]; ring
  rw [← hAdet, hAeq, Matrix.det_fromBlocks_zero₁₂]
  have hmap0 : ((L₀ G).map Complex.ofReal).det = ((L₀ G).det : ℂ) := by
    simpa [Complex.coe_algebraMap] using (RingHom.map_det (algebraMap ℝ ℂ) (L₀ G)).symm
  have hmap1 : ((L₁ G).map Complex.ofReal).det = ((L₁ G).det : ℂ) := by
    simpa [Complex.coe_algebraMap] using (RingHom.map_det (algebraMap ℝ ℂ) (L₁ G)).symm
  rw [hmap0, hmap1]
  push_cast
  rfl

end Factor

section Schur

open Matrix

lemma dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (x₁ x₂ : α → ℝ) (y₁ y₂ : β → ℝ) :
    dotProduct (Sum.elim x₁ y₁) (Sum.elim x₂ y₂) = dotProduct x₁ x₂ + dotProduct y₁ y₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma isHermitian_real_iff {ι : Type*} (M : Matrix ι ι ℝ) :
    M.IsHermitian ↔ Mᵀ = M := by
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

lemma posSemidef_of_quad {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hsym : M.IsHermitian) (hquad : ∀ x : ι → ℝ, 0 ≤ dotProduct x (M.mulVec x)) :
    M.PosSemidef := by
  refine ⟨hsym, fun x => ?_⟩
  have h := hquad x
  have heq : x.sum (fun i xi => x.sum (fun j xj => star xi * M i j * xj)) =
      dotProduct x (M.mulVec x) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    congr 1; ext i
    rw [Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
    congr 1; ext j; ring
  linarith

lemma posDef_of_quad {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hsym : M.IsHermitian)
    (hquad : ∀ x : ι → ℝ, 0 ≤ dotProduct x (M.mulVec x))
    (hzero : ∀ x : ι → ℝ, dotProduct x (M.mulVec x) = 0 → x = 0) :
    M.PosDef := by
  refine ⟨hsym, fun x hx => ?_⟩
  have hne : (x : ι → ℝ) ≠ 0 := fun h => hx (Finsupp.ext (congr_fun h))
  have hge := hquad x
  have hpos : 0 < dotProduct x (M.mulVec x) := lt_of_le_of_ne hge (fun h => hne (hzero x h.symm))
  have heq : x.sum (fun i xi => x.sum (fun j xj => star xi * M i j * xj)) =
      dotProduct x (M.mulVec x) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    congr 1; ext i
    rw [Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
    congr 1; ext j; ring
  linarith

lemma posDef_quad_pos {ι : Type*} [Fintype ι]
    {X : Matrix ι ι ℝ} (hX : X.PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x (X.mulVec x) := by
  have hne : Finsupp.equivFunOnFinite.symm x ≠ 0 := by
    intro h; apply hx; ext i
    have := congr_arg (fun f : ι →₀ ℝ => f i) h
    have happ : (Finsupp.equivFunOnFinite.symm x) i = x i :=
      congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply x) i
    simpa [happ] using this
  have h := hX.2 hne
  have happ : ∀ i, (Finsupp.equivFunOnFinite.symm x) i = x i :=
    fun i => congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply x) i
  have heq : (Finsupp.equivFunOnFinite.symm x).sum
      (fun i xi => (Finsupp.equivFunOnFinite.symm x).sum (fun j xj => star xi * X i j * xj)) =
      dotProduct x (X.mulVec x) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    congr 1; ext i
    rw [Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
    congr 1; ext j
    rw [happ i, happ j]; ring
  linarith

lemma posDef_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')

lemma posDef_inv_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (A⁻¹)ᵀ = A⁻¹ := by
  have hT : Aᵀ = A := (isHermitian_real_iff A).mp hA.1
  rw [Matrix.transpose_nonsing_inv, hT]

lemma laplacian_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (adj : ι → ι → Prop) [DecidableRel adj]
    (hadj_symm : ∀ i j, adj i j → adj j i)
    (hadj_irrefl : ∀ i, ¬ adj i i)
    (w : ι → ℝ) (L : Matrix ι ι ℝ)
    (hdiag : ∀ i, L i i = (∑ j : ι, if adj i j then (1 : ℝ) else 0) + w i)
    (hoff : ∀ i j, i ≠ j → L i j = if adj i j then -1 else 0)
    (x : ι → ℝ) :
    dotProduct x (L.mulVec x) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, (if adj i j then (x i - x j) ^ 2 else 0) +
      ∑ i : ι, w i * (x i) ^ 2 := by
  have hL : dotProduct x (L.mulVec x) =
      ∑ i : ι, (L i i * (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * L i j * x j) := by
    simp only [dotProduct, Matrix.mulVec]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro j _; ring
  rw [hL]
  have h1 : ∀ i, L i i * (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * L i j * x j =
      w i * (x i) ^ 2 + ∑ j : ι, (if adj i j then (x i) ^ 2 - x i * x j else 0) := by
    intro i
    rw [hdiag i, add_mul, Finset.sum_mul]
    rw [add_comm ((∑ j : ι, (if adj i j then (1 : ℝ) else 0) * x i ^ 2)) (w i * x i ^ 2), add_assoc]
    congr 1
    have hdiag0 : (if adj i i then (x i) ^ 2 - x i * x i else (0 : ℝ)) = 0 := by
      simp [hadj_irrefl i]
    have hdiag1 : (if adj i i then (1 : ℝ) else 0) * x i ^ 2 = 0 := by
      simp [hadj_irrefl i]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag0, zero_add]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag1, zero_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [hoff i j hne]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  have hsym : ∑ i : ι, ∑ j : ι, (if adj i j then (x i) ^ 2 - x i * x j else (0 : ℝ)) =
      ∑ i : ι, ∑ j : ι, (if adj i j then (x j) ^ 2 - x j * x i else (0 : ℝ)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h : adj j i
    · simp [h, hadj_symm j i h]
    · have h' : ¬ adj i j := fun hij => h (hadj_symm i j hij)
      simp [h, h']
  have h2 : (∑ i : ι, ∑ j : ι, (if adj i j then (x i - x j) ^ 2 else (0 : ℝ))) =
      2 * ∑ i : ι, ∑ j : ι, (if adj i j then (x i) ^ 2 - x i * x j else (0 : ℝ)) := by
    calc ∑ i : ι, ∑ j : ι, (if adj i j then (x i - x j) ^ 2 else (0 : ℝ))
        = ∑ i : ι, ∑ j : ι, ((if adj i j then (x i) ^ 2 - x i * x j else (0 : ℝ)) +
            (if adj i j then (x j) ^ 2 - x j * x i else (0 : ℝ))) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            split_ifs <;> ring
      _ = (∑ i : ι, ∑ j : ι, (if adj i j then (x i) ^ 2 - x i * x j else (0 : ℝ))) +
          (∑ i : ι, ∑ j : ι, (if adj i j then (x j) ^ 2 - x j * x i else (0 : ℝ))) := by
            simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ i : ι, ∑ j : ι, (if adj i j then (x i) ^ 2 - x i * x j else (0 : ℝ)) := by
            rw [← hsym]; ring
  linarith

lemma schur_det {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).det = D.det * (A - B * D⁻¹ * Bᵀ).det := by
  let : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD.det_pos.ne')
  have hinv : ⅟D = D⁻¹ := by
    calc ⅟D = ⅟D * 1 := (Matrix.mul_one _).symm
      _ = ⅟D * (D * D⁻¹) := by rw [posDef_mul_inv hD]
      _ = (⅟D * D) * D⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = D⁻¹ := by rw [invOf_mul_self, Matrix.one_mul]
  rw [Matrix.det_fromBlocks₂₂ A B Bᵀ D, hinv]

lemma schur_quad {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (D : Matrix β β ℝ) (hD : D.PosDef) (x : α → ℝ) :
    let y : β → ℝ := - D⁻¹.mulVec (Bᵀ.mulVec x)
    dotProduct (Sum.elim x y) ((Matrix.fromBlocks A B Bᵀ D).mulVec (Sum.elim x y)) =
      dotProduct x ((A - B * D⁻¹ * Bᵀ).mulVec x) := by
  intro y
  have hDy : Bᵀ.mulVec x + D.mulVec y = 0 := by
    simp only [y, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, posDef_mul_inv hD,
      Matrix.one_mul, add_neg_cancel]
  have hAx : A.mulVec x + B.mulVec y = (A - B * D⁻¹ * Bᵀ).mulVec x := by
    simp only [y, Matrix.mulVec_neg, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hAx, hDy, dotProduct_sumElim]
  simp

lemma schur_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hM : (Matrix.fromBlocks A B Bᵀ D).PosSemidef) (hD : D.PosDef) :
    (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  have hAT : Aᵀ = A := by
    have hMT := (isHermitian_real_iff _).mp hM.1
    ext i j
    have := congr_fun (congr_fun hMT (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.fromBlocks] using this
  apply posSemidef_of_quad
  · rw [isHermitian_real_iff, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, posDef_inv_symm hD, hAT, Matrix.mul_assoc]
  · intro x
    rw [← schur_quad A B D hD x]
    exact posSemidef_quad_nonneg hM _

lemma schur_posDef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hM : (Matrix.fromBlocks A B Bᵀ D).PosDef) (hD : D.PosDef) :
    (A - B * D⁻¹ * Bᵀ).PosDef := by
  have hAT : Aᵀ = A := by
    have hMT := (isHermitian_real_iff _).mp hM.1
    ext i j
    have := congr_fun (congr_fun hMT (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.fromBlocks] using this
  apply posDef_of_quad
  · rw [isHermitian_real_iff, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, posDef_inv_symm hD, hAT, Matrix.mul_assoc]
  · intro x
    rw [← schur_quad A B D hD x]
    exact posSemidef_quad_nonneg hM.posSemidef _
  · intro x hx
    by_contra hne
    have hne' : Sum.elim x (- D⁻¹.mulVec (Bᵀ.mulVec x)) ≠ 0 := by
      intro h0; apply hne; ext i
      exact congr_fun h0 (Sum.inl i)
    have hpos := posDef_quad_pos hM hne'
    rw [schur_quad A B D hD x] at hpos
    linarith

lemma conj_inv_posSemidef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (E : Matrix α β ℝ) {H : Matrix β β ℝ} (hH : H.PosDef) :
    (E * H⁻¹ * Eᵀ).PosSemidef := by
  apply posSemidef_of_quad
  · rw [isHermitian_real_iff, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, posDef_inv_symm hH, Matrix.mul_assoc]
  · intro x
    let v : β → ℝ := Eᵀ.mulVec x
    let u : β → ℝ := H⁻¹.mulVec v
    have hHu : H.mulVec u = v := by
      simp [u, Matrix.mulVec_mulVec, posDef_mul_inv hH]
    have heq : dotProduct x ((E * H⁻¹ * Eᵀ).mulVec x) = dotProduct u (H.mulVec u) := by
      have h1 : (E * H⁻¹ * Eᵀ).mulVec x = E.mulVec u := by
        simp only [u, v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hHu, Matrix.dotProduct_mulVec]
      have h2 : x ᵥ* E = v := by
        ext j; simp [v, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [h2, dotProduct_comm]
    rw [heq]
    exact posSemidef_quad_nonneg hH.posSemidef u

lemma posSemidef_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α α ℝ} (hM : M.PosSemidef) (e : β ≃ α) :
    (M.submatrix e e).PosSemidef := by
  apply posSemidef_of_quad
  · rw [isHermitian_real_iff]
    ext i j
    have hMT := (isHermitian_real_iff M).mp hM.1
    have := congr_fun (congr_fun hMT (e i)) (e j)
    simpa using this
  · intro x
    have heq : dotProduct x ((M.submatrix e e).mulVec x) =
        dotProduct (x ∘ e.symm) (M.mulVec (x ∘ e.symm)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro i _
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro j _
      simp
    rw [heq]
    exact posSemidef_quad_nonneg hM _

lemma posDef_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α α ℝ} (hM : M.PosDef) (e : β ≃ α) :
    (M.submatrix e e).PosDef := by
  apply posDef_of_quad
  · rw [isHermitian_real_iff]
    ext i j
    have hMT := (isHermitian_real_iff M).mp hM.1
    have := congr_fun (congr_fun hMT (e i)) (e j)
    simpa using this
  · intro x
    exact posSemidef_quad_nonneg (posSemidef_submatrix_equiv hM.posSemidef e) x
  · intro x hx
    have heq : dotProduct x ((M.submatrix e e).mulVec x) =
        dotProduct (x ∘ e.symm) (M.mulVec (x ∘ e.symm)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro i _
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      congr 1
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro j _
      simp
    rw [heq] at hx
    by_contra hne
    have hne' : x ∘ e.symm ≠ 0 := by
      intro h0; apply hne; ext i
      have := congr_fun h0 (e i)
      simpa using this
    linarith [posDef_quad_pos hM hne']

-- Fast block-diagonal Schur complement helper
def blockRow {α β γ : Type*} (B₁ : Matrix α β ℝ) (B₂ : Matrix α γ ℝ) :
    Matrix α (β ⊕ γ) ℝ :=
  Matrix.of fun i j => Sum.elim (B₁ i) (B₂ i) j

lemma blockRow_mul_diag_mul_transpose {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E₁ : Matrix α β ℝ) (E₂ : Matrix α γ ℝ)
    (K₁ : Matrix β β ℝ) (K₂ : Matrix γ γ ℝ) :
    blockRow (-E₁) (-E₂) * Matrix.fromBlocks K₁ 0 0 K₂ * (blockRow (-E₁) (-E₂))ᵀ =
      E₁ * K₁ * E₁ᵀ + E₂ * K₂ * E₂ᵀ := by
  have h1 : blockRow (-E₁) (-E₂) * Matrix.fromBlocks K₁ 0 0 K₂ =
      blockRow ((-E₁) * K₁) ((-E₂) * K₂) := by
    ext i (j | j) <;>
      simp [blockRow, Matrix.mul_apply, Fintype.sum_sum_type]
  rw [h1]
  ext i j
  simp only [blockRow, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply,
    Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.neg_apply,
    neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]

lemma blockDiag_posDef {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {H₁ : Matrix β β ℝ} {H₂ : Matrix γ γ ℝ} (h1 : H₁.PosDef) (h2 : H₂.PosDef) :
    (Matrix.fromBlocks H₁ 0 0 H₂).PosDef := by
  have hsym : (Matrix.fromBlocks H₁ 0 0 H₂).IsHermitian := by
    rw [isHermitian_real_iff, Matrix.fromBlocks_transpose]
    simp [(isHermitian_real_iff _).mp h1.1, (isHermitian_real_iff _).mp h2.1]
  apply posDef_of_quad hsym
  · intro z
    let x := z ∘ Sum.inl; let y := z ∘ Sum.inr
    have hz : z = Sum.elim x y := by ext (i | j) <;> rfl
    rw [hz, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    rw [dotProduct_sumElim]
    exact add_nonneg (posSemidef_quad_nonneg h1.posSemidef x) (posSemidef_quad_nonneg h2.posSemidef y)
  · intro z hz0
    let x := z ∘ Sum.inl; let y := z ∘ Sum.inr
    have hz : z = Sum.elim x y := by ext (i | j) <;> rfl
    rw [hz, Matrix.fromBlocks_mulVec] at hz0
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add] at hz0
    rw [dotProduct_sumElim] at hz0
    have hx0 : x = 0 := by
      by_contra hx
      linarith [posDef_quad_pos h1 hx, posSemidef_quad_nonneg h2.posSemidef y]
    have hy0 : y = 0 := by
      by_contra hy
      linarith [posDef_quad_pos h2 hy, posSemidef_quad_nonneg h1.posSemidef x]
    rw [hz, hx0, hy0]; ext (i | j) <;> rfl

lemma blockDiag_inv {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {H₁ : Matrix β β ℝ} {H₂ : Matrix γ γ ℝ} (h1 : H₁.PosDef) (h2 : H₂.PosDef) :
    (Matrix.fromBlocks H₁ 0 0 H₂)⁻¹ = Matrix.fromBlocks H₁⁻¹ 0 0 H₂⁻¹ := by
  have hD := blockDiag_posDef h1 h2
  have hmul : Matrix.fromBlocks H₁ 0 0 H₂ * Matrix.fromBlocks H₁⁻¹ 0 0 H₂⁻¹ = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [posDef_mul_inv h1, posDef_mul_inv h2, Matrix.fromBlocks_one]
  calc (Matrix.fromBlocks H₁ 0 0 H₂)⁻¹
      = (Matrix.fromBlocks H₁ 0 0 H₂)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (Matrix.fromBlocks H₁ 0 0 H₂)⁻¹ *
          (Matrix.fromBlocks H₁ 0 0 H₂ * Matrix.fromBlocks H₁⁻¹ 0 0 H₂⁻¹) := by rw [hmul]
    _ = ((Matrix.fromBlocks H₁ 0 0 H₂)⁻¹ * Matrix.fromBlocks H₁ 0 0 H₂) *
          Matrix.fromBlocks H₁⁻¹ 0 0 H₂⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.fromBlocks H₁⁻¹ 0 0 H₂⁻¹ := by rw [posDef_inv_mul hD, Matrix.one_mul]

lemma schur_blockDiag2 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Matrix α α ℝ) (E₁ : Matrix α β ℝ) (E₂ : Matrix α γ ℝ)
    (H₁ : Matrix β β ℝ) (H₂ : Matrix γ γ ℝ) (h1 : H₁.PosDef) (h2 : H₂.PosDef) :
    (Matrix.fromBlocks A (blockRow (-E₁) (-E₂)) (blockRow (-E₁) (-E₂))ᵀ
      (Matrix.fromBlocks H₁ 0 0 H₂)).det =
      H₁.det * H₂.det * (A - (E₁ * H₁⁻¹ * E₁ᵀ + E₂ * H₂⁻¹ * E₂ᵀ)).det := by
  have hD := blockDiag_posDef h1 h2
  rw [schur_det A (blockRow (-E₁) (-E₂)) (Matrix.fromBlocks H₁ 0 0 H₂) hD,
      Matrix.det_fromBlocks_zero₁₂, blockDiag_inv h1 h2, blockRow_mul_diag_mul_transpose]

lemma schur_blockDiag2_posDef {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : Matrix α α ℝ} {E₁ : Matrix α β ℝ} {E₂ : Matrix α γ ℝ}
    {H₁ : Matrix β β ℝ} {H₂ : Matrix γ γ ℝ}
    (hM : (Matrix.fromBlocks A (blockRow (-E₁) (-E₂)) (blockRow (-E₁) (-E₂))ᵀ
      (Matrix.fromBlocks H₁ 0 0 H₂)).PosDef)
    (h1 : H₁.PosDef) (h2 : H₂.PosDef) :
    (A - (E₁ * H₁⁻¹ * E₁ᵀ + E₂ * H₂⁻¹ * E₂ᵀ)).PosDef := by
  have hD := blockDiag_posDef h1 h2
  have hs := schur_posDef hM hD
  rwa [blockDiag_inv h1 h2, blockRow_mul_diag_mul_transpose] at hs

def G_I (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (3 * n) ×ˢ Finset.range n

def G_L (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (2 * n) ×ˢ Finset.range n ∪
    Finset.range n ×ˢ Finset.Ico n (2 * n)

lemma adj_symm' {c d : ℕ × ℕ} (h : Adj c d) : Adj d c := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

lemma adj_irrefl' (c : ℕ × ℕ) : ¬ Adj c c := by
  rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> omega

lemma deg_finset_grid (G : Finset (ℕ × ℕ))
    (hdown : ∀ x y, (x, y) ∈ G → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G)
    (u : G) :
    (∑ v : G, if Adj u.1 v.1 then (1 : ℝ) else 0) =
      (if 0 < u.1.1 then 1 else 0) + (if (u.1.1 + 1, u.1.2) ∈ G then 1 else 0) +
      (if 0 < u.1.2 then 1 else 0) + (if (u.1.1, u.1.2 + 1) ∈ G then 1 else 0) := by
  rcases u with ⟨⟨x, y⟩, hu⟩
  have h1 : ∀ v : G, (if Adj (x, y) v.1 then (1 : ℝ) else 0) =
      (if 0 < x ∧ v.1 = (x - 1, y) then 1 else 0) +
      (if v.1 = (x + 1, y) then 1 else 0) +
      (if 0 < y ∧ v.1 = (x, y - 1) then 1 else 0) +
      (if v.1 = (x, y + 1) then 1 else 0) := by
    intro v
    by_cases ha : Adj (x, y) v.1
    · rw [if_pos ha]
      rcases ha with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · have hv : v.1 = (x, y + 1) := Prod.ext h1.symm h2.symm
        have n1 : ¬ (0 < x ∧ v.1 = (x - 1, y)) := by rw [hv]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n2 : v.1 ≠ (x + 1, y) := by rw [hv]; intro h; have := congr_arg Prod.fst h; omega
        have n3 : ¬ (0 < y ∧ v.1 = (x, y - 1)) := by rw [hv]; rintro ⟨_, h⟩; have := congr_arg Prod.snd h; omega
        rw [if_neg n1, if_neg n2, if_neg n3, if_pos hv]; ring
      · have hy : 0 < y := by omega
        have hv : v.1 = (x, y - 1) := Prod.ext h1.symm (by omega)
        have n1 : ¬ (0 < x ∧ v.1 = (x - 1, y)) := by rw [hv]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n2 : v.1 ≠ (x + 1, y) := by rw [hv]; intro h; have := congr_arg Prod.fst h; omega
        have n4 : v.1 ≠ (x, y + 1) := by rw [hv]; intro h; have := congr_arg Prod.snd h; omega
        rw [if_neg n1, if_neg n2, if_pos ⟨hy, hv⟩, if_neg n4]; ring
      · have hv : v.1 = (x + 1, y) := Prod.ext h2.symm h1.symm
        have n1 : ¬ (0 < x ∧ v.1 = (x - 1, y)) := by rw [hv]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n3 : ¬ (0 < y ∧ v.1 = (x, y - 1)) := by rw [hv]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n4 : v.1 ≠ (x, y + 1) := by rw [hv]; intro h; have := congr_arg Prod.fst h; omega
        rw [if_neg n1, if_pos hv, if_neg n3, if_neg n4]; ring
      · have hx : 0 < x := by omega
        have hv : v.1 = (x - 1, y) := Prod.ext (by omega) h1.symm
        have n2 : v.1 ≠ (x + 1, y) := by rw [hv]; intro h; have := congr_arg Prod.fst h; omega
        have n3 : ¬ (0 < y ∧ v.1 = (x, y - 1)) := by rw [hv]; rintro ⟨_, h⟩; have := congr_arg Prod.fst h; omega
        have n4 : v.1 ≠ (x, y + 1) := by rw [hv]; intro h; have := congr_arg Prod.fst h; omega
        rw [if_pos ⟨hx, hv⟩, if_neg n2, if_neg n3, if_neg n4]; ring
    · have n1 : ¬ (0 < x ∧ v.1 = (x - 1, y)) := by
        rintro ⟨hx, hv⟩; apply ha; rw [hv]; exact Or.inr ⟨rfl, Or.inr (by omega)⟩
      have n2 : v.1 ≠ (x + 1, y) := by
        intro hv; apply ha; rw [hv]; exact Or.inr ⟨rfl, Or.inl rfl⟩
      have n3 : ¬ (0 < y ∧ v.1 = (x, y - 1)) := by
        rintro ⟨hy, hv⟩; apply ha; rw [hv]; exact Or.inl ⟨rfl, Or.inr (by omega)⟩
      have n4 : v.1 ≠ (x, y + 1) := by
        intro hv; apply ha; rw [hv]; exact Or.inl ⟨rfl, Or.inl rfl⟩
      rw [if_neg ha, if_neg n1, if_neg n2, if_neg n3, if_neg n4]; ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hsingle : ∀ p : ℕ × ℕ, (∑ v : G, if v.1 = p then (1 : ℝ) else 0) = if p ∈ G then 1 else 0 := by
    intro p
    by_cases hp : p ∈ G
    · simp only [hp, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp⟩ : G))]
      have h0 : ∑ v ∈ Finset.univ.erase (⟨p, hp⟩ : G), (if v.1 = p then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        have : v.1 ≠ p := fun h => (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        simp [this]
      rw [h0, add_zero]; simp
    · simp only [hp, ↓reduceIte]
      apply Finset.sum_eq_zero; intro v _
      have : v.1 ≠ p := fun h => hp (h ▸ v.2)
      simp [this]
  have hL : (∑ v : G, if 0 < x ∧ v.1 = (x - 1, y) then (1 : ℝ) else 0) = if 0 < x then 1 else 0 := by
    by_cases hx : 0 < x
    · simp only [hx, true_and, ↓reduceIte, hsingle]
      simp [hdown x y hu (x - 1) (by omega) y le_rfl]
    · simp [hx]
  have hB : (∑ v : G, if 0 < y ∧ v.1 = (x, y - 1) then (1 : ℝ) else 0) = if 0 < y then 1 else 0 := by
    by_cases hy : 0 < y
    · simp only [hy, true_and, ↓reduceIte, hsingle]
      simp [hdown x y hu x le_rfl (y - 1) (by omega)]
    · simp [hy]
  rw [hL, hB, hsingle, hsingle]

lemma L₀_posDef (G : Finset (ℕ × ℕ)) (hne : G.Nonempty)
    (hdown : ∀ x y, (x, y) ∈ G → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G) :
    (L₀ G).PosDef := by
  let w : G → ℝ := fun u =>
    (if (u.1.1 + 1, u.1.2) ∈ G then 0 else 1) + (if (u.1.1, u.1.2 + 1) ∈ G then 0 else 1)
  have hw : ∀ u : G, 0 ≤ w u := fun u => by unfold w; split_ifs <;> norm_num
  have hdiag : ∀ u : G, L₀ G u u = (∑ v : G, if Adj u.1 v.1 then (1 : ℝ) else 0) + w u := by
    intro u
    rw [deg_finset_grid G hdown u]
    simp only [L₀, Matrix.of_apply, ↓reduceIte, w]
    split_ifs <;> ring
  have hoff : ∀ u v : G, u ≠ v → L₀ G u v = if Adj u.1 v.1 then -1 else 0 := by
    intro u v huv; simp [L₀, huv]
  have hsym : (L₀ G).IsHermitian := by
    rw [isHermitian_real_iff]
    ext u v
    simp only [Matrix.transpose_apply, L₀, Matrix.of_apply]
    by_cases h : v = u
    · subst h; simp
    · have h' : u ≠ v := Ne.symm h
      simp only [h, h', ↓reduceIte]
      by_cases ha : Adj v.1 u.1
      · simp [ha, adj_symm' ha]
      · have ha' : ¬ Adj u.1 v.1 := fun huv => ha (adj_symm' huv)
        simp [ha, ha']
  have hquad_eq : ∀ x : G → ℝ,
      dotProduct x ((L₀ G).mulVec x) =
        (1 / 2 : ℝ) * ∑ u : G, ∑ v : G, (if Adj u.1 v.1 then (x u - x v) ^ 2 else 0) +
        ∑ u : G, w u * (x u) ^ 2 := fun x =>
    laplacian_quad (fun u v : G => Adj u.1 v.1) (fun _ _ => adj_symm') (fun u => adj_irrefl' u.1)
      w (L₀ G) hdiag hoff x
  apply posDef_of_quad hsym
  · intro x; rw [hquad_eq x]
    have h1 : 0 ≤ ∑ u : G, ∑ v : G, (if Adj u.1 v.1 then (x u - x v) ^ 2 else (0 : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : 0 ≤ ∑ u : G, w u * (x u) ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (sq_nonneg _)
    linarith
  · intro x hx
    rw [hquad_eq x] at hx
    have h1 : 0 ≤ ∑ u : G, ∑ v : G, (if Adj u.1 v.1 then (x u - x v) ^ 2 else (0 : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : 0 ≤ ∑ u : G, w u * (x u) ^ 2 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (sq_nonneg _)
    have hsum1 : ∑ u : G, ∑ v : G, (if Adj u.1 v.1 then (x u - x v) ^ 2 else (0 : ℝ)) = 0 := by linarith
    have hsum2 : ∑ u : G, w u * (x u) ^ 2 = 0 := by linarith
    have hadj_eq : ∀ u v : G, Adj u.1 v.1 → x u = x v := by
      intro u v huv
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)).mp hsum1 u (Finset.mem_univ u)
      have h0' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by split_ifs <;> positivity)).mp
        h0 v (Finset.mem_univ v)
      simp only [huv, ↓reduceIte] at h0'
      linarith [sq_eq_zero_iff.mp h0']
    obtain ⟨p₀, hp₀, hp₀_max⟩ := G.exists_max_image Prod.fst hne
    have h00 : (0, 0) ∈ G := hdown p₀.1 p₀.2 hp₀ 0 (Nat.zero_le _) 0 (Nat.zero_le _)
    have hto00 : ∀ u : G, x u = x ⟨(0, 0), h00⟩ := by
      intro u
      rcases u with ⟨⟨a, b⟩, hab⟩
      have hx_walk : ∀ (a : ℕ) (b : ℕ) (h : (a, b) ∈ G),
          x ⟨(a, b), h⟩ = x ⟨(0, b), hdown a b h 0 (Nat.zero_le _) b le_rfl⟩ := by
        intro a
        induction a with
        | zero => intro _ _; rfl
        | succ a ih =>
          intro b h
          have h' : (a, b) ∈ G := hdown (a + 1) b h a (by omega) b le_rfl
          have hadj : Adj (a + 1, b) (a, b) := Or.inr ⟨rfl, Or.inr rfl⟩
          rw [hadj_eq ⟨(a + 1, b), h⟩ ⟨(a, b), h'⟩ hadj, ih b h']
      have hy_walk : ∀ (b : ℕ) (h : (0, b) ∈ G), x ⟨(0, b), h⟩ = x ⟨(0, 0), h00⟩ := by
        intro b
        induction b with
        | zero => intro _; rfl
        | succ b ih =>
          intro h
          have h' : (0, b) ∈ G := hdown 0 (b + 1) h 0 le_rfl b (by omega)
          have hadj : Adj (0, b + 1) (0, b) := Or.inl ⟨rfl, Or.inr rfl⟩
          rw [hadj_eq ⟨(0, b + 1), h⟩ ⟨(0, b), h'⟩ hadj, ih h']
      rw [hx_walk a b hab, hy_walk b _]
    have hp₀_not : (p₀.1 + 1, p₀.2) ∉ G := by
      intro hm
      have hle := hp₀_max (p₀.1 + 1, p₀.2) hm
      dsimp at hle; omega
    have hwp₀ : 0 < w ⟨p₀, hp₀⟩ := by
      unfold w; simp only [hp₀_not, ↓reduceIte]; split_ifs <;> norm_num
    have hzero_p₀ : w ⟨p₀, hp₀⟩ * (x ⟨p₀, hp₀⟩) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => mul_nonneg (hw u) (sq_nonneg _))).mp
        hsum2 ⟨p₀, hp₀⟩ (Finset.mem_univ _)
    have hxp₀ : x ⟨p₀, hp₀⟩ = 0 := by
      rcases mul_eq_zero.mp hzero_p₀ with h | h
      · linarith
      · exact sq_eq_zero_iff.mp h
    ext u
    rw [hto00 u, ← hto00 ⟨p₀, hp₀⟩, hxp₀]
    rfl

-- ============================================================
-- Sq n Matrices and Equivalences
-- ============================================================

abbrev Sq (n : ℕ) := Fin n × Fin n

def sqAdj {n : ℕ} (p q : Sq n) : Prop :=
  Adj (p.1.1, p.2.1) (q.1.1, q.2.1)

instance {n : ℕ} : DecidableRel (@sqAdj n) := fun p q => by
  unfold sqAdj Adj; infer_instance

lemma sqAdj_symm {n : ℕ} {p q : Sq n} (h : sqAdj p q) : sqAdj q p := adj_symm' h
lemma sqAdj_irrefl {n : ℕ} (p : Sq n) : ¬ sqAdj p p := adj_irrefl' _

def sqLap {n : ℕ} (w : Sq n → ℝ) : Matrix (Sq n) (Sq n) ℝ :=
  Matrix.of fun p q =>
    if p = q then (∑ r : Sq n, if sqAdj p r then (1 : ℝ) else 0) + w p
    else if sqAdj p q then -1
    else 0

lemma sqLap_posDef {n : ℕ} {w : Sq n → ℝ}
    (hw : ∀ p, 0 ≤ w p) (hpos : ∃ p₀ : Sq n, 0 < w p₀) :
    (sqLap w).PosDef := by
  have hsym : (sqLap w).IsHermitian := by
    rw [isHermitian_real_iff]
    ext p q
    simp only [Matrix.transpose_apply, sqLap, Matrix.of_apply]
    by_cases h : q = p
    · subst h; simp
    · have h' : p ≠ q := Ne.symm h
      simp only [h, h', ↓reduceIte]
      by_cases ha : sqAdj q p
      · simp [ha, sqAdj_symm ha]
      · have ha' : ¬ sqAdj p q := fun hpq => ha (sqAdj_symm hpq)
        simp [ha, ha']
  have hquad_eq : ∀ x : Sq n → ℝ,
      dotProduct x ((sqLap w).mulVec x) =
        (1 / 2 : ℝ) * ∑ p : Sq n, ∑ q : Sq n, (if sqAdj p q then (x p - x q) ^ 2 else 0) +
        ∑ p : Sq n, w p * (x p) ^ 2 := fun x =>
    laplacian_quad sqAdj (fun _ _ => sqAdj_symm) sqAdj_irrefl w (sqLap w)
      (fun p => by simp [sqLap]) (fun p q hne => by simp [sqLap, hne]) x
  apply posDef_of_quad hsym
  · intro x; rw [hquad_eq x]
    have h1 : 0 ≤ ∑ p : Sq n, ∑ q : Sq n, (if sqAdj p q then (x p - x q) ^ 2 else (0 : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : 0 ≤ ∑ p : Sq n, w p * (x p) ^ 2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (sq_nonneg _)
    linarith
  · intro x hx
    rw [hquad_eq x] at hx
    have h1 : 0 ≤ ∑ p : Sq n, ∑ q : Sq n, (if sqAdj p q then (x p - x q) ^ 2 else (0 : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : 0 ≤ ∑ p : Sq n, w p * (x p) ^ 2 :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (sq_nonneg _)
    have hsum1 : ∑ p : Sq n, ∑ q : Sq n, (if sqAdj p q then (x p - x q) ^ 2 else (0 : ℝ)) = 0 := by linarith
    have hsum2 : ∑ p : Sq n, w p * (x p) ^ 2 = 0 := by linarith
    have hadj_eq : ∀ p q : Sq n, sqAdj p q → x p = x q := by
      intro p q hpq
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)).mp hsum1 p (Finset.mem_univ p)
      have h0' := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by split_ifs <;> positivity)).mp
        h0 q (Finset.mem_univ q)
      simp only [hpq, ↓reduceIte] at h0'
      linarith [sq_eq_zero_iff.mp h0']
    have hconst : ∀ p q : Sq n, x p = x q := by
      have hstep_x : ∀ (a : ℕ) (ha : a < n) (b : Fin n), x (⟨a, ha⟩, b) = x (⟨0, by omega⟩, b) := by
        intro a; induction a with
        | zero => intro _ _; rfl
        | succ a ih =>
          intro ha b; have ha' : a < n := by omega
          rw [hadj_eq (⟨a + 1, ha⟩, b) (⟨a, ha'⟩, b) (Or.inr ⟨rfl, Or.inr rfl⟩), ih ha' b]
      have hstep_y : ∀ (a : Fin n) (b : ℕ) (hb : b < n), x (a, ⟨b, hb⟩) = x (a, ⟨0, by omega⟩) := by
        intro a b; induction b with
        | zero => intro _; rfl
        | succ b ih =>
          intro hb; have hb' : b < n := by omega
          rw [hadj_eq (a, ⟨b + 1, hb⟩) (a, ⟨b, hb'⟩) (Or.inl ⟨rfl, Or.inr rfl⟩), ih hb']
      intro p q
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.2
      rw [hstep_x p.1.1 p.1.2 p.2, hstep_y ⟨0, hn⟩ p.2.1 p.2.2,
          hstep_x q.1.1 q.1.2 q.2, hstep_y ⟨0, hn⟩ q.2.1 q.2.2]
    rcases hpos with ⟨p₀, hp₀⟩
    have hp₀_zero : w p₀ * (x p₀) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => mul_nonneg (hw p) (sq_nonneg _))).mp
        hsum2 p₀ (Finset.mem_univ p₀)
    have hxp₀ : x p₀ = 0 := by
      rcases mul_eq_zero.mp hp₀_zero with h | h
      · linarith
      · exact sq_eq_zero_iff.mp h
    ext p; rw [hconst p p₀, hxp₀]; rfl

lemma sqLap_diag_formula {n : ℕ} (w : Sq n → ℝ) (p : Sq n) :
    sqLap w p p =
      (if 0 < p.1.1 then (1 : ℝ) else 0) + (if p.1.1 + 1 < n then 1 else 0) +
      (if 0 < p.2.1 then 1 else 0) + (if p.2.1 + 1 < n then 1 else 0) + w p := by
  simp only [sqLap, Matrix.of_apply, ↓reduceIte]
  congr 1
  let G : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n
  let e : Sq n ≃ G :=
    { toFun := fun q => ⟨(q.1.1, q.2.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr q.1.2, Finset.mem_range.mpr q.2.2⟩⟩
      invFun := fun u => (⟨u.1.1, (Finset.mem_range.mp (Finset.mem_product.mp u.2).1)⟩,
                          ⟨u.1.2, (Finset.mem_range.mp (Finset.mem_product.mp u.2).2)⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hsum : (∑ r : Sq n, if sqAdj p r then (1 : ℝ) else 0) =
      ∑ v : G, if Adj (e p).1 v.1 then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp e]; rfl
  rw [hsum, deg_finset_grid G (by
    intro x y h x' hx' y' hy'
    simp only [G, Finset.mem_product, Finset.mem_range] at h ⊢; omega)]
  simp [G, e, p.1.2, p.2.2]

def wL {n : ℕ} (p : Sq n) : ℝ := if p.1.1 = 0 then 1 else 0
def wR {n : ℕ} (p : Sq n) : ℝ := if p.1.1 + 1 = n then 1 else 0
def wB {n : ℕ} (p : Sq n) : ℝ := if p.2.1 = 0 then 1 else 0
def wT {n : ℕ} (p : Sq n) : ℝ := if p.2.1 + 1 = n then 1 else 0

def L_free (n : ℕ) : Matrix (Sq n) (Sq n) ℝ := sqLap (fun _ => 0)
def D_L (n : ℕ) : Matrix (Sq n) (Sq n) ℝ := Matrix.diagonal (@wL n)
def D_R (n : ℕ) : Matrix (Sq n) (Sq n) ℝ := Matrix.diagonal (@wR n)
def D_B (n : ℕ) : Matrix (Sq n) (Sq n) ℝ := Matrix.diagonal (@wB n)
def D_T (n : ℕ) : Matrix (Sq n) (Sq n) ℝ := Matrix.diagonal (@wT n)

def H₁ (n : ℕ) : Matrix (Sq n) (Sq n) ℝ := sqLap (fun p => wL p + wT p)
def H₂ (n : ℕ) : Matrix (Sq n) (Sq n) ℝ := sqLap (fun p => wL p + wR p + wT p)

def E_L (n : ℕ) : Matrix (Sq n) (Sq n) ℝ :=
  Matrix.of fun p q => if p.1.1 = 0 ∧ q.1.1 = 0 ∧ p.2 = q.2 then 1 else 0
def E_R (n : ℕ) : Matrix (Sq n) (Sq n) ℝ :=
  Matrix.of fun p q => if p.1.1 + 1 = n ∧ q.1.1 = 0 ∧ p.2 = q.2 then 1 else 0
def E_B (n : ℕ) : Matrix (Sq n) (Sq n) ℝ :=
  Matrix.of fun p q => if p.2.1 = 0 ∧ q.1.1 = 0 ∧ p.1 = q.2 then 1 else 0
def E_T (n : ℕ) : Matrix (Sq n) (Sq n) ℝ :=
  Matrix.of fun p q => if p.2.1 + 1 = n ∧ q.1.1 = 0 ∧ p.1 = q.2 then 1 else 0

lemma H₁_posDef {n : ℕ} (hn : 0 < n) : (H₁ n).PosDef :=
  sqLap_posDef
    (fun p => by unfold wL wT; split_ifs <;> norm_num)
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), by unfold wL wT; simp only [↓reduceIte]; split_ifs <;> norm_num⟩

lemma H₂_posDef {n : ℕ} (hn : 0 < n) : (H₂ n).PosDef :=
  sqLap_posDef
    (fun p => by unfold wL wR wT; split_ifs <;> norm_num)
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), by unfold wL wR wT; simp only [↓reduceIte]; split_ifs <;> norm_num⟩

lemma C₁_L_posSemidef {n : ℕ} (hn : 0 < n) :
    (D_L n - E_L n * (H₁ n)⁻¹ * (E_L n)ᵀ).PosSemidef := by
  have heq_neg : D_L n - E_L n * (H₁ n)⁻¹ * (E_L n)ᵀ = D_L n - (-E_L n) * (H₁ n)⁻¹ * (-E_L n)ᵀ := by
    simp
  rw [heq_neg]
  apply schur_posSemidef _ (H₁_posDef hn)
  have hsym : (Matrix.fromBlocks (D_L n) (-E_L n) (-E_L n)ᵀ (H₁ n)).IsHermitian := by
    rw [isHermitian_real_iff, Matrix.fromBlocks_transpose, Matrix.transpose_transpose]
    congr 1
    · simp [D_L]
    · exact (isHermitian_real_iff _).mp (H₁_posDef hn).1
  apply posSemidef_of_quad hsym
  intro z
  let x : Sq n → ℝ := z ∘ Sum.inl
  let y : Sq n → ℝ := z ∘ Sum.inr
  have hz : z = Sum.elim x y := by ext (i | j) <;> rfl
  rw [hz, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dotProduct_sumElim]
  have h1 : dotProduct x ((D_L n).mulVec x) = ∑ k : Fin n, (x (⟨0, hn⟩, k)) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, D_L, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, wL]
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have h0 : ∑ a ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        ∑ b : Fin n, x (a, b) * (if a.1 = 0 then (1 : ℝ) * x (a, b) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have hne : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [hne]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl; intro k _; simp [sq]
  have h2 : dotProduct x ((-E_L n).mulVec y) = - ∑ k : Fin n, x (⟨0, hn⟩, k) * y (⟨0, hn⟩, k) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, E_L, Matrix.of_apply, neg_mul,
      Finset.sum_neg_distrib, mul_neg]
    congr 1
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have h0 : ∑ a ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        ∑ b : Fin n, x (a, b) * ∑ q : Sq n, (if a.1 = 0 ∧ q.1.1 = 0 ∧ b = q.2 then (1 : ℝ) else 0) * y q = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have hne : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [hne]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl; intro k _
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((⟨0, hn⟩, k) : Sq n))]
    have h0' : ∑ q ∈ Finset.univ.erase ((⟨0, hn⟩, k) : Sq n),
        (if (⟨0, hn⟩ : Fin n).1 = 0 ∧ q.1.1 = 0 ∧ k = q.2 then (1 : ℝ) else 0) * y q = 0 := by
      apply Finset.sum_eq_zero; intro q hq
      have hne : q ≠ (⟨0, hn⟩, k) := (Finset.mem_erase.mp hq).1
      have hcond : ¬ (q.1.1 = 0 ∧ k = q.2) := by
        rintro ⟨h1, h2⟩; exact hne (Prod.ext (Fin.ext h1) h2.symm)
      simp [hcond]
    rw [h0', add_zero]; simp
  have h3 : dotProduct y ((-E_L n)ᵀ.mulVec x) = - ∑ k : Fin n, x (⟨0, hn⟩, k) * y (⟨0, hn⟩, k) := by
    have hsym_cross : dotProduct y ((-E_L n)ᵀ.mulVec x) = dotProduct x ((-E_L n).mulVec y) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsym_cross, h2]
  have h4 : dotProduct y ((H₁ n).mulVec y) =
      (1 / 2 : ℝ) * ∑ p : Sq n, ∑ q : Sq n, (if sqAdj p q then (y p - y q) ^ 2 else 0) +
      ∑ p : Sq n, (wL p + wT p) * (y p) ^ 2 :=
    laplacian_quad sqAdj (fun _ _ => sqAdj_symm) sqAdj_irrefl (fun p => wL p + wT p) (H₁ n)
      (fun p => by simp [H₁, sqLap]) (fun p q hne => by simp [H₁, sqLap, hne]) y
  have h4_wL : ∑ p : Sq n, wL p * (y p) ^ 2 = ∑ k : Fin n, (y (⟨0, hn⟩, k)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    have h0 : ∑ a ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), ∑ b : Fin n, wL (a, b) * (y (a, b)) ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro a ha
      have hne : a.1 ≠ 0 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [wL, hne]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl; intro k _; simp [wL]
  have hquad_pos : 0 ≤ (1 / 2 : ℝ) * ∑ p : Sq n, ∑ q : Sq n, (if sqAdj p q then (y p - y q) ^ 2 else 0) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hT_pos : 0 ≤ ∑ p : Sq n, wT p * (y p) ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (by unfold wT; split_ifs <;> norm_num) (sq_nonneg _)
  have hbridge : ∑ k : Fin n, (x (⟨0, hn⟩, k)) ^ 2 - 2 * ∑ k : Fin n, x (⟨0, hn⟩, k) * y (⟨0, hn⟩, k) +
      ∑ k : Fin n, (y (⟨0, hn⟩, k)) ^ 2 = ∑ k : Fin n, (x (⟨0, hn⟩, k) - y (⟨0, hn⟩, k)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hbridge_pos : 0 ≤ ∑ k : Fin n, (x (⟨0, hn⟩, k) - y (⟨0, hn⟩, k)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [dotProduct_add, dotProduct_add, h1, h2, h3, h4]
  have hsplit_w : ∑ p : Sq n, (wL p + wT p) * (y p) ^ 2 =
      (∑ p : Sq n, wL p * (y p) ^ 2) + ∑ p : Sq n, wT p * (y p) ^ 2 := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit_w, h4_wL]
  linarith

def flipDiag (n : ℕ) : Sq n ≃ Sq n := Equiv.prodComm (Fin n) (Fin n)

lemma L_free_flipDiag (n : ℕ) : (L_free n).submatrix (flipDiag n) (flipDiag n) = L_free n := by
  ext p q
  simp only [Matrix.submatrix_apply, flipDiag, Equiv.prodComm_apply, L_free, sqLap, Matrix.of_apply]
  have hsw : ∀ a b : Sq n, sqAdj a.swap b.swap ↔ sqAdj a b := by
    intro a b; unfold sqAdj Adj; simp [Prod.swap]; tauto
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, add_zero]
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n))]
    apply Finset.sum_congr rfl; intro r _
    simp [hsw]
  · have hne : p.swap ≠ q.swap := fun h => hpq (Prod.swap_injective h)
    simp [hpq, hne, hsw]

lemma D_T_flipDiag (n : ℕ) : (D_T n).submatrix (flipDiag n) (flipDiag n) = D_R n := by
  ext p q; simp [D_T, D_R, wT, wR, flipDiag, Matrix.diagonal_apply, Prod.swap_inj]

lemma D_R_flipDiag (n : ℕ) : (D_R n).submatrix (flipDiag n) (flipDiag n) = D_T n := by
  ext p q; simp [D_T, D_R, wT, wR, flipDiag, Matrix.diagonal_apply, Prod.swap_inj]

lemma D_L_flipDiag (n : ℕ) : (D_L n).submatrix (flipDiag n) (flipDiag n) = D_B n := by
  ext p q; simp [D_L, D_B, wL, wB, flipDiag, Matrix.diagonal_apply, Prod.swap_inj]

lemma E_L_flipDiag (n : ℕ) : (E_L n).submatrix (flipDiag n) id = E_B n := by
  ext p q; simp [E_L, E_B, flipDiag]

lemma E_R_flipDiag (n : ℕ) : (E_R n).submatrix (flipDiag n) id = E_T n := by
  ext p q; simp [E_R, E_T, flipDiag]

lemma mul_submatrix_flipDiag {n : ℕ} (E H : Matrix (Sq n) (Sq n) ℝ) :
    (E * H * Eᵀ).submatrix (flipDiag n) (flipDiag n) =
      (E.submatrix (flipDiag n) id) * H * (E.submatrix (flipDiag n) id)ᵀ := by
  ext p q
  simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]

lemma C₁_B_posSemidef {n : ℕ} (hn : 0 < n) :
    (D_B n - E_B n * (H₁ n)⁻¹ * (E_B n)ᵀ).PosSemidef := by
  have heq : D_B n - E_B n * (H₁ n)⁻¹ * (E_B n)ᵀ =
      (D_L n - E_L n * (H₁ n)⁻¹ * (E_L n)ᵀ).submatrix (flipDiag n) (flipDiag n) := by
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, D_L_flipDiag, mul_submatrix_flipDiag, E_L_flipDiag]
  rw [heq]
  exact posSemidef_submatrix_equiv (C₁_L_posSemidef hn) (flipDiag n)

-- Fast diagonal formulas (avoids 2^8 split_ifs blowup)
lemma ind_pos_add_zero (a : ℕ) : (if 0 < a then (1 : ℝ) else 0) + (if a = 0 then 1 else 0) = 1 := by
  by_cases h : a = 0 <;> simp [h, Nat.pos_iff_ne_zero]

lemma ind_lt_add_eq {a n : ℕ} (ha : a < n) :
    (if a + 1 < n then (1 : ℝ) else 0) + (if a + 1 = n then 1 else 0) = 1 := by
  by_cases h : a + 1 = n
  · simp [h]
  · have hlt : a + 1 < n := by omega
    simp [h, hlt]

lemma diag_Lfree_TR {n : ℕ} (p : Sq n) :
    L_free n p p + wT p + wR p =
      2 + (if 0 < p.1.1 then (1 : ℝ) else 0) + (if 0 < p.2.1 then 1 else 0) := by
  unfold L_free wT wR
  rw [sqLap_diag_formula]
  have h1 := ind_lt_add_eq p.1.2
  have h2 := ind_lt_add_eq p.2.2
  linarith

lemma diag_Lfree_TLR {n : ℕ} (p : Sq n) :
    L_free n p p + wT p + wL p + wR p = 3 + (if 0 < p.2.1 then (1 : ℝ) else 0) := by
  have h1 := diag_Lfree_TR p
  have h2 := ind_pos_add_zero p.1.1
  unfold wL
  linarith

lemma diag_Lfree_TRBL {n : ℕ} (p : Sq n) :
    L_free n p p + wT p + wR p + wB p + wL p = 4 := by
  have h1 := diag_Lfree_TLR p
  have h2 := ind_pos_add_zero p.2.1
  unfold wB
  linarith

lemma diag_H1 {n : ℕ} (p : Sq n) :
    H₁ n p p = 2 + (if p.1.1 + 1 < n then (1 : ℝ) else 0) + (if 0 < p.2.1 then 1 else 0) := by
  unfold H₁ wL wT
  rw [sqLap_diag_formula]
  have h1 := ind_pos_add_zero p.1.1
  have h2 := ind_lt_add_eq p.2.2
  linarith

lemma diag_H2 {n : ℕ} (p : Sq n) :
    H₂ n p p = 3 + (if 0 < p.2.1 then (1 : ℝ) else 0) := by
  unfold H₂ wL wR wT
  rw [sqLap_diag_formula]
  have h1 := ind_pos_add_zero p.1.1
  have h2 := ind_lt_add_eq p.1.2
  have h3 := ind_lt_add_eq p.2.2
  linarith

-- ============================================================
-- Block Matrices M_L0, M_L1, M_I0 and Reindexing Equivalences
-- ============================================================

def M_L0 (n : ℕ) : Matrix (Sq n ⊕ (Sq n ⊕ Sq n)) (Sq n ⊕ (Sq n ⊕ Sq n)) ℝ :=
  Matrix.fromBlocks (L_free n + D_T n + D_R n)
    (blockRow (-E_T n) (-E_R n)) (blockRow (-E_T n) (-E_R n))ᵀ
    (Matrix.fromBlocks (H₂ n) 0 0 (H₂ n))

def M_L1 (n : ℕ) : Matrix (Sq n ⊕ (Sq n ⊕ Sq n)) (Sq n ⊕ (Sq n ⊕ Sq n)) ℝ :=
  Matrix.fromBlocks (L_free n + D_T n + D_R n + D_B n + D_L n)
    (blockRow (-E_B n) (-E_L n)) (blockRow (-E_B n) (-E_L n))ᵀ
    (Matrix.fromBlocks (H₁ n) 0 0 (H₁ n))

def M_I0 (n : ℕ) : Matrix (Sq n ⊕ (Sq n ⊕ Sq n)) (Sq n ⊕ (Sq n ⊕ Sq n)) ℝ :=
  Matrix.fromBlocks (L_free n + D_T n + D_L n + D_R n)
    (blockRow (-E_L n) (-E_R n)) (blockRow (-E_L n) (-E_R n))ᵀ
    (Matrix.fromBlocks (H₁ n) 0 0 (H₂ n))

-- Equivalence G_L n ≃ Sq n ⊕ (Sq n ⊕ Sq n) for L₀
def eL0 (n : ℕ) : (Sq n ⊕ (Sq n ⊕ Sq n)) ≃ G_L n where
  toFun
    | Sum.inl p => ⟨(p.1.1, p.2.1), by simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; left; omega⟩
    | Sum.inr (Sum.inl p) => ⟨(p.2.1, n + p.1.1), by simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; right; omega⟩
    | Sum.inr (Sum.inr p) => ⟨(n + p.1.1, p.2.1), by simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; left; omega⟩
  invFun u :=
    if hx : u.1.1 < n then
      if hy : u.1.2 < n then Sum.inl (⟨u.1.1, hx⟩, ⟨u.1.2, hy⟩)
      else Sum.inr (Sum.inl (⟨u.1.2 - n, by
        have hm := u.2; simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_Ico] at hm; omega⟩, ⟨u.1.1, hx⟩))
    else
      Sum.inr (Sum.inr (⟨u.1.1 - n, by
        have hm := u.2; simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_Ico] at hm; omega⟩, ⟨u.1.2, by
        have hm := u.2; simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_Ico] at hm; omega⟩))
  left_inv z := by
    rcases z with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
    · simp [ha, hb]
    · have h1 : ¬ (n + a < n) := by omega
      simp only [hb, h1, ↓reduceDIte]
      congr 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · have h1 : ¬ (n + a < n) := by omega
      simp only [h1, ↓reduceDIte]
      congr 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  right_inv u := by
    rcases u with ⟨⟨x, y⟩, hm⟩
    have hm' := hm
    simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hm'
    by_cases hx : x < n
    · by_cases hy : y < n
      · simp [hx, hy]
      · simp only [hx, hy, ↓reduceDIte]
        apply Subtype.ext; exact Prod.ext rfl (by dsimp; omega)
    · simp only [hx, ↓reduceDIte]
      apply Subtype.ext; exact Prod.ext (by dsimp; omega) rfl

-- Equivalence G_L n ≃ Sq n ⊕ (Sq n ⊕ Sq n) for L₁ (rotated 180° around M)
def eL1 (n : ℕ) : (Sq n ⊕ (Sq n ⊕ Sq n)) ≃ G_L n where
  toFun
    | Sum.inl p => ⟨(n - 1 - p.1.1, n - 1 - p.2.1), by simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; left; omega⟩
    | Sum.inr (Sum.inl p) => ⟨(n - 1 - p.2.1, n + p.1.1), by simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; right; omega⟩
    | Sum.inr (Sum.inr p) => ⟨(n + p.1.1, n - 1 - p.2.1), by simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; left; omega⟩
  invFun u :=
    if hx : u.1.1 < n then
      if hy : u.1.2 < n then Sum.inl (⟨n - 1 - u.1.1, by omega⟩, ⟨n - 1 - u.1.2, by omega⟩)
      else Sum.inr (Sum.inl (⟨u.1.2 - n, by
        have hm := u.2; simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_Ico] at hm; omega⟩, ⟨n - 1 - u.1.1, by omega⟩))
    else
      Sum.inr (Sum.inr (⟨u.1.1 - n, by
        have hm := u.2; simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_Ico] at hm; omega⟩, ⟨n - 1 - u.1.2, by
        have hm := u.2; simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range,
          Finset.mem_Ico] at hm; omega⟩))
  left_inv z := by
    rcases z with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
    · have h1 : n - 1 - a < n := by omega
      have h2 : n - 1 - b < n := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; apply Prod.ext <;> (apply Fin.ext; dsimp; omega)
    · have h1 : n - 1 - b < n := by omega
      have h2 : ¬ (n + a < n) := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 2; apply Prod.ext <;> (apply Fin.ext; dsimp; omega)
    · have h1 : ¬ (n + a < n) := by omega
      simp only [h1, ↓reduceDIte]
      congr 2; apply Prod.ext <;> (apply Fin.ext; dsimp; omega)
  right_inv u := by
    rcases u with ⟨⟨x, y⟩, hm⟩
    have hm' := hm
    simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hm'
    by_cases hx : x < n
    · by_cases hy : y < n
      · simp only [hx, hy, ↓reduceDIte]
        apply Subtype.ext; apply Prod.ext <;> (dsimp; omega)
      · simp only [hx, hy, ↓reduceDIte]
        apply Subtype.ext; apply Prod.ext <;> (dsimp; omega)
    · simp only [hx, ↓reduceDIte]
      apply Subtype.ext; apply Prod.ext <;> (dsimp; omega)

-- Equivalence G_I n ≃ Sq n ⊕ (Sq n ⊕ Sq n) for L₀
def eI0 (n : ℕ) : (Sq n ⊕ (Sq n ⊕ Sq n)) ≃ G_I n where
  toFun
    | Sum.inl p => ⟨(n + p.1.1, p.2.1), by simp [G_I]; omega⟩
    | Sum.inr (Sum.inl p) => ⟨(n - 1 - p.1.1, p.2.1), by simp [G_I]; omega⟩
    | Sum.inr (Sum.inr p) => ⟨(2 * n + p.1.1, p.2.1), by simp [G_I]; omega⟩
  invFun u :=
    if h1 : u.1.1 < n then
      Sum.inr (Sum.inl (⟨n - 1 - u.1.1, by omega⟩, ⟨u.1.2, by
        have hm := u.2; simp only [G_I, Finset.mem_product, Finset.mem_range] at hm; omega⟩))
    else if h2 : u.1.1 < 2 * n then
      Sum.inl (⟨u.1.1 - n, by omega⟩, ⟨u.1.2, by
        have hm := u.2; simp only [G_I, Finset.mem_product, Finset.mem_range] at hm; omega⟩)
    else
      Sum.inr (Sum.inr (⟨u.1.1 - 2 * n, by
        have hm := u.2; simp only [G_I, Finset.mem_product, Finset.mem_range] at hm; omega⟩,
        ⟨u.1.2, by
        have hm := u.2; simp only [G_I, Finset.mem_product, Finset.mem_range] at hm; omega⟩))
  left_inv z := by
    rcases z with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | (⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩)
    · have h1 : ¬ (n + a < n) := by omega
      have h2 : n + a < 2 * n := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · have h1 : n - 1 - a < n := by omega
      simp only [h1, ↓reduceDIte]
      congr 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · have h1 : ¬ (2 * n + a < n) := by omega
      have h2 : ¬ (2 * n + a < 2 * n) := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 2; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  right_inv u := by
    rcases u with ⟨⟨x, y⟩, hm⟩
    have hm' := hm
    simp only [G_I, Finset.mem_product, Finset.mem_range] at hm'
    by_cases h1 : x < n
    · simp only [h1, ↓reduceDIte]
      apply Subtype.ext; exact Prod.ext (by dsimp; omega) rfl
    · by_cases h2 : x < 2 * n
      · simp only [h1, h2, ↓reduceDIte]
        apply Subtype.ext; exact Prod.ext (by dsimp; omega) rfl
      · simp only [h1, h2, ↓reduceDIte]
        apply Subtype.ext; exact Prod.ext (by dsimp; omega) rfl

-- 180° rotation of G_I n showing L₁(G_I n) ≃ L₀(G_I n)
def rotI (n : ℕ) : G_I n ≃ G_I n where
  toFun u := ⟨(3 * n - 1 - u.1.1, n - 1 - u.1.2), by
    have hm := u.2; simp only [G_I, Finset.mem_product, Finset.mem_range] at hm ⊢; omega⟩
  invFun u := ⟨(3 * n - 1 - u.1.1, n - 1 - u.1.2), by
    have hm := u.2; simp only [G_I, Finset.mem_product, Finset.mem_range] at hm ⊢; omega⟩
  left_inv u := by
    rcases u with ⟨⟨x, y⟩, hm⟩
    simp only [G_I, Finset.mem_product, Finset.mem_range] at hm
    apply Subtype.ext; apply Prod.ext <;> (dsimp; omega)
  right_inv u := by
    rcases u with ⟨⟨x, y⟩, hm⟩
    simp only [G_I, Finset.mem_product, Finset.mem_range] at hm
    apply Subtype.ext; apply Prod.ext <;> (dsimp; omega)

lemma L₁_GI_eq_submatrix_L₀ (n : ℕ) :
    L₁ (G_I n) = (L₀ (G_I n)).submatrix (rotI n) (rotI n) := by
  ext u v
  simp only [Matrix.submatrix_apply, L₁, L₀, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, if_pos rfl]
    rcases u with ⟨⟨x₁, y₁⟩, hu⟩
    have hu' := hu
    simp only [G_I, Finset.mem_product, Finset.mem_range] at hu'
    have hx : (x₁ + 1, y₁) ∈ G_I n ↔ 0 < (rotI n ⟨(x₁, y₁), hu⟩).1.1 := by
      change (x₁ + 1, y₁) ∈ G_I n ↔ 0 < 3 * n - 1 - x₁
      simp only [G_I, Finset.mem_product, Finset.mem_range]; omega
    have hy : (x₁, y₁ + 1) ∈ G_I n ↔ 0 < (rotI n ⟨(x₁, y₁), hu⟩).1.2 := by
      change (x₁, y₁ + 1) ∈ G_I n ↔ 0 < n - 1 - y₁
      simp only [G_I, Finset.mem_product, Finset.mem_range]; omega
    simp only [hx, hy]
  · have hrot : rotI n u ≠ rotI n v := fun h => huv ((rotI n).injective h)
    rw [if_neg huv, if_neg hrot]
    rcases u with ⟨⟨x₁, y₁⟩, hu⟩
    rcases v with ⟨⟨x₂, y₂⟩, hv⟩
    have hu' := hu; have hv' := hv
    simp only [G_I, Finset.mem_product, Finset.mem_range] at hu' hv'
    have hadj : Adj (x₁, y₁) (x₂, y₂) ↔ Adj (rotI n ⟨(x₁, y₁), hu⟩).1 (rotI n ⟨(x₂, y₂), hv⟩).1 := by
      simp only [rotI, Equiv.coe_fn_mk, Adj]; omega
    simp only [hadj]

lemma L₀_GL_submatrix_eL0 (n : ℕ) :
    (L₀ (G_L n)).submatrix (eL0 n) (eL0 n) = M_L0 n := by
  ext z₁ z₂
  rcases z₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ | (⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ | ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩) <;>
  rcases z₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ | (⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ | ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩)
  · -- M, M
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
      Matrix.of_apply, eL0, Equiv.coe_fn_mk, L_free, D_T, D_R, Matrix.diagonal_apply]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      exact (diag_Lfree_TR (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)).symm
    · have hne : eL0 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eL0 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
        fun heq => h (Sum.inl.inj ((eL0 n).injective heq))
      dsimp only [eL0, Equiv.coe_fn_mk] at hne
      rw [if_neg hne, if_neg h, if_neg h]
      simp [sqLap, h, sqAdj]
  · -- M, A
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₁₂, blockRow,
      Matrix.of_apply, Sum.elim_inl, Matrix.neg_apply, eL0, Equiv.coe_fn_mk, E_T]
    have hne : eL0 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eL0 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL0 n).injective h
    dsimp only [eL0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (a₁, b₁) (b₂, n + a₂) ↔ b₁ + 1 = n ∧ a₂ = 0 ∧ (⟨a₁, ha₁⟩ : Fin n) = ⟨b₂, hb₂⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- M, B
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₁₂, blockRow,
      Matrix.of_apply, Sum.elim_inr, Matrix.neg_apply, eL0, Equiv.coe_fn_mk, E_R]
    have hne : eL0 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eL0 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL0 n).injective h
    dsimp only [eL0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (a₁, b₁) (n + a₂, b₂) ↔ a₁ + 1 = n ∧ a₂ = 0 ∧ (⟨b₁, hb₁⟩ : Fin n) = ⟨b₂, hb₂⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- A, M
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      blockRow, Matrix.of_apply, Sum.elim_inl, Matrix.neg_apply, eL0, Equiv.coe_fn_mk, E_T]
    have hne : eL0 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL0 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
      fun h => by cases (eL0 n).injective h
    dsimp only [eL0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (b₁, n + a₁) (a₂, b₂) ↔ b₂ + 1 = n ∧ a₁ = 0 ∧ (⟨a₂, ha₂⟩ : Fin n) = ⟨b₁, hb₁⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- A, A
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply, eL0, Equiv.coe_fn_mk, H₂]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl]
      have hd := diag_H2 (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold H₂ at hd; rw [hd]
      have hpos : 0 < n + a₁ := by omega
      simp only [hpos, ↓reduceIte]; ring
    · have hne : eL0 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL0 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
        fun heq => h (Sum.inl.inj (Sum.inr.inj ((eL0 n).injective heq)))
      dsimp only [eL0, Equiv.coe_fn_mk] at hne
      rw [if_neg hne]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte]
      have hadj : Adj (b₁, n + a₁) (b₂, n + a₂) ↔ sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]
  · -- A, B
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.of_apply, eL0, Equiv.coe_fn_mk]
    have hne : eL0 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL0 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL0 n).injective h
    dsimp only [eL0, Equiv.coe_fn_mk] at hne
    have hna : ¬ Adj (b₁, n + a₁) (n + a₂, b₂) := by unfold Adj; dsimp; omega
    rw [if_neg hne, if_neg hna]
  · -- B, M
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      blockRow, Matrix.of_apply, Sum.elim_inr, Matrix.neg_apply, eL0, Equiv.coe_fn_mk, E_R]
    have hne : eL0 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL0 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
      fun h => by cases (eL0 n).injective h
    dsimp only [eL0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n + a₁, b₁) (a₂, b₂) ↔ a₂ + 1 = n ∧ a₁ = 0 ∧ (⟨b₂, hb₂⟩ : Fin n) = ⟨b₁, hb₁⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- B, A
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Matrix.of_apply, eL0, Equiv.coe_fn_mk]
    have hne : eL0 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL0 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL0 n).injective h
    dsimp only [eL0, Equiv.coe_fn_mk] at hne
    have hna : ¬ Adj (n + a₁, b₁) (b₂, n + a₂) := by unfold Adj; dsimp; omega
    rw [if_neg hne, if_neg hna]
  · -- B, B
    simp only [Matrix.submatrix_apply, L₀, M_L0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, eL0, Equiv.coe_fn_mk, H₂]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl]
      have hd := diag_H2 (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold H₂ at hd; rw [hd]
      have hpos : 0 < n + a₁ := by omega
      simp only [hpos, ↓reduceIte]; ring
    · have hne : eL0 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL0 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
        fun heq => h (Sum.inr.inj (Sum.inr.inj ((eL0 n).injective heq)))
      dsimp only [eL0, Equiv.coe_fn_mk] at hne
      rw [if_neg hne]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte]
      have hadj : Adj (n + a₁, b₁) (n + a₂, b₂) ↔ sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]

lemma L₁_GL_submatrix_eL1 (n : ℕ) :
    (L₁ (G_L n)).submatrix (eL1 n) (eL1 n) = M_L1 n := by
  ext z₁ z₂
  rcases z₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ | (⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ | ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩) <;>
  rcases z₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ | (⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ | ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩)
  · -- M, M
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
      Matrix.of_apply, eL1, Equiv.coe_fn_mk, L_free, D_T, D_R, D_B, D_L, Matrix.diagonal_apply]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
      have hm1 : (n - 1 - a₁ + 1, n - 1 - b₁) ∈ G_L n := by simp [G_L]; left; omega
      have hm2 : (n - 1 - a₁, n - 1 - b₁ + 1) ∈ G_L n := by
        simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        by_cases h0 : b₁ = 0
        · right; omega
        · left; omega
      rw [if_pos hm1, if_pos hm2]
      have hd := diag_Lfree_TRBL (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold L_free at hd; linarith
    · have hne : eL1 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eL1 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
        fun heq => h (Sum.inl.inj ((eL1 n).injective heq))
      dsimp only [eL1, Equiv.coe_fn_mk] at hne
      rw [if_neg hne, if_neg h, if_neg h, if_neg h, if_neg h]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte, add_zero]
      have hadj : Adj (n - 1 - a₁, n - 1 - b₁) (n - 1 - a₂, n - 1 - b₂) ↔
          sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]
  · -- M, A
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₁₂, blockRow,
      Matrix.of_apply, Sum.elim_inl, Matrix.neg_apply, eL1, Equiv.coe_fn_mk, E_B]
    have hne : eL1 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eL1 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL1 n).injective h
    dsimp only [eL1, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n - 1 - a₁, n - 1 - b₁) (n - 1 - b₂, n + a₂) ↔
        b₁ = 0 ∧ a₂ = 0 ∧ (⟨a₁, ha₁⟩ : Fin n) = ⟨b₂, hb₂⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- M, B
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₁₂, blockRow,
      Matrix.of_apply, Sum.elim_inr, Matrix.neg_apply, eL1, Equiv.coe_fn_mk, E_L]
    have hne : eL1 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eL1 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL1 n).injective h
    dsimp only [eL1, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n - 1 - a₁, n - 1 - b₁) (n + a₂, n - 1 - b₂) ↔
        a₁ = 0 ∧ a₂ = 0 ∧ (⟨b₁, hb₁⟩ : Fin n) = ⟨b₂, hb₂⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- A, M
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      blockRow, Matrix.of_apply, Sum.elim_inl, Matrix.neg_apply, eL1, Equiv.coe_fn_mk, E_B]
    have hne : eL1 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL1 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
      fun h => by cases (eL1 n).injective h
    dsimp only [eL1, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n - 1 - b₁, n + a₁) (n - 1 - a₂, n - 1 - b₂) ↔
        b₂ = 0 ∧ a₁ = 0 ∧ (⟨a₂, ha₂⟩ : Fin n) = ⟨b₁, hb₁⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- A, A
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply, eL1, Equiv.coe_fn_mk, H₁]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl]
      have hm1 : (n - 1 - b₁ + 1, n + a₁) ∈ G_L n ↔ 0 < b₁ := by
        simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; omega
      have hm2 : (n - 1 - b₁, n + a₁ + 1) ∈ G_L n ↔ a₁ + 1 < n := by
        simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; omega
      simp only [hm1, hm2]
      have hd := diag_H1 (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold H₁ at hd; rw [hd]; ring
    · have hne : eL1 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL1 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
        fun heq => h (Sum.inl.inj (Sum.inr.inj ((eL1 n).injective heq)))
      dsimp only [eL1, Equiv.coe_fn_mk] at hne
      rw [if_neg hne]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte]
      have hadj : Adj (n - 1 - b₁, n + a₁) (n - 1 - b₂, n + a₂) ↔
          sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]
  · -- A, B
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.of_apply, eL1, Equiv.coe_fn_mk]
    have hne : eL1 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL1 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL1 n).injective h
    dsimp only [eL1, Equiv.coe_fn_mk] at hne
    have hna : ¬ Adj (n - 1 - b₁, n + a₁) (n + a₂, n - 1 - b₂) := by unfold Adj; dsimp; omega
    rw [if_neg hne, if_neg hna]
  · -- B, M
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      blockRow, Matrix.of_apply, Sum.elim_inr, Matrix.neg_apply, eL1, Equiv.coe_fn_mk, E_L]
    have hne : eL1 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL1 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
      fun h => by cases (eL1 n).injective h
    dsimp only [eL1, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n + a₁, n - 1 - b₁) (n - 1 - a₂, n - 1 - b₂) ↔
        a₂ = 0 ∧ a₁ = 0 ∧ (⟨b₂, hb₂⟩ : Fin n) = ⟨b₁, hb₁⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- B, A
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Matrix.of_apply, eL1, Equiv.coe_fn_mk]
    have hne : eL1 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL1 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eL1 n).injective h
    dsimp only [eL1, Equiv.coe_fn_mk] at hne
    have hna : ¬ Adj (n + a₁, n - 1 - b₁) (n - 1 - b₂, n + a₂) := by unfold Adj; dsimp; omega
    rw [if_neg hne, if_neg hna]
  · -- B, B
    simp only [Matrix.submatrix_apply, L₁, M_L1, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, eL1, Equiv.coe_fn_mk, H₁]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl]
      have hm1 : (n + a₁ + 1, n - 1 - b₁) ∈ G_L n ↔ a₁ + 1 < n := by
        simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; omega
      have hm2 : (n + a₁, n - 1 - b₁ + 1) ∈ G_L n ↔ 0 < b₁ := by
        simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; omega
      simp only [hm1, hm2]
      have hd := diag_H1 (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold H₁ at hd; rw [hd]
    · have hne : eL1 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eL1 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
        fun heq => h (Sum.inr.inj (Sum.inr.inj ((eL1 n).injective heq)))
      dsimp only [eL1, Equiv.coe_fn_mk] at hne
      rw [if_neg hne]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte]
      have hadj : Adj (n + a₁, n - 1 - b₁) (n + a₂, n - 1 - b₂) ↔
          sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]

lemma L₀_GI_submatrix_eI0 (n : ℕ) :
    (L₀ (G_I n)).submatrix (eI0 n) (eI0 n) = M_I0 n := by
  ext z₁ z₂
  rcases z₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ | (⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ | ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩) <;>
  rcases z₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ | (⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ | ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩)
  · -- M, M
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
      Matrix.of_apply, eI0, Equiv.coe_fn_mk, L_free, D_T, D_L, D_R, Matrix.diagonal_apply]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
      have hd := diag_Lfree_TLR (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold L_free at hd; rw [hd]
      have hpos : 0 < n + a₁ := by omega
      simp only [hpos, ↓reduceIte]; ring
    · have hne : eI0 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eI0 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
        fun heq => h (Sum.inl.inj ((eI0 n).injective heq))
      dsimp only [eI0, Equiv.coe_fn_mk] at hne
      rw [if_neg hne, if_neg h, if_neg h, if_neg h]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte, add_zero]
      have hadj : Adj (n + a₁, b₁) (n + a₂, b₂) ↔ sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]
  · -- M, A
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₁₂, blockRow,
      Matrix.of_apply, Sum.elim_inl, Matrix.neg_apply, eI0, Equiv.coe_fn_mk, E_L]
    have hne : eI0 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eI0 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eI0 n).injective h
    dsimp only [eI0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n + a₁, b₁) (n - 1 - a₂, b₂) ↔ a₁ = 0 ∧ a₂ = 0 ∧ (⟨b₁, hb₁⟩ : Fin n) = ⟨b₂, hb₂⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- M, B
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₁₂, blockRow,
      Matrix.of_apply, Sum.elim_inr, Matrix.neg_apply, eI0, Equiv.coe_fn_mk, E_R]
    have hne : eI0 n (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)) ≠ eI0 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eI0 n).injective h
    dsimp only [eI0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n + a₁, b₁) (2 * n + a₂, b₂) ↔ a₁ + 1 = n ∧ a₂ = 0 ∧ (⟨b₁, hb₁⟩ : Fin n) = ⟨b₂, hb₂⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- A, M
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      blockRow, Matrix.of_apply, Sum.elim_inl, Matrix.neg_apply, eI0, Equiv.coe_fn_mk, E_L]
    have hne : eI0 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eI0 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
      fun h => by cases (eI0 n).injective h
    dsimp only [eI0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (n - 1 - a₁, b₁) (n + a₂, b₂) ↔ a₂ = 0 ∧ a₁ = 0 ∧ (⟨b₂, hb₂⟩ : Fin n) = ⟨b₁, hb₁⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- A, A
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply, eI0, Equiv.coe_fn_mk, H₁]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl]
      have hlt : 0 < n - 1 - a₁ ↔ a₁ + 1 < n := by omega
      simp only [hlt]
      have hd := diag_H1 (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold H₁ at hd; rw [hd]
    · have hne : eI0 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eI0 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
        fun heq => h (Sum.inl.inj (Sum.inr.inj ((eI0 n).injective heq)))
      dsimp only [eI0, Equiv.coe_fn_mk] at hne
      rw [if_neg hne]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte]
      have hadj : Adj (n - 1 - a₁, b₁) (n - 1 - a₂, b₂) ↔
          sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]
  · -- A, B
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, Matrix.of_apply, eI0, Equiv.coe_fn_mk]
    have hne : eI0 n (Sum.inr (Sum.inl (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eI0 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eI0 n).injective h
    dsimp only [eI0, Equiv.coe_fn_mk] at hne
    have hna : ¬ Adj (n - 1 - a₁, b₁) (2 * n + a₂, b₂) := by unfold Adj; dsimp; omega
    rw [if_neg hne, if_neg hna]
  · -- B, M
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      blockRow, Matrix.of_apply, Sum.elim_inr, Matrix.neg_apply, eI0, Equiv.coe_fn_mk, E_R]
    have hne : eI0 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eI0 n (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) :=
      fun h => by cases (eI0 n).injective h
    dsimp only [eI0, Equiv.coe_fn_mk] at hne
    rw [if_neg hne]
    have hadj : Adj (2 * n + a₁, b₁) (n + a₂, b₂) ↔ a₂ + 1 = n ∧ a₁ = 0 ∧ (⟨b₂, hb₂⟩ : Fin n) = ⟨b₁, hb₁⟩ := by
      unfold Adj; simp only [Fin.mk.injEq]; omega
    simp only [hadj]; split_ifs <;> ring
  · -- B, A
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, Matrix.of_apply, eI0, Equiv.coe_fn_mk]
    have hne : eI0 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eI0 n (Sum.inr (Sum.inl (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
      fun h => by cases (eI0 n).injective h
    dsimp only [eI0, Equiv.coe_fn_mk] at hne
    have hna : ¬ Adj (2 * n + a₁, b₁) (n - 1 - a₂, b₂) := by unfold Adj; dsimp; omega
    rw [if_neg hne, if_neg hna]
  · -- B, B
    simp only [Matrix.submatrix_apply, L₀, M_I0, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, eI0, Equiv.coe_fn_mk, H₂]
    by_cases h : ((⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) : Sq n) = (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
    · rcases Prod.ext_iff.mp h with ⟨he1, he2⟩
      cases Fin.ext_iff.mp he1; cases Fin.ext_iff.mp he2
      rw [if_pos rfl]
      have hd := diag_H2 (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
      unfold H₂ at hd; rw [hd]
      have hpos : 0 < 2 * n + a₁ := by omega
      simp only [hpos, ↓reduceIte]; ring
    · have hne : eI0 n (Sum.inr (Sum.inr (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))) ≠ eI0 n (Sum.inr (Sum.inr (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩))) :=
        fun heq => h (Sum.inr.inj (Sum.inr.inj ((eI0 n).injective heq)))
      dsimp only [eI0, Equiv.coe_fn_mk] at hne
      rw [if_neg hne]
      simp only [sqLap, Matrix.of_apply, h, ↓reduceIte]
      have hadj : Adj (2 * n + a₁, b₁) (2 * n + a₂, b₂) ↔
          sqAdj (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) := by
        simp only [sqAdj, Adj]; omega
      simp only [hadj]

/-- Main Laplacian determinant inequality given `det_mul_det_add_add_le`. -/
theorem laplacian_det_ineq (n : ℕ) (hn : 0 < n)
    (hPSD : ∀ {B₀ X₁ X₂ : Matrix (Sq n) (Sq n) ℝ},
      B₀.PosDef → X₁.PosSemidef → X₂.PosSemidef →
      B₀.det * (B₀ + X₁ + X₂).det ≤ (B₀ + X₁).det * (B₀ + X₂).det) :
    (L₀ (G_L n)).det * (L₁ (G_L n)).det ≤ (L₀ (G_I n)).det * (L₁ (G_I n)).det := by
  have hGL_down : ∀ x y, (x, y) ∈ G_L n → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G_L n := by
    intro x y h x' hx' y' hy'
    simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h ⊢
    by_cases hy2 : y' < n
    · left; omega
    · right; omega
  have hGL_ne : (G_L n).Nonempty := ⟨(0, 0), by simp [G_L]; left; omega⟩
  have hL0_pd : (L₀ (G_L n)).PosDef := L₀_posDef (G_L n) hGL_ne hGL_down
  have hM0_pd : (M_L0 n).PosDef := by
    rw [← L₀_GL_submatrix_eL0 n]
    exact posDef_submatrix_equiv hL0_pd (eL0 n)
  -- Schur complement matrices
  let B₀ : Matrix (Sq n) (Sq n) ℝ :=
    L_free n + D_T n + D_R n - (E_T n * (H₂ n)⁻¹ * (E_T n)ᵀ + E_R n * (H₂ n)⁻¹ * (E_R n)ᵀ)
  let X₁ : Matrix (Sq n) (Sq n) ℝ :=
    E_T n * (H₂ n)⁻¹ * (E_T n)ᵀ + (D_L n - E_L n * (H₁ n)⁻¹ * (E_L n)ᵀ)
  let X₂ : Matrix (Sq n) (Sq n) ℝ :=
    E_R n * (H₂ n)⁻¹ * (E_R n)ᵀ + (D_B n - E_B n * (H₁ n)⁻¹ * (E_B n)ᵀ)
  have hB₀ : B₀.PosDef := schur_blockDiag2_posDef hM0_pd (H₂_posDef hn) (H₂_posDef hn)
  have hX₁ : X₁.PosSemidef :=
    (conj_inv_posSemidef (E_T n) (H₂_posDef hn)).add (C₁_L_posSemidef hn)
  have hX₂ : X₂.PosSemidef :=
    (conj_inv_posSemidef (E_R n) (H₂_posDef hn)).add (C₁_B_posSemidef hn)
  -- Exact algebraic identities
  have hS_I0 : L_free n + D_T n + D_L n + D_R n -
      (E_L n * (H₁ n)⁻¹ * (E_L n)ᵀ + E_R n * (H₂ n)⁻¹ * (E_R n)ᵀ) = B₀ + X₁ := by
    dsimp only [B₀, X₁]; abel
  have hS_L1 : L_free n + D_T n + D_R n + D_B n + D_L n -
      (E_B n * (H₁ n)⁻¹ * (E_B n)ᵀ + E_L n * (H₁ n)⁻¹ * (E_L n)ᵀ) = B₀ + X₁ + X₂ := by
    dsimp only [B₀, X₁, X₂]; abel
  have hflip : (B₀ + X₁).submatrix (flipDiag n) (flipDiag n) = B₀ + X₂ := by
    rw [← hS_I0]
    have h1 : (L_free n + D_T n + D_L n + D_R n -
        (E_L n * (H₁ n)⁻¹ * (E_L n)ᵀ + E_R n * (H₂ n)⁻¹ * (E_R n)ᵀ)).submatrix
        (flipDiag n) (flipDiag n) =
        L_free n + D_R n + D_B n + D_T n -
        (E_B n * (H₁ n)⁻¹ * (E_B n)ᵀ + E_T n * (H₂ n)⁻¹ * (E_T n)ᵀ) := by
      simp only [Matrix.submatrix_sub, Matrix.submatrix_add, Pi.sub_apply, Pi.add_apply,
        L_free_flipDiag, D_T_flipDiag, D_L_flipDiag, D_R_flipDiag, mul_submatrix_flipDiag,
        E_L_flipDiag, E_R_flipDiag]
    rw [h1]
    dsimp only [B₀, X₂]; abel
  have hdet_X2 : (B₀ + X₂).det = (B₀ + X₁).det := by
    rw [← hflip, Matrix.det_submatrix_equiv_self]
  have hd_L0 : (L₀ (G_L n)).det = (H₂ n).det * (H₂ n).det * B₀.det := by
    rw [← Matrix.det_submatrix_equiv_self (eL0 n) (L₀ (G_L n)), L₀_GL_submatrix_eL0 n]
    exact schur_blockDiag2 _ _ _ _ _ (H₂_posDef hn) (H₂_posDef hn)
  have hd_L1 : (L₁ (G_L n)).det = (H₁ n).det * (H₁ n).det * (B₀ + X₁ + X₂).det := by
    rw [← Matrix.det_submatrix_equiv_self (eL1 n) (L₁ (G_L n)), L₁_GL_submatrix_eL1 n]
    unfold M_L1
    rw [schur_blockDiag2 _ _ _ _ _ (H₁_posDef hn) (H₁_posDef hn), hS_L1]
  have hd_I0 : (L₀ (G_I n)).det = (H₁ n).det * (H₂ n).det * (B₀ + X₁).det := by
    rw [← Matrix.det_submatrix_equiv_self (eI0 n) (L₀ (G_I n)), L₀_GI_submatrix_eI0 n]
    unfold M_I0
    rw [schur_blockDiag2 _ _ _ _ _ (H₁_posDef hn) (H₂_posDef hn), hS_I0]
  have hd_I1 : (L₁ (G_I n)).det = (L₀ (G_I n)).det := by
    rw [L₁_GI_eq_submatrix_L₀ n, Matrix.det_submatrix_equiv_self]
  rw [hd_L0, hd_L1, hd_I1, hd_I0]
  have hineq := hPSD hB₀ hX₁ hX₂
  rw [hdet_X2] at hineq
  have hnonneg : 0 ≤ ((H₁ n).det * (H₂ n).det) ^ 2 := sq_nonneg _
  nlinarith

end Schur

section Glue

lemma mem_IShape_iff_G_I (n x y : ℕ) :
    (x, y) ∈ IShape n ↔ (x / 2, y / 2) ∈ G_I n := by
  simp only [IShape, G_I, Finset.mem_product, Finset.mem_range]
  omega

lemma mem_LShape_iff_G_L (n x y : ℕ) :
    (x, y) ∈ LShape n ↔ (x / 2, y / 2) ∈ G_L n := by
  simp only [LShape, G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
  omega

lemma G_I_down (n : ℕ) :
    ∀ x y, (x, y) ∈ G_I n → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G_I n := by
  intro x y h x' hx' y' hy'
  simp only [G_I, Finset.mem_product, Finset.mem_range] at h ⊢
  omega

lemma G_L_down (n : ℕ) :
    ∀ x y, (x, y) ∈ G_L n → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G_L n := by
  intro x y h x' hx' y' hy'
  simp only [G_L, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h ⊢
  by_cases hy2 : y' < n
  · left; omega
  · right; omega

lemma isYoungEven_of_expand2 (R G : Finset (ℕ × ℕ))
    (hRG : ∀ x y, (x, y) ∈ R ↔ (x / 2, y / 2) ∈ G)
    (hG : ∀ x y, (x, y) ∈ G → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G) :
    IsYoungEven R := by
  refine ⟨?_, ?_⟩
  · intro x y h x' hx' y' hy'
    rw [hRG] at h ⊢
    exact hG (x / 2) (y / 2) h (x' / 2) (by omega) (y' / 2) (by omega)
  · intro x y
    rw [hRG, hRG]
    have h1 : (2 * x) / 2 = x := by omega
    have h2 : (2 * x + 1) / 2 = x := by omega
    rw [h1, h2]

lemma numTilings_sq_eq_laplacian_prod (R G : Finset (ℕ × ℕ))
    (hRG : ∀ x y, (x, y) ∈ R ↔ (x / 2, y / 2) ∈ G)
    (hG : ∀ x y, (x, y) ∈ G → ∀ x' ≤ x, ∀ y' ≤ y, (x', y') ∈ G) :
    (numTilings R : ℝ) ^ 2 = (L₀ G).det * (L₁ G).det := by
  have hR : IsYoungEven R := isYoungEven_of_expand2 R G hRG hG
  have hK : (KMat R hR).det = (numTilings R : ℂ) := det_KMat R hR
  have hF := kasteleyn_det_sq_eq_laplacian_prod R G (refEquiv R hR) hRG hG
  change (KMat R hR).det * star (KMat R hR).det = (((L₀ G).det * (L₁ G).det : ℝ) : ℂ) at hF
  rw [hK] at hF
  have hL : (numTilings R : ℂ) * star (numTilings R : ℂ) = (((numTilings R : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_natCast]
    push_cast
    ring
  rw [hL] at hF
  exact Complex.ofReal_injective hF

end Glue

end OMA.MO222565

theorem OMA.solution : type_of% @OMA.S_mo_222565.main := by
  intro n
  by_cases hn : n = 0
  · subst hn
    have h : OMA.S_mo_222565.LShape 0 = OMA.S_mo_222565.IShape 0 := by
      simp [OMA.S_mo_222565.LShape, OMA.S_mo_222565.IShape]
    rw [h]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsqL : (OMA.S_mo_222565.numTilings (OMA.S_mo_222565.LShape n) : ℝ) ^ 2 =
        (OMA.MO222565.L₀ (OMA.MO222565.G_L n)).det * (OMA.MO222565.L₁ (OMA.MO222565.G_L n)).det :=
      OMA.MO222565.numTilings_sq_eq_laplacian_prod _ _
        (OMA.MO222565.mem_LShape_iff_G_L n) (OMA.MO222565.G_L_down n)
    have hsqI : (OMA.S_mo_222565.numTilings (OMA.S_mo_222565.IShape n) : ℝ) ^ 2 =
        (OMA.MO222565.L₀ (OMA.MO222565.G_I n)).det * (OMA.MO222565.L₁ (OMA.MO222565.G_I n)).det :=
      OMA.MO222565.numTilings_sq_eq_laplacian_prod _ _
        (OMA.MO222565.mem_IShape_iff_G_I n) (OMA.MO222565.G_I_down n)
    have hineq : (OMA.MO222565.L₀ (OMA.MO222565.G_L n)).det *
          (OMA.MO222565.L₁ (OMA.MO222565.G_L n)).det ≤
        (OMA.MO222565.L₀ (OMA.MO222565.G_I n)).det *
          (OMA.MO222565.L₁ (OMA.MO222565.G_I n)).det :=
      OMA.MO222565.laplacian_det_ineq n hpos (fun hB h1 h2 =>
        OMA.MO222565.det_mul_det_add_add_le hB h1 h2)
    have hsq : (OMA.S_mo_222565.numTilings (OMA.S_mo_222565.LShape n) : ℝ) ^ 2 ≤
        (OMA.S_mo_222565.numTilings (OMA.S_mo_222565.IShape n) : ℝ) ^ 2 := by
      linarith
    have hnonneg : (0 : ℝ) ≤ (OMA.S_mo_222565.numTilings (OMA.S_mo_222565.IShape n) : ℝ) :=
      Nat.cast_nonneg _
    have hle : (OMA.S_mo_222565.numTilings (OMA.S_mo_222565.LShape n) : ℝ) ≤
        (OMA.S_mo_222565.numTilings (OMA.S_mo_222565.IShape n) : ℝ) := by
      nlinarith
    exact_mod_cast hle
