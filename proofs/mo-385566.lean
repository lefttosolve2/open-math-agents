import OMAStatements.S_mo_385566

/-!
The scalar construction follows Valiant's algebraic branching program
construction and adapts the prior MathProofs ABP Lean work to rational
coefficients. The matrix-valued clause uses a nilpotent shift pencil.
-/

open scoped BigOperators Polynomial
open Matrix

namespace AffinePolynomialPencils

structure ABP (ι : Type) where
  width : ℕ
  depth : ℕ
  layer : Fin depth → Matrix (Fin width) (Fin width) (MvPolynomial ι ℚ)
  affine : ∀ (k : Fin depth) (i j : Fin width), (layer k i j).totalDegree ≤ 1
  source : Fin width
  sink : Fin width

namespace ABP
variable {ι : Type}

/-- The layer matrices extended to all of `ℕ` by the identity. Working with `ℕ`-indexed
transitions instead of `Fin depth`-indexed ones removes every `Fin` coercion from the recursion
below, and padding by the identity is harmless: it is exactly the operation of adding an extra
layer of "do nothing" edges. -/
noncomputable def mat (P : ABP ι) (k : ℕ) :
    Matrix (Fin P.width) (Fin P.width) (MvPolynomial ι ℚ) :=
  if h : k < P.depth then P.layer ⟨k, h⟩ else 1

theorem mat_totalDegree_le (P : ABP ι) (k : ℕ) (i j : Fin P.width) :
    (P.mat k i j).totalDegree ≤ 1 := by
  unfold mat
  split
  · exact P.affine _ _ _
  · rw [Matrix.one_apply]; split <;> simp

/-- `P.run i n` is the ordered product `mat i * mat (i+1) * ... * mat (i+n-1)`: the matrix whose
`(a, b)` entry is the sum over all length-`n` paths from vertex `a` in layer `i` to vertex `b` in
layer `i + n` of the product of the edge labels. -/
noncomputable def run (P : ABP ι) : ℕ → ℕ → Matrix (Fin P.width) (Fin P.width) (MvPolynomial ι ℚ)
  | _, 0 => 1
  | i, (n + 1) => P.mat i * P.run (i + 1) n

@[simp] theorem run_zero (P : ABP ι) (i : ℕ) : P.run i 0 = 1 := rfl

theorem run_succ (P : ABP ι) (i n : ℕ) : P.run i (n + 1) = P.mat i * P.run (i + 1) n := rfl

/-- The polynomial computed by the ABP: the source-to-sink path sum. -/
noncomputable def poly (P : ABP ι) : MvPolynomial ι ℚ := P.run 0 P.depth P.source P.sink

/-- Size counts **vertices**, `(depth + 1) * width`, following arXiv:2308.04599. -/
def size (P : ABP ι) : ℕ := (P.depth + 1) * P.width

/-- Vertices of the layered graph: `(layer index, position in layer)`. -/
abbrev Vtx (P : ABP ι) := Fin (P.depth + 1) × Fin P.width

/-- The weighted adjacency matrix of the whole program. -/
noncomputable def edgeMat (P : ABP ι) : Matrix P.Vtx P.Vtx (MvPolynomial ι ℚ) :=
  Matrix.of fun p q => if (q.1 : ℕ) = (p.1 : ℕ) + 1 then P.mat (p.1 : ℕ) p.2 q.2 else 0

theorem edgeMat_apply (P : ABP ι) (p q : P.Vtx) :
    P.edgeMat p q = if (q.1 : ℕ) = (p.1 : ℕ) + 1 then P.mat (p.1 : ℕ) p.2 q.2 else 0 := rfl

theorem edgeMat_totalDegree_le (P : ABP ι) (p q : P.Vtx) :
    (P.edgeMat p q).totalDegree ≤ 1 := by
  rw [edgeMat_apply]
  split
  · exact P.mat_totalDegree_le _ _ _
  · simp

/-- `N ^ r` counts paths of length exactly `r`. -/
theorem edgeMat_pow_apply (P : ABP ι) (r : ℕ) : ∀ (p q : P.Vtx),
    (P.edgeMat ^ r) p q =
      if (q.1 : ℕ) = (p.1 : ℕ) + r then P.run (p.1 : ℕ) r p.2 q.2 else 0 := by
  induction r with
  | zero =>
      intro p q
      rw [pow_zero]
      simp only [run_zero, Nat.add_zero, Matrix.one_apply, Prod.ext_iff, Fin.ext_iff]
      by_cases h1 : (p.1 : ℕ) = (q.1 : ℕ)
      · by_cases h2 : (p.2 : ℕ) = (q.2 : ℕ)
        · rw [if_pos ⟨h1, h2⟩, if_pos h1.symm, if_pos h2]
        · rw [if_neg (by tauto), if_pos h1.symm, if_neg h2]
      · rw [if_neg (by tauto), if_neg (fun h => h1 h.symm)]
  | succ r ih =>
      intro p q
      rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hi : (p.1 : ℕ) + 1 < P.depth + 1
      · have hval : ∀ c : Fin P.width,
            ((((⟨(p.1 : ℕ) + 1, hi⟩ : Fin (P.depth + 1)), c) : P.Vtx).1 : ℕ) = (p.1 : ℕ) + 1 :=
          fun _ => rfl
        rw [Finset.sum_eq_single (⟨(p.1 : ℕ) + 1, hi⟩ : Fin (P.depth + 1))]
        · by_cases hq : (q.1 : ℕ) = (p.1 : ℕ) + (r + 1)
          · rw [if_pos hq, run_succ, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [edgeMat_apply, ih, if_pos rfl, if_pos (by rw [hval c]; omega)]
          · rw [if_neg hq]
            refine Finset.sum_eq_zero fun c _ => ?_
            rw [ih, if_neg (by rw [hval c]; omega), mul_zero]
        · intro k _ hk
          refine Finset.sum_eq_zero fun c _ => ?_
          rw [edgeMat_apply, if_neg (fun h => hk (Fin.ext h)), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hpd : (p.1 : ℕ) = P.depth := by have := p.1.isLt; omega
        have hqd : (q.1 : ℕ) < P.depth + 1 := q.1.isLt
        rw [if_neg (by omega)]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
        rw [edgeMat_apply, if_neg (by have := k.isLt; omega), zero_mul]

/-- There are no paths of length `depth + 1`: the graph is layered with `depth + 1` layers. -/
theorem edgeMat_pow_top (P : ABP ι) : P.edgeMat ^ (P.depth + 1) = 0 := by
  ext p q
  rw [edgeMat_pow_apply, Matrix.zero_apply, if_neg]
  have := q.1.isLt
  omega

/-- `1 - N`: the matrix whose determinant will be `P.poly` after one row is replaced. -/
noncomputable def valiantMat (P : ABP ι) : Matrix P.Vtx P.Vtx (MvPolynomial ι ℚ) :=
  1 - P.edgeMat

/-- `∑_{r ≤ depth} N ^ r`: the matrix of all path sums. -/
noncomputable def pathMat (P : ABP ι) : Matrix P.Vtx P.Vtx (MvPolynomial ι ℚ) :=
  ∑ r ∈ Finset.range (P.depth + 1), P.edgeMat ^ r

theorem valiantMat_mul_pathMat (P : ABP ι) : P.valiantMat * P.pathMat = 1 := by
  rw [valiantMat, pathMat, mul_neg_geom_sum, edgeMat_pow_top, sub_zero]

theorem valiantMat_totalDegree_le (P : ABP ι) (p q : P.Vtx) :
    (P.valiantMat p q).totalDegree ≤ 1 := by
  rw [valiantMat, Matrix.sub_apply]
  refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
  have h1 : ((1 : Matrix P.Vtx P.Vtx (MvPolynomial ι ℚ)) p q).totalDegree ≤ 1 := by
    rw [Matrix.one_apply]; split <;> simp
  have h2 := P.edgeMat_totalDegree_le p q
  omega

/-- The vertex set has `(depth + 1) * width` elements, in the layer-major order
`(layer, vertex) ↦ vertex + width * layer`. -/
def vtxEquiv (P : ABP ι) : P.Vtx ≃ Fin ((P.depth + 1) * P.width) := finProdFinEquiv

/-- `1 - N` is unipotent: in layer-major order it is upper triangular with `1`s on the diagonal,
since an edge only ever goes from a layer to the next one. -/
theorem valiantMat_det (P : ABP ι) : P.valiantMat.det = 1 := by
  rw [← Matrix.det_reindex_self P.vtxEquiv P.valiantMat, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun p _ => ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, valiantMat, Matrix.sub_apply,
      Matrix.one_apply_eq, edgeMat_apply, if_neg (by omega), sub_zero]
  · intro p q hqp
    have hlt : (q : ℕ) < (p : ℕ) := hqp
    have hdiv : (q : ℕ) / P.width ≤ (p : ℕ) / P.width := Nat.div_le_div_right (le_of_lt hlt)
    have e1 : ((P.vtxEquiv.symm p).1 : ℕ) = (p : ℕ) / P.width := rfl
    have e2 : ((P.vtxEquiv.symm q).1 : ℕ) = (q : ℕ) / P.width := rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, valiantMat, Matrix.sub_apply,
      Matrix.one_apply, if_neg, edgeMat_apply, if_neg, sub_zero]
    · rw [e1, e2]; omega
    · intro h
      have hpq : p = q := P.vtxEquiv.symm.injective h
      subst hpq
      omega

/-- The source vertex, in layer `0`. -/
def srcVtx (P : ABP ι) : P.Vtx := (⟨0, Nat.succ_pos _⟩, P.source)

/-- The sink vertex, in layer `depth`. -/
def snkVtx (P : ABP ι) : P.Vtx := (⟨P.depth, Nat.lt_succ_self _⟩, P.sink)

/-- Since `det (1 - N) = 1`, the geometric series is literally the adjugate. -/
theorem adjugate_valiantMat (P : ABP ι) : P.valiantMat.adjugate = P.pathMat := by
  calc P.valiantMat.adjugate
      = P.valiantMat.adjugate * (P.valiantMat * P.pathMat) := by
        rw [valiantMat_mul_pathMat, mul_one]
    _ = (P.valiantMat.adjugate * P.valiantMat) * P.pathMat := by rw [mul_assoc]
    _ = P.pathMat := by rw [Matrix.adjugate_mul, valiantMat_det, one_smul, one_mul]

/-- The source-to-sink entry of the path matrix is the polynomial computed: only the length-`depth`
term of the geometric series connects layer `0` to layer `depth`. -/
theorem pathMat_src_snk (P : ABP ι) : P.pathMat P.srcVtx P.snkVtx = P.poly := by
  have hs : (P.srcVtx.1 : ℕ) = 0 := rfl
  have ht : (P.snkVtx.1 : ℕ) = P.depth := rfl
  rw [pathMat, Matrix.sum_apply, Finset.sum_eq_single P.depth]
  · rw [edgeMat_pow_apply, if_pos (by omega)]
    rfl
  · intro r _ hr
    rw [edgeMat_pow_apply, if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

theorem hasDetRep_of_abp (P : ABP ι) :
    ∃ L : Matrix (Fin ((P.depth + 1) * P.width)) (Fin ((P.depth + 1) * P.width))
        (MvPolynomial ι ℚ),
      (∀ i j, (L i j).totalDegree ≤ 1) ∧ L.det = P.poly := by
  refine ⟨Matrix.reindex P.vtxEquiv P.vtxEquiv
      (P.valiantMat.updateRow P.snkVtx (Pi.single P.srcVtx 1)), ?_, ?_⟩
  · intro i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.updateRow_apply]
    split
    · rw [Pi.single_apply]; split <;> simp
    · exact P.valiantMat_totalDegree_le _ _
  · rw [Matrix.det_reindex_self, ← Matrix.adjugate_apply, adjugate_valiantMat,
      pathMat_src_snk]

end ABP

namespace ABP
variable {ι : Type}

theorem run_snoc (P : ABP ι) (n : ℕ) : ∀ i, P.run i (n + 1) = P.run i n * P.mat (i + n) := by
  induction n with
  | zero => intro i; simp [run_succ]
  | succ n ih =>
      intro i
      rw [run_succ, ih (i + 1), ← mul_assoc, ← run_succ,
        show i + 1 + n = i + (n + 1) from by omega]

/-- A run through consecutive **diagonal** layers is diagonal, carrying the products along each
lane. This is the whole reason the caterpillar works: the `k` lanes never interact. -/
theorem run_caterpillar (P : ABP ι) (D : ℕ) (Y : Fin P.width → ℕ → MvPolynomial ι ℚ)
    (hm : ∀ a, a < D → P.mat (1 + a) = Matrix.diagonal (fun i => Y i a)) :
    ∀ (m a : ℕ), a + m ≤ D →
      P.run (1 + a) m = Matrix.diagonal (fun i => ∏ s ∈ Finset.range m, Y i (a + s)) := by
  intro m
  induction m with
  | zero => intro a _; simp
  | succ m ih =>
      intro a ha
      rw [run_succ, hm a (by omega), show 1 + a + 1 = 1 + (a + 1) from by omega,
        ih (a + 1) (by omega), Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [Finset.prod_range_succ' (fun s => Y i (a + s)) m, Nat.add_zero, mul_comm (Y i a)]
      congr 1
      exact Finset.prod_congr rfl fun s _ => by congr 1; omega

/-- **Split, run diagonally, merge**: any ABP with this layer pattern computes `∑_i ∏_s Y i s`.
Stated for an abstract `P` with hypotheses on `P.mat` so that every matrix in the proof lives at
the single type `Matrix (Fin P.width) (Fin P.width) _`. -/
theorem poly_caterpillar (P : ABP ι) (D : ℕ) (Y : Fin P.width → ℕ → MvPolynomial ι ℚ)
    (hd : P.depth = D + 2)
    (h0 : P.mat 0 = Matrix.of (fun (a : Fin P.width) (_ : Fin P.width) =>
      if a.val = 0 then 1 else 0))
    (hl : P.mat (D + 1) = Matrix.of (fun (_ : Fin P.width) (b : Fin P.width) =>
      if b.val = 0 then 1 else 0))
    (hm : ∀ a, a < D → P.mat (1 + a) = Matrix.diagonal (fun i => Y i a))
    (hs : (P.source : ℕ) = 0) (ht : (P.sink : ℕ) = 0) :
    P.poly = ∑ i, ∏ s ∈ Finset.range D, Y i s := by
  have hrun : P.run 1 D = Matrix.diagonal (fun i => ∏ s ∈ Finset.range D, Y i s) := by
    simpa using P.run_caterpillar D Y hm D 0 (by omega)
  unfold poly
  rw [hd, show D + 2 = D + 1 + 1 from rfl, run_succ, run_snoc, hrun, h0,
    show (0 : ℕ) + 1 + D = D + 1 from by omega, hl, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.of_apply, hs, ht]
  simp

end ABP

variable {ι : Type}

/-- The layers of the caterpillar: split, then `D` diagonal layers, then merge. -/
noncomputable def sopLayer (k D : ℕ) (Y : Fin k → ℕ → MvPolynomial ι ℚ)
    (j : Fin (D + 2)) : Matrix (Fin k) (Fin k) (MvPolynomial ι ℚ) :=
  if (j : ℕ) = 0 then Matrix.of (fun a _ => if (a : ℕ) = 0 then 1 else 0)
  else if (j : ℕ) = D + 1 then Matrix.of (fun _ b => if (b : ℕ) = 0 then 1 else 0)
  else Matrix.diagonal (fun i => Y i ((j : ℕ) - 1))

/-- The caterpillar ABP: width `k`, depth `D + 2`, size `(D + 3) k`. -/
noncomputable def sopABP (k D : ℕ) (Y : Fin k → ℕ → MvPolynomial ι ℚ)
    (hY : ∀ i s, (Y i s).totalDegree ≤ 1) (hk : 0 < k) : ABP ι where
  width := k
  depth := D + 2
  layer := sopLayer k D Y
  affine := by
    intro j a b
    unfold sopLayer
    split
    · simp only [Matrix.of_apply]; split <;> simp
    · split
      · simp only [Matrix.of_apply]; split <;> simp
      · rw [Matrix.diagonal_apply]
        split
        · exact hY _ _
        · simp
  source := ⟨0, hk⟩
  sink := ⟨0, hk⟩

theorem sopABP_poly (k D : ℕ) (Y : Fin k → ℕ → MvPolynomial ι ℚ)
    (hY : ∀ i s, (Y i s).totalDegree ≤ 1) (hk : 0 < k) :
    (sopABP k D Y hY hk).poly = ∑ i, ∏ s ∈ Finset.range D, Y i s := by
  refine ABP.poly_caterpillar (sopABP k D Y hY hk) D Y rfl ?_ ?_ ?_ rfl rfl
  · change (if h : (0 : ℕ) < D + 2 then sopLayer k D Y ⟨0, h⟩ else 1) = _
    rw [dif_pos (show (0 : ℕ) < D + 2 by omega)]
    unfold sopLayer
    rw [if_pos rfl]
    rfl
  · change (if h : D + 1 < D + 2 then sopLayer k D Y ⟨D + 1, h⟩ else 1) = _
    rw [dif_pos (show D + 1 < D + 2 by omega)]
    unfold sopLayer
    rw [if_neg (by simp), if_pos (by simp)]
    rfl
  · intro a ha
    change (if h : 1 + a < D + 2 then sopLayer k D Y ⟨1 + a, h⟩ else 1) = _
    rw [dif_pos (show 1 + a < D + 2 by omega)]
    unfold sopLayer
    rw [if_neg (by simp), if_neg (by simp; omega)]
    congr 1
    funext i
    congr 1
    simp

/-- The ABP computing the zero polynomial: one edge, labelled `0`. Needed because the empty sum
of products has `k = 0` lanes, and an ABP must have a source. -/
noncomputable def zeroABP (ι : Type) : ABP ι where
  width := 1
  depth := 1
  layer := fun _ => 0
  affine := by intro k i j; simp
  source := ⟨0, Nat.one_pos⟩
  sink := ⟨0, Nat.one_pos⟩

theorem zeroABP_poly : (zeroABP ι).poly = 0 := by
  change (zeroABP ι).run 0 1 ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ = 0
  rw [ABP.run_succ, ABP.run_zero, mul_one]
  change (if h : (0 : ℕ) < 1 then (0 : Matrix (Fin 1) (Fin 1) (MvPolynomial ι ℚ)) else 1)
      ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩ = 0
  rw [dif_pos (show (0 : ℕ) < 1 by omega)]
  rfl

/-- `f` is a sum of `k` products of `D` affine-linear forms. The second clause (`Y i s = 1` past
index `D`) is what makes padding two families to a common length free. -/
def SumOfProducts (f : MvPolynomial ι ℚ) : Prop :=
  ∃ (k D : ℕ) (Y : Fin k → ℕ → MvPolynomial ι ℚ),
    (∀ i s, (Y i s).totalDegree ≤ 1) ∧
    (∀ i s, D ≤ s → Y i s = 1) ∧
    f = ∑ i, ∏ s ∈ Finset.range D, Y i s

theorem prod_range_pad {g : ℕ → MvPolynomial ι ℚ} {D D' : ℕ} (h : D ≤ D')
    (h1 : ∀ s, D ≤ s → g s = 1) :
    ∏ s ∈ Finset.range D', g s = ∏ s ∈ Finset.range D, g s :=
  (Finset.prod_subset
    (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) h))
    (fun x _ hnx => h1 x (Nat.le_of_not_lt (by simpa using hnx)))).symm

/-- **Every polynomial is a sum of products of affine forms.** -/
theorem sumOfProducts_all (f : MvPolynomial ι ℚ) : SumOfProducts f := by
  refine MvPolynomial.induction_on f ?_ ?_ ?_
  · intro a
    refine ⟨1, 1, fun _ s => if s = 0 then MvPolynomial.C a else 1, ?_, ?_, ?_⟩
    · intro i s; dsimp only; split <;> simp
    · intro i s hs; dsimp only; rw [if_neg (by omega)]
    · simp
  · rintro p q ⟨kp, Dp, Yp, hYp1, hYp2, hpe⟩ ⟨kq, Dq, Yq, hYq1, hYq2, hqe⟩
    refine ⟨kp + kq, max Dp Dq, Fin.addCases Yp Yq, ?_, ?_, ?_⟩
    · refine Fin.addCases (fun i s => ?_) (fun i s => ?_)
      · simp only [Fin.addCases_left]; exact hYp1 i s
      · simp only [Fin.addCases_right]; exact hYq1 i s
    · refine Fin.addCases (fun i s hs => ?_) (fun i s hs => ?_)
      · simp only [Fin.addCases_left]
        exact hYp2 i s (le_trans (le_max_left _ _) hs)
      · simp only [Fin.addCases_right]
        exact hYq2 i s (le_trans (le_max_right _ _) hs)
    · rw [hpe, hqe, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.addCases_left]
        exact (prod_range_pad (g := Yp i) (D := Dp) (D' := max Dp Dq)
          (le_max_left _ _) (fun s hs => hYp2 i s hs)).symm
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.addCases_right]
        exact (prod_range_pad (g := Yq i) (D := Dq) (D' := max Dp Dq)
          (le_max_right _ _) (fun s hs => hYq2 i s hs)).symm
  · rintro p n ⟨k, D, Y, hY1, hY2, hpe⟩
    refine ⟨k, D + 1, fun i s => if s = D then MvPolynomial.X n else Y i s, ?_, ?_, ?_⟩
    · intro i s; dsimp only; split
      · simp [MvPolynomial.totalDegree_X]
      · exact hY1 i s
    · intro i s hs; dsimp only; rw [if_neg (by omega)]; exact hY2 i s (by omega)
    · rw [hpe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_range_succ]
      dsimp only
      rw [if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun s hs => ?_
      rw [if_neg (by simp only [Finset.mem_range] at hs; omega)]

/-- Every polynomial is computed by some ABP. -/
def AbpUniversal : Prop := ∀ {ι : Type} (f : MvPolynomial ι ℚ), ∃ P : ABP ι, P.poly = f

/-- **ABPs are universal.** -/
theorem abpUniversal : AbpUniversal := by
  intro ι f
  obtain ⟨k, D, Y, hY1, hY2, hfe⟩ := sumOfProducts_all f
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact ⟨zeroABP ι, by rw [zeroABP_poly, hfe]; simp⟩
  · exact ⟨sopABP k D Y hY1 hk, by rw [sopABP_poly, ← hfe]⟩

theorem det_representation (n : ℕ) (p : MvPolynomial (Fin n) ℚ) :
    ∃ (m : ℕ) (L : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℚ)),
      (∀ i j, (L i j).totalDegree ≤ 1) ∧ L.det = p := by
  obtain ⟨P, hP⟩ := abpUniversal p
  obtain ⟨L, hdegree, hdet⟩ := P.hasDetRep_of_abp
  exact ⟨_, L, hdegree, hdet.trans hP⟩

end AffinePolynomialPencils

open scoped BigOperators Polynomial
open Matrix

universe u

namespace AffinePolynomialPencils

private noncomputable def shift {R : Type u} [Ring R] (d n : ℕ) :
    Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X] :=
  fun i j => if j.1.val = i.1.val + 1 ∧ i.2 = j.2 then Polynomial.X else 0

private theorem shift_pow {R : Type u} [Ring R] {d n : ℕ} (r : ℕ)
    (i j : Fin (d + 1) × Fin n) :
    (shift (R := R) d n ^ r) i j =
      if j.1.val = i.1.val + r ∧ i.2 = j.2 then Polynomial.X ^ r else 0 := by
  induction r generalizing i j with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
      by_cases h : i = j
      · subst j
        simp
      · have h' : ¬ (j.1.val = i.1.val ∧ i.2 = j.2) := by
          rintro ⟨h1, h2⟩
          exact h (Prod.ext (Fin.ext h1.symm) h2)
        simp [h, h']
  | succ r ih =>
      rw [pow_succ', Matrix.mul_apply]
      by_cases h : i.1.val + 1 < d + 1
      · let k : Fin (d + 1) × Fin n := (⟨i.1.val + 1, h⟩, i.2)
        rw [Finset.sum_eq_single k]
        · have hstep : shift (R := R) d n i k = Polynomial.X := by
            simp [shift, k]
          have hiff : (j.1.val = k.1.val + r ∧ k.2 = j.2) ↔
              (j.1.val = i.1.val + (r + 1) ∧ i.2 = j.2) := by
            change (j.1.val = i.1.val + 1 + r ∧ i.2 = j.2) ↔
              (j.1.val = i.1.val + (r + 1) ∧ i.2 = j.2)
            omega
          rw [hstep, ih]
          by_cases hx : j.1.val = i.1.val + (r + 1) ∧ i.2 = j.2
          · rw [if_pos (hiff.mpr hx), if_pos hx, pow_succ']
          · rw [if_neg (fun hq => hx (hiff.mp hq)), if_neg hx, mul_zero]
        · intro k' _ hneq
          have hzero : shift (R := R) d n i k' = 0 := by
            have h' : ¬ (k'.1.val = i.1.val + 1 ∧ i.2 = k'.2) := by
              rintro ⟨h1, h2⟩
              exact hneq (Prod.ext (Fin.ext h1) h2.symm)
            simp [shift, h']
          rw [hzero, zero_mul]
        · simp
      · rw [if_neg (fun hh => by have := j.1.isLt; omega)]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk : k.1.val ≠ i.1.val + 1 := by have := k.1.isLt; omega
        simp [shift, hk]

private theorem shift_nilpotent {R : Type u} [Ring R] (d n : ℕ) :
    shift (R := R) d n ^ (d + 1) = 0 := by
  ext i j
  rw [shift_pow, Matrix.zero_apply, if_neg]
  intro h
  have := j.1.isLt
  omega

private noncomputable def geom {R : Type u} [Ring R] (d n : ℕ) :
    Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X] :=
  ∑ r ∈ Finset.range (d + 1), shift d n ^ r

private theorem geom_first {R : Type u} [Ring R] {d n : ℕ}
    (i : Fin n) (k : Fin (d + 1) × Fin n) :
    geom (R := R) d n (0,i) k =
      if i = k.2 then Polynomial.X ^ k.1.val else 0 := by
  rw [geom, Matrix.sum_apply, Finset.sum_eq_single k.1.val]
  · rw [shift_pow]
    simp
  · intro r _ hr
    rw [shift_pow, if_neg]
    intro h
    exact hr (by simpa using h.1.symm)
  · intro h
    exact False.elim (h (Finset.mem_range.mpr k.1.isLt))

end AffinePolynomialPencils


namespace AffinePolynomialPencils

theorem matrix_linearization (R : Type u) [Ring R] (n : ℕ)
    (P : Matrix (Fin n) (Fin n) R[X]) :
    ∃ (d : ℕ)
      (B : Matrix (Fin n) (Fin (d + 1) × Fin n) R[X])
      (C : Matrix (Fin (d + 1) × Fin n) (Fin n) R[X])
      (D E : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X]),
      (∀ i j, (B i j).natDegree ≤ 1) ∧
      (∀ i j, (C i j).natDegree ≤ 1) ∧
      (∀ i j, (D i j).natDegree ≤ 1) ∧
      D * E = 1 ∧ E * D = 1 ∧ -(B * E * C) = P := by
  classical
  let d := Finset.univ.sup (fun p : Fin n × Fin n => (P p.1 p.2).natDegree)
  let H := Fin (d + 1) × Fin n
  let B : Matrix (Fin n) H R[X] := fun i p => if p = (0,i) then 1 else 0
  let C : Matrix H (Fin n) R[X] := fun p j => Polynomial.C ((P p.2 j).coeff p.1.val)
  let D : Matrix H H R[X] := 1 - shift d n
  let E : Matrix H H R[X] := geom d n
  refine ⟨d, -B, C, D, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    change (-(B i j)).natDegree ≤ 1
    rw [Polynomial.natDegree_neg]
    unfold B
    split <;> simp
  · intro i j
    simp [C]
  · intro i j
    change (((1 : Matrix H H R[X]) i j) - shift d n i j).natDegree ≤ 1
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · rw [Matrix.one_apply]
      split <;> simp
    · unfold shift
      split <;> simp [Polynomial.natDegree_X_le]
  · change (1 - shift d n) * geom d n = 1
    rw [geom, mul_neg_geom_sum, shift_nilpotent, sub_zero]
  · change geom d n * (1 - shift d n) = 1
    rw [geom, geom_sum_mul_neg, shift_nilpotent, sub_zero]
  · rw [Matrix.neg_mul, Matrix.neg_mul, neg_neg]
    have hBE (i : Fin n) (q : H) : (B * E) i q = E (0,i) q := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (0,i)]
      · simp [B]
      · intro p _ hp
        simp [B,hp]
      · simp
    apply Matrix.ext
    intro i j
    have hd : (P i j).natDegree < d + 1 := by
      apply Nat.lt_succ_of_le
      unfold d
      exact Finset.le_sup (f := fun p : Fin n × Fin n => (P p.1 p.2).natDegree)
        (b := (i,j)) (Finset.mem_univ _)
    calc
      (B * E * C) i j =
          ∑ r : Fin (d + 1), Polynomial.X ^ r.val * Polynomial.C ((P i j).coeff r.val) := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [hBE]
          change geom d n (0,i) (r,i) * _ = _
          rw [geom_first, if_pos rfl]
        · intro k _ hki
          rw [hBE]
          change geom d n (0,i) (r,k) * _ = _
          rw [geom_first, if_neg hki.symm, zero_mul]
        · simp
      _ = P i j := by
        simp_rw [Polynomial.X_pow_mul_C]
        exact (Fin.sum_univ_eq_sum_range
          (fun r : ℕ => Polynomial.C ((P i j).coeff r) * Polynomial.X ^ r) (d + 1)).trans
          (Polynomial.as_sum_range_C_mul_X_pow' (P i j) hd).symm

end AffinePolynomialPencils

theorem OMA.solution : type_of% @OMA.S_mo_385566.main := by
  exact ⟨AffinePolynomialPencils.det_representation, AffinePolynomialPencils.matrix_linearization⟩
