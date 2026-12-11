import OMAReductions.R_OeisA69191_conjecture_1_R2

/-!
# Integer walk determinants for the prime-sum eigenvalue problem

Remove the loop at index zero. Walks from zero then alternate parity. H1 and
H2 ask for nonsingularity of the two diagonal blocks of the resulting walk
matrix. If both blocks are nonsingular, every eigenvector of the original
matrix is nonzero at coordinate zero. Pairing eigenvectors through the parity
sign matrix then excludes opposite eigenvalues, including zero.

The parity conjugation and cyclic-vector viewpoint appear in @julianibarz's
parent reduction. On the companion conjecture, @perturbedmuffin used an
even-vertex rank criterion and @vick33 tested cyclicity by scalar moments.
This reduction uses both integer principal blocks directly. Credit: @vubui.
-/

namespace OMA.R_OeisA69191_conjecture_1_R2_H1_R1
open Matrix OeisA69191

private lemma root_vector {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {x : ℝ}
    (hx : A.charpoly.IsRoot x) : ∃ v ≠ 0, A.mulVec v = x • v := by
  rw [Polynomial.IsRoot,Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff] at hx
  obtain ⟨v,hv,eqn⟩ := hx
  refine ⟨v,hv,?_⟩
  simpa only [Matrix.sub_mulVec,Matrix.scalar_apply,Matrix.diagonal_const_mulVec,
    sub_eq_zero,eq_comm,Pi.smul_apply,smul_eq_mul] using eqn

private lemma walk_excludes_zero_coordinate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {k : Fin n}
    {W : Matrix (Fin n) (Fin n) ℝ}
    (rows : ∀ i j : Fin n, W i j = ((A-single k k 1)^i.val : Matrix (Fin n) (Fin n) ℝ) k j)
    (cert : W.det ≠ 0) {x : ℝ} {v : Fin n → ℝ}
    (hv : v ≠ 0) (heig : A.mulVec v = x • v) : v k ≠ 0 := by
  intro zero
  let B := A-single k k 1
  have eig : B.mulVec v = x • v := by
    simp [B, Matrix.sub_mulVec, Matrix.single_mulVec_eq, zero, heig]
  have poweig (j : ℕ) : (B^j).mulVec v = x^j • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← Matrix.mulVec_mulVec,eig,Matrix.mulVec_smul,ih,smul_smul,pow_succ,mul_comm]
  apply cert
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  ext i
  change (∑ j, W i j * v j) = 0
  simp only [rows]
  change ((B^i.val).mulVec v) k = 0
  simp [poweig,zero]

private lemma excludes_opposite {n : ℕ} {A D : Matrix (Fin n) (Fin n) ℝ} {k : Fin n}
    (symm : Aᵀ = A) (anti : A*D+D*A = single k k 2)
    {W : Matrix (Fin n) (Fin n) ℝ}
    (rows : ∀ i j : Fin n, W i j = ((A-single k k 1)^i.val : Matrix (Fin n) (Fin n) ℝ) k j)
    (cert : W.det ≠ 0) :
    ∀ x : ℝ, A.charpoly.IsRoot x → ¬ A.charpoly.IsRoot (-x) := by
  intro x hx hn
  obtain ⟨u,hu,eu⟩ := root_vector hx
  obtain ⟨v,hv,ev⟩ := root_vector hn
  have uk := walk_excludes_zero_coordinate rows cert hu eu
  have vk := walk_excludes_zero_coordinate rows cert hv ev
  have move (y : Fin n → ℝ) : dotProduct u (A.mulVec y) = dotProduct (A.mulVec u) y := by
    rw [Matrix.dotProduct_mulVec,← Matrix.vecMul_transpose A u,symm]
  have eqn := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => dotProduct u (M.mulVec v)) anti
  change dotProduct u ((A*D+D*A).mulVec v) = dotProduct u ((single k k 2).mulVec v) at eqn
  rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,dotProduct_add,
    move,eu,ev,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,Matrix.single_mulVec_eq,
    dotProduct_smul,dotProduct_single_one] at eqn
  simp only [smul_eq_mul,neg_mul,add_neg_cancel] at eqn
  exact (mul_ne_zero (mul_ne_zero (by norm_num) vk) uk) eqn.symm

private lemma anticommutator {n : ℕ} (k : Fin n) (hk : k.val = 0) :
    primeMatrix ℝ n * diagonal (fun i : Fin n => if i.val%2 = 0 then (1:ℝ) else -1) + diagonal (fun i : Fin n => if i.val%2 = 0 then (1:ℝ) else -1) * primeMatrix ℝ n = single k k 2 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.single_apply,
    primeMatrix]
  by_cases iz : k = i ∧ k = j
  · obtain ⟨rfl,rfl⟩ := iz
    norm_num [hk]
  · rw [if_neg iz]
    by_cases hp : Nat.Prime (i.val+j.val+2)
    · have odd := hp.eq_two_or_odd
      have nonzero : i.val ≠ 0 ∨ j.val ≠ 0 := by
        by_contra! zero
        exact iz ⟨Fin.ext (hk.trans zero.1.symm), Fin.ext (hk.trans zero.2.symm)⟩
      simp only [if_pos hp,one_mul,mul_one]
      split <;> split <;> norm_num <;> omega
    · simp [hp]

private lemma walk_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (bipartite : ∀ i j : Fin n, i.val%2 = j.val%2 → B i j = 0) (k : Fin n) (hk : k.val = 0) (m : ℕ) (j : Fin n)
    (hne : m%2 ≠ j.val%2) : (B^m) k j = 0 := by
  induction m generalizing j with
  | zero =>
    have hkj : k ≠ j := by rintro rfl; simp [hk] at hne
    simp [hkj]
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : m%2 = i.val%2
    · rw [bipartite i j (by omega),mul_zero]
    · rw [ih i h,zero_mul]

private lemma parity_factor {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ)
    (off : ∀ i j : Fin n, i.val%2 ≠ j.val%2 → W i j = 0) :
    W.det =
    (W.submatrix Subtype.val Subtype.val :
      Matrix {i : Fin n // i.val%2 = 0} {i : Fin n // i.val%2 = 0} ℤ).det *
    (W.submatrix Subtype.val Subtype.val :
      Matrix {i : Fin n // i.val%2 ≠ 0} {i : Fin n // i.val%2 ≠ 0} ℤ).det := by
  let e := Equiv.sumCompl (fun i : Fin n => i.val%2 = 0)
  rw [← Matrix.det_submatrix_equiv_self e W]
  have eqn : W.submatrix e e =
      Matrix.fromBlocks (W.submatrix Subtype.val Subtype.val)
        (W.submatrix Subtype.val Subtype.val) 0
        (W.submatrix Subtype.val Subtype.val) := by
    ext (i | i) (j | j) <;> dsimp [e]
    exact off i.val j.val (by omega)
  rw [eqn,Matrix.det_fromBlocks_zero₂₁]

/-- Even walk lengths evaluated at even vertices. -/
def H1 : Prop := ∀ n : ℕ, ∀ hn : 24 ≤ n,
  let k : Fin n := ⟨0,by omega⟩
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => if (i.val+j.val+2).Prime ∧ i.val+j.val ≠ 0 then 1 else 0
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => (B^i.val) k j
  (W.submatrix Subtype.val Subtype.val :
    Matrix {i : Fin n // i.val%2 = 0} {i : Fin n // i.val%2 = 0} ℤ).det ≠ 0

/-- Odd walk lengths evaluated at odd vertices. -/
def H2 : Prop := ∀ n : ℕ, ∀ hn : 24 ≤ n,
  let k : Fin n := ⟨0,by omega⟩
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => if (i.val+j.val+2).Prime ∧ i.val+j.val ≠ 0 then 1 else 0
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => (B^i.val) k j
  (W.submatrix Subtype.val Subtype.val :
    Matrix {i : Fin n // i.val%2 ≠ 0} {i : Fin n // i.val%2 ≠ 0} ℤ).det ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA69191_conjecture_1_R2.H1 := by
  intro evenBlock oddBlock n hn
  let k : Fin n := ⟨0,by omega⟩
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => if (i.val+j.val+2).Prime ∧ i.val+j.val ≠ 0 then 1 else 0
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => (B^i.val) k j
  have bm : B.map (Int.castRingHom ℝ) = primeMatrix ℝ n-single k k 1 := by
    ext i j
    change (Int.castRingHom ℝ) (if (i.val+j.val+2).Prime ∧ i.val+j.val ≠ 0 then (1:ℤ) else 0) =
      (if (i.val+j.val+2).Prime then (1:ℝ) else 0)-(if k=i ∧ k=j then 1 else 0)
    by_cases ij : k = i ∧ k = j
    · obtain ⟨rfl,rfl⟩ := ij
      norm_num [k]
    · have pos : i.val+j.val ≠ 0 := by
        intro zz
        exact ij ⟨Fin.ext (by dsimp [k]; omega), Fin.ext (by dsimp [k]; omega)⟩
      rw [if_neg ij,sub_zero]
      by_cases hp : (i.val+j.val+2).Prime
      · rw [if_pos ⟨hp,pos⟩,if_pos hp,map_one]
      · rw [if_neg (fun h => hp h.1),if_neg hp,map_zero]
  have same (i j : Fin n) (h : i.val%2 = j.val%2) : B i j = 0 := by
    dsimp [B]
    split
    · rename_i p
      rcases p.1.eq_two_or_odd with two | odd <;> omega
    · rfl
  have nz : W.det ≠ 0 := by
    have factor := parity_factor W (fun i j hij => walk_zero B same k rfl i.val j hij)
    rw [factor]
    exact mul_ne_zero (evenBlock n hn) (oddBlock n hn)
  have rows (i j : Fin n) : (W.map (Int.castRingHom ℝ)) i j =
      ((primeMatrix ℝ n-single k k 1)^i.val : Matrix (Fin n) (Fin n) ℝ) k j := by
    rw [← bm]
    exact congrFun (congrFun (Matrix.map_pow B (Int.castRingHom ℝ) i.val) k) j
  have symm : (primeMatrix ℝ n)ᵀ = primeMatrix ℝ n := by
    ext i j
    simp [OeisA69191.primeMatrix,Nat.add_comm]
  apply excludes_opposite symm (anticommutator k rfl) rows
  change ((Int.castRingHom ℝ).mapMatrix W).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr nz

end OMA.R_OeisA69191_conjecture_1_R2_H1_R1
