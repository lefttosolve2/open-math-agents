import RationalProfile
open Matrix
namespace TriLower

/-- For an integral symmetric Gram matrix, the determinant clears the square of
a scalar product with a unit vector in the dual lattice. -/
theorem border_square {m : Type*} [Fintype m] [DecidableEq m]
    (G : Matrix m m ℤ) (w u : m → ℤ) (M : Matrix m m ℝ)
    (castG : G.map (fun z : ℤ => (z : ℝ))=M) (sym : Mᵀ=M)
    (nz : M.det≠0) (x : m → ℝ) (mx : M *ᵥ x=fun i=>(w i : ℝ))
    (unit : (fun i=>(w i : ℝ)) ⬝ᵥ x=1) :
    ∃ z : ℤ, (G.det : ℝ)*((fun i=>(u i : ℝ)) ⬝ᵥ x)^2=z := by
  classical
  let C : Matrix m (Fin 2) ℤ := fun i j => if j=0 then w i else u i
  let D : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i=0 ∧ j=0 then 1 else 0
  let CR := C.map (fun z : ℤ => (z : ℝ))
  let DR := D.map (fun z : ℤ => (z : ℝ))
  let K := Matrix.fromBlocks G C Cᵀ D
  have castK : (K.det : ℝ)=(Matrix.fromBlocks M CR CRᵀ DR).det := by
    rw [Int.cast_det,←castG]
    congr 1
    ext i j
    cases i <;> cases j <;> rfl
  let := (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr nz)).invertible
  let A := (⅟M)
  have invsym : Aᵀ=A := by
    dsimp [A]
    rw [Matrix.invOf_eq_nonsing_inv,Matrix.transpose_nonsing_inv,sym]
  have Ax : A *ᵥ (fun i=>(w i : ℝ))=x := by
    rw [←mx,Matrix.mulVec_mulVec,show A*M=1 from invOf_mul_self _,Matrix.one_mulVec]
  let H := CRᵀ*A*CR
  have hsym : Hᵀ=H := by
    dsimp [H]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,invsym,Matrix.mul_assoc]
  have col0 : CR.col 0=fun i=>(w i : ℝ) := by funext i; change ((if (0:Fin 2)=0 then w i else u i : ℤ):ℝ)=_; simp
  have val (i : Fin 2) : H i 0 = CR.col i ⬝ᵥ x := by
    dsimp [H]
    rw [Matrix.mul_assoc]
    change (CR.col i ⬝ᵥ (A *ᵥ CR.col 0))=_
    rw [col0,Ax]
  have uu : CR.col 1=fun i=>(u i : ℝ) := by funext i; change ((if (1:Fin 2)=0 then w i else u i : ℤ):ℝ)=_; simp
  have h00 : H 0 0=1 := by rw [val,col0,unit]
  have h10 : H 1 0=(fun i=>(u i : ℝ)) ⬝ᵥ x := by rw [val,uu]
  have h01 : H 0 1=(fun i=>(u i : ℝ)) ⬝ᵥ x := by
    have e := congrArg (fun Z : Matrix (Fin 2) (Fin 2) ℝ => Z 1 0) hsym
    exact e.trans h10
  have determ : (DR-H).det= -((fun i=>(u i : ℝ)) ⬝ᵥ x)^2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply,h00,h01,h10]
    have d00 : DR 0 0=1 := by change ((if (0:Fin 2)=0 ∧ (0:Fin 2)=0 then 1 else 0 : ℤ):ℝ)=_; simp
    have d01 : DR 0 1=0 := by change ((if (0:Fin 2)=0 ∧ (1:Fin 2)=0 then 1 else 0 : ℤ):ℝ)=_; simp
    have d10 : DR 1 0=0 := by change ((if (1:Fin 2)=0 ∧ (0:Fin 2)=0 then 1 else 0 : ℤ):ℝ)=_; simp
    rw [d00,d01,d10]; ring
  rw [Matrix.det_fromBlocks₁₁ M CR CRᵀ DR,show CRᵀ*⅟M*CR=H from rfl,determ] at castK
  refine ⟨-K.det,?_⟩
  have cd : (G.det : ℝ)=M.det := (Int.cast_det G).trans (congrArg Matrix.det castG)
  rw [Int.cast_neg,cd,castK]
  ring

end TriLower
