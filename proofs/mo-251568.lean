import OMAStatements.S_mo_251568
import Mathlib

open Matrix Finset OMA.S_mo_251568
open scoped Matrix
namespace OMA.X_mo_251568

private def dil {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  fromBlocks 0 X (Matrix.transpose X) 0

private lemma expand {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Sum.elim x y ⬝ᵥ (fromBlocks U X (Matrix.transpose X) V *ᵥ Sum.elim x y) =
      x ⬝ᵥ (U *ᵥ x) + 2*(x ⬝ᵥ (X *ᵥ y)) + y ⬝ᵥ (V *ᵥ y) := by
  rw [fromBlocks_mulVec,sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl,Sum.elim_comp_inr,dotProduct_add,Matrix.dotProduct_transpose_mulVec]
  ring

private lemma bil {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    x ⬝ᵥ (X *ᵥ y) = ∑ i, ∑ j, x i * X i j * y j := by
  simp [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]

private lemma block_iff {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) :
    blockPSD n m X U V ↔ (fromBlocks U X (Matrix.transpose X) V).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hu,hv,h⟩
    refine ⟨Matrix.IsHermitian.fromBlocks (Matrix.ext (by intro i j; exact hu j i))
        (by simp) (Matrix.ext (by intro i j; exact hv j i)),?_⟩
    intro w
    rw [← Sum.elim_comp_inl_inr w]
    simpa only [star_trivial,expand,bil] using h (w ∘ Sum.inl) (w ∘ Sum.inr)
  · rintro ⟨hh,h⟩
    have H := Matrix.isHermitian_fromBlocks_iff.mp hh
    refine ⟨fun i j => (H.1.apply j i),fun i j => (H.2.2.2.apply j i),?_⟩
    intro x y
    simpa only [star_trivial,expand,bil] using h (Sum.elim x y)

private lemma block_trace {n m : ℕ} (A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) :
    A.trace = (∑ i, A.toBlocks₁₁ i i) + ∑ j, A.toBlocks₂₂ j j := by
  simp [Matrix.trace,Matrix.diag,Fintype.sum_sum_type,Matrix.toBlocks₁₁,Matrix.toBlocks₂₂]

private lemma trace_cross {n m : ℕ} (A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (hh : A.IsHermitian) (X : Matrix (Fin n) (Fin m) ℝ) :
    (A * dil X).trace = 2 * ∑ i, ∑ j, A.toBlocks₁₂ i j * X i j := by
  have ht (i : Fin n) (j : Fin m) : A (Sum.inr j) (Sum.inl i) = A (Sum.inl i) (Sum.inr j) := hh.apply _ _
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_sum_type,dil,Matrix.toBlocks₁₂,ht]
  rw [Finset.sum_comm (f := fun j i => A (Sum.inl i) (Sum.inr j) * X i j)]
  ring

private lemma mix {n m : ℕ} {P N : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    (hp : P.PosSemidef) (hn : N.PosSemidef) :
    blockPSD n m (P-N).toBlocks₁₂ (P+N).toBlocks₁₁ (P+N).toBlocks₂₂ := by
  let d : Fin n ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let D := Matrix.diagonal d
  let C := P + D*N*Dᴴ
  have hC : C.PosSemidef := hp.add (hn.mul_mul_conjTranspose_same D)
  apply (block_iff _ _ _).mpr
  convert hC using 1
  ext i j
  cases i with
  | inl i => cases j <;> simp [C,D,d,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₂] <;> ring
  | inr i =>
    cases j with
    | inl j =>
      have ha := hp.isHermitian.apply (Sum.inl j) (Sum.inr i)
      have hb := hn.isHermitian.apply (Sum.inl j) (Sum.inr i)
      simp [C,D,d,Matrix.toBlocks₁₂] at *; linarith
    | inr j => simp [C,D,d,Matrix.toBlocks₂₂]

private lemma trace_product {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A*B).trace := by
  classical
  obtain ⟨k,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ha
  rw [hv,Finset.sum_mul,Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  exact hb.dotProduct_mulVec_nonneg _

end OMA.X_mo_251568
open OMA.X_mo_251568
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_251568.main := by
  classical
  intro n m s t hs
  constructor
  · rintro ⟨X,hm,hx⟩
    change Matrix (Fin n) (Fin m) ℝ at X
    let H := dil X
    have herm : H.IsHermitian := Matrix.IsHermitian.fromBlocks (by simp) (by simp) (by simp)
    let l := herm.eigenvalues
    let O := herm.eigenvectorUnitary
    let F (v : Fin n ⊕ Fin m → ℝ) := Unitary.conjStarAlgAut ℝ _ O (Matrix.diagonal v)
    have FH : H = F l := by simpa [F,l,O,Function.comp_def] using herm.spectral_theorem
    have addF (u v) : F (u+v) = F u + F v := by
      unfold F
      rw [← map_add,Matrix.diagonal_add]; rfl
    have subF (u v) : F (u-v) = F u - F v := by
      unfold F
      rw [← map_sub,Matrix.diagonal_sub]; rfl
    have mulF (u v) : F (u*v) = F u * F v := by
      unfold F
      rw [← map_mul,Matrix.diagonal_mul_diagonal]; rfl
    have oneF : F 1 = 1 := by simp [F]
    have posF (v : Fin n ⊕ Fin m → ℝ) (hv : ∀ k, 0 ≤ v k) : (F v).PosSemidef := by
      exact (Matrix.PosSemidef.diagonal hv).mul_mul_conjTranspose_same O.val
    let p (k) := max (l k) 0
    let q (k) := max (-l k) 0
    let z (k) := if 0 ≤ l k then (1:ℝ) else -1
    have hp := posF p (fun _ => le_max_right _ _)
    have hq := posF q (fun _ => le_max_right _ _)
    have hpq : p-q = l := by funext k; dsimp [p,q]; grind
    have hmul : l*z = p+q := by funext k; dsimp [z,p,q]; split_ifs <;> grind
    have diff : F p - F q = H := by rw [← subF,hpq,← FH]
    let A := F p + F q
    let B := (F z).toBlocks₁₂
    have hplus : (1 + F z).PosSemidef := by
      rw [← oneF,← addF]; apply posF; intro k; dsimp [z]; split_ifs <;> norm_num
    have hminus : (1 - F z).PosSemidef := by
      rw [← oneF,← subF]; apply posF; intro k; dsimp [z]; split_ifs <;> norm_num
    have hZ : (F z).IsHermitian := by simpa using hplus.isHermitian.sub Matrix.isHermitian_one
    have hmix := mix hminus hplus
    have hB : contraction n m B := by
      intro y
      let x : Fin n → ℝ := B *ᵥ y
      have h := hmix.2.2 x y
      have hU (i j : Fin n) : ((1-F z)+(1+F z)).toBlocks₁₁ i j = if i=j then 2 else 0 := by
        change ((1 : Matrix _ _ ℝ) _ _ - _)+(_+_) = _
        simp [Matrix.one_apply]; split_ifs <;> ring
      have hV (i j : Fin m) : ((1-F z)+(1+F z)).toBlocks₂₂ i j = if i=j then 2 else 0 := by
        change ((1 : Matrix _ _ ℝ) _ _ - _)+(_+_) = _
        simp [Matrix.one_apply]; split_ifs <;> ring
      have hX (i j) : ((1-F z)-(1+F z)).toBlocks₁₂ i j = -2 * B i j := by
        change ((1 : Matrix _ _ ℝ) _ _ - _)-(_+_) = _; simp [B,Matrix.one_apply,Matrix.toBlocks₁₂]; ring
      simp_rw [hU,hV,hX] at h
      have hv (i) : ∑ j, x i * (-2 * B i j) * y j = (-2*x i)*x i := by
        dsimp [x,Matrix.mulVec,dotProduct]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      simp_rw [hv] at h
      simp [mul_ite,ite_mul,← Finset.mul_sum,← Finset.sum_mul] at h
      change ∑ i, (x i)^2 ≤ ∑ j, (y j)^2
      simp only [pow_two]
      simp_rw [show ∀ u : ℝ, u*2*u = 2*(u*u) by intro; ring,
        show ∀ u : ℝ, 2*u*u = 2*(u*u) by intro; ring,← Finset.mul_sum] at h
      linarith
    have hdual := hx B hB
    have hpair := trace_cross (F z) hZ X
    have tr : A.trace = 2*(∑ i, ∑ j, X i j * B i j) := by
      calc A.trace = (F (p+q)).trace := by rw [addF]
           _ = (H * F z).trace := by rw [← hmul,mulF,← FH]
           _ = _ := by simpa [H,B,mul_comm] using ((Matrix.trace_mul_comm H (F z)).trans hpair)
    refine ⟨X,A.toBlocks₁₁,A.toBlocks₂₂,hm,?_,?_⟩
    · have h := mix hp hq
      rw [diff] at h
      exact h
    · rw [← block_trace A,tr]; linarith
  · rintro ⟨X,U,V,hm,hb,ht⟩
    change Matrix (Fin n) (Fin m) ℝ at X
    change Matrix (Fin n) (Fin n) ℝ at U
    change Matrix (Fin m) (Fin m) ℝ at V
    let A := Matrix.fromBlocks U X (Matrix.transpose X) V
    have hA : A.PosSemidef := (block_iff U X V).mp hb
    refine ⟨X,hm,?_⟩
    intro B hB
    change Matrix (Fin n) (Fin m) ℝ at B
    have hn : (1 - dil B).PosSemidef := by
      apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      · exact Matrix.isHermitian_one.sub (Matrix.IsHermitian.fromBlocks (by simp) (by simp) (by simp))
      · intro w
        let x := w ∘ Sum.inl
        let y := w ∘ Sum.inr
        have h := hB y
        have h₁ : 0 ≤ ∑ i, (x i-(B *ᵥ y) i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
        have he : w ⬝ᵥ (dil B *ᵥ w) = 2*(x ⬝ᵥ (B *ᵥ y)) := by
          rw [show w = Sum.elim x y from (Sum.elim_comp_inl_inr w).symm]
          simpa [dil] using expand (0 : Matrix _ _ ℝ) B (0 : Matrix _ _ ℝ) x y
        simp only [star_trivial] at *
        rw [he,show w ⬝ᵥ w = x ⬝ᵥ x + y ⬝ᵥ y by
          rw [show w = Sum.elim x y from (Sum.elim_comp_inl_inr w).symm,sumElim_dotProduct_sumElim]]
        simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at h₁
        simp only [dotProduct,← sq] at *
        change (∑ i, ((B *ᵥ y) i)^2) ≤ ∑ j, (y j)^2 at h
        linarith
    have h := trace_product hA hn
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,trace_cross A hA.isHermitian B,block_trace A] at h
    simp [A] at h; linarith
