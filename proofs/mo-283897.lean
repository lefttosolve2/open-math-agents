import OMAStatements.S_mo_283897
import Mathlib
open OMA.S_mo_283897 Matrix
private theorem red_mul {n k m} (A : Mat n k R) (B : Mat k m R) : red (A * B) = red A * red B := Matrix.map_mul
private theorem red_one {n} : red (1 : Mat n n R) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
private theorem red_add {n m} (A B : Mat n m R) : red (A+B) = red A + red B := Matrix.ext fun i j => map_add PowerSeries.constantCoeff (A i j) (B i j)
private theorem red_sub {n m} (A B : Mat n m R) : red (A-B) = red A - red B := Matrix.ext fun i j => map_sub PowerSeries.constantCoeff (A i j) (B i j)
private theorem red_tr {n m} (A : Mat n m R) : red A.transpose = (red A).transpose := rfl
private theorem red_det {n} (A : Mat n n R) : PowerSeries.constantCoeff A.det = (red A).det := RingHom.map_det _ _
private theorem factor {n k} {A B : Mat n k R} (h : cols A ⊆ cols B) : ∃ C : Mat k k R, A = B * C := by
  classical
  have hc (j : Fin k) : A.mulVec (Pi.single j 1) ∈ cols B := h ⟨_, rfl⟩
  choose v hv using hc
  refine ⟨fun i j => v j i, ?_⟩
  apply Matrix.ext; intro i j
  have hh := congrFun (hv j) i
  change A i j = ∑ x, B i x * v j x
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hh.symm
private theorem same_cols {n k} (B : Mat n k R) (C : Mat k k R) (hc : IsUnit C.det) : cols (B*C) = cols B := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,Matrix.mulVec_mulVec _ _ _⟩
  · rintro ⟨v,rfl⟩
    refine ⟨C⁻¹.mulVec v, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv C hc, Matrix.mul_one]
private theorem extendFrame {n k} (X Y : Mat n k R) (L : Mat k n R) (hl : L*X=1)
    (hG : X.transpose * X = Y.transpose * Y) (he : red X = red Y) : ∃ U : Mat n n R, Special U ∧ U*X=Y := by
  classical
  let M := X+Y
  let D := Y-X
  let B := (L*M)⁻¹ * L
  have rm : red (L*M) = (1+1 : Mat k k ℂ) := by
    have h := congrArg red hl
    rw [red_mul,red_one] at h
    simp only [M,red_mul,red_add,← he,Matrix.mul_add,h]
  have hm : IsUnit (L*M).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff,red_det,rm]
    have h : (1+1 : Mat k k ℂ) = (2:ℂ) • 1 := by simp [two_smul]
    rw [h, Matrix.det_smul,Matrix.det_one,mul_one]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℂ) ≠ 0)).pow _
  have bm : B*M=1 := by simp only [B, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hm]
  have skew : D.transpose*M = -(M.transpose*D) := by
    simp only [D,M,Matrix.transpose_sub,Matrix.transpose_add,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,hG]
    abel
  let S := D*B - B.transpose*D.transpose + B.transpose*(D.transpose*M)*B
  have sm : S*M=D := by simp only [S, Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,bm,Matrix.mul_one]; abel
  have st : S.transpose = -S := by
    simp only [S,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_transpose]
    rw [skew]; simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]; abel
  have rd : red D = 0 := by simp [D,red_sub,he]
  have rs : red S = 0 := by simp [S,red_add,red_sub,red_mul,red_tr,rd]
  let A := 1-S
  let H := 1+S
  have atH : A.transpose=H := by simp [A,H,st]
  have htA : H.transpose=A := by simp [A,H,st,sub_eq_add_neg]
  have ha : IsUnit A.det := by rw [PowerSeries.isUnit_iff_constantCoeff,red_det]; simp [A,red_sub,red_one,rs]
  have hh : H.det=A.det := by rw [← atH, Matrix.det_transpose]
  have hu : IsUnit H.det := hh.symm ▸ ha
  have ah : A*H=H*A := by simp only [A,H,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]; abel
  have comm : H*A⁻¹=A⁻¹*H := by calc
    H*A⁻¹ = (A⁻¹*A)*H*A⁻¹ := by rw [Matrix.nonsing_inv_mul A ha,Matrix.one_mul]
    _ = A⁻¹*(H*A)*A⁻¹ := by rw [Matrix.mul_assoc A⁻¹ A H,ah]
    _ = A⁻¹*H := by simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv A ha,Matrix.mul_one]
  refine ⟨A⁻¹*H, ⟨?_,?_⟩,?_⟩
  · rw [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,htA,atH,← comm,← Matrix.mul_assoc,Matrix.mul_assoc A H⁻¹ H,Matrix.nonsing_inv_mul H hu,Matrix.mul_one,Matrix.mul_nonsing_inv A ha]
  · rw [Matrix.det_mul,hh,Matrix.det_nonsing_inv,Ring.inverse_mul_cancel _ ha]
  · have h : H*X=A*Y := by
      have e := sm
      change S*(X+Y)=Y-X at e
      rw [Matrix.mul_add] at e
      simp only [H,A,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul]
      calc
        X + S * X = X + (S*X+S*Y) - S*Y := by abel
        _ = Y - S*Y := by rw [e]; abel
    rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,Matrix.nonsing_inv_mul A ha,Matrix.one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_283897.main := by
  classical
  rintro n k X Y ⟨L,hL⟩ ⟨K,hK⟩
  constructor
  · rintro ⟨U,⟨ho,hd⟩,hc⟩
    obtain ⟨C,hC⟩ := factor hc.le
    obtain ⟨E,hE⟩ := factor hc.ge
    have ce : C*E=1 := by
      have h := congrArg (K * ·) hE
      rw [hC,Matrix.mul_assoc Y,← Matrix.mul_assoc K,hK,Matrix.one_mul] at h
      exact h.symm
    refine ⟨C,?_,?_,red U,⟨?_,?_⟩,?_⟩
    · have h := congrArg Matrix.det ce
      rw [Matrix.det_mul,Matrix.det_one] at h
      exact IsUnit.of_mul_eq_one _ h
    · rw [← hC,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.transpose,ho,Matrix.one_mul]
    · rw [← red_tr,← red_mul,ho,red_one]
    · rw [← red_det,hd,map_one]
    · rw [← hC,red_mul]
  · rintro ⟨C,hc,hg,u,⟨hu,hd⟩,he⟩
    let T : Mat n n R := u.map PowerSeries.C
    have ht : T.transpose*T=1 := by
      change (u.transpose.map PowerSeries.C)*(u.map PowerSeries.C)=_
      rw [← Matrix.map_mul,hu,Matrix.map_one _ (map_zero _) (map_one _)]
    have htd : T.det=1 := by change (PowerSeries.C.mapMatrix u).det=1; rw [← RingHom.map_det,hd,map_one]
    have rt : red T=u := by apply Matrix.ext; intro i j; simp [red,T]
    obtain ⟨V,⟨hv,vd⟩,vX⟩ := extendFrame (T*X) (Y*C) (L*T.transpose) (by rw [Matrix.mul_assoc,← Matrix.mul_assoc T.transpose,ht,Matrix.one_mul,hL]) (by rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc T.transpose,ht,Matrix.one_mul,hg]) (by rw [red_mul,rt,he])
    refine ⟨V*T,⟨?_,?_⟩,?_⟩
    · rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V.transpose,hv,Matrix.one_mul,ht]
    · simp [Matrix.det_mul,vd,htd]
    · rw [Matrix.mul_assoc,vX,same_cols Y C hc]
