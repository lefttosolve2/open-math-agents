import OMAStatements.S_mo_177286
import Mathlib

private theorem abs_lincomb
    (r s u v K : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : |u| ≤ K) (hv : |v| ≤ K) :
    |r*u + s*v| ≤ (r+s)*K := by
  calc
    |r*u + s*v| ≤ |r*u| + |s*v| := abs_add_le _ _
    _ = r*|u| + s*|v| := by rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs]
    _ ≤ r*K + s*K := add_le_add
      (mul_le_mul_of_nonneg_left hu hr)
      (mul_le_mul_of_nonneg_left hv hs)
    _ = (r+s)*K := by ring

private theorem hexagon_det_bound_pos
    (a b c d A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |a| ≤ A) (hb : |b| ≤ A) (hab : |a+b| ≤ A)
    (hc : |c| ≤ B) (hd : |d| ≤ B) (hcd : |c+d| ≤ B)
    (hpa : 0 ≤ a) :
    |a*d - b*c| ≤ A*B := by
  have haa : a ≤ A := (abs_le.mp ha).2
  have hbb : -b ≤ A := by linarith [(abs_le.mp hb).1]
  have habu : a+b ≤ A := (abs_le.mp hab).2
  have hdneg : |-c| ≤ B := by simpa using hc
  by_cases hpb : 0 ≤ b
  · calc
      |a*d-b*c| = |a*d+b*(-c)| := by ring
      _ ≤ (a+b)*B := abs_lincomb a b d (-c) B hpa hpb hd hdneg
      _ ≤ A*B := mul_le_mul_of_nonneg_right habu hB
  · have hbn : b ≤ 0 := le_of_not_ge hpb
    by_cases hsum : 0 ≤ a+b
    · calc
        |a*d-b*c| = |(-b)*(c+d)+(a+b)*d| := by ring
        _ ≤ ((-b)+(a+b))*B :=
          abs_lincomb (-b) (a+b) (c+d) d B (by linarith) hsum hcd hd
        _ = a*B := by ring
        _ ≤ A*B := mul_le_mul_of_nonneg_right haa hB
    · have hsumle : a+b ≤ 0 := le_of_not_ge hsum
      calc
        |a*d-b*c| = |a*(c+d)+(-(a+b))*c| := by ring
        _ ≤ (a+(-(a+b)))*B :=
          abs_lincomb a (-(a+b)) (c+d) c B hpa (by linarith) hcd hc
        _ = (-b)*B := by ring
        _ ≤ A*B := mul_le_mul_of_nonneg_right hbb hB

private theorem hexagon_det_bound
    (a b c d A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |a| ≤ A) (hb : |b| ≤ A) (hab : |a+b| ≤ A)
    (hc : |c| ≤ B) (hd : |d| ≤ B) (hcd : |c+d| ≤ B) :
    |a*d - b*c| ≤ A*B := by
  by_cases hpa : 0 ≤ a
  · exact hexagon_det_bound_pos a b c d A B hA hB ha hb hab hc hd hcd hpa
  · have hna : |-a| ≤ A := by simpa using ha
    have hnb : |-b| ≤ A := by simpa using hb
    have hnab : |(-a)+(-b)| ≤ A := by simpa only [← neg_add,abs_neg] using hab
    have h := hexagon_det_bound_pos (-a) (-b) c d A B hA hB hna hnb hnab hc hd hcd (by linarith)
    have heq : (-a)*d - (-b)*c = -(a*d-b*c) := by ring
    rw [heq,abs_neg] at h
    exact h


private theorem sum_zero_diameter
    (w L : Fin 4 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hzero : (∑ i : Fin 4, w i) = 0)
    (hd : ∀ i j : Fin 4, |L i-L j| ≤ B) :
    |∑ i : Fin 4, w i * L i| ≤
      ((∑ i : Fin 4, |w i|)/2)*B := by
  classical
  let P : Fin 4 → ℝ := fun i => max (w i) 0
  let Q : Fin 4 → ℝ := fun i => max (-(w i)) 0
  have hPQ : (∑ i : Fin 4, P i) = (∑ i : Fin 4, Q i) := by
    have hsum : (∑ i : Fin 4, P i) - (∑ i : Fin 4, Q i) = 0 := by
      rw [← Finset.sum_sub_distrib]
      simpa only [P, Q, max_zero_sub_max_neg_zero_eq_self] using hzero
    linarith
  have hAbs : (∑ i : Fin 4, |w i|) =
        (∑ i : Fin 4, P i) + (∑ i : Fin 4, Q i) := by
    rw [← Finset.sum_add_distrib]
    simp only [P,Q,max_zero_add_max_neg_zero_eq_abs_self]
  have hT : (∑ i : Fin 4, P i) = (∑ i : Fin 4, |w i|) / 2 := by linarith
  have hT' : (∑ i : Fin 4, Q i) = (∑ i : Fin 4, |w i|) / 2 := by linarith
  obtain ⟨k, hk, hkmin⟩ :=
    Finset.exists_min_image Finset.univ L (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  let d : Fin 4 → ℝ := fun i => L i - L k
  have hLower : ∀ i : Fin 4, 0 ≤ d i := by
    intro i
    exact sub_nonneg.mpr (hkmin i (Finset.mem_univ i))
  have hUpper : ∀ i : Fin 4, d i ≤ B := by
    intro i
    exact (abs_le.mp (hd i k)).2
  have hUp : ∀ i : Fin 4, w i * d i ≤ P i * B := by
    intro i
    by_cases hi : 0 ≤ w i
    · have hp : P i = w i := max_eq_left hi
      rw [hp]
      exact mul_le_mul_of_nonneg_left (hUpper i) hi
    · have hineg : w i ≤ 0 := le_of_not_ge hi
      have hp : P i = 0 := max_eq_right hineg
      rw [hp,zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg hineg (hLower i)
  have hDown : ∀ i : Fin 4, -(w i * d i) ≤ Q i * B := by
    intro i
    by_cases hi : w i ≤ 0
    · have hq : Q i = -(w i) := max_eq_left (neg_nonneg.mpr hi)
      rw [hq]
      have hh : -(w i) * d i ≤ -(w i) * B :=
        mul_le_mul_of_nonneg_left (hUpper i) (neg_nonneg.mpr hi)
      nlinarith
    · have hipos : 0 ≤ w i := le_of_not_ge hi
      have hq : Q i = 0 := max_eq_right (neg_nonpos.mpr hipos)
      rw [hq,zero_mul]
      have hh := mul_nonneg hipos (hLower i)
      linarith
  have hsumUp : (∑ i : Fin 4, w i * d i) ≤
      ((∑ i : Fin 4, P i) * B) := by
    calc
      (∑ i : Fin 4, w i*d i) ≤ ∑ i : Fin 4, P i*B :=
        Finset.sum_le_sum (fun i hi => hUp i)
      _ = (∑ i : Fin 4, P i) * B := by rw [Finset.sum_mul]
  have hsumDown : -(∑ i : Fin 4, w i * d i) ≤
      ((∑ i : Fin 4, Q i) * B) := by
    calc
      -(∑ i : Fin 4, w i*d i) = ∑ i : Fin 4, -(w i*d i) := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i : Fin 4, Q i * B := Finset.sum_le_sum (fun i hi => hDown i)
      _ = (∑ i : Fin 4, Q i) * B := by rw [Finset.sum_mul]
  have hEq : (∑ i : Fin 4, w i * d i) =
      (∑ i : Fin 4, w i * L i) := by
    simp only [d,mul_sub]
    rw [Finset.sum_sub_distrib, ←Finset.sum_mul]
    simp [hzero]
  rw [hEq] at hsumUp hsumDown
  rw [hT] at hsumUp
  rw [hT'] at hsumDown
  exact abs_le.mpr ⟨by linarith,hsumUp⟩


private theorem subset_sum_bound
    (w : Fin 4 → ℝ) (hzero : (∑ i : Fin 4, w i) = 0)
    (s : Finset (Fin 4)) :
    |∑ i ∈ s, w i| ≤ (∑ i : Fin 4, |w i|) / 2 := by
  classical
  let L : Fin 4 → ℝ := fun i => if i ∈ s then 1 else 0
  have hdiff : ∀ i j : Fin 4, |L i-L j| ≤ 1 := by
    intro i j
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [L,hi,hj]
  have h := sum_zero_diameter w L 1 (by norm_num) hzero hdiff
  have heq : (∑ i : Fin 4, w i * L i) = ∑ i ∈ s, w i := by
    simp [L,Finset.sum_ite]
  rw [heq] at h
  simpa using h

private theorem minor_bound_zero_sum
    (v w : Fin 4 → ℝ)
    (hv : (∑ i : Fin 4, v i) = 0)
    (hw : (∑ i : Fin 4, w i) = 0)
    (i j : Fin 4) :
    |v i*w j - v j*w i| ≤
       ((∑ k : Fin 4, |v k|) / 2) * ((∑ k : Fin 4, |w k|) / 2) := by
  classical
  let V : ℝ := (∑ k : Fin 4, |v k|) / 2
  let W : ℝ := (∑ k : Fin 4, |w k|) / 2
  have hV : 0 ≤ V := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have hW : 0 ≤ W := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have ha : |v i| ≤ V := by
    simpa [V] using subset_sum_bound v hv ({i} : Finset (Fin 4))
  have hb : |v j| ≤ V := by
    simpa [V] using subset_sum_bound v hv ({j} : Finset (Fin 4))
  have hc : |w i| ≤ W := by
    simpa [W] using subset_sum_bound w hw ({i} : Finset (Fin 4))
  have hd : |w j| ≤ W := by
    simpa [W] using subset_sum_bound w hw ({j} : Finset (Fin 4))
  by_cases hij : i = j
  · subst j
    simp only [sub_self, abs_zero]
    exact mul_nonneg hV hW
  · have hab : |v i + v j| ≤ V := by
      simpa [Finset.sum_pair hij,V] using subset_sum_bound v hv ({i,j} : Finset (Fin 4))
    have hcd : |w i + w j| ≤ W := by
      simpa [Finset.sum_pair hij,W] using subset_sum_bound w hw ({i,j} : Finset (Fin 4))
    exact hexagon_det_bound (v i) (v j) (w i) (w j) V W hV hW ha hb hab hc hd hcd


private def det3 (u v w : Fin 4 → ℝ) : ℝ :=
  u 0 * (v 1*w 2-v 2*w 1) -
  u 1 * (v 0*w 2-v 2*w 0) +
  u 2 * (v 0*w 1-v 1*w 0)

private theorem det3_bound_zero_sum
    (u v w : Fin 4 → ℝ)
    (hu : (∑ i : Fin 4, u i)=0)
    (hv : (∑ i : Fin 4, v i)=0)
    (hw : (∑ i : Fin 4, w i)=0) :
    |det3 u v w| ≤
      (((∑ i : Fin 4, |u i|)/2) *
       ((∑ i : Fin 4, |v i|)/2)) *
       ((∑ i : Fin 4, |w i|)/2) := by
  classical
  let L : Fin 4 → ℝ := fun i =>
    if i = 0 then v 1*w 2-v 2*w 1 else
    if i = 1 then -(v 0*w 2-v 2*w 0) else
    if i = 2 then v 0*w 1-v 1*w 0 else 0
  have hV3 : v 3 = -(v 0+v 1+v 2) := by
    have h := hv
    simp [Fin.sum_univ_succ] at h
    linarith
  have hW3 : w 3 = -(w 0+w 1+w 2) := by
    have h := hw
    simp [Fin.sum_univ_succ] at h
    linarith
  have hId : ∀ i j : Fin 4, ∃ a b : Fin 4,
      L i - L j = v a*w b-v b*w a := by
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨0,0,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨2,3,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨3,1,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨1,2,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨3,2,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨0,0,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨0,3,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨2,0,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨1,3,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨3,0,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨0,0,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨0,1,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨2,1,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨0,2,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨1,0,?_⟩
      simp [L, hV3, hW3] <;> ring
    · refine ⟨0,0,?_⟩
      simp [L, hV3, hW3] <;> ring
  have hDiff : ∀ i j : Fin 4,
      |L i-L j| ≤
      ((∑ k : Fin 4, |v k|)/2) *
      ((∑ k : Fin 4, |w k|)/2) := by
    intro i j
    obtain ⟨a,b,hab⟩ := hId i j
    rw [hab]
    exact minor_bound_zero_sum v w hv hw a b
  have h := sum_zero_diameter u L
    (((∑ k : Fin 4, |v k|)/2)*((∑ k : Fin 4, |w k|)/2))
    (mul_nonneg
      (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num))
      (div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)))
    hu hDiff
  have hEq : (∑ i : Fin 4, u i * L i) = det3 u v w := by
    simp [L, det3, Fin.sum_univ_succ]
    ring
  rw [hEq] at h
  convert h using 1 <;> ring


private def Xmat : Matrix (Fin 5) (Fin 4) ℝ :=
  fun i j => if i.val = j.val then 1 else 0

private def Ymat : Matrix (Fin 4) (Fin 5) ℝ :=
  fun i j => (if i.val = j.val then 1 else 0) -
    (if (i.val+1)%4 = j.val then 1 else 0)

private def Bmat : Matrix (Fin 4) (Fin 3) ℝ :=
  fun i j => if i.val < 3 then (if i.val=j.val then 1 else 0) else -1

private def Zmat : Matrix (Fin 3) (Fin 5) ℝ :=
  fun i j => (if i.val=j.val then 1 else 0) -
    (if (i.val+1)=j.val then 1 else 0)

private theorem yFactor : Ymat = Bmat * Zmat := by
  classical
  ext i j
  change Ymat i j = ∑ k : Fin 3, Bmat i k * Zmat k j
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> norm_num [Ymat,Bmat,Zmat]

private theorem yRank : Ymat.rank < 4 := by
  rw [yFactor]
  calc
    (Bmat*Zmat).rank ≤ Bmat.rank := Matrix.rank_mul_le_left _ _
    _ ≤ 3 := by simpa using (Matrix.rank_le_card_width Bmat)
    _ < 4 := by omega

private theorem xNorm :
    (∑ i : Fin 5, ∑ j : Fin 4, |Xmat i j|) = 4 := by
  norm_num [Xmat,Fin.sum_univ_succ]

private theorem yNorm :
    (∑ i : Fin 4, ∑ j : Fin 5, |Ymat i j|) = 8 := by
  norm_num [Ymat,Fin.sum_univ_succ]

private def embed4 (i : Fin 4) : Fin 5 := ⟨i.val, by omega⟩

private def Wmat : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (if i.val=j.val then 1 else 0) -
    (if (i.val+1)%4=j.val then 1 else 0)

private theorem mainBlock :
    ∀ i j : Fin 4, (Xmat*Ymat) (embed4 i) (embed4 j) = Wmat i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Xmat,Ymat,Wmat,embed4,Matrix.mul_apply,Fin.sum_univ_succ]


private theorem three_amgm_cube (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a*b*c ≤ (a+b+c)^3 := by
  have h1 : 0 ≤ (a-b)^2*c := mul_nonneg (sq_nonneg _) hc
  have h2 : 0 ≤ (a+b-2*c)^2*(c+4*(a+b)) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith [h1,h2]

private def embed3 (i : Fin 3) : Fin 4 := ⟨i.val, by omega⟩

private def topU (U : Matrix (Fin 4) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => U (embed3 i) j

private def topV (V : Matrix (Fin 3) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => V i (embed3 j)

private theorem blockW
    (U : Matrix (Fin 4) (Fin 3) ℝ)
    (V : Matrix (Fin 3) (Fin 4) ℝ)
    (hUV : U * V = Wmat) :
    topU U * topV V = (fun i j : Fin 3 => Wmat (embed3 i) (embed3 j)) := by
  ext i j
  have h := congrArg (fun Z : Matrix (Fin 4) (Fin 4) ℝ => Z (embed3 i) (embed3 j)) hUV
  simpa only [topU,topV,Matrix.mul_apply,embed3] using h

private theorem topDetOne
    (U : Matrix (Fin 4) (Fin 3) ℝ)
    (V : Matrix (Fin 3) (Fin 4) ℝ)
    (hUV : U * V = Wmat) :
    (topU U).det * (topV V).det = 1 := by
  have hb := blockW U V hUV
  have hdet := congrArg Matrix.det hb
  rw [Matrix.det_mul] at hdet
  let T : Matrix (Fin 3) (Fin 3) ℝ := fun i j => Wmat (embed3 i) (embed3 j)
  have hw : T.det = 1 := by
    rw [Matrix.det_fin_three]
    norm_num [T,Wmat,embed3]
  exact hdet.trans hw

private theorem WcolZero (j : Fin 4) : (∑ i : Fin 4, Wmat i j) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases j <;> norm_num [Wmat]

private theorem WrowZero (i : Fin 4) : (∑ j : Fin 4, Wmat i j) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;> norm_num [Wmat]

private theorem topUDrows (U : Matrix (Fin 4) (Fin 3) ℝ)
    (V : Matrix (Fin 3) (Fin 4) ℝ)
    (hUV : U * V = Wmat) (t : Fin 3) :
    (∑ i : Fin 4, U i t) = 0 := by
  have hd : (topV V).det ≠ 0 := by
    have h := topDetOne U V hUV
    intro h0
    rw [h0,mul_zero] at h
    norm_num at h
  let u : Fin 3 → ℝ := fun k => ∑ i : Fin 4, U i k
  have hMul : Matrix.vecMul u (topV V) = 0 := by
    funext j
    change (∑ k : Fin 3, (∑ i : Fin 4, U i k) * V k (embed3 j)) = 0
    calc
      _ = ∑ i : Fin 4, ∑ k : Fin 3, U i k * V k (embed3 j) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = ∑ i : Fin 4, (U * V) i (embed3 j) := by simp [Matrix.mul_apply]
      _ = 0 := by rw [hUV]; exact WcolZero _
  have hz := (topV V).eq_zero_of_vecMul_eq_zero hd hMul
  have hh := congrFun hz t
  simpa [u] using hh

private theorem topVDcols (U : Matrix (Fin 4) (Fin 3) ℝ)
    (V : Matrix (Fin 3) (Fin 4) ℝ)
    (hUV : U * V = Wmat) (t : Fin 3) :
    (∑ j : Fin 4, V t j) = 0 := by
  have hd : (topU U).det ≠ 0 := by
    have h := topDetOne U V hUV
    intro h0
    rw [h0,zero_mul] at h
    norm_num at h
  let v : Fin 3 → ℝ := fun k => ∑ j : Fin 4, V k j
  have hMul : Matrix.mulVec (topU U) v = 0 := by
    funext i
    change (∑ k : Fin 3, U (embed3 i) k * (∑ j : Fin 4, V k j)) = 0
    calc
      _ = ∑ j : Fin 4, ∑ k : Fin 3, U (embed3 i) k * V k j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ j : Fin 4, (U * V) (embed3 i) j := by simp [Matrix.mul_apply]
      _ = 0 := by rw [hUV]; exact WrowZero _
  have hz := (topU U).eq_zero_of_mulVec_eq_zero hd hMul
  have hh := congrFun hz t
  simpa [v] using hh

private theorem detUAsDet3 (U : Matrix (Fin 4) (Fin 3) ℝ) :
    (topU U).det = det3 (fun i => U i 0) (fun i => U i 1) (fun i => U i 2) := by
  rw [Matrix.det_fin_three]
  simp [topU,embed3,det3]
  ring

private theorem detVAsDet3 (V : Matrix (Fin 3) (Fin 4) ℝ) :
    (topV V).det = det3 (fun i => V 0 i) (fun i => V 1 i) (fun i => V 2 i) := by
  rw [← Matrix.det_transpose (topV V),Matrix.det_fin_three]
  simp [topV,embed3,Matrix.transpose_apply,det3]
  ring


private def fourL1U (U : Matrix (Fin 4) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 3, |U i j|

private def fourL1V (V : Matrix (Fin 3) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 4, |V i j|

private theorem impossibleBudget
    (U : Matrix (Fin 4) (Fin 3) ℝ)
    (V : Matrix (Fin 3) (Fin 4) ℝ)
    (hUV : U*V = Wmat)
    (hU : fourL1U U ≤ 4) (hV : fourL1V V ≤ 8) : False := by
  let a₀ : ℝ := ∑ i : Fin 4, |U i 0|
  let a₁ : ℝ := ∑ i : Fin 4, |U i 1|
  let a₂ : ℝ := ∑ i : Fin 4, |U i 2|
  let b₀ : ℝ := ∑ j : Fin 4, |V 0 j|
  let b₁ : ℝ := ∑ j : Fin 4, |V 1 j|
  let b₂ : ℝ := ∑ j : Fin 4, |V 2 j|
  have ha₀ : 0 ≤ a₀ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have ha₁ : 0 ≤ a₁ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have ha₂ : 0 ≤ a₂ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hb₀ : 0 ≤ b₀ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hb₁ : 0 ≤ b₁ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hb₂ : 0 ≤ b₂ := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hTotalA : a₀+a₁+a₂ ≤ 4 := by
    calc
      a₀+a₁+a₂ = ∑ j : Fin 3, ∑ i : Fin 4, |U i j| := by simp [a₀,a₁,a₂,Fin.sum_univ_succ] <;> ring
      _ = fourL1U U := by exact Finset.sum_comm
      _ ≤ 4 := hU
  have hTotalB : b₀+b₁+b₂ ≤ 8 := by
    calc
      b₀+b₁+b₂ = fourL1V V := by simp [b₀,b₁,b₂,fourL1V,Fin.sum_univ_succ] <;> ring
      _ ≤ 8 := hV
  have hdetA : |(topU U).det| ≤ (a₀/2)*(a₁/2)*(a₂/2) := by
    rw [detUAsDet3]
    exact det3_bound_zero_sum
      (fun i : Fin 4 => U i 0) (fun i => U i 1) (fun i => U i 2)
      (topUDrows U V hUV 0) (topUDrows U V hUV 1) (topUDrows U V hUV 2)
  have hdetB : |(topV V).det| ≤ (b₀/2)*(b₁/2)*(b₂/2) := by
    rw [detVAsDet3]
    exact det3_bound_zero_sum
      (fun i : Fin 4 => V 0 i) (fun i => V 1 i) (fun i => V 2 i)
      (topVDcols U V hUV 0) (topVDcols U V hUV 1) (topVDcols U V hUV 2)
  have hLower : (1:ℝ) ≤
      ((a₀/2)*(a₁/2)*(a₂/2))*((b₀/2)*(b₁/2)*(b₂/2)) := by
    calc
      (1:ℝ) = |(topU U).det| * |(topV V).det| := by
        rw [← abs_mul,topDetOne U V hUV]
        norm_num
      _ ≤ ((a₀/2)*(a₁/2)*(a₂/2))*((b₀/2)*(b₁/2)*(b₂/2)) := by
        exact mul_le_mul hdetA hdetB (abs_nonneg _) (by positivity)
  have hAAMGM : 27 * a₀*a₁*a₂ ≤ (a₀+a₁+a₂)^3 :=
    three_amgm_cube a₀ a₁ a₂ ha₀ ha₁ ha₂
  have hBAMGM : 27 * b₀*b₁*b₂ ≤ (b₀+b₁+b₂)^3 :=
    three_amgm_cube b₀ b₁ b₂ hb₀ hb₁ hb₂
  have hAup : (a₀+a₁+a₂)^3 ≤ (4:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) hTotalA 3
  have hBup : (b₀+b₁+b₂)^3 ≤ (8:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) hTotalB 3
  have hAprod : a₀*a₁*a₂ ≤ (64:ℝ)/27 := by nlinarith [hAAMGM,hAup]
  have hBprod : b₀*b₁*b₂ ≤ (512:ℝ)/27 := by nlinarith [hBAMGM,hBup]
  have hAprodNonneg : 0 ≤ a₀*a₁*a₂ := by positivity
  have hBprodNonneg : 0 ≤ b₀*b₁*b₂ := by positivity
  have hUpper : (a₀*a₁*a₂)*(b₀*b₁*b₂) ≤ (64/27:ℝ)*(512/27:ℝ) :=
    mul_le_mul hAprod hBprod hBprodNonneg (by norm_num)
  have hLower' : (64:ℝ) ≤ (a₀*a₁*a₂)*(b₀*b₁*b₂) := by
    nlinarith [hLower]
  norm_num at hUpper
  linarith


private theorem normTail (f : Fin 5 → ℝ) :
    (∑ i : Fin 5, f i) = (∑ i : Fin 4, f (embed4 i)) + f 4 := by
  simp [Fin.sum_univ_succ,embed4] <;> ring

private theorem firstFourLe (f : Fin 5 → ℝ) (hf : 0 ≤ f 4) :
    (∑ i : Fin 4, f (embed4 i)) ≤ (∑ i : Fin 5, f i) := by
  rw [normTail]
  linarith

private theorem uNormLe (Xp : Matrix (Fin 5) (Fin 3) ℝ) :
    fourL1U (fun i j => Xp (embed4 i) j) ≤
    (∑ i : Fin 5, ∑ j : Fin 3, |Xp i j|) := by
  unfold fourL1U
  change (∑ i : Fin 4, ∑ j : Fin 3, |Xp (embed4 i) j|) ≤ _
  calc
    (∑ i : Fin 4, ∑ j : Fin 3, |Xp (embed4 i) j|)
       = (∑ j : Fin 3, ∑ i : Fin 4, |Xp (embed4 i) j|) := Finset.sum_comm
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 5, |Xp i j| := by
      apply Finset.sum_le_sum
      intro j _
      exact firstFourLe (fun i => |Xp i j|) (abs_nonneg _)
    _ = ∑ i : Fin 5, ∑ j : Fin 3, |Xp i j| := Finset.sum_comm

private theorem vNormLe (Yp : Matrix (Fin 3) (Fin 5) ℝ) :
    fourL1V (fun i j => Yp i (embed4 j)) ≤
    (∑ i : Fin 3, ∑ j : Fin 5, |Yp i j|) := by
  unfold fourL1V
  change (∑ i : Fin 3, ∑ j : Fin 4, |Yp i (embed4 j)|) ≤ _
  apply Finset.sum_le_sum
  intro i _
  exact firstFourLe (fun j => |Yp i j|) (abs_nonneg _)

private theorem finalNoFactor :
    ¬ (∀ (p q r : ℕ), 1 ≤ r → r < p → r < q →
        ∀ (X : Matrix (Fin p) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin q) ℝ),
          Y.rank < r →
          ∃ (Xp : Matrix (Fin p) (Fin (r - 1)) ℝ) (Yp : Matrix (Fin (r - 1)) (Fin q) ℝ),
            Xp * Yp = X * Y ∧
            (∑ i : Fin p, ∑ j : Fin (r-1), |Xp i j|) ≤
              (∑ i : Fin p, ∑ j : Fin r, |X i j|) ∧
            (∑ i : Fin (r-1), ∑ j : Fin q, |Yp i j|) ≤
              (∑ i : Fin r, ∑ j : Fin q, |Y i j|)) := by
  intro hAll
  obtain ⟨Xp,Yp,hProd,hXp,hYp⟩ :=
    hAll 5 5 4 (by norm_num) (by norm_num) (by norm_num) Xmat Ymat yRank
  let U : Matrix (Fin 4) (Fin 3) ℝ := fun i j => Xp (embed4 i) j
  let V : Matrix (Fin 3) (Fin 4) ℝ := fun i j => Yp i (embed4 j)
  have hUV : U * V = Wmat := by
    ext i j
    calc
      (U*V) i j = (Xp*Yp) (embed4 i) (embed4 j) := by rfl
      _ = (Xmat*Ymat) (embed4 i) (embed4 j) := by rw [hProd]
      _ = Wmat i j := mainBlock i j
  have hUb : fourL1U U ≤ 4 := by
    calc
      fourL1U U ≤ (∑ i : Fin 5, ∑ j : Fin 3, |Xp i j|) := uNormLe Xp
      _ ≤ (∑ i : Fin 5, ∑ j : Fin 4, |Xmat i j|) := hXp
      _ = 4 := xNorm
  have hVb : fourL1V V ≤ 8 := by
    calc
      fourL1V V ≤ (∑ i : Fin 3, ∑ j : Fin 5, |Yp i j|) := vNormLe Yp
      _ ≤ (∑ i : Fin 4, ∑ j : Fin 5, |Ymat i j|) := hYp
      _ = 8 := yNorm
  exact impossibleBudget U V hUV hUb hVb



theorem OMA.solution : type_of% @OMA.S_mo_177286.main := by
  exact finalNoFactor
