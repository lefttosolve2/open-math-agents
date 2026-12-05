import OMAStatements.S_mo_247494

namespace OMA.OpSystem247494

open scoped CStarAlgebra ComplexOrder Matrix
open OMA.S_mo_247494

noncomputable section

private abbrev M := CStarMatrix (Fin 5) (Fin 5) ℂ

private def compressions {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ι : Type*} [Fintype ι] (v : ι → A) : A →CP A where
  toFun a := ∑ i, star (v i) * a * v i
  map_add' a b := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]
  map_cstarMatrix_nonneg' n B hB := by
    classical
    let D (i : ι) : CStarMatrix (Fin n) (Fin n) A := Matrix.diagonal (fun _ => v i)
    have hD (i : ι) (a b : Fin n) :
        (star (D i) * B * D i) a b = star (v i) * B a b * v i := by
      let D' : Matrix (Fin n) (Fin n) A := Matrix.diagonal (fun _ => v i)
      let B' : Matrix (Fin n) (Fin n) A := CStarMatrix.ofMatrix.symm B
      change (D'.conjTranspose * B' * D') a b = _
      dsimp only [D']
      rw [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul]
      rfl
    have he : B.map (fun a => ∑ i, star (v i) * a * v i) =
        ∑ i, star (D i) * B * D i := by
      ext a b
      change (∑ i, star (v i) * B a b * v i) = _
      rw [show (∑ i, star (D i) * B * D i) a b =
        ∑ i, (star (D i) * B * D i) a b by
          induction (Finset.univ : Finset ι) using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => simp [Finset.sum_insert hj, CStarMatrix.add_apply, ih]]
      simp only [hD]
    change 0 ≤ B.map (fun a => ∑ i, star (v i) * a * v i)
    rw [he]
    exact Finset.sum_nonneg fun i _ => star_left_conjugate_nonneg hB (D i)

private def unit (i j : Fin 5) (z : ℂ) : M := Matrix.single i j z

private lemma compress_unit (i j : Fin 5) (z : ℂ) (a : M) :
    star (unit i j z) * a * unit i j z = unit j j (star z * a i i * z) := by
  change (Matrix.single i j z).conjTranspose * (show Matrix _ _ ℂ from a) *
    Matrix.single i j z = Matrix.single j j (star z * a i i * z)
  rw [show (Matrix.single i j z).conjTranspose = Matrix.single j i (star z) by
    ext k l
    by_cases h : i = l ∧ j = k <;> simp [Matrix.single, Matrix.conjTranspose_apply, ← and_comm, h]]
  exact Matrix.single_mul_mul_single j i i j (star z) a z

private def weight : ℂ := (1 + Complex.I) / 2

private lemma weight_sq : star weight * weight = (1 / 2 : ℂ) := by
  have hr : weight = (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I := by
    unfold weight
    ring
  rw [hr]
  have hh : star (1 / 2 : ℂ) = 1 / 2 := by norm_num [Complex.star_def]
  rw [star_add, star_mul, hh, Complex.star_def, Complex.conj_I]
  rw [show (1 / 2 + -Complex.I * (1 / 2)) * (1 / 2 + 1 / 2 * Complex.I) =
    (1 / 4 : ℂ) - (1 / 4 : ℂ) * Complex.I ^ 2 by ring]
  rw [Complex.I_sq]
  norm_num

private def v : Fin 6 → M :=
  ![unit 0 0 1, unit 1 1 1, unit 2 2 1, unit 3 3 1, unit 0 4 weight, unit 2 4 weight]

private def p : M →CP M := compressions v

private def diag (d : Fin 5 → ℂ) : M := Matrix.diagonal d

private def extend (d : Fin 4 → ℂ) : Fin 5 → ℂ :=
  fun i => if i.val = 0 then d 0 else if i.val = 1 then d 1 else if i.val = 2 then d 2
    else if i.val = 3 then d 3 else (d 0 + d 2) / 2

private def cv (a : M) (i : Fin 4) : ℂ := a i.castSucc i.castSucc

private lemma p_apply (a : M) : p a = diag (extend (cv a)) := by
  change (∑ i, star (v i) * a * v i) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, v, Matrix.cons_val_zero,
    Matrix.cons_val_succ, compress_unit, star_one, one_mul, mul_one, add_zero]
  have hw (x : ℂ) : star weight * x * weight = x / 2 := by
    rw [mul_comm (star weight) x, mul_assoc, weight_sq, one_div, div_eq_mul_inv]
  simp only [hw]
  funext i j
  simp only [CStarMatrix.add_apply]
  fin_cases i <;> fin_cases j <;>
    simp [unit, Matrix.single, diag, Matrix.diagonal_apply, extend, cv, add_div]

private lemma diagonal_nonneg (a : M) (ha : 0 ≤ a) (i : Fin 5) : 0 ≤ a i i := by
  rw [StarOrderedRing.nonneg_iff] at ha
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply]
    exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg (b j i)
  | zero => exact le_rfl
  | add a b _ _ ha hb => exact add_nonneg ha hb

private def xCoord : Fin 4 → ℂ := fun i => if i.val = 0 ∨ i.val = 3 then -1 else 1
private def yCoord : Fin 4 → ℂ := fun i => if i.val = 0 ∨ i.val = 1 then -1 else 1
private def X : M := diag (extend xCoord)
private def Y : M := diag (extend yCoord)

private lemma cv_diag (d : Fin 4 → ℂ) : cv (diag (extend d)) = d := by
  funext i
  fin_cases i <;> simp [cv, diag, extend, Matrix.diagonal_apply]

private lemma p_diag (d : Fin 4 → ℂ) : p (diag (extend d)) = diag (extend d) := by
  rw [p_apply, cv_diag]

private lemma diag_one : diag (extend (fun _ => 1)) = (1 : M) := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [diag, extend, Matrix.diagonal_apply,
    CStarMatrix.one_apply]

private lemma p_one : p (1 : M) = 1 := by rw [← diag_one, p_diag]

private lemma star_X : star X = X := by
  funext i j
  rw [CStarMatrix.star_apply]
  fin_cases i <;> fin_cases j <;> norm_num [X, diag, extend, xCoord, Fin.val_natCast]

private lemma star_Y : star Y = Y := by
  funext i j
  rw [CStarMatrix.star_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Y, diag, extend, yCoord, Fin.val_natCast]

private lemma diag_expand (d : Fin 4 → ℂ) :
    diag (extend d) = ∑ i, d i • diag (extend (Pi.single i 1)) := by
  funext a b
  simp only [Fin.sum_univ_four, CStarMatrix.add_apply, CStarMatrix.smul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [diag, extend, div_eq_mul_inv, add_mul, Fin.val_natCast]

private def E (i : Fin 4) : M := diag (extend (Pi.single i 1))

private lemma E_nonneg (i : Fin 4) : 0 ≤ E i := by
  let j := i.castSucc
  have he : p (unit j j 1) = E i := by
    rw [p_apply]
    congr 2
    funext k
    simp [cv, unit, Matrix.single, Pi.single_apply, j, eq_comm]
  rw [← he]
  apply map_nonneg p
  have h : star (unit j j (1 : ℂ)) * unit j j 1 = unit j j 1 := by
    simpa using compress_unit j j 1 (1 : M)
  rw [← h]
  exact star_mul_self_nonneg _

private def gens : Set M := {1, X, Y}
private def V : Submodule ℂ M := Submodule.span ℂ gens

private lemma one_V : (1 : M) ∈ V := Submodule.subset_span (by simp [gens])
private lemma X_V : X ∈ V := Submodule.subset_span (by simp [gens])
private lemma Y_V : Y ∈ V := Submodule.subset_span (by simp [gens])

private lemma p_fixes (a : M) (ha : a ∈ V) : p a = a := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    simp [gens] at ha
    rcases ha with rfl | rfl | rfl
    · exact p_one
    · exact p_diag _
    · exact p_diag _
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha]

private lemma star_V (a : M) (ha : a ∈ V) : star a ∈ V := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    simp [gens] at ha
    rcases ha with rfl | rfl | rfl
    · rw [star_one]; exact one_V
    · rw [star_X]; exact X_V
    · rw [star_Y]; exact Y_V
  | zero => simpa using V.zero_mem
  | add a b _ _ ha hb => rw [star_add]; exact V.add_mem ha hb
  | smul c a _ ha => rw [star_smul]; exact V.smul_mem _ ha

private lemma sum_weights (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : ∀ j, 0 ≤ w j) (h₁ : ∑ j, w j = 1)
    (hx : ∑ j, xCoord j * w j = xCoord i)
    (hy : ∑ j, yCoord j * w j = yCoord i) :
    w = Pi.single i 1 := by
  have hn j := Complex.nonneg_iff.mp (hw j)
  have hr₁ := congrArg Complex.re h₁
  have hrx := congrArg Complex.re hx
  have hry := congrArg Complex.re hy
  funext j
  apply Complex.ext
  · have h0 := (hn 0).1
    have h1 := (hn 1).1
    have h2 := (hn 2).1
    have h3 := (hn 3).1
    have two : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have three : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_four, xCoord, yCoord, Complex.add_re, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Pi.single_apply, Fin.val_natCast, Fin.ext_iff, -Fin.val_eq_zero_iff] at hr₁ hrx hry ⊢ <;>
      (try simp only [two, three]) <;> linarith
  · rw [← (hn j).2]
    by_cases hji : j = i <;> simp [hji]

private lemma minimal_p : MinimalEnvelope V p := by
  refine ⟨⟨p_one, ?_, p_fixes⟩, ?_⟩
  · intro a
    calc
      p (p a) = p (diag (extend (cv a))) := congrArg p (p_apply a)
      _ = diag (extend (cv a)) := p_diag _
      _ = p a := (p_apply a).symm
  · intro q hq hsub a ha
    have hpres (d : Fin 4 → ℂ) (i : Fin 4) :
        cv (q (diag (extend d))) i = ∑ j, d j * cv (q (E j)) i := by
      rw [diag_expand, map_sum]
      simp only [map_smul, cv, CStarMatrix.smul_apply, smul_eq_mul, E]
      change (∑ j, d j • q (diag (extend (Pi.single j 1)))) i.castSucc i.castSucc = _
      induction (Finset.univ : Finset (Fin 4)) using Finset.induction_on with
      | empty => rfl
      | insert j s hj ih =>
        simp [Finset.sum_insert hj, CStarMatrix.add_apply, CStarMatrix.smul_apply, ih]
    have hfixE (j : Fin 4) : q (E j) = E j := by
      obtain ⟨b, hb⟩ := hsub (Set.mem_range_self (E j))
      have hd : q (E j) = diag (extend (cv (q (E j)))) := by
        rw [← hb, p_apply, cv_diag]
      have hw (i : Fin 4) : (fun k => cv (q (E k)) i) = Pi.single i 1 := by
        refine sum_weights _ i (fun k => diagonal_nonneg _ (map_nonneg q (E_nonneg k)) _) ?_ ?_ ?_
        · simpa [diag_one, hq.1, cv, CStarMatrix.one_apply] using
            (hpres (fun _ => 1) i).symm
        · have h := (hpres xCoord i).symm
          change _ = cv (q X) i at h
          rw [hq.2.2 X X_V] at h
          simpa [X, cv_diag] using h
        · have h := (hpres yCoord i).symm
          change _ = cv (q Y) i at h
          rw [hq.2.2 Y Y_V] at h
          simpa [Y, cv_diag] using h
      suffices cv (q (E j)) = Pi.single j 1 by rw [hd, this]; rfl
      funext i
      have h := congrFun (hw i) j
      simpa [Pi.single_apply, eq_comm] using h
    obtain ⟨b, rfl⟩ := ha
    refine ⟨p b, ?_⟩
    rw [p_apply, diag_expand, map_sum]
    change (∑ j, q (cv b j • E j)) = ∑ j, cv b j • E j
    simp only [map_smul, hfixE]

private def perm : Fin 5 → Fin 5 := fun i => if i.val = 0 then 1 else if i.val = 1 then 0 else if i.val = 2 then 3
    else if i.val = 3 then 2 else 4

private def U : M := Matrix.of fun i j => if j = perm i then 1 else 0

private lemma star_U : star U = U := by
  funext i j
  rw [CStarMatrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp [U, perm]

private lemma U_sq : U * U = 1 := by
  funext i j
  simp only [CStarMatrix.mul_apply, CStarMatrix.one_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [U, perm]

private def conj (a : M) : M := U * a * star U

private lemma conj_diag (d : Fin 5 → ℂ) : conj (diag d) = diag (d ∘ perm) := by
  unfold conj
  rw [star_U]
  funext i j
  simp only [CStarMatrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp [U, perm, diag, Fin.val_natCast, Fin.ext_iff, -Fin.val_eq_zero_iff]

private lemma conj_X : conj X = -X := by
  unfold X
  rw [conj_diag]
  funext i j
  rw [CStarMatrix.neg_apply]
  fin_cases i <;> fin_cases j <;> norm_num [diag, extend, xCoord, perm, Fin.val_natCast, Fin.ext_iff, -Fin.val_eq_zero_iff]

private lemma conj_Y : conj Y = Y := by
  unfold Y
  rw [conj_diag]
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diag, extend, yCoord, perm, Fin.val_natCast, Fin.ext_iff, -Fin.val_eq_zero_iff]

private lemma conj_V (a : M) (ha : a ∈ V) : conj a ∈ V := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    simp [gens] at ha
    rcases ha with rfl | rfl | rfl
    · simpa [conj, star_U, U_sq] using one_V
    · rw [conj_X]; exact V.neg_mem X_V
    · rw [conj_Y]; exact Y_V
  | zero => simpa [conj] using V.zero_mem
  | add a b _ _ ha hb =>
    have h := V.add_mem ha hb
    simpa [conj, mul_add, add_mul] using h
  | smul c a _ ha =>
    have h := V.smul_mem c ha
    simpa [conj] using h

private lemma conj_twice (a : M) : conj (conj a) = a := by
  unfold conj
  rw [star_U]
  calc
    U * (U * a * U) * U = (U * U) * a * (U * U) := by simp only [mul_assoc]
    _ = a := by rw [U_sq, one_mul, mul_one]

private lemma not_in_p_range : conj (p (X * Y)) ∉ Set.range p := by
  rintro ⟨b, hb⟩
  rw [p_apply b, p_apply (X * Y), conj_diag] at hb
  have h (i : Fin 5) := congrArg (fun a : M => a i i) hb
  have h0 := h 0
  have h2 := h 2
  have h4 := h 4
  have hxy : cv (X * Y) = (fun i => if i.val = 0 ∨ i.val = 2 then 1 else -1) := by
    funext i
    rw [show X * Y = diag (extend xCoord * extend yCoord) from
      Matrix.diagonal_mul_diagonal' _ _]
    fin_cases i <;> norm_num [cv, diag, extend, xCoord, yCoord, Fin.val_natCast]
  rw [hxy] at h0 h2 h4
  norm_num [diag, extend, perm, Fin.val_natCast, Fin.ext_iff, -Fin.val_eq_zero_iff] at h0 h2 h4
  rw [h0, h2] at h4
  norm_num at h4

private def transport {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (q : A →CP A) : B →CP B where
  toLinearMap := e.toAlgEquiv.toLinearMap.comp (q.toLinearMap.comp
    e.symm.toAlgEquiv.toLinearMap)
  map_cstarMatrix_nonneg' n F hF := by
    let before := CStarMatrix.mapₙₐ (n := Fin n) e.symm.toNonUnitalStarAlgHom
    let after := CStarMatrix.mapₙₐ (n := Fin n) e.toNonUnitalStarAlgHom
    have h := map_nonneg after (q.map_cstarMatrix_nonneg _ (map_nonneg before hF))
    exact h

private abbrev H := EuclideanSpace ℂ (Fin 5)
private abbrev B := H →L[ℂ] H
private def e : M ≃⋆ₐ[ℂ] B :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans Matrix.toEuclideanCLM

private lemma transport_apply {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (q : A →CP A) (a : B) : transport e q a = e (q (e.symm a)) := rfl

private lemma minimal_transport : MinimalEnvelope (V.map e.toAlgEquiv.toLinearMap)
    (transport e p) := by
  obtain ⟨⟨h₁, hId, hV⟩, hMin⟩ := minimal_p
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [transport_apply, h₁]
  · intro a
    simp [transport_apply, hId]
  · rintro _ ⟨a, ha, rfl⟩
    change transport e p (e a) = e a
    simp [transport_apply, hV a ha]
  · intro q hq hsub a ha
    let q' := transport e.symm q
    have hq' (b : M) : q' b = e.symm (q (e b)) := rfl
    have h₁' : EnvelopeProjection V q' := by
      refine ⟨?_, ?_, ?_⟩
      · simp [hq', hq.1]
      · intro b
        simp [hq', hq.2.1]
      · intro b hb
        have he : e b ∈ V.map e.toAlgEquiv.toLinearMap := ⟨b, hb, rfl⟩
        simp [hq', hq.2.2 _ he]
    have hsub' : Set.range q' ⊆ Set.range p := by
      rintro _ ⟨b, rfl⟩
      obtain ⟨d, hd⟩ := hsub (Set.mem_range_self (e b))
      refine ⟨e.symm d, ?_⟩
      change p (e.symm d) = e.symm (q (e b))
      simpa only [transport_apply, e.symm_apply_apply] using congrArg e.symm hd
    obtain ⟨b, rfl⟩ := ha
    obtain ⟨d, hd⟩ := hMin q' h₁' hsub' (Set.mem_range_self (e.symm b))
    exact ⟨e d, by simpa [hq', transport_apply] using congrArg e hd⟩

end

end OMA.OpSystem247494

open scoped CStarAlgebra ComplexOrder Matrix in
open OMA.OpSystem247494 OMA.S_mo_247494 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247494.main) := by
  intro h
  let Vb := V.map e.toAlgEquiv.toLinearMap
  let pb : B →CP B := transport (A := M) (B := B) e p
  have hc (a : M) : e (conj a) = e U * e a * star (e U) := by
    simp [conj, map_mul, map_star]
  have hV (a : M) (ha : a ∈ V) : e a ∈ Vb := ⟨a, ha, rfl⟩
  have hstar (a : B) (ha : a ∈ Vb) : star a ∈ Vb := by
    obtain ⟨b, hb, rfl⟩ := ha
    change star (e b) ∈ Vb
    rw [← map_star]
    exact hV _ (star_V _ hb)
  let u : unitary B := ⟨e U, by
    constructor
    · rw [← map_star, ← map_mul, star_U, U_sq, map_one]
    · rw [← map_star, ← map_mul, star_U, U_sq, map_one]⟩
  have hun : Conjugate (u : B) Vb = Vb := by
    ext b
    constructor
    · rintro ⟨a, ⟨c, ha, rfl⟩, rfl⟩
      change e U * e c * star (e U) ∈ Vb
      rw [← hc]
      exact hV _ (conj_V _ ha)
    · rintro ⟨a, ha, rfl⟩
      refine ⟨e (conj a), hV _ (conj_V _ ha), ?_⟩
      change e U * e (conj a) * star (e U) = e a
      rw [← hc, conj_twice]
  have hprod : pb (e X * e Y) ∈ CEnvelope Vb pb := by
    refine ⟨Set.mem_range_self _, ?_⟩
    intro S _ _ hVS _ _ hmul
    exact hmul _ (hVS (hV _ X_V)) _ (hVS (hV _ Y_V))
  have horig := (h H Vb (by simpa using hV 1 one_V) hstar pb minimal_transport u hun).2
  obtain ⟨b, hb⟩ := horig ⟨_, hprod, rfl⟩
  apply not_in_p_range
  refine ⟨e.symm b, e.injective ?_⟩
  change pb b = e (conj (p (X * Y)))
  rw [hc]
  have he : pb (e X * e Y) = e (p (X * Y)) := by
    rw [← map_mul]
    simp [pb, transport_apply]
  rw [← he]
  exact hb
