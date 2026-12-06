import OMAStatements.S_mo_303291

/-!
# Determinants for the sum of two subspaces

Cramer's rule shows that for each tuple I the replacement columns are the
basis matrix times the adjugate of its I-row minor. One nonsingular minor
ensures that these columns span the entire subspace. Concatenating the two
coordinate matrices therefore spans the sum. Row rank equals column rank,
so a largest nonzero minor selects columns spanning its full image. Their
maximal minors give the output Plücker coordinates. A finite search over
rational determinants supplies the choices, including order zero.
-/

noncomputable section
namespace OMA.S_mo_303291

section
open Matrix Function Set Submodule
open scoped Matrix

theorem replaced_matrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ)
    (I : Rows n k) (j : Fin k) (i : Fin n) :
    A.submatrix (update I j i) id = (A.submatrix I id).updateRow j (A i) := by
  ext a b
  by_cases e : a = j <;> simp [Matrix.submatrix_apply,Matrix.updateRow_apply,Function.update_apply,e]

theorem cofactor_block {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (I : Rows n k) :
    (liftCols (minor A)).submatrix id (fun j => (I,j)) = A * (A.submatrix I id).adjugate := by
  ext i j
  change minor A (update I j i) = _
  rw [minor,replaced_matrix,← Matrix.cramer_transpose_apply,Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose]
  simp [Matrix.mul_apply,Matrix.mulVec, dotProduct, mul_comm]

theorem range_lift {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (H : ∃ I, minor A I ≠ 0) :
    LinearMap.range (liftCols (minor A)).mulVecLin = LinearMap.range A.mulVecLin := by
  classical
  apply le_antisymm
  · rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨⟨I,j⟩,rfl⟩
    refine ⟨(A.submatrix I id).adjugate.col j,?_⟩
    funext i
    exact (congrFun (congrFun (cofactor_block A I) i) j).symm
  · obtain ⟨I,hI⟩ := H
    let B := A.submatrix I id
    have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hI
    have hU : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr hu
    have hAdj : IsUnit B.adjugate := by
      rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_adjugate]
      exact hu.pow _
    have hblock : LinearMap.range (A*B.adjugate).mulVecLin = LinearMap.range A.mulVecLin := by
      rw [Matrix.mulVecLin_mul,LinearMap.range_comp,LinearMap.range_eq_top.mpr ?_,Submodule.map_top]
      exact Matrix.mulVec_surjective_iff_isUnit.mpr hAdj
    rw [← hblock,← cofactor_block A I,Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨(I,j),rfl⟩

end

section
open Matrix Function Set Submodule
open scoped Matrix

theorem lift_smul {n k : ℕ} (p : Coordinates n k) (c : ℚ) : liftCols (c • p) = c • liftCols p := rfl

theorem scalar_range {n : ℕ} {l : Type} [Fintype l] (A : Matrix (Fin n) l ℚ) {c : ℚ} (hc : c ≠ 0) :
    LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
  ext x; constructor
  · rintro ⟨v,rfl⟩
    exact ⟨c • v,by simp [Matrix.mulVec_smul,Matrix.smul_mulVec]⟩
  · rintro ⟨v,rfl⟩
    exact ⟨c⁻¹ • v,by simp [Matrix.mulVec_smul,Matrix.smul_mulVec,smul_smul,hc]⟩

theorem range_rep {n k : ℕ} {p : Coordinates n k} {U : Submodule ℚ (Fin n → ℚ)}
    (h : Represents p U) : LinearMap.range (liftCols p).mulVecLin = U := by
  obtain ⟨A,c,hc,rfl,hp,rfl⟩ := h
  rw [lift_smul,scalar_range _ hc,range_lift _ hp]

theorem range_joined {n k l : ℕ} {p : Coordinates n k} {q : Coordinates n l}
    {U V : Submodule ℚ (Fin n → ℚ)} (hp : Represents p U) (hq : Represents q V) :
    LinearMap.range (joined p q).mulVecLin = U ⊔ V := by
  rw [← range_rep hp,← range_rep hq]
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,(Matrix.fromCols_mulVec _ _ w).symm⟩
  · intro hx
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨Sum.elim u v,Matrix.fromCols_mulVec_sumElim _ _ _ _⟩

end

section
open Matrix Function Set Submodule Module
open scoped Matrix

theorem selectColumns {n : ℕ} {L : Type} [Fintype L] (A : Matrix (Fin n) L ℚ) :
    ∃ J : Fin A.rank → L, LinearIndependent ℚ (A.col ∘ J) ∧
      LinearMap.range (A.submatrix id J).mulVecLin = LinearMap.range A.mulVecLin := by
  classical
  obtain ⟨K,a,ha,hs,hi⟩ := exists_linearIndependent' ℚ A.col
  letI : Fintype K := Fintype.ofInjective a ha
  have hc : A.rank = Fintype.card K := by
    rw [Matrix.rank_eq_finrank_span_cols,← hs,finrank_span_eq_card hi]
  let e : Fin A.rank ≃ K := Fintype.equivOfCardEq (by simpa using hc)
  refine ⟨a ∘ e,(hi.comp _ e.injective),?_⟩
  rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin,← hs]
  congr 1
  change Set.range ((A.col ∘ a) ∘ e) = _
  exact e.surjective.range_comp _

theorem independent_minor {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ)
    (hA : LinearIndependent ℚ A.col) : ∃ I, minor A I ≠ 0 := by
  classical
  have hr : Aᵀ.rank = k := by rw [Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card hA,Fintype.card_fin]
  obtain ⟨I,hi,_⟩ := selectColumns Aᵀ
  let e : Fin k ≃ Fin Aᵀ.rank := finCongr hr.symm
  refine ⟨I ∘ e,?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  exact hi.comp _ e.injective

theorem bound_minor {n r : ℕ} {L : Type} [Fintype L] (A : Matrix (Fin n) L ℚ)
    (I : Fin r → Fin n) (J : Fin r → L) (h : (A.submatrix I J).det ≠ 0) :
    r ≤ A.rank := by
  have hr := Matrix.rank_submatrix_le (A:=A) I J
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero h
  rwa [Matrix.rank_eq_finrank_span_cols (A.submatrix I J),finrank_span_eq_card hli,Fintype.card_fin] at hr

end

section
open Matrix Function Set Submodule Module
open scoped Matrix

def IsTopMinor {n : ℕ} {L : Type} (A : Matrix (Fin n) L ℚ) {r : ℕ}
    (I : Fin r → Fin n) (J : Fin r → L) : Prop :=
  (A.submatrix I J).det ≠ 0 ∧ ∀ (s : ℕ), s ≤ n → ∀ (K : Fin s → Fin n) (H : Fin s → L),
    (A.submatrix K H).det ≠ 0 → s ≤ r

theorem rank_witness {n : ℕ} {L : Type} [Fintype L] (A : Matrix (Fin n) L ℚ) :
    ∃ (I : Rows n A.rank) (J : Fin A.rank → L), IsTopMinor A I J := by
  obtain ⟨J,hJ,_⟩ := selectColumns A
  obtain ⟨I,hI⟩ := independent_minor (A.submatrix id J) hJ
  exact ⟨I,J,hI,fun _ _ K H h => bound_minor A K H h⟩

theorem top_span {n r : ℕ} {L : Type} [Fintype L] (A : Matrix (Fin n) L ℚ)
    {I : Rows n r} {J : Fin r → L} (h : IsTopMinor A I J) :
    LinearMap.range (A.submatrix id J).mulVecLin = LinearMap.range A.mulVecLin := by
  obtain ⟨I',J',h'⟩ := rank_witness A
  have hb : A.rank ≤ n := by simpa using A.rank_le_card_height
  have hr := h.2 A.rank hb I' J' h'.1
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.range_mulVecLin,Matrix.range_mulVecLin]
    apply Submodule.span_mono
    rintro _ ⟨j,rfl⟩
    exact ⟨J j,rfl⟩
  · exact hr.trans (bound_minor (A.submatrix id J) I id h.1)

theorem solve {n k l : ℕ} {p : Coordinates n k} {q : Coordinates n l}
    {U V : Submodule ℚ (Fin n → ℚ)} (hp : Represents p U) (hq : Represents q V) :
    (∃ (r : ℕ) (_ : r ≤ n) (I : Rows n r)
      (J : Fin r → (Rows n k × Fin k) ⊕ (Rows n l × Fin l)), IsTopMinor (joined p q) I J) ∧
    (∀ (r : ℕ) (I : Rows n r) (J : Fin r → (Rows n k × Fin k) ⊕ (Rows n l × Fin l)),
      IsTopMinor (joined p q) I J → Represents (output p q J) (U ⊔ V)) := by
  obtain ⟨I,J,h⟩ := rank_witness (joined p q)
  refine ⟨⟨_,by simpa using (joined p q).rank_le_card_height,I,J,h⟩,?_⟩
  intro r K H hm
  refine ⟨(joined p q).submatrix id H,1,one_ne_zero,?_,⟨K,hm.1⟩,?_⟩
  · rw [one_smul]; rfl
  · exact (top_span _ hm).trans (range_joined hp hq)

end

section
open Matrix Function Set Submodule Module
open scoped Matrix

theorem pivot_iff {n : ℕ} {L : Type} [Fintype L] [DecidableEq L]
    (A : Matrix (Fin n) L ℚ) (u : ScanIndex n L) :
    u ∈ pivots A ↔ IsTopMinor A u.2.1 u.2.2 := by
  have hit (z : ScanIndex n L) :
      z ∈ nonzeroMinors A ↔ (A.submatrix z.2.1 z.2.2).det ≠ 0 := by simp [nonzeroMinors]
  rw [pivots,Finset.mem_filter,hit]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h,?_⟩
    intro s hs K H hk
    let z : ScanIndex n L := ⟨⟨s,by omega⟩,K,H⟩
    rw [e]
    exact Finset.le_sup (f:=fun t : ScanIndex n L => t.1.val) ((hit z).mpr hk)
  · intro h
    refine ⟨h.1,le_antisymm (Finset.le_sup (f:=fun t : ScanIndex n L => t.1.val) ((hit u).mpr h.1)) ?_⟩
    apply Finset.sup_le
    intro z hz
    exact h.2 _ (by omega : z.1.val ≤ n) _ _ ((hit z).mp hz)

theorem complete_result :
    ∀ (n k l : ℕ) (p : Coordinates n k) (q : Coordinates n l) (U V : Submodule ℚ (Fin n → ℚ)),
      Represents p U → Represents q V →
      (pivots (joined p q)).Nonempty ∧
      ∀ u ∈ pivots (joined p q), Represents (output p q u.2.2) (U ⊔ V) := by
  intro n k l p q U V hp hq
  obtain ⟨⟨r,hr,I,J,h⟩,all⟩ := solve hp hq
  let u : ScanIndex n _ := ⟨⟨r,by omega⟩,I,J⟩
  exact ⟨⟨u,(pivot_iff _ u).mpr h⟩,fun z hz => all _ _ _ ((pivot_iff _ z).mp hz)⟩

end

end OMA.S_mo_303291

theorem OMA.solution : type_of% @OMA.S_mo_303291.main :=
  OMA.S_mo_303291.complete_result
