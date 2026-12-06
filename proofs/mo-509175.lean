import OMAStatements.S_mo_509175

open Set Topology OMA.S_mo_509175
open scoped BigOperators

namespace OMA.MO509175

private def dropVertex {n : ℕ} (y : vertexChart n) : chartTarget n := by
  refine ⟨fun i => y.val (some i), ?_⟩
  rcases y.property with ⟨hn, hs, ⟨j, hj⟩, hp⟩
  refine ⟨⟨fun i => hn (some i), ?_⟩, ?_⟩
  · cases j with
    | none => exact (ne_of_gt hp hj).elim
    | some i => exact ⟨i, hj⟩
  · rw [Fintype.sum_option] at hs
    linarith

private def liftVertex {n : ℕ} (x : chartTarget n) : vertexChart n := by
  refine ⟨fun j => Option.elim j (1 - ∑ i, x.val i) x.val, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact sub_nonneg.mpr x.property.2.le
    | some i => exact x.property.1.1 i
  · rw [Fintype.sum_option]
    simp
  · obtain ⟨i, hi⟩ := x.property.1.2
    exact ⟨some i, hi⟩
  · exact sub_pos.mpr x.property.2

private def chartHomeomorph (n : ℕ) : vertexChart n ≃ₜ chartTarget n where
  toFun := dropVertex
  invFun := liftVertex
  left_inv y := by
    apply Subtype.ext
    funext j
    cases j with
    | some _ => rfl
    | none =>
      have hs := y.property.2.1
      rw [Fintype.sum_option] at hs
      change 1 - ∑ i, y.val (some i) = y.val none
      linarith
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (some i)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    cases j with
    | some i => exact (continuous_apply i).comp continuous_subtype_val
    | none =>
      exact continuous_const.sub
        (continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_subtype_val)

private theorem zeroFace_clopen {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : S ⊆ orthantBoundary n) (i : Fin n) :
    @IsClopen S (faceGenerated S) {x : S | x.val i = 0} := by
  let : TopologicalSpace S := faceGenerated S
  have basic (j : Fin n) {U : Set (Fin n → ℝ)} (hU : IsOpen U) :
      IsOpen {x : S | x.val j = 0 ∧ x.val ∈ U} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨j, U, hU, rfl⟩
  constructor
  · rw [← isOpen_compl_iff]
    have hcover :
        ({x : S | x.val i = 0} : Set S)ᶜ =
          ⋃ j : Fin n, {x : S | x.val j = 0 ∧ x.val i ≠ 0} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hi
        obtain ⟨j, hj⟩ := (hS x.property).2
        exact ⟨j, hj, hi⟩
      · rintro ⟨j, -, hi⟩
        exact hi
    rw [hcover]
    apply isOpen_iUnion
    intro j
    exact basic j ((isClosed_eq (continuous_apply i) continuous_const).isOpen_compl)
  · simpa only [Set.mem_univ, and_true] using basic i isOpen_univ

private theorem strata_clopen {n : ℕ} (S : Set (Fin n → ℝ))
    (hS : S ⊆ orthantBoundary n) (I : Set (Fin n)) :
    @IsClopen S (faceGenerated S) (zeroStratum S I) := by
  classical
  let : TopologicalSpace S := faceGenerated S
  change IsClopen (zeroStratum S I)
  let F (i : Fin n) : Set S :=
    if i ∈ I then {x : S | x.val i = 0} else {x : S | x.val i = 0}ᶜ
  have heq : zeroStratum S I = ⋂ i, F i := by
    ext x
    simp only [zeroStratum, Set.mem_ofPred_eq, Set.mem_iInter]
    apply forall_congr'
    intro i
    by_cases h : i ∈ I <;> simp [F, h]
  rw [heq]
  apply isClopen_iInter_of_finite
  intro i
  by_cases h : i ∈ I
  · simpa [F, h] using zeroFace_clopen S hS i
  · simpa [F, h] using (zeroFace_clopen S hS i).compl

private theorem target_connected (n : ℕ) (hn : 2 ≤ n) : PathConnectedSpace (chartTarget n) := by
  let i : Fin n := ⟨0, by omega⟩
  have hz : (0 : Fin n → ℝ) ∈ chartTarget n :=
    ⟨⟨fun _ => le_rfl, ⟨i, rfl⟩⟩, by simp⟩
  apply isPathConnected_iff_pathConnectedSpace.mp
  refine StarConvex.isPathConnected (a := (0 : Fin n → ℝ)) ?_ hz
  intro y hy a b ha hb hab
  obtain ⟨hyn, j, hj⟩ := hy.1
  have hsum := hy.2
  rw [smul_zero, zero_add]
  refine ⟨⟨fun k => mul_nonneg hb (hyn k), ⟨j, ?_⟩⟩, ?_⟩
  · simp [hj]
  · change (∑ k, b * y k) < 1
    rw [← Finset.mul_sum]
    have hsum_nonneg : 0 ≤ ∑ k, y k := Finset.sum_nonneg fun k _ => hyn k
    calc
      b * (∑ k, y k) ≤ 1 * (∑ k, y k) :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
      _ < 1 := by simpa only [one_mul] using hsum

private theorem topologies_distinct (n : ℕ) (hn : 2 ≤ n) :
    faceGenerated (chartTarget n) ≠ (inferInstance : TopologicalSpace (chartTarget n)) := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hval := congrArg Fin.val h
    change 0 = 1 at hval
    omega
  let z : chartTarget n :=
    ⟨0, ⟨⟨fun _ => le_rfl, ⟨i, rfl⟩⟩, by simp⟩⟩
  let w : chartTarget n :=
    ⟨fun k => if k = i then (1 : ℝ) / 2 else 0,
      ⟨⟨fun k => by by_cases hki : k = i <;> simp [hki], ⟨j, by simp [hij.symm]⟩⟩, by
        simp; norm_num⟩⟩
  intro heq
  have hc := zeroFace_clopen (chartTarget n) (fun _ hx => hx.1) i
  rw [heq] at hc
  let : PathConnectedSpace (chartTarget n) := target_connected n hn
  have hu := hc.eq_univ ⟨z, rfl⟩
  have hw : w ∈ ({x : chartTarget n | x.val i = 0} : Set (chartTarget n)) := by rw [hu]; trivial
  change (if i = i then (1 : ℝ) / 2 else 0) = 0 at hw
  norm_num at hw

private theorem open_from_charts (n : ℕ) (U : Set (simplexBoundary n)) :
    IsOpen U ↔ ∀ j, IsOpen (U ∩ chartDomain n j) := by
  have hopen (j : Option (Fin n)) : IsOpen (chartDomain n j) :=
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtype_val)
  refine ⟨fun h j => h.inter (hopen j), fun h => ?_⟩
  have hcover : U = ⋃ j, U ∩ chartDomain n j := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hy
      have hs := y.property.2.1
      have hj : ∃ j, 0 < y.val j := by
        by_contra! hnone
        have hall (j : Option (Fin n)) : y.val j = 0 :=
          le_antisymm (hnone j) (y.property.1 j)
        simp [hall] at hs
      obtain ⟨j, hj⟩ := hj
      exact ⟨j, hy, hj⟩
    · rintro ⟨j, hy, -⟩
      exact hy
  rw [hcover]
  exact isOpen_iUnion h

end OMA.MO509175

open OMA.MO509175 in
theorem OMA.solution : type_of% @OMA.S_mo_509175.main :=
  fun n => ⟨⟨chartHomeomorph n, fun _ _ => rfl⟩,
    fun S hS I => strata_clopen S hS I, topologies_distinct n, open_from_charts n⟩
