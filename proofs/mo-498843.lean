import OMAStatements.S_mo_498843

open Matrix SimpleGraph

namespace OMA.S_mo_498843

lemma detCutKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det ≠ 0 ↔ ∀ x, A *ᵥ x = 0 → x = 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h x hx
    apply h
    simpa using hx
  · intro h x y hxy
    apply sub_eq_zero.mp
    apply h
    rw [Matrix.mulVec_sub, hxy, sub_self]

lemma cut_mulVec {n : ℕ} (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : Fin (n + 1) → ℝ) (hx : x (Fin.last n) = 0) (i : Fin n) :
    ((L.submatrix Fin.castSucc Fin.castSucc) *ᵥ (fun j => x j.castSucc)) i =
      (L *ᵥ x) i.castSucc := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hx]

lemma realCutCriterion {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] :
    ((G.lapMatrix ℝ).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 ↔ G.Connected := by
  classical
  let L := G.lapMatrix ℝ
  let A := L.submatrix Fin.castSucc Fin.castSucc
  change A.det ≠ 0 ↔ G.Connected
  rw [detCutKernel]
  constructor
  · intro h
    apply (G.connected_iff_exists_forall_reachable).2
    refine ⟨Fin.last n, fun v => ?_⟩
    by_contra hv
    let x : Fin (n + 1) → ℝ := fun i => if G.Reachable (Fin.last n) i then 0 else 1
    have hx : x (Fin.last n) = 0 := if_pos SimpleGraph.Reachable.rfl
    have hxv : x v = 1 := if_neg hv
    have hL : L *ᵥ x = 0 := by
      apply (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable).2
      intro i j hij
      have hh : G.Reachable (Fin.last n) i ↔ G.Reachable (Fin.last n) j :=
        ⟨fun hi => hi.trans hij, fun hj => hj.trans hij.symm⟩
      simp only [x, hh]
    have hA : A *ᵥ (fun j => x j.castSucc) = 0 := by
      funext i
      rw [cut_mulVec L x hx, hL]
      rfl
    have hzero := h _ hA
    have hall : ∀ i, x i = 0 := Fin.lastCases hx (fun i => congrFun hzero i)
    exact one_ne_zero (hxv.symm.trans (hall v))
  · intro h x hA
    let y : Fin (n + 1) → ℝ := Fin.snoc x 0
    have hy : y (Fin.last n) = 0 := by simp [y]
    have hy' (i : Fin n) : y i.castSucc = x i := by simp [y]
    have hcut (i : Fin n) : (L *ᵥ y) i.castSucc = 0 := by
      rw [← cut_mulVec L y hy, show (fun j : Fin n => y j.castSucc) = x from funext hy']
      exact congrFun hA i
    have henergy : L.toLinearMap₂' ℝ y y = 0 := by
      rw [Matrix.toLinearMap₂'_apply']
      simp [dotProduct, Fin.sum_univ_castSucc, hy, hcut]
    have hreach := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable y).1 henergy
    funext i
    rw [← hy' i, hreach _ _ (h i.castSucc (Fin.last n)), hy] <;> rfl

lemma cofactor_iff_connected {N : ℕ} (hN : 0 < N) (G : SimpleGraph (Fin N)) :
    laplacianCofactor G ≠ 0 ↔ G.Connected := by
  classical
  cases N with
  | zero => omega
  | succ n =>
    let A := (G.lapMatrix ℤ).submatrix Fin.castSucc Fin.castSucc
    change A.det ≠ 0 ↔ G.Connected
    let f : ℤ →+* ℝ := Int.castRingHom ℝ
    have hmap : f.mapMatrix A = (G.lapMatrix ℝ).submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      change ((G.lapMatrix ℤ i.castSucc j.castSucc : ℤ) : ℝ) = G.lapMatrix ℝ i.castSucc j.castSucc
      simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, Int.cast_sub]
      congr 1
      · by_cases h : i.castSucc = j.castSucc <;>
          simp [SimpleGraph.degMatrix, Matrix.diagonal_apply, h]
      · by_cases h : G.Adj i.castSucc j.castSucc <;> simp [SimpleGraph.adjMatrix, h]
    have heq := (f.map_det A).trans (congrArg Matrix.det hmap)
    have hne : A.det ≠ 0 ↔ f A.det ≠ 0 := by simp [f]
    rw [hne, heq]
    exact realCutCriterion G

lemma countWithCriterion (N : ℕ)
    (criterion : ∀ G : SimpleGraph (Fin N), laplacianCofactor G ≠ 0 ↔ G.Connected)
    (k : ℤ) : connectedHistogram N k = if k = 0 then 0 else edgeSubsetHistogram N k := by
  classical
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl, connectedHistogram, Finset.card_filter_eq_zero_iff]
    intro G _ h
    exact ((criterion G).2 h.1) h.2
  · rw [if_neg hk, connectedHistogram, edgeSubsetHistogram]
    have fromFinset (G : SimpleGraph (Fin N)) :
        fromEdgeSet (G.edgeFinset : Set (Sym2 (Fin N))) = G := by
      rw [coe_edgeFinset, fromEdgeSet_edgeSet]
    refine Finset.card_bij (fun G _ => (G.edgeFinset : Set (Sym2 (Fin N)))) ?_ ?_ ?_
    · intro G hG
      rw [Finset.mem_filter] at hG ⊢
      refine ⟨?_, (fromFinset G).symm ▸ hG.2.2⟩
      simp only [Finset.bind_def, Finset.pure_def, Finset.mem_sup, Finset.mem_singleton]
      exact ⟨G.edgeFinset, Finset.mem_powerset.mpr (edgeFinset_mono le_top), rfl⟩
    · intro G _ H _ he
      exact edgeFinset_inj.mp (Finset.coe_injective he)
    · intro s hs
      simp only [Finset.mem_filter, Finset.bind_def, Finset.pure_def, Finset.mem_sup,
        Finset.mem_singleton, Finset.mem_powerset] at hs
      obtain ⟨⟨t, ht, rfl⟩, hdet⟩ := hs
      let G := fromEdgeSet (t : Set (Sym2 (Fin N)))
      have hG : G.Connected := (criterion G).1 (hdet.trans_ne hk)
      refine ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG, hdet⟩, ?_⟩
      rw [coe_edgeFinset, edgeSet_fromEdgeSet]
      ext e
      exact ⟨fun h => h.1, fun h => ⟨h, not_isDiag_of_mem_edgeFinset (ht h)⟩⟩

end OMA.S_mo_498843

open OMA.S_mo_498843 in
theorem OMA.solution : type_of% @OMA.S_mo_498843.main := by
  intro N hN k
  exact countWithCriterion N (cofactor_iff_connected hN) k
