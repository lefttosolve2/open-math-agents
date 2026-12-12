import OMAReductions.R_mo_179168_R1

-- Reduction mo-179168.R1.H1.R1 of step mo-179168.R1.H1
-- Credit: @para1lel

/-!
Extend both independent sets to bases of their common span. The change of coordinates
on the dual gives the Alon–Jaeger–Tarsi matrix problem over `ZMod 5`.

The three matrix statements align with the accepted base and contraction results
and the remaining minimum-distance case in the Open Problem Garden problem
`opg-a-nowhere-zero-point-in-a-linear-mapping.R1.H1.R1.H2.R1.H2.R1`.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-a-nowhere-zero-point-in-a-linear-mapping.R1.H1.R1.H2.R1.H2.R1.lean
-/

namespace OMA.R_mo_179168_R1_H1_R1

/-- The base of the matrix problem, through dimension twelve. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 12 → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
    ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- Matrices with a direction supported on at most six coordinates in their graph
reduce to smaller dimensions. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n →
    (∀ m < n, ∀ (A : Matrix (Fin m) (Fin m) (ZMod 5)), IsUnit A.det →
      ∃ x y : Fin m → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) →
    ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det → ∀ v : Fin n → ZMod 5,
      v ≠ 0 →
      (Finset.univ.filter (fun i => v i ≠ 0)).card +
        (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card ≤ 6 →
      ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- In the remaining case the graph of the matrix has minimum Hamming distance at least seven. -/
def H3 : Prop :=
  ∀ n : ℕ, 12 < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
    (∀ v : Fin n → ZMod 5, v ≠ 0 →
      7 ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card +
        (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card) →
    ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

lemma matrix_avoidance (hbase : H1) (hsparse : H2) (hdense : H3) :
    ∀ n : ℕ, ∀ (A : Matrix (Fin n) (Fin n) (ZMod 5)), IsUnit A.det →
      ∃ x y : Fin n → ZMod 5, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A hA
    by_cases small : n ≤ 12
    · exact hbase n small A hA
    by_cases high : ∀ v : Fin n → ZMod 5, v ≠ 0 →
        7 ≤ (Finset.univ.filter (fun i => v i ≠ 0)).card +
          (Finset.univ.filter (fun i => A.mulVec v i ≠ 0)).card
    · exact hdense n (by omega) A hA high
    push Not at high
    obtain ⟨v, hv, hlow⟩ := high
    exact hsparse n (by omega) ih A hA v hv (by omega)

lemma basis_in_span {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {S : Set V} (W : Submodule K V) [FiniteDimensional K W]
    (hS : LinearIndepOn K id S) (hSW : S ⊆ W) :
    ∃ b : Module.Basis (Fin (Module.finrank K W)) K W,
      ∀ x (hx : x ∈ S), (⟨x, hSW hx⟩ : W) ∈ Set.range b := by
  let v (x : S) : W := ⟨x, hSW x.property⟩
  have hind : LinearIndependent K v := LinearIndependent.of_comp W.subtype hS
  let b := Module.Basis.extend hind.linearIndepOn_id
  let e := b.indexEquiv (Module.finBasis K W)
  refine ⟨b.reindex e, fun x hx => ?_⟩
  rw [Module.Basis.range_reindex]
  change _ ∈ Set.range (Module.Basis.extend hind.linearIndepOn_id)
  rw [Module.Basis.range_extend]
  exact (Module.Basis.subset_extend hind.linearIndepOn_id) ⟨⟨x, hx⟩, rfl⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_179168_R1.H1 := by
  classical
  intro hbase hsparse hdense K V _ _ _ _ A B hK hAfin hBfin hA hB
  let W := Submodule.span K (A ∪ B)
  let : FiniteDimensional K W := FiniteDimensional.span_of_finite K (hAfin.union hBfin)
  obtain ⟨a, ha⟩ := basis_in_span W hA (fun _ hx => Submodule.subset_span (Or.inl hx))
  obtain ⟨b, hb⟩ := basis_in_span W hB (fun _ hx => Submodule.subset_span (Or.inr hx))
  let n := Module.finrank K W
  let ea := a.constr K (M' := K)
  let eb := b.constr K (M' := K)
  let g := ea.trans eb.symm
  let M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' g.toLinearMap
  have hM : IsUnit M.det := by
    rw [show M.det = LinearMap.det g.toLinearMap from LinearMap.det_toMatrix' _]
    exact g.isUnit_det'
  let e := ZMod.ringEquivOfPrime K (by decide : Nat.Prime 5) hK
  let N := M.map e.symm
  have hN : IsUnit N.det := by
    exact e.symm.map_det M ▸ hM.map e.symm.toRingHom
  obtain ⟨x, y, hx, hy, hxy⟩ := matrix_avoidance hbase hsparse hdense n N hN
  let u : Fin n → K := fun i => e (x i)
  have hg (i : Fin n) : g u i = e (y i) := by
    apply e.symm.injective
    have hm : M.mulVec u = g u := LinearMap.toMatrix'_mulVec g.toLinearMap u
    rw [← hm, e.symm_apply_apply]
    have hu : e.symm.toRingHom ∘ u = x := funext fun j => e.symm_apply_apply (x j)
    change e.symm.toRingHom ((M.mulVec u) i) = y i
    rw [RingHom.map_mulVec, hu]
    exact congrFun hxy i
  refine ⟨ea u, ?_⟩
  intro z hz
  rcases hz with hza | hzb
  · obtain ⟨i, hi⟩ := ha z hza
    rw [← hi, Module.Basis.constr_basis]
    exact fun h => hx i (e.injective (h.trans e.map_zero.symm))
  · obtain ⟨i, hi⟩ := hb z hzb
    have hae : ea u = eb (g u) := (eb.apply_symm_apply (ea u)).symm
    rw [← hi, hae, Module.Basis.constr_basis, hg]
    exact fun h => hy i (e.injective (h.trans e.map_zero.symm))

end OMA.R_mo_179168_R1_H1_R1
