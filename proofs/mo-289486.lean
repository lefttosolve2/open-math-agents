import OMAStatements.S_mo_289486

namespace OMA.P_mo_289486

open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem sum_split (p : V → Prop) [DecidablePred p] (v u : V) (huv : u ≠ v)
    (hp : ∀ z, ¬ p z ↔ z = v ∨ z = u) (f : V → ℝ) :
    ∑ z, f z = ∑ w : {w // p w}, f w.1 + f v + f u := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h1 : Finset.univ.filter (fun z => ¬ p z) = {v, u} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hp z
  rw [h1, Finset.sum_pair huv.symm, add_assoc]
  congr 1
  exact Finset.sum_subtype _ (fun z => by simp) f

theorem key (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V)
    (hv : G.neighborFinset v = {u}) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.adjMatrix ℝ))) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
        ((G.adjMatrix ℝ).submatrix (fun w : {w : V // w ≠ v ∧ w ≠ u} => w.1)
          (fun w : {w : V // w ≠ v ∧ w ≠ u} => w.1)))) := by
  classical
  have hadj : ∀ z, G.Adj v z ↔ z = u := fun z => by
    rw [← G.mem_neighborFinset, hv, Finset.mem_singleton]
  have hvu : G.Adj v u := (hadj u).2 rfl
  have huv : u ≠ v := fun h => G.irrefl (h ▸ hvu)
  set W := {w : V // w ≠ v ∧ w ≠ u}
  set A := G.adjMatrix ℝ with hA
  set A2 := A.submatrix (fun w : W => w.1) (fun w : W => w.1) with hA2
  have hp : ∀ z, ¬ (z ≠ v ∧ z ≠ u) ↔ z = v ∨ z = u := fun z => by tauto
  have split := fun f : V → ℝ => sum_split (fun z => z ≠ v ∧ z ≠ u) v u huv hp f
  have Aapp : ∀ i j, A i j = if G.Adj i j then 1 else 0 := fun i j => by
    rw [hA, SimpleGraph.adjMatrix_apply]
  -- row formulas
  have row_v : ∀ x : V → ℝ, (A *ᵥ x) v = x u := by
    intro x
    simp only [Matrix.mulVec, dotProduct]
    rw [split]
    have h0 : ∑ w : W, A v w.1 * x w.1 = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      rw [Aapp, if_neg (fun h => w.2.2 ((hadj w.1).1 h)), zero_mul]
    rw [h0, Aapp, Aapp, if_neg (G.irrefl (v := v)), if_pos hvu]
    ring
  have row_u : ∀ x : V → ℝ, (A *ᵥ x) u = (∑ w : W, A u w.1 * x w.1) + x v := by
    intro x
    simp only [Matrix.mulVec, dotProduct]
    rw [split, Aapp u v, Aapp u u, if_pos hvu.symm, if_neg (G.irrefl (v := u))]
    ring
  have row_w : ∀ (x : V → ℝ) (w : W),
      (A *ᵥ x) w.1 = (A2 *ᵥ (fun w' : W => x w'.1)) w + A w.1 u * x u := by
    intro x w
    simp only [Matrix.mulVec, dotProduct]
    rw [split, Aapp w.1 v, if_neg (fun h => w.2.2 ((hadj w.1).1 h.symm)), zero_mul, add_zero]
    rfl
  -- the restriction map
  let R : LinearMap.ker (Matrix.toLin' A) →ₗ[ℝ] LinearMap.ker (Matrix.toLin' A2) :=
    { toFun := fun x => ⟨fun w : W => x.1 w.1, by
        have hx : A *ᵥ x.1 = 0 := by
          have := x.2
          rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        funext w
        have hxu : x.1 u = 0 := (row_v x.1).symm.trans (congrFun hx v)
        have := row_w x.1 w
        rw [congrFun hx w.1, hxu, mul_zero, add_zero] at this
        simp only [Pi.zero_apply]
        exact this.symm⟩
      map_add' := fun x y => by ext w; rfl
      map_smul' := fun c x => by ext w; rfl }
  have hinj : Function.Injective R := by
    intro x y hxy
    have hx : A *ᵥ x.1 = 0 := by
      have := x.2
      rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
    have hy : A *ᵥ y.1 = 0 := by
      have := y.2
      rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
    have hW : ∀ w : W, x.1 w.1 = y.1 w.1 := fun w => by
      have := congrArg (fun z => z.1 w) hxy
      simpa [R] using this
    have hxu : x.1 u = 0 := (row_v x.1).symm.trans (congrFun hx v)
    have hyu : y.1 u = 0 := (row_v y.1).symm.trans (congrFun hy v)
    have hxv := row_u x.1
    have hyv := row_u y.1
    rw [congrFun hx u] at hxv
    rw [congrFun hy u] at hyv
    have hsum : ∑ w : W, A u w.1 * x.1 w.1 = ∑ w : W, A u w.1 * y.1 w.1 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [hW w]
    apply Subtype.ext
    funext z
    by_cases hz : z ≠ v ∧ z ≠ u
    · exact hW ⟨z, hz⟩
    · rcases (hp z).1 hz with rfl | rfl
      · simp only [Pi.zero_apply] at hxv hyv
        linarith
      · rw [hxu, hyu]
  have hsurj : Function.Surjective R := by
    intro y
    have hy : A2 *ᵥ y.1 = 0 := by
      have := y.2
      rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this
    let x : V → ℝ := fun z =>
      if h : z ≠ v ∧ z ≠ u then y.1 ⟨z, h⟩ else if z = u then 0 else
        -(∑ w : W, A u w.1 * y.1 w)
    have xW : ∀ w : W, x w.1 = y.1 w := fun w => by
      simp only [x, dif_pos w.2]
      rfl
    have xu : x u = 0 := by
      simp [x]
    have xv : x v = -(∑ w : W, A u w.1 * y.1 w) := by
      simp [x, huv.symm]
    have hx : A *ᵥ x = 0 := by
      funext z
      by_cases hz : z ≠ v ∧ z ≠ u
      · have := row_w x ⟨z, hz⟩
        rw [xu, mul_zero, add_zero] at this
        rw [Pi.zero_apply, this]
        have e : (fun w' : W => x w'.1) = y.1 := funext xW
        rw [e, hy]
        rfl
      · rcases (hp z).1 hz with rfl | rfl
        · rw [row_v, xu]; rfl
        · rw [row_u, xv, Pi.zero_apply]
          have : ∑ w : W, A z w.1 * x w.1 = ∑ w : W, A z w.1 * y.1 w := by
            apply Finset.sum_congr rfl
            intro w _
            rw [xW w]
          rw [this]
          ring
    refine ⟨⟨x, by rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hx⟩, ?_⟩
    apply Subtype.ext
    funext w
    exact xW w
  exact (LinearEquiv.ofBijective R ⟨hinj, hsurj⟩).finrank_eq

end OMA.P_mo_289486

theorem OMA.solution : type_of% @OMA.S_mo_289486.main := by
  intro V _ _ G _ v u hv
  exact OMA.P_mo_289486.key G v u hv
