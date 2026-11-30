import FormalConjectures.ErdosProblems.«1069»

/-! Shorter proof of the grid lower bound for Erdős Problem 1069. -/

open EuclideanGeometry

theorem OMA.solution : type_of% @Erdos1069.erdos_1069.variants.lattice := by
  classical
  intro m hm
  let ax (i : Fin 2) (r : ℝ) : AffineSubspace ℝ ℝ² :=
    AffineSubspace.mk' (WithLp.toLp 2 fun _ => r) (EuclideanSpace.projₗ i).ker
  have hmem (i : Fin 2) (r : ℝ) (p : ℝ²) : p ∈ ax i r ↔ p i = r := by
    simp [ax, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]
  have hline (i : Fin 2) (r : ℝ) : IsLine (ax i r) := by
    have rk := (EuclideanSpace.projₗ i (𝕜 := ℝ) (ι := Fin 2)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr fun y => ⟨WithLp.toLp 2 fun _ => y, rfl⟩,
      finrank_top, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin] at rk
    unfold IsLine ax; rw [AffineSubspace.direction_mk']; omega
  let pt (u : Fin 2 → Fin m) : ℝ² := WithLp.toLp 2 fun i => ((u i).1 : ℝ)
  have pinj : Function.Injective pt := fun u v h => funext fun i =>
    Fin.ext (Nat.cast_injective (congrArg (fun p : ℝ² => p i) h))
  let G := Finset.univ.map ⟨pt, pinj⟩
  refine ⟨G, by simp [G], ?_⟩
  let L (u : Fin 2 × Fin m) := ax u.1 u.2.1
  have linj : Function.Injective L := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have t (y : ℝ) : (if j = i then (u.1 : ℝ) else y) = v.1 := by
      let p : ℝ² := WithLp.toLp 2 fun k => if k = i then (u.1 : ℝ) else y
      exact (hmem j _ p).mp ((show ax i _ = ax j _ from h) ▸ (hmem i _ p).mpr (by simp [p]))
    refine Prod.ext (by_contra fun hij => by simpa [Ne.symm hij] using t (v.1 + 1))
      (Fin.ext (Nat.cast_injective (R := ℝ) (by simpa using t u.1)))
  have hsub : Set.range L ⊆ Erdos1069.richLines G m := by
    rintro _ ⟨⟨i, u⟩, rfl⟩
    refine ⟨hline _ _, ?_⟩
    let row (v : Fin m) (j : Fin 2) := if j = i then u else v
    have rinj : Function.Injective row := fun v w h => by
      simpa [row, show i.rev ≠ i by fin_cases i <;> decide] using congrFun h i.rev
    have inc : Set.range (pt ∘ row) ⊆ (G : Set ℝ²) ∩ (L (i, u) : Set ℝ²) := by
      rintro _ ⟨v, rfl⟩; simp [G, L, hmem, pt, row]
    simpa [Set.ncard_range_of_injective (pinj.comp rinj), Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard inc ((Finset.finite_toSet G).inter_of_left _)
  simpa [Set.ncard_range_of_injective linj, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard hsub (Erdos1069.richLines_finite G hm)
