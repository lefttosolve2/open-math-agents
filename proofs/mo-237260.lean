import OMAStatements.S_mo_237260
open scoped RealInnerProductSpace NNReal

theorem OMA.solution : type_of% @OMA.S_mo_237260.main := by
  intro X Y Z W H _ _ _ _ _ _ _ A δ M G test α grad bracket k inv kill hodge gauge pair hk small
  have inside (x : X) : M (δ x) ∈ LinearMap.range A :=
    (hodge _).2 fun h => (pair x h).trans (gauge _)
  let F (y z : Y) := y - M (δ (G z))
  have contract (y : Y) : ContractingWith k (F y) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    unfold F
    rw [dist_sub_left, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← map_sub]
    exact small _
  have unique (x z : X) (h : A x + M (δ x) = A z + M (δ z)) : A x = A z := by
    let y := A x + M (δ x)
    apply (contract y).fixedPoint_unique'
    · change y - M (δ (G (A x))) = A x
      rw [kill, show y = A x + M (δ x) from rfl, add_sub_cancel_right]
    · change y - M (δ (G (A z))) = A z
      rw [kill, show y = A z + M (δ z) from h, add_sub_cancel_right]
  have solve (y : Y) (hy : y ∈ LinearMap.range A) :
      ∃! x, G (A x) = x ∧ A x + M (δ x) = y := by
    let z := ContractingWith.fixedPoint (F y) (contract y)
    have hz : y - M (δ (G z)) = z := (contract y).fixedPoint_isFixedPt
    have mem : z ∈ LinearMap.range A := by
      exact (show y - M (δ (G z)) ∈ LinearMap.range A from
        (LinearMap.range A).sub_mem hy (inside (G z))) |> fun hv => (congrArg (· ∈ LinearMap.range A) hz).mp hv
    have hg := inv z mem
    have he : A (G z) + M (δ (G z)) = y := by
      rw [hg]
      exact (sub_eq_iff_eq_add.mp hz).symm
    refine ⟨G z, ⟨by rw [hg], he⟩, ?_⟩
    rintro x ⟨hx, hx'⟩
    have ha := unique x (G z) (hx'.trans he.symm)
    exact hx.symm.trans (congrArg G (ha.trans hg))
  refine ⟨?_, ?_, solve⟩
  · ext x
    change A x + M (δ x) = 0 ↔ A x = 0
    constructor
    · intro h
      simpa only [map_zero] using unique x 0 (by simpa using h)
    · intro h
      have hd := kill x
      rw [h, map_zero, map_zero] at hd
      rw [← hd, h, map_zero, zero_add]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact (LinearMap.range A).add_mem (LinearMap.mem_range_self A x) (inside x)
    · intro y hy
      obtain ⟨x, ⟨_, hx⟩, _⟩ := solve y hy
      exact ⟨x, hx⟩
