import OMAReductions.R_Green53_green_53_R1

-- Credit: @Oceanswave
/-! Parity-check Rank-Nullity and coloring-to-partition bridge (`Green53.green_53.R1.H1`). -/

open Function
open scoped Pointwise Classical

theorem OMA.solution : OMA.R_Green53_green_53_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨c, fun n K A hcov hdisj => ?_⟩
  have hmem : ∀ x : 𝔽₂ n, ∃ i : Fin K, x ∈ A i := fun x => by
    have hx : x ∈ ⋃ i, A i := hcov.symm ▸ Set.mem_univ x
    exact Set.mem_iUnion.mp hx
  let χ : 𝔽₂ n → Fin K := fun x => (hmem x).choose
  have hχ_mem : ∀ x : 𝔽₂ n, x ∈ A (χ x) := fun x => (hmem x).choose_spec
  obtain ⟨i, v, r, hpar⟩ := hc n K χ
  let L : 𝔽₂ n →ₗ[ZMod 2] 𝔽₂ (c K) :=
    { toFun := fun w j => ∑ t : Fin n, r j t * w t
      map_add' := fun x y => by
        ext j
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  let W : Submodule (ZMod 2) (𝔽₂ n) := LinearMap.ker L
  let S : AffineSubspace (ZMod 2) (𝔽₂ n) := AffineSubspace.mk' v W
  refine ⟨i, S, ?_, ?_⟩
  · intro x hx
    have hmemS : x - v ∈ W := AffineSubspace.mem_mk'.mp hx
    have hLw : L (x - v) = 0 := LinearMap.mem_ker.mp hmemS
    have hpar_w : ∀ j : Fin (c K), ∑ t : Fin n, r j t * (x - v) t = 0 :=
      fun j => congrFun hLw j
    have hsum : v + (x - v) ∈ {y | χ y = i} + {y | χ y = i} := hpar (x - v) hpar_w
    have hx_eq : v + (x - v) = x := add_sub_cancel v x
    rw [hx_eq] at hsum
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hsum
    have haA : a ∈ A i := by rw [← ha]; exact hχ_mem a
    have hbA : b ∈ A i := by rw [← hb]; exact hχ_mem b
    exact ⟨a, haA, b, hbA, hab⟩
  · have hdir : S.direction = W := AffineSubspace.direction_mk' v W
    rw [hdir]
    have hrn : Module.finrank (ZMod 2) (LinearMap.range L) + Module.finrank (ZMod 2) W =
        Module.finrank (ZMod 2) (𝔽₂ n) :=
      LinearMap.finrank_range_add_finrank_ker L
    have hdim_dom : Module.finrank (ZMod 2) (𝔽₂ n) = n := by simp
    have hdim_cod : Module.finrank (ZMod 2) (𝔽₂ (c K)) = c K := by simp
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range L) ≤ c K :=
      (Submodule.finrank_le (LinearMap.range L)).trans_eq hdim_cod
    calc n = Module.finrank (ZMod 2) (𝔽₂ n) := hdim_dom.symm
      _ = Module.finrank (ZMod 2) (LinearMap.range L) + Module.finrank (ZMod 2) W := hrn.symm
      _ ≤ c K + Module.finrank (ZMod 2) W := Nat.add_le_add_right hrange_le _
      _ = Module.finrank (ZMod 2) W + c K := Nat.add_comm _ _
