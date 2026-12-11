import OMAStatements.S_mo_412710

open OMA.S_mo_412710 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  intro n G V C _ _ _ _ _ b ρ code hc A
  have hA (g : G) (v : V) : A g *ᵥ b.equivFun v = b.equivFun (ρ g v) := by
    have hm : A g = LinearMap.toMatrix b b (ρ g).toLinearMap := by
      ext i j
      simp [A, LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
    rw [hm]
    simpa only [Module.Basis.equivFun_apply, LinearEquiv.coe_coe] using
      LinearMap.toMatrix_mulVec_repr b b (ρ g).toLinearMap v
  have hcodes (v : V) (c : C) :
      c ∈ orbitCodes A code (b.equivFun v) ↔ ∃ g : G, c = code (b.equivFun (ρ g v)) := by
    simp only [orbitCodes, Finset.mem_image, Finset.mem_univ, true_and, hA, eq_comm]
  let rep (v : V) := representative A code (b.equivFun v)
  have hrep (v : V) : rep v ∈ orbitCodes A code (b.equivFun v) := Finset.min'_mem _ _
  have hmem (v : V) : ∃ g : G, rep v = code (b.equivFun (ρ g v)) := (hcodes v _).mp (hrep v)
  refine ⟨hcodes, hmem, fun v w => ⟨?_, ?_⟩, ?_⟩
  · intro h
    obtain ⟨g, hg⟩ := hmem v
    obtain ⟨k, hk⟩ := hmem w
    have heq := b.equivFun.injective (hc (hg.symm.trans (h.trans hk)))
    refine ⟨k⁻¹ * g, ?_⟩
    simpa [map_mul, map_inv] using congrArg (fun x => ρ k⁻¹ x) heq
  · rintro ⟨g, rfl⟩
    have heq : orbitCodes A code (b.equivFun v) = orbitCodes A code (b.equivFun (ρ g v)) := by
      ext c
      rw [hcodes, hcodes]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k * g⁻¹, by simp [map_mul, map_inv]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k * g, by simp [map_mul]⟩
    change rep v = rep (ρ g v)
    unfold rep representative
    congr 1
  · intro htriv
    have hrep_eq (v : V) : rep v = code (b.equivFun v) := by
      obtain ⟨g, hg⟩ := hmem v
      simpa [htriv g] using hg
    have hinj : Function.Injective rep := by
      intro v w hvw
      apply b.equivFun.injective
      exact hc ((hrep_eq v).symm.trans (hvw.trans (hrep_eq w)))
    change Nat.card (Set.range rep) = 2 ^ n
    rw [Nat.card_range_of_injective hinj, Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_pi_const, ZMod.card]
