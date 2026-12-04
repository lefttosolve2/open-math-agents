import OMAStatements.S_mo_327841

-- Problem: mo-327841, the sum of conjugates of the subgroup averaging idempotent acts on an
-- irreducible complex representation by the scalar index * dim (invariants of H) / dim V.
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: the element is a sum over cosets of conjugates of the averaging projection P of H; the
-- sum commutes with the group action (conjugation permutes cosets), so by Schur it is a scalar,
-- and the scalar is found by taking traces.

namespace OMAAux327841

open scoped MonoidAlgebra

section

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (H : Subgroup G) [Fintype H]

/-- The averaging operator of the subgroup `H`. -/
noncomputable def P : Module.End ℂ V := (Fintype.card H : ℂ)⁻¹ • ∑ h : H, ρ (h : G)

/-- The conjugate of the averaging operator by `x`. -/
noncomputable def F (x : G) : Module.End ℂ V := ρ x * P ρ H * ρ x⁻¹

lemma rho_mul_P (h : H) : ρ (h : G) * P ρ H = P ρ H := by
  unfold P
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun x => rfl)

lemma P_mul_rho (h : H) : P ρ H * ρ (h : G) = P ρ H := by
  unfold P
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => rfl)

lemma P_isProj :
    LinearMap.IsProj (Representation.invariants (ρ.comp H.subtype)) (P ρ H) := by
  refine ⟨fun v => (Representation.mem_invariants _ _).mpr fun h => ?_, fun v hv => ?_⟩
  · exact congrArg (fun f : Module.End ℂ V => f v) (rho_mul_P ρ H h)
  · have hv' : ∀ h : H, ρ (h : G) v = v := fun h => hv h
    unfold P
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    simp only [hv', Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast Fintype.card_ne_zero

lemma trace_P [FiniteDimensional ℂ V] :
    LinearMap.trace ℂ V (P ρ H) =
      (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) :=
  (P_isProj ρ H).trace

lemma trace_F (x : G) : LinearMap.trace ℂ V (F ρ H x) = LinearMap.trace ℂ V (P ρ H) := by
  unfold F
  rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

lemma F_mul_right (x : G) (h : H) : F ρ H (x * h) = F ρ H x := by
  have h1 := rho_mul_P ρ H h
  have h2 := P_mul_rho ρ H h⁻¹
  unfold F
  rw [map_mul, mul_inv_rev, map_mul]
  rw [show ρ x * ρ (h : G) * P ρ H * (ρ (h : G)⁻¹ * ρ x⁻¹) =
      ρ x * ((ρ (h : G) * P ρ H) * ρ ((h⁻¹ : H) : G)) * ρ x⁻¹ by
    simp only [mul_assoc, Subgroup.coe_inv], h1, h2]

lemma F_rep (r : G ⧸ H → G) (hr : ∀ q, (r q : G ⧸ H) = q) (x : G) :
    F ρ H x = F ρ H (r (x : G ⧸ H)) := by
  have hmem : (r (x : G ⧸ H))⁻¹ * x ∈ H := QuotientGroup.eq.mp (hr _)
  have h := F_mul_right ρ H (r (x : G ⧸ H)) ⟨_, hmem⟩
  exact (congrArg (F ρ H) (mul_inv_cancel_left (r (x : G ⧸ H)) x).symm).trans h

lemma F_conj (g x : G) : ρ g * F ρ H x * ρ g⁻¹ = F ρ H (g * x) := by
  unfold F
  rw [map_mul, mul_inv_rev, map_mul]
  simp only [mul_assoc]

lemma T_conj [Fintype (G ⧸ H)] (r : G ⧸ H → G) (hr : ∀ q, (r q : G ⧸ H) = q) (g : G) :
    ρ g * (∑ q : G ⧸ H, F ρ H (r q)) * ρ g⁻¹ = ∑ q : G ⧸ H, F ρ H (r q) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [F_conj]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun q => ?_)
  rw [F_rep ρ H r hr (g * r q)]
  have hq : ((g * r q : G) : G ⧸ H) = (MulAction.toPerm g) q :=
    calc ((g * r q : G) : G ⧸ H) = g • ((r q : G) : G ⧸ H) := rfl
      _ = g • q := by rw [hr q]
  rw [hq]

lemma T_comm [Fintype (G ⧸ H)] (r : G ⧸ H → G) (hr : ∀ q, (r q : G ⧸ H) = q) (g : G) :
    (∑ q : G ⧸ H, F ρ H (r q)) * ρ g = ρ g * (∑ q : G ⧸ H, F ρ H (r q)) := by
  have h := T_conj ρ H r hr g
  calc (∑ q : G ⧸ H, F ρ H (r q)) * ρ g
      = (ρ g * (∑ q : G ⧸ H, F ρ H (r q)) * ρ g⁻¹) * ρ g := by rw [h]
    _ = ρ g * (∑ q : G ⧸ H, F ρ H (r q)) * (ρ g⁻¹ * ρ g) := by simp only [mul_assoc]
    _ = ρ g * (∑ q : G ⧸ H, F ρ H (r q)) := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]

lemma asAlg_eq [Finite G] [Fintype (G ⧸ H)] (r : G ⧸ H → G) :
    ρ.asAlgebraHom (OMA.S_mo_327841.cosetAverage H r) = ∑ q : G ⧸ H, F ρ H (r q) := by
  have hc : (Nat.card H : ℂ) = (Fintype.card H : ℂ) := by rw [Nat.card_eq_fintype_card]
  obtain rfl : ‹Fintype H› = Fintype.ofFinite H := Subsingleton.elim _ _
  obtain rfl : ‹Fintype (G ⧸ H)› = Fintype.ofFinite (G ⧸ H) := Subsingleton.elim _ _
  simp only [OMA.S_mo_327841.cosetAverage, map_smul, map_sum,
    Representation.asAlgebraHom_single_one]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold F P
  rw [hc, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, map_mul]

end

lemma scalar_of_comm {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (T : Module.End ℂ V) (hT : ∀ g, T * ρ g = ρ g * T) : ∃ μ : ℂ, T = μ • 1 := by
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := T, isIntertwining' := fun g => hT g }
  obtain ⟨μ, hμ⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 f
  refine ⟨μ, ?_⟩
  have h2 : (algebraMap ℂ (Representation.IntertwiningMap ρ ρ) μ).toLinearMap =
      μ • (1 : Module.End ℂ V) := rfl
  rw [← h2, hμ]

end OMAAux327841

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  have : Fintype H := Fintype.ofFinite H
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  by_cases hV : (Module.finrank ℂ V : ℂ) = 0
  · have hV' : Module.finrank ℂ V = 0 := by exact_mod_cast hV
    have hz : ∀ v : V, v = 0 := finrank_zero_iff_forall_zero.mp hV'
    exact LinearMap.ext fun v => (hz _).trans (hz _).symm
  · rw [OMAAux327841.asAlg_eq ρ H r]
    obtain ⟨μ, hμ⟩ := OMAAux327841.scalar_of_comm ρ _ (OMAAux327841.T_comm ρ H r hr)
    have htr := congrArg (LinearMap.trace ℂ V) hμ
    rw [map_sum, map_smul, LinearMap.trace_one] at htr
    simp only [OMAAux327841.trace_F, OMAAux327841.trace_P, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, nsmul_eq_mul] at htr
    rw [hμ]
    congr 1
    rw [eq_div_iff hV, ← htr, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
