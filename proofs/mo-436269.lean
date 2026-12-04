import OMAStatements.S_mo_436269
import Mathlib

-- Credit: @Oceanswave
/-! Direct proof of `mo-436269`: composing with `Algebra.trace P K` defines a bijection
`Φ : Dual K V ≃ Dual P V` (by nondegeneracy of the trace form on the separable extension `K/P`
and equality of cardinalities). For each `g : G`, `Φ` identifies the `g`-fixed covectors in
`Dual K V` with `ker ((ρ g⁻¹ - id).dualMap)`, which has the same `P`-dimension—hence the same
cardinality—as `ker (ρ g⁻¹ - id) = fixedBy V g`. By Burnside's lemma, `G` has the same number of
orbits on `Dual K V` as on `V` (at most `2`), forcing transitivity on `Dual K V \ {0}`. -/

open Module

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi htrans f h hf hh
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Finite (Dual K V) :=
    Finite.of_injective (fun l : Dual K V => (l : V → K)) DFunLike.coe_injective
  let : Fintype (Dual K V) := Fintype.ofFinite (Dual K V)
  let : Finite (Dual P V) :=
    Finite.of_injective (fun l : Dual P V => (l : V → P)) DFunLike.coe_injective
  let : Fintype (Dual P V) := Fintype.ofFinite (Dual P V)
  let Φ : Dual K V → Dual P V := fun l => (Algebra.trace P K).comp (l.restrictScalars P)
  have hΦ_inj : Function.Injective Φ := by
    intro l₁ l₂ hl
    ext v
    rw [← sub_eq_zero]
    refine (traceForm_nondegenerate P K).1 (l₁ v - l₂ v) fun a => ?_
    rw [Algebra.traceForm_apply]
    have hv := LinearMap.congr_fun hl (a • v)
    simp only [Φ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul,
      smul_eq_mul] at hv
    rw [sub_mul, map_sub, mul_comm (l₁ v) a, mul_comm (l₂ v) a, hv, sub_self]
  have hcard_dual : Fintype.card (Dual K V) = Fintype.card (Dual P V) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := Dual K V), Subspace.dual_finrank_eq,
      ← Module.card_eq_pow_finrank (K := K) (V := V),
      Module.card_eq_pow_finrank (K := P) (V := Dual P V), Subspace.dual_finrank_eq,
      ← Module.card_eq_pow_finrank (K := P) (V := V)]
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_dual⟩
  let eΦ : Dual K V ≃ Dual P V := Equiv.ofBijective Φ hΦ_bij
  let : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g₁ g₂ v => by change ρ (g₁ * g₂) v = ρ g₁ (ρ g₂ v); rw [map_mul]; rfl }
  let dualAct : G → Dual K V → Dual K V := fun g l =>
    { toFun := fun v => σ g (l (ρ g⁻¹ v))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun a v => by
        simp only [hsemi, map_smul, smul_eq_mul, map_mul, RingHom.id_apply]
        have hσ : σ g (σ g⁻¹ a) = a := by
          calc σ g (σ g⁻¹ a) = (σ g * σ g⁻¹) a := rfl
            _ = σ (g * g⁻¹) a := by rw [← map_mul]
            _ = σ 1 a := by rw [mul_inv_cancel]
            _ = a := by rw [map_one]; rfl
        rw [hσ] }
  let : MulAction G (Dual K V) :=
    { smul := dualAct
      one_smul := fun l => by
        ext v
        change σ 1 (l (ρ 1⁻¹ v)) = l v
        rw [inv_one, map_one, map_one]
        rfl
      mul_smul := fun g₁ g₂ l => by
        ext v
        change σ (g₁ * g₂) (l (ρ (g₁ * g₂)⁻¹ v)) = σ g₁ (σ g₂ (l (ρ g₂⁻¹ (ρ g₁⁻¹ v))))
        rw [mul_inv_rev, map_mul, map_mul]
        rfl }
  have hfix : ∀ g : G,
      Fintype.card (MulAction.fixedBy (Dual K V) g) = Fintype.card (MulAction.fixedBy V g) := by
    intro g
    let T : V →ₗ[P] V := (ρ g⁻¹).toLinearMap - LinearMap.id
    have hker_eq : Fintype.card (LinearMap.ker T.dualMap) = Fintype.card (LinearMap.ker T) := by
      have hfr : Module.finrank P (LinearMap.ker T.dualMap) = Module.finrank P (LinearMap.ker T) := by
        have h1 := LinearMap.finrank_range_add_finrank_ker T
        have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range T)
        rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range]
        omega
      rw [Module.card_eq_pow_finrank (K := P) (V := LinearMap.ker T.dualMap),
        Module.card_eq_pow_finrank (K := P) (V := LinearMap.ker T), hfr]
    have heq1 : Fintype.card (MulAction.fixedBy (Dual K V) g) =
        Fintype.card (LinearMap.ker T.dualMap) := by
      refine Fintype.card_congr (Equiv.subtypeEquiv eΦ fun l => ?_)
      change g • l = l ↔ T.dualMap (Φ l) = 0
      rw [← hΦ_inj.eq_iff, LinearMap.ext_iff, LinearMap.ext_iff]
      refine forall_congr' fun v => ?_
      change Algebra.trace P K (σ g (l (ρ g⁻¹ v))) = Algebra.trace P K (l v) ↔
        Algebra.trace P K (l (ρ g⁻¹ v - v)) = 0
      rw [Algebra.trace_eq_of_algEquiv (σ g), map_sub, map_sub, sub_eq_zero]
    have heq2 : Fintype.card (MulAction.fixedBy V g) = Fintype.card (LinearMap.ker T) := by
      refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl V) fun v => ?_)
      change ρ g v = v ↔ ρ g⁻¹ v - v = 0
      rw [sub_eq_zero]
      constructor
      · intro hv
        calc ρ g⁻¹ v = ρ g⁻¹ (ρ g v) := by rw [hv]
          _ = (ρ g⁻¹ * ρ g) v := rfl
          _ = ρ (g⁻¹ * g) v := by rw [← map_mul]
          _ = ρ 1 v := by rw [inv_mul_cancel]
          _ = v := by rw [map_one]; rfl
      · intro hv
        calc ρ g v = ρ g (ρ g⁻¹ v) := by rw [hv]
          _ = (ρ g * ρ g⁻¹) v := rfl
          _ = ρ (g * g⁻¹) v := by rw [← map_mul]
          _ = ρ 1 v := by rw [mul_inv_cancel]
          _ = v := by rw [map_one]; rfl
    exact heq1.trans (hker_eq.trans heq2.symm)
  have hburn_dual := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Dual K V)
  have hburn_V := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G V
  have hsum_eq : (∑ g : G, Fintype.card (MulAction.fixedBy (Dual K V) g)) =
      ∑ g : G, Fintype.card (MulAction.fixedBy V g) :=
    Finset.sum_congr rfl fun g _ => hfix g
  have horb_eq : Fintype.card (MulAction.orbitRel.Quotient G (Dual K V)) =
      Fintype.card (MulAction.orbitRel.Quotient G V) := by
    have hmul : Fintype.card (MulAction.orbitRel.Quotient G (Dual K V)) * Fintype.card G =
        Fintype.card (MulAction.orbitRel.Quotient G V) * Fintype.card G := by
      rw [← hburn_dual, hsum_eq, hburn_V]
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul
  have hv₀_ex : ∃ v₀ : V, f v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf (LinearMap.ext fun v => hall v)
  obtain ⟨v₀, hfv₀⟩ := hv₀_ex
  have hv₀ : v₀ ≠ 0 := fun h0 => hfv₀ (by rw [h0, map_zero])
  let mkV : V → MulAction.orbitRel.Quotient G V := Quotient.mk (MulAction.orbitRel G V)
  have hsub_V : (Finset.univ : Finset (MulAction.orbitRel.Quotient G V)) ⊆ {mkV 0, mkV v₀} := by
    intro q _
    refine Quotient.inductionOn q fun v => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hv : v = 0
    · left; dsimp only [mkV]; rw [hv]
    · right
      dsimp only [mkV]
      rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact htrans v₀ v hv₀ hv
  have horb_V_le : Fintype.card (MulAction.orbitRel.Quotient G V) ≤ 2 := by
    calc Fintype.card (MulAction.orbitRel.Quotient G V)
        = (Finset.univ : Finset (MulAction.orbitRel.Quotient G V)).card := rfl
      _ ≤ ({mkV 0, mkV v₀} : Finset _).card := Finset.card_le_card hsub_V
      _ ≤ 2 := Finset.card_le_two
  by_contra hno
  let mkD : Dual K V → MulAction.orbitRel.Quotient G (Dual K V) :=
    Quotient.mk (MulAction.orbitRel G (Dual K V))
  have h0_smul : ∀ g : G, g • (0 : Dual K V) = 0 := fun g => by
    ext v
    change σ g ((0 : Dual K V) (ρ g⁻¹ v)) = 0
    simp only [LinearMap.zero_apply, map_zero]
  have h0f : mkD 0 ≠ mkD f := by
    intro heq
    dsimp only [mkD] at heq
    rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at heq
    obtain ⟨g, hg⟩ := heq
    have hinv : g⁻¹ • (g • f) = g⁻¹ • (0 : Dual K V) := congr_arg (g⁻¹ • ·) hg
    rw [← mul_smul, inv_mul_cancel, one_smul, h0_smul] at hinv
    exact hf hinv
  have h0h : mkD 0 ≠ mkD h := by
    intro heq
    dsimp only [mkD] at heq
    rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at heq
    obtain ⟨g, hg⟩ := heq
    have hinv : g⁻¹ • (g • h) = g⁻¹ • (0 : Dual K V) := congr_arg (g⁻¹ • ·) hg
    rw [← mul_smul, inv_mul_cancel, one_smul, h0_smul] at hinv
    exact hh hinv
  have hfh : mkD h ≠ mkD f := by
    intro heq
    dsimp only [mkD] at heq
    rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at heq
    obtain ⟨g, hg⟩ := heq
    exact hno ⟨g, fun v => LinearMap.congr_fun hg v⟩
  have hcard3 : ({mkD 0, mkD h, mkD f} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h0h, h0f]),
      Finset.card_insert_of_notMem (by simp [hfh]), Finset.card_singleton]
  have h3_le : 3 ≤ Fintype.card (MulAction.orbitRel.Quotient G (Dual K V)) := by
    rw [← hcard3]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega
