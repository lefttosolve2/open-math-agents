import OMAStatements.S_mo_436269

namespace OMA.X_mo_436269

open Module MulAction

private abbrev orbitPt {G X : Type*} [Group G] [MulAction G X] (x : X) :
    orbitRel.Quotient G X := Quotient.mk (orbitRel G X) x

private theorem orbit_eq {G X : Type*} [Group G] [MulAction G X] {x y : X} :
    orbitPt (G := G) y = orbitPt (G := G) x ↔ ∃ g : G, g • x = y :=
  Quotient.eq.trans mem_orbit_iff

private theorem orbit_ne_zero {G X : Type*} [Group G] [MulAction G X] [Zero X]
    (h0 : ∀ g : G, g • (0 : X) = 0) {x : X} (hx : x ≠ 0) :
    orbitPt (G := G) x ≠ orbitPt (G := G) (0 : X) := by
  intro h
  obtain ⟨g,hg⟩ := orbit_eq.mp h
  exact hx (hg.symm.trans (h0 g))

private theorem orbit_map_inj {G X : Type*} [Group G] [MulAction G X] [Zero X]
    (h0 : ∀ g : G, g • (0 : X) = 0) {x : X} (hx : x ≠ 0) :
    Function.Injective (fun b : Bool =>
      if b then orbitPt (G := G) x else orbitPt (G := G) (0 : X)) := by
  intro a b he
  have hn := orbit_ne_zero h0 hx
  cases a <;> cases b <;> simp_all [eq_comm]

private theorem orbit_card_two {G X : Type*} [Group G] [MulAction G X] [Zero X]
    [Fintype (orbitRel.Quotient G X)] (h0 : ∀ g : G, g • (0 : X) = 0)
    {x : X} (hx : x ≠ 0)
    (h : ∀ u v : X, u ≠ 0 → v ≠ 0 → ∃ g : G, g • u = v) :
    Fintype.card (orbitRel.Quotient G X) = 2 := by
  let E : Bool → orbitRel.Quotient G X := fun b => if b then orbitPt x else orbitPt (0 : X)
  have hs : Function.Surjective E := by
    intro u
    obtain ⟨y,rfl⟩ := Quotient.exists_rep u
    by_cases hy : y = 0
    · exact ⟨false, by simp [E, hy]⟩
    · exact ⟨true, by simpa [E] using orbit_eq.mpr (h y x hy hx)⟩
  simpa using (Fintype.card_of_bijective ⟨orbit_map_inj h0 hx, hs⟩).symm

private theorem orbit_trans_of_card {G X : Type*} [Group G] [MulAction G X] [Zero X]
    [Fintype (orbitRel.Quotient G X)] (h0 : ∀ g : G, g • (0 : X) = 0)
    (hc : Fintype.card (orbitRel.Quotient G X) = 2) {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : G, g • x = y := by
  let E : Bool → orbitRel.Quotient G X := fun b => if b then orbitPt x else orbitPt (0 : X)
  have hs : Function.Surjective E := ((Fintype.bijective_iff_injective_and_card E).mpr
    ⟨orbit_map_inj h0 hx, by simp [hc]⟩).2
  obtain ⟨b,hb⟩ := hs (orbitPt y)
  cases b
  · exact (orbit_ne_zero h0 hy (by simpa [E] using hb.symm)).elim
  · exact orbit_eq.mp (by simpa [E] using hb.symm)

section BaseField

variable {P V G : Type*} [Field P] [Fintype P] [AddCommGroup V] [Module P V]
  [Finite V] [Group G] [Fintype G]

private abbrev vecAction (ρ : G →* (V ≃ₗ[P] V)) : MulAction G V where
  smul g v := ρ g v
  one_smul v := by
    change ρ 1 v = v
    rw [map_one]
    rfl
  mul_smul g h v := by
    change ρ (g*h) v = ρ g (ρ h v)
    rw [map_mul]
    rfl

private abbrev dualAction (ρ : G →* (V ≃ₗ[P] V)) : MulAction G (Dual P V) where
  smul g f := f.comp (ρ g⁻¹).toLinearMap
  one_smul f := by
    ext v
    change f (ρ (1 : G)⁻¹ v) = f v
    rw [inv_one, map_one]
    rfl
  mul_smul g h f := by
    ext v
    change f (ρ (g*h)⁻¹ v) = f (ρ h⁻¹ (ρ g⁻¹ v))
    simp only [mul_inv_rev, map_mul, LinearEquiv.mul_apply]

private theorem vec_cancel (ρ : G →* (V ≃ₗ[P] V)) (g : G) (v : V) :
    ρ g⁻¹ (ρ g v) = v := by
  rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

private theorem fixed_counts (ρ : G →* (V ≃ₗ[P] V)) (g : G) :
    let : MulAction G V := vecAction ρ
    let : MulAction G (Dual P V) := dualAction ρ
    Nat.card (fixedBy V g) = Nat.card (fixedBy (Dual P V) g) := by
  classical
  let : MulAction G V := vecAction ρ
  let : MulAction G (Dual P V) := dualAction ρ
  let A : V →ₗ[P] V := (ρ g⁻¹).toLinearMap - LinearMap.id
  have eV : fixedBy V g = (A.ker : Set V) := by
    ext v
    change ρ g v = v ↔ ρ g⁻¹ v - v = 0
    rw [sub_eq_zero]
    constructor
    · intro h
      exact (congrArg (ρ g⁻¹) h).symm.trans (vec_cancel ρ g v)
    · intro h
      have h' := congrArg (ρ g) h
      have hc : ρ g (ρ g⁻¹ v) = v := by
        simpa only [inv_inv] using vec_cancel ρ g⁻¹ v
      exact h'.symm.trans hc
  have eD : fixedBy (Dual P V) g = (A.dualMap.ker : Set (Dual P V)) := by
    ext f
    change f.comp (ρ g⁻¹).toLinearMap = f ↔ A.dualMap f = 0
    simp only [LinearMap.ext_iff, LinearMap.comp_apply, LinearEquiv.coe_coe,
      A, LinearMap.dualMap, LinearMap.sub_apply, Dual.transpose_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, map_sub,
      sub_eq_zero]
  change Nat.card (fixedBy V g) = Nat.card (fixedBy (Dual P V) g)
  rw [eV, eD]
  change Nat.card A.ker = Nat.card A.dualMap.ker
  have hA := A.finrank_range_add_finrank_ker
  have hD := A.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at hD
  have he : finrank P A.ker = finrank P A.dualMap.ker := by omega
  rw [Module.natCard_eq_pow_finrank (K := P) (V := A.ker),
    Module.natCard_eq_pow_finrank (K := P) (V := A.dualMap.ker), he]

private theorem trans_base (ρ : G →* (V ≃ₗ[P] V))
    (h : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (x : V) (hx : x ≠ 0) {f k : Dual P V} (hf : f ≠ 0) (hk : k ≠ 0) :
    ∃ g : G, f.comp (ρ g⁻¹).toLinearMap = k := by
  classical
  let : MulAction G V := vecAction ρ
  let : MulAction G (Dual P V) := dualAction ρ
  let : Finite (Dual P V) := Module.finite_of_finite P
  let : ∀ g : G, Fintype (fixedBy V g) := fun _ => Fintype.ofFinite _
  let : ∀ g : G, Fintype (fixedBy (Dual P V) g) := fun _ => Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient G V) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient G (Dual P V)) := Fintype.ofFinite _
  have hV : Fintype.card (orbitRel.Quotient G V) = 2 :=
    orbit_card_two (fun g => (ρ g).map_zero) hx h
  have hS : (∑ g : G, Fintype.card (fixedBy V g)) =
      ∑ g : G, Fintype.card (fixedBy (Dual P V) g) := by
    apply Finset.sum_congr rfl
    intro g _
    simpa only [Nat.card_eq_fintype_card] using fixed_counts ρ g
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group,
    sum_card_fixedBy_eq_card_orbits_mul_card_group, hV] at hS
  have hD : Fintype.card (orbitRel.Quotient G (Dual P V)) = 2 :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos hS.symm
  exact orbit_trans_of_card (fun g => by change (0 : Dual P V).comp _ = 0; simp)
    hD hf hk

end BaseField

section Trace

variable {P K V G : Type*} [Field P] [Fintype P] [Field K] [Algebra P K]
  [FiniteDimensional P K] [Algebra.IsSeparable P K]
  [AddCommGroup V] [Module K V] [Module P V] [IsScalarTower P K V]
  [Finite V] [Group G] [Fintype G]

private noncomputable def traced (f : Dual K V) : Dual P V :=
  (Algebra.trace P K).comp (f.restrictScalars P)

private theorem traced_inj : Function.Injective (traced (P := P) (K := K) (V := V)) := by
  intro f k h
  apply LinearMap.ext
  intro x
  apply sub_eq_zero.mp
  apply (traceForm_nondegenerate P K).1
  intro a
  have he : Algebra.trace P K (a * f x) = Algebra.trace P K (a * k x) := by
    have he' := LinearMap.congr_fun h (a • x)
    change Algebra.trace P K (f (a • x)) = Algebra.trace P K (k (a • x)) at he'
    simpa only [map_smul, smul_eq_mul] using he'
  rw [Algebra.traceForm_apply, sub_mul, map_sub]
  rw [mul_comm (f x), mul_comm (k x), he, sub_self]

private theorem trans_semilinear (ρ : G →* (V ≃ₗ[P] V)) (σ : G →* (K ≃ₐ[P] K))
    (hs : ∀ g a v, ρ g (a • v) = σ g a • ρ g v)
    (h : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f k : Dual K V) (hf : f ≠ 0) (hk : k ≠ 0) :
    ∃ g, ∀ v, σ g (f (ρ g⁻¹ v)) = k v := by
  have hx : ∃ x : V, x ≠ 0 := by
    by_contra! h0
    exact hf (LinearMap.ext fun x => by simp [h0 x])
  obtain ⟨x,hx⟩ := hx
  have hzero : traced (P := P) (0 : Dual K V) = 0 := by ext; simp [traced]
  have hf' : traced (P := P) f ≠ 0 := fun he => hf (traced_inj (he.trans hzero.symm))
  have hk' : traced (P := P) k ≠ 0 := fun he => hk (traced_inj (he.trans hzero.symm))
  obtain ⟨g,hg⟩ := trans_base ρ h x hx hf' hk'
  let F : Dual K V :=
    { toFun := fun v => σ g (f (ρ g⁻¹ v))
      map_add' := by intro u v; simp
      map_smul' := by
        intro a v
        simp only [hs, map_smul, RingHom.id_apply, smul_eq_mul, map_mul]
        rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl }
  have ht : traced (P := P) F = traced (P := P) k := calc
    traced (P := P) F = (traced (P := P) f).comp (ρ g⁻¹).toLinearMap := by
      ext v
      exact Algebra.trace_eq_of_algEquiv (σ g) _
    _ = _ := hg
  have hF : F = k := traced_inj ht
  exact ⟨g, fun v => LinearMap.congr_fun hF v⟩

end Trace

end OMA.X_mo_436269

open OMA.X_mo_436269 in
theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hs h f k hf hk
  exact trans_semilinear ρ σ hs h f k hf hk
