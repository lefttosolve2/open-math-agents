import OMAStatements.S_mo_436269

open Module MulAction

private noncomputable def zeroTag {G X : Type} [Group G] [MulAction G X] [Zero X]
    (hz : ∀ g : G, g • (0 : X) = 0) : orbitRel.Quotient G X → Bool := by
  classical
  refine Quotient.lift (fun x : X => decide (x ≠ 0)) ?_
  intro a b hab
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp hab)
  have he : g • b = 0 ↔ b = 0 := by
    constructor
    · intro h
      calc
        b = g⁻¹ • (g • b) := (inv_smul_smul _ _).symm
        _ = 0 := by rw [h, hz]
    · rintro rfl
      exact hz g
  simp [he]

private theorem tagSurj {G X : Type} [Group G] [MulAction G X] [Zero X]
    (hz : ∀ g : G, g • (0 : X) = 0) {u : X} (hu : u ≠ 0) :
    Function.Surjective (zeroTag hz) := by
  classical
  intro b
  cases b
  · exact ⟨Quotient.mk'' 0, by simp [zeroTag]⟩
  · exact ⟨Quotient.mk'' u, by simp [zeroTag, hu]⟩

private theorem tagInj {G X : Type} [Group G] [MulAction G X] [Zero X]
    (hz : ∀ g : G, g • (0 : X) = 0)
    (ht : ∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ g : G, g • x = y) :
    Function.Injective (zeroTag hz) := by
  classical
  intro A B h
  induction A using Quotient.inductionOn' with | h a =>
  induction B using Quotient.inductionOn' with | h b =>
  have hom : a = 0 ↔ b = 0 := by
    change decide (a ≠ 0) = decide (b ≠ 0) at h
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all
  by_cases ha : a = 0
  · rw [ha, hom.mp ha]
  · have hb := fun hb => ha (hom.mpr hb)
    exact Quotient.eq''.mpr (orbitRel_apply.mpr (mem_orbit_iff.mpr (ht b a hb ha)))

private theorem linearTransitive {P V G : Type} [Field P] [Fintype P]
    [AddCommGroup V] [Module P V] [Finite V] [Group G] [Fintype G]
    (ρ : G →* (V ≃ₗ[P] V))
    (ht : ∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v)
    (f h : Dual P V) (hf : f ≠ 0) (hh : h ≠ 0) :
    ∃ g, ∀ v, f (ρ g⁻¹ v) = h v := by
  classical
  let : MulAction G V :=
    { smul := fun g v => ρ g v
      one_smul := fun v => by change ρ 1 v = v; rw [map_one]; rfl
      mul_smul := fun g j v => by change ρ (g * j) v = ρ g (ρ j v); rw [map_mul]; rfl }
  let : MulAction G (Dual P V) :=
    { smul := fun g φ => (ρ g⁻¹ : V →ₗ[P] V).dualMap φ
      one_smul := fun φ => by
        ext v
        change φ (ρ ((1 : G)⁻¹) v) = φ v
        simp
      mul_smul := fun g j φ => by
        ext v
        change φ (ρ ((g * j)⁻¹) v) = φ (ρ j⁻¹ (ρ g⁻¹ v))
        simp [mul_inv_rev, LinearEquiv.mul_apply] }
  let : Finite (Dual P V) := Finite.of_injective
    (fun φ : Dual P V => (φ : V → P)) DFunLike.coe_injective
  let : Fintype V := Fintype.ofFinite V
  let : Fintype (Dual P V) := Fintype.ofFinite _
  have : FiniteDimensional P V := ⟨⟨Finset.univ, by simp⟩⟩
  let : ∀ g : G, Fintype (fixedBy V g) := fun _ => Fintype.ofFinite _
  let : ∀ g : G, Fintype (fixedBy (Dual P V) g) := fun _ => Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient G V) := Fintype.ofFinite _
  let : Fintype (orbitRel.Quotient G (Dual P V)) := Fintype.ofFinite _
  have huv : ∃ v : V, v ≠ 0 := by
    by_contra! hzero
    apply hf
    ext v
    simp [hzero v]
  obtain ⟨v, hv⟩ := huv
  have vz (g : G) : g • (0 : V) = 0 := (ρ g).map_zero
  have dz (g : G) : g • (0 : Dual P V) = 0 := LinearMap.map_zero _
  have hfixed (g : G) : Fintype.card (fixedBy V g) = Fintype.card (fixedBy (Dual P V) g) := by
    let t : V →ₗ[P] V := (ρ g⁻¹ : V →ₗ[P] V) - LinearMap.id
    have hvk : ∀ x : V, x ∈ fixedBy V g ↔ x ∈ LinearMap.ker t := by
      intro x
      rw [← fixedBy_inv, mem_fixedBy, LinearMap.mem_ker]
      change (ρ g⁻¹ x = x) ↔ ρ g⁻¹ x - x = 0
      exact sub_eq_zero.symm
    have hdk : ∀ φ : Dual P V, φ ∈ fixedBy (Dual P V) g ↔ φ ∈ LinearMap.ker t.dualMap := by
      intro φ
      rw [mem_fixedBy, LinearMap.mem_ker]
      change (ρ g⁻¹ : V →ₗ[P] V).dualMap φ = φ ↔ t.dualMap φ = 0
      simp only [LinearMap.ext_iff, LinearMap.dualMap_apply, t, LinearMap.sub_apply,
        LinearMap.id_apply, map_sub, LinearMap.zero_apply, sub_eq_zero]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hvk),
      Fintype.card_congr (Equiv.subtypeEquivRight hdk),
      Module.card_eq_pow_finrank (K := P) (V := t.ker),
      Module.card_eq_pow_finrank (K := P) (V := t.dualMap.ker)]
    congr 1
    have hs := t.finrank_range_add_finrank_ker
    have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq t.range
    rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range]
    omega
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset G) = Finset.univ)
    (fun g _ => hfixed g)
  rw [sum_card_fixedBy_eq_card_orbits_mul_card_group,
    sum_card_fixedBy_eq_card_orbits_mul_card_group] at hsum
  have hcard : Fintype.card (orbitRel.Quotient G V) =
      Fintype.card (orbitRel.Quotient G (Dual P V)) :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos hsum
  have hcd : Fintype.card (orbitRel.Quotient G (Dual P V)) = Fintype.card Bool :=
    hcard.symm.trans (Fintype.card_congr (Equiv.ofBijective _ ⟨tagInj vz ht, tagSurj vz hv⟩))
  have hi : Function.Injective (zeroTag dz) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨tagSurj dz hf, hcd⟩).1
  have hq : (Quotient.mk'' h : orbitRel.Quotient G (Dual P V)) = Quotient.mk'' f :=
    hi (by simp [zeroTag, hh, hf])
  obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.eq''.mp hq))
  exact ⟨g, fun v => DFunLike.congr_fun hg v⟩

theorem OMA.solution : type_of% @OMA.S_mo_436269.main := by
  classical
  intro P K V G _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ σ hsemi ht f h hf hh
  let tr : Dual K V → Dual P V :=
    fun φ => (Algebra.trace P K).comp (φ.restrictScalars P)
  have htr : Function.Injective tr := by
    intro φ ψ he
    ext v
    apply sub_eq_zero.mp
    apply (traceForm_nondegenerate P K).1 (φ v - ψ v)
    intro a
    have hh := DFunLike.congr_fun he (a • v)
    change Algebra.trace P K (φ (a • v)) = Algebra.trace P K (ψ (a • v)) at hh
    simp only [map_smul, smul_eq_mul] at hh
    rw [Algebra.traceForm_apply, sub_mul, map_sub, mul_comm (φ v) a, mul_comm (ψ v) a, hh, sub_self]
  have hzero : tr 0 = 0 := by ext v; simp [tr]
  obtain ⟨g, hg⟩ := linearTransitive ρ ht (tr f) (tr h)
    (fun e => hf (htr (e.trans hzero.symm))) (fun e => hh (htr (e.trans hzero.symm)))
  let φ : Dual K V :=
    { toFun := fun v => σ g (f (ρ g⁻¹ v))
      map_add' := by intro u v; simp
      map_smul' := by
        intro a v
        rw [hsemi]
        simp [smul_eq_mul, map_mul] }
  have he : tr φ = tr h := by
    ext v
    exact (Algebra.trace_eq_of_algEquiv (σ g) _).trans (hg v)
  exact ⟨g, fun v => DFunLike.congr_fun (htr he) v⟩
