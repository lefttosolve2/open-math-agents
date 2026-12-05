import OMAStatements.S_mo_264320
import Mathlib

namespace OMAaux

open scoped Pointwise

lemma coeff_prod_one_add {σ ι : Type*} [DecidableEq ι] (T : Finset ι)
    (a : ι → σ →₀ ℕ) (m : σ →₀ ℕ) [DecidablePred fun S : Finset ι => ∑ O ∈ S, a O = m] :
    MvPolynomial.coeff m (∏ O ∈ T, (1 + MvPolynomial.monomial (a O) (1 : ℕ))) =
      (T.powerset.filter (fun S => ∑ O ∈ S, a O = m)).card := by
  classical
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  by_cases h : ∑ O ∈ S, a O = m <;> simp [h]

lemma sum_single_one_apply {σ : Type*} [DecidableEq σ] (s : Finset σ) (v : σ) :
    (∑ w ∈ s, Finsupp.single w (1 : ℕ)) v = if v ∈ s then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

lemma card_orbit_sets {G α M : Type*} [Group G] [MulAction G α] [Fintype α] [DecidableEq α]
    [AddCommMonoid M] [DecidableEq M]
    (g : G) (π : α → Finset α)
    (hπ : ∀ e x, x ∈ π e ↔ x ∈ MulAction.orbit (Subgroup.zpowers g) e)
    (f : α → M) (m : M) :
    (((Finset.univ.image π).powerset).filter (fun S => ∑ O ∈ S, ∑ e ∈ O, f e = m)).card =
    ((Finset.univ : Finset (Finset α)).filter (fun D => g • D = D ∧ ∑ e ∈ D, f e = m)).card := by
  have h1 : ∀ e, e ∈ π e := fun e => (hπ e e).2 (MulAction.mem_orbit_self e)
  have h2 : ∀ e e', e' ∈ π e → π e' = π e := by
    intro e e' h
    ext x
    rw [hπ, hπ, MulAction.orbit_eq_iff.2 ((hπ e e').1 h)]
  have h3 : ∀ D : Finset α, g • D = D → ∀ e ∈ D, π e ⊆ D := by
    intro D hD e he x hx
    obtain ⟨z, rfl⟩ := (hπ e x).1 hx
    have hz : (z : G) ∈ MulAction.stabilizer G D :=
      (Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hD)) z.2
    have hz' : (z : G) • D = D := hz
    rw [← hz']
    exact Finset.smul_mem_smul_finset he
  have h4 : ∀ e x, x ∈ π e → g • x ∈ π e := by
    intro e x hx
    rw [hπ] at hx ⊢
    exact MulAction.mem_orbit_of_mem_orbit (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) hx
  have h5 : ∀ S ⊆ Finset.univ.image π, g • S.biUnion id = S.biUnion id := by
    intro S hS
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_smul_finset])
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hx
    obtain ⟨O, hO, hyO⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (hS hO)
    exact Finset.mem_biUnion.2 ⟨π e, hO, h4 e y hyO⟩
  have h6 : ∀ S ⊆ Finset.univ.image π,
      ∑ O ∈ S, ∑ e ∈ O, f e = ∑ e ∈ S.biUnion id, f e := by
    intro S hS
    rw [Finset.sum_biUnion]
    · rfl
    · intro O1 hO1 O2 hO2 hne
      obtain ⟨e1, -, rfl⟩ := Finset.mem_image.1 (hS hO1)
      obtain ⟨e2, -, rfl⟩ := Finset.mem_image.1 (hS hO2)
      change Disjoint (π e1) (π e2)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((h2 e1 x hx1).symm.trans (h2 e2 x hx2))
  have h7 : ∀ S ⊆ Finset.univ.image π, (S.biUnion id).image π = S := by
    intro S hS
    ext O
    constructor
    · intro hO
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hO
      obtain ⟨O', hO', hxO'⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (hS hO')
      rw [h2 e x hxO']
      exact hO'
    · intro hO
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (hS hO)
      exact Finset.mem_image.2 ⟨e, Finset.mem_biUnion.2 ⟨π e, hO, h1 e⟩, rfl⟩
  have h8 : ∀ D : Finset α, g • D = D → (D.image π).biUnion id = D := by
    intro D hD
    ext x
    constructor
    · intro hx
      obtain ⟨O, hO, hxO⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hO
      exact h3 D hD e he hxO
    · intro hx
      exact Finset.mem_biUnion.2 ⟨π x, Finset.mem_image_of_mem π hx, h1 x⟩
  have hsub : ∀ D : Finset α, D.image π ⊆ Finset.univ.image π :=
    fun D => Finset.image_subset_image (Finset.subset_univ D)
  refine Finset.card_bij' (fun S _ => S.biUnion id) (fun D _ => D.image π) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h5 S hS.1, by rw [← h6 S hS.1]; exact hS.2⟩
  · intro D hD
    rw [Finset.mem_filter] at hD
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub D, ?_⟩
    rw [h6 _ (hsub D), h8 D hD.2.1]
    exact hD.2.2
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact h7 S hS.1
  · intro D hD
    rw [Finset.mem_filter] at hD
    exact h8 D hD.2.1

section
open scoped Classical Pointwise
open OMA.S_mo_264320

lemma diagram_iff {n : ℕ} (D : Finset (Chord n)) :
    (∑ e ∈ D, ends e = allOnce n) ↔ D ∈ diagrams n := by
  have key : ∀ v, (∑ e ∈ D, ends e) v = (D.filter (fun e => v ∈ e.val)).card := by
    intro v
    rw [Finsupp.finsetSum_apply, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold ends
    rw [sum_single_one_apply]
  have hall : ∀ v, allOnce n v = 1 := by
    intro v
    unfold allOnce
    rw [sum_single_one_apply]
    simp
  rw [DFunLike.ext_iff]
  change _ ↔ ∀ v, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val
  refine forall_congr' fun v => ?_
  rw [key, hall, Finset.card_eq_one]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_, ?_⟩
    · have h : e ∈ D.filter (fun e => v ∈ e.val) := by
        rw [he]
        exact Finset.mem_singleton_self e
      exact Finset.mem_filter.1 h
    · intro e' he'
      have h : e' ∈ D.filter (fun e => v ∈ e.val) := Finset.mem_filter.2 he'
      rw [he] at h
      exact Finset.mem_singleton.1 h
  · rintro ⟨e, he, huniq⟩
    refine ⟨e, ?_⟩
    ext e'
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => huniq e' h, fun h => h ▸ he⟩

noncomputable def fixedEquiv {n : ℕ} (g : G n) :
    MulAction.fixedBy (Diagram n) g ≃
      {D : Finset (Chord n) // g • D = D ∧ D ∈ diagrams n} where
  toFun x := ⟨x.1.1, congrArg Subtype.val x.2, x.1.2⟩
  invFun y := ⟨⟨y.1, y.2.2⟩, Subtype.ext y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma fixedCoefficient_eq {n : ℕ} (g : G n) [Fintype (MulAction.fixedBy (Diagram n) g)] :
    fixedCoefficient g = Fintype.card (MulAction.fixedBy (Diagram n) g) := by
  unfold fixedCoefficient edgeOrbits
  rw [coeff_prod_one_add,
    card_orbit_sets g (edgeOrbit g) (fun e x => Set.Finite.mem_toFinset _) ends (allOnce n)]
  simp_rw [diagram_iff]
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr (fixedEquiv g)).symm

lemma main_aux : ∀ n : ℕ, Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) =
    (∑ g : G n, fixedCoefficient g) / (2 * size n) := by
  intro n
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G n) (Diagram n)
  have hsum : ∑ g : G n, fixedCoefficient g =
      Fintype.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) * Fintype.card (G n) := by
    rw [← hB]
    exact Finset.sum_congr rfl fun g _ => fixedCoefficient_eq g
  rw [hsum, DihedralGroup.card, Nat.mul_div_cancel _ (by unfold size; positivity),
    Nat.card_eq_fintype_card]

end

end OMAaux

theorem OMA.solution : type_of% @OMA.S_mo_264320.main := by
  exact OMAaux.main_aux
