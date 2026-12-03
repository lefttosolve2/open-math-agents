import OMAStatements.S_mo_264320

namespace OMA.X_mo_264320
open scoped Pointwise

section abstract
variable {G C : Type} [Group G] [MulAction G C] [Fintype C] [DecidableEq C]

noncomputable def orb (g : G) (e : C) : Finset C :=
  (MulAction.orbit (Subgroup.zpowers g) e).toFinite.toFinset

theorem mem_orb (g : G) (e f : C) : f ∈ orb g e ↔ f ∈ MulAction.orbit (Subgroup.zpowers g) e := by
  simp [orb]

theorem self_mem_orb (g : G) (e : C) : e ∈ orb g e :=
  (mem_orb g e e).mpr (MulAction.mem_orbit_self e)

theorem orb_eq (g : G) (e f : C) (h : f ∈ orb g e) : orb g f = orb g e := by
  have h' := (mem_orb g e f).mp h
  have := MulAction.orbit_eq_iff.mpr h'
  ext x; rw [mem_orb, mem_orb, this]

theorem gpow_mem_orb (g : G) (e : C) (k : ℤ) : (g ^ k) • e ∈ orb g e := by
  rw [mem_orb]
  exact ⟨⟨g ^ k, Subgroup.zpow_mem_zpowers g k⟩, rfl⟩

theorem inv_closed (g : G) (D : Finset C) (h : g • D = D) : ∀ k : ℤ, g ^ k • D = D := by
  have hinv : g⁻¹ • D = D := by
    conv_lhs => rw [← h]
    rw [smul_smul, inv_mul_cancel, one_smul]
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_smul, h, ih]
  | pred k ih => rw [zpow_sub_one, mul_smul, hinv, ih]

theorem fixed_iff (g : G) (D : Finset C) : g • D = D ↔ ∀ e ∈ D, orb g e ⊆ D := by
  constructor
  · intro h e he f hf
    obtain ⟨⟨x, hx⟩, rfl⟩ := (mem_orb g e f).mp hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have := inv_closed g D h k
    rw [← this]
    exact Finset.smul_mem_smul_finset he
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_smul_finset.mp hx
      apply h e he
      have := gpow_mem_orb g e 1
      rwa [zpow_one] at this
    · rw [Finset.card_smul_finset]

noncomputable def orbs (g : G) : Finset (Finset C) := Finset.univ.image (orb g)

theorem orbs_disj (g : G) : ((orbs g : Finset (Finset C)) : Set (Finset C)).PairwiseDisjoint id := by
  intro O hO O' hO' hne
  simp only [orbs, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hO hO'
  obtain ⟨e, rfl⟩ := hO
  obtain ⟨e', rfl⟩ := hO'
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro x hx hx'
  exact hne ((orb_eq g e x hx).symm.trans (orb_eq g e' x hx'))

open Classical in
theorem coeff_count {V : Type} (g : G) (w : C → (V →₀ ℕ)) (m : V →₀ ℕ) :
    MvPolynomial.coeff m (∏ O ∈ orbs g, (1 + MvPolynomial.monomial (∑ e ∈ O, w e) (1 : ℕ))) =
      (Finset.univ.filter (fun D : Finset C => g • D = D ∧ ∑ e ∈ D, w e = m)).card := by
  classical
  rw [Finset.prod_one_add]
  simp_rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  apply Finset.card_nbij' (fun t => t.biUnion id) (fun D => (orbs g).filter (· ⊆ D))
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [fixed_iff]
      intro e he f hf
      obtain ⟨O, hO, heO⟩ := Finset.mem_biUnion.mp he
      have hOS := ht.1 hO
      obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp hOS
      rw [orb_eq g e0 e heO] at hf
      exact Finset.mem_biUnion.mpr ⟨_, hO, hf⟩
    · rw [Finset.sum_biUnion ((orbs_disj g).subset ht.1)]
      exact ht.2
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    have hU : ((orbs g).filter (· ⊆ D)).biUnion id = D := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, id]
      constructor
      · rintro ⟨O, ⟨_, hOD⟩, hx⟩; exact hOD hx
      · intro hx
        exact ⟨orb g x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
          (fixed_iff g D).mp hD.1 x hx⟩, self_mem_orb g x⟩
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hs := Finset.sum_biUnion (f := w) ((orbs_disj g).subset (Finset.filter_subset (· ⊆ D) _))
    rw [hU] at hs
    simp only [id_eq] at hs
    rw [← hs]; exact hD.2
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at ht
    ext O
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hO, hOsub⟩
      obtain ⟨e0, _, rfl⟩ := Finset.mem_image.mp hO
      obtain ⟨O', hO', he0⟩ := Finset.mem_biUnion.mp (hOsub (self_mem_orb g e0))
      obtain ⟨e1, _, rfl⟩ := Finset.mem_image.mp (ht.1 hO')
      rw [orb_eq g e1 e0 he0]; exact hO'
    · intro hO
      exact ⟨ht.1 hO, fun x hx => Finset.mem_biUnion.mpr ⟨O, hO, hx⟩⟩
  · intro D hD
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hD
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro ⟨O, ⟨_, hOD⟩, hx⟩; exact hOD hx
    · intro hx
      exact ⟨orb g x, ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        (fixed_iff g D).mp hD.1 x hx⟩, self_mem_orb g x⟩

end abstract

section concrete
open scoped Classical
open OMA.S_mo_264320

theorem diag_iff (n : ℕ) (D : Finset (Chord n)) : D ∈ diagrams n ↔ ∑ e ∈ D, ends e = allOnce n := by
  show (∀ v, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val) ↔ _
  have hv : ∀ v, (∑ e ∈ D, ends e) v = (D.filter (fun e => v ∈ e.val)).card := by
    intro v
    simp only [ends, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.sum_ite_eq']
  have ha : ∀ v, allOnce n v = 1 := by
    intro v
    simp only [allOnce, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']; simp
  constructor
  · intro h; ext v; rw [hv, ha]
    obtain ⟨e, he, huniq⟩ := h v
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hf; exact huniq f hf
    · rintro rfl; exact he
  · intro h v
    have := hv v
    rw [h, ha] at this
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp this.symm
    have hmem : e ∈ D.filter (fun e => v ∈ e.val) := by rw [he]; exact Finset.mem_singleton_self e
    refine ⟨e, Finset.mem_filter.mp hmem, ?_⟩
    intro f hf
    have : f ∈ D.filter (fun e => v ∈ e.val) := Finset.mem_filter.mpr hf
    rw [he] at this
    exact Finset.mem_singleton.mp this

theorem fixed_card (n : ℕ) (g : G n) :
    Fintype.card (MulAction.fixedBy (Diagram n) g) =
      (Finset.univ.filter (fun D : Finset (Chord n) => g • D = D ∧ ∑ e ∈ D, ends e = allOnce n)).card := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact {
    toFun := fun x => ⟨x.1.1, by
      have h1 : g • x.1 = x.1 := x.2
      have h2 := congrArg Subtype.val h1
      exact ⟨h2, (diag_iff n _).mp x.1.2⟩⟩
    invFun := fun y => ⟨⟨y.1, (diag_iff n _).mpr y.2.2⟩, by
      show g • (⟨y.1, _⟩ : Diagram n) = ⟨y.1, _⟩
      exact Subtype.ext y.2.1⟩
    left_inv := fun x => rfl
    right_inv := fun y => rfl }

theorem fixed_coeff (n : ℕ) (g : G n) :
    fixedCoefficient g = Fintype.card (MulAction.fixedBy (Diagram n) g) := by
  rw [fixed_card]
  unfold fixedCoefficient edgeOrbits edgeOrbit
  convert coeff_count (C := Chord n) g ends (allOnce n)
  unfold orbs orb
  congr 1

theorem final : ∀ n : ℕ, Nat.card (Quotient (MulAction.orbitRel (G n) (Diagram n))) =
    (∑ g : G n, fixedCoefficient g) / (2 * size n) := by
  intro n
  rw [Finset.sum_congr rfl (fun g _ => fixed_coeff n g),
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, DihedralGroup.card,
    Nat.card_eq_fintype_card, Nat.mul_div_cancel _ (by positivity)]

end concrete

end OMA.X_mo_264320

theorem OMA.solution : type_of% @OMA.S_mo_264320.main := OMA.X_mo_264320.final
