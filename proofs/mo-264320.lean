import OMAStatements.S_mo_264320
import Mathlib

namespace MO264320P

open scoped Classical Pointwise
open OMA.S_mo_264320

variable {n : ℕ}

theorem mem_edgeOrbit (g : G n) (e e' : Chord n) :
    e' ∈ edgeOrbit g e ↔ e' ∈ MulAction.orbit (Subgroup.zpowers g) e := by
  simp [edgeOrbit]

theorem self_mem_edgeOrbit (g : G n) (e : Chord n) : e ∈ edgeOrbit g e := by
  rw [mem_edgeOrbit]
  exact MulAction.mem_orbit_self e

theorem edgeOrbit_eq (g : G n) {e e' : Chord n} (h : e' ∈ edgeOrbit g e) :
    edgeOrbit g e' = edgeOrbit g e := by
  rw [mem_edgeOrbit] at h
  have := MulAction.orbit_eq_iff.mpr h
  ext x
  rw [mem_edgeOrbit, mem_edgeOrbit, this]

theorem mem_edgeOrbits (g : G n) (O : Finset (Chord n)) :
    O ∈ edgeOrbits g ↔ ∃ e, edgeOrbit g e = O := by
  simp [edgeOrbits]

/-- orbits are invariant under every power of `g` -/
theorem zpow_smul_mem (g : G n) (e e' : Chord n) (h : e' ∈ edgeOrbit g e) (k : ℤ) :
    (g ^ k) • e' ∈ edgeOrbit g e := by
  rw [mem_edgeOrbit] at h ⊢
  obtain ⟨⟨x, hx⟩, rfl⟩ := h
  refine ⟨⟨g ^ k * x, Subgroup.mul_mem _ (Subgroup.zpow_mem_zpowers g k) hx⟩, ?_⟩
  simp [Subgroup.smul_def, mul_smul]

theorem ends_apply (e : Chord n) (v : V n) : ends e v = if v ∈ e.val then 1 else 0 := by
  simp only [ends, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem allOnce_apply (v : V n) : allOnce n v = 1 := by
  simp only [allOnce, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp

theorem sum_ends_apply (D : Finset (Chord n)) (v : V n) :
    (∑ e ∈ D, ends e) v = (D.filter fun e => v ∈ e.val).card := by
  rw [Finsupp.finsetSum_apply]
  simp_rw [ends_apply]
  rw [Finset.sum_boole]
  simp

theorem sum_ends_eq_allOnce_iff (D : Finset (Chord n)) :
    (∑ e ∈ D, ends e) = allOnce n ↔ ∀ v : V n, ∃! e : Chord n, e ∈ D ∧ v ∈ e.val := by
  constructor
  · intro h v
    have hv := congrArg (fun f => f v) h
    simp only [sum_ends_apply, allOnce_apply] at hv
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hv
    have hmem : e ∈ D.filter fun e => v ∈ e.val := by rw [he]; exact Finset.mem_singleton_self e
    rw [Finset.mem_filter] at hmem
    refine ⟨e, hmem, fun e' he' => ?_⟩
    have : e' ∈ D.filter fun e => v ∈ e.val := Finset.mem_filter.mpr he'
    rw [he] at this
    exact Finset.mem_singleton.mp this
  · intro h
    ext v
    rw [sum_ends_apply, allOnce_apply]
    obtain ⟨e, he, huniq⟩ := h v
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext e'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h' => huniq e' h', fun h' => h' ▸ he⟩

theorem coeff_eq (g : G n) :
    fixedCoefficient g = ((edgeOrbits g).powerset.filter
      (fun T => (∑ O ∈ T, ∑ e ∈ O, ends e) = allOnce n)).card := by
  unfold fixedCoefficient
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  simp_rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  rfl

/-- distinct orbits are disjoint -/
theorem orbits_disjoint (g : G n) :
    ((edgeOrbits g : Set (Finset (Chord n)))).PairwiseDisjoint id := by
  intro O hO O' hO' hne
  rw [Finset.mem_coe, mem_edgeOrbits] at hO hO'
  obtain ⟨e, rfl⟩ := hO
  obtain ⟨e', rfl⟩ := hO'
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro x hx hx'
  apply hne
  rw [← edgeOrbit_eq g hx, ← edgeOrbit_eq g hx']

theorem fixed_iff (g : G n) (D : Diagram n) :
    g • D = D ↔ ∀ e ∈ D.val, g • e ∈ D.val ∧ g⁻¹ • e ∈ D.val := by
  constructor
  · intro h e he
    have h1 : g • D.val = D.val := congrArg Subtype.val h
    refine ⟨?_, ?_⟩
    · rw [← h1]
      exact Finset.smul_mem_smul_finset he
    · have h2 : g⁻¹ • D.val = D.val := by
        calc g⁻¹ • D.val = g⁻¹ • (g • D.val) := by rw [h1]
          _ = D.val := inv_smul_smul g _
      rw [← h2]
      exact Finset.smul_mem_smul_finset he
  · intro h
    apply Subtype.ext
    show g • D.val = D.val
    ext e
    rw [Finset.mem_smul_finset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h x hx).1
    · intro he
      exact ⟨g⁻¹ • e, (h e he).2, smul_inv_smul g e⟩

theorem fixed_zpow (g : G n) (D : Diagram n) (h : g • D = D) (k : ℤ) : (g ^ k) • D = D := by
  have hg : g ∈ MulAction.stabilizer (G n) D := h
  exact Subgroup.zpow_mem _ hg k

theorem orbit_subset (g : G n) (D : Diagram n) (h : g • D = D) (e : Chord n) (he : e ∈ D.val) :
    edgeOrbit g e ⊆ D.val := by
  intro x hx
  rw [mem_edgeOrbit] at hx
  obtain ⟨⟨y, hy⟩, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have h1 : (g ^ k) • D.val = D.val := congrArg Subtype.val (fixed_zpow g D h k)
  change (g ^ k) • e ∈ D.val
  rw [← h1]
  exact Finset.smul_mem_smul_finset he

theorem diag_of_mem (g : G n) (T : Finset (Finset (Chord n)))
    (hT : T ∈ (edgeOrbits g).powerset.filter
      (fun T => (∑ O ∈ T, ∑ e ∈ O, ends e) = allOnce n)) :
    T.biUnion id ∈ diagrams n := by
  have hT' := Finset.mem_filter.mp hT
  have hsum := hT'.2
  have hsb : (∑ e ∈ T.biUnion id, ends e) = ∑ O ∈ T, ∑ e ∈ O, ends e :=
    Finset.sum_biUnion ((orbits_disjoint g).subset (by simpa using hT'.1))
  rw [← hsb] at hsum
  exact (sum_ends_eq_allOnce_iff _).mp hsum

theorem union_filter (g : G n) (D : Diagram n) (hD : g • D = D) :
    ((edgeOrbits g).filter (fun O => O ⊆ D.val)).biUnion id = D.val := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro ⟨O, ⟨_, hO⟩, he⟩
    exact hO he
  · intro he
    exact ⟨edgeOrbit g e, ⟨(mem_edgeOrbits g _).mpr ⟨e, rfl⟩, orbit_subset g D hD e he⟩,
      self_mem_edgeOrbit g e⟩

theorem card_fixed (g : G n) :
    Fintype.card (MulAction.fixedBy (Diagram n) g) = fixedCoefficient g := by
  rw [coeff_eq, Fintype.card_subtype]
  refine Finset.card_bij' (fun D _ => (edgeOrbits g).filter (fun O => O ⊆ D.val))
    (fun T hT => ⟨T.biUnion id, diag_of_mem g T hT⟩) ?hi ?hj ?left ?right
  case hi =>
    intro D hD
    have hD' : g • D = D := by simpa [MulAction.mem_fixedBy] using hD
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hsb : (∑ e ∈ ((edgeOrbits g).filter (fun O => O ⊆ D.val)).biUnion id, ends e) =
        ∑ O ∈ (edgeOrbits g).filter (fun O => O ⊆ D.val), ∑ e ∈ O, ends e :=
      Finset.sum_biUnion ((orbits_disjoint g).subset
        (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    rw [← hsb, union_filter g D hD', sum_ends_eq_allOnce_iff]
    exact D.2
  case hj =>
    intro T hT
    have hT' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have : g • (⟨T.biUnion id, diag_of_mem g T hT⟩ : Diagram n) = ⟨T.biUnion id, diag_of_mem g T hT⟩ := by
      rw [fixed_iff]
      intro e he
      simp only [Finset.mem_biUnion, id] at he ⊢
      obtain ⟨O, hO, heO⟩ := he
      obtain ⟨e0, rfl⟩ := (mem_edgeOrbits g O).mp (hT' hO)
      refine ⟨⟨edgeOrbit g e0, hO, ?_⟩, ⟨edgeOrbit g e0, hO, ?_⟩⟩
      · simpa using zpow_smul_mem g e0 e heO 1
      · simpa using zpow_smul_mem g e0 e heO (-1)
    simpa [MulAction.mem_fixedBy] using this
  case left =>
    intro D hD
    have hD' : g • D = D := by simpa [MulAction.mem_fixedBy] using hD
    apply Subtype.ext
    exact union_filter g D hD'
  case right =>
    intro T hT
    have hT' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    ext O
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hO, hsub⟩
      obtain ⟨e, rfl⟩ := (mem_edgeOrbits g O).mp hO
      have := hsub (self_mem_edgeOrbit g e)
      simp only [Finset.mem_biUnion, id] at this
      obtain ⟨O', hO', heO'⟩ := this
      obtain ⟨e', rfl⟩ := (mem_edgeOrbits g O').mp (hT' hO')
      rw [edgeOrbit_eq g heO']
      exact hO'
    · intro hO
      exact ⟨hT' hO, Finset.subset_biUnion_of_mem id hO⟩

end MO264320P

open scoped Classical Pointwise in
open OMA.S_mo_264320 MO264320P in
theorem OMA.solution : type_of% @OMA.S_mo_264320.main := by
  intro n
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G n) (Diagram n)
  simp_rw [card_fixed] at hB
  rw [DihedralGroup.card] at hB
  rw [Nat.card_eq_fintype_card, hB, Nat.mul_div_cancel _ (by positivity)]
