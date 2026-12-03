import OMAStatements.S_mo_124261
import Mathlib

open OMA.S_mo_124261

private lemma normalClosure_le_of_normal {G : Type*} [Group G] {s : Set G} {H : Subgroup G}
    (hN : H.Normal) (hs : s ⊆ H) : Subgroup.normalClosure s ≤ H :=
  @Subgroup.normalClosure_le_normal G _ s H hN hs

theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  let F : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift (fun j => FreeGroup.mk (forward j))
  have hφ_mk : ∀ g : FreeGroup (Fin n),
      φ (PresentedGroup.mk (rels R) g) = PresentedGroup.mk (rels R) (F g) := by
    have heq : φ.toMonoidHom.comp (PresentedGroup.mk (rels R)) =
        (PresentedGroup.mk (rels R)).comp F := by
      apply FreeGroup.ext_hom
      intro j
      simpa [F, PresentedGroup.of] using hφ j
    intro g
    exact DFunLike.congr_fun heq g
  have hfactor_mem : ∀ p : Factor n r, factor R p ∈ Subgroup.normalClosure (rels R) := by
    intro p
    have hrel : FreeGroup.mk (R p.2.1) ∈ Subgroup.normalClosure (rels R) :=
      Subgroup.subset_normalClosure ⟨p.2.1, rfl⟩
    have hmid : (if p.2.2 then FreeGroup.mk (R p.2.1) else (FreeGroup.mk (R p.2.1))⁻¹) ∈
        Subgroup.normalClosure (rels R) := by
      cases p.2.2
      · simpa using inv_mem hrel
      · simpa using hrel
    dsimp [factor]
    exact Subgroup.Normal.conj_mem inferInstance _ hmid (FreeGroup.mk p.1)
  have hcert_mem : ∀ cert : List (Factor n r),
      (cert.map (factor R)).prod ∈ Subgroup.normalClosure (rels R) := by
    intro cert
    induction cert with
    | nil => simp [one_mem]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_mem (hfactor_mem p) ih
  have hmk_one_iff : ∀ g : FreeGroup (Fin n),
      PresentedGroup.mk (rels R) g = 1 ↔ g ∈ Subgroup.normalClosure (rels R) := by
    intro g
    change QuotientGroup.mk' (Subgroup.normalClosure (rels R)) g = 1 ↔ _
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  let H : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {g | ∃ cert : List (Factor n r), (cert.map (factor R)).prod = g}
      one_mem' := ⟨[], by simp⟩
      mul_mem' := fun {a b} ⟨c1, hc1⟩ ⟨c2, hc2⟩ =>
        ⟨c1 ++ c2, by simp [List.map_append, List.prod_append, hc1, hc2]⟩
      inv_mem' := fun {a} ⟨cert, hcert⟩ => by
        subst hcert
        have hinv : ∀ l : List (Factor n r),
            ∃ l' : List (Factor n r), (l'.map (factor R)).prod = ((l.map (factor R)).prod)⁻¹ := by
          intro l
          induction l with
          | nil => exact ⟨[], by simp⟩
          | cons p ps ih =>
            obtain ⟨ps', hps'⟩ := ih
            refine ⟨ps' ++ [(p.1, p.2.1, !p.2.2)], ?_⟩
            simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one, hps', mul_inv_rev]
            congr 1
            dsimp [factor]
            cases p.2.2 <;> simp <;> group
        exact hinv cert }
  have hH_norm : H.Normal := by
    constructor
    intro a ha x
    obtain ⟨cert, rfl⟩ := ha
    obtain ⟨u, rfl⟩ := Quot.exists_rep x
    change ∃ cert' : List (Factor n r),
      (cert'.map (factor R)).prod = FreeGroup.mk u * (cert.map (factor R)).prod * (FreeGroup.mk u)⁻¹
    refine ⟨cert.map (fun p => (u ++ p.1, p.2)), ?_⟩
    induction cert with
    | nil => simp only [List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      have hconj : factor R (u ++ p.1, p.2) =
          FreeGroup.mk u * factor R p * (FreeGroup.mk u)⁻¹ := by
        unfold factor
        have happ : FreeGroup.mk (u ++ p.1) = FreeGroup.mk u * FreeGroup.mk p.1 := rfl
        rw [happ]
        group
      rw [hconj, ih]
      group
  have hsub : rels R ⊆ H := by
    rintro _ ⟨j, rfl⟩
    refine ⟨[([], j, true)], ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, factor, ↓reduceIte]
    have hnil : FreeGroup.mk ([] : Word n) = 1 := rfl
    rw [hnil]
    group
  have hnc_le : Subgroup.normalClosure (rels R) ≤ H := normalClosure_le_of_normal hH_norm hsub
  constructor
  · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure (rels R))
      (φ.symm (PresentedGroup.of i))
    obtain ⟨w, rfl⟩ := Quot.exists_rep g
    have hmk_w : PresentedGroup.mk (rels R) (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) := hg
    have hmem_nc : F (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
      rw [← hmk_one_iff, map_mul, map_inv, ← hφ_mk, hmk_w, MulEquiv.apply_symm_apply]
      change PresentedGroup.of i * (PresentedGroup.of i)⁻¹ = 1
      exact mul_inv_cancel _
    obtain ⟨cert, hcert⟩ := hnc_le hmem_nc
    refine ⟨Encodable.encode (w, cert), ?_⟩
    simp only [candidate, Encodable.encodek]
    rw [if_pos hcert.symm]
    rfl
  · intro k w hcand
    unfold candidate at hcand
    cases hdec : (Encodable.decode k : Option (Word n × List (Factor n r))) with
    | none => rw [hdec] at hcand; simp at hcand
    | some pair =>
      rcases pair with ⟨w', cert⟩
      rw [hdec] at hcand
      dsimp only at hcand
      split_ifs at hcand with hcond
      injection hcand with hw
      subst hw
      have h1 : PresentedGroup.mk (rels R)
          (F (FreeGroup.mk w') * (FreeGroup.of i)⁻¹) = 1 := by
        rw [hmk_one_iff]
        change FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w') *
          (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R)
        rw [hcond]
        exact hcert_mem cert
      rw [map_mul, map_inv, ← hφ_mk] at h1
      change φ (PresentedGroup.mk (rels R) (FreeGroup.mk w')) * (PresentedGroup.of i)⁻¹ = 1 at h1
      have h2 : φ (PresentedGroup.mk (rels R) (FreeGroup.mk w')) = PresentedGroup.of i :=
        mul_inv_eq_one.mp h1
      exact (φ.eq_symm_apply).mpr h2
