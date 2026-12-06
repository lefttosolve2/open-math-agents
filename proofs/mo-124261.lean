import OMAStatements.S_mo_124261

namespace OMA.S_mo_124261

private lemma factor_inv {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    (factor R p)⁻¹ = factor R (p.1, p.2.1, !p.2.2) := by
  rcases p with ⟨u, j, b⟩
  cases b <;> simp [factor]

private lemma factor_conj {n r : ℕ} (R : Fin r → Word n) (v : Word n) (p : Factor n r) :
    FreeGroup.mk v * factor R p * (FreeGroup.mk v)⁻¹ =
      factor R (v ++ p.1, p.2.1, p.2.2) := by
  rcases p with ⟨u, j, b⟩
  have hmul : FreeGroup.mk v * FreeGroup.mk u = FreeGroup.mk (v ++ u) := rfl
  simp only [factor]
  calc FreeGroup.mk v * (FreeGroup.mk u *
        (if b = true then FreeGroup.mk (R j) else (FreeGroup.mk (R j))⁻¹) *
        (FreeGroup.mk u)⁻¹) * (FreeGroup.mk v)⁻¹
      = (FreeGroup.mk v * FreeGroup.mk u) *
        (if b = true then FreeGroup.mk (R j) else (FreeGroup.mk (R j))⁻¹) *
        (FreeGroup.mk v * FreeGroup.mk u)⁻¹ := by group
    _ = FreeGroup.mk (v ++ u) *
        (if b = true then FreeGroup.mk (R j) else (FreeGroup.mk (R j))⁻¹) *
        (FreeGroup.mk (v ++ u))⁻¹ := by rw [hmul]

private def factorSubgroup {n r : ℕ} (R : Fin r → Word n) :
    Subgroup (FreeGroup (Fin n)) where
  carrier := {z | ∃ cert : List (Factor n r), z = (cert.map (factor R)).prod}
  one_mem' := ⟨[], by simp⟩
  mul_mem' := by
    rintro a b ⟨c1, rfl⟩ ⟨c2, rfl⟩
    exact ⟨c1 ++ c2, by simp⟩
  inv_mem' := by
    rintro a ⟨c, rfl⟩
    refine ⟨c.reverse.map (fun p => (p.1, p.2.1, !p.2.2)), ?_⟩
    induction c with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, mul_inv_rev, ih]
      simp [factor_inv]

private instance factorSubgroup_normal {n r : ℕ} (R : Fin r → Word n) :
    (factorSubgroup R).Normal where
  conj_mem := by
    rintro z ⟨c, rfl⟩ g
    have hg : ∃ v : Word n, FreeGroup.mk v = g := Quot.exists_rep g
    obtain ⟨v, rfl⟩ := hg
    refine ⟨c.map (fun p => (v ++ p.1, p.2.1, p.2.2)), ?_⟩
    induction c with
    | nil => simp only [List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      have hconj : FreeGroup.mk v * (factor R p * (ps.map (factor R)).prod) * (FreeGroup.mk v)⁻¹ =
          (FreeGroup.mk v * factor R p * (FreeGroup.mk v)⁻¹) *
            (FreeGroup.mk v * (ps.map (factor R)).prod * (FreeGroup.mk v)⁻¹) := by group
      rw [hconj, factor_conj, ih]

private lemma normalClosure_subset_factor {n r : ℕ} (R : Fin r → Word n)
    {z : FreeGroup (Fin n)} (hz : z ∈ Subgroup.normalClosure (rels R)) :
    ∃ cert : List (Factor n r), z = (cert.map (factor R)).prod := by
  have hle : Subgroup.normalClosure (rels R) ≤ factorSubgroup R := by
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨j, rfl⟩
    refine ⟨[([], j, true)], ?_⟩
    have h1 : FreeGroup.mk ([] : Word n) = 1 := rfl
    simp [factor, h1]
  exact hle hz

private lemma factor_mem_normalClosure {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    factor R p ∈ Subgroup.normalClosure (rels R) := by
  rcases p with ⟨u, j, b⟩
  have hj : FreeGroup.mk (R j) ∈ Subgroup.normalClosure (rels R) :=
    Subgroup.subset_normalClosure ⟨j, rfl⟩
  cases b
  · simpa [factor] using Subgroup.Normal.conj_mem inferInstance _ (inv_mem hj) (FreeGroup.mk u)
  · simpa [factor] using Subgroup.Normal.conj_mem inferInstance _ hj (FreeGroup.mk u)

end OMA.S_mo_124261

open OMA.S_mo_124261 in
theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  let g : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift (fun j => FreeGroup.mk (forward j))
  have hcomp : ∀ u : FreeGroup (Fin n),
      PresentedGroup.mk (rels R) (g u) = φ (PresentedGroup.mk (rels R) u) := by
    intro u
    change (MonoidHom.comp (PresentedGroup.mk (rels R)) g) u =
      (MonoidHom.comp φ.toMonoidHom (PresentedGroup.mk (rels R))) u
    congr 1
    apply FreeGroup.ext_hom
    intro j
    change PresentedGroup.mk (rels R) (g (FreeGroup.of j)) = φ (PresentedGroup.of j)
    have hgj : g (FreeGroup.of j) = FreeGroup.mk (forward j) := by
      simp [g]
    rw [hgj, hφ]
  constructor
  · have hu0 : ∃ u : FreeGroup (Fin n),
        PresentedGroup.mk (rels R) u = φ.symm (PresentedGroup.of i) :=
      QuotientGroup.mk_surjective _
    obtain ⟨u, hu⟩ := hu0
    have hw0 : ∃ w : Word n, FreeGroup.mk w = u := Quot.exists_rep u
    obtain ⟨w, rfl⟩ := hw0
    have hoi : PresentedGroup.mk (rels R) (FreeGroup.of i) = PresentedGroup.of i := rfl
    have hmem : g (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
      rw [← QuotientGroup.eq_one_iff]
      change PresentedGroup.mk (rels R) (g (FreeGroup.mk w) * (FreeGroup.of i)⁻¹) = 1
      rw [map_mul, map_inv, hcomp, hu, hoi]
      simp [mul_inv_cancel]
    obtain ⟨cert, hcert⟩ := normalClosure_subset_factor R hmem
    refine ⟨Encodable.encode (w, cert), ?_⟩
    simp only [candidate, Encodable.encodek]
    rw [if_pos hcert]
    rfl
  · intro k w hcand
    unfold candidate at hcand
    cases hdec : (Encodable.decode k : Option (Word n × List (Factor n r))) with
    | none => simp [hdec] at hcand
    | some p =>
      rcases p with ⟨w', cert⟩
      simp only [hdec] at hcand
      split_ifs at hcand with heq
      cases hcand
      have hmem : g (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
        rw [show g (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ = (cert.map (factor R)).prod from heq]
        apply Subgroup.list_prod_mem
        intro x hx
        rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
        exact factor_mem_normalClosure R p
      have hq : PresentedGroup.mk (rels R) (g (FreeGroup.mk w) * (FreeGroup.of i)⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hmem
      have hoi : PresentedGroup.mk (rels R) (FreeGroup.of i) = PresentedGroup.of i := rfl
      rw [map_mul, map_inv, hcomp, hoi, mul_inv_eq_one] at hq
      calc PresentedGroup.mk (rels R) (FreeGroup.mk w)
          = φ.symm (φ (PresentedGroup.mk (rels R) (FreeGroup.mk w))) := (φ.symm_apply_apply _).symm
        _ = φ.symm (PresentedGroup.of i) := by rw [hq]
