import OMAStatements.S_mo_124261
import Mathlib

namespace OMA.S_mo_124261

private lemma factor_mem_normalClosure {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    factor R p ∈ Subgroup.normalClosure (rels R) := by
  have hmem : FreeGroup.mk (R p.2.1) ∈ Subgroup.normalClosure (rels R) :=
    Subgroup.subset_normalClosure ⟨p.2.1, rfl⟩
  have hmid : (if p.2.2 then FreeGroup.mk (R p.2.1) else (FreeGroup.mk (R p.2.1))⁻¹) ∈
      Subgroup.normalClosure (rels R) := by
    cases p.2.2
    · exact Subgroup.inv_mem _ hmem
    · exact hmem
  exact Subgroup.Normal.conj_mem inferInstance _ hmid (FreeGroup.mk p.1)

private lemma cert_prod_mem_normalClosure {n r : ℕ} (R : Fin r → Word n)
    (cert : List (Factor n r)) :
    (cert.map (factor R)).prod ∈ Subgroup.normalClosure (rels R) := by
  induction cert with
  | nil => exact Subgroup.one_mem _
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Subgroup.mul_mem _ (factor_mem_normalClosure R p) ih

private lemma exists_cert_of_mem_normalClosure {n r : ℕ} (R : Fin r → Word n)
    {x : FreeGroup (Fin n)} (hx : x ∈ Subgroup.normalClosure (rels R)) :
    ∃ cert : List (Factor n r), x = (cert.map (factor R)).prod := by
  let H : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {y | ∃ cert : List (Factor n r), y = (cert.map (factor R)).prod}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro a b ⟨c1, rfl⟩ ⟨c2, rfl⟩
        exact ⟨c1 ++ c2, by simp⟩
      inv_mem' := by
        rintro a ⟨cert, rfl⟩
        induction cert with
        | nil => exact ⟨[], by simp only [List.map_nil, List.prod_nil]; group⟩
        | cons p ps ih =>
          obtain ⟨cert', hcert'⟩ := ih
          refine ⟨cert' ++ [(p.1, p.2.1, !p.2.2)], ?_⟩
          simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.map_append, List.prod_append,
            ← hcert']
          simp only [List.map_nil, List.prod_nil, mul_one]
          congr 1
          rcases p with ⟨w1, j, b⟩
          cases b <;> simp only [factor, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> group }
  have hnorm : H.Normal :=
    { conj_mem := by
        rintro y ⟨cert, rfl⟩ g
        have hwg : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
        rw [← hwg]
        generalize g.toWord = wg
        induction cert with
        | nil => exact ⟨[], by simp only [List.map_nil, List.prod_nil]; group⟩
        | cons p ps ih =>
          obtain ⟨cert', hcert'⟩ := ih
          refine ⟨(wg ++ p.1, p.2.1, p.2.2) :: cert', ?_⟩
          simp only [List.map_cons, List.prod_cons]
          have h1 : FreeGroup.mk wg * (factor R p * (ps.map (factor R)).prod) * (FreeGroup.mk wg)⁻¹ =
              (FreeGroup.mk wg * factor R p * (FreeGroup.mk wg)⁻¹) *
                (FreeGroup.mk wg * (ps.map (factor R)).prod * (FreeGroup.mk wg)⁻¹) := by
            group
          rw [h1, hcert']
          congr 1
          have hmk : FreeGroup.mk (wg ++ p.1) = FreeGroup.mk wg * FreeGroup.mk p.1 := rfl
          simp only [factor, hmk, mul_inv_rev]
          group }
  have hsub : rels R ⊆ (H : Set (FreeGroup (Fin n))) := by
    rintro y ⟨j, rfl⟩
    refine ⟨[([], j, true)], ?_⟩
    have hnil : FreeGroup.mk ([] : Word n) = 1 := rfl
    simp [factor, hnil]
  have hle : Subgroup.normalClosure (rels R) ≤ H :=
    Subgroup.normalClosure_le_normal hsub
  exact hle hx

private theorem w_main : ∀ (n r : ℕ) (R : Fin r → Word n) (forward : Fin n → Word n)
    (φ : PresentedGroup (rels R) ≃* PresentedGroup (rels R)),
    (∀ i, φ (PresentedGroup.of i) = PresentedGroup.mk (rels R) (FreeGroup.mk (forward i))) →
    ∀ i : Fin n, (∃ k, (candidate R forward i k).isSome) ∧
      ∀ k w, candidate R forward i k = some w →
        PresentedGroup.mk (rels R) (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) := by
  intro n r R forward φ hfwd i
  let fwdHom : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift (fun j => FreeGroup.mk (forward j))
  have hcomm : ∀ x : FreeGroup (Fin n),
      PresentedGroup.mk (rels R) (fwdHom x) = φ (PresentedGroup.mk (rels R) x) := by
    have h1 : (PresentedGroup.mk (rels R)).comp fwdHom =
        φ.toMonoidHom.comp (PresentedGroup.mk (rels R)) := by
      apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply, fwdHom, MulEquiv.coe_toMonoidHom]
      have hlift : FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.of j) =
          FreeGroup.mk (forward j) := by simp
      rw [hlift]
      exact (hfwd j).symm
    intro x
    exact DFunLike.congr_fun h1 x
  constructor
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (φ.symm (PresentedGroup.of i))
    have hwg : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
    rw [← hwg] at hg
    generalize g.toWord = w at hg
    have hker : fwdHom (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
      rw [← QuotientGroup.eq_one_iff]
      change PresentedGroup.mk (rels R) (fwdHom (FreeGroup.mk w) * (FreeGroup.of i)⁻¹) = 1
      rw [map_mul, map_inv, hcomm]
      change φ (QuotientGroup.mk (FreeGroup.mk w)) * (PresentedGroup.of i)⁻¹ = 1
      rw [hg, φ.apply_symm_apply, mul_inv_cancel]
    obtain ⟨cert, hcert⟩ := exists_cert_of_mem_normalClosure R hker
    refine ⟨Encodable.encode (w, cert), ?_⟩
    simp only [candidate, Encodable.encodek]
    change (if fwdHom (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ = (cert.map (factor R)).prod
      then some w else none).isSome = true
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
      · cases hcand
        have hmem : fwdHom (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
          change FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) *
            (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R)
          rw [heq]
          exact cert_prod_mem_normalClosure R cert
        have h1 : PresentedGroup.mk (rels R) (fwdHom (FreeGroup.mk w) * (FreeGroup.of i)⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hmem
        rw [map_mul, map_inv, hcomm] at h1
        have h2 : φ (PresentedGroup.mk (rels R) (FreeGroup.mk w)) = PresentedGroup.of i :=
          mul_inv_eq_one.mp h1
        exact φ.eq_symm_apply.mpr h2

end OMA.S_mo_124261

theorem OMA.solution : type_of% @OMA.S_mo_124261.main := OMA.S_mo_124261.w_main
