import OMAStatements.S_mo_124261
import Mathlib.Tactic

namespace OMA.Proof_mo_124261

open OMA.S_mo_124261

private lemma factor_mem_normalClosure {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    factor R p ∈ Subgroup.normalClosure (rels R) := by
  have hrel : FreeGroup.mk (R p.2.1) ∈ Subgroup.normalClosure (rels R) :=
    Subgroup.subset_normalClosure ⟨p.2.1, rfl⟩
  have hmid : (if p.2.2 then FreeGroup.mk (R p.2.1) else (FreeGroup.mk (R p.2.1))⁻¹) ∈
      Subgroup.normalClosure (rels R) := by
    cases p.2.2
    · simpa using inv_mem hrel
    · simpa using hrel
  exact Subgroup.normalClosure_normal.conj_mem _ hmid (FreeGroup.mk p.1)

private lemma cert_prod_mem_normalClosure {n r : ℕ} (R : Fin r → Word n)
    (cert : List (Factor n r)) :
    (cert.map (factor R)).prod ∈ Subgroup.normalClosure (rels R) := by
  induction cert with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_mem (factor_mem_normalClosure R p) ih

private lemma exists_cert_inv {n r : ℕ} (R : Fin r → Word n) (L : List (Factor n r)) :
    ∃ L' : List (Factor n r), (L.map (factor R)).prod⁻¹ = (L'.map (factor R)).prod := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons p ps ih =>
    obtain ⟨L', hL'⟩ := ih
    refine ⟨L' ++ [(p.1, p.2.1, !p.2.2)], ?_⟩
    simp only [List.map_cons, List.prod_cons, mul_inv_rev, hL', List.map_append,
      List.prod_append, List.map_nil, List.prod_nil, mul_one]
    congr 1
    rcases p with ⟨u, j, b⟩
    dsimp only [factor]
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, mul_inv_rev,
        inv_inv, mul_assoc]

private lemma exists_cert_of_mem_normalClosure {n r : ℕ} (R : Fin r → Word n)
    {x : FreeGroup (Fin n)} (hx : x ∈ Subgroup.normalClosure (rels R)) :
    ∃ cert : List (Factor n r), x = (cert.map (factor R)).prod := by
  refine Subgroup.closure_induction (fun z hz => ?_) ?_ ?_ ?_ hx
  · rcases Group.mem_conjugatesOfSet_iff.mp hz with ⟨a, ⟨j, rfl⟩, hc⟩
    rcases isConj_iff.mp hc with ⟨c, rfl⟩
    obtain ⟨u, rfl⟩ := Quot.exists_rep c
    exact ⟨[(u, j, true)], by simp [factor]⟩
  · exact ⟨[], by simp⟩
  · intro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
    exact ⟨cx ++ cy, by simp [hcx, hcy]⟩
  · intro x _ ⟨cx, hcx⟩
    rw [hcx]
    exact exists_cert_inv R cx

end OMA.Proof_mo_124261

theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  let fwdFG : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
    FreeGroup.lift (fun j => FreeGroup.mk (forward j))
  have hfwd : (PresentedGroup.mk (OMA.S_mo_124261.rels R)).comp fwdFG =
      φ.toMonoidHom.comp (PresentedGroup.mk (OMA.S_mo_124261.rels R)) := by
    apply FreeGroup.ext_hom
    intro j
    change PresentedGroup.mk (OMA.S_mo_124261.rels R) (fwdFG (FreeGroup.of j)) =
      φ (PresentedGroup.mk (OMA.S_mo_124261.rels R) (FreeGroup.of j))
    have hlift : fwdFG (FreeGroup.of j) = FreeGroup.mk (forward j) :=
      congr_fun (FreeGroup.lift.left_inv (fun j => FreeGroup.mk (forward j))) j
    have hj : φ (PresentedGroup.mk (OMA.S_mo_124261.rels R) (FreeGroup.of j)) =
        PresentedGroup.mk (OMA.S_mo_124261.rels R) (FreeGroup.mk (forward j)) := hφ j
    rw [hlift, hj]
  have hfwd_apply : ∀ x : FreeGroup (Fin n),
      PresentedGroup.mk (OMA.S_mo_124261.rels R) (fwdFG x) =
        φ (PresentedGroup.mk (OMA.S_mo_124261.rels R) x) :=
    fun x => DFunLike.congr_fun hfwd x
  constructor
  · obtain ⟨x₀, hx₀⟩ := PresentedGroup.mk_surjective (OMA.S_mo_124261.rels R)
      (φ.symm (PresentedGroup.of i))
    obtain ⟨w, rfl⟩ := Quot.exists_rep x₀
    change PresentedGroup.mk (OMA.S_mo_124261.rels R) (FreeGroup.mk w) =
      φ.symm (PresentedGroup.of i) at hx₀
    have hmem : fwdFG (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈
        Subgroup.normalClosure (OMA.S_mo_124261.rels R) := by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, mul_inv_eq_one, hfwd_apply, hx₀,
        φ.apply_symm_apply]
      rfl
    obtain ⟨cert, hcert⟩ := OMA.Proof_mo_124261.exists_cert_of_mem_normalClosure R hmem
    refine ⟨Encodable.encode (w, cert), ?_⟩
    have hcand_eq : OMA.S_mo_124261.candidate R forward i (Encodable.encode (w, cert)) = some w := by
      simp only [OMA.S_mo_124261.candidate, Encodable.encodek]
      exact if_pos (show FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) *
          (FreeGroup.of i)⁻¹ = (cert.map (OMA.S_mo_124261.factor R)).prod from hcert)
    rw [hcand_eq]
    rfl
  · intro k w hcand
    cases hdec : (Encodable.decode k : Option
        (OMA.S_mo_124261.Word n × List (OMA.S_mo_124261.Factor n r))) with
    | none =>
      simp [OMA.S_mo_124261.candidate, hdec] at hcand
    | some wc =>
      rcases wc with ⟨w', cert⟩
      simp only [OMA.S_mo_124261.candidate, hdec] at hcand
      split_ifs at hcand with heq
      cases hcand
      have hmem : fwdFG (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈
          Subgroup.normalClosure (OMA.S_mo_124261.rels R) := by
        change FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) *
            (FreeGroup.of i)⁻¹ ∈ _
        rw [heq]
        exact OMA.Proof_mo_124261.cert_prod_mem_normalClosure R cert
      have hmk : PresentedGroup.mk (OMA.S_mo_124261.rels R) (fwdFG (FreeGroup.mk w)) =
          PresentedGroup.of i := by
        rw [← mul_inv_eq_one]
        change PresentedGroup.mk (OMA.S_mo_124261.rels R) (fwdFG (FreeGroup.mk w)) *
            (PresentedGroup.mk (OMA.S_mo_124261.rels R) (FreeGroup.of i))⁻¹ = 1
        rw [← map_inv, ← map_mul, PresentedGroup.mk_eq_one_iff]
        exact hmem
      rw [hfwd_apply] at hmk
      have hres := congr_arg φ.symm hmk
      simpa using hres
