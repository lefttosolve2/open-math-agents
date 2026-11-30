import OMAStatements.S_mo_353308

namespace OMA.Aux353308
open OMA.S_mo_353308

variable {n : ℕ}

def tr (p : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G.comap ⇑p.symm

theorem tr_adj (p : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (tr p G).Adj u v ↔ G.Adj (p.symm u) (p.symm v) := Iff.rfl

def trIso (p : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : G ≃g tr p G where
  toEquiv := p
  map_rel_iff' := by intro a b; simp [tr_adj]

theorem elig_iso {D : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) (h : eligible D G) :
    eligible D H := by
  classical
  unfold eligible at h ⊢
  obtain ⟨hc, hd⟩ := h
  refine ⟨e.connected_iff.1 hc, ?_⟩
  rw [← hd]
  exact e.maxDegree_eq.symm

noncomputable instance act (D : ℕ) : MulAction (Equiv.Perm (Fin n)) (Graphs n D) where
  smul p G := ⟨tr p G.val, elig_iso (trIso p G.val) G.property⟩
  one_smul G := by
    apply Subtype.ext
    ext u v
    exact Iff.rfl
  mul_smul p q G := by
    apply Subtype.ext
    ext u v
    exact Iff.rfl

theorem smul_val (D : ℕ) (p : Equiv.Perm (Fin n)) (G : Graphs n D) :
    (p • G).val = tr p G.val := rfl

theorem rel_iff (D : ℕ) (G H : Graphs n D) :
    (isoRel n D).r G H ↔ (MulAction.orbitRel (Equiv.Perm (Fin n)) (Graphs n D)).r G H := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm.toEquiv, ?_⟩
    apply Subtype.ext
    rw [smul_val]
    ext u v
    show H.val.Adj (e u) (e v) ↔ G.val.Adj u v
    exact e.map_rel_iff
  · rintro ⟨p, hp⟩
    have hp' : p • H = G := hp
    rw [← hp']
    exact ⟨(trIso p H.val).symm⟩

noncomputable def fixEquiv (D : ℕ) (p : Equiv.Perm (Fin n)) :
    ↥(MulAction.fixedBy (Graphs n D) p) ≃
      {G : SimpleGraph (Fin n) // eligible D G ∧ ∀ u v, G.Adj u v ↔ G.Adj (p u) (p v)} where
  toFun x := ⟨x.1.1, x.1.2, fun u v => by
    have e : tr p x.1.1 = x.1.1 := congrArg Subtype.val (MulAction.mem_fixedBy.1 x.2)
    have h := tr_adj p x.1.1 (p u) (p v)
    rw [e] at h
    simpa using h.symm⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, MulAction.mem_fixedBy.2 (by
    apply Subtype.ext
    rw [smul_val]
    ext u v
    show y.1.Adj (p.symm u) (p.symm v) ↔ y.1.Adj u v
    have h := y.2.2 (p.symm u) (p.symm v)
    simpa using h)⟩
  left_inv x := rfl
  right_inv y := rfl

theorem fc (D : ℕ) (p : Equiv.Perm (Fin n)) :
    fixedCount D p = Nat.card
      {G : SimpleGraph (Fin n) // eligible D G ∧ ∀ u v, G.Adj u v ↔ G.Adj (p u) (p v)} := by
  classical
  unfold fixedCount
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]

end OMA.Aux353308

open OMA.S_mo_353308 OMA.Aux353308 in
theorem OMA.solution : type_of% @OMA.S_mo_353308.main := by
  intro n D
  haveI : Finite (Graphs n D) := by
    classical
    exact Finite.of_injective (fun G : Graphs n D => G.val) Subtype.val_injective
  letI : ∀ p : Equiv.Perm (Fin n), Fintype (MulAction.fixedBy (Graphs n D) p) :=
    fun p => Fintype.ofFinite _
  letI : Fintype (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Graphs n D))) :=
    Fintype.ofFinite _
  have B := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Equiv.Perm (Fin n))
    (Graphs n D)
  have h1 : ∀ p : Equiv.Perm (Fin n),
      Fintype.card (MulAction.fixedBy (Graphs n D) p) = fixedCount D p := by
    intro p
    rw [fc, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (fixEquiv D p)
  have h2 : Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Graphs n D)))
      = Nat.card (Quotient (isoRel n D)) := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Quotient.congrRight (fun a b => (rel_iff D a b).symm))
  rw [Finset.sum_congr rfl (fun p _ => h1 p), h2, Fintype.card_perm, Fintype.card_fin] at B
  rw [B, Nat.mul_div_cancel _ (Nat.factorial_pos n)]
