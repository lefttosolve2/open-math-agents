import OMAStatements.S_mo_181754
import Mathlib

/-!
Proof of Clifford's theorem as stated in statements/mo-181754.lean.

Take a minimal nonzero subspace W stable under N (finite dimension). For every g in G the
translate g W is again minimal nonzero N-stable (N is normal) and has the dimension of W. The sum
of all translates is stable under G and nonzero, hence everything. Among the finite sets of group
elements whose translates are independent pick one whose sum is maximal; if that sum were not
everything, a translate not contained in it would meet it trivially (minimality) and could be
added. So V is the direct sum of finitely many translates of W.
-/

namespace Clifford181754

variable {k : Type*} [Field k] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module k V]

/-- The subspace `U` is stable under the subgroup `N`. -/
def St (ρ : Representation k G V) (N : Subgroup G) (U : Submodule k V) : Prop :=
  ∀ h ∈ N, ∀ v ∈ U, ρ h v ∈ U

/-- The subspace `U` is nonzero, stable under `N` and minimal with these properties. -/
def Sm (ρ : Representation k G V) (N : Subgroup G) (U : Submodule k V) : Prop :=
  U ≠ ⊥ ∧ St ρ N U ∧ ∀ U' ≤ U, St ρ N U' → U' = ⊥ ∨ U' = U

variable {ρ : Representation k G V} {N : Subgroup G}

lemma St_bot : St ρ N ⊥ := by
  intro h _ v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

lemma St_sup {U₁ U₂ : Submodule k V} (h₁ : St ρ N U₁) (h₂ : St ρ N U₂) : St ρ N (U₁ ⊔ U₂) := by
  intro h hh v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (h₁ h hh a ha))
    (Submodule.mem_sup_right (h₂ h hh b hb))

lemma St_inf {U₁ U₂ : Submodule k V} (h₁ : St ρ N U₁) (h₂ : St ρ N U₂) : St ρ N (U₁ ⊓ U₂) := by
  intro h hh v hv
  exact ⟨h₁ h hh v hv.1, h₂ h hh v hv.2⟩

lemma map_map (a b : G) (U : Submodule k V) :
    (U.map (ρ b)).map (ρ a) = U.map (ρ (a * b)) := by
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

lemma map_one' (U : Submodule k V) : U.map (ρ 1) = U := by
  rw [map_one, Module.End.one_eq_id, Submodule.map_id]

lemma St_map [N.Normal] (g : G) {U : Submodule k V} (hU : St ρ N U) :
    St ρ N (U.map (ρ g)) := by
  rintro h hh _ ⟨u, hu, rfl⟩
  refine ⟨ρ (g⁻¹ * h * g) u, hU _ (Subgroup.Normal.conj_mem' inferInstance h hh g) u hu, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
  congr 2
  group

lemma Sm_map [N.Normal] (g : G) {W : Submodule k V} (hW : Sm ρ N W) :
    Sm ρ N (W.map (ρ g)) := by
  have hback : (W.map (ρ g)).map (ρ g⁻¹) = W := by
    rw [map_map, inv_mul_cancel, map_one']
  refine ⟨?_, St_map g hW.2.1, ?_⟩
  · intro h
    apply hW.1
    rw [← hback, h, Submodule.map_bot]
  · intro U' hle hSt
    have hU' : (U'.map (ρ g⁻¹)).map (ρ g) = U' := by
      rw [map_map, mul_inv_cancel, map_one']
    have hle' : U'.map (ρ g⁻¹) ≤ W := by
      rw [← hback]
      exact Submodule.map_mono hle
    rcases hW.2.2 _ hle' (St_map g⁻¹ hSt) with h | h
    · left
      rw [← hU', h, Submodule.map_bot]
    · right
      rw [← hU', h]

lemma finrank_map (g : G) (W : Submodule k V) :
    Module.finrank k (W.map (ρ g)) = Module.finrank k W := by
  have hinj : Function.Injective (ρ g) := by
    intro x y hxy
    have := congrArg (ρ g⁻¹) hxy
    rwa [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply, Module.End.one_apply] at this
  exact (Submodule.equivMapOfInjective (ρ g) hinj W).finrank_eq.symm

lemma exists_Sm [FiniteDimensional k V] [Nontrivial V] (ρ : Representation k G V)
    (N : Subgroup G) : ∃ W, Sm ρ N W := by
  obtain ⟨W, hW, hmin⟩ := (wellFounded_lt (α := Submodule k V)).has_min
    {U | U ≠ ⊥ ∧ St ρ N U} ⟨⊤, top_ne_bot, fun _ _ _ _ => Submodule.mem_top⟩
  refine ⟨W, hW.1, hW.2, fun U' hle hSt => ?_⟩
  rcases eq_or_ne U' ⊥ with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    by_contra h2
    exact hmin U' ⟨h, hSt⟩ (lt_of_le_of_ne hle h2)

lemma iSup_eq_top' {W : Submodule k V}
    (hirr : ∀ U : Submodule k V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hW : Sm ρ N W) : ⨆ g, W.map (ρ g) = ⊤ := by
  refine (hirr _ ?_).resolve_left ?_
  · intro g v hv
    have hle : (⨆ g', W.map (ρ g')).map (ρ g) ≤ ⨆ g', W.map (ρ g') := by
      rw [Submodule.map_iSup]
      refine iSup_le fun g' => ?_
      rw [map_map]
      exact le_iSup (fun g' => W.map (ρ g')) (g * g')
    exact hle ⟨v, hv, rfl⟩
  · intro h
    apply hW.1
    rw [eq_bot_iff, ← h]
    refine le_trans ?_ (le_iSup _ 1)
    rw [map_one']

lemma exists_finset [FiniteDimensional k V] [N.Normal] {W : Submodule k V} (hW : Sm ρ N W)
    (htop : ⨆ g, W.map (ρ g) = ⊤) :
    ∃ s : Finset G, s.SupIndep (fun g => W.map (ρ g)) ∧ s.sup (fun g => W.map (ρ g)) = ⊤ := by
  classical
  obtain ⟨S, ⟨s, hs, rfl⟩, hmax⟩ := (wellFounded_gt (α := Submodule k V)).has_min
    {S | ∃ s : Finset G, s.SupIndep (fun g => W.map (ρ g)) ∧ s.sup (fun g => W.map (ρ g)) = S}
    ⟨⊥, ∅, Finset.supIndep_empty _, Finset.sup_empty⟩
  refine ⟨s, hs, ?_⟩
  by_contra hne
  have hex : ∃ g, ¬ W.map (ρ g) ≤ s.sup (fun g => W.map (ρ g)) := by
    by_contra hall
    exact hne (top_le_iff.mp (htop ▸ iSup_le fun g => not_not.mp (not_exists.mp hall g)))
  obtain ⟨g, hg⟩ := hex
  have hSt : St ρ N (s.sup (fun g => W.map (ρ g))) :=
    Finset.sup_induction St_bot (fun _ h1 _ h2 => St_sup h1 h2) (fun g _ => (Sm_map g hW).2.1)
  have hdis : Disjoint (W.map (ρ g)) (s.sup (fun g => W.map (ρ g))) := by
    rw [disjoint_iff]
    rcases (Sm_map g hW).2.2 _ inf_le_left (St_inf (Sm_map g hW).2.1 hSt) with h | h
    · exact h
    · exact absurd (inf_eq_left.mp h) hg
  have hins : (insert g s).SupIndep (fun g => W.map (ρ g)) := hs.insert hdis
  refine hmax _ ⟨_, hins, rfl⟩ ?_
  show s.sup (fun g => W.map (ρ g)) < (insert g s).sup (fun g => W.map (ρ g))
  rw [Finset.sup_insert]
  exact lt_of_le_of_ne le_sup_right (fun h => hg (h ▸ le_sup_left))

lemma irr_of_Sm (ρ : Representation k G V) (N : Subgroup G)
    (X : Subrepresentation (ρ.comp N.subtype)) (hX : Sm ρ N X.toSubmodule) :
    X.toRepresentation.IsIrreducible := by
  have hnt : Nontrivial X.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hX.1
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have h2 : (⊥ : Submodule k X.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h2
  · intro a
    have hle : a.toSubmodule.map X.toSubmodule.subtype ≤ X.toSubmodule :=
      Submodule.map_subtype_le _ _
    have hSt : St ρ N (a.toSubmodule.map X.toSubmodule.subtype) := by
      rintro h hh _ ⟨x, hx, rfl⟩
      exact ⟨_, a.apply_mem_toSubmodule ⟨h, hh⟩ hx, rfl⟩
    have hinj := Submodule.map_injective_of_injective (Submodule.injective_subtype X.toSubmodule)
    rcases hX.2.2 _ hle hSt with h | h
    · left
      apply Subrepresentation.toSubmodule_injective
      apply hinj
      rw [h]
      exact Submodule.map_bot _ |>.symm
    · right
      apply Subrepresentation.toSubmodule_injective
      apply hinj
      rw [h]
      exact (Submodule.map_subtype_top _).symm

end Clifford181754

open Clifford181754 in
theorem OMA.solution : type_of% @OMA.S_mo_181754.main := by
  intro k _ G _ N _ V _ _ _ ρ hρ
  classical
  have hirr : ∀ U : Submodule k V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    rcases eq_bot_or_eq_top (⟨U, fun g v hv => hU g v hv⟩ : Subrepresentation ρ) with h | h
    · left; exact congrArg Subrepresentation.toSubmodule h
    · right; exact congrArg Subrepresentation.toSubmodule h
  have hnt : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    have h : (⊥ : Subrepresentation ρ) = ⊤ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    exact bot_ne_top h
  obtain ⟨W, hW⟩ := exists_Sm ρ N
  obtain ⟨s, hs, hsup⟩ := exists_finset hW (iSup_eq_top' hirr hW)
  let F : G → Subrepresentation (ρ.comp N.subtype) := fun g =>
    ⟨W.map (ρ g), fun h v hv => (Sm_map g hW).2.1 h h.2 v hv⟩
  refine ⟨s.card, fun i => F (s.equivFin.symm i), ?_, fun i => ?_, fun i j => ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · exact (hs.independent).comp s.equivFin.symm.injective
    · have h1 : (⨆ a ∈ s, W.map (ρ a)) = ⨆ x : s, W.map (ρ x) :=
        iSup_subtype' (p := fun a => a ∈ s) (f := fun a _ => W.map (ρ a))
      rw [← hsup, Finset.sup_eq_iSup, h1]
      exact Equiv.iSup_comp (g := fun x : s => W.map (ρ x)) s.equivFin.symm
  · exact irr_of_Sm ρ N _ (Sm_map _ hW)
  · show Module.finrank k (W.map (ρ _)) = Module.finrank k (W.map (ρ _))
    rw [finrank_map, finrank_map]
