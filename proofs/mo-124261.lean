import OMAStatements.S_mo_124261
namespace OMA.X_mo_124261
open OMA.S_mo_124261

def flipF {n r : ℕ} (p : Factor n r) : Factor n r := (p.1, p.2.1, !p.2.2)

theorem factor_flip {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    factor R (flipF p) = (factor R p)⁻¹ := by
  obtain ⟨w, j, b⟩ := p
  cases b <;> simp [factor, flipF]

theorem inv_cert {n r : ℕ} (R : Fin r → Word n) (c : List (Factor n r)) :
    ∃ c' : List (Factor n r), (c'.map (factor R)).prod = ((c.map (factor R)).prod)⁻¹ := by
  induction c with
  | nil => exact ⟨[], by simp⟩
  | cons p c ih =>
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c' ++ [flipF p], ?_⟩
    simp [hc', factor_flip]

def certSub {n r : ℕ} (R : Fin r → Word n) : Subgroup (FreeGroup (Fin n)) where
  carrier := {x | ∃ c : List (Factor n r), (c.map (factor R)).prod = x}
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro a b ⟨c1, rfl⟩ ⟨c2, rfl⟩
    exact ⟨c1 ++ c2, by simp⟩
  inv_mem' := by
    rintro a ⟨c, rfl⟩
    exact inv_cert R c

theorem mem_iff {n r : ℕ} (R : Fin r → Word n) (x : FreeGroup (Fin n)) :
    x ∈ Subgroup.normalClosure (rels R) ↔ ∃ c : List (Factor n r), (c.map (factor R)).prod = x := by
  constructor
  · intro hx
    have hle : Subgroup.normalClosure (rels R) ≤ certSub R := by
      apply Subgroup.closure_le _ |>.mpr
      intro y hy
      obtain ⟨a, ⟨j, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
      refine ⟨[(g.toWord, j, true)], ?_⟩
      simp [factor, FreeGroup.mk_toWord]
    exact hle hx
  · rintro ⟨c, rfl⟩
    apply Subgroup.list_prod_mem
    intro y hy
    obtain ⟨⟨w, j, b⟩, _, rfl⟩ := List.mem_map.mp hy
    have hN := Subgroup.normalClosure_normal (s := rels R)
    have hr : FreeGroup.mk (R j) ∈ Subgroup.normalClosure (rels R) :=
      Subgroup.subset_normalClosure ⟨j, rfl⟩
    cases b
    · exact hN.conj_mem _ (inv_mem hr) _
    · exact hN.conj_mem _ hr _

end OMA.X_mo_124261

open OMA.X_mo_124261 OMA.S_mo_124261 in
theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  classical
  set f : Fin n → FreeGroup (Fin n) := fun j => FreeGroup.mk (forward j) with hf
  have hcomm : ∀ w : FreeGroup (Fin n),
      φ (PresentedGroup.mk (rels R) w) = PresentedGroup.mk (rels R) (FreeGroup.lift f w) := by
    intro w
    have : (φ.toMonoidHom.comp (PresentedGroup.mk (rels R))) =
        (PresentedGroup.mk (rels R)).comp (FreeGroup.lift f) := by
      apply FreeGroup.ext_hom
      intro j
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of]
      exact hφ j
    exact DFunLike.congr_fun this w
  have key : ∀ w : Word n, PresentedGroup.mk (rels R) (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) ↔
      FreeGroup.lift f (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ ∈ Subgroup.normalClosure (rels R) := by
    intro w
    rw [MulEquiv.eq_symm_apply, hcomm, ← PresentedGroup.mk_eq_one_iff, map_mul, map_inv,
      mul_inv_eq_one]
    rfl
  constructor
  · obtain ⟨w0, hw0⟩ := PresentedGroup.mk_surjective (rels R) (φ.symm (PresentedGroup.of i))
    have hmem := (key w0.toWord).mp (by rw [FreeGroup.mk_toWord]; exact hw0)
    obtain ⟨c, hc⟩ := (mem_iff R _).mp hmem
    refine ⟨Encodable.encode (w0.toWord, c), ?_⟩
    unfold candidate
    rw [Encodable.encodek]
    simp only
    rw [if_pos hc.symm]
    rfl
  · intro k w h
    unfold candidate at h
    split at h
    · exact absurd h (by simp)
    · rename_i w' c _
      split_ifs at h with hc
      cases h
      exact (key w).mpr ((mem_iff R _).mpr ⟨c, hc.symm⟩)
