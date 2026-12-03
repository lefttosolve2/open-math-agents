import OMAStatements.S_arxiv_1805_04219

open OMA.S_arxiv_1805_04219

namespace OMA.X_arxiv_1805_04219

variable {L X : Type*} [Lattice L] [BoundedOrder L]

private def toFamily (d : Ultra L X) : EqFamily L X where
  rel a :=
    { r := fun x y => d.dist x y ≤ a
      iseqv := ⟨fun x => (d.zero_iff x x).mpr rfl ▸ bot_le,
        fun {x y} h => d.symm x y ▸ h,
        fun {x y z} h k => (d.triangle x y z).trans (sup_le h k)⟩ }
  meet_rel a b := Setoid.ext fun _ _ => le_inf_iff
  bot_rel := Setoid.ext fun x y => le_bot_iff.trans (d.zero_iff x y)
  top_rel := Setoid.ext fun _ _ => iff_of_true le_top trivial

variable [Fintype L]

private noncomputable def minThreshold (R : EqFamily L X) (x y : X) : L := by
  classical
  exact (Finset.univ.filter fun a => R.rel a x y).inf id

private theorem threshold (R : EqFamily L X) (a : L) (x y : X) :
    minThreshold R x y ≤ a ↔ R.rel a x y := by
  classical
  let S := Finset.univ.filter fun a => R.rel a x y
  change S.inf id ≤ a ↔ _
  have hinf (T : Finset L) (hT : ∀ b ∈ T, R.rel b x y) : R.rel (T.inf id) x y := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.inf_empty, R.top_rel]; trivial
    | insert i T hi ih =>
      rw [Finset.inf_insert, id_eq, R.meet_rel]
      exact ⟨hT i (Finset.mem_insert_self ..), ih (fun b hb => hT b (Finset.mem_insert_of_mem hb))⟩
  have ht : R.rel (S.inf id) x y := hinf S fun b hb => (Finset.mem_filter.mp hb).2
  constructor
  · intro hl
    have h : R.rel ((S.inf id) ⊓ a) x y := by
      rwa [inf_eq_left.mpr hl]
    rw [R.meet_rel] at h
    exact h.2
  · intro h
    exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private noncomputable def fromFamily (R : EqFamily L X) : Ultra L X where
  dist := minThreshold R
  zero_iff x y := by
    rw [← le_bot_iff, threshold, R.bot_rel]
    rfl
  symm x y := le_antisymm
    ((threshold R _ _ _).mpr ((R.rel _).symm ((threshold R _ _ _).mp le_rfl)))
    ((threshold R _ _ _).mpr ((R.rel _).symm ((threshold R _ _ _).mp le_rfl)))
  triangle x y z := by
    apply (threshold R _ _ _).mpr
    exact (R.rel _).trans ((threshold R _ _ _).mp le_sup_left)
      ((threshold R _ _ _).mp le_sup_right)

private theorem ultra_ext {u v : Ultra L X} (h : u.dist = v.dist) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem family_ext {R S : EqFamily L X} (h : R.rel = S.rel) : R = S := by
  cases R
  cases S
  cases h
  rfl

private noncomputable def model (X : Type*) : Ultra L X ≃ EqFamily L X where
  toFun := toFamily
  invFun := fromFamily
  left_inv d := by
    apply ultra_ext
    funext x y
    change minThreshold (toFamily d) x y = d.dist x y
    apply le_antisymm
    · apply (threshold (toFamily d) (d.dist x y) x y).mpr
      exact le_rfl
    · exact (threshold (toFamily d) (minThreshold (toFamily d) x y) x y).mp le_rfl
  right_inv R := by
    apply family_ext
    funext a
    exact Setoid.ext fun x y => threshold R a x y

end OMA.X_arxiv_1805_04219

open OMA.X_arxiv_1805_04219

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  classical
  letI := Fintype.ofFinite L
  refine ⟨model, fun _ _ _ _ _ => Iff.rfl, ?_⟩
  intro X Y d e S f
  constructor
  · intro h
    refine ⟨?_, fun a x y => ?_⟩
    · intro x y he
      apply Subtype.ext
      apply (d.zero_iff _ _).mp
      rw [← h x y, he]
      exact (e.zero_iff _ _).mpr rfl
    · change d.dist x y ≤ a ↔ e.dist (f x) (f y) ≤ a
      rw [h x y]
  · rintro ⟨_, h⟩ x y
    have h₁ := h (d.dist x y) x y
    have h₂ := h (e.dist (f x) (f y)) x y
    exact le_antisymm (h₁.mp le_rfl) (h₂.mpr le_rfl)
