import OMAStatements.S_mo_396173
import Mathlib

/-!
Translations act continuously on the configuration space. Part 1: the connected component of a
configuration contains a whole translated line, on which the first coordinate of a vertex is
unbounded, so the component is not compact (and for n = 0 the space is a point). Part 2: the map
p ↦ (p v, p translated by -(p v)) is a homeomorphism onto (ℝ × ℝ) × Pinned, inverse (c, q) ↦ q + c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396173.main := by
  intro n G w _
  obtain ⟨tr, htr, htrc⟩ : ∃ tr : ℝ × ℝ → OMA.S_mo_396173.Config G w → OMA.S_mo_396173.Config G w,
      (∀ c q i, (tr c q).val i = q.val i + c) ∧
        Continuous (fun x : (ℝ × ℝ) × OMA.S_mo_396173.Config G w => tr x.1 x.2) := by
    refine ⟨fun c q => ⟨fun i => q.val i + c, fun i j hij => ?_⟩, fun _ _ _ => rfl, ?_⟩
    · have := q.property i j hij
      simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
      exact this
    · exact Continuous.subtype_mk (continuous_pi fun i =>
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).add continuous_fst) _
  refine ⟨fun p X _ _ _ ⟨φ⟩ => ?_, fun v => ?_⟩
  · rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      obtain ⟨a, b, hab⟩ := exists_pair_ne X
      apply hab
      apply φ.injective
      apply Subtype.ext
      apply Subtype.ext
      funext i
      exact i.elim0
    · have hS : IsCompact (connectedComponent p) :=
        isCompact_iff_compactSpace.mpr φ.compactSpace
      let v0 : Fin n := ⟨0, hn⟩
      have hγ : Continuous (fun s : ℝ => tr (s, 0) p) :=
        htrc.comp (Continuous.prodMk (Continuous.prodMk continuous_id continuous_const)
          continuous_const)
      have hγ0 : tr (0, 0) p = p := by
        apply Subtype.ext
        funext i
        rw [htr, Prod.mk_zero_zero, add_zero]
      have hsub : Set.range (fun s : ℝ => tr (s, 0) p) ⊆ connectedComponent p :=
        (isPreconnected_range hγ).subset_connectedComponent ⟨0, hγ0⟩
      have hF : Continuous (fun q : OMA.S_mo_396173.Config G w => (q.val v0).1) :=
        continuous_fst.comp ((continuous_apply v0).comp continuous_subtype_val)
      obtain ⟨M, hM⟩ := (hS.image hF).bddAbove
      have h1 := hM ⟨tr (M - (p.val v0).1 + 1, 0) p, hsub ⟨M - (p.val v0).1 + 1, rfl⟩, rfl⟩
      simp only [htr, Prod.fst_add] at h1
      linarith
  · have hv : ∀ q : OMA.S_mo_396173.Config G w, (tr (-(q.val v)) q).val v = 0 := fun q => by
      rw [htr, add_neg_cancel]
    refine ⟨{ toFun := fun q => (q.val v, ⟨tr (-(q.val v)) q, hv q⟩)
              invFun := fun z => tr z.1 z.2.val
              left_inv := fun q => ?_
              right_inv := fun z => ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, fun _ => rfl⟩
    · apply Subtype.ext
      funext i
      simp only [htr, neg_add_cancel_right]
    · obtain ⟨c, r⟩ := z
      have hc : (tr c r.val).val v = c := by rw [htr, r.property, zero_add]
      refine Prod.ext hc ?_
      apply Subtype.ext
      apply Subtype.ext
      funext i
      simp only [htr, r.property, zero_add, add_neg_cancel_right]
    · exact Continuous.prodMk ((continuous_apply v).comp continuous_subtype_val)
        (Continuous.subtype_mk (htrc.comp (Continuous.prodMk
          ((continuous_apply v).comp continuous_subtype_val).neg continuous_id)) _)
    · exact htrc.comp (Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd))
