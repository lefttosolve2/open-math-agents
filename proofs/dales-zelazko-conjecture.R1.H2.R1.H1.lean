import OMAReductions.R_dales_zelazko_conjecture_R1_H2_R1

-- Step dales-zelazko-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction dales-zelazko-conjecture.R1.H2.R1
-- Credit: @nunukim
-- (1) If I + M = top for finitely generated left ideals I = span s, M = span t and 1 = i + m, then
--     the intersection of I and M is span (s * m ∪ t * i).
-- (2) A / J is Artinian over A, so some finite intersection of maximal left ideals has a minimal
--     image in A / J; minimality puts it inside every maximal left ideal, so it equals J.
-- (3) Induction over the finite family with (1).

namespace OMA.DZ19

variable {A : Type} [Ring A]

lemma inf_fg {I M : Ideal A} (hI : I.FG) (hM : M.FG) (h : I ⊔ M = ⊤) : (I ⊓ M).FG := by
  obtain ⟨i, hi, m, hm, him⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : (1 : A) ∈ I ⊔ M)
  obtain ⟨s, hs, rfl⟩ := Submodule.fg_def.1 hI
  obtain ⟨t, ht, rfl⟩ := Submodule.fg_def.1 hM
  have key : Submodule.span A s ⊓ Submodule.span A t =
      Submodule.span A ((fun g => g * m) '' s ∪ (fun g => g * i) '' t) := by
    apply le_antisymm
    · rintro x ⟨hxI, hxM⟩
      have hx : x = x * i + x * m := by rw [← mul_add, him, mul_one]
      rw [hx]
      refine add_mem ?_ ?_
      · have h1 : x * i ∈ Submodule.map (LinearMap.mulRight A i) (Submodule.span A t) :=
          ⟨x, hxM, rfl⟩
        rw [Submodule.map_span] at h1
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨g, hg, rfl⟩
        exact Or.inr ⟨g, hg, rfl⟩
      · have h1 : x * m ∈ Submodule.map (LinearMap.mulRight A m) (Submodule.span A s) :=
          ⟨x, hxI, rfl⟩
        rw [Submodule.map_span] at h1
        refine Submodule.span_mono ?_ h1
        rintro _ ⟨g, hg, rfl⟩
        exact Or.inl ⟨g, hg, rfl⟩
    · rw [Submodule.span_le]
      rintro y (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · have hgI : g ∈ Submodule.span A s := Submodule.subset_span hg
        refine ⟨?_, Ideal.mul_mem_left _ g hm⟩
        have e : g * m = g - g * i := by
          rw [eq_sub_iff_add_eq, ← mul_add, add_comm, him, mul_one]
        show g * m ∈ Submodule.span A s
        rw [e]
        exact sub_mem hgI (Ideal.mul_mem_left _ g hi)
      · have hgM : g ∈ Submodule.span A t := Submodule.subset_span hg
        refine ⟨Ideal.mul_mem_left _ g hi, ?_⟩
        have e : g * i = g - g * m := by
          rw [eq_sub_iff_add_eq, ← mul_add, him, mul_one]
        show g * i ∈ Submodule.span A t
        rw [e]
        exact sub_mem hgM (Ideal.mul_mem_left _ g hm)
  rw [key]
  exact Submodule.fg_span ((hs.image _).union (ht.image _))

lemma finset_inf_fg (hmax : ∀ M : Ideal A, M.IsMaximal → M.FG) (F : Finset (Ideal A))
    (hF : ∀ M ∈ F, M.IsMaximal) : (F.inf id).FG := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact Module.Finite.fg_top
  | insert M F hMF ih =>
    rw [Finset.inf_insert, id]
    have hM := hF M (Finset.mem_insert_self _ _)
    have ih' := ih (fun N hN => hF N (Finset.mem_insert_of_mem hN))
    by_cases hle : F.inf id ≤ M
    · rwa [inf_eq_right.2 hle]
    · rw [inf_comm]
      refine inf_fg ih' (hmax M hM) ?_
      have hco := Ideal.isMaximal_def.1 hM
      by_contra hne
      have h2 := (hco.le_iff.1 (le_sup_right : M ≤ F.inf id ⊔ M)).resolve_left hne
      exact hle (h2 ▸ le_sup_left)

theorem jac_fg (A : Type) [Ring A] [Algebra ℂ A]
    (hfin : Module.Finite ℂ (A ⧸ Ring.jacobson A))
    (hmax : ∀ M : Ideal A, M.IsMaximal → M.FG) : (Ring.jacobson A).FG := by
  classical
  have hJle : ∀ M : Ideal A, M.IsMaximal → Ring.jacobson A ≤ M := fun M hM =>
    sInf_le (Ideal.isMaximal_def.1 hM)
  have hJF : ∀ F : Finset (Ideal A), (∀ M ∈ F, M.IsMaximal) → Ring.jacobson A ≤ F.inf id :=
    fun F hF => Finset.le_inf fun M hM => hJle M (hF M hM)
  have : IsArtinian A (A ⧸ Ring.jacobson A) := isArtinian_of_tower ℂ inferInstance
  let T : Set (Submodule A (A ⧸ Ring.jacobson A)) :=
    {N | ∃ F : Finset (Ideal A), (∀ M ∈ F, M.IsMaximal) ∧
      N = Submodule.map (Ring.jacobson A).mkQ (F.inf id)}
  have hT : T.Nonempty := ⟨_, ∅, by simp, rfl⟩
  obtain ⟨N0, ⟨F0, hF0, rfl⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule A (A ⧸ Ring.jacobson A))).has_min T hT
  have hI0 : F0.inf id ≤ Ring.jacobson A := by
    refine le_sInf fun M hM => ?_
    have hM' : M.IsMaximal := Ideal.isMaximal_def.2 hM
    by_contra hle
    have hF1 : ∀ N ∈ insert M F0, N.IsMaximal := fun N hN => by
      rcases Finset.mem_insert.1 hN with rfl | h
      exacts [hM', hF0 N h]
    have hmem : Submodule.map (Ring.jacobson A).mkQ ((insert M F0).inf id) ∈ T := ⟨insert M F0, hF1, rfl⟩
    have hnlt := hmin _ hmem
    have hle2 : Submodule.map (Ring.jacobson A).mkQ ((insert M F0).inf id) ≤
        Submodule.map (Ring.jacobson A).mkQ (F0.inf id) :=
      Submodule.map_mono (by rw [Finset.inf_insert]; exact inf_le_right)
    have heq : Submodule.map (Ring.jacobson A).mkQ ((insert M F0).inf id) =
        Submodule.map (Ring.jacobson A).mkQ (F0.inf id) := by
      by_contra hne
      exact hnlt (lt_of_le_of_ne hle2 hne)
    have h1 := congrArg (Submodule.comap (Ring.jacobson A).mkQ) heq
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, sup_eq_right.2 (hJF _ hF1),
      sup_eq_right.2 (hJF _ hF0)] at h1
    apply hle
    rw [← h1, Finset.inf_insert]
    exact inf_le_left
  rw [le_antisymm (hJF F0 hF0) hI0]
  exact finset_inf_fg hmax F0 hF0

end OMA.DZ19

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H2_R1.H1 :=
  fun A _ _ hfin hmax => OMA.DZ19.jac_fg A hfin hmax
