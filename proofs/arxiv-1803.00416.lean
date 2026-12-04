import OMAStatements.S_arxiv_1803_00416

namespace OMA.X_arxiv_1803_00416

open OMA.S_arxiv_1803_00416

lemma generator_commute {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    Commute (generator G u) (generator G v) := by
  have hr : FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹ ∈
      relations G := ⟨u, v, h, rfl⟩
  have he := PresentedGroup.mk_eq_mk_of_mul_inv_mem hr
  change generator G u * generator G v = generator G v * generator G u
  simpa only [map_mul, generator, PresentedGroup.of] using he

def fromGenerators {V A : Type} [Group A] (G : SimpleGraph V) (f : V → A)
    (h : ∀ u v, G.Adj u v → Commute (f u) (f v)) : ArtinGroup G →* A :=
  PresentedGroup.toGroup (f := f) (by
    rintro _ ⟨u, v, huv, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [(h u v huv).eq, mul_inv_cancel])

lemma fromGenerators_apply {V A : Type} [Group A] (G : SimpleGraph V) (f : V → A)
    (h : ∀ u v, G.Adj u v → Commute (f u) (f v)) (v : V) :
    fromGenerators G f h (generator G v) = f v :=
  PresentedGroup.toGroup.of _

noncomputable def collapse {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (w : W) : ArtinGroup G := by
  classical
  exact if hw : w ∈ Set.range e then generator G (Classical.choose hw) else 1

lemma collapse_image {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (v : V) : collapse e (e v) = generator G v := by
  classical
  have hv : e v ∈ Set.range e := ⟨v, rfl⟩
  rw [collapse, dif_pos hv, e.injective (Classical.choose_spec hv)]

lemma collapse_commute {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (u v : W) (h : H.Adj u v) : Commute (collapse e u) (collapse e v) := by
  classical
  by_cases hu : u ∈ Set.range e <;> by_cases hv : v ∈ Set.range e
  · simp only [collapse, dif_pos hu, dif_pos hv]
    apply generator_commute
    apply e.map_rel_iff.mp
    simpa only [Classical.choose_spec hu, Classical.choose_spec hv] using h
  all_goals simp [collapse, hu, hv]

end OMA.X_arxiv_1803_00416

open OMA.S_arxiv_1803_00416 OMA.X_arxiv_1803_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H e
  let f := fromGenerators G (fun v => generator H (e v))
    (fun _ _ hv => generator_commute (e.map_rel_iff.mpr hv))
  let r := fromGenerators H (collapse e) (collapse_commute e)
  have hleft : r.comp f = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro v
    change r (f (generator G v)) = generator G v
    dsimp only [f, r]
    rw [fromGenerators_apply, fromGenerators_apply, collapse_image]
  have hf : Function.Injective f := by
    apply Function.LeftInverse.injective (g := r)
    intro x
    exact DFunLike.congr_fun hleft x
  let q (x : ExtensionVertex G) : ExtensionVertex H :=
    ⟨f x.val, by
      obtain ⟨v, g, hg⟩ := x.property
      refine ⟨e v, f g, ?_⟩
      rw [hg, map_mul, map_mul, map_inv]
      congr 1⟩
  have hq : Function.Injective q := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  refine ⟨{ toFun := q, inj' := hq, map_rel_iff' := ?_ }⟩
  intro a b
  change (q a ≠ q b ∧ Commute (f a.val) (f b.val)) ↔ (a ≠ b ∧ Commute a.val b.val)
  refine and_congr (not_congr hq.eq_iff) ⟨fun h => hf ?_, fun h => h.map f⟩
  simpa only [map_mul] using h.eq
