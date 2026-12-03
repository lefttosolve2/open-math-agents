import OMAStatements.S_arxiv_1803_00416

namespace OMAAux1803

open OMA.S_arxiv_1803_00416

variable {V W : Type}

theorem gen_comm (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    generator G u * generator G v = generator G v * generator G u := by
  have := PresentedGroup.one_of_mem (rels := relations G)
    (x := FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹) ⟨u, v, h, rfl⟩
  simp only [map_mul, map_inv] at this
  exact mul_inv_eq_one.1 this

noncomputable def up {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    ArtinGroup G →* ArtinGroup H :=
  PresentedGroup.toGroup (f := fun v => generator H (f v)) (by
    rintro r ⟨u, v, huv, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.2 (gen_comm H (f.map_adj_iff.2 huv)))

noncomputable def down {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    ArtinGroup H →* ArtinGroup G := by
  classical
  exact PresentedGroup.toGroup
    (f := fun w => if h : ∃ v, f v = w then generator G h.choose else 1) (by
    rintro r ⟨a, b, hab, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    apply mul_inv_eq_one.2
    split_ifs with h1 h2 h2
    · apply gen_comm G
      apply f.map_adj_iff.1
      rw [h1.choose_spec, h2.choose_spec]
      exact hab
    · simp
    · simp
    · simp)

theorem down_gen {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (v : V) :
    down f (generator H (f v)) = generator G v := by
  have hex : ∃ v', f v' = f v := ⟨v, rfl⟩
  unfold down generator
  erw [PresentedGroup.toGroup.of]
  rw [dif_pos hex, f.injective hex.choose_spec]

theorem down_up {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (g : ArtinGroup G) :
    down f (up f g) = g := by
  have : (down f).comp (up f) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro v
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    have : up f (PresentedGroup.of v) = generator H (f v) := PresentedGroup.toGroup.of _
    rw [this, down_gen]
    rfl
  exact DFunLike.congr_fun this g

end OMAAux1803

open OMA.S_arxiv_1803_00416 OMAAux1803 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H f
  have hl : ∀ g, down f (up f g) = g := down_up f
  have hinj : Function.Injective (up f) := Function.LeftInverse.injective hl
  let F : ExtensionVertex G → ExtensionVertex H := fun a =>
    ⟨up f a.1, by
      obtain ⟨v, g, hg⟩ := a.2
      refine ⟨f v, up f g, ?_⟩
      rw [hg, map_mul, map_mul, map_inv]
      congr 2⟩
  have Finj : Function.Injective F := fun a b h =>
    Subtype.ext (hinj (congrArg Subtype.val h))
  refine ⟨⟨⟨F, Finj⟩, fun {a b} => ?_⟩⟩
  show (F a ≠ F b ∧ Commute (up f a.1) (up f b.1)) ↔ (a ≠ b ∧ Commute a.1 b.1)
  constructor
  · rintro ⟨hne, hc⟩
    refine ⟨fun h => hne (h ▸ rfl), ?_⟩
    have := hc.map (down f)
    rwa [hl, hl] at this
  · rintro ⟨hne, hc⟩
    exact ⟨fun h => hne (Finj h), hc.map (up f)⟩
