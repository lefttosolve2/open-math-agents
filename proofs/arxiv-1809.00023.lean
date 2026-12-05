import OMAStatements.S_arxiv_1809_00023
import Mathlib

open OMA.S_arxiv_1809_00023

theorem OMA.L00023.fg_single {H : Type*} [Group H] (g : H) : (Subgroup.closure {g}).FG :=
  ⟨{g}, by simp⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_00023.main := by
  intro G _ f
  constructor
  · refine ⟨Subtype.val_injective, ?_⟩
    intro a
    refine ⟨⟨a, ⟨{ sub := fun i => Subgroup.closure {a.1 i}
                   fg := fun i => OMA.L00023.fg_single _
                   map_mem := ?_ }, fun i => Subgroup.subset_closure rfl⟩⟩, rfl⟩
    intro i g hg
    have h1 : f i g ∈ (Subgroup.closure {a.1 (i + 1)}).map (f i) := ⟨g, hg, rfl⟩
    rw [MonoidHom.map_closure, Set.image_singleton, a.2 i] at h1
    exact h1
  · rintro H J a b ha hb ⟨x, hx⟩
    refine ⟨{ sub := fun i => H.sub i ⊔ J.sub i ⊔ Subgroup.closure {x i}
              fg := fun i => ((H.fg i).sup (J.fg i)).sup (OMA.L00023.fg_single _)
              map_mem := ?_ }, fun i => le_sup_left.trans le_sup_left,
            fun i => le_sup_right.trans le_sup_left, x,
            fun i => (le_sup_right : Subgroup.closure {x i} ≤ _) (Subgroup.subset_closure rfl), hx⟩
    intro i g hg
    have hle : H.sub (i + 1) ⊔ J.sub (i + 1) ⊔ Subgroup.closure {x (i + 1)} ≤
        (H.sub i ⊔ J.sub i ⊔ Subgroup.closure {x i}).comap (f i) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · intro g hg
        exact (le_sup_left.trans le_sup_left : H.sub i ≤ _) (H.map_mem i hg)
      · intro g hg
        exact (le_sup_right.trans le_sup_left : J.sub i ≤ _) (J.map_mem i hg)
      · rw [Subgroup.closure_le, Set.singleton_subset_iff]
        rw [SetLike.mem_coe, Subgroup.mem_comap]
        have e : f i (x (i + 1)) = (b i)⁻¹ * (x i * a i) := by
          rw [hx i]; group
        rw [e]
        refine Subgroup.mul_mem _ (Subgroup.inv_mem _ ?_) (Subgroup.mul_mem _ ?_ ?_)
        · exact (le_sup_right.trans le_sup_left : J.sub i ≤ _) (hb i)
        · exact (le_sup_right : Subgroup.closure {x i} ≤ _) (Subgroup.subset_closure rfl)
        · exact (le_sup_left.trans le_sup_left : H.sub i ≤ _) (ha i)
    exact hle hg
