import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1
import Mathlib

namespace OMA.Sol_Erdos597_erdos_597_variants_baumgartner_R1_H3

open Cardinal Ordinal

/-- Disjoint selection in any well-ordered type with countable initial segments
and a bijection with a countable copy of itself. -/
theorem select_aux {W : Type} [LinearOrder W] [WellFoundedLT W]
    (hIio : ∀ x : W, (Set.Iio x).Countable) (e : W ≃ ℕ × W) (r : ℕ → W) (S : ℕ → Set W)
    (hS : ∀ i, ¬ (S i).Countable) :
    ∃ c : (ℕ × W) ↪ W, (∀ i x, c (i,x) ∈ S i) ∧ ∀ i j x, r i < c (j,x) := by
  classical
  haveI : Nonempty W := ⟨r 0⟩
  let B : Set W := ⋃ k, Set.Iic (r k)
  have hBc : B.Countable := by
    show (⋃ k, Set.Iic (r k)).Countable
    refine Set.countable_iUnion (fun k => ?_)
    rw [← Set.Iio_insert]
    exact Set.Countable.insert (r k) (hIio (r k))
  let F : (w : W) → ((v : W) → v < w → W) → W := fun w rec =>
    Classical.epsilon (fun z => z ∈ S (e w).1 ∧ z ∉ B ∧ ∀ v (h : v < w), z ≠ rec v h)
  let c' : W → W := WellFounded.fix (C := fun _ => W) (wellFounded_lt (α := W)) F
  have hfix : ∀ w, c' w = F w (fun v _ => c' v) := fun w =>
    WellFounded.fix_eq (C := fun _ => W) (wellFounded_lt (α := W)) F w
  have hspec : ∀ w, c' w ∈ S (e w).1 ∧ c' w ∉ B ∧ ∀ v, v < w → c' w ≠ c' v := by
    intro w
    have hex : ∃ z, z ∈ S (e w).1 ∧ z ∉ B ∧
        ∀ v (h : v < w), z ≠ (fun v (_ : v < w) => c' v) v h := by
      by_contra hne
      apply hS (e w).1
      refine (hBc.union ((hIio w).image c')).mono ?_
      intro z hz
      by_cases hzB : z ∈ B
      · exact Or.inl hzB
      · refine Or.inr ?_
        by_contra hzi
        apply hne
        refine ⟨z, hz, hzB, ?_⟩
        intro v hv hzv
        exact hzi ⟨v, hv, hzv.symm⟩
    have key := Classical.epsilon_spec hex
    rw [hfix w]
    exact key
  have hinj : Function.Injective c' := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hspec b).2.2 a h hab.symm
    · exact (hspec a).2.2 b h hab
  refine ⟨⟨fun p => c' (e.symm p), hinj.comp e.symm.injective⟩, ?_, ?_⟩
  · intro i x
    have h1 := (hspec (e.symm (i, x))).1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  · intro i j x
    have h2 := (hspec (e.symm (j, x))).2.1
    show r i < c' (e.symm (j, x))
    by_contra hle
    apply h2
    show c' (e.symm (j, x)) ∈ ⋃ k, Set.Iic (r k)
    exact Set.mem_iUnion.mpr ⟨i, not_lt.mp hle⟩

/-- The two facts about omega one that the selection needs. -/
theorem omega1_facts :
    (∀ x : (ω_ 1 : Ordinal.{0}).ToType, (Set.Iio x).Countable) ∧
    Nonempty ((ω_ 1 : Ordinal.{0}).ToType ≃ ℕ × (ω_ 1 : Ordinal.{0}).ToType) := by
  have hcard : #((ω_ 1 : Ordinal.{0}).ToType) = ℵ_ 1 := by
    rw [Cardinal.mk_toType, Ordinal.card_omega]
  have hord : (#((ω_ 1 : Ordinal.{0}).ToType)).ord = typeLT ((ω_ 1 : Ordinal.{0}).ToType) := by
    rw [hcard, Cardinal.ord_aleph]
    exact (Ordinal.type_toType _).symm
  refine ⟨fun x => ?_, ?_⟩
  · have h := Cardinal.mk_Iio_lt x hord
    rw [hcard] at h
    exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp h)
  · apply Cardinal.eq.mp
    first
      | (rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, hcard]
         exact (Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph 1)).symm)
      | (simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_uzero, Cardinal.mk_nat, hcard]
         exact (Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph 1)).symm)

end OMA.Sol_Erdos597_erdos_597_variants_baumgartner_R1_H3

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1.H3 := by
  intro r S hS
  obtain ⟨hIio, ⟨e⟩⟩ := OMA.Sol_Erdos597_erdos_597_variants_baumgartner_R1_H3.omega1_facts
  exact OMA.Sol_Erdos597_erdos_597_variants_baumgartner_R1_H3.select_aux hIio e r S hS
