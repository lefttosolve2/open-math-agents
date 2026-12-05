import OMAStatements.S_mo_403809
import Mathlib

open Tropical Filter Topology
open OMA.S_mo_403809

section
variable {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A] [Semiring S]

def OMA.G (f : A → S) : WithTop A → S := fun w => WithTop.recTopCoe 0 f w

theorem OMA.G_top (f : A → S) : OMA.G f ⊤ = 0 := rfl

theorem OMA.G_coe (f : A → S) (a : A) : OMA.G f (a : WithTop A) = f a := rfl

theorem OMA.exists_hom (f : A → S) (h : Admissible f) :
    ∃ F : Tropical (WithTop A) →+* S, ∀ x, F x = OMA.G f (untrop x) := by
  obtain ⟨h0, hmul, hadd⟩ := h
  refine ⟨{ toFun := fun x => OMA.G f (untrop x)
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, fun x => rfl⟩
  · show OMA.G f (untrop (1 : Tropical (WithTop A))) = 1
    rw [untrop_one, ← WithTop.coe_zero, OMA.G_coe, h0]
  · intro x y
    show OMA.G f (untrop (x * y)) = OMA.G f (untrop x) * OMA.G f (untrop y)
    rw [untrop_mul]
    generalize untrop x = u
    generalize untrop y = v
    induction u using WithTop.recTopCoe with
    | top => rw [WithTop.top_add, OMA.G_top, zero_mul]
    | coe a =>
      induction v using WithTop.recTopCoe with
      | top => rw [WithTop.add_top, OMA.G_top, mul_zero]
      | coe b => rw [← WithTop.coe_add, OMA.G_coe, OMA.G_coe, OMA.G_coe, hmul]
  · show OMA.G f (untrop (0 : Tropical (WithTop A))) = 0
    rw [untrop_zero, OMA.G_top]
  · intro x y
    show OMA.G f (untrop (x + y)) = OMA.G f (untrop x) + OMA.G f (untrop y)
    rw [untrop_add]
    generalize untrop x = u
    generalize untrop y = v
    induction u using WithTop.recTopCoe with
    | top => rw [min_eq_right le_top, OMA.G_top, zero_add]
    | coe a =>
      induction v using WithTop.recTopCoe with
      | top => rw [min_eq_left le_top, OMA.G_top, add_zero]
      | coe b =>
        rw [← WithTop.coe_min, OMA.G_coe, OMA.G_coe, OMA.G_coe]
        rcases le_total a b with hab | hab
        · rw [min_eq_left hab, hadd a b hab]
        · rw [min_eq_right hab, add_comm, hadd b a hab]

theorem OMA.hom_unique (f : A → S) (F F' : Tropical (WithTop A) →+* S)
    (h : ∀ a : A, F (trop (a : WithTop A)) = f a)
    (h' : ∀ a : A, F' (trop (a : WithTop A)) = f a) : F = F' := by
  ext x
  rw [← trop_untrop x]
  generalize untrop x = u
  induction u using WithTop.recTopCoe with
  | top => rw [trop_top, map_zero, map_zero]
  | coe a => rw [h, h']

theorem OMA.adm_of_hom (f : A → S) (F : Tropical (WithTop A) →+* S)
    (h : ∀ a : A, F (trop (a : WithTop A)) = f a) : Admissible f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h, WithTop.coe_zero, trop_zero, map_one]
  · intro a b
    rw [← h, ← h, ← h, WithTop.coe_add, trop_add, map_mul]
  · intro a b hab
    rw [← h, ← h, ← map_add, ← trop_min, ← WithTop.coe_min, min_eq_left hab]

end

theorem OMA.solution : type_of% @OMA.S_mo_403809.main := by
  intro A S _ _ _ _ _ _ _ _ f
  have hGF : ∀ F : Tropical (WithTop A) →+* S, (∀ x, F x = OMA.G f (untrop x)) →
      ∀ a : A, F (trop (a : WithTop A)) = f a :=
    fun F hF a => by rw [hF, untrop_trop, OMA.G_coe]
  constructor
  · constructor
    · intro h
      obtain ⟨F, hF⟩ := OMA.exists_hom f h
      exact ⟨F, hGF F hF, fun F' hF' => OMA.hom_unique f F' F hF' (hGF F hF)⟩
    · rintro ⟨F, hF, -⟩
      exact OMA.adm_of_hom f F hF
  · constructor
    · rintro ⟨h, hc, ht⟩
      obtain ⟨F, hF⟩ := OMA.exists_hom f h
      refine ⟨F, ⟨hGF F hF, ?_⟩, fun F' hF' => OMA.hom_unique f F' F hF'.1 (hGF F hF)⟩
      have hfun : (fun x : WithTop A => F (trop x)) = OMA.G f := by
        funext x
        rw [hF, untrop_trop]
      rw [hfun, continuous_iff_continuousAt]
      intro w
      induction w using WithTop.recTopCoe with
      | top =>
        show Tendsto (OMA.G f) (𝓝 ⊤) (𝓝 (OMA.G f ⊤))
        rw [OMA.G_top]
        intro V hV
        have h1 : f ⁻¹' V ∈ atTop := ht hV
        obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.1 h1
        show OMA.G f ⁻¹' V ∈ 𝓝 (⊤ : WithTop A)
        refine mem_of_superset (Ioi_mem_nhds (WithTop.coe_lt_top a)) ?_
        intro w hw
        induction w using WithTop.recTopCoe with
        | top =>
          show (0 : S) ∈ V
          exact mem_of_mem_nhds hV
        | coe b =>
          show f b ∈ V
          exact ha b (le_of_lt (WithTop.coe_lt_coe.1 hw))
      | coe a =>
        show Tendsto (OMA.G f) (𝓝 (a : WithTop A)) (𝓝 (f a))
        rw [WithTop.nhds_coe, tendsto_map'_iff]
        exact hc.continuousAt
    · rintro ⟨F, ⟨hF, hcont⟩, -⟩
      refine ⟨OMA.adm_of_hom f F hF, ?_, ?_⟩
      · have h4 : Continuous (fun a : A => F (trop (a : WithTop A))) :=
          hcont.comp WithTop.continuous_coe
        exact h4.congr hF
      · have h3 : Tendsto (fun a : A => F (trop (a : WithTop A))) atTop
            (𝓝 (F (trop (⊤ : WithTop A)))) :=
          (hcont.tendsto ⊤).comp WithTop.tendsto_coe_atTop
        rw [trop_top, map_zero] at h3
        exact h3.congr hF
