import OMAStatements.S_mo_143998
import Mathlib

/-!
Take an injective envelope `j : Y ⟶ E`. Then `i ≫ j` is again an injective envelope, so `F` maps
both to injective envelopes. Given `f` with `F.map i ≫ f` mono, let `m := kernel.ι f ≫ F.map j`
and `k := cokernel.π m`. Then `(F.map i ≫ F.map j) ≫ k` is mono, hence `k` is mono, so `m = 0`,
so `kernel.ι f = 0` and `f` is mono.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_143998.main := by
  intro C _ D _ _ _ F henv hF X Y i hi
  obtain ⟨E, j, hj⟩ := henv Y
  have hmi : Mono i := hi.1
  have hmj : Mono j := hj.1.1
  have step1 : OMA.S_mo_143998.InjectiveEnvelope (i ≫ j) := by
    refine ⟨⟨mono_comp i j, ?_⟩, hj.2⟩
    intro Z f hf
    rw [Category.assoc] at hf
    exact hj.1.2 _ f (hi.2 _ (j ≫ f) hf)
  have h1 := hF (i ≫ j) step1
  have h2 := hF j hj
  have h1' := h1.1
  rw [F.map_comp] at h1'
  have m1 : Mono (F.map i ≫ F.map j) := h1'.1
  have m2 : Mono (F.map j) := h2.1.1
  refine ⟨mono_of_mono (F.map i) (F.map j), ?_⟩
  intro Z f hf
  let m := kernel.ι f ≫ F.map j
  have hm : Mono m := mono_comp _ _
  have key : Mono ((F.map i ≫ F.map j) ≫ cokernel.π m) := by
    apply Preadditive.mono_of_cancel_zero
    intro W g hg
    have hg' : (g ≫ F.map i ≫ F.map j) ≫ cokernel.π m = 0 := by
      simpa only [Category.assoc] using hg
    have hl := Abelian.monoLift_comp m (g ≫ F.map i ≫ F.map j) hg'
    have hl2 : Abelian.monoLift m (g ≫ F.map i ≫ F.map j) hg' ≫ kernel.ι f = g ≫ F.map i := by
      apply (cancel_mono (F.map j)).mp
      simpa only [Category.assoc] using hl
    apply zero_of_comp_mono (F.map i ≫ f)
    rw [← Category.assoc, ← hl2, Category.assoc, kernel.condition, comp_zero]
  have hk : Mono (cokernel.π m) := h1'.2 _ _ key
  have hm0 : m = 0 := zero_of_comp_mono (cokernel.π m) (cokernel.condition m)
  have hι : kernel.ι f = 0 := zero_of_comp_mono (F.map j) hm0
  exact Preadditive.mono_of_kernel_zero hι
