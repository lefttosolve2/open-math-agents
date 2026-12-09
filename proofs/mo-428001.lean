import OMAStatements.S_mo_428001
import Mathlib

open Metric OMA.S_mo_428001

theorem OMA.solution : type_of% @OMA.S_mo_428001.main := by
  intro E _ _ _ _ _ _ _ _ A hA
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hj : Continuous (J (E := E)) := WeakDual.continuous_of_continuous_eval fun f => f.continuous
  obtain ⟨r, hr⟩ := hA.subset_closedBall (0 : E)
  let B := closedBall (0 : E) r
  have hc : closure A ⊆ B := closure_minimal hr isClosed_closedBall
  let K : Set (E × E) := (B ×ˢ closure A) ∩ {p | |p.1| ≤ |p.2|}
  have hb : IsCompact B := isCompact_closedBall 0 r
  have hC : IsCompact (closure A) := hb.of_isClosed_subset isClosed_closure hc
  have hAbs : Continuous (abs : E → E) := continuous_id.sup continuous_neg
  have hrel : IsClosed {p : E × E | |p.1| ≤ |p.2|} := isClosed_le (hAbs.comp continuous_fst) (hAbs.comp continuous_snd)
  have hk : IsCompact K := (hb.prod hC).inter_right hrel
  let F : E × E → WeakDual ℝ (StrongDual ℝ E) := J ∘ Prod.fst
  have hsub : J '' sol A ⊆ F '' K := by
    rintro _ ⟨x, ⟨y, hy, hxy⟩, rfl⟩
    have hy' : ‖y‖ ≤ r := by simpa [mem_closedBall] using hr hy
    have hx' : ‖x‖ ≤ r := (norm_le_norm_of_abs_le_abs hxy).trans hy'
    have hx : x ∈ B := by simpa [B, mem_closedBall] using hx'
    exact ⟨(x,y), ⟨⟨hx, subset_closure hy⟩, hxy⟩, rfl⟩
  have hpre : closure A ⊆ J ⁻¹' closure (J '' A) :=
    closure_minimal (fun a ha => subset_closure (Set.mem_image_of_mem J ha)) (isClosed_closure.preimage hj)
  intro z hz
  obtain ⟨⟨x,y⟩, ⟨⟨_,hy⟩,hxy⟩, rfl⟩ := closure_minimal hsub (hk.image (hj.comp continuous_fst)).isClosed hz
  exact ⟨x, ⟨y, hpre hy, hxy⟩, rfl⟩

