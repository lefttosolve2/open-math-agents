import OMAStatements.S_mo_506822
import Mathlib

open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_506822.main := by
  classical
  intro Ψ hΨ
  let K : Set ℝ := Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc
  let U : K → Set ℝ := fun x => Metric.ball (x : ℝ) (Ψ x)
  have hopen : ∀ x : K, IsOpen (U x) := fun _ => Metric.isOpen_ball
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro y hy
    exact mem_iUnion_of_mem (⟨y, hy⟩ : K) (mem_ball_self (hΨ y hy))
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hcover
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hs hz)
    obtain ⟨hxs, hzx⟩ := Set.mem_iUnion.mp hx
    exact mem_iUnion_of_mem (x : ℝ) (mem_iUnion_of_mem (Finset.mem_image_of_mem Subtype.val hxs) hzx)
