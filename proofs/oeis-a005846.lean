import OMAStatements.S_oeis_a005846
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a005846.main := by
  intro hconj A
  have hadm : OMA.S_oeis_a005846.Admissible ((Finset.range (A+1)).image (fun n => n^2+n)) := by
    intro p hp
    have := Fact.mk hp
    let f : ZMod p → ZMod p := fun t => t * (t + 1)
    have hni : ¬ Function.Injective f := by
      intro hinj
      have h1 : f 0 = f (-1) := by simp [f]
      have h2 := hinj h1
      have h3 : (1 : ZMod p) = 0 := by linear_combination h2
      exact one_ne_zero h3
    have hns : ¬ Function.Surjective f := fun hs => hni (Finite.injective_iff_surjective.mpr hs)
    simp only [Function.Surjective, not_forall, not_exists] at hns
    obtain ⟨c, hc⟩ := hns
    refine ⟨(-c).val, ?_⟩
    intro h hh hdvd
    simp only [Finset.mem_image] at hh
    obtain ⟨n, _, rfl⟩ := hh
    apply hc (n : ZMod p)
    have h4 : ((((-c).val + (n^2+n) : ℕ)) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h4
    rw [ZMod.natCast_zmod_val] at h4
    simp only [f]
    linear_combination h4
  obtain ⟨B, hB⟩ := (hconj _ hadm).nonempty
  refine ⟨B, fun n hn => ?_⟩
  have h5 := hB (n^2+n) (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
  rwa [add_comm] at h5
