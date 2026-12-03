import OMAStatements.S_oeis_a005846
import Mathlib

open OMA.S_oeis_a005846

theorem OMA.solution : type_of% @OMA.S_oeis_a005846.main := by
  intro hK A
  let H : Finset ℕ := (Finset.range (A + 1)).image (fun k => k ^ 2 + k)
  have hadm : Admissible H := by
    intro p hp
    haveI := Fact.mk hp
    let f : ZMod p → ZMod p := fun x => x * (x + 1)
    have hni : ¬ Function.Injective f := by
      intro hinj
      have h1 : f 0 = f (-1) := by simp [f]
      have := hinj h1
      have h2 : (1 : ZMod p) = 0 := by linear_combination this
      exact one_ne_zero h2
    have hns : ¬ Function.Surjective f := fun hs => hni (Finite.injective_iff_surjective.mpr hs)
    obtain ⟨c, hc⟩ : ∃ c, ∀ x, f x ≠ c := by
      by_contra hcon
      push_neg at hcon
      exact hns hcon
    refine ⟨(-c : ZMod p).val, fun h hh => ?_⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
    intro hd
    have h0 : (((-c : ZMod p).val + (k ^ 2 + k) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [ZMod.natCast_zmod_val] at h0
    apply hc (k : ZMod p)
    simp only [f]
    linear_combination h0
  obtain ⟨n, hn⟩ := (hK H hadm).nonempty
  refine ⟨n, fun k hk => ?_⟩
  have := hn (k ^ 2 + k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
  rwa [show n + (k ^ 2 + k) = k ^ 2 + k + n by ring] at this
