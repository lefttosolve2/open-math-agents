import OMAStatements.S_mo_438171
import Mathlib
open OMA.S_mo_438171
theorem OMA.solution : type_of% @OMA.S_mo_438171.main := by
  intro n p hn hp k _ _ _ fan
  constructor
  · rintro ⟨t, ht, -, hr, hs⟩ m
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hs m).trans_ne one_ne_zero)
    exact ⟨b, fun a C hC hm => hr C hC _ hm _ (by rwa [ht])⟩
  intro h
  have : ∀ m, ∃ b, (m = 0 → b = 0) ∧ ∀ a C, C ∈ fan → regular C (m + p • a) → regular C (b + a) := by
    intro m
    by_cases h0 : m = 0
    · exact ⟨0, fun _ => rfl, fun a C _ hm v hv => (mul_nonneg_iff_of_pos_left (c := (p:ℤ)) (by exact_mod_cast hp.pos)).1 (by simpa [h0, map_nsmul, -nsmul_eq_mul] using hm v hv)⟩
    exact (h m).imp fun b hb => ⟨(absurd · h0), hb⟩
  choose f h0 hf using this
  let g (m : M n) : M n := f (fun i => m i % p) + fun i => m i / p
  refine ⟨fun m => Finsupp.single (g m) 1, fun m a b => ?_, by simp [g, ← Pi.zero_def, h0], fun C hC m hm b hb => ?_, fun m => Finsupp.sum_single_index rfl⟩
  · have e : g (m + p • a) = g m + a := by
      simp only [g, add_assoc]
      congr 2 <;> ext <;> simp [Int.add_mul_ediv_left _ _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)]
    simp only [Finsupp.single_apply, e, add_left_inj]
  · obtain rfl := (Finsupp.single_apply_ne_zero.1 hb).1
    have e : m = (fun i => m i % p) + p • fun i => m i / p := by ext; simp [Int.emod_add_mul_ediv]
    rw [e] at hm
    exact hf _ _ C hC hm
