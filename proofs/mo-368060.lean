import OMAStatements.S_mo_368060
import Mathlib

open Filter Topology

private theorem coeff_vanish {m : ℕ} (α : Fin m → ℂ)
    (ha : Function.Injective α) (hn : ∀ i, ‖α i‖ = 1)
    (s : Finset (Fin m)) (c : Fin m → ℂ)
    (h : Tendsto (fun n : ℕ => ∑ j ∈ s, c j * α j ^ n) atTop (𝓝 0)) :
    ∀ i ∈ s, c i = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s has ih =>
    have ht := ((h.comp (tendsto_add_atTop_nat 1)).sub (tendsto_const_nhds (x := α a) |>.mul h))
    rw [mul_zero, sub_zero] at ht
    have hc : ∀ j ∈ s, c j = 0 := fun j hj =>
      (mul_eq_zero.mp (ih (fun j => c j * (α j - α a)) (by
        convert ht using 1
        ext n
        simp only [Function.comp, Finset.sum_insert has]
        rw [mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib,
          show c a * α a ^ (n + 1) - α a * (c a * α a ^ n) = 0 by ring, zero_add]
        exact Finset.sum_congr rfl fun j _ => by ring) j hj)).resolve_right
        (sub_ne_zero.mpr fun he => has (ha he ▸ hj))
    have hs : Tendsto (fun n : ℕ => c a * α a ^ n) atTop (𝓝 0) := by
      convert h using 1
      ext n
      rw [Finset.sum_insert has, Finset.sum_eq_zero fun j hj => by rw [hc j hj, zero_mul], add_zero]
    have hnorm : Tendsto (fun _ : ℕ => ‖c a‖) atTop (𝓝 0) := by
      simpa [norm_mul, norm_pow, hn] using hs.norm
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    exacts [norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm), hc i hi]

theorem OMA.solution : type_of% @OMA.S_mo_368060.main :=
  fun _ c α ha hn ⟨i, hi⟩ h => hi (coeff_vanish α ha hn Finset.univ c h i (Finset.mem_univ i))
