import OMAStatements.S_mo_351377
import Mathlib

/-!
If every cocycle `z` is an inflated cocycle `w ∘ π` plus a coboundary, then on an element `k` of
the kernel `z k = w 1 + (a - a) = 0`, because a cocycle vanishes at `1`. Conversely, if a cocycle
`z` vanishes on the kernel, then `z g' = z g + π g • z (g⁻¹ g') = z g` whenever `π g = π g'`, so
`z` factors as `w ∘ π` with `w h = z g` for any preimage `g` of `h`. The cocycle identity of `w`
follows from that of `z`, and `z = w ∘ π` exactly (take `a = 0`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_351377.main := by
  intro G H M _ _ _ _ π hπ
  constructor
  · intro h z hz k hk
    obtain ⟨w, hw, a, ha⟩ := h z hz
    have hw1 : w 1 = 0 := by
      have h1 := hw 1 1
      rw [mul_one, MonoidHom.id_apply, one_smul] at h1
      have h2 : w 1 + 0 = w 1 + w 1 := by
        rw [add_zero]
        exact h1
      exact (add_left_cancel h2).symm
    rw [ha k, hk, hw1, one_smul, sub_self, add_zero]
  · intro h z hz
    have hk : ∀ g g' : G, π g = π g' → z g = z g' := by
      intro g g' hgg
      have h1 : π (g⁻¹ * g') = 1 := by
        rw [map_mul, map_inv, hgg, inv_mul_cancel]
      have h2 := hz g (g⁻¹ * g')
      rw [mul_inv_cancel_left, h z hz _ h1, smul_zero, add_zero] at h2
      exact h2.symm
    refine ⟨fun x => z (Function.surjInv hπ x), ?_, 0, ?_⟩
    · intro x y
      show z (Function.surjInv hπ (x * y)) =
        z (Function.surjInv hπ x) + (MonoidHom.id H) x • z (Function.surjInv hπ y)
      have e : π (Function.surjInv hπ (x * y)) =
          π (Function.surjInv hπ x * Function.surjInv hπ y) := by
        rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
      rw [MonoidHom.id_apply, hk _ _ e,
        hz (Function.surjInv hπ x) (Function.surjInv hπ y), Function.surjInv_eq hπ]
    · intro g
      rw [smul_zero, sub_zero, add_zero]
      exact hk _ _ (Function.surjInv_eq hπ (π g)).symm
