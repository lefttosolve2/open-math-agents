import OMAStatements.S_mo_197787
import Mathlib

/-!
The statement is false for `k = 3` and `t = 4`, where the integer `t - 2 * k` is `-2`. The
generators of the submodule are the basis vectors of index `n` and of index `-2 - n` for natural
numbers `n`, and none of these indices is `-1`. So the coordinate of index `-1` vanishes on the
submodule. If the quotient were a subsingleton, the basis vector of index `-1` would lie in the
submodule, but its coordinate of index `-1` is `1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by
  intro h
  have hs := h 3 4 (by norm_num) (by norm_num)
  have hmem := (Submodule.Quotient.mk_eq_zero _).mp
    (hs.elim (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ))) 0)
  have hle : ∀ m : ℤ, m ≤ -2 → OMA.S_mo_197787.boundaries m ≤
      LinearMap.ker (Finsupp.lapply (-1 : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ) := by
    intro m hm
    unfold OMA.S_mo_197787.boundaries
    refine Submodule.span_le.mpr ?_
    rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact LinearMap.mem_ker.mpr
        (by rw [Finsupp.lapply_apply, Finsupp.single_apply, if_neg (by omega)])
    · exact LinearMap.mem_ker.mpr
        (by rw [Finsupp.lapply_apply, Finsupp.single_apply, if_neg (by omega)])
  have h0 := hle _ (by norm_num) hmem
  rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0
