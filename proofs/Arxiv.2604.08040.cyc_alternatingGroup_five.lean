import FormalConjectures.Arxiv.«2604.08040».Conjecture5_5

/-! Shortening by the OpenAI assistant via Codex, based on @givanse’s accepted proof.
Count cyclic subgroups of A₅ via their underlying sets: the kernel counts the 32 distinct sets
of powers of elements (exponents below each element's order, read off its cycle type). The
original finite certificate (cyclic subgroups as sets of powers) is credited to @ldy985. -/

open Finset

theorem OMA.solution : type_of% @Arxiv.«2604.08040».cyc_alternatingGroup_five := by
  have h : #(univ.image fun g : alternatingGroup (Fin 5) => (range g.1.cycleType.lcm).image (g ^ ·)) = 32 := by
    decide +kernel
  simp [Equiv.Perm.lcm_cycleType, image_range_orderOf] at h
  change Set.ncard {H : Subgroup _ | _} = _
  rw [← Set.ncard_image_of_injective _ SetLike.coe_injective, ← h, ← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ coe_injective]
  apply congrArg _
  ext
  simp [Subgroup.isCyclic_iff_exists_zpowers_eq_top]
