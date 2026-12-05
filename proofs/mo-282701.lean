import OMAStatements.S_mo_282701

open Filter Set OMA.S_mo_282701
open scoped Topology

private theorem minorZero {n m : ℕ} {U : Set (CSpace n)} {F : CSpace n → CSpace m}
    {x : CSpace n} (hx : x ∈ critical n m U F) (rows : Fin n ↪ Fin m) :
    minor F rows x = 0 := by
  unfold minor
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq, LinearMap.ker_eq_bot]
  exact fun h => hx.2 (fun u v hUV => h (congrArg (LinearMap.funLeft ℂ ℂ rows) hUV))

theorem OMA.solution : type_of% @OMA.S_mo_282701.main := by
  intro n m U F _ _ _ h
  apply discreteTopology_iff_singleton_mem_nhds.mpr
  intro x
  obtain ⟨rows, D, hD⟩ := h x.val x.property
  let g (y : CSpace n) (i : Fin n) := minor F (rows i) y
  have hg (y : critical n m U F) : g y.val = 0 :=
    funext fun i => minorZero y.property (rows i)
  have hl : ∀ᶠ y in 𝓝 x.val, hD.localInverse g D x.val (g y) = y :=
    hD.eventually_left_inverse
  have hsub := (continuous_subtype_val.tendsto x).eventually hl
  apply hsub.mono
  intro y hy
  apply Set.mem_singleton_iff.mpr
  apply Subtype.ext
  calc
    y.val = hD.localInverse g D x.val (g y.val) := hy.symm
    _ = hD.localInverse g D x.val (g x.val) := by rw [hg y, hg x]
    _ = x.val := hD.localInverse_apply_image
