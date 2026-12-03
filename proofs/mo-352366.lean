import OMAStatements.S_mo_352366
import Mathlib

/-!
Discrete Helmholtz decomposition. In the Euclidean space on the edges, let K be the subspace of
gradients. Write w = y + z with y in K and z orthogonal to K. Then y is a gradient, and z is
orthogonal to the gradient of the indicator of each vertex, which says exactly that its divergence
vanishes there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352366.main := by
  intro V E _ _ _ _ src tgt w
  let K : Submodule ℝ (EuclideanSpace ℝ E) :=
    { carrier := {x | ∃ ψ : V → ℝ, ∀ e, x e = ψ (tgt e) - ψ (src e)}
      add_mem' := by
        rintro a b ⟨ψ, hψ⟩ ⟨χ, hχ⟩
        exact ⟨ψ + χ, fun e => by simp only [PiLp.add_apply, hψ, hχ, Pi.add_apply]; ring⟩
      zero_mem' := ⟨0, fun e => by simp⟩
      smul_mem' := by
        rintro c a ⟨ψ, hψ⟩
        exact ⟨c • ψ, fun e => by
          simp only [PiLp.smul_apply, hψ, Pi.smul_apply, smul_eq_mul]; ring⟩ }
  have hmem : ∀ x : EuclideanSpace ℝ E,
      (∃ ψ : V → ℝ, ∀ e, x e = ψ (tgt e) - ψ (src e)) → x ∈ K := fun _ hx => hx
  have hmem' : ∀ x : EuclideanSpace ℝ E,
      x ∈ K → (∃ ψ : V → ℝ, ∀ e, x e = ψ (tgt e) - ψ (src e)) := fun _ hx => hx
  obtain ⟨y, hy, z, hz, hyz⟩ := K.exists_add_mem_mem_orthogonal (WithLp.toLp 2 w)
  obtain ⟨ψ, hψ⟩ := hmem' y hy
  refine ⟨fun e => z e, OMA.S_mo_352366.grad src tgt ψ, ?_, ⟨ψ, rfl⟩, ?_⟩
  · intro v0
    have h0 := (Submodule.mem_orthogonal K z).1 hz
      (WithLp.toLp 2 (fun e => (if tgt e = v0 then (1:ℝ) else 0) - (if src e = v0 then 1 else 0)))
      (hmem _ ⟨fun v => if v = v0 then 1 else 0, fun e => by simp⟩)
    rw [PiLp.inner_apply] at h0
    simp only [RCLike.inner_apply, conj_trivial] at h0
    rw [← h0, OMA.S_mo_352366.div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs <;> ring
  · funext e
    have h := congrArg (fun x : EuclideanSpace ℝ E => x e) hyz
    simp only [PiLp.add_apply, hψ] at h
    simp only [Pi.add_apply, OMA.S_mo_352366.grad]
    linarith
