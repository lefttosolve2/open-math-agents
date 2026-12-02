import OMAStatements.S_arxiv_2506_09285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09285.main := by
  intro K A B _ _ _ _ _ n hn
  have key : ∀ f : A →ₐ[K] A,
      (Function.Injective (f.mapMatrix : Matrix (Fin n) (Fin n) A →ₐ[K] _) →
        Function.Injective f) ∧
      (Function.Surjective (f.mapMatrix : Matrix (Fin n) (Fin n) A →ₐ[K] _) →
        Function.Surjective f) := by
    intro f
    refine ⟨fun h a b hab => ?_, fun h a => ?_⟩
    · have : (f.mapMatrix : Matrix (Fin n) (Fin n) A →ₐ[K] _) (Matrix.diagonal fun _ => a) =
          f.mapMatrix (Matrix.diagonal fun _ => b) := by
        ext i j
        simp [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs <;> simp [hab]
      have h2 := congrArg (fun M => M ⟨0, hn⟩ ⟨0, hn⟩) (h this)
      simpa using h2
    · obtain ⟨M, hM⟩ := h (Matrix.diagonal fun _ => a)
      refine ⟨M ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
      have h2 := congrArg (fun M => M ⟨0, hn⟩ ⟨0, hn⟩) hM
      simpa [AlgHom.mapMatrix_apply, Matrix.map_apply] using h2
  have hpm : ∀ (f : A →ₐ[K] A) (g : B →ₐ[K] B) (x : A × B), f.prodMap g x = (f x.1, g x.2) :=
    fun _ _ _ => rfl
  have keyP : ∀ f : A →ₐ[K] A,
      (Function.Injective (f.prodMap (AlgHom.id K B)) → Function.Injective f) ∧
      (Function.Surjective (f.prodMap (AlgHom.id K B)) → Function.Surjective f) := by
    intro f
    refine ⟨fun h a b hab => ?_, fun h a => ?_⟩
    · have := @h (a, 0) (b, 0) (by simp [hpm, hab])
      simpa using congrArg Prod.fst this
    · obtain ⟨x, hx⟩ := h (a, 0)
      exact ⟨x.1, by simpa [hpm] using congrArg Prod.fst hx⟩
  have keyQ : ∀ g : B →ₐ[K] B,
      (Function.Injective ((AlgHom.id K A).prodMap g) → Function.Injective g) ∧
      (Function.Surjective ((AlgHom.id K A).prodMap g) → Function.Surjective g) := by
    intro g
    refine ⟨fun h a b hab => ?_, fun h a => ?_⟩
    · have := @h (0, a) (0, b) (by simp [hpm, hab])
      simpa using congrArg Prod.snd this
    · obtain ⟨x, hx⟩ := h (0, a)
      exact ⟨x.2, by simpa [hpm] using congrArg Prod.snd hx⟩
  refine ⟨fun hD f => ?_, fun hD f hf => ?_, fun hD => ⟨fun f => ?_, fun g => ?_⟩,
    fun hD => ⟨fun f hf => ?_, fun g hg => ?_⟩⟩
  · have := hD f.mapMatrix
    exact ⟨(key f).1 this.1, (key f).2 this.2⟩
  · refine (key f).2 (hD f.mapMatrix ?_)
    intro M N hMN
    ext i j
    have := congrArg (fun P => P i j) hMN
    exact hf (by simpa [AlgHom.mapMatrix_apply, Matrix.map_apply] using this)
  · have := hD (f.prodMap (AlgHom.id K B))
    exact ⟨(keyP f).1 this.1, (keyP f).2 this.2⟩
  · have := hD ((AlgHom.id K A).prodMap g)
    exact ⟨(keyQ g).1 this.1, (keyQ g).2 this.2⟩
  · refine (keyP f).2 (hD _ ?_)
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [hpm, AlgHom.coe_id, id_eq, Prod.mk.injEq] at h
    rw [hf h.1, h.2]
  · refine (keyQ g).2 (hD _ ?_)
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    simp only [hpm, AlgHom.coe_id, id_eq, Prod.mk.injEq] at h
    rw [h.1, hg h.2]
