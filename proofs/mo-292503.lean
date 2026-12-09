import OMAStatements.S_mo_292503
import Mathlib

-- Problem: mo-292503
-- Upstream: https://mathoverflow.net/questions/292503
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux292503

open TensorProduct

variable {F : Type} [Field F] {ι : Type}

noncomputable def psi (F : Type) [Field F] {ι : Type} (i j : ι) : (ι → F) ⊗[F] (ι → F) →ₐ[F] F :=
  Algebra.TensorProduct.lift (Pi.evalAlgHom F (fun _ : ι => F) i) (Pi.evalAlgHom F (fun _ : ι => F) j)
    (fun _ _ => Commute.all _ _)

theorem psi_tmul (i j : ι) (x y : ι → F) : psi F i j (x ⊗ₜ[F] y) = x i * y j := by
  simp [psi]

theorem psi_diag (i : ι) (t : (ι → F) ⊗[F] (ι → F)) :
    psi F i i t = (Algebra.TensorProduct.lmul' F (S := ι → F) t) i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [psi_tmul]
  | add a b ha hb => simp [map_add, ha, hb]

theorem fin_dep (t : (ι → F) ⊗[F] (ι → F)) :
    ∃ Φ : Finset (ι → F), ∀ i j : ι, (∀ f ∈ Φ, f i = f j) → psi F i j t = psi F i i t := by
  classical
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun i j _ => by simp⟩
  | tmul x y =>
    refine ⟨{x, y}, fun i j h => ?_⟩
    have := h y (by simp)
    simp [psi_tmul, this]
  | add a b ha hb =>
    obtain ⟨Φ, hΦ⟩ := ha
    obtain ⟨Ψ, hΨ⟩ := hb
    refine ⟨Φ ∪ Ψ, fun i j h => ?_⟩
    rw [map_add, map_add, hΦ i j (fun f hf => h f (Finset.mem_union_left _ hf)),
      hΨ i j (fun f hf => h f (Finset.mem_union_right _ hf))]

theorem unram [Finite F] : Algebra.FormallyUnramified F (ι → F) := by
  have := Fintype.ofFinite F
  have hD : ∀ x : ι → F, KaehlerDifferential.D F (ι → F) x = 0 := by
    intro x
    have hx : x ^ Fintype.card F = x := by
      funext i
      simp [FiniteField.pow_card]
    have h := (KaehlerDifferential.D F (ι → F)).leibniz_pow (a := x) (Fintype.card F)
    rw [hx] at h
    rw [h, ← Nat.cast_smul_eq_nsmul (ι → F)]
    have : ((Fintype.card F : ℕ) : ι → F) = 0 := by
      funext i
      simp
    rw [this, zero_smul]
  have hs : Subsingleton Ω[(ι → F)⁄F] := by
    rw [← Submodule.subsingleton_iff (ι → F), ← subsingleton_iff_bot_eq_top,
      ← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact hD x
  exact ⟨hs⟩

end OMA.Aux292503

open AlgebraicGeometry CategoryTheory TensorProduct OMA.Aux292503 in
theorem OMA.solution : type_of% @OMA.S_mo_292503.main := by
  intro F _ _ ι _
  refine ⟨unram, ?_⟩
  classical
  rw [isOpenImmersion_SpecMap_iff_of_surjective _ (fun x => ⟨1 ⊗ₜ x, by simp⟩)]
  rintro ⟨e, -, he⟩
  obtain ⟨Φ, hΦ⟩ := fin_dep e
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ι => fun f : Φ => (f : ι → F) i)
  have hagree : ∀ f ∈ Φ, f i = f j := fun f hf => congrFun h ⟨f, hf⟩
  have hker : ∀ t : (ι → F) ⊗[F] (ι → F), Algebra.TensorProduct.lmul' F (S := ι → F) t = 0 →
      t ∈ Ideal.span {e} := by
    intro t ht
    rw [← he]
    exact ht
  have he0 : psi F i j e = 0 := by
    rw [hΦ i j hagree, psi_diag]
    have : e ∈ Ideal.span {e} := Ideal.subset_span rfl
    rw [← he] at this
    have h0 : Algebra.TensorProduct.lmul' F (S := ι → F) e = 0 := this
    rw [h0]
    rfl
  let z : (ι → F) ⊗[F] (ι → F) :=
    (Pi.single i 1 : ι → F) ⊗ₜ[F] (1 : ι → F) - (1 : ι → F) ⊗ₜ[F] (Pi.single i 1 : ι → F)
  have hz : z ∈ Ideal.span {e} := hker z (by simp [z])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hz
  have h1 : psi F i j z = 0 := by
    rw [← hc, map_mul, he0, mul_zero]
  have h2 : psi F i j z = 1 := by
    simp [z, psi_tmul, hij.symm]
  rw [h2] at h1
  exact one_ne_zero h1
