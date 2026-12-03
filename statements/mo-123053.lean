import Mathlib

namespace OMA.S_mo_123053

noncomputable def tensorRingAlg (R : Type) [CommRing R] :
    (n : ℕ) → (F : Fin n → Type) → [∀ i, Ring (F i)] → [∀ i, Algebra R (F i)] →
      Σ (T : Type), PLift (Σ' (r : Ring T), @Algebra R T _ r.toSemiring)
  | 0, _, _, _ => ⟨R, ⟨⟨inferInstance, inferInstance⟩⟩⟩
  | n + 1, F, _, _ =>
      let ih := tensorRingAlg R n (fun i => F i.succ)
      let _ : Ring ih.1 := ih.2.down.1
      let _ : Algebra R ih.1 := ih.2.down.2
      ⟨TensorProduct R (F 0) ih.1, ⟨⟨inferInstance, inferInstance⟩⟩⟩

noncomputable def TensorProdList (R : Type) [CommRing R]
    (n : ℕ) (F : Fin n → Type) [∀ i, Ring (F i)] [∀ i, Algebra R (F i)] : Type :=
  (tensorRingAlg R n F).1

noncomputable instance instRingTensorProdList (R : Type) [CommRing R]
    (n : ℕ) (F : Fin n → Type) [∀ i, Ring (F i)] [∀ i, Algebra R (F i)] :
    Ring (TensorProdList R n F) :=
  (tensorRingAlg R n F).2.down.1

noncomputable instance instAlgebraTensorProdList (R : Type) [CommRing R]
    (n : ℕ) (F : Fin n → Type) [∀ i, Ring (F i)] [∀ i, Algebra R (F i)] :
    Algebra R (TensorProdList R n F) :=
  (tensorRingAlg R n F).2.down.2

theorem main :
    ∀ (k : Type) [Field k] [PerfectField k] (A : Type) [CommRing A]
      [HopfAlgebra (Polynomial k) A] [Coalgebra.IsCocomm (Polynomial k) A]
      [Module.Free (Polynomial k) A] [Module.Finite (Polynomial k) A]
      (𝒜 : ℕ → Submodule (Polynomial k) A),
      GradedAlgebra 𝒜 →
      𝒜 0 = Submodule.span (Polynomial k) {1} →
      (∀ n > 0, ∀ a ∈ 𝒜 n, Coalgebra.counit (R := Polynomial k) a = 0) →
      (∀ n, ∀ a ∈ 𝒜 n, HopfAlgebra.antipode (R := Polynomial k) a ∈ 𝒜 n) →
      (∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := Polynomial k) a ∈
        ⨆ p : Fin (n + 1),
          LinearMap.range (TensorProduct.map (𝒜 p.1).subtype (𝒜 (n - p.1)).subtype)) →
      ∃ (n : ℕ) (F : Fin n → Type) (_ : ∀ i, Ring (F i))
        (_ : ∀ i, HopfAlgebra (Polynomial k) (F i)),
        Nonempty (A ≃ₐ[Polynomial k] TensorProdList (Polynomial k) n F) ∧
        ∀ i, ∃ g : F i, Algebra.adjoin (Polynomial k) {g} = ⊤ := by sorry

end OMA.S_mo_123053
