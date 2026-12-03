import OMAStatements.S_arxiv_2501_03025

namespace OMA.X_arxiv_2501_03025

open scoped InnerProductSpace
open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector orthogonal to a spanning set is zero. -/
theorem orth_zero (S : Set E) (hS : Submodule.span ℝ S = ⊤) (v : E)
    (h : ∀ s ∈ S, ⟪v, s⟫_ℝ = 0) : v = 0 := by
  have hall : ∀ w ∈ Submodule.span ℝ S, ⟪v, w⟫_ℝ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  have := hall v (by rw [hS]; exact Submodule.mem_top)
  exact inner_self_eq_zero.1 this

/-- Transporting a basis drawn from a spanning set along an inner-product-preserving bijection. -/
theorem transport [FiniteDimensional ℝ E] (A B : Set E) (hB : Submodule.span ℝ B = ⊤)
    (t : Set E) (ht : t ⊆ A) (bA : Basis t ℝ E) (hbA : ⇑bA = Subtype.val) [Fintype t]
    (gA : A → E) (qB : B → E) (hpres : ∀ (a : A) (b : B), ⟪(a : E), (b : E)⟫_ℝ = ⟪gA a, qB b⟫_ℝ) :
    LinearIndependent ℝ (fun x : t => gA ⟨x.1, ht x.2⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hv : ∑ i, c i • (i : E) = 0 := by
    apply orth_zero B hB
    intro s hs
    rw [sum_inner]
    have : ∀ i : t, ⟪c i • (i : E), s⟫_ℝ = ⟪c i • gA ⟨i.1, ht i.2⟩, qB ⟨s, hs⟩⟫_ℝ := by
      intro i
      rw [inner_smul_left, inner_smul_left, hpres ⟨i.1, ht i.2⟩ ⟨s, hs⟩]
    simp only [this, ← sum_inner, hc, inner_zero_left]
  have hli := bA.linearIndependent
  rw [hbA, Fintype.linearIndependent_iff] at hli
  exact hli c hv

theorem X_main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : ProperCone ℝ E),
    (∀ x : E, x ∈ C → -x ∈ C → x = 0) →
    (interior (C : Set E)).Nonempty →
    ∀ (A B A' B' : Set E), A ⊆ C → A' ⊆ C →
    B ⊆ (PointedCone.dual (innerₗ E) (C : Set E) : Set E) →
    B' ⊆ (PointedCone.dual (innerₗ E) (C : Set E) : Set E) →
    Submodule.span ℝ A = ⊤ → Submodule.span ℝ B = ⊤ →
    ∀ (g : A ≃ A') (q : B ≃ B'),
    (∀ (a : A) (b : B), ⟪(a : E), (b : E)⟫_ℝ = ⟪(g a : E), (q b : E)⟫_ℝ) →
    ∃ G Q : E ≃ₗ[ℝ] E, (∀ a : A, G a = g a) ∧ (∀ b : B, Q b = q b) ∧
      Q.toLinearMap = G.symm.toLinearMap.adjoint := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q hpres
  obtain ⟨tA, htA, hspA, hliA⟩ := exists_linearIndependent ℝ A
  obtain ⟨tB, htB, hspB, hliB⟩ := exists_linearIndependent ℝ B
  let bA : Basis tA ℝ E := Basis.mk hliA (by rw [Subtype.range_coe, hspA, hA])
  let bB : Basis tB ℝ E := Basis.mk hliB (by rw [Subtype.range_coe, hspB, hB])
  let _ : Fintype tA := FiniteDimensional.fintypeBasisIndex bA
  let _ : Fintype tB := FiniteDimensional.fintypeBasisIndex bB
  have hbA : ⇑bA = Subtype.val := Basis.coe_mk _ _
  have hbB : ⇑bB = Subtype.val := Basis.coe_mk _ _
  let gA : A → E := fun a => (g a : E)
  let qB : B → E := fun b => (q b : E)
  have hliG := transport A B hB tA htA bA hbA gA qB hpres
  have hliQ := transport B A hA tB htB bB hbB qB gA
    (fun b a => by rw [real_inner_comm, hpres a b, real_inner_comm])
  let bA' : Basis tA ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' _ hliG (Module.finrank_eq_card_basis bA).symm
  let bB' : Basis tB ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' _ hliQ (Module.finrank_eq_card_basis bB).symm
  let G : E ≃ₗ[ℝ] E := bA.equiv bA' (Equiv.refl _)
  let Q : E ≃ₗ[ℝ] E := bB.equiv bB' (Equiv.refl _)
  have hGi : ∀ i : tA, G (i : E) = g ⟨i.1, htA i.2⟩ := by
    intro i
    have := bA.equiv_apply (b' := bA') (e := Equiv.refl _) i
    rw [hbA] at this
    rw [show G (i : E) = bA.equiv bA' (Equiv.refl _) (i : E) from rfl, this]
    simp [bA', gA]
  have hQj : ∀ j : tB, Q (j : E) = q ⟨j.1, htB j.2⟩ := by
    intro j
    have := bB.equiv_apply (b' := bB') (e := Equiv.refl _) j
    rw [hbB] at this
    rw [show Q (j : E) = bB.equiv bB' (Equiv.refl _) (j : E) from rfl, this]
    simp [bB', qB]
  have hbil : (innerₗ E).compl₁₂ (G : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E) = innerₗ E := by
    refine LinearMap.ext_basis bA bB fun i j => ?_
    simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, LinearEquiv.coe_coe, hbA, hbB]
    rw [hGi, hQj]
    exact (hpres ⟨i.1, htA i.2⟩ ⟨j.1, htB j.2⟩).symm
  have hkey : ∀ x y, ⟪G x, Q y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have := LinearMap.congr_fun₂ hbil x y
    simpa only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, LinearEquiv.coe_coe] using this
  refine ⟨G, Q, fun a => ?_, fun b => ?_, ?_⟩
  · have := orth_zero (Set.range bB') bB'.span_eq (G a - g a) (by
      rintro _ ⟨j, rfl⟩
      have hj : bB' j = Q (j : E) := by rw [hQj]; simp [bB', qB]
      rw [hj, inner_sub_left, hkey, hQj, hpres a ⟨j.1, htB j.2⟩, sub_self])
    exact sub_eq_zero.1 this
  · have := orth_zero (Set.range bA') bA'.span_eq (Q b - q b) (by
      rintro _ ⟨i, rfl⟩
      have hi : bA' i = G (i : E) := by rw [hGi]; simp [bA', gA]
      rw [hi, inner_sub_left, real_inner_comm, hkey, real_inner_comm (G (i : E)), hGi,
        ← hpres ⟨i.1, htA i.2⟩ b, sub_self])
    exact sub_eq_zero.1 this
  · rw [LinearMap.eq_adjoint_iff]
    intro x y
    calc ⟪Q x, y⟫_ℝ = ⟪G (G.symm y), Q x⟫_ℝ := by rw [G.apply_symm_apply, real_inner_comm]
      _ = ⟪G.symm y, x⟫_ℝ := hkey _ _
      _ = ⟪x, G.symm y⟫_ℝ := real_inner_comm _ _

end OMA.X_arxiv_2501_03025

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := OMA.X_arxiv_2501_03025.X_main
