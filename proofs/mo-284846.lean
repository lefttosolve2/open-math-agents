import OMAStatements.S_mo_284846
import Mathlib

theorem memI284846 {R : Type} [Ring R] (f : R) (m : ℕ) (y : Rᵐᵒᵖ) :
    y ∈ LinearMap.ker (LinearMap.toSpanSingleton Rᵐᵒᵖ Rᵐᵒᵖ (MulOpposite.op (f ^ m))) ↔
      f ^ m * MulOpposite.unop y = 0 := by
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    ← MulOpposite.unop_eq_zero_iff, MulOpposite.unop_mul, MulOpposite.unop_op]

theorem p1_284846 {G : Type} [Group G] (f : MonoidAlgebra ℝ G)
    (h : IsNoetherianRing (MonoidAlgebra ℝ G)ᵐᵒᵖ) :
    ∃ n : ℕ, ∀ m ≥ n, OMA.S_mo_284846.rightAnnihilator (f ^ m) =
      OMA.S_mo_284846.rightAnnihilator (f ^ n) := by
  let I : ℕ →o Submodule (MonoidAlgebra ℝ G)ᵐᵒᵖ (MonoidAlgebra ℝ G)ᵐᵒᵖ :=
    ⟨fun m => LinearMap.ker (LinearMap.toSpanSingleton (MonoidAlgebra ℝ G)ᵐᵒᵖ
      (MonoidAlgebra ℝ G)ᵐᵒᵖ (MulOpposite.op (f ^ m))), by
      intro a b hab y hy
      simp only at hy ⊢
      rw [memI284846] at hy ⊢
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [add_comm, pow_add, mul_assoc, hy, mul_zero]⟩
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.mpr h) I
  refine ⟨n, fun m hm => ?_⟩
  have e := SetLike.ext_iff.mp (hn m hm)
  ext g
  have := e (MulOpposite.op g)
  exact (memI284846 f m (MulOpposite.op g)).symm.trans (this.symm.trans (memI284846 f n _))

theorem p2_284846 {G : Type} [Group G] (f : MonoidAlgebra ℝ G) [Fintype G] (m : ℕ)
    (hm : Fintype.card G ≤ m) :
    OMA.S_mo_284846.rightAnnihilator (f ^ m) =
      OMA.S_mo_284846.rightAnnihilator (f ^ Fintype.card G) := by
  have hfin : Module.finrank ℝ (MonoidAlgebra ℝ G) = Fintype.card G := by
    rw [(MonoidAlgebra.coeffLinearEquiv ℝ).finrank_eq]
    simp
  have key := Module.End.ker_pow_eq_ker_pow_finrank_of_le
    (f := LinearMap.mulLeft ℝ f) (m := m) (hfin ▸ hm)
  rw [hfin, LinearMap.pow_mulLeft, LinearMap.pow_mulLeft] at key
  ext g
  have := SetLike.ext_iff.mp key g
  simpa [OMA.S_mo_284846.rightAnnihilator] using this

theorem OMA.solution : type_of% @OMA.S_mo_284846.main := by
  intro G _ f
  exact ⟨p1_284846 f, fun m hm => p2_284846 f m hm⟩
