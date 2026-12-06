import OMAStatements.S_mo_235646
import Mathlib

/-!
# Proof of mo-235646

Proves automorphism lifting through a direct factor via `MulEquiv.prodCongr`,
verifies surjectivity and characteristic kernel (`2 • y` characterization) of
`reduceSecond`, and rules out swapping the quotient coordinates via `2 • x ≠ 0`
at `x = (0, 1)`.
-/

open OMA.S_mo_235646

theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B _ _ ψ
    exact ⟨MulEquiv.prodCongr (MulEquiv.refl A) ψ, fun _ => rfl⟩
  · rintro ⟨a, b⟩
    have h2 : ∀ y : ZMod 2, ∃ z : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) z = y := by
      decide
    obtain ⟨z, hz⟩ := h2 b
    refine ⟨(a, z), ?_⟩
    ext
    · rfl
    · simpa [reduceSecond] using hz
  · refine ⟨fun e => ?_⟩
    ext ⟨a, b⟩
    have hmem : ∀ x : ZMod 2 × ZMod 4,
        x ∈ reduceSecond.ker ↔ ∃ y : ZMod 2 × ZMod 4, x = 2 • y := by
      decide
    rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, hmem, hmem]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨e.symm y, ?_⟩
      rw [← map_nsmul, ← hy]
      exact (e.symm_apply_apply (a, b)).symm
    · rintro ⟨y, hy⟩
      refine ⟨e y, ?_⟩
      rw [← map_nsmul]
      exact congrArg e hy
  · rintro ⟨φ, hφ⟩
    have hswap := hφ (0, 1)
    have h2_eq : (reduceSecond (φ (0, 1))).2 = 0 := by
      rw [hswap]
      decide
    have h2_kill : ∀ z : ZMod 2 × ZMod 4, (reduceSecond z).2 = 0 → 2 • z = 0 := by
      decide
    have hkill : 2 • φ (0, 1) = 0 := h2_kill (φ (0, 1)) h2_eq
    have hpull : φ (2 • (0, 1)) = 0 := by rw [map_nsmul, hkill]
    have hinj : (2 • (0, 1) : ZMod 2 × ZMod 4) = 0 := φ.injective (by rw [hpull, map_zero])
    exact absurd hinj (by decide)
