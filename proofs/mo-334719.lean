import OMAStatements.S_mo_334719
import Mathlib

/-!
If B = A U with U an integer unimodular matrix, the two lattices agree since U and its inverse map
integer vectors to integer vectors. Conversely, each column of B lies in the lattice of A, giving an
integer U with B = A U, and symmetrically an integer V with A = B V; cancelling the units A and B
gives U V = 1 and V U = 1 over the reals, hence over the integers.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_334719.main := by
  intro n A B
  have hcast : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ),
      ((Int.castRingHom ℝ).mapMatrix M) *ᵥ (fun i => (z i : ℝ)) = fun i => ((M *ᵥ z) i : ℝ) := by
    intro M z
    ext i
    simp [Matrix.mulVec, dotProduct]
  constructor
  · intro h
    have hcol : ∀ C D : (Matrix (Fin n) (Fin n) ℝ)ˣ,
        OMA.S_mo_334719.lattice C.val = OMA.S_mo_334719.lattice D.val →
        ∃ U : Matrix (Fin n) (Fin n) ℤ, D.val = C.val * (Int.castRingHom ℝ).mapMatrix U := by
      intro C D hCD
      have hmem : ∀ j : Fin n, ∃ u : Fin n → ℤ, C.val *ᵥ (fun i => (u i : ℝ)) = D.val.col j := by
        intro j
        have h1 : D.val *ᵥ (fun i => ((Pi.single j (1 : ℤ) : Fin n → ℤ) i : ℝ)) = D.val.col j := by
          ext k
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have h2 : D.val.col j ∈ OMA.S_mo_334719.lattice C.val := by
          rw [hCD, ← h1]
          exact Set.mem_range_self _
        simp only [OMA.S_mo_334719.lattice, Set.mem_range] at h2
        obtain ⟨u, hu⟩ := h2
        exact ⟨u, hu⟩
      choose u hu using hmem
      refine ⟨Matrix.of fun i j => u j i, ?_⟩
      ext i j
      rw [Matrix.mul_apply, show D.val i j = D.val.col j i from rfl, ← hu j]
      simp [Matrix.mulVec, dotProduct]
    obtain ⟨U, hU⟩ := hcol A B h
    obtain ⟨V, hV⟩ := hcol B A h.symm
    have hcancel : ∀ (C : (Matrix (Fin n) (Fin n) ℝ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ),
        C.val = C.val * X → X = 1 := by
      intro C X hX
      calc X = (↑C⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (C.val * X) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (↑C⁻¹ : Matrix (Fin n) (Fin n) ℝ) * C.val := by rw [← hX]
        _ = 1 := Units.inv_mul C
    have hinj : ∀ M N : Matrix (Fin n) (Fin n) ℤ,
        (Int.castRingHom ℝ).mapMatrix M = (Int.castRingHom ℝ).mapMatrix N → M = N := by
      intro M N hMN
      ext i j
      simpa using Matrix.ext_iff.mpr hMN i j
    have hUV : U * V = 1 := by
      apply hinj
      rw [map_mul, map_one]
      apply hcancel A
      rw [← mul_assoc, ← hU, ← hV]
    have hVU : V * U = 1 := by
      apply hinj
      rw [map_mul, map_one]
      apply hcancel B
      rw [← mul_assoc, ← hV, ← hU]
    exact ⟨⟨U, V, hUV, hVU⟩, hU⟩
  · rintro ⟨U, hB⟩
    ext x
    simp only [OMA.S_mo_334719.lattice, Set.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) *ᵥ z, ?_⟩
      rw [hB, ← Matrix.mulVec_mulVec, hcast, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    · rintro ⟨z, rfl⟩
      refine ⟨(U : Matrix (Fin n) (Fin n) ℤ) *ᵥ z, ?_⟩
      rw [hB, ← Matrix.mulVec_mulVec, hcast]
