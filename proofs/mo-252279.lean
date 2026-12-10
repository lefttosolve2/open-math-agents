import OMAStatements.S_mo_252279

/-!
# Proof of MathOverflow 252279: Quantum Schur-Weyl duality for quantum affine algebras of other types

We prove all four parts of `OMA.S_mo_252279.main`:
1. Verification of the quadratic, braid, and far-commutativity relations for Jimbo's
   `R`-matrix operators `jimboCheckR q m n i` on `TensorSpace m n = (Fin m → Fin n) →₀ ℚ`,
   inducing the Type A Schur-Weyl representation `HeckeAlg q m →ₐ[ℚ] Module.End ℚ (TensorSpace m n)`.
2. Explicit polynomial-ring verification of Chari-Pressley Baxterization for any Hecke
   pair `(R₁, R₂)` in any `ℚ`-algebra `A`.
3. Concrete `U_q(sl_2)` commutant on `(ℚ^2)^{⊗ 2}`: `jimboCheckR q 2 2 0` commutes with
   `uqsl2DeltaE q` and `uqsl2DeltaF q` on all four basis vectors.
4. Type B/C/D Brauer/BMW contrast on `(ℚ^3)^{⊗ 2}`: `orthoE^2 = 3 • orthoE`,
   `orthoE * swap3 = orthoE = swap3 * orthoE`, and linear independence of
   `{1, swap3, orthoE}` via basis evaluation at `e_{(0,1)}` and `e_{(0,0)}`.
-/

namespace OMA.P_mo_252279

open OMA.S_mo_252279

/-! ### Section 1: Part (1) — Jimbo `R`-matrix relations & Hecke algebra action -/

private lemma swapIdx_involutive {m n : ℕ} (i : Fin (m - 1)) (a : Fin m → Fin n) :
    swapIdx i (swapIdx i a) = a := by
  ext k
  simp [swapIdx, Function.comp_apply]

private lemma swapIdx_left {m n : ℕ} (i : Fin (m - 1)) (a : Fin m → Fin n) :
    swapIdx i a ⟨i.1, by omega⟩ = a ⟨i.1 + 1, by omega⟩ := by
  simp [swapIdx, Equiv.swap_apply_left]

private lemma swapIdx_right {m n : ℕ} (i : Fin (m - 1)) (a : Fin m → Fin n) :
    swapIdx i a ⟨i.1 + 1, by omega⟩ = a ⟨i.1, by omega⟩ := by
  simp [swapIdx, Equiv.swap_apply_right]

private lemma swapIdx_of_ne {m n : ℕ} (i : Fin (m - 1)) (a : Fin m → Fin n) (k : Fin m)
    (hk0 : k.1 ≠ i.1) (hk1 : k.1 ≠ i.1 + 1) :
    swapIdx i a k = a k := by
  have h0 : k ≠ ⟨i.1, by omega⟩ := fun h => hk0 (congrArg Fin.val h)
  have h1 : k ≠ ⟨i.1 + 1, by omega⟩ := fun h => hk1 (congrArg Fin.val h)
  simp [swapIdx, Equiv.swap_apply_of_ne_of_ne h0 h1]

private lemma jimboCheckR_single (q : ℚ) (m n : ℕ) (i : Fin (m - 1))
    (a : Fin m → Fin n) (r : ℚ) :
    jimboCheckR q m n i (Finsupp.single a r) =
      r • (if a ⟨i.1, by omega⟩ = a ⟨i.1 + 1, by omega⟩ then
            Finsupp.single a q
          else if a ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩ then
            Finsupp.single (swapIdx i a) 1 + Finsupp.single a (q - q⁻¹)
          else
            Finsupp.single (swapIdx i a) 1) := by
  simp [jimboCheckR, Finsupp.lsum_single]

private lemma jimboCheckR_quad (q : ℚ) (hq : q ≠ 0) (m n : ℕ) (i : Fin (m - 1)) :
    jimboCheckR q m n i * jimboCheckR q m n i =
      (q - q⁻¹) • jimboCheckR q m n i + 1 := by
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext_ring
  change jimboCheckR q m n i (jimboCheckR q m n i (Finsupp.single a 1)) =
    (q - q⁻¹) • jimboCheckR q m n i (Finsupp.single a 1) + Finsupp.single a 1
  rw [jimboCheckR_single, one_smul]
  rcases lt_trichotomy (a ⟨i.1, by omega⟩) (a ⟨i.1 + 1, by omega⟩) with hlt | heq | hgt
  · have hne : a ⟨i.1, by omega⟩ ≠ a ⟨i.1 + 1, by omega⟩ := ne_of_lt hlt
    have hgt' : ¬ (a ⟨i.1 + 1, by omega⟩ < a ⟨i.1, by omega⟩) := not_lt_of_gt hlt
    rw [if_neg hne, if_pos hlt, map_add, jimboCheckR_single, jimboCheckR_single,
      one_smul, swapIdx_involutive, swapIdx_left, swapIdx_right,
      if_neg hne.symm, if_neg hgt', if_neg hne, if_pos hlt]
    simp only [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]
    ext b
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  · rw [if_pos heq, jimboCheckR_single, if_pos heq,
      Finsupp.smul_single, Finsupp.smul_single]
    simp only [smul_eq_mul]
    ext b
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs with hba
    · rw [sub_mul, inv_mul_cancel₀ hq]; ring
    · simp
  · have hne : a ⟨i.1, by omega⟩ ≠ a ⟨i.1 + 1, by omega⟩ := ne_of_gt hgt
    have hlt' : ¬ (a ⟨i.1, by omega⟩ < a ⟨i.1 + 1, by omega⟩) := not_lt_of_gt hgt
    rw [if_neg hne, if_neg hlt', jimboCheckR_single, one_smul,
      swapIdx_involutive, swapIdx_left, swapIdx_right,
      if_neg hne.symm, if_pos hgt, Finsupp.smul_single]
    simp only [smul_eq_mul]
    ext b
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> ring

private lemma swapIdx_braid_eq {m n : ℕ} (i j : Fin (m - 1)) (hij : i.1 + 1 = j.1)
    (a : Fin m → Fin n) :
    swapIdx i (swapIdx j (swapIdx i a)) = swapIdx j (swapIdx i (swapIdx j a)) := by
  ext k
  simp only [swapIdx, Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff]
  have n1 : i.1 ≠ i.1 + 1 := by omega
  have n2 : i.1 + 1 ≠ i.1 := by omega
  have n3 : i.1 ≠ i.1 + 1 + 1 := by omega
  have n4 : i.1 + 1 + 1 ≠ i.1 := by omega
  have n6 : i.1 + 1 + 1 ≠ i.1 + 1 := by omega
  by_cases h0 : k.1 = i.1 <;> by_cases h1 : k.1 = i.1 + 1 <;> by_cases h2 : k.1 = j.1 + 1
  all_goals try (exfalso; omega)
  all_goals
    rw [← hij] at h2
    simp only [← hij, h0, h1, h2, n1, n2, n3, n4, n6, ↓reduceIte]

private lemma jimboCheckR_braid (q : ℚ) (hq : q ≠ 0) (m n : ℕ) (i j : Fin (m - 1)) (hij : i.1 + 1 = j.1) :
    jimboCheckR q m n i * jimboCheckR q m n j * jimboCheckR q m n i =
      jimboCheckR q m n j * jimboCheckR q m n i * jimboCheckR q m n j := by
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext_ring
  change jimboCheckR q m n i (jimboCheckR q m n j (jimboCheckR q m n i (Finsupp.single a 1))) =
    jimboCheckR q m n j (jimboCheckR q m n i (jimboCheckR q m n j (Finsupp.single a 1)))
  have hj0 : (⟨j.1, by omega⟩ : Fin m) = ⟨i.1 + 1, by omega⟩ := Fin.ext hij.symm
  have hij_ne0 : i.1 ≠ j.1 := by omega
  have hij_ne1 : i.1 ≠ j.1 + 1 := by omega
  have hji_ne0 : j.1 + 1 ≠ i.1 := by omega
  have hji_ne1 : j.1 + 1 ≠ i.1 + 1 := by omega
  -- Helper rewrites for coordinates of swapped tuples
  have hs_i0 : ∀ b : Fin m → Fin n, swapIdx i b ⟨i.1, by omega⟩ = b ⟨i.1 + 1, by omega⟩ :=
    swapIdx_left i
  have hs_i1 : ∀ b : Fin m → Fin n, swapIdx i b ⟨i.1 + 1, by omega⟩ = b ⟨i.1, by omega⟩ :=
    swapIdx_right i
  have hs_i2 : ∀ b : Fin m → Fin n, swapIdx i b ⟨j.1 + 1, by omega⟩ = b ⟨j.1 + 1, by omega⟩ :=
    fun b => swapIdx_of_ne i b _ hji_ne0 hji_ne1
  have hs_j0 : ∀ b : Fin m → Fin n, swapIdx j b ⟨i.1, by omega⟩ = b ⟨i.1, by omega⟩ :=
    fun b => swapIdx_of_ne j b _ hij_ne0 hij_ne1
  have hs_j1 : ∀ b : Fin m → Fin n, swapIdx j b ⟨i.1 + 1, by omega⟩ = b ⟨j.1 + 1, by omega⟩ :=
    fun b => by rw [← hj0]; exact swapIdx_left j b
  have hs_j2 : ∀ b : Fin m → Fin n, swapIdx j b ⟨j.1 + 1, by omega⟩ = b ⟨i.1 + 1, by omega⟩ :=
    fun b => by rw [← hj0]; exact swapIdx_right j b
  have hbraid_idx := swapIdx_braid_eq i j hij a
  have hqq1 : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hqq2 : q * q⁻¹ ^ 2 = q⁻¹ := by rw [sq, ← mul_assoc, hqq1, one_mul]
  have hq2q : q ^ 2 * q⁻¹ = q := by rw [sq, mul_assoc, hqq1, mul_one]
  rcases lt_trichotomy (a ⟨i.1, by omega⟩) (a ⟨i.1 + 1, by omega⟩) with h01 | h01 | h01 <;>
    rcases lt_trichotomy (a ⟨i.1 + 1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) with h12 | h12 | h12 <;>
    rcases lt_trichotomy (a ⟨i.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) with h02 | h02 | h02
  all_goals
    try (exfalso; exact absurd (lt_trans h01 h12) (not_lt_of_ge (le_of_eq h02.symm)))
    try (exfalso; exact absurd (lt_trans h01 h12) (not_lt_of_gt h02))
  all_goals
    try (exfalso; omega)
  all_goals
    simp only [jimboCheckR_single, one_smul, hj0]
    try simp only [hj0, h01, h12, h02, ne_of_lt, ne_of_gt, not_lt_of_gt,
      ↓reduceIte, map_add, map_smul, jimboCheckR_single,
      hs_i0, hs_i1, hs_i2, hs_j0, hs_j1, hs_j2, swapIdx_involutive]
    try simp only [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul, mul_comm q]
  all_goals
    try (rw [hbraid_idx])
    try abel
  all_goals
    ext b
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;>
      (try simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]) <;>
      (try ring_nf) <;>
      (try simp only [hqq1, hqq2, hq2q]) <;>
      ring

private lemma swapIdx_comm_eq {m n : ℕ} (i j : Fin (m - 1)) (hij : i.1 + 1 < j.1)
    (a : Fin m → Fin n) :
    swapIdx i (swapIdx j a) = swapIdx j (swapIdx i a) := by
  ext k
  simp only [swapIdx, Function.comp_apply]
  by_cases h0 : k.1 = i.1
  · have hk : k = ⟨i.1, by omega⟩ := Fin.ext h0
    rw [hk]
    have hne0 : (⟨i.1, by omega⟩ : Fin m) ≠ ⟨j.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨i.1, by omega⟩ : Fin m) ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨j.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    have hne3 : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
      Equiv.swap_apply_of_ne_of_ne hne2 hne3]
  · by_cases h1 : k.1 = i.1 + 1
    · have hk : k = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
      rw [hk]
      have hne0 : (⟨i.1, by omega⟩ : Fin m) ≠ ⟨j.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne1 : (⟨i.1, by omega⟩ : Fin m) ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨j.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne3 : (⟨i.1 + 1, by omega⟩ : Fin m) ≠ ⟨j.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
        Equiv.swap_apply_of_ne_of_ne hne2 hne3]
    · by_cases h2 : k.1 = j.1
      · have hk : k = ⟨j.1, by omega⟩ := Fin.ext h2
        rw [hk]
        have hne0 : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne1 : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨i.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne3 : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ ⟨i.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
          Equiv.swap_apply_of_ne_of_ne hne2 hne3]
      · by_cases h3 : k.1 = j.1 + 1
        · have hk : k = ⟨j.1 + 1, by omega⟩ := Fin.ext h3
          rw [hk]
          have hne0 : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne1 : (⟨j.1, by omega⟩ : Fin m) ≠ ⟨i.1 + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ ⟨i.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne3 : (⟨j.1 + 1, by omega⟩ : Fin m) ≠ ⟨i.1 + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
            Equiv.swap_apply_of_ne_of_ne hne2 hne3]
        · have hi0 : k ≠ ⟨i.1, by omega⟩ := fun h => h0 (congrArg Fin.val h)
          have hi1 : k ≠ ⟨i.1 + 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
          have hj0 : k ≠ ⟨j.1, by omega⟩ := fun h => h2 (congrArg Fin.val h)
          have hj1 : k ≠ ⟨j.1 + 1, by omega⟩ := fun h => h3 (congrArg Fin.val h)
          simp [Equiv.swap_apply_of_ne_of_ne hi0 hi1, Equiv.swap_apply_of_ne_of_ne hj0 hj1]

private lemma jimboCheckR_comm (q : ℚ) (m n : ℕ) (i j : Fin (m - 1)) (hij : i.1 + 1 < j.1) :
    jimboCheckR q m n i * jimboCheckR q m n j = jimboCheckR q m n j * jimboCheckR q m n i := by
  apply Finsupp.lhom_ext'
  intro a
  apply LinearMap.ext_ring
  change jimboCheckR q m n i (jimboCheckR q m n j (Finsupp.single a 1)) =
    jimboCheckR q m n j (jimboCheckR q m n i (Finsupp.single a 1))
  have hi_j0 : swapIdx i a ⟨j.1, by omega⟩ = a ⟨j.1, by omega⟩ :=
    swapIdx_of_ne i a ⟨j.1, by omega⟩ (by simp; omega) (by simp; omega)
  have hi_j1 : swapIdx i a ⟨j.1 + 1, by omega⟩ = a ⟨j.1 + 1, by omega⟩ :=
    swapIdx_of_ne i a ⟨j.1 + 1, by omega⟩ (by simp; omega) (by simp; omega)
  have hj_i0 : swapIdx j a ⟨i.1, by omega⟩ = a ⟨i.1, by omega⟩ :=
    swapIdx_of_ne j a ⟨i.1, by omega⟩ (by simp; omega) (by simp; omega)
  have hj_i1 : swapIdx j a ⟨i.1 + 1, by omega⟩ = a ⟨i.1 + 1, by omega⟩ :=
    swapIdx_of_ne j a ⟨i.1 + 1, by omega⟩ (by simp; omega) (by simp; omega)
  have hcomm_idx := swapIdx_comm_eq i j hij a
  rcases lt_trichotomy (a ⟨i.1, by omega⟩) (a ⟨i.1 + 1, by omega⟩) with hi | hi | hi <;>
    rcases lt_trichotomy (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) with hj | hj | hj
  all_goals
    simp only [jimboCheckR_single, one_smul, hi, hj, ne_of_lt, ne_of_gt, not_lt_of_gt,
      ↓reduceIte]
    try simp only [map_add, jimboCheckR_single, hi_j0, hi_j1, hj_i0, hj_i1, hcomm_idx,
      hi, hj, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte]
    try simp only [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, one_mul, mul_comm q]
    try abel

private lemma hecke_schur_weyl_action (q : ℚ) (hq : q ≠ 0) (m n : ℕ) :
    ∃ Φ : HeckeAlg q m →ₐ[ℚ] Module.End ℚ (TensorSpace m n),
      ∀ i : Fin (m - 1), Φ (heckeGen q m i) = jimboCheckR q m n i := by
  let f := FreeAlgebra.lift ℚ (fun i : Fin (m - 1) => jimboCheckR q m n i)
  have hrel : ∀ x y : FreeAlgebra ℚ (Fin (m - 1)), HeckeRel q m x y → f x = f y := by
    intro x y h
    cases h with
    | quad i =>
      simp only [f, map_mul, map_add, map_smul, map_one, FreeAlgebra.lift_ι_apply]
      rw [jimboCheckR_quad q hq m n i]
    | braid i j hij =>
      simp only [f, map_mul, FreeAlgebra.lift_ι_apply]
      exact jimboCheckR_braid q hq m n i j hij
    | comm i j hij =>
      simp only [f, map_mul, FreeAlgebra.lift_ι_apply]
      exact jimboCheckR_comm q m n i j hij
  refine ⟨RingQuot.liftAlgHom ℚ ⟨f, hrel⟩, fun i => ?_⟩
  simp [heckeGen, f]

/-! ### Section 2: Part (2) — Chari–Pressley Baxterization -/

private lemma baxterization_ybe (A : Type) [Ring A] [Algebra ℚ A] (q : ℚ) (R₁ R₂ : A)
    (h1 : R₁ ^ 2 = (q - q⁻¹) • R₁ + 1)
    (h2 : R₂ ^ 2 = (q - q⁻¹) • R₂ + 1)
    (hb : R₁ * R₂ * R₁ = R₂ * R₁ * R₂)
    (u v : ℚ) :
    baxterR q R₁ u * baxterR q R₂ (u * v) * baxterR q R₁ v =
      baxterR q R₂ v * baxterR q R₁ (u * v) * baxterR q R₂ u := by
  set δ : ℚ := q - q⁻¹
  have hbax : ∀ (R : A) (t : ℚ), baxterR q R t = (t - 1) • R + δ • (1 : A) := fun R t => by
    dsimp only [δ]; rw [baxterR]; simp only [sub_smul, one_smul]; abel
  have hR1 : R₁ * R₁ = δ • R₁ + 1 := by rw [← sq]; exact h1
  have hR2 : R₂ * R₂ = δ • R₂ + 1 := by rw [← sq]; exact h2
  have hsplitL : ∀ (c₂₁₂ c₂₁ c₁₂ c₁a c₁b c₁c c₂ c₀a c₀b : ℚ),
      c₂₁₂ • (R₁ * R₂ * R₁) + c₂₁ • (R₂ * R₁) + (c₁a • R₁ + c₀a • 1 + c₁b • R₁) +
        (c₁₂ • (R₁ * R₂) + c₂ • R₂ + (c₁c • R₁ + c₀b • 1)) =
      c₂₁₂ • (R₁ * R₂ * R₁) + c₂₁ • (R₂ * R₁) + c₁₂ • (R₁ * R₂) +
        (c₁a + c₁b + c₁c) • R₁ + c₂ • R₂ + (c₀a + c₀b) • (1 : A) := by
    intro c₂₁₂ c₂₁ c₁₂ c₁a c₁b c₁c c₂ c₀a c₀b
    simp only [add_smul]
    abel
  have hsplitR : ∀ (c₂₁₂ c₁₂ c₂a c₂b c₂c c₂₁ c₁ c₀a c₀b : ℚ),
      c₂₁₂ • (R₁ * R₂ * R₁) + c₁₂ • (R₁ * R₂) + (c₂a • R₂ + c₀a • 1 + c₂b • R₂) +
        (c₂₁ • (R₂ * R₁) + c₁ • R₁ + (c₂c • R₂ + c₀b • 1)) =
      c₂₁₂ • (R₁ * R₂ * R₁) + c₂₁ • (R₂ * R₁) + c₁₂ • (R₁ * R₂) +
        c₁ • R₁ + (c₂a + c₂b + c₂c) • R₂ + (c₀a + c₀b) • (1 : A) := by
    intro c₂₁₂ c₁₂ c₂a c₂b c₂c c₂₁ c₁ c₀a c₀b
    simp only [add_smul]
    abel
  rw [hbax R₁ u, hbax R₂ (u * v), hbax R₁ v, hbax R₂ v, hbax R₁ (u * v), hbax R₂ u]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_add, smul_smul]
  rw [hR1, hR2, ← hb]
  simp only [smul_add, smul_smul]
  rw [hsplitL, hsplitR]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_) ?_ <;>
    exact congrArg (· • _) (by ring)

/-! ### Section 3: Part (3) — Concrete `U_q(sl_2)` commutant on `(ℚ^2)^{⊗ 2}` -/

private lemma uqsl2DeltaE_single (q : ℚ) (a : Fin 2 → Fin 2) (r : ℚ) :
    uqsl2DeltaE q (Finsupp.single a r) =
      r • ((if a 0 = 1 then Finsupp.single (pair2 0 (a 1)) 1 else 0) +
           (if a 1 = 1 then Finsupp.single (pair2 (a 0) 0) (if a 0 = 0 then q else q⁻¹) else 0)) := by
  simp [uqsl2DeltaE, Finsupp.lsum_single]

private lemma uqsl2DeltaF_single (q : ℚ) (a : Fin 2 → Fin 2) (r : ℚ) :
    uqsl2DeltaF q (Finsupp.single a r) =
      r • ((if a 0 = 0 then Finsupp.single (pair2 1 (a 1)) (if a 1 = 0 then q⁻¹ else q) else 0) +
           (if a 1 = 0 then Finsupp.single (pair2 (a 0) 1) 1 else 0)) := by
  simp [uqsl2DeltaF, Finsupp.lsum_single]

private lemma uqsl2_commutant (q : ℚ) (hq : q ≠ 0) :
    jimboCheckR q 2 2 0 * uqsl2DeltaE q = uqsl2DeltaE q * jimboCheckR q 2 2 0 ∧
    jimboCheckR q 2 2 0 * uqsl2DeltaF q = uqsl2DeltaF q * jimboCheckR q 2 2 0 := by
  have hpair_01 : swapIdx (0 : Fin 1) (pair2 (0 : Fin 2) 1) = pair2 1 0 := by
    ext k; fin_cases k <;> rfl
  have hpair_10 : swapIdx (0 : Fin 1) (pair2 (1 : Fin 2) 0) = pair2 0 1 := by
    ext k; fin_cases k <;> rfl
  constructor
  · apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    change jimboCheckR q 2 2 0 (uqsl2DeltaE q (Finsupp.single a 1)) =
      uqsl2DeltaE q (jimboCheckR q 2 2 0 (Finsupp.single a 1))
    have ha : a = pair2 (a 0) (a 1) := by ext k; fin_cases k <;> rfl
    rw [ha]
    generalize a 0 = x0; generalize a 1 = x1; fin_cases x0 <;> fin_cases x1 <;>
    · simp [uqsl2DeltaE_single, jimboCheckR_single, pair2,
        hpair_01, hpair_10]
      try (simp only [mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]; abel)
  · apply Finsupp.lhom_ext'
    intro a
    apply LinearMap.ext_ring
    change jimboCheckR q 2 2 0 (uqsl2DeltaF q (Finsupp.single a 1)) =
      uqsl2DeltaF q (jimboCheckR q 2 2 0 (Finsupp.single a 1))
    have ha : a = pair2 (a 0) (a 1) := by ext k; fin_cases k <;> rfl
    rw [ha]
    generalize a 0 = x0; generalize a 1 = x1; fin_cases x0 <;> fin_cases x1 <;>
    · simp [uqsl2DeltaF_single, jimboCheckR_single, pair2,
        hpair_01, hpair_10]
      try (simp only [mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]; abel)

/-! ### Section 4: Part (4) — Type B/C/D Brauer/BMW contrast on `(ℚ^3)^{⊗ 2}` -/

private lemma orthoE_single (x : Fin 2 → Fin 3) (r : ℚ) :
    orthoE (Finsupp.single x r) =
      r • (if x 0 = x 1 then
            Finsupp.single (pair2 0 0) 1 + Finsupp.single (pair2 1 1) 1 +
              Finsupp.single (pair2 2 2) 1
          else 0) := by
  simp [orthoE, Finsupp.lsum_single]

private lemma swap3_single (x : Fin 2 → Fin 3) (r : ℚ) :
    swap3 (Finsupp.single x r) = Finsupp.single (pair2 (x 1) (x 0)) r := by
  simp [swap3, Finsupp.lsum_single]

private lemma ortho_brauer_contrast :
    orthoE * orthoE = (3 : ℚ) • orthoE ∧
    orthoE * swap3 = orthoE ∧
    swap3 * orthoE = orthoE ∧
    ∀ a b c : ℚ,
      a • (1 : Module.End ℚ (TensorSpace 2 3)) + b • swap3 + c • orthoE = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
    change orthoE (orthoE (Finsupp.single x 1)) = (3 : ℚ) • orthoE (Finsupp.single x 1)
    by_cases h : x 0 = x 1
    · rw [orthoE_single, one_smul, if_pos h, map_add, map_add,
        orthoE_single, orthoE_single, orthoE_single]
      simp only [pair2, ↓reduceIte, one_smul]
      rw [show (3 : ℚ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    · rw [orthoE_single, one_smul, if_neg h, map_zero, smul_zero]
  · apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
    change orthoE (swap3 (Finsupp.single x 1)) = orthoE (Finsupp.single x 1)
    have hx : x = pair2 (x 0) (x 1) := by ext k; fin_cases k <;> rfl
    rw [hx]; generalize x 0 = x0; generalize x 1 = x1; fin_cases x0 <;> fin_cases x1 <;>
      simp [orthoE_single, swap3_single, pair2]
  · apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring
    change swap3 (orthoE (Finsupp.single x 1)) = orthoE (Finsupp.single x 1)
    have hx : x = pair2 (x 0) (x 1) := by ext k; fin_cases k <;> rfl
    rw [hx]; generalize x 0 = x0; generalize x 1 = x1; fin_cases x0 <;> fin_cases x1 <;>
      simp [orthoE_single, swap3_single, pair2]
  · intro a b c hlin
    have h01 := congrArg (fun f : Module.End ℚ (TensorSpace 2 3) =>
      f (Finsupp.single (pair2 0 1) 1)) hlin
    have h01_a := congrArg (fun v : TensorSpace 2 3 => v (pair2 0 1)) h01
    have h01_b := congrArg (fun v : TensorSpace 2 3 => v (pair2 1 0)) h01
    have h00 := congrArg (fun f : Module.End ℚ (TensorSpace 2 3) =>
      f (Finsupp.single (pair2 0 0) 1)) hlin
    have h00_c := congrArg (fun v : TensorSpace 2 3 => v (pair2 1 1)) h00
    have hne01 : pair2 (0 : Fin 3) 1 ≠ pair2 1 0 := by
      intro h; have := congrFun h 0; simp [pair2] at this
    have hne00_11 : pair2 (0 : Fin 3) 0 ≠ pair2 1 1 := by
      intro h; have := congrFun h 0; simp [pair2] at this
    have hne22_11 : pair2 (2 : Fin 3) 2 ≠ pair2 1 1 := by
      intro h; have := congrFun h 0; simp [pair2] at this
    simp [swap3_single, orthoE_single, pair2, hne01, hne01.symm,
      hne00_11, hne22_11] at h01_a h01_b h00_c
    exact ⟨h01_a, h01_b, h00_c⟩

end OMA.P_mo_252279

theorem OMA.solution : type_of% @OMA.S_mo_252279.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq m n
    exact OMA.P_mo_252279.hecke_schur_weyl_action q hq m n
  · intro A _ _ q R₁ R₂ h1 h2 hb u v
    exact OMA.P_mo_252279.baxterization_ybe A q R₁ R₂ h1 h2 hb u v
  · intro q hq
    exact OMA.P_mo_252279.uqsl2_commutant q hq
  · exact OMA.P_mo_252279.ortho_brauer_contrast
