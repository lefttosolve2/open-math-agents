import OMAStatements.S_mo_207825

/-!
# Proof of p-adic Whittaker Functions on SL_2 (MO 207825)

Complete algebraic proof of the main theorem:
1. Exact `SL_2(F)` matrix identities for the Whittaker integral change of
   variables `w_0 · U(u) · t(a) = t(a⁻¹) · Ū(y) · w_0` and torus conjugation
   `t(a⁻¹) · Ū(y) · t(a) = Ū(-u) = w_0 · U(u) · w_0⁻¹`.
2. Exact Iwasawa decomposition `Ū(x) = B(x⁻¹, x) · K(x)` and shell constancy
   of any left `(B, χ)`-equivariant, right `SL_2(O)`-invariant spherical function.
3. Exact shell-by-shell evaluation of the `SL_2` Whittaker sum into the
   Casselman–Shalika factorization and `SL_2` crystal character sum.
-/

namespace OMA.P_mo_207825

open OMA.S_mo_207825

-- ============================================================================
-- Section 1: Concrete 2×2 Matrix Helpers
-- ============================================================================

private theorem mat2_ext {F : Type} {A B : Mat2 F}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11

private theorem matMul_id_left {F : Type} [Field F] (A : Mat2 F) :
    matMul matId A = A := by
  apply mat2_ext <;> simp [matMul, matId]

private theorem inv_sq_mul_cancel {F : Type} [Field F] {a : F} (ha : a ≠ 0) :
    a * (a⁻¹ ^ 2) = a⁻¹ := by
  rw [sq, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private theorem sq_mul_inv_sq_cancel {F : Type} [Field F] {a : F} (ha : a ≠ 0) :
    a ^ 2 * (a⁻¹ ^ 2) = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]

-- ============================================================================
-- Section 2: Part 1 — Change of Variables in the Whittaker Integral
-- ============================================================================

private theorem part1_change_of_vars {F : Type} [Field F] (a u : F) (ha : a ≠ 0) :
    let y := -(a⁻¹ ^ 2) * u
    matDet (slW0 (F := F)) = 1 ∧
    matDet (slUpper u) = 1 ∧
    matDet (slLower y) = 1 ∧
    matDet (slDiag a) = 1 ∧
    matMul (slW0 (F := F)) slW0Inv = matId ∧
    matMul slW0Inv (slW0 (F := F)) = matId ∧
    matMul (matMul slW0 (slUpper u)) (slDiag a) =
      matMul (matMul (slDiag a⁻¹) (slLower y)) slW0 ∧
    matMul (matMul (slDiag a⁻¹) (slLower y)) (slDiag a) = slLower (-u) ∧
    matMul (matMul slW0 (slUpper u)) slW0Inv = slLower (-u) ∧
    -(a ^ 2) * y = u := by
  intro y
  have h1 : matDet (slW0 (F := F)) = 1 := by simp [matDet, slW0]
  have h2 : matDet (slUpper u) = 1 := by simp [matDet, slUpper]
  have h3 : matDet (slLower y) = 1 := by simp [matDet, slLower]
  have h4 : matDet (slDiag a) = 1 := by
    simp [matDet, slDiag, mul_inv_cancel₀ ha]
  have h5 : matMul (slW0 (F := F)) slW0Inv = matId := by
    apply mat2_ext <;> simp [matMul, slW0, slW0Inv, matId]
  have h6 : matMul slW0Inv (slW0 (F := F)) = matId := by
    apply mat2_ext <;> simp [matMul, slW0, slW0Inv, matId]
  have h7 : matMul (matMul slW0 (slUpper u)) (slDiag a) =
      matMul (matMul (slDiag a⁻¹) (slLower y)) slW0 := by
    apply mat2_ext
    · simp [matMul, slW0, slUpper, slDiag, slLower]
    · simp [matMul, slW0, slUpper, slDiag, slLower]
    · simp [matMul, slW0, slUpper, slDiag, slLower]
    · simp only [matMul, slW0, slUpper, slDiag, slLower, y, Fin.isValue, Fin.reduceEq, and_self,
        and_true, and_false, ↓reduceIte, mul_zero, one_mul, mul_one, add_zero, zero_add,
        inv_inv, neg_mul, mul_neg, neg_neg]
      rw [← mul_assoc, inv_sq_mul_cancel ha, mul_comm]
  have h8 : matMul (matMul (slDiag a⁻¹) (slLower y)) (slDiag a) = slLower (-u) := by
    apply mat2_ext
    · simp [matMul, slDiag, slLower, inv_mul_cancel₀ ha]
    · simp [matMul, slDiag, slLower]
    · simp only [matMul, slDiag, slLower, y, Fin.isValue, Fin.reduceEq, and_self, and_true,
        and_false, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, inv_inv, neg_mul, mul_neg]
      rw [← mul_assoc a (a⁻¹ ^ 2) u, inv_sq_mul_cancel ha,
        mul_comm a⁻¹ u, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    · simp [matMul, slDiag, slLower, mul_inv_cancel₀ ha]
  have h9 : matMul (matMul slW0 (slUpper u)) slW0Inv = slLower (-u) := by
    apply mat2_ext <;> simp [matMul, slW0, slUpper, slW0Inv, slLower]
  have h10 : -(a ^ 2) * y = u := by
    simp only [y, neg_mul, mul_neg, neg_neg]
    rw [← mul_assoc, sq_mul_inv_sq_cancel ha, one_mul]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

-- ============================================================================
-- Section 3: Part 2 — Iwasawa Decomposition & Shell Constancy
-- ============================================================================

private theorem part2_iwasawa_shell {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    matDet (slBorel x⁻¹ x) = 1 ∧
    matDet (iwasawaK x) = 1 ∧
    slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) ∧
    ∀ (inO : F → Prop) (χ : F → F) (f0 : Mat2 F → F),
      inO 0 → inO 1 → inO (-1) →
      (∀ a u g, a ≠ 0 → f0 (matMul (slBorel a u) g) = χ a * f0 g) →
      (∀ g k, matDet k = 1 → (∀ i j, inO (k i j)) → f0 (matMul g k) = f0 g) →
      (inO x → f0 (slLower x) = f0 matId) ∧
      (inO x⁻¹ → f0 (slLower x) = χ x⁻¹ * f0 matId) := by
  have hdetB : matDet (slBorel x⁻¹ x) = 1 := by
    simp [matDet, slBorel, matMul, slDiag, slUpper, inv_mul_cancel₀ hx]
  have hdetK : matDet (iwasawaK x) = 1 := by
    simp [matDet, iwasawaK]
  have hiwasawa : slLower x = matMul (slBorel x⁻¹ x) (iwasawaK x) := by
    apply mat2_ext
    · simp [slLower, slBorel, matMul, slDiag, slUpper, iwasawaK, inv_mul_cancel₀ hx]
    · simp [slLower, slBorel, matMul, slDiag, slUpper, iwasawaK, inv_mul_cancel₀ hx]
    · simp [slLower, slBorel, matMul, slDiag, slUpper, iwasawaK]
    · simp [slLower, slBorel, matMul, slDiag, slUpper, iwasawaK, mul_inv_cancel₀ hx]
  refine ⟨hdetB, hdetK, hiwasawa, ?_⟩
  intro inO χ f0 h0 h1 hm1 hB hK
  refine ⟨?_, ?_⟩
  · intro hxO
    have hdetL : matDet (slLower x) = 1 := by simp [matDet, slLower]
    have hinL : ∀ i j, inO (slLower x i j) := by
      intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simpa [slLower] using h1
      | ⟨0, _⟩, ⟨1, _⟩ => simpa [slLower] using h0
      | ⟨1, _⟩, ⟨0, _⟩ => simpa [slLower] using hxO
      | ⟨1, _⟩, ⟨1, _⟩ => simpa [slLower] using h1
    rw [← matMul_id_left (slLower x)]
    exact hK matId (slLower x) hdetL hinL
  · intro hxinvO
    have hinK : ∀ i j, inO (iwasawaK x i j) := by
      intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simpa [iwasawaK] using h0
      | ⟨0, _⟩, ⟨1, _⟩ => simpa [iwasawaK] using hm1
      | ⟨1, _⟩, ⟨0, _⟩ => simpa [iwasawaK] using h1
      | ⟨1, _⟩, ⟨1, _⟩ => simpa [iwasawaK] using hxinvO
    rw [hiwasawa, hB x⁻¹ x (iwasawaK x) (inv_ne_zero hx)]
    rw [← matMul_id_left (iwasawaK x), hK matId (iwasawaK x) hdetK hinK]

-- ============================================================================
-- Section 4: Part 3 — Casselman–Shalika & Crystal Sum Formula
-- ============================================================================

private theorem geom_sum_split {F : Type} [Field F] (z : F) (m : Nat) :
    (∑ k ∈ Finset.range (m + 1), z ^ k) = 1 + ∑ k ∈ Finset.range m, z ^ (k + 1) := by
  rw [Finset.sum_range_succ', pow_zero, add_comm]

private theorem geom_sum_mul_z {F : Type} [Field F] (z : F) (m : Nat) :
    z * (∑ k ∈ Finset.range (m + 1), z ^ k) =
      (∑ k ∈ Finset.range m, z ^ (k + 1)) + z ^ (m + 1) := by
  rw [Finset.mul_sum, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    exact (pow_succ' z k).symm
  · exact (pow_succ' z m).symm

private theorem shellWhittaker_factor {F : Type} [Field F] (q z : F) (n : Nat) :
    shellWhittaker q z n = (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) := by
  set S := ∑ k ∈ Finset.range (2 * n), z ^ (k + 1)
  have h1 : (∑ k ∈ Finset.range (2 * n), (1 - q⁻¹) * z ^ (k + 1)) = S - q⁻¹ * S := by
    rw [← Finset.mul_sum, sub_mul, one_mul]
  have h2 : (1 - q⁻¹ * z) * (∑ k ∈ Finset.range (2 * n + 1), z ^ k) =
      (1 + S) - q⁻¹ * (S + z ^ (2 * n + 1)) := by
    rw [sub_mul, one_mul, mul_assoc, geom_sum_mul_z z (2 * n), geom_sum_split z (2 * n)]
  rw [shellWhittaker, h1, h2, mul_add, ← sub_sub, ← add_sub_assoc]

private theorem one_sub_mul_geom_sum {F : Type} [Field F] (z : F) (m : Nat) :
    (1 - z) * (∑ k ∈ Finset.range (m + 1), z ^ k) = 1 - z ^ (m + 1) := by
  rw [sub_mul, one_mul, geom_sum_mul_z z m, geom_sum_split z m]
  rw [← sub_sub, add_sub_cancel_right]

private theorem shellWhittaker_closed {F : Type} [Field F] (q z : F) (n : Nat) :
    (1 - z) * shellWhittaker q z n = (1 - q⁻¹ * z) * (1 - z ^ (2 * n + 1)) := by
  rw [shellWhittaker_factor, ← mul_assoc, mul_comm (1 - z) (1 - q⁻¹ * z), mul_assoc,
    one_sub_mul_geom_sum z (2 * n)]

private theorem shellWhittaker_crystal {F : Type} [Field F] (q : F) (n : Nat)
    (α : F) (hα : α ≠ 0) :
    α ^ (2 * n) * shellWhittaker q ((α⁻¹) ^ 2) n =
      (1 - q⁻¹ * (α⁻¹) ^ 2) * sl2CrystalSum α n := by
  rw [shellWhittaker_factor, ← mul_assoc, mul_comm (α ^ (2 * n)) (1 - q⁻¹ * (α⁻¹) ^ 2), mul_assoc]
  congr 1
  rw [Finset.mul_sum, sl2CrystalSum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsplit : α ^ (2 * n) = α ^ (2 * n - k) * α ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkle]
  have hinvsq : ((α⁻¹) ^ 2) ^ k = (α⁻¹) ^ k * (α⁻¹) ^ k := by
    rw [sq, mul_pow]
  have hcancel : α ^ k * (α⁻¹) ^ k = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hα, one_pow]
  rw [hsplit, hinvsq, mul_assoc (α ^ (2 * n - k)), ← mul_assoc (α ^ k), hcancel, one_mul]

end OMA.P_mo_207825

-- ============================================================================
-- Section 5: Main Theorem
-- ============================================================================

open OMA.S_mo_207825 OMA.P_mo_207825 in
theorem OMA.solution : type_of% @OMA.S_mo_207825.main := by
  intro F _
  refine ⟨part1_change_of_vars, part2_iwasawa_shell, ?_⟩
  intro q z n
  exact ⟨shellWhittaker_factor q z n, shellWhittaker_closed q z n,
    shellWhittaker_crystal q n⟩
