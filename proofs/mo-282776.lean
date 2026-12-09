import OMAStatements.S_mo_282776
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Proof of MathOverflow 282776: Generalized rational form (parabolic matrix conjugation)

We prove all four conjuncts of `OMA.S_mo_282776.main`:
1. **Generic orbit codimension `r * s + 1`**: We compute `X * J_{r+s} = J_{r+s} * X` entrywise to
   show any centralizing matrix `X` is lower-triangular Toeplitz (`X i j = 0` for `i < j`, and
   `X i j = X (i - j) 0` for `i ≥ j`). Since every subdiagonal `d ∈ {1, ..., r + s - 1}` meets
   the bottom-left `s × r` block `{ (i, j) | r ≤ i ∧ j < r }`, `X ∈ ParabolicSubalg k r s`
   forces `X = (X 0 0) • 1`. Thus `finrank (ker ad) = 1`. Using the explicit matrix-unit basis of
   `ParabolicSubalg k r s` (size `r * r + r * s + s * s`) and rank-nullity, we obtain
   `finrank (range ad) + (r * s + 1) = (r + s) * (r + s)`.
2. **Reduction of the open dense cell (`det C ≠ 0`)**: Taking `P = 1`, `Q = -A * C⁻¹`, `R = C⁻¹`
   maps `[[A, B], [C, D]]` to `[[0, (B - A * C⁻¹ * D) * C], [1, A + C⁻¹ * D * C]]`.
3. **Equivalence with simultaneous conjugation of matrix pairs**: Comparing the four blocks of
   `[[P, Q], [0, R]] * [[0, B₁], [1, D₁]] = [[0, B₂], [1, D₂]] * [[P, Q], [0, R]]` forces
   `Q = 0`, `R = P`, `P * B₁ = B₂ * P`, and `P * D₁ = D₂ * P`.
4. **Complete classification for `r = s = 1` (`M_2(k)`)**: We prove `IsParabolicConj` is an
   equivalence relation, construct explicit parabolic conjugators for each of the four disjoint
   cases (`c ≠ 0`; `c = 0, a ≠ d`; `c = 0, a = d, b ≠ 0`; `c = 0, a = d, b = 0`), and verify
   uniqueness directly from the four scalar equations.
-/

open OMA.S_mo_282776

namespace OMA.P_mo_282776

/-! ### Part 1: Exact dimension `r * s + 1` of the generic normal-form space -/

section Part1Dimension

variable (k : Type) [Field k]

lemma mul_subdiagJordan_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (X * subdiagJordan k n) i j =
      if h : j.val + 1 < n then X i ⟨j.val + 1, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : j.val + 1 < n
  · rw [dif_pos h]
    rw [Finset.sum_eq_single ⟨j.val + 1, h⟩]
    · simp [subdiagJordan]
    · intro l _ hl
      have hne : l.val ≠ j.val + 1 := fun heq => hl (Fin.ext heq)
      simp [subdiagJordan, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro l _
    have hne : l.val ≠ j.val + 1 := by omega
    simp [subdiagJordan, hne]

lemma subdiagJordan_mul_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (subdiagJordan k n * X) i j =
      if h : 0 < i.val then X ⟨i.val - 1, by omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : 0 < i.val
  · rw [dif_pos h]
    rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
    · have hi : i.val = (⟨i.val - 1, by omega⟩ : Fin n).val + 1 := by dsimp; omega
      simp only [subdiagJordan, Matrix.of_apply, if_pos hi, one_mul]
    · intro l _ hl
      have hne : i.val ≠ l.val + 1 := fun heq => hl (Fin.ext (by dsimp; omega))
      simp only [subdiagJordan, Matrix.of_apply, if_neg hne, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro l _
    have hne : i.val ≠ l.val + 1 := by omega
    simp [subdiagJordan, hne]

/-- Any matrix commuting with `subdiagJordan k n` is strictly lower-triangular plus diagonal,
with constant entries along every subdiagonal. -/
lemma commute_subdiagJordan_upper_zero {n : ℕ} (X : Matrix (Fin n) (Fin n) k)
    (hcomm : X * subdiagJordan k n = subdiagJordan k n * X) :
    ∀ (i j : Fin n), i.val < j.val → X i j = 0 := by
  intro i
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    intro j hlt
    have h0 : 0 < j.val := by omega
    have hstep := congrFun (congrFun hcomm i) ⟨j.val - 1, by omega⟩
    rw [mul_subdiagJordan_apply, subdiagJordan_mul_apply] at hstep
    have hj1 : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
    rw [dif_pos hj1] at hstep
    have heq_j : (⟨(⟨j.val - 1, by omega⟩ : Fin n).val + 1, hj1⟩ : Fin n) = j := by
      ext; dsimp; omega
    rw [heq_j] at hstep
    by_cases hm : m = 0
    · have hi0 : ¬(0 < i.val) := by omega
      rw [dif_neg hi0] at hstep
      exact hstep
    · have hi0 : 0 < i.val := by omega
      rw [dif_pos hi0] at hstep
      rw [hstep]
      exact ih (i.val - 1) (by omega) ⟨i.val - 1, by omega⟩ rfl ⟨j.val - 1, by omega⟩ (by dsimp; omega)

lemma commute_subdiagJordan_toeplitz {n : ℕ} (X : Matrix (Fin n) (Fin n) k)
    (hcomm : X * subdiagJordan k n = subdiagJordan k n * X) :
    ∀ (j i : Fin n), j.val ≤ i.val → X i j = X ⟨i.val - j.val, by omega⟩ ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := by
  suffices hmain : ∀ (m : ℕ) (j i : Fin n), j.val = m → j.val ≤ i.val →
      X i j = X ⟨i.val - j.val, by omega⟩ ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ by
    intro j i hle
    exact hmain j.val j i rfl hle
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j i hj hle
    by_cases hm : m = 0
    · have hj0 : j = ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := Fin.ext (by dsimp; omega)
      subst hj0
      simp
    · have hstep := congrFun (congrFun hcomm i) ⟨j.val - 1, by omega⟩
      rw [mul_subdiagJordan_apply, subdiagJordan_mul_apply] at hstep
      have hj1 : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
      have hi0 : 0 < i.val := by omega
      rw [dif_pos hj1, dif_pos hi0] at hstep
      have heq_j : (⟨(⟨j.val - 1, by omega⟩ : Fin n).val + 1, hj1⟩ : Fin n) = j := by
        ext; dsimp; omega
      rw [heq_j] at hstep
      rw [hstep]
      have hrec := ih (j.val - 1) (by omega) ⟨j.val - 1, by omega⟩ ⟨i.val - 1, by omega⟩
        rfl (by dsimp; omega)
      rw [hrec]
      congr 1
      ext; dsimp; omega

lemma one_mem_parabolic (r s : ℕ) :
    (1 : Matrix (Fin (r + s)) (Fin (r + s)) k) ∈ ParabolicSubalg k r s := by
  intro i j hi hj
  have hne : i ≠ j := fun h => by subst h; omega
  simp [Matrix.one_apply_ne hne]

lemma ker_adParabolic_eq_span_one (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s))) =
      Submodule.span k {⟨(1 : Matrix (Fin (r + s)) (Fin (r + s)) k), one_mem_parabolic k r s⟩} := by
  apply le_antisymm
  · intro X hX
    rw [LinearMap.mem_ker] at hX
    have hcomm : X.val * subdiagJordan k (r + s) = subdiagJordan k (r + s) * X.val :=
      sub_eq_zero.mp hX
    have hdiag_zero : ∀ d : ℕ, 1 ≤ d → (hd : d < r + s) →
        X.val ⟨d, hd⟩ ⟨0, by omega⟩ = 0 := by
      intro d hd1 hd
      by_cases hdr : d ≤ r
      · have hi : r ≤ (⟨r, by omega⟩ : Fin (r + s)).val := le_refl r
        have hj : (⟨r - d, by omega⟩ : Fin (r + s)).val < r := by dsimp; omega
        have hpar := X.prop ⟨r, by omega⟩ ⟨r - d, by omega⟩ hi hj
        have htoep := commute_subdiagJordan_toeplitz k X.val hcomm
          ⟨r - d, by omega⟩ ⟨r, by omega⟩ (by dsimp; omega)
        have hsub : r - (r - d) = d := by omega
        rw [htoep] at hpar
        simpa [hsub] using hpar
      · have hi : r ≤ (⟨d, hd⟩ : Fin (r + s)).val := by dsimp; omega
        have hj : (⟨0, by omega⟩ : Fin (r + s)).val < r := by dsimp; omega
        exact X.prop ⟨d, hd⟩ ⟨0, by omega⟩ hi hj
    rw [Submodule.mem_span_singleton]
    refine ⟨X.val ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
    apply Subtype.ext
    ext i j
    simp only [Submodule.coe_smul_of_tower, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, mul_one]
      have htoep := commute_subdiagJordan_toeplitz k X.val hcomm i i (le_refl _)
      simpa using htoep.symm
    · rw [if_neg hij, mul_zero]
      by_cases hlt : i.val < j.val
      · exact (commute_subdiagJordan_upper_zero k X.val hcomm i j hlt).symm
      · have hle : j.val ≤ i.val := by omega
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hd1 : 1 ≤ i.val - j.val := by omega
        have htoep := commute_subdiagJordan_toeplitz k X.val hcomm j i hle
        rw [htoep, hdiag_zero (i.val - j.val) hd1 (by omega)]
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change (1 : Matrix _ _ _) * subdiagJordan k (r + s) -
      subdiagJordan k (r + s) * (1 : Matrix _ _ _) = 0
    simp

lemma finrank_ker_adParabolic (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Module.finrank k (LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s)))) = 1 := by
  rw [ker_adParabolic_eq_span_one k r s hr hs]
  have hne : (⟨(1 : Matrix (Fin (r + s)) (Fin (r + s)) k), one_mem_parabolic k r s⟩ :
      ParabolicSubalg k r s) ≠ 0 := by
    intro h0
    have h1 : (1 : Matrix (Fin (r + s)) (Fin (r + s)) k) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
      have := congrArg Subtype.val h0
      exact congrFun (congrFun this ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h1
  rw [← (LinearEquiv.toSpanNonzeroSingleton k (ParabolicSubalg k r s) _ hne).finrank_eq,
    Module.finrank_self]

/-- Linear equivalence between `ParabolicSubalg k r s` and functions on the non-zero index set
`{ p : Fin (r + s) × Fin (r + s) // ¬(r ≤ p.1.val ∧ p.2.val < r) }`. -/
def parabolicEquivFun (r s : ℕ) :
    ParabolicSubalg k r s ≃ₗ[k]
      ({ p : Fin (r + s) × Fin (r + s) // ¬(r ≤ p.1.val ∧ p.2.val < r) } → k) where
  toFun X p := X.val p.val.1 p.val.2
  invFun f :=
    ⟨Matrix.of fun i j => if h : ¬(r ≤ i.val ∧ j.val < r) then f ⟨(i, j), h⟩ else 0,
     fun i j hi hj => by simp [hi, hj]⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change (if h : ¬(r ≤ i.val ∧ j.val < r) then X.val i j else 0) = X.val i j
    by_cases h : ¬(r ≤ i.val ∧ j.val < r)
    · rw [dif_pos h]
    · rw [dif_neg h]
      have ⟨hi, hj⟩ := not_not.mp h
      exact (X.prop i j hi hj).symm
  right_inv f := by
    funext p
    simp only [Matrix.of_apply]
    rw [dif_pos p.prop]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma card_parabolic_indices (r s : ℕ) :
    Fintype.card { p : Fin (r + s) × Fin (r + s) // ¬(r ≤ p.1.val ∧ p.2.val < r) } =
      r * r + r * s + s * s := by
  have hcompl :
      Fintype.card { p : Fin (r + s) × Fin (r + s) // ¬(r ≤ p.1.val ∧ p.2.val < r) } +
      Fintype.card { p : Fin (r + s) × Fin (r + s) // r ≤ p.1.val ∧ p.2.val < r } =
      Fintype.card (Fin (r + s) × Fin (r + s)) := by
    rw [Fintype.card_subtype_compl]
    have hle := Fintype.card_subtype_le (fun p : Fin (r + s) × Fin (r + s) => r ≤ p.1.val ∧ p.2.val < r)
    omega
  have hbot :
      Fintype.card { p : Fin (r + s) × Fin (r + s) // r ≤ p.1.val ∧ p.2.val < r } = s * r := by
    let e : { p : Fin (r + s) × Fin (r + s) // r ≤ p.1.val ∧ p.2.val < r } ≃ Fin s × Fin r :=
      { toFun := fun p => (⟨p.val.1.val - r, by have := p.val.1.isLt; have := p.prop.1; omega⟩,
          ⟨p.val.2.val, p.prop.2⟩)
        invFun := fun q => ⟨(⟨q.1.val + r, by have := q.1.isLt; omega⟩,
          ⟨q.2.val, by have := q.2.isLt; omega⟩), ⟨by dsimp; omega, q.2.isLt⟩⟩
        left_inv := fun p => by
          apply Subtype.ext; apply Prod.ext <;> ext <;> dsimp
          · have := p.prop.1; omega
        right_inv := fun q => by
          apply Prod.ext <;> ext <;> dsimp
          · omega }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hbot, Fintype.card_prod, Fintype.card_fin] at hcompl
  nlinarith

lemma finrank_parabolicSubalg (r s : ℕ) :
    Module.finrank k (ParabolicSubalg k r s) = r * r + r * s + s * s := by
  rw [(parabolicEquivFun k r s).finrank_eq, Module.finrank_fintype_fun_eq_card,
    card_parabolic_indices]

lemma part1_proof (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Module.finrank k (LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s)))) = 1 ∧
    Module.finrank k (LinearMap.range (adParabolic k r s (subdiagJordan k (r + s)))) +
      (r * s + 1) = (r + s) * (r + s) := by
  have hker := finrank_ker_adParabolic k r s hr hs
  have : Module.Finite k (ParabolicSubalg k r s) := Module.Finite.equiv (parabolicEquivFun k r s).symm
  have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s))))
  rw [(LinearMap.quotKerEquivRange (adParabolic k r s (subdiagJordan k (r + s)))).finrank_eq] at hrn
  rw [hker, finrank_parabolicSubalg] at hrn
  refine ⟨hker, ?_⟩
  nlinarith

end Part1Dimension

/-! ### Part 2: Reduction of the open dense cell `det C ≠ 0` (`r = s`) -/

section Part2OpenCell

variable (k : Type) [Field k]

lemma part2_exists (r : ℕ) (A B C D : Matrix (Fin r) (Fin r) k) (hC : IsUnit C) :
    ∃ B' D' : Matrix (Fin r) (Fin r) k,
      IsParabolicConj (Matrix.fromBlocks A B C D) (Matrix.fromBlocks 0 B' 1 D') := by
  rcases hC with ⟨u, rfl⟩
  refine ⟨(B - A * (↑u⁻¹ : Matrix (Fin r) (Fin r) k) * D) * (u : Matrix (Fin r) (Fin r) k),
    A + (↑u⁻¹ : Matrix (Fin r) (Fin r) k) * D * (u : Matrix (Fin r) (Fin r) k),
    1, -(A * (↑u⁻¹ : Matrix (Fin r) (Fin r) k)), u⁻¹, ?_⟩
  simp only [Units.val_one, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  have hu1 : (↑u⁻¹ : Matrix (Fin r) (Fin r) k) * (u : Matrix (Fin r) (Fin r) k) = 1 := u.inv_mul
  have hu2 : (u : Matrix (Fin r) (Fin r) k) * (↑u⁻¹ : Matrix (Fin r) (Fin r) k) = 1 := u.mul_inv
  congr 1
  · rw [neg_mul, Matrix.mul_assoc, hu1, Matrix.mul_one, add_neg_cancel]
  · rw [Matrix.mul_assoc, hu2, Matrix.mul_one, neg_mul, sub_eq_add_neg]
  · simp only [add_mul, Matrix.mul_assoc, hu2, Matrix.mul_one, ← add_assoc, neg_add_cancel, zero_add]

lemma part2_iff (r : ℕ) (B₁ D₁ B₂ D₂ : Matrix (Fin r) (Fin r) k) :
    IsParabolicConj (Matrix.fromBlocks 0 B₁ 1 D₁) (Matrix.fromBlocks 0 B₂ 1 D₂) ↔
      ∃ P : (Matrix (Fin r) (Fin r) k)ˣ,
        (P : Matrix (Fin r) (Fin r) k) * B₁ = B₂ * (P : Matrix (Fin r) (Fin r) k) ∧
        (P : Matrix (Fin r) (Fin r) k) * D₁ = D₂ * (P : Matrix (Fin r) (Fin r) k) := by
  constructor
  · rintro ⟨P, Q, R, h⟩
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at h
    have h11 : Q = 0 := by
      have := congrArg Matrix.toBlocks₁₁ h
      simpa using this
    have h21 : (R : Matrix (Fin r) (Fin r) k) = (P : Matrix (Fin r) (Fin r) k) := by
      have := congrArg Matrix.toBlocks₂₁ h
      simpa using this
    have h12 : (P : Matrix (Fin r) (Fin r) k) * B₁ + Q * D₁ = B₂ * (R : Matrix (Fin r) (Fin r) k) := by
      have := congrArg Matrix.toBlocks₁₂ h
      simpa using this
    have h22 : (R : Matrix (Fin r) (Fin r) k) * D₁ = Q + D₂ * (R : Matrix (Fin r) (Fin r) k) := by
      have := congrArg Matrix.toBlocks₂₂ h
      simpa using this
    rw [h11, h21, Matrix.zero_mul, add_zero] at h12
    rw [h11, h21, zero_add] at h22
    exact ⟨P, h12, h22⟩
  · rintro ⟨P, hB, hD⟩
    refine ⟨P, 0, P, ?_⟩
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, hB, hD]

end Part2OpenCell

/-! ### Part 3: Complete classification of `P_{1,1}(k)`-normal forms on `M_2(k)` -/

section Part3DimTwo

variable (k : Type) [Field k]

/-- Convert a nonzero scalar `c : k` into a unit of `Matrix (Fin 1) (Fin 1) k`. -/
def mat1Unit {c : k} (hc : c ≠ 0) : (Matrix (Fin 1) (Fin 1) k)ˣ where
  val := Matrix.of fun _ _ => c
  inv := Matrix.of fun _ _ => c⁻¹
  val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_inv_cancel₀ hc]
  inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, inv_mul_cancel₀ hc]

lemma mat1Unit_val {c : k} (hc : c ≠ 0) :
    ((mat1Unit k hc : (Matrix (Fin 1) (Fin 1) k)ˣ) : Matrix (Fin 1) (Fin 1) k) 0 0 = c := rfl

lemma unit_mat1_ne_zero (P : (Matrix (Fin 1) (Fin 1) k)ˣ) :
    (P : Matrix (Fin 1) (Fin 1) k) 0 0 ≠ 0 := by
  intro h0
  have h1 := congrFun (congrFun P.mul_inv 0) 0
  simp [Matrix.mul_apply, h0] at h1

lemma isParabolicConj_iff_entries (M N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    IsParabolicConj M N ↔
      ∃ (p q r : k), p ≠ 0 ∧ r ≠ 0 ∧
        p * M (Sum.inl 0) (Sum.inl 0) + q * M (Sum.inr 0) (Sum.inl 0) =
          N (Sum.inl 0) (Sum.inl 0) * p ∧
        p * M (Sum.inl 0) (Sum.inr 0) + q * M (Sum.inr 0) (Sum.inr 0) =
          N (Sum.inl 0) (Sum.inl 0) * q + N (Sum.inl 0) (Sum.inr 0) * r ∧
        r * M (Sum.inr 0) (Sum.inl 0) = N (Sum.inr 0) (Sum.inl 0) * p ∧
        r * M (Sum.inr 0) (Sum.inr 0) =
          N (Sum.inr 0) (Sum.inl 0) * q + N (Sum.inr 0) (Sum.inr 0) * r := by
  constructor
  · rintro ⟨P, Q, R, h⟩
    refine ⟨(P : Matrix (Fin 1) (Fin 1) k) 0 0, Q 0 0, (R : Matrix (Fin 1) (Fin 1) k) 0 0,
      unit_mat1_ne_zero k P, unit_mat1_ne_zero k R, ?_, ?_, ?_, ?_⟩
    · have h1 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks] using h1
    · have h1 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks] using h1
    · have h1 := congrFun (congrFun h (Sum.inr 0)) (Sum.inl 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks] using h1
    · have h1 := congrFun (congrFun h (Sum.inr 0)) (Sum.inr 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks] using h1
  · rintro ⟨p, q, r, hp, hr, h11, h12, h21, h22⟩
    refine ⟨mat1Unit k hp, Matrix.of fun _ _ => q, mat1Unit k hr, ?_⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks, mat1Unit]

lemma isParabolicConj_symm {M N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k}
    (h : IsParabolicConj M N) : IsParabolicConj N M := by
  rcases h with ⟨P, Q, R, h⟩
  let g := Matrix.fromBlocks (P : Matrix (Fin 1) (Fin 1) k) Q 0 (R : Matrix (Fin 1) (Fin 1) k)
  let ginv := Matrix.fromBlocks (↑P⁻¹ : Matrix (Fin 1) (Fin 1) k)
    (-((↑P⁻¹ : Matrix _ _ _) * Q * (↑R⁻¹ : Matrix _ _ _))) 0 (↑R⁻¹ : Matrix (Fin 1) (Fin 1) k)
  have hgg : ginv * g = 1 := by
    simp [g, ginv, Matrix.fromBlocks_multiply, Matrix.mul_assoc, ← Matrix.fromBlocks_one]
  have hgg' : g * ginv = 1 := by
    simp only [g, ginv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, Units.mul_inv, mul_neg, ← Matrix.mul_assoc, Units.mul_inv_cancel_left,
      neg_add_cancel, neg_zero, zero_add, ← Matrix.fromBlocks_one]
  refine ⟨P⁻¹, -((↑P⁻¹ : Matrix _ _ _) * Q * (↑R⁻¹ : Matrix _ _ _)), R⁻¹, ?_⟩
  calc ginv * N = ginv * (N * (g * ginv)) := by rw [hgg', Matrix.mul_one]
    _ = ginv * ((N * g) * ginv) := by rw [Matrix.mul_assoc]
    _ = ginv * ((g * M) * ginv) := by rw [h]
    _ = ((ginv * g) * M) * ginv := by simp only [Matrix.mul_assoc]
    _ = M * ginv := by rw [hgg, Matrix.one_mul]

lemma isParabolicConj_trans {L M N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k}
    (h1 : IsParabolicConj L M) (h2 : IsParabolicConj M N) : IsParabolicConj L N := by
  rw [isParabolicConj_iff_entries] at h1 h2 ⊢
  rcases h1 with ⟨p₁, q₁, r₁, hp₁, hr₁, a11, a12, a21, a22⟩
  rcases h2 with ⟨p₂, q₂, r₂, hp₂, hr₂, b11, b12, b21, b22⟩
  refine ⟨p₂ * p₁, p₂ * q₁ + q₂ * r₁, r₂ * r₁, mul_ne_zero hp₂ hp₁, mul_ne_zero hr₂ hr₁,
    ?_, ?_, ?_, ?_⟩
  · linear_combination p₂ * a11 + q₂ * a21 + p₁ * b11
  · linear_combination p₂ * a12 + q₂ * a22 + q₁ * b11 + r₁ * b12
  · linear_combination r₂ * a21 + p₁ * b21
  · linear_combination r₂ * a22 + q₁ * b21 + r₁ * b22

lemma part3_exists (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    ∃ nf : ParabolicNormalForm2 k, IsParabolicConj M nf.toMatrix := by
  set a := M (Sum.inl 0) (Sum.inl 0)
  set b := M (Sum.inl 0) (Sum.inr 0)
  set c := M (Sum.inr 0) (Sum.inl 0)
  set d := M (Sum.inr 0) (Sum.inr 0)
  by_cases hc : c ≠ 0
  · refine ⟨ParabolicNormalForm2.companion (b * c - a * d) (a + d), ?_⟩
    rw [isParabolicConj_iff_entries]
    refine ⟨1, -a * c⁻¹, c⁻¹, one_ne_zero, inv_ne_zero hc, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq,
        Matrix.of_apply] <;>
      field_simp [hc] <;> ring
  · push_neg at hc
    by_cases had : a ≠ d
    · refine ⟨ParabolicNormalForm2.diagDistinct a d had, ?_⟩
      rw [isParabolicConj_iff_entries]
      have hc' : M (Sum.inr 0) (Sum.inl 0) = 0 := hc
      have hsub' : M (Sum.inl 0) (Sum.inl 0) - M (Sum.inr 0) (Sum.inr 0) ≠ 0 := sub_ne_zero.mpr had
      refine ⟨1, b * (a - d)⁻¹, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
        simp [ParabolicNormalForm2.toMatrix, a, b, c, d, hc'] <;>
        field_simp [hsub'] <;> ring
    · push_neg at had
      by_cases hb : b ≠ 0
      · refine ⟨ParabolicNormalForm2.jordan a, ?_⟩
        rw [isParabolicConj_iff_entries]
        have hc' : M (Sum.inr 0) (Sum.inl 0) = 0 := hc
        have had' : M (Sum.inl 0) (Sum.inl 0) = M (Sum.inr 0) (Sum.inr 0) := had
        have hb' : M (Sum.inl 0) (Sum.inr 0) ≠ 0 := hb
        refine ⟨b⁻¹, 0, 1, inv_ne_zero hb, one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
          simp [ParabolicNormalForm2.toMatrix, a, b, c, d, hc', had'] <;>
          field_simp [hb']
      · push_neg at hb
        refine ⟨ParabolicNormalForm2.scalar a, ?_⟩
        rw [isParabolicConj_iff_entries]
        refine ⟨1, 0, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
          simp [ParabolicNormalForm2.toMatrix, a, b, c, d, hc, had, hb]

lemma part3_nf_eq_of_conj {nf₁ nf₂ : ParabolicNormalForm2 k}
    (h : IsParabolicConj nf₁.toMatrix nf₂.toMatrix) : nf₁ = nf₂ := by
  rw [isParabolicConj_iff_entries] at h
  rcases h with ⟨p, q, r, hp, hr, h11, h12, h21, h22⟩
  cases nf₁ with
  | companion b₁ d₁ =>
    cases nf₂ with
    | companion b₂ d₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq,
        Matrix.of_apply, mul_zero, zero_mul, zero_add, mul_one, one_mul] at h11 h12 h21 h22
      have hq : q = 0 := h11
      have hrp : r = p := h21
      rw [hq, hrp, zero_mul, add_zero] at h12; rw [hq, hrp, zero_add] at h22
      have hb : b₁ = b₂ := mul_left_cancel₀ hp (h12.trans (mul_comm b₂ p))
      have hd : d₁ = d₂ := mul_left_cancel₀ hp (h22.trans (mul_comm d₂ p))
      rw [hb, hd]
    | diagDistinct a₂ d₂ hne =>
      simp [ParabolicNormalForm2.toMatrix] at h21; exact absurd h21 hr
    | jordan a₂ =>
      simp [ParabolicNormalForm2.toMatrix] at h21; exact absurd h21 hr
    | scalar a₂ =>
      simp [ParabolicNormalForm2.toMatrix] at h21; exact absurd h21 hr
  | diagDistinct a₁ d₁ hne₁ =>
    cases nf₂ with
    | companion b₂ d₂ =>
      simp [ParabolicNormalForm2.toMatrix] at h21; exact absurd h21.symm hp
    | diagDistinct a₂ d₂ hne₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add] at h11 h22
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      have hd : d₁ = d₂ := mul_left_cancel₀ hr (h22.trans (mul_comm d₂ r))
      subst ha; subst hd; rfl
    | jordan a₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add] at h11 h22
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      have hd : d₁ = a₂ := mul_left_cancel₀ hr (h22.trans (mul_comm a₂ r))
      exact absurd (ha.trans hd.symm) hne₁
    | scalar a₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add] at h11 h22
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      have hd : d₁ = a₂ := mul_left_cancel₀ hr (h22.trans (mul_comm a₂ r))
      exact absurd (ha.trans hd.symm) hne₁
  | jordan a₁ =>
    cases nf₂ with
    | companion b₂ d₂ =>
      simp [ParabolicNormalForm2.toMatrix] at h21; exact absurd h21.symm hp
    | diagDistinct a₂ d₂ hne₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add] at h11 h22
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      have hd : a₁ = d₂ := mul_left_cancel₀ hr (h22.trans (mul_comm d₂ r))
      exact absurd (ha.symm.trans hd) hne₂
    | jordan a₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.of_apply, mul_zero, add_zero] at h11
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      rw [ha]
    | scalar a₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq,
        Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h11 h12
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      rw [ha] at h12
      have hp0 : p = 0 := by linear_combination h12
      exact absurd hp0 hp
  | scalar a₁ =>
    cases nf₂ with
    | companion b₂ d₂ =>
      simp [ParabolicNormalForm2.toMatrix] at h21; exact absurd h21.symm hp
    | diagDistinct a₂ d₂ hne₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add] at h11 h22
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      have hd : a₁ = d₂ := mul_left_cancel₀ hr (h22.trans (mul_comm d₂ r))
      exact absurd (ha.symm.trans hd) hne₂
    | jordan a₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply_eq,
        Matrix.of_apply, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h11 h12
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      rw [ha] at h12
      have hr0 : r = 0 := by linear_combination -h12
      exact absurd hr0 hr
    | scalar a₂ =>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.of_apply, mul_zero, add_zero] at h11
      have ha : a₁ = a₂ := mul_left_cancel₀ hp (h11.trans (mul_comm a₂ p))
      rw [ha]

lemma part3_proof (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    ∃! nf : ParabolicNormalForm2 k, IsParabolicConj M nf.toMatrix := by
  rcases part3_exists k M with ⟨nf, hnf⟩
  refine ⟨nf, hnf, fun nf' hnf' => ?_⟩
  exact part3_nf_eq_of_conj k (isParabolicConj_trans k (isParabolicConj_symm k hnf') hnf)

end Part3DimTwo

end OMA.P_mo_282776

theorem OMA.solution : type_of% @OMA.S_mo_282776.main :=
  fun k _ =>
    ⟨OMA.P_mo_282776.part1_proof k,
     OMA.P_mo_282776.part2_exists k,
     OMA.P_mo_282776.part2_iff k,
     OMA.P_mo_282776.part3_proof k⟩
