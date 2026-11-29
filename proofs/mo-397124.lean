import OMAStatements.S_mo_397124
import Mathlib

/-!
Disproof of the affirmative answer to Question 1 of MathOverflow question 397124: there is a
connected poset with 39 elements whose matrix U = C + C^T has 19 positive and 20 negative
eigenvalues.

The poset. Take the Paley design with parameters (19, 9, 4): points and blocks are the residues
modulo 19, and the point i lies on the block j when i - j is a nonzero square modulo 19. The
poset `P0` has the 19 points, the 19 blocks and one top element; a point is below the blocks
through it, and every point and block is below the top. With the 0/1 incidence matrix B, in the
order points, blocks, top,

  U = [ 2I   B   1 ]
      [ B^T  2I  1 ]
      [ 1^T  1^T 2 ],

and the design gives B 1 = 9 1 and B B^T = 5 I + 4 J (`B_row`, `B_pair`, checked by computation
over the 19 residues).

A negative subspace. For x in R^19 and b in R put s = sum of the x_i and

  v(x, b) = (2 x,  -B^T x + 2 b 1,  4 s - 20 b).

A direct computation with the two design identities (`quad_phi`) gives

  v^T U v = -2 |x|^2 - 32 s^2 + 264 s b - 568 b^2
          = -2 |x|^2 - (8 s - 33 b)^2 / 2 - 47 b^2 / 2,

which is negative unless x = 0 and b = 0 (`phi_neg`). So U is negative definite on the image of
an injective linear map from a space of dimension 20.

Counting eigenvalues. If a real symmetric matrix is negative on the nonzero vectors of the image
of a linear map from a space of dimension d, then at least d of its eigenvalues are negative
(`neg_eigs`): otherwise some nonzero vector of that space is mapped to a vector orthogonal to all
eigenvectors with negative eigenvalue, and on such a vector the quadratic form is a nonnegative
combination of squares by the spectral theorem. Hence U has at least 20 negative eigenvalues.
It has 39 eigenvalues in all, so at most 19 are positive, and the inequality of the question
fails.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_mo_397124

open Finset Matrix

/-- If a real symmetric matrix is negative on the nonzero vectors in the image of a linear map
defined on a space of dimension `d`, then at least `d` of its eigenvalues are negative. -/
lemma neg_eigs {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian)
    {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (φ : W →ₗ[ℝ] (n → ℝ)) (hφ : ∀ w : W, w ≠ 0 → φ w ⬝ᵥ (A *ᵥ φ w) < 0) :
    Module.finrank ℝ W ≤ (univ.filter fun i => hA.eigenvalues i < 0).card := by
  by_contra hlt
  have hlt' : (univ.filter fun i => hA.eigenvalues i < 0).card < Module.finrank ℝ W :=
    not_le.mp hlt
  obtain ⟨V, hspec⟩ : ∃ V : Matrix n n ℝ, A = V * diagonal hA.eigenvalues * Vᵀ := by
    refine ⟨(hA.eigenvectorUnitary : Matrix n n ℝ), ?_⟩
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    simpa using h
  have hQ : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ i, hA.eigenvalues i * ((Vᵀ *ᵥ x) i) ^ 2 := by
    intro x
    have h1 : x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((V * diagonal hA.eigenvalues * Vᵀ) *ᵥ x) :=
      congrArg (fun M : Matrix n n ℝ => x ⬝ᵥ (M *ᵥ x)) hspec
    rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    unfold dotProduct
    apply sum_congr rfl
    intro i _
    rw [mulVec_diagonal]
    ring
  let ψ : W →ₗ[ℝ] ({i // hA.eigenvalues i < 0} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // hA.eigenvalues i < 0} → n)) ∘ₗ
      (Matrix.mulVecLin Vᵀ) ∘ₗ φ
  have hker : LinearMap.ker ψ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    exact hlt'
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hneg := hφ w hw0
  rw [hQ] at hneg
  have hnonneg : 0 ≤ ∑ i, hA.eigenvalues i * ((Vᵀ *ᵥ φ w) i) ^ 2 := by
    apply sum_nonneg
    intro i _
    by_cases hi : hA.eigenvalues i < 0
    · have h0 : (Vᵀ *ᵥ φ w) i = 0 := by
        have := congrFun (LinearMap.mem_ker.mp hw) ⟨i, hi⟩
        rw [mulVec_transpose]
        simpa [ψ] using this
      rw [h0]; simp
    · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
  linarith

/-- The nonzero squares modulo 19. -/
def QR : Finset (Fin 19) := {1, 4, 5, 6, 7, 9, 11, 16, 17}

/-- Incidence in the Paley design with parameters (19, 9, 4): the point `i` lies on the
block `j`. -/
def inc (i j : Fin 19) : Prop := i - j ∈ QR

instance : DecidableRel inc := fun i j => inferInstanceAs (Decidable (i - j ∈ QR))

lemma row_card : ∀ i : Fin 19, (univ.filter fun j => inc i j).card = 9 := by decide

lemma pair_card : ∀ i i' : Fin 19,
    (univ.filter fun j => inc i j ∧ inc i' j).card = if i = i' then 9 else 4 := by decide

/-- The incidence matrix, with real entries. -/
def B (i j : Fin 19) : ℝ := if inc i j then 1 else 0

lemma B_row (i : Fin 19) : ∑ j, B i j = 9 := by
  unfold B
  rw [sum_boole, row_card]
  norm_num

lemma B_pair (i i' : Fin 19) : ∑ j, B i j * B i' j = if i = i' then 9 else 4 := by
  have h : ∀ j, B i j * B i' j = if inc i j ∧ inc i' j then (1 : ℝ) else 0 := by
    intro j
    unfold B
    by_cases h1 : inc i j <;> by_cases h2 : inc i' j <;> simp [h1, h2]
  rw [sum_congr rfl (fun j _ => h j), sum_boole, pair_card]
  split_ifs <;> norm_num

/-- The 39 elements of the counterexample: 19 points, 19 blocks and a top element. -/
inductive P0 : Type
  | pt (i : Fin 19) : P0
  | blk (j : Fin 19) : P0
  | top : P0
  deriving DecidableEq

/-- `P0` as a sum type, used to enumerate it. -/
def equivSum : P0 ≃ Fin 19 ⊕ Fin 19 ⊕ Unit where
  toFun
    | P0.pt i => Sum.inl i
    | P0.blk j => Sum.inr (Sum.inl j)
    | P0.top => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl i => P0.pt i
    | Sum.inr (Sum.inl j) => P0.blk j
    | Sum.inr (Sum.inr _) => P0.top
  left_inv := by rintro (i | j | _) <;> rfl
  right_inv := by rintro (i | j | u) <;> rfl

instance : Fintype P0 := Fintype.ofEquiv _ equivSum.symm

/-- The order: a point is below the blocks through it, and every point and block is below the
top element. -/
def le0 : P0 → P0 → Prop
  | P0.pt i, P0.pt i' => i = i'
  | P0.pt i, P0.blk j => inc i j
  | P0.pt _, P0.top => True
  | P0.blk _, P0.pt _ => False
  | P0.blk j, P0.blk j' => j = j'
  | P0.blk _, P0.top => True
  | P0.top, P0.pt _ => False
  | P0.top, P0.blk _ => False
  | P0.top, P0.top => True

instance : PartialOrder P0 where
  le := le0
  le_refl := by
    rintro (i | j | _) <;> simp [le0]
  le_trans := by
    rintro (i | j | _) (i' | j' | _) (i'' | j'' | _) h1 h2 <;>
      simp only [le0] at h1 h2 ⊢ <;>
      first
        | exact h1.trans h2
        | (subst h1; exact h2)
        | (subst h2; exact h1)
  le_antisymm := by
    rintro (i | j | _) (i' | j' | _) h1 h2 <;> simp only [le0] at h1 h2 <;>
      first
        | (subst h1; rfl)
        | rfl

noncomputable instance : DecidableRel (fun a b : P0 => a ≤ b) := Classical.decRel _

lemma le_pp (i i' : Fin 19) : (P0.pt i ≤ P0.pt i') ↔ i = i' := Iff.rfl
lemma le_pb (i j : Fin 19) : (P0.pt i ≤ P0.blk j) ↔ inc i j := Iff.rfl
lemma le_pt (i : Fin 19) : (P0.pt i ≤ P0.top) ↔ True := Iff.rfl
lemma le_bp (j i : Fin 19) : (P0.blk j ≤ P0.pt i) ↔ False := Iff.rfl
lemma le_bb (j j' : Fin 19) : (P0.blk j ≤ P0.blk j') ↔ j = j' := Iff.rfl
lemma le_bt (j : Fin 19) : (P0.blk j ≤ P0.top) ↔ True := Iff.rfl
lemma le_tp (i : Fin 19) : (P0.top ≤ P0.pt i) ↔ False := Iff.rfl
lemma le_tb (j : Fin 19) : (P0.top ≤ P0.blk j) ↔ False := Iff.rfl
lemma le_tt : (P0.top ≤ P0.top) ↔ True := Iff.rfl

lemma connected0 : IsConnectedPoset P0 := by
  have htop : ∀ a : P0, a ≤ P0.top := by
    rintro (i | j | _)
    · exact (le_pt i).mpr trivial
    · exact (le_bt j).mpr trivial
    · exact le_tt.mpr trivial
  intro a b
  have h1 : Relation.ReflTransGen (fun x y : P0 => x ≤ y ∨ y ≤ x) a P0.top :=
    Relation.ReflTransGen.single (Or.inl (htop a))
  exact h1.tail (Or.inr (htop b))

lemma entry (a b : P0) :
    U P0 a b = (if a ≤ b then (1 : ℝ) else 0) + (if b ≤ a then 1 else 0) := by
  rfl

lemma hermitian0 : (U P0).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  rw [entry, entry]
  simp [add_comm]

lemma sum_P0 (F : P0 → ℝ) : ∑ a : P0, F a =
    ∑ i : Fin 19, F (P0.pt i) + (∑ j : Fin 19, F (P0.blk j) + F P0.top) := by
  rw [← Equiv.sum_comp equivSum.symm F, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [equivSum]

lemma card_P0 : Fintype.card P0 = 39 := by
  rw [Fintype.card_congr equivSum]
  simp

/-- A vector on the poset, given by its values on the points, on the blocks and at the top. -/
def mkVec (x y : Fin 19 → ℝ) (g : ℝ) : P0 → ℝ
  | P0.pt i => x i
  | P0.blk j => y j
  | P0.top => g

lemma mulVec_pt (x y : Fin 19 → ℝ) (g : ℝ) (i : Fin 19) :
    (U P0 *ᵥ mkVec x y g) (P0.pt i) = 2 * x i + ∑ j, B i j * y j + g := by
  simp only [mulVec, dotProduct, sum_P0, entry, le_pp, le_pb, le_pt, le_bp, le_tp, mkVec]
  simp only [B, if_true, if_false, add_zero, one_mul, add_mul, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq, mem_univ, eq_comm]
  ring

lemma mulVec_blk (x y : Fin 19 → ℝ) (g : ℝ) (j : Fin 19) :
    (U P0 *ᵥ mkVec x y g) (P0.blk j) =
      ∑ i, B i j * x i + 2 * y j + g := by
  simp only [mulVec, dotProduct, sum_P0, entry, le_pb, le_bp, le_bb, le_bt, le_tb, mkVec]
  simp only [B, if_true, if_false, add_zero, zero_add, one_mul, add_mul, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq, mem_univ, eq_comm]
  ring

lemma mulVec_top (x y : Fin 19 → ℝ) (g : ℝ) :
    (U P0 *ᵥ mkVec x y g) P0.top =
      ∑ i, x i + ∑ j, y j + 2 * g := by
  simp only [mulVec, dotProduct, sum_P0, entry, le_pt, le_bt, le_tp, le_tb, le_tt, mkVec]
  simp only [if_true, if_false, zero_add, one_mul]
  ring

/-- The quadratic form of `U` on a vector given by its three components. -/
lemma quad_form (x y : Fin 19 → ℝ) (g : ℝ) :
    mkVec x y g ⬝ᵥ (U P0 *ᵥ mkVec x y g) =
      ∑ i, x i * (2 * x i + ∑ j, B i j * y j + g) +
        (∑ j, y j * (∑ i, B i j * x i + 2 * y j + g) +
          g * (∑ i, x i + ∑ j, y j + 2 * g)) := by
  unfold dotProduct
  rw [sum_P0]
  simp only [mulVec_pt, mulVec_blk, mulVec_top, mkVec]

/-- Column sums of `B^T x`. -/
lemma sum_w (x : Fin 19 → ℝ) : ∑ j, ∑ i, B i j * x i = 9 * ∑ i, x i := by
  rw [sum_comm]
  have h : ∀ i, ∑ j, B i j * x i = 9 * x i := by
    intro i
    rw [← sum_mul, B_row]
  rw [sum_congr rfl (fun i _ => h i), ← mul_sum]

/-- `|B^T x|^2 = 5 |x|^2 + 4 (sum x)^2`, from `B B^T = 5 I + 4 J`. -/
lemma sum_w_sq (x : Fin 19 → ℝ) :
    ∑ j, (∑ i, B i j * x i) ^ 2 = 5 * ∑ i, x i ^ 2 + 4 * (∑ i, x i) ^ 2 := by
  have h1 : ∀ j, (∑ i, B i j * x i) ^ 2 = ∑ i, ∑ i', (B i j * x i) * (B i' j * x i') := by
    intro j
    rw [pow_two, sum_mul_sum]
  have h2 : ∀ i i', ∑ j, (B i j * x i) * (B i' j * x i') =
      x i * x i' * (if i = i' then (9 : ℝ) else 4) := by
    intro i i'
    rw [← B_pair i i', mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have h3 : ∀ i, ∑ i', x i * x i' * (if i = i' then (9 : ℝ) else 4) =
      5 * x i ^ 2 + 4 * (x i * ∑ i', x i') := by
    intro i
    have h4 : ∀ i', x i * x i' * (if i = i' then (9 : ℝ) else 4) =
        4 * (x i * x i') + (if i = i' then 5 * (x i * x i') else 0) := by
      intro i'
      split_ifs <;> ring
    rw [sum_congr rfl (fun i' _ => h4 i'), sum_add_distrib, sum_ite_eq, if_pos (mem_univ i),
      ← mul_sum, ← mul_sum]
    ring
  calc ∑ j, (∑ i, B i j * x i) ^ 2
      = ∑ j, ∑ i, ∑ i', (B i j * x i) * (B i' j * x i') := sum_congr rfl (fun j _ => h1 j)
    _ = ∑ i, ∑ j, ∑ i', (B i j * x i) * (B i' j * x i') := sum_comm
    _ = ∑ i, ∑ i', ∑ j, (B i j * x i) * (B i' j * x i') :=
        sum_congr rfl (fun i _ => sum_comm)
    _ = ∑ i, ∑ i', x i * x i' * (if i = i' then (9 : ℝ) else 4) :=
        sum_congr rfl (fun i _ => sum_congr rfl (fun i' _ => h2 i i'))
    _ = ∑ i, (5 * x i ^ 2 + 4 * (x i * ∑ i', x i')) := sum_congr rfl (fun i _ => h3 i)
    _ = 5 * ∑ i, x i ^ 2 + 4 * (∑ i, x i) ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul]
        ring

/-- The parametrisation of a 20-dimensional space of vectors on which `U` is negative. -/
def phiFun (w : (Fin 19 → ℝ) × ℝ) : P0 → ℝ :=
  mkVec (fun i => 2 * w.1 i) (fun j => -(∑ i, B i j * w.1 i) + 2 * w.2)
    (4 * ∑ i, w.1 i - 20 * w.2)

/-- The value of the quadratic form on the parametrised vectors. -/
lemma quad_phi (x : Fin 19 → ℝ) (b : ℝ) :
    phiFun (x, b) ⬝ᵥ (U P0 *ᵥ phiFun (x, b)) =
      -2 * ∑ i, x i ^ 2 - 32 * (∑ i, x i) ^ 2 + 264 * (∑ i, x i) * b - 568 * b ^ 2 := by
  unfold phiFun
  rw [quad_form]
  have hw1 := sum_w x
  have hw2 := sum_w_sq x
  have hA1 : ∀ i, ∑ j, B i j * (-(∑ i', B i' j * x i') + 2 * b) =
      -(∑ j, B i j * ∑ i', B i' j * x i') + 18 * b := by
    intro i
    have h : ∀ j, B i j * (-(∑ i', B i' j * x i') + 2 * b) =
        -(B i j * ∑ i', B i' j * x i') + (2 * b) * B i j := by
      intro j; ring
    rw [sum_congr rfl (fun j _ => h j), sum_add_distrib, sum_neg_distrib, ← mul_sum, B_row]
    ring
  have hA2 : ∑ i, x i * ∑ j, B i j * ∑ i', B i' j * x i' = ∑ j, (∑ i, B i j * x i) ^ 2 := by
    have h : ∀ i, x i * ∑ j, B i j * ∑ i', B i' j * x i' =
        ∑ j, (B i j * x i) * ∑ i', B i' j * x i' := by
      intro i
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    rw [sum_congr rfl (fun i _ => h i), sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, pow_two]
  have hA3 : ∀ j, ∑ i, B i j * (2 * x i) = 2 * ∑ i, B i j * x i := by
    intro j
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hS2 : ∑ i, 2 * x i = 2 * ∑ i, x i := by rw [mul_sum]
  -- first component
  have hT1 : ∑ i, 2 * x i * (2 * (2 * x i) + ∑ j, B i j * (-(∑ i', B i' j * x i') + 2 * b) +
      (4 * ∑ i, x i - 20 * b)) =
      8 * ∑ i, x i ^ 2 - 2 * ∑ j, (∑ i, B i j * x i) ^ 2 +
        (36 * b + 2 * (4 * ∑ i, x i - 20 * b)) * ∑ i, x i := by
    have h : ∀ i, 2 * x i * (2 * (2 * x i) + ∑ j, B i j * (-(∑ i', B i' j * x i') + 2 * b) +
        (4 * ∑ i, x i - 20 * b)) =
        8 * x i ^ 2 - 2 * (x i * ∑ j, B i j * ∑ i', B i' j * x i') +
          (36 * b + 2 * (4 * ∑ i, x i - 20 * b)) * x i := by
      intro i
      rw [hA1 i]
      ring
    rw [sum_congr rfl (fun i _ => h i), sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, hA2]
  -- second component
  have hT2 : ∑ j, (-(∑ i, B i j * x i) + 2 * b) * (∑ i, B i j * (2 * x i) +
      2 * (-(∑ i, B i j * x i) + 2 * b) + (4 * ∑ i, x i - 20 * b)) =
      (4 * b + (4 * ∑ i, x i - 20 * b)) * (-(9 * ∑ i, x i) + 38 * b) := by
    have h : ∀ j, (-(∑ i, B i j * x i) + 2 * b) * (∑ i, B i j * (2 * x i) +
        2 * (-(∑ i, B i j * x i) + 2 * b) + (4 * ∑ i, x i - 20 * b)) =
        (4 * b + (4 * ∑ i, x i - 20 * b)) * (-(∑ i, B i j * x i)) +
          (4 * b + (4 * ∑ i, x i - 20 * b)) * (2 * b) := by
      intro j
      rw [hA3 j]
      ring
    rw [sum_congr rfl (fun j _ => h j), sum_add_distrib, ← mul_sum, sum_neg_distrib, hw1,
      sum_const, card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  -- third component
  have hT3 : ∑ j, (-(∑ i, B i j * x i) + 2 * b) = -(9 * ∑ i, x i) + 38 * b := by
    rw [sum_add_distrib, sum_neg_distrib, hw1, sum_const, card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [hT1, hT2, hT3, hS2, hw2]
  ring

/-- The parametrisation as a linear map. -/
def phi : ((Fin 19 → ℝ) × ℝ) →ₗ[ℝ] (P0 → ℝ) where
  toFun := phiFun
  map_add' := by
    intro w w'
    funext a
    rcases a with (i | j | _)
    · show 2 * (w + w').1 i = 2 * w.1 i + 2 * w'.1 i
      simp only [Prod.fst_add, Pi.add_apply]
      ring
    · show -(∑ i, B i j * (w + w').1 i) + 2 * (w + w').2 =
        (-(∑ i, B i j * w.1 i) + 2 * w.2) + (-(∑ i, B i j * w'.1 i) + 2 * w'.2)
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]
      ring
    · show 4 * ∑ i, (w + w').1 i - 20 * (w + w').2 =
        (4 * ∑ i, w.1 i - 20 * w.2) + (4 * ∑ i, w'.1 i - 20 * w'.2)
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
      ring
  map_smul' := by
    intro c w
    funext a
    rcases a with (i | j | _)
    · show 2 * (c • w).1 i = c * (2 * w.1 i)
      simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      ring
    · show -(∑ i, B i j * (c • w).1 i) + 2 * (c • w).2 =
        c * (-(∑ i, B i j * w.1 i) + 2 * w.2)
      have h : ∀ i, B i j * (c • w).1 i = c * (B i j * w.1 i) := by
        intro i
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
        ring
      rw [sum_congr rfl (fun i _ => h i), ← mul_sum]
      simp only [Prod.smul_snd, smul_eq_mul]
      ring
    · show 4 * ∑ i, (c • w).1 i - 20 * (c • w).2 = c * (4 * ∑ i, w.1 i - 20 * w.2)
      have h : ∀ i, (c • w).1 i = c * w.1 i := by
        intro i
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      rw [sum_congr rfl (fun i _ => h i), ← mul_sum]
      simp only [Prod.smul_snd, smul_eq_mul]
      ring

lemma phi_neg (w : (Fin 19 → ℝ) × ℝ) (hw : w ≠ 0) :
    phi w ⬝ᵥ (U P0 *ᵥ phi w) < 0 := by
  obtain ⟨x, b⟩ := w
  show phiFun (x, b) ⬝ᵥ (U P0 *ᵥ phiFun (x, b)) < 0
  rw [quad_phi]
  by_contra hge
  have hge' := not_lt.mp hge
  have hX : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  have hb2 : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg (8 * (∑ i, x i) - 33 * b)]
  have hb : b = 0 := by
    have h0 : b ^ 2 = 0 := le_antisymm hb2 (sq_nonneg b)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
  have hX0 : ∑ i, x i ^ 2 = 0 := by
    nlinarith [sq_nonneg (8 * (∑ i, x i) - 33 * b), sq_nonneg b]
  have hx : x = 0 := by
    funext i
    have h1 := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hX0 i (mem_univ i)
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
  exact hw (by rw [hx, hb]; rfl)

end OMA.S_mo_397124

open OMA.S_mo_397124 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397124.main) := by
  intro h
  have hU := hermitian0
  have hmain := h P0 connected0 hU
  have hneg : 20 ≤ (univ.filter fun i => hU.eigenvalues i < 0).card := by
    have h1 := neg_eigs (U P0) hU phi phi_neg
    have h2 : Module.finrank ℝ ((Fin 19 → ℝ) × ℝ) = 20 := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
      simp
    omega
  have hdisj : Disjoint (univ.filter fun i => hU.eigenvalues i < 0)
      (univ.filter fun i => 0 < hU.eigenvalues i) := by
    rw [disjoint_filter]
    intro i _ h1 h2
    linarith
  have hsum : (univ.filter fun i => hU.eigenvalues i < 0).card +
      (univ.filter fun i => 0 < hU.eigenvalues i).card ≤ 39 := by
    rw [← card_union_of_disjoint hdisj, ← card_P0]
    exact card_le_univ _
  omega
