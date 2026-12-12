import OMAStatements.S_mo_328271
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-
Crux. For every field K and every d : ℕ, put V = Fin d → K. For all
K-linear maps A, C : (Fin 2 → V) →ₗ[K] (Fin 2 → V) and
B : (Fin 6 → V) →ₗ[K] (Fin 6 → V), assume that for all
x : Fin 2 → V and y : Fin 6 → V,
A (tBlock2 x) = tBlock2 (A x), C (tBlock2 x) = tBlock2 (C x),
B (tBlock6 y) = tBlock6 (B y), A (diffGBlock y) = diffGBlock (B y),
and B (diffFBlock x) = diffFBlock (C x). Then there exists a K-linear
map P : V →ₗ[K] V such that for all v : V,
P (jordanShift v) = jordanShift (P v), and for each M among A, B, C
with s the corresponding number of blocks, for all i j : Fin s and
v : V, i < j implies M (Pi.single j v) i = 0, and
M (Pi.single i v) i = P v.
-/

open OMA.S_mo_328271
open scoped BigOperators

private abbrev Blocks (K : Type*) (d s : ℕ) := Fin s → Fin d → K

private def gradeMap {K : Type*} [Field K] {m n : ℕ} {C D : TruncComplex K m n}
    (f : ComplexHom C D) (i : Fin n) : (Fin (C.dim i) → K) →ₗ[K] (Fin (D.dim i) → K) where
  toFun := f.map i
  map_add' := f.map_add i
  map_smul' := f.map_smul i

private theorem scalar_eq_zero_or_one {K : Type*} [Field K] {a : K}
    (h : a * a = a) : a = 0 ∨ a = 1 := by
  have h' : a * (a - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  exact (mul_eq_zero.mp h').imp id sub_eq_zero.mp

private theorem unpack_pack {K : Type*} {d s : ℕ} (hd : 0 < d) (x : Blocks K d s) :
    unpackBlock (packBlock hd x) = x := by
  funext i r
  have hdiv : (i.val * d + r.val) / d = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (i.val * d + r.val) % d = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  simp only [unpackBlock, packBlock]
  congr 1 <;> exact Fin.ext (by assumption)

private theorem pack_unpack {K : Type*} {d s : ℕ} (hd : 0 < d) (x : Fin (s * d) → K) :
    packBlock hd (unpackBlock x) = x := by
  funext i
  apply congrArg x
  apply Fin.ext
  change i.val / d * d + i.val % d = i.val
  rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

private def packLinear {K : Type*} [Field K] {d s : ℕ} (hd : 0 < d) :
    Blocks K d s →ₗ[K] (Fin (s * d) → K) where
  toFun := packBlock hd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def unpackLinear {K : Type*} [Field K] {d s : ℕ} :
    (Fin (s * d) → K) →ₗ[K] Blocks K d s where
  toFun := unpackBlock
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def blockCoeff {K : Type*} [Field K] {d s : ℕ}
    (M : Blocks K d s →ₗ[K] Blocks K d s) (i j : Fin s) : (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun v := M (Pi.single j v) i
  map_add' v w := by rw [Pi.single_add, map_add]; rfl
  map_smul' c v := by rw [Pi.single_smul, map_smul]; rfl

private theorem apply_diagonal {K : Type*} [Field K] {d s : ℕ}
    (M : Blocks K d s →ₗ[K] Blocks K d s)
    (htri : ∀ i j : Fin s, i < j → ∀ v, blockCoeff M i j v = 0)
    (x : Blocks K d s) (i : Fin s) (hx : ∀ j : Fin s, j < i → x j = 0) :
    M x i = blockCoeff M i i (x i) := by
  have decomp : ∑ j : Fin s, Pi.single j (x j) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← decomp, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    change blockCoeff M i j (x j) = 0
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hx j h, map_zero]
    · exact htri i j h (x j)
  · simp

private theorem triangular_idempotent {K : Type*} [Field K] {d s : ℕ}
    (M : Blocks K d s →ₗ[K] Blocks K d s)
    (htri : ∀ i j : Fin s, i < j → ∀ v, blockCoeff M i j v = 0)
    (hid : ∀ x, M (M x) = M x) :
    ((∀ i v, blockCoeff M i i v = 0) → ∀ x, M x = 0) ∧
    ((∀ i v, blockCoeff M i i v = v) → ∀ x, M x = x) := by
  constructor
  · intro hdiag x
    funext i
    change M x i = 0
    induction i using WellFounded.induction (measure (fun i : Fin s => i.val)).wf with
    | h i ih =>
      rw [← congrFun (hid x) i, apply_diagonal M htri _ _ (fun j hj => ih j hj), hdiag]
  · intro hdiag x
    have hsub : M (M x - x) = 0 := by rw [map_sub, hid, sub_self]
    funext i
    induction i using WellFounded.induction (measure (fun i : Fin s => i.val)).wf with
    | h i ih =>
      have he := apply_diagonal M htri (M x - x) i (fun j hj => by
        change M x j - x j = 0
        rw [ih j hj, sub_self])
      rw [hsub, hdiag] at he
      exact sub_eq_zero.mp he.symm

private theorem two_block_shape {K : Type*} [Field K] {d : ℕ}
    (M : Blocks K d 2 →ₗ[K] Blocks K d 2)
    (ht : ∀ x, M (tBlock2 x) = tBlock2 (M x)) (v : Fin d → K) :
    (∀ i j : Fin 2, i < j → blockCoeff M i j v = 0) ∧
    (blockCoeff M 1 1 v = blockCoeff M 0 0 v) := by
  have ts0 : tBlock2 (Pi.single (0 : Fin 2) v) = Pi.single 1 v := by
    funext i
    fin_cases i <;> rfl
  have h00 : blockCoeff M 0 1 v = 0 := by
    have h := congrFun (ht (Pi.single (0 : Fin 2) v)) (0 : Fin 2)
    rw [ts0] at h
    exact h
  have h10 : blockCoeff M 1 1 v = blockCoeff M 0 0 v := by
    have h := congrFun (ht (Pi.single (0 : Fin 2) v)) (1 : Fin 2)
    rw [ts0] at h
    exact h
  refine ⟨?_, h10⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> (try simp +decide at hij)
  exact h00

-- The two shift chains visit blocks 0, 1, 3, 5 and 2, 4.
private theorem six_block_shape {K : Type*} [Field K] {d : ℕ}
    (M : Blocks K d 6 →ₗ[K] Blocks K d 6)
    (ht : ∀ x, M (tBlock6 x) = tBlock6 (M x)) (v : Fin d → K) :
    (∀ i j : Fin 6, i < j → blockCoeff M i j v = 0) ∧
    (blockCoeff M 1 1 v = blockCoeff M 0 0 v) ∧
    (blockCoeff M 3 3 v = blockCoeff M 0 0 v) ∧
    (blockCoeff M 4 4 v = blockCoeff M 2 2 v) ∧
    (blockCoeff M 5 5 v = blockCoeff M 0 0 v) ∧
    (blockCoeff M 4 3 v = 0) := by
  have ts0 : tBlock6 (Pi.single (0 : Fin 6) v) = Pi.single 1 v := by
    funext i
    fin_cases i <;> rfl
  have ts1 : tBlock6 (Pi.single (1 : Fin 6) v) = Pi.single 3 v := by
    funext i
    fin_cases i <;> rfl
  have ts2 : tBlock6 (Pi.single (2 : Fin 6) v) = Pi.single 4 v := by
    funext i
    fin_cases i <;> rfl
  have ts3 : tBlock6 (Pi.single (3 : Fin 6) v) = Pi.single 5 v := by
    funext i
    fin_cases i <;> rfl
  have ts4 : tBlock6 (Pi.single (4 : Fin 6) v) = 0 := by
    funext i
    fin_cases i <;> rfl
  have ts5 : tBlock6 (Pi.single (5 : Fin 6) v) = 0 := by
    funext i
    fin_cases i <;> rfl
  have h00 : blockCoeff M 0 1 v = 0 := by
    have h := congrFun (ht (Pi.single (0 : Fin 6) v)) (0 : Fin 6)
    rw [ts0] at h
    exact h
  have h01 : blockCoeff M 0 3 v = 0 := by
    have h := congrFun (ht (Pi.single (1 : Fin 6) v)) (0 : Fin 6)
    rw [ts1] at h
    exact h
  have h02 : blockCoeff M 0 4 v = 0 := by
    have h := congrFun (ht (Pi.single (2 : Fin 6) v)) (0 : Fin 6)
    rw [ts2] at h
    exact h
  have h03 : blockCoeff M 0 5 v = 0 := by
    have h := congrFun (ht (Pi.single (3 : Fin 6) v)) (0 : Fin 6)
    rw [ts3] at h
    exact h
  have h10 : blockCoeff M 1 1 v = blockCoeff M 0 0 v := by
    have h := congrFun (ht (Pi.single (0 : Fin 6) v)) (1 : Fin 6)
    rw [ts0] at h
    exact h
  have h11 : blockCoeff M 1 3 v = blockCoeff M 0 1 v := by
    have h := congrFun (ht (Pi.single (1 : Fin 6) v)) (1 : Fin 6)
    rw [ts1] at h
    exact h
  have h12 : blockCoeff M 1 4 v = blockCoeff M 0 2 v := by
    have h := congrFun (ht (Pi.single (2 : Fin 6) v)) (1 : Fin 6)
    rw [ts2] at h
    exact h
  have h20 : blockCoeff M 2 1 v = 0 := by
    have h := congrFun (ht (Pi.single (0 : Fin 6) v)) (2 : Fin 6)
    rw [ts0] at h
    exact h
  have h21 : blockCoeff M 2 3 v = 0 := by
    have h := congrFun (ht (Pi.single (1 : Fin 6) v)) (2 : Fin 6)
    rw [ts1] at h
    exact h
  have h22 : blockCoeff M 2 4 v = 0 := by
    have h := congrFun (ht (Pi.single (2 : Fin 6) v)) (2 : Fin 6)
    rw [ts2] at h
    exact h
  have h23 : blockCoeff M 2 5 v = 0 := by
    have h := congrFun (ht (Pi.single (3 : Fin 6) v)) (2 : Fin 6)
    rw [ts3] at h
    exact h
  have h31 : blockCoeff M 3 3 v = blockCoeff M 1 1 v := by
    have h := congrFun (ht (Pi.single (1 : Fin 6) v)) (3 : Fin 6)
    rw [ts1] at h
    exact h
  have h32 : blockCoeff M 3 4 v = blockCoeff M 1 2 v := by
    have h := congrFun (ht (Pi.single (2 : Fin 6) v)) (3 : Fin 6)
    rw [ts2] at h
    exact h
  have h34 : 0 = blockCoeff M 1 4 v := by
    have h := congrFun (ht (Pi.single (4 : Fin 6) v)) (3 : Fin 6)
    rw [ts4, map_zero] at h
    exact h
  have h35 : 0 = blockCoeff M 1 5 v := by
    have h := congrFun (ht (Pi.single (5 : Fin 6) v)) (3 : Fin 6)
    rw [ts5, map_zero] at h
    exact h
  have h41 : blockCoeff M 4 3 v = blockCoeff M 2 1 v := by
    have h := congrFun (ht (Pi.single (1 : Fin 6) v)) (4 : Fin 6)
    rw [ts1] at h
    exact h
  have h42 : blockCoeff M 4 4 v = blockCoeff M 2 2 v := by
    have h := congrFun (ht (Pi.single (2 : Fin 6) v)) (4 : Fin 6)
    rw [ts2] at h
    exact h
  have h43 : blockCoeff M 4 5 v = blockCoeff M 2 3 v := by
    have h := congrFun (ht (Pi.single (3 : Fin 6) v)) (4 : Fin 6)
    rw [ts3] at h
    exact h
  have h53 : blockCoeff M 5 5 v = blockCoeff M 3 3 v := by
    have h := congrFun (ht (Pi.single (3 : Fin 6) v)) (5 : Fin 6)
    rw [ts3] at h
    exact h
  have h54 : 0 = blockCoeff M 3 4 v := by
    have h := congrFun (ht (Pi.single (4 : Fin 6) v)) (5 : Fin 6)
    rw [ts4, map_zero] at h
    exact h
  have h55 : 0 = blockCoeff M 3 5 v := by
    have h := congrFun (ht (Pi.single (5 : Fin 6) v)) (5 : Fin 6)
    rw [ts5, map_zero] at h
    exact h
  refine ⟨?_, h10, (h31).trans h10, h42, ((h53).trans h31).trans h10, (h41).trans h20⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> (try simp +decide at hij) <;> first
    | omega
    | exact h00
    | exact (h12.symm).trans h34.symm
    | exact h01
    | exact h02
    | exact h03
    | exact (h32.symm).trans h54.symm
    | exact (h11).trans h00
    | exact h34.symm
    | exact h35.symm
    | exact h21
    | exact h22
    | exact h23
    | exact h54.symm
    | exact h55.symm
    | exact (h43).trans h21

private def HasBlockDiagonal {K : Type*} [Field K] {d s : ℕ}
    (M : Blocks K d s →ₗ[K] Blocks K d s) (P : (Fin d → K) →ₗ[K] (Fin d → K)) : Prop :=
  (∀ i j : Fin s, i < j → ∀ v, blockCoeff M i j v = 0) ∧
  (∀ i : Fin s, ∀ v, blockCoeff M i i v = P v)

private theorem shift_zero {K : Type*} [Field K] {d : ℕ} :
    jordanShift (0 : Fin d → K) = 0 := by
  funext r
  simp [jordanShift]

private theorem band_block_diagonal {K : Type*} [Field K] {d : ℕ}
    (A C : Blocks K d 2 →ₗ[K] Blocks K d 2) (B : Blocks K d 6 →ₗ[K] Blocks K d 6)
    (hA : ∀ x, A (tBlock2 x) = tBlock2 (A x))
    (hB : ∀ x, B (tBlock6 x) = tBlock6 (B x))
    (hC : ∀ x, C (tBlock2 x) = tBlock2 (C x))
    (hg : ∀ x, A (diffGBlock x) = diffGBlock (B x))
    (hf : ∀ x, B (diffFBlock x) = diffFBlock (C x)) :
    ∃ P : (Fin d → K) →ₗ[K] (Fin d → K),
      (∀ v, P (jordanShift v) = jordanShift (P v)) ∧
      HasBlockDiagonal A P ∧ HasBlockDiagonal B P ∧ HasBlockDiagonal C P := by
  have f0 (v : Fin d → K) :
      diffFBlock (Pi.single (0 : Fin 2) v) =
        Pi.single (3 : Fin 6) v + Pi.single (4 : Fin 6) v := by
    funext i
    fin_cases i
    · exact (add_zero (0 : Fin d → K)).symm
    · exact (add_zero (0 : Fin d → K)).symm
    · exact (add_zero (0 : Fin d → K)).symm
    · exact (add_zero v).symm
    · exact (zero_add v).symm
    · exact (add_zero (0 : Fin d → K)).symm
  have g0 (v : Fin d → K) :
      diffGBlock (Pi.single (0 : Fin 6) v) = Pi.single (0 : Fin 2) (jordanShift v) := by
    funext i
    fin_cases i
    · rfl
    · change jordanShift (0 : Fin d → K) - 0 = 0
      rw [shift_zero, sub_zero]
  have g2 (v : Fin d → K) :
      diffGBlock (Pi.single (2 : Fin 6) v) = -Pi.single (1 : Fin 2) v := by
    funext i
    fin_cases i
    · change jordanShift (0 : Fin d → K) = -0
      rw [shift_zero, neg_zero]
    · change jordanShift (0 : Fin d → K) - v = -v
      rw [shift_zero, zero_sub]
  have b0c0 (v : Fin d → K) : blockCoeff B 0 0 v = blockCoeff C 0 0 v := by
    have h := congrFun (hf (Pi.single (0 : Fin 2) v)) (3 : Fin 6)
    rw [f0, map_add] at h
    change blockCoeff B 3 3 v + blockCoeff B 3 4 v = blockCoeff C 0 0 v at h
    rw [(six_block_shape B hB v).1 3 4 (by decide), add_zero] at h
    exact (six_block_shape B hB v).2.2.1.symm.trans h
  have b2c0 (v : Fin d → K) : blockCoeff B 2 2 v = blockCoeff C 0 0 v := by
    have h := congrFun (hf (Pi.single (0 : Fin 2) v)) (4 : Fin 6)
    rw [f0, map_add] at h
    change blockCoeff B 4 3 v + blockCoeff B 4 4 v = blockCoeff C 0 0 v at h
    rw [(six_block_shape B hB v).2.2.2.2.2, zero_add] at h
    exact (six_block_shape B hB v).2.2.2.1.symm.trans h
  have a0b0 (v : Fin d → K) : blockCoeff A 0 0 v = blockCoeff B 0 0 v := by
    have h := congrFun (hg (Pi.single (2 : Fin 6) v)) (1 : Fin 2)
    rw [g2, map_neg] at h
    change -blockCoeff A 1 1 v = jordanShift (blockCoeff B 1 2 v) - blockCoeff B 2 2 v at h
    rw [(six_block_shape B hB v).1 1 2 (by decide), shift_zero, zero_sub] at h
    exact (two_block_shape A hA v).2.symm.trans
      ((neg_injective h).trans ((b2c0 v).trans (b0c0 v).symm))
  refine ⟨blockCoeff B 0 0, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro v
    have h := congrFun (hg (Pi.single (0 : Fin 6) v)) (0 : Fin 2)
    rw [g0] at h
    change blockCoeff A 0 0 (jordanShift v) = jordanShift (blockCoeff B 0 0 v) at h
    rw [a0b0] at h
    exact h
  · exact fun i j h v => (two_block_shape A hA v).1 i j h
  · intro i v
    fin_cases i
    · exact a0b0 v
    · exact (two_block_shape A hA v).2.trans (a0b0 v)
  · exact fun i j h v => (six_block_shape B hB v).1 i j h
  · intro i v
    obtain ⟨_, h11, h33, h44, h55, _⟩ := six_block_shape B hB v
    have h22 := (b2c0 v).trans (b0c0 v).symm
    fin_cases i
    · rfl
    · exact h11
    · exact h22
    · exact h33
    · exact h44.trans h22
    · exact h55
  · exact fun i j h v => (two_block_shape C hC v).1 i j h
  · intro i v
    fin_cases i
    · exact (b0c0 v).symm
    · exact (two_block_shape C hC v).2.trans (b0c0 v).symm

private theorem shift_iterate_zero {K : Type*} [Field K] {d : ℕ}
    (r : ℕ) (x : Fin d → K) (i : Fin d) (hi : d ≤ i.val + r) :
    ((jordanShift^[r]) x) i = 0 := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    unfold jordanShift
    split_ifs with h
    · exact ih _ (by dsimp; omega)
    · rfl

private theorem shift_kernel_coords {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    {x : Fin d → K} (hx : jordanShift x = 0) :
    x = x ⟨0, hd⟩ • Pi.single (⟨0, hd⟩ : Fin d) (1 : K) := by
  funext i
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => simp
  | succ i =>
    have h := congrFun hx (⟨i, by omega⟩ : Fin d)
    change (if h : i + 1 < d then x ⟨i + 1, h⟩ else 0) = 0 at h
    rw [dif_pos hi] at h
    have hne : (⟨i + 1, hi⟩ : Fin d) ≠ ⟨0, hd⟩ := by
      intro he
      have := congrArg Fin.val he
      dsimp at this
      omega
    simpa [Pi.single_apply, hne] using h

-- An idempotent that vanishes on the shift kernel vanishes on the kernels of all powers.
private theorem idempotent_zero_of_shift_kernel {K : Type*} [Field K] {d : ℕ}
    (P : (Fin d → K) →ₗ[K] (Fin d → K))
    (hp : ∀ x, P (jordanShift x) = jordanShift (P x)) (hi : ∀ x, P (P x) = P x)
    (hz : ∀ x, jordanShift x = 0 → P x = 0) : ∀ x, P x = 0 := by
  have aux : ∀ r : ℕ, ∀ x, (jordanShift^[r]) x = 0 → P x = 0 := by
    intro r
    induction r with
    | zero =>
      intro x hx
      change x = 0 at hx
      rw [hx, map_zero]
    | succ r ih =>
      intro x hx
      rw [Function.iterate_succ_apply] at hx
      have h := ih (jordanShift x) hx
      rw [hp] at h
      exact (hi x).symm.trans (hz (P x) h)
  intro x
  refine aux d x ?_
  funext i
  exact shift_iterate_zero d x i (by omega)

private theorem shift_idempotent {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    (P : (Fin d → K) →ₗ[K] (Fin d → K))
    (hp : ∀ x, P (jordanShift x) = jordanShift (P x)) (hi : ∀ x, P (P x) = P x) :
    (∀ x, P x = 0) ∨ (∀ x, P x = x) := by
  let i0 : Fin d := ⟨0, hd⟩
  let e : Fin d → K := Pi.single i0 1
  have he0 : e i0 = 1 := by simp [e]
  have he : jordanShift e = 0 := by
    funext i
    unfold jordanShift
    split_ifs with h
    · have hne : (⟨i.val + 1, h⟩ : Fin d) ≠ i0 := by
        intro he'
        have := congrArg Fin.val he'
        dsimp [i0] at this
        omega
      simp [e, hne]
    · rfl
  let a : K := P e i0
  have hae : P e = a • e := by
    apply shift_kernel_coords hd
    rw [← hp, he, map_zero]
  have ha : a * a = a := by
    have h : P (a • e) = a • e := by rw [← hae, hi]
    have h' := congrFun h i0
    simpa only [map_smul, hae, Pi.smul_apply, smul_eq_mul, he0, mul_one] using h'
  rcases scalar_eq_zero_or_one ha with ha' | ha'
  · left
    apply idempotent_zero_of_shift_kernel P hp hi
    intro x hx
    calc
      P x = P (x i0 • e) := congrArg P (shift_kernel_coords hd hx)
      _ = 0 := by rw [map_smul, hae, ha', zero_smul, smul_zero]
  · right
    let Q : (Fin d → K) →ₗ[K] (Fin d → K) := LinearMap.id - P
    have hQ (x : Fin d → K) : Q x = x - P x := rfl
    have hQp (x : Fin d → K) : Q (jordanShift x) = jordanShift (Q x) := by
      rw [hQ, hQ, hp]
      funext i
      simp only [jordanShift, Pi.sub_apply]
      split_ifs <;> simp
    have hQi (x : Fin d → K) : Q (Q x) = Q x := by
      have h : P (Q x) = 0 := by rw [hQ, map_sub, hi, sub_self]
      rw [hQ (Q x), h, sub_zero]
    have hQz (x : Fin d → K) (hx : jordanShift x = 0) : Q x = 0 := by
      have h : P x = x := by
        calc
          P x = P (x i0 • e) := congrArg P (shift_kernel_coords hd hx)
          _ = x i0 • e := by rw [map_smul, hae, ha', one_smul]
          _ = x := (shift_kernel_coords hd hx).symm
      rw [hQ, h, sub_self]
    intro x
    have h := idempotent_zero_of_shift_kernel Q hQp hQi hQz x
    rw [hQ] at h
    exact (sub_eq_zero.mp h).symm

private def blocked {K : Type*} [Field K] {d s : ℕ} (hd : 0 < d)
    (L : (Fin (s * d) → K) →ₗ[K] (Fin (s * d) → K)) :
    Blocks K d s →ₗ[K] Blocks K d s :=
  unpackLinear.comp (L.comp (packLinear hd))

private theorem blocked_apply {K : Type*} [Field K] {d s : ℕ} (hd : 0 < d)
    (L : (Fin (s * d) → K) →ₗ[K] (Fin (s * d) → K)) (x : Blocks K d s) :
    blocked hd L x = unpackBlock (L (packBlock hd x)) := rfl

private theorem blocked_comm {K : Type*} [Field K] {d a b : ℕ} (hd : 0 < d)
    (T : Blocks K d a → Blocks K d b)
    (L : (Fin (a * d) → K) →ₗ[K] (Fin (a * d) → K))
    (M : (Fin (b * d) → K) →ₗ[K] (Fin (b * d) → K))
    (h : ∀ x, M (packBlock hd (T (unpackBlock x))) =
      packBlock hd (T (unpackBlock (L x)))) :
    ∀ x, blocked hd M (T x) = T (blocked hd L x) := by
  intro x
  have hc := congrArg unpackBlock (h (packBlock hd x))
  simpa only [unpack_pack, blocked_apply] using hc

private theorem blocked_idempotent {K : Type*} [Field K] {d s : ℕ} (hd : 0 < d)
    (L : (Fin (s * d) → K) →ₗ[K] (Fin (s * d) → K))
    (h : ∀ x, L (L x) = L x) : ∀ x, blocked hd L (blocked hd L x) = blocked hd L x := by
  intro x
  simp only [blocked_apply, pack_unpack, h]

private theorem blocked_lift {K : Type*} [Field K] {d s : ℕ} (hd : 0 < d)
    (L : (Fin (s * d) → K) →ₗ[K] (Fin (s * d) → K)) (b : Bool)
    (h : ∀ x, blocked hd L x = if b then x else 0) :
    ∀ x, L x = if b then x else 0 := by
  intro x
  have he : packBlock hd (blocked hd L (unpackBlock x)) = L x := by
    rw [blocked_apply, pack_unpack, pack_unpack]
  rw [← he, h]
  cases b
  · exact (packLinear hd).map_zero
  · exact pack_unpack hd x

private theorem band_indecomposable (K : Type*) [Field K] (m n : ℕ)
    (hm : 4 ≤ m) (hn : 3 ≤ n) (d : ℕ) (hd : 0 < d) :
    IsIndecomposable (bandComplex K m n hm hn d hd) := by
  let W := bandComplex K m n hm hn d hd
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let j0 : Fin (n - 1) := ⟨0, by omega⟩
  let j1 : Fin (n - 1) := ⟨1, by omega⟩
  change IsIndecomposable W
  refine ⟨⟨i0, ?_⟩, ?_⟩
  · change 0 < 2 * d
    omega
  intro φ hid
  let A : Blocks K d 2 →ₗ[K] Blocks K d 2 := blocked hd (gradeMap φ i0)
  let B : Blocks K d 6 →ₗ[K] Blocks K d 6 := blocked hd (gradeMap φ i1)
  let C : Blocks K d 2 →ₗ[K] Blocks K d 2 := blocked hd (gradeMap φ i2)
  have hA : ∀ x, A (tBlock2 x) = tBlock2 (A x) :=
    blocked_comm hd tBlock2 (gradeMap φ i0) (gradeMap φ i0) (φ.map_comm_t i0)
  have hB : ∀ x, B (tBlock6 x) = tBlock6 (B x) :=
    blocked_comm hd tBlock6 (gradeMap φ i1) (gradeMap φ i1) (φ.map_comm_t i1)
  have hC : ∀ x, C (tBlock2 x) = tBlock2 (C x) :=
    blocked_comm hd tBlock2 (gradeMap φ i2) (gradeMap φ i2) (φ.map_comm_t i2)
  have hG : ∀ x, A (diffGBlock x) = diffGBlock (B x) :=
    blocked_comm hd diffGBlock (gradeMap φ i1) (gradeMap φ i0) (φ.map_comm_d j0)
  have hF : ∀ x, B (diffFBlock x) = diffFBlock (C x) :=
    blocked_comm hd diffFBlock (gradeMap φ i2) (gradeMap φ i1) (φ.map_comm_d j1)
  have hidA : ∀ x, A (A x) = A x := blocked_idempotent hd (gradeMap φ i0) (hid i0)
  have hidB : ∀ x, B (B x) = B x := blocked_idempotent hd (gradeMap φ i1) (hid i1)
  have hidC : ∀ x, C (C x) = C x := blocked_idempotent hd (gradeMap φ i2) (hid i2)
  obtain ⟨P, hP, hAd, hBd, hCd⟩ := band_block_diagonal A C B hA hB hC hG hF
  have hA0 (x : Blocks K d 2) : A x 0 = P (x 0) :=
    (apply_diagonal A hAd.1 x 0 (fun j hj => (Fin.not_lt_zero j hj).elim)).trans (hAd.2 0 _)
  have hidP (v : Fin d → K) : P (P v) = P v := by
    have h := congrFun (hidA (Pi.single (0 : Fin 2) v)) (0 : Fin 2)
    simp only [hA0, Pi.single_eq_same] at h
    exact h
  have finish (b : Bool)
      (ha : ∀ x, A x = if b then x else 0)
      (hb : ∀ x, B x = if b then x else 0)
      (hc : ∀ x, C x = if b then x else 0) :
      ∀ i x, φ.map i x = if b then x else 0 := by
    intro ⟨i, hi⟩ x
    match i with
    | 0 => exact blocked_lift hd (gradeMap φ i0) b ha x
    | 1 => exact blocked_lift hd (gradeMap φ i1) b hb x
    | 2 => exact blocked_lift hd (gradeMap φ i2) b hc x
    | i + 3 =>
      funext r
      have h := r.isLt
      change r.val < 0 at h
      omega
  have aid := triangular_idempotent A hAd.1 hidA
  have bid := triangular_idempotent B hBd.1 hidB
  have cid := triangular_idempotent C hCd.1 hidC
  rcases shift_idempotent hd P hP hidP with hp | hp
  · exact Or.inl (finish false
      (aid.1 (fun i v => (hAd.2 i v).trans (hp v)))
      (bid.1 (fun i v => (hBd.2 i v).trans (hp v)))
      (cid.1 (fun i v => (hCd.2 i v).trans (hp v))))
  · exact Or.inr (finish true
      (aid.2 (fun i v => (hAd.2 i v).trans (hp v)))
      (bid.2 (fun i v => (hBd.2 i v).trans (hp v)))
      (cid.2 (fun i v => (hCd.2 i v).trans (hp v))))

private theorem scalar_of_dim_one {K : Type*} [Field K] {l : ℕ}
    (L : (Fin l → K) →ₗ[K] (Fin l → K)) (hl : l = 1) :
    ∃ a : K, ∀ x, L x = a • x := by
  subst l
  refine ⟨L (fun _ => 1) 0, ?_⟩
  intro x
  have hx : x = x 0 • (fun _ => 1 : Fin 1 → K) := by
    funext r
    rw [Subsingleton.elim r (0 : Fin 1)]
    simp
  conv_lhs => rw [hx, map_smul]
  funext r
  rw [Subsingleton.elim r (0 : Fin 1)]
  exact mul_comm _ _

private theorem indecomp_of_scalar {K : Type*} [Field K] {m n : ℕ}
    (W : TruncComplex K m n) (hnz : ∃ i, 0 < W.dim i)
    (hscalar : ∀ f : ComplexHom W W, ∃ a : K, ∀ i x, f.map i x = a • x) :
    IsIndecomposable W := by
  refine ⟨hnz, ?_⟩
  intro f hid
  obtain ⟨a, ha⟩ := hscalar f
  obtain ⟨i, hi⟩ := hnz
  have h := congrFun (hid i (fun _ => 1)) (⟨0, hi⟩ : Fin (W.dim i))
  simp only [ha, Pi.smul_apply, smul_eq_mul, mul_one] at h
  rcases scalar_eq_zero_or_one h with hz | ho
  · exact Or.inl (fun i x => by rw [ha, hz, zero_smul])
  · exact Or.inr (fun i x => by rw [ha, ho, one_smul])

private theorem stalk_indecomposable (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    IsIndecomposable (stalkComplex K n k) := by
  have hk : (stalkComplex K n k).dim k = 1 := by simp [stalkComplex]
  apply indecomp_of_scalar _ ⟨k, by rw [hk]; decide⟩
  intro f
  obtain ⟨a, ha⟩ := scalar_of_dim_one (gradeMap f k) hk
  refine ⟨a, ?_⟩
  intro i x
  by_cases hi : i = k
  · subst i
    exact ha x
  · funext r
    have hr := r.isLt
    simp [stalkComplex, hi] at hr

private theorem pair_indecomposable (K : Type*) [Field K] (n : ℕ) (j : Fin (n - 1)) :
    IsIndecomposable (pairComplex K n j) := by
  let W := pairComplex K n j
  let lo : Fin n := ⟨j.val, by have := j.isLt; omega⟩
  let hi : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hlo : W.dim lo = 1 := by simp [W, lo, pairComplex]
  have hhi : W.dim hi = 1 := by simp [W, hi, pairComplex]
  change IsIndecomposable W
  apply indecomp_of_scalar _ ⟨lo, by rw [hlo]; decide⟩
  intro f
  obtain ⟨a, ha⟩ := scalar_of_dim_one (gradeMap f lo) hlo
  obtain ⟨b, hb⟩ := scalar_of_dim_one (gradeMap f hi) hhi
  have hab : a = b := by
    have hc := f.map_comm_d j (fun _ => 1)
    change gradeMap f lo (W.diff j (fun _ => 1)) = W.diff j (gradeMap f hi (fun _ => 1)) at hc
    rw [ha, hb] at hc
    have hh := congrFun hc (⟨0, by rw [hlo]; decide⟩ : Fin (W.dim lo))
    simp only [W, pairComplex] at hh
    change a * (1 : K) = b * (1 : K) at hh
    simp only [mul_one] at hh
    exact hh
  refine ⟨a, ?_⟩
  intro i x
  by_cases hs : i.val = j.val ∨ i.val = j.val + 1
  · rcases hs with hs | hs
    · have he : i = lo := Fin.ext hs
      subst i
      exact ha x
    · have he : i = hi := Fin.ext hs
      subst i
      rw [hab]
      exact hb x
  · funext r
    have hr := r.isLt
    simp [W, pairComplex, hs] at hr

private theorem iso_dim {K : Type*} [Field K] {m n : ℕ} {C D : TruncComplex K m n}
    {f : ComplexHom C D} {g : ComplexHom D C} (h : IsComplexIso f g) (i : Fin n) :
    C.dim i = D.dim i := by
  let e : (Fin (C.dim i) → K) ≃ₗ[K] (Fin (D.dim i) → K) :=
    { toFun := f.map i
      invFun := g.map i
      left_inv := h.1 i
      right_inv := h.2 i
      map_add' := f.map_add i
      map_smul' := f.map_smul i }
  simpa using e.finrank_eq

private theorem stalk_distinct (K : Type*) [Field K] (n : ℕ) (k l : Fin n) (hkl : k ≠ l) :
    ¬ ∃ (f : ComplexHom (stalkComplex K n k) (stalkComplex K n l))
        (g : ComplexHom (stalkComplex K n l) (stalkComplex K n k)), IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  have he := iso_dim h k
  simp [stalkComplex, hkl] at he

private theorem pairs_distinct (K : Type*) [Field K] (n : ℕ) (j k : Fin (n - 1)) (hjk : j ≠ k) :
    ¬ ∃ (f : ComplexHom (pairComplex K n j) (pairComplex K n k))
        (g : ComplexHom (pairComplex K n k) (pairComplex K n j)), IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  have hne : j.val ≠ k.val := fun he => hjk (Fin.ext he)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · let i : Fin n := ⟨j.val, by have := j.isLt; omega⟩
    have hmiss : ¬ (j.val = k.val ∨ j.val = k.val + 1) := by omega
    have he := iso_dim h i
    simp [pairComplex, i, hmiss] at he
  · let i : Fin n := ⟨k.val, by have := k.isLt; omega⟩
    have hmiss : ¬ (k.val = j.val ∨ k.val = j.val + 1) := by omega
    have he := iso_dim h i
    simp [pairComplex, i, hmiss] at he

private theorem stalk_pair_distinct (K : Type*) [Field K] (n : ℕ) (k : Fin n) (j : Fin (n - 1)) :
    ¬ ∃ (f : ComplexHom (stalkComplex K n k) (pairComplex K n j))
        (g : ComplexHom (pairComplex K n j) (stalkComplex K n k)), IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  let lo : Fin n := ⟨j.val, by have := j.isLt; omega⟩
  let hi : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩
  have hlo : (pairComplex K n j).dim lo = 1 := by simp [lo, pairComplex]
  have hhi : (pairComplex K n j).dim hi = 1 := by simp [hi, pairComplex]
  by_cases hk : lo = k
  · have hne : hi ≠ k := by
      intro he
      have hv := congrArg Fin.val (he.trans hk.symm)
      dsimp [hi, lo] at hv
      omega
    have he := iso_dim h hi
    rw [hhi] at he
    simp [stalkComplex, hne] at he
  · have he := iso_dim h lo
    rw [hlo] at he
    simp [stalkComplex, hk] at he

private theorem bands_distinct (K : Type*) [Field K] (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n)
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hne : d₁ ≠ d₂) :
    ¬ ∃ (f : ComplexHom (bandComplex K m n hm hn d₁ hd₁) (bandComplex K m n hm hn d₂ hd₂))
        (g : ComplexHom (bandComplex K m n hm hn d₂ hd₂) (bandComplex K m n hm hn d₁ hd₁)),
      IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  have he := iso_dim h (⟨0, by omega⟩ : Fin n)
  change 2 * d₁ = 2 * d₂ at he
  omega

theorem OMA.solution : type_of% @OMA.S_mo_328271.main := by
  constructor
  · intro K _ n _
    exact ⟨stalk_indecomposable K n, pair_indecomposable K n,
      stalk_distinct K n, pairs_distinct K n, stalk_pair_distinct K n⟩
  · intro K _ m n hm hn
    exact ⟨band_indecomposable K m n hm hn, bands_distinct K m n hm hn⟩
