import OMAStatements.S_mo_360383
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_360383
open OMA.S_mo_360383.Circuit OMA.S_mo_360383.Strassen
open Matrix
open scoped Matrix

namespace OMA.Mo360383

private theorem index_card (k : ℕ) : Fintype.card (Index k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change @Fintype.card (Index k ⊕ Index k) (finiteIndex (k+1)) = _
    rw [Fintype.card_sum, ih, pow_succ, Nat.mul_two]

/-- Seven recursive products and eighteen block operations give the exact cost identity. -/
private theorem counted_correct (k : ℕ) (A B : Square k) :
    (countedSquare k A B).value = A * B ∧
    (countedSquare k A B).ops + 6 * (2 ^ k)^2 = 7 ^ (k+1) := by
  induction k with
  | zero =>
    constructor
    · ext i j
      simp [countedSquare, countedMultiply, Matrix.mul_apply]
    · rfl
  | succ k ih =>
    constructor
    · classical
      change (countedBlock (countedMultiply k) A B).value = A * B
      simp only [countedBlock]
      change (fromBlocks _ _ _ _) = A * B
      simp only [show ∀ X Y : Square k, (countedMultiply k X Y).value = X * Y
        from fun X Y => (ih X Y).1]
      conv_rhs => rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B,
        fromBlocks_multiply]
      congr 1 <;> noncomm_ring
    · change (countedBlock (countedMultiply k) A B).ops + _ = _
      simp only [countedBlock, index_card]
      have h := fun X Y => (ih X Y).2
      change ∀ X Y : Square k, (countedMultiply k X Y).ops + _ = _ at h
      let a := A.toBlocks₁₁
      let b := A.toBlocks₁₂
      let c := A.toBlocks₂₁
      let d := A.toBlocks₂₂
      let e := B.toBlocks₁₁
      let f := B.toBlocks₁₂
      let g := B.toBlocks₂₁
      let hB := B.toBlocks₂₂
      have hs := congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) (h (a+d) (e+hB)) (h (c+d) e))
          (congrArg₂ (· + ·) (h a (f-hB)) (h d (g-e))))
        (congrArg₂ (· + ·) (h (a+b) hB)
          (congrArg₂ (· + ·) (h (c-a) (e+f)) (h (b-d) (g+hB))))
      rw [pow_succ 2 k, pow_succ 7 (k+1)]
      convert hs using 1 <;> (try dsimp only [a,b,c,d,e,f,g,hB]) <;> ring

private theorem trace_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X Y : Mat ι κ) : (X * Yᵀ).trace = pairing X Y := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pairing]

private theorem obj_gram {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective U V F = pairing (Fᵀ * U) (Fᵀ * V) := by
  rw [objective, trace_mul_comm _ Fᵀ, ← trace_pair, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

private theorem obj_left {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective U V F = pairing U (F * (Fᵀ * V)) := by
  rw [objective, ← trace_pair, transpose_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

private theorem obj_right {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective U V F = pairing V (F * (Fᵀ * U)) := by
  rw [← obj_left, obj_gram, obj_gram]
  simp only [pairing, mul_comm]

private theorem sum_embedding {ι I : Type*} [Fintype ι] [Fintype I]
    (e : ι ↪ I) (g : I → ℝ) (hz : ∀ i, i ∉ Set.range e → g i = 0) :
    ∑ i, g i = ∑ i, g (e i) := by
  classical
  rw [← Finset.sum_map]
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  apply hz
  rintro ⟨j, rfl⟩
  exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)

private theorem pad_apply_embed {ι κ I K : Type} (e : ι ↪ I) (f : κ ↪ K)
    (X : Mat ι κ) (i : ι) (j : κ) : pad e f X (e i) (f j) = X i j := by
  classical
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  have hj : f j ∈ Set.range f := ⟨j, rfl⟩
  rw [pad, dif_pos hi, dif_pos hj, e.injective hi.choose_spec, f.injective hj.choose_spec]

private theorem pad_mul {ι κ ν I K J : Type} [Fintype κ] [Fintype K]
    (e : ι ↪ I) (f : κ ↪ K) (g : ν ↪ J) (X : Mat ι κ) (Y : Mat κ ν) :
    pad e f X * pad f g Y = pad e g (X * Y) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    by_cases hj : j ∈ Set.range g
    · obtain ⟨j, rfl⟩ := hj
      rw [pad_apply_embed, Matrix.mul_apply, sum_embedding f]
      · simp only [pad_apply_embed]
      · intro t ht
        simp [pad, ht]
    · simp [pad, hj]
  · simp [pad, hi]

private theorem pad_transpose {ι κ I K : Type} (e : ι ↪ I) (f : κ ↪ K)
    (X : Mat ι κ) : (pad e f X)ᵀ = pad f e Xᵀ := by
  classical
  ext i j
  by_cases hi : i ∈ Set.range f <;> by_cases hj : j ∈ Set.range e <;>
    simp [pad, hi, hj]

private theorem pad_pair {ι κ I K : Type} [Fintype ι] [Fintype κ]
    [Fintype I] [Fintype K] (e : ι ↪ I) (f : κ ↪ K) (X Y : Mat ι κ) :
    pairing (pad e f X) (pad e f Y) = pairing X Y := by
  classical
  unfold pairing
  rw [sum_embedding e]
  · apply Finset.sum_congr rfl
    intro i _
    rw [sum_embedding f]
    · simp only [pad_apply_embed]
    · intro j hj
      simp [pad, hj]
  · intro i hi
    simp [pad, hi]

private theorem pad_obj {ι κ ν I K J : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [Fintype I] [Fintype K] [Fintype J] (e : ι ↪ I) (f : κ ↪ K) (g : ν ↪ J)
    (U V : Mat ι κ) (F : Mat ι ν) :
    objective (pad e f U) (pad e f V) (pad e g F) = objective U V F := by
  simp only [obj_gram, pad_transpose, pad_mul, pad_pair]


section Blocks
variable {β ι : Type} [Fintype β] [Fintype ι]
variable (mm : Mat ι ι → Mat ι ι → Tally (Mat ι ι))
variable (hm : ∀ X Y, (mm X Y).value = X * Y)
variable {C : ℕ} (hc : ∀ X Y, (mm X Y).ops ≤ C)

include hm in
private theorem gram_value (F U : Mat (β × ι) ι) :
    (gramBlocks mm F U).value = Fᵀ * U := by
  ext i j
  simp only [gramBlocks, blockDot, hm, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, transpose_apply, rows]

include hm in
private theorem panel_value (M : Mat (β × ι) (β × ι)) (U : Mat (β × ι) ι) (a : β) :
    (panel mm M U a).value = rows (Mᵀ * U) a := by
  ext i j
  simp only [panel, blockDot, hm, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, transpose_apply, rows, block]

private theorem block_ops (f : β → Tally (Mat ι ι)) (hf : ∀ b, (f b).ops ≤ C) :
    (blockDot f).ops ≤ Fintype.card β * (C + Fintype.card ι ^ 2) := by
  unfold blockDot
  calc
    _ ≤ ∑ _ : β, (C + Fintype.card ι ^ 2) :=
      Finset.sum_le_sum fun b _ => Nat.add_le_add_right (hf b) _
    _ = _ := by simp

include hm in
private theorem tall_value (U V F : Mat (β × ι) ι) :
    (tallAlgorithm mm U V F).value = objective U V F := by
  simp only [tallAlgorithm, pairTally, gram_value mm hm, obj_gram]

include hm in
private theorem panels_value (U V : Mat (β × ι) ι) (M : Mat (β × ι) (β × ι)) :
    (triangularAlgorithm mm U V M).value = objective U V M := by
  simp only [triangularAlgorithm, pairTally, panel_value mm hm, obj_gram, pairing,
    rows, Fintype.sum_prod_type]

include hc in
private theorem tall_ops (U V F : Mat (β × ι) ι) :
    (tallAlgorithm mm U V F).ops ≤
      2 * Fintype.card β * (C + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 := by
  have hU := block_ops (fun b => mm (rows F b)ᵀ (rows U b)) (fun b => hc _ _)
  have hV := block_ops (fun b => mm (rows F b)ᵀ (rows V b)) (fun b => hc _ _)
  simp only [tallAlgorithm, pairTally, gramBlocks, Nat.mul_assoc]
  omega

include hc in
private theorem panels_ops (U V : Mat (β × ι) ι) (M : Mat (β × ι) (β × ι)) :
    (triangularAlgorithm mm U V M).ops ≤ Fintype.card β *
      (2 * Fintype.card β * (C + Fintype.card ι ^ 2) + 2 * Fintype.card ι ^ 2 + 1) := by
  simp only [triangularAlgorithm, pairTally]
  calc
    _ ≤ ∑ _ : β, (2 * Fintype.card β * (C + Fintype.card ι ^ 2) +
        2 * Fintype.card ι ^ 2 + 1) := by
      apply Finset.sum_le_sum
      intro a _
      have hU := block_ops (fun b => mm (block M b a)ᵀ (rows U b)) (fun b => hc _ _)
      have hV := block_ops (fun b => mm (block M b a)ᵀ (rows V b)) (fun b => hc _ _)
      simp only [panel, Nat.mul_assoc]
      omega
    _ = _ := by simp

end Blocks

private theorem upper (d r b k : ℕ) (hd : d ≤ b * 2^k) (hr : r ≤ 2^k) :
    ∃ (e : Fin d ↪ Fin b × Index k) (f : Fin r ↪ Index k),
      (∀ U V F : Mat (Fin d) (Fin r),
        (thinRun k e f U V F).value = objective U V F ∧
        (thinRun k e f U V F).ops ≤ 2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2) ∧
      (∀ (U V : Mat (Fin d) (Fin r)) (M : Mat (Fin d) (Fin d)),
        (squareRun k e f U V M).value = objective U V M ∧
        (squareRun k e f U V M).ops ≤ b*(2*b*(7^(k+1)+(2^k)^2)+2*(2^k)^2+1)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin, Fintype.card_prod, index_card] using hd :
      Fintype.card (Fin d) ≤ Fintype.card (Fin b × Index k))
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin, index_card] using hr :
      Fintype.card (Fin r) ≤ Fintype.card (Index k))
  have hm (X Y : Square k) := (counted_correct k X Y).1
  have hc (X Y : Square k) : (countedSquare k X Y).ops ≤ 7 ^ (k+1) := by
    have := (counted_correct k X Y).2
    omega
  refine ⟨e, f, ?_, ?_⟩
  · intro U V F
    unfold thinRun
    refine ⟨(tall_value _ hm _ _ _).trans (pad_obj e f f U V F), ?_⟩
    simpa only [Fintype.card_fin, index_card] using
      tall_ops _ hc (pad e f U) (pad e f V) (pad e f F)
  · intro U V M
    unfold squareRun
    refine ⟨(panels_value _ hm _ _ _).trans (pad_obj e f e U V M), ?_⟩
    simpa only [Fintype.card_fin, index_card] using
      panels_ops _ hc (pad e f U) (pad e f V) (pad e e M)


private def dot {n : ℕ} (u v : Reg n) : ℝ := ∑ i, u i * v i

private theorem dot_single_left {n : ℕ} (i : Fin n) (c : ℝ) (v : Reg n) :
    dot (Pi.single i c) v = c * v i := by
  simp [dot, Pi.single_apply, Finset.sum_ite_eq', ite_mul]

private theorem dot_single_right {n : ℕ} (i : Fin n) (u : Reg n) (c : ℝ) :
    dot u (Pi.single i c) = u i * c := by
  simp [dot, Pi.single_apply, Finset.sum_ite_eq', mul_ite]

private theorem dot_cons {n : ℕ} (u : Reg (n+1)) (h : ℝ) (v : Reg n) :
    dot u (Fin.cons h v) = u 0 * h + dot (fun i => u i.succ) v := by
  simp only [dot, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem accumulate_dot {n : ℕ} (w v : Reg n) (i : Fin n) (c : ℝ) :
    dot (Tally.accumulate w i c).value v = dot w v + c * v i := by
  have he : (Tally.accumulate w i c).value = fun j => w j + (Pi.single i c : Reg n) j := by
    funext j
    by_cases hj : j = i <;>
      simp [Tally.accumulate, Tally.bind, Tally.add, Tally.pure, hj]
  rw [he, ← dot_single_left i c v]
  simp only [dot, add_mul, Finset.sum_add_distrib]

private def gateSlope {n : ℕ} (g : Gate n) (x v : Reg n) : ℝ :=
  match g with
  | .constant _ => 0
  | .copy i => v i
  | .add i j => v i + v j
  | .sub i j => v i - v j
  | .mul i j => v i * x j + x i * v j

private theorem reverse_dot {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n+1)) (v : Reg n) :
    dot (g.runReverse x u).value v = u 0 * gateSlope g x v + dot (fun i => u i.succ) v := by
  cases g <;> simp only [Gate.runReverse, gateSlope, Tally.bind, Tally.pure, Tally.mul, Tally.neg,
    accumulate_dot] <;> ring

private theorem gate_deriv {n : ℕ} (g : Gate n) (z : ℝ → Reg n) (v : Reg n)
    (hz : ∀ i, HasDerivAt (fun t => z t i) (v i) 0) :
    HasDerivAt (fun t => g.eval (z t)) (gateSlope g (z 0) v) 0 := by
  cases g with
  | constant c => exact hasDerivAt_const 0 c
  | copy i => exact hz i
  | add i j => exact (hz i).add (hz j)
  | sub i j => exact (hz i).sub (hz j)
  | mul i j => exact (hz i).mul (hz j)

private theorem forward_value {n : ℕ} (g : Gate n) (x : Reg n) :
    (g.runForward x).value = g.eval x := by
  cases g <;> rfl

private theorem forward_ops {n : ℕ} (g : Gate n) (x : Reg n) :
    (g.runForward x).ops ≤ 1 := by
  cases g <;> norm_num [Gate.runForward, Tally.pure, Tally.add, Tally.sub, Tally.mul]

private theorem reverse_ops {n : ℕ} (g : Gate n) (x : Reg n) (u : Reg (n+1)) :
    (g.runReverse x u).ops ≤ 4 := by
  cases g <;> norm_num [Gate.runReverse, Tally.pure, Tally.bind, Tally.accumulate,
    Tally.add, Tally.neg, Tally.mul]

private theorem run_ops {n : ℕ} (p : Program n) (x : Reg n) :
    (p.run x).ops ≤ 5 * p.nodes := by
  induction p with
  | output i => simp [Program.run, Program.nodes, Tally.pure]
  | step g q ih =>
    have hf := forward_ops g x
    have hq := ih (Fin.cons (g.runForward x).value x)
    have hr := reverse_ops g x (q.run (Fin.cons (g.runForward x).value x)).value.2
    simp only [Program.run, Program.nodes, Tally.bind, Tally.pure]
    omega

/-- The dot product of the adjoint vector with the input tangent is the output derivative. -/
private theorem run_deriv {n : ℕ} (p : Program n) (z : ℝ → Reg n) (v : Reg n)
    (hz : ∀ i, HasDerivAt (fun t => z t i) (v i) 0) :
    HasDerivAt (fun t => p.eval (z t)) (dot (p.run (z 0)).value.2 v) 0 := by
  induction p with
  | output i => simpa [Program.eval, Program.run, Tally.pure, dot_single_left] using hz i
  | step g q ih =>
    have hg := gate_deriv g z v hz
    have hq := ih (fun t => Fin.cons (g.eval (z t)) (z t))
      (Fin.cons (gateSlope g (z 0) v) v) (by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hg
        · simpa only [Fin.cons_succ] using hz j)
    simpa only [Program.eval, Program.run, Tally.bind, Tally.pure, forward_value,
      dot_cons, reverse_dot] using hq

private theorem run_coordinate {n : ℕ} (p : Program n) (z : ℝ → Reg n) (x : Reg n)
    (i : Fin n) (hz : ∀ t j, z t j = if j = i then t else x j) (h0 : z 0 = x) :
    HasDerivAt (fun t => p.eval (z t)) ((p.run x).value.2 i) 0 := by
  have hz' (j : Fin n) : HasDerivAt (fun t => z t j) ((Pi.single i 1 : Reg n) j) 0 := by
    by_cases hj : j = i
    · simpa only [hz, Pi.single_apply, if_pos hj] using! (hasDerivAt_id' (0 : ℝ))
    · simpa only [hz, Pi.single_apply, if_neg hj] using (hasDerivAt_const (0 : ℝ) (x j))
  simpa only [h0, dot_single_right, mul_one] using run_deriv p z (Pi.single i 1) hz'


private theorem pair_single {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (t : ℝ) (X : Mat ι κ) :
    pairing (Matrix.single i j t) X = t * X i j := by
  simp [pairing, Matrix.single_apply, ite_and, ite_mul]

private theorem pack_single_left {ι κ ν : Type*} [DecidableEq ι] [DecidableEq κ] {N : ℕ}
    (e : Inputs ι κ ν ≃ Fin N) (V : Mat ι κ) (F : Mat ι ν)
    (i : ι) (j : κ) (t : ℝ) (q : Fin N) :
    pack e (Matrix.single i j t) V F q =
      if q = e (.inl (i,j)) then t else pack e 0 V F q := by
  obtain ⟨x, rfl⟩ := e.surjective q
  rcases x with (⟨a,b⟩ | (⟨a,b⟩ | ⟨a,b⟩)) <;>
    simp [pack, Matrix.single_apply, eq_comm]

private theorem pack_single_right {ι κ ν : Type*} [DecidableEq ι] [DecidableEq κ] {N : ℕ}
    (e : Inputs ι κ ν ≃ Fin N) (U : Mat ι κ) (F : Mat ι ν)
    (i : ι) (j : κ) (t : ℝ) (q : Fin N) :
    pack e U (Matrix.single i j t) F q =
      if q = e (.inr (.inl (i,j))) then t else pack e U 0 F q := by
  obtain ⟨x, rfl⟩ := e.surjective q
  rcases x with (⟨a,b⟩ | (⟨a,b⟩ | ⟨a,b⟩)) <;>
    simp [pack, Matrix.single_apply, eq_comm]

private theorem stack_inl {ι κ ν : Type*} (X : Mat ι ν) (Y : Mat κ ν) (i : ι) (j : ν) :
    stack X Y (.inl i) j = X i j := rfl

private theorem stack_inr {ι κ ν : Type*} (X : Mat ι ν) (Y : Mat κ ν) (i : κ) (j : ν) :
    stack X Y (.inr i) j = Y i j := rfl

private theorem tall_product {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X Y : Mat ι κ) (i j : κ) :
    (stack Y (1 : Mat κ κ) * ((stack Y (1 : Mat κ κ))ᵀ * stack X (0 : Mat κ κ))) (.inr i) j =
      (Yᵀ * X) i j := by
  have h : (stack Y (1 : Mat κ κ))ᵀ * stack X (0 : Mat κ κ) = Yᵀ * X := by
    ext a b
    simp [Matrix.mul_apply, Fintype.sum_sum_type, stack_inl, stack_inr]
  rw [h]
  change ((1 : Mat κ κ) * (Yᵀ * X)) i j = _
  rw [Matrix.one_mul]

private theorem shear_product {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Mat ι ι) (V : Mat ι κ) (i : ι) (j : κ) :
    (shear A * ((shear A)ᵀ * stack V (0 : Mat ι κ))) (.inr i) j =
      (A * V) i j := by
  have h : (shear A)ᵀ * stack V (0 : Mat ι κ) = stack V (0 : Mat ι κ) := by
    ext a b
    cases a with
    | inl a =>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, shear,
        fromBlocks_apply₁₁, fromBlocks_apply₂₁, stack_inl, stack_inr, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      change (((1 : Mat ι ι)ᵀ) * V) a b = V a b
      rw [transpose_one, Matrix.one_mul]
    | inr a =>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, shear, stack_inl, stack_inr]
  rw [h]
  simp [Matrix.mul_apply, Fintype.sum_sum_type, shear, stack_inl, stack_inr]

private theorem shear_above {d : ℕ} (A : Mat (Fin d) (Fin d)) :
    ∀ i j, rowBefore i j → shear A i j = 0 := by
  rintro (i | i) (j | j) h
  · exact Matrix.one_apply_ne (ne_of_lt h)
  · rfl
  · exact False.elim h
  · exact Matrix.one_apply_ne (ne_of_lt h)

private theorem shear_diag {d : ℕ} (A : Mat (Fin d) (Fin d)) :
    ∀ i, 0 < shear A i i := by
  rintro (i | i) <;> simp [shear]

private theorem tall_reverse (d r N : ℕ)
    (e : Inputs (Fin d ⊕ Fin r) (Fin r) (Fin r) ≃ Fin N)
    (p : Program N) (hp : ComputesTall e p) (X Y : Mat (Fin d) (Fin r)) :
    (p.run (tallBase e X Y)).ops ≤ 5*p.nodes ∧
    ∀ i j, (p.run (tallBase e X Y)).value.2 (e (.inr (.inl (.inr i,j)))) =
      (Y.transpose * X) i j := by
  refine ⟨run_ops _ _, ?_⟩
  intro i j
  let U := stack X (0 : Mat (Fin r) (Fin r))
  let F := stack Y (1 : Mat (Fin r) (Fin r))
  let z : ℝ → Reg N := fun t => pack e U (Matrix.single (.inr i) j t) F
  have h := run_coordinate p z (tallBase e X Y) (e (.inr (.inl (.inr i,j))))
    (fun t q => pack_single_right e U F (.inr i) j t q) (by simp [z, tallBase, U, F])
  have he (t : ℝ) : p.eval (z t) = t * (Yᵀ * X) i j := by
    change p.eval (pack e U (Matrix.single (.inr i) j t) F) = _
    rw [hp, obj_right, pair_single, tall_product]
  exact h.unique (by
    simp_rw [he]
    simpa only [one_mul] using! (hasDerivAt_id' (0 : ℝ)).mul_const ((Yᵀ * X) i j))

private theorem triangular_reverse (d r N : ℕ)
    (e : Inputs (Fin d ⊕ Fin d) (Fin r) (Fin d ⊕ Fin d) ≃ Fin N)
    (p : Program N) (hp : ComputesTriangular e p)
    (A : Mat (Fin d) (Fin d)) (V : Mat (Fin d) (Fin r)) :
    (p.run (triangularBase e A V)).ops ≤ 5*p.nodes ∧
    ∀ i j, (p.run (triangularBase e A V)).value.2 (e (.inl (.inr i,j))) =
      (A * V) i j := by
  refine ⟨run_ops _ _, ?_⟩
  intro i j
  let W := stack V (0 : Mat (Fin d) (Fin r))
  let z : ℝ → Reg N := fun t => pack e (Matrix.single (.inr i) j t) W (shear A)
  have h := run_coordinate p z (triangularBase e A V) (e (.inl (.inr i,j)))
    (fun t q => pack_single_left e W (shear A) (.inr i) j t q)
    (by simp [z, triangularBase, W])
  have he (t : ℝ) : p.eval (z t) = t * (A * V) i j := by
    change p.eval (pack e (Matrix.single (.inr i) j t) W (shear A)) = _
    rw [hp _ _ _ (shear_above A) (shear_diag A), obj_left, pair_single, shear_product]
  exact h.unique (by
    simp_rw [he]
    simpa only [one_mul] using! (hasDerivAt_id' (0 : ℝ)).mul_const ((A * V) i j))

end OMA.Mo360383

theorem OMA.solution : type_of% @OMA.S_mo_360383.main :=
  ⟨OMA.Mo360383.upper, OMA.Mo360383.tall_reverse, OMA.Mo360383.triangular_reverse⟩
