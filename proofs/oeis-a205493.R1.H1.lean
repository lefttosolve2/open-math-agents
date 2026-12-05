import OMAReductions.R_oeis_a205493_R1

/-!
Enumeration of weak alternating words by transfer matrix powers.

The original transfer matrix is reused from the merged reduction
oeis-a205493.R1 by Air-crypto, under Apache-2.0.

Credit: @AlexZander-666
-/

open private weakCount mass transfer in OMA.R_oeis_a205493_R1.H1

namespace Walk205493

open Matrix
open scoped BigOperators

private def edge (m : ℕ) (i j : Fin 4) : Prop :=
  4 - m ≤ i.val ∧
  4 - m ≤ j.val ∧
  7 - m ≤ i.val + j.val

private noncomputable def walkMatrix
    (m : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  transfer m

private noncomputable def matrixEntry
    (m k : ℕ) (a b : Fin 4) : ℝ :=
  (walkMatrix m ^ k : Matrix (Fin 4) (Fin 4) ℝ) a b

private noncomputable def walkMass (m k : ℕ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, matrixEntry m k a b

private def alt (m k : ℕ)
    (f : Fin (k + 1) → Fin m) : Prop :=
  ∀ i : Fin k,
    if i.val % 2 = 0 then
      (f i.castSucc).val ≤ (f i.succ).val
    else
      (f i.succ).val ≤ (f i.castSucc).val

private def good (m k : ℕ)
    (f : Fin (k + 1) → Fin 4) : Prop :=
  ∀ i : Fin k,
    edge m (f i.castSucc) (f i.succ)

private def pad (m : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4)
    (i : ℕ) (a : Fin m) : Fin 4 :=
  ⟨if i % 2 = 0 then
      3 - a.val
    else
      4 - m + a.val,
    by
      have ha := a.isLt
      split <;> omega⟩

private theorem pad_lower (m : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4)
    (i : ℕ) (a : Fin m) :
    4 - m ≤ (pad m hm h4 i a).val := by
  have ha := a.isLt
  unfold pad
  dsimp
  split <;> omega

private def unpad (m : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4)
    (i : ℕ) (a : Fin 4)
    (ha : 4 - m ≤ a.val) : Fin m :=
  ⟨if i % 2 = 0 then
      3 - a.val
    else
      a.val - (4 - m),
    by
      have hb := a.isLt
      split <;> omega⟩

private theorem unpad_pad (m : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4)
    (i : ℕ) (a : Fin m) :
    unpad m hm h4 i (pad m hm h4 i a)
      (pad_lower m hm h4 i a) = a := by
  apply Fin.ext
  have ha := a.isLt
  by_cases h : i % 2 = 0 <;> simp [unpad, pad, h]
  omega

private theorem pad_unpad (m : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4)
    (i : ℕ) (a : Fin 4)
    (ha : 4 - m ≤ a.val) :
    pad m hm h4 i
      (unpad m hm h4 i a ha) = a := by
  apply Fin.ext
  have hb := a.isLt
  by_cases h : i % 2 = 0 <;>
    simp [unpad, pad, h] <;> omega

private theorem edge_iff (m : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4)
    (i : ℕ) (a b : Fin m) :
    edge m (pad m hm h4 i a)
      (pad m hm h4 (i + 1) b) ↔
    (if i % 2 = 0 then
      a.val ≤ b.val
    else
      b.val ≤ a.val) := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hp : i % 2 = 0
  · have hq : (i + 1) % 2 ≠ 0 := by omega
    simp [edge, pad, hp, hq]
    omega
  · have hq : (i + 1) % 2 = 0 := by omega
    simp [edge, pad, hp, hq]
    omega

private theorem good_lower {m k : ℕ}
    {f : Fin (k + 2) → Fin 4}
    (hf : good m (k + 1) f)
    (i : Fin (k + 2)) :
    4 - m ≤ (f i).val := by
  unfold good at hf
  refine Fin.cases ?_ (fun j => ?_) i
  · have h :
        edge m
          (f (0 : Fin (k + 1)).castSucc)
          (f (0 : Fin (k + 1)).succ) :=
      hf (0 : Fin (k + 1))
    unfold edge at h
    exact h.1
  · have h :
        edge m (f j.castSucc) (f j.succ) :=
      hf j
    unfold edge at h
    exact h.2.1

private def walkEquiv (m k : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4) :
    {f : Fin (k + 2) → Fin m //
      alt m (k + 1) f} ≃
    {f : Fin (k + 2) → Fin 4 //
      good m (k + 1) f} where
  toFun f := by
    refine ⟨fun i =>
      pad m hm h4 i.val (f.val i), ?_⟩
    intro i
    exact
      (edge_iff m hm h4 i.val
        (f.val i.castSucc) (f.val i.succ)).2
        (f.property i)
  invFun f := by
    have hlo : ∀ i : Fin (k + 2),
        4 - m ≤ (f.val i).val :=
      @good_lower m k f.val f.property
    refine ⟨fun i =>
      unpad m hm h4 i.val (f.val i) (hlo i), ?_⟩
    intro i
    apply (edge_iff m hm h4 i.val _ _).1
    change edge m
      (pad m hm h4 i.val
        (unpad m hm h4 i.val
          (f.val i.castSucc) (hlo i.castSucc)))
      (pad m hm h4 (i.val + 1)
        (unpad m hm h4 (i.val + 1)
          (f.val i.succ) (hlo i.succ)))
    simpa only [pad_unpad] using f.property i
  left_inv f := by
    apply Subtype.ext
    funext i
    exact unpad_pad m hm h4 i.val (f.val i)
  right_inv f := by
    apply Subtype.ext
    funext i
    exact pad_unpad m hm h4 i.val (f.val i)
      (@good_lower m k f.val f.property i)

private noncomputable def cnt {α : Type*}
    [Fintype α] (p : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter p).card

private theorem count_bijection (m k : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4) :
    cnt (alt m (k + 1)) =
      cnt (good m (k + 1)) := by
  classical
  have h := Fintype.card_congr
    (walkEquiv m k hm h4)
  simpa only [cnt, Fintype.card_subtype] using h

private theorem split_sum {α : Type*}
    [Fintype α] (k : ℕ)
    (F : (Fin (k + 1) → α) → ℝ) :
    (∑ f, F f) =
      ∑ a : α, ∑ g : Fin k → α,
        F (Fin.cons a g) := by
  classical
  let e : α × (Fin k → α) ≃
      (Fin (k + 1) → α) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f =>
        (f 0, fun i => f i.succ)
      left_inv := by
        intro p
        rcases p with ⟨a, g⟩
        simp
      right_inv := by
        intro f
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp }
  calc
    (∑ f, F f) =
        ∑ p : α × (Fin k → α), F (e p) := by
      symm
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ a : α, ∑ g : Fin k → α,
        F (Fin.cons a g) := by
      rw [Fintype.sum_prod_type]
      rfl

private noncomputable def wt (m : ℕ)
    {k : ℕ} (f : Fin (k + 1) → Fin 4) : ℝ :=
  ∏ i : Fin k,
    walkMatrix m (f i.castSucc) (f i.succ)

private theorem wt_cons (m k : ℕ)
    (a b : Fin 4) (f : Fin k → Fin 4) :
    wt m (Fin.cons a (Fin.cons b f)) =
      walkMatrix m a b *
        wt m (Fin.cons b f) := by
  have hi (i : Fin k) :
      i.succ.castSucc = i.castSucc.succ :=
    Fin.ext rfl
  unfold wt
  rw [Fin.prod_univ_succ]
  simp [hi]

private theorem entry_zero (m : ℕ)
    (a b : Fin 4) :
    matrixEntry m 0 a b =
      if a = b then 1 else 0 := by
  classical
  simp [matrixEntry, Matrix.one_apply]

private theorem entry_succ (m k : ℕ)
    (a b : Fin 4) :
    matrixEntry m (k + 1) a b =
      ∑ c : Fin 4,
        walkMatrix m a c *
          matrixEntry m k c b := by
  unfold matrixEntry
  rw [pow_succ', Matrix.mul_apply]

private theorem row_sum (m k : ℕ) (a : Fin 4) :
    (∑ f : Fin k → Fin 4,
      wt m (Fin.cons a f)) =
      ∑ b : Fin 4, matrixEntry m k a b := by
  classical
  induction k generalizing a with
  | zero =>
      simp [wt, matrixEntry, Matrix.one_apply]
  | succ k ih =>
      rw [split_sum k]
      simp only [wt_cons, ← Finset.mul_sum, ih]
      simp only [entry_succ, Finset.mul_sum]
      exact Finset.sum_comm

private theorem total_sum (m k : ℕ) :
    (∑ f : Fin (k + 1) → Fin 4, wt m f) =
      walkMass m k := by
  unfold walkMass
  rw [split_sum k]
  simp_rw [row_sum]

private noncomputable def indWeight
    (m k : ℕ)
    (f : Fin (k + 1) → Fin 4) : ℝ := by
  classical
  exact if good m k f then 1 else 0

private theorem matrix_of_edge (m : ℕ)
    (a b : Fin 4) (h : edge m a b) :
    walkMatrix m a b = 1 := by
  unfold edge at h
  unfold walkMatrix transfer
  exact if_pos h

private theorem matrix_of_not_edge (m : ℕ)
    (a b : Fin 4) (h : ¬ edge m a b) :
    walkMatrix m a b = 0 := by
  unfold edge at h
  unfold walkMatrix transfer
  exact if_neg h

private theorem weight_indicator (m k : ℕ)
    (f : Fin (k + 1) → Fin 4) :
    wt m f = indWeight m k f := by
  classical
  unfold indWeight
  by_cases h : good m k f
  · rw [if_pos h]
    unfold wt
    unfold good at h
    apply Finset.prod_eq_one
    intro i _
    exact matrix_of_edge m
      (f i.castSucc) (f i.succ) (h i)
  · rw [if_neg h]
    unfold good at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    unfold wt
    exact Finset.prod_eq_zero
      (Finset.mem_univ i)
      (matrix_of_not_edge m
        (f i.castSucc) (f i.succ) hi)

private theorem count_weights (m k : ℕ) :
    (cnt (good m k) : ℝ) =
      ∑ f : Fin (k + 1) → Fin 4, wt m f := by
  classical
  calc
    (cnt (good m k) : ℝ) =
        ∑ f ∈ Finset.univ.filter (good m k),
          (1 : ℝ) := by
      simp [cnt]
    _ = ∑ f : Fin (k + 1) → Fin 4,
        indWeight m k f := by
      unfold indWeight
      exact Finset.sum_filter
        (good m k) (fun _ => (1 : ℝ))
    _ = ∑ f : Fin (k + 1) → Fin 4,
        wt m f := by
      apply Finset.sum_congr rfl
      intro f _
      exact (weight_indicator m k f).symm

private theorem walk_count (m k : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4) :
    (cnt (alt m (k + 1)) : ℝ) =
      walkMass m (k + 1) := by
  rw [count_bijection m k hm h4,
    count_weights, total_sum]

private def predecessor
    {k : ℕ} (i j : Fin (k + 1))
    (hij : j.val = i.val + 1) : Fin k :=
  ⟨i.val, by
    have hj := j.isLt
    omega⟩

private theorem predecessor_castSucc
    {k : ℕ} (i j : Fin (k + 1))
    (hij : j.val = i.val + 1) :
    (predecessor i j hij).castSucc = i := by
  apply Fin.ext
  rfl

private theorem predecessor_succ
    {k : ℕ} (i j : Fin (k + 1))
    (hij : j.val = i.val + 1) :
    (predecessor i j hij).succ = j := by
  apply Fin.ext
  exact hij.symm

private theorem pairs_iff (m k : ℕ)
    (f : Fin (k + 1) → Fin m) :
    (∀ i j : Fin (k + 1), j.val = i.val + 1 →
      (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)) ↔
      alt m k f := by
  unfold alt
  constructor
  · intro h i
    obtain ⟨he, ho⟩ := h i.castSucc i.succ rfl
    by_cases hp : i.val % 2 = 0
    · rw [if_pos hp]
      exact he (Nat.even_iff.mpr hp)
    · rw [if_neg hp]
      have hp' : i.val % 2 = 1 := by omega
      exact ho (Nat.odd_iff.mpr hp')
  · intro h i j hij
    let t := predecessor i j hij
    have ht := h t
    change (if i.val % 2 = 0 then (f t.castSucc).val ≤ (f t.succ).val
      else (f t.succ).val ≤ (f t.castSucc).val) at ht
    rw [show t.castSucc = i from predecessor_castSucc i j hij,
      show t.succ = j from predecessor_succ i j hij] at ht
    constructor
    · intro he
      simpa only [Fin.le_def, if_pos (Nat.even_iff.mp he)] using ht
    · intro ho
      have hp := Nat.odd_iff.mp ho
      simpa only [Fin.le_def, if_neg (show i.val % 2 ≠ 0 by omega)] using ht

private theorem filter_count (m k : ℕ)
    (hm : 1 ≤ m) (h4 : m ≤ 4)
    (p : (Fin (k + 2) → Fin m) → Prop)
    [DecidablePred p]
    (hp : ∀ f, p f ↔ alt m (k + 1) f) :
    ((Finset.univ.filter p).card : ℝ) =
      walkMass m (k + 1) := by
  classical
  have he :
      Finset.univ.filter p =
        Finset.univ.filter (alt m (k + 1)) := by
    ext f
    simp only [Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact hp f
  rw [he]
  simpa only [cnt] using walk_count m k hm h4

end Walk205493

open Walk205493

theorem OMA.solution : OMA.R_oeis_a205493_R1.H1 := by
  intro n m hm h4
  exact filter_count m (n + 3) hm h4 _ (pairs_iff m (n + 4))
