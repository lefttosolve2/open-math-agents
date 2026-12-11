import OMAStatements.S_mo_288082

open scoped BigOperators

namespace OMA.P_mo_288082

open OMA.S_mo_288082

/-! ### Section 1: Pure Constructive Integer & Finset Helpers -/

private lemma int_mul_sum {α : Type} (s : Finset α) (a : ℤ) (f : α → ℤ) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Int.mul_add, ih]

private lemma int_sum_mul {α : Type} (s : Finset α) (f : α → ℤ) (a : ℤ) :
    (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Int.add_mul, ih]

private lemma int_sum_sub {α : Type} (s : Finset α) (f g : α → ℤ) :
    ∑ x ∈ s, (f x - g x) = (∑ x ∈ s, f x) - (∑ x ∈ s, g x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ih]
    omega

private lemma int_sum_nonneg {α : Type} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∑ x ∈ s, f x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons]
    have hx0 : 0 ≤ f x := hf x (Finset.mem_cons_self x s)
    have hs0 : 0 ≤ ∑ y ∈ s, f y := ih fun y hy => hf y (Finset.mem_cons_of_mem hy)
    omega

private lemma int_sum_eq_zero_of_nonneg {α : Type} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x = 0) :
    ∀ x ∈ s, f x = 0 := by
  induction s using Finset.cons_induction with
  | empty =>
    intro x hx
    exact absurd hx (Finset.notMem_empty x)
  | cons a s ha ih =>
    rw [Finset.sum_cons] at hsum
    have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∑ y ∈ s, f y := int_sum_nonneg s f fun y hy => hf y (Finset.mem_cons_of_mem hy)
    have hfa : f a = 0 := by omega
    have hfs : ∑ y ∈ s, f y = 0 := by omega
    intro x hx
    rcases Finset.mem_cons.mp hx with rfl | hx'
    · exact hfa
    · exact ih (fun y hy => hf y (Finset.mem_cons_of_mem hy)) hfs x hx'

private lemma nat_cast_sum {α : Type} (s : Finset α) (f : α → ℕ) :
    ((∑ x ∈ s, f x : ℕ) : ℤ) = ∑ x ∈ s, (f x : ℤ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Int.natCast_add, ih]

private lemma neg_one_pow_add (a b : ℕ) :
    (-1 : ℤ) ^ (a + b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, pow_succ, pow_succ, ih, Int.mul_assoc]

private lemma neg_one_pow_two_mul (k : ℕ) :
    (-1 : ℤ) ^ (k + k) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (k + 1) + (k + 1) = (k + k) + 2 := by omega
    rw [h, neg_one_pow_add, ih]
    rfl

private lemma neg_one_pow_cases (n : ℕ) :
    (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [pow_succ]
    rcases ih with h | h
    · rw [h]
      exact Or.inr rfl
    · rw [h]
      exact Or.inl rfl

private lemma weight_coeff_nonneg (k j : ℕ) (hjk : j ≤ k) :
    0 ≤ (k : ℤ) - (j : ℤ) * (-1 : ℤ) ^ (k + j) := by
  rcases neg_one_pow_cases (k + j) with h | h <;> rw [h] <;> omega

private lemma weight_coeff_pos (k j : ℕ) (hjk : j < k) :
    0 < (k : ℤ) - (j : ℤ) * (-1 : ℤ) ^ (k + j) := by
  rcases neg_one_pow_cases (k + j) with h | h <;> rw [h] <;> omega

/-! ### Section 2: Weight-Defect Identity & Purity Characterization -/

private lemma weight_defect_identity {N : ℕ} (h : WeightTable N) :
    ∑ j : Fin (N + 1), (j.val : ℤ) * (compactPoincare h j - virtPoincare h j) =
      ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
        ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) := by
  have h1 : (∑ j : Fin (N + 1), (j.val : ℤ) * (compactPoincare h j - virtPoincare h j)) =
      (∑ j : Fin (N + 1), (j.val : ℤ) * compactPoincare h j) -
      (∑ j : Fin (N + 1), (j.val : ℤ) * virtPoincare h j) := by
    rw [← int_sum_sub]
    refine Finset.sum_congr rfl fun j _ => Int.mul_sub _ _ _
  have h2 : (∑ j : Fin (N + 1), (j.val : ℤ) * compactPoincare h j) =
      ∑ k : Fin (N + 1), ∑ j : Fin (N + 1), (k.val : ℤ) * (h k j : ℤ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold compactPoincare
    exact int_mul_sum _ _ _
  have h3 : (∑ j : Fin (N + 1), (j.val : ℤ) * virtPoincare h j) =
      ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
        (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ) := by
    have hstep : (∑ j : Fin (N + 1), (j.val : ℤ) * virtPoincare h j) =
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold virtPoincare
      rw [int_mul_sum]
      refine Finset.sum_congr rfl fun k _ => (Int.mul_assoc _ _ _).symm
    rw [hstep, Finset.sum_comm]
  rw [h1, h2, h3, ← int_sum_sub]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← int_sum_sub]
  refine Finset.sum_congr rfl fun j _ => (Int.sub_mul _ _ _).symm

private lemma virt_eq_compact_of_pure {N : ℕ} {h : WeightTable N} (hpure : IsPure h) :
    virtPoincare h = compactPoincare h := by
  funext j
  unfold virtPoincare compactPoincare
  have hL : (∑ k : Fin (N + 1), (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ)) = (h j j : ℤ) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (N + 1)))
      (fun k => (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ)) (Finset.mem_univ j)
    have herase : ∑ k ∈ (Finset.univ : Finset (Fin (N + 1))).erase j,
        (-1 : ℤ) ^ (k.val + j.val) * (h k j : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ j := (Finset.mem_erase.mp hk).1
      rw [hpure k j hne]
      simp
    rw [herase, add_zero, neg_one_pow_two_mul, Int.one_mul] at hsplit
    exact hsplit.symm
  have hR : (∑ w : Fin (N + 1), (h j w : ℤ)) = (h j j : ℤ) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (N + 1)))
      (fun w => (h j w : ℤ)) (Finset.mem_univ j)
    have herase : ∑ w ∈ (Finset.univ : Finset (Fin (N + 1))).erase j, (h j w : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hne : j ≠ w := Ne.symm (Finset.mem_erase.mp hw).1
      rw [hpure j w hne]
      rfl
    rw [herase, add_zero] at hsplit
    exact hsplit.symm
  rw [hL, hR]

private lemma pure_of_virt_eq_compact {N : ℕ} {h : WeightTable N}
    (hdel : SatisfiesDeligneBound h) (heq : virtPoincare h = compactPoincare h) :
    IsPure h := by
  have hzero : ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
      ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) = 0 := by
    rw [← weight_defect_identity, heq]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  have hterm_nn : ∀ k j : Fin (N + 1),
      0 ≤ ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ) := by
    intro k j
    by_cases hlt : k.val < j.val
    · rw [hdel k j hlt]
      simp
    · have hle : j.val ≤ k.val := by omega
      exact Int.mul_nonneg (weight_coeff_nonneg k.val j.val hle) (Int.natCast_nonneg _)
  have hrow_zero := int_sum_eq_zero_of_nonneg Finset.univ
    (fun k : Fin (N + 1) => ∑ j : Fin (N + 1),
      ((k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val)) * (h k j : ℤ))
    (fun k _ => int_sum_nonneg Finset.univ _ fun j _ => hterm_nn k j) hzero
  intro k j hkj
  by_cases hlt : k.val < j.val
  · exact hdel k j hlt
  · have hgt : j.val < k.val := by
      have hne : k.val ≠ j.val := fun he => hkj (Fin.ext he)
      omega
    have hentry := int_sum_eq_zero_of_nonneg Finset.univ _
      (fun j' _ => hterm_nn k j') (hrow_zero k (Finset.mem_univ k)) j (Finset.mem_univ j)
    have hpos : 0 < (k.val : ℤ) - (j.val : ℤ) * (-1 : ℤ) ^ (k.val + j.val) :=
      weight_coeff_pos k.val j.val hgt
    rcases Int.mul_eq_zero.mp hentry with hc | hh
    · omega
    · exact Int.natCast_eq_zero.mp hh

/-! ### Section 3: Affine Pavings & Smooth Duality Criterion -/

private lemma affinePaving_pure {r N : ℕ} (d : Fin r → ℕ) :
    IsPure (affinePavingTable (N := N) d) := by
  intro k j hkj
  unfold affinePavingTable
  refine Finset.sum_eq_zero fun i _ => ?_
  have hneg : ¬ (k.val = 2 * d i ∧ j.val = 2 * d i) := by
    rintro ⟨hk, hj⟩
    exact hkj (Fin.ext (hk.trans hj.symm))
  simp [hneg]

private lemma affine_space_non_palindromic (d : ℕ) (hd : 1 ≤ d) :
    let hA : WeightTable (2 * d) := affinePavingTable (fun _ : Fin 1 => d)
    virtPoincare hA = compactPoincare hA ∧
    virtPoincare hA ⟨2 * d, by omega⟩ ≠ compactPoincare hA ⟨2 * d - 2 * d, by omega⟩ := by
  intro hA
  have hpure : IsPure hA := affinePaving_pure (fun _ : Fin 1 => d)
  have heq : virtPoincare hA = compactPoincare hA := virt_eq_compact_of_pure hpure
  refine ⟨heq, ?_⟩
  rw [heq]
  have h1 : compactPoincare hA ⟨2 * d, by omega⟩ = 1 := by
    have hdiag : compactPoincare hA ⟨2 * d, by omega⟩ =
        (hA ⟨2 * d, by omega⟩ ⟨2 * d, by omega⟩ : ℤ) := by
      unfold compactPoincare
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * d + 1)))
        (fun j => (hA ⟨2 * d, by omega⟩ j : ℤ)) (Finset.mem_univ ⟨2 * d, by omega⟩)
      have herase : ∑ j ∈ (Finset.univ : Finset (Fin (2 * d + 1))).erase ⟨2 * d, by omega⟩,
          (hA ⟨2 * d, by omega⟩ j : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [hpure ⟨2 * d, by omega⟩ j (Ne.symm (Finset.mem_erase.mp hj).1)]
        rfl
      rw [herase, add_zero] at hsplit
      exact hsplit.symm
    rw [hdiag]
    simp [hA, affinePavingTable]
  have h0 : compactPoincare hA ⟨2 * d - 2 * d, by omega⟩ = 0 := by
    unfold compactPoincare
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : hA ⟨2 * d - 2 * d, by omega⟩ j = 0 := by
      unfold hA affinePavingTable
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (0 : ℕ) ≠ 2 * d := by omega
      simp [hne]
    rw [hz]
    rfl
  rw [h1, h0]
  decide

/-! ### Section 4: Künneth Convolution Closure & Multiplicativity -/

private lemma kunneth_deligne {N₁ N₂ : ℕ} {h₁ : WeightTable N₁} {h₂ : WeightTable N₂}
    (hd₁ : SatisfiesDeligneBound h₁) (hd₂ : SatisfiesDeligneBound h₂) :
    SatisfiesDeligneBound (kunnethTable h₁ h₂) := by
  intro k j hkj
  unfold kunnethTable
  refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
    Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
  by_cases hcond : k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
  · rcases hcond with ⟨hk, hj⟩
    by_cases h1 : k₁.val < j₁.val
    · simp [hk, hj, hd₁ k₁ j₁ h1]
    · have h2 : k₂.val < j₂.val := by omega
      simp [hk, hj, hd₂ k₂ j₂ h2]
  · simp [hcond]

private lemma kunneth_pure {N₁ N₂ : ℕ} {h₁ : WeightTable N₁} {h₂ : WeightTable N₂}
    (hp₁ : IsPure h₁) (hp₂ : IsPure h₂) :
    IsPure (kunnethTable h₁ h₂) := by
  intro k j hkj
  unfold kunnethTable
  refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
    Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
  by_cases hcond : k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
  · rcases hcond with ⟨hk, hj⟩
    by_cases h1 : k₁ = j₁
    · have h2 : k₂ ≠ j₂ := by
        intro heq
        apply hkj
        apply Fin.ext
        have h1v : k₁.val = j₁.val := congrArg Fin.val h1
        have h2v : k₂.val = j₂.val := congrArg Fin.val heq
        omega
      simp [hk, hj, hp₂ k₂ j₂ h2]
    · simp [hk, hj, hp₁ k₁ j₁ h1]
  · simp [hcond]

private lemma kunneth_virtPoincare {N₁ N₂ : ℕ} (h₁ : WeightTable N₁) (h₂ : WeightTable N₂) :
    virtPoincare (kunnethTable h₁ h₂) = polyMul (virtPoincare h₁) (virtPoincare h₂) := by
  funext j
  unfold virtPoincare kunnethTable polyMul
  have hcast : ∀ k : Fin (N₁ + N₂ + 1),
      (-1 : ℤ) ^ (k.val + j.val) *
        ((∑ k₁ : Fin (N₁ + 1), ∑ k₂ : Fin (N₂ + 1),
          ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1),
            if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
            then h₁ k₁ j₁ * h₂ k₂ j₂ else 0 : ℕ) : ℤ) =
      ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1),
        ∑ k₁ : Fin (N₁ + 1), ∑ k₂ : Fin (N₂ + 1),
          if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
          then (-1 : ℤ) ^ (k.val + j.val) * ((h₁ k₁ j₁ : ℤ) * (h₂ k₂ j₂ : ℤ)) else 0 := by
    intro k
    rw [nat_cast_sum, int_mul_sum]
    have hinner : (∑ k₁ : Fin (N₁ + 1), (-1 : ℤ) ^ (k.val + j.val) *
        ((∑ k₂ : Fin (N₂ + 1), ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1),
          if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
          then h₁ k₁ j₁ * h₂ k₂ j₂ else 0 : ℕ) : ℤ)) =
        ∑ k₁ : Fin (N₁ + 1), ∑ k₂ : Fin (N₂ + 1),
          ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1),
            if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
            then (-1 : ℤ) ^ (k.val + j.val) * ((h₁ k₁ j₁ : ℤ) * (h₂ k₂ j₂ : ℤ)) else 0 := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [nat_cast_sum, int_mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [nat_cast_sum, int_mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [nat_cast_sum, int_mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      by_cases hc : k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
      · simp [hc, Int.natCast_mul]
      · simp [hc]
    rw [hinner]
    -- Reorder ∑ k₁ ∑ k₂ ∑ j₁ ∑ j₂ to ∑ j₁ ∑ j₂ ∑ k₁ ∑ k₂
    have hsw1 : ∀ k₁ : Fin (N₁ + 1),
        (∑ k₂ : Fin (N₂ + 1), ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1),
          if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
          then (-1 : ℤ) ^ (k.val + j.val) * ((h₁ k₁ j₁ : ℤ) * (h₂ k₂ j₂ : ℤ)) else 0) =
        ∑ j₁ : Fin (N₁ + 1), ∑ j₂ : Fin (N₂ + 1), ∑ k₂ : Fin (N₂ + 1),
          if k₁.val + k₂.val = k.val ∧ j₁.val + j₂.val = j.val
          then (-1 : ℤ) ^ (k.val + j.val) * ((h₁ k₁ j₁ : ℤ) * (h₂ k₂ j₂ : ℤ)) else 0 := by
      intro k₁
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
  simp_rw [hcast]
  -- Move ∑ k inside ∑ j₁ ∑ j₂ ∑ k₁ ∑ k₂
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  by_cases hj : j₁.val + j₂.val = j.val
  · simp only [hj, and_true, ↓reduceIte]
    rw [Finset.sum_comm]
    have hsw : (∑ k₁ : Fin (N₁ + 1), ∑ k : Fin (N₁ + N₂ + 1), ∑ k₂ : Fin (N₂ + 1),
        if k₁.val + k₂.val = k.val
        then (-1 : ℤ) ^ (k.val + j.val) * ((h₁ k₁ j₁ : ℤ) * (h₂ k₂ j₂ : ℤ)) else 0) =
      ∑ k₁ : Fin (N₁ + 1), ∑ k₂ : Fin (N₂ + 1),
        ((-1 : ℤ) ^ (k₁.val + j₁.val) * (h₁ k₁ j₁ : ℤ)) *
        ((-1 : ℤ) ^ (k₂.val + j₂.val) * (h₂ k₂ j₂ : ℤ)) := by
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      let k₀ : Fin (N₁ + N₂ + 1) := ⟨k₁.val + k₂.val, by omega⟩
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (N₁ + N₂ + 1)))
        (fun k => if k₁.val + k₂.val = k.val
          then (-1 : ℤ) ^ (k.val + j.val) * ((h₁ k₁ j₁ : ℤ) * (h₂ k₂ j₂ : ℤ)) else 0)
        (Finset.mem_univ k₀)
      have herase : ∑ k ∈ (Finset.univ : Finset (Fin (N₁ + N₂ + 1))).erase k₀,
          (if k₁.val + k₂.val = k.val
            then (-1 : ℤ) ^ (k.val + j.val) * ((h₁ k₁ j₁ : ℤ) * (h₂ k₂ j₂ : ℤ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k₁.val + k₂.val ≠ k.val := fun heq =>
          (Finset.mem_erase.mp hk).1 (Fin.ext heq.symm)
        simp [hne]
      rw [herase, add_zero] at hsplit
      rw [← hsplit]
      have hk0 : k₁.val + k₂.val = k₀.val := rfl
      simp only [hk0, ↓reduceIte]
      have hexp : k₀.val + j.val = (k₁.val + j₁.val) + (k₂.val + j₂.val) := by
        change k₁.val + k₂.val + j.val = _
        omega
      rw [hexp, neg_one_pow_add]
      -- Rearrange (a * b) * (c * d) = (a * c) * (b * d)
      rw [Int.mul_assoc, ← Int.mul_assoc ((-1 : ℤ) ^ (k₂.val + j₂.val)),
        Int.mul_comm ((-1 : ℤ) ^ (k₂.val + j₂.val)) (h₁ k₁ j₁ : ℤ),
        Int.mul_assoc (h₁ k₁ j₁ : ℤ), ← Int.mul_assoc]
    rw [hsw, int_sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [int_mul_sum]
  · simp only [hj, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl

/-! ### Section 5: Explicit Non-Pure Counterexamples ($\mathbb{G}_m$ and Nodal Cubic Curve) -/

private lemma gm_counterexample :
    SatisfiesDeligneBound gmTable ∧ ¬ IsPure gmTable ∧
    virtPoincare gmTable ≠ compactPoincare gmTable ∧
    virtPoincare gmTable ⟨0, by decide⟩ = -1 := by
  have hdel : SatisfiesDeligneBound gmTable := by
    unfold SatisfiesDeligneBound gmTable
    decide
  have hnotpure : ¬ IsPure gmTable := by
    intro hp
    have h10 := hp ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    exact absurd h10 (by decide)
  have hval : virtPoincare gmTable ⟨0, by decide⟩ = -1 := by decide
  have hne : virtPoincare gmTable ≠ compactPoincare gmTable := by
    intro heq
    have h0 := congrFun heq ⟨0, by decide⟩
    exact absurd h0 (by decide)
  exact ⟨hdel, hnotpure, hne, hval⟩

private lemma nodalCubic_counterexample :
    SatisfiesDeligneBound nodalCubicTable ∧ ¬ IsPure nodalCubicTable ∧
    virtPoincare nodalCubicTable ≠ compactPoincare nodalCubicTable ∧
    virtPoincare nodalCubicTable ⟨0, by decide⟩ = 0 ∧
    compactPoincare nodalCubicTable ⟨0, by decide⟩ = 1 := by
  have hdel : SatisfiesDeligneBound nodalCubicTable := by
    unfold SatisfiesDeligneBound nodalCubicTable
    decide
  have hnotpure : ¬ IsPure nodalCubicTable := by
    intro hp
    have h10 := hp ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide)
    exact absurd h10 (by decide)
  have hv0 : virtPoincare nodalCubicTable ⟨0, by decide⟩ = 0 := by decide
  have hc0 : compactPoincare nodalCubicTable ⟨0, by decide⟩ = 1 := by decide
  have hne : virtPoincare nodalCubicTable ≠ compactPoincare nodalCubicTable := by
    intro heq
    have h0 := congrFun heq ⟨0, by decide⟩
    rw [hv0, hc0] at h0
    exact absurd h0 (by decide)
  exact ⟨hdel, hnotpure, hne, hv0, hc0⟩

end OMA.P_mo_288082

open OMA.S_mo_288082 OMA.P_mo_288082

theorem OMA.solution : type_of% @OMA.S_mo_288082.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, gm_counterexample, nodalCubic_counterexample⟩
  · intro N h
    refine ⟨weight_defect_identity h, fun hdel =>
      ⟨pure_of_virt_eq_compact hdel, virt_eq_compact_of_pure⟩⟩
  · intro d h hpure
    rw [virt_eq_compact_of_pure hpure]
  · exact affine_space_non_palindromic
  · intro N₁ N₂ h₁ h₂
    exact ⟨kunneth_deligne, kunneth_pure, kunneth_virtPoincare h₁ h₂⟩
  · intro r N d
    have hp := affinePaving_pure (N := N) d
    exact ⟨hp, virt_eq_compact_of_pure hp⟩
