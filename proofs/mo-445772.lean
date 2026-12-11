import OMAStatements.S_mo_445772

-- Crux: For every x y : CompletedKacMoody and every k : ℤ,
-- (completedBracket x y).2 k - (completedBracket x y).2 (k - 1) =
--   (matrixBracket (rootAndCartanMatrix x) (rootAndCartanMatrix y)).val k k.
-- The coefficient at k is the sum of signed products crossing the cut after k.
-- Moving the cut from k - 1 to k retains only row k and column k in the difference.

namespace OMA
open S_mo_445772
open scoped BigOperators

private def cutWeight (k i : ℤ) : ℂ := if i ≤ k then 1 else 0

private def pairTerm (M N : BandedMatrix) (p : ℤ × ℤ) : ℂ :=
  M.val p.1 p.2 * N.val p.2 p.1

private def cutTerm (M N : BandedMatrix) (k : ℤ) (p : ℤ × ℤ) : ℂ :=
  (cutWeight k p.1 - cutWeight k p.2) * pairTerm M N p

private theorem finiteWeighted (M N : BandedMatrix) (k : ℤ) (w : ℤ × ℤ → ℂ)
    (hw : ∀ p, w p ≠ 0 → (p.1 ≤ k ∧ k ≤ p.2) ∨ (p.2 ≤ k ∧ k ≤ p.1)) :
    (Function.support fun p => w p * pairTerm M N p).Finite := by
  obtain ⟨b, hb⟩ := M.property
  let s := Finset.Icc (k - (b : ℤ)) (k + b)
  apply (Finset.finite_toSet (s.product s)).subset
  rintro ⟨i, j⟩ hp
  change w (i, j) * pairTerm M N (i, j) ≠ 0 at hp
  have hw' := hw (i, j) (by intro h; exact hp (by rw [h, zero_mul]))
  have hband : |i - j| ≤ (b : ℤ) :=
    le_of_not_gt (fun h => hp (by simp [pairTerm, hb i j h]))
  change (i, j) ∈ s.product s
  simp only [s, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hband
  change (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) at hw'
  change (k - (b : ℤ) ≤ i ∧ i ≤ k + b) ∧ (k - (b : ℤ) ≤ j ∧ j ≤ k + b)
  rcases hw' with ⟨hi, hj⟩ | ⟨hj, hi⟩ <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem finiteCut (M N : BandedMatrix) (k : ℤ) :
    (Function.support (cutTerm M N k)).Finite := by
  apply finiteWeighted M N k
  intro p hp
  by_cases hi : p.1 ≤ k <;> by_cases hj : p.2 ≤ k
  · simp [cutWeight, hi, hj] at hp
  · exact Or.inl ⟨hi, le_of_lt (lt_of_not_ge hj)⟩
  · exact Or.inr ⟨hj, le_of_lt (lt_of_not_ge hi)⟩
  · simp [cutWeight, hi, hj] at hp

private theorem finiteRow (M N : BandedMatrix) (k : ℤ) :
    (Function.support fun p : ℤ × ℤ => if p.1 = k then pairTerm M N p else 0).Finite := by
  simpa only [ite_mul, one_mul, zero_mul] using
    (finiteWeighted M N k (fun p => if p.1 = k then 1 else 0) (by
      intro p hp
      have h : p.1 = k := by by_contra hn; simp [hn] at hp
      rcases le_total k p.2 with hh | hh
      · exact Or.inl ⟨h.le, hh⟩
      · exact Or.inr ⟨hh, h.ge⟩))

private theorem finiteColumn (M N : BandedMatrix) (k : ℤ) :
    (Function.support fun p : ℤ × ℤ => if p.2 = k then pairTerm M N p else 0).Finite := by
  simpa only [ite_mul, one_mul, zero_mul] using
    (finiteWeighted M N k (fun p => if p.2 = k then 1 else 0) (by
      intro p hp
      have h : p.2 = k := by by_contra hn; simp [hn] at hp
      rcases le_total p.1 k with hh | hh
      · exact Or.inl ⟨hh, h.ge⟩
      · exact Or.inr ⟨h.le, hh⟩))

private theorem weight_step (k i : ℤ) :
    cutWeight k i - cutWeight (k - 1) i = if i = k then 1 else 0 := by
  by_cases h : i = k
  · subst i
    simp [cutWeight]
  · have he : (i ≤ k ↔ i ≤ k - 1) := by omega
    simp [cutWeight, he, h]

private theorem cutTerm_step (M N : BandedMatrix) (k : ℤ) (p : ℤ × ℤ) :
    cutTerm M N k p - cutTerm M N (k - 1) p =
      (if p.1 = k then pairTerm M N p else 0) -
        (if p.2 = k then pairTerm M N p else 0) := by
  calc
    _ = ((cutWeight k p.1 - cutWeight (k - 1) p.1) -
          (cutWeight k p.2 - cutWeight (k - 1) p.2)) * pairTerm M N p := by
            unfold cutTerm
            ring
    _ = _ := by simp only [weight_step, sub_mul, ite_mul, one_mul, zero_mul]

private theorem finsum_row (f : ℤ × ℤ → ℂ) (k : ℤ) :
    (∑ᶠ p, if p.1 = k then f p else 0) = ∑ᶠ j, f (k, j) := by
  let u : ℤ → ℤ × ℤ := fun j => (k, j)
  have hu : Function.Injective u := fun _ _ h => congrArg Prod.snd h
  have hr : ∀ p : ℤ × ℤ, p ∈ Set.range u ↔ p.1 = k := by
    rintro ⟨i, j⟩
    constructor
    · rintro ⟨a, ha⟩
      exact (congrArg Prod.fst ha).symm
    · intro h
      exact ⟨j, Prod.ext h.symm rfl⟩
  calc
    _ = ∑ᶠ p ∈ Set.range u, f p := by
      rw [finsum_mem_def]
      apply finsum_congr
      intro p
      simp [Set.indicator, hr p]
    _ = _ := finsum_mem_range hu

private theorem cut_step (M N : BandedMatrix) (k : ℤ) :
    (∑ᶠ p, cutTerm M N k p) - (∑ᶠ p, cutTerm M N (k - 1) p) =
      (matrixBracket M N).val k k := by
  let R : ℤ × ℤ → ℂ := fun p => if p.1 = k then pairTerm M N p else 0
  let C : ℤ × ℤ → ℂ := fun p => if p.2 = k then pairTerm M N p else 0
  have hR := finiteRow M N k
  have hC := finiteColumn M N k
  have hr : (∑ᶠ p, R p) = ∑ᶠ j, pairTerm M N (k, j) := finsum_row (pairTerm M N) k
  have hc : (∑ᶠ p, C p) = ∑ᶠ j, pairTerm M N (j, k) := by
    rw [← finsum_comp_equiv (Equiv.prodComm ℤ ℤ)]
    exact finsum_row (fun p => pairTerm M N p.swap) k
  let u : ℤ → ℤ × ℤ := fun j => (k, j)
  have hu : Function.Injective u := fun _ _ h => congrArg Prod.snd h
  have hr' : (Function.support fun j : ℤ => pairTerm M N (k, j)).Finite := by
    simpa [Function.support, u] using hR.preimage (f := u) hu.injOn
  let v : ℤ → ℤ × ℤ := fun j => (j, k)
  have hv : Function.Injective v := fun _ _ h => congrArg Prod.fst h
  have hc' : (Function.support fun j : ℤ => pairTerm M N (j, k)).Finite := by
    simpa [Function.support, v] using hC.preimage (f := v) hv.injOn
  calc
    _ = ∑ᶠ p, (cutTerm M N k p - cutTerm M N (k - 1) p) :=
      (finsum_sub_distrib (finiteCut M N k) (finiteCut M N (k - 1))).symm
    _ = ∑ᶠ p, (R p - C p) := finsum_congr (cutTerm_step M N k)
    _ = (∑ᶠ p, R p) - (∑ᶠ p, C p) := finsum_sub_distrib hR hC
    _ = (∑ᶠ j, pairTerm M N (k, j)) - (∑ᶠ j, pairTerm M N (j, k)) := by rw [hr, hc]
    _ = ∑ᶠ j, (pairTerm M N (k, j) - pairTerm M N (j, k)) := (finsum_sub_distrib hr' hc').symm
    _ = _ := by
      apply finsum_congr
      intro j
      simp only [pairTerm]
      rw [mul_comm (M.val j k) (N.val k j)]

private def upperTerm (M N : BandedMatrix) (k : ℤ) (p : ℤ × ℤ) : ℂ :=
  if p.1 ≤ k ∧ k < p.2 then pairTerm M N p else 0

private theorem finiteUpper (M N : BandedMatrix) (k : ℤ) :
    (Function.support (upperTerm M N k)).Finite := by
  change (Function.support fun p : ℤ × ℤ =>
    if p.1 ≤ k ∧ k < p.2 then pairTerm M N p else 0).Finite
  simpa only [ite_mul, one_mul, zero_mul] using
    (finiteWeighted M N k (fun p => if p.1 ≤ k ∧ k < p.2 then 1 else 0) (by
      intro p hp
      have h : p.1 ≤ k ∧ k < p.2 := by by_contra hn; simp [hn] at hp
      exact Or.inl ⟨h.1, h.2.le⟩))

private theorem cartan_eq_cut (x y : CompletedKacMoody) (k : ℤ) :
    (completedBracket x y).2 k =
      ∑ᶠ p, cutTerm (rootAndCartanMatrix x) (rootAndCartanMatrix y) k p := by
  let M := rootAndCartanMatrix x
  let N := rootAndCartanMatrix y
  have hSwap : (Function.support fun p : ℤ × ℤ => upperTerm N M k p.swap).Finite :=
    (finiteUpper N M k).preimage (Equiv.prodComm ℤ ℤ).injective.injOn
  calc
    _ = ∑ᶠ p, (upperTerm M N k p - upperTerm N M k p) := by
      simp only [completedBracket]
      apply finsum_congr
      intro p
      by_cases hp : p.1 ≤ k ∧ k < p.2
      · have hne : p.1 ≠ p.2 := ne_of_lt (lt_of_le_of_lt hp.1 hp.2)
        simp [upperTerm, pairTerm, hp, M, N, rootAndCartanMatrix, hne, Ne.symm hne]
      · simp [upperTerm, hp]
    _ = (∑ᶠ p, upperTerm M N k p) - (∑ᶠ p, upperTerm N M k p) :=
      finsum_sub_distrib (finiteUpper M N k) (finiteUpper N M k)
    _ = (∑ᶠ p, upperTerm M N k p) - (∑ᶠ p : ℤ × ℤ, upperTerm N M k p.swap) := by
      rw [show (∑ᶠ p : ℤ × ℤ, upperTerm N M k p.swap) = ∑ᶠ p, upperTerm N M k p
        from finsum_comp_equiv (Equiv.prodComm ℤ ℤ)]
    _ = ∑ᶠ p : ℤ × ℤ, (upperTerm M N k p - upperTerm N M k p.swap) :=
      (finsum_sub_distrib (finiteUpper M N k) hSwap).symm
    _ = _ := by
      apply finsum_congr
      intro p
      change upperTerm M N k p - upperTerm N M k p.swap = cutTerm M N k p
      have h₁ : k < p.1 ↔ ¬ p.1 ≤ k := by omega
      have h₂ : k < p.2 ↔ ¬ p.2 ≤ k := by omega
      by_cases hi : p.1 ≤ k <;> by_cases hj : p.2 ≤ k <;>
        simp [cutTerm, cutWeight, upperTerm, pairTerm, Prod.swap, h₁, h₂, hi, hj, mul_comm]

private theorem cartan_diff (x y : CompletedKacMoody) (k : ℤ) :
    (completedBracket x y).2 k - (completedBracket x y).2 (k - 1) =
      (matrixBracket (rootAndCartanMatrix x) (rootAndCartanMatrix y)).val k k := by
  rw [cartan_eq_cut, cartan_eq_cut]
  exact cut_step _ _ _

private theorem cartan_zero (x y : CompletedKacMoody) :
    (completedBracket x y).2 0 = kacCocycle (rootAndCartanMatrix x) (rootAndCartanMatrix y) := by
  rw [cartan_eq_cut]
  simp only [cutTerm, cutWeight, pairTerm, kacCocycle, cutoff, mul_assoc]

private theorem root_diag (x : CompletedKacMoody) (i : ℤ) :
    (rootAndCartanMatrix x).val i i = x.2 i - x.2 (i - 1) :=
  if_pos rfl

private theorem root_off (x : CompletedKacMoody) {i j : ℤ} (h : i ≠ j) :
    (rootAndCartanMatrix x).val i j = x.1.val.val i j :=
  if_neg h

private def recover (d : ℤ → ℂ) (z : ℂ) (i : ℤ) : ℂ :=
  i.inductionOn' 0 z (fun j _ c => c + d (j + 1)) (fun j _ c => c - d j)

private theorem recover_zero (d : ℤ → ℂ) (z : ℂ) : recover d z 0 = z := by
  unfold recover
  rw [Int.inductionOn'_self]

private theorem recover_diff (d : ℤ → ℂ) (z : ℂ) (i : ℤ) :
    recover d z i - recover d z (i - 1) = d i := by
  by_cases hi : i ≤ 0
  · have h : recover d z (i - 1) = recover d z i - d i := by
      unfold recover
      rw [Int.inductionOn'_sub_one hi]
    rw [h]
    abel
  · have h : recover d z i = recover d z (i - 1) + d i := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      unfold recover
      rw [Int.inductionOn'_add_one (show 0 ≤ i - 1 by omega), sub_add_cancel]
    rw [h]
    abel

private theorem eq_of_differences (c d : ℤ → ℂ) (hz : c 0 = d 0)
    (h : ∀ i : ℤ, c i - c (i - 1) = d i - d (i - 1)) : c = d := by
  funext i
  induction i using Int.induction_on with
  | zero => exact hz
  | succ n ih =>
    have H := h ((n : ℤ) + 1)
    rw [add_sub_cancel_right, ih] at H
    linear_combination H
  | pred n ih =>
    have H := h (-(n : ℤ))
    rw [ih] at H
    linear_combination -H

private def toExtension : CompletedKacMoody →ₗ[ℂ] AInfinity where
  toFun x := (rootAndCartanMatrix x, x.2 0)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      change (rootAndCartanMatrix (x + y)).val i j =
        (rootAndCartanMatrix x).val i j + (rootAndCartanMatrix y).val i j
      by_cases h : i = j
      · subst j
        simp only [root_diag, Prod.snd_add, Pi.add_apply]
        abel
      · simp only [root_off _ h]
        rfl
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      change (rootAndCartanMatrix (c • x)).val i j = c • (rootAndCartanMatrix x).val i j
      by_cases h : i = j
      · subst j
        simp only [root_diag]
        change c • x.2 i - c • x.2 (i - 1) = c • (x.2 i - x.2 (i - 1))
        exact (smul_sub c _ _).symm
      · simp only [root_off _ h]
        rfl
    · rfl

private theorem toExtension_bijective : Function.Bijective toExtension := by
  constructor
  · intro x y h
    have hm : rootAndCartanMatrix x = rootAndCartanMatrix y := congrArg Prod.fst h
    have hz : x.2 0 = y.2 0 := congrArg Prod.snd h
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext i j
      by_cases hij : i = j
      · subst j
        exact (x.1.property i).trans (y.1.property i).symm
      · have he := congrArg (fun M : BandedMatrix => M.val i j) hm
        simpa only [root_off _ hij] using he
    · apply eq_of_differences x.2 y.2 hz
      intro i
      have he := congrArg (fun M : BandedMatrix => M.val i i) hm
      simpa only [root_diag] using he
  · rintro ⟨M, z⟩
    let x : CompletedKacMoody := (offDiagonalPart M, recover (fun i => M.val i i) z)
    refine ⟨x, Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      funext i j
      change (rootAndCartanMatrix x).val i j = M.val i j
      by_cases hij : i = j
      · subst j
        rw [root_diag]
        exact recover_diff _ _ _
      · rw [root_off _ hij]
        exact if_neg hij
    · exact recover_zero (fun i => M.val i i) z

end OMA

open OMA.S_mo_445772 in
theorem OMA.solution : type_of% @OMA.S_mo_445772.main := by
  refine ⟨LinearEquiv.ofBijective toExtension toExtension_bijective, ?_⟩
  intro x y
  change (rootAndCartanMatrix (completedBracket x y), (completedBracket x y).2 0) =
    (matrixBracket (rootAndCartanMatrix x) (rootAndCartanMatrix y),
      kacCocycle (rootAndCartanMatrix x) (rootAndCartanMatrix y))
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    change (rootAndCartanMatrix (completedBracket x y)).val i j = _
    by_cases hij : i = j
    · subst j
      rw [root_diag]
      exact cartan_diff x y i
    · rw [root_off _ hij]
      exact if_neg hij
  · exact cartan_zero x y
