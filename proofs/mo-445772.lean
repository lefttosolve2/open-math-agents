import OMAStatements.S_mo_445772
import Mathlib

/-!
The isomorphism sends `x` to the banded matrix `rootAndCartanMatrix x` together with the
coroot coordinate `x.2 0`. It is bijective because a function `c` on the integers is determined
by `c 0` and its differences `c k - c (k - 1)`, which form an arbitrary diagonal.

For the brackets put `G i j = X i j * Y j i - Y i j * X j i`, an antisymmetric banded kernel.
The coroot coefficient at `k` is the sum of `G i j` over `i ≤ k < j`. The difference of two
consecutive coefficients is the row sum of `G` at `k`, which is the diagonal entry of the matrix
commutator, and the coefficient at `0` is Kac's cocycle. All sums are reduced to finite boxes.
-/

open OMA.S_mo_445772 in
theorem OMA.solution : type_of% @OMA.S_mo_445772.main := by
  -- reduction of the coroot coefficient to a finite box
  have hbox : ∀ (G : ℤ → ℤ → ℂ) (n : ℕ), (∀ i j : ℤ, (n : ℤ) < |i - j| → G i j = 0) →
      ∀ (k : ℤ) (S : Finset ℤ), Finset.Icc (k - n) (k + n) ⊆ S →
      (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k ∧ k < p.2 then G p.1 p.2 else 0) =
        ∑ i ∈ S, ∑ j ∈ S, if i ≤ k ∧ k < j then G i j else 0 := by
    intro G n hG k S hS
    have hsupp : Function.support
        (fun p : ℤ × ℤ => if p.1 ≤ k ∧ k < p.2 then G p.1 p.2 else 0) ⊆
        ((S ×ˢ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      intro p hp
      have hp' : (if p.1 ≤ k ∧ k < p.2 then G p.1 p.2 else 0) ≠ 0 := hp
      by_cases hc : p.1 ≤ k ∧ k < p.2
      · rw [if_pos hc] at hp'
        have hb := abs_le.1 (not_lt.1 fun hlt => hp' (hG p.1 p.2 hlt))
        exact Finset.mem_coe.2 (Finset.mem_product.2
          ⟨hS (Finset.mem_Icc.2 ⟨by omega, by omega⟩),
            hS (Finset.mem_Icc.2 ⟨by omega, by omega⟩)⟩)
      · exact absurd (if_neg hc) hp'
    exact (finsum_eq_sum_of_support_subset _ hsupp).trans (Finset.sum_product _ _ _)
  -- consecutive coroot coefficients differ by a row sum
  have keyII : ∀ (G : ℤ → ℤ → ℂ) (n : ℕ), (∀ i j : ℤ, (n : ℤ) < |i - j| → G i j = 0) →
      (∀ i j : ℤ, G j i = -G i j) → ∀ k : ℤ,
      (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k ∧ k < p.2 then G p.1 p.2 else 0) -
        (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k - 1 ∧ k - 1 < p.2 then G p.1 p.2 else 0) =
        ∑ᶠ l : ℤ, G k l := by
    intro G n hG hGa k
    have hGkk : G k k = 0 := by linear_combination (1 / 2 : ℂ) * hGa k k
    obtain ⟨S, hSdef⟩ : ∃ S : Finset ℤ, S = Finset.Icc (k - n - 1) (k + n) := ⟨_, rfl⟩
    have hkS : k ∈ S := by
      rw [hSdef]
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hS1 : Finset.Icc (k - n) (k + n) ⊆ S := by
      rw [hSdef]
      exact Finset.Icc_subset_Icc (by omega) (by omega)
    have hS2 : Finset.Icc (k - 1 - n) (k - 1 + n) ⊆ S := by
      rw [hSdef]
      exact Finset.Icc_subset_Icc (by omega) (by omega)
    have hrow : ∑ᶠ l : ℤ, G k l = ∑ l ∈ S, G k l := by
      refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
      have hl' : G k l ≠ 0 := hl
      have hb := abs_le.1 (not_lt.1 fun hlt => hl' (hG k l hlt))
      rw [hSdef]
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have P1 : ∀ i j : ℤ, (if i ≤ k ∧ k < j then G i j else 0) -
        (if i ≤ k - 1 ∧ k - 1 < j then G i j else 0) =
        (if i = k then (if k < j then G k j else 0) else 0) -
          (if j = k then (if i < k then G i k else 0) else 0) := by
      intro i j
      rcases lt_trichotomy i k with h | h | h
      · rcases lt_trichotomy j k with h' | h' | h'
        · rw [if_neg (by omega : ¬(i ≤ k ∧ k < j)),
            if_neg (by omega : ¬(i ≤ k - 1 ∧ k - 1 < j)),
            if_neg (by omega : ¬i = k), if_neg (by omega : ¬j = k)]
        · rw [if_neg (by omega : ¬(i ≤ k ∧ k < j)),
            if_pos (by omega : i ≤ k - 1 ∧ k - 1 < j),
            if_neg (by omega : ¬i = k), if_pos h', if_pos h, h']
        · rw [if_pos (by omega : i ≤ k ∧ k < j),
            if_pos (by omega : i ≤ k - 1 ∧ k - 1 < j),
            if_neg (by omega : ¬i = k), if_neg (by omega : ¬j = k), sub_self (G i j), sub_zero]
      · have hk1 : (k ≤ k ∧ k < j) ↔ k < j := and_iff_right (le_refl k)
        rw [h, if_neg (by omega : ¬(k ≤ k - 1 ∧ k - 1 < j)), if_pos (rfl : k = k),
          if_neg (lt_irrefl k), ite_self, if_congr hk1 rfl rfl]
      · rw [if_neg (by omega : ¬(i ≤ k ∧ k < j)),
          if_neg (by omega : ¬(i ≤ k - 1 ∧ k - 1 < j)),
          if_neg (by omega : ¬i = k), if_neg (by omega : ¬i < k), ite_self]
    have P2 : ∀ l : ℤ, G k l = (if k < l then G k l else 0) - (if l < k then G l k else 0) := by
      intro l
      rcases lt_trichotomy l k with h | h | h
      · rw [if_neg (not_lt.2 h.le), if_pos h, zero_sub, hGa k l, neg_neg]
      · rw [h, if_neg (lt_irrefl k), sub_zero]
        exact hGkk
      · rw [if_pos h, if_neg (not_lt.2 h.le), sub_zero]
    have e1 : ∑ i ∈ S, ∑ j ∈ S, (if i = k then (if k < j then G k j else 0) else 0) =
        ∑ j ∈ S, if k < j then G k j else 0 :=
      (Finset.sum_eq_single_of_mem k hkS
        (fun i _ hik => Finset.sum_eq_zero fun j _ => if_neg hik)).trans
        (Finset.sum_congr rfl fun j _ => if_pos rfl)
    have e2 : ∑ i ∈ S, ∑ j ∈ S, (if j = k then (if i < k then G i k else 0) else 0) =
        ∑ i ∈ S, if i < k then G i k else 0 :=
      Finset.sum_congr rfl fun i _ =>
        (Finset.sum_eq_single_of_mem k hkS (fun j _ hjk => if_neg hjk)).trans (if_pos rfl)
    have hstep : (∑ i ∈ S, ∑ j ∈ S, if i ≤ k ∧ k < j then G i j else 0) -
        (∑ i ∈ S, ∑ j ∈ S, if i ≤ k - 1 ∧ k - 1 < j then G i j else 0) =
        ∑ i ∈ S, ∑ j ∈ S, ((if i = k then (if k < j then G k j else 0) else 0) -
          (if j = k then (if i < k then G i k else 0) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => P1 i j
    have hstep2 : ∑ i ∈ S, ∑ j ∈ S, ((if i = k then (if k < j then G k j else 0) else 0) -
          (if j = k then (if i < k then G i k else 0) else 0)) =
        (∑ j ∈ S, if k < j then G k j else 0) - ∑ i ∈ S, if i < k then G i k else 0 := by
      rw [← e1, ← e2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_sub_distrib _ _
    rw [hbox G n hG k S hS1, hbox G n hG (k - 1) S hS2, hrow, hstep, hstep2,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => (P2 l).symm
  have keyII' : ∀ (X Y : BandedMatrix) (k : ℤ),
      (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k ∧ k < p.2 then
        X.val p.1 p.2 * Y.val p.2 p.1 - Y.val p.1 p.2 * X.val p.2 p.1 else 0) -
      (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k - 1 ∧ k - 1 < p.2 then
        X.val p.1 p.2 * Y.val p.2 p.1 - Y.val p.1 p.2 * X.val p.2 p.1 else 0) =
      (matrixBracket X Y).val k k := by
    intro X Y k
    have hXb : HasBand X.val := X.property
    obtain ⟨n, hn⟩ := hXb
    have hG : ∀ i j : ℤ, (n : ℤ) < |i - j| →
        X.val i j * Y.val j i - Y.val i j * X.val j i = 0 := by
      intro i j h
      have h' : (n : ℤ) < |j - i| := by
        rw [abs_sub_comm]
        exact h
      rw [hn i j h, hn j i h']
      ring
    have hanti : ∀ i j : ℤ, X.val j i * Y.val i j - Y.val j i * X.val i j =
        -(X.val i j * Y.val j i - Y.val i j * X.val j i) := fun i j => by ring
    exact keyII (fun a b => X.val a b * Y.val b a - Y.val a b * X.val b a) n hG hanti k
  -- the coefficient at zero is Kac's cocycle
  have keyIII : ∀ X Y : BandedMatrix,
      (∑ᶠ p : ℤ × ℤ, if p.1 ≤ 0 ∧ 0 < p.2 then
        X.val p.1 p.2 * Y.val p.2 p.1 - Y.val p.1 p.2 * X.val p.2 p.1 else 0) =
      kacCocycle X Y := by
    intro X Y
    have hXb : HasBand X.val := X.property
    obtain ⟨n, hn⟩ := hXb
    have hG : ∀ i j : ℤ, (n : ℤ) < |i - j| →
        X.val i j * Y.val j i - Y.val i j * X.val j i = 0 := by
      intro i j h
      have h' : (n : ℤ) < |j - i| := by
        rw [abs_sub_comm]
        exact h
      rw [hn i j h, hn j i h']
      ring
    obtain ⟨T, hT, hT'⟩ : ∃ T : Finset ℤ, Finset.Icc ((0 : ℤ) - n) (0 + n) ⊆ T ∧
        ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ n → i ∈ T :=
      ⟨Finset.Icc (-(n : ℤ)) n, Finset.Icc_subset_Icc (by omega) (by omega),
        fun i h1 h2 => Finset.mem_Icc.2 ⟨h1, h2⟩⟩
    have hA := hbox (fun i j => X.val i j * Y.val j i - Y.val i j * X.val j i) n hG 0 T hT
    have hKs : kacCocycle X Y =
        ∑ i ∈ T, ∑ j ∈ T, (cutoff i - cutoff j) * X.val i j * Y.val j i := by
      have hsupp : Function.support
          (fun p : ℤ × ℤ => (cutoff p.1 - cutoff p.2) * X.val p.1 p.2 * Y.val p.2 p.1) ⊆
          ((T ×ˢ T : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
        intro p hp
        have hp' : (cutoff p.1 - cutoff p.2) * X.val p.1 p.2 * Y.val p.2 p.1 ≠ 0 := hp
        have hXne : X.val p.1 p.2 ≠ 0 := fun h0 => hp' (by rw [h0, mul_zero, zero_mul])
        have hcne : cutoff p.1 - cutoff p.2 ≠ 0 :=
          fun h0 => hp' (by rw [h0, zero_mul, zero_mul])
        have hb := abs_le.1 (not_lt.1 fun hlt => hXne (hn p.1 p.2 hlt))
        have hc : (p.1 ≤ 0 ∧ 0 < p.2) ∨ (p.2 ≤ 0 ∧ 0 < p.1) := by
          by_contra hcon
          apply hcne
          unfold OMA.S_mo_445772.cutoff
          by_cases h1 : p.1 ≤ 0
          · rw [if_pos h1, if_pos (by omega : p.2 ≤ 0), sub_self]
          · rw [if_neg h1, if_neg (by omega : ¬p.2 ≤ 0), sub_self]
        exact Finset.mem_coe.2 (Finset.mem_product.2
          ⟨hT' p.1 (by omega) (by omega), hT' p.2 (by omega) (by omega)⟩)
      exact (finsum_eq_sum_of_support_subset _ hsupp).trans (Finset.sum_product _ _ _)
    obtain ⟨A2, hA2⟩ : ∃ A2 : ℤ → ℤ → ℂ, ∀ i j : ℤ,
        A2 i j = if i ≤ 0 ∧ 0 < j then Y.val i j * X.val j i else 0 := ⟨_, fun _ _ => rfl⟩
    have hK : ∀ i j : ℤ, (cutoff i - cutoff j) * X.val i j * Y.val j i =
        (if i ≤ 0 ∧ 0 < j then X.val i j * Y.val j i - Y.val i j * X.val j i else 0) +
          (A2 i j - A2 j i) := by
      intro i j
      rw [hA2 i j, hA2 j i]
      unfold OMA.S_mo_445772.cutoff
      by_cases hi : i ≤ 0
      · by_cases hj : j ≤ 0
        · simp only [if_pos hi, if_pos hj, if_neg (by omega : ¬(i ≤ 0 ∧ 0 < j)),
            if_neg (by omega : ¬(j ≤ 0 ∧ 0 < i))]
          ring
        · simp only [if_pos hi, if_neg hj, if_pos (by omega : i ≤ 0 ∧ 0 < j),
            if_neg (by omega : ¬(j ≤ 0 ∧ 0 < i))]
          ring
      · by_cases hj : j ≤ 0
        · simp only [if_neg hi, if_pos hj, if_neg (by omega : ¬(i ≤ 0 ∧ 0 < j)),
            if_pos (by omega : j ≤ 0 ∧ 0 < i)]
          ring
        · simp only [if_neg hi, if_neg hj, if_neg (by omega : ¬(i ≤ 0 ∧ 0 < j)),
            if_neg (by omega : ¬(j ≤ 0 ∧ 0 < i))]
          ring
    have h5 : ∑ i ∈ T, ∑ j ∈ T, (A2 i j - A2 j i) = 0 := by
      have h6 : ∀ i ∈ T, ∑ j ∈ T, (A2 i j - A2 j i) = ∑ j ∈ T, A2 i j - ∑ j ∈ T, A2 j i :=
        fun i _ => Finset.sum_sub_distrib _ _
      rw [Finset.sum_congr rfl h6, Finset.sum_sub_distrib, sub_eq_zero]
      exact Finset.sum_comm
    have h3 : ∑ i ∈ T, ∑ j ∈ T, (cutoff i - cutoff j) * X.val i j * Y.val j i =
        ∑ i ∈ T, ∑ j ∈ T, if i ≤ 0 ∧ 0 < j then
          X.val i j * Y.val j i - Y.val i j * X.val j i else 0 := by
      have h4 : ∑ i ∈ T, ∑ j ∈ T, (cutoff i - cutoff j) * X.val i j * Y.val j i =
          ∑ i ∈ T, ∑ j ∈ T, ((if i ≤ 0 ∧ 0 < j then
            X.val i j * Y.val j i - Y.val i j * X.val j i else 0) + (A2 i j - A2 j i)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hK i j
      rw [h4]
      simp only [Finset.sum_add_distrib]
      rw [h5, add_zero]
    exact hA.trans (h3.symm.trans hKs.symm)
  -- off-diagonal entries and the coroot coefficients in terms of the matrices
  have hxX : ∀ (x : CompletedKacMoody) (i j : ℤ), i ≠ j →
      x.1.val.val i j = (rootAndCartanMatrix x).val i j := fun x i j h => (if_neg h).symm
  have hcfin : ∀ (x y : CompletedKacMoody) (k : ℤ), (completedBracket x y).2 k =
      ∑ᶠ p : ℤ × ℤ, if p.1 ≤ k ∧ k < p.2 then
        (rootAndCartanMatrix x).val p.1 p.2 * (rootAndCartanMatrix y).val p.2 p.1 -
          (rootAndCartanMatrix y).val p.1 p.2 * (rootAndCartanMatrix x).val p.2 p.1 else 0 := by
    intro x y k
    show (∑ᶠ p : ℤ × ℤ, if p.1 ≤ k ∧ k < p.2 then
        x.1.val.val p.1 p.2 * y.1.val.val p.2 p.1 -
          y.1.val.val p.1 p.2 * x.1.val.val p.2 p.1 else 0) = _
    refine finsum_congr fun p => ?_
    by_cases hc : p.1 ≤ k ∧ k < p.2
    · have hne : p.1 ≠ p.2 := by omega
      rw [if_pos hc, if_pos hc, hxX x p.1 p.2 hne, hxX x p.2 p.1 hne.symm,
        hxX y p.1 p.2 hne, hxX y p.2 p.1 hne.symm]
    · rw [if_neg hc, if_neg hc]
  -- the linear map
  obtain ⟨f, hf⟩ : ∃ f : CompletedKacMoody →ₗ[ℂ] AInfinity,
      ∀ x, f x = (rootAndCartanMatrix x, x.2 0) := by
    refine ⟨IsLinearMap.mk' (fun x : CompletedKacMoody =>
      ((rootAndCartanMatrix x, x.2 0) : AInfinity)) (IsLinearMap.mk ?_ ?_), fun _ => rfl⟩
    · intro x y
      refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) rfl
      show (if i = j then (x + y).2 i - (x + y).2 (i - 1) else (x + y).1.val.val i j) =
        (if i = j then x.2 i - x.2 (i - 1) else x.1.val.val i j) +
          (if i = j then y.2 i - y.2 (i - 1) else y.1.val.val i j)
      split_ifs
      · show x.2 i + y.2 i - (x.2 (i - 1) + y.2 (i - 1)) = _
        ring
      · rfl
    · intro c x
      refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) rfl
      show (if i = j then (c • x).2 i - (c • x).2 (i - 1) else (c • x).1.val.val i j) =
        c * (if i = j then x.2 i - x.2 (i - 1) else x.1.val.val i j)
      split_ifs
      · show c * x.2 i - c * x.2 (i - 1) = _
        ring
      · rfl
  have hinj : Function.Injective f := by
    intro x' y' hxy
    have hx0 : f (x' - y') = 0 := by rw [LinearMap.map_sub f x' y', hxy, sub_self]
    refine sub_eq_zero.1 ?_
    obtain ⟨x, hx⟩ : ∃ x : CompletedKacMoody, x = x' - y' := ⟨_, rfl⟩
    rw [← hx] at hx0
    rw [← hx]
    have hx := hx0
    rw [hf] at hx
    have h1 : rootAndCartanMatrix x = 0 := congrArg Prod.fst hx
    have h2 : x.2 0 = 0 := congrArg Prod.snd hx
    have h3 : ∀ i j : ℤ, (if i = j then x.2 i - x.2 (i - 1) else x.1.val.val i j) = 0 :=
      fun i j => congrFun (congrFun (congrArg Subtype.val h1) i) j
    have h4 : ∀ k : ℤ, x.2 k = 0 := by
      intro k
      induction k with
      | zero => exact h2
      | succ m ih =>
        have h5 := h3 (m + 1) (m + 1)
        rw [if_pos (rfl : (m : ℤ) + 1 = m + 1), add_sub_cancel_right, ih, sub_zero] at h5
        exact h5
      | pred m ih =>
        have h5 := h3 (-m) (-m)
        rw [if_pos (rfl : -(m : ℤ) = -m), ih, zero_sub, neg_eq_zero] at h5
        exact h5
    have hd : ∀ i : ℤ, x.1.val.val i i = 0 := x.1.property
    refine Prod.ext (Subtype.ext (Subtype.ext (funext fun i => funext fun j => ?_))) (funext h4)
    by_cases hij : i = j
    · rw [hij]
      exact hd j
    · exact (if_neg hij).symm.trans (h3 i j)
  have hsurj : Function.Surjective f := by
    rintro ⟨M, z⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, ∀ k : ℤ, c k =
        z + ∑ i ∈ Finset.range k.toNat, M.val (i + 1) (i + 1) -
          ∑ i ∈ Finset.range (-k).toNat, M.val (-i) (-i) := ⟨_, fun _ => rfl⟩
    have hc0 : c 0 = z := by
      rw [hc 0]
      simp
    have hcd : ∀ k : ℤ, c k - c (k - 1) = M.val k k := by
      intro k
      rw [hc k, hc (k - 1)]
      rcases lt_or_ge 0 k with hk | hk
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
        have e1 : k.toNat = m + 1 := by omega
        have e2 : (-k).toNat = 0 := by omega
        have e3 : (k - 1).toNat = m := by omega
        have e4 : (-(k - 1)).toNat = 0 := by omega
        have e5 : (m : ℤ) + 1 = k := by omega
        rw [e1, e2, e3, e4, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, e5]
        ring
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -k)
        have e1 : k.toNat = 0 := by omega
        have e2 : (-k).toNat = m := by omega
        have e3 : (k - 1).toNat = 0 := by omega
        have e4 : (-(k - 1)).toNat = m + 1 := by omega
        have e5 : -(m : ℤ) = k := by omega
        rw [e1, e2, e3, e4, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, e5]
        ring
    refine ⟨(offDiagonalPart M, c), ?_⟩
    rw [hf]
    refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) hc0
    show (if i = j then c i - c (i - 1) else (offDiagonalPart M).val.val i j) = M.val i j
    by_cases hij : i = j
    · rw [if_pos hij, ← hij]
      exact hcd i
    · rw [if_neg hij]
      exact if_neg hij
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun x y => ?_⟩
  show f (completedBracket x y) = centralExtensionBracket (f x) (f y)
  rw [hf (completedBracket x y), hf x, hf y]
  refine Prod.ext (Subtype.ext (funext fun i => funext fun j => ?_)) ?_
  · show (if i = j then (completedBracket x y).2 i - (completedBracket x y).2 (i - 1)
        else (completedBracket x y).1.val.val i j) =
      (matrixBracket (rootAndCartanMatrix x) (rootAndCartanMatrix y)).val i j
    by_cases hij : i = j
    · rw [if_pos hij, ← hij, hcfin x y i, hcfin x y (i - 1)]
      exact keyII' (rootAndCartanMatrix x) (rootAndCartanMatrix y) i
    · rw [if_neg hij]
      exact if_neg hij
  · show (completedBracket x y).2 0 =
      kacCocycle (rootAndCartanMatrix x) (rootAndCartanMatrix y)
    rw [hcfin x y 0]
    exact keyIII (rootAndCartanMatrix x) (rootAndCartanMatrix y)
