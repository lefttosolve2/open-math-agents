import OMAReductions.R_MagicSquares_exists_magic_square_squares_R3

-- Proof of MagicSquares.exists_magic_square_squares.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `MagicSquares.exists_magic_square_squares.R3.H1`

Proves for any 3×3 magic square of distinct positive squares `m i j = (a i j) ^ 2`:
1. `t = 3 * (a 1 1) ^ 2` by summing Row 1, Column 1, and both diagonals (`4 t = 3 t + 3 c²`).
2. All four central opposing pairs form 3-term arithmetic progressions of squares centered at `(a 1 1)²`.
3. `285 ≤ 3 * t` (from `∑_{k=1}^9 k² = 285`), hence `95 ≤ t` and `6 ≤ a 1 1` (since `5² = 25 < 32`).
-/

namespace OMA.P_MagicSquares_exists_magic_square_squares_R3_H1

open Finset

lemma sq_inj : Function.Injective (fun n : ℕ => n ^ 2) := by
  intro x y h
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)))
  · rfl
  · exact absurd h.symm (ne_of_lt (Nat.pow_lt_pow_left hgt (by omega)))

lemma sum_sq_ge_of_card_nine (S : Finset ℕ) (hcard : S.card = 9) (hpos : ∀ x ∈ S, 1 ≤ x) :
    285 ≤ ∑ x ∈ S, x ^ 2 := by
  let I : Finset ℕ := Finset.Icc 1 9
  have hIcard : I.card = 9 := by decide
  have hIsum : ∑ x ∈ I, x ^ 2 = 285 := by decide
  have hdisjS : Disjoint (S ∩ I) (S \ I) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hdisjI : Disjoint (I ∩ S) (I \ S) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunionS : (S ∩ I) ∪ (S \ I) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hunionI : (I ∩ S) ∪ (I \ S) = I := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hsplitS : ∑ x ∈ S, x ^ 2 = ∑ x ∈ S ∩ I, x ^ 2 + ∑ x ∈ S \ I, x ^ 2 := by
    rw [← Finset.sum_union hdisjS, hunionS]
  have hsplitI : ∑ x ∈ I, x ^ 2 = ∑ x ∈ S ∩ I, x ^ 2 + ∑ x ∈ I \ S, x ^ 2 := by
    rw [Finset.inter_comm S I, ← Finset.sum_union hdisjI, hunionI]
  have hcard_eq : (S \ I).card = (I \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S I
    have h2 := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm I S] at h2
    omega
  have hlow : ∑ x ∈ I \ S, x ^ 2 ≤ (I \ S).card * 9 ^ 2 := by
    calc ∑ x ∈ I \ S, x ^ 2
        ≤ ∑ _x ∈ I \ S, 9 ^ 2 := Finset.sum_le_sum fun x hx => by
          have hxI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
          exact Nat.pow_le_pow_left hxI.2 2
      _ = (I \ S).card * 9 ^ 2 := by simp
  have hhigh : (S \ I).card * 10 ^ 2 ≤ ∑ x ∈ S \ I, x ^ 2 := by
    calc (S \ I).card * 10 ^ 2 = ∑ _x ∈ S \ I, 10 ^ 2 := by simp
      _ ≤ ∑ x ∈ S \ I, x ^ 2 := Finset.sum_le_sum fun x hx => by
          obtain ⟨hxS, hxnotI⟩ := Finset.mem_sdiff.mp hx
          have hx1 := hpos x hxS
          have hx10 : 10 ≤ x := by
            by_contra hlt
            apply hxnotI
            exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
          exact Nat.pow_le_pow_left hx10 2
  have hcmp : ∑ x ∈ I \ S, x ^ 2 ≤ ∑ x ∈ S \ I, x ^ 2 := by
    calc ∑ x ∈ I \ S, x ^ 2 ≤ (I \ S).card * 9 ^ 2 := hlow
      _ = (S \ I).card * 9 ^ 2 := by rw [hcard_eq]
      _ ≤ (S \ I).card * 10 ^ 2 := Nat.mul_le_mul_left _ (by norm_num)
      _ ≤ ∑ x ∈ S \ I, x ^ 2 := hhigh
  omega

lemma center_and_bounds (a : Fin 3 → Fin 3 → ℕ) (t : ℕ)
    (hinj : a.Injective2) (hpos : ∀ i j, 0 < a i j)
    (hrow : ∀ i, ∑ j, (a i j) ^ 2 = t)
    (hcol : ∀ j, ∑ i, (a i j) ^ 2 = t)
    (hd1 : (a 0 0) ^ 2 + (a 1 1) ^ 2 + (a 2 2) ^ 2 = t)
    (hd2 : (a 0 2) ^ 2 + (a 1 1) ^ 2 + (a 2 0) ^ 2 = t) :
    t = 3 * (a 1 1) ^ 2 ∧
    (a 0 0) ^ 2 + (a 2 2) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    (a 0 2) ^ 2 + (a 2 0) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    (a 1 0) ^ 2 + (a 1 2) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    (a 0 1) ^ 2 + (a 2 1) ^ 2 = 2 * (a 1 1) ^ 2 ∧
    95 ≤ t ∧ 6 ≤ a 1 1 := by
  have hr0 : (a 0 0) ^ 2 + (a 0 1) ^ 2 + (a 0 2) ^ 2 = t := by
    simpa [Fin.sum_univ_three] using hrow 0
  have hr1 : (a 1 0) ^ 2 + (a 1 1) ^ 2 + (a 1 2) ^ 2 = t := by
    simpa [Fin.sum_univ_three] using hrow 1
  have hr2 : (a 2 0) ^ 2 + (a 2 1) ^ 2 + (a 2 2) ^ 2 = t := by
    simpa [Fin.sum_univ_three] using hrow 2
  have hc1 : (a 0 1) ^ 2 + (a 1 1) ^ 2 + (a 2 1) ^ 2 = t := by
    simpa [Fin.sum_univ_three] using hcol 1
  have ht_eq : t = 3 * (a 1 1) ^ 2 := by omega
  let f : Fin 3 × Fin 3 → ℕ := fun p => a p.1 p.2
  have hfinj : Function.Injective f := fun p q h => by
    have ⟨h1, h2⟩ := hinj h
    exact Prod.ext h1 h2
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = 9 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hSpos : ∀ x ∈ S, 1 ≤ x := by
    rintro x hx; obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx; exact hpos p.1 p.2
  have hSsum : ∑ x ∈ S, x ^ 2 = 3 * t := by
    rw [Finset.sum_image (fun p _ q _ h => hfinj h)]
    have hprod : (Finset.univ : Finset (Fin 3 × Fin 3)) = Finset.univ ×ˢ Finset.univ := rfl
    rw [hprod, Finset.sum_product]
    have hsum_rows : ∑ i : Fin 3, ∑ j : Fin 3, (a i j) ^ 2 = ∑ _i : Fin 3, t :=
      Finset.sum_congr rfl fun i _ => hrow i
    simpa [f] using hsum_rows
  have h285 : 285 ≤ 3 * t := hSsum ▸ sum_sq_ge_of_card_nine S hScard hSpos
  have h95 : 95 ≤ t := by omega
  have h6 : 6 ≤ a 1 1 := by
    set c := a 1 1
    by_contra hlt
    have hle5 : c ≤ 5 := by omega
    have hsq : c ^ 2 ≤ 25 := by
      have : c * c ≤ 5 * 5 := Nat.mul_le_mul hle5 hle5
      simpa [sq] using this
    omega
  exact ⟨ht_eq, by omega, by omega, by omega, by omega, h95, h6⟩

end OMA.P_MagicSquares_exists_magic_square_squares_R3_H1

theorem OMA.solution : OMA.R_MagicSquares_exists_magic_square_squares_R3.H1 :=
  ⟨fun _ hinj _ _ _ _ h => hinj (OMA.P_MagicSquares_exists_magic_square_squares_R3_H1.sq_inj h),
   OMA.P_MagicSquares_exists_magic_square_squares_R3_H1.center_and_bounds⟩
