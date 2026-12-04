import OMAReductions.R_MagicSquares_exists_semi_magic_square_cubes_R1

-- Proof of MagicSquares.exists_semi_magic_square_cubes.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `MagicSquares.exists_semi_magic_square_cubes.R1.H1`

Proves:
1. `(fun i j => (a i j) ^ 3).Injective2` from `a.Injective2` (strict monotonicity of `n ↦ n ^ 3`).
2. Sharp lower bound `675 ≤ t`: the 9 distinct positive entries `{a i j}` form a 9-element subset
   `S ⊆ ℕ \ {0}`; summing cubes over `S` is at least `∑ k ∈ Icc 1 9, k ^ 3 = 2025 = 3 * 675`
   (by pairing elements of `S \ Icc 1 9` (`≥ 10`) against `Icc 1 9 \ S` (`≤ 9`)).
-/

namespace OMA.P_MagicSquares_exists_semi_magic_square_cubes_R1_H1

open Finset

lemma cube_inj : Function.Injective (fun n : ℕ => n ^ 3) := by
  intro x y h
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (Nat.pow_lt_pow_left hlt (by omega)))
  · rfl
  · exact absurd h.symm (ne_of_lt (Nat.pow_lt_pow_left hgt (by omega)))

lemma sum_cubes_ge_of_card_nine (S : Finset ℕ) (hcard : S.card = 9) (hpos : ∀ x ∈ S, 1 ≤ x) :
    2025 ≤ ∑ x ∈ S, x ^ 3 := by
  let I : Finset ℕ := Finset.Icc 1 9
  have hIcard : I.card = 9 := by decide
  have hIsum : ∑ x ∈ I, x ^ 3 = 2025 := by decide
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
  have hsplitS : ∑ x ∈ S, x ^ 3 = ∑ x ∈ S ∩ I, x ^ 3 + ∑ x ∈ S \ I, x ^ 3 := by
    rw [← Finset.sum_union hdisjS, hunionS]
  have hsplitI : ∑ x ∈ I, x ^ 3 = ∑ x ∈ S ∩ I, x ^ 3 + ∑ x ∈ I \ S, x ^ 3 := by
    rw [Finset.inter_comm S I, ← Finset.sum_union hdisjI, hunionI]
  have hcard_eq : (S \ I).card = (I \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S I
    have h2 := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm I S] at h2
    omega
  have hlow : ∑ x ∈ I \ S, x ^ 3 ≤ (I \ S).card * 9 ^ 3 := by
    calc ∑ x ∈ I \ S, x ^ 3
        ≤ ∑ _x ∈ I \ S, 9 ^ 3 := Finset.sum_le_sum fun x hx => by
          have hxI := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
          exact Nat.pow_le_pow_left hxI.2 3
      _ = (I \ S).card * 9 ^ 3 := by simp
  have hhigh : (S \ I).card * 10 ^ 3 ≤ ∑ x ∈ S \ I, x ^ 3 := by
    calc (S \ I).card * 10 ^ 3 = ∑ _x ∈ S \ I, 10 ^ 3 := by simp
      _ ≤ ∑ x ∈ S \ I, x ^ 3 := Finset.sum_le_sum fun x hx => by
          obtain ⟨hxS, hxnotI⟩ := Finset.mem_sdiff.mp hx
          have hx1 := hpos x hxS
          have hx10 : 10 ≤ x := by
            by_contra hlt
            apply hxnotI
            exact Finset.mem_Icc.mpr ⟨hx1, by omega⟩
          exact Nat.pow_le_pow_left hx10 3
  have hcmp : ∑ x ∈ I \ S, x ^ 3 ≤ ∑ x ∈ S \ I, x ^ 3 := by
    calc ∑ x ∈ I \ S, x ^ 3 ≤ (I \ S).card * 9 ^ 3 := hlow
      _ = (S \ I).card * 9 ^ 3 := by rw [hcard_eq]
      _ ≤ (S \ I).card * 10 ^ 3 := Nat.mul_le_mul_left _ (by norm_num)
      _ ≤ ∑ x ∈ S \ I, x ^ 3 := hhigh
  omega

lemma lower_bound_t (a : Fin 3 → Fin 3 → ℕ) (t : ℕ)
    (hinj : a.Injective2) (hpos : ∀ i j, 0 < a i j) (hrow : ∀ i, ∑ j, (a i j) ^ 3 = t) :
    675 ≤ t := by
  let f : Fin 3 × Fin 3 → ℕ := fun p => a p.1 p.2
  have hfinj : Function.Injective f := fun p q h => by
    have ⟨h1, h2⟩ := hinj h
    exact Prod.ext h1 h2
  let S : Finset ℕ := Finset.univ.image f
  have hScard : S.card = 9 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hSpos : ∀ x ∈ S, 1 ≤ x := by
    rintro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact hpos p.1 p.2
  have hSsum : ∑ x ∈ S, x ^ 3 = 3 * t := by
    rw [Finset.sum_image (fun p _ q _ h => hfinj h)]
    have hprod : (Finset.univ : Finset (Fin 3 × Fin 3)) = Finset.univ ×ˢ Finset.univ := rfl
    rw [hprod, Finset.sum_product]
    have hsum_rows : ∑ i : Fin 3, ∑ j : Fin 3, (a i j) ^ 3 = ∑ _i : Fin 3, t :=
      Finset.sum_congr rfl fun i _ => hrow i
    simpa [f] using hsum_rows
  have hge := sum_cubes_ge_of_card_nine S hScard hSpos
  omega

end OMA.P_MagicSquares_exists_semi_magic_square_cubes_R1_H1

theorem OMA.solution : OMA.R_MagicSquares_exists_semi_magic_square_cubes_R1.H1 :=
  ⟨fun _ hinj _ _ _ _ h => hinj (OMA.P_MagicSquares_exists_semi_magic_square_cubes_R1_H1.cube_inj h),
   OMA.P_MagicSquares_exists_semi_magic_square_cubes_R1_H1.lower_bound_t⟩
