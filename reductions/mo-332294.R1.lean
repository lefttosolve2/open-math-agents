import OMAStatements.S_mo_332294
import Mathlib

-- Reduction mo-332294.R1 of Tiling rectangles using all squares of sides 1, 2, 3, ..., n
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_332294_R1

open OMA.S_mo_332294

/-- Evaluate a rectangle's signed corners against a function on lattice vertices. -/
private def cornerSum (f : ℕ × ℕ → ℤ) (x y w h : ℕ) : ℤ :=
  f (x, y) + f (x + w, y + h) - f (x + w, y) - f (x, y + h)

/-- The formal sum of the tiles' corners equals that of the outer rectangle.
Testing all functions is equivalent to comparing the two coefficients at every corner. -/
private def SignedCorners (S : Finset ℕ) : Prop :=
  ∃ (a b : ℕ) (x y : ℕ → ℕ), 0 < a ∧ 0 < b ∧
    ∀ f : ℕ × ℕ → ℤ, ∑ i ∈ S, cornerSum f (x i) (y i) i i = cornerSum f 0 0 a b

private def atMost (u i : ℕ) : ℤ := if i ≤ u then 1 else 0

private def cell (u v x y w h : ℕ) : ℤ :=
  if x ≤ u ∧ u < x + w ∧ y ≤ v ∧ v < y + h then 1 else 0

private theorem prefix_diff (u x w : ℕ) :
    atMost u x - atMost u (x + w) = if x ≤ u ∧ u < x + w then 1 else 0 := by
  unfold atMost
  split_ifs <;> omega

private theorem corner_prefix (u v x y w h : ℕ) :
    cornerSum (fun p => atMost u p.1 * atMost v p.2) x y w h = cell u v x y w h := by
  unfold cornerSum
  change atMost u x * atMost v y + atMost u (x + w) * atMost v (y + h) -
    atMost u (x + w) * atMost v y - atMost u x * atMost v (y + h) = _
  calc
    _ = (atMost u x - atMost u (x + w)) * (atMost v y - atMost v (y + h)) := by ring
    _ = _ := by rw [prefix_diff, prefix_diff]; unfold cell; split_ifs <;> simp_all

private theorem corner_area (x y w h : ℕ) :
    cornerSum (fun p => (p.1 : ℤ) * (p.2 : ℤ)) x y w h = (w : ℤ) * (h : ℤ) := by
  simp only [cornerSum, Int.natCast_add]
  ring

private theorem tiles_of_corners {S : Finset ℕ} (pos : ∀ i ∈ S, 0 < i)
    (balance : SignedCorners S) : Tiles S := by
  obtain ⟨a, b, x, y, ha, hb, bal⟩ := balance
  have cover (u v : ℕ) : ∑ i ∈ S, cell u v (x i) (y i) i i = cell u v 0 0 a b := by
    simpa only [corner_prefix] using bal (fun p => atMost u p.1 * atMost v p.2)
  have counts_nonneg (u v i : ℕ) : 0 ≤ cell u v (x i) (y i) i i := by
    unfold cell
    split_ifs <;> omega
  have in_frame {i u v : ℕ} (hi : i ∈ S)
      (hx : x i ≤ u ∧ u < x i + i) (hy : y i ≤ v ∧ v < y i + i) : u < a ∧ v < b := by
    have hle := Finset.single_le_sum (f := fun j => cell u v (x j) (y j) j j)
      (fun j _ => counts_nonneg u v j) hi
    rw [cover, show cell u v (x i) (y i) i i = 1 by simp [cell, hx.1, hx.2, hy.1, hy.2]] at hle
    by_contra hn
    simp [cell, hn] at hle
  refine ⟨(a : ℝ), (b : ℝ), fun i => (x i : ℝ), fun i => (y i : ℝ),
    by exact_mod_cast ha, by exact_mod_cast hb, ?_, ?_, ?_⟩
  · intro i hi
    have hp := pos i hi
    have h := in_frame (u := x i + i - 1) (v := y i + i - 1) hi
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    have hx : x i + i ≤ a := by omega
    have hy : y i + i ≤ b := by omega
    change (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) + i ≤ (a : ℝ) ∧
      (0 : ℝ) ≤ (y i : ℝ) ∧ (y i : ℝ) + i ≤ (b : ℝ)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hx, Nat.cast_nonneg _, by exact_mod_cast hy⟩
  · intro i hi j hj hij
    have hnat : x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i := by
      by_contra! hover
      let u := max (x i) (x j)
      let v := max (y i) (y j)
      have hip := pos i hi
      have hjp := pos j hj
      have hci : cell u v (x i) (y i) i i = 1 := by
        simp only [cell, u, v, le_max_left, true_and, max_lt_iff, ite_eq_left_iff, zero_ne_one,
          imp_false, not_not]
        omega
      have hcj : cell u v (x j) (y j) j j = 1 := by
        simp only [cell, u, v, le_max_right, true_and, max_lt_iff, ite_eq_left_iff, zero_ne_one,
          imp_false, not_not]
        omega
      have hpair : ({i, j} : Finset ℕ) ⊆ S := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hi, hj⟩
      have hdouble := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => cell u v (x k) (y k) k k)
        hpair (fun k _ _ => counts_nonneg u v k)
      rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton, hci, hcj, cover] at hdouble
      unfold cell at hdouble
      split_ifs at hdouble <;> omega
    change (x i : ℝ) + i ≤ (x j : ℝ) ∨ (x j : ℝ) + j ≤ (x i : ℝ) ∨
      (y i : ℝ) + i ≤ (y j : ℝ) ∨ (y j : ℝ) + j ≤ (y i : ℝ)
    exact_mod_cast hnat
  · have area : (∑ i ∈ S, (i : ℤ) ^ 2) = (a : ℤ) * (b : ℤ) := by
      simpa only [corner_area, pow_two] using bal (fun p => (p.1 : ℤ) * (p.2 : ℤ))
    exact_mod_cast area

private def seed : Finset ℕ := {1, 4, 7, 8, 9, 10, 14, 15, 18}

private def scaledSeed (k : ℕ) : Finset ℕ := seed.image (k * ·)

private theorem corners_scaled {k : ℕ} (hk : 0 < k) (h : SignedCorners seed) :
    SignedCorners (scaledSeed k) := by
  obtain ⟨a, b, x, y, ha, hb, bal⟩ := h
  refine ⟨k * a, k * b, fun i => k * x (i / k), fun i => k * y (i / k),
    Nat.mul_pos hk ha, Nat.mul_pos hk hb, fun f => ?_⟩
  unfold scaledSeed
  rw [Finset.sum_image (fun _ _ _ _ hab => Nat.eq_of_mul_eq_mul_left hk hab)]
  simpa only [cornerSum, Nat.mul_div_cancel_left _ hk, Nat.mul_add, Nat.mul_zero] using
    bal (fun p => f (k * p.1, k * p.2))

private theorem scaled_bounds {k t : ℕ} (hk : 0 < k) (ht : t ∈ scaledSeed k) :
    1 ≤ t ∧ t ≤ 18 * k := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  have hb : 1 ≤ s ∧ s ≤ 18 := by
    simp [seed] at hs
    omega
  exact ⟨Nat.mul_pos hk hb.1, by simpa [Nat.mul_comm] using Nat.mul_le_mul_left k hb.2⟩

/-- A finite corner certificate for the nine-square 32 by 33 rectangle.
In increasing order of side, its lower-left corners are `(22,24)`, `(18,14)`,
`(15,18)`, `(15,25)`, `(23,24)`, `(22,14)`, `(18,0)`, `(0,18)`, `(0,0)`. -/
def H1 : Prop := SignedCorners seed

/-- A corner certificate for the complement of a scaled nine-square inventory.
The two sizes above its maximum guarantee that the complementary rectangle is nontrivial. -/
def H2 : Prop :=
  ∃ k n : ℕ, 0 < k ∧ 18 * k + 2 ≤ n ∧ SignedCorners (Finset.Icc 1 n \ scaledSeed k)

theorem main : H1 → H2 → type_of% @OMA.S_mo_332294.main := by
  intro hseed hrest
  obtain ⟨k, n, hk, hn, hcorners⟩ := hrest
  let A := Finset.Icc 1 n
  let Q := scaledSeed k
  let R := A \ Q
  have hQA : Q ⊆ A := by
    intro t ht
    have h := scaled_bounds hk ht
    exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
  have hR (t : ℕ) (hl : 18 * k < t) (ht : t ≤ n) : t ∈ R := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ht⟩,
      fun hm => (not_lt_of_ge (scaled_bounds hk hm).2) hl⟩
  have hRcard : 2 ≤ R.card := by
    have hsub : ({n - 1, n} : Finset ℕ) ⊆ R := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hR _ (by omega) (by omega), hR _ (by omega) le_rfl⟩
    have hne : n - 1 ≠ n := by omega
    simpa [hne] using Finset.card_le_card hsub
  have hQcard : 2 ≤ Q.card := by
    change 2 ≤ (seed.image (k * ·)).card
    rw [Finset.card_image_of_injective _ (fun _ _ hab => Nat.eq_of_mul_eq_mul_left hk hab)]
    decide
  have hd : Disjoint Q R := by
    exact Finset.disjoint_left.mpr fun t ht hr => (Finset.mem_sdiff.mp hr).2 ht
  have hne : Q ≠ R := by
    intro he
    have ht := hR n (by omega) le_rfl
    exact Finset.disjoint_left.mp hd (he ▸ ht) ht
  have hQt : Tiles Q := tiles_of_corners (fun i hi => (scaled_bounds hk hi).1) (corners_scaled hk hseed)
  have hRt : Tiles R := tiles_of_corners (fun i hi => (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1) hcorners
  refine ⟨n, by omega, {Q, R}, by simp [hne], ?_, ?_, ?_⟩
  · intro C hc E he hCE
    change C ∈ ({Q, R} : Finset (Finset ℕ)) at hc
    change E ∈ ({Q, R} : Finset (Finset ℕ)) at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc he
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl
    · exact (hCE rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hCE rfl).elim
  · change ({Q, R} : Finset (Finset ℕ)).sup id = A
    rw [Finset.sup_insert, Finset.sup_singleton]
    exact Finset.union_sdiff_of_subset hQA
  · intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · exact ⟨hQcard, hQt⟩
    · exact ⟨hRcard, hRt⟩

end OMA.R_mo_332294_R1
