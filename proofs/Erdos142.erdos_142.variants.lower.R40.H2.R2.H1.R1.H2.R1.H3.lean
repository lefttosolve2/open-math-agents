import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1.H3 := by
  classical
  intro m L G P hm _ bounded good
  choose! i j hij hj hit using good
  let a := fun s : ℕ × ℕ => (s.1 + i s * s.2) % m
  let z := fun s : ℕ × ℕ => a s + (j s - i s) * s.2
  -- Lift the second observation starting at the first residue.
  have second (s) (hs : s ∈ G) : z s % m = (s.1 + j s * s.2) % m := by
    unfold z a
    rw [Nat.mod_add_mod, add_assoc, ← add_mul, Nat.add_sub_of_le (hij s hs).le]
  have small (s) (hs : s ∈ G) : z s / m < L := by
    have slope := mem_range.mp (mem_product.mp (bounded hs)).2
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    calc
      z s < m + (j s - i s) * m := Nat.add_lt_add_of_lt_of_le (Nat.mod_lt _ hm)
        (Nat.mul_le_mul_left _ slope.le)
      _ = (j s - i s + 1) * m := by ring
      _ ≤ L * m := Nat.mul_le_mul_right _ (by have := hj s hs; omega)
  let code := fun s : ℕ × ℕ => (i s, j s, z s / m, a s, z s % m)
  have covers : Set.MapsTo code (G : Set (ℕ × ℕ))
      (↑(range L ×ˢ (range L ×ˢ (range L ×ˢ P))) : Set _) := by
    intro s hs
    refine mem_product.mpr ⟨mem_range.mpr ((hij s hs).trans (hj s hs)),
      mem_product.mpr ⟨mem_range.mpr (hj s hs),
      mem_product.mpr ⟨mem_range.mpr (small s hs), ?_⟩⟩⟩
    change (a s, z s % m) ∈ P
    rw [second s hs]
    exact hit s hs
  have inj : Set.InjOn code (G : Set (ℕ × ℕ)) := by
    intro s hs t ht same
    simp only [code, Prod.mk.injEq] at same
    obtain ⟨hi, hj', hd, ha, hr⟩ := same
    have lift : z s = z t := by
      have h := Nat.mod_add_div (z s) m
      rw [hr, hd, Nat.mod_add_div] at h
      exact h.symm
    unfold z at lift
    rw [ha, hj', hi] at lift
    have slope : s.2 = t.2 :=
      Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (hij t ht)) (Nat.add_left_cancel lift)
    unfold a at ha
    rw [hi, slope] at ha
    have intercept : Nat.ModEq m s.1 t.1 := Nat.ModEq.add_right_cancel' (i t * t.2) ha
    exact Prod.ext (intercept.eq_of_lt_of_lt
      (mem_range.mp (mem_product.mp (bounded hs)).1)
      (mem_range.mp (mem_product.mp (bounded ht)).1)) slope
  have bound := card_le_card_of_injOn code covers inj
  simpa only [card_product, card_range, pow_succ, pow_zero, one_mul, mul_assoc] using bound
