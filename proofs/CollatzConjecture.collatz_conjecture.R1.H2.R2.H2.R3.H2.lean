import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3

-- Credit: @HrBDev

private lemma split_unique {x y : ℤ} {a b : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (he : 2 ^ a * x = 2 ^ b * y) : x = y := by
  have aux : ∀ (u v : ℤ) (i j : ℕ), u % 2 = 1 → 2 ^ i * u = 2 ^ j * v → j ≤ i := by
    intro u v i j hu h
    by_contra! hlt
    rw [← Nat.add_sub_of_le hlt.le, pow_add, mul_assoc] at h
    have heq := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ i ≠ 0) h
    have : (2 : ℤ) ∣ u := heq.symm ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (by omega : j - i ≠ 0)) _
    omega
  have hab := le_antisymm (aux y x b a hy he.symm) (aux x y a b hx he)
  subst b
  exact mul_left_cancel₀ (by positivity) he

private lemma telescope (S : Finset ℤ) (a : ℤ) (ha : 0 < a)
    (hs : ∀ x ∈ S, 2 * a + 1 ≤ x ∧ x % 2 = 1) :
    a * (∏ x ∈ S, (3 * x + 1)) ^ 6 ≤ (a + S.card) * (∏ x ∈ S, 3 * x) ^ 6 := by
  induction S using Finset.induction_on_min generalizing a with
  | empty => simp
  | insert x S hmin ih =>
    have hn : x ∉ S := fun h => lt_irrefl x (hmin x h)
    obtain ⟨hx, ho⟩ := hs x (by simp)
    have xp : 0 < x := by omega
    have tail := ih (a + 1) (by omega) (by
      intro y hy
      have := hs y (Finset.mem_insert_of_mem hy)
      have := hmin y hy
      omega)
    have local_bound : (x - 1) * (3*x + 1)^6 ≤ (x + 1) * (3*x)^6 := by
      rw [← sub_nonneg]
      ring_nf
      positivity
    have diff : 0 ≤ (3*x+1)^6 - (3*x)^6 := sub_nonneg.mpr
      (pow_le_pow_left₀ (by positivity) (by omega) _)
    have step : a * (3*x+1)^6 ≤ (a+1) * (3*x)^6 := by
      linarith only [local_bound, mul_nonneg (show 0 ≤ x - 1 - 2*a by omega) diff]
    rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn,
        Nat.cast_add, Nat.cast_one, mul_pow, mul_pow]
    linear_combination (∏ y ∈ S, (3*y+1))^6 * step + (3*x)^6 * tail

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R3.H2 := by
  intro S hS good pred
  choose! f hf b hb eq using pred
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    apply split_unique (a := b x) (b := b y) (good x hx).2 (good y hy).2
    rw [← eq x hx, ← eq y hy, he]
  have perm : S.image f = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hf) (Finset.card_image_of_injOn inj).ge
  let e := ∑ y ∈ S, b y
  have prod : (∏ x ∈ S, (3*x+1)) = 2 ^ e * ∏ x ∈ S, x := by
    calc
      _ = ∏ y ∈ S, (3 * f y + 1) := by
        simpa only [perm] using (Finset.prod_image (f := fun x => 3*x+1) inj)
      _ = ∏ y ∈ S, (2 ^ b y * y) := Finset.prod_congr rfl eq
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have pos : 0 < ∏ x ∈ S, x := Finset.prod_pos fun x hx => by
    have := good x hx
    omega
  refine ⟨e, prod, ?_, ?_⟩
  · apply (mul_lt_mul_iff_left₀ pos).mp
    rw [← prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_lt_prod_of_nonempty (fun x hx => by have := good x hx; omega)
      (fun x _ => by omega) hS
  · intro a ha lower
    have hu := telescope S a ha (fun y hy => ⟨lower y hy, (good y hy).2⟩)
    rw [prod, Finset.prod_mul_distrib, Finset.prod_const, mul_pow, mul_pow,
      ← mul_assoc, ← mul_assoc] at hu
    exact (mul_le_mul_iff_left₀ (pow_pos pos 6)).mp hu
