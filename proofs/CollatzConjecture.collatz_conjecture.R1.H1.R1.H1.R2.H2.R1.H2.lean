import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R1

-- Credit: @HrBDev

open CollatzConjecture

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

private lemma trajectory (n t : ℕ) :
    let x := fun i => collatzStep^[i] n
    let E := (Finset.range t).filter fun i => x i % 2 = 0
    let O := (Finset.range t).filter fun i => x i % 2 = 1
    (2 : ℤ)^E.card * (∏ i ∈ O, (x i : ℤ)) * x t =
      (∏ i ∈ O, (3 * (x i : ℤ) + 1)) * (n : ℤ) := by
  intro x
  induction t with
  | zero => simp [x]
  | succ t ih =>
    dsimp only at ih ⊢
    have step : x (t+1) = collatzStep (x t) := Function.iterate_succ_apply' _ _ _
    have fresh (p : ℕ → Prop) [DecidablePred p] : t ∉ (Finset.range t).filter p := by simp
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases h : x t % 2 = 0
    · have he : (2 : ℤ) * x (t+1) = x t := by
        rw [step, collatzStep, if_pos (Nat.even_iff.mpr h)]
        omega
      rw [if_pos h, if_neg (show x t % 2 ≠ 1 by omega), Finset.card_insert_of_notMem (fresh _),
        pow_succ, ← ih]
      rw [mul_right_comm _ (2 : ℤ), mul_assoc _ (2 : ℤ), he]
    · have ho : (x (t+1) : ℤ) = 3 * (x t : ℤ) + 1 := by
        rw [step, collatzStep, if_neg (mt Nat.even_iff.mp h)]
        push_cast
        rfl
      rw [if_neg h, if_pos (show x t % 2 = 1 by omega), Finset.prod_insert (fresh _),
        Finset.prod_insert (fresh _), ho]
      linear_combination (3 * (x t : ℤ) + 1) * ih

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro n t inj low a ha hmin
  let x := fun i => collatzStep^[i] n
  let O := (Finset.range t).filter fun i => x i % 2 = 1
  let e := ((Finset.range t).filter fun i => x i % 2 = 0).card
  let v := fun i => (x i : ℤ)
  have one : ∀ i, 2*a+1 ≤ v i := fun i =>
    hmin.trans (Int.ofNat_le.mpr (low i))
  have vi : Set.InjOn v ↑O := by
    intro i _ j _ h
    exact inj (Int.ofNat_injective h)
  have odd : ∀ y ∈ O.image v, 2*a+1 ≤ y ∧ y % 2 = 1 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨one i, by dsimp only [v]; exact_mod_cast (Finset.mem_filter.mp hi).2⟩
  have bound := telescope _ a ha odd
  rw [Finset.card_image_of_injOn vi, Finset.prod_image vi, Finset.prod_image vi,
    Finset.prod_mul_distrib, Finset.prod_const, mul_pow] at bound
  have pos : 0 < ∏ i ∈ O, v i := Finset.prod_pos fun i _ => by have := one i; omega
  have le : (2 : ℤ)^e * (∏ i ∈ O, v i) ≤ ∏ i ∈ O, (3*v i+1) := by
    apply (mul_le_mul_iff_left₀ (by omega : (0 : ℤ) < n)).mp
    exact (mul_le_mul_of_nonneg_left (show (n : ℤ) ≤ v t from Int.ofNat_le.mpr (low t))
      (show 0 ≤ (2 : ℤ)^e * (∏ i ∈ O, v i) by positivity)).trans_eq (trajectory n t)
  apply (mul_le_mul_iff_left₀ (pow_pos pos 6)).mp
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 6) ha.le
  rw [mul_pow] at h
  rw [← mul_assoc] at bound h
  exact h.trans bound
