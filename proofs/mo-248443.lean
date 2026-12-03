import OMAStatements.S_mo_248443

open Equiv Equiv.Perm

namespace OMA.MO248443

open OMA.S_mo_248443

def step (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)

private theorem step_far {i j : ℕ} (h : i + 1 < j) :
    step i * step j = step j * step i := by
  ext x
  simp only [step, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem step_braid (i : ℕ) :
    step i * step (i + 1) * step i = step (i + 1) * step i * step (i + 1) := by
  ext x
  simp only [step, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

def shadow (n : ℕ) : Braid n →* Equiv.Perm ℕ :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => step i.val) (by
    rintro w (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [step_far hij, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [← hij, step_braid, mul_inv_cancel])

@[simp] theorem shadow_gen {n : ℕ} (i : Fin (n - 1)) :
    shadow n (gen i) = step i.val :=
  PresentedGroup.toGroup.of _

private theorem step_succ_le (i x : ℕ) : step i x ≤ x + 1 := by
  unfold step
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

private theorem shadow_letter {n : ℕ} (i : Fin (n - 1) × Bool) :
    shadow n (letter i) = step i.1.val := by
  obtain ⟨i, v⟩ := i
  cases v <;> simp [letter, step]

theorem displacement_le_length {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    shadow n (w.map letter).prod 0 ≤ w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, shadow_letter, Equiv.Perm.mul_apply,
      List.length_cons]
    exact (step_succ_le _ _).trans (Nat.succ_le_succ ih)

private def fixes (n x : ℕ) : Subgroup (Braid n) where
  carrier := {g | shadow n g x = x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change shadow n a x = x at ha
    change shadow n b x = x at hb
    simp [Equiv.Perm.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha
    change shadow n a x = x at ha
    change shadow n a⁻¹ x = x
    rw [map_inv]
    apply (shadow n a).injective
    simpa using ha.symm

theorem left_fixes {n r x : ℕ} (hx : r ≤ x) (a : leftTwists n r) :
    shadow n a.val x = x := by
  have h : leftTwists n r ≤ fixes n x := by
    unfold leftTwists
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    change shadow n (gen i) x = x
    rw [shadow_gen]
    apply Equiv.swap_apply_of_ne_of_ne <;> omega
  exact h a.property

theorem right_fixes {n : ℕ} (c : rightTwists n) :
    shadow n c.val 0 = 0 := by
  have h : rightTwists n ≤ fixes n 0 := by
    unfold rightTwists
    rw [Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    change shadow n (gen i) 0 = 0
    rw [shadow_gen]
    apply Equiv.swap_apply_of_ne_of_ne <;> omega
  exact h c.property

theorem sweep_destination {n j : ℕ} (hj : j < n) :
    shadow n (sweep n j) 0 = j := by
  induction j with
  | zero => simp [sweep]
  | succ j ih =>
    have hh : j < n - 1 := by omega
    rw [sweep, dif_pos hh, map_mul, Equiv.Perm.mul_apply, shadow_gen, ih (by omega : j < n)]
    exact Equiv.swap_apply_left _ _

end OMA.MO248443

open Equiv Equiv.Perm
open scoped BigOperators

namespace OMA.MO248443
open OMA.S_mo_248443

private theorem sweep_word {n j : ℕ} (hj : j < n) :
    ∃ w : List (Fin (n - 1) × Bool), (w.map letter).prod = sweep n j ∧ w.length = j := by
  induction j with
  | zero => exact ⟨[], by simp [sweep], rfl⟩
  | succ j ih =>
    have hh : j < n - 1 := by omega
    obtain ⟨w, hw, hl⟩ := ih (by omega)
    refine ⟨(⟨j, hh⟩, true) :: w, ?_, by simp [hl]⟩
    simp [sweep, hh, letter, hw]

private theorem sweep_left {n r j : ℕ} (hr : r < n) (hj : j < r) :
    sweep n j ∈ leftTwists n r := by
  induction j with
  | zero => simpa [sweep] using (leftTwists n r).one_mem
  | succ j ih =>
    have hh : j < n - 1 := by omega
    rw [sweep, dif_pos hh]
    apply (leftTwists n r).mul_mem ?_ (ih (by omega))
    exact Subgroup.subset_closure ⟨⟨j, hh⟩, by omega, rfl⟩

theorem least_length {n r j : ℕ} (hr : r < n) (hj : j < n)
    (a : leftTwists n r) (c : rightTwists n) :
    IsLeast (shortestLengths n r (a.val * sweep n j * c.val)) (if j < r then 0 else j) := by
  by_cases h : j < r
  · rw [if_pos h]
    refine ⟨?_, fun _ _ => Nat.zero_le _⟩
    let t : leftTwists n r := ⟨sweep n j, sweep_left hr h⟩
    refine ⟨(a * t)⁻¹, c⁻¹, [], ?_, rfl⟩
    change 1 = ((a.val * sweep n j)⁻¹ * (a.val * sweep n j * c.val)) * c.val⁻¹
    simp [mul_assoc]
  · rw [if_neg h]
    obtain ⟨w, hw, hl⟩ := sweep_word hj
    refine ⟨⟨a⁻¹, c⁻¹, w, ?_, hl⟩, ?_⟩
    · change (w.map letter).prod =
        a.val⁻¹ * (a.val * sweep n j * c.val) * c.val⁻¹
      simp [hw, mul_assoc]
    · rintro l ⟨a', c', w', hw', rfl⟩
      have hd := displacement_le_length w'
      rw [hw'] at hd
      simpa only [map_mul, Equiv.Perm.mul_apply, right_fixes c', right_fixes c,
        sweep_destination hj, left_fixes (Nat.le_of_not_lt h) a,
        left_fixes (Nat.le_of_not_lt h) a'] using hd

private theorem sum_tail (n r : ℕ) (hr : r ≤ n) :
    (∑ j ∈ Finset.range n, if j < r then 0 else (j : ℚ)) =
      ((n : ℚ) - r) * ((n : ℚ) + r - 1) / 2 := by
  induction n with
  | zero =>
    have hr' : r = 0 := by omega
    simp [hr']
  | succ n ih =>
    by_cases he : r = n + 1
    · subst r
      rw [show (∑ j ∈ Finset.range (n + 1), if j < n + 1 then (0 : ℚ) else (j : ℚ)) =
          ∑ _j ∈ Finset.range (n + 1), (0 : ℚ) from Finset.sum_congr rfl (fun j hj =>
            if_pos (Finset.mem_range.mp hj))]
      simp
    · rw [Finset.sum_range_succ, if_neg (by omega : ¬n < r), ih (by omega), Nat.cast_succ]
      ring

theorem result (n r : ℕ) (hr : r < n) (b : Fin n → Braid n)
    (hb : ∀ j, ∃ a : leftTwists n r, ∃ c : rightTwists n,
      b j = a.val * sweep n j.val * c.val) :
    (∀ j, IsLeast (shortestLengths n r (b j)) (if j.val < r then 0 else j.val)) ∧
    (∑ j : Fin n, ((sInf (shortestLengths n r (b j)) : ℕ) : ℚ)) / (n : ℚ) =
      ((n : ℚ) - r) * ((n : ℚ) + r - 1) / (2 * (n : ℚ)) := by
  have hleast (j : Fin n) : IsLeast (shortestLengths n r (b j)) (if j.val < r then 0 else j.val) := by
    obtain ⟨a, c, h⟩ := hb j
    rw [h]
    exact least_length hr j.isLt a c
  refine ⟨hleast, ?_⟩
  simp_rw [fun j => (hleast j).csInf_eq, Nat.cast_ite, Nat.cast_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < r then (0 : ℚ) else (j : ℚ)),
    sum_tail n r hr.le, div_div]

end OMA.MO248443

theorem OMA.solution : type_of% @OMA.S_mo_248443.main := by
  intro n r _ hr b hb
  exact OMA.MO248443.result n r hr b hb
