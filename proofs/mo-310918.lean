import OMAStatements.S_mo_310918
import Mathlib

namespace OMA.S_mo_310918.Aux
open OMA.S_mo_310918

lemma exists_row_bound (p : Condition) : ∃ R : ℕ, ∀ t ∈ p.val, t.1 < R := by
  refine ⟨p.val.sup (fun t => t.1) + 1, fun t ht => ?_⟩
  have := Finset.le_sup (f := fun t : Assignment => t.1) ht
  omega

lemma ext_cond (p : Condition) (r c : ℕ) (b : Bool) (hr : ∀ t ∈ p.val, t.1 < r) :
    ∃ q : Condition, q.val = insert (r, c, b) p.val := by
  classical
  obtain ⟨s, x0, hx0⟩ := p
  refine ⟨⟨insert (r, c, b) s, ?_⟩, rfl⟩
  refine ⟨fun r' c' => if r' = r ∧ c' = c then b else x0 r' c', ?_⟩
  intro t ht
  rcases Finset.mem_insert.1 ht with rfl | ht
  · simp
  · have hne : t.1 ≠ r := (hr t ht).ne
    have := hx0 t ht
    simp only [hne, false_and, if_false]
    exact this

lemma dense_fresh (b : Bool) (N : ℕ) : DenseTest (fresh b N) := by
  intro p
  obtain ⟨R, hR⟩ := exists_row_bound p
  obtain ⟨q, hq⟩ := ext_cond p (R + N + 1) 0 b (fun t ht => by have := hR t ht; omega)
  refine ⟨q, ⟨R + N + 1, by omega, by rw [hq]; exact Finset.mem_insert_self _ _⟩, ?_⟩
  rw [hq]; exact Finset.subset_insert _ _

lemma dense_differs (σ : Equiv.Perm ℕ) : DenseTest (differs σ) := by
  intro p
  obtain ⟨R, hR⟩ := exists_row_bound p
  obtain ⟨q, hq⟩ := ext_cond p R 0 (!altBit (σ.symm R)) hR
  refine ⟨q, ⟨σ.symm R, ?_⟩, ?_⟩
  · rw [hq]; simp
  · rw [hq]; exact Finset.subset_insert _ _

lemma altBit_odd (m : ℕ) : altBit (2 * m + 1) = true := by
  unfold altBit; simp

lemma altBit_even (m : ℕ) : altBit (2 * m) = false := by
  unfold altBit; simp

end OMA.S_mo_310918.Aux

open OMA.S_mo_310918 OMA.S_mo_310918.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_310918.main := by
  classical
  refine ⟨dense_fresh, dense_differs, ?_⟩
  intro M P hid hfresh hdiff x hgen
  -- infinitely many rows with each first bit
  have hinf : ∀ b : Bool, {i | x i 0 = b}.Infinite := by
    intro b
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨p, ⟨j, hj, hjp⟩, hc⟩ := hgen _ (hfresh b N) (dense_fresh b N)
    exact ⟨j, hc _ hjp, hj⟩
  let π0 : ℕ → ℕ := fun j => Nat.nth (fun i => x i 0 = altBit j) (j / 2)
  have hmem : ∀ j, x (π0 j) 0 = altBit j := by
    intro j
    exact Nat.nth_mem_of_infinite (hinf (altBit j)) (j / 2)
  have hinj : Function.Injective π0 := by
    intro j j' h
    by_cases hb : altBit j = altBit j'
    · have hh : Nat.nth (fun i => x i 0 = altBit j) (j / 2) =
          Nat.nth (fun i => x i 0 = altBit j) (j' / 2) := by
        simp only [π0] at h
        rw [← hb] at h
        exact h
      have := Nat.nth_injective (hinf (altBit j)) hh
      unfold altBit at hb
      simp at hb
      omega
    · exfalso
      apply hb
      rw [← hmem j, ← hmem j', h]
  have hsurj : Function.Surjective π0 := by
    intro i
    cases hxi : x i 0 with
    | true =>
      refine ⟨2 * Nat.count (fun k => x k 0 = true) i + 1, ?_⟩
      have h1 : (2 * Nat.count (fun k => x k 0 = true) i + 1) / 2 =
          Nat.count (fun k => x k 0 = true) i := by omega
      simp only [π0, altBit_odd, h1]
      exact Nat.nth_count (p := fun k => x k 0 = true) hxi
    | false =>
      refine ⟨2 * Nat.count (fun k => x k 0 = false) i, ?_⟩
      have h1 : (2 * Nat.count (fun k => x k 0 = false) i) / 2 =
          Nat.count (fun k => x k 0 = false) i := by omega
      simp only [π0, altBit_even, h1]
      exact Nat.nth_count (p := fun k => x k 0 = false) hxi
  let π : Equiv.Perm ℕ := Equiv.ofBijective π0 ⟨hinj, hsurj⟩
  refine ⟨π, fun j => rfl, hmem, ?_, ?_⟩
  · intro hπ
    obtain ⟨p, ⟨j, hj⟩, hc⟩ := hgen _ (hdiff π hπ) (dense_differs π)
    have h1 := hc _ hj
    have h2 : x (π j) 0 = altBit j := hmem j
    simp only [] at h1
    rw [h2] at h1
    cases hb : altBit j <;> rw [hb] at h1 <;> simp at h1
  · intro hg
    obtain ⟨p, ⟨j, hj⟩, hc⟩ := hg _ (hdiff _ hid) (dense_differs _)
    have h1 := hc _ hj
    have h2 : x (π j) 0 = altBit j := hmem j
    simp only [Equiv.refl_apply] at h1
    rw [h2] at h1
    cases hb : altBit j <;> rw [hb] at h1 <;> simp at h1
