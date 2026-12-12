import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2

-- Credit: @HrBDev
-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R1.H1.R2.H2.R1

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R1
open CollatzConjecture

/-- Finite descent in the shortcut map. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1)/2
  ∀ n : ℕ, 1 < n → n < 1048576 → ∃ j, T^[j] n < n

/-- A distinct orbit above its start accumulates only a sixth-root correction. -/
def H2 : Prop :=
  ∀ n t : ℕ, Function.Injective (fun i => collatzStep^[i] n) →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    ∀ a : ℤ, 0 < a → 2*a + 1 ≤ (n : ℤ) →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    a * ((2 : ℤ)^e)^6 ≤ (a + o) * ((3 : ℤ)^o)^6

/-- Find a prefix where the excess in the even count beats the logarithmic
correction. This replaces a fixed linear gap above the critical slope. -/
def H3 : Prop :=
  ∀ n : ℕ, 1048576 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    Function.Injective (fun i => collatzStep^[i] n) →
    (∀ i : ℕ, 1 ≤ i → ¬ 3 ∣ collatzStep^[i] n) →
    ∃ (t : ℕ) (a : ℤ), 0 < a ∧ 2*a + 1 ≤ (n : ℤ) ∧
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 0)).card
    let o := ((Finset.range t).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    (a + o) * ((3 : ℤ)^o)^6 < a * ((2 : ℤ)^e)^6

private def boundedAt (n : ℕ) : Prop := ∃ B : ℕ, ∀ i, collatzStep^[i] n ≤ B

private lemma of_tail {n t : ℕ} (h : boundedAt (collatzStep^[t] n)) : boundedAt n := by
  obtain ⟨B, hb⟩ := h
  let f := fun i => collatzStep^[i] n
  refine ⟨max B ((Finset.range t).sup f), fun i => ?_⟩
  by_cases hi : i < t
  · exact le_max_of_le_right (Finset.le_sup (f := f) (Finset.mem_range.mpr hi))
  · have := hb (i-t)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
    exact le_max_of_le_left this

private lemma injective_orbit {n : ℕ} (bad : ¬ boundedAt n) :
    Function.Injective (fun i => collatzStep^[i] n) := by
  suffices sep : ∀ i j : ℕ, i < j → collatzStep^[i] n ≠ collatzStep^[j] n by
    intro i j h
    exact le_antisymm (le_of_not_gt (fun hlt => sep j i hlt h.symm))
      (le_of_not_gt (fun hlt => sep i j hlt h))
  intro i j hlt he
  have cyc : Function.IsPeriodicPt collatzStep (j-i) (collatzStep^[i] n) := by
    change collatzStep^[j-i] (collatzStep^[i] n) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, he]
  apply bad
  apply of_tail (t := i)
  let f := fun l => collatzStep^[l] (collatzStep^[i] n)
  refine ⟨(Finset.range (j-i)).sup f, fun k => ?_⟩
  rw [← cyc.iterate_mod_apply k]
  exact Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))

private lemma reach (n : ℕ) : ∀ j, ∃ i, (fun n : ℕ => if n % 2 = 0 then n / 2 else (3*n+1)/2)^[j] n = collatzStep^[i] n := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨i, hi⟩ := ih
      rw [Function.iterate_succ_apply', hi]
      generalize hx : collatzStep^[i] n = x
      by_cases ev : Even x
      · refine ⟨i+1, ?_⟩
        rw [Function.iterate_succ_apply', hx, collatzStep, if_pos ev, if_pos (Nat.even_iff.mp ev)]
      · have ev' : Even (3*x+1) := by rw [Nat.even_iff] at ev ⊢; omega
        refine ⟨i+1+1, ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx,
          show collatzStep x = 3*x+1 by rw [collatzStep, if_neg ev], collatzStep, if_pos ev',
          if_neg (mt Nat.even_iff.mpr ev)]

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2.H2 := by
  intro finite bound cross n hn hr low escape cop
  have inj := injective_orbit (n := n) (by
    rintro ⟨B, hB⟩
    obtain ⟨t, ht⟩ := escape B
    exact (hB t).not_gt ht)
  have big : 1048576 ≤ n := by
    by_contra! lt
    obtain ⟨j, hj⟩ := finite n (by omega) lt
    obtain ⟨i, hi⟩ := reach n j
    rw [hi] at hj
    exact (low i).not_gt hj
  obtain ⟨t, a, ha, hmin, h⟩ := cross n big hr low inj cop
  exact ((bound n t inj low a ha hmin).not_gt h).elim

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R1
