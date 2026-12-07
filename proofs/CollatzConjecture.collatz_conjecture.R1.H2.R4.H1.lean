import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R4

/-! A positive periodic Collatz orbit has an odd predecessor of its maximum. -/

namespace CollatzPeak

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R1 (iterate_pos)

theorem peak_or_trivial {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hr : collatzStep^[k] n = n) :
    (n = 1 ∨ n = 2 ∨ n = 4) ∨
      ∃ (S : ℕ → Prop) (u : ℕ),
        1 < u ∧ Odd u ∧ S u ∧ S (3 * u + 1) ∧
          (∀ x, S x → 0 < x ∧ x ≤ 3 * u + 1) ∧
          (∀ x, S x → ∃ y, S y ∧ collatzStep y = x) ∧
          (∀ x, S x → S (collatzStep x)) ∧
          ∃ j, 0 < j ∧ collatzStep^[j] u = u := by
  classical
  by_cases htrivial : n = 1 ∨ n = 2 ∨ n = 4
  · exact Or.inl htrivial
  right
  let orbit := (Finset.range k).image (fun i => collatzStep^[i] n)
  have mem_orbit (x : ℕ) : x ∈ orbit ↔ ∃ i, i < k ∧ collatzStep^[i] n = x := by
    simp [orbit]
  have hn_mem : n ∈ orbit := (mem_orbit n).mpr ⟨0, hk, by simp⟩
  have positive (x : ℕ) (hx : x ∈ orbit) : 0 < x := by
    obtain ⟨i, _, rfl⟩ := (mem_orbit x).mp hx
    exact iterate_pos hn i
  have predecessor (x : ℕ) (hx : x ∈ orbit) :
      ∃ y, y ∈ orbit ∧ collatzStep y = x := by
    obtain ⟨i, hi, rfl⟩ := (mem_orbit x).mp hx
    cases i with
    | zero =>
        refine ⟨collatzStep^[k - 1] n, (mem_orbit _).mpr ⟨k - 1, by omega, rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply' collatzStep (k - 1) n,
          show (k - 1).succ = k by omega, hr, Function.iterate_zero_apply]
    | succ i =>
        exact ⟨collatzStep^[i] n, (mem_orbit _).mpr ⟨i, by omega, rfl⟩,
          (Function.iterate_succ_apply' collatzStep i n).symm⟩
  have successor (x : ℕ) (hx : x ∈ orbit) : collatzStep x ∈ orbit := by
    obtain ⟨i, hi, rfl⟩ := (mem_orbit x).mp hx
    rw [← Function.iterate_succ_apply' collatzStep i n]
    by_cases h : i.succ < k
    · exact (mem_orbit _).mpr ⟨i.succ, h, rfl⟩
    · rwa [show i.succ = k by omega, hr]
  let peak := orbit.max' ⟨n, hn_mem⟩
  have hpeak : peak ∈ orbit := Finset.max'_mem _ _
  have bounded (x : ℕ) (hx : x ∈ orbit) : x ≤ peak := Finset.le_max' _ _ hx
  obtain ⟨u, hu, hstep⟩ := predecessor peak hpeak
  have hu_pos := positive u hu
  have hu_le := bounded u hu
  have hu_odd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro heven
    simp only [collatzStep, if_pos heven] at hstep
    omega
  have hpeak_eq : peak = 3 * u + 1 := by
    simpa only [collatzStep, if_neg (Nat.not_even_iff_odd.mpr hu_odd)] using hstep.symm
  obtain ⟨i, hi, hui⟩ := (mem_orbit u).mp hu
  have hu_gt : 1 < u := by
    by_contra h
    have hu_one : u = 1 := by omega
    have trivial_step (x : ℕ) (hx : x = 1 ∨ x = 2 ∨ x = 4) :
        collatzStep x = 1 ∨ collatzStep x = 2 ∨ collatzStep x = 4 := by
      rcases hx with rfl | rfl | rfl <;> decide
    have trivial_iterates (m : ℕ) :
        collatzStep^[m] 1 = 1 ∨ collatzStep^[m] 1 = 2 ∨ collatzStep^[m] 1 = 4 := by
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih => rw [Function.iterate_succ_apply']; exact trivial_step _ ih
    have hreturn : collatzStep^[k - i] 1 = n := by
      rw [← hu_one, ← hui, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hr]
    exact htrivial (hreturn ▸ trivial_iterates (k - i))
  have hu_period : collatzStep^[k] u = u := by
    rw [← hui, ← Function.iterate_add_apply, Nat.add_comm k i, Function.iterate_add_apply, hr]
  refine ⟨fun x => x ∈ orbit, u, hu_gt, hu_odd, hu, ?_, ?_, predecessor, successor,
    k, hk, hu_period⟩
  · rwa [← hpeak_eq]
  · intro x hx
    exact ⟨positive x hx, hpeak_eq ▸ bounded x hx⟩

end CollatzPeak

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4.H1 := fun _ _ hn hk hr => CollatzPeak.peak_or_trivial hn hk hr
