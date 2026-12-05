import OMAStatements.S_mo_16110
import Mathlib

/-!
Part 1 is Poincare recurrence (a measure preserving map of a finite measure is conservative)
applied to the finitely many cells. Part 2: along the forward orbits, the plaque inclusion
propagates, so the orbits of x and y visit the same cells and the two return-time sets agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_16110.main := by
  intro α _ μ _ T k C cell P hT hC hcell hP hmap time regular
  refine ⟨?_, ?_⟩
  · have hrec : ∀ᵐ x ∂μ, ∀ i, x ∈ C i → ∃ᶠ n in Filter.atTop, T^[n] x ∈ C i :=
      MeasureTheory.ae_all_iff.2 fun i =>
        hT.conservative.ae_mem_imp_frequently_image_mem (hC i).nullMeasurableSet
    filter_upwards [hrec] with x hx
    show sInf _ < ⊤ ↔ _
    constructor
    · intro h
      by_contra hne
      refine h.ne (sInf_eq_top.2 ?_)
      rintro _ ⟨n, ⟨m, hm, -, hmx, -⟩, rfl⟩
      exact absurd ⟨m, hm, hmx⟩ hne
    · rintro ⟨m, hm, hmx⟩
      obtain ⟨n, hn, hnC⟩ := Filter.frequently_atTop.1 (hx (cell x) (hcell x)) (m + 1)
      exact lt_of_le_of_lt (sInf_le ⟨n, ⟨m, hm, by omega, hmx, hnC⟩, rfl⟩)
        (ENat.natCast_lt_top n)
  · intro x y hx hy hyP
    have h1 : ∀ n, T^[n] y ∈ P (T^[n] x) := by
      intro n
      induction n with
      | zero => exact hyP
      | succ n ih =>
        have hs : T^[n + 1] x = T (T^[n] x) := Function.iterate_succ_apply' T n x
        rw [Function.iterate_succ_apply' T n y, hs]
        exact hmap (T^[n] x) (fun i hi => hx n i hi)
          (fun j hj => by rw [← hs]; exact hx (n + 1) j (by rwa [hs])) ih
    have h2 : ∀ n, cell (T^[n] y) = cell (T^[n] x) := fun n =>
      (hy n _ (hP _ (h1 n))).symm
    have e0 : cell y = cell x := h2 0
    have hmem : ∀ n, T^[n] y ∈ C (cell y) ↔ T^[n] x ∈ C (cell x) := by
      intro n
      constructor
      · intro h
        have e := hy n (cell y) h
        rw [← e0, e, h2 n]
        exact hcell _
      · intro h
        have e := hx n (cell x) h
        rw [e0, e, ← h2 n]
        exact hcell _
    show sInf ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧
        T^[m] y ∉ C (cell y) ∧ T^[n] y ∈ C (cell y)}) =
      sInf ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧
        T^[m] x ∉ C (cell x) ∧ T^[n] x ∈ C (cell x)})
    simp only [hmem]
