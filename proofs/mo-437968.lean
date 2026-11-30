import OMAStatements.S_mo_437968
import Mathlib

open OMA.S_mo_437968

noncomputable def FF (n : ℕ) : ℂ := if n = 1 then 1 else if n = 2 then -1 else 0

lemma FF_T (x : ℝ) (h : 2 ≤ x) : T FF x 3 = 0 := by
  have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h)
  unfold T
  have hsub : ({1, 2} : Finset ℕ) ⊆ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n 3) := by
    intro n hn
    have hn' : n = 1 ∨ n = 2 := by simpa using hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases hn' with rfl | rfl
    · exact ⟨⟨le_refl _, by omega⟩, by decide⟩
    · exact ⟨⟨by omega, by omega⟩, by decide⟩
  have hzero : ∀ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n 3), n ∉ ({1, 2} : Finset ℕ) → FF n = 0 := by
    intro n _ hn
    have hn' : n ≠ 1 ∧ n ≠ 2 := by simpa using hn
    simp [FF, hn'.1, hn'.2]
  rw [← Finset.sum_subset hsub hzero]
  simp [FF]

lemma FF_S (x : ℝ) (h : 2 ≤ x) : S FF x 1 3 = 1 := by
  have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h)
  unfold S
  rw [Finset.sum_eq_single 1]
  · simp [FF]
  · intro b hb hb1
    have hb' := Finset.mem_filter.mp hb
    have hb2 : b ≠ 2 := by
      rintro rfl
      exact absurd hb'.2 (by decide)
    simp [FF, hb1, hb2]
  · intro hn
    exfalso
    apply hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl _, by omega⟩, Nat.ModEq.refl 1⟩

open OMA.S_mo_437968 in
theorem OMA.solution : type_of% @OMA.S_mo_437968.main := by
  refine ⟨FF, fun C hC => ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨ε, _, hev⟩ := hg 3 (by norm_num) 1 (by decide)
  have h1 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ C) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hC).comp Real.tendsto_log_atTop
  have h3 := h1.eventually_ge_atTop 3
  have h2 := Filter.eventually_ge_atTop (2 : ℝ)
  obtain ⟨x, hx⟩ := (hev.and (h3.and h2)).exists
  have hle : ((3 : ℕ) : ℝ) ≤ (Real.log x) ^ C := by exact_mod_cast hx.2.1
  have key := hx.1 hle
  rw [FF_S x hx.2.2, FF_T x hx.2.2] at key
  norm_num at key
