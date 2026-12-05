import OMAReductions.R_oeis_a362855_R1

-- Each new term is a novel multiple of kOf, which is positive; kOf * (sum + 1) witnesses
-- nonemptiness, so the table is duplicate free and only grows at the end.

namespace OMAHelp_a362855
open OMA.S_oeis_a362855

theorem kOf_pos (x y : ℕ) : 0 < kOf x y := by
  unfold kOf
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos

theorem fresh (L : List ℕ) : 0 < next L ∧ next L ∉ L := by
  have hne : (kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) * (L.sum + 1)) ∈
      {m : ℕ | 0 < m ∧ m ∉ L ∧ kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) ∣ m} := by
    have hk := kOf_pos (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0)
    refine ⟨by positivity, fun hm => ?_, Dvd.intro _ rfl⟩
    have h1 := List.le_sum_of_mem hm
    have h2 : L.sum + 1 ≤ kOf (L.getD (L.length - 2) 0) (L.getD (L.length - 1) 0) * (L.sum + 1) :=
      Nat.le_mul_of_pos_left _ hk
    omega
  have := Nat.sInf_mem ⟨_, hne⟩
  exact ⟨this.1, this.2.1⟩

theorem len (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab, ih]

theorem nodup (N : ℕ) : (tab N).Nodup := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [tab, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    intro he; subst he
    exact (fresh (tab N)).2 hx

theorem stable (N d i : ℕ) (hi : i < N + 3) : (tab (N + d)).getD i 0 = (tab N).getD i 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, tab, List.getD_append _ _ _ _ (by rw [len]; omega), ih]
end OMAHelp_a362855

open OMA.S_oeis_a362855 OMAHelp_a362855 in
theorem OMA.solution : OMA.R_oeis_a362855_R1.H1 := by
  intro i j hi hj he
  set N := max i j
  have ei : a i = (tab N).getD (i - 1) 0 := by
    unfold a
    rw [show N = i + (N - i) by omega, stable i (N - i) (i - 1) (by omega)]
  have ej : a j = (tab N).getD (j - 1) 0 := by
    unfold a
    rw [show N = j + (N - j) by omega, stable j (N - j) (j - 1) (by omega)]
  rw [ei, ej] at he
  have hl := len N
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
  have := (nodup N).getElem_inj_iff.1 he
  omega
