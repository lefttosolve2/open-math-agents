import OMAStatements.S_mo_179742
import Mathlib

open OMA.S_mo_179742

theorem OMA.solution : type_of% @OMA.S_mo_179742.main := by
  intro n k
  have key : ∀ m : ℕ, (2 * m + 1) ^ 2 = 8 * tri m + 1 := by
    intro m
    unfold tri
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self m).two_dvd
    rw [ht, Nat.mul_div_cancel_left t (by norm_num)]
    calc (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      _ = 8 * t + 1 := by rw [ht]; ring
  have hsum : ∀ f : Fin k → ℕ, (∑ i, (2 * f i + 1) ^ 2) = 8 * (∑ i, tri (f i)) + k := by
    intro f
    simp_rw [key]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  unfold TriRep OddRep
  let e : {f : Fin k → ℕ // (∑ i, tri (f i)) = n} ≃
      {g : Fin k → ℕ // (∀ i, ∃ m : ℕ, g i = 2 * m + 1) ∧ (∑ i, (g i) ^ 2) = 8 * n + k} :=
    { toFun := fun f => ⟨fun i => 2 * f.1 i + 1, fun i => ⟨f.1 i, rfl⟩, by rw [hsum, f.2]⟩
      invFun := fun g => ⟨fun i => g.1 i / 2, by
        have hg : ∀ i, 2 * (g.1 i / 2) + 1 = g.1 i := fun i => by
          obtain ⟨m, hm⟩ := g.2.1 i; omega
        have h := hsum (fun i => g.1 i / 2)
        simp only [hg] at h
        rw [g.2.2] at h
        show (∑ i, tri (g.1 i / 2)) = n
        omega⟩
      left_inv := fun f => Subtype.ext (funext fun i => by simp only; omega)
      right_inv := fun g => Subtype.ext (funext fun i => by
        obtain ⟨m, hm⟩ := g.2.1 i
        simp only
        omega) }
  exact ⟨⟨e⟩, Nat.card_congr e⟩
