import OMAStatements.S_mo_90430
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.OrderOfElement

-- Problem: unique permutation principal submatrix of a 0/1 stochastic matrix (MathOverflow 90430)
-- Credit: @yhay81
-- L is the matrix of a map f; the principal submatrices that are permutation matrices are exactly
-- those on f-invariant sets where f is a bijection, which lie inside the periodic points P of f.
-- P itself works, so r = |P| has a unique such set.

namespace OMA.P90430

open OMA.S_mo_90430

theorem perm_sub_periodic {n : ℕ} (f : Fin n → Fin n) (L : Matrix (Fin n) (Fin n) ℕ)
    (hL : ∀ i j, L i j = if j = f i then 1 else 0) (S : Finset (Fin n)) (hS : IsPermMinor L S) :
    ∀ i ∈ S, i ∈ Function.periodicPts f := by
  obtain ⟨σ, hσ⟩ := hS
  have hσf : ∀ i : S, ((σ i : S) : Fin n) = f i := by
    intro i
    have h := hσ i (σ i)
    rw [if_pos rfl, hL] at h
    by_contra hne
    rw [if_neg hne] at h
    exact absurd h (by norm_num)
  have hit : ∀ (k : ℕ) (i : S), (((σ ^ k) i : S) : Fin n) = f^[k] i := by
    intro k
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, hσf, ih, Function.iterate_succ_apply']
  intro i hi
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine Function.mk_mem_periodicPts hpos ?_
  have h := hit (orderOf σ) ⟨i, hi⟩
  rw [pow_orderOf_eq_one] at h
  exact h.symm

theorem periodic_nonempty {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n) :
    ∃ x, x ∈ Function.periodicPts f := by
  obtain ⟨m, k, heq, hne⟩ : ∃ m k, f^[m] (⟨0, hn⟩ : Fin n) = f^[k] ⟨0, hn⟩ ∧ m ≠ k := by
    simpa [Function.Injective] using not_injective_infinite_finite (f^[·] (⟨0, hn⟩ : Fin n))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨f^[m] ⟨0, hn⟩, Function.mk_mem_periodicPts (n := k - m) (by omega) ?_⟩
    show f^[k - m] (f^[m] ⟨0, hn⟩) = f^[m] ⟨0, hn⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]
  · refine ⟨f^[k] ⟨0, hn⟩, Function.mk_mem_periodicPts (n := m - k) (by omega) ?_⟩
    show f^[m - k] (f^[k] ⟨0, hn⟩) = f^[k] ⟨0, hn⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, heq]

end OMA.P90430

open OMA.S_mo_90430 OMA.P90430 in
theorem OMA.solution : type_of% @OMA.S_mo_90430.main := by
  classical
  intro n L hn h01 hsum
  have hrow : ∀ i, ∃ j, L i j = 1 ∧ ∀ k, k ≠ j → L i k = 0 := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := L i)
      (by rw [hsum i]; norm_num)
    have h1 : L i j = 1 := (h01 i j).resolve_left hj
    refine ⟨j, h1, fun k hk => ?_⟩
    have hadd := Finset.add_sum_erase Finset.univ (L i) (Finset.mem_univ j)
    rw [hsum i, h1] at hadd
    have h0 : ∑ x ∈ Finset.univ.erase j, L i x = 0 := by omega
    exact (Finset.sum_eq_zero_iff.1 h0) k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
  choose f hf1 hf0 using hrow
  have hL : ∀ i j, L i j = if j = f i then 1 else 0 := by
    intro i j
    split_ifs with h
    · rw [h]; exact hf1 i
    · exact hf0 i j h
  set P : Finset (Fin n) := Finset.univ.filter (fun x => x ∈ Function.periodicPts f) with hP
  have hmemP : ∀ x, x ∈ P ↔ x ∈ Function.periodicPts f := by
    intro x; simp [hP]
  have hPperm : IsPermMinor L P := by
    have hbij := Function.bijOn_periodicPts f
    let g : P → P := fun i => ⟨f i, (hmemP _).2 (hbij.mapsTo ((hmemP _).1 i.2))⟩
    have ginj : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      have : f a = f b := congrArg Subtype.val hab
      exact hbij.injOn ((hmemP _).1 a.2) ((hmemP _).1 b.2) this
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), fun i j => ?_⟩
    rw [hL]
    have hiff : ((j : Fin n) = f i) ↔ (j = Equiv.ofBijective g
        (Finite.injective_iff_bijective.1 ginj) i) := by
      rw [Equiv.ofBijective_apply, Subtype.ext_iff]
    by_cases h : (j : Fin n) = f i
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  obtain ⟨x0, hx0⟩ := periodic_nonempty hn f
  refine ⟨P.card, ?_, ?_, ⟨P, ⟨rfl, hPperm⟩, ?_⟩⟩
  · exact Finset.card_pos.2 ⟨x0, (hmemP _).2 hx0⟩
  · simpa using Finset.card_le_univ P
  · rintro S ⟨hcard, hS⟩
    have hsub : S ⊆ P := fun i hi => (hmemP i).2 (perm_sub_periodic f L hL S hS i hi)
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
