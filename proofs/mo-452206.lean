import OMAStatements.S_mo_452206
import Mathlib

/-! Proof.
* Part 1: raising the weight of `⟨n, p⟩` by one raises `generalCoeff · n` by
  `∏ (parts of p)! ≥ 1` and changes nothing else.
* `bounded a 0 M = 1` and `bounded a L 0 = 1`: the index set is a single function, with empty
  sum `0` and all part weights `partWeight a i 0 = 1`.
* Recurrence: split the antitone `u : Fin (L+1) → Fin (M+2)` by whether `u 0 ≤ M`. If so, all
  values are `≤ M` and `u` is the `castSucc` of an antitone map into `Fin (M+1)` with the same
  term. Otherwise `u 0 = M + 1` is maximal, `u = Fin.cons (M+1) t` for an arbitrary antitone
  tail `t`, and the term factors as `monomial (M+1) (partWeight a 0 (M+1))` times the term of `t`
  for the shifted weights `a (i+1)`. -/

namespace OMA.P452206

open OMA.S_mo_452206

theorem part1 : ∀ (n : ℕ), 0 < n → ∀ (p : Nat.Partition n)
    (f : (Σ m : ℕ, Nat.Partition m) → ℕ),
    ∃ g : (Σ m : ℕ, Nat.Partition m) → ℕ,
      (∀ q, q ≠ ⟨n, p⟩ → g q = f q) ∧ generalCoeff f n < generalCoeff g n := by
  intro n _ p f
  classical
  refine ⟨Function.update f ⟨n, p⟩ (f ⟨n, p⟩ + 1), fun q hq => Function.update_of_ne hq _ _, ?_⟩
  unfold generalCoeff
  apply Finset.sum_lt_sum
  · intro p' _
    by_cases h : p' = p
    · subst h
      simp only [Function.update_self]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    · have hne : (⟨n, p'⟩ : Σ m : ℕ, Nat.Partition m) ≠ ⟨n, p⟩ := by
        intro e
        exact h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)
      rw [Function.update_of_ne hne]
  · refine ⟨p, Finset.mem_univ _, ?_⟩
    simp only [Function.update_self]
    have hpos : 0 < (p.parts.map Nat.factorial).prod := by
      apply Multiset.prod_pos
      intro x hx
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Nat.factorial_pos y
    nlinarith

theorem base_L {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (M : ℕ) : bounded a 0 M = 1 := by
  classical
  unfold bounded
  have h : (Finset.univ : Finset (Fin 0 → Fin (M + 1))).filter (fun u => Antitone u) =
      {Fin.elim0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      exact i.elim0
    · rintro rfl i _ _
      exact i.elim0
  rw [h, Finset.sum_singleton]
  simp

theorem base_M {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L : ℕ) : bounded a L 0 = 1 := by
  classical
  unfold bounded
  have h : (Finset.univ : Finset (Fin L → Fin (0 + 1))).filter (fun u => Antitone u) =
      {fun _ => 0} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      apply Fin.ext
      have := (u i).isLt
      simp only [Fin.val_zero]
      omega
    · rintro rfl
      exact antitone_const
  rw [h, Finset.sum_singleton]
  simp [partWeight]

theorem rec_step {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) :
    bounded a (L + 1) (M + 1) = bounded a (L + 1) M +
      Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
        bounded (fun i v => a (i + 1) v) L (M + 1) := by
  classical
  unfold bounded
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin (L + 1) → Fin (M + 1 + 1))).filter fun u => Antitone u)
    (fun u => (u 0).val ≤ M)]
  congr 1
  · symm
    refine Finset.sum_nbij' (fun u' => fun k => Fin.castSucc (u' k))
      (fun u => fun k => ⟨min (u k).val M, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro u' hu'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
      refine ⟨fun i j hij => Fin.castSucc_le_castSucc_iff.mpr (hu' hij), ?_⟩
      simp only [Fin.val_castSucc]
      exact Nat.lt_succ_iff.mp (u' 0).isLt
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro i j hij
      have h1 := hu.1 hij
      rw [Fin.le_def] at h1 ⊢
      simp only
      omega
    · intro u' _
      funext k
      apply Fin.ext
      simp only [Fin.val_castSucc]
      have := (u' k).isLt
      omega
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      funext k
      apply Fin.ext
      simp only [Fin.val_castSucc]
      have h1 := hu.1 (Fin.zero_le k)
      rw [Fin.le_def] at h1
      have h2 := hu.2
      omega
    · intro u' _
      simp only [Fin.val_castSucc]
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij' (fun t => Fin.cons (Fin.last (M + 1)) t) (fun u => Fin.tail u)
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact Fin.le_last _
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            exact absurd hij (not_le.mpr (Fin.succ_pos i'))
          | succ j' =>
            simp only [Fin.cons_succ]
            exact ht (Fin.succ_le_succ_iff.mp hij)
      · simp
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro i j hij
      exact hu.1 (Fin.succ_le_succ_iff.mpr hij)
    · intro t _
      exact Fin.tail_cons _ _
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have h0 : u 0 = Fin.last (M + 1) := by
        apply Fin.ext
        have := (u 0).isLt
        simp only [Fin.val_last]
        omega
      rw [← h0]
      exact Fin.cons_self_tail u
    · intro t _
      simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.val_last, Fin.val_zero, Fin.val_succ, Polynomial.monomial_mul_monomial]
      rfl

end OMA.P452206

open OMA.S_mo_452206 OMA.P452206 in
theorem OMA.solution : type_of% @OMA.S_mo_452206.main :=
  ⟨part1, fun _ _ a => ⟨base_L a, base_M a, rec_step a⟩⟩
