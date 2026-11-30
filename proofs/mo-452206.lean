import OMAStatements.S_mo_452206
import Mathlib

/-!
# Proof for mo-452206 (MathOverflow 452206)

AI-assisted (Claude). Credit: @timlantin.

Part 1: bumping the weight of one partition by one raises the coefficient by a
positive product of factorials. Part 2: the two base cases are one-element sums,
and the recurrence splits antitone maps `u : Fin (L+1) → Fin (M+2)` by whether
`u 0` is the top value `M+1` (peel off the first entry) or not (all entries `≤ M`).
-/

namespace OMA.P452206

open OMA.S_mo_452206 Polynomial

theorem part1 (n : ℕ) (p : Nat.Partition n) (f : (Σ m : ℕ, Nat.Partition m) → ℕ) :
    ∃ g : (Σ m : ℕ, Nat.Partition m) → ℕ,
      (∀ q, q ≠ ⟨n, p⟩ → g q = f q) ∧ generalCoeff f n < generalCoeff g n := by
  classical
  refine ⟨Function.update f ⟨n, p⟩ (f ⟨n, p⟩ + 1),
    fun q hq => Function.update_of_ne hq _ _, ?_⟩
  have hpos : ∀ q : Nat.Partition n, 0 < (q.parts.map Nat.factorial).prod := by
    intro q
    apply Nat.pos_of_ne_zero
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨x, -, hx⟩ := Multiset.mem_map.1 h
    exact Nat.factorial_ne_zero x hx
  unfold generalCoeff
  apply Finset.sum_lt_sum
  · intro q _
    apply Nat.mul_le_mul_right
    rw [Function.update_apply]
    split_ifs with h
    · rw [h]; exact Nat.le_succ _
    · exact le_rfl
  · refine ⟨p, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (hpos p)

theorem b0 {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (M : ℕ) : bounded a 0 M = 1 := by
  unfold bounded
  rw [Finset.filter_true_of_mem (fun u _ => Subsingleton.antitone u)]
  simp

theorem bL0 {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L : ℕ) : bounded a L 0 = 1 := by
  unfold bounded
  rw [Finset.filter_true_of_mem (fun u _ i j _ => (Fin.le_def.2 (by omega) : u j ≤ u i))]
  simp [partWeight]

theorem recur {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) :
    bounded a (L + 1) (M + 1) =
      bounded a (L + 1) M +
        Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
          bounded (fun i v => a (i + 1) v) L (M + 1) := by
  classical
  unfold bounded
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun u : Fin (L + 1) → Fin (M + 1 + 1) => u 0 = Fin.last (M + 1)),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · symm
    refine Finset.sum_nbij' (fun v k => Fin.castSucc (v k))
      (fun u k => ⟨min (u k).val M, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨fun i j hij => ?_, (Fin.castSucc_lt_last _).ne⟩
      have := hv hij
      rw [Fin.le_def] at this ⊢
      exact this
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro i j hij
      have := hu.1 hij
      rw [Fin.le_def] at this ⊢
      show min (u j).val M ≤ min (u i).val M
      omega
    · intro v _
      funext k
      rw [Fin.ext_iff]
      show min (v k).val M = (v k).val
      have := (v k).isLt
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      funext k
      rw [Fin.ext_iff]
      show min (u k).val M = (u k).val
      have h0 : (u 0).val ≠ M + 1 := fun h => hu.2 (Fin.ext h)
      have h1 := hu.1 (Fin.zero_le k)
      rw [Fin.le_def] at h1
      have h2 := (u 0).isLt
      omega
    · intro v _
      rfl
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij'
      (fun w => (Fin.cons (Fin.last (M + 1)) w : Fin (L + 1) → Fin (M + 1 + 1)))
      (fun u => Fin.tail u) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨?_, by simp⟩
      intro i j hij
      induction i using Fin.cases with
      | zero => simp [Fin.le_last]
      | succ i =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.cons_succ]
          exact hw (Fin.succ_le_succ_iff.1 hij)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro i j hij
      exact hu.1 (Fin.succ_le_succ_iff.2 hij)
    · intro w _
      simp
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      show Fin.cons (Fin.last (M + 1)) (Fin.tail u) = u
      rw [← hu.2]
      exact Fin.cons_self_tail u
    · intro w _
      rw [Polynomial.monomial_mul_monomial, Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp [partWeight]

end OMA.P452206

theorem OMA.solution : type_of% @OMA.S_mo_452206.main :=
  ⟨fun n _ p f => OMA.P452206.part1 n p f,
    fun _ _ a => ⟨OMA.P452206.b0 a, OMA.P452206.bL0 a, OMA.P452206.recur a⟩⟩
