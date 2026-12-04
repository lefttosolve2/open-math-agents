import OMAStatements.S_mo_452206
import Mathlib

open OMA.S_mo_452206
open scoped BigOperators

private lemma recB {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) : bounded a (L+1) (M+1) = bounded a (L+1) M + Polynomial.monomial (M+1) (partWeight a 0 (M+1)) * bounded (fun i v => a (i+1) v) L (M+1) := by
  classical
  unfold bounded
  let small := fun u : Fin (L+1) → Fin (M+1+1) => (u 0).val < M+1
  rw [← Finset.sum_filter_add_sum_filter_not _ small, Finset.mul_sum]
  congr 1
  · symm
    apply Finset.sum_bij (fun u _ i => (u i).castSucc)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨fun i j hij => hu hij, (u 0).isLt⟩
    · intro u hu v hv h
      funext i
      exact Fin.ext (congrArg (fun w : Fin (L+1) → Fin (M+1+1) => (w i).val) h)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hb (i) : (v i).val < M+1 := lt_of_le_of_lt (hv.1 (Fin.zero_le i)) hv.2
      refine ⟨fun i => ⟨(v i).val, hb i⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun i j hij => hv.1 hij
      · rfl
    · intros; rfl
  · symm
    apply Finset.sum_bij (fun u _ => Fin.cons (α := fun _ : Fin (L+1) => Fin (M+1+1)) (Fin.last (M+1)) u)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      constructor
      · intro i j hij
        cases i using Fin.cases with
        | zero => exact Fin.le_last _
        | succ i =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j => exact hu (Fin.succ_le_succ_iff.mp hij)
      · simp [small]
    · intro u hu v hv h
      funext i
      exact congrFun h i.succ
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨fun i => v i.succ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun i j hij => hv.1 (Fin.succ_le_succ_iff.mpr hij)
      · funext i
        cases i using Fin.cases with
        | zero =>
          apply Fin.ext
          have h := hv.2
          simp [small] at h ⊢
          omega
        | succ i => rfl
    · intro u hu
      rw [Polynomial.monomial_mul_monomial, Fin.sum_univ_succ, Fin.prod_univ_succ]
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  classical
  constructor
  · intro n hn p f
    let g : (Σ m : ℕ, Nat.Partition m) → ℕ := fun q => if q = ⟨n,p⟩ then f q + 1 else f q
    refine ⟨g, fun q hq => if_neg hq, ?_⟩
    apply Finset.sum_lt_sum
    · intro q _
      apply Nat.mul_le_mul_right
      dsimp [g]
      split <;> omega
    · refine ⟨p, Finset.mem_univ _, ?_⟩
      have hp : 0 < (p.parts.map Nat.factorial).prod := by
        apply Multiset.prod_pos
        intro x hx
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
        exact Nat.factorial_pos y
      simp [g, add_mul, hp]
  · intro R hR a
    refine ⟨?_, ?_, recB a⟩
    · intro M
      simp [bounded, Antitone]
    · intro L
      simp [bounded, Antitone, partWeight]
