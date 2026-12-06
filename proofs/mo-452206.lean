import OMAStatements.S_mo_452206
import Mathlib

namespace OMA.P_mo_452206
open OMA.S_mo_452206 Polynomial

theorem base0 {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (M : ℕ) : bounded a 0 M = 1 := by
  unfold bounded
  have h : ∀ u : Fin 0 → Fin (M + 1), Antitone u := fun u x => x.elim0
  rw [Finset.filter_true_of_mem (fun u _ => h u), Finset.univ_unique, Finset.sum_singleton]
  simp

theorem baseL {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L : ℕ) : bounded a L 0 = 1 := by
  unfold bounded
  have h : ∀ u : Fin L → Fin (0 + 1), Antitone u :=
    fun u x y _ => le_of_eq (Fin.ext (by have := (u x).2; have := (u y).2; omega))
  haveI : Unique (Fin L → Fin (0 + 1)) := (inferInstance : Unique (Fin L → Fin 1))
  rw [Finset.filter_true_of_mem (fun u _ => h u), Finset.univ_unique, Finset.sum_singleton]
  simp [partWeight, Fin.val_eq_zero]

theorem recur {R : Type} [CommSemiring R] (a : ℕ → ℕ → R) (L M : ℕ) :
    bounded a (L + 1) (M + 1) =
      bounded a (L + 1) M +
        Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
          bounded (fun i v => a (i + 1) v) L (M + 1) := by
  unfold bounded
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u 0 = Fin.last (M + 1)), add_comm,
    Finset.filter_filter, Finset.filter_filter, Finset.mul_sum]
  congr 1
  · apply Finset.sum_nbij' (fun u k => (⟨min (u k).val M, by omega⟩ : Fin (M + 1)))
      (fun v k => Fin.castSucc (v k))
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro x y hxy
      have := hu.1 hxy
      rw [Fin.le_def] at this ⊢
      simp only
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨fun x y hxy => Fin.castSucc_le_castSucc_iff.mpr (hv hxy), ?_⟩
      exact (Fin.castSucc_lt_last _).ne
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      funext k
      apply Fin.ext
      have h1 := hu.1 (Fin.zero_le k)
      have h2 : (u 0).val ≠ M + 1 := fun h => hu.2 (Fin.ext h)
      have h3 := (u 0).2
      rw [Fin.le_def] at h1
      simp only [Fin.val_castSucc]
      omega
    · intro v _
      funext k
      apply Fin.ext
      simp only [Fin.val_castSucc]
      have := (v k).2
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hv : ∀ k, min (u k).val M = (u k).val := by
        intro k
        have h1 := hu.1 (Fin.zero_le k)
        have h2 : (u 0).val ≠ M + 1 := fun h => hu.2 (Fin.ext h)
        have h3 := (u 0).2
        rw [Fin.le_def] at h1
        omega
      simp only [hv]
  · apply Finset.sum_nbij' (fun u => Fin.tail u) (fun w => Fin.cons (Fin.last (M + 1)) w)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro x y hxy
      exact hu.1 (Fin.succ_le_succ_iff.mpr hxy)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨?_, Fin.cons_zero _ _⟩
      intro x y hxy
      rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x', rfl⟩
      · rw [Fin.cons_zero]; exact Fin.le_last _
      · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y', rfl⟩
        · exact absurd hxy (by simp)
        · rw [Fin.cons_succ, Fin.cons_succ]
          exact hw (Fin.succ_le_succ_iff.mp hxy)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [← hu.2]
      exact Fin.cons_self_tail u
    · intro w _
      exact Fin.tail_cons _ _
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Polynomial.monomial_mul_monomial, Fin.sum_univ_succ, Fin.prod_univ_succ, hu.2]
      simp only [Fin.val_last, Fin.val_zero, Fin.val_succ, Fin.tail]
      congr 1

end OMA.P_mo_452206

open OMA.S_mo_452206 OMA.P_mo_452206 in
theorem OMA.solution : type_of% @OMA.S_mo_452206.main := by
  refine ⟨?_, fun R _ a => ⟨base0 a, baseL a, recur a⟩⟩
  intro n _ p f
  classical
  refine ⟨fun q => f q + if q = ⟨n, p⟩ then 1 else 0, ?_, ?_⟩
  · intro q hq
    simp [hq]
  · unfold generalCoeff
    have e : ∀ q : Nat.Partition n,
        (f ⟨n, q⟩ + if (⟨n, q⟩ : Σ m, Nat.Partition m) = ⟨n, p⟩ then 1 else 0) *
          (q.parts.map Nat.factorial).prod =
        f ⟨n, q⟩ * (q.parts.map Nat.factorial).prod +
          if q = p then (p.parts.map Nat.factorial).prod else 0 := by
      intro q
      by_cases hq : q = p
      · subst hq; simp [add_mul]
      · have : (⟨n, q⟩ : Σ m, Nat.Partition m) ≠ ⟨n, p⟩ := by
          intro h
          exact hq (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        simp [this, hq]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hpos : 0 < (p.parts.map Nat.factorial).prod := by
      apply Multiset.prod_pos
      intro x hx
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Nat.factorial_pos y
    omega
