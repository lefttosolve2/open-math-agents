import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Order.WellQuasiOrder

/-! The unitary divisor ratio decreases along coordinatewise increasing prime-power tuples. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def properSum (m : ℕ) := ∑ d ∈ Erdos1052.properUnitaryDivisors m, d

private lemma components {m k : ℕ} (hm : m ≠ 0) (hk : m.primeFactors.card = k) :
    ∃ x : Fin k → ℕ, (∏ i, x i) = m ∧ (∏ i, (1 + x i)) = properSum m + m := by
  classical
  let e := (Fintype.equivFinOfCardEq (by simpa using hk :
    Fintype.card m.primeFactors = k)).symm
  have reindex (f : ℕ → ℕ) : (∏ i, f (e i)) = ∏ p ∈ m.primeFactors, f p := by
    rw [e.prod_comp (fun p => f p.val)]
    exact Finset.prod_attach _ _
  refine ⟨fun i => (e i).val ^ m.factorization (e i), ?_, ?_⟩
  · exact (reindex (fun p => p ^ m.factorization p)).trans (prod_primeFactors_pow_self hm)
  · exact (reindex (fun p => 1 + p ^ m.factorization p)).trans
      ((sum_udiv_eq_prod hm).symm.trans (sum_udiv_eq_sum_proper_add hm))

private lemma fixedCard (k : ℕ) : ∃ C : ℕ, ∀ m : ℕ, m.primeFactors.card = k →
    properSum m < m → m ≤ C * (m - properSum m) := by
  classical
  by_contra! h
  choose m hc hs hbad using h
  choose x hprod hsum using fun n => components (by have := hs n; omega) (hc n)
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq x
  let a := g 0
  let b := g (m a)
  have hle : m a ≤ b := g.strictMono.id_le _
  have cmp (i : Fin k) : x a i ≤ x b i := hg 0 (m a) (Nat.zero_le _) i
  have hp : (∏ i, (1 + x b i) * x a i) ≤ ∏ i, (1 + x a i) * x b i := by
    apply Finset.prod_le_prod'
    intro i _
    nlinarith only [cmp i]
  simp only [Finset.prod_mul_distrib, hprod, hsum] at hp
  have ha := hs a
  have hb := hs b
  have hd := Nat.sub_add_cancel hb.le
  have ht := (Nat.mul_le_mul_right (m b) (show properSum (m a) + 1 ≤ m a by omega))
  have hbound : m b ≤ m a * (m b - properSum (m b)) := by
    nlinarith only [hp, ht, congrArg (fun t => m a * t) hd]
  exact (hbad b).not_ge (hbound.trans (Nat.mul_le_mul_right _ hle))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro K
  choose C hC using fixedCard
  refine ⟨(Finset.range (K + 1)).sup C, ?_⟩
  intro m _ hk s hs
  exact (hC _ m rfl hs).trans (Nat.mul_le_mul_right _
    (Finset.le_sup (b := m.primeFactors.card) (f := C) (Finset.mem_range.mpr (by omega))))
