import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H1`

We count rectangles by Cauchy-Schwarz twice. With `deg y` the number of edges with second
coordinate `y`, the number of edge pairs with a common second coordinate is
`∑ deg y ^ 2 ≥ |E|^2 / n`. Grouping those pairs by their first coordinates `(x, x')` with
codegree `cd`, the number of closed rectangles is `∑ cd^2 ≥ (∑ cd)^2 / n^2 ≥ μ^4 n^4`.
Degenerate rectangles (`x = x'` or `y = y'`) number at most `2 n^3`, which is at most
`μ^4 n^4 / 2` once `n ≥ 4 / μ^4`.
-/

namespace OMAProofR2H1R1H1R1H1R2H2R1H1

open scoped Classical

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro μ hμ
  obtain ⟨N, hN⟩ := exists_nat_ge (4 / μ ^ 4)
  refine ⟨μ ^ 4 / 2, by positivity, N + 1, ?_⟩
  intro X _ hNX E hE
  set n := Fintype.card X with hn
  have hnpos : 0 < n := by omega
  -- degrees and pairs of edges with a common second coordinate
  let deg : X → ℕ := fun y => (E.filter (fun e => e.2 = y)).card
  let T3 : Finset ((X × X) × (X × X)) := (E ×ˢ E).filter (fun p => p.1.2 = p.2.2)
  have hEsum : E.card = ∑ y, deg y :=
    Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_univ e.2)
  have hT3sum : T3.card = ∑ y, deg y ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1.2) (t := Finset.univ)
      (fun p _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro y _
    have : T3.filter (fun p => p.1.2 = y) =
        (E.filter (fun e => e.2 = y)) ×ˢ (E.filter (fun e => e.2 = y)) := by
      ext ⟨a, b⟩
      simp only [T3, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hy⟩
        exact ⟨⟨ha, hy⟩, hb, hab.symm.trans hy⟩
      · rintro ⟨⟨ha, hay⟩, hb, hby⟩
        exact ⟨⟨⟨ha, hb⟩, hay.trans hby.symm⟩, hay⟩
    rw [this, Finset.card_product, sq]
  -- codegrees
  let key : (X × X) × (X × X) → X × X := fun p => (p.1.1, p.2.1)
  let cd : X × X → ℕ := fun k => (T3.filter (fun p => key p = k)).card
  have hT3cd : T3.card = ∑ k, cd k :=
    Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (key p))
  let R4 : Finset (((X × X) × (X × X)) × ((X × X) × (X × X))) :=
    (T3 ×ˢ T3).filter (fun pq => key pq.1 = key pq.2)
  have hR4 : R4.card = ∑ k, cd k ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun pq => key pq.1) (t := Finset.univ)
      (fun pq _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro k _
    have : R4.filter (fun pq => key pq.1 = k) =
        (T3.filter (fun p => key p = k)) ×ˢ (T3.filter (fun p => key p = k)) := by
      ext ⟨a, b⟩
      simp only [R4, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hk⟩
        exact ⟨⟨ha, hk⟩, hb, hab.symm.trans hk⟩
      · rintro ⟨⟨ha, hak⟩, hb, hbk⟩
        exact ⟨⟨⟨ha, hb⟩, hak.trans hbk.symm⟩, hak⟩
    rw [this, Finset.card_product, sq]
  -- R4 injects into B'
  let B' : Finset ((X × X) × (X × X)) :=
    (E ×ˢ E).filter (fun p => (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)
  have hR4B' : R4.card ≤ B'.card := by
    apply Finset.card_le_card_of_injOn (fun pq => (pq.1.1, pq.2.2))
    · intro pq hpq
      obtain ⟨hpq', hk⟩ := Finset.mem_filter.mp hpq
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq'
      obtain ⟨h1', h1e⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2', h2e⟩ := Finset.mem_filter.mp h2
      obtain ⟨a1, a2⟩ := Finset.mem_product.mp h1'
      obtain ⟨b1, b2⟩ := Finset.mem_product.mp h2'
      simp only [key, Prod.mk.injEq] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a1, b2⟩, ?_, ?_⟩
      · have : (pq.1.1.1, pq.2.2.2) = pq.2.1 := by
          rw [hk.1, ← h2e]
        simpa only [this] using b1
      · have : (pq.2.2.1, pq.1.1.2) = pq.1.2 := by
          rw [← hk.2, h1e]
        simpa only [this] using a2
    · intro pq hpq pq' hpq' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2⟩ := heq
      obtain ⟨hpqa, hk⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hpqa', hk'⟩ := Finset.mem_filter.mp hpq'
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpqa
      obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hpqa'
      have h1e := (Finset.mem_filter.mp h1).2
      have h2e := (Finset.mem_filter.mp h2).2
      have h1e' := (Finset.mem_filter.mp h1').2
      have h2e' := (Finset.mem_filter.mp h2').2
      simp only [key, Prod.mk.injEq] at hk hk'
      have q1 : pq.1.2 = pq'.1.2 := Prod.ext (by rw [hk.2, hk'.2, e2])
        (by rw [← h1e, ← h1e', e1])
      have q2 : pq.2.1 = pq'.2.1 := Prod.ext (by rw [← hk.1, ← hk'.1, e1])
        (by rw [h2e, h2e', e2])
      exact Prod.ext (Prod.ext e1 q1) (Prod.ext q2 e2)
  -- degenerate pairs
  have hEn : E.card ≤ n ^ 2 := by
    have := Finset.card_le_univ E
    simpa [Fintype.card_prod, sq, hn] using this
  let D1 : Finset ((X × X) × (X × X)) := (E ×ˢ E).filter (fun p => p.1.1 = p.2.1)
  let D2 : Finset ((X × X) × (X × X)) := (E ×ˢ E).filter (fun p => p.1.2 = p.2.2)
  have hD1 : D1.card ≤ n ^ 3 := by
    have h : D1.card ≤ (E ×ˢ (Finset.univ : Finset X)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2.2))
      · intro p hp
        exact Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, Finset.mem_univ _⟩
      · intro p hp p' hp' heq
        simp only [Prod.mk.injEq] at heq
        have hp1 := (Finset.mem_filter.mp hp).2
        have hp1' := (Finset.mem_filter.mp hp').2
        exact Prod.ext heq.1 (Prod.ext (by rw [← hp1, ← hp1', heq.1]) heq.2)
    rw [Finset.card_product, Finset.card_univ, ← hn] at h
    calc D1.card ≤ E.card * n := h
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_right _ hEn
      _ = n ^ 3 := by ring
  have hD2 : D2.card ≤ n ^ 3 := by
    have h : D2.card ≤ (E ×ˢ (Finset.univ : Finset X)).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1))
      · intro p hp
        exact Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, Finset.mem_univ _⟩
      · intro p hp p' hp' heq
        simp only [Prod.mk.injEq] at heq
        have hp1 := (Finset.mem_filter.mp hp).2
        have hp1' := (Finset.mem_filter.mp hp').2
        exact Prod.ext heq.1 (Prod.ext heq.2 (by rw [← hp1, ← hp1', heq.1]))
    rw [Finset.card_product, Finset.card_univ, ← hn] at h
    calc D2.card ≤ E.card * n := h
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_right _ hEn
      _ = n ^ 3 := by ring
  have hcover : B' ⊆ ((E ×ˢ E).filter (fun p ↦
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)) ∪ D1 ∪ D2 := by
    intro p hp
    obtain ⟨hpE, h1, h2⟩ := Finset.mem_filter.mp hp
    by_cases a : p.1.1 = p.2.1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpE, a⟩))
    · by_cases b : p.1.2 = p.2.2
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpE, b⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpE, a, b, h1, h2⟩))
  have hB : B'.card ≤ ((E ×ˢ E).filter (fun p ↦
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card + D1.card + D2.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  -- Cauchy-Schwarz twice
  have cs1 : E.card ^ 2 ≤ n * T3.card := by
    rw [hEsum, hT3sum]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := deg)
    rwa [Finset.card_univ, ← hn] at this
  have cs2 : T3.card ^ 2 ≤ n ^ 2 * R4.card := by
    rw [hT3cd, hR4]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (X × X))) (f := cd)
    rwa [Finset.card_univ, Fintype.card_prod, ← hn, ← sq] at this
  -- real arithmetic
  set Bc := ((E ×ˢ E).filter (fun p ↦
      p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧ (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)).card with hBc
  have nR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hNR : (4 / μ ^ 4 : ℝ) ≤ n := hN.trans (by exact_mod_cast (by omega : N ≤ n))
  have c1 : ((E.card : ℝ)) ^ 2 ≤ n * T3.card := by exact_mod_cast cs1
  have c2 : ((T3.card : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 * R4.card := by exact_mod_cast cs2
  have c3 : (R4.card : ℝ) ≤ Bc + n ^ 3 + n ^ 3 := by
    have : R4.card ≤ Bc + n ^ 3 + n ^ 3 := by omega
    exact_mod_cast this
  have hμE : μ * (n : ℝ) ^ 2 ≤ E.card := hE
  have hμ0 : 0 ≤ μ * (n : ℝ) ^ 2 := by positivity
  -- |T3| ≥ μ^2 n^3
  have t1 : (μ * (n : ℝ) ^ 2) ^ 2 ≤ n * T3.card := le_trans (pow_le_pow_left₀ hμ0 hμE 2) c1
  have t1' : μ ^ 2 * (n : ℝ) ^ 3 ≤ T3.card := by
    have e : (μ * (n : ℝ) ^ 2) ^ 2 = n * (μ ^ 2 * n ^ 3) := by ring
    rw [e] at t1
    exact le_of_mul_le_mul_left t1 nR
  have t2 : (μ ^ 2 * (n : ℝ) ^ 3) ^ 2 ≤ (n : ℝ) ^ 2 * R4.card :=
    le_trans (pow_le_pow_left₀ (by positivity) t1' 2) c2
  have t2' : μ ^ 4 * (n : ℝ) ^ 4 ≤ R4.card := by
    have e : (μ ^ 2 * (n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 2 * (μ ^ 4 * n ^ 4) := by ring
    rw [e] at t2
    exact le_of_mul_le_mul_left t2 (by positivity)
  have hn4 : 4 ≤ μ ^ 4 * (n : ℝ) := by
    have hμ4 : 0 < μ ^ 4 := by positivity
    rw [div_le_iff₀ hμ4] at hNR; linarith
  have k : 4 * (n : ℝ) ^ 3 ≤ μ ^ 4 * (n : ℝ) * (n : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hn4 (by positivity)
  have e4 : μ ^ 4 * (n : ℝ) * (n : ℝ) ^ 3 = μ ^ 4 * (n : ℝ) ^ 4 := by ring
  have e5 : μ ^ 4 / 2 * (n : ℝ) ^ 4 = μ ^ 4 * (n : ℝ) ^ 4 / 2 := by ring
  rw [e5]
  linarith

end OMAProofR2H1R1H1R1H1R2H2R1H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H1 := OMAProofR2H1R1H1R1H1R2H2R1H1.main
