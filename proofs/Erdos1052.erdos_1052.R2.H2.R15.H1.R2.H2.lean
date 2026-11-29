import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2
import Mathlib

open Finset

namespace Go2

lemma core (c D k a a' : ℕ) (hc : 0 < c) (hD : 0 < D) (g g' : Fin k → ℕ)
    (hg : ∀ i, 0 < g i) (hle : ∀ i, g i ≤ g' i) (haa : a < a')
    (h1 : ((2^a+1)*D)*(∏ i, (1+g i)) = (2*(2^a*c))*∏ i, g i)
    (h2 : ((2^a'+1)*D)*(∏ i, (1+g' i)) = (2*(2^a'*c))*∏ i, g' i) : False := by
  have hx : 2^a < 2^a' := Nat.pow_lt_pow_right (by norm_num) haa
  have hxpos : 0 < 2^a := by positivity
  generalize 2^a = x at *
  generalize 2^a' = y at *
  have hQ : 0 < ∏ i, g i := Finset.prod_pos fun i _ => hg i
  have hP' : 0 < ∏ i, (1 + g' i) := Finset.prod_pos fun i _ => by positivity
  have hcross : (∏ i, g i) * (∏ i, (1 + g' i)) ≤ (∏ i, (1 + g i)) * (∏ i, g' i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro i _
    have := hle i
    nlinarith
  generalize (∏ i, g i) = Q at *
  generalize (∏ i, (1 + g i)) = P at *
  generalize (∏ i, g' i) = Q' at *
  generalize (∏ i, (1 + g' i)) = P' at *
  have hQP : 0 < Q * P' := Nat.mul_pos hQ hP'
  have hxy : x * (y + 1) < (x + 1) * y := by nlinarith
  have hlt : x * (y + 1) * (Q * P') < (x + 1) * y * (P * Q') :=
    calc x * (y + 1) * (Q * P') < (x + 1) * y * (Q * P') :=
          Nat.mul_lt_mul_of_pos_right hxy hQP
      _ ≤ (x + 1) * y * (P * Q') := Nat.mul_le_mul_left _ hcross
  have hcD : 0 < 2 * c * D := by positivity
  have hlt2 : (2 * c * D) * (x * (y + 1) * (Q * P')) < (2 * c * D) * ((x + 1) * y * (P * Q')) :=
    Nat.mul_lt_mul_of_pos_left hlt hcD
  have heq : (2 * c * D) * (x * (y + 1) * (Q * P')) = (2 * c * D) * ((x + 1) * y * (P * Q')) := by
    have e1 : (2 * c * D) * (x * (y + 1) * (Q * P')) = ((2*(x*c))*Q) * (((y+1)*D)*P') := by ring
    have e2 : (2 * c * D) * ((x + 1) * y * (P * Q')) = (((x+1)*D)*P) * ((2*(y*c))*Q') := by ring
    rw [e1, e2, h1, h2]
  omega

lemma finite_exact (c D k : ℕ) (hc : 0 < c) (hD : 0 < D) :
    {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}.Finite := by
  classical
  by_contra hinf
  set A : Set ℕ := {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p} with hA
  have hinf' : A.Infinite := hinf
  have : Infinite A := hinf'.to_subtype
  let e : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet A
  have he : ∀ n, e n ∈ A := fun n => (Nat.Subtype.ofNat A n).2
  choose S hcard hpos heqn using he
  let G : ℕ → (Fin k → ℕ) := fun n i => (S n).orderEmbOfFin (hcard n) i
  have hwqo : WellQuasiOrdered (fun x y : Fin k → ℕ => x ≤ y) := wellQuasiOrdered_le
  obtain ⟨m, n, hmn, hle⟩ := hwqo G
  have hprod : ∀ (n : ℕ) (f : ℕ → ℕ), ∏ i, f (G n i) = ∏ p ∈ S n, f p := by
    intro n f
    rw [← Finset.prod_coe_sort (S n) f]
    exact Fintype.prod_equiv ((S n).orderIsoOfFin (hcard n)).toEquiv _ _ (fun i => rfl)
  refine core c D k (e m) (e n) hc hD (G m) (G n) ?_ (fun i => hle i) (e.lt_iff_lt.mpr hmn) ?_ ?_
  · intro i
    exact hpos m _ (Finset.orderEmbOfFin_mem _ _ _)
  · rw [hprod m (fun p => 1 + p), hprod m (fun p => p)]
    exact heqn m
  · rw [hprod n (fun p => 1 + p), hprod n (fun p => p)]
    exact heqn n

lemma finite_le (c D K : ℕ) (hc : 0 < c) (hD : 0 < D) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}.Finite := by
  have hfin : (⋃ k ∈ Finset.range (K + 1), {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) (fun k _ => finite_exact c D k hc hD)
  apply hfin.subset
  rintro a ⟨S, hS, hp, he⟩
  simp only [Set.mem_iUnion]
  exact ⟨S.card, Finset.mem_range.mpr (by omega), S, rfl, hp, he⟩

end Go2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2.H2 := by
  intro c D K hc hD
  exact Go2.finite_le c D K hc hD
