import OMAReductions.R_Erdos572_erdos_572_R1_H3_R1

-- Reduction Erdos572.erdos_572.R1.H3.R1.H2.R1 of step Erdos572.erdos_572.R1.H3.R1.H2
-- Credit: @para1lel

namespace OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1

open SimpleGraph

/-- Two internally disjoint simple paths with common ends form the forbidden even cycle. -/
def H1 : Prop := ∀ k m : ℕ, 2 ≤ k → ∀ G : SimpleGraph (Fin m),
    (∀ f g : Fin (k+1) → Fin m, Function.Injective f → Function.Injective g →
      (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) →
      (∀ i : Fin k, G.Adj (g i.castSucc) (g i.succ)) →
      f 0 = g 0 → f (Fin.last k) = g (Fin.last k) →
      ∃ i j : Fin (k+1), f i = g j ∧ ¬ ((i = 0 ∧ j = 0) ∨
        (i = Fin.last k ∧ j = Fin.last k))) → (cycleGraph (2*k)).Free G

/-- Construct dense graphs on equal parts in which equal-length paths with the same ends meet again. -/
def H2 : Prop := ∀ k : ℕ, (k = 4 ∨ 6 ≤ k) → ∃ C N : ℕ, 1 ≤ C ∧ ∀ m ≥ N,
    ∃ (G : SimpleGraph (Fin (2*m))) (A : Finset (Fin (2*m))), A.card = m ∧
    (∀ ⦃u v⦄, G.Adj u v → (u ∈ A ↔ v ∉ A)) ∧
    (2*m)^(k+1) ≤ C * (Nat.card G.edgeSet)^k ∧
    (∀ v ∈ G.support, (2*m)^(k+1) ≤ C * (4*m*Nat.card (G.neighborSet v))^k) ∧
    ∀ f g : Fin (k+1) → Fin (2*m), Function.Injective f → Function.Injective g →
      (∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) →
      (∀ i : Fin k, G.Adj (g i.castSucc) (g i.succ)) →
      f 0 = g 0 → f (Fin.last k) = g (Fin.last k) →
      ∃ i j : Fin (k+1), f i = g j ∧ ¬ ((i = 0 ∧ j = 0) ∨
        (i = Fin.last k ∧ j = Fin.last k))

/-- It suffices to construct at even orders. Deleting a minimum-degree vertex controls the intervening odd order. -/
def H3 : Prop := ∀ k n : ℕ, 3 ≤ n → extremalNumber (n+1) (cycleGraph (2*k)) ≤
    2 * extremalNumber n (cycleGraph (2*k))

theorem main : H1 → H2 → H3 → OMA.R_Erdos572_erdos_572_R1_H3_R1.H2 := by
  classical
  intro path build del k hk
  obtain ⟨C,N,hC,build⟩ := build k hk
  refine ⟨C * 2^k, max 3 (2*N), Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  intro n hn
  let m := (n+1)/2
  have hm : N ≤ m := by dsimp [m]; omega
  have heven : 2*m = n ∨ 2*m = n+1 := by dsimp [m]; omega
  obtain ⟨G,A,_,_,hedge,_,hpaths⟩ := build m hm
  have hf := path k (2*m) (by omega) G hpaths
  have hbound := card_edgeFinset_le_extremalNumber hf
  rw [Fintype.card_fin, edgeFinset_card, ← Nat.card_eq_fintype_card] at hbound
  have hcomp : Nat.card G.edgeSet ≤ 2 * extremalNumber n (cycleGraph (2*k)) := by
    apply hbound.trans
    rcases heven with h | h <;> rw [h]
    · omega
    · exact del k n (by omega)
  calc
    n^(k+1) ≤ (2*m)^(k+1) := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := hedge
    _ ≤ C * (2 * extremalNumber n (cycleGraph (2*k)))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcomp _)
    _ = _ := by rw [mul_pow, Nat.mul_assoc]

end OMA.R_Erdos572_erdos_572_R1_H3_R1_H2_R1
