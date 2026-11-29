import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

open scoped Classical

-- Peel a vertex of degree below d from each induced subgraph. Each label
-- uses an edge, and a pair of endpoints can account for at most one label.
def H1 : Prop :=
  ∀ (V G L : Finset (Fin 3 → ℝ)) (J : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop)
    (d : ℝ), 0 < d → G ⊆ V →
    (∀ w ∈ L, ∃ b ∈ G, ∃ c ∈ G, b ≠ c ∧ J w b ∧ J w c) →
    (∀ w ∈ L, ∀ z ∈ L, ∀ b ∈ G, ∀ c ∈ G,
      b ≠ c → J w b → J w c → J z b → J z c → w = z) →
    (∀ S ⊆ G, S.Nonempty → ∃ b ∈ S,
      ((S.filter fun c => b ≠ c ∧ ∃ w ∈ L, J w b ∧ J w c).card : ℝ) < d) →
    (L.card : ℝ) ≤ d * V.card

-- In any induced set of eligible points, find a point with few neighbors
-- joined to it by a four-point line. The degree scale is the ambient size.
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V A : Finset (Fin 3 → ℝ),
    let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
    let four := fun w => w ≠ 0 ∧ (V.filter (inc w)).card = 4
    let good := fun v : Fin 3 → ℝ =>
      (∀ i : Fin 3, v i ≠ 0 ∧ ∃ l, four l ∧ l i = 0 ∧ inc l v) ∧
      ∀ a ∈ A, a ≠ v ∧ ∃ l, four l ∧ inc l a ∧ inc l v
    N ≤ V.card → A ⊆ V → A.card = 2 →
    (∀ i : Fin 3, Pi.single i (1 : ℝ) ∈ V) →
    (∀ i : Fin 3, Pi.single i (1 : ℝ) ∉ A) →
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (inc w)).card ≤ 4) →
    ∀ S ⊆ V, S.Nonempty → (∀ v ∈ S, good v) → ∃ b ∈ S,
      ((S.filter fun c => b ≠ c ∧ ∃ w, four w ∧ inc w b ∧ inc w c).card : ℝ) <
        η * V.card

-- The annihilator of two projectively distinct points has dimension one.
def H3 : Prop :=
  let inc := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  ∀ b c w z, b ≠ 0 → c ≠ 0 → (∀ t : ℝ, b ≠ t • c) → z ≠ 0 →
    inc w b → inc w c → inc z b → inc z c → ∃ t : ℝ, w = t • z

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro peel sparse unique η hη
  obtain ⟨N,hN⟩ := sparse (η / 2) (half_pos hη)
  refine ⟨max N 1, ?_⟩
  intro V A L inc four hn ha hA he hea hnz hp hcap hl hw
  let good := fun v : Fin 3 → ℝ =>
      (∀ i : Fin 3, v i ≠ 0 ∧ ∃ l, four l ∧ l i = 0 ∧ inc l v) ∧
      ∀ a ∈ A, a ≠ v ∧ ∃ l, four l ∧ inc l a ∧ inc l v
  let G := V.filter good
  have sub : G ⊆ V := Finset.filter_subset _ _
  have pos : 0 < (V.card : ℝ) := by
    exact_mod_cast (show 0 < V.card by omega)
  have low := hN V A (by omega) ha hA he hea hnz hp hcap
  have bound := peel V G L inc (η / 2 * V.card) (mul_pos (half_pos hη) pos) sub
  have size : (L.card : ℝ) ≤ η / 2 * V.card * V.card := by
    apply bound
    · intro w hwL
      obtain ⟨_,b,hb,c,hc,hbc,hwb,hwc,h⟩ := hw w hwL
      exact ⟨b,Finset.mem_filter.mpr ⟨hb,h b (by simp)⟩,
        c,Finset.mem_filter.mpr ⟨hc,h c (by simp)⟩,hbc,hwb,hwc⟩
    · intro w hwL z hzL b hb c hc hbc wb wc zb zc
      obtain ⟨t,ht⟩ := unique b c w z (hnz b (sub hb)) (hnz c (sub hc))
        (hp b (sub hb) c (sub hc) hbc) (hw z hzL).1.1 wb wc zb zc
      exact Classical.byContradiction fun h => hl w hwL z hzL h t ht
    · intro S hS ne
      obtain ⟨b,hb,h⟩ := low S (hS.trans sub) ne
        (fun v hv => (Finset.mem_filter.mp (hS hv)).2)
      refine ⟨b,hb,lt_of_le_of_lt ?_ h⟩
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      apply Finset.monotone_filter_right
      rintro c _ ⟨hne,w,hwL,wb,wc⟩
      exact ⟨hne,w,(hw w hwL).1,wb,wc⟩
  calc
    _ ≤ _ := size
    _ < η * (V.card : ℝ) ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (half_lt_self hη) pos) pos

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
