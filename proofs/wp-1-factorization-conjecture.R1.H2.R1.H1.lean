import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1

/-!
# König's line colouring theorem for regular bipartite graphs

We prove that every `k`-regular bipartite (2-colourable) finite simple graph has a proper edge
colouring with `k` colours. Hall's theorem (applied to the neighbourhood map, where double
counting of edges gives `k |S| ≤ k |N(S)|`) yields a permutation `σ` with every `v` adjacent to
`σ v`; using the bipartition we turn `σ` into a perfect matching `μ` (`μ = σ` on one side and
`σ⁻¹` on the other). Removing `μ` leaves a `(k-1)`-regular bipartite graph, which is coloured by
induction on `k`; the matching receives the new colour. Connectivity and the numeric hypotheses
of the step are not used.
-/

namespace KonigStep

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem hall_perm (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k)
    (hreg : ∀ v, (Finset.univ.filter (G.Adj v)).card = k) :
    ∃ σ : Equiv.Perm V, ∀ v, G.Adj v (σ v) := by
  obtain ⟨f, hfi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun v => Finset.univ.filter (G.Adj v))).1 (by
      intro s
      have h := Finset.card_mul_le_card_mul (r := G.Adj) (s := s)
        (t := s.biUnion (fun v => Finset.univ.filter (G.Adj v))) (m := k) (n := k) ?_ ?_
      · exact Nat.le_of_mul_le_mul_right h hk
      · intro a ha
        apply le_of_eq
        rw [← hreg a]
        congr 1
        ext w
        simp only [Finset.mem_bipartiteAbove, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨⟨a, ha, h⟩, h⟩, fun h => h.2⟩
      · intro b _
        rw [← hreg b]
        apply Finset.card_le_card
        intro w
        simp only [Finset.mem_bipartiteBelow, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => h.2.symm)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), fun v => ?_⟩
  have := hf v
  simpa using this

theorem fin2 : ∀ a b : Fin 2, a ≠ 0 → b ≠ a → b = 0 := by decide

theorem matching (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.Coloring (Fin 2)) (k : ℕ)
    (hk : 0 < k) (hreg : ∀ v, (Finset.univ.filter (G.Adj v)).card = k) :
    ∃ μ : V → V, (∀ v, μ (μ v) = v) ∧ ∀ v, G.Adj v (μ v) := by
  obtain ⟨σ, hσ⟩ := hall_perm G k hk hreg
  have hσ' : ∀ v, G.Adj (σ.symm v) v := fun v => by simpa using hσ (σ.symm v)
  refine ⟨fun v => if C v = 0 then σ v else σ.symm v, fun v => ?_, fun v => ?_⟩
  · by_cases hv : C v = 0
    · have h1 : C (σ v) ≠ 0 := fun h => C.valid (hσ v) (hv.trans h.symm)
      simp [hv, h1]
    · have h1 : C (σ.symm v) = 0 := fin2 _ _ hv (C.valid (hσ' v))
      simp [hv, h1]
  · by_cases hv : C v = 0
    · simp [hv, hσ v]
    · simp [hv, (hσ' v).symm]

/-- `G` with the edges of the involution `μ` removed. -/
def removeM (G : SimpleGraph V) (μ : V → V) (hμ : ∀ v, μ (μ v) = v) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ y ≠ μ x
  symm := ⟨fun x y h => ⟨h.1.symm, fun e => h.2 (by rw [e, hμ])⟩⟩
  loopless := ⟨fun x h => G.irrefl h.1⟩

open Classical in
theorem konig_nat : ∀ (k : ℕ) (G : SimpleGraph V), G.Colorable 2 →
    (∀ v, (Finset.univ.filter (G.Adj v)).card = k) →
    ∃ c : V → V → ℕ, (∀ x y, c x y = c y x) ∧ (∀ x y, G.Adj x y → c x y < k) ∧
      ∀ v y z, G.Adj v y → G.Adj v z → c v y = c v z → y = z := by
  intro k
  induction k with
  | zero =>
    intro G _ hreg
    have hno : ∀ x y, ¬ G.Adj x y := fun x y h => by
      have hy : y ∈ Finset.univ.filter (G.Adj x) := by simp [h]
      rw [Finset.card_eq_zero.1 (hreg x)] at hy
      simp at hy
    exact ⟨fun _ _ => 0, fun _ _ => rfl, fun x y h => (hno x y h).elim,
      fun v y _ hy _ _ => (hno v y hy).elim⟩
  | succ k ih =>
    intro G hG hreg
    obtain ⟨C⟩ := hG
    obtain ⟨μ, hμ, hμa⟩ := matching G C (k + 1) (by omega) hreg
    have hadj' : ∀ x y, (removeM G μ hμ).Adj x y ↔ G.Adj x y ∧ y ≠ μ x := fun _ _ => by simp [removeM]
    have hcol' : (removeM G μ hμ).Colorable 2 :=
      Colorable.mono_left (fun x y h => ((hadj' x y).1 h).1) ⟨C⟩
    have hreg' : ∀ v, (Finset.univ.filter ((removeM G μ hμ).Adj v)).card = k := by
      intro v
      have he : Finset.univ.filter ((removeM G μ hμ).Adj v) =
          (Finset.univ.filter (G.Adj v)).erase (μ v) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hadj']
        exact and_comm
      rw [he, Finset.card_erase_of_mem (by simp [hμa v]), hreg v]
      rfl
    obtain ⟨c', hs', hlt', hinj'⟩ := ih (removeM G μ hμ) hcol' hreg'
    have hsw : ∀ x y, (y = μ x) ↔ (x = μ y) :=
      fun x y => ⟨fun e => by rw [e, hμ], fun e => by rw [e, hμ]⟩
    refine ⟨fun x y => if y = μ x then k else c' x y, ?_, ?_, ?_⟩
    · intro x y
      dsimp only
      by_cases h : y = μ x
      · rw [if_pos h, if_pos ((hsw x y).1 h)]
      · rw [if_neg h, if_neg (mt (hsw x y).2 h), hs']
    · intro x y h
      dsimp only
      by_cases e : y = μ x
      · rw [if_pos e]; omega
      · rw [if_neg e]; have := hlt' x y ((hadj' x y).2 ⟨h, e⟩); omega
    · intro v y z hy hz he
      dsimp only at he
      by_cases ey : y = μ v <;> by_cases ez : z = μ v
      · rw [ey, ez]
      · rw [if_pos ey, if_neg ez] at he
        have := hlt' v z ((hadj' v z).2 ⟨hz, ez⟩); omega
      · rw [if_neg ey, if_pos ez] at he
        have := hlt' v y ((hadj' v y).2 ⟨hy, ey⟩); omega
      · rw [if_neg ey, if_neg ez] at he
        exact hinj' v y z ((hadj' v y).2 ⟨hy, ey⟩) ((hadj' v z).2 ⟨hz, ez⟩) he

end KonigStep

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 := by
  intro n k _ _ _ hk2 _ G _ hreg _ hcol
  classical
  obtain ⟨c, hs, hlt, hinj⟩ := KonigStep.konig_nat k G hcol (fun v => by
    have he : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
      ext w; simp
    have h2 := G.card_neighborFinset_eq_degree v
    rw [← he, hreg v] at h2
    convert h2)
  refine OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G
    (fun x y => if h : c x y < k then (⟨c x y, h⟩ : Fin k) else ⟨0, by omega⟩) ?_ ?_
  · intro x y; simp only [hs x y]
  · intro v y z hy hz e
    simp only [dif_pos (hlt v y hy), dif_pos (hlt v z hz), Fin.mk.injEq] at e
    exact hinj v y z hy hz e
