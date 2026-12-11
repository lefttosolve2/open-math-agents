import OMAStatements.S_mo_500021

-- Reduction mo-500021.R1 of A problem on difference between consecutive Ramsey numbers
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_500021_R1

open SimpleGraph Finset
open OMA.S_mo_500021 (R)

private def IsGraphRamsey (n s t : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree s ∧ Gᶜ.CliqueFree t)

-- Adapted from FormalConjectures.Wikipedia.RamseyNumbers.IsGraphRamsey.succ.
private lemma ramsey_succ (n s t : ℕ) :
    IsGraphRamsey n s t → IsGraphRamsey (n + 1) s t := by
  intro h G ⟨hG, hGc⟩
  let e : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
  let emb := Embedding.comap e G
  exact h (G.comap e) ⟨CliqueFree.comap emb.isContained hG,
    CliqueFree.comap (Embedding.complEquiv emb).isContained hGc⟩

private theorem ramsey_sInf (s t : ℕ) : R s t = sInf {n | IsGraphRamsey n s t} := by
  simp only [R, IsGraphRamsey, not_and_or]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L16-L19 (via LTS Wiki)
private lemma twoRamsey (l : ℕ) : IsGraphRamsey l 2 l := fun G ⟨hg, hc⟩ => by
  rw [cliqueFree_two] at hg
  subst G
  exact hc univ ⟨fun _ _ _ _ h => by simpa using h, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L21-L32 (via LTS Wiki)
private lemma degree_lt {n k l r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hR : IsGraphRamsey r k l) (hG : G.CliqueFree (k + 1)) (hGc : Gᶜ.CliqueFree l)
    (v : Fin n) : G.degree v < r := by
  classical
  by_contra! h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (s := G.neighborFinset v) (α := Fin r) (by simpa using h)
  exact hR (G.comap e) ⟨fun s hs => hG (insert v (s.map e)) <|
    (IsNClique.mono (map_comap_le e G) hs.map).insert fun w hw => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hw
      exact (G.mem_neighborFinset v _).mp (he ⟨i, rfl⟩),
    CliqueFree.comap (Embedding.complEquiv (Embedding.comap e G)).isContained hGc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L34-L39 (via LTS Wiki)
private lemma nonneighbors_lt {n k l r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hR : IsGraphRamsey r l k) (hG : G.CliqueFree k) (hGc : Gᶜ.CliqueFree (l + 1))
    (v : Fin n) : n - 1 - G.degree v < r := by
  classical
  have h := degree_lt Gᶜ hR hGc (by simpa using hG) v
  simpa [degree_compl] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L41-L45 (via LTS Wiki)
private lemma r33 : IsGraphRamsey 6 3 3 := fun G ⟨hG, hGc⟩ => by
  classical
  have hd := degree_lt G (twoRamsey 3) hG hGc 0
  have hn := nonneighbors_lt G (twoRamsey 3) hG hGc 0
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L47-L55 (via LTS Wiki)
private lemma r34 : IsGraphRamsey 9 3 4 := fun G ⟨hG, hGc⟩ => by
  classical
  have hd (v : Fin 9) : G.degree v = 3 := by
    have hu := degree_lt G (twoRamsey 4) hG hGc v
    have hn := nonneighbors_lt G r33 hG hGc v
    omega
  have hs := G.sum_degrees_eq_twice_card_edges
  simp [hd] at hs
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L57-L61 (via LTS Wiki)
private lemma r44_upper : IsGraphRamsey 18 4 4 := fun G ⟨hG, hGc⟩ => by
  classical
  have hd := degree_lt G r34 hG hGc 0
  have hn := nonneighbors_lt G r34 hG hGc 0
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L63-L64 (via LTS Wiki)
private abbrev paley : SimpleGraph (Fin 17) :=
  circulantGraph {1, 2, 4, 8, 9, 13, 15, 16}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L66-L71 (via LTS Wiki)
private lemma cliqueFree_of_four_sets (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (h : ((univ : Finset (Fin 17)).powersetCard 4).filter
      (G.IsNClique 4) = ∅) : G.CliqueFree 4 := by
  intro s hs
  exact (filter_eq_empty_iff.mp h)
    (mem_powersetCard.mpr ⟨subset_univ _, hs.card_eq⟩) hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e78bbc5f24cc5842d9a0745fd3298bac1f50229/proofs/RamseyNumbers.ramsey_number_four_four.lean#L73-L77 (via LTS Wiki)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma r44_lower : ¬ IsGraphRamsey 17 4 4 := fun h => h paley
  ⟨cliqueFree_of_four_sets paley (by decide +kernel),
   cliqueFree_of_four_sets paleyᶜ (by decide +kernel)⟩

private lemma r_two_four : R 2 4 = 4 := by
  rw [ramsey_sInf]
  refine IsLeast.csInf_eq ⟨twoRamsey 4, ?_⟩
  intro n hn
  by_contra! h
  exact hn (⊥ : SimpleGraph (Fin n))
    ⟨cliqueFree_bot (by decide), cliqueFree_of_card_lt (by simpa using h)⟩

private lemma r_four_four : R 4 4 = 18 := by
  rw [ramsey_sInf]
  refine IsLeast.csInf_eq ⟨r44_upper, ?_⟩
  intro n hn
  by_contra! h
  exact r44_lower (monotone_nat_of_le_succ (f := fun m => IsGraphRamsey m 4 4)
    (fun m => ramsey_succ m 4 4) (show n ≤ 17 by omega) hn)

private lemma gap_four : (R 3 4 : ℤ) - R 2 4 ≤ (R 4 4 : ℤ) - R 3 4 := by
  have h : R 3 4 ≤ 9 := by
    rw [ramsey_sInf]
    exact Nat.sInf_le r34
  rw [r_two_four, r_four_four]
  omega

/-- Adjacent gaps whose larger clique size is strictly below the diagonal. -/
def H1 : Prop := ∀ k t : ℕ, 3 ≤ k → k + 1 < t →
  (R k t : ℤ) - R (k - 1) t ≤ (R (k + 1) t : ℤ) - R k t

/-- The last adjacent-gap comparison, at the diagonal, after the case `t = 4`. -/
def H2 : Prop := ∀ t : ℕ, 5 ≤ t →
  (R (t - 1) t : ℤ) - R (t - 2) t ≤ (R t t : ℤ) - R (t - 1) t

theorem main : H1 → H2 → type_of% @OMA.S_mo_500021.main := by
  intro h₁ h₂ a b t ha hab
  have adjacent (k : ℕ) (hk : 3 ≤ k) (ht : k + 1 ≤ t) :
      (R k t : ℤ) - R (k - 1) t ≤ (R (k + 1) t : ℤ) - R k t := by
    by_cases h : k + 1 < t
    · exact h₁ k t hk h
    have hEq : t = k + 1 := by omega
    by_cases ht' : 5 ≤ t
    · have hprev : t - 2 = k - 1 := by omega
      have hcur : t - 1 = k := by omega
      simpa only [hprev, hcur, ← hEq] using h₂ t ht'
    · have hk' : k = 3 := by omega
      have ht'' : t = 4 := by omega
      subst k
      subst t
      exact gap_four
  induction b, hab using Nat.le_induction with
  | base => exact adjacent a ha
  | succ k hak ih =>
      intro hk
      have hstep := adjacent (k + 1) (by omega) hk
      exact (ih (by omega)).trans (by simpa only [Nat.add_sub_cancel] using hstep)

end OMA.R_mo_500021_R1
