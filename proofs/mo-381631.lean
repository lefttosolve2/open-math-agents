import OMAStatements.S_mo_381631
import Mathlib

open OMA.S_mo_381631

def mkG (A : Fin 5 → Fin 5 → Bool) : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun u v => A u v = true)

lemma hd (A : Fin 5 → Fin 5 → Bool) (d : Fin 5 → ℕ)
    (h : ∀ v, (Finset.univ.filter fun w => v ≠ w ∧ (A v w = true ∨ A w v = true)).card = d v) :
    HasDegrees (mkG A) d :=
  fun v => ⟨_, fun w => by simp [mkG, SimpleGraph.fromRel_adj], h v⟩

lemma iso {G : SimpleGraph (Fin 5)} {d : Fin 5 → ℕ} (h : HasDegrees G d) (v : Fin 5) (h0 : d v = 0) :
    ∀ w, ¬ G.Adj v w := by
  obtain ⟨s, hs, hc⟩ := h v
  rw [h0, Finset.card_eq_zero] at hc
  intro w hw
  have := (hs w).mpr hw
  rw [hc] at this
  exact Finset.notMem_empty _ this

lemma full {G : SimpleGraph (Fin 5)} {d : Fin 5 → ℕ} (h : HasDegrees G d) (v : Fin 5)
    (T : Finset (Fin 5)) (hT : ∀ w, G.Adj v w → w ∈ T) (hc : T.card ≤ d v) : ∀ w ∈ T, G.Adj v w := by
  obtain ⟨s, hs, hsc⟩ := h v
  have hsub : s ⊆ T := fun w hw => hT w ((hs w).mp hw)
  have heq : s = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro w hw
  rw [← heq] at hw
  exact (hs w).mp hw

def tabA : Fin 5 → Fin 5 → Bool := fun u v => decide ((u.val, v.val) ∈ [(0,1),(1,0),(1,2),(2,1)])
def tabB : Fin 5 → Fin 5 → Bool := fun u v =>
  decide ((u.val, v.val) ∈ [(0,1),(1,0),(0,3),(3,0),(0,4),(4,0),(3,4),(4,3)])
def tabC : Fin 5 → Fin 5 → Bool := fun u v =>
  decide ((u.val, v.val) ∈ [(0,1),(1,0),(0,2),(2,0),(0,3),(3,0),(0,4),(4,0),(1,3),(3,1),(1,4),(4,1)])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381631.main) := by
  intro H
  obtain ⟨Ga, Gb, hdisj, ha, hb⟩ := H 5 ![1, 2, 1, 0, 0] ![3, 1, 0, 2, 2]
    ⟨_, hd tabA _ (by decide)⟩
    ⟨_, hd tabB _ (by decide)⟩
    ⟨_, hd tabC _ (by decide)⟩
  have i3 := iso ha 3 rfl
  have i4 := iso ha 4 rfl
  have hA : Ga.Adj 1 0 := by
    refine full ha 1 {0, 2} ?_ (by decide) 0 (by decide)
    intro w hw
    fin_cases w
    · decide
    · exact absurd hw (SimpleGraph.irrefl _)
    · decide
    · exact absurd hw.symm (i3 1)
    · exact absurd hw.symm (i4 1)
  have j2 := iso hb 2 rfl
  have hB : Gb.Adj 0 1 := by
    refine full hb 0 {1, 3, 4} ?_ (by decide) 1 (by decide)
    intro w hw
    fin_cases w
    · exact absurd hw (SimpleGraph.irrefl _)
    · decide
    · exact absurd hw.symm (j2 0)
    · decide
    · decide
  exact (hdisj.le_bot ⟨hA.symm, hB⟩ : (⊥ : SimpleGraph (Fin 5)).Adj 0 1)
