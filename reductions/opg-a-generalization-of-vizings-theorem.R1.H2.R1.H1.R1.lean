import OMAReductions.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1

/-!
In a minimal uncolorable family, each triple conflicts with at least as many other triples as
there are colors. The three pairs of a triple account for all these conflicts. Consequently
at least two pairs occur in three or more triples. At codegree bound three, every pair of a
triple occurs at least twice and two pairs attain the bound.
-/

open private OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1.coloring_of_labels
  from OMAReductions.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1

namespace OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1_H1_R1

open Finset

/-- At codegree bound three, each triple has two saturated pairs and no private pair. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)),
    5 < Fintype.card V → (∀ e ∈ E, e.card = 3) →
    (∀ T : Finset V, T.card = 2 → (E.filter fun f => T ⊆ f).card ≤ 3) →
    (∀ e ∈ E, (∀ T ∈ e.powersetCard 2, 2 ≤ (E.filter fun f => T ⊆ f).card) ∧
      ∃ T ∈ e.powersetCard 2, ∃ U ∈ e.powersetCard 2, T ≠ U ∧
        (E.filter fun f => T ⊆ f).card = 3 ∧ (E.filter fun f => U ⊆ f).card = 3) →
    (¬ ∃ label : V → Fin 5, ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y) →
    ∃ c : Finset V → Fin 5, ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card = 2 → c e ≠ c f

/-- At higher codegree bounds, only families with many conflicts at every triple remain. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (E : Finset (Finset V)),
    4 ≤ r → r + 2 < Fintype.card V → (∀ e ∈ E, e.card = 3) →
    (∀ T : Finset V, T.card = 2 → (E.filter fun f => T ⊆ f).card ≤ r) →
    (∀ e ∈ E, r + 2 ≤ (E.filter fun f => f ≠ e ∧ (e ∩ f).card = 2).card) →
    (∀ e ∈ E, ∃ T ∈ e.powersetCard 2, ∃ U ∈ e.powersetCard 2, T ≠ U ∧
      3 ≤ (E.filter fun f => T ⊆ f).card ∧ 3 ≤ (E.filter fun f => U ⊆ f).card) →
    (¬ ∃ label : V → Fin (r + 2), ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y) →
    ∃ c : Finset V → Fin (r + 2), ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card = 2 → c e ≠ c f

section

variable {V : Type} [DecidableEq V]

private theorem extend_coloring {E : Finset (Finset V)} {e : Finset V} {k : ℕ}
    (hdeg : (E.filter fun f => f ≠ e ∧ (e ∩ f).card = 2).card < k)
    (hcolor : ∃ c : Finset V → Fin k, ∀ f ∈ E.erase e, ∀ g ∈ E.erase e,
      f ≠ g → (f ∩ g).card = 2 → c f ≠ c g) :
    ∃ c : Finset V → Fin k, ∀ f ∈ E, ∀ g ∈ E,
      f ≠ g → (f ∩ g).card = 2 → c f ≠ c g := by
  classical
  obtain ⟨c, hc⟩ := hcolor
  let used := (E.filter fun f => f ≠ e ∧ (e ∩ f).card = 2).image c
  have hused : used.card < (univ : Finset (Fin k)).card := by
    rw [card_fin]
    exact card_image_le.trans_lt hdeg
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card hused
  have avoids (f : Finset V) (hf : f ∈ E) (hne : f ≠ e) (hint : (e ∩ f).card = 2) :
      c f ≠ i := by
    intro heq
    exact hi (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, hne, hint⟩, heq⟩)
  refine ⟨fun f => if f = e then i else c f, ?_⟩
  intro f hf g hg hne hint
  by_cases hfe : f = e
  · subst f
    simpa [hne.symm] using (avoids g hg hne.symm hint).symm
  · by_cases hge : g = e
    · subst g
      simpa [hfe] using avoids f hf hfe (by rwa [inter_comm])
    · simpa [hfe, hge] using hc f (mem_erase.mpr ⟨hfe, hf⟩) g
        (mem_erase.mpr ⟨hge, hg⟩) hne hint

private theorem pair_profile {E : Finset (Finset V)} {e : Finset V} {r : ℕ}
    (he : e ∈ E) (hecard : e.card = 3)
    (hcode : ∀ T : Finset V, T.card = 2 → (E.filter fun f => T ⊆ f).card ≤ r)
    (hdeg : r + 2 ≤ (E.filter fun f => f ≠ e ∧ (e ∩ f).card = 2).card) :
    (∃ T ∈ e.powersetCard 2, ∃ U ∈ e.powersetCard 2, T ≠ U ∧
      3 ≤ (E.filter fun f => T ⊆ f).card ∧ 3 ≤ (E.filter fun f => U ⊆ f).card) ∧
    (r = 3 → ∀ T ∈ e.powersetCard 2, 2 ≤ (E.filter fun f => T ⊆ f).card) := by
  classical
  let pairs := e.powersetCard 2
  let through (T : Finset V) := (E.filter fun f => T ⊆ f).erase e
  have hcount (T : Finset V) (hT : T ∈ pairs) :
      (through T).card + 1 = (E.filter fun f => T ⊆ f).card :=
    card_erase_add_one (mem_filter.mpr ⟨he, (mem_powersetCard.mp hT).1⟩)
  have hbound (T : Finset V) (hT : T ∈ pairs) : (through T).card + 1 ≤ r :=
    (hcount T hT).trans_le (hcode T (mem_powersetCard.mp hT).2)
  have hsub : (E.filter fun f => f ≠ e ∧ (e ∩ f).card = 2) ⊆ pairs.biUnion through := by
    intro f hf
    obtain ⟨hf, hne, hint⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨e ∩ f, mem_powersetCard.mpr ⟨inter_subset_left, hint⟩,
      mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hf, inter_subset_right⟩⟩⟩
  have htotal : r + 2 ≤ ∑ T ∈ pairs, (through T).card :=
    hdeg.trans ((card_le_card hsub).trans card_biUnion_le)
  have hpairs : pairs.card = 3 := by simp [pairs, card_powersetCard, hecard]
  obtain ⟨a, b, c, hab, hac, hbc, hcases⟩ := card_eq_three.mp hpairs
  have ha : a ∈ pairs := by simp [hcases]
  have hb : b ∈ pairs := by simp [hcases]
  have hc : c ∈ pairs := by simp [hcases]
  have hsum : r + 2 ≤ (through a).card + ((through b).card + (through c).card) := by
    simpa [hcases, hab, hac, hbc, sum_insert] using htotal
  have hra := hbound a ha
  have hrb := hbound b hb
  have hrc := hbound c hc
  have hca := hcount a ha
  have hcb := hcount b hb
  have hcc := hcount c hc
  constructor
  · by_cases ha' : 2 ≤ (through a).card
    · by_cases hb' : 2 ≤ (through b).card
      · exact ⟨a, ha, b, hb, hab, by omega, by omega⟩
      · exact ⟨a, ha, c, hc, hac, by omega, by omega⟩
    · exact ⟨b, hb, c, hc, hbc, by omega, by omega⟩
  · intro hr T hT
    change T ∈ pairs at hT
    rw [hcases] at hT
    simp only [mem_insert, mem_singleton] at hT
    rcases hT with rfl | rfl | rfl <;> omega

end

theorem main : H1 → H2 → OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1.H1 := by
  classical
  intro small large V _ _ r E hr hV huniform hcode _
  let colorable (F : Finset (Finset V)) : Prop :=
    ∃ c : Finset V → Fin (r + 2), ∀ e ∈ F, ∀ f ∈ F, e ≠ f → (e ∩ f).card = 2 → c e ≠ c f
  change colorable E
  by_contra hE
  let bad := E.powerset.filter fun F => ¬ colorable F
  have hbad : bad.Nonempty := ⟨E, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hE⟩⟩
  obtain ⟨F, hF, hmin⟩ := exists_min_image bad card hbad
  obtain ⟨hFE, hFbad⟩ := mem_filter.mp hF
  have hsub : F ⊆ E := mem_powerset.mp hFE
  have hFuniform (e : Finset V) (he : e ∈ F) : e.card = 3 := huniform e (hsub he)
  have hFcode (T : Finset V) (hT : T.card = 2) : (F.filter fun f => T ⊆ f).card ≤ r :=
    (card_le_card (filter_subset_filter _ hsub)).trans (hcode T hT)
  have hFdeg (e : Finset V) (he : e ∈ F) :
      r + 2 ≤ (F.filter fun f => f ≠ e ∧ (e ∩ f).card = 2).card := by
    by_contra! hlt
    have hsmaller : colorable (F.erase e) := by
      by_contra hbadErase
      have hmem : F.erase e ∈ bad := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset e F).trans hsub), hbadErase⟩
      have hle := hmin _ hmem
      have hstrict := card_erase_add_one he
      omega
    exact hFbad (extend_coloring hlt hsmaller)
  have hFlabel : ¬ ∃ label : V → Fin (r + 2), ∀ x y,
      (∃ e ∈ F, ∃ f ∈ F, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y := by
    intro hlabel
    apply hFbad
    exact OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1.coloring_of_labels 3 r F
      (by decide) (by omega) hFuniform hlabel
  have hprofile (e : Finset V) (he : e ∈ F) :=
    pair_profile he (hFuniform e he) hFcode (hFdeg e he)
  apply hFbad
  rcases Nat.eq_or_lt_of_le hr with hthree | hlarge
  · subst r
    apply small V F hV hFuniform hFcode ?_ hFlabel
    intro e he
    obtain ⟨⟨T, hT, U, hU, hne, ha, hb⟩, hall⟩ := hprofile e he
    exact ⟨hall rfl, T, hT, U, hU, hne,
      le_antisymm (hFcode T (mem_powersetCard.mp hT).2) ha,
      le_antisymm (hFcode U (mem_powersetCard.mp hU).2) hb⟩
  · exact large V r F (by omega) hV hFuniform hFcode hFdeg
      (fun e he => (hprofile e he).1) hFlabel

end OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1_H1_R1
