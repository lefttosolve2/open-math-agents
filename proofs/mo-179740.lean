import OMAStatements.S_mo_179740
import Mathlib

-- Problem: mo-179740
-- Upstream: https://mathoverflow.net/questions/179740
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_179740

open OMA.S_mo_179740

section General

variable {L : Type} [DistribLattice L] [BoundedOrder L]

theorem split_left {k : ℕ} {c : Fin k → L} (hc : IsOrthogonalDecomp c) (x : L) :
    Finset.univ.sup (fun i => x ⊓ c i) = x := by
  rw [← Finset.sup_inf_distrib_left, hc.1, inf_top_eq]

theorem split_right {k : ℕ} {c : Fin k → L} (hc : IsOrthogonalDecomp c)
    (y : Fin k → L) (hy : ∀ i, y i ≤ c i) (j : Fin k) :
    (Finset.univ.sup y) ⊓ c j = y j := by
  rw [Finset.sup_inf_distrib_right]
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_cases h : i = j
    · subst i
      exact inf_le_left
    · have H : y i ⊓ c j ≤ c i ⊓ c j := inf_le_inf_right _ (hy i)
      rw [hc.2 i j h] at H
      exact H.trans bot_le
  · exact Finset.le_sup_of_le (Finset.mem_univ j) (le_inf le_rfl (hy j))

theorem sup_component {ι : Type} (s : Finset ι) (f : ι → L)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⊓ f j = ⊥)
    (h : IsFactorIndecomposable (s.sup f)) :
    ∃ i ∈ s, f i = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (h.1 Finset.sup_empty).elim
  | @insert i s hi ih =>
    have hd : f i ⊓ s.sup f = ⊥ := by
      rw [Finset.sup_inf_distrib_left, Finset.sup_eq_bot_iff]
      intro j hj
      exact hs i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))
    rw [Finset.sup_insert] at h ⊢
    rcases h.2 _ _ rfl hd with hbot | hbot
    · rw [hbot, bot_sup_eq] at h ⊢
      obtain ⟨j, hj, hfj⟩ := ih
        (fun j hj k hk => hs j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)) h
      exact ⟨j, Finset.mem_insert_of_mem hj, hfj⟩
    · exact ⟨i, Finset.mem_insert_self .., by rw [hbot, sup_bot_eq]⟩

theorem below_component {k : ℕ} {c : Fin k → L} (hc : IsOrthogonalDecomp c)
    {x : L} (hx : IsFactorIndecomposable x) : ∃ i, x ≤ c i := by
  have hsup := split_left hc x
  obtain ⟨i, _, hi⟩ := sup_component Finset.univ (fun i => x ⊓ c i)
    (by
      intro i _ j _ hij
      apply le_antisymm _ bot_le
      calc
        (x ⊓ c i) ⊓ (x ⊓ c j) ≤ c i ⊓ c j := inf_le_inf inf_le_right inf_le_right
        _ = ⊥ := hc.2 i j hij)
    (hsup.symm ▸ hx)
  rw [hsup] at hi
  exact ⟨i, hi ▸ inf_le_right⟩

theorem orth_unique {k : ℕ} {c : Fin k → L} (hc : IsOrthogonalDecomp c)
    {x : L} (hx : x ≠ ⊥) {i j : Fin k} (hi : x ≤ c i) (hj : x ≤ c j) :
    i = j := by
  by_contra hn
  apply hx
  exact le_bot_iff.mp ((le_inf hi hj).trans_eq (hc.2 i j hn))

theorem match_component {k m : ℕ} {a : Fin k → L} {b : Fin m → L}
    (ha : IsOrthogonalDecomp a) (ha' : ∀ i, IsFactorIndecomposable (a i))
    (hb : IsOrthogonalDecomp b) (hb' : ∀ i, IsFactorIndecomposable (b i))
    (i : Fin k) : ∃ j, b j = a i := by
  obtain ⟨j, hij⟩ := below_component hb (ha' i)
  obtain ⟨l, hjl⟩ := below_component ha (hb' j)
  have hil : i = l := orth_unique ha (ha' i).1 le_rfl (hij.trans hjl)
  subst l
  exact ⟨j, le_antisymm hjl hij⟩

theorem unique_factors {k m : ℕ} (a : Fin k → L) (b : Fin m → L)
    (ha : IsOrthogonalDecomp a) (ha' : ∀ i, IsFactorIndecomposable (a i))
    (hb : IsOrthogonalDecomp b) (hb' : ∀ j, IsFactorIndecomposable (b j)) :
    ∃ e : Fin k ≃ Fin m, ∀ i, b (e i) = a i := by
  classical
  choose f hf using match_component ha ha' hb hb'
  choose g hg using match_component hb hb' ha ha'
  have hinj : Function.Injective f := by
    intro i j h
    have he : a i = a j := (hf i).symm.trans ((congrArg b h).trans (hf j))
    exact orth_unique ha (ha' i).1 le_rfl he.le
  have hsurj : Function.Surjective f := by
    intro j
    refine ⟨g j, ?_⟩
    have he : b (f (g j)) = b j := (hf (g j)).trans (hg j)
    exact orth_unique hb (hb' j).1 he.ge le_rfl
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

theorem complemented_component {k : ℕ} {c : Fin k → L} (hc : IsOrthogonalDecomp c)
    (i : Fin k) : OMA.S_mo_179740.IsComplemented (c i) := by
  classical
  refine ⟨(Finset.univ.erase i).sup c, ?_, ?_⟩
  · rw [Finset.sup_inf_distrib_left, Finset.sup_eq_bot_iff]
    intro j hj
    exact hc.2 i j (Ne.symm (Finset.mem_erase.mp hj).1)
  · rw [← Finset.sup_insert, Finset.insert_erase (Finset.mem_univ i), hc.1]

theorem exists_factor_finset [Fintype L] [DecidableEq L] (x : L) :
    ∃ s : Finset L, s.sup id = x ∧ (∀ a ∈ s, IsFactorIndecomposable a) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ⊓ b = ⊥) := by
  classical
  apply WellFoundedLT.induction x
  intro x ih
  by_cases hbot : x = ⊥
  · exact ⟨∅, by simp [hbot]⟩
  by_cases hx : IsFactorIndecomposable x
  · refine ⟨{x}, by simp, ?_, ?_⟩
    · simpa using hx
    · simp
  have hsplit : ∃ a b : L, a ⊔ b = x ∧ a ⊓ b = ⊥ ∧ a ≠ ⊥ ∧ b ≠ ⊥ := by
    unfold IsFactorIndecomposable at hx
    push Not at hx
    exact hx hbot
  obtain ⟨a, b, hab, hd, ha, hb⟩ := hsplit
  have ha_le : a ≤ x := hab ▸ le_sup_left
  have hb_le : b ≤ x := hab ▸ le_sup_right
  have ha_lt : a < x := lt_of_le_of_ne ha_le (fun h => hb (by
    have H : b ≤ a := h ▸ hb_le
    rwa [inf_eq_right.mpr H] at hd))
  have hb_lt : b < x := lt_of_le_of_ne hb_le (fun h => ha (by
    have H : a ≤ b := h ▸ ha_le
    rwa [inf_eq_left.mpr H] at hd))
  obtain ⟨s, hs, hsI, hsO⟩ := ih a ha_lt
  obtain ⟨t, ht, htI, htO⟩ := ih b hb_lt
  have hcross : ∀ u ∈ s, ∀ v ∈ t, u ⊓ v = ⊥ := by
    intro u hu v hv
    have hu' : u ≤ a := hs ▸ Finset.le_sup (f := id) hu
    have hv' : v ≤ b := ht ▸ Finset.le_sup (f := id) hv
    exact le_bot_iff.mp ((inf_le_inf hu' hv').trans_eq hd)
  refine ⟨s ∪ t, by rw [Finset.sup_union, hs, ht, hab], ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hsI u hu
    · exact htI u hu
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hsO u hu v hv huv
    · exact hcross u hu v hv
    · rw [inf_comm]
      exact hcross v hv u hu
    · exact htO u hu v hv huv

theorem exists_factors [Fintype L] [DecidableEq L] :
    ∃ (k : ℕ) (a : Fin k → L), IsOrthogonalDecomp a ∧
      ∀ i, OMA.S_mo_179740.IsComplemented (a i) ∧ IsFactorIndecomposable (a i) := by
  classical
  obtain ⟨s, hs, hI, hO⟩ := exists_factor_finset (⊤ : L)
  let e := (Fintype.equivFin ↥s).symm
  let a : Fin (Fintype.card ↥s) → L := fun i => (e i).val
  have ha : IsOrthogonalDecomp a := by
    constructor
    · apply top_unique
      rw [← hs]
      apply Finset.sup_le
      intro x hx
      have he := e.apply_symm_apply ⟨x, hx⟩
      exact Finset.le_sup_of_le (Finset.mem_univ (e.symm ⟨x, hx⟩)) (by simp [a, he])
    · intro i j hij
      apply hO _ (e i).property _ (e j).property
      intro h
      apply hij
      exact e.injective (Subtype.ext h)
  exact ⟨_, a, ha, fun i => ⟨complemented_component ha i, hI _ (e i).property⟩⟩

theorem join_irred_iff {a : L} : IsJoinIrred a ↔ SupIrred a := by
  simp only [IsJoinIrred, SupIrred, isMin_iff_eq_bot]
  constructor
  · rintro ⟨h, H⟩
    exact ⟨h, fun {b c} he => (H b c he).imp Eq.symm Eq.symm⟩
  · rintro ⟨h, H⟩
    exact ⟨h, fun _ _ he => (H he).imp Eq.symm Eq.symm⟩

theorem exists_irred_decomp [Fintype L] [DecidableEq L] (x : L) :
    ∃ S : Finset L, IsIrredJoinDecomp x S := by
  classical
  obtain ⟨s, hs, hI⟩ := exists_supIrred_decomposition x
  have h : ∃ n : ℕ, ∃ t : Finset L, t.card = n ∧ t.sup id = x ∧
      ∀ a ∈ t, IsJoinIrred a :=
    ⟨s.card, s, rfl, hs, fun a ha => join_irred_iff.mpr (hI ha)⟩
  obtain ⟨t, he, ht, htI⟩ := Nat.find_spec h
  refine ⟨t, htI, ht, ?_⟩
  intro a ha hsup
  have hcard := Finset.card_erase_lt_of_mem ha
  have hmin := Nat.find_min' h (m := (t.erase a).card)
    ⟨t.erase a, rfl, hsup, fun b hb => htI b (Finset.mem_of_mem_erase hb)⟩
  omega

theorem irred_incomparable [DecidableEq L] {x : L} {s : Finset L}
    (hs : IsIrredJoinDecomp x s) {a b : L} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≤ b) : a = b := by
  by_contra hn
  apply hs.2.2 a ha
  apply le_antisymm
  · rw [← hs.2.1]
    exact Finset.sup_mono (Finset.erase_subset _ _)
  · rw [← hs.2.1]
    apply Finset.sup_le
    intro c hc
    by_cases he : c = a
    · subst c
      exact Finset.le_sup_of_le (Finset.mem_erase.mpr ⟨Ne.symm hn, hb⟩) hab
    · exact Finset.le_sup (Finset.mem_erase.mpr ⟨he, hc⟩)

theorem irred_subset [DecidableEq L] {x : L} {s t : Finset L}
    (hs : IsIrredJoinDecomp x s) (ht : IsIrredJoinDecomp x t) : s ⊆ t := by
  intro a ha
  have ha_le : a ≤ x := hs.2.1 ▸ Finset.le_sup (f := id) ha
  rw [← ht.2.1] at ha_le
  obtain ⟨b, hb, hab⟩ := (join_irred_iff.mp (hs.1 a ha)).supPrime.le_finset_sup.mp ha_le
  have hb_le : b ≤ x := ht.2.1 ▸ Finset.le_sup (f := id) hb
  rw [← hs.2.1] at hb_le
  obtain ⟨c, hc, hbc⟩ := (join_irred_iff.mp (ht.1 b hb)).supPrime.le_finset_sup.mp hb_le
  have he : a = c := irred_incomparable hs ha hc (hab.trans hbc)
  have hab' : a = b := le_antisymm hab (he.symm ▸ hbc)
  exact hab'.symm ▸ hb

end General

open DiamondM3

theorem diamond_mod : OMA.S_mo_179740.IsModularLattice DiamondM3 := by
  intro a b c h
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem diamond_atom (x : DiamondM3) (hx : x = e1 ∨ x = e2 ∨ x = e3) :
    OMA.S_mo_179740.IsComplemented x ∧ IsFactorIndecomposable x := by
  rcases hx with rfl | rfl | rfl
  · refine ⟨⟨e2, rfl, rfl⟩, ?_⟩
    refine ⟨by decide, ?_⟩
    intro b c hs hd
    cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  · refine ⟨⟨e1, rfl, rfl⟩, ?_⟩
    refine ⟨by decide, ?_⟩
    intro b c hs hd
    cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  · refine ⟨⟨e1, rfl, rfl⟩, ?_⟩
    refine ⟨by decide, ?_⟩
    intro b c hs hd
    cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction

def da : Fin 2 → DiamondM3 := ![e1, e2]
def db : Fin 2 → DiamondM3 := ![e1, e3]

theorem diamond_da : IsOrthogonalDecomp da := by
  constructor
  · rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem diamond_db : IsOrthogonalDecomp db := by
  constructor
  · rfl
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

end OMA.Aux_mo_179740

theorem OMA.solution : type_of% @OMA.S_mo_179740.main := by
  classical
  open OMA.S_mo_179740 OMA.Aux_mo_179740 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L _ _ k c hc
    exact ⟨split_left hc, fun y hy => split_right hc y hy⟩
  · intro L _ _ _ _
    exact ⟨exists_factors, fun {k m} a b => unique_factors a b⟩
  · intro L _ _ _ _ x
    exact ⟨exists_irred_decomp x, fun s t hs ht =>
      Finset.Subset.antisymm (irred_subset hs ht) (irred_subset ht hs)⟩
  · refine ⟨diamond_mod, by decide, da, db, diamond_da, ?_, diamond_db, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact diamond_atom _ (Or.inl rfl)
      · exact diamond_atom _ (Or.inr (Or.inl rfl))
    · intro i
      fin_cases i
      · exact diamond_atom _ (Or.inl rfl)
      · exact diamond_atom _ (Or.inr (Or.inr rfl))
    · rintro ⟨e, he⟩
      have h := he 1
      generalize e (1 : Fin 2) = j at h
      fin_cases j <;> contradiction
