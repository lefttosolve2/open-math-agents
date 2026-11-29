import OMAStatements.S_mo_261348
import Mathlib

namespace OMA.Proof_mo_261348

open OMA.S_mo_261348

private def L5 : Finset (Finset (Fin 5)) :=
  (Finset.univ.filter (fun e : Finset (Fin 5) => e.card = 2)).erase ({0, 1} : Finset (Fin 5))

private lemma L5_linear : IsLinearHypergraph L5 := by
  constructor
  · intro e he
    have h2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2
    omega
  · intro e₁ he₁ e₂ he₂ hne
    have h1 : e₁.card = 2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he₁)).2
    have h2 : e₂.card = 2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he₂)).2
    by_contra hgt
    have hge : 2 ≤ (e₁ ∩ e₂).card := by omega
    have heq1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : e₁ ∩ e₂ = e₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (heq1.symm.trans heq2)

private lemma L5_card : L5.card = 9 := by decide

private def col5 (e : Finset (Fin 5)) : Fin 5 :=
  (∑ x ∈ e, x)

private lemma L5_colorable : (assocGraph L5).Colorable 5 := by
  refine ⟨⟨fun v => col5 v.1, ?_⟩⟩
  have hcheck : ∀ e₁ ∈ L5, ∀ e₂ ∈ L5, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col5 e₁ ≠ col5 e₂ := by
    decide
  intro v w hvw
  simp only [assocGraph, SimpleGraph.fromRel_adj] at hvw
  rcases hvw with ⟨hne, h | h⟩
  · exact hcheck v.1 v.2 w.1 w.2 (fun h1 => hne (Subtype.ext h1)) h
  · exact hcheck v.1 v.2 w.1 w.2 (fun h1 => hne (Subtype.ext h1)) (by rwa [Finset.inter_comm])

private lemma L5_not_four_colorable : ¬ (assocGraph L5).Colorable 4 := by
  rintro ⟨c⟩
  have hclass_le2 : ∀ k : Fin 4, (Finset.univ.filter (fun v : L5 => c v = k)).card ≤ 2 := by
    intro k
    let C : Finset L5 := Finset.univ.filter (fun v : L5 => c v = k)
    have hdisj : (C : Set L5).PairwiseDisjoint (fun v : L5 => v.1) := by
      intro v hv w hw hne
      change Disjoint v.1 w.1
      rw [Finset.disjoint_left]
      intro x hxv hxw
      have hadj : (assocGraph L5).Adj v w := by
        simp only [assocGraph, SimpleGraph.fromRel_adj]
        exact ⟨hne, Or.inl ⟨x, Finset.mem_inter.mpr ⟨hxv, hxw⟩⟩⟩
      have hcv : c v = k := (Finset.mem_filter.mp hv).2
      have hcw : c w = k := (Finset.mem_filter.mp hw).2
      exact c.valid hadj (hcv.trans hcw.symm)
    have h2C : 2 * C.card ≤ 5 := by
      calc
        2 * C.card = ∑ _v ∈ C, 2 := by simp [mul_comm]
        _ = ∑ v ∈ C, v.1.card := Finset.sum_congr rfl fun v _ =>
            ((Finset.mem_filter.mp (Finset.mem_of_mem_erase v.2)).2).symm
        _ = (C.biUnion (fun v : L5 => v.1)).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 5 := by decide
    change C.card ≤ 2
    omega
  have hsum : (Finset.univ : Finset L5).card =
      ∑ k : Fin 4, (Finset.univ.filter (fun v : L5 => c v = k)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  have hle8 : (Finset.univ : Finset L5).card ≤ 8 := by
    rw [hsum]
    calc
      ∑ k : Fin 4, (Finset.univ.filter (fun v : L5 => c v = k)).card
          ≤ ∑ _k : Fin 4, 2 := Finset.sum_le_sum fun k _ => hclass_le2 k
      _ = 8 := by decide
  have hcard9 : (Finset.univ : Finset L5).card = 9 := by
    rw [Finset.card_univ, Fintype.card_coe, L5_card]
  omega

private lemma L5_chromaticNumber : (assocGraph L5).chromaticNumber = 5 := by
  apply le_antisymm
  · exact L5_colorable.chromaticNumber_le
  · by_contra hlt
    push Not at hlt
    have hle4 : (assocGraph L5).chromaticNumber ≤ 4 := by
      have h1 : (assocGraph L5).chromaticNumber < ((4 + 1 : ℕ) : ℕ∞) := by simpa using hlt
      exact Order.le_of_lt_add_one h1
    exact L5_not_four_colorable (SimpleGraph.chromaticNumber_le_iff_colorable.mp hle4)

private lemma L5_not_nearPencil : ¬ IsNearPencil L5 := by
  rintro ⟨j, hj⟩
  have hcard := congr_arg Finset.card hj
  have hL : L5.card = 9 := L5_card
  have hR : ((Finset.univ.erase j).image (fun x => ({j, x} : Finset (Fin 5))) ∪
      {Finset.univ.erase j}).card ≤ 5 := by
    calc
      ((Finset.univ.erase j).image (fun x => ({j, x} : Finset (Fin 5))) ∪
          {Finset.univ.erase j}).card
          ≤ ((Finset.univ.erase j).image (fun x => ({j, x} : Finset (Fin 5)))).card +
            ({Finset.univ.erase j} : Finset (Finset (Fin 5))).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ.erase j).card + 1 := by
            have := Finset.card_image_le (s := Finset.univ.erase j) (f := fun x => ({j, x} : Finset (Fin 5)))
            simp only [Finset.card_singleton]
            omega
      _ = 5 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  omega

private lemma L5_not_allPairs : ¬ IsAllPairs L5 := by
  intro h
  have hmem : ({0, 1} : Finset (Fin 5)) ∈ L5 := by
    rw [h]
    decide
  exact (Finset.notMem_erase ({0, 1} : Finset (Fin 5)) _) hmem

private lemma L5_not_projectivePlane : ¬ IsProjectivePlane L5 := by
  rintro ⟨hjoin, _, _⟩
  obtain ⟨e, ⟨heL, h0, h1⟩, _⟩ := hjoin 0 1 (by decide)
  have hsub : ({0, 1} : Finset (Fin 5)) ⊆ e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase heL)).2
  have heq : ({0, 1} : Finset (Fin 5)) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard2]; decide)
  rw [← heq] at heL
  exact (Finset.notMem_erase ({0, 1} : Finset (Fin 5)) _) heL

private lemma main_proof : ∃ n : ℕ, 2 ≤ n ∧ ∃ L : Finset (Finset (Fin n)), IsLinearHypergraph L ∧
    (assocGraph L).chromaticNumber = n ∧
    ¬ IsNearPencil L ∧ ¬ IsAllPairs L ∧ ¬ IsProjectivePlane L :=
  ⟨5, by decide, L5, L5_linear, L5_chromaticNumber, L5_not_nearPencil, L5_not_allPairs,
    L5_not_projectivePlane⟩

end OMA.Proof_mo_261348

theorem OMA.solution : type_of% @OMA.S_mo_261348.main :=
  OMA.Proof_mo_261348.main_proof
