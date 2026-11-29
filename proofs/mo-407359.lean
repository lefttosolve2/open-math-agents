import OMAStatements.S_mo_407359
import Mathlib

open OMA.S_mo_407359 Finset

namespace OMA.P_mo_407359

variable {n d k : ℕ}

/-- The tuples whose subsets all avoid `t`. -/
theorem card_avoid (t : Finset (Fin n)) :
    #(univ.filter (fun A : Choice n d k => ∀ i, Disjoint (A i).1 t)) = ((n - #t).choose d) ^ k := by
  have h1 : univ.filter (fun A : Choice n d k => ∀ i, Disjoint (A i).1 t) =
      Fintype.piFinset (fun _ : Fin k => univ.filter
        (fun y : {s : Finset (Fin n) // s.card = d} => Disjoint y.1 t)) := by
    ext A
    simp [Fintype.mem_piFinset]
  have h2 : #(univ.filter (fun y : {s : Finset (Fin n) // s.card = d} => Disjoint y.1 t)) =
      (n - #t).choose d := by
    rw [← card_map (Function.Embedding.subtype _)]
    have : (univ.filter (fun y : {s : Finset (Fin n) // s.card = d} => Disjoint y.1 t)).map
        (Function.Embedding.subtype _) = powersetCard d tᶜ := by
      ext s
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
        mem_powersetCard]
      constructor
      · rintro ⟨⟨s, hs⟩, hd, rfl⟩
        exact ⟨subset_compl_iff_disjoint_right.2 hd, hs⟩
      · rintro ⟨hsub, hs⟩
        exact ⟨⟨s, hs⟩, subset_compl_iff_disjoint_right.1 hsub, rfl⟩
    rw [this, card_powersetCard, card_compl, Fintype.card_fin]
  rw [h1, Fintype.card_piFinset, h2, prod_const, card_univ, Fintype.card_fin]

theorem card_choice : Fintype.card (Choice n d k) = (n.choose d) ^ k := by
  have := card_avoid (n := n) (d := d) (k := k) ∅
  simp only [disjoint_empty_right, implies_true, card_empty, Nat.sub_zero] at this
  rw [← this, filter_true_of_mem (fun _ _ => trivial), card_univ]

theorem card_covers :
    (#(univ.filter (@Covers n d k)) : ℤ) =
      ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r * (n.choose r : ℤ) * ((n - r).choose d : ℤ) ^ k := by
  let S : Fin n → Finset (Choice n d k) := fun j => univ.filter (fun A => ∀ i, j ∉ (A i).1)
  have hgood : univ.filter (@Covers n d k) = univ.inf (fun j => (S j)ᶜ) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, Covers, mem_inf, mem_compl, S, not_forall,
      not_not]
    constructor
    · intro h j _
      have : j ∈ univ.biUnion fun i => (A i).1 := h ▸ mem_univ j
      simpa using this
    · intro h
      apply eq_univ_of_forall
      intro j
      obtain ⟨i, hi⟩ := h j trivial
      exact mem_biUnion.2 ⟨i, mem_univ i, hi⟩
  have hinf : ∀ t : Finset (Fin n), t.inf S =
      univ.filter (fun A : Choice n d k => ∀ i, Disjoint (A i).1 t) := by
    intro t
    ext A
    simp only [mem_inf, S, mem_filter, mem_univ, true_and]
    constructor
    · intro h i
      rw [disjoint_right]
      intro j hj
      exact h j hj i
    · intro h j hj i hji
      exact disjoint_right.1 (h i) hj hji
  rw [hgood, inclusion_exclusion_card_inf_compl]
  simp_rw [hinf, card_avoid]
  rw [sum_powerset_apply_card (fun m => (-1 : ℤ) ^ m * ((((n - m).choose d) ^ k : ℕ) : ℤ)),
    card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro r _
  simp only [nsmul_eq_mul]
  push_cast
  ring

end OMA.P_mo_407359

open OMA.P_mo_407359 in
theorem OMA.solution : type_of% @OMA.S_mo_407359.main := by
  intro n d k _
  rw [card_choice]
  have h := card_covers (n := n) (d := d) (k := k)
  have h' : ((#(univ.filter (@Covers n d k)) : ℕ) : ℚ) =
      ∑ r ∈ range (n + 1), (-1 : ℚ) ^ r * (n.choose r : ℚ) * ((n - r).choose d : ℚ) ^ k := by
    exact_mod_cast h
  rw [h']
  push_cast
  rfl
