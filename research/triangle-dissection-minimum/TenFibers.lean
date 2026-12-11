import OMAStatements.S_oeis_a290653

open Set
namespace TriLower

/-- Four objects realizing three distinct values give two values with exactly one witness. -/
theorem two_single_levels {E : Type*} [Fintype E] (card : Fintype.card E=4)
    (v : E→ℝ) (l : Fin 3→ℝ) (linj : Function.Injective l) (hit : ∀ i, ∃ d, v d=l i) :
    ∃ a c : Fin 3, a≠c ∧ ∃ d e : E, d≠e ∧ v d=l a ∧ v e=l c ∧
      (∀ x, v x=l a → x=d) ∧ ∀ x, v x=l c → x=e := by
  classical
  choose f hf using hit
  have fi : Function.Injective f := fun i j h => linj ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  let F := Finset.univ.image f
  have cf : F.card=3 := by simp [F,Finset.card_image_of_injective _ fi]
  have allcard : (Finset.univ : Finset E).card=4 := by simpa using card
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (show F.card < Finset.univ.card by omega)
  have tot : insert z F = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hz,cf,allcard]
  obtain ⟨r,hr⟩ : ∃ r : Fin 3, ∀ a, v z=l a → a=r := by
    by_cases H : ∃ a, v z=l a
    · obtain ⟨r,hr⟩ := H
      exact ⟨r,fun a ha => linj (ha.symm.trans hr)⟩
    · exact ⟨0,fun a ha => (H ⟨a,ha⟩).elim⟩
  obtain ⟨a,c,ar,cr,ac⟩ : ∃ a c : Fin 3, a≠r ∧ c≠r ∧ a≠c := by fin_cases r <;> decide
  have un (i : Fin 3) (ir : i≠r) (x : E) (hx : v x=l i) : x=f i := by
    have mem : x ∈ insert z F := tot ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp mem with h|h
    · exact (ir (hr _ (h ▸ hx))).elim
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact congrArg f (linj ((hf j).symm.trans hx))
  exact ⟨a,c,ac,f a,f c,fi.ne ac,hf a,hf c,un a ar,un c cr⟩

end TriLower
