import OMAStatements.S_mo_403372

-- Credit: @Oceanswave
/-! Direct proof of `mo-403372`: Chinese remainder bijection between two-modulus sieve survivors and `(ZMod p \ {a, b}) × (ZMod q \ {c, d})`. -/

theorem OMA.solution : type_of% @OMA.S_mo_403372.main := by
  intro p q _ _ hpq a b c d hab hcd
  let e := ZMod.chineseRemainder hpq
  have herase : ∀ {n : ℕ} [NeZero n] (u v : ZMod n), u ≠ v → ((Finset.univ.erase u).erase v).card = n - 2 := fun u v huv => by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  rw [← herase a b hab, ← herase c d hcd, ← Finset.card_product]
  refine Finset.card_bij (fun x _ => e x) (fun x hx => ?_) (fun _ _ _ _ h => e.injective h) (fun y hy => ?_)
  · rw [OMA.S_mo_403372.survivors, Finset.mem_filter] at hx; rcases hx.2 with ⟨h1, h2, h3, h4⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩, Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, Finset.mem_univ _⟩⟩⟩
  · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩; rcases Finset.mem_erase.mp hy1 with ⟨h2, hy1'⟩; rcases Finset.mem_erase.mp hy2 with ⟨h4, hy2'⟩
    rw [OMA.S_mo_403372.survivors, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [show ZMod.chineseRemainder hpq (e.symm y) = y from e.apply_symm_apply y]; exact ⟨(Finset.mem_erase.mp hy1').1, h2, (Finset.mem_erase.mp hy2').1, h4⟩⟩
