import OMAStatements.S_mo_256448
import Mathlib

/-!
Forward: `g (x \ y) = g x \ g y = ⊥`, so `h (x \ y) = h (x \ y) ∆ g (x \ y) ≤ b`, and
`x \ y = ⊤` would force `⊤ = ⊥` in `B`.
Backward: take a prime ideal `J` containing `d = x \ y` but not `⊤`, and the two-valued
homomorphism `k z = if z ∈ J then ⊥ else ⊤`. Then `g z = (h z ⊓ bᶜ) ⊔ (k z ⊓ b)` is a
homomorphism (check it after meeting with `b` and with `bᶜ`), `g d = ⊥`, and `g` agrees with
`h` outside `b`, so every `h z ∆ g z` lies below `b`.
-/

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hle, hsd⟩
    have hg0 : g (x \ y) = ⊥ := by rw [map_sdiff', sdiff_eq_bot_iff.2 hle]
    refine ⟨fun hT => ?_, ?_⟩
    · rw [hT, map_top] at hg0
      exact bot_ne_top hg0.symm
    · have hs := hsd (x \ y)
      rwa [hg0, symmDiff_bot] at hs
  · rintro ⟨hd, hdb⟩
    have hFI : Disjoint ((Order.PFilter.principal (⊤ : A) : Set A))
        (Order.Ideal.principal (x \ y) : Set A) := by
      rw [Set.disjoint_left]
      intro a ha hb
      exact hd (top_le_iff.1
        (le_trans (Order.PFilter.mem_principal.1 ha) (Order.Ideal.mem_principal.1 hb)))
    obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hFI
    have hdJ : x \ y ∈ J :=
      hIJ (show x \ y ∈ Order.Ideal.principal (x \ y) from Order.Ideal.mem_principal.2 le_rfl)
    have hTJ : (⊤ : A) ∉ J := fun hT =>
      Set.disjoint_left.1 hFJ
        (show (⊤ : A) ∈ Order.PFilter.principal (⊤ : A) from Order.PFilter.mem_principal.2 le_rfl)
        hT
    have hinf : ∀ z w : A, z ⊓ w ∈ J ↔ z ∈ J ∨ w ∈ J := fun z w =>
      ⟨hJ.mem_or_mem, fun hzw => hzw.elim (fun hz => J.lower inf_le_left hz)
        (fun hw => J.lower inf_le_right hw)⟩
    obtain ⟨k, hk_sup, hk_inf, hk_top, hk_bot, hkd⟩ : ∃ k : A → B,
        (∀ z w, k (z ⊔ w) = k z ⊔ k w) ∧ (∀ z w, k (z ⊓ w) = k z ⊓ k w) ∧
          k ⊤ = ⊤ ∧ k ⊥ = ⊥ ∧ k (x \ y) = ⊥ := by
      refine ⟨fun z => if z ∈ J then ⊥ else ⊤, fun z w => ?_, fun z w => ?_,
        if_neg hTJ, if_pos J.bot_mem, if_pos hdJ⟩
      · by_cases hz : z ∈ J <;> by_cases hw : w ∈ J <;> simp [Order.Ideal.sup_mem_iff, hz, hw]
      · by_cases hz : z ∈ J <;> by_cases hw : w ∈ J <;> simp [hinf, hz, hw]
    obtain ⟨gf, hpb, hpc⟩ : ∃ gf : A → B,
        (∀ z, gf z ⊓ b = k z ⊓ b) ∧ (∀ z, gf z ⊓ bᶜ = h z ⊓ bᶜ) :=
      ⟨fun z => h z ⊓ bᶜ ⊔ k z ⊓ b,
        fun z => by
          simp only [inf_sup_right, inf_assoc, compl_inf_self, inf_bot_eq, inf_idem, bot_sup_eq],
        fun z => by
          simp only [inf_sup_right, inf_assoc, inf_idem, inf_compl_self, inf_bot_eq, sup_bot_eq]⟩
    have hext : ∀ p q : B, p ⊓ b = q ⊓ b → p ⊓ bᶜ = q ⊓ bᶜ → p = q := by
      intro p q h1 h2
      calc p = p ⊓ b ⊔ p ⊓ bᶜ := sup_inf_inf_compl.symm
        _ = q ⊓ b ⊔ q ⊓ bᶜ := by rw [h1, h2]
        _ = q := sup_inf_inf_compl
    have dist : ∀ p q c : B, p ⊓ q ⊓ c = p ⊓ c ⊓ (q ⊓ c) := fun p q c => by
      rw [inf_inf_inf_comm, inf_idem]
    let g : BoundedLatticeHom A B :=
      { toFun := gf
        map_sup' := fun z w => hext (gf (z ⊔ w)) (gf z ⊔ gf w)
          (by rw [hpb, hk_sup, inf_sup_right, inf_sup_right, hpb, hpb])
          (by rw [hpc, map_sup, inf_sup_right, inf_sup_right, hpc, hpc])
        map_inf' := fun z w => hext (gf (z ⊓ w)) (gf z ⊓ gf w)
          (by rw [hpb, hk_inf, dist, dist (gf z), hpb, hpb])
          (by rw [hpc, map_inf, dist, dist (gf z), hpc, hpc])
        map_top' := hext (gf ⊤) ⊤ (by rw [hpb, hk_top]) (by rw [hpc, map_top])
        map_bot' := hext (gf ⊥) ⊥ (by rw [hpb, hk_bot]) (by rw [hpc, map_bot]) }
    have hgd : gf (x \ y) = ⊥ := hext _ _ (by rw [hpb, hkd])
      (by rw [hpc, ← sdiff_eq, sdiff_eq_bot_iff.2 hdb, bot_inf_eq])
    have key : ∀ p c : B, p ⊓ bᶜ = c ⊓ bᶜ → p \ c ≤ b := by
      intro p c hpc'
      rw [← sdiff_eq_bot_iff, sdiff_eq, sdiff_eq, inf_right_comm, hpc', inf_right_comm,
        inf_compl_self, bot_inf_eq]
    refine ⟨g, ?_, fun z => ?_⟩
    · rw [← sdiff_eq_bot_iff, ← map_sdiff']
      exact hgd
    · rw [symmDiff_def]
      exact sup_le (key _ _ (hpc z).symm) (key _ _ (hpc z))
