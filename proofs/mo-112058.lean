import OMAStatements.S_mo_112058

namespace OMA.Mo112058

open SimpleGraph

/-- An edgeless graph on a finite type has one odd component per vertex. -/
lemma edgeless_odd {W : Type*} [Finite W] (H : SimpleGraph W) (h : ∀ u v, ¬ H.Adj u v) :
    H.oddComponents.ncard = Nat.card W := by
  have hreach : ∀ u v : W, H.Reachable u v → u = v := by
    rintro u v ⟨p⟩
    cases p with
    | nil => rfl
    | cons ha _ => exact absurd ha (h _ _)
  have hinj : Function.Injective H.connectedComponentMk := fun u v huv =>
    hreach u v (ConnectedComponent.eq.mp huv)
  have hsurj : Function.Surjective H.connectedComponentMk := by
    intro c
    obtain ⟨v, hv⟩ := Quot.exists_rep c
    exact ⟨v, hv⟩
  have hall : H.oddComponents = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := hsurj c
    have hs : (H.connectedComponentMk v).supp = {v} := by
      ext w
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
      exact ⟨fun hw => hinj hw, fun hw => hw ▸ rfl⟩
    show Odd (H.connectedComponentMk v).supp.ncard
    rw [hs, Set.ncard_singleton]
    exact odd_one

  rw [hall, Set.ncard_univ]
  exact Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩).symm

end OMA.Mo112058

open SimpleGraph OMA.Mo112058 in
theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  intro V _ G A B hbip hcov d d' hd hd'
  classical
  have : Fintype V := Fintype.ofFinite V
  have hB : B = Aᶜ := by
    ext v
    constructor
    · intro hvB hvA
      exact Set.disjoint_left.mp hbip.disjoint hvA hvB
    · intro hvA
      have hv : v ∈ A ∪ B := hcov ▸ Set.mem_univ v
      rcases hv with h | h
      · exact absurd h hvA
      · exact h
  subst hB
  have hAc : A.ncard + Aᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl A
  -- lower bound: the witness X = Γ(X₀) ∪ (A \ X₀)
  have hge : (Aᶜ.ncard : ℤ) - A.ncard + 2 * d ≤ d' := by
    obtain ⟨X0, hX0A, hd0⟩ := hd.1
    have hΓB : OMA.S_mo_112058.Gam G X0 ⊆ Aᶜ := by
      rintro v ⟨x, hx, hxv⟩
      exact hbip.mem_of_mem_adj (hX0A hx) hxv
    have hnoadj : ∀ u v : ↥(OMA.S_mo_112058.Gam G X0 ∪ (A \ X0))ᶜ,
        ¬ (G.induce (OMA.S_mo_112058.Gam G X0 ∪ (A \ X0))ᶜ).Adj u v := by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      simp only [comap_adj, Function.Embedding.coe_subtype] at huv
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, not_or, not_and, not_not] at hu hv
      rcases hbip.mem_of_adj huv with ⟨huA, _⟩ | ⟨_, hvA⟩
      · exact hv.1 ⟨u, hu.2 huA, huv⟩
      · exact hu.1 ⟨v, hv.2 hvA, huv.symm⟩
    have hodd := edgeless_odd _ hnoadj
    rw [Nat.card_coe_set_eq] at hodd
    have hmem : (((G.induce (OMA.S_mo_112058.Gam G X0 ∪ (A \ X0))ᶜ).oddComponents.ncard : ℤ) -
        ((OMA.S_mo_112058.Gam G X0 ∪ (A \ X0)).ncard : ℤ)) ∈ OMA.S_mo_112058.defVals' G :=
      ⟨_, rfl⟩
    have hle := hd'.2 hmem
    have h1 : (OMA.S_mo_112058.Gam G X0 ∪ (A \ X0)).ncard =
        (OMA.S_mo_112058.Gam G X0).ncard + (A \ X0).ncard := by
      exact Set.ncard_union_eq (Set.disjoint_left.mpr (fun v hvΓ hvA => (hΓB hvΓ) hvA.1))
    have h2 : (A \ X0).ncard + X0.ncard = A.ncard := Set.ncard_sdiff_add_ncard_of_subset hX0A
    have h3 := Set.ncard_add_ncard_compl (OMA.S_mo_112058.Gam G X0 ∪ (A \ X0))
    rw [hodd] at hle
    rw [hd0]
    omega
  -- upper bound: compare with the A-heavy components
  have hle : d' ≤ (Aᶜ.ncard : ℤ) - A.ncard + 2 * d := by
    obtain ⟨X, hX⟩ := hd'.1
    rw [hX]
    have : Fintype (G.induce Xᶜ).ConnectedComponent := Fintype.ofFinite _
    let comp : ↥Xᶜ → (G.induce Xᶜ).ConnectedComponent := (G.induce Xᶜ).connectedComponentMk
    let a : (G.induce Xᶜ).ConnectedComponent → ℕ := fun c =>
      (Finset.univ.filter (fun w : ↥Xᶜ => comp w = c ∧ (w : V) ∈ A)).card
    let b : (G.induce Xᶜ).ConnectedComponent → ℕ := fun c =>
      (Finset.univ.filter (fun w : ↥Xᶜ => comp w = c ∧ (w : V) ∉ A)).card
    set P : Finset (G.induce Xᶜ).ConnectedComponent := Finset.univ.filter (fun c => b c < a c)
      with hP
    have hsupp : ∀ c : (G.induce Xᶜ).ConnectedComponent, c.supp.ncard = a c + b c := by
      intro c
      have e : c.supp = ↑(Finset.univ.filter (fun w : ↥Xᶜ => comp w = c)) := by
        ext w
        simp [ConnectedComponent.mem_supp_iff, comp]
      rw [e, Set.ncard_coe_finset]
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter (fun w : ↥Xᶜ => comp w = c)) (fun w : ↥Xᶜ => (w : V) ∈ A)
      rw [Finset.filter_filter, Finset.filter_filter] at h
      exact h.symm
    have hoddc : (G.induce Xᶜ).oddComponents.ncard =
        (Finset.univ.filter (fun c => Odd (a c + b c))).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext c
      simp [hsupp]
    have hsa : ∑ c, a c = (Finset.univ.filter (fun w : ↥Xᶜ => (w : V) ∈ A)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := comp) (t := Finset.univ)
        (by intro w _; exact Finset.mem_coe.mpr (Finset.mem_univ _))]
      apply Finset.sum_congr rfl
      intro c _
      simp only [Finset.filter_filter, a]
      congr 1
      ext w
      simp [and_comm]
    have hsb : ∑ c, b c = (Finset.univ.filter (fun w : ↥Xᶜ => (w : V) ∉ A)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := comp) (t := Finset.univ)
        (by intro w _; exact Finset.mem_coe.mpr (Finset.mem_univ _))]
      apply Finset.sum_congr rfl
      intro c _
      simp only [Finset.filter_filter, b]
      congr 1
      ext w
      simp [and_comm]
    have hab : (Finset.univ.filter (fun w : ↥Xᶜ => (w : V) ∈ A)).card +
        (Finset.univ.filter (fun w : ↥Xᶜ => (w : V) ∉ A)).card = Xᶜ.ncard := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ,
        ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hAX : (Finset.univ.filter (fun w : ↥Xᶜ => (w : V) ∈ A)).card = (A \ X).ncard := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1
      ext v
      simp [and_comm]
    let X' : Set V := Subtype.val ''
      (((Finset.univ.filter (fun w : ↥Xᶜ => comp w ∈ P ∧ (w : V) ∈ A)) : Finset ↥Xᶜ) : Set ↥Xᶜ)
    let Y : Set V := Subtype.val ''
      (((Finset.univ.filter (fun w : ↥Xᶜ => comp w ∈ P ∧ (w : V) ∉ A)) : Finset ↥Xᶜ) : Set ↥Xᶜ)
    have hX'A : X' ⊆ A := by
      rintro v ⟨w, hw, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      exact hw.2
    have hX'card : X'.ncard = ∑ c ∈ P, a c := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
        Finset.card_eq_sum_card_fiberwise (f := comp) (t := P)
          (by
            intro w hw
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
            exact Finset.mem_coe.mpr hw.1)]
      apply Finset.sum_congr rfl
      intro c hc
      simp only [Finset.filter_filter, a]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3 ▸ hc, h2⟩, h3⟩
    have hYcard : Y.ncard = ∑ c ∈ P, b c := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
        Finset.card_eq_sum_card_fiberwise (f := comp) (t := P)
          (by
            intro w hw
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
            exact Finset.mem_coe.mpr hw.1)]
      apply Finset.sum_congr rfl
      intro c hc
      simp only [Finset.filter_filter, b]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩
        exact ⟨⟨h3 ▸ hc, h2⟩, h3⟩
    have hΓ : OMA.S_mo_112058.Gam G X' ⊆ (X \ A) ∪ Y := by
      rintro v ⟨x, ⟨w, hw, rfl⟩, hxv⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
      have hvA : v ∉ A := hbip.mem_of_mem_adj hw.2 hxv
      by_cases hvX : v ∈ X
      · exact Or.inl ⟨hvX, hvA⟩
      · right
        refine ⟨⟨v, hvX⟩, ?_, rfl⟩
        have hadj : (G.induce Xᶜ).Adj w ⟨v, hvX⟩ := by
          simpa only [comap_adj, Function.Embedding.coe_subtype] using hxv
        have hc : comp ⟨v, hvX⟩ = comp w :=
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨hc ▸ hw.1, hvA⟩
    have hdX' : ((X'.ncard : ℤ) - (OMA.S_mo_112058.Gam G X').ncard) ≤ d := hd.2 ⟨X', hX'A, rfl⟩
    have hΓcard : (OMA.S_mo_112058.Gam G X').ncard ≤ (X \ A).ncard + Y.ncard :=
      (Set.ncard_le_ncard hΓ).trans (Set.ncard_union_le _ _)
    have habs : ∀ c, (if Odd (a c + b c) then (1 : ℤ) else 0) ≤
        2 * (if c ∈ P then ((a c : ℤ) - b c) else 0) - ((a c : ℤ) - b c) := by
      intro c
      have hPc : c ∈ P ↔ b c < a c := by
        rw [hP, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
      by_cases hP' : b c < a c
      · rw [if_pos (hPc.mpr hP')]
        split_ifs <;> omega
      · rw [if_neg (fun h => hP' (hPc.mp h))]
        split_ifs with ho
        · have hne : a c ≠ b c := by
            intro h
            rw [h] at ho
            exact (Nat.not_odd_iff_even.mpr (Even.add_self (b c))) ho
          omega
        · omega
    have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => habs c)
    rw [Finset.sum_boole, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    have hXA := Set.ncard_inter_add_ncard_sdiff_eq_ncard X A
    have hAX2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A X
    have hXc := Set.ncard_add_ncard_compl X
    rw [Set.inter_comm] at hAX2
    have hsum2 : (∑ c ∈ P, (a c : ℤ)) = ((∑ c ∈ P, a c : ℕ) : ℤ) := (Nat.cast_sum P a).symm
    have hsum3 : (∑ c ∈ P, (b c : ℤ)) = ((∑ c ∈ P, b c : ℕ) : ℤ) := (Nat.cast_sum P b).symm
    have hsum4 : (∑ c, (a c : ℤ)) = ((∑ c, a c : ℕ) : ℤ) := (Nat.cast_sum _ a).symm
    have hsum5 : (∑ c, (b c : ℤ)) = ((∑ c, b c : ℕ) : ℤ) := (Nat.cast_sum _ b).symm
    rw [hoddc]
    omega
  exact le_antisymm hle hge
