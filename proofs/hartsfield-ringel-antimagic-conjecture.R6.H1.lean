import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R6

-- Step hartsfield-ringel-antimagic-conjecture.R6.H1: hypothesis H1 of reduction hartsfield-ringel-antimagic-conjecture.R6
-- Credit: @MatEE404
-- H1 := stars on Fin n (connected, not K2) are antimagic.
-- Proof: label the edge from the centre c to the leaf v by the rank of v among the leaves
-- (v + 1 below c, v above c), a bijection onto 1..n-1 = 1..#edges (a star is a tree).
-- A leaf sum is its own label, so leaf sums are distinct; n = 2 is K2, so n >= 3 and the
-- centre sum contains the labels of two leaves, hence exceeds every single label.

open SimpleGraph OMA.S_hartsfield_ringel_antimagic_conjecture

theorem OMA.solution : OMA.R_hartsfield_ringel_antimagic_conjecture_R6.H1 := by
  intro n G _ hconn hK2 hstar
  obtain ⟨c, rfl⟩ := hstar
  classical
  let f : Fin n → ℕ := fun v => if v.val < c.val then v.val + 1 else v.val
  have hfv : ∀ v : Fin n, f v = if v.val < c.val then v.val + 1 else v.val := fun v => rfl
  have hf_pos : ∀ v : Fin n, v ≠ c → 1 ≤ f v ∧ f v ≤ n - 1 := by
    intro v hv
    have hv' : v.val ≠ c.val := fun h => hv (Fin.ext h)
    have := v.isLt
    have := c.isLt
    rw [hfv]
    split_ifs <;> omega
  have hf_inj : ∀ v w : Fin n, v ≠ c → w ≠ c → f v = f w → v = w := by
    intro v w hv hw h
    have hv' : v.val ≠ c.val := fun h => hv (Fin.ext h)
    have hw' : w.val ≠ c.val := fun h => hw (Fin.ext h)
    rw [hfv, hfv] at h
    apply Fin.ext
    split_ifs at h <;> omega
  let l : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun a b => if a = c then f b else if b = c then f a else 0,
    by
      intro a b
      by_cases ha : a = c <;> by_cases hb : b = c
      · subst ha; subst hb; rfl
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]⟩
  have hl : ∀ v : Fin n, l s(c, v) = f v := by
    intro v
    simp [l, Sym2.lift_mk]
  have hedge : ∀ e : Sym2 (Fin n), e ∈ (starGraph c).edgeSet ↔ ∃ v, v ≠ c ∧ e = s(c, v) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, starGraph_adj]
      constructor
      · rintro ⟨hab, ha | hb⟩
        · subst ha; exact ⟨b, fun h => hab h.symm, rfl⟩
        · subst hb; exact ⟨a, hab, Sym2.eq_swap⟩
      · rintro ⟨v, hv, he⟩
        rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact ⟨fun h => hv h.symm, Or.inl rfl⟩
        · subst h1; subst h2; exact ⟨hv, Or.inr rfl⟩
  have hcard : ∀ inst : Fintype (starGraph c).edgeSet,
      (@edgeFinset _ (starGraph c) inst).card = n - 1 := by
    intro inst
    have h := (isTree_starGraph c).card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  refine ⟨l, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := (hedge e).mp he
    rw [hl, hcard]
    exact hf_pos v hv
  · intro e1 he1 e2 he2 h
    obtain ⟨v, hv, rfl⟩ := (hedge e1).mp he1
    obtain ⟨w, hw, rfl⟩ := (hedge e2).mp he2
    rw [hl, hl] at h
    rw [hf_inj v w hv hw h]
  · intro k hk
    rw [hcard] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hc := c.isLt
    by_cases hkc : k ≤ c.val
    · refine ⟨s(c, ⟨k - 1, by omega⟩), (hedge _).mpr ⟨⟨k - 1, by omega⟩, ?_, rfl⟩, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · rw [hl, hfv]; simp only; split_ifs <;> omega
    · refine ⟨s(c, ⟨k, by omega⟩), (hedge _).mpr ⟨⟨k, by omega⟩, ?_, rfl⟩, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · rw [hl, hfv]; simp only; split_ifs <;> omega
  · have hleaf : ∀ v : Fin n, v ≠ c → (starGraph c).incidenceFinset v = {s(c, v)} := by
      intro v hv
      ext e
      rw [mem_incidenceFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hve⟩
        obtain ⟨w, hw, rfl⟩ := (hedge e).mp he
        rcases Sym2.mem_iff.mp hve with h | h
        · exact absurd h hv
        · rw [h]
      · rintro rfl
        exact ⟨(hedge _).mpr ⟨v, hv, rfl⟩, Sym2.mem_mk_right _ _⟩
    have hcen : (starGraph c).incidenceFinset c =
        (Finset.univ.erase c).image (fun v => s(c, v)) := by
      ext e
      rw [mem_incidenceFinset, Finset.mem_image]
      constructor
      · rintro ⟨he, -⟩
        obtain ⟨w, hw, rfl⟩ := (hedge e).mp he
        exact ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(hedge _).mpr ⟨w, (Finset.mem_erase.mp hw).1, rfl⟩, Sym2.mem_mk_left _ _⟩
    have hsum_leaf : ∀ v : Fin n, v ≠ c → ∑ e ∈ (starGraph c).incidenceFinset v, l e = f v := by
      intro v hv
      rw [hleaf v hv, Finset.sum_singleton, hl]
    have hsum_cen : ∑ e ∈ (starGraph c).incidenceFinset c, l e =
        ∑ v ∈ Finset.univ.erase c, f v := by
      rw [hcen, Finset.sum_image]
      · exact Finset.sum_congr rfl fun v _ => hl v
      · intro a _ b _ h
        exact Sym2.congr_right.mp h
    -- n >= 3 whenever two distinct vertices exist
    have hbig : ∀ u v : Fin n, u ≠ v → 3 ≤ n := by
      intro u v huv
      by_contra hlt
      have hu := u.isLt
      have hv := v.isLt
      have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hn2 : n = 2 := by omega
      subst hn2
      apply hK2
      have htop : starGraph c = (⊤ : SimpleGraph (Fin 2)) := by
        ext a b
        rw [starGraph_adj, top_adj]
        fin_cases c <;> fin_cases a <;> fin_cases b <;> simp
      rw [htop]
      exact ⟨Iso.refl⟩
    have hcen_gt : ∀ v : Fin n, v ≠ c → f v < ∑ x ∈ Finset.univ.erase c, f x := by
      intro v hv
      have h3 := hbig v c hv
      obtain ⟨w, hwc, hwv⟩ : ∃ w : Fin n, w ≠ c ∧ w ≠ v := by
        by_contra hno
        push_neg at hno
        have h0 := hno ⟨0, by omega⟩
        have h1 := hno ⟨1, by omega⟩
        have h2 := hno ⟨2, by omega⟩
        simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
        omega
      have hsub : ({v, w} : Finset (Fin n)) ⊆ Finset.univ.erase c := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨hwc, Finset.mem_univ _⟩
      have hle := Finset.sum_le_sum_of_subset (f := f) hsub
      rw [Finset.sum_pair (Ne.symm hwv)] at hle
      have := (hf_pos w hwc).1
      omega
    intro u v huv
    have key : ∑ e ∈ (starGraph c).incidenceFinset u, l e ≠
        ∑ e ∈ (starGraph c).incidenceFinset v, l e := by
      by_cases hu : u = c
      · subst hu
        have hv : v ≠ u := Ne.symm huv
        rw [hsum_cen, hsum_leaf v hv]
        exact (hcen_gt v hv).ne'
      · by_cases hv : v = c
        · subst hv
          rw [hsum_cen, hsum_leaf u hu]
          exact (hcen_gt u hu).ne
        · rw [hsum_leaf u hu, hsum_leaf v hv]
          exact fun h => huv (hf_inj u v hu hv h)
    convert key
