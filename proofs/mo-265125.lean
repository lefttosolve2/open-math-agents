import OMAStatements.S_mo_265125

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  split_ifs with hpar
  · exact Nat.zero_le _
  · -- Construct an injection from powersetCard (r / 2) (Icc 1 (n / 2)) into RegularGraphs n r
    let m := n + 1
    haveI : NeZero m := ⟨Nat.succ_ne_zero n⟩
    let base : Finset ℕ := Finset.Icc 1 (n / 2)
    let dom := Finset.powersetCard (r / 2) base
    -- Jump set for S ∈ dom
    let jumps (S : Finset ℕ) : Finset (ZMod m) :=
      S.image (fun k : ℕ => (k : ZMod m)) ∪
      S.image (fun k : ℕ => -(k : ZMod m)) ∪
      if r % 2 = 1 then {((m / 2 : ℕ) : ZMod m)} else ∅
    have hval_k : ∀ k ∈ base, ((k : ZMod m)).val = k := by
      intro k hk
      simp only [base, mem_Icc] at hk
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hval_neg_k : ∀ k ∈ base, (-(k : ZMod m)).val = m - k := by
      intro k hk
      simp only [base, mem_Icc] at hk
      have hne : (k : ZMod m) ≠ 0 := by
        intro h0
        have := congrArg ZMod.val h0
        rw [hval_k k (mem_Icc.mpr hk), ZMod.val_zero] at this
        omega
      rw [ZMod.neg_val, if_neg hne, hval_k k (mem_Icc.mpr hk)]
    have hval_half : r % 2 = 1 → (((m / 2 : ℕ) : ZMod m)).val = m / 2 := by
      intro hr
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hhalf_neg : r % 2 = 1 → -((m / 2 : ℕ) : ZMod m) = ((m / 2 : ℕ) : ZMod m) := by
      intro hr
      have hneven : n % 2 = 1 := by omega
      have h2 : 2 * (m / 2) = m := by omega
      apply eq_of_sub_eq_zero
      have hadd : -((m / 2 : ℕ) : ZMod m) - ((m / 2 : ℕ) : ZMod m) = -(((2 * (m / 2) : ℕ) : ZMod m)) := by
        push_cast; ring
      rw [hadd, h2, ZMod.natCast_self, neg_zero]
    have hjumps_zero : ∀ S ⊆ base, (0 : ZMod m) ∉ jumps S := by
      intro S hS h0
      simp only [jumps, mem_union, mem_image] at h0
      rcases h0 with (⟨k, hk, hk0⟩ | ⟨k, hk, hk0⟩) | hhalf
      · have hkb := hS hk
        have hv := congrArg ZMod.val hk0
        rw [hval_k k hkb, ZMod.val_zero] at hv
        simp only [base, mem_Icc] at hkb; omega
      · have hkb := hS hk
        have hv := congrArg ZMod.val hk0
        rw [hval_neg_k k hkb, ZMod.val_zero] at hv
        simp only [base, mem_Icc] at hkb; omega
      · split_ifs at hhalf with hr
        · rw [mem_singleton] at hhalf
          have hv := congrArg ZMod.val hhalf
          rw [ZMod.val_zero, hval_half hr] at hv
          omega
        · exact absurd hhalf (notMem_empty _)
    have hjumps_neg : ∀ S ⊆ base, ∀ x ∈ jumps S, -x ∈ jumps S := by
      intro S hS x hx
      simp only [jumps, mem_union, mem_image] at hx ⊢
      rcases hx with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | hhalf
      · exact Or.inl (Or.inr ⟨k, hk, rfl⟩)
      · exact Or.inl (Or.inl ⟨k, hk, (neg_neg _).symm⟩)
      · right
        split_ifs at hhalf ⊢ with hr
        · rw [mem_singleton] at hhalf ⊢
          rw [hhalf, hhalf_neg hr]
        · exact absurd hhalf (notMem_empty _)
    have hjumps_card : ∀ S ∈ dom, (jumps S).card = r := by
      intro S hS
      rw [mem_powersetCard] at hS
      obtain ⟨hSsub, hScard⟩ := hS
      have h1_inj : Set.InjOn (fun k : ℕ => (k : ZMod m)) (S : Set ℕ) := by
        intro a ha b hb hab
        have := congrArg ZMod.val hab
        rwa [hval_k a (hSsub ha), hval_k b (hSsub hb)] at this
      have h2_inj : Set.InjOn (fun k : ℕ => -(k : ZMod m)) (S : Set ℕ) := by
        intro a ha b hb hab
        have := congrArg ZMod.val hab
        rw [hval_neg_k a (hSsub ha), hval_neg_k b (hSsub hb)] at this
        have ha' := mem_Icc.mp (hSsub ha)
        have hb' := mem_Icc.mp (hSsub hb)
        omega
      have hdisj12 : Disjoint (S.image (fun k : ℕ => (k : ZMod m)))
          (S.image (fun k : ℕ => -(k : ZMod m))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [mem_image] at hx1 hx2
        obtain ⟨a, ha, rfl⟩ := hx1
        obtain ⟨b, hb, hba⟩ := hx2
        have hv := congrArg ZMod.val hba
        rw [hval_neg_k b (hSsub hb), hval_k a (hSsub ha)] at hv
        have ha' := mem_Icc.mp (hSsub ha)
        have hb' := mem_Icc.mp (hSsub hb)
        omega
      have hcard12 : (S.image (fun k : ℕ => (k : ZMod m)) ∪
          S.image (fun k : ℕ => -(k : ZMod m))).card = 2 * (r / 2) := by
        rw [card_union_of_disjoint hdisj12, card_image_of_injOn h1_inj,
          card_image_of_injOn h2_inj, hScard]
        omega
      dsimp only [jumps]
      split_ifs with hr
      · have hdisj3 : Disjoint (S.image (fun k : ℕ => (k : ZMod m)) ∪
            S.image (fun k : ℕ => -(k : ZMod m))) {((m / 2 : ℕ) : ZMod m)} := by
          rw [Finset.disjoint_singleton_right, mem_union, not_or]
          constructor
          · rw [mem_image]; rintro ⟨k, hk, hkeq⟩
            have hv := congrArg ZMod.val hkeq
            rw [hval_k k (hSsub hk), hval_half hr] at hv
            have hk' := mem_Icc.mp (hSsub hk)
            omega
          · rw [mem_image]; rintro ⟨k, hk, hkeq⟩
            have hv := congrArg ZMod.val hkeq
            rw [hval_neg_k k (hSsub hk), hval_half hr] at hv
            have hk' := mem_Icc.mp (hSsub hk)
            omega
        rw [card_union_of_disjoint hdisj3, hcard12, card_singleton]
        omega
      · rw [union_empty, hcard12]
        omega
    -- Build Cayley graph for each S ∈ dom
    let mkGraph (S : {S // S ∈ dom}) : OMA.S_mo_265125.RegularGraphs n r :=
      let hSsub : S.1 ⊆ base := (mem_powersetCard.mp S.2).1
      let G : SimpleGraph (ZMod m) :=
        { Adj := fun u v => (v - u) ∈ jumps S.1
          symm := ⟨fun u v huv => by
            have := hjumps_neg S.1 hSsub (v - u) huv
            simpa [neg_sub] using this⟩
          loopless := ⟨fun u hu => by
            rw [sub_self] at hu
            exact hjumps_zero S.1 hSsub hu⟩ }
      ⟨G, fun v => by
        have hset : G.neighborSet v = ((jumps S.1).image (fun d => v + d) : Set (ZMod m)) := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, G, mem_coe, mem_image]
          constructor
          · intro h
            exact ⟨w - v, h, by ring⟩
          · rintro ⟨d, hd, rfl⟩
            simpa using hd
        rw [hset, Set.ncard_coe_finset, card_image_of_injective _ (add_right_injective v),
          hjumps_card S.1 S.2]⟩
    have hinj : Function.Injective mkGraph := by
      intro S₁ S₂ h
      have hG : (mkGraph S₁).1 = (mkGraph S₂).1 := congrArg Subtype.val h
      have hJ : jumps S₁.1 = jumps S₂.1 := by
        ext x
        have hadj : (mkGraph S₁).1.Adj 0 x ↔ (mkGraph S₂).1.Adj 0 x := by rw [hG]
        simpa [mkGraph] using hadj
      apply Subtype.ext
      ext k
      have hS₁ : S₁.1 ⊆ base := (mem_powersetCard.mp S₁.2).1
      have hS₂ : S₂.1 ⊆ base := (mem_powersetCard.mp S₂.2).1
      constructor
      · intro hk
        have hx : (k : ZMod m) ∈ jumps S₁.1 := by
          simp only [jumps, mem_union, mem_image]
          exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
        rw [hJ] at hx
        simp only [jumps, mem_union, mem_image] at hx
        rcases hx with (⟨j, hj, hjk⟩ | ⟨j, hj, hjk⟩) | hhalf
        · have hv := congrArg ZMod.val hjk
          rw [hval_k j (hS₂ hj), hval_k k (hS₁ hk)] at hv
          rwa [← hv]
        · have hv := congrArg ZMod.val hjk
          rw [hval_neg_k j (hS₂ hj), hval_k k (hS₁ hk)] at hv
          have hk' := mem_Icc.mp (hS₁ hk)
          have hj' := mem_Icc.mp (hS₂ hj)
          omega
        · split_ifs at hhalf with hr
          · rw [mem_singleton] at hhalf
            have hv := congrArg ZMod.val hhalf
            rw [hval_k k (hS₁ hk), hval_half hr] at hv
            have hk' := mem_Icc.mp (hS₁ hk)
            omega
          · exact absurd hhalf (notMem_empty _)
      · intro hk
        have hx : (k : ZMod m) ∈ jumps S₂.1 := by
          simp only [jumps, mem_union, mem_image]
          exact Or.inl (Or.inl ⟨k, hk, rfl⟩)
        rw [← hJ] at hx
        simp only [jumps, mem_union, mem_image] at hx
        rcases hx with (⟨j, hj, hjk⟩ | ⟨j, hj, hjk⟩) | hhalf
        · have hv := congrArg ZMod.val hjk
          rw [hval_k j (hS₁ hj), hval_k k (hS₂ hk)] at hv
          rwa [← hv]
        · have hv := congrArg ZMod.val hjk
          rw [hval_neg_k j (hS₁ hj), hval_k k (hS₂ hk)] at hv
          have hk' := mem_Icc.mp (hS₂ hk)
          have hj' := mem_Icc.mp (hS₁ hj)
          omega
        · split_ifs at hhalf with hr
          · rw [mem_singleton] at hhalf
            have hv := congrArg ZMod.val hhalf
            rw [hval_k k (hS₂ hk), hval_half hr] at hv
            have hk' := mem_Icc.mp (hS₂ hk)
            omega
          · exact absurd hhalf (notMem_empty _)
    have hcard_dom : dom.card = (n / 2).choose (r / 2) := by
      simp [dom, base]
    haveI : Finite (OMA.S_mo_265125.RegularGraphs n r) := Subtype.finite
    have hle := Nat.card_le_card_of_injective mkGraph hinj
    simpa [Nat.card_coe_set_eq, hcard_dom] using hle
