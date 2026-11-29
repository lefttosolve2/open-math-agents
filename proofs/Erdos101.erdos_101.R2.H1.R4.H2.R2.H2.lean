import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R4.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R4.H2.R2
-- Credit: @tarnhold

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2.H2 := by
  classical
  intro E Y K _ _ _ _ T y D n hdeg
  let fib : Y → Finset E := fun v => T.filter (fun e => y e = v)
  let cell : Y → K → Finset E := fun v c => (fib v).filter (fun e => D e = c)
  let k : Y → K := fun v =>
    if h : ((fib v).image D).Nonempty then
      Classical.choose (Finset.exists_max_image ((fib v).image D) (fun c => (cell v c).card) h)
    else
      Classical.arbitrary K
  have hk_max : ∀ v c, (cell v c).card ≤ (cell v (k v)).card := by
    intro v c
    by_cases hc : c ∈ (fib v).image D
    · have hne : ((fib v).image D).Nonempty := ⟨c, hc⟩
      have hspec := Classical.choose_spec
        (Finset.exists_max_image ((fib v).image D) (fun c' => (cell v c').card) hne)
      have hkv : k v = Classical.choose
          (Finset.exists_max_image ((fib v).image D) (fun c' => (cell v c').card) hne) := by
        dsimp [k]; rw [dif_pos hne]
      rw [hkv]
      exact hspec.2 c hc
    · have h0 : (cell v c).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨hef, heD⟩ := Finset.mem_filter.mp he
        exact hc (Finset.mem_image.mpr ⟨e, hef, heD⟩)
      omega
  let U : Finset E :=
    T.filter (fun e => D e = k (y e) ∧ 2 ≤ (cell (y e) (k (y e))).card)
  refine ⟨k, U, Finset.filter_subset _ _, ?_, ?_⟩
  · let P : Finset (E × E) := T.offDiag.filter (fun p => y p.1 = y p.2 ∧ D p.1 = D p.2)
    let V : Finset Y := T.image y
    have hP_sum : P.card = ∑ v ∈ V, ((fib v).offDiag.filter (fun p => D p.1 = D p.2)).card := by
      have hbi : P = V.biUnion (fun v => (fib v).offDiag.filter (fun p => D p.1 = D p.2)) := by
        ext ⟨a, b⟩
        simp only [P, V, fib, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨haT, hbT, hab⟩, hy, hD⟩
          exact ⟨y a, ⟨a, haT, rfl⟩, ⟨⟨haT, rfl⟩, ⟨hbT, hy.symm⟩, hab⟩, hD⟩
        · rintro ⟨v, _, ⟨⟨haT, hya⟩, ⟨hbT, hyb⟩, hab⟩, hD⟩
          exact ⟨⟨haT, hbT, hab⟩, hya.trans hyb.symm, hD⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have hya1 : y a = v1 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp (Finset.mem_filter.mp h1).1).1).2
      have hya2 : y a = v2 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp (Finset.mem_filter.mp h2).1).1).2
      exact hne (hya1.symm.trans hya2)
    have hU_sum : U.card = ∑ v ∈ V, (U.filter (fun e => y e = v)).card := by
      have hbi : U = V.biUnion (fun v => U.filter (fun e => y e = v)) := by
        ext e
        simp only [V, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro heU
          have heT : e ∈ T := (Finset.mem_filter.mp heU).1
          exact ⟨y e, ⟨e, heT, rfl⟩, heU, rfl⟩
        · rintro ⟨_, _, heU, _⟩
          exact heU
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hP_sum, hU_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    let C : Finset K := (fib v).image D
    have hfib_pairs :
        ((fib v).offDiag.filter (fun p => D p.1 = D p.2)).card =
          ∑ c ∈ C, (cell v c).offDiag.card := by
      have hbi : (fib v).offDiag.filter (fun p => D p.1 = D p.2) =
          C.biUnion (fun c => (cell v c).offDiag) := by
        ext ⟨a, b⟩
        simp only [C, cell, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, hb, hab⟩, hD⟩
          exact ⟨D a, ⟨a, ha, rfl⟩, ⟨ha, rfl⟩, ⟨hb, hD.symm⟩, hab⟩
        · rintro ⟨c, _, ⟨ha, hDa⟩, ⟨hb, hDb⟩, hab⟩
          exact ⟨⟨ha, hb, hab⟩, hDa.trans hDb.symm⟩
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro c1 _ c2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      have h1' : D a = c1 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp h1).1).2
      have h2' : D a = c2 := (Finset.mem_filter.mp (Finset.mem_offDiag.mp h2).1).2
      exact hne (h1'.symm.trans h2')
    rw [hfib_pairs]
    by_cases hM : 2 ≤ (cell v (k v)).card
    · have hUfib : (U.filter (fun e => y e = v)).card = (cell v (k v)).card := by
        congr 1
        ext e
        simp only [U, cell, fib, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heT, heD, _⟩, rfl⟩
          exact ⟨⟨heT, rfl⟩, heD⟩
        · rintro ⟨⟨heT, rfl⟩, heD⟩
          exact ⟨⟨heT, heD, hM⟩, rfl⟩
      rw [hUfib]
      have hfib_sum : ∑ c ∈ C, (cell v c).card = (fib v).card := by
        have hbi : fib v = C.biUnion (fun c => cell v c) := by
          ext e
          simp only [C, cell, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          constructor
          · intro he; exact ⟨D e, ⟨e, he, rfl⟩, he, rfl⟩
          · rintro ⟨_, _, he, _⟩; exact he
        conv_rhs => rw [hbi]
        rw [Finset.card_biUnion]
        intro c1 _ c2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      calc
        ∑ c ∈ C, (cell v c).offDiag.card
            ≤ ∑ c ∈ C, (cell v c).card * (cell v (k v)).card := by
              refine Finset.sum_le_sum fun c _ => ?_
              rw [Finset.offDiag_card]
              have h1 : (cell v c).card * (cell v c).card - (cell v c).card ≤
                  (cell v c).card * (cell v c).card := Nat.sub_le _ _
              exact h1.trans (Nat.mul_le_mul_left _ (hk_max v c))
        _ = (∑ c ∈ C, (cell v c).card) * (cell v (k v)).card := (Finset.sum_mul ..).symm
        _ = (fib v).card * (cell v (k v)).card := by rw [hfib_sum]
        _ ≤ n * (cell v (k v)).card := Nat.mul_le_mul_right _ (hdeg v)
    · have hzero : ∑ c ∈ C, (cell v c).offDiag.card = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        have hle1 : (cell v c).card ≤ 1 := by
          have := hk_max v c
          omega
        rw [Finset.offDiag_card]
        have : (cell v c).card * (cell v c).card ≤ (cell v c).card := by nlinarith
        omega
      rw [hzero]
      exact Nat.zero_le _
  · intro e heU
    obtain ⟨heT, heD, hge2⟩ := Finset.mem_filter.mp heU
    refine ⟨heD, ?_⟩
    have he_cell : e ∈ cell (y e) (k (y e)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heT, rfl⟩, heD⟩
    have h1lt : 1 < (cell (y e) (k (y e))).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    by_cases hea : e = a
    · subst hea
      obtain ⟨hbf, hbD⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbT, hby⟩ := Finset.mem_filter.mp hbf
      exact ⟨b, hbT, hab, hby.symm, heD.trans hbD.symm⟩
    · obtain ⟨haf, haD⟩ := Finset.mem_filter.mp ha
      obtain ⟨haT, hay⟩ := Finset.mem_filter.mp haf
      exact ⟨a, haT, hea, hay.symm, heD.trans haD.symm⟩
