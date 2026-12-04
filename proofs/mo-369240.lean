import OMAStatements.S_mo_369240
open OMA.S_mo_369240

private lemma oma_superset_count {α : Type*} [DecidableEq α]
    (V A : Finset α) (hA : A ⊆ V) (k : ℕ) :
    ((V.powersetCard k).filter (fun S => A ⊆ S)).card =
      if A.card ≤ k then (V.card - A.card).choose (k - A.card) else 0 := by
  by_cases hk : A.card ≤ k
  · rw [if_pos hk, ← Finset.card_sdiff_of_subset hA, ← Finset.card_powersetCard]
    apply Finset.card_bij (fun S _ => S \ A)
    · intro S hS
      obtain ⟨hS, hAS⟩ := Finset.mem_filter.mp hS
      obtain ⟨hSV, hSk⟩ := Finset.mem_powersetCard.mp hS
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hSV hxS, hxA⟩
      · rw [Finset.card_sdiff_of_subset hAS, hSk]
    · intro S hS R hR h
      have hAS := (Finset.mem_filter.mp hS).2
      have hAR := (Finset.mem_filter.mp hR).2
      calc
        S = (S \ A) ∪ A := (Finset.sdiff_union_of_subset hAS).symm
        _ = (R \ A) ∪ A := by rw [h]
        _ = R := Finset.sdiff_union_of_subset hAR
    · intro R hR
      obtain ⟨hRV, hRk⟩ := Finset.mem_powersetCard.mp hR
      have hd : Disjoint A R := Finset.disjoint_left.mpr fun x hxA hxR =>
        (Finset.mem_sdiff.mp (hRV hxR)).2 hxA
      refine ⟨A ∪ R, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩,
        Finset.union_sdiff_cancel_left hd⟩
      · exact Finset.union_subset hA fun x hx => (Finset.mem_sdiff.mp (hRV hx)).1
      · rw [Finset.card_union_of_disjoint hd, hRk]
        omega
      · exact Finset.subset_union_left
  · rw [if_neg hk]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hS, hAS⟩ := Finset.mem_filter.mp hS
    have hc := Finset.card_le_card hAS
    rw [(Finset.mem_powersetCard.mp hS).2] at hc
    exact hk hc

private lemma oma_powerset_sign {α : Type*} [DecidableEq α] (E : Finset α) :
    (∑ U ∈ E.powerset, (-1 : ℤ) ^ U.card) = if E = ∅ then 1 else 0 := by
  have hp := Finset.prod_add (fun _ : α => (-1 : ℤ)) (fun _ => (1 : ℤ)) E
  simp only [neg_add_cancel, Finset.prod_const, one_pow, mul_one] at hp
  rw [← hp]
  by_cases h : E = ∅
  · simp [h]
  · have hc : E.card ≠ 0 := fun hc => h (Finset.card_eq_zero.mp hc)
    simp [h, zero_pow hc]

private lemma oma_count {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α)) (hE : ∀ e ∈ E, e ⊆ V) (k : ℕ) :
    (∑ U ∈ E.powerset, (-1 : ℤ) ^ U.card *
      (if (U.biUnion id).card ≤ k then
        ((V.card - (U.biUnion id).card).choose (k - (U.biUnion id).card) : ℤ)
       else 0)) =
    (((V.powersetCard k).filter (fun S => ∀ e ∈ E, ¬ e ⊆ S)).card : ℤ) := by
  classical
  have hsub (U : Finset (Finset α)) (S : Finset α) :
      U.biUnion id ⊆ S ↔ ∀ e ∈ U, e ⊆ S := by
    constructor
    · intro h e he x hx
      exact h (Finset.mem_biUnion.mpr ⟨e, he, hx⟩)
    · intro h x hx
      obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
      exact h e he hx
  calc
    _ = ∑ U ∈ E.powerset, ∑ S ∈ V.powersetCard k,
        if U.biUnion id ⊆ S then (-1 : ℤ) ^ U.card else 0 := by
      apply Finset.sum_congr rfl
      intro U hU
      have hUV := (hsub U V).mpr fun e he => hE e (Finset.mem_powerset.mp hU he)
      have hc := oma_superset_count V (U.biUnion id) hUV k
      have hcast := congrArg (fun m : ℕ => (m : ℤ)) hc
      push_cast at hcast
      rw [← hcast, ← Finset.sum_boole, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : U.biUnion id ⊆ S <;> simp [h]
    _ = ∑ S ∈ V.powersetCard k, ∑ U ∈ E.powerset,
        if U.biUnion id ⊆ S then (-1 : ℤ) ^ U.card else 0 := Finset.sum_comm
    _ = _ := by
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro S _
      rw [← Finset.sum_filter]
      have hfilter : (E.powerset.filter fun U => U.biUnion id ⊆ S) =
          (E.filter fun e => e ⊆ S).powerset := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, hsub]
        constructor
        · intro h e he
          exact Finset.mem_filter.mpr ⟨h.1 he, h.2 e he⟩
        · intro h
          exact ⟨fun e he => (Finset.mem_filter.mp (h he)).1,
            fun e he => (Finset.mem_filter.mp (h he)).2⟩
      rw [hfilter, oma_powerset_sign]
      congr 1
      simp [Finset.eq_empty_iff_forall_notMem]

private lemma oma_avoids_edges {F : Type} [Field F] [Fintype F] {n : ℕ}
    (T : Finset F) (S : Finset (Point F n)) :
    avoids T S ↔ ∀ e ∈ edges n T, ¬ e ⊆ S := by
  classical
  have hedges (e : Finset (Point F n)) :
      e ∈ edges n T ↔ ∃ t ∈ T, ∃ x y : Point F n, y ≠ x ∧ e = {x, y, third t x y} := by
    simp [edges, Finset.mem_biUnion, Finset.mem_image, eq_comm]
  constructor
  · intro h e he hS
    obtain ⟨t, ht, x, y, hyx, rfl⟩ := (hedges e).mp he
    exact h t ht x (hS (by simp)) y (hS (by simp)) hyx.symm (hS (by simp))
  · intro h t ht x hx y hy hxy hz
    refine h {x, y, third t x y} ((hedges _).mpr ⟨t, ht, x, y, hxy.symm, rfl⟩) ?_
    intro z hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

private lemma oma_coordinates {F : Type} [Field F] {n : ℕ}
    (t a b : F) (x y : Point F n) :
    third t (third a x y) (third b x y) = third ((1 - t) * a + t * b) x y := by
  funext i
  simp only [third]
  ring

private lemma oma_distinct {F : Type} [Field F] {n : ℕ} {a b : F}
    {x y : Point F n} (hab : a ≠ b) (hxy : x ≠ y) :
    third a x y ≠ third b x y := by
  intro h
  apply hxy
  funext i
  have hi := congrFun h i
  simp only [third] at hi
  have hz : (a - b) * (y i - x i) = 0 := by linear_combination hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))).symm

private lemma oma_mod11 (t : ZMod 11)
    (ht : t ∈ ({3,4,5,7,8,9} : Finset (ZMod 11))) :
    ∃ a b c : ZMod 11,
      (a = 0 ∨ a = 1 ∨ a = t) ∧ (b = 0 ∨ b = 1 ∨ b = t) ∧
      (c = 0 ∨ c = 1 ∨ c = t) ∧ a ≠ b ∧ (1 - 3) * a + 3 * b = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 4, 1, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨5, 0, 1, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨7, 1, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 8, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 0, 9, by decide, by decide, by decide, by decide, by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_369240.main := by
  classical
  constructor
  · intro F _ _ n k T _ _
    let V : Finset (Point F n) := Finset.univ
    have hv : V.card = Fintype.card F ^ n := by
      simp [V]
    have hc := oma_count V (edges n T) (fun _ _ => Finset.subset_univ _) k
    rw [hv] at hc
    have hc' : exactCount n k T =
        (((V.powersetCard k).filter (fun S => ∀ e ∈ edges n T, ¬ e ⊆ S)).card : ℤ) := by
      unfold exactCount
      dsimp only
      convert hc using 1
      congr 2
      ext S
      simp only [Finset.mem_filter]
    rw [hc']
    constructor
    · rintro ⟨S, hSk, hS⟩
      have hm : S ∈ (V.powersetCard k).filter (fun S => ∀ e ∈ edges n T, ¬ e ⊆ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩,
          (oma_avoids_edges T S).mp hS⟩
      exact_mod_cast Finset.card_pos.mpr ⟨S, hm⟩
    · intro h
      have hn : 0 < ((V.powersetCard k).filter (fun S => ∀ e ∈ edges n T, ¬ e ⊆ S)).card := by
        exact_mod_cast h
      obtain ⟨S, hm⟩ := Finset.card_pos.mp hn
      obtain ⟨hSk, hS⟩ := Finset.mem_filter.mp hm
      exact ⟨S, (Finset.mem_powersetCard.mp hSk).2, (oma_avoids_edges T S).mpr hS⟩
  · intro n S
    have : Fact (Nat.Prime 11) := ⟨by decide⟩
    constructor
    · intro h t ht
      rw [Finset.mem_singleton] at ht
      subst t
      exact h 3 (by simp)
    · intro h t ht x hx y hy hxy hz
      obtain ⟨a, b, c, ha, hb, hc, hab, he⟩ := oma_mod11 t ht
      have hm (d : ZMod 11) (hd : d = 0 ∨ d = 1 ∨ d = t) :
          third d x y ∈ S := by
        rcases hd with rfl | rfl | rfl
        · have e : third 0 x y = x := by
            funext i
            simp [third]
          rwa [e]
        · have e : third 1 x y = y := by
            funext i
            simp [third]
          rwa [e]
        · exact hz
      have hh := h 3 (by simp) (third a x y) (hm a ha) (third b x y) (hm b hb)
        (oma_distinct hab hxy)
      rw [oma_coordinates, he] at hh
      exact hh (hm c hc)
