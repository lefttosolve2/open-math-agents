import OMAStatements.S_arxiv_1911_03569
import Mathlib

/-!
(1) A circuit equals the support of any witness vector, by minimality.
(2) Strong induction on the support size: if the support of w is not a circuit, a vector u with
smaller support either keeps e (recurse on u) or lets us cancel a coordinate f of w via
w - (w f / u f) u (recurse on it).
(3) Over an infinite field, v + t w has support supp v ∪ supp w for a generic t; induct over S,
adding circuit supports one at a time.
-/

open OMA.S_arxiv_1911_03569 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03569.main := by
  intro k E _ _ V
  classical
  have hmem : ∀ (v : E → k) (e : E), e ∈ coordinateSupport v ↔ v e ≠ 0 := by
    intro v e
    simp [coordinateSupport]
  have part1 : ∀ S : Finset E, circuit V S → ∃ v ∈ V, S = coordinateSupport v := by
    intro S ⟨⟨v, hv, hv0, hsub⟩, hmin⟩
    refine ⟨v, hv, ?_⟩
    by_contra hne
    exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩)
      ⟨v, hv, hv0, subset_rfl⟩
  have part2 : ∀ n : ℕ, ∀ w ∈ V, ∀ e : E, w e ≠ 0 → (coordinateSupport w).card = n →
      ∃ S : Finset E, circuit V S ∧ e ∈ S ∧ S ⊆ coordinateSupport w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro w hw e he hn
    by_cases hc : circuit V (coordinateSupport w)
    · exact ⟨_, hc, (hmem w e).2 he, subset_rfl⟩
    · have hdep : dependent V (coordinateSupport w) := by
        refine ⟨w, hw, ?_, subset_rfl⟩
        intro h0
        exact he (by rw [h0]; rfl)
      have hex : ∃ T ⊂ coordinateSupport w, dependent V T := by
        by_contra hno
        exact hc ⟨hdep, fun T hT hd => hno ⟨T, hT, hd⟩⟩
      obtain ⟨T, hT, u, hu, hu0, huT⟩ := hex
      have hus : coordinateSupport u ⊂ coordinateSupport w :=
        Finset.ssubset_of_subset_of_ssubset huT hT
      by_cases hue : u e = 0
      · obtain ⟨f, hf⟩ := Function.ne_iff.mp hu0
        have hf' : u f ≠ 0 := hf
        have hwf : w f ≠ 0 := (hmem w f).1 (hus.subset ((hmem u f).2 hf'))
        obtain ⟨w', hw'⟩ : ∃ w', w' = w - (w f / u f) • u := ⟨_, rfl⟩
        have hw'x : ∀ x, w' x = w x - w f / u f * u x := by
          intro x
          rw [hw', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hw'V : w' ∈ V := by
          rw [hw']
          exact V.sub_mem hw (V.smul_mem _ hu)
        have hw'e : w' e ≠ 0 := by
          rw [hw'x, hue, mul_zero, sub_zero]
          exact he
        have hw'f : w' f = 0 := by
          rw [hw'x, div_mul_cancel₀ _ hf', sub_self]
        have hsubw : coordinateSupport w' ⊆ coordinateSupport w := by
          intro x hx
          rw [hmem] at hx ⊢
          intro hwx
          have hux : u x = 0 := by
            by_contra hux
            exact ((hmem w x).1 (hus.subset ((hmem u x).2 hux))) hwx
          exact hx (by rw [hw'x, hwx, hux, mul_zero, sub_zero])
        have hsub' : coordinateSupport w' ⊂ coordinateSupport w :=
          (Finset.ssubset_iff_of_subset hsubw).2
            ⟨f, (hmem w f).2 hwf, fun h => (hmem w' f).1 h hw'f⟩
        obtain ⟨S, hS, heS, hSsub⟩ :=
          ih _ (by rw [← hn]; exact Finset.card_lt_card hsub') w' hw'V e hw'e rfl
        exact ⟨S, hS, heS, hSsub.trans hsubw⟩
      · obtain ⟨S, hS, heS, hSsub⟩ :=
          ih _ (by rw [← hn]; exact Finset.card_lt_card hus) u hu e hue rfl
        exact ⟨S, hS, heS, hSsub.trans hus.subset⟩
  have comb : Infinite k → ∀ v w : E → k, ∃ t : k,
      coordinateSupport (v + t • w) = coordinateSupport v ∪ coordinateSupport w := by
    intro hk v w
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      (insert 0 ((coordinateSupport v ∩ coordinateSupport w).image (fun x => -(v x) / w x)))
    rw [Finset.mem_insert, not_or, Finset.mem_image, not_exists] at ht
    obtain ⟨ht0, htB⟩ := ht
    refine ⟨t, Finset.ext fun x => ?_⟩
    rw [Finset.mem_union, hmem, hmem, hmem, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwx : w x = 0
    · rw [hwx, mul_zero, add_zero]
      exact ⟨Or.inl, fun h => h.resolve_right (not_not.2 rfl)⟩
    · by_cases hvx : v x = 0
      · rw [hvx, zero_add]
        exact iff_of_true (mul_ne_zero ht0 hwx) (Or.inr hwx)
      · refine iff_of_true ?_ (Or.inl hvx)
        intro h
        apply htB x
        refine ⟨Finset.mem_inter.2 ⟨(hmem v x).2 hvx, (hmem w x).2 hwx⟩, ?_⟩
        rw [div_eq_iff hwx]
        linear_combination -h
  refine ⟨part1, fun v hv e he => part2 _ v hv e ((hmem v e).1 he) rfl, fun hk S hS => ?_⟩
  have key : ∀ A : Finset E, A ⊆ S →
      ∃ v ∈ V, A ⊆ coordinateSupport v ∧ coordinateSupport v ⊆ S := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, V.zero_mem, Finset.empty_subset _, fun x hx => ((hmem 0 x).1 hx rfl).elim⟩
    | insert a A _ ih =>
      intro hAS
      obtain ⟨v, hv, hAv, hvS⟩ := ih ((Finset.subset_insert a A).trans hAS)
      obtain ⟨C, hC, haC, hCS⟩ := hS a (hAS (Finset.mem_insert_self a A))
      obtain ⟨w, hw, hCw⟩ := part1 C hC
      obtain ⟨t, ht⟩ := comb hk v w
      refine ⟨v + t • w, V.add_mem hv (V.smul_mem t hw), ?_, ?_⟩
      · rw [ht, Finset.insert_subset_iff]
        refine ⟨Finset.mem_union_right _ ?_, hAv.trans Finset.subset_union_left⟩
        rw [← hCw]
        exact haC
      · rw [ht, ← hCw]
        exact Finset.union_subset hvS hCS
  obtain ⟨v, hv, h1, h2⟩ := key S subset_rfl
  exact ⟨v, hv, Finset.Subset.antisymm h2 h1⟩
