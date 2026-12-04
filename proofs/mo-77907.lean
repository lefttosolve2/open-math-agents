import OMAStatements.S_mo_77907

-- Problem: Constructive lower bounds for multicolor Ramsey numbers
-- Upstream: formal-conjectures statements/mo-77907.lean:0 (declaration OMA.S_mo_77907.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo77907
open OMA.S_mo_77907 Finset

theorem words_card (V : Type*) [Fintype V] :
    ∀ t, Fintype.card (Words V t) = (Fintype.card V) ^ t
  | 0 => by
    show Fintype.card PUnit = _
    simp
  | t + 1 => by
    show Fintype.card (V × Words V t) = _
    rw [Fintype.card_prod, words_card V t, pow_succ, mul_comm]

theorem power_symm {V C : Type*} [DecidableEq V] (f : V → V → C) (hf : ∀ x y, f x y = f y x)
    (d : C) : ∀ t (x y : Words V t), powerColor f d t x y = powerColor f d t y x
  | 0, _, _ => rfl
  | t + 1, x, y => by
    show productColor f (powerColor f d t) x y = productColor f (powerColor f d t) y x
    unfold productColor
    by_cases h : x.1 = y.1
    · rw [if_pos h, if_pos h.symm, power_symm f hf d t]
    · rw [if_neg h, if_neg (Ne.symm h), hf]

theorem le_clique {V C : Type*} [Fintype V] (f : V → V → C) (c : C) (S : Finset V)
    (h : Mono f c S) : S.card ≤ cliqueNumber f c := by
  classical
  unfold cliqueNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem clique_le {V C : Type*} [Fintype V] (f : V → V → C) (c : C) (n : ℕ)
    (h : ∀ S, Mono f c S → S.card ≤ n) : cliqueNumber f c ≤ n := by
  classical
  unfold cliqueNumber
  exact Finset.sup_le fun S hS => h S (Finset.mem_filter.1 hS).2

theorem exists_clique {V C : Type*} [Fintype V] (f : V → V → C) (c : C) :
    ∃ S, Mono f c S ∧ S.card = cliqueNumber f c := by
  classical
  unfold cliqueNumber
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup
    ((Finset.univ : Finset (Finset V)).filter (Mono f c))
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => by simp at hx⟩⟩ Finset.card
  exact ⟨S, (Finset.mem_filter.1 hS).2, h.symm⟩

theorem clique_eq {V C : Type*} [Fintype V] (f : V → V → C) (c : C) (n : ℕ)
    (h1 : ∃ S, Mono f c S ∧ S.card = n) (h2 : ∀ S, Mono f c S → S.card ≤ n) :
    cliqueNumber f c = n := by
  obtain ⟨S, hS, rfl⟩ := h1
  exact le_antisymm (clique_le f c _ h2) (le_clique f c S hS)

theorem prod_clique {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (f : V → V → C) (g : W → W → C) (c : C) :
    cliqueNumber (productColor f g) c = cliqueNumber f c * cliqueNumber g c := by
  classical
  apply clique_eq
  · obtain ⟨S, hS, hSc⟩ := exists_clique f c
    obtain ⟨T, hT, hTc⟩ := exists_clique g c
    refine ⟨S ×ˢ T, ?_, by rw [Finset.card_product, hSc, hTc]⟩
    intro x hx y hy hxy
    rw [Finset.mem_product] at hx hy
    unfold productColor
    by_cases h : x.1 = y.1
    · rw [if_pos h]
      have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h h2)
      exact hT _ hx.2 _ hy.2 h2
    · rw [if_neg h]
      exact hS _ hx.1 _ hy.1 h
  · intro U hU
    have hA : Mono f c (U.image Prod.fst) := by
      intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
      have huv : u ≠ v := fun h => hab (by rw [h])
      have h' : productColor f g u v = c := hU u hu v hv huv
      unfold productColor at h'
      rwa [if_neg hab] at h'
    have hfib : ∀ a ∈ U.image Prod.fst, (U.filter fun x => x.1 = a).card ≤ cliqueNumber g c := by
      intro a _
      have hinj : Set.InjOn Prod.snd ((U.filter fun x => x.1 = a) : Set (V × W)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
        exact Prod.ext (hx.2.trans hy.2.symm) hxy
      rw [← Finset.card_image_of_injOn hinj]
      apply le_clique
      intro b hb b' hb' hbb'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb'
      rw [Finset.mem_filter] at hx hy
      have hxy : x ≠ y := fun h => hbb' (by rw [h])
      have h' : productColor f g x y = c := hU x hx.1 y hy.1 hxy
      unfold productColor at h'
      rwa [if_pos (hx.2.trans hy.2.symm)] at h'
    calc U.card ≤ cliqueNumber g c * (U.image Prod.fst).card :=
          Finset.card_le_mul_card_image U _ hfib
      _ ≤ cliqueNumber g c * cliqueNumber f c :=
          Nat.mul_le_mul_left _ (le_clique f c _ hA)
      _ = cliqueNumber f c * cliqueNumber g c := mul_comm _ _

theorem power_clique {V C : Type*} [Fintype V] [DecidableEq V] (f : V → V → C) (d c : C) :
    ∀ t, cliqueNumber (powerColor f d t) c = (cliqueNumber f c) ^ t
  | 0 => by
    apply clique_eq
    · refine ⟨{PUnit.unit}, ?_, rfl⟩
      intro x hx y hy hxy
      exact absurd (Subsingleton.elim (α := PUnit) x y) hxy
    · intro S _
      exact Finset.card_le_univ S
  | t + 1 => by
    have h := prod_clique (W := Words V t) f (powerColor f d t) c
    rw [pow_succ, mul_comm, ← power_clique f d c t, ← h]
    rfl

theorem pairwise_insert {V : Type*} [DecidableEq V] (R : V → V → Prop) (S : Finset V) (v : V)
    (hS : PairwiseOn R S) (hv : ∀ x ∈ S, R v x ∧ R x v) : PairwiseOn R (insert v S) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact (hv y hy).1
  · exact (hv x hx).2
  · exact hS x hx y hy hxy

theorem two_bound {V : Type*} [DecidableEq V] (R : V → V → Prop)
    (hR : ∀ x y, R x y → R y x) :
    ∀ a b (T : Finset V),
      (∀ S ⊆ T, PairwiseOn R S → S.card ≤ a) →
      (∀ S ⊆ T, PairwiseOn (fun x y => ¬ R x y) S → S.card ≤ b) →
      T.card ≤ two a b
  | 0, b, T, hr, _ => by
    rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    · have := hr {v} (by simpa using hv) (by
        intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy)
      simp at this
  | a + 1, 0, T, _, hb => by
    rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    · have := hb {v} (by simpa using hv) (by
        intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy)
      simp at this
  | a + 1, b + 1, T, hr, hb => by
    classical
    rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · simp [h]
    have hsub : T.erase v ⊆ T := Finset.erase_subset v T
    have hRn : ((T.erase v).filter (R v)).card ≤ two a (b + 1) := by
      apply two_bound R hR a (b + 1)
      · intro S hS hp
        have hvS : v ∉ S := fun h => by
          have := hS h
          simp at this
        have hins : insert v S ⊆ T := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact hsub (Finset.filter_subset _ _ (hS hx))
        have := hr (insert v S) hins (pairwise_insert R S v hp (fun x hx => by
          have hx' := (Finset.mem_filter.1 (hS hx)).2
          exact ⟨hx', hR _ _ hx'⟩))
        rw [Finset.card_insert_of_notMem hvS] at this
        omega
      · intro S hS hp
        exact hb S (fun x hx => hsub (Finset.filter_subset _ _ (hS hx))) hp
    have hBn : ((T.erase v).filter (fun x => ¬ R v x)).card ≤ two (a + 1) b := by
      apply two_bound R hR (a + 1) b
      · intro S hS hp
        exact hr S (fun x hx => hsub (Finset.filter_subset _ _ (hS hx))) hp
      · intro S hS hp
        have hvS : v ∉ S := fun h => by
          have := hS h
          simp at this
        have hins : insert v S ⊆ T := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hv
          · exact hsub (Finset.filter_subset _ _ (hS hx))
        have := hb (insert v S) hins (pairwise_insert _ S v hp (fun x hx => by
          have hx' := (Finset.mem_filter.1 (hS hx)).2
          exact ⟨hx', fun h => hx' (hR _ _ h)⟩))
        rw [Finset.card_insert_of_notMem hvS] at this
        omega
    have hT : (T.erase v).card + 1 = T.card := Finset.card_erase_add_one hv
    have hsplit := Finset.card_filter_add_card_filter_not (s := T.erase v) (R v)
    rw [two]
    omega

theorem bucket_bound {V K : Type*} [DecidableEq V] [DecidableEq K] (f : V → V → K)
    (hf : ∀ x y, f x y = f y x) (s : ℕ)
    (hs : ∀ c (T : Finset V), Mono f c T → T.card ≤ s) :
    ∀ q (Q : Finset K) (T : Finset V), Q.card = q →
      PairwiseOn (fun x y => f x y ∈ Q) T → T.card ≤ bucketBound q s
  | 0, Q, T, hQ, hT => by
    rw [Finset.card_eq_zero] at hQ
    subst hQ
    show T.card ≤ 1
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra h
    simpa using hT a ha b hb h
  | q + 1, Q, T, hQ, hT => by
    obtain ⟨j, hj⟩ : Q.Nonempty := by
      rw [← Finset.card_pos, hQ]; omega
    show T.card ≤ two s (bucketBound q s)
    apply two_bound (fun x y => f x y = j) (fun x y h => (hf y x).trans h) s (bucketBound q s) T
    · intro S _ hp
      exact hs j S hp
    · intro S hS hp
      apply bucket_bound f hf s hs q (Q.erase j) S
      · rw [Finset.card_erase_of_mem hj, hQ]; rfl
      · intro x hx y hy hxy
        exact Finset.mem_erase.2 ⟨hp x hx y hy hxy, hT x (hS hx) y (hS hy) hxy⟩

theorem regroup_clique_le {V K D : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    [DecidableEq D] (f : V → V → K) (hf : ∀ x y, f x y = f y x) (s : ℕ)
    (hs : ∀ c (T : Finset V), Mono f c T → T.card ≤ s) (g : K → D) (c : D) :
    cliqueNumber (regroup f g) c ≤ bucketBound ((Finset.univ.filter (fun j => g j = c)).card) s := by
  apply clique_le
  intro T hT
  apply bucket_bound f hf s hs _ _ T rfl
  intro x hx y hy hxy
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hT x hx y hy hxy⟩

theorem base_tri : ∀ x y z : Fin 16, x ≠ y → x ≠ z → y ≠ z →
    base x y = base x z → base x y = base y z → False := by
  decide

theorem base_mono : ∀ c (T : Finset (Fin 16)), Mono base c T → T.card ≤ 2 := by
  intro c T hT
  by_contra h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := (Finset.two_lt_card (s := T)).1 (by omega)
  exact base_tri x y z hxy hxz hyz ((hT x hx y hy hxy).trans (hT x hx z hz hxz).symm)
    ((hT x hx y hy hxy).trans (hT y hy z hz hyz).symm)

theorem base_symm : ∀ x y : Fin 16, base x y = base y x := by
  intro x y
  unfold base
  rw [Nat.xor_comm]

theorem merged_false : cliqueNumber merged false = 2 := by
  apply le_antisymm
  · have h := regroup_clique_le base base_symm 2 base_mono merge false
    have h1 : (Finset.univ.filter (fun j => merge j = false)).card = 1 := by decide
    have h2 : bucketBound 1 2 = 2 := by simp [bucketBound, two]
    rw [h1, h2] at h
    exact h
  · have h : Mono merged false ({0, 1} : Finset (Fin 16)) := by
      unfold Mono PairwiseOn
      decide
    exact le_clique merged false _ h

theorem merged_true : cliqueNumber merged true = 5 := by
  apply le_antisymm
  · have h := regroup_clique_le base base_symm 2 base_mono merge true
    have h1 : (Finset.univ.filter (fun j => merge j = true)).card = 2 := by decide
    have h2 : bucketBound 2 2 = 5 := by simp [bucketBound, two]
    rw [h1, h2] at h
    exact h
  · have h : Mono merged true ({1, 2, 4, 8, 15} : Finset (Fin 16)) := by
      unfold Mono PairwiseOn
      decide
    exact le_clique merged true _ h

end Mo77907

open OMA.S_mo_77907 in
theorem OMA.solution : type_of% @OMA.S_mo_77907.main := by
  refine ⟨?_, Mo77907.base_mono, ?_⟩
  · intro r k₁ k₂ s f hf hs g d t
    refine ⟨?_, ?_, ?_⟩
    · rw [Mo77907.words_card, Fintype.card_fin]
    · exact Mo77907.power_symm _ (fun x y => by
        show g (f x y) = g (f y x)
        rw [hf]) d t
    · intro c
      have h := Mo77907.power_clique (regroup f g) d c t
      refine ⟨h, ?_⟩
      rw [h]
      exact Nat.pow_le_pow_left (Mo77907.regroup_clique_le f hf s hs g c) t
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Mo77907.words_card, Fintype.card_fin]
    · exact Mo77907.power_symm _ (fun x y => by
        show merge (base x y) = merge (base y x)
        rw [Mo77907.base_symm]) false t
    · rw [Mo77907.power_clique, Mo77907.merged_false]
    · rw [Mo77907.power_clique, Mo77907.merged_true]
