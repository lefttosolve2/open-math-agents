import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1

-- Credit: @dogaozden

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs in
theorem OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1.H1_holds : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1.H1 := by
  intro k hk V _ D hχ T _ hσ
  classical
  -- Gallai–Roy: a directed path on `k` vertices.
  have GR : ∃ g : ℕ → V, (∀ i j, i < k → j < k → g i = g j → i = j) ∧
      ∀ i, i + 1 < k → D.Adj (g i) (g (i + 1)) := by
    by_contra hno
    push_neg at hno
    let Ar : Finset (V × V) := Finset.univ.filter (fun p => D.Adj p.1 p.2 ∧ p.1 ≠ p.2)
    let Acyc : Finset (V × V) → Prop :=
      fun B => ∀ x, ¬ Relation.TransGen (fun a b => (a, b) ∈ B) x x
    have hempty : (∅ : Finset (V × V)) ∈ Ar.powerset.filter Acyc := by
      refine Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun x hx => ?_⟩
      cases hx with
      | single h => simp at h
      | tail _ h => simp at h
    obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image (Ar.powerset.filter Acyc) Finset.card
      ⟨∅, hempty⟩
    obtain ⟨hAsub, hAac⟩ := Finset.mem_filter.1 hA
    have hAsub' : A ⊆ Ar := Finset.mem_powerset.1 hAsub
    let R : V → V → Prop := fun a b => (a, b) ∈ A
    have hRarc : ∀ a b, R a b → D.Adj a b := fun a b h =>
      (Finset.mem_filter.1 (hAsub' h)).2.1
    -- adding a missing arc closes a cycle
    have ins : ∀ u v, D.Adj u v → u ≠ v → (u, v) ∉ A → Relation.ReflTransGen R v u := by
      intro u v huv hne hnot
      have hnac : ¬ Acyc (insert (u, v) A) := by
        intro hac
        have hmem : insert (u, v) A ∈ Ar.powerset.filter Acyc := by
          refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, hac⟩
          exact Finset.insert_subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hne⟩) hAsub'
        have := hmax _ hmem
        rw [Finset.card_insert_of_notMem hnot] at this
        omega
      simp only [Acyc, not_forall, not_not] at hnac
      obtain ⟨w, hw⟩ := hnac
      have key : ∀ x y, Relation.TransGen (fun a b => (a, b) ∈ insert (u, v) A) x y →
          Relation.TransGen R x y ∨ (Relation.ReflTransGen R x u ∧ Relation.ReflTransGen R v y) := by
        intro x y hxy
        induction hxy with
        | single hab =>
          rcases Finset.mem_insert.1 hab with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
          · exact Or.inl (Relation.TransGen.single h)
        | tail _ hbc ih =>
          rcases Finset.mem_insert.1 hbc with h | h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            rcases ih with ih | ih
            · exact Or.inr ⟨ih.to_reflTransGen, Relation.ReflTransGen.refl⟩
            · exact Or.inr ⟨ih.1, Relation.ReflTransGen.refl⟩
          · rcases ih with ih | ih
            · exact Or.inl (ih.tail h)
            · exact Or.inr ⟨ih.1, ih.2.tail h⟩
      rcases key w w hw with h | h
      · exact absurd h (hAac w)
      · exact h.2.trans h.1
    -- chains in the acyclic arc set
    have chain_tg : ∀ (g : ℕ → V) (m : ℕ), (∀ i < m, R (g i) (g (i + 1))) →
        ∀ i j, i < j → j ≤ m → Relation.TransGen R (g i) (g j) := by
      intro g m hc i j hij hjm
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hji : i = j
        · subst hji; exact Relation.TransGen.single (hc i (by omega))
        · exact (ih (by omega) (by omega)).tail (hc j (by omega))
    have chain_inj : ∀ (g : ℕ → V) (m : ℕ), (∀ i < m, R (g i) (g (i + 1))) →
        ∀ i j, i ≤ m → j ≤ m → g i = g j → i = j := by
      intro g m hc i j hi hj hgij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := chain_tg g m hc i j h hj
        rw [hgij] at this
        exact hAac _ this
      · have := chain_tg g m hc j i h hi
        rw [hgij] at this
        exact hAac _ this
    let S : V → Set ℕ := fun v =>
      {m | ∃ g : ℕ → V, g m = v ∧ ∀ i < m, R (g i) (g (i + 1))}
    have hbdd : ∀ v, BddAbove (S v) := by
      intro v
      refine ⟨Fintype.card V, fun m hm => ?_⟩
      obtain ⟨g, -, hc⟩ := hm
      have hinj : Function.Injective (fun i : Fin (m + 1) => g i.val) := by
        intro i j hij
        exact Fin.ext (chain_inj g m hc i.val j.val (by omega) (by omega) hij)
      have := Fintype.card_le_of_injective _ hinj
      simp at this
      omega
    have hne : ∀ v, (S v).Nonempty := fun v => ⟨0, fun _ => v, rfl, fun i hi => absurd hi (by omega)⟩
    have hmem : ∀ v, sSup (S v) ∈ S v := fun v => Nat.sSup_mem (hne v) (hbdd v)
    have hlt : ∀ u v, R u v → sSup (S u) < sSup (S v) := by
      intro u v huv
      obtain ⟨g, hgu, hc⟩ := hmem u
      have : sSup (S u) + 1 ∈ S v := by
        refine ⟨fun i => if i ≤ sSup (S u) then g i else v, by simp, fun i hi => ?_⟩
        by_cases hi' : i + 1 ≤ sSup (S u)
        · simp only [show i ≤ sSup (S u) by omega, hi', if_true]
          exact hc i (by omega)
        · have hieq : i = sSup (S u) := by omega
          simp only [hieq, le_refl, if_true, show ¬ sSup (S u) + 1 ≤ sSup (S u) by omega,
            if_false, hgu]
          exact huv
      exact Nat.lt_of_succ_le (le_csSup (hbdd v) this)
    have hlt' : ∀ u v, Relation.TransGen R u v → sSup (S u) < sSup (S v) := by
      intro u v h
      induction h with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact ih.trans (hlt _ _ h)
    have hsmall : ∀ v, sSup (S v) + 1 < k := by
      intro v
      by_contra hcon
      obtain ⟨g, -, hc⟩ := hmem v
      obtain ⟨i, hi, hni⟩ := hno g (fun i j hi hj hij =>
        chain_inj g _ hc i j (by omega) (by omega) hij)
      exact hni (hRarc _ _ (hc i (by omega)))
    let C : (SimpleGraph.fromRel D.Adj).Coloring (Fin (k - 1)) :=
      SimpleGraph.Coloring.mk (fun v => ⟨sSup (S v), by have := hsmall v; omega⟩) (by
        intro u v huv heq
        rw [SimpleGraph.fromRel_adj] at huv
        obtain ⟨hne', hadj⟩ := huv
        have heq' : sSup (S u) = sSup (S v) := congrArg Fin.val heq
        have key : ∀ x y, x ≠ y → D.Adj x y → sSup (S x) ≠ sSup (S y) := by
          intro x y hxy hd
          by_cases hin : (x, y) ∈ A
          · exact (hlt x y hin).ne
          · have hr := ins x y hd hxy hin
            rcases Relation.reflTransGen_iff_eq_or_transGen.1 hr with h | h
            · exact absurd h hxy
            · exact (hlt' y x h).ne'
        rcases hadj with d | d
        · exact key u v hne' d heq'
        · exact key v u (Ne.symm hne') d heq'.symm)
    have hle := (SimpleGraph.Colorable.chromaticNumber_le ⟨C⟩)
    have h2 : ((2 * k - 2 : ℕ) : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := hχ.trans hle
    have h3 : 2 * k - 2 ≤ k - 1 := by exact_mod_cast h2
    omega
  obtain ⟨g, hginj, hgadj⟩ := GR
  obtain ⟨σ, hσ⟩ := hσ
  refine ⟨fun a => g (σ a).val, ?_, ?_⟩
  · intro a b hab
    exact σ.injective (Fin.ext (hginj _ _ (σ a).isLt (σ b).isLt hab))
  · intro a b hab
    have h := hσ a b hab
    simp only
    rw [h]
    exact hgadj _ (by have := (σ b).isLt; omega)
