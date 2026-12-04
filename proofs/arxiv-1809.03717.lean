import OMAStatements.S_arxiv_1809_03717

open Set Function OMA.S_arxiv_1809_03717

private lemma shift_continuous {d : ℕ} {A : Type*} [TopologicalSpace A] (v : Fin d → ℤ) :
    Continuous (shift (A := A) v) := by
  unfold shift
  exact continuous_pi fun p => continuous_apply (p + v)

private lemma shift_injective {d : ℕ} {A : Type*} (v : Fin d → ℤ) :
    Injective (shift (A := A) v) := by
  intro x y h
  funext q
  have hq := congrFun h (q - v)
  simpa [shift] using hq

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  classical
  intro d A B _ _ _ _ _ _ X Y hX_closed hY_closed hX hY φ hφ_cont hφ_surj hsemi v y hy_ur
  let T : X → X := shiftOn X hX v
  let S : Y → Y := shiftOn Y hY v
  have hT_cont : Continuous T := by
    refine Continuous.subtype_mk ?_ _
    exact (shift_continuous v).comp continuous_subtype_val
  have hS_cont : Continuous S := by
    refine Continuous.subtype_mk ?_ _
    exact (shift_continuous v).comp continuous_subtype_val
  have hT_inj : Injective T := fun x₁ x₂ h =>
    Subtype.ext (shift_injective v (congrArg Subtype.val h))
  haveI : CompactSpace A := Finite.compactSpace
  haveI : CompactSpace ((Fin d → ℤ) → A) := Pi.compactSpace
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp hX_closed.isCompact
  haveI : T2Space X := inferInstance
  let Oy : Set Y := closure (range fun n : ℕ => S^[n] y)
  have hOy_closed : IsClosed Oy := isClosed_closure
  have hOy_inv : MapsTo S Oy Oy := by
    have h1 : MapsTo S (range fun n : ℕ => S^[n] y) (range fun n : ℕ => S^[n] y) := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' S n y⟩
    exact h1.closure hS_cont
  have hsemi_v : Semiconj φ T S := hsemi v
  let fam : Set (Set X) := {K | K.Nonempty ∧ IsClosed K ∧ MapsTo T K K ∧ K ⊆ φ ⁻¹' Oy}
  have hfam_top : φ ⁻¹' Oy ∈ fam := by
    obtain ⟨x₀, hx₀⟩ := hφ_surj y
    refine ⟨⟨x₀, ?_⟩, hOy_closed.preimage hφ_cont, ?_, Subset.rfl⟩
    · rw [mem_preimage, hx₀]
      exact subset_closure ⟨0, rfl⟩
    · intro x hx
      rw [mem_preimage] at hx ⊢
      rw [hsemi_v x]
      exact hOy_inv hx
  have hzorn : ∃ M ∈ fam, ∀ K ∈ fam, K ⊆ M → K = M := by
    have hchain : ∀ c ⊆ fam, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ fam, ∀ K ∈ c, lb ⊆ K := by
      intro c hc_sub hc_chain hc_ne
      refine ⟨⋂ K ∈ c, K, ?_, fun K hK => biInter_subset_of_mem hK⟩
      have hne_inter : (⋂ K ∈ c, K).Nonempty := by
        have hdir : Directed (· ⊇ ·) (fun K : c => (K : Set X)) := by
          intro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
          rcases hc_chain.total hK₁ hK₂ with h12 | h21
          · exact ⟨⟨K₁, hK₁⟩, Subset.rfl, h12⟩
          · exact ⟨⟨K₂, hK₂⟩, h21, Subset.rfl⟩
        haveI : Nonempty c := hc_ne.to_subtype
        have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          (fun K : c => (K : Set X)) hdir
          (fun K => (hc_sub K.2).1)
          (fun K => (hc_sub K.2).2.1.isCompact)
          (fun K => (hc_sub K.2).2.1)
        simpa [iInter_coe_set] using hne
      refine ⟨hne_inter, isClosed_biInter fun K hK => (hc_sub hK).2.1, ?_, ?_⟩
      · intro x hx
        simp only [mem_iInter] at hx ⊢
        intro K hK
        exact (hc_sub hK).2.2.1 (hx K hK)
      · obtain ⟨K₀, hK₀⟩ := hc_ne
        exact (biInter_subset_of_mem hK₀).trans (hc_sub hK₀).2.2.2
    obtain ⟨M, _, hM_min⟩ := zorn_superset_nonempty fam hchain (φ ⁻¹' Oy) hfam_top
    exact ⟨M, hM_min.prop, fun K hK hsub => hM_min.eq_of_le hK hsub⟩
  obtain ⟨M, ⟨hM_ne, hM_closed, hM_inv, hM_sub⟩, hM_min⟩ := hzorn
  have horb_eq_M : ∀ z ∈ M, closure (range fun n : ℕ => T^[n] z) = M := by
    intro z hz
    have hcl_sub : closure (range fun n : ℕ => T^[n] z) ⊆ M := by
      refine closure_minimal ?_ hM_closed
      rintro _ ⟨n, rfl⟩
      exact hM_inv.iterate n hz
    have hcl_inv : MapsTo T (closure (range fun n : ℕ => T^[n] z))
        (closure (range fun n : ℕ => T^[n] z)) := by
      have h1 : MapsTo T (range fun n : ℕ => T^[n] z) (range fun n : ℕ => T^[n] z) := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n + 1, Function.iterate_succ_apply' T n z⟩
      exact h1.closure hT_cont
    have hcl_mem : closure (range fun n : ℕ => T^[n] z) ∈ fam :=
      ⟨⟨z, subset_closure ⟨0, rfl⟩⟩, isClosed_closure, hcl_inv, hcl_sub.trans hM_sub⟩
    exact hM_min _ hcl_mem hcl_sub
  have himg_eq : φ '' M = Oy := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hM_sub hx
    · obtain ⟨x₀, hx₀⟩ := hM_ne
      have hφx₀ : φ x₀ ∈ Oy := hM_sub hx₀
      have hOy_eq : closure (range fun n : ℕ => S^[n] (φ x₀)) = Oy := hy_ur (φ x₀) hφx₀
      rw [← hOy_eq]
      have himg_closed : IsClosed (φ '' M) := (hM_closed.isCompact.image hφ_cont).isClosed
      refine closure_minimal ?_ himg_closed
      rintro _ ⟨n, rfl⟩
      refine ⟨T^[n] x₀, hM_inv.iterate n hx₀, ?_⟩
      exact (hsemi_v.iterate_right n) x₀
  have hy_mem_img : y ∈ φ '' M := by
    rw [himg_eq]
    exact subset_closure ⟨0, rfl⟩
  obtain ⟨x, hxM, hφx⟩ := hy_mem_img
  refine ⟨x, hφx, ?_, ?_⟩
  · intro z hz
    rw [horb_eq_M x hxM] at hz ⊢
    exact horb_eq_M z hz
  · intro hX_cnt
    haveI : CompactSpace M := isCompact_iff_compactSpace.mp hM_closed.isCompact
    haveI : Nonempty M := hM_ne.to_subtype
    haveI : Countable X := hX_cnt.to_subtype
    haveI : Countable M := Subtype.countable
    have hisol : ∃ m₀ : M, IsOpen ({m₀} : Set M) := by
      by_contra hno
      push_neg at hno
      have hdense : ∀ m : M, Dense (({m} : Set M)ᶜ) := by
        intro m
        rw [dense_iff_closure_eq]
        have hnot_open : ¬ IsOpen ({m} : Set M) := hno m
        have hint : interior ({m} : Set M) = ∅ := by
          by_contra hne
          obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
          have ham : a = m := mem_singleton_iff.mp (interior_subset ha)
          subst ham
          have hsub : ({a} : Set M) ⊆ interior ({a} : Set M) := singleton_subset_iff.mpr ha
          have heq : interior ({a} : Set M) = {a} := Subset.antisymm interior_subset hsub
          exact hnot_open (heq ▸ isOpen_interior)
        rw [closure_compl, hint, compl_empty]
      have hopen : ∀ m : M, IsOpen (({m} : Set M)ᶜ) := fun m => isClosed_singleton.isOpen_compl
      have hdense_inter : Dense (⋂ m : M, ({m} : Set M)ᶜ) :=
        dense_iInter_of_isOpen (fun m => hopen m) (fun m => hdense m)
      have hemp : (⋂ m : M, ({m} : Set M)ᶜ) = ∅ := by
        ext m; simp
      rw [hemp] at hdense_inter
      exact absurd hdense_inter.nonempty not_nonempty_empty
    obtain ⟨⟨m₀, hm₀M⟩, hisol_m₀⟩ := hisol
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hisol_m₀
    have hm₀_in_U : m₀ ∈ U := by
      have : (⟨m₀, hm₀M⟩ : M) ∈ ({⟨m₀, hm₀M⟩} : Set M) := rfl
      rw [← hU_eq] at this
      exact this
    have hU_inter : U ∩ M = {m₀} := by
      ext z
      constructor
      · rintro ⟨hzU, hzM⟩
        have : (⟨z, hzM⟩ : M) ∈ Subtype.val ⁻¹' U := hzU
        rw [hU_eq, mem_singleton_iff] at this
        exact congrArg Subtype.val this
      · rintro rfl
        exact ⟨hm₀_in_U, hm₀M⟩
    have hm₀_cl_x : m₀ ∈ closure (range fun n : ℕ => T^[n] x) := by
      rw [horb_eq_M x hxM]; exact hm₀M
    obtain ⟨_, hkU, k, rfl⟩ := mem_closure_iff.mp hm₀_cl_x U hU_open hm₀_in_U
    have hTk : T^[k] x = m₀ := by
      have : T^[k] x ∈ U ∩ M := ⟨hkU, hM_inv.iterate k hxM⟩
      rwa [hU_inter, mem_singleton_iff] at this
    have hTm₀M : T m₀ ∈ M := hM_inv hm₀M
    have hm₀_cl_Tm₀ : m₀ ∈ closure (range fun n : ℕ => T^[n] (T m₀)) := by
      rw [horb_eq_M (T m₀) hTm₀M]; exact hm₀M
    obtain ⟨_, hjU, j, rfl⟩ := mem_closure_iff.mp hm₀_cl_Tm₀ U hU_open hm₀_in_U
    have hTj : T^[j] (T m₀) = m₀ := by
      have : T^[j] (T m₀) ∈ U ∩ M := ⟨hjU, hM_inv.iterate j hTm₀M⟩
      rwa [hU_inter, mem_singleton_iff] at this
    refine ⟨j + 1, Nat.succ_pos j, ?_⟩
    apply hT_inj.iterate k
    calc T^[k] (T^[j + 1] x)
        = T^[j + 1] (T^[k] x) := by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
      _ = T^[j] (T m₀) := by rw [hTk, Function.iterate_succ_apply]
      _ = m₀ := hTj
      _ = T^[k] x := hTk.symm
