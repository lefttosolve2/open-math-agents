import OMAStatements.S_arxiv_1809_03717
import Mathlib

open Set Function OMA.S_arxiv_1809_03717

theorem exists_minimal_set {X : Type*} [TopologicalSpace X] [CompactSpace X] (T : X → X)
    (K : Set X) (hK : IsClosed K) (hKne : K.Nonempty) (hKi : Set.MapsTo T K K) :
    ∃ M ⊆ K, M.Nonempty ∧ IsClosed M ∧ Set.MapsTo T M M ∧
      ∀ C ⊆ M, C.Nonempty → IsClosed C → Set.MapsTo T C C → C = M := by
  let S : Set (Set X) := {C | C ⊆ K ∧ C.Nonempty ∧ IsClosed C ∧ Set.MapsTo T C C}
  obtain ⟨M, hM⟩ := zorn_superset S (by
    intro c hcS hch
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨K, ⟨subset_rfl, hKne, hK, hKi⟩, by simp⟩
    · haveI : Nonempty c := hne.to_subtype
      refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => Set.sInter_subset_of_mem hs⟩
      · obtain ⟨s, hs⟩ := hne
        exact (Set.sInter_subset_of_mem hs).trans (hcS hs).1
      · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
          (fun a ha b hb => by
            by_cases hab : a = b
            · exact ⟨a, ha, subset_rfl, hab ▸ subset_rfl⟩
            · rcases hch ha hb hab with h | h
              · exact ⟨a, ha, subset_rfl, h⟩
              · exact ⟨b, hb, h, subset_rfl⟩)
          (fun U hU => (hcS hU).2.1)
          (fun U hU => (hcS hU).2.2.1.isCompact) (fun U hU => (hcS hU).2.2.1)
      · exact isClosed_sInter (fun U hU => (hcS hU).2.2.1)
      · intro x hx
        rw [Set.mem_sInter] at hx ⊢
        exact fun U hU => (hcS hU).2.2.2 (hx U hU))
  obtain ⟨⟨hMK, hMne, hMc, hMi⟩, hmin⟩ := hM
  exact ⟨M, hMK, hMne, hMc, hMi, fun C hCM hCne hCc hCi =>
    le_antisymm hCM (hmin ⟨hCM.trans hMK, hCne, hCc, hCi⟩ hCM)⟩

theorem orb_mem {X : Type*} [TopologicalSpace X] (T : X → X) (x : X) :
    x ∈ closure (range fun n : ℕ => T^[n] x) := subset_closure ⟨0, rfl⟩

theorem orb_inv {X : Type*} [TopologicalSpace X] {T : X → X} (hT : Continuous T) (x : X) :
    MapsTo T (closure (range fun n : ℕ => T^[n] x)) (closure (range fun n : ℕ => T^[n] x)) := by
  intro z hz
  have h1 : T '' closure (range fun n : ℕ => T^[n] x) ⊆ closure (T '' range fun n : ℕ => T^[n] x) :=
    image_closure_subset_closure_image hT
  have h2 : T '' (range fun n : ℕ => T^[n] x) ⊆ range fun n : ℕ => T^[n] x := by
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n + 1, iterate_succ_apply' T n x⟩
  exact closure_mono h2 (h1 ⟨z, hz, rfl⟩)

theorem orb_sub {X : Type*} [TopologicalSpace X] {T : X → X} {M : Set X} (hM : IsClosed M)
    (hMi : MapsTo T M M) {x : X} (hx : x ∈ M) : closure (range fun n : ℕ => T^[n] x) ⊆ M := by
  apply closure_minimal _ hM
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact hx
  | succ n ih =>
    show T^[n + 1] x ∈ M
    rw [iterate_succ_apply']
    exact hMi ih

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_03717.main := by
  intro d A B _ _ _ _ _ _ X Y hXc hYc hX hY φ hφc hφs hsemi v y hy
  set T := shiftOn X hX v with hTdef
  set S := shiftOn Y hY v with hSdef
  haveI : CompactSpace X := isCompact_iff_compactSpace.mp hXc.isCompact
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    exact continuous_pi fun p => (continuous_apply (p + v)).comp continuous_subtype_val
  have hS : Continuous S := by
    apply Continuous.subtype_mk
    exact continuous_pi fun p => (continuous_apply (p + v)).comp continuous_subtype_val
  set Oy := closure (range fun n : ℕ => S^[n] y) with hOy
  have hOyc : IsClosed Oy := isClosed_closure
  have hOyi : MapsTo S Oy Oy := orb_inv hS y
  -- minimality of Oy
  have hOymin : ∀ C ⊆ Oy, C.Nonempty → IsClosed C → MapsTo S C C → C = Oy := by
    intro C hC hCne hCc hCi
    obtain ⟨z, hz⟩ := hCne
    apply le_antisymm hC
    rw [hOy, ← hy z (hC hz)]
    exact orb_sub hCc hCi hz
  obtain ⟨M, hMK, hMne, hMc, hMi, hMmin⟩ := exists_minimal_set T (φ ⁻¹' Oy)
    (hOyc.preimage hφc)
    (by obtain ⟨x, hx⟩ := hφs y; exact ⟨x, by rw [mem_preimage, hx]; exact orb_mem S y⟩)
    (fun x hx => by
      rw [mem_preimage] at hx ⊢
      rw [show φ (T x) = S (φ x) from hsemi v x]
      exact hOyi hx)
  have himg : φ '' M = Oy := by
    apply hOymin
    · rintro _ ⟨m, hm, rfl⟩
      exact hMK hm
    · exact hMne.image φ
    · exact (hMc.isCompact.image hφc).isClosed
    · rintro _ ⟨m, hm, rfl⟩
      exact ⟨T m, hMi hm, hsemi v m⟩
  obtain ⟨x, hxM, hxy⟩ : y ∈ φ '' M := by rw [himg]; exact orb_mem S y
  have hOM : ∀ z ∈ M, closure (range fun n : ℕ => T^[n] z) = M := by
    intro z hz
    exact hMmin _ (orb_sub hMc hMi hz) ⟨z, orb_mem T z⟩ isClosed_closure (orb_inv hT z)
  refine ⟨x, hxy, ?_, ?_⟩
  · intro z hz
    rw [hOM x hxM] at hz ⊢
    exact hOM z hz
  · intro hXcount
    haveI : Countable X := hXcount.to_subtype
    haveI : CompactSpace M := isCompact_iff_compactSpace.mp hMc.isCompact
    haveI : Nonempty M := hMne.to_subtype
    obtain ⟨p, hp⟩ := nonempty_interior_of_iUnion_of_closed (f := fun p : M => ({p} : Set M))
      (fun p => isClosed_singleton) (by ext q; simp)
    have hpopen : IsOpen ({p} : Set M) := by
      have h1 : interior ({p} : Set M) = {p} := by
        apply subset_antisymm interior_subset
        obtain ⟨q, hq⟩ := hp
        have := interior_subset hq
        rw [mem_singleton_iff] at this
        subst this
        exact singleton_subset_iff.mpr hq
      rw [← h1]
      exact isOpen_interior
    obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.mp hpopen
    have hhit : ∀ z ∈ M, ∃ a : ℕ, T^[a] z = p.val := by
      intro z hz
      have hpz : p.val ∈ closure (range fun n : ℕ => T^[n] z) := by
        rw [hOM z hz]
        exact p.property
      have hpW : p.val ∈ W := by
        have : p ∈ Subtype.val ⁻¹' W := by rw [hW]; exact mem_singleton p
        exact this
      obtain ⟨_, hw, ⟨a, rfl⟩⟩ := mem_closure_iff.mp hpz W hWo hpW
      have hmem : T^[a] z ∈ M := by
        have := orb_sub hMc hMi hz (subset_closure ⟨a, rfl⟩)
        exact this
      have : (⟨T^[a] z, hmem⟩ : M) ∈ Subtype.val ⁻¹' W := hw
      rw [hW, mem_singleton_iff] at this
      exact ⟨a, congrArg Subtype.val this⟩
    obtain ⟨b, hb⟩ := hhit (T p.val) (hMi p.property)
    have hper : IsPeriodicPt T (b + 1) p.val := by
      show T^[b + 1] p.val = p.val
      rw [iterate_succ_apply]
      exact hb
    have hxin : x ∈ range fun n : ℕ => T^[n] p.val := by
      have hfin : (range fun n : ℕ => T^[n] p.val) ⊆ (fun n => T^[n] p.val) '' (Iio (b + 1)) := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n % (b + 1), Nat.mod_lt _ (by omega), hper.iterate_mod_apply n⟩
      have hcl : IsClosed (range fun n : ℕ => T^[n] p.val) := by
        have : (range fun n : ℕ => T^[n] p.val).Finite :=
          ((finite_Iio (b + 1)).image _).subset hfin
        exact this.isClosed
      have := hOM p.val p.property
      rw [hcl.closure_eq] at this
      rw [this]
      exact hxM
    obtain ⟨c, hc⟩ := hxin
    refine ⟨b + 1, by omega, ?_⟩
    rw [← hc, ← iterate_add_apply, add_comm, iterate_add_apply, hper.eq]
