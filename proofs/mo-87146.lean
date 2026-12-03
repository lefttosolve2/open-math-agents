import OMAStatements.S_mo_87146
import Mathlib

theorem M87146sf (R : Type*) [Ring R] [IsArtinianRing R] :
    OMA.S_mo_87146.SupremumFounded (Submodule R (ℕ →₀ R)) := by
  intro x y hxy
  obtain ⟨m, hmy, hmx⟩ := SetLike.exists_of_lt hxy
  set C := Submodule.span R ({m} : Set (ℕ →₀ R)) with hC
  haveI : IsArtinian R C := isArtinian_span_of_finite R (Set.finite_singleton m)
  have hmC : m ∈ C := Submodule.subset_span rfl
  have hCy : C ≤ y := (Submodule.span_singleton_le_iff_mem m y).2 hmy
  have hne : ∃ t : Submodule R C, ¬ t.map C.subtype ≤ x := by
    refine ⟨⊤, fun h => hmx (h ?_)⟩
    rw [Submodule.map_top, Submodule.range_subtype]
    exact hmC
  obtain ⟨t0, ht0, hmin⟩ := (wellFounded_lt (α := Submodule R C)).has_min
    {t | ¬ t.map C.subtype ≤ x} hne
  refine ⟨t0.map C.subtype, ⟨le_trans (Submodule.map_subtype_le C t0) hCy, ht0⟩, ?_⟩
  rintro t ⟨-, htx⟩ hts
  have htC : t ≤ C := le_trans hts (Submodule.map_subtype_le C t0)
  have hmap : (t.comap C.subtype).map C.subtype = t := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 htC
  have hle : t.comap C.subtype ≤ t0 := by
    have := Submodule.comap_mono (f := C.subtype) hts
    rwa [Submodule.comap_map_eq_of_injective C.injective_subtype] at this
  have hin : t.comap C.subtype ∈ {t | ¬ t.map C.subtype ≤ x} := by
    show ¬ _ ≤ x
    rw [hmap]; exact htx
  have heq : t.comap C.subtype = t0 := by
    by_contra hne'
    exact hmin _ hin (lt_of_le_of_ne hle hne')
  rw [← heq, hmap]

def M87146T (R : Type*) [Ring R] (n : ℕ) : Submodule R (ℕ →₀ R) :=
  Finsupp.supported R R {k | n ≤ k}

theorem OMA.solution : type_of% @OMA.S_mo_87146.main := by
  intro R _ _ _
  refine ⟨M87146sf R, ⟨Finsupp.single 0 1, ?_⟩, ⟨⊥, ?_⟩⟩
  · have hinj : Function.Injective (fun r : R => (⟨r • Finsupp.single 0 1,
        Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩ :
          Submodule.span R ({Finsupp.single 0 (1 : R)} : Set (ℕ →₀ R)))) := by
      intro r s h
      have h' := congrArg Subtype.val h
      have := congrArg (fun z : ℕ →₀ R => z 0) h'
      simpa using this
    exact Infinite.of_injective _ hinj
  · intro hc
    have hTne : ∀ n, M87146T R n ≠ ⊥ := by
      intro n h
      have hmem : Finsupp.single n (1 : R) ∈ M87146T R n := by
        rw [M87146T, Finsupp.mem_supported]
        intro k hk
        rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.single_apply] at hk
        split_ifs at hk with hnk
        · simp [hnk]
        · exact (hk rfl).elim
      rw [h, Submodule.mem_bot] at hmem
      have h1 := congrArg (fun z : ℕ →₀ R => z n) hmem
      simp at h1
    have hdir : DirectedOn (· ≤ ·) (Set.range (fun n => OrderDual.toDual (M87146T R n))) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      refine ⟨OrderDual.toDual (M87146T R (max a b)), ⟨max a b, rfl⟩, ?_, ?_⟩
      · exact OrderDual.toDual_le_toDual.2
          (Finsupp.supported_mono (fun k (hk : max a b ≤ k) => show a ≤ k by omega))
      · exact OrderDual.toDual_le_toDual.2
          (Finsupp.supported_mono (fun k (hk : max a b ≤ k) => show b ≤ k by omega))
    have hlub : IsLUB (Set.range (fun n => OrderDual.toDual (M87146T R n))) (OrderDual.toDual ⊥) := by
      constructor
      · rintro _ ⟨n, rfl⟩
        rw [OrderDual.toDual_le_toDual]
        exact bot_le
      · intro v hv
        rw [← OrderDual.toDual_ofDual v, OrderDual.toDual_le_toDual, le_bot_iff,
          Submodule.eq_bot_iff]
        intro f hf
        ext k
        have h1 := hv ⟨k + 1, rfl⟩
        rw [← OrderDual.toDual_ofDual v, OrderDual.toDual_le_toDual] at h1
        have h2 := h1 hf
        rw [M87146T, Finsupp.mem_supported] at h2
        by_contra hk
        have := h2 (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hk))
        simp at this
    obtain ⟨x, hx, hle⟩ := hc (Set.range (fun n => OrderDual.toDual (M87146T R n)))
      (OrderDual.toDual ⊥) ⟨_, ⟨0, rfl⟩⟩ hdir hlub le_rfl
    obtain ⟨n, rfl⟩ := hx
    exact hTne n (le_bot_iff.1 (OrderDual.toDual_le_toDual.1 hle))
