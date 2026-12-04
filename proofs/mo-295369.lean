import OMAStatements.S_mo_295369

namespace OMA.P_mo_295369

open OMA.S_mo_295369 Set Filter Topology
open scoped ContinuousMap

theorem solution : type_of% @OMA.S_mo_295369.main := by
  intro X _ _ _
  let K : CompactExhaustion X := CompactExhaustion.choice X
  -- Basic clopen neighborhoods U n f = {g : C(X, Bool) | ∀ x ∈ K n, g x = f x}
  let U : ℕ → C(X, Bool) → Set C(X, Bool) := fun n f => {g | ∀ x ∈ K n, g x = f x}
  -- Step 1: Each U n f is open in the compact-open topology on C(X, Bool)!
  have hU_open : ∀ (n : ℕ) (f : C(X, Bool)), IsOpen (U n f) := by
    intro n f
    let K_t : Set X := K n ∩ f ⁻¹' {true}
    let K_f : Set X := K n ∩ f ⁻¹' {false}
    have hKt_comp : IsCompact K_t :=
      (K.isCompact n).inter_right ((isClosed_discrete {true}).preimage f.continuous)
    have hKf_comp : IsCompact K_f :=
      (K.isCompact n).inter_right ((isClosed_discrete {false}).preimage f.continuous)
    have heq : U n f =
        {g : C(X, Bool) | Set.MapsTo g K_t {true}} ∩
        {g : C(X, Bool) | Set.MapsTo g K_f {false}} := by
      ext g
      simp only [U, K_t, K_f, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.MapsTo, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro hg
        exact ⟨fun x ⟨hxK, hxt⟩ => by rw [hg x hxK, hxt],
               fun x ⟨hxK, hxf⟩ => by rw [hg x hxK, hxf]⟩
      · rintro ⟨ht, hf⟩ x hxK
        cases hfx : f x
        · exact hf ⟨hxK, hfx⟩
        · exact ht ⟨hxK, hfx⟩
    rw [heq]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo hKt_comp (isOpen_discrete {true})).inter
      (ContinuousMap.isOpen_setOfPred_mapsTo hKf_comp (isOpen_discrete {false}))
  -- Step 2: Every open neighborhood W of f contains U n f for some n : ℕ!
  have hU_basis : ∀ (W : Set C(X, Bool)), IsOpen W → ∀ f ∈ W, ∃ n : ℕ, U n f ⊆ W := by
    intro W hW
    have hgen : TopologicalSpace.GenerateOpen
        (Set.image2 (fun C V => {g : C(X, Bool) | Set.MapsTo g C V})
          {C | IsCompact C} {V | IsOpen V}) W := hW
    clear hW
    induction hgen with
    | basic A hA =>
      obtain ⟨C, hC, V, _, rfl⟩ := hA
      intro f hf
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hC
      exact ⟨n, fun g hg x hx => by rw [hg x (hn hx)]; exact hf hx⟩
    | univ =>
      intro f _
      exact ⟨0, fun _ _ => Set.mem_univ _⟩
    | inter A B _ _ ihA ihB =>
      rintro f ⟨hfA, hfB⟩
      obtain ⟨n₁, hn₁⟩ := ihA f hfA
      obtain ⟨n₂, hn₂⟩ := ihB f hfB
      exact ⟨max n₁ n₂, fun g hg =>
        ⟨hn₁ fun x hx => hg x (K.subset (le_max_left _ _) hx),
         hn₂ fun x hx => hg x (K.subset (le_max_right _ _) hx)⟩⟩
    | sUnion S _ ih =>
      rintro f ⟨A, hAS, hfA⟩
      obtain ⟨n, hn⟩ := ih A hAS f hfA
      exact ⟨n, fun g hg => ⟨A, hAS, hn hg⟩⟩
  -- Step 3: Prove BaireSpace directly using the nested sequence (f_k, n_k)!
  refine ⟨fun D hD_open hD_dense => ?_⟩
  rw [dense_iff_inter_open]
  intro W hW_open ⟨f₀, hf₀⟩
  obtain ⟨n₀, hn₀⟩ := hU_basis W hW_open f₀ hf₀
  -- Construct sequence (f_k, n_k) with f_k ∈ C(X, Bool), n_k strictly increasing,
  -- U (n_k) (f_k) ⊆ W, and for k ≥ 1, U (n_k) (f_k) ⊆ D (k - 1) ∩ U (n_{k-1}) (f_{k-1})!
  have hstep : ∀ (k : ℕ) (p : C(X, Bool) × ℕ),
      ∃ q : C(X, Bool) × ℕ,
        p.2 < q.2 ∧ U q.2 q.1 ⊆ D k ∩ U p.2 p.1 := by
    intro k ⟨f, n⟩
    have hne : (D k ∩ U n f).Nonempty := by
      have h := dense_iff_inter_open.mp (hD_dense k) (U n f) (hU_open n f) ⟨f, fun _ _ => rfl⟩
      simpa only [Set.inter_comm] using h
    obtain ⟨f', hf'D, hf'U⟩ := hne
    obtain ⟨m, hm⟩ := hU_basis (D k ∩ U n f) ((hD_open k).inter (hU_open n f)) f' ⟨hf'D, hf'U⟩
    refine ⟨(f', max m (n + 1)), by omega, fun g hg => hm fun x hx => hg x (K.subset (le_max_left _ _) hx)⟩
  let seq : ℕ → C(X, Bool) × ℕ :=
    Nat.rec (f₀, n₀) fun k p => (hstep k p).choose
  have hseq_lt : ∀ k : ℕ, (seq k).2 < (seq (k + 1)).2 := fun k => (hstep k (seq k)).choose_spec.1
  have hseq_sub : ∀ k : ℕ, U (seq (k + 1)).2 (seq (k + 1)).1 ⊆ D k ∩ U (seq k).2 (seq k).1 :=
    fun k => (hstep k (seq k)).choose_spec.2
  have hseq_mono : Monotone (fun k => (seq k).2) :=
    monotone_nat_of_le_succ fun k => (hseq_lt k).le
  have hseq_ge : ∀ k : ℕ, k ≤ (seq k).2 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := hseq_lt k; omega
  have hagree : ∀ (j k : ℕ), j ≤ k → ∀ x ∈ K (seq j).2, (seq k).1 x = (seq j).1 x := by
    intro j k hjk
    induction k with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0; intro _ _; rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · intro _ _; rfl
      · intro x hx
        have hx_k : x ∈ K (seq k).2 := K.subset (hseq_mono (by omega)) hx
        have hstep_mem : (seq (k + 1)).1 ∈ U (seq k).2 (seq k).1 :=
          (hseq_sub k (fun _ _ => rfl)).2
        rw [hstep_mem x hx_k, ih (by omega) x hx]
  -- Define limit function f_lim : X → Bool by f_lim x = (seq (K.find x)).1 x!
  let flim_fun : X → Bool := fun x => (seq (K.find x)).1 x
  have hflim_eq : ∀ (k : ℕ) (x : X), x ∈ K (seq k).2 → flim_fun x = (seq k).1 x := by
    intro k x hx
    dsimp only [flim_fun]
    have hfk : K.find x ≤ (seq k).2 := K.mem_iff_find_le.mp hx
    rcases le_total (K.find x) k with hle | hge
    · exact (hagree (K.find x) k hle x (K.subset (hseq_ge (K.find x)) (K.mem_find x))).symm
    · exact hagree k (K.find x) hge x hx
  have hflim_cont : Continuous flim_fun := by
    rw [continuous_iff_continuousAt]
    intro x
    let k := K.find x
    have hx_int : x ∈ interior (K (seq (k + 1)).2) := by
      have h1 : x ∈ K (seq k).2 := K.subset (hseq_ge k) (K.mem_find x)
      exact K.subset_interior (hseq_lt k) h1
    have hev : flim_fun =ᶠ[𝓝 x] (seq (k + 1)).1 := by
      filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
      exact hflim_eq (k + 1) y (interior_subset hy)
    exact ((seq (k + 1)).1.continuous.continuousAt).congr hev.symm
  let flim : C(X, Bool) := ⟨flim_fun, hflim_cont⟩
  have hflim_U : ∀ k : ℕ, flim ∈ U (seq k).2 (seq k).1 := fun k x hx => hflim_eq k x hx
  refine ⟨flim, ?_, ?_⟩
  · exact hn₀ (hflim_U 0)
  · exact Set.mem_iInter.mpr fun k => (hseq_sub k (hflim_U (k + 1))).1

end OMA.P_mo_295369

theorem OMA.solution : type_of% @OMA.S_mo_295369.main :=
  OMA.P_mo_295369.solution
