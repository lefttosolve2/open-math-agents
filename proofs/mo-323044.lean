import OMAStatements.S_mo_323044
import Mathlib

/-!
Parts 1 to 3 follow by unfolding the definitions: open sets of the function topology are generated
by preimages of open sets under smooth functions, which pull back to open sets along plots.
Part 4: on Bool take P the trivial diffeology and Q the plots for which the preimage of true is open.
In both cases the smooth functions are exactly the constant ones (by connectedness of E 1), so the
function topology is indiscrete, while {true} is Q-open but not P-open.
-/

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_323044.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X P _
    have hopen : ∀ s, TopologicalSpace.GenerateOpen {s | ∃ g, OMA.S_mo_323044.functions P g ∧
        ∃ V : Set ℝ, IsOpen V ∧ s = g ⁻¹' V} s → OMA.S_mo_323044.plotOpen P s := by
      intro s hs
      induction hs with
      | basic s hs =>
        obtain ⟨g, hg, V, hV, rfl⟩ := hs
        intro n U hU p hp
        exact (hg n U hU p hp).continuousOn.isOpen_inter_preimage hU hV
      | univ =>
        intro n U hU p _
        rw [Set.preimage_univ, Set.inter_univ]
        exact hU
      | inter s t _ _ ihs iht =>
        intro n U hU p hp
        have : U ∩ p ⁻¹' (s ∩ t) = (U ∩ p ⁻¹' s) ∩ (U ∩ p ⁻¹' t) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_preimage]
          tauto
        rw [this]
        exact (ihs n U hU p hp).inter (iht n U hU p hp)
      | sUnion S _ ih =>
        intro n U hU p hp
        have : U ∩ p ⁻¹' ⋃₀ S = ⋃ t ∈ S, U ∩ p ⁻¹' t := by
          ext y
          simp
        rw [this]
        exact isOpen_biUnion fun t ht => ih t ht n U hU p hp
    refine ⟨?_, fun s hs => hopen s hs⟩
    unfold OMA.S_mo_323044.IsSikorski
    refine ⟨?_, ?_⟩
    · intro k f h hf hh n U hU p hp
      have hin : ContDiffOn ℝ ∞ (fun u i => f i (p u)) U :=
        contDiffOn_pi.2 fun i => hf i n U hU p hp
      exact hh.comp_contDiffOn hin
    · intro g hg n U hU p hp u hu
      obtain ⟨V, hVopen, hxV, f, hf, hEq⟩ := hg (p u)
      have hW : IsOpen (U ∩ p ⁻¹' V) := hopen V hVopen n U hU p hp
      exact (hf n U hU p hp u hu).congr_of_eventuallyEq
        (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds ⟨hu, hxV⟩))
          fun y hy => hEq hy.2) (hEq hxV)
  · intro X F _
    unfold OMA.S_mo_323044.IsDiffeology
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n U _ x g _
      show ContDiffOn ℝ _ (fun _ => g x) U
      exact contDiffOn_const
    · intro n U _ p q hpq hp g hg
      exact (hp g hg).congr fun x hx => congrArg g (hpq hx).symm
    · intro n m U V _ _ p f hmaps hf hp g hg
      exact (hp g hg).comp hf hmaps
    · intro n U _ p hloc g hg x hx
      obtain ⟨V, hV, hxV, _, hpV⟩ := hloc x hx
      exact ((hpV g hg).contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt
  · intro X P F
    exact ⟨fun h n U hU p hp g hg => h g hg n U hU p hp,
      fun h g hg n U hU p hp => h n U hU p hp g hg⟩
  · have hconn : ∀ s : Set (Fin 1 → ℝ), IsOpen s → IsClosed s → s = ∅ ∨ s = Set.univ :=
      fun s h1 h2 => isClopen_iff.1 ⟨h2, h1⟩
    have K1 : ∀ (g : Bool → ℝ), g true = g false → ∀ n (U : Set (Fin n → ℝ))
        (p : (Fin n → ℝ) → Bool), ContDiffOn ℝ ∞ (g ∘ p) U := by
      intro g hg n U p
      have : g ∘ p = fun _ => g true := by
        funext y
        show g (p y) = g true
        cases p y
        · exact hg.symm
        · rfl
      rw [this]
      exact contDiffOn_const
    have hp0 : IsOpen {x : Fin 1 → ℝ | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
    have K2 : ∀ g : Bool → ℝ,
        ContDiffOn ℝ ∞ (g ∘ fun x : Fin 1 → ℝ => decide (0 < x 0)) Set.univ → g true = g false := by
      intro g hg
      by_contra hne
      have hc : Continuous (g ∘ fun x : Fin 1 → ℝ => decide (0 < x 0)) :=
        (contDiffOn_univ.1 hg).continuous
      have hcl : IsClosed {x : Fin 1 → ℝ | 0 < x 0} := by
        have : {x : Fin 1 → ℝ | 0 < x 0} =
            (g ∘ fun x : Fin 1 → ℝ => decide (0 < x 0)) ⁻¹' {g true} := by
          ext x
          show 0 < x 0 ↔ g (decide (0 < x 0)) = g true
          by_cases hx : 0 < x 0
          · rw [decide_eq_true hx]
            exact iff_of_true hx rfl
          · rw [decide_eq_false hx]
            exact iff_of_false hx (Ne.symm hne)
        rw [this]
        exact isClosed_singleton.preimage hc
      rcases hconn _ hp0 hcl with h | h
      · have : (fun _ => (1 : ℝ)) ∈ {x : Fin 1 → ℝ | 0 < x 0} := show (0 : ℝ) < 1 from one_pos
        rw [h] at this
        exact this
      · have : (0 : Fin 1 → ℝ) ∈ {x : Fin 1 → ℝ | 0 < x 0} := by
          rw [h]
          exact Set.mem_univ _
        exact lt_irrefl (0 : ℝ) this
    have hQp0 : IsOpen (Set.univ ∩ (fun x : Fin 1 → ℝ => decide (0 < x 0)) ⁻¹' {true}) := by
      rw [Set.univ_inter]
      have : (fun x : Fin 1 → ℝ => decide (0 < x 0)) ⁻¹' {true} = {x | 0 < x 0} := by
        ext x
        simp
      rw [this]
      exact hp0
    refine ⟨fun _ _ _ => True, fun n U p => IsOpen (U ∩ p ⁻¹' {true}), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_323044.IsDiffeology
      exact ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
    · unfold OMA.S_mo_323044.IsDiffeology
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n U hU x
        show IsOpen (U ∩ (fun _ => x) ⁻¹' {true})
        cases x
        · have : U ∩ (fun _ : Fin n → ℝ => false) ⁻¹' {true} = ∅ := by
            ext
            simp
          rw [this]
          exact isOpen_empty
        · have : U ∩ (fun _ : Fin n → ℝ => true) ⁻¹' {true} = U := by
            ext
            simp
          rw [this]
          exact hU
      · intro n U _ p q hpq hp
        show IsOpen (U ∩ q ⁻¹' {true})
        have : U ∩ q ⁻¹' {true} = U ∩ p ⁻¹' {true} := by
          ext y
          constructor
          · rintro ⟨hy, h⟩
            exact ⟨hy, (hpq hy).trans h⟩
          · rintro ⟨hy, h⟩
            exact ⟨hy, (hpq hy).symm.trans h⟩
        rw [this]
        exact hp
      · intro n m U V _ hV p f hmaps hf hp
        show IsOpen (V ∩ (p ∘ f) ⁻¹' {true})
        have : V ∩ (p ∘ f) ⁻¹' {true} = V ∩ f ⁻¹' (U ∩ p ⁻¹' {true}) := by
          ext y
          constructor
          · rintro ⟨hy, h⟩
            exact ⟨hy, hmaps hy, h⟩
          · rintro ⟨hy, -, h⟩
            exact ⟨hy, h⟩
        rw [this]
        exact hf.continuousOn.isOpen_inter_preimage hV hp
      · intro n U _ p hloc
        show IsOpen (U ∩ p ⁻¹' {true})
        refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
        obtain ⟨V, _, hyV, hVU, hpV⟩ := hloc y hy.1
        exact ⟨V ∩ p ⁻¹' {true}, fun z hz => ⟨hVU hz.1, hz.2⟩, hpV, ⟨hyV, hy.2⟩⟩
    · funext g
      apply propext
      constructor
      · intro hg
        have h := K2 g (hg 1 Set.univ isOpen_univ (fun x : Fin 1 → ℝ => decide (0 < x 0)) trivial)
        intro n U _ p _
        exact K1 g h n U p
      · intro hg
        have h := K2 g (hg 1 Set.univ isOpen_univ (fun x : Fin 1 → ℝ => decide (0 < x 0)) hQp0)
        intro n U _ p _
        exact K1 g h n U p
    · intro n U _ p hp
      exact hp
    · intro h
      classical
      have h1 := h 1 Set.univ isOpen_univ (fun x => decide (x = 0)) trivial
      have : Set.univ ∩ (fun x : Fin 1 → ℝ => decide (x = 0)) ⁻¹' {true} = {0} := by
        ext x
        simp
      rw [this] at h1
      rcases hconn _ h1 isClosed_singleton with h2 | h2
      · exact Set.singleton_ne_empty _ h2
      · have : (fun _ => (1 : ℝ)) ∈ ({0} : Set (Fin 1 → ℝ)) := by
          rw [h2]
          exact Set.mem_univ _
        have h3 := congrFun (Set.mem_singleton_iff.1 this) 0
        simp at h3
    · intro h
      have key : ∀ s : Set Bool, TopologicalSpace.GenerateOpen {s | ∃ g,
          OMA.S_mo_323044.functions (fun n U p => IsOpen (U ∩ p ⁻¹' {true})) g ∧
          ∃ V : Set ℝ, IsOpen V ∧ s = g ⁻¹' V} s → (true ∈ s ↔ false ∈ s) := by
        intro s hs
        induction hs with
        | basic s hs =>
          obtain ⟨g, hg, V, _, rfl⟩ := hs
          have hgt := K2 g (hg 1 Set.univ isOpen_univ (fun x : Fin 1 → ℝ => decide (0 < x 0)) hQp0)
          show g true ∈ V ↔ g false ∈ V
          rw [hgt]
        | univ => exact iff_of_true trivial trivial
        | inter s t _ _ ihs iht => exact and_congr ihs iht
        | sUnion S _ ih =>
          constructor
          · rintro ⟨t, ht, htt⟩
            exact ⟨t, ht, (ih t ht).1 htt⟩
          · rintro ⟨t, ht, htt⟩
            exact ⟨t, ht, (ih t ht).2 htt⟩
      have := (key {true} h).1 rfl
      simp at this
