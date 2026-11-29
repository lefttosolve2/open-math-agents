import OMAStatements.S_mo_263955

/-!
The topology on continuous maps induced by a topology on the open sets.
We prove two results:
1. If the topology on Opens X is Hausdorff and satisfies the Sierpinski exponential
   property, then X must be empty, so C(X, Y) is a subsingleton and hence compact
   and Hausdorff under onMaps t.
2. Compactness and Hausdorffness of t alone (even with X, Y compact Hausdorff and
   Opens X finite) do not imply compactness of onMaps t: taking X = Unit, Y = [0, 1],
   and t discrete makes onMaps t discrete on an infinite space.
Source: https://mathoverflow.net/questions/263955
-/

open Set TopologicalSpace Topology OMA.S_mo_263955

namespace OMA.P_mo_263955

private inductive TwoPt
  | bot
  | top

private lemma isEmpty_of_t2_sierpinski {X : Type} [TopologicalSpace X]
    (t : TopologicalSpace (Opens X)) (ht2 : @T2Space _ t)
    (hexp : sierpinskiExponential t) : IsEmpty X := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨x₀⟩ := hne
  let tZ : TopologicalSpace TwoPt :=
    { IsOpen := fun s => s = ∅ ∨ s = {TwoPt.top} ∨ s = univ
      isOpen_univ := Or.inr (Or.inr rfl)
      isOpen_inter := by
        rintro s u (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
      isOpen_sUnion := by
        intro S hS
        by_cases huniv : univ ∈ S
        · right; right
          exact eq_univ_of_univ_subset (subset_sUnion_of_mem huniv)
        · by_cases htop : ({TwoPt.top} : Set TwoPt) ∈ S
          · right; left
            ext b
            constructor
            · rintro ⟨s, hs, hb⟩
              rcases hS s hs with rfl | rfl | rfl
              · exact hb.elim
              · exact hb
              · exact (huniv hs).elim
            · intro hb
              exact ⟨{TwoPt.top}, htop, hb⟩
          · left
            ext b
            simp only [mem_sUnion, mem_empty_iff_false, iff_false, not_exists, not_and]
            intro s hs hb
            rcases hS s hs with rfl | rfl | rfl
            · exact hb
            · exact htop hs
            · exact huniv hs }
  let g : TwoPt → Opens X := fun b => match b with
    | TwoPt.bot => ⊥
    | TwoPt.top => ⊤
  have hg_eval : Continuous (fun p : TwoPt × X => p.2 ∈ g p.1) := by
    rw [continuous_Prop]
    have hset : {p : TwoPt × X | p.2 ∈ g p.1} = ({TwoPt.top} : Set TwoPt) ×ˢ (univ : Set X) := by
      ext ⟨b, x⟩
      cases b <;> simp [g]
    rw [hset]
    exact IsOpen.prod (Or.inr (Or.inl rfl)) isOpen_univ
  have hg : @Continuous TwoPt (Opens X) tZ t g :=
    (hexp TwoPt tZ g).mpr hg_eval
  have hne_bot_top : (⊥ : Opens X) ≠ ⊤ := by
    intro h
    have hx : x₀ ∈ (⊥ : Opens X) := h ▸ trivial
    exact hx
  obtain ⟨U, V, hU, hV, hbotU, htopV, hUV⟩ := @T2Space.t2 _ t ht2 ⊥ ⊤ hne_bot_top
  have hpre : @IsOpen TwoPt tZ (g ⁻¹' U) :=
    @Continuous.isOpen_preimage TwoPt (Opens X) tZ t g hg U hU
  have hbot : TwoPt.bot ∈ g ⁻¹' U := hbotU
  have huniv : g ⁻¹' U = univ := by
    rcases hpre with h | h | h
    · simp [h] at hbot
    · simp [h] at hbot
    · exact h
  have htopU : (⊤ : Opens X) ∈ U := by
    have : TwoPt.top ∈ g ⁻¹' U := huniv ▸ trivial
    exact this
  exact hUV.le_bot ⟨htopU, htopV⟩

private lemma part1 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (t : TopologicalSpace (Opens X)) (ht2 : @T2Space _ t)
    (hexp : sierpinskiExponential t) :
    @CompactSpace C(X, Y) (onMaps t) ∧ @T2Space C(X, Y) (onMaps t) := by
  have hEmpty : IsEmpty X := isEmpty_of_t2_sierpinski t ht2 hexp
  have : Subsingleton C(X, Y) := ⟨fun f g => by ext x; exact hEmpty.elim x⟩
  let : TopologicalSpace C(X, Y) := onMaps t
  exact ⟨Finite.compactSpace, inferInstance⟩

private lemma part2 :
    ¬ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [Finite (Opens X)]
      (t : TopologicalSpace (Opens X)), @CompactSpace _ t → @T2Space _ t →
        @CompactSpace C(X, Y) (onMaps t)) := by
  intro hall
  let Y := Set.Icc (0 : ℝ) 1
  have : Finite (Opens Unit) :=
    Finite.of_injective (fun U : Opens Unit => (U : Set Unit)) SetLike.coe_injective
  have hbot_compact : @CompactSpace (Opens Unit) ⊥ := by
    let : TopologicalSpace (Opens Unit) := ⊥
    exact Finite.compactSpace
  have hbot_t2 : @T2Space (Opens Unit) ⊥ := by
    let : TopologicalSpace (Opens Unit) := ⊥
    have : DiscreteTopology (Opens Unit) := ⟨rfl⟩
    infer_instance
  have hcomp : @CompactSpace C(Unit, Y) (onMaps (⊥ : TopologicalSpace (Opens Unit))) :=
    hall Unit Y ⊥ hbot_compact hbot_t2
  let : TopologicalSpace C(Unit, Y) := onMaps (⊥ : TopologicalSpace (Opens Unit))
  have hdisc : DiscreteTopology C(Unit, Y) := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro f
    let V : Opens Y := ⟨{f ()}ᶜ, isOpen_compl_singleton⟩
    refine isOpen_generateFrom_of_mem ⟨{⊥}, trivial, V, ?_⟩
    ext g
    simp only [mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro rfl
      ext ⟨⟩
      simp [V]
    · intro h
      refine DFunLike.ext g f fun ⟨⟩ => ?_
      have hmem : () ∉ (Opens.comap g V : Set Unit) := by
        rw [h]; exact id
      simpa [V] using hmem
  have hfin : Finite C(Unit, Y) :=
    finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have hinf : Infinite C(Unit, Y) := by
    refine Infinite.of_injective
      (fun n : ℕ => ContinuousMap.const Unit
        (⟨1 / ((n : ℝ) + 1), by positivity,
          div_le_one_of_le₀ (by linarith) (by positivity)⟩ : Y)) ?_
    intro m n hmn
    have hval : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      have := congrArg (fun f : C(Unit, Y) => (f () : ℝ)) hmn
      simpa using this
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hmn' : (m : ℝ) = (n : ℝ) := by
      field_simp at hval
      linarith
    exact Nat.cast_injective hmn'
  exact not_finite C(Unit, Y)

end OMA.P_mo_263955

theorem OMA.solution : type_of% @OMA.S_mo_263955.main :=
  ⟨fun X Y _ _ t ht2 hexp => OMA.P_mo_263955.part1 X Y t ht2 hexp, OMA.P_mo_263955.part2⟩
