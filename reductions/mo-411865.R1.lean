import OMAStatements.S_mo_411865
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Order.BooleanSubalgebra

/-!
Separate the countable-cofinality obstruction from the construction for uncountable
cofinality. The latter construction needs a partition into small blocks, all unions
of blocks, and all subsets of each individual block. The proof below shows that these
properties force any countably complete ultrafilter to concentrate on one point.
-/

namespace OMA.R_mo_411865_R1

open Cardinal Order Set OMA.S_mo_411865

private def measurableAlgebra (Z : Type) [MeasurableSpace Z] : BooleanSubalgebra (Set Z) where
  carrier := {s | MeasurableSet s}
  supClosed' := fun _ ha _ hb => ha.union hb
  infClosed' := fun _ ha _ hb => ha.inter hb
  compl_mem' := fun ha => ha.compl
  bot_mem' := MeasurableSet.empty

private theorem measurableAlgebra_sigma (Z : Type) [MeasurableSpace Z] :
    SigmaComplete (measurableAlgebra Z) := by
  intro f
  refine ⟨⟨⋃ n, (f n).val, MeasurableSet.iUnion (fun n => (f n).property)⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩ z hz
    exact mem_iUnion.mpr ⟨n, hz⟩
  · intro a ha z hz
    rcases mem_iUnion.mp hz with ⟨n, hn⟩
    exact ha (mem_range_self n) hn

private def liftedSet {Y Z : Type} (r : Z → Y → Prop) (s : Set Y) : Set Z :=
  {z | ∃ y ∈ s, r z y}

/-- If a measurable partial map has its domain in the filter, push the filter to its
small codomain. Principality there puts the preimage of a singleton in the filter. -/
private theorem concentratedFiber {Y Z : Type} [MeasurableSpace Z]
    (r : Z → Y → Prop) (hr : ∀ z y y', r z y → r z y' → y = y')
    (meas : ∀ s, MeasurableSet (liftedSet r s)) (principal : HasOnlyPrincipalCCUltrafilters (Set Y))
    (F : PFilter (measurableAlgebra Z)) (proper : (⊥ : measurableAlgebra Z) ∉ F)
    (ultra : ∀ a : measurableAlgebra Z, a ∈ F ∨ aᶜ ∈ F)
    (countableInf : ∀ (f : ℕ → measurableAlgebra Z) a,
      (∀ n, f n ∈ F) → IsGLB (range f) a → a ∈ F)
    (domain : (⟨liftedSet r univ, meas univ⟩ : measurableAlgebra Z) ∈ F) :
    ∃ y : Y, (⟨liftedSet r {y}, meas {y}⟩ : measurableAlgebra Z) ∈ F := by
  classical
  let U (s : Set Y) : measurableAlgebra Z := ⟨liftedSet r s, meas s⟩
  have mono : Monotone U := by
    rintro _ _ h _ ⟨y, hy, hzy⟩
    exact ⟨y, h hy, hzy⟩
  have Uempty : U ∅ = ⊥ := by
    apply Subtype.ext
    ext z
    simp [U, liftedSet]
  have Uinter (s t : Set Y) : U (s ∩ t) = U s ⊓ U t := by
    apply Subtype.ext
    change liftedSet r (s ∩ t) = liftedSet r s ∩ liftedSet r t
    ext z
    constructor
    · rintro ⟨y, ⟨hs, ht⟩, hz⟩
      exact ⟨⟨y, hs, hz⟩, ⟨y, ht, hz⟩⟩
    · rintro ⟨⟨y, hs, hz⟩, ⟨y', ht, hz'⟩⟩
      obtain rfl := hr z y y' hz hz'
      exact ⟨y, ⟨hs, ht⟩, hz⟩
  let G : PFilter (Set Y) := (IsPFilter.of_def (F := {s | U s ∈ F})
    ⟨univ, domain⟩
    (fun s hs t ht => ⟨s ∩ t, by
      change U (s ∩ t) ∈ F
      rw [Uinter]
      exact F.inf_mem hs ht,
      inter_subset_left, inter_subset_right⟩)
    (fun h ha => F.mem_of_le (mono h) ha)).toPFilter
  have memb (s : Set Y) : s ∈ G ↔ U s ∈ F := Iff.rfl
  have Gproper : (⊥ : Set Y) ∉ G := by
    rw [memb, show (⊥ : Set Y) = ∅ from rfl, Uempty]
    exact proper
  have Gultra (s : Set Y) : s ∈ G ∨ sᶜ ∈ G := by
    simp only [memb]
    rcases ultra (U s) with hs | hs
    · exact Or.inl hs
    · refine Or.inr (F.mem_of_le ?_ (F.inf_mem domain hs))
      rintro z ⟨⟨y, _, hz⟩, hy⟩
      exact ⟨y, fun hys => hy ⟨y, hys, hz⟩, hz⟩
  have Gcountable (s : ℕ → Set Y) (a : Set Y) (hs : ∀ n, s n ∈ G)
      (ha : IsGLB (range s) a) : a ∈ G := by
    have aeq : a = ⋂ n, s n := by
      apply le_antisymm
      · intro y hy
        exact mem_iInter.mpr (fun n => ha.1 (mem_range_self n) hy)
      · exact ha.2 (by rintro _ ⟨n, rfl⟩ y hy; exact mem_iInter.mp hy n)
    refine (memb a).mpr (countableInf (fun n => U (s n)) (U a)
      (fun n => (memb (s n)).mp (hs n)) ⟨?_, ?_⟩)
    · rintro _ ⟨n, rfl⟩
      exact mono (ha.1 (mem_range_self n))
    · intro b hb z hz
      have fiber (n : ℕ) : ∃ y ∈ s n, r z y := hb (mem_range_self n) hz
      rcases fiber 0 with ⟨y, _, hy⟩
      refine ⟨y, ?_, hy⟩
      rw [aeq]
      refine mem_iInter.mpr (fun n => ?_)
      rcases fiber n with ⟨y', hn, hy'⟩
      rwa [hr z y' y hy' hy] at hn
  obtain ⟨p, hp⟩ := principal G Gproper Gultra Gcountable
  obtain ⟨y, hy⟩ : p.Nonempty := by
    by_contra h
    have hp0 : p = ∅ := not_nonempty_iff_eq_empty.mp h
    exact Gproper ((hp ∅).mpr (hp0.le))
  exact ⟨y, (memb {y}).mp ((hp {y}).mpr (by
    intro z hz
    by_contra hzy
    have hc : ({z} : Set Y)ᶜ ∈ G := by
      rcases Gultra ({z} : Set Y) with h | h
      · have hpz := (hp {z}).mp h hy
        exact (hzy (mem_singleton_iff.mp hpz).symm).elim
      · exact h
    exact ((hp _).mp hc hz) (mem_singleton z)))⟩

/-- Exclude the strict power-set gap at countable cofinality below the first measurable. -/
def H1 : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsSingular → BelowFirstMeasurable κ → κ.ord.cof ≤ ℵ₀ →
    κ < 2 ^< κ → 2 ^ κ ≤ 2 ^< κ

/-- Construct the partitioned sigma algebra at uncountable cofinality. The intended
construction allows partial sections only on a bounded set of block indices. -/
def H2 : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsSingular → ℵ₀ < κ.ord.cof → κ < 2 ^< κ → 2 ^< κ < 2 ^ κ →
    ∃ (I : Type) (X : I → Type) (m : MeasurableSpace (Σ i, X i)),
      #I ≤ κ ∧ (∀ i, #(X i) ≤ κ) ∧
      #{s : Set (Σ i, X i) // @MeasurableSet _ m s} = 2 ^< κ ∧
      (∀ s : Set I, @MeasurableSet _ m (Sigma.fst ⁻¹' s)) ∧
      (∀ (i : I) (s : Set (X i)), @MeasurableSet _ m (Sigma.mk i '' s))

theorem main : H1 → H2 → type_of% @OMA.S_mo_411865.main := by
  intro h1 h2 κ hs below gap upper
  have cof : ℵ₀ < κ.ord.cof := lt_of_not_ge (fun hc => (not_le_of_gt upper) (h1 κ hs below hc gap))
  obtain ⟨I, X, m, hI, hX, hcard, hblocks, hfibers⟩ := h2 κ hs cof gap upper
  let _ : MeasurableSpace (Σ i, X i) := m
  refine ⟨measurableAlgebra (Σ i, X i), inferInstance, hcard, measurableAlgebra_sigma _, ?_⟩
  intro F proper ultra countableInf
  let indexRel (z : Σ i, X i) (i : I) : Prop := z.1 = i
  have indexMeas (s : Set I) : MeasurableSet (liftedSet indexRel s) := by
    convert hblocks s using 1
    ext z
    simp [liftedSet, indexRel]
  have indexDomain : (⟨liftedSet indexRel univ, indexMeas univ⟩ : measurableAlgebra _) ∈ F := by
    refine F.mem_of_le ?_ F.top_mem
    intro z _
    exact ⟨z.1, mem_univ _, rfl⟩
  obtain ⟨i, hi⟩ := concentratedFiber indexRel (fun _ _ _ h h' => h.symm.trans h')
    indexMeas (below I hI) F proper ultra countableInf indexDomain
  let fiberRel (z : Σ i, X i) (x : X i) : Prop := z = ⟨i, x⟩
  have fiberMeas (s : Set (X i)) : MeasurableSet (liftedSet fiberRel s) := by
    convert hfibers i s using 1
    ext z
    exact exists_congr (fun x => and_congr_right (fun _ => eq_comm))
  have fiberDomain : (⟨liftedSet fiberRel univ, fiberMeas univ⟩ : measurableAlgebra _) ∈ F := by
    refine F.mem_of_le ?_ hi
    rintro ⟨j, x⟩ ⟨k, hk, h⟩
    have hj : j = i := h.trans (mem_singleton_iff.mp hk)
    subst j
    exact ⟨x, mem_univ _, rfl⟩
  have fiberUnique (z) (x y : X i) (h : fiberRel z x) (h' : fiberRel z y) : x = y :=
    eq_of_heq (Sigma.mk.inj_iff.mp (h.symm.trans h')).2
  obtain ⟨x, hx⟩ := concentratedFiber fiberRel fiberUnique
    fiberMeas (below (X i) (hX i)) F proper ultra countableInf fiberDomain
  let p : measurableAlgebra (Σ i, X i) := ⟨liftedSet fiberRel {x}, fiberMeas {x}⟩
  refine ⟨p, fun a => ⟨?_, fun h => F.mem_of_le h hx⟩⟩
  intro ha z hz
  rcases hz with ⟨y, hy, hzy⟩
  have hz0 : z = ⟨i, x⟩ := hzy.trans (congrArg (Sigma.mk i) (mem_singleton_iff.mp hy))
  by_contra hza
  have hbot : p ⊓ a = ⊥ := by
    apply Subtype.ext
    ext w
    constructor
    · rintro ⟨⟨w', hw', his⟩, hwa⟩
      have hw0 : w = z := (his.trans (congrArg (Sigma.mk i) (mem_singleton_iff.mp hw'))).trans hz0.symm
      exact (hza (hw0 ▸ hwa)).elim
    · simp
  exact proper (hbot ▸ F.inf_mem hx ha)

end OMA.R_mo_411865_R1
