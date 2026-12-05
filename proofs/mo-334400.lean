import OMAStatements.S_mo_334400

noncomputable section
open Set Filter
open scoped Topology
namespace OMA.S_mo_334400

section
/-- A cofinal collection of points of countable cofinality for each label.
The finite-set version avoids choosing a maximum for the empty prefix. -/
def CofinalLabels {ι κ : Type} [LinearOrder κ] (A : (ℕ → ι) → Set κ) : Prop :=
  ∀ (s : ℕ → ι) (F : Finset κ), ∃ γ ∈ A s, (∀ b ∈ F, b < γ) ∧
    ∃ t : ℕ → κ, IsLUB (range t) γ

variable {ι κ : Type} [LinearOrder κ] {A : (ℕ → ι) → Set κ}

theorem extend [Nontrivial ι] (ha : CofinalLabels A) (y : ℕ → ι) (f : ℕ → κ) (N : ℕ) :
    ∃ p : Space A, p.val.1 = y ∧ ∀ k < N, p.val.2 k = f k := by
  classical
  choose s hs using fun k => exists_ne (y k)
  obtain ⟨γ,hγ,hbound,t,ht⟩ := ha s ((Finset.range N).image f)
  let g : ℕ → κ := fun k => if k < N then f k else t (k-N)
  have hsup : IsLUB (range g) γ := by
    constructor
    · rintro _ ⟨k,rfl⟩
      by_cases hk : k < N
      · exact (show g k = f k by simp [g,hk]) ▸ (hbound _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩)).le
      · simpa [g,hk] using ht.1 (mem_range_self (k-N))
    · intro b hb
      apply ht.2
      rintro _ ⟨k,rfl⟩
      have h := hb (mem_range_self (f := g) (N+k))
      simpa [g] using h
  exact ⟨⟨(y,g), s,γ,hγ,hsup,fun k => (hs k).symm⟩,rfl,fun k hk => by simp [g,hk]⟩

noncomputable def extendPoint [Nontrivial ι] (ha : CofinalLabels A) (y : ℕ → ι) (f : ℕ → κ)
    (N : ℕ) : Space A := (extend ha y f N).choose

theorem extend_colors [Nontrivial ι] (ha : CofinalLabels A) (y : ℕ → ι) (f : ℕ → κ) (N : ℕ) :
    (extendPoint ha y f N).val.1 = y := (extend ha y f N).choose_spec.1

theorem extend_heights [Nontrivial ι] (ha : CofinalLabels A) (y : ℕ → ι) (f : ℕ → κ) (N k : ℕ)
    (hk : k < N) : (extendPoint ha y f N).val.2 k = f k := (extend ha y f N).choose_spec.2 k hk

theorem approximate {J : Type} [TopologicalSpace ι] [TopologicalSpace κ]
    {z : J → Space A} {v : ℕ → J → Space A}
    (hy : ∀ j k, ∀ᶠ n in atTop, (v n j).val.1 k = (z j).val.1 k)
    (hf : ∀ j k, ∀ᶠ n in atTop, (v n j).val.2 k = (z j).val.2 k) :
    Tendsto v atTop (𝓝 z) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_subtype_rng.mpr
  apply Filter.Tendsto.prodMk_nhds
  · exact tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr' ((hy j k).mono fun _ h => h.symm)
  · exact tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr' ((hf j k).mono fun _ h => h.symm)
end

section
variable {ι κ : Type} [LinearOrder κ] [TopologicalSpace ι] [TopologicalSpace κ]
  [DiscreteTopology ι] [DiscreteTopology κ] {A : (ℕ → ι) → Set κ}
theorem cross_open {J : Type} (i j : J) (k : ℕ) : IsOpen (cross (A := A) i j k) := by
  classical
  have ev (j : J) (k : ℕ) : Continuous (fun z : J → Space A => (z j).val.2 k) :=
    (continuous_apply k).comp (continuous_snd.comp (continuous_subtype_val.comp (continuous_apply j)))
  change IsOpen {z : J → Space A | ∃ n, (z i).val.2 k < (z j).val.2 n}
  simp only [Set.ofPred_exists]
  apply isOpen_iUnion
  intro n
  exact (isOpen_discrete {p : κ × κ | p.1 < p.2}).preimage ((ev i k).prodMk (ev j n))

theorem cross_dense {J : Type} [Nontrivial ι] [NoMaxOrder κ] (ha : CofinalLabels A)
    (i j : J) (k : ℕ) : Dense (cross (A := A) i j k) := by
  classical
  intro z
  obtain ⟨b,hb⟩ := exists_gt ((z i).val.2 k)
  let idx := fun n : ℕ => k+n+1
  let f := fun (n:ℕ) (l:J) (q:ℕ) => if q=idx n then b else (z l).val.2 q
  let v := fun (n:ℕ) (l:J) => extendPoint ha (z l).val.1 (f n l) (idx n+1)
  apply mem_closure_of_tendsto (f := v) (approximate (z := z) ?_ ?_)
  · exact Eventually.of_forall fun n => by
      refine ⟨idx n,?_⟩
      change (extendPoint ha _ _ _).val.2 k < (extendPoint ha _ _ _).val.2 (idx n)
      rw [extend_heights _ _ _ _ _ (by dsimp [idx]; omega),extend_heights _ _ _ _ _ (by omega)]
      simpa [f,idx,show k ≠ k+n+1 by omega] using hb
  · intro l q
    exact Eventually.of_forall fun n => by simp [v,extend_colors]
  · intro l q
    filter_upwards [eventually_gt_atTop q] with n hn
    dsimp [v]
    rw [extend_heights _ _ _ _ _ (by dsimp [idx]; omega)]
    simp [f,show q ≠ idx n by dsimp [idx]; omega]

theorem common_label {J : Type} [Nonempty J] (ha : Pairwise (fun s t => Disjoint (A s) (A t)))
    (z : J → Space A) (hz : ∀ i j k, z ∈ cross i j k) :
    ∃ s : ℕ → ι, ∀ i k, (z i).val.1 k ≠ s k := by
  classical
  choose s γ hA hsup havoid using fun i => (z i).property
  let i₀ := Classical.choice (inferInstance : Nonempty J)
  have hs (i j : J) : γ i ≤ γ j := by
    apply (hsup i).2
    rintro _ ⟨k,rfl⟩
    obtain ⟨n,hn⟩ := hz i j k
    exact hn.le.trans ((hsup j).1 (mem_range_self n))
  refine ⟨s i₀, fun i k => ?_⟩
  have hsig : s i = s i₀ := by
    by_contra h
    apply Set.disjoint_left.mp (ha h) (hA i)
    rw [le_antisymm (hs i i₀) (hs i₀ i)]
    exact hA i₀
  rw [← hsig]
  exact havoid i k
end

section
variable {ι κ : Type} [LinearOrder κ] [TopologicalSpace ι] [TopologicalSpace κ]
  [DiscreteTopology ι] [DiscreteTopology κ] {A : (ℕ → ι) → Set κ}

def rainbow : Set (ι → Space A) := {z | ∃ k, ∀ i, (z i).val.1 k = i}

theorem color_open (i : ι) (k : ℕ) (a : ι) : IsOpen {z : ι → Space A | (z i).val.1 k = a} := by
  have ev : Continuous (fun z : ι → Space A => (z i).val.1 k) :=
    (continuous_apply k).comp (continuous_fst.comp (continuous_subtype_val.comp (continuous_apply i)))
  exact (isOpen_discrete ({a} : Set ι)).preimage ev

theorem rainbow_open [Finite ι] : IsOpen (rainbow (A := A)) := by
  change IsOpen {z : ι → Space A | ∃ k, ∀ i, (z i).val.1 k = i}
  simp only [Set.ofPred_exists,Set.ofPred_forall]
  exact isOpen_iUnion fun k => isOpen_iInter_of_finite fun i => color_open i k i

theorem rainbow_dense [Nontrivial ι] (ha : CofinalLabels A) : Dense (rainbow (A := A)) := by
  classical
  intro z
  let y := fun (n : ℕ) (i : ι) (k : ℕ) => if k=n then i else (z i).val.1 k
  let v := fun (n:ℕ) (i:ι) => extendPoint ha (y n i) (z i).val.2 n
  apply mem_closure_of_tendsto (f := v) (approximate (z := z) ?_ ?_)
  · exact Eventually.of_forall fun n => ⟨n, fun i => by simp [v,extend_colors,y]⟩
  · intro i k
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [v,extend_colors,y,ne_of_lt hn]
  · intro i k
    filter_upwards [eventually_gt_atTop k] with n hn using extend_heights ha _ _ n k hn

def palette {κ : Type} [LinearOrder κ] {A : (ℕ → ℕ) → Set κ} (a : ℕ) :
    Set (ℕ → Space A) := {z | ∃ i, (z i).val.1 0 = a}

theorem palette_open {A : (ℕ → ℕ) → Set κ} (a : ℕ) : IsOpen (palette (A := A) a) := by
  change IsOpen {z : ℕ → Space A | ∃ i, (z i).val.1 0 = a}
  simp only [Set.ofPred_exists]
  exact isOpen_iUnion fun i => color_open i 0 a

theorem palette_dense {A : (ℕ → ℕ) → Set κ} (ha : CofinalLabels A) (a : ℕ) :
    Dense (palette (A := A) a) := by
  classical
  intro z
  let v := fun (n i:ℕ) => if i=n then extendPoint ha (fun _ => a) (z i).val.2 n else z i
  apply mem_closure_of_tendsto (f := v) (approximate (z := z) ?_ ?_)
  · exact Eventually.of_forall fun n => ⟨n,by simp [v,extend_colors]⟩
  · intro i k; filter_upwards [eventually_gt_atTop i] with n hn; simp [v,ne_of_lt hn]
  · intro i k; filter_upwards [eventually_gt_atTop i] with n hn; simp [v,ne_of_lt hn]
end

section
theorem countable_witness {X J : Type} [TopologicalSpace X] [Countable J]
    (V : J → Set X) (hop : ∀ j, IsOpen (V j)) (hd : ∀ j, Dense (V j))
    (hem : ∀ x, ¬ ∀ j, x ∈ V j) : NowhereBaire X := by
  refine ⟨range V,countable_range _,?_,?_⟩
  · rintro _ ⟨j,rfl⟩; exact ⟨hop j,hd j⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hem x fun j => Set.mem_sInter.mp hx _ (mem_range_self j)

variable {ι κ : Type} [LinearOrder κ] [TopologicalSpace κ] [DiscreteTopology κ] [NoMaxOrder κ]
    [TopologicalSpace ι] [DiscreteTopology ι] {A : (ℕ → ι) → Set κ}

theorem finite_power [Finite ι] [Nontrivial ι] (hc : CofinalLabels A)
    (hd : Pairwise (fun s t => Disjoint (A s) (A t))) : NowhereBaire (ι → Space A) := by
  let V : (ι × ι × ℕ) ⊕ Unit → Set (ι → Space A) :=
    Sum.elim (fun p => cross p.1 p.2.1 p.2.2) (fun _ => rainbow)
  apply countable_witness V
  · rintro (⟨i,j,k⟩|_) 
    · exact cross_open _ _ _
    · exact rainbow_open
  · rintro (⟨i,j,k⟩|_)
    · exact cross_dense hc _ _ _
    · exact rainbow_dense hc
  · intro z hz
    obtain ⟨s,hs⟩ := common_label hd z (fun i j k => hz (.inl (i,j,k)))
    obtain ⟨k,hk⟩ := hz (.inr ())
    exact hs (s k) k (hk (s k))

theorem omega_power {A : (ℕ → ℕ) → Set κ} (hc : CofinalLabels A)
    (hd : Pairwise (fun s t => Disjoint (A s) (A t))) : NowhereBaire (ℕ → Space A) := by
  let V : (ℕ × ℕ × ℕ) ⊕ ℕ → Set (ℕ → Space A) :=
    Sum.elim (fun p => cross p.1 p.2.1 p.2.2) palette
  apply countable_witness V
  · rintro (⟨i,j,k⟩|a)
    · exact cross_open _ _ _
    · exact palette_open _
  · rintro (⟨i,j,k⟩|a)
    · exact cross_dense hc _ _ _
    · exact palette_dense hc _
  · intro z hz
    obtain ⟨s,hs⟩ := common_label hd z (fun i j k => hz (.inl (i,j,k)))
    obtain ⟨i,hi⟩ := hz (.inr (s 0))
    exact hs i 0 hi
end

section
theorem stationary_labels {ι κ : Type} [Nonempty κ] [LinearOrder κ] [NoMaxOrder κ]
    {A : (ℕ → ι) → Set κ} (hA : ∀ s, IsStationary (A s)) : CofinalLabels A := by
  intro s F
  obtain ⟨b,hb⟩ := F.finite_toSet.bddAbove
  obtain ⟨c,hc⟩ := exists_gt b
  have hclub : IsClub (Ici c) := by
    constructor
    · intro t ht hne _ a ha
      obtain ⟨x,hx⟩ := hne
      exact (ht hx).trans (ha.1 hx)
    · intro x
      exact ⟨max x c, le_max_right _ _,le_max_left _ _⟩
  obtain ⟨γ,hγ,hcγ⟩ := hA s hclub
  refine ⟨γ,hγ,fun d hd => ((hb hd).trans_lt hc).trans_le hcγ,
    (fun _ : ℕ => γ),?_⟩
  simpa using (isLUB_singleton (a := γ))

/-- With three available colors every row can have the same height supremum
and a distinct color sequence, while all rows avoid the same third color. -/
theorem old_test_survives {ι κ : Type} [Countable ι] [LinearOrder κ]
    {A : (ℕ → ι) → Set κ} (a b c : ι) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (γ : κ) (hA : γ ∈ A (fun _ => c)) (t : ℕ → κ) (ht : IsLUB (range t) γ)
    (hlt : ∀ n, t n < γ) :
    ∃ z : ι → Space A, Function.Injective (fun i => (z i).val.1) ∧
      ∀ i, IsLUB (range (z i).val.2) γ ∧ ∀ k, (z i).val.2 k < γ := by
  classical
  obtain ⟨idx,hi⟩ := Countable.exists_injective_nat ι
  let y := fun (i:ι) (k:ℕ) => if k=idx i then a else b
  have avoid (i : ι) (k : ℕ) : y i k ≠ c := by dsimp [y]; split <;> assumption
  let z : ι → Space A := fun i => ⟨(y i,t),fun _ => c,γ,hA,ht,avoid i⟩
  refine ⟨z, ?_, fun _ => ⟨ht,hlt⟩⟩
  intro i j hij
  by_contra h
  have hne : idx i ≠ idx j := fun e => h (hi e)
  have hc := congrFun hij (idx i)
  simpa [z,y,hne,hab] using hc

theorem two_colors {κ : Type} [LinearOrder κ] [TopologicalSpace κ] [DiscreteTopology κ]
    {A : (ℕ → Fin 2) → Set κ} (hd : Pairwise (fun s t => Disjoint (A s) (A t)))
    (z : Fin 2 → Space A) (hs : ∀ i j k, z ∈ cross i j k) :
    (z 0).val.1 = (z 1).val.1 := by
  obtain ⟨s,hs⟩ := common_label hd z hs
  funext k
  have h0 := hs 0 k
  have h1 := hs 1 k
  apply Fin.ext
  have h0' : ((z 0).val.1 k).val ≠ (s k).val := fun e => h0 (Fin.ext e)
  have h1' : ((z 1).val.1 k).val ≠ (s k).val := fun e => h1 (Fin.ext e)
  omega
end

section
theorem full :
    (∀ (ι κ : Type) [Finite ι] [Nontrivial ι] [TopologicalSpace ι] [DiscreteTopology ι]
        [Nonempty κ] [LinearOrder κ] [NoMaxOrder κ] [TopologicalSpace κ] [DiscreteTopology κ]
        (A : (ℕ → ι) → Set κ), (∀ s, IsStationary (A s)) →
      Pairwise (fun s t => Disjoint (A s) (A t)) → NowhereBaire (ι → Space A)) ∧
    (∀ (κ : Type) [Nonempty κ] [LinearOrder κ] [NoMaxOrder κ] [TopologicalSpace κ]
        [DiscreteTopology κ] (A : (ℕ → ℕ) → Set κ), (∀ s, IsStationary (A s)) →
      Pairwise (fun s t => Disjoint (A s) (A t)) → NowhereBaire (ℕ → Space A)) ∧
    (∀ (ι κ : Type) [Countable ι] [LinearOrder κ] (A : (ℕ → ι) → Set κ)
        (a b c : ι), a ≠ b → a ≠ c → b ≠ c → ∀ γ ∈ A (fun _ => c),
      ∀ t : ℕ → κ, IsLUB (range t) γ → (∀ k, t k < γ) →
      ∃ z : ι → Space A, Function.Injective (fun i => (z i).val.1) ∧
        ∀ i, IsLUB (range (z i).val.2) γ ∧ ∀ k, (z i).val.2 k < γ) ∧
    (∀ (κ : Type) [LinearOrder κ] [TopologicalSpace κ] [DiscreteTopology κ]
        (A : (ℕ → Fin 2) → Set κ), Pairwise (fun s t => Disjoint (A s) (A t)) →
      ∀ (z : Fin 2 → Space A), (∀ i j k, z ∈ cross i j k) → (z 0).val.1 = (z 1).val.1) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ι κ _ _ _ _ _ _ _ _ _ A hc hd
    exact finite_power (stationary_labels hc) hd
  · intro κ _ _ _ _ _ A hc hd
    exact omega_power (stationary_labels hc) hd
  · intro ι κ _ _ A a b c hab hac hbc γ hγ t ht hlt
    exact old_test_survives a b c hab hac hbc γ hγ t ht hlt
  · intro κ _ _ _ A hd z hz
    exact two_colors hd z hz
end

end OMA.S_mo_334400

theorem OMA.solution : type_of% @OMA.S_mo_334400.main := by
  exact OMA.S_mo_334400.full
