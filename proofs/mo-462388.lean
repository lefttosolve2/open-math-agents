import OMAStatements.S_mo_462388

open Set TopologicalSpace

private theorem separable_bool_indexed_power (A : Type) [TopologicalSpace A]
    [Finite A] [Inhabited A] : SeparableSpace ((ℕ → Bool) → A) := by
  classical
  let readBits (s : Finset ℕ) (x : ℕ → Bool) : s → Bool := fun i => x i
  let evaluate : (Σ s : Finset ℕ, (s → Bool) → A) → (ℕ → Bool) → A :=
    fun t x => t.2 (readBits t.1 x)
  refine ⟨⟨range evaluate, countable_range evaluate, dense_iff_inter_open.2 ?_⟩⟩
  rintro U hU ⟨f, hf⟩
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.1 hU f hf
  have hdist (x y : I) : ∃ n : ℕ, x.val n = y.val n → x = y := by
    by_cases h : x = y
    · exact ⟨0, fun _ => h⟩
    · by_contra! hn
      exact h (Subtype.ext (funext fun n => (hn n).1))
  choose coord hcoord using hdist
  let s : Finset ℕ := Finset.univ.image (fun xy : I × I => coord xy.1 xy.2)
  have hinj : Function.Injective (fun x : I => readBits s x.val) := by
    intro x y h
    have hmem : coord x y ∈ s := Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩
    exact hcoord x y (congrFun h ⟨coord x y, hmem⟩)
  let table := Function.extend (fun x : I => readBits s x.val) (fun x => f x.val)
    (fun _ => default)
  have htable (x : I) : table (readBits s x.val) = f x.val :=
    hinj.extend_apply _ _ x
  refine ⟨evaluate ⟨s, table⟩, hsub ?_, mem_range_self (f := evaluate) ⟨s, table⟩⟩
  intro x hx
  change table (readBits s x) ∈ V x
  rw [htable ⟨x, hx⟩]
  exact (hV x hx).2

private theorem not_metrizable_bool_indexed_power (A : Type) [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace A] (a b : A) (hab : a ≠ b) :
    ¬ MetrizableSpace ((ℕ → Bool) → A) := by
  classical
  intro hm
  let : MetrizableSpace ((ℕ → Bool) → A) := hm
  let spike (x : ℕ → Bool) (y : ℕ → Bool) : A := if y = x then b else a
  letI : TopologicalSpace (ℕ → Bool) := TopologicalSpace.induced spike inferInstance
  let : SecondCountableTopology (ℕ → Bool) := secondCountableTopology_induced _ _ spike
  let : DiscreteTopology (ℕ → Bool) := discreteTopology_iff_isOpen_singleton.2 (by
    intro x
    let U : Set ((ℕ → Bool) → A) := (fun f => f x) ⁻¹' {b}
    have hU : IsOpen U := (isOpen_discrete _).preimage (continuous_apply x)
    have heq : spike ⁻¹' U = {x} := by
      ext y
      change (if x = y then b else a) ∈ ({b} : Set A) ↔ y ∈ ({x} : Set (ℕ → Bool))
      by_cases h : x = y
      · simp [h]
      · simp [h, Ne.symm h, hab]
    exact isOpen_induced_iff.2 ⟨U, hU, heq⟩)
  let : Countable (ℕ → Bool) := separableSpace_iff_countable.1 inferInstance
  obtain ⟨enumerate, henum⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := henum (fun k => !(enumerate k k))
  exact Bool.not_ne_self (enumerate n n) (congrFun hn n).symm

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  letI : TopologicalSpace (ZMod p) := ⊥
  let : DiscreteTopology (ZMod p) := ⟨rfl⟩
  exact ⟨inferInstance, inferInstance, inferInstance, separable_bool_indexed_power _,
    not_metrizable_bool_indexed_power _ 0 1 zero_ne_one⟩
