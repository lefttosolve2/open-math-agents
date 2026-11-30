import OMAStatements.S_mo_462388

open OMA.S_mo_462388
open scoped BigOperators

open TopologicalSpace Topology Filter

private theorem prefix_inj (I : Finset (ℕ → Bool)) :
    ∃ n : ℕ, Set.InjOn (fun (a : ℕ → Bool) (i : Fin n) => a i) (I : Set (ℕ → Bool)) := by
  classical
  have hd (a b : ℕ → Bool) : ∃ k : ℕ, a ≠ b → a k ≠ b k := by
    by_cases h : a = b
    · exact ⟨0, fun hn => (hn h).elim⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
      exact ⟨k, fun _ => hk⟩
  choose d hd using hd
  let n := (I ×ˢ I).sup fun ab => d ab.1 ab.2 + 1
  refine ⟨n, ?_⟩
  intro a ha b hb he
  by_contra hn
  have hlt : d a b < n := Nat.lt_of_succ_le (Finset.le_sup
    (s := I ×ˢ I) (b := (a, b))
    (f := fun ab : (ℕ → Bool) × (ℕ → Bool) => d ab.1 ab.2 + 1)
    (Finset.mem_product.mpr ⟨ha, hb⟩))
  exact hd a b hn (congrFun he ⟨d a b, hlt⟩)

private theorem countable_dense_product (F : Type) [Finite F] [Inhabited F]
    [TopologicalSpace F] : SeparableSpace ((ℕ → Bool) → F) := by
  classical
  let code (c : Σ n : ℕ, (Fin n → Bool) → F) (a : ℕ → Bool) := c.2 (fun i => a i)
  refine ⟨⟨Set.range code, Set.countable_range _, ?_⟩⟩
  intro x
  apply mem_closure_iff_nhds.mpr
  intro S hS
  rw [nhds_pi, Filter.mem_pi'] at hS
  obtain ⟨I, U, hU, hsub⟩ := hS
  obtain ⟨n, hn⟩ := prefix_inj I
  let pre (a : ℕ → Bool) (i : Fin n) := a i
  let f (v : Fin n → Bool) : F :=
    if h : ∃ a ∈ I, pre a = v then x (Classical.choose h) else default
  refine ⟨code ⟨n, f⟩, hsub ?_, ⟨⟨n, f⟩, rfl⟩⟩
  intro a ha
  have h : ∃ b ∈ I, pre b = pre a := ⟨a, ha, rfl⟩
  have hchoose := Classical.choose_spec h
  have he : Classical.choose h = a := hn hchoose.1 ha hchoose.2
  change f (pre a) ∈ U a
  simp only [f, dif_pos h, he]
  exact mem_of_mem_nhds (hU a)

private theorem not_metrizable_product (F : Type) [Zero F] [One F] [NeZero (1 : F)]
    [TopologicalSpace F] [DiscreteTopology F] :
    ¬ MetrizableSpace ((ℕ → Bool) → F) := by
  intro hm
  let _ : MetrizableSpace ((ℕ → Bool) → F) := hm
  classical
  let z : (ℕ → Bool) → F := fun _ => 0
  obtain ⟨B, hB⟩ := (𝓝 z).exists_antitone_basis
  have hsets (n : ℕ) := hB.mem n
  simp only [nhds_pi, Filter.mem_pi'] at hsets
  choose I U hU hsub using hsets
  let coords : Set (ℕ → Bool) := ⋃ n, (I n : Set (ℕ → Bool))
  have hcount : coords.Countable := Set.countable_iUnion fun n => (I n).finite_toSet.countable
  have hmissing : ∃ a, a ∉ coords := by
    by_contra! h
    have he : coords = Set.univ := Set.eq_univ_of_forall h
    rw [he, Set.countable_univ_iff] at hcount
    let _ : Countable (ℕ → Bool) := hcount
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg (fun n => !(g n n))
    have hc := congrFun hn n
    change g n n = Bool.not (g n n) at hc
    generalize g n n = b at hc
    cases b <;> contradiction
  obtain ⟨a, ha⟩ := hmissing
  have hN : {x : (ℕ → Bool) → F | x a = 0} ∈ 𝓝 z := by
    have ho : IsOpen ((fun x : (ℕ → Bool) → F => x a) ⁻¹' ({0} : Set F)) :=
      (isOpen_discrete ({0} : Set F)).preimage (continuous_apply a)
    exact ho.mem_nhds (by simp [z])
  obtain ⟨n, _, hBn⟩ := hB.1.mem_iff.mp hN
  let y (b : ℕ → Bool) : F := if b = a then 1 else 0
  have hy : y ∈ B n := hsub n fun b hb => by
    have hne : b ≠ a := by
      intro e
      exact ha (Set.mem_iUnion.mpr ⟨n, e ▸ hb⟩)
    simpa [y, hne, z] using mem_of_mem_nhds (hU n b)
  have := hBn hy
  change y a = 0 at this
  rw [show y a = 1 by simp [y]] at this
  exact NeZero.ne (1 : F) this

theorem OMA.solution : type_of% @OMA.S_mo_462388.main := by
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : TopologicalSpace (ZMod p) := ⊥
  let _ : DiscreteTopology (ZMod p) := ⟨rfl⟩
  exact ⟨inferInstance, inferInstance, inferInstance,
    countable_dense_product _, not_metrizable_product _⟩
