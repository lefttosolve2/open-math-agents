import OMAStatements.S_mo_333947
import Mathlib

open Topology Filter

def OMA.F333947 : Type := Multiplicative ℤ × Equiv.Perm (Fin 3)

instance OMA.instGroupF333947 : Group OMA.F333947 :=
  inferInstanceAs (Group (Multiplicative ℤ × Equiv.Perm (Fin 3)))

instance OMA.instTopF333947 : TopologicalSpace OMA.F333947 := ⊥

instance OMA.instDiscF333947 : DiscreteTopology OMA.F333947 := ⟨rfl⟩

instance OMA.instCountF333947 : Countable OMA.F333947 :=
  inferInstanceAs (Countable (Multiplicative ℤ × Equiv.Perm (Fin 3)))

theorem OMA.infF333947 : Infinite OMA.F333947 := by
  refine Infinite.of_injective
    (fun n : ℕ => (show OMA.F333947 from (Multiplicative.ofAdd (n : ℤ), (1 : Equiv.Perm (Fin 3)))))
    ?_
  intro a b h
  have := congrArg (fun z : OMA.F333947 =>
    Multiplicative.toAdd (show Multiplicative ℤ × Equiv.Perm (Fin 3) from z).1) h
  simpa using this

def OMA.Trunc333947 (n : ℕ) : Type := Fin n → OMA.F333947

instance OMA.instGroupTrunc333947 (n : ℕ) : Group (OMA.Trunc333947 n) :=
  inferInstanceAs (Group (Fin n → OMA.F333947))

def OMA.res333947 (i j : ℕ) (h : i ≤ j) : OMA.Trunc333947 j →* OMA.Trunc333947 i where
  toFun x := fun k => x (Fin.castLE h k)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem OMA.small333947 (U : Set (ℕ → OMA.F333947)) (hU : U ∈ 𝓝 (1 : ℕ → OMA.F333947)) :
    ∃ I : Set ℕ, I.Finite ∧ {x : ℕ → OMA.F333947 | ∀ i ∈ I, x i = 1} ⊆ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hsub⟩ := hU
  refine ⟨I, hI, fun x hx => hsub (fun i hi => ?_)⟩
  rw [hx i hi]
  exact mem_of_mem_nhds (ht i)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333947.main) := by
  intro H
  haveI := OMA.infF333947
  have hLC : ¬ LocallyCompactSpace (ℕ → OMA.F333947) := by
    intro hLC
    obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds (1 : ℕ → OMA.F333947)
    obtain ⟨I, hI, hsub⟩ := OMA.small333947 N hN
    obtain ⟨m, hm⟩ := hI.infinite_compl.nonempty
    have hfin : (Function.eval m '' N).Finite :=
      (hNc.image (continuous_apply m)).finite_of_discrete
    have hcov : (Set.univ : Set OMA.F333947) ⊆ Function.eval m '' N := by
      intro a _
      refine ⟨Function.update 1 m a, hsub (fun i hi => ?_), by simp⟩
      have hne : i ≠ m := fun h => hm (h ▸ hi)
      rw [Function.update_of_ne hne]
      rfl
    exact (Set.infinite_univ.mono hcov) hfin
  have hNC : ¬ ∀ a b : ℕ → OMA.F333947, a * b = b * a := by
    intro h
    let a : ℕ → OMA.F333947 := fun _ =>
      (show OMA.F333947 from ((1 : Multiplicative ℤ), Equiv.swap (0 : Fin 3) 1))
    let b : ℕ → OMA.F333947 := fun _ =>
      (show OMA.F333947 from ((1 : Multiplicative ℤ), Equiv.swap (1 : Fin 3) 2))
    have h2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = Equiv.swap 1 2 * Equiv.swap 0 1 :=
      congrArg (fun g : ℕ → OMA.F333947 =>
        (show Multiplicative ℤ × Equiv.Perm (Fin 3) from g 0).2) (h a b)
    revert h2
    decide
  have hPD : OMA.S_mo_333947.ProDiscrete (ℕ → OMA.F333947) := by
    refine ⟨ℕ, inferInstance, inferInstance, inferInstance, OMA.Trunc333947, inferInstance,
      OMA.res333947, fun i x => rfl, fun i j k hij hjk x => rfl, ?_⟩
    letI : ∀ n, TopologicalSpace (OMA.Trunc333947 n) := fun _ => ⊥
    haveI : ∀ n, DiscreteTopology (OMA.Trunc333947 n) := fun _ => ⟨rfl⟩
    let e : (ℕ → OMA.F333947) ≃* OMA.S_mo_333947.invLimit OMA.Trunc333947 OMA.res333947 :=
      { toFun := fun x => ⟨fun n k => x k.1, fun i j h => rfl⟩
        invFun := fun y m => y.1 (m + 1) ⟨m, Nat.lt_succ_self m⟩
        left_inv := fun x => rfl
        right_inv := by
          intro y
          apply Subtype.ext
          funext n k
          have hy : ∀ i j (h : i ≤ j), OMA.res333947 i j h (y.1 j) = y.1 i := y.2
          have e1 := congrFun (hy n (n + k.1 + 1) (by omega)) k
          have e2 := congrFun (hy (k.1 + 1) (n + k.1 + 1) (by omega)) ⟨k.1, Nat.lt_succ_self _⟩
          show y.1 (k.1 + 1) ⟨k.1, _⟩ = y.1 n k
          rw [← e1, ← e2]
          rfl
        map_mul' := fun x y => rfl }
    refine ⟨e, ?_, ?_⟩
    · refine Continuous.subtype_mk (continuous_pi fun n => ?_) _
      refine continuous_def.2 ?_
      intro s _
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      refine ⟨{x' : ℕ → OMA.F333947 | ∀ k : Fin n, x' k.1 = x k.1}, ?_, ?_, fun k => rfl⟩
      · intro x' hx'
        have : (fun k : Fin n => x' k.1) = fun k => x k.1 := funext hx'
        show (fun k : Fin n => x' k.1) ∈ s
        rw [this]
        exact hx
      · have : {x' : ℕ → OMA.F333947 | ∀ k : Fin n, x' k.1 = x k.1} =
            ⋂ k : Fin n, (fun x' : ℕ → OMA.F333947 => x' k.1) ⁻¹' {x k.1} := by
          ext x'
          simp
        rw [this]
        exact isOpen_iInter_of_finite fun k => (isOpen_discrete _).preimage (continuous_apply _)
    · refine continuous_pi fun m => ?_
      refine continuous_def.2 ?_
      intro s _
      have hc : Continuous (fun y : ↥(OMA.S_mo_333947.invLimit OMA.Trunc333947 OMA.res333947) =>
          y.1 (m + 1)) := (continuous_apply (m + 1)).comp continuous_subtype_val
      have hT : IsOpen {z : OMA.Trunc333947 (m + 1) | z ⟨m, Nat.lt_succ_self m⟩ ∈ s} :=
        isOpen_discrete _
      exact hT.preimage hc
  haveI h1 : TopologicalSpace.SeparableSpace OMA.F333947 := inferInstance
  haveI h3 : TopologicalSpace.SeparableSpace (ℕ → OMA.F333947) := inferInstance
  haveI h5 : PolishSpace (ℕ → OMA.F333947) := inferInstance
  obtain ⟨U, hU, hsmall⟩ := H (ℕ → OMA.F333947) h5 hLC hNC hPD
  obtain ⟨I, hI, hsub⟩ := OMA.small333947 U hU
  obtain ⟨m, hm⟩ := hI.infinite_compl.nonempty
  let K : Subgroup (ℕ → OMA.F333947) :=
    { carrier := {x | ∀ i ∈ I, x i = 1}
      mul_mem' := by
        intro a b ha hb i hi
        simp [ha i hi, hb i hi]
      one_mem' := by
        intro i _
        rfl
      inv_mem' := by
        intro a ha i hi
        simp [ha i hi] }
  have hK := hsmall K hsub
  obtain ⟨g, hg⟩ := exists_ne (1 : OMA.F333947)
  have hmem : Function.update (1 : ℕ → OMA.F333947) m g ∈ K := by
    intro i hi
    have hne : i ≠ m := fun h => hm (h ▸ hi)
    rw [Function.update_of_ne hne]
    rfl
  rw [hK, Subgroup.mem_bot] at hmem
  have := congrFun hmem m
  simp at this
  exact hg this
