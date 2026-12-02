import OMAStatements.S_mo_224498
import Mathlib

namespace W268A
open OMA.S_mo_224498

lemma part1 : @IsTopologicalAddGroup finSeq coordTopology _ ∧ @ContinuousSMul ℝ finSeq _ _ coordTopology ∧
      @LocallyConvexSpace ℝ finSeq _ _ _ _ coordTopology ∧ @T2Space finSeq coordTopology := by
  unfold coordTopology
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

def A (n : ℕ) : Set (ℕ → ℝ) := {x | ∀ i, n ≤ i → x i = 0}

lemma A_closed (n : ℕ) : IsClosed (A n) := by
  have : A n = ⋂ i, ⋂ (_ : n ≤ i), {x : ℕ → ℝ | x i = 0} := by
    ext x; simp [A]
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

lemma part2 : ∃ s : TopologicalSpace finSeq, s ≤ coordTopology ∧ @PolishSpace finSeq s := by
  have hU : PolishSpace.IsClopenable (⋃ n, A n) :=
    PolishSpace.IsClopenable.iUnion fun n => (A_closed n).isClopenable
  obtain ⟨t', hle, hpol, hcl, -⟩ := hU
  have hset : (⋃ n, A n) = (finSeq : Set (ℕ → ℝ)) := by
    ext x; simp [A, finSeq]
  rw [hset] at hcl
  refine ⟨TopologicalSpace.induced (Subtype.val : finSeq → (ℕ → ℝ)) t', ?_, ?_⟩
  · exact induced_mono hle
  · letI := t'
    exact hcl.polishSpace

def F (n : ℕ) : Submodule ℝ finSeq where
  carrier := {x | ∀ i, n ≤ i → (x : ℕ → ℝ) i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

def restr (n : ℕ) : F n →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := fun i => ((x : finSeq) : ℕ → ℝ) i
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

lemma restr_inj (n : ℕ) : Function.Injective (restr n) := by
  intro x y h
  apply Subtype.ext; apply Subtype.ext
  funext i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · rw [x.2 i (not_lt.mp hi), y.2 i (not_lt.mp hi)]

instance (n : ℕ) : FiniteDimensional ℝ (F n) :=
  FiniteDimensional.of_injective (restr n) (restr_inj n)

lemma part3 : ¬ ∃ s : TopologicalSpace finSeq, s ≤ coordTopology ∧ @PolishSpace finSeq s ∧
        @IsTopologicalAddGroup finSeq s _ ∧ @ContinuousSMul ℝ finSeq _ _ s := by
  rintro ⟨s, hle, hpol, htag, hsmul⟩
  let _ := s
  have hT2 : T2Space finSeq := t2Space_antitone hle part1.2.2.2
  have hcl : ∀ n, IsClosed ((F n : Submodule ℝ finSeq) : Set finSeq) := fun n =>
    Submodule.closed_of_finiteDimensional (F n)
  have hU : ⋃ n, ((F n : Submodule ℝ finSeq) : Set finSeq) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, hn⟩
  have : Nonempty finSeq := ⟨0⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
  have htop := Submodule.eq_top_of_nonempty_interior' (F n) hn
  let e : finSeq := ⟨Pi.single n 1, n + 1, fun i hi => by
    simp [Pi.single_apply, show i ≠ n by omega]⟩
  have : e ∈ F n := by rw [htop]; trivial
  have := this n le_rfl
  simp [e] at this

end W268A

theorem OMA.solution : type_of% @OMA.S_mo_224498.main :=
  ⟨W268A.part1, W268A.part2, W268A.part3⟩
