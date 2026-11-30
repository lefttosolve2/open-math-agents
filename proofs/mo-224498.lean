import OMAStatements.S_mo_224498
import Mathlib

namespace OMA.B224498

open OMA.S_mo_224498 Set

/-- The vectors supported below `n`, a submodule of `finSeq`. -/
def below (n : ℕ) : Submodule ℝ finSeq where
  carrier := {x | ∀ i, n ≤ i → x.1 i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

/-- Restriction of `below n` to the first `n` coordinates. -/
def restr (n : ℕ) : below n →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := fun i => x.1.1 i
  map_add' x y := rfl
  map_smul' c x := rfl

theorem restr_injective (n : ℕ) : Function.Injective (restr n) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · push_neg at hi
    rw [x.2 i hi, y.2 i hi]

instance (n : ℕ) : FiniteDimensional ℝ (below n) :=
  Module.Finite.of_injective (restr n) (restr_injective n)

theorem part3 : ¬ ∃ s : TopologicalSpace finSeq, s ≤ coordTopology ∧ @PolishSpace finSeq s ∧
    @IsTopologicalAddGroup finSeq s _ ∧ @ContinuousSMul ℝ finSeq _ _ s := by
  rintro ⟨s, -, hP, hG, hS⟩
  let _ : TopologicalSpace finSeq := s
  have hcl : ∀ n, IsClosed ((below n : Submodule ℝ finSeq) : Set finSeq) := fun n =>
    (below n).closed_of_finiteDimensional
  have hun : ⋃ n, ((below n : Submodule ℝ finSeq) : Set finSeq) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := x.2
    exact mem_iUnion.2 ⟨n, hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hcl hun
  have : Filter.NeBot (nhdsWithin (0 : ℝ) {x : ℝ | IsUnit x}) := NormedField.nhdsWithin_isUnit_neBot
  have htop := Submodule.eq_top_of_nonempty_interior' (below n) hn
  let e : finSeq := ⟨fun i => if i = n then 1 else 0, ⟨n + 1, fun i hi => by
    show (if i = n then (1 : ℝ) else 0) = 0
    rw [if_neg (by omega)]⟩⟩
  have he : e ∈ below n := by rw [htop]; trivial
  have := he n le_rfl
  simp [e] at this

theorem part2 : ∃ s : TopologicalSpace finSeq, s ≤ coordTopology ∧ @PolishSpace finSeq s := by
  classical
  let len : finSeq → ℕ := fun x => Nat.find x.2
  let j : finSeq → (ℕ → ℝ) × ℕ × ℝ := fun x =>
    (x.1, len x, if len x = 0 then 0 else 1 / x.1 (len x - 1))
  let C : Set ((ℕ → ℝ) × ℕ × ℝ) := {p | (∀ i, p.2.1 ≤ i → p.1 i = 0) ∧
    (p.2.1 = 0 → p.2.2 = 0) ∧ ∀ m, p.2.1 = m + 1 → p.2.2 * p.1 m = 1}
  have hrange : range j = C := by
    ext ⟨y, n, t⟩
    constructor
    · rintro ⟨x, hx⟩
      simp only [j, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      refine ⟨Nat.find_spec x.2, fun h => if_pos h, fun m hm => ?_⟩
      have hm' : Nat.find x.2 = m + 1 := hm
      have hmin : ¬ ∀ i, m ≤ i → x.1 i = 0 := Nat.find_min x.2 (by omega)
      have hxm : x.1 m ≠ 0 := by
        intro h0
        apply hmin
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with h | h
        · rw [← h]; exact h0
        · exact Nat.find_spec x.2 i (by omega)
      show (if Nat.find x.2 = 0 then (0 : ℝ) else 1 / x.1 (Nat.find x.2 - 1)) * x.1 m = 1
      rw [hm', if_neg (by omega), Nat.add_sub_cancel]
      field_simp
    · rintro ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      have hy : ∃ n, ∀ i, n ≤ i → y i = 0 := ⟨n, h1⟩
      have hlen : Nat.find hy = n := by
        rw [Nat.find_eq_iff]
        refine ⟨h1, fun k hk hP => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have := h3 m rfl
        rw [hP m (by omega), mul_zero] at this
        exact zero_ne_one this
      refine ⟨⟨y, hy⟩, ?_⟩
      simp only [j, len, hlen, Prod.mk.injEq, true_and]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [if_pos h0, h2 h0]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [if_neg (by omega), Nat.add_sub_cancel]
        have := h3 m rfl
        exact (eq_one_div_of_mul_eq_one_left this).symm
  have hC : IsClosed C := by
    have hcont : Continuous (fun p : (ℕ → ℝ) × ℕ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
    have e1 : C = (⋂ i, {p : (ℕ → ℝ) × ℕ × ℝ | p.2.1 ≤ i → p.1 i = 0}) ∩
        ({p : (ℕ → ℝ) × ℕ × ℝ | p.2.1 = 0 → p.2.2 = 0} ∩
          ⋂ m, {p : (ℕ → ℝ) × ℕ × ℝ | p.2.1 = m + 1 → p.2.2 * p.1 m = 1}) := by
      ext p
      simp [C]
    rw [e1]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun i =>
        isClosed_imp ((isOpen_discrete {k : ℕ | k ≤ i}).preimage hcont)
          (isClosed_eq ((continuous_apply i).comp continuous_fst) continuous_const)
    · exact isClosed_imp ((isOpen_discrete {k : ℕ | k = 0}).preimage hcont)
        (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)
    · exact isClosed_iInter fun m =>
        isClosed_imp ((isOpen_discrete {k : ℕ | k = m + 1}).preimage hcont)
          (isClosed_eq ((continuous_snd.comp continuous_snd).mul
            ((continuous_apply m).comp continuous_fst)) continuous_const)
  have hj : Function.Injective j := fun x y h => Subtype.ext (congrArg Prod.fst h)
  have : PolishSpace (range j) := by
    rw [hrange]
    exact hC.polishSpace
  let e := Equiv.ofInjective j hj
  refine ⟨TopologicalSpace.induced e inferInstance, ?_, e.polishSpace_induced⟩
  unfold coordTopology
  rw [← continuous_iff_le_induced]
  have hc : @Continuous finSeq (range j) (TopologicalSpace.induced e inferInstance) _ e :=
    continuous_induced_dom
  have : (Subtype.val : finSeq → (ℕ → ℝ)) = (fun c : range j => c.1.1) ∘ e := by
    funext x
    rfl
  rw [this]
  exact @Continuous.comp _ _ _ (TopologicalSpace.induced e inferInstance) _ _ _ _
    (continuous_fst.comp continuous_subtype_val) hc

end OMA.B224498

open OMA.S_mo_224498 in
theorem OMA.solution : type_of% @OMA.S_mo_224498.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, OMA.B224498.part2, OMA.B224498.part3⟩
  · exact (inferInstance : IsTopologicalAddGroup finSeq)
  · exact (inferInstance : ContinuousSMul ℝ finSeq)
  · exact (inferInstance : LocallyConvexSpace ℝ finSeq)
  · exact (inferInstance : T2Space finSeq)
