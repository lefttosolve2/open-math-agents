import OMAStatements.S_mo_53847

open OMA.S_mo_53847

namespace OMA.P_mo_53847

private theorem part1
    (T : Type*) [MetricSpace T] [TopologicalSpace.SeparableSpace T] (r : T) (V : Set T) :
    ¬ ActsFaithfully (S := Set (ℕ → ℝ)) r V := by
  rintro ⟨F, hFinj, -, -⟩
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hD_count.to_subtype
  obtain ⟨ι, hι⟩ := exists_injective_nat D
  let α : T → ℕ → ℝ := fun x => Function.extend ι (fun d : D => dist x d.1) 0
  have hα : Function.Injective α := by
    intro x y hxy
    have heq : (fun z => dist x z) = (fun z => dist y z) := by
      apply Continuous.ext_on hD_dense (continuous_const.dist continuous_id)
        (continuous_const.dist continuous_id)
      intro d hd
      have h1 := congrFun hxy (ι ⟨d, hd⟩)
      simpa [α, hι.extend_apply] using h1
    have h0 : dist x x = dist y x := congrFun heq x
    rw [dist_self] at h0
    exact (dist_eq_zero.mp h0.symm).symm
  let β : C(T, T) → ℕ → ℝ := fun f n =>
    Function.extend ι (fun d : D => α (f d.1)) (fun _ _ => 0) (Nat.unpair n).1 (Nat.unpair n).2
  have hβ : Function.Injective β := by
    intro f g hfg
    ext x
    have heq : (f : T → T) = (g : T → T) := by
      apply Continuous.ext_on hD_dense f.continuous g.continuous
      intro d hd
      apply hα
      funext m
      have h1 := congrFun hfg (Nat.pair (ι ⟨d, hd⟩) m)
      simpa [β, Nat.unpair_pair, hι.extend_apply] using h1
    exact congrFun heq x
  let h : Set (ℕ → ℝ) → ℕ → ℝ := β ∘ F
  have hh : Function.Injective h := hβ.comp hFinj
  let A : Set (ℕ → ℝ) := {x | ∃ B : Set (ℕ → ℝ), h B = x ∧ x ∉ B}
  by_cases hA : h A ∈ A
  · have ⟨B, hBA, hnot⟩ := hA
    rw [hh hBA] at hnot
    exact hnot hA
  · exact hA ⟨A, rfl, hA⟩

private def starMap {S : Type*} [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) (v : WithOne S → ℝ) : WithOne S → ℝ :=
  fun b => ∑ a ∈ Finset.univ.filter (fun a : WithOne S => (s : WithOne S) * a = b), v a

private lemma starMap_zero {S : Type*} [Semigroup S] [Fintype (WithOne S)]
    [DecidableEq (WithOne S)] (s : S) :
    starMap s 0 = 0 := by
  funext b
  simp [starMap]

private lemma starMap_single {S : Type*} [Semigroup S] [Fintype (WithOne S)]
    [DecidableEq (WithOne S)] (s : S) (a : WithOne S) (t : ℝ) :
    starMap s (Pi.single a t) = Pi.single ((s : WithOne S) * a) t := by
  funext b
  simp only [starMap]
  by_cases hb : b = (s : WithOne S) * a
  · subst hb
    rw [Pi.single_eq_same]
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
    · intro x _ hxa
      rw [Pi.single_eq_of_ne hxa]
    · intro ha
      exfalso
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩)
  · rw [Pi.single_eq_of_ne hb]
    apply Finset.sum_eq_zero
    intro x hx
    have hxs : (s : WithOne S) * x = b := (Finset.mem_filter.mp hx).2
    have hxa : x ≠ a := by
      intro h
      subst h
      exact hb hxs.symm
    rw [Pi.single_eq_of_ne hxa]

private lemma continuous_starMap {S : Type*} [Semigroup S] [Fintype (WithOne S)]
    [DecidableEq (WithOne S)] (s : S) :
    Continuous (starMap s) := by
  apply continuous_pi
  intro b
  exact continuous_finsetSum _ fun a _ => continuous_apply a

private lemma starMap_mem_unitStar {S : Type*} [Semigroup S] [Fintype (WithOne S)]
    [DecidableEq (WithOne S)] (s : S) {v : WithOne S → ℝ} (hv : v ∈ UnitStar (WithOne S)) :
    starMap s v ∈ UnitStar (WithOne S) := by
  rcases hv with ⟨a, t, ht, rfl⟩
  exact ⟨(s : WithOne S) * a, t, ht, starMap_single s a t⟩

private theorem part2
    (S : Type*) [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)] :
    ∃ r : UnitStar (WithOne S), r.val = 0 ∧
      ActsFaithfully (S := S) r {v | StarVertex v.val} := by
  let r : UnitStar (WithOne S) :=
    ⟨0, ⟨1, 0, ⟨le_rfl, zero_le_one⟩, (Pi.single_zero (1 : WithOne S)).symm⟩⟩
  refine ⟨r, rfl, ?_⟩
  let F : S → C(UnitStar (WithOne S), UnitStar (WithOne S)) := fun s =>
    ⟨fun v => ⟨starMap s v.1, starMap_mem_unitStar s v.2⟩,
      ((continuous_starMap s).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro s t hst
    have h1 : (Pi.single (1 : WithOne S) (1 : ℝ)) ∈ UnitStar (WithOne S) :=
      ⟨1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have heq : (F s ⟨Pi.single 1 1, h1⟩).val = (F t ⟨Pi.single 1 1, h1⟩).val :=
      congrArg (fun f : C(UnitStar (WithOne S), UnitStar (WithOne S)) =>
        (f ⟨Pi.single 1 1, h1⟩).val) hst
    change starMap s (Pi.single 1 1) = starMap t (Pi.single 1 1) at heq
    rw [starMap_single, starMap_single, mul_one, mul_one] at heq
    have hval := congrFun heq (s : WithOne S)
    by_contra hne
    have hne' : (s : WithOne S) ≠ (t : WithOne S) := fun h => hne (WithOne.coe_injective h)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne'] at hval
    exact one_ne_zero hval
  · intro s t
    ext v : 1
    apply Subtype.ext
    rcases v with ⟨v, a, c, hc, rfl⟩
    change starMap (s * t) (Pi.single a c) = starMap s (starMap t (Pi.single a c))
    rw [starMap_single, starMap_single, starMap_single, WithOne.coe_mul, mul_assoc]
  · intro s
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      change starMap s 0 = 0
      exact starMap_zero s
    · intro v hv
      rcases hv with hv0 | ⟨a, hva⟩
      · left
        change starMap s v.val = 0
        rw [hv0, starMap_zero]
      · right
        refine ⟨(s : WithOne S) * a, ?_⟩
        change starMap s v.val = Pi.single ((s : WithOne S) * a) 1
        rw [hva, starMap_single]

end OMA.P_mo_53847

theorem OMA.solution : type_of% @OMA.S_mo_53847.main :=
  ⟨fun T _ _ r V => OMA.P_mo_53847.part1 T r V, fun S _ _ _ => OMA.P_mo_53847.part2 S⟩
