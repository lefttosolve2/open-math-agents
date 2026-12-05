import OMAStatements.S_mo_53847
import Mathlib

namespace OMA.Sol53847

open OMA.S_mo_53847

/-- No injection from `Set (ℕ → ℝ)` into the continuous self-maps of a separable metric space. -/
theorem part1 (T : Type*) [MetricSpace T] [TopologicalSpace.SeparableSpace T] (r : T)
    (F : Set (ℕ → ℝ) → C(T, T)) (hF : Function.Injective F) : False := by
  haveI : Nonempty T := ⟨r⟩
  have hd : DenseRange (TopologicalSpace.denseSeq T) := TopologicalSpace.denseRange_denseSeq T
  have he : Function.Injective (fun (x : T) (n : ℕ) => dist x (TopologicalSpace.denseSeq T n)) := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨n, hn⟩ := hd.exists_dist_lt x (half_pos hpos)
    have h1 : dist x (TopologicalSpace.denseSeq T n) = dist y (TopologicalSpace.denseSeq T n) :=
      congrFun hxy n
    have h2 := dist_triangle x (TopologicalSpace.denseSeq T n) y
    rw [dist_comm (TopologicalSpace.denseSeq T n) y] at h2
    linarith
  have hg : Function.Injective (fun (f : C(T, T)) (n : ℕ) => f (TopologicalSpace.denseSeq T n)) := by
    intro f1 f2 h
    apply DFunLike.coe_injective
    exact hd.equalizer f1.continuous f2.continuous (funext fun n => congrFun h n)
  have hφ : Function.Injective (fun (A : Set (ℕ → ℝ)) (k : ℕ) =>
      dist (F A (TopologicalSpace.denseSeq T (Nat.unpair k).1))
        (TopologicalSpace.denseSeq T (Nat.unpair k).2)) := by
    intro A B hAB
    apply hF
    apply hg
    funext n
    apply he
    funext m
    have h3 := congrFun hAB (Nat.pair n m)
    simpa [Nat.unpair_pair] using h3
  exact Function.cantor_injective _ hφ

/-- The linear map permuting the coordinates by left multiplication by `s`. -/
noncomputable def L (S : Type*) [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) (v : WithOne S → ℝ) : WithOne S → ℝ :=
  fun b => ∑ a, if (s : WithOne S) * a = b then v a else 0

theorem L_single {S : Type*} [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) (a : WithOne S) (t : ℝ) :
    L S s (Pi.single a t) = Pi.single ((s : WithOne S) * a) t := by
  funext b
  unfold L
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_apply, eq_comm]
  · intro a' _ ha'
    simp [Pi.single_apply, ha']
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem L_zero {S : Type*} [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) : L S s 0 = 0 := by
  funext b
  simp [L]

theorem L_cont {S : Type*} [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) : Continuous (L S s) := by
  unfold L
  refine continuous_pi fun b => continuous_finset_sum _ fun a _ => ?_
  by_cases h : (s : WithOne S) * a = b
  · simp only [h, if_true]
    exact continuous_apply a
  · simp only [h, if_false]
    exact continuous_const

theorem L_mem {S : Type*} [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) (v : UnitStar (WithOne S)) : L S s v.1 ∈ UnitStar (WithOne S) := by
  obtain ⟨v, a, t, ht, rfl⟩ := v
  exact ⟨(s : WithOne S) * a, t, ht, L_single s a t⟩

/-- The action of `s` on the star. -/
noncomputable def act (S : Type*) [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) : C(UnitStar (WithOne S), UnitStar (WithOne S)) :=
  ⟨fun v => ⟨L S s v.1, L_mem s v⟩, ((L_cont s).comp continuous_subtype_val).subtype_mk _⟩

theorem act_val {S : Type*} [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)]
    (s : S) (v : UnitStar (WithOne S)) : (act S s v).1 = L S s v.1 := rfl

theorem part2 (S : Type*) [Semigroup S] [Fintype (WithOne S)] [DecidableEq (WithOne S)] :
    ∃ r : UnitStar (WithOne S), r.val = 0 ∧
      ActsFaithfully (S := S) r {v | StarVertex v.val} := by
  refine ⟨⟨0, 1, 0, ⟨le_refl 0, zero_le_one⟩, by simp⟩, rfl, act S, ?_, ?_, ?_⟩
  · intro s s' h
    have hmem : (Pi.single (1 : WithOne S) (1 : ℝ)) ∈ UnitStar (WithOne S) :=
      ⟨1, 1, ⟨zero_le_one, le_refl 1⟩, rfl⟩
    have h1 : (act S s ⟨_, hmem⟩).1 (s : WithOne S) = (act S s' ⟨_, hmem⟩).1 (s : WithOne S) := by
      rw [h]
    rw [act_val, act_val, L_single, L_single, mul_one, mul_one, Pi.single_eq_same,
      Pi.single_apply] at h1
    by_contra hne
    have hne' : (s : WithOne S) ≠ (s' : WithOne S) := fun hc => hne (WithOne.coe_injective hc)
    rw [if_neg hne'] at h1
    exact one_ne_zero h1
  · intro s t
    apply ContinuousMap.ext
    rintro ⟨v, a, x, hx, rfl⟩
    apply Subtype.ext
    rw [ContinuousMap.comp_apply, act_val, act_val]
    have h2 : (act S t ⟨Pi.single a x, a, x, hx, rfl⟩).1 = Pi.single ((t : WithOne S) * a) x := by
      rw [act_val, L_single]
    rw [h2, L_single, L_single, WithOne.coe_mul, mul_assoc]
  · intro s
    refine ⟨?_, ?_⟩
    · apply Subtype.ext
      rw [act_val]
      exact L_zero s
    · rintro ⟨v, hv⟩ hvert
      show StarVertex (act S s ⟨v, hv⟩).1
      rw [act_val]
      rcases hvert with h | ⟨a, h⟩
      · left
        have h0 : v = 0 := h
        subst h0
        exact L_zero s
      · right
        have h0 : v = Pi.single a 1 := h
        subst h0
        exact ⟨(s : WithOne S) * a, L_single s a 1⟩

end OMA.Sol53847

theorem OMA.solution : type_of% @OMA.S_mo_53847.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ r V h
    obtain ⟨F, hF, -, -⟩ := h
    exact OMA.Sol53847.part1 T r F hF
  · intro S _ _ _
    exact OMA.Sol53847.part2 S
