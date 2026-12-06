import OMAStatements.S_mo_53847
import Mathlib

namespace OMA.X_mo_53847

open OMA.S_mo_53847

universe u v

/-- No injection from the power set of the real sequences into the continuous self-maps of a
nonempty separable metric space. -/
theorem no_inj (T : Type u) [MetricSpace T] [TopologicalSpace.SeparableSpace T]
    (F : Set (ℕ → ℝ) → C(T, T)) (hF : Function.Injective F) : False := by
  rcases isEmpty_or_nonempty T with hT | hT
  · have h : F ∅ = F Set.univ := by
      ext x
      exact (hT.false x).elim
    have h2 := hF h
    have h3 : (fun _ : ℕ => (0 : ℝ)) ∈ (Set.univ : Set (ℕ → ℝ)) := trivial
    rw [← h2] at h3
    exact h3
  · obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq T
    let Φ : C(T, T) → (ℕ → ℕ → ℝ) := fun f i j => dist (f (u i)) (u j)
    have hΦ : Function.Injective Φ := by
      intro f g hfg
      have hpt : ∀ i, f (u i) = g (u i) := by
        intro i
        have hd : ∀ j, dist (f (u i)) (u j) = dist (g (u i)) (u j) := fun j =>
          congrFun (congrFun hfg i) j
        apply eq_of_forall_dist_le
        intro ε hε
        obtain ⟨j, hj⟩ := hu.exists_dist_lt (f (u i)) (half_pos hε)
        have h1 : dist (g (u i)) (u j) < ε / 2 := by rw [← hd j]; exact hj
        have h2 := dist_triangle (f (u i)) (u j) (g (u i))
        rw [dist_comm (u j) (g (u i))] at h2
        linarith
      have := hu.equalizer f.continuous g.continuous (funext hpt)
      exact DFunLike.coe_injective this
    let e : (ℕ → ℕ → ℝ) ≃ (ℕ → ℝ) :=
      (Equiv.curry ℕ ℕ ℝ).symm.trans (Equiv.arrowCongr Nat.pairEquiv (Equiv.refl ℝ))
    exact Function.cantor_injective (fun s => e (Φ (F s)))
      (e.injective.comp (hΦ.comp hF))

section star

variable {M : Type u} [Monoid M] [Fintype M] [DecidableEq M]

/-- Left translation of coordinates by `m`. -/
def shift (m : M) (v : M → ℝ) : M → ℝ := fun b => ∑ a, if m * a = b then v a else 0

theorem shift_single (m a : M) (t : ℝ) : shift m (Pi.single a t) = Pi.single (m * a) t := by
  funext b
  simp only [shift, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp [eq_comm]
  · intro c _ hc
    simp [hc]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem shift_zero (m : M) : shift m (0 : M → ℝ) = 0 := by
  funext b
  simp [shift]

theorem shift_continuous (m : M) : Continuous (shift m) := by
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro a _
  by_cases h : m * a = b
  · simp only [h, if_true]
    exact continuous_apply a
  · simp only [h, if_false]
    exact continuous_const

theorem shift_mem (m : M) {v : M → ℝ} (hv : v ∈ UnitStar M) : shift m v ∈ UnitStar M := by
  obtain ⟨a, t, ht, rfl⟩ := hv
  exact ⟨m * a, t, ht, shift_single m a t⟩

/-- The continuous self-map of the star induced by left translation. -/
def act (m : M) : C(UnitStar M, UnitStar M) :=
  ⟨fun v => ⟨shift m v.val, shift_mem m v.property⟩,
    ((shift_continuous m).comp continuous_subtype_val).subtype_mk _⟩

end star

end OMA.X_mo_53847

open OMA.S_mo_53847 OMA.X_mo_53847 in
theorem OMA.solution : type_of% @OMA.S_mo_53847.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ r V h
    obtain ⟨F, hF, -⟩ := h
    exact no_inj T F hF
  · intro S _ _ _
    have h0 : (0 : WithOne S → ℝ) ∈ UnitStar (WithOne S) :=
      ⟨1, 0, ⟨le_refl _, zero_le_one⟩, by simp⟩
    refine ⟨⟨0, h0⟩, rfl, fun s => act (s : WithOne S), ?_, ?_, ?_⟩
    · intro s s' h
      have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
      have hp : (Pi.single (1 : WithOne S) (1 : ℝ)) ∈ UnitStar (WithOne S) := ⟨1, 1, h1, rfl⟩
      have h2 := congrArg (fun f : C(UnitStar (WithOne S), UnitStar (WithOne S)) =>
        (f ⟨_, hp⟩).val (s : WithOne S)) h
      simp only [act, ContinuousMap.coe_mk, shift_single, mul_one, Pi.single_apply] at h2
      simp only [if_true] at h2
      by_cases hs : (s : WithOne S) = (s' : WithOne S)
      · exact WithOne.coe_inj.1 hs
      · rw [if_neg hs] at h2
        exact absurd h2 one_ne_zero
    · intro s t
      ext v : 1
      apply Subtype.ext
      obtain ⟨a, τ, hτ, hv⟩ := v.property
      simp only [act, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hv, shift_single,
        WithOne.coe_mul, mul_assoc]
    · intro s
      refine ⟨Subtype.ext (shift_zero _), ?_⟩
      rintro v (hv | ⟨a, hv⟩)
      · left
        simp only [act, ContinuousMap.coe_mk, hv, shift_zero]
      · right
        exact ⟨(s : WithOne S) * a, by simp only [act, ContinuousMap.coe_mk, hv, shift_single]⟩
