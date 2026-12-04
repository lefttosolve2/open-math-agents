import OMAStatements.S_mo_507618

-- Problem: projective limit for pre-hilbert space and linear contraction
-- Upstream: formal-conjectures statements/mo-507618.lean:0 (declaration OMA.S_mo_507618.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- (1) The limit is the space of compatible families with bounded norms, with the supremum norm.
-- Norms increase along the directed set (the maps are contractions), so the parallelogram law passes
-- to the supremum and InnerProductSpace.ofNorm gives the inner product. Projections are contractions,
-- the mediating map is x -> (f i x), and completeness is checked coordinatewise.
-- (2) A product of the scalar field with itself would contain vectors xi, eta of norm at most 1 with
-- norm (xi + eta) >= 2 and norm (xi - eta) >= 2, against the parallelogram law.

namespace OMA.Mo507618

open OMA.S_mo_507618 Filter Topology

theorem sq_sup_le {ι : Type} [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (c : ℝ)
    (h : ∀ i, f i * f i ≤ c) : (⨆ i, f i) * (⨆ i, f i) ≤ c := by
  have hc : 0 ≤ c := (mul_self_nonneg _).trans (h (Classical.arbitrary ι))
  have h1 : ∀ i, f i ≤ Real.sqrt c := fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (by rw [sq]; exact h i))
  have h2 : (⨆ i, f i) ≤ Real.sqrt c := ciSup_le h1
  have h3 : 0 ≤ ⨆ i, f i :=
    (hf (Classical.arbitrary ι)).trans
      (le_ciSup (f := f) ⟨Real.sqrt c, by rintro _ ⟨i, rfl⟩; exact h1 i⟩ _)
  calc (⨆ i, f i) * (⨆ i, f i) ≤ Real.sqrt c * Real.sqrt c := mul_self_le_mul_self h3 h2
    _ = c := Real.mul_self_sqrt hc

section
variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {H : ι → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

def Lsub (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i) : Submodule 𝕜 (∀ i, H i) where
  carrier := {x | (∀ i j (h : i ≤ j), T i j h (x j) = x i) ∧
    BddAbove (Set.range fun i => ‖x i‖)}
  add_mem' := by
    rintro x y ⟨hx1, B, hB⟩ ⟨hy1, C, hC⟩
    refine ⟨fun i j h => by simp [hx1 i j h, hy1 i j h], B + C, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (norm_add_le _ _).trans (add_le_add (hB ⟨i, rfl⟩) (hC ⟨i, rfl⟩))
  zero_mem' := ⟨fun i j h => by simp, 0, by rintro _ ⟨i, rfl⟩; simp⟩
  smul_mem' := by
    rintro c x ⟨hx1, B, hB⟩
    refine ⟨fun i j h => by simp [hx1 i j h], ‖c‖ * B, ?_⟩
    rintro _ ⟨i, rfl⟩
    show ‖c • x i‖ ≤ ‖c‖ * B
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB ⟨i, rfl⟩) (norm_nonneg c)

variable (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i)

def LT (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i) : Type := ↥(Lsub T)

instance : AddCommGroup (LT T) := inferInstanceAs (AddCommGroup ↥(Lsub T))

instance : Module 𝕜 (LT T) := inferInstanceAs (Module 𝕜 ↥(Lsub T))

def co (x : LT T) : ↥(Lsub T) := x

def ofSub (y : ↥(Lsub T)) : LT T := y

noncomputable def gnorm : AddGroupNorm (LT T) where
  toFun x := ⨆ i, ‖(co T x).1 i‖
  map_zero' := by
    show (⨆ i, ‖(0 : H i)‖) = 0
    simp
  add_le' x y := ciSup_le fun i =>
    (norm_add_le ((co T x).1 i) ((co T y).1 i)).trans (add_le_add (le_ciSup (co T x).2.2 i) (le_ciSup (co T y).2.2 i))
  neg' x := by
    show (⨆ i, ‖-(co T x).1 i‖) = ⨆ i, ‖(co T x).1 i‖
    simp
  eq_zero_of_map_eq_zero' x hx := by
    refine Subtype.ext (funext fun i => ?_)
    have h1 : ‖(co T x).1 i‖ ≤ ⨆ i, ‖(co T x).1 i‖ := le_ciSup (co T x).2.2 i
    have h2 : (⨆ i, ‖(co T x).1 i‖) = 0 := hx
    rw [h2] at h1
    exact norm_le_zero_iff.mp h1

noncomputable instance : NormedAddCommGroup (LT T) := (gnorm T).toNormedAddCommGroup

theorem coord_le (x : LT T) (i : ι) : ‖(co T x).1 i‖ ≤ ‖x‖ := le_ciSup (co T x).2.2 i

theorem norm_le_of (x : LT T) (c : ℝ) (h : ∀ i, ‖(co T x).1 i‖ ≤ c) : ‖x‖ ≤ c := ciSup_le h

noncomputable instance : NormedSpace 𝕜 (LT T) where
  norm_smul_le c x := norm_le_of T _ _ fun i => by
    show ‖c • (co T x).1 i‖ ≤ ‖c‖ * ‖x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (coord_le T x i) (norm_nonneg c)

theorem mono (hT : ∀ i j h, IsContraction (T i j h)) (x : LT T) {i j : ι} (h : i ≤ j) :
    ‖(co T x).1 i‖ ≤ ‖(co T x).1 j‖ := by
  rw [← (co T x).2.1 i j h]
  exact hT i j h _

theorem para_le (hT : ∀ i j h, IsContraction (T i j h)) (x y : LT T) :
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ ≤ 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  have key : ∀ i j, ‖(co T (x + y)).1 i‖ * ‖(co T (x + y)).1 i‖ + ‖(co T (x - y)).1 j‖ * ‖(co T (x - y)).1 j‖ ≤
      2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have h1 := mul_self_le_mul_self (norm_nonneg _) (mono T hT (x + y) hik)
    have h2 := mul_self_le_mul_self (norm_nonneg _) (mono T hT (x - y) hjk)
    have h3 : ‖(co T (x + y)).1 k‖ * ‖(co T (x + y)).1 k‖ + ‖(co T (x - y)).1 k‖ * ‖(co T (x - y)).1 k‖ =
        2 * (‖(co T x).1 k‖ * ‖(co T x).1 k‖ + ‖(co T y).1 k‖ * ‖(co T y).1 k‖) :=
      parallelogram_law_with_norm_mul 𝕜 ((co T x).1 k) ((co T y).1 k)
    have h4 := mul_self_le_mul_self (norm_nonneg _) (coord_le T x k)
    have h5 := mul_self_le_mul_self (norm_nonneg _) (coord_le T y k)
    linarith
  have s1 : ∀ j, ‖x + y‖ * ‖x + y‖ ≤
      2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) - ‖(co T (x - y)).1 j‖ * ‖(co T (x - y)).1 j‖ := fun j =>
    sq_sup_le (fun i => ‖(co T (x + y)).1 i‖) (fun i => norm_nonneg _) _ (fun i => by linarith [key i j])
  have s2 : ‖x - y‖ * ‖x - y‖ ≤ 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) - ‖x + y‖ * ‖x + y‖ :=
    sq_sup_le (fun j => ‖(co T (x - y)).1 j‖) (fun j => norm_nonneg _) _ (fun j => by linarith [s1 j])
  linarith

theorem para_ge (hT : ∀ i j h, IsContraction (T i j h)) (x y : LT T) :
    2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) ≤ ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ := by
  have key : ∀ i j, 2 * (‖(co T x).1 i‖ * ‖(co T x).1 i‖ + ‖(co T y).1 j‖ * ‖(co T y).1 j‖) ≤
      ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ := by
    intro i j
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have h1 := mul_self_le_mul_self (norm_nonneg _) (mono T hT x hik)
    have h2 := mul_self_le_mul_self (norm_nonneg _) (mono T hT y hjk)
    have h3 : ‖(co T (x + y)).1 k‖ * ‖(co T (x + y)).1 k‖ + ‖(co T (x - y)).1 k‖ * ‖(co T (x - y)).1 k‖ =
        2 * (‖(co T x).1 k‖ * ‖(co T x).1 k‖ + ‖(co T y).1 k‖ * ‖(co T y).1 k‖) :=
      parallelogram_law_with_norm_mul 𝕜 ((co T x).1 k) ((co T y).1 k)
    have h4 := mul_self_le_mul_self (norm_nonneg _) (coord_le T (x + y) k)
    have h5 := mul_self_le_mul_self (norm_nonneg _) (coord_le T (x - y) k)
    linarith
  have s1 : ∀ j, ‖x‖ * ‖x‖ ≤
      (‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖) / 2 - ‖(co T y).1 j‖ * ‖(co T y).1 j‖ := fun j =>
    sq_sup_le (fun i => ‖(co T x).1 i‖) (fun i => norm_nonneg _) _ (fun i => by linarith [key i j])
  have s2 : ‖y‖ * ‖y‖ ≤ (‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖) / 2 - ‖x‖ * ‖x‖ :=
    sq_sup_le (fun j => ‖(co T y).1 j‖) (fun j => norm_nonneg _) _ (fun j => by linarith [s1 j])
  linarith

noncomputable def ips (hT : ∀ i j h, IsContraction (T i j h)) : InnerProductSpace 𝕜 (LT T) :=
  InnerProductSpace.ofNorm 𝕜 fun x y => le_antisymm (para_le T hT x y) (para_ge T hT x y)

noncomputable def proj (i : ι) : LT T →L[𝕜] H i :=
  LinearMap.mkContinuous
    { toFun := fun x => (co T x).1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    (fun x => by rw [one_mul]; exact coord_le T x i)

noncomputable def lift (X : Type) [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    (f : ∀ i, X →L[𝕜] H i) (hf : ∀ i, IsContraction (f i))
    (hc : ∀ i j h x, T i j h (f j x) = f i x) : X →L[𝕜] LT T :=
  LinearMap.mkContinuous
    { toFun := fun x => ofSub T ⟨fun i => f i x, fun i j h => hc i j h x, ‖x‖,
        by rintro _ ⟨i, rfl⟩; exact hf i x⟩
      map_add' := fun x y => Subtype.ext (funext fun i => map_add (f i) x y)
      map_smul' := fun c x => Subtype.ext (funext fun i => map_smul (f i) c x) } 1
    (fun x => by rw [one_mul]; exact norm_le_of T _ _ fun i => hf i x)

theorem complete [∀ i, CompleteSpace (H i)] : CompleteSpace (LT T) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hcoord : ∀ i, CauchySeq (fun n => (co T (u n)).1 i) := fun i => by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact coord_le T (u m - u n) i
  choose x hx using fun i => cauchySeq_tendsto_of_complete (hcoord i)
  obtain ⟨C, hC⟩ := hu.norm_bddAbove
  have hxmem : x ∈ Lsub T := by
    refine ⟨fun i j h => ?_, C, ?_⟩
    · have h1 : Tendsto (fun n => T i j h ((co T (u n)).1 j)) atTop (𝓝 (T i j h (x j))) :=
        ((T i j h).continuous.tendsto _).comp (hx j)
      have h2 : (fun n => T i j h ((co T (u n)).1 j)) = fun n => (co T (u n)).1 i :=
        funext fun n => (co T (u n)).2.1 i j h
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (hx i)
    · rintro _ ⟨i, rfl⟩
      exact le_of_tendsto' (hx i).norm fun n => (coord_le T (u n) i).trans (hC ⟨n, rfl⟩)
  refine ⟨ofSub T ⟨x, hxmem⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of T _ _ fun i => ?_) (half_lt_self hε)
  have h1 : Tendsto (fun m => ‖(co T (u n)).1 i - (co T (u m)).1 i‖) atTop (𝓝 ‖(co T (u n)).1 i - x i‖) :=
    (tendsto_const_nhds.sub (hx i)).norm
  refine le_of_tendsto h1 (eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
  have h2 := hN n hn m hm
  rw [dist_eq_norm] at h2
  exact (coord_le T (u n - u m) i).trans h2.le

end

theorem no_product (𝕜 : Type) [RCLike 𝕜] :
    ¬ (∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace 𝕜 L)
          (p q : L →L[𝕜] 𝕜),
        IsContraction p ∧ IsContraction q ∧
        ∀ (f g : 𝕜 →L[𝕜] 𝕜), IsContraction f → IsContraction g →
          ∃ u : 𝕜 →L[𝕜] L, IsContraction u ∧ ∀ x, p (u x) = f x ∧ q (u x) = g x) := by
  rintro ⟨L, _, _, p, q, hp, hq, h⟩
  have hid : IsContraction (ContinuousLinearMap.id 𝕜 𝕜) := fun x => le_rfl
  have hneg : IsContraction (-ContinuousLinearMap.id 𝕜 𝕜) := fun x => by simp
  obtain ⟨u, hu, hu'⟩ := h _ _ hid hid
  obtain ⟨v, hv, hv'⟩ := h _ _ hid hneg
  have n2 : ‖(1 : 𝕜) + 1‖ = 2 := by
    have e : ((1 : 𝕜) + 1) = ((2 : ℝ) : 𝕜) := by
      push_cast
      norm_num
    rw [e, RCLike.norm_ofReal]
    norm_num
  have hξ : ‖u 1‖ ≤ 1 := by simpa using hu 1
  have hη : ‖v 1‖ ≤ 1 := by simpa using hv 1
  have h1 : (2 : ℝ) ≤ ‖u 1 + v 1‖ := by
    have h3 := hp (u 1 + v 1)
    rw [map_add, (hu' 1).1, (hv' 1).1] at h3
    simpa [n2] using h3
  have h2 : (2 : ℝ) ≤ ‖u 1 - v 1‖ := by
    have h3 := hq (u 1 - v 1)
    rw [map_sub, (hu' 1).2, (hv' 1).2] at h3
    simpa [n2] using h3
  have hpar := parallelogram_law_with_norm_mul 𝕜 (u 1) (v 1)
  have h4 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h1
  have h5 := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h2
  have h6 := mul_self_le_mul_self (norm_nonneg (u 1)) hξ
  have h7 := mul_self_le_mul_self (norm_nonneg (v 1)) hη
  linarith

end OMA.Mo507618

open OMA.Mo507618 OMA.S_mo_507618 in
theorem OMA.solution : type_of% @OMA.S_mo_507618.main := by
  intro 𝕜 _
  refine ⟨?_, no_product 𝕜⟩
  intro ι _ _ _ H _ _ T hT _ _
  refine ⟨LT T, inferInstance, ips T hT, proj T, fun hc => ?_, fun i x => coord_le T x i,
    fun i j h x => (co T x).2.1 i j h, ?_⟩
  · haveI := hc
    exact complete T
  · intro X _ _ f hf hc
    refine ⟨lift T X f hf hc, ⟨fun x => norm_le_of T _ _ fun i => hf i x, fun i x => rfl⟩, ?_⟩
    rintro v ⟨_, hv⟩
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (funext fun i => hv i x)
