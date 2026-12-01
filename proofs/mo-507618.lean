import OMAStatements.S_mo_507618
import Mathlib

open Filter Topology OMA.S_mo_507618

theorem OMA.solution : type_of% @OMA.S_mo_507618.main := by
  classical
  intro K _
  constructor
  · intro I _ _ _ H _ _ T hc _ _
    let A : Type := lp H ⊤
    let e := lp.evalCLM K H ⊤
    let S : Submodule K A := {
      carrier := {x | ∀ i j (h : i ≤ j), T i j h (e j x) = e i x}
      zero_mem' := by simp
      add_mem' := by intro x y hx hy i j h; simp only [map_add, hx i j h, hy i j h]
      smul_mem' := by intro c x hx i j h; simp only [map_smul, hx i j h] }
    have ht (x : S) : Tendsto (fun i => ‖e i x.val‖) atTop (𝓝 ‖x‖) := by
      have hm : Monotone (fun i => ‖e i x.val‖) := by
        intro i j h
        change ‖e i x.val‖ ≤ ‖e j x.val‖
        rw [← x.property i j h]
        exact hc i j h _
      change Tendsto _ _ (𝓝 ‖(x.val : lp H ⊤)‖)
      rw [lp.norm_eq_ciSup]
      exact tendsto_atTop_ciSup hm (memℓp_infty_iff.mp x.val.property)
    letI : InnerProductSpace K S := InnerProductSpace.ofNorm K (by
      intro x y
      apply tendsto_nhds_unique (((ht (x+y)).mul (ht (x+y))).add ((ht (x-y)).mul (ht (x-y))))
      have h := (tendsto_const_nhds (x := (2:ℝ)) (f := atTop (α := I))).mul (((ht x).mul (ht x)).add ((ht y).mul (ht y)))
      apply h.congr
      intro i
      exact (parallelogram_law_with_norm_mul K (e i x.val) (e i y.val)).symm)
    refine ⟨S, inferInstance, inferInstance, fun i => (e i).comp S.subtypeL, ?_, ?_, ?_, ?_⟩
    · intro h
      have hs : IsClosed (S : Set A) := by
        change IsClosed {x : A | ∀ i j (h : i ≤ j), T i j h (e j x) = e i x}
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => isClosed_eq ((T i j h).continuous.comp (e j).continuous) (e i).continuous
      exact hs.completeSpace_coe
    · intro i x; exact lp.norm_apply_le_norm (by simp) x.val i
    · intro i j h x; exact x.property i j h
    · intro X _ _ f hf hcomp
      let u : X →ₗ[K] S := {
        toFun := fun x => ⟨⟨fun i => f i x, memℓp_infty_iff.mpr ⟨‖x‖, by rintro _ ⟨i,rfl⟩; exact hf i x⟩⟩, fun i j h => hcomp i j h x⟩
        map_add' := by intro x y; apply Subtype.ext; apply Subtype.ext; funext i; exact map_add (f i) x y
        map_smul' := by intro c x; apply Subtype.ext; apply Subtype.ext; funext i; exact map_smul (f i) c x }
      have hu (x : X) : ‖u x‖ ≤ ‖x‖ := lp.norm_le_of_forall_le (f := (u x).val) (norm_nonneg x) (fun i => hf i x)
      refine ⟨u.mkContinuous 1 (by simpa using hu), ⟨hu, fun _ _ => rfl⟩, ?_⟩
      intro v hv; apply ContinuousLinearMap.ext; intro x; apply Subtype.ext; apply Subtype.ext; funext i; exact hv.2 i x
  · rintro ⟨L, _, _, p, q, hp, hq, h⟩
    let d := ContinuousLinearMap.id K K
    obtain ⟨u, hu, h1⟩ := h d d (fun _ => le_rfl) (fun _ => le_rfl)
    obtain ⟨v, hv, h2⟩ := h d (-d) (fun _ => le_rfl) (by intro x; simp [d])
    let a := u 1
    let b := v 1
    have ha : ‖a‖ ≤ 1 := by simpa [a] using hu 1
    have hb : ‖b‖ ≤ 1 := by simpa [b] using hv 1
    have hplus : (2:ℝ) ≤ ‖a+b‖ := by
      have hh := hp (a+b)
      rw [map_add, show p a = 1 from (h1 1).1, show p b = 1 from (h2 1).1] at hh
      norm_num at hh; exact hh
    have hminus : (2:ℝ) ≤ ‖a-b‖ := by
      have hh := hq (a-b)
      rw [map_sub, show q a = 1 from (h1 1).2, show q b = -1 from (h2 1).2] at hh
      norm_num at hh; exact hh
    nlinarith [parallelogram_law_with_norm_mul K a b, sq_nonneg (‖a+b‖-2), sq_nonneg (‖a-b‖-2), mul_le_mul ha ha (norm_nonneg a) zero_le_one, mul_le_mul hb hb (norm_nonneg b) zero_le_one]
