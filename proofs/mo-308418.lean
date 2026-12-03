import OMAStatements.S_mo_308418
open MeasureTheory Set
open scoped ENNReal
namespace SimpleCounter
abbrev E := lp (fun _ : ℕ => ℝ) 2

def D : Submodule ℝ E where
  carrier := {v | Set.Finite {n : ℕ | v n ≠ 0}}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    apply (hv.union hw).subset
    intro n hn
    by_contra h
    simp only [mem_union, mem_setOf_eq, not_or, not_not] at h
    apply hn
    change v n + w n = 0
    simp [h.1,h.2]
  smul_mem' := by
    intro c v hv
    apply hv.subset
    intro n hn hz
    apply hn
    change c * v n = 0
    simp [hz]

noncomputable def e (n : ℕ) : D :=
  ⟨lp.single 2 n (1:ℝ), by
    apply (Set.finite_singleton n).subset
    intro j hj
    by_contra h
    exact hj (lp.single_apply_ne 2 n 1 h)⟩

noncomputable def A (s : ℝ) : D →ₗ[ℝ] E where
  toFun v := ⟨fun n => (if n=0 then s else (n:ℝ))*v.val n,
    (memℓp_zero (v.property.subset (fun n hn hz => hn (by simp [hz])))).of_exponent_ge (by simp)⟩
  map_add' v w := by
    apply lp.ext
    funext n
    change (if n=0 then s else (n:ℝ))*(v.val n+w.val n) =
      (if n=0 then s else (n:ℝ))*v.val n+(if n=0 then s else (n:ℝ))*w.val n
    ring
  map_smul' c v := by
    apply lp.ext
    funext n
    change (if n=0 then s else (n:ℝ))*(c*v.val n) =
      c*((if n=0 then s else (n:ℝ))*v.val n)
    ring

lemma A_eval (s : ℝ) (v : D) (n : ℕ) :
    A s v n = (if n=0 then s else (n:ℝ))*v.val n := rfl
lemma e_eval (n j : ℕ) : (e n).val j = if j=n then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]
lemma e_norm (n : ℕ) : ‖(e n).val‖ = 1 := by
  change ‖(lp.single 2 n (1:ℝ) : E)‖ = 1
  rw [lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
  norm_num

lemma A_unbounded (s : ℝ) : ¬ ∃ C : ℝ, ∀ v : D, ‖A s v‖ ≤ C*‖v.val‖ := by
  rintro ⟨C,hC⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max C 0)
  have hn0 : n ≠ 0 := by exact_mod_cast (lt_of_le_of_lt (le_max_right C 0) hn).ne'
  have h1 := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (A s (e n)) n
  have h2 := hC (e n)
  rw [A_eval,e_eval,if_pos rfl,if_neg hn0,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)] at h1
  rw [e_norm, mul_one] at h2
  linarith [le_max_left C 0]

lemma contradiction
    (h : ∃ z : SimpleFunc ℝ E, ∀ s : ℝ, z s = A s (e 0)) : False := by
  obtain ⟨z,hz⟩ := h
  have hi : Function.Injective (fun s : ℝ => z s) := by
    intro s t hst
    have hh := congrArg (fun v : E => v 0) hst
    change (z s) 0 = (z t) 0 at hh
    rw [hz s,hz t,A_eval,A_eval,e_eval] at hh
    simpa using hh
  exact (Set.infinite_range_of_injective hi).not_finite z.finite_range

end SimpleCounter

open SimpleCounter

theorem whole : ¬ (∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
        [CompleteSpace E] (D : ℝ → Submodule 𝕜 E)
        (A : (s : ℝ) → D s →ₗ[𝕜] E),
        (∀ s : ℝ, ¬ ∃ C : ℝ, ∀ v : D s, ‖A s v‖ ≤ C * ‖(v : E)‖) →
        ∀ (n : ℕ) (x : Fin n → E) (B : Fin n → Set ℝ)
          (hx : ∀ (i : Fin n) (s : ℝ), x i ∈ D s),
          (∀ i, MeasurableSet (B i)) →
          ∃ h : MeasureTheory.SimpleFunc ℝ E, ∀ s : ℝ,
            h s = ∑ i : Fin n, (B i).indicator (fun t => A t ⟨x i, hx i t⟩) s) := by
  intro h
  obtain ⟨z,hz⟩ := h ℝ E (fun _ => D) A A_unbounded 1 (fun _ => (e 0).val)
    (fun _ => Set.univ) (fun _ _ => (e 0).property) (fun _ => MeasurableSet.univ)
  apply contradiction
  refine ⟨z,fun s => ?_⟩
  simpa only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Set.indicator_univ] using hz s

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308418.main) := whole
