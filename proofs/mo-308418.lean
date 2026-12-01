import OMAStatements.S_mo_308418
import Mathlib

-- Counterexample: E = ℓ²(ℕ), D s the finitely supported vectors, and
-- A s v = (k ↦ (k + s) v_k), unbounded for every s (test on the unit vectors e_k).
-- With n = 1, x = e_0 and B = ℝ, the map s ↦ A s e_0 = s e_0 takes infinitely many values,
-- so it is not a simple function.

namespace OMA.Proof_mo_308418

/-- The sequence space ℓ²(ℕ). -/
abbrev L2 := lp (fun _ : ℕ => ℝ) 2

theorem fin_mem {f : ℕ → ℝ} (hf : {k | f k ≠ 0}.Finite) : Memℓp f 2 :=
  (memℓp_zero hf).of_exponent_ge (by norm_num)

/-- Finitely supported vectors. -/
def D : Submodule ℝ L2 where
  carrier := {v | {k | (v : ℕ → ℝ) k ≠ 0}.Finite}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    refine (ha.union hb).subset ?_
    intro k hk
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    simp [h.1, h.2] at hk
  smul_mem' := by
    intro c v hv
    refine hv.subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hk ⊢
    exact (mul_ne_zero_iff.1 hk).2

/-- The diagonal operator with entries k + s. -/
noncomputable def A (s : ℝ) : D →ₗ[ℝ] L2 where
  toFun v := ⟨fun k => ((k : ℝ) + s) * (v : L2) k, fin_mem (v.2.subset (by
    intro k hk
    exact (mul_ne_zero_iff.1 hk).2))⟩
  map_add' := by
    intro a b
    ext k
    simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
    change ((k : ℝ) + s) * ((a : L2) k + (b : L2) k) = ((k : ℝ) + s) * (a : L2) k + ((k : ℝ) + s) * (b : L2) k
    ring
  map_smul' := by
    intro c a
    ext k
    simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change ((k : ℝ) + s) * (c * (a : L2) k) = c * (((k : ℝ) + s) * (a : L2) k)
    ring

theorem A_apply (s : ℝ) (v : D) (k : ℕ) : (A s v : L2) k = ((k : ℝ) + s) * (v : L2) k := rfl

/-- The unit vector e_k. -/
noncomputable def sg (k : ℕ) : L2 := lp.single (E := fun _ : ℕ => ℝ) 2 k 1

theorem sg_self (k : ℕ) : (sg k : ℕ → ℝ) k = 1 := lp.single_apply_self _ _ _

theorem sg_ne (k j : ℕ) (h : j ≠ k) : (sg k : ℕ → ℝ) j = 0 := lp.single_apply_ne _ _ _ h

/-- The unit vector e_k lies in D. -/
noncomputable def e (k : ℕ) : D :=
  ⟨sg k, (Set.finite_singleton k).subset (by
    intro j hj
    by_contra h
    exact hj (sg_ne k j h))⟩

theorem unbounded (s : ℝ) : ¬ ∃ C : ℝ, ∀ v : D, ‖A s v‖ ≤ C * ‖(v : L2)‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (C + |s|)
  have h1 := hC (e k)
  have hn : ‖((e k : D) : L2)‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ => ℝ) 2 k 1‖ = 1
    rw [lp.norm_single (by norm_num)]; simp
  have h2 : |(k : ℝ) + s| ≤ ‖A s (e k)‖ := by
    have := lp.norm_apply_le_norm (by norm_num) (A s (e k)) k
    rw [A_apply] at this
    change ‖((k : ℝ) + s) * (sg k : ℕ → ℝ) k‖ ≤ _ at this
    rw [sg_self] at this
    simpa using this
  rw [hn, mul_one] at h1
  have h3 : (k : ℝ) - |s| ≤ |(k : ℝ) + s| := by
    have := abs_sub_abs_le_abs_sub (k : ℝ) (-s)
    rw [abs_neg, sub_neg_eq_add, abs_of_nonneg (Nat.cast_nonneg k)] at this
    exact this
  linarith

end OMA.Proof_mo_308418

open OMA.Proof_mo_308418 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308418.main) := by
  intro h
  obtain ⟨g, hg⟩ := h ℝ L2 (fun _ => D) A unbounded 1 (fun _ => (e 0 : L2)) (fun _ => Set.univ)
    (fun _ _ => (e 0).2) (fun _ => MeasurableSet.univ)
  have hval : ∀ s : ℝ, (g s : L2) 0 = s := by
    intro s
    rw [hg s]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Set.indicator_univ]
    change (((0 : ℕ) : ℝ) + s) * (sg 0 : ℕ → ℝ) 0 = s
    rw [sg_self]; simp
  have hfin : (Set.range fun s : ℝ => (g s : L2) 0).Finite := by
    have := (g.finite_range).image (fun w : L2 => w 0)
    refine this.subset ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨g s, ⟨s, rfl⟩, rfl⟩
  have : (Set.range fun s : ℝ => (g s : L2) 0) = Set.univ := by
    ext t; simp only [Set.mem_range, Set.mem_univ, iff_true]; exact ⟨t, hval t⟩
  rw [this] at hfin
  exact Set.infinite_univ hfin
