import OMAStatements.S_mo_406152

-- Problem: Naive Schur-Weyl duality for the 0-Hecke algebra
-- Upstream: formal-conjectures statements/mo-406152.lean:0 (declaration OMA.S_mo_406152.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`weight (i, u, w) A` is the `(u, w)` entry of `A * gen i - gen i * A`, so `A` commutes with all
generators iff every weight vanishes. Each `weight t` is linear, and one `step` is a Gaussian
elimination: if some `p ∈ s` has `weight t p = c ≠ 0`, the family `c • b - weight t b • p` spans
`span s ∩ ker (weight t)`; otherwise `span s` already lies in the kernel. Folding over a list
containing every test, starting from the matrix units (which span everything), therefore spans
exactly the commutant.
-/

namespace OMA.MO406152

open OMA.S_mo_406152

variable {d N : ℕ}

noncomputable def wl (t : Test d N) : Mat d N →ₗ[ℂ] ℂ where
  toFun := weight t
  map_add' A B := by
    show weight t (A + B) = weight t A + weight t B
    have hs : (∑ v : Word d N, if t.2.1 = anti t.1 v then (A + B) v t.2.2 else 0) =
        (∑ v : Word d N, if t.2.1 = anti t.1 v then A v t.2.2 else 0) +
          (∑ v : Word d N, if t.2.1 = anti t.1 v then B v t.2.2 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
    unfold weight
    rw [hs, Matrix.add_apply]
    ring
  map_smul' r A := by
    show weight t (r • A) = r • weight t A
    have hs : (∑ v : Word d N, if t.2.1 = anti t.1 v then (r • A) v t.2.2 else 0) =
        r * (∑ v : Word d N, if t.2.1 = anti t.1 v then A v t.2.2 else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)
    unfold weight
    rw [hs, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem wl_apply (t : Test d N) (A : Mat d N) : wl t A = weight t A := rfl

theorem weight_eq (i : Fin (N - 1)) (u w : Word d N) (A : Mat d N) :
    weight (i, u, w) A = (A * gen i - gen i * A : Mat d N) u w := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [weight, gen, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem comm_iff (A : Mat d N) :
    (∀ i, A * gen i = gen i * A) ↔ ∀ t : Test d N, weight t A = 0 := by
  constructor
  · rintro h ⟨i, u, w⟩
    rw [weight_eq, h i, sub_self, Matrix.zero_apply]
  · intro h i
    rw [← sub_eq_zero]
    ext u w
    rw [Matrix.zero_apply, ← weight_eq]
    exact h (i, u, w)

theorem step_span (s : Finset (Mat d N)) (t : Test d N) (A : Mat d N) :
    A ∈ Submodule.span ℂ (↑(step s t) : Set (Mat d N)) ↔
      A ∈ Submodule.span ℂ (↑s : Set (Mat d N)) ∧ weight t A = 0 := by
  classical
  unfold step
  split_ifs with h
  · obtain ⟨hp, hc⟩ := h.choose_spec
    set p := h.choose with hpdef
    set c := weight t p with hcdef
    let φ : Mat d N →ₗ[ℂ] Mat d N := c • LinearMap.id - (wl t).smulRight p
    have hφ : ∀ B, φ B = c • B - weight t B • p := fun B => rfl
    have himg : (↑(s.image fun b => c • b - weight t b • p) : Set (Mat d N)) = φ '' ↑s := by
      rw [Finset.coe_image]
      rfl
    rw [himg, Submodule.span_image]
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hφ]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hB)
          (Submodule.smul_mem _ _ (Submodule.subset_span hp))
      · rw [hφ, ← wl_apply, map_sub, map_smul, map_smul, wl_apply, wl_apply, smul_eq_mul,
          smul_eq_mul, ← hcdef]
        ring
    · rintro ⟨hA, hw⟩
      have hφA : φ A = c • A := by rw [hφ, hw, zero_smul, sub_zero]
      have hmem : c • A ∈ (Submodule.span ℂ (↑s : Set (Mat d N))).map φ := ⟨A, hA, hφA⟩
      have := Submodule.smul_mem _ c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  · push Not at h
    constructor
    · intro hA
      refine ⟨hA, ?_⟩
      have hle : Submodule.span ℂ (↑s : Set (Mat d N)) ≤ LinearMap.ker (wl t) :=
        Submodule.span_le.mpr (fun b hb => by
          rw [SetLike.mem_coe, LinearMap.mem_ker, wl_apply]
          exact h b hb)
      have := hle hA
      rwa [LinearMap.mem_ker, wl_apply] at this
    · exact fun h' => h'.1

theorem fold_span (ts : List (Test d N)) : ∀ (s : Finset (Mat d N)) (A : Mat d N),
    A ∈ Submodule.span ℂ (↑(ts.foldl step s) : Set (Mat d N)) ↔
      A ∈ Submodule.span ℂ (↑s : Set (Mat d N)) ∧ ∀ t ∈ ts, weight t A = 0 := by
  induction ts with
  | nil => intro s A; simp
  | cons t ts ih =>
    intro s A
    rw [List.foldl_cons, ih, step_span]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem units_span : Submodule.span ℂ (↑(units d N) : Set (Mat d N)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro A _
  rw [Matrix.matrix_eq_sum_single A]
  refine Submodule.sum_mem _ (fun i _ => Submodule.sum_mem _ (fun j _ => ?_))
  have e : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  rw [Finset.mem_coe]
  unfold units
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

end OMA.MO406152

open OMA.S_mo_406152 OMA.MO406152 in
theorem OMA.solution : type_of% @OMA.S_mo_406152.main := by
  intro d N _ _ ts hall A
  rw [comm_iff, fold_span, units_span]
  simp only [Submodule.mem_top, true_and]
  exact ⟨fun h t _ => h t, fun h t => h t (hall t)⟩
