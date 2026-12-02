import OMAStatements.S_mo_396525
import Mathlib


open Matrix

def OMA.W (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {X | (∀ i, ∑ j, X i j = 0) ∧ ∀ j, ∑ i, X i j = 0}
  add_mem' := by
    intro a b ha hb
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [Matrix.add_apply, Finset.sum_add_distrib, ha.1 i, hb.1 i]
    · simp [Matrix.add_apply, Finset.sum_add_distrib, ha.2 j, hb.2 j]
  zero_mem' := by
    refine ⟨fun i => ?_, fun j => ?_⟩ <;> simp
  smul_mem' := by
    intro c a ha
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [Matrix.smul_apply, ← Finset.mul_sum, ha.1 i]
    · simp [Matrix.smul_apply, ← Finset.mul_sum, ha.2 j]

theorem OMA.finrank_W (m : ℕ) : Module.finrank ℝ (OMA.W (m+1)) ≤ m ^ 2 := by
  let f : OMA.W (m+1) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    { toFun := fun X => fun i j => (X : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) i.castSucc j.castSucc
      map_add' := by intro a b; rfl
      map_smul' := by intro c a; rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨X, hr, hc⟩ hX
    have h0 : ∀ i j : Fin m, X i.castSucc j.castSucc = 0 := fun i j => congrFun (congrFun hX i) j
    have hlastcol : ∀ i : Fin m, X i.castSucc (Fin.last m) = 0 := by
      intro i
      have := hr i.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [h0] using this
    have hlastrow : ∀ j : Fin m, X (Fin.last m) j.castSucc = 0 := by
      intro j
      have := hc j.castSucc
      rw [Fin.sum_univ_castSucc] at this
      simpa [h0] using this
    have hll : X (Fin.last m) (Fin.last m) = 0 := by
      have := hr (Fin.last m)
      rw [Fin.sum_univ_castSucc] at this
      simpa [hlastrow] using this
    apply Subtype.ext
    ext i j
    show X i j = 0
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact hll
      | cast j => exact hlastrow j
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact hlastcol i
      | cast j => exact h0 i j
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_matrix, sq] using this

theorem OMA.vs_le (n : ℕ) (s : Set (Matrix (Fin n) (Fin n) ℝ))
    (hs : s ⊆ doublyStochastic ℝ (Fin n)) : vectorSpan ℝ s ≤ OMA.W n := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro x ⟨a, ha, b, hb, rfl⟩
  have ha' := mem_doublyStochastic_iff_sum.1 (hs ha)
  have hb' := mem_doublyStochastic_iff_sum.1 (hs hb)
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib, ha'.2.1 i, hb'.2.1 i]
  · simp [vsub_eq_sub, Matrix.sub_apply, Finset.sum_sub_distrib, ha'.2.2 j, hb'.2.2 j]

theorem OMA.solution : type_of% @OMA.S_mo_396525.main := by
  intro n M h0 hr hc
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, fun _ => 1, fun _ => 1, by norm_num, fun _ => by norm_num, by simp, ?_⟩
    ext i; exact i.elim0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hM : M ∈ doublyStochastic ℝ (Fin (m+1)) := mem_doublyStochastic_iff_sum.2 ⟨h0, hr, hc⟩
  have hM' : M ∈ convexHull ℝ {x | ∃ σ : Equiv.Perm (Fin (m+1)), σ.permMatrix ℝ = x} := by
    rw [← doublyStochastic_eq_convexHull_permMatrix]; exact hM
  obtain ⟨ι, _, z, w, hz, hai, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hM'
  have hcard : Fintype.card ι ≤ m ^ 2 + 1 := by
    have h1 := hai.card_le_finrank_succ
    have h2 : vectorSpan ℝ (Set.range z) ≤ OMA.W (m+1) := by
      apply OMA.vs_le
      intro x hx
      obtain ⟨σ, rfl⟩ := hz hx
      exact permMatrix_mem_doublyStochastic
    have h3 := Submodule.finrank_mono h2
    have h4 := OMA.finrank_W m
    omega
  have hzσ : ∀ i, ∃ σ : Equiv.Perm (Fin (m+1)), σ.permMatrix ℝ = z i := fun i => hz ⟨i, rfl⟩
  choose σ hσ using hzσ
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => w (e.symm i), fun i => σ (e.symm i), ?_, fun i => (hw _).le, ?_, ?_⟩
  · push_cast
    have : ((Fintype.card ι : ℕ) : ℤ) ≤ ((m ^ 2 + 1 : ℕ) : ℤ) := by exact_mod_cast hcard
    push_cast at this
    linarith
  · rw [← hsum]; exact Equiv.sum_comp e.symm w
  · rw [← hx]
    simp_rw [hσ]
    exact Equiv.sum_comp e.symm (fun i => w i • z i)
