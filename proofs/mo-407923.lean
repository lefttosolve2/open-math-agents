import OMAStatements.S_mo_407923

namespace OMA.X_mo_407923

open scoped InnerProductSpace
open Set Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def approx (f : E) (S : Finset E) : E :=
  (Submodule.span ℝ (S : Set E)).starProjection f

theorem approx_mem (f : E) (S : Finset E) :
    approx f S ∈ Submodule.span ℝ (S : Set E) :=
  starProjection_apply_mem _ _

theorem approx_orthogonal (f : E) (S : Finset E) {v : E}
    (hv : v ∈ Submodule.span ℝ (S : Set E)) : inner ℝ (f - approx f S) v = 0 :=
  starProjection_inner_eq_zero _ _ hv

theorem approx_minimal (f : E) (S : Finset E) {v : E}
    (hv : v ∈ Submodule.span ℝ (S : Set E)) : ‖f - approx f S‖ ≤ ‖f - v‖ := by
  rw [approx, starProjection_minimal]
  have hb : BddBelow (Set.range (fun x : Submodule.span ℝ (S : Set E) => ‖f - (x : E)‖)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    positivity
  exact ciInf_le hb ⟨v, hv⟩

/-- A large residual correlation gives a trial approximation with a smaller squared error. -/
theorem decrease [DecidableEq E] (f : E) (S : Finset E) (a : E) (ε : ℝ)
    (ha : ‖a‖ ≤ 1) (hε : 0 < ε) (hlarge : ε < |inner ℝ (f - approx f S) a|) :
    ‖f - approx f (insert a S)‖ ^ 2 < ‖f - approx f S‖ ^ 2 - ε ^ 2 := by
  let g := approx f S
  let r := f - g
  let c := inner ℝ r a
  have hg : g ∈ Submodule.span ℝ ((insert a S : Finset E) : Set E) :=
    Submodule.span_mono (by simp) (approx_mem f S)
  have hac : a ∈ Submodule.span ℝ ((insert a S : Finset E) : Set E) :=
    Submodule.subset_span (by simp)
  have hmem : g + c • a ∈ Submodule.span ℝ ((insert a S : Finset E) : Set E) :=
    Submodule.add_mem _ hg (Submodule.smul_mem _ _ hac)
  have hn := approx_minimal f (insert a S) hmem
  have hc : ε ^ 2 < c ^ 2 := by
    rw [sq_lt_sq, abs_of_pos hε]
    exact hlarge
  have hsa : ‖a‖ ^ 2 ≤ 1 := by
    simpa using (pow_le_pow_left₀ (norm_nonneg a) ha 2)
  calc
    ‖f - approx f (insert a S)‖ ^ 2 ≤ ‖f - (g + c • a)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = ‖r - c • a‖ ^ 2 := by rw [sub_sub]
    _ < ‖r‖ ^ 2 - ε ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      change ‖r‖ ^ 2 - 2 * (c * c) + c ^ 2 * ‖a‖ ^ 2 < _
      have h := mul_le_mul_of_nonneg_left hsa (sq_nonneg c)
      nlinarith

theorem finite_structure (A : Set E) (f : E) (ε : ℝ)
    (hA : ∀ a ∈ A, ‖a‖ ≤ 1) (hε : 0 < ε) :
    ∃ S : Finset E, (S : Set E) ⊆ A ∧ S.card ≤ ⌈(‖f‖ / ε)^2⌉₊ ∧
      ∀ a ∈ A, |inner ℝ (f - approx f S) a| ≤ ε := by
  classical
  let N : ℕ := ⌈(‖f‖ / ε)^2⌉₊
  by_contra! bad
  have hsteps (k : ℕ) (hk : k ≤ N + 1) :
      ∃ S : Finset E, (S : Set E) ⊆ A ∧ S.card ≤ k ∧
        ‖f - approx f S‖ ^ 2 ≤ ‖f‖ ^ 2 - (k : ℝ) * ε ^ 2 := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp, by simp [approx]⟩
    | succ k ih =>
      obtain ⟨S, hS, hcard, hnorm⟩ := ih (by omega)
      have hcard' : S.card ≤ N := by omega
      obtain ⟨a, ha, hlarge⟩ := bad S hS hcard'
      have hdecrease := decrease f S a ε (hA a ha) hε hlarge
      refine ⟨insert a S, ?_, (Finset.card_insert_le a S).trans (Nat.succ_le_succ hcard), ?_⟩
      · simpa using Set.insert_subset ha hS
      · push_cast
        linarith
  obtain ⟨S, _, _, hnorm⟩ := hsteps (N + 1) le_rfl
  have hceil : (‖f‖ / ε) ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  rw [div_pow] at hceil
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hbudget := (div_le_iff₀ hε2).mp hceil
  push_cast at hnorm
  nlinarith [sq_nonneg ‖f - approx f S‖]

theorem results (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Set E) (f : E) (ε : ℝ) (hA : ∀ a ∈ A, ‖a‖ ≤ 1) (hε : 0 < ε) :
    ∃ (S : Finset E) (g : E),
      (↑S : Set E) ⊆ A ∧ S.card ≤ ⌈(‖f‖ / ε)^2⌉₊ ∧
      g ∈ Submodule.span ℝ (S : Set E) ∧
      (∀ v ∈ Submodule.span ℝ (S : Set E), inner ℝ (f - g) v = 0) ∧
      (∀ a ∈ A, |inner ℝ (f - g) a| ≤ ε) ∧
      ‖f‖^2 = ‖g‖^2 + ‖f - g‖^2 := by
  obtain ⟨S, hS, hcard, hres⟩ := finite_structure A f ε hA hε
  let g := approx f S
  have hg := approx_mem f S
  refine ⟨S, g, hS, hcard, hg, fun _ hv => approx_orthogonal f S hv, hres, ?_⟩
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (approx_orthogonal f S hg)
  rw [sub_add_cancel, add_comm] at h
  simpa [g, pow_two] using h

end OMA.X_mo_407923

theorem OMA.solution : type_of% @OMA.S_mo_407923.main := by
  exact OMA.X_mo_407923.results
