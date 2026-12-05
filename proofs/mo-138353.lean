import OMAStatements.S_mo_138353
import Mathlib

/-!
# Proof for MathOverflow 138353

For `n` complex `D × D` matrices `M`, let `span_upto M N` be the complex span of all nonempty
products of at most `N` generators. Since `span_upto M N` is an increasing chain of subspaces of
the `D ^ 2`-dimensional space `Matrix (Fin D) (Fin D) ℂ` starting at `span_upto M 0 = ⊥`, there
exists `N ≤ D ^ 2` with `span_upto M N = span_upto M (N + 1)`. This stabilizes all longer products
inside `span_upto M N ≤ span_upto M (D ^ 2)`.
-/

/-- Proof of `OMA.S_mo_138353.main`: products of length at least `1` and at most `D ^ 2` span
all nonempty products of the generators `M`. -/
theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  let W : ℕ → Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) := OMA.S_mo_138353.span_upto M
  have hmono : ∀ {a b : ℕ}, a ≤ b → W a ≤ W b := by
    intro a b hab
    refine Submodule.span_mono ?_
    rintro P ⟨t, ht1, htb, rfl⟩
    exact ⟨t, ht1, htb.trans hab, rfl⟩
  have hW0 : W 0 = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro P ⟨t, ht1, ht0, _⟩
    omega
  let e : Matrix (Fin D) (Fin D) ℂ ≃ₗ[ℂ] (Fin D → Fin D → ℂ) :=
    { toFun := fun A i j => A i j
      invFun := Matrix.of
      left_inv := fun A => by ext i j; rfl
      right_inv := fun A => by ext i j; rfl
      map_add' := fun A B => by ext i j; rfl
      map_smul' := fun c A => by ext i j; rfl }
  have hfin_amb : Module.Finite ℂ (Matrix (Fin D) (Fin D) ℂ) := e.symm.finiteDimensional
  have hrank_amb : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D ^ 2 := by
    rw [e.finrank_eq]
    simp [Module.finrank_pi_fintype, sq]
  have hrank_le : ∀ k, Module.finrank ℂ (W k) ≤ D ^ 2 := by
    intro k
    simpa [hrank_amb] using Submodule.finrank_le (W k)
  have hrank_mono : ∀ k, Module.finrank ℂ (W k) ≤ Module.finrank ℂ (W (k + 1)) :=
    fun k => Submodule.finrank_mono (hmono (Nat.le_succ k))
  have hstab : ∃ N ≤ D ^ 2, Module.finrank ℂ (W N) = Module.finrank ℂ (W (N + 1)) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ N ≤ D ^ 2, Module.finrank ℂ (W N) < Module.finrank ℂ (W (N + 1)) :=
      fun N hN => lt_of_le_of_ne (hrank_mono N) (hno N hN)
    have hgrow : ∀ k ≤ D ^ 2 + 1, k ≤ Module.finrank ℂ (W k) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk' : k ≤ D ^ 2 := by omega
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (hlt k hk'))
    have hcontra := hgrow (D ^ 2 + 1) le_rfl
    have hle := hrank_le (D ^ 2 + 1)
    omega
  obtain ⟨N, hN, hrank_eq⟩ := hstab
  have hWeq : W N = W (N + 1) :=
    Submodule.eq_of_le_of_finrank_eq (hmono (Nat.le_succ N)) hrank_eq
  suffices hmem : ∀ t : List (Fin n), 1 ≤ t.length → (t.map M).prod ∈ W N from
    hmono hN (hmem l hl)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hW1 : W 1 = ⊥ := hWeq.symm.trans hW0
    have hM0 : ∀ i : Fin n, M i = 0 := by
      intro i
      have hi : M i ∈ W 1 := by
        refine Submodule.subset_span ⟨[i], by simp, by simp, by simp⟩
      rwa [hW1, Submodule.mem_bot] at hi
    intro t ht
    cases t with
    | nil => simp at ht
    | cons i ts =>
      simp only [List.map_cons, List.prod_cons, hM0 i, zero_mul]
      exact (W 0).zero_mem
  · have hleft : ∀ (i : Fin n) {P : Matrix (Fin D) (Fin D) ℂ}, P ∈ W N → M i * P ∈ W N := by
      intro i P hP
      refine Submodule.span_induction (p := fun Q _ => M i * Q ∈ W N) ?_ ?_ ?_ ?_ hP
      · rintro Q ⟨u, hu1, huN, rfl⟩
        rw [hWeq]
        refine Submodule.subset_span ⟨i :: u, by simp, by simp; omega, by simp⟩
      · rw [mul_zero]
        exact (W N).zero_mem
      · intro A B _ _ hA hB
        rw [mul_add]
        exact (W N).add_mem hA hB
      · intro c A _ hA
        rw [mul_smul_comm]
        exact (W N).smul_mem c hA
    have hind : ∀ m : ℕ, ∀ t : List (Fin n), t.length = m → 1 ≤ t.length →
        (t.map M).prod ∈ W N := by
      intro m
      induction m with
      | zero =>
        intro t hlen ht
        omega
      | succ m ih =>
        intro t hlen ht
        by_cases hle : t.length ≤ N
        · exact Submodule.subset_span ⟨t, ht, hle, rfl⟩
        · cases t with
          | nil => simp at ht
          | cons i ts =>
            have hts_len : ts.length = m := by simpa using hlen
            have hts1 : 1 ≤ ts.length := by omega
            have hmem_ts : (ts.map M).prod ∈ W N := ih ts hts_len hts1
            simpa using hleft i hmem_ts
    intro t ht
    exact hind t.length t rfl ht
