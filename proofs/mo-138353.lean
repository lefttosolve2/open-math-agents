import OMAStatements.S_mo_138353
import Mathlib

open OMA.S_mo_138353

lemma OMA.su_mono {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {a b : ℕ} (h : a ≤ b) :
    span_upto M a ≤ span_upto M b := by
  unfold OMA.S_mo_138353.span_upto
  apply Submodule.span_mono
  rintro P ⟨l, h1, h2, rfl⟩
  exact ⟨l, h1, h2.trans h, rfl⟩

lemma OMA.su_mul {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (i : Fin n) (N : ℕ)
    (P : Matrix (Fin D) (Fin D) ℂ) (hP : P ∈ span_upto M N) :
    M i * P ∈ span_upto M (N + 1) := by
  have hle : (span_upto M N).map (LinearMap.mulLeft ℂ (M i)) ≤ span_upto M (N + 1) := by
    unfold OMA.S_mo_138353.span_upto
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨P, ⟨l, h1, h2, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨i :: l, ?_, ?_, ?_⟩
    · simp
    · simp only [List.length_cons]; omega
    · simp [LinearMap.mulLeft_apply]
  have := hle (Submodule.mem_map_of_mem hP)
  simpa [LinearMap.mulLeft_apply] using this

lemma OMA.su_stab {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (N : ℕ)
    (h : span_upto M (N + 1) ≤ span_upto M N) :
    ∀ l : List (Fin n), 1 ≤ l.length → (l.map M).prod ∈ span_upto M N := by
  intro l
  induction l with
  | nil => intro h0; simp at h0
  | cons i t ih =>
    intro _
    rcases t with _ | ⟨j, t'⟩
    · apply h
      apply OMA.su_mono M (Nat.succ_le_succ (Nat.zero_le N))
      exact Submodule.subset_span ⟨[i], by simp, by simp, rfl⟩
    · have h1 := ih (by simp)
      have h2 := OMA.su_mul M i N _ h1
      rw [List.map_cons, List.prod_cons]
      exact h h2

theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  by_contra hcon
  have key : ∀ N, N ≤ D ^ 2 → ¬ (span_upto M (N + 1) ≤ span_upto M N) := by
    intro N hN h
    exact hcon (OMA.su_mono M hN (OMA.su_stab M N h l hl))
  have hrank : ∀ N, N ≤ D ^ 2 + 1 → N ≤ Module.finrank ℂ (span_upto M N) := by
    intro N
    induction N with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt : span_upto M k < span_upto M (k + 1) :=
        lt_of_le_not_ge (OMA.su_mono M (Nat.le_succ k)) (key k (by omega))
      have h2 := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have h1 := hrank (D ^ 2 + 1) le_rfl
  have h2 := Submodule.finrank_le (span_upto M (D ^ 2 + 1))
  have h3 : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D ^ 2 := by
    rw [Module.finrank_matrix]
    simp
    ring
  omega
