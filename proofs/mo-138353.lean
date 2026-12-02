import OMAStatements.S_mo_138353
import Mathlib

/-!
Products of at most `D ^ 2` generators span every product of the generators.

Write `V N = span_upto M N`. The chain `V 0 ≤ V 1 ≤ ...` is increasing (`mono`), and left
multiplication by a generator maps `V N` into `V (N + 1)` (`mul_mem`). Hence if `V N = V (N + 1)`
then `V (N + 1) = V (N + 2)` (`stable_succ`), so the chain is constant from `N` on (`stable_all`).
If no `N ≤ D ^ 2` had `V N = V (N + 1)`, the dimensions would increase strictly `D ^ 2 + 1` times,
which is impossible inside a space of dimension `D ^ 2` (`exists_stable`).
-/

namespace MO138353

open OMA.S_mo_138353

theorem mono {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {N N' : ℕ} (h : N ≤ N') :
    span_upto M N ≤ span_upto M N' := by
  unfold span_upto
  apply Submodule.span_mono
  rintro P ⟨l, h1, h2, rfl⟩
  exact ⟨l, h1, le_trans h2 h, rfl⟩

theorem prod_mem {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (l : List (Fin n))
    (h1 : 1 ≤ l.length) {N : ℕ} (h2 : l.length ≤ N) : (l.map M).prod ∈ span_upto M N :=
  Submodule.subset_span ⟨l, h1, h2, rfl⟩

theorem mul_mem {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (N : ℕ) (i : Fin n)
    {x : Matrix (Fin D) (Fin D) ℂ} (hx : x ∈ span_upto M N) :
    M i * x ∈ span_upto M (N + 1) := by
  unfold span_upto at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, h1, h2, rfl⟩ := hx
    have h3 := prod_mem M (i :: l) (by simp) (N := N + 1) (by simpa using h2)
    simpa using h3
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem stable_succ {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (h : span_upto M N = span_upto M (N + 1)) :
    span_upto M (N + 1) = span_upto M (N + 2) := by
  refine le_antisymm (mono M (by omega)) (Submodule.span_le.mpr ?_)
  rintro P ⟨l, h1, h2, rfl⟩
  by_cases hl : l.length ≤ N + 1
  · exact prod_mem M l h1 hl
  · cases l with
    | nil => simp at h1
    | cons i l' =>
      have hlen : l'.length = N + 1 := by
        simp only [List.length_cons] at h2 hl
        omega
      have h3 : (l'.map M).prod ∈ span_upto M N := by
        rw [h]
        exact prod_mem M l' (by omega) (by omega)
      have h4 := mul_mem M N i h3
      simpa using h4

theorem stable_all {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {N : ℕ}
    (h : span_upto M N = span_upto M (N + 1)) (m : ℕ) :
    span_upto M (N + m) = span_upto M N := by
  have key : ∀ m, span_upto M (N + m) = span_upto M (N + m + 1) := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih => exact stable_succ M ih
  induction m with
  | zero => rfl
  | succ m ih => rw [← ih]; exact (key m).symm

theorem exists_stable {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) :
    ∃ N, N ≤ D ^ 2 ∧ span_upto M N = span_upto M (N + 1) := by
  by_contra hcon
  have hlt : ∀ N, N ≤ D ^ 2 → span_upto M N < span_upto M (N + 1) := fun N hN =>
    lt_of_le_of_ne (mono M (Nat.le_succ N)) (fun heq => hcon ⟨N, hN, heq⟩)
  have hrank : ∀ N, N ≤ D ^ 2 + 1 → N ≤ Module.finrank ℂ (span_upto M N) := by
    intro N
    induction N with
    | zero => intro _; exact Nat.zero_le _
    | succ N ih =>
      intro hN
      have h1 := ih (by omega)
      have h2 := Submodule.finrank_lt_finrank_of_lt (hlt N (by omega))
      omega
  have h3 := hrank (D ^ 2 + 1) le_rfl
  have h4 := Submodule.finrank_le (span_upto M (D ^ 2 + 1))
  have h5 : Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) = D ^ 2 := by
    simp [Module.finrank_matrix, sq]
  omega

end MO138353

theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  obtain ⟨N, hN, hst⟩ := MO138353.exists_stable M
  by_cases h : l.length ≤ D ^ 2
  · exact MO138353.prod_mem M l hl h
  · have h1 : (l.map M).prod ∈ OMA.S_mo_138353.span_upto M (N + (l.length - N)) :=
      MO138353.prod_mem M l hl (by omega)
    rw [MO138353.stable_all M hst] at h1
    exact MO138353.mono M hN h1
