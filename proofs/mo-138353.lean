import OMAStatements.S_mo_138353
import Mathlib

-- Problem: Bound on number of multiplications required to generate a matrix algebra from generators?
-- Upstream: formal-conjectures statements/mo-138353.lean:0 (declaration OMA.S_mo_138353.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`S_k = span{products of 1..k generators}` is increasing, and `S_{k+1} ≤ S_k` forces
`S_{k+2} ≤ S_{k+1}` (a longer word is `M_a · w` with `w ∈ S_{k+1} ≤ S_k`), hence `S_j ≤ S_k` for
all `j ≥ k`. If no `k ∈ [1, D²]` stabilizes, `finrank S_{1+D²} ≥ finrank S_1 + D²`, while it is
at most `D²`; so `S_1 = ⊥`, all generators vanish and `S_2 ≤ S_1`, a contradiction.
(`D = 0` is trivial.)
-/

namespace OMA.MO138353
open OMA.S_mo_138353

lemma mono {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) {k k' : ℕ} (hk : k ≤ k') :
    span_upto M k ≤ span_upto M k' := by
  apply Submodule.span_mono
  rintro P ⟨l, h1, h2, rfl⟩
  exact ⟨l, h1, le_trans h2 hk, rfl⟩

lemma mul_mem {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (k : ℕ) (a : Fin n)
    {x : Matrix (Fin D) (Fin D) ℂ} (hx : x ∈ span_upto M k) : M a * x ∈ span_upto M (k+1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, h1, h2, rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨a :: l, by simp, by simp; omega, by simp⟩
  | zero => simp
  | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy

lemma step {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (k : ℕ)
    (h : span_upto M (k+1) ≤ span_upto M k) : span_upto M (k+2) ≤ span_upto M (k+1) := by
  apply Submodule.span_le.2
  rintro P ⟨l, h1, h2, rfl⟩
  by_cases hl : l.length ≤ k + 1
  · exact Submodule.subset_span ⟨l, h1, hl, rfl⟩
  · obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
      cases l with
      | nil => simp at h1
      | cons a l' => exact ⟨a, l', rfl⟩
    simp only [List.length_cons] at h1 h2 hl
    have hl' : (l'.map M).prod ∈ span_upto M (k+1) :=
      Submodule.subset_span ⟨l', by omega, by omega, rfl⟩
    simp only [List.map_cons, List.prod_cons]
    exact mul_mem M k a (h hl')

lemma stable {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (k : ℕ)
    (h : span_upto M (k+1) ≤ span_upto M k) :
    ∀ j, k ≤ j → span_upto M j ≤ span_upto M k := by
  have hstep : ∀ i, span_upto M (k+i+1) ≤ span_upto M (k+i) := by
    intro i
    induction i with
    | zero => simpa using h
    | succ i ih =>
      have h2 := step M (k+i) ih
      have e1 : k + (i+1) + 1 = k + i + 2 := by omega
      have e2 : k + (i+1) = k + i + 1 := by omega
      rw [e1, e2]
      exact h2
  intro j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => simp
  | succ i ih =>
    have e2 : k + (i+1) = k + i + 1 := by omega
    rw [e2]
    exact le_trans (hstep i) (ih (by omega))

lemma exists_stable {D n : ℕ} (M : Fin n → Matrix (Fin D) (Fin D) ℂ) (hD : 1 ≤ D) :
    ∃ k, 1 ≤ k ∧ k ≤ D^2 ∧ span_upto M (k+1) ≤ span_upto M k := by
  by_contra hcon
  have hcon' : ∀ k, 1 ≤ k → k ≤ D^2 → ¬ span_upto M (k+1) ≤ span_upto M k :=
    fun k h1 h2 h3 => hcon ⟨k, h1, h2, h3⟩
  have hlt : ∀ k, 1 ≤ k → k ≤ D^2 →
      Module.finrank ℂ (span_upto M k) < Module.finrank ℂ (span_upto M (k+1)) := by
    intro k h1 h2
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_of_ne (mono M (by omega)) (fun heq => hcon' k h1 h2 (heq ▸ le_refl _))
  have hgrow : ∀ i, i ≤ D^2 →
      Module.finrank ℂ (span_upto M 1) + i ≤ Module.finrank ℂ (span_upto M (1+i)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h3 := hlt (1+i) (by omega) (by omega)
      have h4 := ih (by omega)
      have e : 1 + (i+1) = 1 + i + 1 := by omega
      rw [e]
      omega
  have hbound : Module.finrank ℂ (span_upto M (1 + D^2)) ≤ D^2 := by
    calc _ ≤ Module.finrank ℂ (Matrix (Fin D) (Fin D) ℂ) := Submodule.finrank_le _
      _ = D^2 := by simp [Module.finrank_matrix, sq]
  have h1 := hgrow (D^2) le_rfl
  have hzero : Module.finrank ℂ (span_upto M 1) = 0 := by omega
  have hbot : span_upto M 1 = ⊥ := Submodule.finrank_eq_zero.1 hzero
  have hMa : ∀ a, M a = 0 := by
    intro a
    have h5 : M a ∈ span_upto M 1 := Submodule.subset_span ⟨[a], by simp, by simp, by simp⟩
    rw [hbot, Submodule.mem_bot] at h5
    exact h5
  apply hcon' 1 le_rfl (by nlinarith)
  apply Submodule.span_le.2
  rintro P ⟨l, h1, h2, rfl⟩
  cases l with
  | nil => simp at h1
  | cons a l' =>
    simp only [List.map_cons, List.prod_cons, hMa, zero_mul]
    exact Submodule.zero_mem _

theorem solution_main' : type_of% @OMA.S_mo_138353.main := by
  intro D n M l hl
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have h0 : (l.map M).prod = 0 := Subsingleton.elim _ _
    rw [h0]
    exact Submodule.zero_mem _
  by_cases hL : l.length ≤ D^2
  · exact Submodule.subset_span ⟨l, hl, hL, rfl⟩
  · obtain ⟨k, hk1, hk2, hk⟩ := exists_stable M hD
    have hmem : (l.map M).prod ∈ span_upto M l.length :=
      Submodule.subset_span ⟨l, hl, le_rfl, rfl⟩
    exact mono M hk2 (stable M k hk l.length (by omega) hmem)

end OMA.MO138353

theorem OMA.solution : type_of% @OMA.S_mo_138353.main := OMA.MO138353.solution_main'
