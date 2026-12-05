import OMAStatements.S_mo_191071
import Mathlib

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_191071.main := by
  intro h
  let ar : Fin 2 → ℕ := fun _ => 1
  let f : ∀ i : Fin 2, (Fin (ar i) → ℕ) → ℕ := fun i x =>
    if i = 0 then 0 else x 0 + 1
  have hm : Cardinal.mk ℕ = Cardinal.aleph0 := by
    exact Cardinal.mk_nat
  obtain ⟨S, hne, hclosed, hmk⟩ := h ℕ (Fin 2) ar f hm
  have hnon : ∃ n : ℕ, n ∈ S := by
    by_contra hn
    push_neg at hn
    have he : S = ∅ := by
      ext n
      simp [hn n]
    subst S
    have hz : (0 : Cardinal) ≠ Cardinal.aleph0 := by
      intro hz
      exact Cardinal.aleph0_ne_zero hz.symm
    apply hz
    simpa using hmk
  obtain ⟨n, hn⟩ := hnon
  have hzero : 0 ∈ S := by
    have hc := hclosed 0 (fun _ => n)
    apply hc
    intro j
    exact hn
  have hsucc : ∀ n : ℕ, n ∈ S → n + 1 ∈ S := by
    intro n hn
    have hc := hclosed 1 (fun _ => n)
    apply hc
    intro j
    exact hn
  have hall : ∀ n : ℕ, n ∈ S := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih => simpa [f, ar] using hsucc n ih
  have : S = Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact hall n
  exact hne this
