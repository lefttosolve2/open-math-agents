import OMAStatements.S_mo_511601
import Mathlib

private def rk : Option ℕ → ℕ
  | none => 0
  | some n => n

private def edge : Option ℕ → Option ℕ → Prop
  | none, some m => m = 2
  | some n, some m => m = n+1
  | _, none => False

private lemma inc {u v} (h : edge u v) : rk u < rk v := by
  cases u <;> cases v <;> simp_all [edge, rk]

private lemma lub (v) : IsLUB {n | ∃ u, edge u v ∧ n = rk u + 1} (rk v) := by
  constructor
  · rintro n ⟨u,h,rfl⟩
    exact inc h
  · intro b hb
    cases v with
    | none => exact Nat.zero_le _
    | some n =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ k => exact hb ⟨some k, rfl, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨Option ℕ, edge, rk, ⟨none⟩, ?_, (measure rk).wf.mono (fun _ _ h => inc h), lub, ?_⟩
  · intro v
    cases v with
    | none => exact ⟨some 2,rfl⟩
    | some k => exact ⟨some (k+1),rfl⟩
  · intro h
    obtain ⟨w, hw, hn, _⟩ := h.2 none ⟨0,rfl⟩
    cases w with
    | none => exact hw
    | some m =>
      change m = 2 at hw
      subst m
      exact hn ⟨1,rfl⟩
