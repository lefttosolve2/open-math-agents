-- Upstream: statements/mo-513051.lean (declaration OMA.S_mo_513051.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_513051
import Mathlib

namespace OMA.S_mo_513051

theorem hs : ∀ (n : Nat) (f : Fin n → Int), sumInt n f = ∑ i, f i
  | 0, f => by simp [sumInt]
  | n+1, f => by rw [sumInt, hs n, Fin.sum_univ_succ]; rfl

theorem ipE (k : Nat) (γ : RelCycle k) (j : Fin k) :
    interPair k γ ⟨0, 0, fun i => if i = j then 1 else 0⟩ = -γ.e j := by
  simp [interPair, hs]

theorem ipH (k : Nat) (γ : RelCycle k) : interPair k γ ⟨1, 0, fun _ => 0⟩ = γ.f := by
  simp [interPair, hs]

theorem lcz (k : Nat) : ∀ (m : Nat) (a : Fin m → Int) (C : Fin m → RelCycle k),
    (∀ j, ∃ n : Int, C j = RelCycle.smul n (fiberClass k)) → ∀ i, (RelCycle.linComb k m a C).e i = 0
  | 0, a, C, _, i => rfl
  | m+1, a, C, h, i => by
    obtain ⟨n, hn⟩ := h 0
    have ih := lcz k m (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j => h _) i
    show (RelCycle.smul (a 0) (C 0)).e i + (RelCycle.linComb k m (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)).e i = 0
    rw [ih, hn]
    simp [RelCycle.smul, fiberClass]

theorem p1 (k : Nat) (γ1 γ2 : RelCycle k) : numEquiv k γ1 γ2 ↔ γ1 = γ2 := by
  constructor
  · intro h
    obtain ⟨f1, e1⟩ := γ1
    obtain ⟨f2, e2⟩ := γ2
    have hf := h ⟨1, 0, fun _ => 0⟩
    rw [ipH, ipH] at hf
    change f1 = f2 at hf
    have he : e1 = e2 := funext fun j => by
      have h2 := h ⟨0, 0, fun i => if i = j then 1 else 0⟩
      rw [ipE, ipE] at h2
      change -e1 j = -e2 j at h2
      exact neg_inj.mp h2
    subst hf
    subst he
    rfl
  · rintro rfl D
    rfl

end OMA.S_mo_513051

open OMA.S_mo_513051 in
theorem OMA.solution : type_of% @OMA.S_mo_513051.main := by
  refine ⟨p1, ?_, ?_, ?_⟩
  · intro k i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [RelCycle.add, excClass, strictFiberClass, fiberClass, RelCycle.mk.injEq]
      refine ⟨by norm_num, funext fun j => ?_⟩
      split_ifs <;> norm_num
    all_goals simp [interPair, hs, excClass, strictFiberClass, fiberClass, sectionDiv, RelCycle.toDiv]
  · intro k i m a C hC d hd
    have hz := lcz k m a C hC i
    constructor
    · intro h
      have h2 := h ⟨0, 0, fun j => if j = i then 1 else 0⟩
      rw [ipE, ipE, hz] at h2
      simp [RelCycle.smul, excClass, hd] at h2
    · intro h
      have h2 := h ⟨0, 0, fun j => if j = i then 1 else 0⟩
      rw [ipE, ipE, hz] at h2
      simp [RelCycle.smul, strictFiberClass, hd] at h2
  · refine ⟨fun u v w t ht _ hv hu hw => ⟨hu, hv, ?_⟩, fun u v w => by simp [conicEq]⟩
    have h3 : t * w = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left ht
