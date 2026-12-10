import OMAStatements.S_mo_258761
import Mathlib.Tactic

open OMA.S_mo_258761

namespace OMA.P_mo_258761

theorem iter_of_direct (M : PeanoModel) (p : M.U → Prop)
    (h : DirectlyInductive M p) (n : Nat) : p (M.iter n M.zero) := by
  induction n with
  | zero => exact h.1
  | succ n ih => exact h.2 _ ih

theorem reach_strength (M : PeanoModel) (p : M.U → Prop)
    (h : ∀ n, p (M.iter n M.zero)) : StrengthenedInductive M p (Reach M) := by
  refine ⟨⟨⟨0, rfl⟩, ?_⟩, ?_⟩
  · rintro x ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  · rintro x ⟨n, rfl⟩
    exact h n

theorem strength_iff (M : PeanoModel) (p : M.U → Prop) :
    (∃ ψ, StrengthenedInductive M p ψ) ↔ ∀ n, p (M.iter n M.zero) := by
  constructor
  · rintro ⟨ψ, h⟩ n
    exact h.2 _ (iter_of_direct M ψ h.1 n)
  · intro h
    exact ⟨Reach M, reach_strength M p h⟩

theorem requires_iff (M : PeanoModel) (p : M.U → Prop) :
    RequiresStrengthening M p ↔
      (∀ n, p (M.iter n M.zero)) ∧ ¬ (∀ x, p x → p (M.succ x)) := by
  constructor
  · intro h
    have hi := (strength_iff M p).mp h.1
    exact ⟨hi, fun hs => h.2 ⟨hi 0, hs⟩⟩
  · intro h
    exact ⟨(strength_iff M p).mpr h.1, fun hd => h.2 hd.2⟩

theorem std_direct : DirectlyInductive stdPlusLoop ψ_std := by
  constructor
  · trivial
  · intro x hx
    cases x with
    | inl n => trivial
    | inr b => exact hx.elim

theorem req_strength : StrengthenedInductive stdPlusLoop φ_req ψ_std := by
  refine ⟨std_direct, ?_⟩
  intro x hx
  cases x with
  | inl n => trivial
  | inr b => exact hx.elim

theorem req_not_direct : ¬ DirectlyInductive stdPlusLoop φ_req := by
  intro hd
  have hh := hd.2 (Sum.inr (0 : Fin 2)) (by rfl)
  change (1 : Nat) = 0 at hh
  exact Nat.noConfusion hh

theorem fail_not_reach : ¬ (∀ n, φ_fail (stdPlusLoop.iter n stdPlusLoop.zero)) := by
  intro h
  have h1 := h 1
  change False at h1
  exact h1

theorem toy_ind : HasIndRule toyIndTheory := by
  intro p hp
  exact iter_of_direct stdPlusLoop (toyEval p) hp

theorem toy_mp : HasUniversalMP toyIndTheory := by
  intro p q hp himp n
  exact himp _ (hp n)

end OMA.P_mo_258761

open OMA.P_mo_258761

theorem OMA.solution : type_of% @OMA.S_mo_258761.main := by
  refine ⟨⟨strength_iff, reach_strength, requires_iff, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨⟨?_, req_strength⟩, ⟨std_direct, ?_⟩, ?_⟩,
    ⟨toy_ind, toy_mp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro M p h hw
    apply (requires_iff M p).mpr
    refine ⟨h, ?_⟩
    rintro hs
    obtain ⟨x, hx, hn⟩ := hw
    exact hn (hs x hx)
  · intro T p q hind hmp h
    exact hmp q p (hind q h.1) h.2
  · intro T p q q' htrans hd hi h
    exact ⟨hd, htrans q' q p hi h.2⟩
  · intro T M ev p hs hw hd
    obtain ⟨x, hx, hn⟩ := hw
    exact hn (hs p hd.2 x hx)
  · exact ⟨⟨ψ_std, req_strength⟩, req_not_direct⟩
  · exact fun h => h.2 std_direct
  · exact fun h => fail_not_reach ((strength_iff stdPlusLoop φ_fail).mp h)
  · intro p q r hpq hqr x hx
    exact hqr x (hpq x hx)
  · intro p hp
    exact hp
  · exact std_direct
  · exact ⟨⟨⟨0, by decide⟩, req_strength⟩, req_not_direct⟩
  · exact req_strength
  · exact (strength_iff stdPlusLoop φ_req).mp ⟨ψ_std, req_strength⟩
  · rintro ⟨p, hp⟩
    exact fail_not_reach (toy_mp p ⟨2, by decide⟩ (toy_ind p hp.1) hp.2)
