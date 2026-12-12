import OMAStatements.S_mo_513051
import Mathlib
open OMA.S_mo_513051

theorem OMA.S_mo_513051.sumInt_eq : ∀ (n : ℕ) (f : Fin n → ℤ), sumInt n f = ∑ i, f i
  | 0, f => by simp [sumInt]
  | n + 1, f => by
    rw [sumInt, OMA.S_mo_513051.sumInt_eq n, Fin.sum_univ_succ]
    rfl

theorem OMA.S_mo_513051.linComb_e (k : ℕ) : ∀ (m : ℕ) (a : Fin m → ℤ) (C : Fin m → RelCycle k),
    (∀ j : Fin m, ∃ n : Int, C j = RelCycle.smul n (fiberClass k)) →
    ∀ i, (RelCycle.linComb k m a C).e i = 0
  | 0, a, C, _, i => rfl
  | m + 1, a, C, hC, i => by
    obtain ⟨n, hn⟩ := hC 0
    have ih := OMA.S_mo_513051.linComb_e k m (fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => C ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j => hC _) i
    simp only [RelCycle.linComb, RelCycle.add, RelCycle.smul, hn, fiberClass] at ih ⊢
    rw [ih]; ring

theorem OMA.S_mo_513051.numEquiv_iff (k : ℕ) (γ1 γ2 : RelCycle k) :
    numEquiv k γ1 γ2 ↔ γ1 = γ2 := by
  constructor
  · intro h
    obtain ⟨f1, e1⟩ := γ1
    obtain ⟨f2, e2⟩ := γ2
    have hf := h ⟨1, 0, fun _ => 0⟩
    simp [interPair, OMA.S_mo_513051.sumInt_eq] at hf
    have he : ∀ i, e1 i = e2 i := by
      intro i
      have := h ⟨0, 0, fun j => if j = i then 1 else 0⟩
      simpa [interPair, OMA.S_mo_513051.sumInt_eq] using this
    rw [hf, funext he]
  · rintro rfl D; rfl

/-- Numerical equivalence is detected by pairing with the section and with indicator divisors on
the exceptional curves, so N₁ is the coordinate lattice; the intersection numbers are direct sums,
and any combination of fiber multiples has zero exceptional coordinates, while d·Eᵢ and d·F'ᵢ do not. -/
theorem OMA.solution : type_of% @OMA.S_mo_513051.main := by
  refine ⟨OMA.S_mo_513051.numEquiv_iff, fun k i => ?_, fun k i m a C hC d hd => ?_, ?_, ?_⟩
  · simp only [RelCycle.add, excClass, strictFiberClass, fiberClass, interPair, RelCycle.toDiv,
      sectionDiv, OMA.S_mo_513051.sumInt_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · congr 1
      funext j; split_ifs <;> norm_num
    all_goals simp
  · have h0 := OMA.S_mo_513051.linComb_e k m a C hC i
    rw [OMA.S_mo_513051.numEquiv_iff, OMA.S_mo_513051.numEquiv_iff]
    constructor
    · intro h
      have := congrArg (fun γ : RelCycle k => γ.e i) h
      simp only [RelCycle.smul, excClass, if_true, mul_one, h0] at this
      exact hd this
    · intro h
      have := congrArg (fun γ : RelCycle k => γ.e i) h
      simp only [RelCycle.smul, strictFiberClass, if_true, h0] at this
      exact hd (by linarith)
  · intro u v w t ht _ hv hu hw
    refine ⟨hu, hv, ?_⟩
    have : t * w = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  · intro u v w
    simp [conicEq]
