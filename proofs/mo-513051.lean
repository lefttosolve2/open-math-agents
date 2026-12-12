import OMAStatements.S_mo_513051
import Mathlib

open OMA.S_mo_513051

namespace OMA.P_mo_513051

open scoped BigOperators

lemma sumInt_eq (k : Nat) (f : Fin k → Int) : sumInt k f = ∑ j, f j := by
  induction k with
  | zero => simp [sumInt]
  | succ k ih => rw [sumInt, Fin.sum_univ_succ, ih] <;> rfl

lemma sumInt_delta {k : Nat} (f : Fin k → Int) (i : Fin k) (c : Int) :
    sumInt k (fun j => f j * (if j = i then c else 0)) = f i * c := by
  simp only [sumInt_eq, mul_ite, mul_zero, Fintype.sum_ite_eq']

lemma cycle_eq {k : Nat} (x y : RelCycle k) (hf : x.f = y.f) (he : x.e = y.e) :
    x = y := by
  cases x
  cases y
  cases hf
  cases he
  rfl

lemma numEquiv_iff {k : Nat} (x y : RelCycle k) : numEquiv k x y ↔ x = y := by
  constructor
  · intro h
    apply cycle_eq
    · simpa [interPair, sectionDiv, sumInt_eq] using h (sectionDiv k)
    · funext i
      have hi := h (excClass k i).toDiv
      change x.f * 0 - sumInt k (fun j => x.e j * (if j = i then 1 else 0)) =
        y.f * 0 - sumInt k (fun j => y.e j * (if j = i then 1 else 0)) at hi
      rw [sumInt_delta, sumInt_delta] at hi
      simpa using hi
  · rintro rfl D
    rfl

lemma linComb_e_zero {k : Nat} (i : Fin k) (m : Nat) (a : Fin m → Int)
    (C : Fin m → RelCycle k) (h : ∀ j, (C j).e i = 0) :
    (RelCycle.linComb k m a C).e i = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change a 0 * (C 0).e i +
      (RelCycle.linComb k m (fun j => a j.succ) (fun j => C j.succ)).e i = 0
    rw [ih _ _ (fun j => h j.succ), h 0, mul_zero, add_zero]

end OMA.P_mo_513051

open OMA.P_mo_513051

theorem OMA.solution : type_of% @OMA.S_mo_513051.main := by
  refine ⟨fun _ x y => numEquiv_iff x y, ?_, ?_, ?_⟩
  · intro k i
    constructor
    · apply cycle_eq
      · rfl
      · funext j
        by_cases h : j = i <;> simp [RelCycle.add, excClass, strictFiberClass, fiberClass, h]
    · simp [interPair, RelCycle.toDiv, excClass, strictFiberClass, fiberClass,
        sectionDiv, sumInt_delta, sumInt_eq]
  · intro k i m a C h d hd
    have hz := linComb_e_zero i m a C (fun j => by
      obtain ⟨n, hn⟩ := h j
      simp [hn, RelCycle.smul, fiberClass])
    constructor
    · intro hn
      have he := congrArg (fun x : RelCycle k => x.e i) ((numEquiv_iff _ _).mp hn)
      exact hd (by simpa [RelCycle.smul, excClass, hz] using he)
    · intro hn
      have he := congrArg (fun x : RelCycle k => x.e i) ((numEquiv_iff _ _).mp hn)
      exact hd (by simpa [RelCycle.smul, strictFiberClass, hz] using he)
  · constructor
    · intro u v w t ht _ hv hu hw
      exact ⟨hu, hv, (mul_eq_zero.mp hw).resolve_left (mul_ne_zero (by decide) ht)⟩
    · intro u v w
      simpa [conicEq] using (mul_eq_zero : u * v = 0 ↔ u = 0 ∨ v = 0)
