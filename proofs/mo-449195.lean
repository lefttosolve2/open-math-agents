import OMAStatements.S_mo_449195
import Mathlib

/-! Proof. `tau` is an involution on pairs: in the swap case `b = bar a` the swapped pair again
satisfies `a = bar b`, and in the generic case `(bar b, bar a)` is again generic (as `bar` is an
injective involution). The braid relation is a statement about triples `(x p, x q, x r)` only,
checked by an exhaustive case split on the equalities among the entries and their bars; operators
on disjoint positions commute because they read and write disjoint coordinates. -/

namespace OMA.P_mo_449195
open OMA.S_mo_449195

variable {E : Type} [DecidableEq E]

/-- `b` lies in the `bar`-orbit of `a`. -/
def Same (bar : E → E) (a b : E) : Prop := b = a ∨ b = bar a

instance Same.dec (bar : E → E) (a b : E) : Decidable (Same bar a b) :=
  inferInstanceAs (Decidable (b = a ∨ b = bar a))

section Orbit

variable (bar : E → E) (hb : Function.Involutive bar)
include hb

lemma same_symm {a b : E} (h : Same bar a b) : Same bar b a := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (hb a).symm

lemma same_trans {a b c : E} (h1 : Same bar a b) (h2 : Same bar b c) : Same bar a c := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (hb a)

lemma same_bar_left (a b : E) : Same bar (bar a) b ↔ Same bar a b := by
  unfold Same; rw [hb a]; tauto

lemma same_bar_right (a b : E) : Same bar a (bar b) ↔ Same bar a b := by
  unfold Same
  constructor
  · rintro (h | h)
    · right; rw [← h, hb]
    · left; exact hb.injective h
  · rintro (h | h)
    · right; rw [h]
    · left; rw [h, hb]

omit hb in
lemma tau_same {a b : E} (h : Same bar a b) : tau bar a b = (b, a) := by
  unfold tau
  rcases h with rfl | h
  · simp
  · by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_pos h]

omit hb in
lemma tau_diff {a b : E} (h : ¬ Same bar a b) : tau bar a b = (bar b, bar a) := by
  unfold tau Same at *
  rw [not_or] at h
  rw [if_neg (Ne.symm h.1), if_neg h.2]

lemma tau_tau (a b : E) : tau bar (tau bar a b).1 (tau bar a b).2 = (a, b) := by
  by_cases h : Same bar a b
  · rw [tau_same bar h]
    exact tau_same bar (same_symm bar hb h)
  · rw [tau_diff bar h]
    have h' : ¬ Same bar (bar b) (bar a) := by
      rw [same_bar_left bar hb, same_bar_right bar hb]
      exact fun hh => h (same_symm bar hb hh)
    rw [tau_diff bar h', hb, hb]

omit hb in
/-- The two generators on triples. -/
def s1 (t : E × E × E) : E × E × E :=
  ((tau bar t.1 t.2.1).1, (tau bar t.1 t.2.1).2, t.2.2)
omit hb in
def s2 (t : E × E × E) : E × E × E :=
  (t.1, (tau bar t.2.1 t.2.2).1, (tau bar t.2.1 t.2.2).2)

omit hb in
lemma tau_eq (x y : E) : tau bar x y = if Same bar x y then (y, x) else (bar y, bar x) := by
  by_cases h : Same bar x y
  · rw [if_pos h, tau_same bar h]
  · rw [if_neg h, tau_diff bar h]

lemma braid3 (a b c : E) :
    s1 bar (s2 bar (s1 bar (a, b, c))) = s2 bar (s1 bar (s2 bar (a, b, c))) := by
  have L := same_bar_left bar hb
  have R := same_bar_right bar hb
  have hbb : ∀ x, bar (bar x) = x := hb
  have hba : Same bar b a ↔ Same bar a b := ⟨same_symm bar hb, same_symm bar hb⟩
  have hcb : Same bar c b ↔ Same bar b c := ⟨same_symm bar hb, same_symm bar hb⟩
  have hca : Same bar c a ↔ Same bar a c := ⟨same_symm bar hb, same_symm bar hb⟩
  by_cases hab : Same bar a b <;> by_cases hbc : Same bar b c <;> by_cases hac : Same bar a c
  all_goals first
    | (exfalso; exact hac (same_trans bar hb hab hbc))
    | (exfalso; exact hbc (same_trans bar hb (same_symm bar hb hab) hac))
    | (exfalso; exact hab (same_trans bar hb hac (same_symm bar hb hbc)))
    | (simp only [s1, s2, tau_eq, L, R, hba, hcb, hca, hab, hbc, hac, if_true, if_false, hbb])

end Orbit

theorem result : type_of% @OMA.S_mo_449195.main := by
  intro E _ bar hb n
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq x
    have hne : p ≠ q := fun h => by rw [h] at hpq; omega
    funext j
    have key := tau_tau bar hb (x p) (x q)
    simp only [sigma]
    by_cases hjp : j = p
    · subst hjp
      simp only [if_true, if_neg hne.symm, if_neg (Ne.symm hne)]
      rw [key]
    · by_cases hjq : j = q
      · subst hjq
        simp only [if_neg hjp, if_true, if_neg hne.symm, if_neg (Ne.symm hne)]
        rw [key]
      · simp only [if_neg hjp, if_neg hjq]
  · intro p q r hpq hqr x
    have hpq' : p ≠ q := fun h => by rw [h] at hpq; omega
    have hqr' : q ≠ r := fun h => by rw [h] at hqr; omega
    have hpr' : p ≠ r := fun h => by rw [h] at hpq; omega
    have hb3 := braid3 bar hb (x p) (x q) (x r)
    simp only [s1, s2, Prod.mk.injEq] at hb3
    obtain ⟨e1, e2, e3⟩ := hb3
    funext j
    simp only [sigma]
    by_cases hjp : j = p
    · subst hjp
      simp only [if_true, if_neg hpq', if_neg hpr', if_neg hpq'.symm, if_neg hpr'.symm, if_neg hqr',
        if_neg hqr'.symm] at *
      exact e1
    · by_cases hjq : j = q
      · subst hjq
        simp only [if_true, if_neg hjp, if_neg hpq', if_neg hpr', if_neg hpq'.symm, if_neg hpr'.symm,
          if_neg hqr', if_neg hqr'.symm] at *
        exact e2
      · by_cases hjr : j = r
        · subst hjr
          simp only [if_true, if_neg hjp, if_neg hjq, if_neg hpq', if_neg hpr', if_neg hpq'.symm,
            if_neg hpr'.symm, if_neg hqr', if_neg hqr'.symm] at *
          exact e3
        · simp only [if_neg hjp, if_neg hjq, if_neg hjr]
  · intro p q r s hpq hrs hqr x
    have h1 : p ≠ q := fun h => by rw [h] at hpq; omega
    have h2 : r ≠ s := fun h => by rw [h] at hrs; omega
    have h3 : p ≠ r := fun h => by rw [h] at hpq; omega
    have h4 : p ≠ s := fun h => by rw [h] at hpq; omega
    have h5 : q ≠ r := fun h => by rw [h] at hqr; omega
    have h6 : q ≠ s := fun h => by rw [h] at hqr; omega
    funext j
    simp only [sigma]
    by_cases hjp : j = p
    · subst hjp
      simp [h1, h3, h4, h5, h6, Ne.symm h1, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]
    · by_cases hjq : j = q
      · subst hjq
        simp [hjp, h1, h3, h4, h5, h6, Ne.symm h1, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]
      · by_cases hjr : j = r
        · subst hjr
          simp [hjp, hjq, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5,
            Ne.symm h6]
        · by_cases hjs : j = s
          · subst hjs
            simp [hjp, hjq, hjr, h2, h3, h4, h5, h6, Ne.symm h2, Ne.symm h3, Ne.symm h4,
              Ne.symm h5, Ne.symm h6]
          · simp [hjp, hjq, hjr, hjs]

end OMA.P_mo_449195

theorem OMA.solution : type_of% @OMA.S_mo_449195.main := OMA.P_mo_449195.result
