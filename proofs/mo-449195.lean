import OMAStatements.S_mo_449195

namespace MO449195

open OMA.S_mo_449195

variable {E : Type} [DecidableEq E]

theorem invol (bar : E → E) (hbar : Function.Involutive bar) (a b : E) :
    tau bar (tau bar a b).1 (tau bar a b).2 = (a, b) := by
  have hb : ∀ a : E, bar (bar a) = a := hbar
  unfold tau
  grind

set_option maxHeartbeats 8000000 in
theorem braid (bar : E → E) (hbar : Function.Involutive bar) (a b c : E) :
    (tau bar (tau bar a b).1 (tau bar (tau bar a b).2 c).1).1 = (tau bar a (tau bar b c).1).1 ∧
    (tau bar (tau bar a b).1 (tau bar (tau bar a b).2 c).1).2
      = (tau bar (tau bar a (tau bar b c).1).2 (tau bar b c).2).1 ∧
    (tau bar (tau bar a b).2 c).2 = (tau bar (tau bar a (tau bar b c).1).2 (tau bar b c).2).2 := by
  have hb : ∀ a : E, bar (bar a) = a := hbar
  unfold tau
  split_ifs <;> grind

end MO449195

open OMA.S_mo_449195 in
theorem OMA.solution : type_of% @OMA.S_mo_449195.main := by
  intro E _ bar hbar n
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq x
    have hne : q ≠ p := fun h => by
      rw [h] at hpq
      omega
    have h := MO449195.invol bar hbar (x p) (x q)
    funext j
    by_cases hjp : j = p
    · rw [hjp]
      simp only [sigma, if_true, if_neg hne]
      rw [h]
    · by_cases hjq : j = q
      · rw [hjq]
        simp only [sigma, if_true, if_neg hne]
        rw [h]
      · simp only [sigma, if_neg hjp, if_neg hjq]
  · intro p q r hpq hqr x
    have hqp : q ≠ p := fun h => by
      rw [h] at hpq
      omega
    have hrq : r ≠ q := fun h => by
      rw [h] at hqr
      omega
    have hrp : r ≠ p := fun h => by
      rw [h] at hqr
      omega
    obtain ⟨b1, b2, b3⟩ := MO449195.braid bar hbar (x p) (x q) (x r)
    funext j
    by_cases hjp : j = p
    · rw [hjp]
      simp only [sigma, if_true, if_neg hqp, if_neg hrp, if_neg hrq, if_neg (Ne.symm hqp),
        if_neg (Ne.symm hrp), if_neg (Ne.symm hrq)]
      exact b1
    · by_cases hjq : j = q
      · rw [hjq]
        simp only [sigma, if_true, if_neg hqp, if_neg hrp, if_neg hrq, if_neg (Ne.symm hqp),
          if_neg (Ne.symm hrp), if_neg (Ne.symm hrq)]
        exact b2
      · by_cases hjr : j = r
        · rw [hjr]
          simp only [sigma, if_true, if_neg hqp, if_neg hrp, if_neg hrq, if_neg (Ne.symm hqp),
            if_neg (Ne.symm hrp), if_neg (Ne.symm hrq)]
          exact b3
        · simp only [sigma, if_neg hjp, if_neg hjq, if_neg hjr]
  · intro p q r s hpq hrs hqr x
    have hqp : q ≠ p := fun h => by
      rw [h] at hpq
      omega
    have hsr : s ≠ r := fun h => by
      rw [h] at hrs
      omega
    have hrp : r ≠ p := fun h => by
      rw [h] at hqr
      omega
    have hrq : r ≠ q := fun h => by
      rw [h] at hqr
      omega
    have hsp : s ≠ p := fun h => by
      rw [h] at hrs
      omega
    have hsq : s ≠ q := fun h => by
      rw [h] at hrs
      omega
    have hpq' := hqp.symm
    have hrs' := hsr.symm
    have hpr' := hrp.symm
    have hqr' := hrq.symm
    have hps' := hsp.symm
    have hqs' := hsq.symm
    funext j
    by_cases hjp : j = p
    · subst hjp
      simp [sigma, *]
    · by_cases hjq : j = q
      · subst hjq
        simp [sigma, *]
      · by_cases hjr : j = r
        · subst hjr
          simp [sigma, *]
        · by_cases hjs : j = s
          · subst hjs
            simp [sigma, *]
          · simp [sigma, *]
