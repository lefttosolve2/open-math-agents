import OMAStatements.S_mo_409374
import Mathlib

open OMA.S_mo_409374

/-- The class of functions `f` with `a^j f(j) + b^j f(-j) ≥ 0` for all `j ≥ 0`. -/
def OMA.InH (a b : ℝ) (f : ℤ → ℝ) : Prop :=
  ∀ j : ℕ, 0 ≤ a ^ j * f (j : ℤ) + b ^ j * f (-(j : ℤ))

theorem OMA.advance_apply (a b c : ℝ) (f : ℤ → ℝ) (z : ℤ) :
    advance a b c f z = a * f (z + 1) + b * f (z - 1) + c * f z := rfl

theorem OMA.inH_advance (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (f : ℤ → ℝ)
    (hf : OMA.InH a b f) : OMA.InH a b (advance a b c f) := by
  intro j
  rw [OMA.advance_apply, OMA.advance_apply]
  rcases j with _ | j
  · have h0 := hf 0
    have h1 := hf 1
    simp at h0 h1 ⊢
    have := mul_nonneg hc h0
    linarith
  · have h0 := hf j
    have h1 := hf (j + 1)
    have h2 := hf (j + 2)
    have e1 : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    have e3 : -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ) := by push_cast; ring
    have e4 : -((j + 1 : ℕ) : ℤ) - 1 = -((j + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3, e4]
    have key : a ^ (j + 1) * (a * f ((j + 2 : ℕ) : ℤ) + b * f (j : ℤ) + c * f ((j + 1 : ℕ) : ℤ)) +
        b ^ (j + 1) * (a * f (-(j : ℤ)) + b * f (-((j + 2 : ℕ) : ℤ)) + c * f (-((j + 1 : ℕ) : ℤ)))
        = (a ^ (j + 2) * f ((j + 2 : ℕ) : ℤ) + b ^ (j + 2) * f (-((j + 2 : ℕ) : ℤ)))
          + a * b * (a ^ j * f (j : ℤ) + b ^ j * f (-(j : ℤ)))
          + c * (a ^ (j + 1) * f ((j + 1 : ℕ) : ℤ) + b ^ (j + 1) * f (-((j + 1 : ℕ) : ℤ))) := by
      ring
    rw [key]
    have := mul_nonneg (mul_nonneg ha hb) h0
    have := mul_nonneg hc h1
    linarith

theorem OMA.inH_pow (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (k : ℕ) :
    ∀ f : ℤ → ℝ, OMA.InH a b f → OMA.InH a b ((advance a b c ^ k) f) := by
  induction k with
  | zero => intro f hf; simpa using hf
  | succ k ih =>
    intro f hf
    rw [pow_succ, Module.End.mul_apply]
    exact ih _ (OMA.inH_advance a b c ha hb hc f hf)

theorem OMA.h_eval (a b c : ℝ) (habc : a + b + c = 1) (z : ℤ) :
    (advance a b c score - score) z =
      if z = 0 then a - b else if z = 1 then -b else if z = -1 then a else 0 := by
  simp only [Pi.sub_apply, OMA.advance_apply, score]
  split_ifs <;> first | (exfalso; omega) | linarith

theorem OMA.h_inH (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) (habc : a + b + c = 1) :
    OMA.InH a b (advance a b c score - score) := by
  intro j
  rw [OMA.h_eval a b c habc, OMA.h_eval a b c habc]
  rcases j with _ | _ | j
  · simp
    linarith
  · simp
    linarith
  · have h1 : ((j + 1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have h2 : ((j + 1 + 1 : ℕ) : ℤ) ≠ 1 := by omega
    have h3 : ((j + 1 + 1 : ℕ) : ℤ) ≠ -1 := by omega
    have h4 : -((j + 1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have h5 : -((j + 1 + 1 : ℕ) : ℤ) ≠ 1 := by omega
    have h6 : -((j + 1 + 1 : ℕ) : ℤ) ≠ -1 := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
    simp

theorem OMA.mono (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a)
    (habc : a + b + c = 1) (k : ℕ) :
    ((advance a b c ^ k) score) 0 ≤ ((advance a b c ^ (k + 1)) score) 0 := by
  have h := OMA.inH_pow a b c ha hb hc k _ (OMA.h_inH a b c ha hb hab habc) 0
  rw [map_sub] at h
  simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, Pi.sub_apply] at h
  rw [pow_succ, Module.End.mul_apply]
  linarith

theorem OMA.main_aux (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b ≤ a)
    (habc : a + b + c = 1) (m : ℕ) :
    a - b ≤ ((advance a b c ^ (m + 1)) score) 0 := by
  induction m with
  | zero =>
    have h : ((advance a b c ^ (0 + 1)) score) 0 = a - b := by
      rw [zero_add, pow_one, OMA.advance_apply]
      simp [score]
      ring
    linarith
  | succ m ih => exact le_trans ih (OMA.mono a b c ha hb hc hab habc (m + 1))

theorem OMA.solution : type_of% @OMA.S_mo_409374.main := by
  intro p q k hq hpq hp hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := OMA.main_aux (p * (1 - q)) ((1 - p) * q) (p * q + (1 - p) * (1 - q))
    (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
    (add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith)))
    (by nlinarith) (by ring) m
  unfold advantage
  linarith
