import OMAStatements.S_arxiv_2409_02338
import Mathlib

def OMA.useq (s : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | (n + 2) => s * OMA.useq s (n + 1) - OMA.useq s n

theorem OMA.useq_ss (s : ℂ) (n : ℕ) :
    OMA.useq s (n + 2) = s * OMA.useq s (n + 1) - OMA.useq s n := rfl

theorem OMA.powdiff (ρ ρ' : ℂ) (h : ρ * ρ' = 1) (n : ℕ) :
    (ρ ^ n - ρ' ^ n = OMA.useq (ρ + ρ') n * (ρ - ρ')) ∧
    (ρ ^ (n + 1) - ρ' ^ (n + 1) = OMA.useq (ρ + ρ') (n + 1) * (ρ - ρ')) := by
  induction n with
  | zero => constructor <;> simp [OMA.useq]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [OMA.useq_ss]
    have h1 := ih.1
    have h2 := ih.2
    linear_combination (ρ + ρ') * h2 - h1 - (ρ ^ n - ρ' ^ n) * h

theorem OMA.uper (s : ℂ) (P : ℕ) (h0 : OMA.useq s P = 0) (h1 : OMA.useq s (P + 1) = 1) (n : ℕ) :
    OMA.useq s (n + P) = OMA.useq s n ∧ OMA.useq s (n + 1 + P) = OMA.useq s (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simpa [OMA.useq] using h0
    · simpa [OMA.useq, Nat.add_comm] using h1
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e1 : n + 1 + 1 + P = (n + P) + 2 := by omega
    have e2 : n + P + 1 = n + 1 + P := by omega
    rw [e1, OMA.useq_ss, e2, ih.1, ih.2, ← OMA.useq_ss]

theorem OMA.umod (s : ℂ) (P : ℕ) (h0 : OMA.useq s P = 0) (h1 : OMA.useq s (P + 1) = 1) (n : ℕ) :
    OMA.useq s n = OMA.useq s (n % P) := by
  have key : ∀ q r : ℕ, OMA.useq s (r + P * q) = OMA.useq s r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have e : r + P * (q + 1) = (r + P * q) + P := by ring
      rw [e, (OMA.uper s P h0 h1 _).1, ih]
  conv_lhs => rw [← Nat.mod_add_div n P]
  exact key _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hev s hs ρ ρ' hsum hprod
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hne : ρ - ρ' ≠ 0 := by
      intro h
      have e : ρ = ρ' := sub_eq_zero.mp h
      subst e
      have : s ^ 2 = 4 := by rw [← hsum]; linear_combination 4 * hprod
      rw [hs2] at this; norm_num at this
    rw [(OMA.powdiff ρ ρ' hprod (k - 1)).1, mul_div_cancel_right₀ _ hne, hsum]
    have t0 : OMA.useq s 0 = 0 := rfl
    have t1 : OMA.useq s 1 = 1 := rfl
    have t2 : OMA.useq s 2 = s := by
      rw [show OMA.useq s 2 = s * OMA.useq s 1 - OMA.useq s 0 from rfl, t1, t0]; ring
    have t3 : OMA.useq s 3 = 0 := by
      rw [show OMA.useq s 3 = s * OMA.useq s 2 - OMA.useq s 1 from rfl, t2, t1]
      linear_combination hs2
    have t4 : OMA.useq s 4 = -s := by
      rw [show OMA.useq s 4 = s * OMA.useq s 3 - OMA.useq s 2 from rfl, t3, t2]; ring
    have t5 : OMA.useq s 5 = -1 := by
      rw [show OMA.useq s 5 = s * OMA.useq s 4 - OMA.useq s 3 from rfl, t4, t3]
      linear_combination -hs2
    have t6 : OMA.useq s 6 = 0 := by
      rw [show OMA.useq s 6 = s * OMA.useq s 5 - OMA.useq s 4 from rfl, t5, t4]; ring
    have t7 : OMA.useq s (6 + 1) = 1 := by
      rw [show OMA.useq s (6 + 1) = s * OMA.useq s 6 - OMA.useq s 5 from rfl, t6, t5]; ring
    rw [OMA.umod s 6 t6 t7]
    obtain ⟨m, hm⟩ := hev
    have hc : ((k - 1) % 6 = 1 ∧ k % 6 = 2) ∨ ((k - 1) % 6 = 3 ∧ k % 6 = 4) ∨
        ((k - 1) % 6 = 5 ∧ k % 6 = 0) := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> simp [h2, t1, t3, t5]
  · intro k hk hev s hs ρ ρ' hsum hprod
    have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl
      · exact hsq
      · rw [neg_sq]; exact hsq
    have hne : ρ - ρ' ≠ 0 := by
      intro h
      have e : ρ = ρ' := sub_eq_zero.mp h
      subst e
      have : s ^ 2 = 4 := by rw [← hsum]; linear_combination 4 * hprod
      rw [hs2] at this; norm_num at this
    rw [(OMA.powdiff ρ ρ' hprod (k - 1)).1, mul_div_cancel_right₀ _ hne, hsum]
    have t0 : OMA.useq s 0 = 0 := rfl
    have t1 : OMA.useq s 1 = 1 := rfl
    have t2 : OMA.useq s 2 = s := by
      rw [show OMA.useq s 2 = s * OMA.useq s 1 - OMA.useq s 0 from rfl, t1, t0]; ring
    have t3 : OMA.useq s 3 = 1 := by
      rw [show OMA.useq s 3 = s * OMA.useq s 2 - OMA.useq s 1 from rfl, t2, t1]
      linear_combination hs2
    have t4 : OMA.useq s 4 = 0 := by
      rw [show OMA.useq s 4 = s * OMA.useq s 3 - OMA.useq s 2 from rfl, t3, t2]; ring
    have t5 : OMA.useq s 5 = -1 := by
      rw [show OMA.useq s 5 = s * OMA.useq s 4 - OMA.useq s 3 from rfl, t4, t3]; ring
    have t6 : OMA.useq s 6 = -s := by
      rw [show OMA.useq s 6 = s * OMA.useq s 5 - OMA.useq s 4 from rfl, t5, t4]; ring
    have t7 : OMA.useq s 7 = -1 := by
      rw [show OMA.useq s 7 = s * OMA.useq s 6 - OMA.useq s 5 from rfl, t6, t5]
      linear_combination -hs2
    have t8 : OMA.useq s 8 = 0 := by
      rw [show OMA.useq s 8 = s * OMA.useq s 7 - OMA.useq s 6 from rfl, t7, t6]; ring
    have t9 : OMA.useq s (8 + 1) = 1 := by
      rw [show OMA.useq s (8 + 1) = s * OMA.useq s 8 - OMA.useq s 7 from rfl, t8, t7]; ring
    rw [OMA.umod s 8 t8 t9]
    obtain ⟨m, hm⟩ := hev
    have hc : ((k - 1) % 8 = 1 ∧ k % 8 = 2) ∨ ((k - 1) % 8 = 3 ∧ k % 8 = 4) ∨
        ((k - 1) % 8 = 5 ∧ k % 8 = 6) ∨ ((k - 1) % 8 = 7 ∧ k % 8 = 0) := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
      simp [h2, t1, t3, t5, t7]
  · intro k hk hev s hs ρ ρ' hsum hprod
    have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl
      · exact hsq
      · rw [neg_sq]; exact hsq
    have hne : ρ - ρ' ≠ 0 := by
      intro h
      have e : ρ = ρ' := sub_eq_zero.mp h
      subst e
      have : s ^ 2 = 4 := by rw [← hsum]; linear_combination 4 * hprod
      rw [hs2] at this; norm_num at this
    rw [(OMA.powdiff ρ ρ' hprod (k - 1)).1, mul_div_cancel_right₀ _ hne, hsum]
    have t0 : OMA.useq s 0 = 0 := rfl
    have t1 : OMA.useq s 1 = 1 := rfl
    have t2 : OMA.useq s 2 = s := by
      rw [show OMA.useq s 2 = s * OMA.useq s 1 - OMA.useq s 0 from rfl, t1, t0]; ring
    have t3 : OMA.useq s 3 = 2 := by
      rw [show OMA.useq s 3 = s * OMA.useq s 2 - OMA.useq s 1 from rfl, t2, t1]
      linear_combination hs2
    have t4 : OMA.useq s 4 = s := by
      rw [show OMA.useq s 4 = s * OMA.useq s 3 - OMA.useq s 2 from rfl, t3, t2]; ring
    have t5 : OMA.useq s 5 = 1 := by
      rw [show OMA.useq s 5 = s * OMA.useq s 4 - OMA.useq s 3 from rfl, t4, t3]
      linear_combination hs2
    have t6 : OMA.useq s 6 = 0 := by
      rw [show OMA.useq s 6 = s * OMA.useq s 5 - OMA.useq s 4 from rfl, t5, t4]; ring
    have t7 : OMA.useq s 7 = -1 := by
      rw [show OMA.useq s 7 = s * OMA.useq s 6 - OMA.useq s 5 from rfl, t6, t5]; ring
    have t8 : OMA.useq s 8 = -s := by
      rw [show OMA.useq s 8 = s * OMA.useq s 7 - OMA.useq s 6 from rfl, t7, t6]; ring
    have t9 : OMA.useq s 9 = -2 := by
      rw [show OMA.useq s 9 = s * OMA.useq s 8 - OMA.useq s 7 from rfl, t8, t7]
      linear_combination -hs2
    have t10 : OMA.useq s 10 = -s := by
      rw [show OMA.useq s 10 = s * OMA.useq s 9 - OMA.useq s 8 from rfl, t9, t8]; ring
    have t11 : OMA.useq s 11 = -1 := by
      rw [show OMA.useq s 11 = s * OMA.useq s 10 - OMA.useq s 9 from rfl, t10, t9]
      linear_combination -hs2
    have t12 : OMA.useq s 12 = 0 := by
      rw [show OMA.useq s 12 = s * OMA.useq s 11 - OMA.useq s 10 from rfl, t11, t10]; ring
    have t13 : OMA.useq s (12 + 1) = 1 := by
      rw [show OMA.useq s (12 + 1) = s * OMA.useq s 12 - OMA.useq s 11 from rfl, t12, t11]; ring
    rw [OMA.umod s 12 t12 t13]
    obtain ⟨m, hm⟩ := hev
    have hc : ((k - 1) % 12 = 1 ∧ k % 12 = 2) ∨ ((k - 1) % 12 = 3 ∧ k % 12 = 4) ∨
        ((k - 1) % 12 = 5 ∧ k % 12 = 6) ∨ ((k - 1) % 12 = 7 ∧ k % 12 = 8) ∨
        ((k - 1) % 12 = 9 ∧ k % 12 = 10) ∨ ((k - 1) % 12 = 11 ∧ k % 12 = 0) := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1] <;> simp [h2, t1, t3, t5, t7, t9, t11]
