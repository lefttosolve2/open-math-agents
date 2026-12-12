import OMAStatements.S_mo_375366
import Mathlib
open OMA.S_mo_375366

theorem OMA.S_mo_375366.nef_aux (n : ℕ) (hn : n ≤ 7) (a c0 : ℤ) (c : Fin n → ℤ)
    (h1 : a * a - (c0 * c0 + ∑ i, c i * c i) = -1)
    (h2 : 3 * a - (1 * c0 + ∑ i, 1 * c i) = 1) : 0 ≤ a - c0 := by
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := c)
  simp only [Finset.card_univ, Fintype.card_fin] at cs
  simp only [one_mul] at h2
  have hq : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
  have hsq : ∑ i, c i * c i = ∑ i, c i ^ 2 := by simp [sq]
  rw [hsq] at h1
  have hn' : ((n : ℕ) : ℤ) ≤ 7 := by exact_mod_cast hn
  have cs7 : (∑ i, c i) ^ 2 ≤ 7 * ∑ i, c i ^ 2 :=
    le_trans cs (mul_le_mul_of_nonneg_right hn' hq)
  by_contra hlt
  push Not at hlt
  have hs : ∑ i, c i = 3 * a - 1 - c0 := by linarith
  have hs2 : ∑ i, c i ^ 2 = a * a + 1 - c0 * c0 := by linarith
  rw [hs, hs2] at cs7
  nlinarith [sq_nonneg (2 * a - 1 - c0), sq_nonneg (a + c0), sq_nonneg (c0 - a - 1),
    mul_nonneg (show (0:ℤ) ≤ c0 - a - 1 by linarith) (show (0:ℤ) ≤ c0 - a - 1 by linarith)]

/-- Case analysis on the del Pezzo type; conic class H - E₁ on blow-ups, nef via Cauchy–Schwarz. -/
theorem OMA.solution : type_of% @OMA.S_mo_375366.main := by
  refine ⟨fun S => ?_, ⟨?_, ?_, ?_⟩, fun S => ?_⟩
  · cases S with
    | P2 =>
      refine ⟨by simp [inter, antiCan, delPezzoDeg], fun D => ⟨inter .P2 D D, rfl⟩,
        fun D => ⟨D, by simp [inter, antiCan, antiCanDiv]⟩, ⟨(1 : ℤ), by simp [inter, antiCan, antiCanDiv]⟩⟩
    | P1xP1 =>
      refine ⟨by simp [inter, antiCan, delPezzoDeg], fun D => ⟨inter .P1xP1 D D, rfl⟩,
        fun D => ?_, ⟨((1 : ℤ), (0 : ℤ)), by simp [inter, antiCan, antiCanDiv]⟩⟩
      obtain ⟨a, b⟩ := D
      exact ⟨b + a, by simp only [inter, antiCan, antiCanDiv]; ring⟩
    | Bl r h1 h8 =>
      refine ⟨by simp [inter, antiCan, delPezzoDeg], fun D => ⟨inter _ D D, rfl⟩,
        fun D => ⟨inter _ (antiCan _) D, by simp [antiCanDiv]⟩, ?_⟩
      obtain _ | n := r
      · omega
      refine ⟨((0 : ℤ), fun i => if i = 0 then -1 else 0), ?_⟩
      simp [inter, antiCan, antiCanDiv]
  · intro D; exact ⟨D, by simp [inter, antiCan]⟩
  · rintro ⟨D, hD⟩; simp only [inter, antiCan] at hD; omega
  · intro D hD; simp only [inter, picZero] at hD ⊢; exact mul_self_eq_zero.mp hD
  · cases S with
    | P2 =>
      refine ⟨?_, ?_, ?_⟩
      · simp [antiCanDiv]
      · simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
        intro D hD; simp only [inter, antiCan] at hD; omega
      · simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
        intro F hF hFF; exact absurd (mul_self_eq_zero.mp hFF) hF
    | P1xP1 =>
      refine ⟨by simp [antiCanDiv], ?_, ?_⟩
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        exact ⟨((1 : ℤ), (1 : ℤ)), by simp [inter, antiCan]⟩
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        refine ⟨((1 : ℤ), (0 : ℤ)), by simp [picZero], by simp [inter], by simp [inter, antiCan],
          by simp [k3Inter, inter], by simp [k3Inter, inter, antiCan], ?_⟩
        rintro ⟨a, b⟩ hL _
        simp only [inter] at hL
        have h2 : (2:ℤ) ∣ -1 := ⟨a * b, by linarith⟩
        omega
    | Bl r h1 h8 =>
      obtain _ | n := r
      · omega
      refine ⟨by simp [antiCanDiv], ?_, ?_⟩
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        refine ⟨((0 : ℤ), fun i => if i = 0 then -4 else 0), ?_⟩
        simp [inter, antiCan]
      · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
        refine ⟨((1 : ℤ), fun i => if i = 0 then 1 else 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [picZero]
        · simp [inter]
        · simp [inter, antiCan]
        · simp [k3Inter, inter, Fin.succ_ne_zero]
        · simp [k3Inter, inter, antiCan, Fin.sum_univ_succ, Fin.succ_ne_zero]
        · rintro ⟨a, c⟩ hL1 hL2
          simp only [inter, antiCan, Fin.sum_univ_succ] at hL1 hL2 ⊢
          have := OMA.S_mo_375366.nef_aux n (by omega) a (c 0) (fun i => c i.succ) hL1 hL2
          simpa [Fin.succ_ne_zero] using this
