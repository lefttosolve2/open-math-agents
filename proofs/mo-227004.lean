import OMAStatements.S_mo_227004
import Mathlib

-- Problem: mo-227004
-- Upstream: https://mathoverflow.net/questions/227004
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_227004
open OMA.S_mo_227004

theorem rigid {A B : Type*} [AddCommGroup A] [AddCommGroup B] (j : A →+ B)
    (ht : IsTorsionFreeGroup B) (hq : IsRationalEquiv j)
    (s : B →+ A) (hs : ∀ x, s (j x) = x) : Function.Bijective j := by
  refine ⟨hq.1, fun y => ⟨s y, sub_eq_zero.mp ?_⟩⟩
  obtain ⟨k, hk, x, hx⟩ := hq.2 y
  apply ht k _ hk
  rw [smul_sub, ← map_nsmul, ← map_nsmul, hx, hs, sub_self]

end OMA.Aux_mo_227004

open OMA.S_mo_227004 OMA.Aux_mo_227004

theorem OMA.solution : type_of% @OMA.S_mo_227004.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R inst n m a b ha hb
    constructor
    · simp [karDirectSum, Matrix.fromBlocks_multiply, ha, hb]
    have h : a * karCompl a = 0 := by simp [karCompl, mul_sub, ha]
    refine ⟨?_, h, ?_, ?_⟩
    · rw [show karCompl a * karCompl a = karCompl a - a * karCompl a by
            exact (sub_mul (1 : Matrix (Fin n) (Fin n) R) a (karCompl a)).trans
              (by rw [one_mul]), h, sub_zero]
    · simp [karCompl, sub_mul, ha]
    · simp [karCompl, sub_eq_add_neg, add_comm]
  · intro A B ia ib j
    exact rigid j
  intro R M N im in' am an hm hn f hf _hi hb
  have right (s : ∀ i, N i →+ M i) (hs : ∀ i x, s i (f i x) = x)
      (i : ℕ) (hi : 1 ≤ i) (y : N i) : f i (s i y) = y := by
    obtain ⟨x, rfl⟩ := (hb i hi).2 y
    rw [hs]
  refine ⟨right, ?_, ?_⟩
  · intro ht hq s hs i
    cases i with
    | zero => exact rigid (f 0) ht hq (s 0) (hs 0)
    | succ i => exact hb _ (Nat.succ_pos i)
  intro t ht he
  constructor
  · rintro ⟨s, h0, hs, ha⟩ i hi r y hy
    calc
      an i 0 r y = f (i + 0) (s (i + 0) (an i 0 r y)) :=
        (right s hs (i + 0) hi _).symm
      _ = 0 := by rw [ha, h0, hy, hm, map_zero]
  intro hk
  let s : ∀ i, N i →+ M i
    | 0 => t
    | i + 1 => (AddEquiv.ofBijective (f (i + 1)) (hb _ (Nat.succ_pos i))).symm.toAddMonoidHom
  have hs : ∀ i x, s i (f i x) = x := by
    intro i x
    cases i with
    | zero => exact ht x
    | succ i => exact (AddEquiv.ofBijective (f (i + 1)) (hb _ (Nat.succ_pos i))).symm_apply_apply x
  refine ⟨s, rfl, hs, ?_⟩
  intro i j r y
  cases j with
  | succ j =>
    obtain ⟨x, rfl⟩ := (hb _ (Nat.succ_pos j)).2 y
    rw [← hf]
    exact (hs _ _).trans (congrArg (am i (j+1) r) (hs _ x).symm)
  | zero =>
    cases i with
    | zero => exact he r y
    | succ i =>
      have hz := hk (i + 1) (Nat.succ_pos i) r (y - f 0 (t y))
        (by rw [map_sub, ht, sub_self])
      have eq : an (i + 1) 0 r y = an (i + 1) 0 r (f 0 (t y)) := by
        calc
          _ = an (i + 1) 0 r ((y - f 0 (t y)) + f 0 (t y)) := by rw [sub_add_cancel]
          _ = _ := by rw [hn, hz, zero_add]
      rw [eq, ← hf]
      exact hs _ (am (i+1) 0 r (t y))
