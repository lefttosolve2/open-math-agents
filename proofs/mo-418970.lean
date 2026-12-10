import OMAStatements.S_mo_418970
import Mathlib

open OMA.S_mo_418970

namespace OMA.P_mo_418970

theorem dt (p : PolyD) (n : Nat) : actDT p n = ((n + 1 : Nat) : ℚ) * p n := rfl

theorem td (p : PolyD) (n : Nat) : actTD p n = (n : ℚ) * p n := by
  cases n <;> simp [actTD, actD, actT]

theorem tdpre (q : PolyD) (hq : FinSupp q) (h0 : q 0 = 0) :
    ∃ p : PolyD, FinSupp p ∧ actTD p = q := by
  refine ⟨fun n => q n / (n : ℚ), ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hq
    exact ⟨N, fun j hj => by simp [hN j hj]⟩
  · funext n
    rw [td]
    cases n with
    | zero => simp [h0]
    | succ n =>
      have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
      change ((n + 1 : Nat) : ℚ) * (q (n + 1) / ((n + 1 : Nat) : ℚ)) = q (n + 1)
      field_simp

end OMA.P_mo_418970

open OMA.P_mo_418970

theorem OMA.solution : type_of% @OMA.S_mo_418970.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨dt, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨td, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w i j
    cases i <;> cases j <;> simp [mulT, mulD, Nat.cast_succ] <;> ring
  · intro w hw
    unfold inLeftIdealT at hw
    constructor
    · intro j
      cases j <;> simp [mulD, hw]
    · intro j
      simp [mulT, hw]
  · intro w j
    cases j <;> simp [modT, mulT, mulD, actD, actT]
  · intro p hp
    obtain ⟨N, hN⟩ := hp
    exact ⟨N, fun j hj => by rw [dt, hN j hj, mul_zero]⟩
  · intro p h
    funext n
    have he := congrFun h n
    rw [dt, zeroPoly] at he
    have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp he).resolve_left hn
  · intro q hq
    refine ⟨fun n => q n / ((n + 1 : Nat) : ℚ), ?_, ?_⟩
    · obtain ⟨N, hN⟩ := hq
      exact ⟨N, fun j hj => by simp [hN j hj]⟩
    · funext n
      rw [dt]
      have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
      change ((n + 1 : Nat) : ℚ) * (q n / ((n + 1 : Nat) : ℚ)) = q n
      field_simp
  · intro f hf
    obtain ⟨N, hN⟩ := hf
    refine ⟨N+1, fun k hk => hN (k-1) ?_⟩
    rcases hk with hk | hk
    · left; omega
    · right; omega
  · intro f g h
    funext k
    have he := congrFun h (k + 1)
    simpa [laurentMulT] using he
  · intro g hg
    obtain ⟨N, hN⟩ := hg
    refine ⟨fun k => g (k+1), ⟨N+1, ?_⟩, ?_⟩
    · intro k hk
      apply hN
      rcases hk with hk | hk
      · left; omega
      · right; omega
    · funext k
      simp [laurentMulT]
  · intro p hp
    obtain ⟨N, hN⟩ := hp
    exact ⟨N, fun j hj => by rw [td, hN j hj, mul_zero]⟩
  · intro p
    constructor
    · rintro ⟨_, h⟩
      refine ⟨p 0, ?_⟩
      funext n
      cases n with
      | zero => simp [constPoly]
      | succ n =>
        have he := congrFun h (n+1)
        rw [td, zeroPoly] at he
        have hn : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
        simpa [constPoly] using (mul_eq_zero.mp he).resolve_left hn
    · rintro ⟨c, rfl⟩
      constructor
      · refine ⟨1, fun j hj => ?_⟩
        have hne : j ≠ 0 := by omega
        simp [constPoly, hne]
      · funext n
        rw [td]
        cases n <;> simp [constPoly, zeroPoly]
  · intro c1 c2 h
    simpa [constPoly] using congrFun h 0
  · intro h
    have he := congrFun h 0
    norm_num [constPoly, zeroPoly] at he
  · intro q hq
    constructor
    · rintro ⟨p, _, h⟩
      have he := congrFun h 0
      rw [td] at he
      simpa using he.symm
    · exact tdpre q hq
  · rintro ⟨p, _, h⟩
    have he := congrFun h 0
    rw [td] at he
    norm_num [constPoly] at he
  · intro q hq
    let r : PolyD := fun n => q n - constPoly (q 0) n
    have hr : FinSupp r := by
      obtain ⟨N, hN⟩ := hq
      refine ⟨N+1, fun j hj => ?_⟩
      have hne : j ≠ 0 := by omega
      simp [r, constPoly, hne, hN j (by omega)]
    have h0 : r 0 = 0 := by simp [r, constPoly]
    obtain ⟨p, hp, he⟩ := tdpre r hr h0
    refine ⟨p, hp, ?_⟩
    rw [he]
    funext n
    simp [addPoly, r]
