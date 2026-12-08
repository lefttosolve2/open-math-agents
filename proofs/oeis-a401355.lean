import OMAStatements.S_oeis_a401355
import Mathlib

theorem Ylog : Real.logb 2 9 - 3 = Real.logb 2 (9 / 8) := by
  rw [Real.logb_div (by norm_num) (by norm_num)]
  have : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]; simp
  rw [this]

theorem Ycont (g g' : GenContFract ℝ) (c : ℝ) (hs : g.s = g'.s) (hh : g.h = g'.h + c) :
    ∀ n, (g.contsAux n).b = (g'.contsAux n).b ∧
      (g.contsAux n).a = (g'.contsAux n).a + c * (g'.contsAux n).b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [GenContFract.contsAux]
    | 1, _ => simp [GenContFract.contsAux, hh]
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      simp only [GenContFract.contsAux, hs]
      cases hx : g'.s.get? n with
      | none => exact h1
      | some gp =>
        simp only [GenContFract.nextConts, GenContFract.nextNum, GenContFract.nextDen]
        refine ⟨by rw [h1.1, h0.1], by rw [h1.2, h0.2]; ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a401355.main := by
  set v := Real.logb 2 9 with hv
  have hv3 : (3 : ℝ) < v ∧ v < 4 := by
    constructor
    · rw [hv, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
    · rw [hv, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have hv' : Real.logb 2 (9 / 8) = v - ((3 : ℕ) : ℝ) := by rw [← Ylog, hv]; norm_num
  have hfr : Int.fract (v - ((3 : ℕ) : ℝ)) = Int.fract v := Int.fract_sub_natCast v 3
  have hS : OMA.S_oeis_a401355.cf9.s = OMA.S_oeis_a401355.cf98.s := by
    unfold OMA.S_oeis_a401355.cf9 OMA.S_oeis_a401355.cf98
    rw [hv']
    apply Stream'.Seq.ext
    intro n
    cases n with
    | zero =>
      have hf0 : Int.fract v ≠ 0 := by
        have : ⌊v⌋ = 3 := by rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
        rw [Int.fract, this]; push_cast; linarith
      have hf1 : (GenContFract.IntFractPair.of (v - ((3 : ℕ) : ℝ))).fr ≠ 0 := by
        show Int.fract _ ≠ 0; rw [hfr]; exact hf0
      have hf2 : (GenContFract.IntFractPair.of v).fr ≠ 0 := hf0
      rw [GenContFract.of_s_head_aux, GenContFract.of_s_head_aux,
        GenContFract.IntFractPair.stream_succ_of_some (GenContFract.IntFractPair.stream_zero _) hf1,
        GenContFract.IntFractPair.stream_succ_of_some (GenContFract.IntFractPair.stream_zero _) hf2]
      rw [show (GenContFract.IntFractPair.of (v - ((3 : ℕ) : ℝ))).fr =
        (GenContFract.IntFractPair.of v).fr from hfr]
    | succ n => rw [GenContFract.of_s_succ, GenContFract.of_s_succ, hfr]
  have hH : OMA.S_oeis_a401355.cf9.h = OMA.S_oeis_a401355.cf98.h + 3 := by
    unfold OMA.S_oeis_a401355.cf9 OMA.S_oeis_a401355.cf98
    rw [GenContFract.of_h_eq_floor, GenContFract.of_h_eq_floor, hv', Int.floor_sub_natCast]
    push_cast; ring
  have hc := Ycont _ _ 3 hS hH
  refine ⟨Ylog, ⟨hS, hH⟩, fun n => ?_, fun n => ?_⟩
  · exact (hc (n + 1)).1.symm
  · unfold OMA.S_oeis_a401355.N OMA.S_oeis_a401355.a
    show ((OMA.S_oeis_a401355.cf9.contsAux (n + 1)).a - 3 * (OMA.S_oeis_a401355.cf9.contsAux (n + 1)).b) /
      (OMA.S_oeis_a401355.cf9.contsAux (n + 1)).b =
      (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).a / (OMA.S_oeis_a401355.cf98.contsAux (n + 1)).b
    rw [(hc (n + 1)).2, (hc (n + 1)).1]
    ring
