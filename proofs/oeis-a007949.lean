import OMAStatements.S_oeis_a007949
import Mathlib

/-!
In the prediction through ruler group 36, the word from offset 47433 repeats
with period 5301 three times. The three copies share the same list of 195
whole chunks. Only the first and last chunks need to be split.
-/

namespace CubeAtGroup36

open OMA.S_oeis_a007949

private def initialLengths : List ℕ := (lengths 36).take 1754
private def middleLengths : List ℕ := ((lengths 36).drop 1755).take 195
private def finalLengths : List ℕ := (lengths 36).drop 2343

private def smallValuation (n : ℕ) : ℕ :=
  if 27 ∣ n then 3 else if 9 ∣ n then 2 else if 3 ∣ n then 1 else 0

private theorem valuation_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 36) :
    padicValNat 3 n = smallValuation n := by
  have h₁ : 3 ^ smallValuation n ∣ n := by
    unfold smallValuation
    split_ifs with h27 h9 h3
    · exact h27
    · exact h9
    · exact h3
    · exact one_dvd _
  have h₂ : ¬ 3 ^ (smallValuation n + 1) ∣ n := by
    unfold smallValuation
    split_ifs with h27 h9 h3
    · intro h
      have hle := Nat.le_of_dvd hn h
      change 81 ≤ n at hle
      omega
    · exact h27
    · exact h9
    · exact h3
  have hlo := (Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) hn.ne').mp h₁
  have hhi : ¬ smallValuation n + 1 ≤ padicValNat 3 n := fun h =>
    h₂ ((Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) hn.ne').mpr h)
  omega

private def smallLengths : ℕ → List ℕ
  | 0 => [1, 3, 2, 7, 15, 13]
  | j + 1 => smallLengths j ++ group (smallValuation (j + 1))

private theorem lengths_eq (j : ℕ) (hj : j ≤ 36) : lengths j = smallLengths j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change lengths j ++ group (padicValNat 3 (j + 1)) =
        smallLengths j ++ group (smallValuation (j + 1))
      rw [ih (by omega), valuation_eq _ (by omega) hj]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem chunkCertificate :
    lengths 36 =
      initialLengths ++ [39] ++ middleLengths ++ [7] ++
        middleLengths ++ [7] ++ middleLengths ++ [7] ++ finalLengths := by
  rw [initialLengths, middleLengths, finalLengths, lengths_eq 36 (by decide)]
  decide

private def head7 (w : Word) : List Bool := [w 0, w 1, w 2, w 3]
private def tail7 (w : Word) : List Bool := [w 4, w 5, true]
private def head39 (w : Word) : List Bool := (List.range 36).map w

private theorem split7 (w : Word) : chunk w 7 = head7 w ++ tail7 w := by
  have hr : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  change (List.range 6).map w ++ [true] = _
  rw [hr]
  rfl

private theorem split39 (w : Word) (h4 : w 36 = w 4) (h5 : w 37 = w 5) :
    chunk w 39 = head39 w ++ tail7 w := by
  have hr : List.range 38 = List.range 36 ++ [36, 37] := by decide
  change (List.range 38).map w ++ [true] = _
  rw [hr, List.map_append]
  simp [head39, tail7, h4, h5, List.append_assoc]

private theorem initialBitRelations (w : Word) (h : HasPrefix w (prediction w 0)) :
    w 36 = w 4 ∧ w 37 = w 5 := by
  have h_1 := h 1 (by simp [prediction, lengths, chunk])
  have h_4 := h 4 (by simp [prediction, lengths, chunk])
  have h_5 := h 5 (by simp [prediction, lengths, chunk])
  have h_0 := h 0 (by simp [prediction, lengths, chunk])
  have h_6 := h 6 (by simp [prediction, lengths, chunk])
  have h_7 := h 7 (by simp [prediction, lengths, chunk])
  have h_36 := h 36 (by simp [prediction, lengths, chunk])
  have h_37 := h 37 (by simp [prediction, lengths, chunk])
  change w 1 = false at h_1
  change w 4 = w 1 at h_4
  change w 5 = true at h_5
  change w 0 = false at h_0
  change w 6 = w 0 at h_6
  change w 7 = true at h_7
  change w 36 = w 6 at h_36
  change w 37 = w 7 at h_37
  exact ⟨h_36.trans (h_6.trans (h_0.trans (h_4.trans h_1).symm)),
    h_37.trans (h_7.trans h_5.symm)⟩

theorem contradiction (w : Word) (hw : CubeFree w)
    (h0 : HasPrefix w (prediction w 0)) (h36 : HasPrefix w (prediction w 36)) : False := by
  obtain ⟨h4, h5⟩ := initialBitRelations w h0
  let before := [false, false] ++ initialLengths.flatMap (chunk w) ++ head39 w
  let period := tail7 w ++ middleLengths.flatMap (chunk w) ++ head7 w
  let after := tail7 w ++ finalLengths.flatMap (chunk w)
  have hf : prediction w 36 = (before ++ period ++ period ++ period) ++ after := by
    rw [prediction, chunkCertificate]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      split7, split39 w h4 h5, before, period, after, List.append_assoc]
  apply hw before period (by simp [period, tail7])
  intro i hi
  rw [hf] at h36
  have he := h36 i (by rw [List.length_append]; omega)
  exact he.trans (List.getElem_append_left hi)

end CubeAtGroup36

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a007949.main) := by
  rintro ⟨w, hw, _, hp⟩
  exact CubeAtGroup36.contradiction w hw (hp 0 (by decide)) (hp 36 (by decide))
