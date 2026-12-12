import OMAStatements.S_mo_424850
import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation

open OMA.S_mo_424850

namespace OMA.P_mo_424850

theorem eq_zero_of_sq_nonpos (x : ℤ) (h : x ^ 2 ≤ 0) : x = 0 := by
  by_contra hn
  exact (not_lt_of_ge h) (by simpa only [pow_two] using mul_self_pos.mpr hn)

theorem pair_positive (v : Fin 6 → ℤ) (hv : ∃ i, v i ≠ 0) :
    0 < e6Pair v v := by
  let a := 2 * v 0 - v 2
  let b := 2 * v 1 - v 3
  let c := 3 * v 2 - 2 * v 3
  let d := v 3
  let e := 3 * v 4 - 2 * v 3
  let f := 2 * v 5 - v 4
  have hs : 6 * e6Pair v v = 3 * a ^ 2 + 3 * b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + 3 * f ^ 2 := by
    dsimp [e6Pair, a, b, c, d, e, f]
    ring
  by_contra! hn
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have he := sq_nonneg e
  have hf := sq_nonneg f
  replace ha : a = 0 := eq_zero_of_sq_nonpos a (by linarith only [hs, hn, ha, hb, hc, hd, he, hf])
  have zb : b = 0 := eq_zero_of_sq_nonpos b (by linarith only [hs, hn, hb, hc, hd, he, hf, congrArg (fun x : ℤ => x ^ 2) ha])
  have zc : c = 0 := eq_zero_of_sq_nonpos c (by linarith only [hs, hn, hb, hc, hd, he, hf, congrArg (fun x : ℤ => x ^ 2) ha])
  have zd : d = 0 := eq_zero_of_sq_nonpos d (by linarith only [hs, hn, hb, hc, hd, he, hf, congrArg (fun x : ℤ => x ^ 2) ha])
  have ze : e = 0 := eq_zero_of_sq_nonpos e (by linarith only [hs, hn, hb, hc, hd, he, hf, congrArg (fun x : ℤ => x ^ 2) ha])
  have zf : f = 0 := eq_zero_of_sq_nonpos f (by linarith only [hs, hn, hb, hc, hd, he, hf, congrArg (fun x : ℤ => x ^ 2) ha])
  dsimp [a, b, c, d, e, f] at ha zb zc zd ze zf
  obtain ⟨i, hi⟩ := hv
  apply hi
  fin_cases i
  · change v 0 = 0
    omega
  · change v 1 = 0
    omega
  · change v 2 = 0
    omega
  · change v 3 = 0
    omega
  · change v 4 = 0
    omega
  · change v 5 = 0
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem reflection (k : Fin 6) (u v : Fin 6 → ℤ) :
    e6Refl k (e6Refl k u) = u ∧ e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
  constructor
  · funext i
    fin_cases k <;> fin_cases i <;> norm_num [e6Refl, e6Pair, simpleRoot, Fin.ext_iff] <;> ring
  · fin_cases k <;> norm_num [e6Refl, e6Pair, simpleRoot, Fin.ext_iff] <;> ring

theorem word_preserves (w : List (Fin 6)) (u v : Fin 6 → ℤ) :
    e6Pair (applyWeylWord w u) (applyWeylWord w v) = e6Pair u v := by
  induction w generalizing u v with
  | nil => rfl
  | cons k w ih =>
    simp only [applyWeylWord, ih, (reflection k u v).2]

theorem span_three (v : Fin 6 → ℤ) (hv : inIntSpan6 basisA2x3 v) : 3 ∣ v 3 := by
  obtain ⟨c, rfl⟩ := hv
  refine ⟨-c 5, ?_⟩
  norm_num [intComb6, basisA2x3, simpleRoot, e6Alpha0, e6HighestRoot, Fin.ext_iff] <;> ring

theorem span_two (v : Fin 6 → ℤ) (hv : inIntSpan6 basisA5xA1Del2 v) : 2 ∣ v 1 := by
  obtain ⟨c, rfl⟩ := hv
  refine ⟨-c 5, ?_⟩
  norm_num [intComb6, basisA5xA1Del2, simpleRoot, e6Alpha0, e6HighestRoot, Fin.ext_iff] <;> ring

def conjugacyWord : List (Fin 6) := [1, 3, 2, 4, 3, 1, 5, 4, 3, 2]

def conjugacyCoeff : Fin 6 → Fin 6 → ℤ :=
  ![![-1, -1, -1, -1, -1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1]]

set_option maxHeartbeats 3000000 in
theorem conjugacy_forward (i : Fin 6) :
    inIntSpan6 basisA5xA1Del3 (applyWeylWord conjugacyWord (basisA5xA1Del2 i)) := by
  refine ⟨conjugacyCoeff i, ?_⟩
  funext j
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem conjugacy_backward (i : Fin 6) :
    inIntSpan6 basisA5xA1Del2 (applyWeylWord conjugacyWord.reverse (basisA5xA1Del3 i)) := by
  refine ⟨conjugacyCoeff i, ?_⟩
  funext j
  fin_cases i <;> fin_cases j <;> decide +kernel

end OMA.P_mo_424850

open OMA.P_mo_424850

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_424850.main := by
  refine ⟨⟨?_, ?_, pair_positive, reflection, ?_, ?_, ?_⟩,
    ⟨?_, span_three, ?_, ?_, span_two, ?_⟩,
    ⟨?_, conjugacyWord, word_preserves conjugacyWord, conjugacy_forward, conjugacy_backward⟩,
    ⟨?_, ?_, ?_⟩⟩
  · intro u v
    unfold e6Pair
    ring
  · decide +kernel
  · decide +kernel
  · refine ⟨[2, 3, 1, 4, 3, 2, 5, 4, 3, 1], ?_⟩
    funext i
    fin_cases i <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · intro h
    have hdiv := span_three _ h
    change 3 ∣ (1 : ℤ) at hdiv
    omega
  · decide +kernel
  · intro h
    have hdiv := span_two _ h
    change 2 ∣ (1 : ℤ) at hdiv
    omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
