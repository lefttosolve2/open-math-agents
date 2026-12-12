import OMAReductions.R_oeis_a004000_R3_H3_R1

/-!
Check monotone lists of nonzero decimal digits recursively, without constructing
the intervening natural numbers. The accepted orbits reach an explicit growing
word or one checked periodic point. Each distinct six-step transition is checked once.
-/

namespace A004000ResidueOne

open OMA.S_oeis_a004000

private def single (m : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 (m + rev m)).insertionSort (· ≤ ·)).reverse

private theorem single_eq : single = rats := by
  funext m
  unfold single rats sortDigits
  rw [List.mergeSort_eq_insertionSort]

private def step (m : ℕ) : ℕ := single (single (single (single (single (single m)))))

private theorem step_eq : step = rats^[6] := by
  funext m
  simp only [step, single_eq, Function.iterate_succ_apply', Function.iterate_zero_apply]

private def growingWord : ℕ := Nat.ofDigits 10
  ([4, 4, 4, 4] ++ (List.replicate (3 * 0 + 4) 3 ++ [3, 3, 2, 1]))

private def anchor (m : ℕ) : Bool := decide (m = growingWord ∨ m = 16777)

private def Reaches (m : ℕ) : Prop :=
  (∃ i t : ℕ, (rats^[6])^[i] m = Nat.ofDigits 10
    ([4, 4, 4, 4] ++ (List.replicate (3 * t + 4) 3 ++ [3, 3, 2, 1]))) ∨
    (∃ i p : ℕ, 0 < p ∧ (rats^[6])^[i + p] m = (rats^[6])^[i] m)

set_option maxRecDepth 16000 in
private theorem anchor_reaches {m : ℕ} (h : anchor m = true) : Reaches m := by
  have ho : m = growingWord ∨ m = 16777 := of_decide_eq_true h
  rcases ho with rfl | rfl
  · exact Or.inl ⟨0, 0, rfl⟩
  · apply Or.inr
    rw [← step_eq]
    exact ⟨0, 3, by decide, by decide⟩

private theorem prepend {m next : ℕ} (h : step m = next) (hr : Reaches next) : Reaches m := by
  have hs : (rats^[6]) m = next := by rw [← step_eq]; exact h
  rcases hr with ⟨i, t, he⟩ | ⟨i, p, hp, he⟩
  · rw [← hs, ← Function.iterate_succ_apply] at he
    exact Or.inl ⟨i + 1, t, he⟩
  · rw [← hs, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at he
    exact Or.inr ⟨i + 1, p, hp, by simpa only [Nat.add_right_comm] using he⟩

private theorem reaches_cons {m : ℕ} {l : List ℕ} (hm : Reaches m)
    (hl : ∀ x ∈ l, Reaches x) : ∀ x ∈ m :: l, Reaches x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact hl x hx

private def wordsCheck (test : List ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => test []
  | n + 1, hi => (List.range hi).all fun d =>
    wordsCheck (fun tail => test ((d + 1) :: tail)) n (d + 1)

private theorem wordsCheck_sound {l : List ℕ} {hi : ℕ} {test : List ℕ → Bool}
    (hs : l.SortedGE) (hd : ∀ x ∈ l, 0 < x ∧ x ≤ hi)
    (hc : wordsCheck test l.length hi = true) : test l = true := by
  induction l generalizing hi test with
  | nil => exact hc
  | cons d l ih =>
    have hpair := List.pairwise_cons.mp hs.pairwise
    have hdi := hd d (by simp)
    have he : d - 1 + 1 = d := by omega
    simp only [List.length_cons, wordsCheck, List.all_eq_true] at hc
    have hn := hc (d - 1) (List.mem_range.mpr (by omega))
    rw [he] at hn
    exact ih hpair.2.sortedGE
      (fun x hx => ⟨(hd x (List.mem_cons_of_mem _ hx)).1, hpair.1 x hx⟩) hn

private def checkWord (starts : List ℕ) (l : List ℕ) : Bool :=
  if l.sum % 9 = 1 then starts.contains (Nat.ofDigits 10 l) else true

private theorem orbit_16777 : Reaches 16777 := anchor_reaches (m := 16777) (by decide)
private theorem orbit_123333334444 : Reaches 123333334444 := anchor_reaches (m := 123333334444) (by decide)
private theorem orbit_133333444 : Reaches 133333444 :=
  prepend (m := 133333444) (next := 123333334444) (by decide) orbit_123333334444
private theorem orbit_133345 : Reaches 133345 :=
  prepend (m := 133345) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_145 : Reaches 145 :=
  prepend (m := 145) (next := 133345) (by decide) orbit_133345
private theorem orbit_1 : Reaches 1 :=
  prepend (m := 1) (next := 145) (by decide) orbit_145
private theorem orbit_123334444 : Reaches 123334444 :=
  prepend (m := 123334444) (next := 123333334444) (by decide) orbit_123333334444
private theorem orbit_133444 : Reaches 133444 :=
  prepend (m := 133444) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_289 : Reaches 289 :=
  prepend (m := 289) (next := 133444) (by decide) orbit_133444
private theorem orbit_19 : Reaches 19 :=
  prepend (m := 19) (next := 289) (by decide) orbit_289
private theorem orbit_28 : Reaches 28 :=
  prepend (m := 28) (next := 289) (by decide) orbit_289
private theorem orbit_37 : Reaches 37 :=
  prepend (m := 37) (next := 289) (by decide) orbit_289
private theorem orbit_46 : Reaches 46 :=
  prepend (m := 46) (next := 289) (by decide) orbit_289
private theorem orbit_55 : Reaches 55 :=
  prepend (m := 55) (next := 289) (by decide) orbit_289
private theorem orbit_2233 : Reaches 2233 :=
  prepend (m := 2233) (next := 16777) (by decide) orbit_16777
private theorem orbit_118 : Reaches 118 :=
  prepend (m := 118) (next := 2233) (by decide) orbit_2233
private theorem orbit_388 : Reaches 388 :=
  prepend (m := 388) (next := 133444) (by decide) orbit_133444
private theorem orbit_478 : Reaches 478 :=
  prepend (m := 478) (next := 133444) (by decide) orbit_133444
private theorem orbit_568 : Reaches 568 :=
  prepend (m := 568) (next := 133444) (by decide) orbit_133444
private theorem orbit_127 : Reaches 127 :=
  prepend (m := 127) (next := 133345) (by decide) orbit_133345
private theorem orbit_577 : Reaches 577 :=
  prepend (m := 577) (next := 133444) (by decide) orbit_133444
private theorem orbit_667 : Reaches 667 :=
  prepend (m := 667) (next := 133444) (by decide) orbit_133444
private theorem orbit_136 : Reaches 136 :=
  prepend (m := 136) (next := 133345) (by decide) orbit_133345
private theorem orbit_226 : Reaches 226 :=
  prepend (m := 226) (next := 133345) (by decide) orbit_133345
private theorem orbit_235 : Reaches 235 :=
  prepend (m := 235) (next := 133345) (by decide) orbit_133345
private theorem orbit_199 : Reaches 199 :=
  prepend (m := 199) (next := 289) (by decide) orbit_289
private theorem orbit_379 : Reaches 379 :=
  prepend (m := 379) (next := 133444) (by decide) orbit_133444
private theorem orbit_469 : Reaches 469 :=
  prepend (m := 469) (next := 133444) (by decide) orbit_133444
private theorem orbit_559 : Reaches 559 :=
  prepend (m := 559) (next := 133444) (by decide) orbit_133444
private theorem orbit_244 : Reaches 244 :=
  prepend (m := 244) (next := 133345) (by decide) orbit_133345
private theorem orbit_334 : Reaches 334 :=
  prepend (m := 334) (next := 133345) (by decide) orbit_133345
private theorem orbit_1117 : Reaches 1117 :=
  prepend (m := 1117) (next := 16777) (by decide) orbit_16777
private theorem orbit_1477 : Reaches 1477 :=
  prepend (m := 1477) (next := 16777) (by decide) orbit_16777
private theorem orbit_1567 : Reaches 1567 :=
  prepend (m := 1567) (next := 16777) (by decide) orbit_16777
private theorem orbit_2377 : Reaches 2377 :=
  prepend (m := 2377) (next := 289) (by decide) orbit_289
private theorem orbit_2467 : Reaches 2467 :=
  prepend (m := 2467) (next := 289) (by decide) orbit_289
private theorem orbit_2557 : Reaches 2557 :=
  prepend (m := 2557) (next := 289) (by decide) orbit_289
private theorem orbit_3367 : Reaches 3367 :=
  prepend (m := 3367) (next := 289) (by decide) orbit_289
private theorem orbit_3457 : Reaches 3457 :=
  prepend (m := 3457) (next := 289) (by decide) orbit_289
private theorem orbit_4447 : Reaches 4447 :=
  prepend (m := 4447) (next := 289) (by decide) orbit_289
private theorem orbit_7777 : Reaches 7777 :=
  prepend (m := 7777) (next := 19) (by decide) orbit_19
private theorem orbit_1126 : Reaches 1126 :=
  prepend (m := 1126) (next := 16777) (by decide) orbit_16777
private theorem orbit_1666 : Reaches 1666 :=
  prepend (m := 1666) (next := 16777) (by decide) orbit_16777
private theorem orbit_2566 : Reaches 2566 :=
  prepend (m := 2566) (next := 16777) (by decide) orbit_16777
private theorem orbit_3466 : Reaches 3466 :=
  prepend (m := 3466) (next := 289) (by decide) orbit_289
private theorem orbit_3556 : Reaches 3556 :=
  prepend (m := 3556) (next := 289) (by decide) orbit_289
private theorem orbit_4456 : Reaches 4456 :=
  prepend (m := 4456) (next := 289) (by decide) orbit_289
private theorem orbit_1135 : Reaches 1135 :=
  prepend (m := 1135) (next := 16777) (by decide) orbit_16777
private theorem orbit_1225 : Reaches 1225 :=
  prepend (m := 1225) (next := 16777) (by decide) orbit_16777
private theorem orbit_4555 : Reaches 4555 :=
  prepend (m := 4555) (next := 289) (by decide) orbit_289
private theorem orbit_1144 : Reaches 1144 :=
  prepend (m := 1144) (next := 16777) (by decide) orbit_16777
private theorem orbit_1234 : Reaches 1234 :=
  prepend (m := 1234) (next := 16777) (by decide) orbit_16777
private theorem orbit_2224 : Reaches 2224 :=
  prepend (m := 2224) (next := 16777) (by decide) orbit_16777
private theorem orbit_1189 : Reaches 1189 :=
  prepend (m := 1189) (next := 289) (by decide) orbit_289
private theorem orbit_1279 : Reaches 1279 :=
  prepend (m := 1279) (next := 289) (by decide) orbit_289
private theorem orbit_1369 : Reaches 1369 :=
  prepend (m := 1369) (next := 289) (by decide) orbit_289
private theorem orbit_1459 : Reaches 1459 :=
  prepend (m := 1459) (next := 289) (by decide) orbit_289
private theorem orbit_1999 : Reaches 1999 :=
  prepend (m := 1999) (next := 16777) (by decide) orbit_16777
private theorem orbit_2269 : Reaches 2269 :=
  prepend (m := 2269) (next := 289) (by decide) orbit_289
private theorem orbit_2359 : Reaches 2359 :=
  prepend (m := 2359) (next := 289) (by decide) orbit_289
private theorem orbit_2449 : Reaches 2449 :=
  prepend (m := 2449) (next := 289) (by decide) orbit_289
private theorem orbit_116677 : Reaches 116677 :=
  prepend (m := 116677) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_178888888 : Reaches 178888888 :=
  prepend (m := 178888888) (next := 116677) (by decide) orbit_116677
private theorem orbit_1111222 : Reaches 1111222 :=
  prepend (m := 1111222) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_2899 : Reaches 2899 :=
  prepend (m := 2899) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_3349 : Reaches 3349 :=
  prepend (m := 3349) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_15679 : Reaches 15679 :=
  prepend (m := 15679) (next := 16777) (by decide) orbit_16777
private theorem orbit_3799 : Reaches 3799 :=
  prepend (m := 3799) (next := 15679) (by decide) orbit_15679
private theorem orbit_3889 : Reaches 3889 :=
  prepend (m := 3889) (next := 15679) (by decide) orbit_15679
private theorem orbit_14599 : Reaches 14599 :=
  prepend (m := 14599) (next := 15679) (by decide) orbit_15679
private theorem orbit_11122678 : Reaches 11122678 :=
  prepend (m := 11122678) (next := 14599) (by decide) orbit_14599
private theorem orbit_666668899 : Reaches 666668899 :=
  prepend (m := 666668899) (next := 11122678) (by decide) orbit_11122678
private theorem orbit_667777888 : Reaches 667777888 :=
  prepend (m := 667777888) (next := 666668899) (by decide) orbit_666668899
private theorem orbit_4444444 : Reaches 4444444 :=
  prepend (m := 4444444) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_4699 : Reaches 4699 :=
  prepend (m := 4699) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_4789 : Reaches 4789 :=
  prepend (m := 4789) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_5599 : Reaches 5599 :=
  prepend (m := 5599) (next := 19) (by decide) orbit_19
private theorem orbit_5689 : Reaches 5689 :=
  prepend (m := 5689) (next := 19) (by decide) orbit_19
private theorem orbit_5779 : Reaches 5779 :=
  prepend (m := 5779) (next := 19) (by decide) orbit_19
private theorem orbit_6679 : Reaches 6679 :=
  prepend (m := 6679) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_1288 : Reaches 1288 :=
  prepend (m := 1288) (next := 289) (by decide) orbit_289
private theorem orbit_1378 : Reaches 1378 :=
  prepend (m := 1378) (next := 289) (by decide) orbit_289
private theorem orbit_1468 : Reaches 1468 :=
  prepend (m := 1468) (next := 289) (by decide) orbit_289
private theorem orbit_1558 : Reaches 1558 :=
  prepend (m := 1558) (next := 289) (by decide) orbit_289
private theorem orbit_2278 : Reaches 2278 :=
  prepend (m := 2278) (next := 289) (by decide) orbit_289
private theorem orbit_2368 : Reaches 2368 :=
  prepend (m := 2368) (next := 289) (by decide) orbit_289
private theorem orbit_2458 : Reaches 2458 :=
  prepend (m := 2458) (next := 289) (by decide) orbit_289
private theorem orbit_3358 : Reaches 3358 :=
  prepend (m := 3358) (next := 289) (by decide) orbit_289
private theorem orbit_3448 : Reaches 3448 :=
  prepend (m := 3448) (next := 289) (by decide) orbit_289
private theorem orbit_4888 : Reaches 4888 :=
  prepend (m := 4888) (next := 15679) (by decide) orbit_15679
private theorem orbit_5788 : Reaches 5788 :=
  prepend (m := 5788) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_6688 : Reaches 6688 :=
  prepend (m := 6688) (next := 19) (by decide) orbit_19
private theorem orbit_6778 : Reaches 6778 :=
  prepend (m := 6778) (next := 19) (by decide) orbit_19
private theorem orbit_1333 : Reaches 1333 :=
  prepend (m := 1333) (next := 16777) (by decide) orbit_16777
private theorem orbit_11116 : Reaches 11116 :=
  prepend (m := 11116) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_11566 : Reaches 11566 :=
  prepend (m := 11566) (next := 15679) (by decide) orbit_15679
private theorem orbit_12466 : Reaches 12466 :=
  prepend (m := 12466) (next := 11566) (by decide) orbit_11566
private theorem orbit_12556 : Reaches 12556 :=
  prepend (m := 12556) (next := 15679) (by decide) orbit_15679
private theorem orbit_11123389 : Reaches 11123389 :=
  prepend (m := 11123389) (next := 16777) (by decide) orbit_16777
private theorem orbit_111133 : Reaches 111133 :=
  prepend (m := 111133) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_13366 : Reaches 13366 :=
  prepend (m := 13366) (next := 111133) (by decide) orbit_111133
private theorem orbit_13456 : Reaches 13456 :=
  prepend (m := 13456) (next := 11566) (by decide) orbit_11566
private theorem orbit_14446 : Reaches 14446 :=
  prepend (m := 14446) (next := 11566) (by decide) orbit_11566
private theorem orbit_22366 : Reaches 22366 :=
  prepend (m := 22366) (next := 11566) (by decide) orbit_11566
private theorem orbit_22456 : Reaches 22456 :=
  prepend (m := 22456) (next := 11566) (by decide) orbit_11566
private theorem orbit_23356 : Reaches 23356 :=
  prepend (m := 23356) (next := 11566) (by decide) orbit_11566
private theorem orbit_23446 : Reaches 23446 :=
  prepend (m := 23446) (next := 11566) (by decide) orbit_11566
private theorem orbit_33346 : Reaches 33346 :=
  prepend (m := 33346) (next := 111133) (by decide) orbit_111133
private theorem orbit_46666 : Reaches 46666 :=
  prepend (m := 46666) (next := 16777) (by decide) orbit_16777
private theorem orbit_1122223339 : Reaches 1122223339 :=
  prepend (m := 1122223339) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_4448899 : Reaches 4448899 :=
  prepend (m := 4448899) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_55666 : Reaches 55666 :=
  prepend (m := 55666) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_11125 : Reaches 11125 :=
  prepend (m := 11125) (next := 15679) (by decide) orbit_15679
private theorem orbit_13555 : Reaches 13555 :=
  prepend (m := 13555) (next := 15679) (by decide) orbit_15679
private theorem orbit_14455 : Reaches 14455 :=
  prepend (m := 14455) (next := 11566) (by decide) orbit_11566
private theorem orbit_22555 : Reaches 22555 :=
  prepend (m := 22555) (next := 15679) (by decide) orbit_15679
private theorem orbit_23455 : Reaches 23455 :=
  prepend (m := 23455) (next := 11566) (by decide) orbit_11566
private theorem orbit_24445 : Reaches 24445 :=
  prepend (m := 24445) (next := 11566) (by decide) orbit_11566
private theorem orbit_33355 : Reaches 33355 :=
  prepend (m := 33355) (next := 11566) (by decide) orbit_11566
private theorem orbit_33445 : Reaches 33445 :=
  prepend (m := 33445) (next := 11566) (by decide) orbit_11566
private theorem orbit_11134 : Reaches 11134 :=
  prepend (m := 11134) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_11224 : Reaches 11224 :=
  prepend (m := 11224) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_34444 : Reaches 34444 :=
  prepend (m := 34444) (next := 11566) (by decide) orbit_11566
private theorem orbit_11179 : Reaches 11179 :=
  prepend (m := 11179) (next := 16777) (by decide) orbit_16777
private theorem orbit_11269 : Reaches 11269 :=
  prepend (m := 11269) (next := 2233) (by decide) orbit_2233
private theorem orbit_11359 : Reaches 11359 :=
  prepend (m := 11359) (next := 133444) (by decide) orbit_133444
private theorem orbit_11449 : Reaches 11449 :=
  prepend (m := 11449) (next := 2233) (by decide) orbit_2233
private theorem orbit_11899 : Reaches 11899 :=
  prepend (m := 11899) (next := 16777) (by decide) orbit_16777
private theorem orbit_12259 : Reaches 12259 :=
  prepend (m := 12259) (next := 2233) (by decide) orbit_2233
private theorem orbit_12349 : Reaches 12349 :=
  prepend (m := 12349) (next := 133444) (by decide) orbit_133444
private theorem orbit_12799 : Reaches 12799 :=
  prepend (m := 12799) (next := 14599) (by decide) orbit_14599
private theorem orbit_12889 : Reaches 12889 :=
  prepend (m := 12889) (next := 16777) (by decide) orbit_16777
private theorem orbit_13339 : Reaches 13339 :=
  prepend (m := 13339) (next := 133444) (by decide) orbit_133444
private theorem orbit_13699 : Reaches 13699 :=
  prepend (m := 13699) (next := 16777) (by decide) orbit_16777
private theorem orbit_13789 : Reaches 13789 :=
  prepend (m := 13789) (next := 14599) (by decide) orbit_14599
private theorem orbit_14689 : Reaches 14689 :=
  prepend (m := 14689) (next := 16777) (by decide) orbit_16777
private theorem orbit_14779 : Reaches 14779 :=
  prepend (m := 14779) (next := 14599) (by decide) orbit_14599
private theorem orbit_15589 : Reaches 15589 :=
  prepend (m := 15589) (next := 15679) (by decide) orbit_15679
private theorem orbit_16669 : Reaches 16669 :=
  prepend (m := 16669) (next := 16777) (by decide) orbit_16777
private theorem orbit_19999 : Reaches 19999 :=
  prepend (m := 19999) (next := 16777) (by decide) orbit_16777
private theorem orbit_22249 : Reaches 22249 :=
  prepend (m := 22249) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_22339 : Reaches 22339 :=
  prepend (m := 22339) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_22699 : Reaches 22699 :=
  prepend (m := 22699) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_22789 : Reaches 22789 :=
  prepend (m := 22789) (next := 12349) (by decide) orbit_12349
private theorem orbit_23599 : Reaches 23599 :=
  prepend (m := 23599) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_23689 : Reaches 23689 :=
  prepend (m := 23689) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_23779 : Reaches 23779 :=
  prepend (m := 23779) (next := 12349) (by decide) orbit_12349
private theorem orbit_24499 : Reaches 24499 :=
  prepend (m := 24499) (next := 15679) (by decide) orbit_15679
private theorem orbit_24589 : Reaches 24589 :=
  prepend (m := 24589) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_24679 : Reaches 24679 :=
  prepend (m := 24679) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_25579 : Reaches 25579 :=
  prepend (m := 25579) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_25669 : Reaches 25669 :=
  prepend (m := 25669) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_28999 : Reaches 28999 :=
  prepend (m := 28999) (next := 16777) (by decide) orbit_16777
private theorem orbit_33499 : Reaches 33499 :=
  prepend (m := 33499) (next := 15679) (by decide) orbit_15679
private theorem orbit_33589 : Reaches 33589 :=
  prepend (m := 33589) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_33679 : Reaches 33679 :=
  prepend (m := 33679) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_34489 : Reaches 34489 :=
  prepend (m := 34489) (next := 15679) (by decide) orbit_15679
private theorem orbit_34579 : Reaches 34579 :=
  prepend (m := 34579) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_34669 : Reaches 34669 :=
  prepend (m := 34669) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_35569 : Reaches 35569 :=
  prepend (m := 35569) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_37999 : Reaches 37999 :=
  prepend (m := 37999) (next := 16777) (by decide) orbit_16777
private theorem orbit_38899 : Reaches 38899 :=
  prepend (m := 38899) (next := 16777) (by decide) orbit_16777
private theorem orbit_44479 : Reaches 44479 :=
  prepend (m := 44479) (next := 15679) (by decide) orbit_15679
private theorem orbit_44569 : Reaches 44569 :=
  prepend (m := 44569) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_45559 : Reaches 45559 :=
  prepend (m := 45559) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_46999 : Reaches 46999 :=
  prepend (m := 46999) (next := 16777) (by decide) orbit_16777
private theorem orbit_47899 : Reaches 47899 :=
  prepend (m := 47899) (next := 16777) (by decide) orbit_16777
private theorem orbit_48889 : Reaches 48889 :=
  prepend (m := 48889) (next := 16777) (by decide) orbit_16777
private theorem orbit_55999 : Reaches 55999 :=
  prepend (m := 55999) (next := 16777) (by decide) orbit_16777
private theorem orbit_56899 : Reaches 56899 :=
  prepend (m := 56899) (next := 16777) (by decide) orbit_16777
private theorem orbit_57799 : Reaches 57799 :=
  prepend (m := 57799) (next := 19) (by decide) orbit_19
private theorem orbit_57889 : Reaches 57889 :=
  prepend (m := 57889) (next := 16777) (by decide) orbit_16777
private theorem orbit_66799 : Reaches 66799 :=
  prepend (m := 66799) (next := 1117) (by decide) orbit_1117
private theorem orbit_66889 : Reaches 66889 :=
  prepend (m := 66889) (next := 19) (by decide) orbit_19
private theorem orbit_67789 : Reaches 67789 :=
  prepend (m := 67789) (next := 1117) (by decide) orbit_1117
private theorem orbit_77779 : Reaches 77779 :=
  prepend (m := 77779) (next := 19) (by decide) orbit_19
private theorem orbit_11188 : Reaches 11188 :=
  prepend (m := 11188) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_11278 : Reaches 11278 :=
  prepend (m := 11278) (next := 133345) (by decide) orbit_133345
private theorem orbit_11368 : Reaches 11368 :=
  prepend (m := 11368) (next := 111133) (by decide) orbit_111133
private theorem orbit_11458 : Reaches 11458 :=
  prepend (m := 11458) (next := 11566) (by decide) orbit_11566
private theorem orbit_12268 : Reaches 12268 :=
  prepend (m := 12268) (next := 133345) (by decide) orbit_133345
private theorem orbit_12358 : Reaches 12358 :=
  prepend (m := 12358) (next := 111133) (by decide) orbit_111133
private theorem orbit_12448 : Reaches 12448 :=
  prepend (m := 12448) (next := 11566) (by decide) orbit_11566
private theorem orbit_13348 : Reaches 13348 :=
  prepend (m := 13348) (next := 111133) (by decide) orbit_111133
private theorem orbit_13888 : Reaches 13888 :=
  prepend (m := 13888) (next := 16777) (by decide) orbit_16777
private theorem orbit_14788 : Reaches 14788 :=
  prepend (m := 14788) (next := 19) (by decide) orbit_19
private theorem orbit_15688 : Reaches 15688 :=
  prepend (m := 15688) (next := 19) (by decide) orbit_19
private theorem orbit_15778 : Reaches 15778 :=
  prepend (m := 15778) (next := 19) (by decide) orbit_19
private theorem orbit_16678 : Reaches 16678 :=
  prepend (m := 16678) (next := 19) (by decide) orbit_19
private theorem orbit_22258 : Reaches 22258 :=
  prepend (m := 22258) (next := 2233) (by decide) orbit_2233
private theorem orbit_22348 : Reaches 22348 :=
  prepend (m := 22348) (next := 133444) (by decide) orbit_133444
private theorem orbit_22888 : Reaches 22888 :=
  prepend (m := 22888) (next := 16777) (by decide) orbit_16777
private theorem orbit_23338 : Reaches 23338 :=
  prepend (m := 23338) (next := 133444) (by decide) orbit_133444
private theorem orbit_23788 : Reaches 23788 :=
  prepend (m := 23788) (next := 14599) (by decide) orbit_14599
private theorem orbit_24688 : Reaches 24688 :=
  prepend (m := 24688) (next := 16777) (by decide) orbit_16777
private theorem orbit_24778 : Reaches 24778 :=
  prepend (m := 24778) (next := 14599) (by decide) orbit_14599
private theorem orbit_25588 : Reaches 25588 :=
  prepend (m := 25588) (next := 15679) (by decide) orbit_15679
private theorem orbit_25678 : Reaches 25678 :=
  prepend (m := 25678) (next := 16777) (by decide) orbit_16777
private theorem orbit_26668 : Reaches 26668 :=
  prepend (m := 26668) (next := 16777) (by decide) orbit_16777
private theorem orbit_33688 : Reaches 33688 :=
  prepend (m := 33688) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_33778 : Reaches 33778 :=
  prepend (m := 33778) (next := 12349) (by decide) orbit_12349
private theorem orbit_34588 : Reaches 34588 :=
  prepend (m := 34588) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_34678 : Reaches 34678 :=
  prepend (m := 34678) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_35578 : Reaches 35578 :=
  prepend (m := 35578) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_35668 : Reaches 35668 :=
  prepend (m := 35668) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_44488 : Reaches 44488 :=
  prepend (m := 44488) (next := 15679) (by decide) orbit_15679
private theorem orbit_44578 : Reaches 44578 :=
  prepend (m := 44578) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_44668 : Reaches 44668 :=
  prepend (m := 44668) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_45568 : Reaches 45568 :=
  prepend (m := 45568) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_55558 : Reaches 55558 :=
  prepend (m := 55558) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_58888 : Reaches 58888 :=
  prepend (m := 58888) (next := 16777) (by decide) orbit_16777
private theorem orbit_67888 : Reaches 67888 :=
  prepend (m := 67888) (next := 16777) (by decide) orbit_16777
private theorem orbit_77788 : Reaches 77788 :=
  prepend (m := 77788) (next := 1117) (by decide) orbit_1117
private theorem orbit_11233 : Reaches 11233 :=
  prepend (m := 11233) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_12223 : Reaches 12223 :=
  prepend (m := 12223) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_11377 : Reaches 11377 :=
  prepend (m := 11377) (next := 11566) (by decide) orbit_11566
private theorem orbit_11467 : Reaches 11467 :=
  prepend (m := 11467) (next := 11566) (by decide) orbit_11566
private theorem orbit_11557 : Reaches 11557 :=
  prepend (m := 11557) (next := 15679) (by decide) orbit_15679
private theorem orbit_12277 : Reaches 12277 :=
  prepend (m := 12277) (next := 133345) (by decide) orbit_133345
private theorem orbit_12367 : Reaches 12367 :=
  prepend (m := 12367) (next := 11566) (by decide) orbit_11566
private theorem orbit_12457 : Reaches 12457 :=
  prepend (m := 12457) (next := 11566) (by decide) orbit_11566
private theorem orbit_13357 : Reaches 13357 :=
  prepend (m := 13357) (next := 11566) (by decide) orbit_11566
private theorem orbit_13447 : Reaches 13447 :=
  prepend (m := 13447) (next := 11566) (by decide) orbit_11566
private theorem orbit_22267 : Reaches 22267 :=
  prepend (m := 22267) (next := 133345) (by decide) orbit_133345
private theorem orbit_22357 : Reaches 22357 :=
  prepend (m := 22357) (next := 111133) (by decide) orbit_111133
private theorem orbit_22447 : Reaches 22447 :=
  prepend (m := 22447) (next := 11566) (by decide) orbit_11566
private theorem orbit_23347 : Reaches 23347 :=
  prepend (m := 23347) (next := 111133) (by decide) orbit_111133
private theorem orbit_25777 : Reaches 25777 :=
  prepend (m := 25777) (next := 19) (by decide) orbit_19
private theorem orbit_26677 : Reaches 26677 :=
  prepend (m := 26677) (next := 19) (by decide) orbit_19
private theorem orbit_33337 : Reaches 33337 :=
  prepend (m := 33337) (next := 133444) (by decide) orbit_133444
private theorem orbit_34777 : Reaches 34777 :=
  prepend (m := 34777) (next := 14599) (by decide) orbit_14599
private theorem orbit_35677 : Reaches 35677 :=
  prepend (m := 35677) (next := 16777) (by decide) orbit_16777
private theorem orbit_36667 : Reaches 36667 :=
  prepend (m := 36667) (next := 16777) (by decide) orbit_16777
private theorem orbit_44677 : Reaches 44677 :=
  prepend (m := 44677) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_45577 : Reaches 45577 :=
  prepend (m := 45577) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_45667 : Reaches 45667 :=
  prepend (m := 45667) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_55567 : Reaches 55567 :=
  prepend (m := 55567) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_22222 : Reaches 22222 :=
  prepend (m := 22222) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_12222289 : Reaches 12222289 :=
  prepend (m := 12222289) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_111115 : Reaches 111115 :=
  prepend (m := 111115) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_112555 : Reaches 112555 :=
  prepend (m := 112555) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_113455 : Reaches 113455 :=
  prepend (m := 113455) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_114445 : Reaches 114445 :=
  prepend (m := 114445) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_122455 : Reaches 122455 :=
  prepend (m := 122455) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_123355 : Reaches 123355 :=
  prepend (m := 123355) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_123445 : Reaches 123445 :=
  prepend (m := 123445) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_222355 : Reaches 222355 :=
  prepend (m := 222355) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_222445 : Reaches 222445 :=
  prepend (m := 222445) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_223345 : Reaches 223345 :=
  prepend (m := 223345) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_233335 : Reaches 233335 :=
  prepend (m := 233335) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_355555 : Reaches 355555 :=
  prepend (m := 355555) (next := 289) (by decide) orbit_289
private theorem orbit_445555 : Reaches 445555 :=
  prepend (m := 445555) (next := 16777) (by decide) orbit_16777
private theorem orbit_111124 : Reaches 111124 :=
  prepend (m := 111124) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_124444 : Reaches 124444 :=
  prepend (m := 124444) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_223444 : Reaches 223444 :=
  prepend (m := 223444) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_233344 : Reaches 233344 :=
  prepend (m := 233344) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_333334 : Reaches 333334 :=
  prepend (m := 333334) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_111223 : Reaches 111223 :=
  prepend (m := 111223) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_111169 : Reaches 111169 :=
  prepend (m := 111169) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_111259 : Reaches 111259 :=
  prepend (m := 111259) (next := 15679) (by decide) orbit_15679
private theorem orbit_111349 : Reaches 111349 :=
  prepend (m := 111349) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_111799 : Reaches 111799 :=
  prepend (m := 111799) (next := 289) (by decide) orbit_289
private theorem orbit_111889 : Reaches 111889 :=
  prepend (m := 111889) (next := 289) (by decide) orbit_289
private theorem orbit_112249 : Reaches 112249 :=
  prepend (m := 112249) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_112339 : Reaches 112339 :=
  prepend (m := 112339) (next := 19) (by decide) orbit_19
private theorem orbit_112699 : Reaches 112699 :=
  prepend (m := 112699) (next := 289) (by decide) orbit_289
private theorem orbit_112789 : Reaches 112789 :=
  prepend (m := 112789) (next := 289) (by decide) orbit_289
private theorem orbit_113599 : Reaches 113599 :=
  prepend (m := 113599) (next := 289) (by decide) orbit_289
private theorem orbit_113689 : Reaches 113689 :=
  prepend (m := 113689) (next := 289) (by decide) orbit_289
private theorem orbit_113779 : Reaches 113779 :=
  prepend (m := 113779) (next := 16777) (by decide) orbit_16777
private theorem orbit_114499 : Reaches 114499 :=
  prepend (m := 114499) (next := 289) (by decide) orbit_289
private theorem orbit_114589 : Reaches 114589 :=
  prepend (m := 114589) (next := 289) (by decide) orbit_289
private theorem orbit_114679 : Reaches 114679 :=
  prepend (m := 114679) (next := 16777) (by decide) orbit_16777
private theorem orbit_115579 : Reaches 115579 :=
  prepend (m := 115579) (next := 16777) (by decide) orbit_16777
private theorem orbit_115669 : Reaches 115669 :=
  prepend (m := 115669) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_118999 : Reaches 118999 :=
  prepend (m := 118999) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_122239 : Reaches 122239 :=
  prepend (m := 122239) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_122599 : Reaches 122599 :=
  prepend (m := 122599) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_122689 : Reaches 122689 :=
  prepend (m := 122689) (next := 289) (by decide) orbit_289
private theorem orbit_122779 : Reaches 122779 :=
  prepend (m := 122779) (next := 289) (by decide) orbit_289
private theorem orbit_123499 : Reaches 123499 :=
  prepend (m := 123499) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_123589 : Reaches 123589 :=
  prepend (m := 123589) (next := 289) (by decide) orbit_289
private theorem orbit_123679 : Reaches 123679 :=
  prepend (m := 123679) (next := 289) (by decide) orbit_289
private theorem orbit_124489 : Reaches 124489 :=
  prepend (m := 124489) (next := 289) (by decide) orbit_289
private theorem orbit_124579 : Reaches 124579 :=
  prepend (m := 124579) (next := 289) (by decide) orbit_289
private theorem orbit_124669 : Reaches 124669 :=
  prepend (m := 124669) (next := 16777) (by decide) orbit_16777
private theorem orbit_125569 : Reaches 125569 :=
  prepend (m := 125569) (next := 16777) (by decide) orbit_16777
private theorem orbit_127999 : Reaches 127999 :=
  prepend (m := 127999) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_128899 : Reaches 128899 :=
  prepend (m := 128899) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_133399 : Reaches 133399 :=
  prepend (m := 133399) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_133489 : Reaches 133489 :=
  prepend (m := 133489) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_133579 : Reaches 133579 :=
  prepend (m := 133579) (next := 289) (by decide) orbit_289
private theorem orbit_133669 : Reaches 133669 :=
  prepend (m := 133669) (next := 289) (by decide) orbit_289
private theorem orbit_134479 : Reaches 134479 :=
  prepend (m := 134479) (next := 289) (by decide) orbit_289
private theorem orbit_134569 : Reaches 134569 :=
  prepend (m := 134569) (next := 289) (by decide) orbit_289
private theorem orbit_135559 : Reaches 135559 :=
  prepend (m := 135559) (next := 16777) (by decide) orbit_16777
private theorem orbit_136999 : Reaches 136999 :=
  prepend (m := 136999) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_137899 : Reaches 137899 :=
  prepend (m := 137899) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_138889 : Reaches 138889 :=
  prepend (m := 138889) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_144469 : Reaches 144469 :=
  prepend (m := 144469) (next := 289) (by decide) orbit_289
private theorem orbit_144559 : Reaches 144559 :=
  prepend (m := 144559) (next := 289) (by decide) orbit_289
private theorem orbit_145999 : Reaches 145999 :=
  prepend (m := 145999) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_146899 : Reaches 146899 :=
  prepend (m := 146899) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_147799 : Reaches 147799 :=
  prepend (m := 147799) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_147889 : Reaches 147889 :=
  prepend (m := 147889) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_155899 : Reaches 155899 :=
  prepend (m := 155899) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_156799 : Reaches 156799 :=
  prepend (m := 156799) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_156889 : Reaches 156889 :=
  prepend (m := 156889) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_157789 : Reaches 157789 :=
  prepend (m := 157789) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_166699 : Reaches 166699 :=
  prepend (m := 166699) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_166789 : Reaches 166789 :=
  prepend (m := 166789) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_167779 : Reaches 167779 :=
  prepend (m := 167779) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_199999 : Reaches 199999 :=
  prepend (m := 199999) (next := 133444) (by decide) orbit_133444
private theorem orbit_222229 : Reaches 222229 :=
  prepend (m := 222229) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_222499 : Reaches 222499 :=
  prepend (m := 222499) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_222589 : Reaches 222589 :=
  prepend (m := 222589) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_222679 : Reaches 222679 :=
  prepend (m := 222679) (next := 16777) (by decide) orbit_16777
private theorem orbit_223399 : Reaches 223399 :=
  prepend (m := 223399) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_223489 : Reaches 223489 :=
  prepend (m := 223489) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_223579 : Reaches 223579 :=
  prepend (m := 223579) (next := 16777) (by decide) orbit_16777
private theorem orbit_223669 : Reaches 223669 :=
  prepend (m := 223669) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_224479 : Reaches 224479 :=
  prepend (m := 224479) (next := 16777) (by decide) orbit_16777
private theorem orbit_224569 : Reaches 224569 :=
  prepend (m := 224569) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_225559 : Reaches 225559 :=
  prepend (m := 225559) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_226999 : Reaches 226999 :=
  prepend (m := 226999) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_227899 : Reaches 227899 :=
  prepend (m := 227899) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_228889 : Reaches 228889 :=
  prepend (m := 228889) (next := 14599) (by decide) orbit_14599
private theorem orbit_233389 : Reaches 233389 :=
  prepend (m := 233389) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_233479 : Reaches 233479 :=
  prepend (m := 233479) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_233569 : Reaches 233569 :=
  prepend (m := 233569) (next := 16777) (by decide) orbit_16777
private theorem orbit_234469 : Reaches 234469 :=
  prepend (m := 234469) (next := 16777) (by decide) orbit_16777
private theorem orbit_234559 : Reaches 234559 :=
  prepend (m := 234559) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_235999 : Reaches 235999 :=
  prepend (m := 235999) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_236899 : Reaches 236899 :=
  prepend (m := 236899) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_237799 : Reaches 237799 :=
  prepend (m := 237799) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_237889 : Reaches 237889 :=
  prepend (m := 237889) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_244459 : Reaches 244459 :=
  prepend (m := 244459) (next := 16777) (by decide) orbit_16777
private theorem orbit_244999 : Reaches 244999 :=
  prepend (m := 244999) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_245899 : Reaches 245899 :=
  prepend (m := 245899) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_246799 : Reaches 246799 :=
  prepend (m := 246799) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_246889 : Reaches 246889 :=
  prepend (m := 246889) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_247789 : Reaches 247789 :=
  prepend (m := 247789) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_255799 : Reaches 255799 :=
  prepend (m := 255799) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_255889 : Reaches 255889 :=
  prepend (m := 255889) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_256699 : Reaches 256699 :=
  prepend (m := 256699) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_256789 : Reaches 256789 :=
  prepend (m := 256789) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_257779 : Reaches 257779 :=
  prepend (m := 257779) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_266689 : Reaches 266689 :=
  prepend (m := 266689) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_266779 : Reaches 266779 :=
  prepend (m := 266779) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_289999 : Reaches 289999 :=
  prepend (m := 289999) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_333379 : Reaches 333379 :=
  prepend (m := 333379) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_333469 : Reaches 333469 :=
  prepend (m := 333469) (next := 16777) (by decide) orbit_16777
private theorem orbit_333559 : Reaches 333559 :=
  prepend (m := 333559) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_334459 : Reaches 334459 :=
  prepend (m := 334459) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_334999 : Reaches 334999 :=
  prepend (m := 334999) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_335899 : Reaches 335899 :=
  prepend (m := 335899) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_336799 : Reaches 336799 :=
  prepend (m := 336799) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_336889 : Reaches 336889 :=
  prepend (m := 336889) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_337789 : Reaches 337789 :=
  prepend (m := 337789) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_344449 : Reaches 344449 :=
  prepend (m := 344449) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_344899 : Reaches 344899 :=
  prepend (m := 344899) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_345799 : Reaches 345799 :=
  prepend (m := 345799) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_345889 : Reaches 345889 :=
  prepend (m := 345889) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_346699 : Reaches 346699 :=
  prepend (m := 346699) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_346789 : Reaches 346789 :=
  prepend (m := 346789) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_347779 : Reaches 347779 :=
  prepend (m := 347779) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_355699 : Reaches 355699 :=
  prepend (m := 355699) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_355789 : Reaches 355789 :=
  prepend (m := 355789) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_356689 : Reaches 356689 :=
  prepend (m := 356689) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_356779 : Reaches 356779 :=
  prepend (m := 356779) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_366679 : Reaches 366679 :=
  prepend (m := 366679) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_379999 : Reaches 379999 :=
  prepend (m := 379999) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_388999 : Reaches 388999 :=
  prepend (m := 388999) (next := 6688) (by decide) orbit_6688
private theorem orbit_444799 : Reaches 444799 :=
  prepend (m := 444799) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_444889 : Reaches 444889 :=
  prepend (m := 444889) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_445699 : Reaches 445699 :=
  prepend (m := 445699) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_445789 : Reaches 445789 :=
  prepend (m := 445789) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_446689 : Reaches 446689 :=
  prepend (m := 446689) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_446779 : Reaches 446779 :=
  prepend (m := 446779) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_455599 : Reaches 455599 :=
  prepend (m := 455599) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_455689 : Reaches 455689 :=
  prepend (m := 455689) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_455779 : Reaches 455779 :=
  prepend (m := 455779) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_456679 : Reaches 456679 :=
  prepend (m := 456679) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_466669 : Reaches 466669 :=
  prepend (m := 466669) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_469999 : Reaches 469999 :=
  prepend (m := 469999) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_478999 : Reaches 478999 :=
  prepend (m := 478999) (next := 15679) (by decide) orbit_15679
private theorem orbit_488899 : Reaches 488899 :=
  prepend (m := 488899) (next := 15679) (by decide) orbit_15679
private theorem orbit_555589 : Reaches 555589 :=
  prepend (m := 555589) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_555679 : Reaches 555679 :=
  prepend (m := 555679) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_556669 : Reaches 556669 :=
  prepend (m := 556669) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_111178 : Reaches 111178 :=
  prepend (m := 111178) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_559999 : Reaches 559999 :=
  prepend (m := 559999) (next := 111178) (by decide) orbit_111178
private theorem orbit_568999 : Reaches 568999 :=
  prepend (m := 568999) (next := 7777) (by decide) orbit_7777
private theorem orbit_577999 : Reaches 577999 :=
  prepend (m := 577999) (next := 7777) (by decide) orbit_7777
private theorem orbit_578899 : Reaches 578899 :=
  prepend (m := 578899) (next := 7777) (by decide) orbit_7777
private theorem orbit_588889 : Reaches 588889 :=
  prepend (m := 588889) (next := 7777) (by decide) orbit_7777
private theorem orbit_666778888 : Reaches 666778888 :=
  prepend (m := 666778888) (next := 666668899) (by decide) orbit_666668899
private theorem orbit_667999 : Reaches 667999 :=
  prepend (m := 667999) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_668899 : Reaches 668899 :=
  prepend (m := 668899) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_677899 : Reaches 677899 :=
  prepend (m := 677899) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_678889 : Reaches 678889 :=
  prepend (m := 678889) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_777799 : Reaches 777799 :=
  prepend (m := 777799) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_777889 : Reaches 777889 :=
  prepend (m := 777889) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_111268 : Reaches 111268 :=
  prepend (m := 111268) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_111358 : Reaches 111358 :=
  prepend (m := 111358) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_111448 : Reaches 111448 :=
  prepend (m := 111448) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_112258 : Reaches 112258 :=
  prepend (m := 112258) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_112348 : Reaches 112348 :=
  prepend (m := 112348) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_112888 : Reaches 112888 :=
  prepend (m := 112888) (next := 16777) (by decide) orbit_16777
private theorem orbit_113338 : Reaches 113338 :=
  prepend (m := 113338) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_113788 : Reaches 113788 :=
  prepend (m := 113788) (next := 16777) (by decide) orbit_16777
private theorem orbit_114688 : Reaches 114688 :=
  prepend (m := 114688) (next := 16777) (by decide) orbit_16777
private theorem orbit_114778 : Reaches 114778 :=
  prepend (m := 114778) (next := 1117) (by decide) orbit_1117
private theorem orbit_115588 : Reaches 115588 :=
  prepend (m := 115588) (next := 16777) (by decide) orbit_16777
private theorem orbit_115678 : Reaches 115678 :=
  prepend (m := 115678) (next := 1117) (by decide) orbit_1117
private theorem orbit_116668 : Reaches 116668 :=
  prepend (m := 116668) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_122248 : Reaches 122248 :=
  prepend (m := 122248) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_122338 : Reaches 122338 :=
  prepend (m := 122338) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_122788 : Reaches 122788 :=
  prepend (m := 122788) (next := 289) (by decide) orbit_289
private theorem orbit_123688 : Reaches 123688 :=
  prepend (m := 123688) (next := 289) (by decide) orbit_289
private theorem orbit_123778 : Reaches 123778 :=
  prepend (m := 123778) (next := 16777) (by decide) orbit_16777
private theorem orbit_124588 : Reaches 124588 :=
  prepend (m := 124588) (next := 289) (by decide) orbit_289
private theorem orbit_124678 : Reaches 124678 :=
  prepend (m := 124678) (next := 16777) (by decide) orbit_16777
private theorem orbit_125578 : Reaches 125578 :=
  prepend (m := 125578) (next := 16777) (by decide) orbit_16777
private theorem orbit_125668 : Reaches 125668 :=
  prepend (m := 125668) (next := 1117) (by decide) orbit_1117
private theorem orbit_133588 : Reaches 133588 :=
  prepend (m := 133588) (next := 16777) (by decide) orbit_16777
private theorem orbit_133678 : Reaches 133678 :=
  prepend (m := 133678) (next := 289) (by decide) orbit_289
private theorem orbit_134488 : Reaches 134488 :=
  prepend (m := 134488) (next := 16777) (by decide) orbit_16777
private theorem orbit_134578 : Reaches 134578 :=
  prepend (m := 134578) (next := 289) (by decide) orbit_289
private theorem orbit_134668 : Reaches 134668 :=
  prepend (m := 134668) (next := 16777) (by decide) orbit_16777
private theorem orbit_135568 : Reaches 135568 :=
  prepend (m := 135568) (next := 16777) (by decide) orbit_16777
private theorem orbit_144478 : Reaches 144478 :=
  prepend (m := 144478) (next := 16777) (by decide) orbit_16777
private theorem orbit_144568 : Reaches 144568 :=
  prepend (m := 144568) (next := 289) (by decide) orbit_289
private theorem orbit_145558 : Reaches 145558 :=
  prepend (m := 145558) (next := 16777) (by decide) orbit_16777
private theorem orbit_148888 : Reaches 148888 :=
  prepend (m := 148888) (next := 16777) (by decide) orbit_16777
private theorem orbit_157888 : Reaches 157888 :=
  prepend (m := 157888) (next := 16777) (by decide) orbit_16777
private theorem orbit_166888 : Reaches 166888 :=
  prepend (m := 166888) (next := 16777) (by decide) orbit_16777
private theorem orbit_167788 : Reaches 167788 :=
  prepend (m := 167788) (next := 16777) (by decide) orbit_16777
private theorem orbit_177778 : Reaches 177778 :=
  prepend (m := 177778) (next := 16777) (by decide) orbit_16777
private theorem orbit_222238 : Reaches 222238 :=
  prepend (m := 222238) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_222688 : Reaches 222688 :=
  prepend (m := 222688) (next := 289) (by decide) orbit_289
private theorem orbit_222778 : Reaches 222778 :=
  prepend (m := 222778) (next := 289) (by decide) orbit_289
private theorem orbit_223588 : Reaches 223588 :=
  prepend (m := 223588) (next := 289) (by decide) orbit_289
private theorem orbit_223678 : Reaches 223678 :=
  prepend (m := 223678) (next := 289) (by decide) orbit_289
private theorem orbit_224488 : Reaches 224488 :=
  prepend (m := 224488) (next := 289) (by decide) orbit_289
private theorem orbit_224578 : Reaches 224578 :=
  prepend (m := 224578) (next := 289) (by decide) orbit_289
private theorem orbit_224668 : Reaches 224668 :=
  prepend (m := 224668) (next := 16777) (by decide) orbit_16777
private theorem orbit_225568 : Reaches 225568 :=
  prepend (m := 225568) (next := 16777) (by decide) orbit_16777
private theorem orbit_233488 : Reaches 233488 :=
  prepend (m := 233488) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_233578 : Reaches 233578 :=
  prepend (m := 233578) (next := 289) (by decide) orbit_289
private theorem orbit_233668 : Reaches 233668 :=
  prepend (m := 233668) (next := 289) (by decide) orbit_289
private theorem orbit_234478 : Reaches 234478 :=
  prepend (m := 234478) (next := 289) (by decide) orbit_289
private theorem orbit_234568 : Reaches 234568 :=
  prepend (m := 234568) (next := 289) (by decide) orbit_289
private theorem orbit_235558 : Reaches 235558 :=
  prepend (m := 235558) (next := 16777) (by decide) orbit_16777
private theorem orbit_238888 : Reaches 238888 :=
  prepend (m := 238888) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_244468 : Reaches 244468 :=
  prepend (m := 244468) (next := 289) (by decide) orbit_289
private theorem orbit_244558 : Reaches 244558 :=
  prepend (m := 244558) (next := 289) (by decide) orbit_289
private theorem orbit_247888 : Reaches 247888 :=
  prepend (m := 247888) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_256888 : Reaches 256888 :=
  prepend (m := 256888) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_257788 : Reaches 257788 :=
  prepend (m := 257788) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_266788 : Reaches 266788 :=
  prepend (m := 266788) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_267778 : Reaches 267778 :=
  prepend (m := 267778) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_333388 : Reaches 333388 :=
  prepend (m := 333388) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_333478 : Reaches 333478 :=
  prepend (m := 333478) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_333568 : Reaches 333568 :=
  prepend (m := 333568) (next := 16777) (by decide) orbit_16777
private theorem orbit_334468 : Reaches 334468 :=
  prepend (m := 334468) (next := 16777) (by decide) orbit_16777
private theorem orbit_334558 : Reaches 334558 :=
  prepend (m := 334558) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_337888 : Reaches 337888 :=
  prepend (m := 337888) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_344458 : Reaches 344458 :=
  prepend (m := 344458) (next := 16777) (by decide) orbit_16777
private theorem orbit_346888 : Reaches 346888 :=
  prepend (m := 346888) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_347788 : Reaches 347788 :=
  prepend (m := 347788) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_355888 : Reaches 355888 :=
  prepend (m := 355888) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_356788 : Reaches 356788 :=
  prepend (m := 356788) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_357778 : Reaches 357778 :=
  prepend (m := 357778) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_366688 : Reaches 366688 :=
  prepend (m := 366688) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_366778 : Reaches 366778 :=
  prepend (m := 366778) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_444448 : Reaches 444448 :=
  prepend (m := 444448) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_445888 : Reaches 445888 :=
  prepend (m := 445888) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_446788 : Reaches 446788 :=
  prepend (m := 446788) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_447778 : Reaches 447778 :=
  prepend (m := 447778) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_455788 : Reaches 455788 :=
  prepend (m := 455788) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_456688 : Reaches 456688 :=
  prepend (m := 456688) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_456778 : Reaches 456778 :=
  prepend (m := 456778) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_466678 : Reaches 466678 :=
  prepend (m := 466678) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_555688 : Reaches 555688 :=
  prepend (m := 555688) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_555778 : Reaches 555778 :=
  prepend (m := 555778) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_556678 : Reaches 556678 :=
  prepend (m := 556678) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_566668 : Reaches 566668 :=
  prepend (m := 566668) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_688888 : Reaches 688888 :=
  prepend (m := 688888) (next := 7777) (by decide) orbit_7777
private theorem orbit_778888 : Reaches 778888 :=
  prepend (m := 778888) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_111277 : Reaches 111277 :=
  prepend (m := 111277) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_111367 : Reaches 111367 :=
  prepend (m := 111367) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_111457 : Reaches 111457 :=
  prepend (m := 111457) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_112267 : Reaches 112267 :=
  prepend (m := 112267) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_112357 : Reaches 112357 :=
  prepend (m := 112357) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_112447 : Reaches 112447 :=
  prepend (m := 112447) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_113347 : Reaches 113347 :=
  prepend (m := 113347) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_115777 : Reaches 115777 :=
  prepend (m := 115777) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_122257 : Reaches 122257 :=
  prepend (m := 122257) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_122347 : Reaches 122347 :=
  prepend (m := 122347) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_123337 : Reaches 123337 :=
  prepend (m := 123337) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_124777 : Reaches 124777 :=
  prepend (m := 124777) (next := 55666) (by decide) orbit_55666
private theorem orbit_125677 : Reaches 125677 :=
  prepend (m := 125677) (next := 55666) (by decide) orbit_55666
private theorem orbit_126667 : Reaches 126667 :=
  prepend (m := 126667) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_133777 : Reaches 133777 :=
  prepend (m := 133777) (next := 289) (by decide) orbit_289
private theorem orbit_134677 : Reaches 134677 :=
  prepend (m := 134677) (next := 289) (by decide) orbit_289
private theorem orbit_135577 : Reaches 135577 :=
  prepend (m := 135577) (next := 289) (by decide) orbit_289
private theorem orbit_135667 : Reaches 135667 :=
  prepend (m := 135667) (next := 55666) (by decide) orbit_55666
private theorem orbit_144577 : Reaches 144577 :=
  prepend (m := 144577) (next := 16777) (by decide) orbit_16777
private theorem orbit_144667 : Reaches 144667 :=
  prepend (m := 144667) (next := 289) (by decide) orbit_289
private theorem orbit_145567 : Reaches 145567 :=
  prepend (m := 145567) (next := 289) (by decide) orbit_289
private theorem orbit_155557 : Reaches 155557 :=
  prepend (m := 155557) (next := 289) (by decide) orbit_289
private theorem orbit_222247 : Reaches 222247 :=
  prepend (m := 222247) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_222337 : Reaches 222337 :=
  prepend (m := 222337) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_223777 : Reaches 223777 :=
  prepend (m := 223777) (next := 16777) (by decide) orbit_16777
private theorem orbit_224677 : Reaches 224677 :=
  prepend (m := 224677) (next := 16777) (by decide) orbit_16777
private theorem orbit_225577 : Reaches 225577 :=
  prepend (m := 225577) (next := 16777) (by decide) orbit_16777
private theorem orbit_225667 : Reaches 225667 :=
  prepend (m := 225667) (next := 1117) (by decide) orbit_1117
private theorem orbit_233677 : Reaches 233677 :=
  prepend (m := 233677) (next := 289) (by decide) orbit_289
private theorem orbit_234577 : Reaches 234577 :=
  prepend (m := 234577) (next := 289) (by decide) orbit_289
private theorem orbit_234667 : Reaches 234667 :=
  prepend (m := 234667) (next := 16777) (by decide) orbit_16777
private theorem orbit_235567 : Reaches 235567 :=
  prepend (m := 235567) (next := 16777) (by decide) orbit_16777
private theorem orbit_244477 : Reaches 244477 :=
  prepend (m := 244477) (next := 16777) (by decide) orbit_16777
private theorem orbit_244567 : Reaches 244567 :=
  prepend (m := 244567) (next := 289) (by decide) orbit_289
private theorem orbit_245557 : Reaches 245557 :=
  prepend (m := 245557) (next := 16777) (by decide) orbit_16777
private theorem orbit_277777 : Reaches 277777 :=
  prepend (m := 277777) (next := 16777) (by decide) orbit_16777
private theorem orbit_333577 : Reaches 333577 :=
  prepend (m := 333577) (next := 289) (by decide) orbit_289
private theorem orbit_333667 : Reaches 333667 :=
  prepend (m := 333667) (next := 289) (by decide) orbit_289
private theorem orbit_334477 : Reaches 334477 :=
  prepend (m := 334477) (next := 289) (by decide) orbit_289
private theorem orbit_334567 : Reaches 334567 :=
  prepend (m := 334567) (next := 289) (by decide) orbit_289
private theorem orbit_335557 : Reaches 335557 :=
  prepend (m := 335557) (next := 16777) (by decide) orbit_16777
private theorem orbit_344467 : Reaches 344467 :=
  prepend (m := 344467) (next := 289) (by decide) orbit_289
private theorem orbit_344557 : Reaches 344557 :=
  prepend (m := 344557) (next := 289) (by decide) orbit_289
private theorem orbit_367777 : Reaches 367777 :=
  prepend (m := 367777) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_444457 : Reaches 444457 :=
  prepend (m := 444457) (next := 16777) (by decide) orbit_16777
private theorem orbit_457777 : Reaches 457777 :=
  prepend (m := 457777) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_466777 : Reaches 466777 :=
  prepend (m := 466777) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_556777 : Reaches 556777 :=
  prepend (m := 556777) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_566677 : Reaches 566677 :=
  prepend (m := 566677) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_666667 : Reaches 666667 :=
  prepend (m := 666667) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_111466 : Reaches 111466 :=
  prepend (m := 111466) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_111556 : Reaches 111556 :=
  prepend (m := 111556) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_112366 : Reaches 112366 :=
  prepend (m := 112366) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_112456 : Reaches 112456 :=
  prepend (m := 112456) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_113356 : Reaches 113356 :=
  prepend (m := 113356) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_113446 : Reaches 113446 :=
  prepend (m := 113446) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_122266 : Reaches 122266 :=
  prepend (m := 122266) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_122356 : Reaches 122356 :=
  prepend (m := 122356) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_122446 : Reaches 122446 :=
  prepend (m := 122446) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_123346 : Reaches 123346 :=
  prepend (m := 123346) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_133336 : Reaches 133336 :=
  prepend (m := 133336) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1112278888 : Reaches 1112278888 :=
  prepend (m := 1112278888) (next := 16777) (by decide) orbit_16777
private theorem orbit_1177777 : Reaches 1177777 :=
  prepend (m := 1177777) (next := 1112278888) (by decide) orbit_1112278888
private theorem orbit_136666 : Reaches 136666 :=
  prepend (m := 136666) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_145666 : Reaches 145666 :=
  prepend (m := 145666) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_155566 : Reaches 155566 :=
  prepend (m := 155566) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_222256 : Reaches 222256 :=
  prepend (m := 222256) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_222346 : Reaches 222346 :=
  prepend (m := 222346) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_223336 : Reaches 223336 :=
  prepend (m := 223336) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_226666 : Reaches 226666 :=
  prepend (m := 226666) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_235666 : Reaches 235666 :=
  prepend (m := 235666) (next := 55666) (by decide) orbit_55666
private theorem orbit_244666 : Reaches 244666 :=
  prepend (m := 244666) (next := 289) (by decide) orbit_289
private theorem orbit_245566 : Reaches 245566 :=
  prepend (m := 245566) (next := 289) (by decide) orbit_289
private theorem orbit_255556 : Reaches 255556 :=
  prepend (m := 255556) (next := 289) (by decide) orbit_289
private theorem orbit_334666 : Reaches 334666 :=
  prepend (m := 334666) (next := 16777) (by decide) orbit_16777
private theorem orbit_335566 : Reaches 335566 :=
  prepend (m := 335566) (next := 16777) (by decide) orbit_16777
private theorem orbit_344566 : Reaches 344566 :=
  prepend (m := 344566) (next := 289) (by decide) orbit_289
private theorem orbit_345556 : Reaches 345556 :=
  prepend (m := 345556) (next := 16777) (by decide) orbit_16777
private theorem orbit_444466 : Reaches 444466 :=
  prepend (m := 444466) (next := 289) (by decide) orbit_289
private theorem orbit_444556 : Reaches 444556 :=
  prepend (m := 444556) (next := 289) (by decide) orbit_289
private theorem orbit_112222 : Reaches 112222 :=
  prepend (m := 112222) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1111114 : Reaches 1111114 :=
  prepend (m := 1111114) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_557788888 : Reaches 557788888 :=
  prepend (m := 557788888) (next := 133444) (by decide) orbit_133444
private theorem orbit_1114444 : Reaches 1114444 :=
  prepend (m := 1114444) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1123444 : Reaches 1123444 :=
  prepend (m := 1123444) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1133344 : Reaches 1133344 :=
  prepend (m := 1133344) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_12223378 : Reaches 12223378 :=
  prepend (m := 12223378) (next := 226666) (by decide) orbit_226666
private theorem orbit_1222444 : Reaches 1222444 :=
  prepend (m := 1222444) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_1223344 : Reaches 1223344 :=
  prepend (m := 1223344) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1233334 : Reaches 1233334 :=
  prepend (m := 1233334) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2222344 : Reaches 2222344 :=
  prepend (m := 2222344) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_2223334 : Reaches 2223334 :=
  prepend (m := 2223334) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1111123 : Reaches 1111123 :=
  prepend (m := 1111123) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_1333333 : Reaches 1333333 :=
  prepend (m := 1333333) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_2233333 : Reaches 2233333 :=
  prepend (m := 2233333) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1111159 : Reaches 1111159 :=
  prepend (m := 1111159) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_1111249 : Reaches 1111249 :=
  prepend (m := 1111249) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1111339 : Reaches 1111339 :=
  prepend (m := 1111339) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1111699 : Reaches 1111699 :=
  prepend (m := 1111699) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_1111789 : Reaches 1111789 :=
  prepend (m := 1111789) (next := 55666) (by decide) orbit_55666
private theorem orbit_1112239 : Reaches 1112239 :=
  prepend (m := 1112239) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1112599 : Reaches 1112599 :=
  prepend (m := 1112599) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1112689 : Reaches 1112689 :=
  prepend (m := 1112689) (next := 46666) (by decide) orbit_46666
private theorem orbit_1112779 : Reaches 1112779 :=
  prepend (m := 1112779) (next := 12349) (by decide) orbit_12349
private theorem orbit_1113499 : Reaches 1113499 :=
  prepend (m := 1113499) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1113589 : Reaches 1113589 :=
  prepend (m := 1113589) (next := 445555) (by decide) orbit_445555
private theorem orbit_1113679 : Reaches 1113679 :=
  prepend (m := 1113679) (next := 333388) (by decide) orbit_333388
private theorem orbit_1114489 : Reaches 1114489 :=
  prepend (m := 1114489) (next := 445555) (by decide) orbit_445555
private theorem orbit_1114579 : Reaches 1114579 :=
  prepend (m := 1114579) (next := 333388) (by decide) orbit_333388
private theorem orbit_1114669 : Reaches 1114669 :=
  prepend (m := 1114669) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1115569 : Reaches 1115569 :=
  prepend (m := 1115569) (next := 16777) (by decide) orbit_16777
private theorem orbit_1117999 : Reaches 1117999 :=
  prepend (m := 1117999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1118899 : Reaches 1118899 :=
  prepend (m := 1118899) (next := 16777) (by decide) orbit_16777
private theorem orbit_1122229 : Reaches 1122229 :=
  prepend (m := 1122229) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1122499 : Reaches 1122499 :=
  prepend (m := 1122499) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1122589 : Reaches 1122589 :=
  prepend (m := 1122589) (next := 46666) (by decide) orbit_46666
private theorem orbit_1122679 : Reaches 1122679 :=
  prepend (m := 1122679) (next := 12349) (by decide) orbit_12349
private theorem orbit_1123399 : Reaches 1123399 :=
  prepend (m := 1123399) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1123489 : Reaches 1123489 :=
  prepend (m := 1123489) (next := 445555) (by decide) orbit_445555
private theorem orbit_1123579 : Reaches 1123579 :=
  prepend (m := 1123579) (next := 333388) (by decide) orbit_333388
private theorem orbit_1123669 : Reaches 1123669 :=
  prepend (m := 1123669) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1124479 : Reaches 1124479 :=
  prepend (m := 1124479) (next := 333388) (by decide) orbit_333388
private theorem orbit_1124569 : Reaches 1124569 :=
  prepend (m := 1124569) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1125559 : Reaches 1125559 :=
  prepend (m := 1125559) (next := 16777) (by decide) orbit_16777
private theorem orbit_1126999 : Reaches 1126999 :=
  prepend (m := 1126999) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1127899 : Reaches 1127899 :=
  prepend (m := 1127899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1128889 : Reaches 1128889 :=
  prepend (m := 1128889) (next := 16777) (by decide) orbit_16777
private theorem orbit_1133389 : Reaches 1133389 :=
  prepend (m := 1133389) (next := 445555) (by decide) orbit_445555
private theorem orbit_1133479 : Reaches 1133479 :=
  prepend (m := 1133479) (next := 333388) (by decide) orbit_333388
private theorem orbit_1133569 : Reaches 1133569 :=
  prepend (m := 1133569) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1134469 : Reaches 1134469 :=
  prepend (m := 1134469) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1134559 : Reaches 1134559 :=
  prepend (m := 1134559) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1135999 : Reaches 1135999 :=
  prepend (m := 1135999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1136899 : Reaches 1136899 :=
  prepend (m := 1136899) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1137799 : Reaches 1137799 :=
  prepend (m := 1137799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1137889 : Reaches 1137889 :=
  prepend (m := 1137889) (next := 14599) (by decide) orbit_14599
private theorem orbit_1144459 : Reaches 1144459 :=
  prepend (m := 1144459) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1144999 : Reaches 1144999 :=
  prepend (m := 1144999) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_1145899 : Reaches 1145899 :=
  prepend (m := 1145899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1146799 : Reaches 1146799 :=
  prepend (m := 1146799) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1146889 : Reaches 1146889 :=
  prepend (m := 1146889) (next := 16777) (by decide) orbit_16777
private theorem orbit_1147789 : Reaches 1147789 :=
  prepend (m := 1147789) (next := 14599) (by decide) orbit_14599
private theorem orbit_1155799 : Reaches 1155799 :=
  prepend (m := 1155799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1155889 : Reaches 1155889 :=
  prepend (m := 1155889) (next := 15679) (by decide) orbit_15679
private theorem orbit_1156699 : Reaches 1156699 :=
  prepend (m := 1156699) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1156789 : Reaches 1156789 :=
  prepend (m := 1156789) (next := 16777) (by decide) orbit_16777
private theorem orbit_1157779 : Reaches 1157779 :=
  prepend (m := 1157779) (next := 19) (by decide) orbit_19
private theorem orbit_1166689 : Reaches 1166689 :=
  prepend (m := 1166689) (next := 16777) (by decide) orbit_16777
private theorem orbit_1166779 : Reaches 1166779 :=
  prepend (m := 1166779) (next := 12349) (by decide) orbit_12349
private theorem orbit_1189999 : Reaches 1189999 :=
  prepend (m := 1189999) (next := 16777) (by decide) orbit_16777
private theorem orbit_1222399 : Reaches 1222399 :=
  prepend (m := 1222399) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_1222489 : Reaches 1222489 :=
  prepend (m := 1222489) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1222579 : Reaches 1222579 :=
  prepend (m := 1222579) (next := 46666) (by decide) orbit_46666
private theorem orbit_1222669 : Reaches 1222669 :=
  prepend (m := 1222669) (next := 12349) (by decide) orbit_12349
private theorem orbit_1223389 : Reaches 1223389 :=
  prepend (m := 1223389) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1223479 : Reaches 1223479 :=
  prepend (m := 1223479) (next := 445555) (by decide) orbit_445555
private theorem orbit_1223569 : Reaches 1223569 :=
  prepend (m := 1223569) (next := 333388) (by decide) orbit_333388
private theorem orbit_1224469 : Reaches 1224469 :=
  prepend (m := 1224469) (next := 333388) (by decide) orbit_333388
private theorem orbit_1224559 : Reaches 1224559 :=
  prepend (m := 1224559) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1225999 : Reaches 1225999 :=
  prepend (m := 1225999) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1226899 : Reaches 1226899 :=
  prepend (m := 1226899) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1227799 : Reaches 1227799 :=
  prepend (m := 1227799) (next := 14599) (by decide) orbit_14599
private theorem orbit_1227889 : Reaches 1227889 :=
  prepend (m := 1227889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1233379 : Reaches 1233379 :=
  prepend (m := 1233379) (next := 445555) (by decide) orbit_445555
private theorem orbit_1233469 : Reaches 1233469 :=
  prepend (m := 1233469) (next := 333388) (by decide) orbit_333388
private theorem orbit_1233559 : Reaches 1233559 :=
  prepend (m := 1233559) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1234459 : Reaches 1234459 :=
  prepend (m := 1234459) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1234999 : Reaches 1234999 :=
  prepend (m := 1234999) (next := 12349) (by decide) orbit_12349
private theorem orbit_1235899 : Reaches 1235899 :=
  prepend (m := 1235899) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1236799 : Reaches 1236799 :=
  prepend (m := 1236799) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1236889 : Reaches 1236889 :=
  prepend (m := 1236889) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1237789 : Reaches 1237789 :=
  prepend (m := 1237789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1244449 : Reaches 1244449 :=
  prepend (m := 1244449) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1244899 : Reaches 1244899 :=
  prepend (m := 1244899) (next := 12349) (by decide) orbit_12349
private theorem orbit_1245799 : Reaches 1245799 :=
  prepend (m := 1245799) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1245889 : Reaches 1245889 :=
  prepend (m := 1245889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1246699 : Reaches 1246699 :=
  prepend (m := 1246699) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1246789 : Reaches 1246789 :=
  prepend (m := 1246789) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1247779 : Reaches 1247779 :=
  prepend (m := 1247779) (next := 14599) (by decide) orbit_14599
private theorem orbit_1255699 : Reaches 1255699 :=
  prepend (m := 1255699) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1255789 : Reaches 1255789 :=
  prepend (m := 1255789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1256689 : Reaches 1256689 :=
  prepend (m := 1256689) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1256779 : Reaches 1256779 :=
  prepend (m := 1256779) (next := 16777) (by decide) orbit_16777
private theorem orbit_1266679 : Reaches 1266679 :=
  prepend (m := 1266679) (next := 16777) (by decide) orbit_16777
private theorem orbit_1279999 : Reaches 1279999 :=
  prepend (m := 1279999) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_4888999 : Reaches 4888999 :=
  prepend (m := 4888999) (next := 22222) (by decide) orbit_22222
private theorem orbit_1288999 : Reaches 1288999 :=
  prepend (m := 1288999) (next := 4888999) (by decide) orbit_4888999
private theorem orbit_1333369 : Reaches 1333369 :=
  prepend (m := 1333369) (next := 445555) (by decide) orbit_445555
private theorem orbit_1333459 : Reaches 1333459 :=
  prepend (m := 1333459) (next := 333388) (by decide) orbit_333388
private theorem orbit_1333999 : Reaches 1333999 :=
  prepend (m := 1333999) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_1334449 : Reaches 1334449 :=
  prepend (m := 1334449) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1334899 : Reaches 1334899 :=
  prepend (m := 1334899) (next := 12349) (by decide) orbit_12349
private theorem orbit_1335799 : Reaches 1335799 :=
  prepend (m := 1335799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1335889 : Reaches 1335889 :=
  prepend (m := 1335889) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1336699 : Reaches 1336699 :=
  prepend (m := 1336699) (next := 16777) (by decide) orbit_16777
private theorem orbit_1336789 : Reaches 1336789 :=
  prepend (m := 1336789) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1337779 : Reaches 1337779 :=
  prepend (m := 1337779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1344799 : Reaches 1344799 :=
  prepend (m := 1344799) (next := 12349) (by decide) orbit_12349
private theorem orbit_1344889 : Reaches 1344889 :=
  prepend (m := 1344889) (next := 12349) (by decide) orbit_12349
private theorem orbit_1345699 : Reaches 1345699 :=
  prepend (m := 1345699) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1345789 : Reaches 1345789 :=
  prepend (m := 1345789) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1346689 : Reaches 1346689 :=
  prepend (m := 1346689) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1346779 : Reaches 1346779 :=
  prepend (m := 1346779) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1355599 : Reaches 1355599 :=
  prepend (m := 1355599) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1355689 : Reaches 1355689 :=
  prepend (m := 1355689) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1355779 : Reaches 1355779 :=
  prepend (m := 1355779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1356679 : Reaches 1356679 :=
  prepend (m := 1356679) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1366669 : Reaches 1366669 :=
  prepend (m := 1366669) (next := 16777) (by decide) orbit_16777
private theorem orbit_1369999 : Reaches 1369999 :=
  prepend (m := 1369999) (next := 226666) (by decide) orbit_226666
private theorem orbit_1378999 : Reaches 1378999 :=
  prepend (m := 1378999) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_1388899 : Reaches 1388899 :=
  prepend (m := 1388899) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_1444699 : Reaches 1444699 :=
  prepend (m := 1444699) (next := 15679) (by decide) orbit_15679
private theorem orbit_1444789 : Reaches 1444789 :=
  prepend (m := 1444789) (next := 12349) (by decide) orbit_12349
private theorem orbit_1445599 : Reaches 1445599 :=
  prepend (m := 1445599) (next := 15679) (by decide) orbit_15679
private theorem orbit_1445689 : Reaches 1445689 :=
  prepend (m := 1445689) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1445779 : Reaches 1445779 :=
  prepend (m := 1445779) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1446679 : Reaches 1446679 :=
  prepend (m := 1446679) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1455589 : Reaches 1455589 :=
  prepend (m := 1455589) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1455679 : Reaches 1455679 :=
  prepend (m := 1455679) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1456669 : Reaches 1456669 :=
  prepend (m := 1456669) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1459999 : Reaches 1459999 :=
  prepend (m := 1459999) (next := 226666) (by decide) orbit_226666
private theorem orbit_1468999 : Reaches 1468999 :=
  prepend (m := 1468999) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_33334444 : Reaches 33334444 :=
  prepend (m := 33334444) (next := 226666) (by decide) orbit_226666
private theorem orbit_1477999 : Reaches 1477999 :=
  prepend (m := 1477999) (next := 33334444) (by decide) orbit_33334444
private theorem orbit_1478899 : Reaches 1478899 :=
  prepend (m := 1478899) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_1488889 : Reaches 1488889 :=
  prepend (m := 1488889) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_1555579 : Reaches 1555579 :=
  prepend (m := 1555579) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1555669 : Reaches 1555669 :=
  prepend (m := 1555669) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1558999 : Reaches 1558999 :=
  prepend (m := 1558999) (next := 6688) (by decide) orbit_6688
private theorem orbit_1567999 : Reaches 1567999 :=
  prepend (m := 1567999) (next := 1234) (by decide) orbit_1234
private theorem orbit_1568899 : Reaches 1568899 :=
  prepend (m := 1568899) (next := 6688) (by decide) orbit_6688
private theorem orbit_1577899 : Reaches 1577899 :=
  prepend (m := 1577899) (next := 1234) (by decide) orbit_1234
private theorem orbit_1578889 : Reaches 1578889 :=
  prepend (m := 1578889) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_1666999 : Reaches 1666999 :=
  prepend (m := 1666999) (next := 111178) (by decide) orbit_111178
private theorem orbit_1667899 : Reaches 1667899 :=
  prepend (m := 1667899) (next := 1234) (by decide) orbit_1234
private theorem orbit_1668889 : Reaches 1668889 :=
  prepend (m := 1668889) (next := 6688) (by decide) orbit_6688
private theorem orbit_1677799 : Reaches 1677799 :=
  prepend (m := 1677799) (next := 1234) (by decide) orbit_1234
private theorem orbit_1677889 : Reaches 1677889 :=
  prepend (m := 1677889) (next := 1234) (by decide) orbit_1234
private theorem orbit_1777789 : Reaches 1777789 :=
  prepend (m := 1777789) (next := 1234) (by decide) orbit_1234
private theorem orbit_1999999 : Reaches 1999999 :=
  prepend (m := 1999999) (next := 111133) (by decide) orbit_111133
private theorem orbit_4444555555 : Reaches 4444555555 :=
  prepend (m := 4444555555) (next := 133444) (by decide) orbit_133444
private theorem orbit_22277777788 : Reaches 22277777788 :=
  prepend (m := 22277777788) (next := 4444555555) (by decide) orbit_4444555555
private theorem orbit_14444455555 : Reaches 14444455555 :=
  prepend (m := 14444455555) (next := 22277777788) (by decide) orbit_22277777788
private theorem orbit_88888888 : Reaches 88888888 :=
  prepend (m := 88888888) (next := 14444455555) (by decide) orbit_14444455555
private theorem orbit_2222299 : Reaches 2222299 :=
  prepend (m := 2222299) (next := 88888888) (by decide) orbit_88888888
private theorem orbit_2222389 : Reaches 2222389 :=
  prepend (m := 2222389) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_2222479 : Reaches 2222479 :=
  prepend (m := 2222479) (next := 226666) (by decide) orbit_226666
private theorem orbit_2222569 : Reaches 2222569 :=
  prepend (m := 2222569) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2223379 : Reaches 2223379 :=
  prepend (m := 2223379) (next := 55666) (by decide) orbit_55666
private theorem orbit_2223469 : Reaches 2223469 :=
  prepend (m := 2223469) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_3344455 : Reaches 3344455 :=
  prepend (m := 3344455) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2223559 : Reaches 2223559 :=
  prepend (m := 2223559) (next := 3344455) (by decide) orbit_3344455
private theorem orbit_11145556 : Reaches 11145556 :=
  prepend (m := 11145556) (next := 14599) (by decide) orbit_14599
private theorem orbit_2224459 : Reaches 2224459 :=
  prepend (m := 2224459) (next := 11145556) (by decide) orbit_11145556
private theorem orbit_2224999 : Reaches 2224999 :=
  prepend (m := 2224999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_777777778 : Reaches 777777778 :=
  prepend (m := 777777778) (next := 666668899) (by decide) orbit_666668899
private theorem orbit_2225899 : Reaches 2225899 :=
  prepend (m := 2225899) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2226799 : Reaches 2226799 :=
  prepend (m := 2226799) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2226889 : Reaches 2226889 :=
  prepend (m := 2226889) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2227789 : Reaches 2227789 :=
  prepend (m := 2227789) (next := 12349) (by decide) orbit_12349
private theorem orbit_2233369 : Reaches 2233369 :=
  prepend (m := 2233369) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2233459 : Reaches 2233459 :=
  prepend (m := 2233459) (next := 3344455) (by decide) orbit_3344455
private theorem orbit_2233999 : Reaches 2233999 :=
  prepend (m := 2233999) (next := 11145556) (by decide) orbit_11145556
private theorem orbit_2234449 : Reaches 2234449 :=
  prepend (m := 2234449) (next := 3344455) (by decide) orbit_3344455
private theorem orbit_2234899 : Reaches 2234899 :=
  prepend (m := 2234899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2235799 : Reaches 2235799 :=
  prepend (m := 2235799) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2235889 : Reaches 2235889 :=
  prepend (m := 2235889) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2236699 : Reaches 2236699 :=
  prepend (m := 2236699) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2236789 : Reaches 2236789 :=
  prepend (m := 2236789) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2237779 : Reaches 2237779 :=
  prepend (m := 2237779) (next := 12349) (by decide) orbit_12349
private theorem orbit_2244799 : Reaches 2244799 :=
  prepend (m := 2244799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2244889 : Reaches 2244889 :=
  prepend (m := 2244889) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2245699 : Reaches 2245699 :=
  prepend (m := 2245699) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2245789 : Reaches 2245789 :=
  prepend (m := 2245789) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2246689 : Reaches 2246689 :=
  prepend (m := 2246689) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2246779 : Reaches 2246779 :=
  prepend (m := 2246779) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2255599 : Reaches 2255599 :=
  prepend (m := 2255599) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2255689 : Reaches 2255689 :=
  prepend (m := 2255689) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2255779 : Reaches 2255779 :=
  prepend (m := 2255779) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2256679 : Reaches 2256679 :=
  prepend (m := 2256679) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2266669 : Reaches 2266669 :=
  prepend (m := 2266669) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2269999 : Reaches 2269999 :=
  prepend (m := 2269999) (next := 16678) (by decide) orbit_16678
private theorem orbit_2225566 : Reaches 2225566 :=
  prepend (m := 2225566) (next := 445555) (by decide) orbit_445555
private theorem orbit_2278999 : Reaches 2278999 :=
  prepend (m := 2278999) (next := 2225566) (by decide) orbit_2225566
private theorem orbit_2288899 : Reaches 2288899 :=
  prepend (m := 2288899) (next := 2225566) (by decide) orbit_2225566
private theorem orbit_2333359 : Reaches 2333359 :=
  prepend (m := 2333359) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2333449 : Reaches 2333449 :=
  prepend (m := 2333449) (next := 3344455) (by decide) orbit_3344455
private theorem orbit_2333899 : Reaches 2333899 :=
  prepend (m := 2333899) (next := 11145556) (by decide) orbit_11145556
private theorem orbit_2334799 : Reaches 2334799 :=
  prepend (m := 2334799) (next := 12349) (by decide) orbit_12349
private theorem orbit_2334889 : Reaches 2334889 :=
  prepend (m := 2334889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2335699 : Reaches 2335699 :=
  prepend (m := 2335699) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2335789 : Reaches 2335789 :=
  prepend (m := 2335789) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2336689 : Reaches 2336689 :=
  prepend (m := 2336689) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2336779 : Reaches 2336779 :=
  prepend (m := 2336779) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2344699 : Reaches 2344699 :=
  prepend (m := 2344699) (next := 12349) (by decide) orbit_12349
private theorem orbit_2344789 : Reaches 2344789 :=
  prepend (m := 2344789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2345599 : Reaches 2345599 :=
  prepend (m := 2345599) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2345689 : Reaches 2345689 :=
  prepend (m := 2345689) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2345779 : Reaches 2345779 :=
  prepend (m := 2345779) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2346679 : Reaches 2346679 :=
  prepend (m := 2346679) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2355589 : Reaches 2355589 :=
  prepend (m := 2355589) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2355679 : Reaches 2355679 :=
  prepend (m := 2355679) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2356669 : Reaches 2356669 :=
  prepend (m := 2356669) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2359999 : Reaches 2359999 :=
  prepend (m := 2359999) (next := 26677) (by decide) orbit_26677
private theorem orbit_2368999 : Reaches 2368999 :=
  prepend (m := 2368999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2377999 : Reaches 2377999 :=
  prepend (m := 2377999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2378899 : Reaches 2378899 :=
  prepend (m := 2378899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2388889 : Reaches 2388889 :=
  prepend (m := 2388889) (next := 2225566) (by decide) orbit_2225566
private theorem orbit_2444599 : Reaches 2444599 :=
  prepend (m := 2444599) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2444689 : Reaches 2444689 :=
  prepend (m := 2444689) (next := 12349) (by decide) orbit_12349
private theorem orbit_2444779 : Reaches 2444779 :=
  prepend (m := 2444779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2445589 : Reaches 2445589 :=
  prepend (m := 2445589) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2445679 : Reaches 2445679 :=
  prepend (m := 2445679) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2446669 : Reaches 2446669 :=
  prepend (m := 2446669) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2449999 : Reaches 2449999 :=
  prepend (m := 2449999) (next := 16678) (by decide) orbit_16678
private theorem orbit_2455579 : Reaches 2455579 :=
  prepend (m := 2455579) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2455669 : Reaches 2455669 :=
  prepend (m := 2455669) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2458999 : Reaches 2458999 :=
  prepend (m := 2458999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2467999 : Reaches 2467999 :=
  prepend (m := 2467999) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_2468899 : Reaches 2468899 :=
  prepend (m := 2468899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2477899 : Reaches 2477899 :=
  prepend (m := 2477899) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_2478889 : Reaches 2478889 :=
  prepend (m := 2478889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2555569 : Reaches 2555569 :=
  prepend (m := 2555569) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_2557999 : Reaches 2557999 :=
  prepend (m := 2557999) (next := 16678) (by decide) orbit_16678
private theorem orbit_2558899 : Reaches 2558899 :=
  prepend (m := 2558899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2566999 : Reaches 2566999 :=
  prepend (m := 2566999) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_2567899 : Reaches 2567899 :=
  prepend (m := 2567899) (next := 16678) (by decide) orbit_16678
private theorem orbit_2568889 : Reaches 2568889 :=
  prepend (m := 2568889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2577799 : Reaches 2577799 :=
  prepend (m := 2577799) (next := 16678) (by decide) orbit_16678
private theorem orbit_2577889 : Reaches 2577889 :=
  prepend (m := 2577889) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_2666899 : Reaches 2666899 :=
  prepend (m := 2666899) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_2667799 : Reaches 2667799 :=
  prepend (m := 2667799) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_2667889 : Reaches 2667889 :=
  prepend (m := 2667889) (next := 16678) (by decide) orbit_16678
private theorem orbit_2677789 : Reaches 2677789 :=
  prepend (m := 2677789) (next := 16678) (by decide) orbit_16678
private theorem orbit_2777779 : Reaches 2777779 :=
  prepend (m := 2777779) (next := 16678) (by decide) orbit_16678
private theorem orbit_2899999 : Reaches 2899999 :=
  prepend (m := 2899999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3333349 : Reaches 3333349 :=
  prepend (m := 3333349) (next := 11145556) (by decide) orbit_11145556
private theorem orbit_3333799 : Reaches 3333799 :=
  prepend (m := 3333799) (next := 178888888) (by decide) orbit_178888888
private theorem orbit_3333889 : Reaches 3333889 :=
  prepend (m := 3333889) (next := 11145556) (by decide) orbit_11145556
private theorem orbit_3334699 : Reaches 3334699 :=
  prepend (m := 3334699) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3334789 : Reaches 3334789 :=
  prepend (m := 3334789) (next := 12349) (by decide) orbit_12349
private theorem orbit_3335599 : Reaches 3335599 :=
  prepend (m := 3335599) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3335689 : Reaches 3335689 :=
  prepend (m := 3335689) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3335779 : Reaches 3335779 :=
  prepend (m := 3335779) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3336679 : Reaches 3336679 :=
  prepend (m := 3336679) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3344599 : Reaches 3344599 :=
  prepend (m := 3344599) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3344689 : Reaches 3344689 :=
  prepend (m := 3344689) (next := 12349) (by decide) orbit_12349
private theorem orbit_3344779 : Reaches 3344779 :=
  prepend (m := 3344779) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_3345589 : Reaches 3345589 :=
  prepend (m := 3345589) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3345679 : Reaches 3345679 :=
  prepend (m := 3345679) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3346669 : Reaches 3346669 :=
  prepend (m := 3346669) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3349999 : Reaches 3349999 :=
  prepend (m := 3349999) (next := 26677) (by decide) orbit_26677
private theorem orbit_3355579 : Reaches 3355579 :=
  prepend (m := 3355579) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3355669 : Reaches 3355669 :=
  prepend (m := 3355669) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3358999 : Reaches 3358999 :=
  prepend (m := 3358999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3367999 : Reaches 3367999 :=
  prepend (m := 3367999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3368899 : Reaches 3368899 :=
  prepend (m := 3368899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3377899 : Reaches 3377899 :=
  prepend (m := 3377899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3378889 : Reaches 3378889 :=
  prepend (m := 3378889) (next := 2225566) (by decide) orbit_2225566
private theorem orbit_3444499 : Reaches 3444499 :=
  prepend (m := 3444499) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3444589 : Reaches 3444589 :=
  prepend (m := 3444589) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3444679 : Reaches 3444679 :=
  prepend (m := 3444679) (next := 12349) (by decide) orbit_12349
private theorem orbit_3445579 : Reaches 3445579 :=
  prepend (m := 3445579) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3445669 : Reaches 3445669 :=
  prepend (m := 3445669) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3448999 : Reaches 3448999 :=
  prepend (m := 3448999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3455569 : Reaches 3455569 :=
  prepend (m := 3455569) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3457999 : Reaches 3457999 :=
  prepend (m := 3457999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3458899 : Reaches 3458899 :=
  prepend (m := 3458899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3466999 : Reaches 3466999 :=
  prepend (m := 3466999) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_3467899 : Reaches 3467899 :=
  prepend (m := 3467899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3468889 : Reaches 3468889 :=
  prepend (m := 3468889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3477799 : Reaches 3477799 :=
  prepend (m := 3477799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3477889 : Reaches 3477889 :=
  prepend (m := 3477889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3555559 : Reaches 3555559 :=
  prepend (m := 3555559) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3556999 : Reaches 3556999 :=
  prepend (m := 3556999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3557899 : Reaches 3557899 :=
  prepend (m := 3557899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3558889 : Reaches 3558889 :=
  prepend (m := 3558889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3566899 : Reaches 3566899 :=
  prepend (m := 3566899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3567799 : Reaches 3567799 :=
  prepend (m := 3567799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3567889 : Reaches 3567889 :=
  prepend (m := 3567889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3577789 : Reaches 3577789 :=
  prepend (m := 3577789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3666799 : Reaches 3666799 :=
  prepend (m := 3666799) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_3666889 : Reaches 3666889 :=
  prepend (m := 3666889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3667789 : Reaches 3667789 :=
  prepend (m := 3667789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3677779 : Reaches 3677779 :=
  prepend (m := 3677779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3799999 : Reaches 3799999 :=
  prepend (m := 3799999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3889999 : Reaches 3889999 :=
  prepend (m := 3889999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4444489 : Reaches 4444489 :=
  prepend (m := 4444489) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4444579 : Reaches 4444579 :=
  prepend (m := 4444579) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_4444669 : Reaches 4444669 :=
  prepend (m := 4444669) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_4445569 : Reaches 4445569 :=
  prepend (m := 4445569) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_4447999 : Reaches 4447999 :=
  prepend (m := 4447999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4455559 : Reaches 4455559 :=
  prepend (m := 4455559) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_4456999 : Reaches 4456999 :=
  prepend (m := 4456999) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4457899 : Reaches 4457899 :=
  prepend (m := 4457899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4458889 : Reaches 4458889 :=
  prepend (m := 4458889) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_4466899 : Reaches 4466899 :=
  prepend (m := 4466899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4467799 : Reaches 4467799 :=
  prepend (m := 4467799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4467889 : Reaches 4467889 :=
  prepend (m := 4467889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4477789 : Reaches 4477789 :=
  prepend (m := 4477789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4555999 : Reaches 4555999 :=
  prepend (m := 4555999) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_4556899 : Reaches 4556899 :=
  prepend (m := 4556899) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4557799 : Reaches 4557799 :=
  prepend (m := 4557799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4557889 : Reaches 4557889 :=
  prepend (m := 4557889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4566799 : Reaches 4566799 :=
  prepend (m := 4566799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4566889 : Reaches 4566889 :=
  prepend (m := 4566889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4567789 : Reaches 4567789 :=
  prepend (m := 4567789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4577779 : Reaches 4577779 :=
  prepend (m := 4577779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4666699 : Reaches 4666699 :=
  prepend (m := 4666699) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_4666789 : Reaches 4666789 :=
  prepend (m := 4666789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4667779 : Reaches 4667779 :=
  prepend (m := 4667779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4699999 : Reaches 4699999 :=
  prepend (m := 4699999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4789999 : Reaches 4789999 :=
  prepend (m := 4789999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_5555899 : Reaches 5555899 :=
  prepend (m := 5555899) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_5556799 : Reaches 5556799 :=
  prepend (m := 5556799) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5556889 : Reaches 5556889 :=
  prepend (m := 5556889) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5557789 : Reaches 5557789 :=
  prepend (m := 5557789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5566699 : Reaches 5566699 :=
  prepend (m := 5566699) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5566789 : Reaches 5566789 :=
  prepend (m := 5566789) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5567779 : Reaches 5567779 :=
  prepend (m := 5567779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5599999 : Reaches 5599999 :=
  prepend (m := 5599999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_5666689 : Reaches 5666689 :=
  prepend (m := 5666689) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5666779 : Reaches 5666779 :=
  prepend (m := 5666779) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5689999 : Reaches 5689999 :=
  prepend (m := 5689999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_5779999 : Reaches 5779999 :=
  prepend (m := 5779999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_5788999 : Reaches 5788999 :=
  prepend (m := 5788999) (next := 22222) (by decide) orbit_22222
private theorem orbit_5888899 : Reaches 5888899 :=
  prepend (m := 5888899) (next := 22222) (by decide) orbit_22222
private theorem orbit_6666679 : Reaches 6666679 :=
  prepend (m := 6666679) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_6679999 : Reaches 6679999 :=
  prepend (m := 6679999) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_6688999 : Reaches 6688999 :=
  prepend (m := 6688999) (next := 22222) (by decide) orbit_22222
private theorem orbit_6778999 : Reaches 6778999 :=
  prepend (m := 6778999) (next := 133444) (by decide) orbit_133444
private theorem orbit_6788899 : Reaches 6788899 :=
  prepend (m := 6788899) (next := 133444) (by decide) orbit_133444
private theorem orbit_6888889 : Reaches 6888889 :=
  prepend (m := 6888889) (next := 133444) (by decide) orbit_133444
private theorem orbit_7777999 : Reaches 7777999 :=
  prepend (m := 7777999) (next := 133444) (by decide) orbit_133444
private theorem orbit_7778899 : Reaches 7778899 :=
  prepend (m := 7778899) (next := 11145556) (by decide) orbit_11145556
private theorem orbit_7788889 : Reaches 7788889 :=
  prepend (m := 7788889) (next := 11145556) (by decide) orbit_11145556
private theorem orbit_1111168 : Reaches 1111168 :=
  prepend (m := 1111168) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_1111258 : Reaches 1111258 :=
  prepend (m := 1111258) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_1111348 : Reaches 1111348 :=
  prepend (m := 1111348) (next := 48889) (by decide) orbit_48889
private theorem orbit_1111888 : Reaches 1111888 :=
  prepend (m := 1111888) (next := 1999) (by decide) orbit_1999
private theorem orbit_1112248 : Reaches 1112248 :=
  prepend (m := 1112248) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_1112338 : Reaches 1112338 :=
  prepend (m := 1112338) (next := 15679) (by decide) orbit_15679
private theorem orbit_1112788 : Reaches 1112788 :=
  prepend (m := 1112788) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1113688 : Reaches 1113688 :=
  prepend (m := 1113688) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1113778 : Reaches 1113778 :=
  prepend (m := 1113778) (next := 156799) (by decide) orbit_156799
private theorem orbit_1114588 : Reaches 1114588 :=
  prepend (m := 1114588) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1114678 : Reaches 1114678 :=
  prepend (m := 1114678) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1115578 : Reaches 1115578 :=
  prepend (m := 1115578) (next := 445555) (by decide) orbit_445555
private theorem orbit_1115668 : Reaches 1115668 :=
  prepend (m := 1115668) (next := 26677) (by decide) orbit_26677
private theorem orbit_1122238 : Reaches 1122238 :=
  prepend (m := 1122238) (next := 15679) (by decide) orbit_15679
private theorem orbit_1122688 : Reaches 1122688 :=
  prepend (m := 1122688) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1122778 : Reaches 1122778 :=
  prepend (m := 1122778) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1123588 : Reaches 1123588 :=
  prepend (m := 1123588) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1123678 : Reaches 1123678 :=
  prepend (m := 1123678) (next := 156799) (by decide) orbit_156799
private theorem orbit_1124488 : Reaches 1124488 :=
  prepend (m := 1124488) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1124578 : Reaches 1124578 :=
  prepend (m := 1124578) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1124668 : Reaches 1124668 :=
  prepend (m := 1124668) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1125568 : Reaches 1125568 :=
  prepend (m := 1125568) (next := 26677) (by decide) orbit_26677
private theorem orbit_1133488 : Reaches 1133488 :=
  prepend (m := 1133488) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1133578 : Reaches 1133578 :=
  prepend (m := 1133578) (next := 156799) (by decide) orbit_156799
private theorem orbit_1133668 : Reaches 1133668 :=
  prepend (m := 1133668) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1134478 : Reaches 1134478 :=
  prepend (m := 1134478) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1134568 : Reaches 1134568 :=
  prepend (m := 1134568) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1135558 : Reaches 1135558 :=
  prepend (m := 1135558) (next := 16678) (by decide) orbit_16678
private theorem orbit_1138888 : Reaches 1138888 :=
  prepend (m := 1138888) (next := 16777) (by decide) orbit_16777
private theorem orbit_1144468 : Reaches 1144468 :=
  prepend (m := 1144468) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1144558 : Reaches 1144558 :=
  prepend (m := 1144558) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1147888 : Reaches 1147888 :=
  prepend (m := 1147888) (next := 19) (by decide) orbit_19
private theorem orbit_1156888 : Reaches 1156888 :=
  prepend (m := 1156888) (next := 12349) (by decide) orbit_12349
private theorem orbit_1157788 : Reaches 1157788 :=
  prepend (m := 1157788) (next := 19) (by decide) orbit_19
private theorem orbit_1166788 : Reaches 1166788 :=
  prepend (m := 1166788) (next := 12349) (by decide) orbit_12349
private theorem orbit_1167778 : Reaches 1167778 :=
  prepend (m := 1167778) (next := 1112278888) (by decide) orbit_1112278888
private theorem orbit_1222228 : Reaches 1222228 :=
  prepend (m := 1222228) (next := 15679) (by decide) orbit_15679
private theorem orbit_1222588 : Reaches 1222588 :=
  prepend (m := 1222588) (next := 46666) (by decide) orbit_46666
private theorem orbit_1222678 : Reaches 1222678 :=
  prepend (m := 1222678) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1223488 : Reaches 1223488 :=
  prepend (m := 1223488) (next := 445555) (by decide) orbit_445555
private theorem orbit_1223578 : Reaches 1223578 :=
  prepend (m := 1223578) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1223668 : Reaches 1223668 :=
  prepend (m := 1223668) (next := 156799) (by decide) orbit_156799
private theorem orbit_1224478 : Reaches 1224478 :=
  prepend (m := 1224478) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1224568 : Reaches 1224568 :=
  prepend (m := 1224568) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1225558 : Reaches 1225558 :=
  prepend (m := 1225558) (next := 26677) (by decide) orbit_26677
private theorem orbit_1228888 : Reaches 1228888 :=
  prepend (m := 1228888) (next := 16777) (by decide) orbit_16777
private theorem orbit_1233388 : Reaches 1233388 :=
  prepend (m := 1233388) (next := 445555) (by decide) orbit_445555
private theorem orbit_1233478 : Reaches 1233478 :=
  prepend (m := 1233478) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1233568 : Reaches 1233568 :=
  prepend (m := 1233568) (next := 156799) (by decide) orbit_156799
private theorem orbit_1234468 : Reaches 1234468 :=
  prepend (m := 1234468) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1234558 : Reaches 1234558 :=
  prepend (m := 1234558) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1237888 : Reaches 1237888 :=
  prepend (m := 1237888) (next := 7777) (by decide) orbit_7777
private theorem orbit_1244458 : Reaches 1244458 :=
  prepend (m := 1244458) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1246888 : Reaches 1246888 :=
  prepend (m := 1246888) (next := 15679) (by decide) orbit_15679
private theorem orbit_1247788 : Reaches 1247788 :=
  prepend (m := 1247788) (next := 7777) (by decide) orbit_7777
private theorem orbit_1255888 : Reaches 1255888 :=
  prepend (m := 1255888) (next := 15679) (by decide) orbit_15679
private theorem orbit_1256788 : Reaches 1256788 :=
  prepend (m := 1256788) (next := 15679) (by decide) orbit_15679
private theorem orbit_1257778 : Reaches 1257778 :=
  prepend (m := 1257778) (next := 19) (by decide) orbit_19
private theorem orbit_1266688 : Reaches 1266688 :=
  prepend (m := 1266688) (next := 15679) (by decide) orbit_15679
private theorem orbit_1266778 : Reaches 1266778 :=
  prepend (m := 1266778) (next := 12349) (by decide) orbit_12349
private theorem orbit_1333378 : Reaches 1333378 :=
  prepend (m := 1333378) (next := 445555) (by decide) orbit_445555
private theorem orbit_1333468 : Reaches 1333468 :=
  prepend (m := 1333468) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1333558 : Reaches 1333558 :=
  prepend (m := 1333558) (next := 156799) (by decide) orbit_156799
private theorem orbit_1334458 : Reaches 1334458 :=
  prepend (m := 1334458) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1336888 : Reaches 1336888 :=
  prepend (m := 1336888) (next := 12349) (by decide) orbit_12349
private theorem orbit_1337788 : Reaches 1337788 :=
  prepend (m := 1337788) (next := 12349) (by decide) orbit_12349
private theorem orbit_1344448 : Reaches 1344448 :=
  prepend (m := 1344448) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1345888 : Reaches 1345888 :=
  prepend (m := 1345888) (next := 12349) (by decide) orbit_12349
private theorem orbit_1346788 : Reaches 1346788 :=
  prepend (m := 1346788) (next := 12349) (by decide) orbit_12349
private theorem orbit_1347778 : Reaches 1347778 :=
  prepend (m := 1347778) (next := 7777) (by decide) orbit_7777
private theorem orbit_1355788 : Reaches 1355788 :=
  prepend (m := 1355788) (next := 12349) (by decide) orbit_12349
private theorem orbit_1356688 : Reaches 1356688 :=
  prepend (m := 1356688) (next := 12349) (by decide) orbit_12349
private theorem orbit_1356778 : Reaches 1356778 :=
  prepend (m := 1356778) (next := 15679) (by decide) orbit_15679
private theorem orbit_1366678 : Reaches 1366678 :=
  prepend (m := 1366678) (next := 15679) (by decide) orbit_15679
private theorem orbit_1444888 : Reaches 1444888 :=
  prepend (m := 1444888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1445788 : Reaches 1445788 :=
  prepend (m := 1445788) (next := 12349) (by decide) orbit_12349
private theorem orbit_1446688 : Reaches 1446688 :=
  prepend (m := 1446688) (next := 12349) (by decide) orbit_12349
private theorem orbit_1446778 : Reaches 1446778 :=
  prepend (m := 1446778) (next := 12349) (by decide) orbit_12349
private theorem orbit_1455688 : Reaches 1455688 :=
  prepend (m := 1455688) (next := 12349) (by decide) orbit_12349
private theorem orbit_1455778 : Reaches 1455778 :=
  prepend (m := 1455778) (next := 12349) (by decide) orbit_12349
private theorem orbit_1456678 : Reaches 1456678 :=
  prepend (m := 1456678) (next := 12349) (by decide) orbit_12349
private theorem orbit_1466668 : Reaches 1466668 :=
  prepend (m := 1466668) (next := 15679) (by decide) orbit_15679
private theorem orbit_1555588 : Reaches 1555588 :=
  prepend (m := 1555588) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_1555678 : Reaches 1555678 :=
  prepend (m := 1555678) (next := 12349) (by decide) orbit_12349
private theorem orbit_1556668 : Reaches 1556668 :=
  prepend (m := 1556668) (next := 12349) (by decide) orbit_12349
private theorem orbit_1588888 : Reaches 1588888 :=
  prepend (m := 1588888) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_1678888 : Reaches 1678888 :=
  prepend (m := 1678888) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_1777888 : Reaches 1777888 :=
  prepend (m := 1777888) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_2222488 : Reaches 2222488 :=
  prepend (m := 2222488) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_2222578 : Reaches 2222578 :=
  prepend (m := 2222578) (next := 46666) (by decide) orbit_46666
private theorem orbit_2222668 : Reaches 2222668 :=
  prepend (m := 2222668) (next := 12349) (by decide) orbit_12349
private theorem orbit_2223388 : Reaches 2223388 :=
  prepend (m := 2223388) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_2223478 : Reaches 2223478 :=
  prepend (m := 2223478) (next := 445555) (by decide) orbit_445555
private theorem orbit_2223568 : Reaches 2223568 :=
  prepend (m := 2223568) (next := 333388) (by decide) orbit_333388
private theorem orbit_2224468 : Reaches 2224468 :=
  prepend (m := 2224468) (next := 333388) (by decide) orbit_333388
private theorem orbit_2224558 : Reaches 2224558 :=
  prepend (m := 2224558) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2227888 : Reaches 2227888 :=
  prepend (m := 2227888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2233378 : Reaches 2233378 :=
  prepend (m := 2233378) (next := 445555) (by decide) orbit_445555
private theorem orbit_2233468 : Reaches 2233468 :=
  prepend (m := 2233468) (next := 333388) (by decide) orbit_333388
private theorem orbit_2233558 : Reaches 2233558 :=
  prepend (m := 2233558) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2234458 : Reaches 2234458 :=
  prepend (m := 2234458) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2236888 : Reaches 2236888 :=
  prepend (m := 2236888) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2237788 : Reaches 2237788 :=
  prepend (m := 2237788) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2244448 : Reaches 2244448 :=
  prepend (m := 2244448) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2245888 : Reaches 2245888 :=
  prepend (m := 2245888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2246788 : Reaches 2246788 :=
  prepend (m := 2246788) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2247778 : Reaches 2247778 :=
  prepend (m := 2247778) (next := 14599) (by decide) orbit_14599
private theorem orbit_2255788 : Reaches 2255788 :=
  prepend (m := 2255788) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2256688 : Reaches 2256688 :=
  prepend (m := 2256688) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2256778 : Reaches 2256778 :=
  prepend (m := 2256778) (next := 16777) (by decide) orbit_16777
private theorem orbit_2266678 : Reaches 2266678 :=
  prepend (m := 2266678) (next := 16777) (by decide) orbit_16777
private theorem orbit_2333368 : Reaches 2333368 :=
  prepend (m := 2333368) (next := 445555) (by decide) orbit_445555
private theorem orbit_2333458 : Reaches 2333458 :=
  prepend (m := 2333458) (next := 333388) (by decide) orbit_333388
private theorem orbit_2334448 : Reaches 2334448 :=
  prepend (m := 2334448) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_2335888 : Reaches 2335888 :=
  prepend (m := 2335888) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2336788 : Reaches 2336788 :=
  prepend (m := 2336788) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2337778 : Reaches 2337778 :=
  prepend (m := 2337778) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2344888 : Reaches 2344888 :=
  prepend (m := 2344888) (next := 12349) (by decide) orbit_12349
private theorem orbit_2345788 : Reaches 2345788 :=
  prepend (m := 2345788) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2346688 : Reaches 2346688 :=
  prepend (m := 2346688) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2346778 : Reaches 2346778 :=
  prepend (m := 2346778) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2355688 : Reaches 2355688 :=
  prepend (m := 2355688) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2355778 : Reaches 2355778 :=
  prepend (m := 2355778) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2356678 : Reaches 2356678 :=
  prepend (m := 2356678) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2366668 : Reaches 2366668 :=
  prepend (m := 2366668) (next := 16777) (by decide) orbit_16777
private theorem orbit_2444788 : Reaches 2444788 :=
  prepend (m := 2444788) (next := 12349) (by decide) orbit_12349
private theorem orbit_2445688 : Reaches 2445688 :=
  prepend (m := 2445688) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2445778 : Reaches 2445778 :=
  prepend (m := 2445778) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2446678 : Reaches 2446678 :=
  prepend (m := 2446678) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2455588 : Reaches 2455588 :=
  prepend (m := 2455588) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2455678 : Reaches 2455678 :=
  prepend (m := 2455678) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2456668 : Reaches 2456668 :=
  prepend (m := 2456668) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2488888 : Reaches 2488888 :=
  prepend (m := 2488888) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_2555578 : Reaches 2555578 :=
  prepend (m := 2555578) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_2555668 : Reaches 2555668 :=
  prepend (m := 2555668) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_2578888 : Reaches 2578888 :=
  prepend (m := 2578888) (next := 4444444) (by decide) orbit_4444444
private theorem orbit_2668888 : Reaches 2668888 :=
  prepend (m := 2668888) (next := 6688) (by decide) orbit_6688
private theorem orbit_2677888 : Reaches 2677888 :=
  prepend (m := 2677888) (next := 1234) (by decide) orbit_1234
private theorem orbit_2777788 : Reaches 2777788 :=
  prepend (m := 2777788) (next := 1234) (by decide) orbit_1234
private theorem orbit_3333358 : Reaches 3333358 :=
  prepend (m := 3333358) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_3333448 : Reaches 3333448 :=
  prepend (m := 3333448) (next := 3344455) (by decide) orbit_3344455
private theorem orbit_3334888 : Reaches 3334888 :=
  prepend (m := 3334888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3335788 : Reaches 3335788 :=
  prepend (m := 3335788) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3336688 : Reaches 3336688 :=
  prepend (m := 3336688) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3336778 : Reaches 3336778 :=
  prepend (m := 3336778) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3344788 : Reaches 3344788 :=
  prepend (m := 3344788) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3345688 : Reaches 3345688 :=
  prepend (m := 3345688) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3345778 : Reaches 3345778 :=
  prepend (m := 3345778) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3346678 : Reaches 3346678 :=
  prepend (m := 3346678) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3355588 : Reaches 3355588 :=
  prepend (m := 3355588) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3355678 : Reaches 3355678 :=
  prepend (m := 3355678) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3356668 : Reaches 3356668 :=
  prepend (m := 3356668) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3388888 : Reaches 3388888 :=
  prepend (m := 3388888) (next := 2225566) (by decide) orbit_2225566
private theorem orbit_3444688 : Reaches 3444688 :=
  prepend (m := 3444688) (next := 12349) (by decide) orbit_12349
private theorem orbit_3444778 : Reaches 3444778 :=
  prepend (m := 3444778) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3445588 : Reaches 3445588 :=
  prepend (m := 3445588) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3445678 : Reaches 3445678 :=
  prepend (m := 3445678) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3446668 : Reaches 3446668 :=
  prepend (m := 3446668) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3455578 : Reaches 3455578 :=
  prepend (m := 3455578) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3455668 : Reaches 3455668 :=
  prepend (m := 3455668) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3478888 : Reaches 3478888 :=
  prepend (m := 3478888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3555568 : Reaches 3555568 :=
  prepend (m := 3555568) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_3568888 : Reaches 3568888 :=
  prepend (m := 3568888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3577888 : Reaches 3577888 :=
  prepend (m := 3577888) (next := 1122223339) (by decide) orbit_1122223339
private theorem orbit_3667888 : Reaches 3667888 :=
  prepend (m := 3667888) (next := 16678) (by decide) orbit_16678
private theorem orbit_3677788 : Reaches 3677788 :=
  prepend (m := 3677788) (next := 16678) (by decide) orbit_16678
private theorem orbit_3777778 : Reaches 3777778 :=
  prepend (m := 3777778) (next := 16678) (by decide) orbit_16678
private theorem orbit_4444588 : Reaches 4444588 :=
  prepend (m := 4444588) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4444678 : Reaches 4444678 :=
  prepend (m := 4444678) (next := 12349) (by decide) orbit_12349
private theorem orbit_4445578 : Reaches 4445578 :=
  prepend (m := 4445578) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_4445668 : Reaches 4445668 :=
  prepend (m := 4445668) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4455568 : Reaches 4455568 :=
  prepend (m := 4455568) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4468888 : Reaches 4468888 :=
  prepend (m := 4468888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4477888 : Reaches 4477888 :=
  prepend (m := 4477888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4555558 : Reaches 4555558 :=
  prepend (m := 4555558) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4558888 : Reaches 4558888 :=
  prepend (m := 4558888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4567888 : Reaches 4567888 :=
  prepend (m := 4567888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4577788 : Reaches 4577788 :=
  prepend (m := 4577788) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4666888 : Reaches 4666888 :=
  prepend (m := 4666888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4667788 : Reaches 4667788 :=
  prepend (m := 4667788) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4677778 : Reaches 4677778 :=
  prepend (m := 4677778) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5557888 : Reaches 5557888 :=
  prepend (m := 5557888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5566888 : Reaches 5566888 :=
  prepend (m := 5566888) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5567788 : Reaches 5567788 :=
  prepend (m := 5567788) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5577778 : Reaches 5577778 :=
  prepend (m := 5577778) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5666788 : Reaches 5666788 :=
  prepend (m := 5666788) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_5667778 : Reaches 5667778 :=
  prepend (m := 5667778) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_6666688 : Reaches 6666688 :=
  prepend (m := 6666688) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_6666778 : Reaches 6666778 :=
  prepend (m := 6666778) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_7888888 : Reaches 7888888 :=
  prepend (m := 7888888) (next := 133444) (by decide) orbit_133444
private theorem orbit_1111177 : Reaches 1111177 :=
  prepend (m := 1111177) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_1111267 : Reaches 1111267 :=
  prepend (m := 1111267) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_1111357 : Reaches 1111357 :=
  prepend (m := 1111357) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1111447 : Reaches 1111447 :=
  prepend (m := 1111447) (next := 111178) (by decide) orbit_111178
private theorem orbit_1112257 : Reaches 1112257 :=
  prepend (m := 1112257) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1112347 : Reaches 1112347 :=
  prepend (m := 1112347) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_1113337 : Reaches 1113337 :=
  prepend (m := 1113337) (next := 7777) (by decide) orbit_7777
private theorem orbit_1114777 : Reaches 1114777 :=
  prepend (m := 1114777) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1115677 : Reaches 1115677 :=
  prepend (m := 1115677) (next := 445555) (by decide) orbit_445555
private theorem orbit_1116667 : Reaches 1116667 :=
  prepend (m := 1116667) (next := 22222) (by decide) orbit_22222
private theorem orbit_1122247 : Reaches 1122247 :=
  prepend (m := 1122247) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_1122337 : Reaches 1122337 :=
  prepend (m := 1122337) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_1123777 : Reaches 1123777 :=
  prepend (m := 1123777) (next := 156799) (by decide) orbit_156799
private theorem orbit_1124677 : Reaches 1124677 :=
  prepend (m := 1124677) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1125577 : Reaches 1125577 :=
  prepend (m := 1125577) (next := 445555) (by decide) orbit_445555
private theorem orbit_1125667 : Reaches 1125667 :=
  prepend (m := 1125667) (next := 26677) (by decide) orbit_26677
private theorem orbit_1133677 : Reaches 1133677 :=
  prepend (m := 1133677) (next := 156799) (by decide) orbit_156799
private theorem orbit_1134577 : Reaches 1134577 :=
  prepend (m := 1134577) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1134667 : Reaches 1134667 :=
  prepend (m := 1134667) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1135567 : Reaches 1135567 :=
  prepend (m := 1135567) (next := 26677) (by decide) orbit_26677
private theorem orbit_1144477 : Reaches 1144477 :=
  prepend (m := 1144477) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1144567 : Reaches 1144567 :=
  prepend (m := 1144567) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1145557 : Reaches 1145557 :=
  prepend (m := 1145557) (next := 11566) (by decide) orbit_11566
private theorem orbit_1222237 : Reaches 1222237 :=
  prepend (m := 1222237) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_1222777 : Reaches 1222777 :=
  prepend (m := 1222777) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1223677 : Reaches 1223677 :=
  prepend (m := 1223677) (next := 156799) (by decide) orbit_156799
private theorem orbit_1224577 : Reaches 1224577 :=
  prepend (m := 1224577) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1224667 : Reaches 1224667 :=
  prepend (m := 1224667) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1225567 : Reaches 1225567 :=
  prepend (m := 1225567) (next := 445555) (by decide) orbit_445555
private theorem orbit_1233577 : Reaches 1233577 :=
  prepend (m := 1233577) (next := 156799) (by decide) orbit_156799
private theorem orbit_1233667 : Reaches 1233667 :=
  prepend (m := 1233667) (next := 156799) (by decide) orbit_156799
private theorem orbit_1234477 : Reaches 1234477 :=
  prepend (m := 1234477) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1234567 : Reaches 1234567 :=
  prepend (m := 1234567) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1235557 : Reaches 1235557 :=
  prepend (m := 1235557) (next := 26677) (by decide) orbit_26677
private theorem orbit_1244467 : Reaches 1244467 :=
  prepend (m := 1244467) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1244557 : Reaches 1244557 :=
  prepend (m := 1244557) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1267777 : Reaches 1267777 :=
  prepend (m := 1267777) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_1333477 : Reaches 1333477 :=
  prepend (m := 1333477) (next := 11566) (by decide) orbit_11566
private theorem orbit_1333567 : Reaches 1333567 :=
  prepend (m := 1333567) (next := 156799) (by decide) orbit_156799
private theorem orbit_1334467 : Reaches 1334467 :=
  prepend (m := 1334467) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1334557 : Reaches 1334557 :=
  prepend (m := 1334557) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1344457 : Reaches 1344457 :=
  prepend (m := 1344457) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1357777 : Reaches 1357777 :=
  prepend (m := 1357777) (next := 19) (by decide) orbit_19
private theorem orbit_1366777 : Reaches 1366777 :=
  prepend (m := 1366777) (next := 19) (by decide) orbit_19
private theorem orbit_1444447 : Reaches 1444447 :=
  prepend (m := 1444447) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1447777 : Reaches 1447777 :=
  prepend (m := 1447777) (next := 12349) (by decide) orbit_12349
private theorem orbit_1456777 : Reaches 1456777 :=
  prepend (m := 1456777) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_1466677 : Reaches 1466677 :=
  prepend (m := 1466677) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_1555777 : Reaches 1555777 :=
  prepend (m := 1555777) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_1556677 : Reaches 1556677 :=
  prepend (m := 1556677) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1566667 : Reaches 1566667 :=
  prepend (m := 1566667) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2222227 : Reaches 2222227 :=
  prepend (m := 2222227) (next := 15679) (by decide) orbit_15679
private theorem orbit_2222677 : Reaches 2222677 :=
  prepend (m := 2222677) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2223577 : Reaches 2223577 :=
  prepend (m := 2223577) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2223667 : Reaches 2223667 :=
  prepend (m := 2223667) (next := 156799) (by decide) orbit_156799
private theorem orbit_2224477 : Reaches 2224477 :=
  prepend (m := 2224477) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2224567 : Reaches 2224567 :=
  prepend (m := 2224567) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2225557 : Reaches 2225557 :=
  prepend (m := 2225557) (next := 26677) (by decide) orbit_26677
private theorem orbit_2233477 : Reaches 2233477 :=
  prepend (m := 2233477) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2233567 : Reaches 2233567 :=
  prepend (m := 2233567) (next := 156799) (by decide) orbit_156799
private theorem orbit_2234467 : Reaches 2234467 :=
  prepend (m := 2234467) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2234557 : Reaches 2234557 :=
  prepend (m := 2234557) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2244457 : Reaches 2244457 :=
  prepend (m := 2244457) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2257777 : Reaches 2257777 :=
  prepend (m := 2257777) (next := 19) (by decide) orbit_19
private theorem orbit_2266777 : Reaches 2266777 :=
  prepend (m := 2266777) (next := 12349) (by decide) orbit_12349
private theorem orbit_2333377 : Reaches 2333377 :=
  prepend (m := 2333377) (next := 445555) (by decide) orbit_445555
private theorem orbit_2333467 : Reaches 2333467 :=
  prepend (m := 2333467) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2333557 : Reaches 2333557 :=
  prepend (m := 2333557) (next := 156799) (by decide) orbit_156799
private theorem orbit_2334457 : Reaches 2334457 :=
  prepend (m := 2334457) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2344447 : Reaches 2344447 :=
  prepend (m := 2344447) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2347777 : Reaches 2347777 :=
  prepend (m := 2347777) (next := 7777) (by decide) orbit_7777
private theorem orbit_2356777 : Reaches 2356777 :=
  prepend (m := 2356777) (next := 15679) (by decide) orbit_15679
private theorem orbit_2366677 : Reaches 2366677 :=
  prepend (m := 2366677) (next := 15679) (by decide) orbit_15679
private theorem orbit_2446777 : Reaches 2446777 :=
  prepend (m := 2446777) (next := 12349) (by decide) orbit_12349
private theorem orbit_2455777 : Reaches 2455777 :=
  prepend (m := 2455777) (next := 12349) (by decide) orbit_12349
private theorem orbit_2456677 : Reaches 2456677 :=
  prepend (m := 2456677) (next := 12349) (by decide) orbit_12349
private theorem orbit_2466667 : Reaches 2466667 :=
  prepend (m := 2466667) (next := 15679) (by decide) orbit_15679
private theorem orbit_2555677 : Reaches 2555677 :=
  prepend (m := 2555677) (next := 12349) (by decide) orbit_12349
private theorem orbit_2556667 : Reaches 2556667 :=
  prepend (m := 2556667) (next := 12349) (by decide) orbit_12349
private theorem orbit_3333367 : Reaches 3333367 :=
  prepend (m := 3333367) (next := 445555) (by decide) orbit_445555
private theorem orbit_3333457 : Reaches 3333457 :=
  prepend (m := 3333457) (next := 333388) (by decide) orbit_333388
private theorem orbit_3334447 : Reaches 3334447 :=
  prepend (m := 3334447) (next := 1111222) (by decide) orbit_1111222
private theorem orbit_3337777 : Reaches 3337777 :=
  prepend (m := 3337777) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3346777 : Reaches 3346777 :=
  prepend (m := 3346777) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_3355777 : Reaches 3355777 :=
  prepend (m := 3355777) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3356677 : Reaches 3356677 :=
  prepend (m := 3356677) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_3366667 : Reaches 3366667 :=
  prepend (m := 3366667) (next := 16777) (by decide) orbit_16777
private theorem orbit_3445777 : Reaches 3445777 :=
  prepend (m := 3445777) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_3446677 : Reaches 3446677 :=
  prepend (m := 3446677) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_3455677 : Reaches 3455677 :=
  prepend (m := 3455677) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_3456667 : Reaches 3456667 :=
  prepend (m := 3456667) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_3555577 : Reaches 3555577 :=
  prepend (m := 3555577) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_3555667 : Reaches 3555667 :=
  prepend (m := 3555667) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_4444777 : Reaches 4444777 :=
  prepend (m := 4444777) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_4445677 : Reaches 4445677 :=
  prepend (m := 4445677) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4446667 : Reaches 4446667 :=
  prepend (m := 4446667) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4455577 : Reaches 4455577 :=
  prepend (m := 4455577) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4455667 : Reaches 4455667 :=
  prepend (m := 4455667) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4555567 : Reaches 4555567 :=
  prepend (m := 4555567) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_4777777 : Reaches 4777777 :=
  prepend (m := 4777777) (next := 16678) (by decide) orbit_16678
private theorem orbit_5555557 : Reaches 5555557 :=
  prepend (m := 5555557) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_5677777 : Reaches 5677777 :=
  prepend (m := 5677777) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_6667777 : Reaches 6667777 :=
  prepend (m := 6667777) (next := 133333444) (by decide) orbit_133333444
private theorem orbit_1111366 : Reaches 1111366 :=
  prepend (m := 1111366) (next := 15679) (by decide) orbit_15679
private theorem orbit_1111456 : Reaches 1111456 :=
  prepend (m := 1111456) (next := 7777) (by decide) orbit_7777
private theorem orbit_1112266 : Reaches 1112266 :=
  prepend (m := 1112266) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_1112356 : Reaches 1112356 :=
  prepend (m := 1112356) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1112446 : Reaches 1112446 :=
  prepend (m := 1112446) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1113346 : Reaches 1113346 :=
  prepend (m := 1113346) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1122256 : Reaches 1122256 :=
  prepend (m := 1122256) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1122346 : Reaches 1122346 :=
  prepend (m := 1122346) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1123336 : Reaches 1123336 :=
  prepend (m := 1123336) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1126666 : Reaches 1126666 :=
  prepend (m := 1126666) (next := 22222) (by decide) orbit_22222
private theorem orbit_1135666 : Reaches 1135666 :=
  prepend (m := 1135666) (next := 11566) (by decide) orbit_11566
private theorem orbit_1144666 : Reaches 1144666 :=
  prepend (m := 1144666) (next := 11566) (by decide) orbit_11566
private theorem orbit_1145566 : Reaches 1145566 :=
  prepend (m := 1145566) (next := 11566) (by decide) orbit_11566
private theorem orbit_1155556 : Reaches 1155556 :=
  prepend (m := 1155556) (next := 12222289) (by decide) orbit_12222289
private theorem orbit_1222246 : Reaches 1222246 :=
  prepend (m := 1222246) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1222336 : Reaches 1222336 :=
  prepend (m := 1222336) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1225666 : Reaches 1225666 :=
  prepend (m := 1225666) (next := 26677) (by decide) orbit_26677
private theorem orbit_1234666 : Reaches 1234666 :=
  prepend (m := 1234666) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1235566 : Reaches 1235566 :=
  prepend (m := 1235566) (next := 26677) (by decide) orbit_26677
private theorem orbit_1244566 : Reaches 1244566 :=
  prepend (m := 1244566) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1245556 : Reaches 1245556 :=
  prepend (m := 1245556) (next := 11566) (by decide) orbit_11566
private theorem orbit_1333666 : Reaches 1333666 :=
  prepend (m := 1333666) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1334566 : Reaches 1334566 :=
  prepend (m := 1334566) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1335556 : Reaches 1335556 :=
  prepend (m := 1335556) (next := 26677) (by decide) orbit_26677
private theorem orbit_1344466 : Reaches 1344466 :=
  prepend (m := 1344466) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1344556 : Reaches 1344556 :=
  prepend (m := 1344556) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1444456 : Reaches 1444456 :=
  prepend (m := 1444456) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_1666666 : Reaches 1666666 :=
  prepend (m := 1666666) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_2222236 : Reaches 2222236 :=
  prepend (m := 2222236) (next := 1177777) (by decide) orbit_1177777
private theorem orbit_2224666 : Reaches 2224666 :=
  prepend (m := 2224666) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2233666 : Reaches 2233666 :=
  prepend (m := 2233666) (next := 156799) (by decide) orbit_156799
private theorem orbit_2234566 : Reaches 2234566 :=
  prepend (m := 2234566) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2235556 : Reaches 2235556 :=
  prepend (m := 2235556) (next := 26677) (by decide) orbit_26677
private theorem orbit_2244466 : Reaches 2244466 :=
  prepend (m := 2244466) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2244556 : Reaches 2244556 :=
  prepend (m := 2244556) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2333566 : Reaches 2333566 :=
  prepend (m := 2333566) (next := 156799) (by decide) orbit_156799
private theorem orbit_2334466 : Reaches 2334466 :=
  prepend (m := 2334466) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2334556 : Reaches 2334556 :=
  prepend (m := 2334556) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2344456 : Reaches 2344456 :=
  prepend (m := 2344456) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2444446 : Reaches 2444446 :=
  prepend (m := 2444446) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2566666 : Reaches 2566666 :=
  prepend (m := 2566666) (next := 4448899) (by decide) orbit_4448899
private theorem orbit_3333466 : Reaches 3333466 :=
  prepend (m := 3333466) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_3333556 : Reaches 3333556 :=
  prepend (m := 3333556) (next := 156799) (by decide) orbit_156799
private theorem orbit_3334456 : Reaches 3334456 :=
  prepend (m := 3334456) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_3344446 : Reaches 3344446 :=
  prepend (m := 3344446) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_3466666 : Reaches 3466666 :=
  prepend (m := 3466666) (next := 15679) (by decide) orbit_15679
private theorem orbit_3556666 : Reaches 3556666 :=
  prepend (m := 3556666) (next := 12349) (by decide) orbit_12349
private theorem orbit_4456666 : Reaches 4456666 :=
  prepend (m := 4456666) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_4555666 : Reaches 4555666 :=
  prepend (m := 4555666) (next := 123334444) (by decide) orbit_123334444
private theorem orbit_5555566 : Reaches 5555566 :=
  prepend (m := 5555566) (next := 777777778) (by decide) orbit_777777778
private theorem orbit_1111555 : Reaches 1111555 :=
  prepend (m := 1111555) (next := 666778888) (by decide) orbit_666778888
private theorem orbit_1112455 : Reaches 1112455 :=
  prepend (m := 1112455) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_1113355 : Reaches 1113355 :=
  prepend (m := 1113355) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1113445 : Reaches 1113445 :=
  prepend (m := 1113445) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1122355 : Reaches 1122355 :=
  prepend (m := 1122355) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_1122445 : Reaches 1122445 :=
  prepend (m := 1122445) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_1123345 : Reaches 1123345 :=
  prepend (m := 1123345) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1133335 : Reaches 1133335 :=
  prepend (m := 1133335) (next := 11123389) (by decide) orbit_11123389
private theorem orbit_1222255 : Reaches 1222255 :=
  prepend (m := 1222255) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_1222345 : Reaches 1222345 :=
  prepend (m := 1222345) (next := 12223378) (by decide) orbit_12223378
private theorem orbit_1223335 : Reaches 1223335 :=
  prepend (m := 1223335) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_11111122 : Reaches 11111122 :=
  prepend (m := 11111122) (next := 88888888) (by decide) orbit_88888888
private theorem orbit_1255555 : Reaches 1255555 :=
  prepend (m := 1255555) (next := 11111122) (by decide) orbit_11111122
private theorem orbit_1345555 : Reaches 1345555 :=
  prepend (m := 1345555) (next := 11566) (by decide) orbit_11566
private theorem orbit_1444555 : Reaches 1444555 :=
  prepend (m := 1444555) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2222245 : Reaches 2222245 :=
  prepend (m := 2222245) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2222335 : Reaches 2222335 :=
  prepend (m := 2222335) (next := 557788888) (by decide) orbit_557788888
private theorem orbit_2245555 : Reaches 2245555 :=
  prepend (m := 2245555) (next := 11566) (by decide) orbit_11566
private theorem orbit_2335555 : Reaches 2335555 :=
  prepend (m := 2335555) (next := 26677) (by decide) orbit_26677
private theorem orbit_2344555 : Reaches 2344555 :=
  prepend (m := 2344555) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_2444455 : Reaches 2444455 :=
  prepend (m := 2444455) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_3334555 : Reaches 3334555 :=
  prepend (m := 3334555) (next := 667777888) (by decide) orbit_667777888
private theorem orbit_3444445 : Reaches 3444445 :=
  prepend (m := 3444445) (next := 667777888) (by decide) orbit_667777888

private def starts : ℕ → ℕ → List ℕ
  | 0, 1 => [1]
  | 0, 2 => []
  | 0, 3 => []
  | 0, 4 => []
  | 0, 5 => []
  | 0, 6 => []
  | 0, 7 => []
  | 0, 8 => []
  | 0, 9 => []
  | 1, 1 => []
  | 1, 2 => []
  | 1, 3 => []
  | 1, 4 => []
  | 1, 5 => [55]
  | 1, 6 => [46]
  | 1, 7 => [37]
  | 1, 8 => [28]
  | 1, 9 => [19]
  | 2, 1 => []
  | 2, 2 => []
  | 2, 3 => []
  | 2, 4 => [244, 334]
  | 2, 5 => [145, 235]
  | 2, 6 => [136, 226]
  | 2, 7 => [127, 577, 667]
  | 2, 8 => [118, 388, 478, 568]
  | 2, 9 => [199, 289, 379, 469, 559]
  | 3, 1 => []
  | 3, 2 => []
  | 3, 3 => [1333, 2233]
  | 3, 4 => [1144, 1234, 2224]
  | 3, 5 => [1135, 1225, 4555]
  | 3, 6 => [1126, 1666, 2566, 3466, 3556, 4456]
  | 3, 7 => [1117, 1477, 1567, 2377, 2467, 2557, 3367, 3457, 4447, 7777]
  | 3, 8 => [1288, 1378, 1468, 1558, 2278, 2368, 2458, 3358, 3448, 4888, 5788, 6688, 6778]
  | 3, 9 => [1189, 1279, 1369, 1459, 1999, 2269, 2359, 2449, 2899, 3349, 3799, 3889, 4699, 4789, 5599, 5689, 5779, 6679]
  | 4, 1 => []
  | 4, 2 => [22222]
  | 4, 3 => [11233, 12223]
  | 4, 4 => [11134, 11224, 34444]
  | 4, 5 => [11125, 13555, 14455, 22555, 23455, 24445, 33355, 33445]
  | 4, 6 => [11116, 11566, 12466, 12556, 13366, 13456, 14446, 22366, 22456, 23356, 23446, 33346, 46666, 55666]
  | 4, 7 => [11377, 11467, 11557, 12277, 12367, 12457, 13357, 13447, 16777, 22267, 22357, 22447, 23347, 25777, 26677, 33337, 34777, 35677, 36667, 44677, 45577, 45667, 55567]
  | 4, 8 => [11188, 11278, 11368, 11458, 12268, 12358, 12448, 13348, 13888, 14788, 15688, 15778, 16678, 22258, 22348, 22888, 23338, 23788, 24688, 24778, 25588, 25678, 26668, 33688, 33778, 34588, 34678, 35578, 35668, 44488, 44578, 44668, 45568, 55558, 58888, 67888, 77788]
  | 4, 9 => [11179, 11269, 11359, 11449, 11899, 12259, 12349, 12799, 12889, 13339, 13699, 13789, 14599, 14689, 14779, 15589, 15679, 16669, 19999, 22249, 22339, 22699, 22789, 23599, 23689, 23779, 24499, 24589, 24679, 25579, 25669, 28999, 33499, 33589, 33679, 34489, 34579, 34669, 35569, 37999, 38899, 44479, 44569, 45559, 46999, 47899, 48889, 55999, 56899, 57799, 57889, 66799, 66889, 67789, 77779]
  | 5, 1 => []
  | 5, 2 => [112222]
  | 5, 3 => [111133, 111223]
  | 5, 4 => [111124, 124444, 133444, 223444, 233344, 333334]
  | 5, 5 => [111115, 112555, 113455, 114445, 122455, 123355, 123445, 133345, 222355, 222445, 223345, 233335, 355555, 445555]
  | 5, 6 => [111466, 111556, 112366, 112456, 113356, 113446, 122266, 122356, 122446, 123346, 133336, 136666, 145666, 155566, 222256, 222346, 223336, 226666, 235666, 244666, 245566, 255556, 334666, 335566, 344566, 345556, 444466, 444556]
  | 5, 7 => [111277, 111367, 111457, 112267, 112357, 112447, 113347, 115777, 116677, 122257, 122347, 123337, 124777, 125677, 126667, 133777, 134677, 135577, 135667, 144577, 144667, 145567, 155557, 222247, 222337, 223777, 224677, 225577, 225667, 233677, 234577, 234667, 235567, 244477, 244567, 245557, 277777, 333577, 333667, 334477, 334567, 335557, 344467, 344557, 367777, 444457, 457777, 466777, 556777, 566677, 666667]
  | 5, 8 => [111178, 111268, 111358, 111448, 112258, 112348, 112888, 113338, 113788, 114688, 114778, 115588, 115678, 116668, 122248, 122338, 122788, 123688, 123778, 124588, 124678, 125578, 125668, 133588, 133678, 134488, 134578, 134668, 135568, 144478, 144568, 145558, 148888, 157888, 166888, 167788, 177778, 222238, 222688, 222778, 223588, 223678, 224488, 224578, 224668, 225568, 233488, 233578, 233668, 234478, 234568, 235558, 238888, 244468, 244558, 247888, 256888, 257788, 266788, 267778, 333388, 333478, 333568, 334468, 334558, 337888, 344458, 346888, 347788, 355888, 356788, 357778, 366688, 366778, 444448, 445888, 446788, 447778, 455788, 456688, 456778, 466678, 555688, 555778, 556678, 566668, 688888, 778888]
  | 5, 9 => [111169, 111259, 111349, 111799, 111889, 112249, 112339, 112699, 112789, 113599, 113689, 113779, 114499, 114589, 114679, 115579, 115669, 118999, 122239, 122599, 122689, 122779, 123499, 123589, 123679, 124489, 124579, 124669, 125569, 127999, 128899, 133399, 133489, 133579, 133669, 134479, 134569, 135559, 136999, 137899, 138889, 144469, 144559, 145999, 146899, 147799, 147889, 155899, 156799, 156889, 157789, 166699, 166789, 167779, 199999, 222229, 222499, 222589, 222679, 223399, 223489, 223579, 223669, 224479, 224569, 225559, 226999, 227899, 228889, 233389, 233479, 233569, 234469, 234559, 235999, 236899, 237799, 237889, 244459, 244999, 245899, 246799, 246889, 247789, 255799, 255889, 256699, 256789, 257779, 266689, 266779, 289999, 333379, 333469, 333559, 334459, 334999, 335899, 336799, 336889, 337789, 344449, 344899, 345799, 345889, 346699, 346789, 347779, 355699, 355789, 356689, 356779, 366679, 379999, 388999, 444799, 444889, 445699, 445789, 446689, 446779, 455599, 455689, 455779, 456679, 466669, 469999, 478999, 488899, 555589, 555679, 556669, 559999, 568999, 577999, 578899, 588889, 667999, 668899, 677899, 678889, 777799, 777889]
  | 6, 1 => []
  | 6, 2 => [1111222]
  | 6, 3 => [1111123, 1333333, 2233333]
  | 6, 4 => [1111114, 1114444, 1123444, 1133344, 1222444, 1223344, 1233334, 2222344, 2223334, 4444444]
  | 6, 5 => [1111555, 1112455, 1113355, 1113445, 1122355, 1122445, 1123345, 1133335, 1222255, 1222345, 1223335, 1255555, 1345555, 1444555, 2222245, 2222335, 2245555, 2335555, 2344555, 2444455, 3334555, 3344455, 3444445]
  | 6, 6 => [1111366, 1111456, 1112266, 1112356, 1112446, 1113346, 1122256, 1122346, 1123336, 1126666, 1135666, 1144666, 1145566, 1155556, 1222246, 1222336, 1225666, 1234666, 1235566, 1244566, 1245556, 1333666, 1334566, 1335556, 1344466, 1344556, 1444456, 1666666, 2222236, 2224666, 2225566, 2233666, 2234566, 2235556, 2244466, 2244556, 2333566, 2334466, 2334556, 2344456, 2444446, 2566666, 3333466, 3333556, 3334456, 3344446, 3466666, 3556666, 4456666, 4555666, 5555566]
  | 6, 7 => [1111177, 1111267, 1111357, 1111447, 1112257, 1112347, 1113337, 1114777, 1115677, 1116667, 1122247, 1122337, 1123777, 1124677, 1125577, 1125667, 1133677, 1134577, 1134667, 1135567, 1144477, 1144567, 1145557, 1177777, 1222237, 1222777, 1223677, 1224577, 1224667, 1225567, 1233577, 1233667, 1234477, 1234567, 1235557, 1244467, 1244557, 1267777, 1333477, 1333567, 1334467, 1334557, 1344457, 1357777, 1366777, 1444447, 1447777, 1456777, 1466677, 1555777, 1556677, 1566667, 2222227, 2222677, 2223577, 2223667, 2224477, 2224567, 2225557, 2233477, 2233567, 2234467, 2234557, 2244457, 2257777, 2266777, 2333377, 2333467, 2333557, 2334457, 2344447, 2347777, 2356777, 2366677, 2446777, 2455777, 2456677, 2466667, 2555677, 2556667, 3333367, 3333457, 3334447, 3337777, 3346777, 3355777, 3356677, 3366667, 3445777, 3446677, 3455677, 3456667, 3555577, 3555667, 4444777, 4445677, 4446667, 4455577, 4455667, 4555567, 4777777, 5555557, 5677777, 6667777]
  | 6, 8 => [1111168, 1111258, 1111348, 1111888, 1112248, 1112338, 1112788, 1113688, 1113778, 1114588, 1114678, 1115578, 1115668, 1122238, 1122688, 1122778, 1123588, 1123678, 1124488, 1124578, 1124668, 1125568, 1133488, 1133578, 1133668, 1134478, 1134568, 1135558, 1138888, 1144468, 1144558, 1147888, 1156888, 1157788, 1166788, 1167778, 1222228, 1222588, 1222678, 1223488, 1223578, 1223668, 1224478, 1224568, 1225558, 1228888, 1233388, 1233478, 1233568, 1234468, 1234558, 1237888, 1244458, 1246888, 1247788, 1255888, 1256788, 1257778, 1266688, 1266778, 1333378, 1333468, 1333558, 1334458, 1336888, 1337788, 1344448, 1345888, 1346788, 1347778, 1355788, 1356688, 1356778, 1366678, 1444888, 1445788, 1446688, 1446778, 1455688, 1455778, 1456678, 1466668, 1555588, 1555678, 1556668, 1588888, 1678888, 1777888, 2222488, 2222578, 2222668, 2223388, 2223478, 2223568, 2224468, 2224558, 2227888, 2233378, 2233468, 2233558, 2234458, 2236888, 2237788, 2244448, 2245888, 2246788, 2247778, 2255788, 2256688, 2256778, 2266678, 2333368, 2333458, 2334448, 2335888, 2336788, 2337778, 2344888, 2345788, 2346688, 2346778, 2355688, 2355778, 2356678, 2366668, 2444788, 2445688, 2445778, 2446678, 2455588, 2455678, 2456668, 2488888, 2555578, 2555668, 2578888, 2668888, 2677888, 2777788, 3333358, 3333448, 3334888, 3335788, 3336688, 3336778, 3344788, 3345688, 3345778, 3346678, 3355588, 3355678, 3356668, 3388888, 3444688, 3444778, 3445588, 3445678, 3446668, 3455578, 3455668, 3478888, 3555568, 3568888, 3577888, 3667888, 3677788, 3777778, 4444588, 4444678, 4445578, 4445668, 4455568, 4468888, 4477888, 4555558, 4558888, 4567888, 4577788, 4666888, 4667788, 4677778, 5557888, 5566888, 5567788, 5577778, 5666788, 5667778, 6666688, 6666778, 7888888]
  | 6, 9 => [1111159, 1111249, 1111339, 1111699, 1111789, 1112239, 1112599, 1112689, 1112779, 1113499, 1113589, 1113679, 1114489, 1114579, 1114669, 1115569, 1117999, 1118899, 1122229, 1122499, 1122589, 1122679, 1123399, 1123489, 1123579, 1123669, 1124479, 1124569, 1125559, 1126999, 1127899, 1128889, 1133389, 1133479, 1133569, 1134469, 1134559, 1135999, 1136899, 1137799, 1137889, 1144459, 1144999, 1145899, 1146799, 1146889, 1147789, 1155799, 1155889, 1156699, 1156789, 1157779, 1166689, 1166779, 1189999, 1222399, 1222489, 1222579, 1222669, 1223389, 1223479, 1223569, 1224469, 1224559, 1225999, 1226899, 1227799, 1227889, 1233379, 1233469, 1233559, 1234459, 1234999, 1235899, 1236799, 1236889, 1237789, 1244449, 1244899, 1245799, 1245889, 1246699, 1246789, 1247779, 1255699, 1255789, 1256689, 1256779, 1266679, 1279999, 1288999, 1333369, 1333459, 1333999, 1334449, 1334899, 1335799, 1335889, 1336699, 1336789, 1337779, 1344799, 1344889, 1345699, 1345789, 1346689, 1346779, 1355599, 1355689, 1355779, 1356679, 1366669, 1369999, 1378999, 1388899, 1444699, 1444789, 1445599, 1445689, 1445779, 1446679, 1455589, 1455679, 1456669, 1459999, 1468999, 1477999, 1478899, 1488889, 1555579, 1555669, 1558999, 1567999, 1568899, 1577899, 1578889, 1666999, 1667899, 1668889, 1677799, 1677889, 1777789, 1999999, 2222299, 2222389, 2222479, 2222569, 2223379, 2223469, 2223559, 2224459, 2224999, 2225899, 2226799, 2226889, 2227789, 2233369, 2233459, 2233999, 2234449, 2234899, 2235799, 2235889, 2236699, 2236789, 2237779, 2244799, 2244889, 2245699, 2245789, 2246689, 2246779, 2255599, 2255689, 2255779, 2256679, 2266669, 2269999, 2278999, 2288899, 2333359, 2333449, 2333899, 2334799, 2334889, 2335699, 2335789, 2336689, 2336779, 2344699, 2344789, 2345599, 2345689, 2345779, 2346679, 2355589, 2355679, 2356669, 2359999, 2368999, 2377999, 2378899, 2388889, 2444599, 2444689, 2444779, 2445589, 2445679, 2446669, 2449999, 2455579, 2455669, 2458999, 2467999, 2468899, 2477899, 2478889, 2555569, 2557999, 2558899, 2566999, 2567899, 2568889, 2577799, 2577889, 2666899, 2667799, 2667889, 2677789, 2777779, 2899999, 3333349, 3333799, 3333889, 3334699, 3334789, 3335599, 3335689, 3335779, 3336679, 3344599, 3344689, 3344779, 3345589, 3345679, 3346669, 3349999, 3355579, 3355669, 3358999, 3367999, 3368899, 3377899, 3378889, 3444499, 3444589, 3444679, 3445579, 3445669, 3448999, 3455569, 3457999, 3458899, 3466999, 3467899, 3468889, 3477799, 3477889, 3555559, 3556999, 3557899, 3558889, 3566899, 3567799, 3567889, 3577789, 3666799, 3666889, 3667789, 3677779, 3799999, 3889999, 4444489, 4444579, 4444669, 4445569, 4447999, 4448899, 4455559, 4456999, 4457899, 4458889, 4466899, 4467799, 4467889, 4477789, 4555999, 4556899, 4557799, 4557889, 4566799, 4566889, 4567789, 4577779, 4666699, 4666789, 4667779, 4699999, 4789999, 4888999, 5555899, 5556799, 5556889, 5557789, 5566699, 5566789, 5567779, 5599999, 5666689, 5666779, 5689999, 5779999, 5788999, 5888899, 6666679, 6679999, 6688999, 6778999, 6788899, 6888889, 7777999, 7778899, 7788889]
  | _, _ => []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_1 : wordsCheck (fun l => checkWord (starts 0 1) (1 :: l)) 0 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_1 : ∀ m ∈ starts 0 1, Reaches m := by
  refine reaches_cons orbit_1 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_2 : wordsCheck (fun l => checkWord (starts 0 2) (2 :: l)) 0 2 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_2 : ∀ m ∈ starts 0 2, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_3 : wordsCheck (fun l => checkWord (starts 0 3) (3 :: l)) 0 3 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_3 : ∀ m ∈ starts 0 3, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_4 : wordsCheck (fun l => checkWord (starts 0 4) (4 :: l)) 0 4 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_4 : ∀ m ∈ starts 0 4, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_5 : wordsCheck (fun l => checkWord (starts 0 5) (5 :: l)) 0 5 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_5 : ∀ m ∈ starts 0 5, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_6 : wordsCheck (fun l => checkWord (starts 0 6) (6 :: l)) 0 6 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_6 : ∀ m ∈ starts 0 6, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_7 : wordsCheck (fun l => checkWord (starts 0 7) (7 :: l)) 0 7 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_7 : ∀ m ∈ starts 0 7, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_8 : wordsCheck (fun l => checkWord (starts 0 8) (8 :: l)) 0 8 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_8 : ∀ m ∈ starts 0 8, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_0_9 : wordsCheck (fun l => checkWord (starts 0 9) (9 :: l)) 0 9 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_0_9 : ∀ m ∈ starts 0 9, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_1 : wordsCheck (fun l => checkWord (starts 1 1) (1 :: l)) 1 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_1 : ∀ m ∈ starts 1 1, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_2 : wordsCheck (fun l => checkWord (starts 1 2) (2 :: l)) 1 2 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_2 : ∀ m ∈ starts 1 2, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_3 : wordsCheck (fun l => checkWord (starts 1 3) (3 :: l)) 1 3 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_3 : ∀ m ∈ starts 1 3, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_4 : wordsCheck (fun l => checkWord (starts 1 4) (4 :: l)) 1 4 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_4 : ∀ m ∈ starts 1 4, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_5 : wordsCheck (fun l => checkWord (starts 1 5) (5 :: l)) 1 5 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_5 : ∀ m ∈ starts 1 5, Reaches m := by
  refine reaches_cons orbit_55 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_6 : wordsCheck (fun l => checkWord (starts 1 6) (6 :: l)) 1 6 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_6 : ∀ m ∈ starts 1 6, Reaches m := by
  refine reaches_cons orbit_46 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_7 : wordsCheck (fun l => checkWord (starts 1 7) (7 :: l)) 1 7 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_7 : ∀ m ∈ starts 1 7, Reaches m := by
  refine reaches_cons orbit_37 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_8 : wordsCheck (fun l => checkWord (starts 1 8) (8 :: l)) 1 8 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_8 : ∀ m ∈ starts 1 8, Reaches m := by
  refine reaches_cons orbit_28 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_1_9 : wordsCheck (fun l => checkWord (starts 1 9) (9 :: l)) 1 9 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_1_9 : ∀ m ∈ starts 1 9, Reaches m := by
  refine reaches_cons orbit_19 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_1 : wordsCheck (fun l => checkWord (starts 2 1) (1 :: l)) 2 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_1 : ∀ m ∈ starts 2 1, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_2 : wordsCheck (fun l => checkWord (starts 2 2) (2 :: l)) 2 2 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_2 : ∀ m ∈ starts 2 2, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_3 : wordsCheck (fun l => checkWord (starts 2 3) (3 :: l)) 2 3 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_3 : ∀ m ∈ starts 2 3, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_4 : wordsCheck (fun l => checkWord (starts 2 4) (4 :: l)) 2 4 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_4 : ∀ m ∈ starts 2 4, Reaches m := by
  refine reaches_cons orbit_244 ?_
  refine reaches_cons orbit_334 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_5 : wordsCheck (fun l => checkWord (starts 2 5) (5 :: l)) 2 5 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_5 : ∀ m ∈ starts 2 5, Reaches m := by
  refine reaches_cons orbit_145 ?_
  refine reaches_cons orbit_235 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_6 : wordsCheck (fun l => checkWord (starts 2 6) (6 :: l)) 2 6 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_6 : ∀ m ∈ starts 2 6, Reaches m := by
  refine reaches_cons orbit_136 ?_
  refine reaches_cons orbit_226 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_7 : wordsCheck (fun l => checkWord (starts 2 7) (7 :: l)) 2 7 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_7 : ∀ m ∈ starts 2 7, Reaches m := by
  refine reaches_cons orbit_127 ?_
  refine reaches_cons orbit_577 ?_
  refine reaches_cons orbit_667 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_8 : wordsCheck (fun l => checkWord (starts 2 8) (8 :: l)) 2 8 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_8 : ∀ m ∈ starts 2 8, Reaches m := by
  refine reaches_cons orbit_118 ?_
  refine reaches_cons orbit_388 ?_
  refine reaches_cons orbit_478 ?_
  refine reaches_cons orbit_568 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_2_9 : wordsCheck (fun l => checkWord (starts 2 9) (9 :: l)) 2 9 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_2_9 : ∀ m ∈ starts 2 9, Reaches m := by
  refine reaches_cons orbit_199 ?_
  refine reaches_cons orbit_289 ?_
  refine reaches_cons orbit_379 ?_
  refine reaches_cons orbit_469 ?_
  refine reaches_cons orbit_559 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_1 : wordsCheck (fun l => checkWord (starts 3 1) (1 :: l)) 3 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_1 : ∀ m ∈ starts 3 1, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_2 : wordsCheck (fun l => checkWord (starts 3 2) (2 :: l)) 3 2 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_2 : ∀ m ∈ starts 3 2, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_3 : wordsCheck (fun l => checkWord (starts 3 3) (3 :: l)) 3 3 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_3 : ∀ m ∈ starts 3 3, Reaches m := by
  refine reaches_cons orbit_1333 ?_
  refine reaches_cons orbit_2233 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_4 : wordsCheck (fun l => checkWord (starts 3 4) (4 :: l)) 3 4 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_4 : ∀ m ∈ starts 3 4, Reaches m := by
  refine reaches_cons orbit_1144 ?_
  refine reaches_cons orbit_1234 ?_
  refine reaches_cons orbit_2224 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_5 : wordsCheck (fun l => checkWord (starts 3 5) (5 :: l)) 3 5 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_5 : ∀ m ∈ starts 3 5, Reaches m := by
  refine reaches_cons orbit_1135 ?_
  refine reaches_cons orbit_1225 ?_
  refine reaches_cons orbit_4555 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_6 : wordsCheck (fun l => checkWord (starts 3 6) (6 :: l)) 3 6 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_6 : ∀ m ∈ starts 3 6, Reaches m := by
  refine reaches_cons orbit_1126 ?_
  refine reaches_cons orbit_1666 ?_
  refine reaches_cons orbit_2566 ?_
  refine reaches_cons orbit_3466 ?_
  refine reaches_cons orbit_3556 ?_
  refine reaches_cons orbit_4456 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_7 : wordsCheck (fun l => checkWord (starts 3 7) (7 :: l)) 3 7 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_7 : ∀ m ∈ starts 3 7, Reaches m := by
  refine reaches_cons orbit_1117 ?_
  refine reaches_cons orbit_1477 ?_
  refine reaches_cons orbit_1567 ?_
  refine reaches_cons orbit_2377 ?_
  refine reaches_cons orbit_2467 ?_
  refine reaches_cons orbit_2557 ?_
  refine reaches_cons orbit_3367 ?_
  refine reaches_cons orbit_3457 ?_
  refine reaches_cons orbit_4447 ?_
  refine reaches_cons orbit_7777 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_8 : wordsCheck (fun l => checkWord (starts 3 8) (8 :: l)) 3 8 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_8 : ∀ m ∈ starts 3 8, Reaches m := by
  refine reaches_cons orbit_1288 ?_
  refine reaches_cons orbit_1378 ?_
  refine reaches_cons orbit_1468 ?_
  refine reaches_cons orbit_1558 ?_
  refine reaches_cons orbit_2278 ?_
  refine reaches_cons orbit_2368 ?_
  refine reaches_cons orbit_2458 ?_
  refine reaches_cons orbit_3358 ?_
  refine reaches_cons orbit_3448 ?_
  refine reaches_cons orbit_4888 ?_
  refine reaches_cons orbit_5788 ?_
  refine reaches_cons orbit_6688 ?_
  refine reaches_cons orbit_6778 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_3_9 : wordsCheck (fun l => checkWord (starts 3 9) (9 :: l)) 3 9 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_3_9 : ∀ m ∈ starts 3 9, Reaches m := by
  refine reaches_cons orbit_1189 ?_
  refine reaches_cons orbit_1279 ?_
  refine reaches_cons orbit_1369 ?_
  refine reaches_cons orbit_1459 ?_
  refine reaches_cons orbit_1999 ?_
  refine reaches_cons orbit_2269 ?_
  refine reaches_cons orbit_2359 ?_
  refine reaches_cons orbit_2449 ?_
  refine reaches_cons orbit_2899 ?_
  refine reaches_cons orbit_3349 ?_
  refine reaches_cons orbit_3799 ?_
  refine reaches_cons orbit_3889 ?_
  refine reaches_cons orbit_4699 ?_
  refine reaches_cons orbit_4789 ?_
  refine reaches_cons orbit_5599 ?_
  refine reaches_cons orbit_5689 ?_
  refine reaches_cons orbit_5779 ?_
  refine reaches_cons orbit_6679 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_1 : wordsCheck (fun l => checkWord (starts 4 1) (1 :: l)) 4 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_1 : ∀ m ∈ starts 4 1, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_2 : wordsCheck (fun l => checkWord (starts 4 2) (2 :: l)) 4 2 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_2 : ∀ m ∈ starts 4 2, Reaches m := by
  refine reaches_cons orbit_22222 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_3 : wordsCheck (fun l => checkWord (starts 4 3) (3 :: l)) 4 3 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_3 : ∀ m ∈ starts 4 3, Reaches m := by
  refine reaches_cons orbit_11233 ?_
  refine reaches_cons orbit_12223 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_4 : wordsCheck (fun l => checkWord (starts 4 4) (4 :: l)) 4 4 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_4 : ∀ m ∈ starts 4 4, Reaches m := by
  refine reaches_cons orbit_11134 ?_
  refine reaches_cons orbit_11224 ?_
  refine reaches_cons orbit_34444 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_5 : wordsCheck (fun l => checkWord (starts 4 5) (5 :: l)) 4 5 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_5 : ∀ m ∈ starts 4 5, Reaches m := by
  refine reaches_cons orbit_11125 ?_
  refine reaches_cons orbit_13555 ?_
  refine reaches_cons orbit_14455 ?_
  refine reaches_cons orbit_22555 ?_
  refine reaches_cons orbit_23455 ?_
  refine reaches_cons orbit_24445 ?_
  refine reaches_cons orbit_33355 ?_
  refine reaches_cons orbit_33445 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_6 : wordsCheck (fun l => checkWord (starts 4 6) (6 :: l)) 4 6 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_6 : ∀ m ∈ starts 4 6, Reaches m := by
  refine reaches_cons orbit_11116 ?_
  refine reaches_cons orbit_11566 ?_
  refine reaches_cons orbit_12466 ?_
  refine reaches_cons orbit_12556 ?_
  refine reaches_cons orbit_13366 ?_
  refine reaches_cons orbit_13456 ?_
  refine reaches_cons orbit_14446 ?_
  refine reaches_cons orbit_22366 ?_
  refine reaches_cons orbit_22456 ?_
  refine reaches_cons orbit_23356 ?_
  refine reaches_cons orbit_23446 ?_
  refine reaches_cons orbit_33346 ?_
  refine reaches_cons orbit_46666 ?_
  refine reaches_cons orbit_55666 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_7 : wordsCheck (fun l => checkWord (starts 4 7) (7 :: l)) 4 7 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_7 : ∀ m ∈ starts 4 7, Reaches m := by
  refine reaches_cons orbit_11377 ?_
  refine reaches_cons orbit_11467 ?_
  refine reaches_cons orbit_11557 ?_
  refine reaches_cons orbit_12277 ?_
  refine reaches_cons orbit_12367 ?_
  refine reaches_cons orbit_12457 ?_
  refine reaches_cons orbit_13357 ?_
  refine reaches_cons orbit_13447 ?_
  refine reaches_cons orbit_16777 ?_
  refine reaches_cons orbit_22267 ?_
  refine reaches_cons orbit_22357 ?_
  refine reaches_cons orbit_22447 ?_
  refine reaches_cons orbit_23347 ?_
  refine reaches_cons orbit_25777 ?_
  refine reaches_cons orbit_26677 ?_
  refine reaches_cons orbit_33337 ?_
  refine reaches_cons orbit_34777 ?_
  refine reaches_cons orbit_35677 ?_
  refine reaches_cons orbit_36667 ?_
  refine reaches_cons orbit_44677 ?_
  refine reaches_cons orbit_45577 ?_
  refine reaches_cons orbit_45667 ?_
  refine reaches_cons orbit_55567 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_8 : wordsCheck (fun l => checkWord (starts 4 8) (8 :: l)) 4 8 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_8 : ∀ m ∈ starts 4 8, Reaches m := by
  refine reaches_cons orbit_11188 ?_
  refine reaches_cons orbit_11278 ?_
  refine reaches_cons orbit_11368 ?_
  refine reaches_cons orbit_11458 ?_
  refine reaches_cons orbit_12268 ?_
  refine reaches_cons orbit_12358 ?_
  refine reaches_cons orbit_12448 ?_
  refine reaches_cons orbit_13348 ?_
  refine reaches_cons orbit_13888 ?_
  refine reaches_cons orbit_14788 ?_
  refine reaches_cons orbit_15688 ?_
  refine reaches_cons orbit_15778 ?_
  refine reaches_cons orbit_16678 ?_
  refine reaches_cons orbit_22258 ?_
  refine reaches_cons orbit_22348 ?_
  refine reaches_cons orbit_22888 ?_
  refine reaches_cons orbit_23338 ?_
  refine reaches_cons orbit_23788 ?_
  refine reaches_cons orbit_24688 ?_
  refine reaches_cons orbit_24778 ?_
  refine reaches_cons orbit_25588 ?_
  refine reaches_cons orbit_25678 ?_
  refine reaches_cons orbit_26668 ?_
  refine reaches_cons orbit_33688 ?_
  refine reaches_cons orbit_33778 ?_
  refine reaches_cons orbit_34588 ?_
  refine reaches_cons orbit_34678 ?_
  refine reaches_cons orbit_35578 ?_
  refine reaches_cons orbit_35668 ?_
  refine reaches_cons orbit_44488 ?_
  refine reaches_cons orbit_44578 ?_
  refine reaches_cons orbit_44668 ?_
  refine reaches_cons orbit_45568 ?_
  refine reaches_cons orbit_55558 ?_
  refine reaches_cons orbit_58888 ?_
  refine reaches_cons orbit_67888 ?_
  refine reaches_cons orbit_77788 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_4_9 : wordsCheck (fun l => checkWord (starts 4 9) (9 :: l)) 4 9 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_4_9 : ∀ m ∈ starts 4 9, Reaches m := by
  refine reaches_cons orbit_11179 ?_
  refine reaches_cons orbit_11269 ?_
  refine reaches_cons orbit_11359 ?_
  refine reaches_cons orbit_11449 ?_
  refine reaches_cons orbit_11899 ?_
  refine reaches_cons orbit_12259 ?_
  refine reaches_cons orbit_12349 ?_
  refine reaches_cons orbit_12799 ?_
  refine reaches_cons orbit_12889 ?_
  refine reaches_cons orbit_13339 ?_
  refine reaches_cons orbit_13699 ?_
  refine reaches_cons orbit_13789 ?_
  refine reaches_cons orbit_14599 ?_
  refine reaches_cons orbit_14689 ?_
  refine reaches_cons orbit_14779 ?_
  refine reaches_cons orbit_15589 ?_
  refine reaches_cons orbit_15679 ?_
  refine reaches_cons orbit_16669 ?_
  refine reaches_cons orbit_19999 ?_
  refine reaches_cons orbit_22249 ?_
  refine reaches_cons orbit_22339 ?_
  refine reaches_cons orbit_22699 ?_
  refine reaches_cons orbit_22789 ?_
  refine reaches_cons orbit_23599 ?_
  refine reaches_cons orbit_23689 ?_
  refine reaches_cons orbit_23779 ?_
  refine reaches_cons orbit_24499 ?_
  refine reaches_cons orbit_24589 ?_
  refine reaches_cons orbit_24679 ?_
  refine reaches_cons orbit_25579 ?_
  refine reaches_cons orbit_25669 ?_
  refine reaches_cons orbit_28999 ?_
  refine reaches_cons orbit_33499 ?_
  refine reaches_cons orbit_33589 ?_
  refine reaches_cons orbit_33679 ?_
  refine reaches_cons orbit_34489 ?_
  refine reaches_cons orbit_34579 ?_
  refine reaches_cons orbit_34669 ?_
  refine reaches_cons orbit_35569 ?_
  refine reaches_cons orbit_37999 ?_
  refine reaches_cons orbit_38899 ?_
  refine reaches_cons orbit_44479 ?_
  refine reaches_cons orbit_44569 ?_
  refine reaches_cons orbit_45559 ?_
  refine reaches_cons orbit_46999 ?_
  refine reaches_cons orbit_47899 ?_
  refine reaches_cons orbit_48889 ?_
  refine reaches_cons orbit_55999 ?_
  refine reaches_cons orbit_56899 ?_
  refine reaches_cons orbit_57799 ?_
  refine reaches_cons orbit_57889 ?_
  refine reaches_cons orbit_66799 ?_
  refine reaches_cons orbit_66889 ?_
  refine reaches_cons orbit_67789 ?_
  refine reaches_cons orbit_77779 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_1 : wordsCheck (fun l => checkWord (starts 5 1) (1 :: l)) 5 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_1 : ∀ m ∈ starts 5 1, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_2 : wordsCheck (fun l => checkWord (starts 5 2) (2 :: l)) 5 2 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_2 : ∀ m ∈ starts 5 2, Reaches m := by
  refine reaches_cons orbit_112222 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_3 : wordsCheck (fun l => checkWord (starts 5 3) (3 :: l)) 5 3 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_3 : ∀ m ∈ starts 5 3, Reaches m := by
  refine reaches_cons orbit_111133 ?_
  refine reaches_cons orbit_111223 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_4 : wordsCheck (fun l => checkWord (starts 5 4) (4 :: l)) 5 4 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_4 : ∀ m ∈ starts 5 4, Reaches m := by
  refine reaches_cons orbit_111124 ?_
  refine reaches_cons orbit_124444 ?_
  refine reaches_cons orbit_133444 ?_
  refine reaches_cons orbit_223444 ?_
  refine reaches_cons orbit_233344 ?_
  refine reaches_cons orbit_333334 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_5 : wordsCheck (fun l => checkWord (starts 5 5) (5 :: l)) 5 5 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_5 : ∀ m ∈ starts 5 5, Reaches m := by
  refine reaches_cons orbit_111115 ?_
  refine reaches_cons orbit_112555 ?_
  refine reaches_cons orbit_113455 ?_
  refine reaches_cons orbit_114445 ?_
  refine reaches_cons orbit_122455 ?_
  refine reaches_cons orbit_123355 ?_
  refine reaches_cons orbit_123445 ?_
  refine reaches_cons orbit_133345 ?_
  refine reaches_cons orbit_222355 ?_
  refine reaches_cons orbit_222445 ?_
  refine reaches_cons orbit_223345 ?_
  refine reaches_cons orbit_233335 ?_
  refine reaches_cons orbit_355555 ?_
  refine reaches_cons orbit_445555 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_6 : wordsCheck (fun l => checkWord (starts 5 6) (6 :: l)) 5 6 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_6 : ∀ m ∈ starts 5 6, Reaches m := by
  refine reaches_cons orbit_111466 ?_
  refine reaches_cons orbit_111556 ?_
  refine reaches_cons orbit_112366 ?_
  refine reaches_cons orbit_112456 ?_
  refine reaches_cons orbit_113356 ?_
  refine reaches_cons orbit_113446 ?_
  refine reaches_cons orbit_122266 ?_
  refine reaches_cons orbit_122356 ?_
  refine reaches_cons orbit_122446 ?_
  refine reaches_cons orbit_123346 ?_
  refine reaches_cons orbit_133336 ?_
  refine reaches_cons orbit_136666 ?_
  refine reaches_cons orbit_145666 ?_
  refine reaches_cons orbit_155566 ?_
  refine reaches_cons orbit_222256 ?_
  refine reaches_cons orbit_222346 ?_
  refine reaches_cons orbit_223336 ?_
  refine reaches_cons orbit_226666 ?_
  refine reaches_cons orbit_235666 ?_
  refine reaches_cons orbit_244666 ?_
  refine reaches_cons orbit_245566 ?_
  refine reaches_cons orbit_255556 ?_
  refine reaches_cons orbit_334666 ?_
  refine reaches_cons orbit_335566 ?_
  refine reaches_cons orbit_344566 ?_
  refine reaches_cons orbit_345556 ?_
  refine reaches_cons orbit_444466 ?_
  refine reaches_cons orbit_444556 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_7 : wordsCheck (fun l => checkWord (starts 5 7) (7 :: l)) 5 7 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_7 : ∀ m ∈ starts 5 7, Reaches m := by
  refine reaches_cons orbit_111277 ?_
  refine reaches_cons orbit_111367 ?_
  refine reaches_cons orbit_111457 ?_
  refine reaches_cons orbit_112267 ?_
  refine reaches_cons orbit_112357 ?_
  refine reaches_cons orbit_112447 ?_
  refine reaches_cons orbit_113347 ?_
  refine reaches_cons orbit_115777 ?_
  refine reaches_cons orbit_116677 ?_
  refine reaches_cons orbit_122257 ?_
  refine reaches_cons orbit_122347 ?_
  refine reaches_cons orbit_123337 ?_
  refine reaches_cons orbit_124777 ?_
  refine reaches_cons orbit_125677 ?_
  refine reaches_cons orbit_126667 ?_
  refine reaches_cons orbit_133777 ?_
  refine reaches_cons orbit_134677 ?_
  refine reaches_cons orbit_135577 ?_
  refine reaches_cons orbit_135667 ?_
  refine reaches_cons orbit_144577 ?_
  refine reaches_cons orbit_144667 ?_
  refine reaches_cons orbit_145567 ?_
  refine reaches_cons orbit_155557 ?_
  refine reaches_cons orbit_222247 ?_
  refine reaches_cons orbit_222337 ?_
  refine reaches_cons orbit_223777 ?_
  refine reaches_cons orbit_224677 ?_
  refine reaches_cons orbit_225577 ?_
  refine reaches_cons orbit_225667 ?_
  refine reaches_cons orbit_233677 ?_
  refine reaches_cons orbit_234577 ?_
  refine reaches_cons orbit_234667 ?_
  refine reaches_cons orbit_235567 ?_
  refine reaches_cons orbit_244477 ?_
  refine reaches_cons orbit_244567 ?_
  refine reaches_cons orbit_245557 ?_
  refine reaches_cons orbit_277777 ?_
  refine reaches_cons orbit_333577 ?_
  refine reaches_cons orbit_333667 ?_
  refine reaches_cons orbit_334477 ?_
  refine reaches_cons orbit_334567 ?_
  refine reaches_cons orbit_335557 ?_
  refine reaches_cons orbit_344467 ?_
  refine reaches_cons orbit_344557 ?_
  refine reaches_cons orbit_367777 ?_
  refine reaches_cons orbit_444457 ?_
  refine reaches_cons orbit_457777 ?_
  refine reaches_cons orbit_466777 ?_
  refine reaches_cons orbit_556777 ?_
  refine reaches_cons orbit_566677 ?_
  refine reaches_cons orbit_666667 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_8 : wordsCheck (fun l => checkWord (starts 5 8) (8 :: l)) 5 8 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_8 : ∀ m ∈ starts 5 8, Reaches m := by
  refine reaches_cons orbit_111178 ?_
  refine reaches_cons orbit_111268 ?_
  refine reaches_cons orbit_111358 ?_
  refine reaches_cons orbit_111448 ?_
  refine reaches_cons orbit_112258 ?_
  refine reaches_cons orbit_112348 ?_
  refine reaches_cons orbit_112888 ?_
  refine reaches_cons orbit_113338 ?_
  refine reaches_cons orbit_113788 ?_
  refine reaches_cons orbit_114688 ?_
  refine reaches_cons orbit_114778 ?_
  refine reaches_cons orbit_115588 ?_
  refine reaches_cons orbit_115678 ?_
  refine reaches_cons orbit_116668 ?_
  refine reaches_cons orbit_122248 ?_
  refine reaches_cons orbit_122338 ?_
  refine reaches_cons orbit_122788 ?_
  refine reaches_cons orbit_123688 ?_
  refine reaches_cons orbit_123778 ?_
  refine reaches_cons orbit_124588 ?_
  refine reaches_cons orbit_124678 ?_
  refine reaches_cons orbit_125578 ?_
  refine reaches_cons orbit_125668 ?_
  refine reaches_cons orbit_133588 ?_
  refine reaches_cons orbit_133678 ?_
  refine reaches_cons orbit_134488 ?_
  refine reaches_cons orbit_134578 ?_
  refine reaches_cons orbit_134668 ?_
  refine reaches_cons orbit_135568 ?_
  refine reaches_cons orbit_144478 ?_
  refine reaches_cons orbit_144568 ?_
  refine reaches_cons orbit_145558 ?_
  refine reaches_cons orbit_148888 ?_
  refine reaches_cons orbit_157888 ?_
  refine reaches_cons orbit_166888 ?_
  refine reaches_cons orbit_167788 ?_
  refine reaches_cons orbit_177778 ?_
  refine reaches_cons orbit_222238 ?_
  refine reaches_cons orbit_222688 ?_
  refine reaches_cons orbit_222778 ?_
  refine reaches_cons orbit_223588 ?_
  refine reaches_cons orbit_223678 ?_
  refine reaches_cons orbit_224488 ?_
  refine reaches_cons orbit_224578 ?_
  refine reaches_cons orbit_224668 ?_
  refine reaches_cons orbit_225568 ?_
  refine reaches_cons orbit_233488 ?_
  refine reaches_cons orbit_233578 ?_
  refine reaches_cons orbit_233668 ?_
  refine reaches_cons orbit_234478 ?_
  refine reaches_cons orbit_234568 ?_
  refine reaches_cons orbit_235558 ?_
  refine reaches_cons orbit_238888 ?_
  refine reaches_cons orbit_244468 ?_
  refine reaches_cons orbit_244558 ?_
  refine reaches_cons orbit_247888 ?_
  refine reaches_cons orbit_256888 ?_
  refine reaches_cons orbit_257788 ?_
  refine reaches_cons orbit_266788 ?_
  refine reaches_cons orbit_267778 ?_
  refine reaches_cons orbit_333388 ?_
  refine reaches_cons orbit_333478 ?_
  refine reaches_cons orbit_333568 ?_
  refine reaches_cons orbit_334468 ?_
  refine reaches_cons orbit_334558 ?_
  refine reaches_cons orbit_337888 ?_
  refine reaches_cons orbit_344458 ?_
  refine reaches_cons orbit_346888 ?_
  refine reaches_cons orbit_347788 ?_
  refine reaches_cons orbit_355888 ?_
  refine reaches_cons orbit_356788 ?_
  refine reaches_cons orbit_357778 ?_
  refine reaches_cons orbit_366688 ?_
  refine reaches_cons orbit_366778 ?_
  refine reaches_cons orbit_444448 ?_
  refine reaches_cons orbit_445888 ?_
  refine reaches_cons orbit_446788 ?_
  refine reaches_cons orbit_447778 ?_
  refine reaches_cons orbit_455788 ?_
  refine reaches_cons orbit_456688 ?_
  refine reaches_cons orbit_456778 ?_
  refine reaches_cons orbit_466678 ?_
  refine reaches_cons orbit_555688 ?_
  refine reaches_cons orbit_555778 ?_
  refine reaches_cons orbit_556678 ?_
  refine reaches_cons orbit_566668 ?_
  refine reaches_cons orbit_688888 ?_
  refine reaches_cons orbit_778888 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_5_9 : wordsCheck (fun l => checkWord (starts 5 9) (9 :: l)) 5 9 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_5_9 : ∀ m ∈ starts 5 9, Reaches m := by
  refine reaches_cons orbit_111169 ?_
  refine reaches_cons orbit_111259 ?_
  refine reaches_cons orbit_111349 ?_
  refine reaches_cons orbit_111799 ?_
  refine reaches_cons orbit_111889 ?_
  refine reaches_cons orbit_112249 ?_
  refine reaches_cons orbit_112339 ?_
  refine reaches_cons orbit_112699 ?_
  refine reaches_cons orbit_112789 ?_
  refine reaches_cons orbit_113599 ?_
  refine reaches_cons orbit_113689 ?_
  refine reaches_cons orbit_113779 ?_
  refine reaches_cons orbit_114499 ?_
  refine reaches_cons orbit_114589 ?_
  refine reaches_cons orbit_114679 ?_
  refine reaches_cons orbit_115579 ?_
  refine reaches_cons orbit_115669 ?_
  refine reaches_cons orbit_118999 ?_
  refine reaches_cons orbit_122239 ?_
  refine reaches_cons orbit_122599 ?_
  refine reaches_cons orbit_122689 ?_
  refine reaches_cons orbit_122779 ?_
  refine reaches_cons orbit_123499 ?_
  refine reaches_cons orbit_123589 ?_
  refine reaches_cons orbit_123679 ?_
  refine reaches_cons orbit_124489 ?_
  refine reaches_cons orbit_124579 ?_
  refine reaches_cons orbit_124669 ?_
  refine reaches_cons orbit_125569 ?_
  refine reaches_cons orbit_127999 ?_
  refine reaches_cons orbit_128899 ?_
  refine reaches_cons orbit_133399 ?_
  refine reaches_cons orbit_133489 ?_
  refine reaches_cons orbit_133579 ?_
  refine reaches_cons orbit_133669 ?_
  refine reaches_cons orbit_134479 ?_
  refine reaches_cons orbit_134569 ?_
  refine reaches_cons orbit_135559 ?_
  refine reaches_cons orbit_136999 ?_
  refine reaches_cons orbit_137899 ?_
  refine reaches_cons orbit_138889 ?_
  refine reaches_cons orbit_144469 ?_
  refine reaches_cons orbit_144559 ?_
  refine reaches_cons orbit_145999 ?_
  refine reaches_cons orbit_146899 ?_
  refine reaches_cons orbit_147799 ?_
  refine reaches_cons orbit_147889 ?_
  refine reaches_cons orbit_155899 ?_
  refine reaches_cons orbit_156799 ?_
  refine reaches_cons orbit_156889 ?_
  refine reaches_cons orbit_157789 ?_
  refine reaches_cons orbit_166699 ?_
  refine reaches_cons orbit_166789 ?_
  refine reaches_cons orbit_167779 ?_
  refine reaches_cons orbit_199999 ?_
  refine reaches_cons orbit_222229 ?_
  refine reaches_cons orbit_222499 ?_
  refine reaches_cons orbit_222589 ?_
  refine reaches_cons orbit_222679 ?_
  refine reaches_cons orbit_223399 ?_
  refine reaches_cons orbit_223489 ?_
  refine reaches_cons orbit_223579 ?_
  refine reaches_cons orbit_223669 ?_
  refine reaches_cons orbit_224479 ?_
  refine reaches_cons orbit_224569 ?_
  refine reaches_cons orbit_225559 ?_
  refine reaches_cons orbit_226999 ?_
  refine reaches_cons orbit_227899 ?_
  refine reaches_cons orbit_228889 ?_
  refine reaches_cons orbit_233389 ?_
  refine reaches_cons orbit_233479 ?_
  refine reaches_cons orbit_233569 ?_
  refine reaches_cons orbit_234469 ?_
  refine reaches_cons orbit_234559 ?_
  refine reaches_cons orbit_235999 ?_
  refine reaches_cons orbit_236899 ?_
  refine reaches_cons orbit_237799 ?_
  refine reaches_cons orbit_237889 ?_
  refine reaches_cons orbit_244459 ?_
  refine reaches_cons orbit_244999 ?_
  refine reaches_cons orbit_245899 ?_
  refine reaches_cons orbit_246799 ?_
  refine reaches_cons orbit_246889 ?_
  refine reaches_cons orbit_247789 ?_
  refine reaches_cons orbit_255799 ?_
  refine reaches_cons orbit_255889 ?_
  refine reaches_cons orbit_256699 ?_
  refine reaches_cons orbit_256789 ?_
  refine reaches_cons orbit_257779 ?_
  refine reaches_cons orbit_266689 ?_
  refine reaches_cons orbit_266779 ?_
  refine reaches_cons orbit_289999 ?_
  refine reaches_cons orbit_333379 ?_
  refine reaches_cons orbit_333469 ?_
  refine reaches_cons orbit_333559 ?_
  refine reaches_cons orbit_334459 ?_
  refine reaches_cons orbit_334999 ?_
  refine reaches_cons orbit_335899 ?_
  refine reaches_cons orbit_336799 ?_
  refine reaches_cons orbit_336889 ?_
  refine reaches_cons orbit_337789 ?_
  refine reaches_cons orbit_344449 ?_
  refine reaches_cons orbit_344899 ?_
  refine reaches_cons orbit_345799 ?_
  refine reaches_cons orbit_345889 ?_
  refine reaches_cons orbit_346699 ?_
  refine reaches_cons orbit_346789 ?_
  refine reaches_cons orbit_347779 ?_
  refine reaches_cons orbit_355699 ?_
  refine reaches_cons orbit_355789 ?_
  refine reaches_cons orbit_356689 ?_
  refine reaches_cons orbit_356779 ?_
  refine reaches_cons orbit_366679 ?_
  refine reaches_cons orbit_379999 ?_
  refine reaches_cons orbit_388999 ?_
  refine reaches_cons orbit_444799 ?_
  refine reaches_cons orbit_444889 ?_
  refine reaches_cons orbit_445699 ?_
  refine reaches_cons orbit_445789 ?_
  refine reaches_cons orbit_446689 ?_
  refine reaches_cons orbit_446779 ?_
  refine reaches_cons orbit_455599 ?_
  refine reaches_cons orbit_455689 ?_
  refine reaches_cons orbit_455779 ?_
  refine reaches_cons orbit_456679 ?_
  refine reaches_cons orbit_466669 ?_
  refine reaches_cons orbit_469999 ?_
  refine reaches_cons orbit_478999 ?_
  refine reaches_cons orbit_488899 ?_
  refine reaches_cons orbit_555589 ?_
  refine reaches_cons orbit_555679 ?_
  refine reaches_cons orbit_556669 ?_
  refine reaches_cons orbit_559999 ?_
  refine reaches_cons orbit_568999 ?_
  refine reaches_cons orbit_577999 ?_
  refine reaches_cons orbit_578899 ?_
  refine reaches_cons orbit_588889 ?_
  refine reaches_cons orbit_667999 ?_
  refine reaches_cons orbit_668899 ?_
  refine reaches_cons orbit_677899 ?_
  refine reaches_cons orbit_678889 ?_
  refine reaches_cons orbit_777799 ?_
  refine reaches_cons orbit_777889 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_1 : wordsCheck (fun l => checkWord (starts 6 1) (1 :: l)) 6 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_1 : ∀ m ∈ starts 6 1, Reaches m := by
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_2 : wordsCheck (fun l => checkWord (starts 6 2) (2 :: l)) 6 2 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_2 : ∀ m ∈ starts 6 2, Reaches m := by
  refine reaches_cons orbit_1111222 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_3 : wordsCheck (fun l => checkWord (starts 6 3) (3 :: l)) 6 3 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_3 : ∀ m ∈ starts 6 3, Reaches m := by
  refine reaches_cons orbit_1111123 ?_
  refine reaches_cons orbit_1333333 ?_
  refine reaches_cons orbit_2233333 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_4 : wordsCheck (fun l => checkWord (starts 6 4) (4 :: l)) 6 4 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_4 : ∀ m ∈ starts 6 4, Reaches m := by
  refine reaches_cons orbit_1111114 ?_
  refine reaches_cons orbit_1114444 ?_
  refine reaches_cons orbit_1123444 ?_
  refine reaches_cons orbit_1133344 ?_
  refine reaches_cons orbit_1222444 ?_
  refine reaches_cons orbit_1223344 ?_
  refine reaches_cons orbit_1233334 ?_
  refine reaches_cons orbit_2222344 ?_
  refine reaches_cons orbit_2223334 ?_
  refine reaches_cons orbit_4444444 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_5 : wordsCheck (fun l => checkWord (starts 6 5) (5 :: l)) 6 5 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_5 : ∀ m ∈ starts 6 5, Reaches m := by
  refine reaches_cons orbit_1111555 ?_
  refine reaches_cons orbit_1112455 ?_
  refine reaches_cons orbit_1113355 ?_
  refine reaches_cons orbit_1113445 ?_
  refine reaches_cons orbit_1122355 ?_
  refine reaches_cons orbit_1122445 ?_
  refine reaches_cons orbit_1123345 ?_
  refine reaches_cons orbit_1133335 ?_
  refine reaches_cons orbit_1222255 ?_
  refine reaches_cons orbit_1222345 ?_
  refine reaches_cons orbit_1223335 ?_
  refine reaches_cons orbit_1255555 ?_
  refine reaches_cons orbit_1345555 ?_
  refine reaches_cons orbit_1444555 ?_
  refine reaches_cons orbit_2222245 ?_
  refine reaches_cons orbit_2222335 ?_
  refine reaches_cons orbit_2245555 ?_
  refine reaches_cons orbit_2335555 ?_
  refine reaches_cons orbit_2344555 ?_
  refine reaches_cons orbit_2444455 ?_
  refine reaches_cons orbit_3334555 ?_
  refine reaches_cons orbit_3344455 ?_
  refine reaches_cons orbit_3444445 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_6 : wordsCheck (fun l => checkWord (starts 6 6) (6 :: l)) 6 6 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_6 : ∀ m ∈ starts 6 6, Reaches m := by
  refine reaches_cons orbit_1111366 ?_
  refine reaches_cons orbit_1111456 ?_
  refine reaches_cons orbit_1112266 ?_
  refine reaches_cons orbit_1112356 ?_
  refine reaches_cons orbit_1112446 ?_
  refine reaches_cons orbit_1113346 ?_
  refine reaches_cons orbit_1122256 ?_
  refine reaches_cons orbit_1122346 ?_
  refine reaches_cons orbit_1123336 ?_
  refine reaches_cons orbit_1126666 ?_
  refine reaches_cons orbit_1135666 ?_
  refine reaches_cons orbit_1144666 ?_
  refine reaches_cons orbit_1145566 ?_
  refine reaches_cons orbit_1155556 ?_
  refine reaches_cons orbit_1222246 ?_
  refine reaches_cons orbit_1222336 ?_
  refine reaches_cons orbit_1225666 ?_
  refine reaches_cons orbit_1234666 ?_
  refine reaches_cons orbit_1235566 ?_
  refine reaches_cons orbit_1244566 ?_
  refine reaches_cons orbit_1245556 ?_
  refine reaches_cons orbit_1333666 ?_
  refine reaches_cons orbit_1334566 ?_
  refine reaches_cons orbit_1335556 ?_
  refine reaches_cons orbit_1344466 ?_
  refine reaches_cons orbit_1344556 ?_
  refine reaches_cons orbit_1444456 ?_
  refine reaches_cons orbit_1666666 ?_
  refine reaches_cons orbit_2222236 ?_
  refine reaches_cons orbit_2224666 ?_
  refine reaches_cons orbit_2225566 ?_
  refine reaches_cons orbit_2233666 ?_
  refine reaches_cons orbit_2234566 ?_
  refine reaches_cons orbit_2235556 ?_
  refine reaches_cons orbit_2244466 ?_
  refine reaches_cons orbit_2244556 ?_
  refine reaches_cons orbit_2333566 ?_
  refine reaches_cons orbit_2334466 ?_
  refine reaches_cons orbit_2334556 ?_
  refine reaches_cons orbit_2344456 ?_
  refine reaches_cons orbit_2444446 ?_
  refine reaches_cons orbit_2566666 ?_
  refine reaches_cons orbit_3333466 ?_
  refine reaches_cons orbit_3333556 ?_
  refine reaches_cons orbit_3334456 ?_
  refine reaches_cons orbit_3344446 ?_
  refine reaches_cons orbit_3466666 ?_
  refine reaches_cons orbit_3556666 ?_
  refine reaches_cons orbit_4456666 ?_
  refine reaches_cons orbit_4555666 ?_
  refine reaches_cons orbit_5555566 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_7 : wordsCheck (fun l => checkWord (starts 6 7) (7 :: l)) 6 7 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_7 : ∀ m ∈ starts 6 7, Reaches m := by
  refine reaches_cons orbit_1111177 ?_
  refine reaches_cons orbit_1111267 ?_
  refine reaches_cons orbit_1111357 ?_
  refine reaches_cons orbit_1111447 ?_
  refine reaches_cons orbit_1112257 ?_
  refine reaches_cons orbit_1112347 ?_
  refine reaches_cons orbit_1113337 ?_
  refine reaches_cons orbit_1114777 ?_
  refine reaches_cons orbit_1115677 ?_
  refine reaches_cons orbit_1116667 ?_
  refine reaches_cons orbit_1122247 ?_
  refine reaches_cons orbit_1122337 ?_
  refine reaches_cons orbit_1123777 ?_
  refine reaches_cons orbit_1124677 ?_
  refine reaches_cons orbit_1125577 ?_
  refine reaches_cons orbit_1125667 ?_
  refine reaches_cons orbit_1133677 ?_
  refine reaches_cons orbit_1134577 ?_
  refine reaches_cons orbit_1134667 ?_
  refine reaches_cons orbit_1135567 ?_
  refine reaches_cons orbit_1144477 ?_
  refine reaches_cons orbit_1144567 ?_
  refine reaches_cons orbit_1145557 ?_
  refine reaches_cons orbit_1177777 ?_
  refine reaches_cons orbit_1222237 ?_
  refine reaches_cons orbit_1222777 ?_
  refine reaches_cons orbit_1223677 ?_
  refine reaches_cons orbit_1224577 ?_
  refine reaches_cons orbit_1224667 ?_
  refine reaches_cons orbit_1225567 ?_
  refine reaches_cons orbit_1233577 ?_
  refine reaches_cons orbit_1233667 ?_
  refine reaches_cons orbit_1234477 ?_
  refine reaches_cons orbit_1234567 ?_
  refine reaches_cons orbit_1235557 ?_
  refine reaches_cons orbit_1244467 ?_
  refine reaches_cons orbit_1244557 ?_
  refine reaches_cons orbit_1267777 ?_
  refine reaches_cons orbit_1333477 ?_
  refine reaches_cons orbit_1333567 ?_
  refine reaches_cons orbit_1334467 ?_
  refine reaches_cons orbit_1334557 ?_
  refine reaches_cons orbit_1344457 ?_
  refine reaches_cons orbit_1357777 ?_
  refine reaches_cons orbit_1366777 ?_
  refine reaches_cons orbit_1444447 ?_
  refine reaches_cons orbit_1447777 ?_
  refine reaches_cons orbit_1456777 ?_
  refine reaches_cons orbit_1466677 ?_
  refine reaches_cons orbit_1555777 ?_
  refine reaches_cons orbit_1556677 ?_
  refine reaches_cons orbit_1566667 ?_
  refine reaches_cons orbit_2222227 ?_
  refine reaches_cons orbit_2222677 ?_
  refine reaches_cons orbit_2223577 ?_
  refine reaches_cons orbit_2223667 ?_
  refine reaches_cons orbit_2224477 ?_
  refine reaches_cons orbit_2224567 ?_
  refine reaches_cons orbit_2225557 ?_
  refine reaches_cons orbit_2233477 ?_
  refine reaches_cons orbit_2233567 ?_
  refine reaches_cons orbit_2234467 ?_
  refine reaches_cons orbit_2234557 ?_
  refine reaches_cons orbit_2244457 ?_
  refine reaches_cons orbit_2257777 ?_
  refine reaches_cons orbit_2266777 ?_
  refine reaches_cons orbit_2333377 ?_
  refine reaches_cons orbit_2333467 ?_
  refine reaches_cons orbit_2333557 ?_
  refine reaches_cons orbit_2334457 ?_
  refine reaches_cons orbit_2344447 ?_
  refine reaches_cons orbit_2347777 ?_
  refine reaches_cons orbit_2356777 ?_
  refine reaches_cons orbit_2366677 ?_
  refine reaches_cons orbit_2446777 ?_
  refine reaches_cons orbit_2455777 ?_
  refine reaches_cons orbit_2456677 ?_
  refine reaches_cons orbit_2466667 ?_
  refine reaches_cons orbit_2555677 ?_
  refine reaches_cons orbit_2556667 ?_
  refine reaches_cons orbit_3333367 ?_
  refine reaches_cons orbit_3333457 ?_
  refine reaches_cons orbit_3334447 ?_
  refine reaches_cons orbit_3337777 ?_
  refine reaches_cons orbit_3346777 ?_
  refine reaches_cons orbit_3355777 ?_
  refine reaches_cons orbit_3356677 ?_
  refine reaches_cons orbit_3366667 ?_
  refine reaches_cons orbit_3445777 ?_
  refine reaches_cons orbit_3446677 ?_
  refine reaches_cons orbit_3455677 ?_
  refine reaches_cons orbit_3456667 ?_
  refine reaches_cons orbit_3555577 ?_
  refine reaches_cons orbit_3555667 ?_
  refine reaches_cons orbit_4444777 ?_
  refine reaches_cons orbit_4445677 ?_
  refine reaches_cons orbit_4446667 ?_
  refine reaches_cons orbit_4455577 ?_
  refine reaches_cons orbit_4455667 ?_
  refine reaches_cons orbit_4555567 ?_
  refine reaches_cons orbit_4777777 ?_
  refine reaches_cons orbit_5555557 ?_
  refine reaches_cons orbit_5677777 ?_
  refine reaches_cons orbit_6667777 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_8 : wordsCheck (fun l => checkWord (starts 6 8) (8 :: l)) 6 8 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
private theorem known_6_8 : ∀ m ∈ starts 6 8, Reaches m := by
  refine reaches_cons orbit_1111168 ?_
  refine reaches_cons orbit_1111258 ?_
  refine reaches_cons orbit_1111348 ?_
  refine reaches_cons orbit_1111888 ?_
  refine reaches_cons orbit_1112248 ?_
  refine reaches_cons orbit_1112338 ?_
  refine reaches_cons orbit_1112788 ?_
  refine reaches_cons orbit_1113688 ?_
  refine reaches_cons orbit_1113778 ?_
  refine reaches_cons orbit_1114588 ?_
  refine reaches_cons orbit_1114678 ?_
  refine reaches_cons orbit_1115578 ?_
  refine reaches_cons orbit_1115668 ?_
  refine reaches_cons orbit_1122238 ?_
  refine reaches_cons orbit_1122688 ?_
  refine reaches_cons orbit_1122778 ?_
  refine reaches_cons orbit_1123588 ?_
  refine reaches_cons orbit_1123678 ?_
  refine reaches_cons orbit_1124488 ?_
  refine reaches_cons orbit_1124578 ?_
  refine reaches_cons orbit_1124668 ?_
  refine reaches_cons orbit_1125568 ?_
  refine reaches_cons orbit_1133488 ?_
  refine reaches_cons orbit_1133578 ?_
  refine reaches_cons orbit_1133668 ?_
  refine reaches_cons orbit_1134478 ?_
  refine reaches_cons orbit_1134568 ?_
  refine reaches_cons orbit_1135558 ?_
  refine reaches_cons orbit_1138888 ?_
  refine reaches_cons orbit_1144468 ?_
  refine reaches_cons orbit_1144558 ?_
  refine reaches_cons orbit_1147888 ?_
  refine reaches_cons orbit_1156888 ?_
  refine reaches_cons orbit_1157788 ?_
  refine reaches_cons orbit_1166788 ?_
  refine reaches_cons orbit_1167778 ?_
  refine reaches_cons orbit_1222228 ?_
  refine reaches_cons orbit_1222588 ?_
  refine reaches_cons orbit_1222678 ?_
  refine reaches_cons orbit_1223488 ?_
  refine reaches_cons orbit_1223578 ?_
  refine reaches_cons orbit_1223668 ?_
  refine reaches_cons orbit_1224478 ?_
  refine reaches_cons orbit_1224568 ?_
  refine reaches_cons orbit_1225558 ?_
  refine reaches_cons orbit_1228888 ?_
  refine reaches_cons orbit_1233388 ?_
  refine reaches_cons orbit_1233478 ?_
  refine reaches_cons orbit_1233568 ?_
  refine reaches_cons orbit_1234468 ?_
  refine reaches_cons orbit_1234558 ?_
  refine reaches_cons orbit_1237888 ?_
  refine reaches_cons orbit_1244458 ?_
  refine reaches_cons orbit_1246888 ?_
  refine reaches_cons orbit_1247788 ?_
  refine reaches_cons orbit_1255888 ?_
  refine reaches_cons orbit_1256788 ?_
  refine reaches_cons orbit_1257778 ?_
  refine reaches_cons orbit_1266688 ?_
  refine reaches_cons orbit_1266778 ?_
  refine reaches_cons orbit_1333378 ?_
  refine reaches_cons orbit_1333468 ?_
  refine reaches_cons orbit_1333558 ?_
  refine reaches_cons orbit_1334458 ?_
  refine reaches_cons orbit_1336888 ?_
  refine reaches_cons orbit_1337788 ?_
  refine reaches_cons orbit_1344448 ?_
  refine reaches_cons orbit_1345888 ?_
  refine reaches_cons orbit_1346788 ?_
  refine reaches_cons orbit_1347778 ?_
  refine reaches_cons orbit_1355788 ?_
  refine reaches_cons orbit_1356688 ?_
  refine reaches_cons orbit_1356778 ?_
  refine reaches_cons orbit_1366678 ?_
  refine reaches_cons orbit_1444888 ?_
  refine reaches_cons orbit_1445788 ?_
  refine reaches_cons orbit_1446688 ?_
  refine reaches_cons orbit_1446778 ?_
  refine reaches_cons orbit_1455688 ?_
  refine reaches_cons orbit_1455778 ?_
  refine reaches_cons orbit_1456678 ?_
  refine reaches_cons orbit_1466668 ?_
  refine reaches_cons orbit_1555588 ?_
  refine reaches_cons orbit_1555678 ?_
  refine reaches_cons orbit_1556668 ?_
  refine reaches_cons orbit_1588888 ?_
  refine reaches_cons orbit_1678888 ?_
  refine reaches_cons orbit_1777888 ?_
  refine reaches_cons orbit_2222488 ?_
  refine reaches_cons orbit_2222578 ?_
  refine reaches_cons orbit_2222668 ?_
  refine reaches_cons orbit_2223388 ?_
  refine reaches_cons orbit_2223478 ?_
  refine reaches_cons orbit_2223568 ?_
  refine reaches_cons orbit_2224468 ?_
  refine reaches_cons orbit_2224558 ?_
  refine reaches_cons orbit_2227888 ?_
  refine reaches_cons orbit_2233378 ?_
  refine reaches_cons orbit_2233468 ?_
  refine reaches_cons orbit_2233558 ?_
  refine reaches_cons orbit_2234458 ?_
  refine reaches_cons orbit_2236888 ?_
  refine reaches_cons orbit_2237788 ?_
  refine reaches_cons orbit_2244448 ?_
  refine reaches_cons orbit_2245888 ?_
  refine reaches_cons orbit_2246788 ?_
  refine reaches_cons orbit_2247778 ?_
  refine reaches_cons orbit_2255788 ?_
  refine reaches_cons orbit_2256688 ?_
  refine reaches_cons orbit_2256778 ?_
  refine reaches_cons orbit_2266678 ?_
  refine reaches_cons orbit_2333368 ?_
  refine reaches_cons orbit_2333458 ?_
  refine reaches_cons orbit_2334448 ?_
  refine reaches_cons orbit_2335888 ?_
  refine reaches_cons orbit_2336788 ?_
  refine reaches_cons orbit_2337778 ?_
  refine reaches_cons orbit_2344888 ?_
  refine reaches_cons orbit_2345788 ?_
  refine reaches_cons orbit_2346688 ?_
  refine reaches_cons orbit_2346778 ?_
  refine reaches_cons orbit_2355688 ?_
  refine reaches_cons orbit_2355778 ?_
  refine reaches_cons orbit_2356678 ?_
  refine reaches_cons orbit_2366668 ?_
  refine reaches_cons orbit_2444788 ?_
  refine reaches_cons orbit_2445688 ?_
  refine reaches_cons orbit_2445778 ?_
  refine reaches_cons orbit_2446678 ?_
  refine reaches_cons orbit_2455588 ?_
  refine reaches_cons orbit_2455678 ?_
  refine reaches_cons orbit_2456668 ?_
  refine reaches_cons orbit_2488888 ?_
  refine reaches_cons orbit_2555578 ?_
  refine reaches_cons orbit_2555668 ?_
  refine reaches_cons orbit_2578888 ?_
  refine reaches_cons orbit_2668888 ?_
  refine reaches_cons orbit_2677888 ?_
  refine reaches_cons orbit_2777788 ?_
  refine reaches_cons orbit_3333358 ?_
  refine reaches_cons orbit_3333448 ?_
  refine reaches_cons orbit_3334888 ?_
  refine reaches_cons orbit_3335788 ?_
  refine reaches_cons orbit_3336688 ?_
  refine reaches_cons orbit_3336778 ?_
  refine reaches_cons orbit_3344788 ?_
  refine reaches_cons orbit_3345688 ?_
  refine reaches_cons orbit_3345778 ?_
  refine reaches_cons orbit_3346678 ?_
  refine reaches_cons orbit_3355588 ?_
  refine reaches_cons orbit_3355678 ?_
  refine reaches_cons orbit_3356668 ?_
  refine reaches_cons orbit_3388888 ?_
  refine reaches_cons orbit_3444688 ?_
  refine reaches_cons orbit_3444778 ?_
  refine reaches_cons orbit_3445588 ?_
  refine reaches_cons orbit_3445678 ?_
  refine reaches_cons orbit_3446668 ?_
  refine reaches_cons orbit_3455578 ?_
  refine reaches_cons orbit_3455668 ?_
  refine reaches_cons orbit_3478888 ?_
  refine reaches_cons orbit_3555568 ?_
  refine reaches_cons orbit_3568888 ?_
  refine reaches_cons orbit_3577888 ?_
  refine reaches_cons orbit_3667888 ?_
  refine reaches_cons orbit_3677788 ?_
  refine reaches_cons orbit_3777778 ?_
  refine reaches_cons orbit_4444588 ?_
  refine reaches_cons orbit_4444678 ?_
  refine reaches_cons orbit_4445578 ?_
  refine reaches_cons orbit_4445668 ?_
  refine reaches_cons orbit_4455568 ?_
  refine reaches_cons orbit_4468888 ?_
  refine reaches_cons orbit_4477888 ?_
  refine reaches_cons orbit_4555558 ?_
  refine reaches_cons orbit_4558888 ?_
  refine reaches_cons orbit_4567888 ?_
  refine reaches_cons orbit_4577788 ?_
  refine reaches_cons orbit_4666888 ?_
  refine reaches_cons orbit_4667788 ?_
  refine reaches_cons orbit_4677778 ?_
  refine reaches_cons orbit_5557888 ?_
  refine reaches_cons orbit_5566888 ?_
  refine reaches_cons orbit_5567788 ?_
  refine reaches_cons orbit_5577778 ?_
  refine reaches_cons orbit_5666788 ?_
  refine reaches_cons orbit_5667778 ?_
  refine reaches_cons orbit_6666688 ?_
  refine reaches_cons orbit_6666778 ?_
  refine reaches_cons orbit_7888888 ?_
  intro m hm
  simp [starts] at hm

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_1 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 1 :: l)) 5 1 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_2 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 2 :: l)) 5 2 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_3 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 3 :: l)) 5 3 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_4 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 4 :: l)) 5 4 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_5 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 5 :: l)) 5 5 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_6 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 6 :: l)) 5 6 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_7 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 7 :: l)) 5 7 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_8 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 8 :: l)) 5 8 = true :=
  by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem block_6_9_9 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: 9 :: l)) 5 9 = true :=
  by decide +kernel

private theorem block_6_9 : wordsCheck (fun l => checkWord (starts 6 9) (9 :: l)) 6 9 = true := by
  change (List.range 9).all (fun t => wordsCheck (fun l => checkWord (starts 6 9) (9 :: (t + 1) :: l)) 5 (t + 1)) = true
  rw [List.all_eq_true]
  intro t ht
  have ht := List.mem_range.mp ht
  interval_cases t
  · exact block_6_9_1
  · exact block_6_9_2
  · exact block_6_9_3
  · exact block_6_9_4
  · exact block_6_9_5
  · exact block_6_9_6
  · exact block_6_9_7
  · exact block_6_9_8
  · exact block_6_9_9

set_option maxRecDepth 12000 in
private theorem known_6_9 : ∀ m ∈ starts 6 9, Reaches m := by
  refine reaches_cons orbit_1111159 ?_
  refine reaches_cons orbit_1111249 ?_
  refine reaches_cons orbit_1111339 ?_
  refine reaches_cons orbit_1111699 ?_
  refine reaches_cons orbit_1111789 ?_
  refine reaches_cons orbit_1112239 ?_
  refine reaches_cons orbit_1112599 ?_
  refine reaches_cons orbit_1112689 ?_
  refine reaches_cons orbit_1112779 ?_
  refine reaches_cons orbit_1113499 ?_
  refine reaches_cons orbit_1113589 ?_
  refine reaches_cons orbit_1113679 ?_
  refine reaches_cons orbit_1114489 ?_
  refine reaches_cons orbit_1114579 ?_
  refine reaches_cons orbit_1114669 ?_
  refine reaches_cons orbit_1115569 ?_
  refine reaches_cons orbit_1117999 ?_
  refine reaches_cons orbit_1118899 ?_
  refine reaches_cons orbit_1122229 ?_
  refine reaches_cons orbit_1122499 ?_
  refine reaches_cons orbit_1122589 ?_
  refine reaches_cons orbit_1122679 ?_
  refine reaches_cons orbit_1123399 ?_
  refine reaches_cons orbit_1123489 ?_
  refine reaches_cons orbit_1123579 ?_
  refine reaches_cons orbit_1123669 ?_
  refine reaches_cons orbit_1124479 ?_
  refine reaches_cons orbit_1124569 ?_
  refine reaches_cons orbit_1125559 ?_
  refine reaches_cons orbit_1126999 ?_
  refine reaches_cons orbit_1127899 ?_
  refine reaches_cons orbit_1128889 ?_
  refine reaches_cons orbit_1133389 ?_
  refine reaches_cons orbit_1133479 ?_
  refine reaches_cons orbit_1133569 ?_
  refine reaches_cons orbit_1134469 ?_
  refine reaches_cons orbit_1134559 ?_
  refine reaches_cons orbit_1135999 ?_
  refine reaches_cons orbit_1136899 ?_
  refine reaches_cons orbit_1137799 ?_
  refine reaches_cons orbit_1137889 ?_
  refine reaches_cons orbit_1144459 ?_
  refine reaches_cons orbit_1144999 ?_
  refine reaches_cons orbit_1145899 ?_
  refine reaches_cons orbit_1146799 ?_
  refine reaches_cons orbit_1146889 ?_
  refine reaches_cons orbit_1147789 ?_
  refine reaches_cons orbit_1155799 ?_
  refine reaches_cons orbit_1155889 ?_
  refine reaches_cons orbit_1156699 ?_
  refine reaches_cons orbit_1156789 ?_
  refine reaches_cons orbit_1157779 ?_
  refine reaches_cons orbit_1166689 ?_
  refine reaches_cons orbit_1166779 ?_
  refine reaches_cons orbit_1189999 ?_
  refine reaches_cons orbit_1222399 ?_
  refine reaches_cons orbit_1222489 ?_
  refine reaches_cons orbit_1222579 ?_
  refine reaches_cons orbit_1222669 ?_
  refine reaches_cons orbit_1223389 ?_
  refine reaches_cons orbit_1223479 ?_
  refine reaches_cons orbit_1223569 ?_
  refine reaches_cons orbit_1224469 ?_
  refine reaches_cons orbit_1224559 ?_
  refine reaches_cons orbit_1225999 ?_
  refine reaches_cons orbit_1226899 ?_
  refine reaches_cons orbit_1227799 ?_
  refine reaches_cons orbit_1227889 ?_
  refine reaches_cons orbit_1233379 ?_
  refine reaches_cons orbit_1233469 ?_
  refine reaches_cons orbit_1233559 ?_
  refine reaches_cons orbit_1234459 ?_
  refine reaches_cons orbit_1234999 ?_
  refine reaches_cons orbit_1235899 ?_
  refine reaches_cons orbit_1236799 ?_
  refine reaches_cons orbit_1236889 ?_
  refine reaches_cons orbit_1237789 ?_
  refine reaches_cons orbit_1244449 ?_
  refine reaches_cons orbit_1244899 ?_
  refine reaches_cons orbit_1245799 ?_
  refine reaches_cons orbit_1245889 ?_
  refine reaches_cons orbit_1246699 ?_
  refine reaches_cons orbit_1246789 ?_
  refine reaches_cons orbit_1247779 ?_
  refine reaches_cons orbit_1255699 ?_
  refine reaches_cons orbit_1255789 ?_
  refine reaches_cons orbit_1256689 ?_
  refine reaches_cons orbit_1256779 ?_
  refine reaches_cons orbit_1266679 ?_
  refine reaches_cons orbit_1279999 ?_
  refine reaches_cons orbit_1288999 ?_
  refine reaches_cons orbit_1333369 ?_
  refine reaches_cons orbit_1333459 ?_
  refine reaches_cons orbit_1333999 ?_
  refine reaches_cons orbit_1334449 ?_
  refine reaches_cons orbit_1334899 ?_
  refine reaches_cons orbit_1335799 ?_
  refine reaches_cons orbit_1335889 ?_
  refine reaches_cons orbit_1336699 ?_
  refine reaches_cons orbit_1336789 ?_
  refine reaches_cons orbit_1337779 ?_
  refine reaches_cons orbit_1344799 ?_
  refine reaches_cons orbit_1344889 ?_
  refine reaches_cons orbit_1345699 ?_
  refine reaches_cons orbit_1345789 ?_
  refine reaches_cons orbit_1346689 ?_
  refine reaches_cons orbit_1346779 ?_
  refine reaches_cons orbit_1355599 ?_
  refine reaches_cons orbit_1355689 ?_
  refine reaches_cons orbit_1355779 ?_
  refine reaches_cons orbit_1356679 ?_
  refine reaches_cons orbit_1366669 ?_
  refine reaches_cons orbit_1369999 ?_
  refine reaches_cons orbit_1378999 ?_
  refine reaches_cons orbit_1388899 ?_
  refine reaches_cons orbit_1444699 ?_
  refine reaches_cons orbit_1444789 ?_
  refine reaches_cons orbit_1445599 ?_
  refine reaches_cons orbit_1445689 ?_
  refine reaches_cons orbit_1445779 ?_
  refine reaches_cons orbit_1446679 ?_
  refine reaches_cons orbit_1455589 ?_
  refine reaches_cons orbit_1455679 ?_
  refine reaches_cons orbit_1456669 ?_
  refine reaches_cons orbit_1459999 ?_
  refine reaches_cons orbit_1468999 ?_
  refine reaches_cons orbit_1477999 ?_
  refine reaches_cons orbit_1478899 ?_
  refine reaches_cons orbit_1488889 ?_
  refine reaches_cons orbit_1555579 ?_
  refine reaches_cons orbit_1555669 ?_
  refine reaches_cons orbit_1558999 ?_
  refine reaches_cons orbit_1567999 ?_
  refine reaches_cons orbit_1568899 ?_
  refine reaches_cons orbit_1577899 ?_
  refine reaches_cons orbit_1578889 ?_
  refine reaches_cons orbit_1666999 ?_
  refine reaches_cons orbit_1667899 ?_
  refine reaches_cons orbit_1668889 ?_
  refine reaches_cons orbit_1677799 ?_
  refine reaches_cons orbit_1677889 ?_
  refine reaches_cons orbit_1777789 ?_
  refine reaches_cons orbit_1999999 ?_
  refine reaches_cons orbit_2222299 ?_
  refine reaches_cons orbit_2222389 ?_
  refine reaches_cons orbit_2222479 ?_
  refine reaches_cons orbit_2222569 ?_
  refine reaches_cons orbit_2223379 ?_
  refine reaches_cons orbit_2223469 ?_
  refine reaches_cons orbit_2223559 ?_
  refine reaches_cons orbit_2224459 ?_
  refine reaches_cons orbit_2224999 ?_
  refine reaches_cons orbit_2225899 ?_
  refine reaches_cons orbit_2226799 ?_
  refine reaches_cons orbit_2226889 ?_
  refine reaches_cons orbit_2227789 ?_
  refine reaches_cons orbit_2233369 ?_
  refine reaches_cons orbit_2233459 ?_
  refine reaches_cons orbit_2233999 ?_
  refine reaches_cons orbit_2234449 ?_
  refine reaches_cons orbit_2234899 ?_
  refine reaches_cons orbit_2235799 ?_
  refine reaches_cons orbit_2235889 ?_
  refine reaches_cons orbit_2236699 ?_
  refine reaches_cons orbit_2236789 ?_
  refine reaches_cons orbit_2237779 ?_
  refine reaches_cons orbit_2244799 ?_
  refine reaches_cons orbit_2244889 ?_
  refine reaches_cons orbit_2245699 ?_
  refine reaches_cons orbit_2245789 ?_
  refine reaches_cons orbit_2246689 ?_
  refine reaches_cons orbit_2246779 ?_
  refine reaches_cons orbit_2255599 ?_
  refine reaches_cons orbit_2255689 ?_
  refine reaches_cons orbit_2255779 ?_
  refine reaches_cons orbit_2256679 ?_
  refine reaches_cons orbit_2266669 ?_
  refine reaches_cons orbit_2269999 ?_
  refine reaches_cons orbit_2278999 ?_
  refine reaches_cons orbit_2288899 ?_
  refine reaches_cons orbit_2333359 ?_
  refine reaches_cons orbit_2333449 ?_
  refine reaches_cons orbit_2333899 ?_
  refine reaches_cons orbit_2334799 ?_
  refine reaches_cons orbit_2334889 ?_
  refine reaches_cons orbit_2335699 ?_
  refine reaches_cons orbit_2335789 ?_
  refine reaches_cons orbit_2336689 ?_
  refine reaches_cons orbit_2336779 ?_
  refine reaches_cons orbit_2344699 ?_
  refine reaches_cons orbit_2344789 ?_
  refine reaches_cons orbit_2345599 ?_
  refine reaches_cons orbit_2345689 ?_
  refine reaches_cons orbit_2345779 ?_
  refine reaches_cons orbit_2346679 ?_
  refine reaches_cons orbit_2355589 ?_
  refine reaches_cons orbit_2355679 ?_
  refine reaches_cons orbit_2356669 ?_
  refine reaches_cons orbit_2359999 ?_
  refine reaches_cons orbit_2368999 ?_
  refine reaches_cons orbit_2377999 ?_
  refine reaches_cons orbit_2378899 ?_
  refine reaches_cons orbit_2388889 ?_
  refine reaches_cons orbit_2444599 ?_
  refine reaches_cons orbit_2444689 ?_
  refine reaches_cons orbit_2444779 ?_
  refine reaches_cons orbit_2445589 ?_
  refine reaches_cons orbit_2445679 ?_
  refine reaches_cons orbit_2446669 ?_
  refine reaches_cons orbit_2449999 ?_
  refine reaches_cons orbit_2455579 ?_
  refine reaches_cons orbit_2455669 ?_
  refine reaches_cons orbit_2458999 ?_
  refine reaches_cons orbit_2467999 ?_
  refine reaches_cons orbit_2468899 ?_
  refine reaches_cons orbit_2477899 ?_
  refine reaches_cons orbit_2478889 ?_
  refine reaches_cons orbit_2555569 ?_
  refine reaches_cons orbit_2557999 ?_
  refine reaches_cons orbit_2558899 ?_
  refine reaches_cons orbit_2566999 ?_
  refine reaches_cons orbit_2567899 ?_
  refine reaches_cons orbit_2568889 ?_
  refine reaches_cons orbit_2577799 ?_
  refine reaches_cons orbit_2577889 ?_
  refine reaches_cons orbit_2666899 ?_
  refine reaches_cons orbit_2667799 ?_
  refine reaches_cons orbit_2667889 ?_
  refine reaches_cons orbit_2677789 ?_
  refine reaches_cons orbit_2777779 ?_
  refine reaches_cons orbit_2899999 ?_
  refine reaches_cons orbit_3333349 ?_
  refine reaches_cons orbit_3333799 ?_
  refine reaches_cons orbit_3333889 ?_
  refine reaches_cons orbit_3334699 ?_
  refine reaches_cons orbit_3334789 ?_
  refine reaches_cons orbit_3335599 ?_
  refine reaches_cons orbit_3335689 ?_
  refine reaches_cons orbit_3335779 ?_
  refine reaches_cons orbit_3336679 ?_
  refine reaches_cons orbit_3344599 ?_
  refine reaches_cons orbit_3344689 ?_
  refine reaches_cons orbit_3344779 ?_
  refine reaches_cons orbit_3345589 ?_
  refine reaches_cons orbit_3345679 ?_
  refine reaches_cons orbit_3346669 ?_
  refine reaches_cons orbit_3349999 ?_
  refine reaches_cons orbit_3355579 ?_
  refine reaches_cons orbit_3355669 ?_
  refine reaches_cons orbit_3358999 ?_
  refine reaches_cons orbit_3367999 ?_
  refine reaches_cons orbit_3368899 ?_
  refine reaches_cons orbit_3377899 ?_
  refine reaches_cons orbit_3378889 ?_
  refine reaches_cons orbit_3444499 ?_
  refine reaches_cons orbit_3444589 ?_
  refine reaches_cons orbit_3444679 ?_
  refine reaches_cons orbit_3445579 ?_
  refine reaches_cons orbit_3445669 ?_
  refine reaches_cons orbit_3448999 ?_
  refine reaches_cons orbit_3455569 ?_
  refine reaches_cons orbit_3457999 ?_
  refine reaches_cons orbit_3458899 ?_
  refine reaches_cons orbit_3466999 ?_
  refine reaches_cons orbit_3467899 ?_
  refine reaches_cons orbit_3468889 ?_
  refine reaches_cons orbit_3477799 ?_
  refine reaches_cons orbit_3477889 ?_
  refine reaches_cons orbit_3555559 ?_
  refine reaches_cons orbit_3556999 ?_
  refine reaches_cons orbit_3557899 ?_
  refine reaches_cons orbit_3558889 ?_
  refine reaches_cons orbit_3566899 ?_
  refine reaches_cons orbit_3567799 ?_
  refine reaches_cons orbit_3567889 ?_
  refine reaches_cons orbit_3577789 ?_
  refine reaches_cons orbit_3666799 ?_
  refine reaches_cons orbit_3666889 ?_
  refine reaches_cons orbit_3667789 ?_
  refine reaches_cons orbit_3677779 ?_
  refine reaches_cons orbit_3799999 ?_
  refine reaches_cons orbit_3889999 ?_
  refine reaches_cons orbit_4444489 ?_
  refine reaches_cons orbit_4444579 ?_
  refine reaches_cons orbit_4444669 ?_
  refine reaches_cons orbit_4445569 ?_
  refine reaches_cons orbit_4447999 ?_
  refine reaches_cons orbit_4448899 ?_
  refine reaches_cons orbit_4455559 ?_
  refine reaches_cons orbit_4456999 ?_
  refine reaches_cons orbit_4457899 ?_
  refine reaches_cons orbit_4458889 ?_
  refine reaches_cons orbit_4466899 ?_
  refine reaches_cons orbit_4467799 ?_
  refine reaches_cons orbit_4467889 ?_
  refine reaches_cons orbit_4477789 ?_
  refine reaches_cons orbit_4555999 ?_
  refine reaches_cons orbit_4556899 ?_
  refine reaches_cons orbit_4557799 ?_
  refine reaches_cons orbit_4557889 ?_
  refine reaches_cons orbit_4566799 ?_
  refine reaches_cons orbit_4566889 ?_
  refine reaches_cons orbit_4567789 ?_
  refine reaches_cons orbit_4577779 ?_
  refine reaches_cons orbit_4666699 ?_
  refine reaches_cons orbit_4666789 ?_
  refine reaches_cons orbit_4667779 ?_
  refine reaches_cons orbit_4699999 ?_
  refine reaches_cons orbit_4789999 ?_
  refine reaches_cons orbit_4888999 ?_
  refine reaches_cons orbit_5555899 ?_
  refine reaches_cons orbit_5556799 ?_
  refine reaches_cons orbit_5556889 ?_
  refine reaches_cons orbit_5557789 ?_
  refine reaches_cons orbit_5566699 ?_
  refine reaches_cons orbit_5566789 ?_
  refine reaches_cons orbit_5567779 ?_
  refine reaches_cons orbit_5599999 ?_
  refine reaches_cons orbit_5666689 ?_
  refine reaches_cons orbit_5666779 ?_
  refine reaches_cons orbit_5689999 ?_
  refine reaches_cons orbit_5779999 ?_
  refine reaches_cons orbit_5788999 ?_
  refine reaches_cons orbit_5888899 ?_
  refine reaches_cons orbit_6666679 ?_
  refine reaches_cons orbit_6679999 ?_
  refine reaches_cons orbit_6688999 ?_
  refine reaches_cons orbit_6778999 ?_
  refine reaches_cons orbit_6788899 ?_
  refine reaches_cons orbit_6888889 ?_
  refine reaches_cons orbit_7777999 ?_
  refine reaches_cons orbit_7778899 ?_
  refine reaches_cons orbit_7788889 ?_
  intro m hm
  simp [starts] at hm

private theorem for_group {n d : ℕ} (hn : n ≤ 6) (hd : 0 < d) (hd9 : d ≤ 9) :
    (wordsCheck (fun l => checkWord (starts n d) (d :: l)) n d = true) ∧
      ∀ m ∈ starts n d, Reaches m := by
  interval_cases n <;> interval_cases d
  · exact ⟨block_0_1, known_0_1⟩
  · exact ⟨block_0_2, known_0_2⟩
  · exact ⟨block_0_3, known_0_3⟩
  · exact ⟨block_0_4, known_0_4⟩
  · exact ⟨block_0_5, known_0_5⟩
  · exact ⟨block_0_6, known_0_6⟩
  · exact ⟨block_0_7, known_0_7⟩
  · exact ⟨block_0_8, known_0_8⟩
  · exact ⟨block_0_9, known_0_9⟩
  · exact ⟨block_1_1, known_1_1⟩
  · exact ⟨block_1_2, known_1_2⟩
  · exact ⟨block_1_3, known_1_3⟩
  · exact ⟨block_1_4, known_1_4⟩
  · exact ⟨block_1_5, known_1_5⟩
  · exact ⟨block_1_6, known_1_6⟩
  · exact ⟨block_1_7, known_1_7⟩
  · exact ⟨block_1_8, known_1_8⟩
  · exact ⟨block_1_9, known_1_9⟩
  · exact ⟨block_2_1, known_2_1⟩
  · exact ⟨block_2_2, known_2_2⟩
  · exact ⟨block_2_3, known_2_3⟩
  · exact ⟨block_2_4, known_2_4⟩
  · exact ⟨block_2_5, known_2_5⟩
  · exact ⟨block_2_6, known_2_6⟩
  · exact ⟨block_2_7, known_2_7⟩
  · exact ⟨block_2_8, known_2_8⟩
  · exact ⟨block_2_9, known_2_9⟩
  · exact ⟨block_3_1, known_3_1⟩
  · exact ⟨block_3_2, known_3_2⟩
  · exact ⟨block_3_3, known_3_3⟩
  · exact ⟨block_3_4, known_3_4⟩
  · exact ⟨block_3_5, known_3_5⟩
  · exact ⟨block_3_6, known_3_6⟩
  · exact ⟨block_3_7, known_3_7⟩
  · exact ⟨block_3_8, known_3_8⟩
  · exact ⟨block_3_9, known_3_9⟩
  · exact ⟨block_4_1, known_4_1⟩
  · exact ⟨block_4_2, known_4_2⟩
  · exact ⟨block_4_3, known_4_3⟩
  · exact ⟨block_4_4, known_4_4⟩
  · exact ⟨block_4_5, known_4_5⟩
  · exact ⟨block_4_6, known_4_6⟩
  · exact ⟨block_4_7, known_4_7⟩
  · exact ⟨block_4_8, known_4_8⟩
  · exact ⟨block_4_9, known_4_9⟩
  · exact ⟨block_5_1, known_5_1⟩
  · exact ⟨block_5_2, known_5_2⟩
  · exact ⟨block_5_3, known_5_3⟩
  · exact ⟨block_5_4, known_5_4⟩
  · exact ⟨block_5_5, known_5_5⟩
  · exact ⟨block_5_6, known_5_6⟩
  · exact ⟨block_5_7, known_5_7⟩
  · exact ⟨block_5_8, known_5_8⟩
  · exact ⟨block_5_9, known_5_9⟩
  · exact ⟨block_6_1, known_6_1⟩
  · exact ⟨block_6_2, known_6_2⟩
  · exact ⟨block_6_3, known_6_3⟩
  · exact ⟨block_6_4, known_6_4⟩
  · exact ⟨block_6_5, known_6_5⟩
  · exact ⟨block_6_6, known_6_6⟩
  · exact ⟨block_6_7, known_6_7⟩
  · exact ⟨block_6_8, known_6_8⟩
  · exact ⟨block_6_9, known_6_9⟩

theorem finite : OMA.R_oeis_a004000_R3_H3_R1.H1 := by
  intro m hsort hmod hlen
  have hm : m ≠ 0 := by
    intro h
    subst m
    simp at hmod
  have hnonempty : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hpos (d : ℕ) (hd : d ∈ Nat.digits 10 m) : 0 < d :=
    (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hm)).trans_le
      (hsort.pairwise.rel_getLast hd)
  obtain ⟨d, l, he⟩ := List.exists_cons_of_ne_nil hnonempty
  have hd : d ∈ Nat.digits 10 m := by rw [he]; simp
  have hmax : d ≤ 9 := Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd)
  have hsize : l.length ≤ 6 := by rw [he] at hlen; simp only [List.length_cons] at hlen; omega
  have hpair := List.pairwise_cons.mp ((he ▸ hsort : (d :: l).SortedGE).pairwise)
  have hbound (x : ℕ) (hx : x ∈ l) : 0 < x ∧ x ≤ d :=
    ⟨hpos x (by rw [he]; exact List.mem_cons_of_mem d hx), hpair.1 x hx⟩
  obtain ⟨hcheck, hknown⟩ := for_group hsize (hpos d hd) hmax
  have hc : checkWord (starts l.length d) (d :: l) = true :=
    wordsCheck_sound (l := l) (hi := d) (test := fun tail => checkWord (starts l.length d) (d :: tail))
      hpair.2.sortedGE hbound hcheck
  have hm' : Nat.ofDigits 10 (d :: l) = m := by rw [← he, Nat.ofDigits_digits]
  have hsum : (d :: l).sum % 9 = 1 := by
    have hnine := Nat.modEq_nine_digits_sum m
    change m % 9 = (Nat.digits 10 m).sum % 9 at hnine
    rw [← he, ← hnine, hmod]
  unfold checkWord at hc
  rw [if_pos hsum, hm'] at hc
  exact hknown m (List.contains_iff_mem.mp hc)

end A004000ResidueOne

theorem OMA.solution : OMA.R_oeis_a004000_R3_H3_R1.H1 := A004000ResidueOne.finite
