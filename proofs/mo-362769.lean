import OMAStatements.S_mo_362769
import Mathlib

open OMA.S_mo_362769 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362769.main) := by
  intro h
  have key := h 0 1 (by norm_num) ![0, 10, 0] (by intro j; fin_cases j <;> simp) 5 (by norm_num)
  have w5 : ¬ Wins (Function.update ![0, 10, 0] 0 5) 0 := by
    intro hw
    have h1 := hw.2 1 (by decide)
    simp [Function.update] at h1
    try norm_num at h1
  have w1 : ¬ Wins (Function.update ![0, 10, 0] 0 1) 0 := by
    intro hw
    have h1 := hw.2 1 (by decide)
    simp [Function.update] at h1
    try norm_num at h1
  simp only [utility, w5, w1, if_false, secondBid] at key
  simp [Function.update] at key
  try norm_num at key
