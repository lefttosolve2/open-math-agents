import OMAStatements.S_arxiv_2203_12077
import Mathlib

open OMA.S_arxiv_2203_12077

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_12077.main := by
  intro R _ θ₀ θ₁
  have w1 : weight (fun _ ↦ false) (false, false, false, false, false) = 0 := by decide
  have w2 : weight (fun _ ↦ false) (false, false, false, false, true) = 8 := by decide
  have w3 : weight (fun _ ↦ false) (false, false, false, true, false) = 8 := by decide
  have w4 : weight (fun _ ↦ false) (false, false, false, true, true) = 8 := by decide
  have w5 : weight (fun _ ↦ false) (false, false, true, false, false) = 8 := by decide
  have w6 : weight (fun _ ↦ false) (false, false, true, false, true) = 8 := by decide
  have w7 : weight (fun _ ↦ false) (false, false, true, true, false) = 8 := by decide
  have w8 : weight (fun _ ↦ false) (false, false, true, true, true) = 8 := by decide
  have w9 : weight (fun _ ↦ false) (false, true, false, false, false) = 8 := by decide
  have w10 : weight (fun _ ↦ false) (false, true, false, false, true) = 8 := by decide
  have w11 : weight (fun _ ↦ false) (false, true, false, true, false) = 8 := by decide
  have w12 : weight (fun _ ↦ false) (false, true, false, true, true) = 8 := by decide
  have w13 : weight (fun _ ↦ false) (false, true, true, false, false) = 8 := by decide
  have w14 : weight (fun _ ↦ false) (false, true, true, false, true) = 8 := by decide
  have w15 : weight (fun _ ↦ false) (false, true, true, true, false) = 8 := by decide
  have w16 : weight (fun _ ↦ false) (false, true, true, true, true) = 8 := by decide
  have w17 : weight (fun _ ↦ false) (true, false, false, false, false) = 16 := by decide
  have w18 : weight (fun _ ↦ false) (true, false, false, false, true) = 8 := by decide
  have w19 : weight (fun _ ↦ false) (true, false, false, true, false) = 8 := by decide
  have w20 : weight (fun _ ↦ false) (true, false, false, true, true) = 8 := by decide
  have w21 : weight (fun _ ↦ false) (true, false, true, false, false) = 8 := by decide
  have w22 : weight (fun _ ↦ false) (true, false, true, false, true) = 8 := by decide
  have w23 : weight (fun _ ↦ false) (true, false, true, true, false) = 8 := by decide
  have w24 : weight (fun _ ↦ false) (true, false, true, true, true) = 8 := by decide
  have w25 : weight (fun _ ↦ false) (true, true, false, false, false) = 8 := by decide
  have w26 : weight (fun _ ↦ false) (true, true, false, false, true) = 8 := by decide
  have w27 : weight (fun _ ↦ false) (true, true, false, true, false) = 8 := by decide
  have w28 : weight (fun _ ↦ false) (true, true, false, true, true) = 8 := by decide
  have w29 : weight (fun _ ↦ false) (true, true, true, false, false) = 8 := by decide
  have w30 : weight (fun _ ↦ false) (true, true, true, false, true) = 8 := by decide
  have w31 : weight (fun _ ↦ false) (true, true, true, true, false) = 8 := by decide
  have w32 : weight (fun _ ↦ false) (true, true, true, true, true) = 8 := by decide
  have w33 : weight plane₁ (false, false, false, false, false) = 4 := by decide
  have w34 : weight plane₁ (false, false, false, false, true) = 12 := by decide
  have w35 : weight plane₁ (false, false, false, true, false) = 12 := by decide
  have w36 : weight plane₁ (false, false, false, true, true) = 12 := by decide
  have w37 : weight plane₁ (false, false, true, false, false) = 8 := by decide
  have w38 : weight plane₁ (false, false, true, false, true) = 8 := by decide
  have w39 : weight plane₁ (false, false, true, true, false) = 8 := by decide
  have w40 : weight plane₁ (false, false, true, true, true) = 8 := by decide
  have w41 : weight plane₁ (false, true, false, false, false) = 8 := by decide
  have w42 : weight plane₁ (false, true, false, false, true) = 8 := by decide
  have w43 : weight plane₁ (false, true, false, true, false) = 8 := by decide
  have w44 : weight plane₁ (false, true, false, true, true) = 8 := by decide
  have w45 : weight plane₁ (false, true, true, false, false) = 8 := by decide
  have w46 : weight plane₁ (false, true, true, false, true) = 8 := by decide
  have w47 : weight plane₁ (false, true, true, true, false) = 8 := by decide
  have w48 : weight plane₁ (false, true, true, true, true) = 8 := by decide
  have w49 : weight plane₁ (true, false, false, false, false) = 12 := by decide
  have w50 : weight plane₁ (true, false, false, false, true) = 4 := by decide
  have w51 : weight plane₁ (true, false, false, true, false) = 4 := by decide
  have w52 : weight plane₁ (true, false, false, true, true) = 4 := by decide
  have w53 : weight plane₁ (true, false, true, false, false) = 8 := by decide
  have w54 : weight plane₁ (true, false, true, false, true) = 8 := by decide
  have w55 : weight plane₁ (true, false, true, true, false) = 8 := by decide
  have w56 : weight plane₁ (true, false, true, true, true) = 8 := by decide
  have w57 : weight plane₁ (true, true, false, false, false) = 8 := by decide
  have w58 : weight plane₁ (true, true, false, false, true) = 8 := by decide
  have w59 : weight plane₁ (true, true, false, true, false) = 8 := by decide
  have w60 : weight plane₁ (true, true, false, true, true) = 8 := by decide
  have w61 : weight plane₁ (true, true, true, false, false) = 8 := by decide
  have w62 : weight plane₁ (true, true, true, false, true) = 8 := by decide
  have w63 : weight plane₁ (true, true, true, true, false) = 8 := by decide
  have w64 : weight plane₁ (true, true, true, true, true) = 8 := by decide
  have w65 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, false, false) = 6 := by decide
  have w66 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, false, true) = 10 := by decide
  have w67 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, true, false) = 10 := by decide
  have w68 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, false, true, true) = 10 := by decide
  have w69 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, false, false) = 10 := by decide
  have w70 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, false, true) = 6 := by decide
  have w71 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, true, false) = 6 := by decide
  have w72 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, false, true, true, true) = 6 := by decide
  have w73 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, false, false) = 10 := by decide
  have w74 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, false, true) = 6 := by decide
  have w75 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, true, false) = 6 := by decide
  have w76 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, false, true, true) = 6 := by decide
  have w77 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, false, false) = 10 := by decide
  have w78 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, false, true) = 6 := by decide
  have w79 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, true, false) = 6 := by decide
  have w80 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (false, true, true, true, true) = 6 := by decide
  have w81 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, false, false) = 10 := by decide
  have w82 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, false, true) = 6 := by decide
  have w83 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, true, false) = 6 := by decide
  have w84 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, false, true, true) = 6 := by decide
  have w85 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, false, false) = 6 := by decide
  have w86 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, false, true) = 10 := by decide
  have w87 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, true, false) = 10 := by decide
  have w88 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, false, true, true, true) = 10 := by decide
  have w89 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, false, false) = 6 := by decide
  have w90 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, false, true) = 10 := by decide
  have w91 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, true, false) = 10 := by decide
  have w92 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, false, true, true) = 10 := by decide
  have w93 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, false, false) = 6 := by decide
  have w94 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, false, true) = 10 := by decide
  have w95 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, true, false) = 10 := by decide
  have w96 : weight (fun p ↦ plane₁ p ^^ plane₂ p) (true, true, true, true, true) = 10 := by decide
  refine ⟨?_, ?_⟩
  · simp only [thetaOfTranslate, Fintype.sum_prod_type, Fintype.sum_bool, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32]
    norm_num
    ring
  · simp only [thetaOfTranslate, Fintype.sum_prod_type, Fintype.sum_bool, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72, w73, w74, w75, w76, w77, w78, w79, w80, w81, w82, w83, w84, w85, w86, w87, w88, w89, w90, w91, w92, w93, w94, w95, w96]
    norm_num
    ring
