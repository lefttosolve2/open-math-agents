import OMAReductions.R_OeisA179524_conjecture3_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

-- Step OeisA179524.conjecture3.R1.H1: hypothesis H1 of reduction OeisA179524.conjecture3.R1
-- Credit: @dogaozden

theorem OMA.A179524conjecture3.a0 : OeisA179524.a 0 = 1 := by decide +kernel

theorem OMA.A179524conjecture3.a1 : OeisA179524.a 1 = 1 := by decide +kernel

theorem OMA.A179524conjecture3.a2 : OeisA179524.a 2 = -15 := by decide +kernel

theorem OMA.A179524conjecture3.a3 : OeisA179524.a 3 = -143 := by decide +kernel

theorem OMA.A179524conjecture3.a4 : OeisA179524.a 4 = 1 := by decide +kernel

theorem OMA.A179524conjecture3.a5 : OeisA179524.a 5 = 12801 := by decide +kernel

theorem OMA.A179524conjecture3.a6 : OeisA179524.a 6 = 100401 := by decide +kernel

theorem OMA.A179524conjecture3.a7 : OeisA179524.a 7 = -555855 := by decide +kernel

theorem OMA.A179524conjecture3.a8 : OeisA179524.a 8 = -16006143 := by decide +kernel

theorem OMA.A179524conjecture3.a9 : OeisA179524.a 9 = -69903359 := by decide +kernel

theorem OMA.A179524conjecture3.a10 : OeisA179524.a 10 = 1371541105 := by decide +kernel

theorem OMA.A179524conjecture3.a11 : OeisA179524.a 11 = 20881151985 := by decide +kernel

theorem OMA.A179524conjecture3.a12 : OeisA179524.a 12 = 5878439425 := by decide +kernel

theorem OMA.A179524conjecture3.a13 : OeisA179524.a 13 = -2725373454335 := by decide +kernel

theorem OMA.A179524conjecture3.a14 : OeisA179524.a 14 = -25310084063055 := by decide +kernel

theorem OMA.A179524conjecture3.a15 : OeisA179524.a 15 = 145439041081137 := by decide +kernel

theorem OMA.A179524conjecture3.a16 : OeisA179524.a 16 = 4851621446905857 := by decide +kernel

theorem OMA.A179524conjecture3.a17 : OeisA179524.a 17 = 23952290336559105 := by decide +kernel

theorem OMA.A179524conjecture3.a18 : OeisA179524.a 18 = -470461357757965071 := by decide +kernel

theorem OMA.A179524conjecture3.a19 : OeisA179524.a 19 = -7793050905481342863 := by decide +kernel

theorem OMA.A179524conjecture3.a20 : OeisA179524.a 20 = -4149447893184517119 := by decide +kernel

theorem OMA.A179524conjecture3.a21 : OeisA179524.a 21 = 1099346371024605478401 := by decide +kernel

theorem OMA.A179524conjecture3.a22 : OeisA179524.a 22 = 10883334862085780255025 := by decide +kernel

theorem OMA.A179524conjecture3.a23 : OeisA179524.a 23 = -60628337082661200080463 := by decide +kernel

theorem OMA.A179524conjecture3.a24 : OeisA179524.a 24 = -2188890365616264613964799 := by decide +kernel

theorem OMA.A179524conjecture3.a25 : OeisA179524.a 25 = -11554001492821762766771199 := by decide +kernel

theorem OMA.A179524conjecture3.a26 : OeisA179524.a 26 = 219819264924196853262162801 := by decide +kernel

theorem OMA.A179524conjecture3.a27 : OeisA179524.a 27 = 3823834505601653574000236785 := by decide +kernel

theorem OMA.A179524conjecture3.a28 : OeisA179524.a 28 = 2938508745542831000250579457 := by decide +kernel

theorem OMA.A179524conjecture3.a29 : OeisA179524.a 29 = -553821332808262302951266175999 := by decide +kernel

theorem OMA.A179524conjecture3.a30 : OeisA179524.a 30 = -5717882137184617709639921374799 := by decide +kernel

theorem OMA.A179524conjecture3.a31 : OeisA179524.a 31 = 30347915419572207904161601354801 := by decide +kernel

theorem OMA.A179524conjecture3.a32 : OeisA179524.a 32 = 1168259664856323741460259653074945 := by decide +kernel

theorem OMA.A179524conjecture3.a33 : OeisA179524.a 33 = 6488414438990142231622202880966657 := by decide +kernel

theorem OMA.A179524conjecture3.a34 : OeisA179524.a 34 = -118445182797605416473976013810271759 := by decide +kernel

theorem OMA.A179524conjecture3.a35 : OeisA179524.a 35 = -2140236666200172225638202094335073935 := by decide +kernel

theorem OMA.A179524conjecture3.a36 : OeisA179524.a 36 = -2135342733210970034848184163084281855 := by decide +kernel

theorem OMA.A179524conjecture3.a37 : OeisA179524.a 37 = 312676410574322064321650972140368628225 := by decide +kernel

theorem OMA.A179524conjecture3.a38 : OeisA179524.a 38 = 3339280974897585775701400936610967681585 := by decide +kernel

theorem OMA.A179524conjecture3.a39 : OeisA179524.a 39 = -16747472885770768101037708610568514191695 := by decide +kernel

theorem OMA.A179524conjecture3.s (n m : ℕ) (hm : m = n + 1) : (∑ k ∈ Finset.range m, (OeisA179524.a k)) =
    (∑ k ∈ Finset.range n, (OeisA179524.a k)) + (OeisA179524.a n) := by
  subst hm; rw [Finset.sum_range_succ]

theorem OMA.A179524conjecture3.v0 : (∑ k ∈ Finset.range 0, (OeisA179524.a k)) = 0 := by simp

theorem OMA.A179524conjecture3.v1 : (∑ k ∈ Finset.range 1, (OeisA179524.a k)) = 1 := by
  rw [OMA.A179524conjecture3.s 0 1 rfl, OMA.A179524conjecture3.v0, OMA.A179524conjecture3.a0]; norm_num

theorem OMA.A179524conjecture3.v2 : (∑ k ∈ Finset.range 2, (OeisA179524.a k)) = 2 := by
  rw [OMA.A179524conjecture3.s 1 2 rfl, OMA.A179524conjecture3.v1, OMA.A179524conjecture3.a1]; norm_num

theorem OMA.A179524conjecture3.v3 : (∑ k ∈ Finset.range 3, (OeisA179524.a k)) = -13 := by
  rw [OMA.A179524conjecture3.s 2 3 rfl, OMA.A179524conjecture3.v2, OMA.A179524conjecture3.a2]; norm_num

theorem OMA.A179524conjecture3.v4 : (∑ k ∈ Finset.range 4, (OeisA179524.a k)) = -156 := by
  rw [OMA.A179524conjecture3.s 3 4 rfl, OMA.A179524conjecture3.v3, OMA.A179524conjecture3.a3]; norm_num

theorem OMA.A179524conjecture3.v5 : (∑ k ∈ Finset.range 5, (OeisA179524.a k)) = -155 := by
  rw [OMA.A179524conjecture3.s 4 5 rfl, OMA.A179524conjecture3.v4, OMA.A179524conjecture3.a4]; norm_num

theorem OMA.A179524conjecture3.v6 : (∑ k ∈ Finset.range 6, (OeisA179524.a k)) = 12646 := by
  rw [OMA.A179524conjecture3.s 5 6 rfl, OMA.A179524conjecture3.v5, OMA.A179524conjecture3.a5]; norm_num

theorem OMA.A179524conjecture3.v7 : (∑ k ∈ Finset.range 7, (OeisA179524.a k)) = 113047 := by
  rw [OMA.A179524conjecture3.s 6 7 rfl, OMA.A179524conjecture3.v6, OMA.A179524conjecture3.a6]; norm_num

theorem OMA.A179524conjecture3.v8 : (∑ k ∈ Finset.range 8, (OeisA179524.a k)) = -442808 := by
  rw [OMA.A179524conjecture3.s 7 8 rfl, OMA.A179524conjecture3.v7, OMA.A179524conjecture3.a7]; norm_num

theorem OMA.A179524conjecture3.v9 : (∑ k ∈ Finset.range 9, (OeisA179524.a k)) = -16448951 := by
  rw [OMA.A179524conjecture3.s 8 9 rfl, OMA.A179524conjecture3.v8, OMA.A179524conjecture3.a8]; norm_num

theorem OMA.A179524conjecture3.v10 : (∑ k ∈ Finset.range 10, (OeisA179524.a k)) = -86352310 := by
  rw [OMA.A179524conjecture3.s 9 10 rfl, OMA.A179524conjecture3.v9, OMA.A179524conjecture3.a9]; norm_num

theorem OMA.A179524conjecture3.v11 : (∑ k ∈ Finset.range 11, (OeisA179524.a k)) = 1285188795 := by
  rw [OMA.A179524conjecture3.s 10 11 rfl, OMA.A179524conjecture3.v10, OMA.A179524conjecture3.a10]; norm_num

theorem OMA.A179524conjecture3.v12 : (∑ k ∈ Finset.range 12, (OeisA179524.a k)) = 22166340780 := by
  rw [OMA.A179524conjecture3.s 11 12 rfl, OMA.A179524conjecture3.v11, OMA.A179524conjecture3.a11]; norm_num

theorem OMA.A179524conjecture3.v13 : (∑ k ∈ Finset.range 13, (OeisA179524.a k)) = 28044780205 := by
  rw [OMA.A179524conjecture3.s 12 13 rfl, OMA.A179524conjecture3.v12, OMA.A179524conjecture3.a12]; norm_num

theorem OMA.A179524conjecture3.v14 : (∑ k ∈ Finset.range 14, (OeisA179524.a k)) = -2697328674130 := by
  rw [OMA.A179524conjecture3.s 13 14 rfl, OMA.A179524conjecture3.v13, OMA.A179524conjecture3.a13]; norm_num

theorem OMA.A179524conjecture3.v15 : (∑ k ∈ Finset.range 15, (OeisA179524.a k)) = -28007412737185 := by
  rw [OMA.A179524conjecture3.s 14 15 rfl, OMA.A179524conjecture3.v14, OMA.A179524conjecture3.a14]; norm_num

theorem OMA.A179524conjecture3.v16 : (∑ k ∈ Finset.range 16, (OeisA179524.a k)) = 117431628343952 := by
  rw [OMA.A179524conjecture3.s 15 16 rfl, OMA.A179524conjecture3.v15, OMA.A179524conjecture3.a15]; norm_num

theorem OMA.A179524conjecture3.v17 : (∑ k ∈ Finset.range 17, (OeisA179524.a k)) = 4969053075249809 := by
  rw [OMA.A179524conjecture3.s 16 17 rfl, OMA.A179524conjecture3.v16, OMA.A179524conjecture3.a16]; norm_num

theorem OMA.A179524conjecture3.v18 : (∑ k ∈ Finset.range 18, (OeisA179524.a k)) = 28921343411808914 := by
  rw [OMA.A179524conjecture3.s 17 18 rfl, OMA.A179524conjecture3.v17, OMA.A179524conjecture3.a17]; norm_num

theorem OMA.A179524conjecture3.v19 : (∑ k ∈ Finset.range 19, (OeisA179524.a k)) = -441540014346156157 := by
  rw [OMA.A179524conjecture3.s 18 19 rfl, OMA.A179524conjecture3.v18, OMA.A179524conjecture3.a18]; norm_num

theorem OMA.A179524conjecture3.v20 : (∑ k ∈ Finset.range 20, (OeisA179524.a k)) = -8234590919827499020 := by
  rw [OMA.A179524conjecture3.s 19 20 rfl, OMA.A179524conjecture3.v19, OMA.A179524conjecture3.a19]; norm_num

theorem OMA.A179524conjecture3.v21 : (∑ k ∈ Finset.range 21, (OeisA179524.a k)) = -12384038813012016139 := by
  rw [OMA.A179524conjecture3.s 20 21 rfl, OMA.A179524conjecture3.v20, OMA.A179524conjecture3.a20]; norm_num

theorem OMA.A179524conjecture3.v22 : (∑ k ∈ Finset.range 22, (OeisA179524.a k)) = 1086962332211593462262 := by
  rw [OMA.A179524conjecture3.s 21 22 rfl, OMA.A179524conjecture3.v21, OMA.A179524conjecture3.a21]; norm_num

theorem OMA.A179524conjecture3.v23 : (∑ k ∈ Finset.range 23, (OeisA179524.a k)) = 11970297194297373717287 := by
  rw [OMA.A179524conjecture3.s 22 23 rfl, OMA.A179524conjecture3.v22, OMA.A179524conjecture3.a22]; norm_num

theorem OMA.A179524conjecture3.v24 : (∑ k ∈ Finset.range 24, (OeisA179524.a k)) = -48658039888363826363176 := by
  rw [OMA.A179524conjecture3.s 23 24 rfl, OMA.A179524conjecture3.v23, OMA.A179524conjecture3.a23]; norm_num

theorem OMA.A179524conjecture3.v25 : (∑ k ∈ Finset.range 25, (OeisA179524.a k)) = -2237548405504628440327975 := by
  rw [OMA.A179524conjecture3.s 24 25 rfl, OMA.A179524conjecture3.v24, OMA.A179524conjecture3.a24]; norm_num

theorem OMA.A179524conjecture3.v26 : (∑ k ∈ Finset.range 26, (OeisA179524.a k)) = -13791549898326391207099174 := by
  rw [OMA.A179524conjecture3.s 25 26 rfl, OMA.A179524conjecture3.v25, OMA.A179524conjecture3.a25]; norm_num

theorem OMA.A179524conjecture3.v27 : (∑ k ∈ Finset.range 27, (OeisA179524.a k)) = 206027715025870462055063627 := by
  rw [OMA.A179524conjecture3.s 26 27 rfl, OMA.A179524conjecture3.v26, OMA.A179524conjecture3.a26]; norm_num

theorem OMA.A179524conjecture3.v28 : (∑ k ∈ Finset.range 28, (OeisA179524.a k)) = 4029862220627524036055300412 := by
  rw [OMA.A179524conjecture3.s 27 28 rfl, OMA.A179524conjecture3.v27, OMA.A179524conjecture3.a27]; norm_num

theorem OMA.A179524conjecture3.v29 : (∑ k ∈ Finset.range 29, (OeisA179524.a k)) = 6968370966170355036305879869 := by
  rw [OMA.A179524conjecture3.s 28 29 rfl, OMA.A179524conjecture3.v28, OMA.A179524conjecture3.a28]; norm_num

theorem OMA.A179524conjecture3.v30 : (∑ k ∈ Finset.range 30, (OeisA179524.a k)) = -546852961842091947914960296130 := by
  rw [OMA.A179524conjecture3.s 29 30 rfl, OMA.A179524conjecture3.v29, OMA.A179524conjecture3.a29]; norm_num

theorem OMA.A179524conjecture3.v31 : (∑ k ∈ Finset.range 31, (OeisA179524.a k)) = -6264735099026709657554881670929 := by
  rw [OMA.A179524conjecture3.s 30 31 rfl, OMA.A179524conjecture3.v30, OMA.A179524conjecture3.a30]; norm_num

theorem OMA.A179524conjecture3.v32 : (∑ k ∈ Finset.range 32, (OeisA179524.a k)) = 24083180320545498246606719683872 := by
  rw [OMA.A179524conjecture3.s 31 32 rfl, OMA.A179524conjecture3.v31, OMA.A179524conjecture3.a31]; norm_num

theorem OMA.A179524conjecture3.v33 : (∑ k ∈ Finset.range 33, (OeisA179524.a k)) = 1192342845176869239706866372758817 := by
  rw [OMA.A179524conjecture3.s 32 33 rfl, OMA.A179524conjecture3.v32, OMA.A179524conjecture3.a32]; norm_num

theorem OMA.A179524conjecture3.v34 : (∑ k ∈ Finset.range 34, (OeisA179524.a k)) = 7680757284167011471329069253725474 := by
  rw [OMA.A179524conjecture3.s 33 34 rfl, OMA.A179524conjecture3.v33, OMA.A179524conjecture3.a33]; norm_num

theorem OMA.A179524conjecture3.v35 : (∑ k ∈ Finset.range 35, (OeisA179524.a k)) = -110764425513438405002646944556546285 := by
  rw [OMA.A179524conjecture3.s 34 35 rfl, OMA.A179524conjecture3.v34, OMA.A179524conjecture3.a34]; norm_num

theorem OMA.A179524conjecture3.v36 : (∑ k ∈ Finset.range 36, (OeisA179524.a k)) = -2251001091713610630640849038891620220 := by
  rw [OMA.A179524conjecture3.s 35 36 rfl, OMA.A179524conjecture3.v35, OMA.A179524conjecture3.a35]; norm_num

theorem OMA.A179524conjecture3.v37 : (∑ k ∈ Finset.range 37, (OeisA179524.a k)) = -4386343824924580665489033201975902075 := by
  rw [OMA.A179524conjecture3.s 36 37 rfl, OMA.A179524conjecture3.v36, OMA.A179524conjecture3.a36]; norm_num

theorem OMA.A179524conjecture3.v38 : (∑ k ∈ Finset.range 38, (OeisA179524.a k)) = 308290066749397483656161938938392726150 := by
  rw [OMA.A179524conjecture3.s 37 38 rfl, OMA.A179524conjecture3.v37, OMA.A179524conjecture3.a37]; norm_num

theorem OMA.A179524conjecture3.v39 : (∑ k ∈ Finset.range 39, (OeisA179524.a k)) = 3647571041646983259357562875549360407735 := by
  rw [OMA.A179524conjecture3.s 38 39 rfl, OMA.A179524conjecture3.v38, OMA.A179524conjecture3.a38]; norm_num

theorem OMA.A179524conjecture3.v40 : (∑ k ∈ Finset.range 40, (OeisA179524.a k)) = -13099901844123784841680145735019153783960 := by
  rw [OMA.A179524conjecture3.s 39 40 rfl, OMA.A179524conjecture3.v39, OMA.A179524conjecture3.a39]; norm_num

theorem OMA.solution : OMA.R_OeisA179524_conjecture3_R1.H1 := by
  intro p hN hp hm
  try dsimp only at *
  interval_cases p
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture3.v11]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture3.v13]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture3.v17]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture3.v19]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture3.v31]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture3.v37]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
