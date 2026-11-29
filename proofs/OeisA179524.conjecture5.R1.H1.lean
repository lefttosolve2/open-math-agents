import OMAReductions.R_OeisA179524_conjecture5_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

-- Step OeisA179524.conjecture5.R1.H1: hypothesis H1 of reduction OeisA179524.conjecture5.R1
-- Credit: @dogaozden

theorem OMA.A179524conjecture5.a0 : OeisA179524.a 0 = 1 := by decide +kernel

theorem OMA.A179524conjecture5.a1 : OeisA179524.a 1 = 1 := by decide +kernel

theorem OMA.A179524conjecture5.a2 : OeisA179524.a 2 = -15 := by decide +kernel

theorem OMA.A179524conjecture5.a3 : OeisA179524.a 3 = -143 := by decide +kernel

theorem OMA.A179524conjecture5.a4 : OeisA179524.a 4 = 1 := by decide +kernel

theorem OMA.A179524conjecture5.a5 : OeisA179524.a 5 = 12801 := by decide +kernel

theorem OMA.A179524conjecture5.a6 : OeisA179524.a 6 = 100401 := by decide +kernel

theorem OMA.A179524conjecture5.a7 : OeisA179524.a 7 = -555855 := by decide +kernel

theorem OMA.A179524conjecture5.a8 : OeisA179524.a 8 = -16006143 := by decide +kernel

theorem OMA.A179524conjecture5.a9 : OeisA179524.a 9 = -69903359 := by decide +kernel

theorem OMA.A179524conjecture5.a10 : OeisA179524.a 10 = 1371541105 := by decide +kernel

theorem OMA.A179524conjecture5.a11 : OeisA179524.a 11 = 20881151985 := by decide +kernel

theorem OMA.A179524conjecture5.a12 : OeisA179524.a 12 = 5878439425 := by decide +kernel

theorem OMA.A179524conjecture5.a13 : OeisA179524.a 13 = -2725373454335 := by decide +kernel

theorem OMA.A179524conjecture5.a14 : OeisA179524.a 14 = -25310084063055 := by decide +kernel

theorem OMA.A179524conjecture5.a15 : OeisA179524.a 15 = 145439041081137 := by decide +kernel

theorem OMA.A179524conjecture5.a16 : OeisA179524.a 16 = 4851621446905857 := by decide +kernel

theorem OMA.A179524conjecture5.a17 : OeisA179524.a 17 = 23952290336559105 := by decide +kernel

theorem OMA.A179524conjecture5.a18 : OeisA179524.a 18 = -470461357757965071 := by decide +kernel

theorem OMA.A179524conjecture5.a19 : OeisA179524.a 19 = -7793050905481342863 := by decide +kernel

theorem OMA.A179524conjecture5.a20 : OeisA179524.a 20 = -4149447893184517119 := by decide +kernel

theorem OMA.A179524conjecture5.a21 : OeisA179524.a 21 = 1099346371024605478401 := by decide +kernel

theorem OMA.A179524conjecture5.a22 : OeisA179524.a 22 = 10883334862085780255025 := by decide +kernel

theorem OMA.A179524conjecture5.a23 : OeisA179524.a 23 = -60628337082661200080463 := by decide +kernel

theorem OMA.A179524conjecture5.a24 : OeisA179524.a 24 = -2188890365616264613964799 := by decide +kernel

theorem OMA.A179524conjecture5.a25 : OeisA179524.a 25 = -11554001492821762766771199 := by decide +kernel

theorem OMA.A179524conjecture5.a26 : OeisA179524.a 26 = 219819264924196853262162801 := by decide +kernel

theorem OMA.A179524conjecture5.a27 : OeisA179524.a 27 = 3823834505601653574000236785 := by decide +kernel

theorem OMA.A179524conjecture5.a28 : OeisA179524.a 28 = 2938508745542831000250579457 := by decide +kernel

theorem OMA.A179524conjecture5.a29 : OeisA179524.a 29 = -553821332808262302951266175999 := by decide +kernel

theorem OMA.A179524conjecture5.a30 : OeisA179524.a 30 = -5717882137184617709639921374799 := by decide +kernel

theorem OMA.A179524conjecture5.a31 : OeisA179524.a 31 = 30347915419572207904161601354801 := by decide +kernel

theorem OMA.A179524conjecture5.a32 : OeisA179524.a 32 = 1168259664856323741460259653074945 := by decide +kernel

theorem OMA.A179524conjecture5.a33 : OeisA179524.a 33 = 6488414438990142231622202880966657 := by decide +kernel

theorem OMA.A179524conjecture5.a34 : OeisA179524.a 34 = -118445182797605416473976013810271759 := by decide +kernel

theorem OMA.A179524conjecture5.a35 : OeisA179524.a 35 = -2140236666200172225638202094335073935 := by decide +kernel

theorem OMA.A179524conjecture5.a36 : OeisA179524.a 36 = -2135342733210970034848184163084281855 := by decide +kernel

theorem OMA.A179524conjecture5.a37 : OeisA179524.a 37 = 312676410574322064321650972140368628225 := by decide +kernel

theorem OMA.A179524conjecture5.a38 : OeisA179524.a 38 = 3339280974897585775701400936610967681585 := by decide +kernel

theorem OMA.A179524conjecture5.a39 : OeisA179524.a 39 = -16747472885770768101037708610568514191695 := by decide +kernel

theorem OMA.A179524conjecture5.s (n m : ℕ) (hm : m = n + 1) : (∑ k ∈ Finset.range m, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) =
    (∑ k ∈ Finset.range n, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) + ((20 * (n : ℤ) + 17) * OeisA179524.a n) := by
  subst hm; rw [Finset.sum_range_succ]

theorem OMA.A179524conjecture5.v0 : (∑ k ∈ Finset.range 0, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 0 := by simp

theorem OMA.A179524conjecture5.v1 : (∑ k ∈ Finset.range 1, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 17 := by
  rw [OMA.A179524conjecture5.s 0 1 rfl, OMA.A179524conjecture5.v0, OMA.A179524conjecture5.a0]; norm_num

theorem OMA.A179524conjecture5.v2 : (∑ k ∈ Finset.range 2, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 54 := by
  rw [OMA.A179524conjecture5.s 1 2 rfl, OMA.A179524conjecture5.v1, OMA.A179524conjecture5.a1]; norm_num

theorem OMA.A179524conjecture5.v3 : (∑ k ∈ Finset.range 3, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -801 := by
  rw [OMA.A179524conjecture5.s 2 3 rfl, OMA.A179524conjecture5.v2, OMA.A179524conjecture5.a2]; norm_num

theorem OMA.A179524conjecture5.v4 : (∑ k ∈ Finset.range 4, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -11812 := by
  rw [OMA.A179524conjecture5.s 3 4 rfl, OMA.A179524conjecture5.v3, OMA.A179524conjecture5.a3]; norm_num

theorem OMA.A179524conjecture5.v5 : (∑ k ∈ Finset.range 5, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -11715 := by
  rw [OMA.A179524conjecture5.s 4 5 rfl, OMA.A179524conjecture5.v4, OMA.A179524conjecture5.a4]; norm_num

theorem OMA.A179524conjecture5.v6 : (∑ k ∈ Finset.range 6, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 1486002 := by
  rw [OMA.A179524conjecture5.s 5 6 rfl, OMA.A179524conjecture5.v5, OMA.A179524conjecture5.a5]; norm_num

theorem OMA.A179524conjecture5.v7 : (∑ k ∈ Finset.range 7, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 15240939 := by
  rw [OMA.A179524conjecture5.s 6 7 rfl, OMA.A179524conjecture5.v6, OMA.A179524conjecture5.a6]; norm_num

theorem OMA.A179524conjecture5.v8 : (∑ k ∈ Finset.range 8, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -72028296 := by
  rw [OMA.A179524conjecture5.s 7 8 rfl, OMA.A179524conjecture5.v7, OMA.A179524conjecture5.a7]; norm_num

theorem OMA.A179524conjecture5.v9 : (∑ k ∈ Finset.range 9, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -2905115607 := by
  rw [OMA.A179524conjecture5.s 8 9 rfl, OMA.A179524conjecture5.v8, OMA.A179524conjecture5.a8]; norm_num

theorem OMA.A179524conjecture5.v10 : (∑ k ∈ Finset.range 10, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -16676077330 := by
  rw [OMA.A179524conjecture5.s 9 10 rfl, OMA.A179524conjecture5.v9, OMA.A179524conjecture5.a9]; norm_num

theorem OMA.A179524conjecture5.v11 : (∑ k ∈ Finset.range 11, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 280948342455 := by
  rw [OMA.A179524conjecture5.s 10 11 rfl, OMA.A179524conjecture5.v10, OMA.A179524conjecture5.a10]; norm_num

theorem OMA.A179524conjecture5.v12 : (∑ k ∈ Finset.range 12, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 5229781362900 := by
  rw [OMA.A179524conjecture5.s 11 12 rfl, OMA.A179524conjecture5.v11, OMA.A179524conjecture5.a11]; norm_num

theorem OMA.A179524conjecture5.v13 : (∑ k ∈ Finset.range 13, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 6740540295125 := by
  rw [OMA.A179524conjecture5.s 12 13 rfl, OMA.A179524conjecture5.v12, OMA.A179524conjecture5.a12]; norm_num

theorem OMA.A179524conjecture5.v14 : (∑ k ∈ Finset.range 14, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -748187906555670 := by
  rw [OMA.A179524conjecture5.s 13 14 rfl, OMA.A179524conjecture5.v13, OMA.A179524conjecture5.a13]; norm_num

theorem OMA.A179524conjecture5.v15 : (∑ k ∈ Finset.range 15, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -8265282873283005 := by
  rw [OMA.A179524conjecture5.s 14 15 rfl, OMA.A179524conjecture5.v14, OMA.A179524conjecture5.a14]; norm_num

theorem OMA.A179524conjecture5.v16 : (∑ k ∈ Finset.range 16, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 37838893149437424 := by
  rw [OMA.A179524conjecture5.s 15 16 rfl, OMA.A179524conjecture5.v15, OMA.A179524conjecture5.a15]; norm_num

theorem OMA.A179524conjecture5.v17 : (∑ k ∈ Finset.range 17, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 1672835320756711233 := by
  rw [OMA.A179524conjecture5.s 16 17 rfl, OMA.A179524conjecture5.v16, OMA.A179524conjecture5.a16]; norm_num

theorem OMA.A179524conjecture5.v18 : (∑ k ∈ Finset.range 18, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 10223802970908311718 := by
  rw [OMA.A179524conjecture5.s 17 18 rfl, OMA.A179524conjecture5.v17, OMA.A179524conjecture5.a17]; norm_num

theorem OMA.A179524conjecture5.v19 : (∑ k ∈ Finset.range 19, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -167140128903844520049 := by
  rw [OMA.A179524conjecture5.s 18 19 rfl, OMA.A179524conjecture5.v18, OMA.A179524conjecture5.a18]; norm_num

theorem OMA.A179524conjecture5.v20 : (∑ k ∈ Finset.range 20, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -3260981338379937636660 := by
  rw [OMA.A179524conjecture5.s 19 20 rfl, OMA.A179524conjecture5.v19, OMA.A179524conjecture5.a19]; norm_num

theorem OMA.A179524conjecture5.v21 : (∑ k ∈ Finset.range 21, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -4991301109837881275283 := by
  rw [OMA.A179524conjecture5.s 20 21 rfl, OMA.A179524conjecture5.v20, OMA.A179524conjecture5.a20]; norm_num

theorem OMA.A179524conjecture5.v22 : (∑ k ∈ Finset.range 22, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 475423063027914712785954 := by
  rw [OMA.A179524conjecture5.s 21 22 rfl, OMA.A179524conjecture5.v21, OMA.A179524conjecture5.a21]; norm_num

theorem OMA.A179524conjecture5.v23 : (∑ k ∈ Finset.range 23, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 5449107095001116289332379 := by
  rw [OMA.A179524conjecture5.s 22 23 rfl, OMA.A179524conjecture5.v22, OMA.A179524conjecture5.a22]; norm_num

theorem OMA.A179524conjecture5.v24 : (∑ k ∈ Finset.range 24, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -23470609693428276149048472 := by
  rw [OMA.A179524conjecture5.s 23 24 rfl, OMA.A179524conjecture5.v23, OMA.A179524conjecture5.a23]; norm_num

theorem OMA.A179524conjecture5.v25 : (∑ k ∈ Finset.range 25, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -1111349121404711789289553575 := by
  rw [OMA.A179524conjecture5.s 24 25 rfl, OMA.A179524conjecture5.v24, OMA.A179524conjecture5.a24]; norm_num

theorem OMA.A179524conjecture5.v26 : (∑ k ∈ Finset.range 26, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -7084767893193563139710263458 := by
  rw [OMA.A179524conjecture5.s 25 26 rfl, OMA.A179524conjecture5.v25, OMA.A179524conjecture5.a25]; norm_num

theorem OMA.A179524conjecture5.v27 : (∑ k ∈ Finset.range 27, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 110958177371100147062071160679 := by
  rw [OMA.A179524conjecture5.s 26 27 rfl, OMA.A179524conjecture5.v26, OMA.A179524conjecture5.a26]; norm_num

theorem OMA.A179524conjecture5.v28 : (∑ k ∈ Finset.range 28, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 2240833996991221187780203049924 := by
  rw [OMA.A179524conjecture5.s 27 28 rfl, OMA.A179524conjecture5.v27, OMA.A179524conjecture5.a27]; norm_num

theorem OMA.A179524conjecture5.v29 : (∑ k ∈ Finset.range 29, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 3936353543169434674924787396613 := by
  rw [OMA.A179524conjecture5.s 28 29 rfl, OMA.A179524conjecture5.v28, OMA.A179524conjecture5.a28]; norm_num

theorem OMA.A179524conjecture5.v30 : (∑ k ∈ Finset.range 30, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -326694982143363160186981119674790 := by
  rw [OMA.A179524conjecture5.s 29 30 rfl, OMA.A179524conjecture5.v29, OMA.A179524conjecture5.a29]; norm_num

theorem OMA.A179524conjecture5.v31 : (∑ k ∈ Finset.range 31, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -3854628260786272287034812607925773 := by
  rw [OMA.A179524conjecture5.s 30 31 rfl, OMA.A179524conjecture5.v30, OMA.A179524conjecture5.a30]; norm_num

theorem OMA.A179524conjecture5.v32 : (∑ k ∈ Finset.range 32, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 15476993861481224147916127455082464 := by
  rw [OMA.A179524conjecture5.s 31 32 rfl, OMA.A179524conjecture5.v31, OMA.A179524conjecture5.a31]; norm_num

theorem OMA.A179524conjecture5.v33 : (∑ k ∈ Finset.range 33, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 783023593672085922287306719525321329 := by
  rw [OMA.A179524conjecture5.s 32 33 rfl, OMA.A179524conjecture5.v32, OMA.A179524conjecture5.a32]; norm_num

theorem OMA.A179524conjecture5.v34 : (∑ k ∈ Finset.range 34, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 5175680168868412213095538069939748118 := by
  rw [OMA.A179524conjecture5.s 33 34 rfl, OMA.A179524conjecture5.v33, OMA.A179524conjecture5.a33]; norm_num

theorem OMA.A179524conjecture5.v35 : (∑ k ∈ Finset.range 35, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -77380612241062563069265743555819667905 := by
  rw [OMA.A179524conjecture5.s 34 35 rfl, OMA.A179524conjecture5.v34, OMA.A179524conjecture5.a34]; norm_num

theorem OMA.A179524conjecture5.v36 : (∑ k ∈ Finset.range 36, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -1611930301906586048851856645194067679300 := by
  rw [OMA.A179524conjecture5.s 35 36 rfl, OMA.A179524conjecture5.v35, OMA.A179524conjecture5.a35]; norm_num

theorem OMA.A179524conjecture5.v37 : (∑ k ∈ Finset.range 37, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -3185677896283070964534968373387183406435 := by
  rw [OMA.A179524conjecture5.s 36 37 rfl, OMA.A179524conjecture5.v36, OMA.A179524conjecture5.a36]; norm_num

theorem OMA.A179524conjecture5.v38 : (∑ k ∈ Finset.range 38, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 233510364908478731726954817536871868159890 := by
  rw [OMA.A179524conjecture5.s 37 38 rfl, OMA.A179524conjecture5.v37, OMA.A179524conjecture5.a37]; norm_num

theorem OMA.A179524conjecture5.v39 : (∑ k ∈ Finset.range 39, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = 2828131682403902879446943345283593756751435 := by
  rw [OMA.A179524conjecture5.s 38 39 rfl, OMA.A179524conjecture5.v38, OMA.A179524conjecture5.a38]; norm_num

theorem OMA.A179524conjecture5.v40 : (∑ k ∈ Finset.range 40, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) = -10519604207555399297080110417339512054029480 := by
  rw [OMA.A179524conjecture5.s 39 40 rfl, OMA.A179524conjecture5.v39, OMA.A179524conjecture5.a39]; norm_num

theorem OMA.solution : OMA.R_OeisA179524_conjecture5_R1.H1 := by
  intro p hN hp hm
  have hp : p.Prime := Fact.out
  try dsimp only at *
  interval_cases p
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · rw [OMA.A179524conjecture5.v3]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v5]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v7]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v11]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v13]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v17]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v19]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v23]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v29]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v31]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179524conjecture5.v37]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
