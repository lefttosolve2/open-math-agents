import OMAReductions.R_OeisA179537_conjecture2_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

-- Step OeisA179537.conjecture2.R1.H1: hypothesis H1 of reduction OeisA179537.conjecture2.R1
-- Credit: @dogaozden

theorem OMA.A179537conjecture2.a0 : OeisA179537.a 0 = 1 := by decide +kernel

theorem OMA.A179537conjecture2.a1 : OeisA179537.a 1 = 1 := by decide +kernel

theorem OMA.A179537conjecture2.a2 : OeisA179537.a 2 = -63 := by decide +kernel

theorem OMA.A179537conjecture2.a3 : OeisA179537.a 3 = -575 := by decide +kernel

theorem OMA.A179537conjecture2.a4 : OeisA179537.a 4 = 6913 := by decide +kernel

theorem OMA.A179537conjecture2.a5 : OeisA179537.a 5 = 224001 := by decide +kernel

theorem OMA.A179537conjecture2.a6 : OeisA179537.a 6 = 420801 := by decide +kernel

theorem OMA.A179537conjecture2.a7 : OeisA179537.a 7 = -69020223 := by decide +kernel

theorem OMA.A179537conjecture2.a8 : OeisA179537.a 8 = -918270975 := by decide +kernel

theorem OMA.A179537conjecture2.a9 : OeisA179537.a 9 = 14596918273 := by decide +kernel

theorem OMA.A179537conjecture2.a10 : OeisA179537.a 10 = 511845045697 := by decide +kernel

theorem OMA.A179537conjecture2.a11 : OeisA179537.a 11 = 336721812417 := by decide +kernel

theorem OMA.A179537conjecture2.a12 : OeisA179537.a 12 = -198449271643391 := by decide +kernel

theorem OMA.A179537conjecture2.a13 : OeisA179537.a 13 = -2498857696947455 := by decide +kernel

theorem OMA.A179537conjecture2.a14 : OeisA179537.a 14 = 51614254703660481 := by decide +kernel

theorem OMA.A179537conjecture2.a15 : OeisA179537.a 15 = 1666776235855331265 := by decide +kernel

theorem OMA.A179537conjecture2.a16 : OeisA179537.a 16 = -1588877076116525055 := by decide +kernel

theorem OMA.A179537conjecture2.a17 : OeisA179537.a 17 = -732931773931143417855 := by decide +kernel

theorem OMA.A179537conjecture2.a18 : OeisA179537.a 18 = -8305524208253821688895 := by decide +kernel

theorem OMA.A179537conjecture2.a19 : OeisA179537.a 19 = 217631749453997263139265 := by decide +kernel

theorem OMA.A179537conjecture2.a20 : OeisA179537.a 20 = 6347701398409184311476993 := by decide +kernel

theorem OMA.A179537conjecture2.a21 : OeisA179537.a 21 = -17741467018614617197243647 := by decide +kernel

theorem OMA.A179537conjecture2.a22 : OeisA179537.a 22 = -3055283986840168554684635199 := by decide +kernel

theorem OMA.A179537conjecture2.a23 : OeisA179537.a 23 = -30174661779231400507393777215 := by decide +kernel

theorem OMA.A179537conjecture2.a24 : OeisA179537.a 24 = 1002803114770196076922648275969 := by decide +kernel

theorem OMA.A179537conjecture2.a25 : OeisA179537.a 25 = 26289221086227976985798480768001 := by decide +kernel

theorem OMA.A179537conjecture2.a26 : OeisA179537.a 26 = -127040014159515730236354990183999 := by decide +kernel

theorem OMA.A179537conjecture2.a27 : OeisA179537.a 27 = -13652528682178540069840937764044863 := by decide +kernel

theorem OMA.A179537conjecture2.a28 : OeisA179537.a 28 = -113915517910827925461402938640696575 := by decide +kernel

theorem OMA.A179537conjecture2.a29 : OeisA179537.a 29 = 4867403157567376769260898182516435713 := by decide +kernel

theorem OMA.A179537conjecture2.a30 : OeisA179537.a 30 = 114501003057876071851651367310435940801 := by decide +kernel

theorem OMA.A179537conjecture2.a31 : OeisA179537.a 31 = -811483443869613385717313184245067662399 := by decide +kernel

theorem OMA.A179537conjecture2.a32 : OeisA179537.a 32 = -63753950297152618870601736685218890727423 := by decide +kernel

theorem OMA.A179537conjecture2.a33 : OeisA179537.a 33 = -431594644840840267878337651261224940158975 := by decide +kernel

theorem OMA.A179537conjecture2.a34 : OeisA179537.a 34 = 24424376653511911714903384718144643070273473 := by decide +kernel

theorem OMA.A179537conjecture2.a35 : OeisA179537.a 35 = 514765913211332337283303380153288089970623937 := by decide +kernel

theorem OMA.A179537conjecture2.a36 : OeisA179537.a 36 = -4946071229937404127537873407390658229738124543 := by decide +kernel

theorem OMA.A179537conjecture2.a37 : OeisA179537.a 37 = -306659970484651881769191978320934308444765152511 := by decide +kernel

theorem OMA.A179537conjecture2.a38 : OeisA179537.a 38 = -1582192565945675882938754239284437988624379886655 := by decide +kernel

theorem OMA.A179537conjecture2.a39 : OeisA179537.a 39 = 125345859989417718714252440421921574487860377931201 := by decide +kernel

theorem OMA.A179537conjecture2.s (n m : ℕ) (hm : m = n + 1) : (∑ k ∈ Finset.range m, ((-1 : ℤ) ^ k * OeisA179537.a k)) =
    (∑ k ∈ Finset.range n, ((-1 : ℤ) ^ k * OeisA179537.a k)) + ((-1 : ℤ) ^ n * OeisA179537.a n) := by
  subst hm; rw [Finset.sum_range_succ]

theorem OMA.A179537conjecture2.v0 : (∑ k ∈ Finset.range 0, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 0 := by simp

theorem OMA.A179537conjecture2.v1 : (∑ k ∈ Finset.range 1, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 1 := by
  rw [OMA.A179537conjecture2.s 0 1 rfl, OMA.A179537conjecture2.v0, OMA.A179537conjecture2.a0]; norm_num

theorem OMA.A179537conjecture2.v2 : (∑ k ∈ Finset.range 2, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 0 := by
  rw [OMA.A179537conjecture2.s 1 2 rfl, OMA.A179537conjecture2.v1, OMA.A179537conjecture2.a1]; norm_num

theorem OMA.A179537conjecture2.v3 : (∑ k ∈ Finset.range 3, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -63 := by
  rw [OMA.A179537conjecture2.s 2 3 rfl, OMA.A179537conjecture2.v2, OMA.A179537conjecture2.a2]; norm_num

theorem OMA.A179537conjecture2.v4 : (∑ k ∈ Finset.range 4, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 512 := by
  rw [OMA.A179537conjecture2.s 3 4 rfl, OMA.A179537conjecture2.v3, OMA.A179537conjecture2.a3]; norm_num

theorem OMA.A179537conjecture2.v5 : (∑ k ∈ Finset.range 5, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 7425 := by
  rw [OMA.A179537conjecture2.s 4 5 rfl, OMA.A179537conjecture2.v4, OMA.A179537conjecture2.a4]; norm_num

theorem OMA.A179537conjecture2.v6 : (∑ k ∈ Finset.range 6, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -216576 := by
  rw [OMA.A179537conjecture2.s 5 6 rfl, OMA.A179537conjecture2.v5, OMA.A179537conjecture2.a5]; norm_num

theorem OMA.A179537conjecture2.v7 : (∑ k ∈ Finset.range 7, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 204225 := by
  rw [OMA.A179537conjecture2.s 6 7 rfl, OMA.A179537conjecture2.v6, OMA.A179537conjecture2.a6]; norm_num

theorem OMA.A179537conjecture2.v8 : (∑ k ∈ Finset.range 8, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 69224448 := by
  rw [OMA.A179537conjecture2.s 7 8 rfl, OMA.A179537conjecture2.v7, OMA.A179537conjecture2.a7]; norm_num

theorem OMA.A179537conjecture2.v9 : (∑ k ∈ Finset.range 9, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -849046527 := by
  rw [OMA.A179537conjecture2.s 8 9 rfl, OMA.A179537conjecture2.v8, OMA.A179537conjecture2.a8]; norm_num

theorem OMA.A179537conjecture2.v10 : (∑ k ∈ Finset.range 10, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -15445964800 := by
  rw [OMA.A179537conjecture2.s 9 10 rfl, OMA.A179537conjecture2.v9, OMA.A179537conjecture2.a9]; norm_num

theorem OMA.A179537conjecture2.v11 : (∑ k ∈ Finset.range 11, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 496399080897 := by
  rw [OMA.A179537conjecture2.s 10 11 rfl, OMA.A179537conjecture2.v10, OMA.A179537conjecture2.a10]; norm_num

theorem OMA.A179537conjecture2.v12 : (∑ k ∈ Finset.range 12, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 159677268480 := by
  rw [OMA.A179537conjecture2.s 11 12 rfl, OMA.A179537conjecture2.v11, OMA.A179537conjecture2.a11]; norm_num

theorem OMA.A179537conjecture2.v13 : (∑ k ∈ Finset.range 13, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -198289594374911 := by
  rw [OMA.A179537conjecture2.s 12 13 rfl, OMA.A179537conjecture2.v12, OMA.A179537conjecture2.a12]; norm_num

theorem OMA.A179537conjecture2.v14 : (∑ k ∈ Finset.range 14, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 2300568102572544 := by
  rw [OMA.A179537conjecture2.s 13 14 rfl, OMA.A179537conjecture2.v13, OMA.A179537conjecture2.a13]; norm_num

theorem OMA.A179537conjecture2.v15 : (∑ k ∈ Finset.range 15, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 53914822806233025 := by
  rw [OMA.A179537conjecture2.s 14 15 rfl, OMA.A179537conjecture2.v14, OMA.A179537conjecture2.a14]; norm_num

theorem OMA.A179537conjecture2.v16 : (∑ k ∈ Finset.range 16, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -1612861413049098240 := by
  rw [OMA.A179537conjecture2.s 15 16 rfl, OMA.A179537conjecture2.v15, OMA.A179537conjecture2.a15]; norm_num

theorem OMA.A179537conjecture2.v17 : (∑ k ∈ Finset.range 17, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -3201738489165623295 := by
  rw [OMA.A179537conjecture2.s 16 17 rfl, OMA.A179537conjecture2.v16, OMA.A179537conjecture2.a16]; norm_num

theorem OMA.A179537conjecture2.v18 : (∑ k ∈ Finset.range 18, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 729730035441977794560 := by
  rw [OMA.A179537conjecture2.s 17 18 rfl, OMA.A179537conjecture2.v17, OMA.A179537conjecture2.a17]; norm_num

theorem OMA.A179537conjecture2.v19 : (∑ k ∈ Finset.range 19, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -7575794172811843894335 := by
  rw [OMA.A179537conjecture2.s 18 19 rfl, OMA.A179537conjecture2.v18, OMA.A179537conjecture2.a18]; norm_num

theorem OMA.A179537conjecture2.v20 : (∑ k ∈ Finset.range 20, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -225207543626809107033600 := by
  rw [OMA.A179537conjecture2.s 19 20 rfl, OMA.A179537conjecture2.v19, OMA.A179537conjecture2.a19]; norm_num

theorem OMA.A179537conjecture2.v21 : (∑ k ∈ Finset.range 21, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 6122493854782375204443393 := by
  rw [OMA.A179537conjecture2.s 20 21 rfl, OMA.A179537conjecture2.v20, OMA.A179537conjecture2.a20]; norm_num

theorem OMA.A179537conjecture2.v22 : (∑ k ∈ Finset.range 22, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 23863960873396992401687040 := by
  rw [OMA.A179537conjecture2.s 21 22 rfl, OMA.A179537conjecture2.v21, OMA.A179537conjecture2.a21]; norm_num

theorem OMA.A179537conjecture2.v23 : (∑ k ∈ Finset.range 23, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -3031420025966771562282948159 := by
  rw [OMA.A179537conjecture2.s 22 23 rfl, OMA.A179537conjecture2.v22, OMA.A179537conjecture2.a22]; norm_num

theorem OMA.A179537conjecture2.v24 : (∑ k ∈ Finset.range 24, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 27143241753264628945110829056 := by
  rw [OMA.A179537conjecture2.s 23 24 rfl, OMA.A179537conjecture2.v23, OMA.A179537conjecture2.a23]; norm_num

theorem OMA.A179537conjecture2.v25 : (∑ k ∈ Finset.range 25, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 1029946356523460705867759105025 := by
  rw [OMA.A179537conjecture2.s 24 25 rfl, OMA.A179537conjecture2.v24, OMA.A179537conjecture2.a24]; norm_num

theorem OMA.A179537conjecture2.v26 : (∑ k ∈ Finset.range 26, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -25259274729704516279930721662976 := by
  rw [OMA.A179537conjecture2.s 25 26 rfl, OMA.A179537conjecture2.v25, OMA.A179537conjecture2.a25]; norm_num

theorem OMA.A179537conjecture2.v27 : (∑ k ∈ Finset.range 27, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -152299288889220246516285711846975 := by
  rw [OMA.A179537conjecture2.s 26 27 rfl, OMA.A179537conjecture2.v26, OMA.A179537conjecture2.a26]; norm_num

theorem OMA.A179537conjecture2.v28 : (∑ k ∈ Finset.range 28, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 13500229393289319823324652052197888 := by
  rw [OMA.A179537conjecture2.s 27 28 rfl, OMA.A179537conjecture2.v27, OMA.A179537conjecture2.a27]; norm_num

theorem OMA.A179537conjecture2.v29 : (∑ k ∈ Finset.range 29, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -100415288517538605638078286588498687 := by
  rw [OMA.A179537conjecture2.s 28 29 rfl, OMA.A179537conjecture2.v28, OMA.A179537conjecture2.a28]; norm_num

theorem OMA.A179537conjecture2.v30 : (∑ k ∈ Finset.range 30, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -4967818446084915374898976469104934400 := by
  rw [OMA.A179537conjecture2.s 29 30 rfl, OMA.A179537conjecture2.v29, OMA.A179537conjecture2.a29]; norm_num

theorem OMA.A179537conjecture2.v31 : (∑ k ∈ Finset.range 31, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 109533184611791156476752390841331006401 := by
  rw [OMA.A179537conjecture2.s 30 31 rfl, OMA.A179537conjecture2.v30, OMA.A179537conjecture2.a30]; norm_num

theorem OMA.A179537conjecture2.v32 : (∑ k ∈ Finset.range 32, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 921016628481404542194065575086398668800 := by
  rw [OMA.A179537conjecture2.s 31 32 rfl, OMA.A179537conjecture2.v31, OMA.A179537conjecture2.a31]; norm_num

theorem OMA.A179537conjecture2.v33 : (∑ k ∈ Finset.range 33, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -62832933668671214328407671110132492058623 := by
  rw [OMA.A179537conjecture2.s 32 33 rfl, OMA.A179537conjecture2.v32, OMA.A179537conjecture2.a32]; norm_num

theorem OMA.A179537conjecture2.v34 : (∑ k ∈ Finset.range 34, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 368761711172169053549929980151092448100352 := by
  rw [OMA.A179537conjecture2.s 33 34 rfl, OMA.A179537conjecture2.v33, OMA.A179537conjecture2.a33]; norm_num

theorem OMA.A179537conjecture2.v35 : (∑ k ∈ Finset.range 35, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 24793138364684080768453314698295735518373825 := by
  rw [OMA.A179537conjecture2.s 34 35 rfl, OMA.A179537conjecture2.v34, OMA.A179537conjecture2.a34]; norm_num

theorem OMA.A179537conjecture2.v36 : (∑ k ∈ Finset.range 36, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -489972774846648256514850065454992354452250112 := by
  rw [OMA.A179537conjecture2.s 35 36 rfl, OMA.A179537conjecture2.v35, OMA.A179537conjecture2.a35]; norm_num

theorem OMA.A179537conjecture2.v37 : (∑ k ∈ Finset.range 37, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -5436044004784052384052723472845650584190374655 := by
  rw [OMA.A179537conjecture2.s 36 37 rfl, OMA.A179537conjecture2.v36, OMA.A179537conjecture2.a36]; norm_num

theorem OMA.A179537conjecture2.v38 : (∑ k ∈ Finset.range 38, ((-1 : ℤ) ^ k * OeisA179537.a k)) = 301223926479867829385139254848088657860574777856 := by
  rw [OMA.A179537conjecture2.s 37 38 rfl, OMA.A179537conjecture2.v37, OMA.A179537conjecture2.a37]; norm_num

theorem OMA.A179537conjecture2.v39 : (∑ k ∈ Finset.range 39, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -1280968639465808053553614984436349330763805108799 := by
  rw [OMA.A179537conjecture2.s 38 39 rfl, OMA.A179537conjecture2.v38, OMA.A179537conjecture2.a38]; norm_num

theorem OMA.A179537conjecture2.v40 : (∑ k ∈ Finset.range 40, ((-1 : ℤ) ^ k * OeisA179537.a k)) = -126626828628883526767806055406357923818624183040000 := by
  rw [OMA.A179537conjecture2.s 39 40 rfl, OMA.A179537conjecture2.v39, OMA.A179537conjecture2.a39]; norm_num

theorem OMA.solution : OMA.R_OeisA179537_conjecture2_R1.H1 := by
  intro p hN hp hm hl
  have hp : p.Prime := Fact.out
  try dsimp only at *
  interval_cases p
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; simp only [jacobiSym.legendreSym.to_jacobiSym] at hl; norm_num at hl
  · rw [OMA.A179537conjecture2.v3]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture2.v5]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; simp only [jacobiSym.legendreSym.to_jacobiSym] at hl; norm_num at hl
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture2.v13]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture2.v17]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture2.v19]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; simp only [jacobiSym.legendreSym.to_jacobiSym] at hl; norm_num at hl
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; simp only [jacobiSym.legendreSym.to_jacobiSym] at hl; norm_num at hl
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture2.v31]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; simp only [jacobiSym.legendreSym.to_jacobiSym] at hl; norm_num at hl
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
