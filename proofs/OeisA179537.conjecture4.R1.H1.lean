import OMAReductions.R_OeisA179537_conjecture4_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

-- Step OeisA179537.conjecture4.R1.H1: hypothesis H1 of reduction OeisA179537.conjecture4.R1
-- Credit: @dogaozden

theorem OMA.A179537conjecture4.a0 : OeisA179537.a 0 = 1 := by decide +kernel

theorem OMA.A179537conjecture4.a1 : OeisA179537.a 1 = 1 := by decide +kernel

theorem OMA.A179537conjecture4.a2 : OeisA179537.a 2 = -63 := by decide +kernel

theorem OMA.A179537conjecture4.a3 : OeisA179537.a 3 = -575 := by decide +kernel

theorem OMA.A179537conjecture4.a4 : OeisA179537.a 4 = 6913 := by decide +kernel

theorem OMA.A179537conjecture4.a5 : OeisA179537.a 5 = 224001 := by decide +kernel

theorem OMA.A179537conjecture4.a6 : OeisA179537.a 6 = 420801 := by decide +kernel

theorem OMA.A179537conjecture4.a7 : OeisA179537.a 7 = -69020223 := by decide +kernel

theorem OMA.A179537conjecture4.a8 : OeisA179537.a 8 = -918270975 := by decide +kernel

theorem OMA.A179537conjecture4.a9 : OeisA179537.a 9 = 14596918273 := by decide +kernel

theorem OMA.A179537conjecture4.a10 : OeisA179537.a 10 = 511845045697 := by decide +kernel

theorem OMA.A179537conjecture4.a11 : OeisA179537.a 11 = 336721812417 := by decide +kernel

theorem OMA.A179537conjecture4.a12 : OeisA179537.a 12 = -198449271643391 := by decide +kernel

theorem OMA.A179537conjecture4.a13 : OeisA179537.a 13 = -2498857696947455 := by decide +kernel

theorem OMA.A179537conjecture4.a14 : OeisA179537.a 14 = 51614254703660481 := by decide +kernel

theorem OMA.A179537conjecture4.a15 : OeisA179537.a 15 = 1666776235855331265 := by decide +kernel

theorem OMA.A179537conjecture4.a16 : OeisA179537.a 16 = -1588877076116525055 := by decide +kernel

theorem OMA.A179537conjecture4.a17 : OeisA179537.a 17 = -732931773931143417855 := by decide +kernel

theorem OMA.A179537conjecture4.a18 : OeisA179537.a 18 = -8305524208253821688895 := by decide +kernel

theorem OMA.A179537conjecture4.a19 : OeisA179537.a 19 = 217631749453997263139265 := by decide +kernel

theorem OMA.A179537conjecture4.a20 : OeisA179537.a 20 = 6347701398409184311476993 := by decide +kernel

theorem OMA.A179537conjecture4.a21 : OeisA179537.a 21 = -17741467018614617197243647 := by decide +kernel

theorem OMA.A179537conjecture4.a22 : OeisA179537.a 22 = -3055283986840168554684635199 := by decide +kernel

theorem OMA.A179537conjecture4.a23 : OeisA179537.a 23 = -30174661779231400507393777215 := by decide +kernel

theorem OMA.A179537conjecture4.a24 : OeisA179537.a 24 = 1002803114770196076922648275969 := by decide +kernel

theorem OMA.A179537conjecture4.a25 : OeisA179537.a 25 = 26289221086227976985798480768001 := by decide +kernel

theorem OMA.A179537conjecture4.a26 : OeisA179537.a 26 = -127040014159515730236354990183999 := by decide +kernel

theorem OMA.A179537conjecture4.a27 : OeisA179537.a 27 = -13652528682178540069840937764044863 := by decide +kernel

theorem OMA.A179537conjecture4.a28 : OeisA179537.a 28 = -113915517910827925461402938640696575 := by decide +kernel

theorem OMA.A179537conjecture4.a29 : OeisA179537.a 29 = 4867403157567376769260898182516435713 := by decide +kernel

theorem OMA.A179537conjecture4.a30 : OeisA179537.a 30 = 114501003057876071851651367310435940801 := by decide +kernel

theorem OMA.A179537conjecture4.a31 : OeisA179537.a 31 = -811483443869613385717313184245067662399 := by decide +kernel

theorem OMA.A179537conjecture4.a32 : OeisA179537.a 32 = -63753950297152618870601736685218890727423 := by decide +kernel

theorem OMA.A179537conjecture4.a33 : OeisA179537.a 33 = -431594644840840267878337651261224940158975 := by decide +kernel

theorem OMA.A179537conjecture4.a34 : OeisA179537.a 34 = 24424376653511911714903384718144643070273473 := by decide +kernel

theorem OMA.A179537conjecture4.a35 : OeisA179537.a 35 = 514765913211332337283303380153288089970623937 := by decide +kernel

theorem OMA.A179537conjecture4.a36 : OeisA179537.a 36 = -4946071229937404127537873407390658229738124543 := by decide +kernel

theorem OMA.A179537conjecture4.a37 : OeisA179537.a 37 = -306659970484651881769191978320934308444765152511 := by decide +kernel

theorem OMA.A179537conjecture4.a38 : OeisA179537.a 38 = -1582192565945675882938754239284437988624379886655 := by decide +kernel

theorem OMA.A179537conjecture4.a39 : OeisA179537.a 39 = 125345859989417718714252440421921574487860377931201 := by decide +kernel

theorem OMA.A179537conjecture4.s (n m : ℕ) (hm : m = n + 1) : (∑ k ∈ Finset.range m, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) =
    (∑ k ∈ Finset.range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) + ((42 * (n : ℤ) + 37) * (-1 : ℤ) ^ n * OeisA179537.a n) := by
  subst hm; rw [Finset.sum_range_succ]

theorem OMA.A179537conjecture4.v0 : (∑ k ∈ Finset.range 0, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 0 := by simp

theorem OMA.A179537conjecture4.v1 : (∑ k ∈ Finset.range 1, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 37 := by
  rw [OMA.A179537conjecture4.s 0 1 rfl, OMA.A179537conjecture4.v0, OMA.A179537conjecture4.a0]; norm_num

theorem OMA.A179537conjecture4.v2 : (∑ k ∈ Finset.range 2, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -42 := by
  rw [OMA.A179537conjecture4.s 1 2 rfl, OMA.A179537conjecture4.v1, OMA.A179537conjecture4.a1]; norm_num

theorem OMA.A179537conjecture4.v3 : (∑ k ∈ Finset.range 3, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -7665 := by
  rw [OMA.A179537conjecture4.s 2 3 rfl, OMA.A179537conjecture4.v2, OMA.A179537conjecture4.a2]; norm_num

theorem OMA.A179537conjecture4.v4 : (∑ k ∈ Finset.range 4, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 86060 := by
  rw [OMA.A179537conjecture4.s 3 4 rfl, OMA.A179537conjecture4.v3, OMA.A179537conjecture4.a3]; norm_num

theorem OMA.A179537conjecture4.v5 : (∑ k ∈ Finset.range 5, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 1503225 := by
  rw [OMA.A179537conjecture4.s 4 5 rfl, OMA.A179537conjecture4.v4, OMA.A179537conjecture4.a4]; norm_num

theorem OMA.A179537conjecture4.v6 : (∑ k ∈ Finset.range 6, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -53825022 := by
  rw [OMA.A179537conjecture4.s 5 6 rfl, OMA.A179537conjecture4.v5, OMA.A179537conjecture4.a5]; norm_num

theorem OMA.A179537conjecture4.v7 : (∑ k ∈ Finset.range 7, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 67786467 := by
  rw [OMA.A179537conjecture4.s 6 7 rfl, OMA.A179537conjecture4.v6, OMA.A179537conjecture4.a6]; norm_num

theorem OMA.A179537conjecture4.v8 : (∑ k ∈ Finset.range 8, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 22913480280 := by
  rw [OMA.A179537conjecture4.s 7 8 rfl, OMA.A179537conjecture4.v7, OMA.A179537conjecture4.a7]; norm_num

theorem OMA.A179537conjecture4.v9 : (∑ k ∈ Finset.range 9, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -319601593395 := by
  rw [OMA.A179537conjecture4.s 8 9 rfl, OMA.A179537conjecture4.v8, OMA.A179537conjecture4.a8]; norm_num

theorem OMA.A179537conjecture4.v10 : (∑ k ∈ Finset.range 10, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -6377322676690 := by
  rw [OMA.A179537conjecture4.s 9 10 rfl, OMA.A179537conjecture4.v9, OMA.A179537conjecture4.a9]; norm_num

theorem OMA.A179537conjecture4.v11 : (∑ k ∈ Finset.range 11, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 227535863206839 := by
  rw [OMA.A179537conjecture4.s 10 11 rfl, OMA.A179537conjecture4.v10, OMA.A179537conjecture4.a10]; norm_num

theorem OMA.A179537conjecture4.v12 : (∑ k ∈ Finset.range 12, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 59511678810756 := by
  rw [OMA.A179537conjecture4.s 11 12 rfl, OMA.A179537conjecture4.v11, OMA.A179537conjecture4.a11]; norm_num

theorem OMA.A179537conjecture4.v13 : (∑ k ∈ Finset.range 13, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -107301544280263775 := by
  rw [OMA.A179537conjecture4.s 12 13 rfl, OMA.A179537conjecture4.v12, OMA.A179537conjecture4.a12]; norm_num

theorem OMA.A179537conjecture4.v14 : (∑ k ∈ Finset.range 14, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 1349532493040102490 := by
  rw [OMA.A179537conjecture4.s 13 14 rfl, OMA.A179537conjecture4.v13, OMA.A179537conjecture4.a13]; norm_num

theorem OMA.A179537conjecture4.v15 : (∑ k ∈ Finset.range 15, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 33608441682827903115 := by
  rw [OMA.A179537conjecture4.s 14 15 rfl, OMA.A179537conjecture4.v14, OMA.A179537conjecture4.a14]; norm_num

theorem OMA.A179537conjecture4.v16 : (∑ k ∈ Finset.range 16, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -1078131307632678050640 := by
  rw [OMA.A179537conjecture4.s 15 16 rfl, OMA.A179537conjecture4.v15, OMA.A179537conjecture4.a15]; norm_num

theorem OMA.A179537conjecture4.v17 : (∑ k ∈ Finset.range 17, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -2204645154599294314635 := by
  rw [OMA.A179537conjecture4.s 16 17 rfl, OMA.A179537conjecture4.v16, OMA.A179537conjecture4.a16]; norm_num

theorem OMA.A179537conjecture4.v18 : (∑ k ∈ Finset.range 18, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 548227117067689412494470 := by
  rw [OMA.A179537conjecture4.s 17 18 rfl, OMA.A179537conjecture4.v17, OMA.A179537conjecture4.a17]; norm_num

theorem OMA.A179537conjecture4.v19 : (∑ k ∈ Finset.range 19, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -6038053580077591186799265 := by
  rw [OMA.A179537conjecture4.s 18 19 rfl, OMA.A179537conjecture4.v18, OMA.A179537conjecture4.a18]; norm_num

theorem OMA.A179537conjecture4.v20 : (∑ k ∈ Finset.range 20, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -187760564374165305908085540 := by
  rw [OMA.A179537conjecture4.s 19 20 rfl, OMA.A179537conjecture4.v19, OMA.A179537conjecture4.a19]; norm_num

theorem OMA.A179537conjecture4.v21 : (∑ k ∈ Finset.range 21, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 5379173562030689335257237321 := by
  rw [OMA.A179537conjecture4.s 20 21 rfl, OMA.A179537conjecture4.v20, OMA.A179537conjecture4.a20]; norm_num

theorem OMA.A179537conjecture4.v22 : (∑ k ∈ Finset.range 22, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 21683581752137522539524148914 := by
  rw [OMA.A179537conjecture4.s 21 22 rfl, OMA.A179537conjecture4.v21, OMA.A179537conjecture4.a21]; norm_num

theorem OMA.A179537conjecture4.v23 : (∑ k ∈ Finset.range 23, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -2914444329601264458512410277325 := by
  rw [OMA.A179537conjecture4.s 22 23 rfl, OMA.A179537conjecture4.v22, OMA.A179537conjecture4.a22]; norm_num

theorem OMA.A179537conjecture4.v24 : (∑ k ∈ Finset.range 24, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 27350741434967830250403548269320 := by
  rw [OMA.A179537conjecture4.s 23 24 rfl, OMA.A179537conjecture4.v23, OMA.A179537conjecture4.a23]; norm_num

theorem OMA.A179537conjecture4.v25 : (∑ k ∈ Finset.range 25, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 1075279996369822730634570996656925 := by
  rw [OMA.A179537conjecture4.s 24 25 rfl, OMA.A179537conjecture4.v24, OMA.A179537conjecture4.a24]; norm_num

theorem OMA.A179537conjecture4.v26 : (∑ k ∈ Finset.range 26, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -27501103324359988252928377598160162 := by
  rw [OMA.A179537conjecture4.s 25 26 rfl, OMA.A179537conjecture4.v25, OMA.A179537conjecture4.a25]; norm_num

theorem OMA.A179537conjecture4.v27 : (∑ k ∈ Finset.range 27, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -170929279310453247689773161515895033 := by
  rw [OMA.A179537conjecture4.s 26 27 rfl, OMA.A179537conjecture4.v26, OMA.A179537conjecture4.a26]; norm_num

theorem OMA.A179537conjecture4.v28 : (∑ k ∈ Finset.range 28, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 15816181807520617174093964960180639540 := by
  rw [OMA.A179537conjecture4.s 27 28 rfl, OMA.A179537conjecture4.v27, OMA.A179537conjecture4.a27]; norm_num

theorem OMA.A179537conjecture4.v29 : (∑ k ∈ Finset.range 29, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -122363341418313656410587799610984305935 := by
  rw [OMA.A179537conjecture4.s 28 29 rfl, OMA.A179537conjecture4.v28, OMA.A179537conjecture4.a28]; norm_num

theorem OMA.A179537conjecture4.v30 : (∑ k ∈ Finset.range 30, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -6230954304165371501833015018669111125750 := by
  rw [OMA.A179537conjecture4.s 29 30 rfl, OMA.A179537conjecture4.v29, OMA.A179537conjecture4.a29]; norm_num

theorem OMA.A179537conjecture4.v31 : (∑ k ∈ Finset.range 31, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 142276846661899893689758808382966304093147 := by
  rw [OMA.A179537conjecture4.s 30 31 rfl, OMA.A179537conjecture4.v30, OMA.A179537conjecture4.a30]; norm_num

theorem OMA.A179537conjecture4.v32 : (∑ k ∈ Finset.range 32, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 1228853178003312217165241162087111904045408 := by
  rw [OMA.A179537conjecture4.s 31 32 rfl, OMA.A179537conjecture4.v31, OMA.A179537conjecture4.a31]; norm_num

theorem OMA.A179537conjecture4.v33 : (∑ k ∈ Finset.range 33, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -86815352182364454443135757200200176190525755 := by
  rw [OMA.A179537conjecture4.s 32 33 rfl, OMA.A179537conjecture4.v32, OMA.A179537conjecture4.a32]; norm_num

theorem OMA.A179537conjecture4.v34 : (∑ k ∈ Finset.range 34, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 527343827426151246747738720544522913655695670 := by
  rw [OMA.A179537conjecture4.s 33 34 rfl, OMA.A179537conjecture4.v33, OMA.A179537conjecture4.a33]; norm_num

theorem OMA.A179537conjecture4.v35 : (∑ k ∈ Finset.range 35, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 36309055624821101909081197332626425011606333615 := by
  rw [OMA.A179537conjecture4.s 34 35 rfl, OMA.A179537conjecture4.v34, OMA.A179537conjecture4.a34]; norm_num

theorem OMA.A179537conjecture4.v36 : (∑ k ∈ Finset.range 36, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -739443175584656730376856996558378726574123939444 := by
  rw [OMA.A179537conjecture4.s 35 36 rfl, OMA.A179537conjecture4.v35, OMA.A179537conjecture4.a35]; norm_num

theorem OMA.A179537conjecture4.v37 : (∑ k ∈ Finset.range 37, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -8400907510757695723933022904606508324438478856551 := by
  rw [OMA.A179537conjecture4.s 36 37 rfl, OMA.A179537conjecture4.v36, OMA.A179537conjecture4.a36]; norm_num

theorem OMA.A179537conjecture4.v38 : (∑ k ∈ Finset.range 38, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 479495105530323448170851414603999976411182878788450 := by
  rw [OMA.A179537conjecture4.s 37 38 rfl, OMA.A179537conjecture4.v37, OMA.A179537conjecture4.a37]; norm_num

theorem OMA.A179537conjecture4.v39 : (∑ k ∈ Finset.range 39, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -2104225354658965268668134258147487259012429476119165 := by
  rw [OMA.A179537conjecture4.s 38 39 rfl, OMA.A179537conjecture4.v38, OMA.A179537conjecture4.a38]; norm_num

theorem OMA.A179537conjecture4.v40 : (∑ k ∈ Finset.range 40, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -212058540836933644115040971964866124526178562510880840 := by
  rw [OMA.A179537conjecture4.s 39 40 rfl, OMA.A179537conjecture4.v39, OMA.A179537conjecture4.a39]; norm_num

theorem OMA.solution : OMA.R_OeisA179537_conjecture4_R1.H1 := by
  intro p hN hp hm
  have hp : p.Prime := Fact.out
  try dsimp only at *
  interval_cases p
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v2]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · rw [OMA.A179537conjecture4.v3]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v5]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num [Int.ModEq] at hm
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v11]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v13]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v17]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v19]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v23]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v29]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v31]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · rw [OMA.A179537conjecture4.v37]; simp only [jacobiSym.legendreSym.to_jacobiSym]; norm_num [Int.ModEq]
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
