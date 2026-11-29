import OMAReductions.R_OeisA179537_conjecture3_R1

-- Step OeisA179537.conjecture3.R1.H1: hypothesis H1 of reduction OeisA179537.conjecture3.R1
-- Credit: @dogaozden




theorem OMA.A179537conjecture3.a0 : OeisA179537.a 0 = 1 := by decide +kernel

theorem OMA.A179537conjecture3.a1 : OeisA179537.a 1 = 1 := by decide +kernel

theorem OMA.A179537conjecture3.a2 : OeisA179537.a 2 = -63 := by decide +kernel

theorem OMA.A179537conjecture3.a3 : OeisA179537.a 3 = -575 := by decide +kernel

theorem OMA.A179537conjecture3.a4 : OeisA179537.a 4 = 6913 := by decide +kernel

theorem OMA.A179537conjecture3.a5 : OeisA179537.a 5 = 224001 := by decide +kernel

theorem OMA.A179537conjecture3.a6 : OeisA179537.a 6 = 420801 := by decide +kernel

theorem OMA.A179537conjecture3.a7 : OeisA179537.a 7 = -69020223 := by decide +kernel

theorem OMA.A179537conjecture3.a8 : OeisA179537.a 8 = -918270975 := by decide +kernel

theorem OMA.A179537conjecture3.a9 : OeisA179537.a 9 = 14596918273 := by decide +kernel

theorem OMA.A179537conjecture3.a10 : OeisA179537.a 10 = 511845045697 := by decide +kernel

theorem OMA.A179537conjecture3.a11 : OeisA179537.a 11 = 336721812417 := by decide +kernel

theorem OMA.A179537conjecture3.a12 : OeisA179537.a 12 = -198449271643391 := by decide +kernel

theorem OMA.A179537conjecture3.a13 : OeisA179537.a 13 = -2498857696947455 := by decide +kernel

theorem OMA.A179537conjecture3.a14 : OeisA179537.a 14 = 51614254703660481 := by decide +kernel

theorem OMA.A179537conjecture3.a15 : OeisA179537.a 15 = 1666776235855331265 := by decide +kernel

theorem OMA.A179537conjecture3.a16 : OeisA179537.a 16 = -1588877076116525055 := by decide +kernel

theorem OMA.A179537conjecture3.a17 : OeisA179537.a 17 = -732931773931143417855 := by decide +kernel

theorem OMA.A179537conjecture3.a18 : OeisA179537.a 18 = -8305524208253821688895 := by decide +kernel

theorem OMA.A179537conjecture3.a19 : OeisA179537.a 19 = 217631749453997263139265 := by decide +kernel

theorem OMA.A179537conjecture3.a20 : OeisA179537.a 20 = 6347701398409184311476993 := by decide +kernel

theorem OMA.A179537conjecture3.a21 : OeisA179537.a 21 = -17741467018614617197243647 := by decide +kernel

theorem OMA.A179537conjecture3.a22 : OeisA179537.a 22 = -3055283986840168554684635199 := by decide +kernel

theorem OMA.A179537conjecture3.a23 : OeisA179537.a 23 = -30174661779231400507393777215 := by decide +kernel

theorem OMA.A179537conjecture3.a24 : OeisA179537.a 24 = 1002803114770196076922648275969 := by decide +kernel

theorem OMA.A179537conjecture3.a25 : OeisA179537.a 25 = 26289221086227976985798480768001 := by decide +kernel

theorem OMA.A179537conjecture3.a26 : OeisA179537.a 26 = -127040014159515730236354990183999 := by decide +kernel

theorem OMA.A179537conjecture3.a27 : OeisA179537.a 27 = -13652528682178540069840937764044863 := by decide +kernel

theorem OMA.A179537conjecture3.a28 : OeisA179537.a 28 = -113915517910827925461402938640696575 := by decide +kernel

theorem OMA.A179537conjecture3.a29 : OeisA179537.a 29 = 4867403157567376769260898182516435713 := by decide +kernel

theorem OMA.A179537conjecture3.s (n m : ℕ) (hm : m = n + 1) : (∑ k ∈ Finset.range m, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) =
    (∑ k ∈ Finset.range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) + ((42 * (n : ℤ) + 37) * (-1 : ℤ) ^ n * OeisA179537.a n) := by
  subst hm; rw [Finset.sum_range_succ]

theorem OMA.A179537conjecture3.v0 : (∑ k ∈ Finset.range 0, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 0 := by simp

theorem OMA.A179537conjecture3.v1 : (∑ k ∈ Finset.range 1, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 37 := by
  rw [OMA.A179537conjecture3.s 0 1 rfl, OMA.A179537conjecture3.v0, OMA.A179537conjecture3.a0]; norm_num

theorem OMA.A179537conjecture3.v2 : (∑ k ∈ Finset.range 2, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -42 := by
  rw [OMA.A179537conjecture3.s 1 2 rfl, OMA.A179537conjecture3.v1, OMA.A179537conjecture3.a1]; norm_num

theorem OMA.A179537conjecture3.v3 : (∑ k ∈ Finset.range 3, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -7665 := by
  rw [OMA.A179537conjecture3.s 2 3 rfl, OMA.A179537conjecture3.v2, OMA.A179537conjecture3.a2]; norm_num

theorem OMA.A179537conjecture3.v4 : (∑ k ∈ Finset.range 4, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 86060 := by
  rw [OMA.A179537conjecture3.s 3 4 rfl, OMA.A179537conjecture3.v3, OMA.A179537conjecture3.a3]; norm_num

theorem OMA.A179537conjecture3.v5 : (∑ k ∈ Finset.range 5, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 1503225 := by
  rw [OMA.A179537conjecture3.s 4 5 rfl, OMA.A179537conjecture3.v4, OMA.A179537conjecture3.a4]; norm_num

theorem OMA.A179537conjecture3.v6 : (∑ k ∈ Finset.range 6, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -53825022 := by
  rw [OMA.A179537conjecture3.s 5 6 rfl, OMA.A179537conjecture3.v5, OMA.A179537conjecture3.a5]; norm_num

theorem OMA.A179537conjecture3.v7 : (∑ k ∈ Finset.range 7, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 67786467 := by
  rw [OMA.A179537conjecture3.s 6 7 rfl, OMA.A179537conjecture3.v6, OMA.A179537conjecture3.a6]; norm_num

theorem OMA.A179537conjecture3.v8 : (∑ k ∈ Finset.range 8, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 22913480280 := by
  rw [OMA.A179537conjecture3.s 7 8 rfl, OMA.A179537conjecture3.v7, OMA.A179537conjecture3.a7]; norm_num

theorem OMA.A179537conjecture3.v9 : (∑ k ∈ Finset.range 9, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -319601593395 := by
  rw [OMA.A179537conjecture3.s 8 9 rfl, OMA.A179537conjecture3.v8, OMA.A179537conjecture3.a8]; norm_num

theorem OMA.A179537conjecture3.v10 : (∑ k ∈ Finset.range 10, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -6377322676690 := by
  rw [OMA.A179537conjecture3.s 9 10 rfl, OMA.A179537conjecture3.v9, OMA.A179537conjecture3.a9]; norm_num

theorem OMA.A179537conjecture3.v11 : (∑ k ∈ Finset.range 11, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 227535863206839 := by
  rw [OMA.A179537conjecture3.s 10 11 rfl, OMA.A179537conjecture3.v10, OMA.A179537conjecture3.a10]; norm_num

theorem OMA.A179537conjecture3.v12 : (∑ k ∈ Finset.range 12, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 59511678810756 := by
  rw [OMA.A179537conjecture3.s 11 12 rfl, OMA.A179537conjecture3.v11, OMA.A179537conjecture3.a11]; norm_num

theorem OMA.A179537conjecture3.v13 : (∑ k ∈ Finset.range 13, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -107301544280263775 := by
  rw [OMA.A179537conjecture3.s 12 13 rfl, OMA.A179537conjecture3.v12, OMA.A179537conjecture3.a12]; norm_num

theorem OMA.A179537conjecture3.v14 : (∑ k ∈ Finset.range 14, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 1349532493040102490 := by
  rw [OMA.A179537conjecture3.s 13 14 rfl, OMA.A179537conjecture3.v13, OMA.A179537conjecture3.a13]; norm_num

theorem OMA.A179537conjecture3.v15 : (∑ k ∈ Finset.range 15, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 33608441682827903115 := by
  rw [OMA.A179537conjecture3.s 14 15 rfl, OMA.A179537conjecture3.v14, OMA.A179537conjecture3.a14]; norm_num

theorem OMA.A179537conjecture3.v16 : (∑ k ∈ Finset.range 16, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -1078131307632678050640 := by
  rw [OMA.A179537conjecture3.s 15 16 rfl, OMA.A179537conjecture3.v15, OMA.A179537conjecture3.a15]; norm_num

theorem OMA.A179537conjecture3.v17 : (∑ k ∈ Finset.range 17, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -2204645154599294314635 := by
  rw [OMA.A179537conjecture3.s 16 17 rfl, OMA.A179537conjecture3.v16, OMA.A179537conjecture3.a16]; norm_num

theorem OMA.A179537conjecture3.v18 : (∑ k ∈ Finset.range 18, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 548227117067689412494470 := by
  rw [OMA.A179537conjecture3.s 17 18 rfl, OMA.A179537conjecture3.v17, OMA.A179537conjecture3.a17]; norm_num

theorem OMA.A179537conjecture3.v19 : (∑ k ∈ Finset.range 19, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -6038053580077591186799265 := by
  rw [OMA.A179537conjecture3.s 18 19 rfl, OMA.A179537conjecture3.v18, OMA.A179537conjecture3.a18]; norm_num

theorem OMA.A179537conjecture3.v20 : (∑ k ∈ Finset.range 20, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -187760564374165305908085540 := by
  rw [OMA.A179537conjecture3.s 19 20 rfl, OMA.A179537conjecture3.v19, OMA.A179537conjecture3.a19]; norm_num

theorem OMA.A179537conjecture3.v21 : (∑ k ∈ Finset.range 21, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 5379173562030689335257237321 := by
  rw [OMA.A179537conjecture3.s 20 21 rfl, OMA.A179537conjecture3.v20, OMA.A179537conjecture3.a20]; norm_num

theorem OMA.A179537conjecture3.v22 : (∑ k ∈ Finset.range 22, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 21683581752137522539524148914 := by
  rw [OMA.A179537conjecture3.s 21 22 rfl, OMA.A179537conjecture3.v21, OMA.A179537conjecture3.a21]; norm_num

theorem OMA.A179537conjecture3.v23 : (∑ k ∈ Finset.range 23, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -2914444329601264458512410277325 := by
  rw [OMA.A179537conjecture3.s 22 23 rfl, OMA.A179537conjecture3.v22, OMA.A179537conjecture3.a22]; norm_num

theorem OMA.A179537conjecture3.v24 : (∑ k ∈ Finset.range 24, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 27350741434967830250403548269320 := by
  rw [OMA.A179537conjecture3.s 23 24 rfl, OMA.A179537conjecture3.v23, OMA.A179537conjecture3.a23]; norm_num

theorem OMA.A179537conjecture3.v25 : (∑ k ∈ Finset.range 25, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 1075279996369822730634570996656925 := by
  rw [OMA.A179537conjecture3.s 24 25 rfl, OMA.A179537conjecture3.v24, OMA.A179537conjecture3.a24]; norm_num

theorem OMA.A179537conjecture3.v26 : (∑ k ∈ Finset.range 26, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -27501103324359988252928377598160162 := by
  rw [OMA.A179537conjecture3.s 25 26 rfl, OMA.A179537conjecture3.v25, OMA.A179537conjecture3.a25]; norm_num

theorem OMA.A179537conjecture3.v27 : (∑ k ∈ Finset.range 27, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -170929279310453247689773161515895033 := by
  rw [OMA.A179537conjecture3.s 26 27 rfl, OMA.A179537conjecture3.v26, OMA.A179537conjecture3.a26]; norm_num

theorem OMA.A179537conjecture3.v28 : (∑ k ∈ Finset.range 28, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = 15816181807520617174093964960180639540 := by
  rw [OMA.A179537conjecture3.s 27 28 rfl, OMA.A179537conjecture3.v27, OMA.A179537conjecture3.a27]; norm_num

theorem OMA.A179537conjecture3.v29 : (∑ k ∈ Finset.range 29, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -122363341418313656410587799610984305935 := by
  rw [OMA.A179537conjecture3.s 28 29 rfl, OMA.A179537conjecture3.v28, OMA.A179537conjecture3.a28]; norm_num

theorem OMA.A179537conjecture3.v30 : (∑ k ∈ Finset.range 30, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * OeisA179537.a k)) = -6230954304165371501833015018669111125750 := by
  rw [OMA.A179537conjecture3.s 29 30 rfl, OMA.A179537conjecture3.v29, OMA.A179537conjecture3.a29]; norm_num

theorem OMA.solution : OMA.R_OeisA179537_conjecture3_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · rw [OMA.A179537conjecture3.v1]; norm_num
  · rw [OMA.A179537conjecture3.v2]; norm_num
  · rw [OMA.A179537conjecture3.v3]; norm_num
  · rw [OMA.A179537conjecture3.v4]; norm_num
  · rw [OMA.A179537conjecture3.v5]; norm_num
  · rw [OMA.A179537conjecture3.v6]; norm_num
  · rw [OMA.A179537conjecture3.v7]; norm_num
  · rw [OMA.A179537conjecture3.v8]; norm_num
  · rw [OMA.A179537conjecture3.v9]; norm_num
  · rw [OMA.A179537conjecture3.v10]; norm_num
  · rw [OMA.A179537conjecture3.v11]; norm_num
  · rw [OMA.A179537conjecture3.v12]; norm_num
  · rw [OMA.A179537conjecture3.v13]; norm_num
  · rw [OMA.A179537conjecture3.v14]; norm_num
  · rw [OMA.A179537conjecture3.v15]; norm_num
  · rw [OMA.A179537conjecture3.v16]; norm_num
  · rw [OMA.A179537conjecture3.v17]; norm_num
  · rw [OMA.A179537conjecture3.v18]; norm_num
  · rw [OMA.A179537conjecture3.v19]; norm_num
  · rw [OMA.A179537conjecture3.v20]; norm_num
  · rw [OMA.A179537conjecture3.v21]; norm_num
  · rw [OMA.A179537conjecture3.v22]; norm_num
  · rw [OMA.A179537conjecture3.v23]; norm_num
  · rw [OMA.A179537conjecture3.v24]; norm_num
  · rw [OMA.A179537conjecture3.v25]; norm_num
  · rw [OMA.A179537conjecture3.v26]; norm_num
  · rw [OMA.A179537conjecture3.v27]; norm_num
  · rw [OMA.A179537conjecture3.v28]; norm_num
  · rw [OMA.A179537conjecture3.v29]; norm_num
  · rw [OMA.A179537conjecture3.v30]; norm_num
