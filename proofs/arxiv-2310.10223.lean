import OMAStatements.S_arxiv_2310_10223

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  open OMA.S_arxiv_2310_10223 in
  intro a x z ha hx hz A B _
  have hA0 := A 0
  have hA1 := A 1
  have hA2 := A 2
  have hA3 := A 3
  have hA8 := A 8
  have hA9 := A 9
  have hB0 := B 0
  have hB2 := B 2
  have hB6 := B 6
  constructor
  · norm_num only [y,Int.reduceAdd,Int.reduceSub,zero_add] at hA0 hA1 hB0 hB2 ⊢
    simp only [show a 12 = a 0 from ha 0, show a 14 = a 2 from ha 2,
      show z 3 = z 0 from hz 0,show z 5 = z 2 from hz 2] at hA0 hA1 hB0 hB2 ⊢
    linear_combination (a 0 * x 2) * hA0 + (x 1 * x 3) * hA1 + (a 9 * x 3) * hB0
      - (x 2 * z 2) * hB0 - (x 1 * x 2) * hB2
  · norm_num only [u,Int.reduceAdd,zero_add] at hA2 hA3 hA8 hA9 hB0 hB6 ⊢
    simp only [show a 12 = a 0 from ha 0,show a 13 = a 1 from ha 1,show a 14 = a 2 from ha 2,
      show a 15 = a 3 from ha 3,show a 16 = a 4 from ha 4,show a 17 = a 5 from ha 5,
      show a 18 = a 6 from ha 6,show a 19 = a 7 from ha 7,show a 20 = a 8 from ha 8,
      show x 12 = x 0 from hx 0,show x 13 = x 1 from hx 1,show x 14 = x 2 from hx 2,
      show x 15 = x 3 from hx 3,show z 3 = z 0 from hz 0,show z 4 = z 1 from hz 1,
      show z 5 = z 2 from hz 2,show z 9 = z 0 from (hz.int_mul 3) 0,
      show z 10 = z 1 from (hz.int_mul 3) 1,show z 11 = z 2 from (hz.int_mul 3) 2]
      at hA2 hA3 hA8 hA9 hB0 hB6 ⊢
    linear_combination -a 9 * hA2 + a 10 * hA3 + a 3 * hA8 - a 4 * hA9 - x 9 * hB0 + x 3 * hB6
