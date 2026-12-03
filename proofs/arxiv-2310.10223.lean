import OMAStatements.S_arxiv_2310_10223

open OMA.S_arxiv_2310_10223 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_10223.main := by
  intro a x z ha hx hz h1 h2 h3
  have pa13 : a 13 = a 1 := ha 1
  have px13 : x 13 = x 1 := hx 1
  have pa14 : a 14 = a 2 := ha 2
  have px14 : x 14 = x 2 := hx 2
  have pa15 : a 15 = a 3 := ha 3
  have px15 : x 15 = x 3 := hx 3
  have pa16 : a 16 = a 4 := ha 4
  have px16 : x 16 = x 4 := hx 4
  have pa17 : a 17 = a 5 := ha 5
  have px17 : x 17 = x 5 := hx 5
  have pa18 : a 18 = a 6 := ha 6
  have px18 : x 18 = x 6 := hx 6
  have pa19 : a 19 = a 7 := ha 7
  have px19 : x 19 = x 7 := hx 7
  have pa20 : a 20 = a 8 := ha 8
  have px20 : x 20 = x 8 := hx 8
  have pa21 : a 21 = a 9 := ha 9
  have px21 : x 21 = x 9 := hx 9
  have pa22 : a 22 = a 10 := ha 10
  have px22 : x 22 = x 10 := hx 10
  have pa23 : a 23 = a 11 := ha 11
  have px23 : x 23 = x 11 := hx 11
  have pz4 : z 4 = z 1 := hz 1
  have pz5 : z 5 = z 2 := hz 2
  have pz6 : z 6 = z 3 := hz 3
  have pz7 : z 7 = z 4 := hz 4
  have pz8 : z 8 = z 5 := hz 5
  have pz9 : z 9 = z 6 := hz 6
  have pz10 : z 10 = z 7 := hz 7
  have pz11 : z 11 = z 8 := hz 8
  have pz12 : z 12 = z 9 := hz 9
  have pz13 : z 13 = z 10 := hz 10
  have pz14 : z 14 = z 11 := hz 11
  have h1_0 := h1 0
  have h2_0 := h2 0
  have h1_1 := h1 1
  have h2_2 := h2 2
  have h1_4 := h1 4
  have h1_5 := h1 5
  have h2_8 := h2 8
  have h1_10 := h1 10
  have h1_11 := h1 11
  simp only [Int.reduceAdd] at h1_0 h2_0 h1_1 h2_2 h1_4 h1_5 h2_8 h1_10 h1_11
  simp only [pa13, px13, pa14, px14, pa15, px15, pa16, px16, pa17, px17, pa18, px18, pa19, px19, pa20, px20, pa21, px21, pa22, px22, pa23, px23, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14] at h1_0 h2_0 h1_1 h2_2 h1_4 h1_5 h2_8 h1_10 h1_11
  simp only [y, u, Int.reduceAdd, Int.reduceSub]
  simp only [pa13, px13, pa14, px14, pa15, px15, pa16, px16, pa17, px17, pa18, px18, pa19, px19, pa20, px20, pa21, px21, pa22, px22, pa23, px23, pz4, pz5, pz6, pz7, pz8, pz9, pz10, pz11, pz12, pz13, pz14]
  constructor
  · linear_combination ((a 12)*(x 2)) * h1_0 + ((a 9)*(x 3) - (x 2)*(z 2)) * h2_0 + ((x 1)*(x 3)) * h1_1 + (-(x 1)*(x 2)) * h2_2
  · linear_combination ((x 11)) * h2_2 + ((a 11)) * h1_4 + (-(a 12)) * h1_5 + (-(x 5)) * h2_8 + (-(a 5)) * h1_10 + ((a 6)) * h1_11
