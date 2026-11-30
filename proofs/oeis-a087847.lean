import OMAStatements.S_oeis_a087847

open OMA.S_oeis_a087847

theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := by
  have h1 : a 1 = 1 := by rw [a.eq_1]; simp
  have h2 : a 2 = 1 := by rw [a.eq_1]; simp
  have h3 : a 3 = 1 := by rw [a.eq_1]; simp
  have h4 : a 4 = 1 := by rw [a.eq_1]; simp
  have h5 : a 5 = 2 := by rw [a.eq_1]; norm_num [h1, h4]
  have h6 : a 6 = 2 := by rw [a.eq_1]; norm_num [h1, h2, h4, h5]
  have h7 : a 7 = 3 := by rw [a.eq_1]; norm_num [h1, h2, h3, h5, h6]
  have h8 : a 8 = 3 := by rw [a.eq_1]; norm_num [h1, h3, h4, h5, h7]
  have h9 : a 9 = 3 := by rw [a.eq_1]; norm_num [h1, h3, h5, h6, h7, h8]
  have h10 : a 10 = 4 := by rw [a.eq_1]; norm_num [h1, h3, h6, h7, h8, h9]
  have h11 : a 11 = 4 := by rw [a.eq_1]; norm_num [h1, h3, h7, h8, h10]
  have h12 : a 12 = 4 := by rw [a.eq_1]; norm_num [h1, h3, h8, h9, h11]
  have h13 : a 13 = 4 := by rw [a.eq_1]; norm_num [h1, h4, h9, h10, h12]
  have h14 : a 14 = 5 := by rw [a.eq_1]; norm_num [h1, h4, h10, h13]
  have h15 : a 15 = 5 := by rw [a.eq_1]; norm_num [h1, h4, h10, h11, h14]
  have h16 : a 16 = 5 := by rw [a.eq_1]; norm_num [h1, h4, h11, h12, h15]
  have h17 : a 17 = 5 := by rw [a.eq_1]; norm_num [h1, h4, h12, h13, h16]
  have h18 : a 18 = 5 := by rw [a.eq_1]; norm_num [h1, h4, h13, h14, h17]
  have h19 : a 19 = 6 := by rw [a.eq_1]; norm_num [h2, h5, h14, h15, h18]
  have h20 : a 20 = 6 := by rw [a.eq_1]; norm_num [h2, h5, h14, h15, h16, h19]
  have h21 : a 21 = 6 := by rw [a.eq_1]; norm_num [h2, h5, h15, h16, h17, h20]
  have h22 : a 22 = 6 := by rw [a.eq_1]; norm_num [h2, h5, h16, h17, h18, h21]
  have h23 : a 23 = 6 := by rw [a.eq_1]; norm_num [h2, h5, h17, h19, h22]
  have h24 : a 24 = 6 := by rw [a.eq_1]; norm_num [h2, h5, h18, h20, h23]
  have h25 : a 25 = 7 := by rw [a.eq_1]; norm_num [h2, h6, h19, h21, h24]
  have h26 : a 26 = 7 := by rw [a.eq_1]; norm_num [h2, h6, h19, h20, h22, h25]
  have h27 : a 27 = 7 := by rw [a.eq_1]; norm_num [h2, h6, h20, h21, h23, h26]
  have h28 : a 28 = 7 := by rw [a.eq_1]; norm_num [h2, h6, h21, h22, h24, h27]
  have h29 : a 29 = 7 := by rw [a.eq_1]; norm_num [h2, h6, h22, h25, h28]
  have h30 : a 30 = 7 := by rw [a.eq_1]; norm_num [h2, h6, h23, h26, h29]
  have h31 : a 31 = 7 := by rw [a.eq_1]; norm_num [h2, h6, h24, h27, h30]
  have h32 : a 32 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h25, h28, h31]
  have h33 : a 33 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h25, h26, h29, h32]
  have h34 : a 34 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h26, h27, h30, h33]
  have h35 : a 35 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h27, h28, h31, h34]
  have h36 : a 36 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h28, h32, h35]
  have h37 : a 37 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h29, h33, h36]
  have h38 : a 38 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h30, h34, h37]
  have h39 : a 39 = 8 := by rw [a.eq_1]; norm_num [h3, h7, h31, h35, h38]
  have h40 : a 40 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h32, h36, h39]
  have h41 : a 41 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h32, h33, h37, h40]
  have h42 : a 42 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h33, h34, h38, h41]
  have h43 : a 43 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h34, h35, h39, h42]
  have h44 : a 44 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h35, h40, h43]
  have h45 : a 45 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h36, h41, h44]
  have h46 : a 46 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h37, h42, h45]
  have h47 : a 47 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h38, h43, h46]
  have h48 : a 48 = 9 := by rw [a.eq_1]; norm_num [h3, h8, h39, h44, h47]
  have h49 : a 49 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h40, h45, h48]
  have h50 : a 50 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h40, h41, h46, h49]
  have h51 : a 51 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h41, h42, h47, h50]
  have h52 : a 52 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h42, h43, h48, h51]
  have h53 : a 53 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h43, h49, h52]
  have h54 : a 54 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h44, h50, h53]
  have h55 : a 55 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h45, h51, h54]
  have h56 : a 56 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h46, h52, h55]
  have h57 : a 57 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h47, h53, h56]
  have h58 : a 58 = 10 := by rw [a.eq_1]; norm_num [h3, h9, h48, h54, h57]
  have h59 : a 59 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h49, h55, h58]
  have h60 : a 60 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h49, h50, h56, h59]
  have h61 : a 61 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h50, h51, h57, h60]
  have h62 : a 62 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h51, h52, h58, h61]
  have h63 : a 63 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h52, h59, h62]
  have h64 : a 64 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h53, h60, h63]
  have h65 : a 65 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h54, h61, h64]
  have h66 : a 66 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h55, h62, h65]
  have h67 : a 67 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h56, h63, h66]
  have h68 : a 68 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h57, h64, h67]
  have h69 : a 69 = 11 := by rw [a.eq_1]; norm_num [h4, h10, h58, h65, h68]
  have h70 : a 70 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h59, h66, h69]
  have h71 : a 71 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h59, h60, h67, h70]
  have h72 : a 72 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h60, h61, h68, h71]
  have h73 : a 73 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h61, h62, h69, h72]
  have h74 : a 74 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h62, h70, h73]
  have h75 : a 75 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h63, h71, h74]
  have h76 : a 76 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h64, h72, h75]
  have h77 : a 77 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h65, h73, h76]
  have h78 : a 78 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h66, h74, h77]
  have h79 : a 79 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h67, h75, h78]
  have h80 : a 80 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h68, h76, h79]
  have h81 : a 81 = 12 := by rw [a.eq_1]; norm_num [h4, h11, h69, h77, h80]
  have h82 : a 82 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h70, h78, h81]
  have h83 : a 83 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h70, h71, h79, h82]
  have h84 : a 84 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h71, h72, h80, h83]
  have h85 : a 85 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h72, h73, h81, h84]
  have h86 : a 86 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h73, h82, h85]
  have h87 : a 87 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h74, h83, h86]
  have h88 : a 88 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h75, h84, h87]
  have h89 : a 89 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h76, h85, h88]
  have h90 : a 90 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h77, h86, h89]
  have h91 : a 91 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h78, h87, h90]
  have h92 : a 92 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h79, h88, h91]
  have h93 : a 93 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h80, h89, h92]
  have h94 : a 94 = 13 := by rw [a.eq_1]; norm_num [h4, h12, h81, h90, h93]
  have h95 : a 95 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h82, h91, h94]
  have h96 : a 96 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h82, h83, h92, h95]
  have h97 : a 97 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h83, h84, h93, h96]
  have h98 : a 98 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h84, h85, h94, h97]
  have h99 : a 99 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h85, h95, h98]
  have h100 : a 100 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h86, h96, h99]
  have h101 : a 101 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h87, h97, h100]
  have h102 : a 102 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h88, h98, h101]
  have h103 : a 103 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h89, h99, h102]
  have h104 : a 104 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h90, h100, h103]
  have h105 : a 105 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h91, h101, h104]
  have h106 : a 106 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h92, h102, h105]
  have h107 : a 107 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h93, h103, h106]
  have h108 : a 108 = 14 := by rw [a.eq_1]; norm_num [h4, h13, h94, h104, h107]
  have h109 : a 109 = 16 := by rw [a.eq_1]; norm_num [h5, h14, h95, h105, h108]
  have s1 : A002024 1 = 1 := by
    rw [A002024, show 8 * 1 = 2 * 2 + 4 from rfl, Nat.sqrt_add_eq 2 (by norm_num)]
  have s2 : A002024 2 = 2 := by
    rw [A002024, show 8 * 2 = 4 * 4 + 0 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]
  have s3 : A002024 3 = 2 := by
    rw [A002024, show 8 * 3 = 4 * 4 + 8 from rfl, Nat.sqrt_add_eq 4 (by norm_num)]
  have s4 : A002024 4 = 3 := by
    rw [A002024, show 8 * 4 = 5 * 5 + 7 from rfl, Nat.sqrt_add_eq 5 (by norm_num)]
  have s5 : A002024 5 = 3 := by
    rw [A002024, show 8 * 5 = 6 * 6 + 4 from rfl, Nat.sqrt_add_eq 6 (by norm_num)]
  have s6 : A002024 6 = 3 := by
    rw [A002024, show 8 * 6 = 6 * 6 + 12 from rfl, Nat.sqrt_add_eq 6 (by norm_num)]
  have s7 : A002024 7 = 4 := by
    rw [A002024, show 8 * 7 = 7 * 7 + 7 from rfl, Nat.sqrt_add_eq 7 (by norm_num)]
  have s8 : A002024 8 = 4 := by
    rw [A002024, show 8 * 8 = 8 * 8 + 0 from rfl, Nat.sqrt_add_eq 8 (by norm_num)]
  have s9 : A002024 9 = 4 := by
    rw [A002024, show 8 * 9 = 8 * 8 + 8 from rfl, Nat.sqrt_add_eq 8 (by norm_num)]
  have s10 : A002024 10 = 4 := by
    rw [A002024, show 8 * 10 = 8 * 8 + 16 from rfl, Nat.sqrt_add_eq 8 (by norm_num)]
  have s11 : A002024 11 = 5 := by
    rw [A002024, show 8 * 11 = 9 * 9 + 7 from rfl, Nat.sqrt_add_eq 9 (by norm_num)]
  have s12 : A002024 12 = 5 := by
    rw [A002024, show 8 * 12 = 9 * 9 + 15 from rfl, Nat.sqrt_add_eq 9 (by norm_num)]
  have s13 : A002024 13 = 5 := by
    rw [A002024, show 8 * 13 = 10 * 10 + 4 from rfl, Nat.sqrt_add_eq 10 (by norm_num)]
  have s14 : A002024 14 = 5 := by
    rw [A002024, show 8 * 14 = 10 * 10 + 12 from rfl, Nat.sqrt_add_eq 10 (by norm_num)]
  have s15 : A002024 15 = 5 := by
    rw [A002024, show 8 * 15 = 10 * 10 + 20 from rfl, Nat.sqrt_add_eq 10 (by norm_num)]
  have s16 : A002024 16 = 6 := by
    rw [A002024, show 8 * 16 = 11 * 11 + 7 from rfl, Nat.sqrt_add_eq 11 (by norm_num)]
  have s17 : A002024 17 = 6 := by
    rw [A002024, show 8 * 17 = 11 * 11 + 15 from rfl, Nat.sqrt_add_eq 11 (by norm_num)]
  have s18 : A002024 18 = 6 := by
    rw [A002024, show 8 * 18 = 12 * 12 + 0 from rfl, Nat.sqrt_add_eq 12 (by norm_num)]
  have s19 : A002024 19 = 6 := by
    rw [A002024, show 8 * 19 = 12 * 12 + 8 from rfl, Nat.sqrt_add_eq 12 (by norm_num)]
  have s20 : A002024 20 = 6 := by
    rw [A002024, show 8 * 20 = 12 * 12 + 16 from rfl, Nat.sqrt_add_eq 12 (by norm_num)]
  have s21 : A002024 21 = 6 := by
    rw [A002024, show 8 * 21 = 12 * 12 + 24 from rfl, Nat.sqrt_add_eq 12 (by norm_num)]
  have s22 : A002024 22 = 7 := by
    rw [A002024, show 8 * 22 = 13 * 13 + 7 from rfl, Nat.sqrt_add_eq 13 (by norm_num)]
  have s23 : A002024 23 = 7 := by
    rw [A002024, show 8 * 23 = 13 * 13 + 15 from rfl, Nat.sqrt_add_eq 13 (by norm_num)]
  have s24 : A002024 24 = 7 := by
    rw [A002024, show 8 * 24 = 13 * 13 + 23 from rfl, Nat.sqrt_add_eq 13 (by norm_num)]
  have s25 : A002024 25 = 7 := by
    rw [A002024, show 8 * 25 = 14 * 14 + 4 from rfl, Nat.sqrt_add_eq 14 (by norm_num)]
  have s26 : A002024 26 = 7 := by
    rw [A002024, show 8 * 26 = 14 * 14 + 12 from rfl, Nat.sqrt_add_eq 14 (by norm_num)]
  have s27 : A002024 27 = 7 := by
    rw [A002024, show 8 * 27 = 14 * 14 + 20 from rfl, Nat.sqrt_add_eq 14 (by norm_num)]
  have s28 : A002024 28 = 7 := by
    rw [A002024, show 8 * 28 = 14 * 14 + 28 from rfl, Nat.sqrt_add_eq 14 (by norm_num)]
  have s29 : A002024 29 = 8 := by
    rw [A002024, show 8 * 29 = 15 * 15 + 7 from rfl, Nat.sqrt_add_eq 15 (by norm_num)]
  have s30 : A002024 30 = 8 := by
    rw [A002024, show 8 * 30 = 15 * 15 + 15 from rfl, Nat.sqrt_add_eq 15 (by norm_num)]
  have s31 : A002024 31 = 8 := by
    rw [A002024, show 8 * 31 = 15 * 15 + 23 from rfl, Nat.sqrt_add_eq 15 (by norm_num)]
  have s32 : A002024 32 = 8 := by
    rw [A002024, show 8 * 32 = 16 * 16 + 0 from rfl, Nat.sqrt_add_eq 16 (by norm_num)]
  have s33 : A002024 33 = 8 := by
    rw [A002024, show 8 * 33 = 16 * 16 + 8 from rfl, Nat.sqrt_add_eq 16 (by norm_num)]
  have s34 : A002024 34 = 8 := by
    rw [A002024, show 8 * 34 = 16 * 16 + 16 from rfl, Nat.sqrt_add_eq 16 (by norm_num)]
  have s35 : A002024 35 = 8 := by
    rw [A002024, show 8 * 35 = 16 * 16 + 24 from rfl, Nat.sqrt_add_eq 16 (by norm_num)]
  have s36 : A002024 36 = 8 := by
    rw [A002024, show 8 * 36 = 16 * 16 + 32 from rfl, Nat.sqrt_add_eq 16 (by norm_num)]
  have s37 : A002024 37 = 9 := by
    rw [A002024, show 8 * 37 = 17 * 17 + 7 from rfl, Nat.sqrt_add_eq 17 (by norm_num)]
  have s38 : A002024 38 = 9 := by
    rw [A002024, show 8 * 38 = 17 * 17 + 15 from rfl, Nat.sqrt_add_eq 17 (by norm_num)]
  have s39 : A002024 39 = 9 := by
    rw [A002024, show 8 * 39 = 17 * 17 + 23 from rfl, Nat.sqrt_add_eq 17 (by norm_num)]
  have s40 : A002024 40 = 9 := by
    rw [A002024, show 8 * 40 = 17 * 17 + 31 from rfl, Nat.sqrt_add_eq 17 (by norm_num)]
  have s41 : A002024 41 = 9 := by
    rw [A002024, show 8 * 41 = 18 * 18 + 4 from rfl, Nat.sqrt_add_eq 18 (by norm_num)]
  have s42 : A002024 42 = 9 := by
    rw [A002024, show 8 * 42 = 18 * 18 + 12 from rfl, Nat.sqrt_add_eq 18 (by norm_num)]
  have s43 : A002024 43 = 9 := by
    rw [A002024, show 8 * 43 = 18 * 18 + 20 from rfl, Nat.sqrt_add_eq 18 (by norm_num)]
  have s44 : A002024 44 = 9 := by
    rw [A002024, show 8 * 44 = 18 * 18 + 28 from rfl, Nat.sqrt_add_eq 18 (by norm_num)]
  have s45 : A002024 45 = 9 := by
    rw [A002024, show 8 * 45 = 18 * 18 + 36 from rfl, Nat.sqrt_add_eq 18 (by norm_num)]
  have s46 : A002024 46 = 10 := by
    rw [A002024, show 8 * 46 = 19 * 19 + 7 from rfl, Nat.sqrt_add_eq 19 (by norm_num)]
  have s47 : A002024 47 = 10 := by
    rw [A002024, show 8 * 47 = 19 * 19 + 15 from rfl, Nat.sqrt_add_eq 19 (by norm_num)]
  have s48 : A002024 48 = 10 := by
    rw [A002024, show 8 * 48 = 19 * 19 + 23 from rfl, Nat.sqrt_add_eq 19 (by norm_num)]
  have s49 : A002024 49 = 10 := by
    rw [A002024, show 8 * 49 = 19 * 19 + 31 from rfl, Nat.sqrt_add_eq 19 (by norm_num)]
  have s50 : A002024 50 = 10 := by
    rw [A002024, show 8 * 50 = 20 * 20 + 0 from rfl, Nat.sqrt_add_eq 20 (by norm_num)]
  have s51 : A002024 51 = 10 := by
    rw [A002024, show 8 * 51 = 20 * 20 + 8 from rfl, Nat.sqrt_add_eq 20 (by norm_num)]
  have s52 : A002024 52 = 10 := by
    rw [A002024, show 8 * 52 = 20 * 20 + 16 from rfl, Nat.sqrt_add_eq 20 (by norm_num)]
  have s53 : A002024 53 = 10 := by
    rw [A002024, show 8 * 53 = 20 * 20 + 24 from rfl, Nat.sqrt_add_eq 20 (by norm_num)]
  have s54 : A002024 54 = 10 := by
    rw [A002024, show 8 * 54 = 20 * 20 + 32 from rfl, Nat.sqrt_add_eq 20 (by norm_num)]
  have s55 : A002024 55 = 10 := by
    rw [A002024, show 8 * 55 = 20 * 20 + 40 from rfl, Nat.sqrt_add_eq 20 (by norm_num)]
  have s56 : A002024 56 = 11 := by
    rw [A002024, show 8 * 56 = 21 * 21 + 7 from rfl, Nat.sqrt_add_eq 21 (by norm_num)]
  have s57 : A002024 57 = 11 := by
    rw [A002024, show 8 * 57 = 21 * 21 + 15 from rfl, Nat.sqrt_add_eq 21 (by norm_num)]
  have s58 : A002024 58 = 11 := by
    rw [A002024, show 8 * 58 = 21 * 21 + 23 from rfl, Nat.sqrt_add_eq 21 (by norm_num)]
  have s59 : A002024 59 = 11 := by
    rw [A002024, show 8 * 59 = 21 * 21 + 31 from rfl, Nat.sqrt_add_eq 21 (by norm_num)]
  have s60 : A002024 60 = 11 := by
    rw [A002024, show 8 * 60 = 21 * 21 + 39 from rfl, Nat.sqrt_add_eq 21 (by norm_num)]
  have s61 : A002024 61 = 11 := by
    rw [A002024, show 8 * 61 = 22 * 22 + 4 from rfl, Nat.sqrt_add_eq 22 (by norm_num)]
  have s62 : A002024 62 = 11 := by
    rw [A002024, show 8 * 62 = 22 * 22 + 12 from rfl, Nat.sqrt_add_eq 22 (by norm_num)]
  have s63 : A002024 63 = 11 := by
    rw [A002024, show 8 * 63 = 22 * 22 + 20 from rfl, Nat.sqrt_add_eq 22 (by norm_num)]
  have s64 : A002024 64 = 11 := by
    rw [A002024, show 8 * 64 = 22 * 22 + 28 from rfl, Nat.sqrt_add_eq 22 (by norm_num)]
  have s65 : A002024 65 = 11 := by
    rw [A002024, show 8 * 65 = 22 * 22 + 36 from rfl, Nat.sqrt_add_eq 22 (by norm_num)]
  have s66 : A002024 66 = 11 := by
    rw [A002024, show 8 * 66 = 22 * 22 + 44 from rfl, Nat.sqrt_add_eq 22 (by norm_num)]
  have s67 : A002024 67 = 12 := by
    rw [A002024, show 8 * 67 = 23 * 23 + 7 from rfl, Nat.sqrt_add_eq 23 (by norm_num)]
  have s68 : A002024 68 = 12 := by
    rw [A002024, show 8 * 68 = 23 * 23 + 15 from rfl, Nat.sqrt_add_eq 23 (by norm_num)]
  have s69 : A002024 69 = 12 := by
    rw [A002024, show 8 * 69 = 23 * 23 + 23 from rfl, Nat.sqrt_add_eq 23 (by norm_num)]
  have s70 : A002024 70 = 12 := by
    rw [A002024, show 8 * 70 = 23 * 23 + 31 from rfl, Nat.sqrt_add_eq 23 (by norm_num)]
  have s71 : A002024 71 = 12 := by
    rw [A002024, show 8 * 71 = 23 * 23 + 39 from rfl, Nat.sqrt_add_eq 23 (by norm_num)]
  have s72 : A002024 72 = 12 := by
    rw [A002024, show 8 * 72 = 24 * 24 + 0 from rfl, Nat.sqrt_add_eq 24 (by norm_num)]
  have s73 : A002024 73 = 12 := by
    rw [A002024, show 8 * 73 = 24 * 24 + 8 from rfl, Nat.sqrt_add_eq 24 (by norm_num)]
  have s74 : A002024 74 = 12 := by
    rw [A002024, show 8 * 74 = 24 * 24 + 16 from rfl, Nat.sqrt_add_eq 24 (by norm_num)]
  have s75 : A002024 75 = 12 := by
    rw [A002024, show 8 * 75 = 24 * 24 + 24 from rfl, Nat.sqrt_add_eq 24 (by norm_num)]
  have s76 : A002024 76 = 12 := by
    rw [A002024, show 8 * 76 = 24 * 24 + 32 from rfl, Nat.sqrt_add_eq 24 (by norm_num)]
  have s77 : A002024 77 = 12 := by
    rw [A002024, show 8 * 77 = 24 * 24 + 40 from rfl, Nat.sqrt_add_eq 24 (by norm_num)]
  have s78 : A002024 78 = 12 := by
    rw [A002024, show 8 * 78 = 24 * 24 + 48 from rfl, Nat.sqrt_add_eq 24 (by norm_num)]
  have s79 : A002024 79 = 13 := by
    rw [A002024, show 8 * 79 = 25 * 25 + 7 from rfl, Nat.sqrt_add_eq 25 (by norm_num)]
  have s80 : A002024 80 = 13 := by
    rw [A002024, show 8 * 80 = 25 * 25 + 15 from rfl, Nat.sqrt_add_eq 25 (by norm_num)]
  have s81 : A002024 81 = 13 := by
    rw [A002024, show 8 * 81 = 25 * 25 + 23 from rfl, Nat.sqrt_add_eq 25 (by norm_num)]
  have s82 : A002024 82 = 13 := by
    rw [A002024, show 8 * 82 = 25 * 25 + 31 from rfl, Nat.sqrt_add_eq 25 (by norm_num)]
  have s83 : A002024 83 = 13 := by
    rw [A002024, show 8 * 83 = 25 * 25 + 39 from rfl, Nat.sqrt_add_eq 25 (by norm_num)]
  have s84 : A002024 84 = 13 := by
    rw [A002024, show 8 * 84 = 25 * 25 + 47 from rfl, Nat.sqrt_add_eq 25 (by norm_num)]
  have s85 : A002024 85 = 13 := by
    rw [A002024, show 8 * 85 = 26 * 26 + 4 from rfl, Nat.sqrt_add_eq 26 (by norm_num)]
  have s86 : A002024 86 = 13 := by
    rw [A002024, show 8 * 86 = 26 * 26 + 12 from rfl, Nat.sqrt_add_eq 26 (by norm_num)]
  have s87 : A002024 87 = 13 := by
    rw [A002024, show 8 * 87 = 26 * 26 + 20 from rfl, Nat.sqrt_add_eq 26 (by norm_num)]
  have s88 : A002024 88 = 13 := by
    rw [A002024, show 8 * 88 = 26 * 26 + 28 from rfl, Nat.sqrt_add_eq 26 (by norm_num)]
  have s89 : A002024 89 = 13 := by
    rw [A002024, show 8 * 89 = 26 * 26 + 36 from rfl, Nat.sqrt_add_eq 26 (by norm_num)]
  have s90 : A002024 90 = 13 := by
    rw [A002024, show 8 * 90 = 26 * 26 + 44 from rfl, Nat.sqrt_add_eq 26 (by norm_num)]
  have s91 : A002024 91 = 13 := by
    rw [A002024, show 8 * 91 = 26 * 26 + 52 from rfl, Nat.sqrt_add_eq 26 (by norm_num)]
  have s92 : A002024 92 = 14 := by
    rw [A002024, show 8 * 92 = 27 * 27 + 7 from rfl, Nat.sqrt_add_eq 27 (by norm_num)]
  have s93 : A002024 93 = 14 := by
    rw [A002024, show 8 * 93 = 27 * 27 + 15 from rfl, Nat.sqrt_add_eq 27 (by norm_num)]
  have s94 : A002024 94 = 14 := by
    rw [A002024, show 8 * 94 = 27 * 27 + 23 from rfl, Nat.sqrt_add_eq 27 (by norm_num)]
  have s95 : A002024 95 = 14 := by
    rw [A002024, show 8 * 95 = 27 * 27 + 31 from rfl, Nat.sqrt_add_eq 27 (by norm_num)]
  have s96 : A002024 96 = 14 := by
    rw [A002024, show 8 * 96 = 27 * 27 + 39 from rfl, Nat.sqrt_add_eq 27 (by norm_num)]
  have s97 : A002024 97 = 14 := by
    rw [A002024, show 8 * 97 = 27 * 27 + 47 from rfl, Nat.sqrt_add_eq 27 (by norm_num)]
  have s98 : A002024 98 = 14 := by
    rw [A002024, show 8 * 98 = 28 * 28 + 0 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s99 : A002024 99 = 14 := by
    rw [A002024, show 8 * 99 = 28 * 28 + 8 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s100 : A002024 100 = 14 := by
    rw [A002024, show 8 * 100 = 28 * 28 + 16 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s101 : A002024 101 = 14 := by
    rw [A002024, show 8 * 101 = 28 * 28 + 24 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s102 : A002024 102 = 14 := by
    rw [A002024, show 8 * 102 = 28 * 28 + 32 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s103 : A002024 103 = 14 := by
    rw [A002024, show 8 * 103 = 28 * 28 + 40 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s104 : A002024 104 = 14 := by
    rw [A002024, show 8 * 104 = 28 * 28 + 48 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s105 : A002024 105 = 14 := by
    rw [A002024, show 8 * 105 = 28 * 28 + 56 from rfl, Nat.sqrt_add_eq 28 (by norm_num)]
  have s106 : A002024 106 = 15 := by
    rw [A002024, show 8 * 106 = 29 * 29 + 7 from rfl, Nat.sqrt_add_eq 29 (by norm_num)]
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [h109, show (109 : ℕ) - 3 = 106 from rfl, s106]
    decide
  · rintro n ⟨hn3, hne⟩
    by_contra hlt
    have hlt2 : n < 109 := by omega
    apply hne
    interval_cases n
    · rw [h4, show (4 : ℕ) - 3 = 1 from rfl, s1]
    · rw [h5, show (5 : ℕ) - 3 = 2 from rfl, s2]
    · rw [h6, show (6 : ℕ) - 3 = 3 from rfl, s3]
    · rw [h7, show (7 : ℕ) - 3 = 4 from rfl, s4]
    · rw [h8, show (8 : ℕ) - 3 = 5 from rfl, s5]
    · rw [h9, show (9 : ℕ) - 3 = 6 from rfl, s6]
    · rw [h10, show (10 : ℕ) - 3 = 7 from rfl, s7]
    · rw [h11, show (11 : ℕ) - 3 = 8 from rfl, s8]
    · rw [h12, show (12 : ℕ) - 3 = 9 from rfl, s9]
    · rw [h13, show (13 : ℕ) - 3 = 10 from rfl, s10]
    · rw [h14, show (14 : ℕ) - 3 = 11 from rfl, s11]
    · rw [h15, show (15 : ℕ) - 3 = 12 from rfl, s12]
    · rw [h16, show (16 : ℕ) - 3 = 13 from rfl, s13]
    · rw [h17, show (17 : ℕ) - 3 = 14 from rfl, s14]
    · rw [h18, show (18 : ℕ) - 3 = 15 from rfl, s15]
    · rw [h19, show (19 : ℕ) - 3 = 16 from rfl, s16]
    · rw [h20, show (20 : ℕ) - 3 = 17 from rfl, s17]
    · rw [h21, show (21 : ℕ) - 3 = 18 from rfl, s18]
    · rw [h22, show (22 : ℕ) - 3 = 19 from rfl, s19]
    · rw [h23, show (23 : ℕ) - 3 = 20 from rfl, s20]
    · rw [h24, show (24 : ℕ) - 3 = 21 from rfl, s21]
    · rw [h25, show (25 : ℕ) - 3 = 22 from rfl, s22]
    · rw [h26, show (26 : ℕ) - 3 = 23 from rfl, s23]
    · rw [h27, show (27 : ℕ) - 3 = 24 from rfl, s24]
    · rw [h28, show (28 : ℕ) - 3 = 25 from rfl, s25]
    · rw [h29, show (29 : ℕ) - 3 = 26 from rfl, s26]
    · rw [h30, show (30 : ℕ) - 3 = 27 from rfl, s27]
    · rw [h31, show (31 : ℕ) - 3 = 28 from rfl, s28]
    · rw [h32, show (32 : ℕ) - 3 = 29 from rfl, s29]
    · rw [h33, show (33 : ℕ) - 3 = 30 from rfl, s30]
    · rw [h34, show (34 : ℕ) - 3 = 31 from rfl, s31]
    · rw [h35, show (35 : ℕ) - 3 = 32 from rfl, s32]
    · rw [h36, show (36 : ℕ) - 3 = 33 from rfl, s33]
    · rw [h37, show (37 : ℕ) - 3 = 34 from rfl, s34]
    · rw [h38, show (38 : ℕ) - 3 = 35 from rfl, s35]
    · rw [h39, show (39 : ℕ) - 3 = 36 from rfl, s36]
    · rw [h40, show (40 : ℕ) - 3 = 37 from rfl, s37]
    · rw [h41, show (41 : ℕ) - 3 = 38 from rfl, s38]
    · rw [h42, show (42 : ℕ) - 3 = 39 from rfl, s39]
    · rw [h43, show (43 : ℕ) - 3 = 40 from rfl, s40]
    · rw [h44, show (44 : ℕ) - 3 = 41 from rfl, s41]
    · rw [h45, show (45 : ℕ) - 3 = 42 from rfl, s42]
    · rw [h46, show (46 : ℕ) - 3 = 43 from rfl, s43]
    · rw [h47, show (47 : ℕ) - 3 = 44 from rfl, s44]
    · rw [h48, show (48 : ℕ) - 3 = 45 from rfl, s45]
    · rw [h49, show (49 : ℕ) - 3 = 46 from rfl, s46]
    · rw [h50, show (50 : ℕ) - 3 = 47 from rfl, s47]
    · rw [h51, show (51 : ℕ) - 3 = 48 from rfl, s48]
    · rw [h52, show (52 : ℕ) - 3 = 49 from rfl, s49]
    · rw [h53, show (53 : ℕ) - 3 = 50 from rfl, s50]
    · rw [h54, show (54 : ℕ) - 3 = 51 from rfl, s51]
    · rw [h55, show (55 : ℕ) - 3 = 52 from rfl, s52]
    · rw [h56, show (56 : ℕ) - 3 = 53 from rfl, s53]
    · rw [h57, show (57 : ℕ) - 3 = 54 from rfl, s54]
    · rw [h58, show (58 : ℕ) - 3 = 55 from rfl, s55]
    · rw [h59, show (59 : ℕ) - 3 = 56 from rfl, s56]
    · rw [h60, show (60 : ℕ) - 3 = 57 from rfl, s57]
    · rw [h61, show (61 : ℕ) - 3 = 58 from rfl, s58]
    · rw [h62, show (62 : ℕ) - 3 = 59 from rfl, s59]
    · rw [h63, show (63 : ℕ) - 3 = 60 from rfl, s60]
    · rw [h64, show (64 : ℕ) - 3 = 61 from rfl, s61]
    · rw [h65, show (65 : ℕ) - 3 = 62 from rfl, s62]
    · rw [h66, show (66 : ℕ) - 3 = 63 from rfl, s63]
    · rw [h67, show (67 : ℕ) - 3 = 64 from rfl, s64]
    · rw [h68, show (68 : ℕ) - 3 = 65 from rfl, s65]
    · rw [h69, show (69 : ℕ) - 3 = 66 from rfl, s66]
    · rw [h70, show (70 : ℕ) - 3 = 67 from rfl, s67]
    · rw [h71, show (71 : ℕ) - 3 = 68 from rfl, s68]
    · rw [h72, show (72 : ℕ) - 3 = 69 from rfl, s69]
    · rw [h73, show (73 : ℕ) - 3 = 70 from rfl, s70]
    · rw [h74, show (74 : ℕ) - 3 = 71 from rfl, s71]
    · rw [h75, show (75 : ℕ) - 3 = 72 from rfl, s72]
    · rw [h76, show (76 : ℕ) - 3 = 73 from rfl, s73]
    · rw [h77, show (77 : ℕ) - 3 = 74 from rfl, s74]
    · rw [h78, show (78 : ℕ) - 3 = 75 from rfl, s75]
    · rw [h79, show (79 : ℕ) - 3 = 76 from rfl, s76]
    · rw [h80, show (80 : ℕ) - 3 = 77 from rfl, s77]
    · rw [h81, show (81 : ℕ) - 3 = 78 from rfl, s78]
    · rw [h82, show (82 : ℕ) - 3 = 79 from rfl, s79]
    · rw [h83, show (83 : ℕ) - 3 = 80 from rfl, s80]
    · rw [h84, show (84 : ℕ) - 3 = 81 from rfl, s81]
    · rw [h85, show (85 : ℕ) - 3 = 82 from rfl, s82]
    · rw [h86, show (86 : ℕ) - 3 = 83 from rfl, s83]
    · rw [h87, show (87 : ℕ) - 3 = 84 from rfl, s84]
    · rw [h88, show (88 : ℕ) - 3 = 85 from rfl, s85]
    · rw [h89, show (89 : ℕ) - 3 = 86 from rfl, s86]
    · rw [h90, show (90 : ℕ) - 3 = 87 from rfl, s87]
    · rw [h91, show (91 : ℕ) - 3 = 88 from rfl, s88]
    · rw [h92, show (92 : ℕ) - 3 = 89 from rfl, s89]
    · rw [h93, show (93 : ℕ) - 3 = 90 from rfl, s90]
    · rw [h94, show (94 : ℕ) - 3 = 91 from rfl, s91]
    · rw [h95, show (95 : ℕ) - 3 = 92 from rfl, s92]
    · rw [h96, show (96 : ℕ) - 3 = 93 from rfl, s93]
    · rw [h97, show (97 : ℕ) - 3 = 94 from rfl, s94]
    · rw [h98, show (98 : ℕ) - 3 = 95 from rfl, s95]
    · rw [h99, show (99 : ℕ) - 3 = 96 from rfl, s96]
    · rw [h100, show (100 : ℕ) - 3 = 97 from rfl, s97]
    · rw [h101, show (101 : ℕ) - 3 = 98 from rfl, s98]
    · rw [h102, show (102 : ℕ) - 3 = 99 from rfl, s99]
    · rw [h103, show (103 : ℕ) - 3 = 100 from rfl, s100]
    · rw [h104, show (104 : ℕ) - 3 = 101 from rfl, s101]
    · rw [h105, show (105 : ℕ) - 3 = 102 from rfl, s102]
    · rw [h106, show (106 : ℕ) - 3 = 103 from rfl, s103]
    · rw [h107, show (107 : ℕ) - 3 = 104 from rfl, s104]
    · rw [h108, show (108 : ℕ) - 3 = 105 from rfl, s105]
