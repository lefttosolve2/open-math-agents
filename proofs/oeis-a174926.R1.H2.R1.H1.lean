import OMAReductions.R_oeis_a174926_R1_H2_R1

/-! A list of prime witnesses and their square-digit padding. -/

namespace A174926Finite

open OMA.S_oeis_a174926

private def validPadding (digits : List ℕ) : Bool :=
  digits.all (fun d => d == 0 || d == 1 || d == 4 || d == 9)

private theorem padding_sound (digits : List ℕ) (h : validPadding digits = true)
    (d : ℕ) (hd : d ∈ digits) : isSquareDigit d := by
  have hv := List.all_eq_true.mp h d hd
  simpa only [isSquareDigit, Bool.or_eq_true, beq_iff_eq, or_assoc] using hv

private theorem witness (n p : ℕ) (before after : List ℕ)
    (hp : p.Prime)
    (hd : decimalDigits p = before ++ decimalDigits (n ^ 2) ++ after)
    (hb : validPadding before = true) (ha : validPadding after = true) :
    ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n := by
  exact ⟨p, hp, before, after, hd, padding_sound before hb, padding_sound after ha⟩


private theorem at6 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 6 :=
  witness 6 1361 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at7 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 7 :=
  witness 7 149 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at8 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 8 :=
  witness 8 641 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at9 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 9 :=
  witness 9 181 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at10 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 10 :=
  witness 10 1009 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at11 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 11 :=
  witness 11 12101 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at12 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 12 :=
  witness 12 14401 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at13 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 13 :=
  witness 13 1699 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at14 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 14 :=
  witness 14 11969 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at15 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 15 :=
  witness 15 2251 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at16 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 16 :=
  witness 16 12569 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at17 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 17 :=
  witness 17 1289 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at18 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 18 :=
  witness 18 13241 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at19 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 19 :=
  witness 19 1361 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at20 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 20 :=
  witness 20 4001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at21 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 21 :=
  witness 21 4441 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at22 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 22 :=
  witness 22 48409 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at23 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 23 :=
  witness 23 10529 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at24 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 24 :=
  witness 24 15761 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at25 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 25 :=
  witness 25 62501 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at26 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 26 :=
  witness 26 6761 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at27 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 27 :=
  witness 27 4729 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at28 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 28 :=
  witness 28 7841 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at29 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 29 :=
  witness 29 8419 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at30 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 30 :=
  witness 30 9001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at31 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 31 :=
  witness 31 9619 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at32 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 32 :=
  witness 32 102409 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at33 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 33 :=
  witness 33 10891 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at34 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 34 :=
  witness 34 115601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at35 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 35 :=
  witness 35 12251 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at36 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 36 :=
  witness 36 129641 [] [4, 1] (by norm_num) (by decide) rfl rfl

private theorem at37 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 37 :=
  witness 37 11369 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at38 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 38 :=
  witness 38 14449 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at39 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 39 :=
  witness 39 41521 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at40 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 40 :=
  witness 40 16001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at41 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 41 :=
  witness 41 11681 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at42 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 42 :=
  witness 42 176401 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at43 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 43 :=
  witness 43 41849 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at44 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 44 :=
  witness 44 193601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at45 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 45 :=
  witness 45 202519 [] [1, 9] (by norm_num) (by decide) rfl rfl

private theorem at46 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 46 :=
  witness 46 21169 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at47 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 47 :=
  witness 47 22091 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at48 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 48 :=
  witness 48 23041 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at49 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 49 :=
  witness 49 12401 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at50 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 50 :=
  witness 50 250049 [] [4, 9] (by norm_num) (by decide) rfl rfl

private theorem at51 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 51 :=
  witness 51 12601 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at52 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 52 :=
  witness 52 927049 [9] [9] (by norm_num) (by decide) rfl rfl

private theorem at53 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 53 :=
  witness 53 12809 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at54 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 54 :=
  witness 54 129169 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at55 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 55 :=
  witness 55 30259 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at56 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 56 :=
  witness 56 313619 [] [1, 9] (by norm_num) (by decide) rfl rfl

private theorem at57 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 57 :=
  witness 57 13249 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at58 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 58 :=
  witness 58 33641 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at59 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 59 :=
  witness 59 34819 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at60 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 60 :=
  witness 60 360049 [] [4, 9] (by norm_num) (by decide) rfl rfl

private theorem at61 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 61 :=
  witness 61 13721 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at62 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 62 :=
  witness 62 38449 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at63 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 63 :=
  witness 63 43969 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at64 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 64 :=
  witness 64 40961 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at65 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 65 :=
  witness 65 422549 [] [4, 9] (by norm_num) (by decide) rfl rfl

private theorem at66 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 66 :=
  witness 66 143569 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at67 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 67 :=
  witness 67 14489 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at68 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 68 :=
  witness 68 146249 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at69 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 69 :=
  witness 69 104761 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at70 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 70 :=
  witness 70 49009 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at71 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 71 :=
  witness 71 50411 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at72 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 72 :=
  witness 72 151841 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at73 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 73 :=
  witness 73 15329 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at74 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 74 :=
  witness 74 154769 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at75 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 75 :=
  witness 75 156259 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at76 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 76 :=
  witness 76 157769 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at77 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 77 :=
  witness 77 95929 [9] [] (by norm_num) (by decide) rfl rfl

private theorem at78 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 78 :=
  witness 78 160841 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at79 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 79 :=
  witness 79 162419 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at80 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 80 :=
  witness 80 640009 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at81 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 81 :=
  witness 81 16561 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at82 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 82 :=
  witness 82 167249 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at83 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 83 :=
  witness 83 16889 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at84 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 84 :=
  witness 84 970561 [9] [1] (by norm_num) (by decide) rfl rfl

private theorem at85 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 85 :=
  witness 85 72251 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at86 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 86 :=
  witness 86 73961 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at87 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 87 :=
  witness 87 17569 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at88 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 88 :=
  witness 88 774491 [] [9, 1] (by norm_num) (by decide) rfl rfl

private theorem at89 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 89 :=
  witness 89 17921 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at90 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 90 :=
  witness 90 81001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at91 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 91 :=
  witness 91 48281 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at92 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 92 :=
  witness 92 84649 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at93 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 93 :=
  witness 93 48649 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at94 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 94 :=
  witness 94 188369 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at95 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 95 :=
  witness 95 902501 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at96 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 96 :=
  witness 96 192161 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at97 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 97 :=
  witness 97 49409 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at98 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 98 :=
  witness 98 960419 [] [1, 9] (by norm_num) (by decide) rfl rfl

private theorem at99 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 99 :=
  witness 99 19801 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at100 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 100 :=
  witness 100 1000099 [] [9, 9] (by norm_num) (by decide) rfl rfl

private theorem at101 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 101 :=
  witness 101 102019 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at102 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 102 :=
  witness 102 1040411 [] [1, 1] (by norm_num) (by decide) rfl rfl

private theorem at103 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 103 :=
  witness 103 110609 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at104 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 104 :=
  witness 104 108161 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at105 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 105 :=
  witness 105 110251 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at106 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 106 :=
  witness 106 112361 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at107 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 107 :=
  witness 107 411449 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at108 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 108 :=
  witness 108 1116641 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at109 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 109 :=
  witness 109 118819 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at110 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 110 :=
  witness 110 121001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at111 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 111 :=
  witness 111 1012321 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at112 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 112 :=
  witness 112 125441 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at113 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 113 :=
  witness 113 127691 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at114 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 114 :=
  witness 114 1299601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at115 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 115 :=
  witness 115 1132259 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at116 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 116 :=
  witness 116 1345649 [] [4, 9] (by norm_num) (by decide) rfl rfl

private theorem at117 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 117 :=
  witness 117 413689 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at118 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 118 :=
  witness 118 139241 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at119 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 119 :=
  witness 119 114161 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at120 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 120 :=
  witness 120 1144001 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at121 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 121 :=
  witness 121 114641 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at122 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 122 :=
  witness 122 1488419 [] [1, 9] (by norm_num) (by decide) rfl rfl

private theorem at123 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 123 :=
  witness 123 9115129 [9, 1] [] (by norm_num) (by decide) rfl rfl

private theorem at124 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 124 :=
  witness 124 1153769 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at125 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 125 :=
  witness 125 156259 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at126 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 126 :=
  witness 126 158761 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at127 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 127 :=
  witness 127 916129 [9] [] (by norm_num) (by decide) rfl rfl

private theorem at128 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 128 :=
  witness 128 163841 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at129 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 129 :=
  witness 129 1016641 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at130 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 130 :=
  witness 130 169009 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at131 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 131 :=
  witness 131 417161 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at132 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 132 :=
  witness 132 174241 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at133 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 133 :=
  witness 133 176899 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at134 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 134 :=
  witness 134 1179569 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at135 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 135 :=
  witness 135 1822501 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at136 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 136 :=
  witness 136 184969 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at137 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 137 :=
  witness 137 187699 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at138 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 138 :=
  witness 138 11904401 [1] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at139 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 139 :=
  witness 139 119321 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at140 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 140 :=
  witness 140 1960009 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at141 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 141 :=
  witness 141 119881 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at142 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 142 :=
  witness 142 2016401 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at143 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 143 :=
  witness 143 2044901 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at144 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 144 :=
  witness 144 2073601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at145 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 145 :=
  witness 145 1210259 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at146 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 146 :=
  witness 146 2131601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at147 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 147 :=
  witness 147 121609 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at148 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 148 :=
  witness 148 219041 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at149 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 149 :=
  witness 149 122201 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at150 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 150 :=
  witness 150 1225009 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at151 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 151 :=
  witness 151 2280191 [] [9, 1] (by norm_num) (by decide) rfl rfl

private theorem at152 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 152 :=
  witness 152 231041 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at153 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 153 :=
  witness 153 1023409 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at154 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 154 :=
  witness 154 237161 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at155 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 155 :=
  witness 155 240259 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at156 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 156 :=
  witness 156 1243369 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at157 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 157 :=
  witness 157 1246499 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at158 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 158 :=
  witness 158 2496401 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at159 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 159 :=
  witness 159 425281 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at160 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 160 :=
  witness 160 1256009 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at161 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 161 :=
  witness 161 125921 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at162 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 162 :=
  witness 162 1262441 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at163 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 163 :=
  witness 163 1926569 [1, 9] [] (by norm_num) (by decide) rfl rfl

private theorem at164 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 164 :=
  witness 164 268969 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at165 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 165 :=
  witness 165 2722541 [] [4, 1] (by norm_num) (by decide) rfl rfl

private theorem at166 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 166 :=
  witness 166 1275569 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at167 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 167 :=
  witness 167 278891 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at168 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 168 :=
  witness 168 282241 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at169 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 169 :=
  witness 169 285611 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at170 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 170 :=
  witness 170 289001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at171 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 171 :=
  witness 171 429241 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at172 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 172 :=
  witness 172 1295849 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at173 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 173 :=
  witness 173 429929 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at174 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 174 :=
  witness 174 4302761 [4] [1] (by norm_num) (by decide) rfl rfl

private theorem at175 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 175 :=
  witness 175 306259 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at176 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 176 :=
  witness 176 309769 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at177 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 177 :=
  witness 177 431329 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at178 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 178 :=
  witness 178 3168449 [] [4, 9] (by norm_num) (by decide) rfl rfl

private theorem at179 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 179 :=
  witness 179 3204101 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at180 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 180 :=
  witness 180 3240019 [] [1, 9] (by norm_num) (by decide) rfl rfl

private theorem at181 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 181 :=
  witness 181 132761 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at182 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 182 :=
  witness 182 331241 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at183 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 183 :=
  witness 183 334891 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at184 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 184 :=
  witness 184 3385609 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at185 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 185 :=
  witness 185 1342259 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at186 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 186 :=
  witness 186 3459601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at187 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 187 :=
  witness 187 1934969 [1, 9] [] (by norm_num) (by decide) rfl rfl

private theorem at188 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 188 :=
  witness 188 1353449 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at189 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 189 :=
  witness 189 135721 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at190 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 190 :=
  witness 190 361001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at191 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 191 :=
  witness 191 136481 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at192 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 192 :=
  witness 192 3686401 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at193 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 193 :=
  witness 193 1037249 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at194 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 194 :=
  witness 194 3763601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at195 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 195 :=
  witness 195 380251 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at196 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 196 :=
  witness 196 3841619 [] [1, 9] (by norm_num) (by decide) rfl rfl

private theorem at197 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 197 :=
  witness 197 388099 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at198 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 198 :=
  witness 198 3920401 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at199 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 199 :=
  witness 199 439601 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at200 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 200 :=
  witness 200 400009 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at201 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 201 :=
  witness 201 140401 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at202 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 202 :=
  witness 202 408041 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at203 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 203 :=
  witness 203 141209 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at204 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 204 :=
  witness 204 1416161 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at205 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 205 :=
  witness 205 1420259 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at206 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 206 :=
  witness 206 1424369 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at207 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 207 :=
  witness 207 1042849 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at208 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 208 :=
  witness 208 1432649 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at209 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 209 :=
  witness 209 436811 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at210 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 210 :=
  witness 210 1441001 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at211 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 211 :=
  witness 211 944521 [9] [] (by norm_num) (by decide) rfl rfl

private theorem at212 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 212 :=
  witness 212 449441 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at213 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 213 :=
  witness 213 1145369 [1, 1] [] (by norm_num) (by decide) rfl rfl

private theorem at214 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 214 :=
  witness 214 1457969 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at215 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 215 :=
  witness 215 4622509 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at216 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 216 :=
  witness 216 466561 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at217 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 217 :=
  witness 217 147089 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at218 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 218 :=
  witness 218 4752409 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at219 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 219 :=
  witness 219 447961 [4] [] (by norm_num) (by decide) rfl rfl

private theorem at220 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 220 :=
  witness 220 1484009 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at221 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 221 :=
  witness 221 488419 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at222 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 222 :=
  witness 222 4928491 [] [9, 1] (by norm_num) (by decide) rfl rfl

private theorem at223 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 223 :=
  witness 223 149729 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at224 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 224 :=
  witness 224 501769 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at225 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 225 :=
  witness 225 506251 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at226 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 226 :=
  witness 226 5107601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at227 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 227 :=
  witness 227 1951529 [1, 9] [] (by norm_num) (by decide) rfl rfl

private theorem at228 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 228 :=
  witness 228 5198441 [] [4, 1] (by norm_num) (by decide) rfl rfl

private theorem at229 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 229 :=
  witness 229 152441 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at230 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 230 :=
  witness 230 1529009 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at231 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 231 :=
  witness 231 1053361 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at232 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 232 :=
  witness 232 538249 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at233 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 233 :=
  witness 233 542891 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at234 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 234 :=
  witness 234 4547561 [4] [1] (by norm_num) (by decide) rfl rfl

private theorem at235 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 235 :=
  witness 235 552259 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at236 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 236 :=
  witness 236 5569601 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at237 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 237 :=
  witness 237 1056169 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at238 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 238 :=
  witness 238 566441 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at239 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 239 :=
  witness 239 571211 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at240 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 240 :=
  witness 240 576001 [] [1] (by norm_num) (by decide) rfl rfl

private theorem at241 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 241 :=
  witness 241 4058081 [4, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at242 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 242 :=
  witness 242 5856401 [] [0, 1] (by norm_num) (by decide) rfl rfl

private theorem at243 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 243 :=
  witness 243 1159049 [1, 1] [] (by norm_num) (by decide) rfl rfl

private theorem at244 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 244 :=
  witness 244 1595369 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at245 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 245 :=
  witness 245 1600259 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at246 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 246 :=
  witness 246 1605169 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at247 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 247 :=
  witness 247 161009 [1] [] (by norm_num) (by decide) rfl rfl

private theorem at248 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 248 :=
  witness 248 1615049 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at249 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 249 :=
  witness 249 1062001 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at250 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 250 :=
  witness 250 6250009 [] [0, 9] (by norm_num) (by decide) rfl rfl

private theorem at251 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 251 :=
  witness 251 1063001 [1, 0] [] (by norm_num) (by decide) rfl rfl

private theorem at252 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 252 :=
  witness 252 1635041 [1] [1] (by norm_num) (by decide) rfl rfl

private theorem at253 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 253 :=
  witness 253 640099 [] [9] (by norm_num) (by decide) rfl rfl

private theorem at254 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 254 :=
  witness 254 1645169 [1] [9] (by norm_num) (by decide) rfl rfl

private theorem at255 : ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p 255 :=
  witness 255 4650259 [4] [9] (by norm_num) (by decide) rfl rfl

end A174926Finite

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a174926_R1_H2_R1.H1 := by
  intro n hn hlimit
  by_cases h : n ≤ 30
  · interval_cases n
    · exact A174926Finite.at6
    · exact A174926Finite.at7
    · exact A174926Finite.at8
    · exact A174926Finite.at9
    · exact A174926Finite.at10
    · exact A174926Finite.at11
    · exact A174926Finite.at12
    · exact A174926Finite.at13
    · exact A174926Finite.at14
    · exact A174926Finite.at15
    · exact A174926Finite.at16
    · exact A174926Finite.at17
    · exact A174926Finite.at18
    · exact A174926Finite.at19
    · exact A174926Finite.at20
    · exact A174926Finite.at21
    · exact A174926Finite.at22
    · exact A174926Finite.at23
    · exact A174926Finite.at24
    · exact A174926Finite.at25
    · exact A174926Finite.at26
    · exact A174926Finite.at27
    · exact A174926Finite.at28
    · exact A174926Finite.at29
    · exact A174926Finite.at30
  have lower30 : 30 < n := by omega
  by_cases h : n ≤ 55
  · interval_cases n
    · exact A174926Finite.at31
    · exact A174926Finite.at32
    · exact A174926Finite.at33
    · exact A174926Finite.at34
    · exact A174926Finite.at35
    · exact A174926Finite.at36
    · exact A174926Finite.at37
    · exact A174926Finite.at38
    · exact A174926Finite.at39
    · exact A174926Finite.at40
    · exact A174926Finite.at41
    · exact A174926Finite.at42
    · exact A174926Finite.at43
    · exact A174926Finite.at44
    · exact A174926Finite.at45
    · exact A174926Finite.at46
    · exact A174926Finite.at47
    · exact A174926Finite.at48
    · exact A174926Finite.at49
    · exact A174926Finite.at50
    · exact A174926Finite.at51
    · exact A174926Finite.at52
    · exact A174926Finite.at53
    · exact A174926Finite.at54
    · exact A174926Finite.at55
  have lower55 : 55 < n := by omega
  by_cases h : n ≤ 80
  · interval_cases n
    · exact A174926Finite.at56
    · exact A174926Finite.at57
    · exact A174926Finite.at58
    · exact A174926Finite.at59
    · exact A174926Finite.at60
    · exact A174926Finite.at61
    · exact A174926Finite.at62
    · exact A174926Finite.at63
    · exact A174926Finite.at64
    · exact A174926Finite.at65
    · exact A174926Finite.at66
    · exact A174926Finite.at67
    · exact A174926Finite.at68
    · exact A174926Finite.at69
    · exact A174926Finite.at70
    · exact A174926Finite.at71
    · exact A174926Finite.at72
    · exact A174926Finite.at73
    · exact A174926Finite.at74
    · exact A174926Finite.at75
    · exact A174926Finite.at76
    · exact A174926Finite.at77
    · exact A174926Finite.at78
    · exact A174926Finite.at79
    · exact A174926Finite.at80
  have lower80 : 80 < n := by omega
  by_cases h : n ≤ 105
  · interval_cases n
    · exact A174926Finite.at81
    · exact A174926Finite.at82
    · exact A174926Finite.at83
    · exact A174926Finite.at84
    · exact A174926Finite.at85
    · exact A174926Finite.at86
    · exact A174926Finite.at87
    · exact A174926Finite.at88
    · exact A174926Finite.at89
    · exact A174926Finite.at90
    · exact A174926Finite.at91
    · exact A174926Finite.at92
    · exact A174926Finite.at93
    · exact A174926Finite.at94
    · exact A174926Finite.at95
    · exact A174926Finite.at96
    · exact A174926Finite.at97
    · exact A174926Finite.at98
    · exact A174926Finite.at99
    · exact A174926Finite.at100
    · exact A174926Finite.at101
    · exact A174926Finite.at102
    · exact A174926Finite.at103
    · exact A174926Finite.at104
    · exact A174926Finite.at105
  have lower105 : 105 < n := by omega
  by_cases h : n ≤ 130
  · interval_cases n
    · exact A174926Finite.at106
    · exact A174926Finite.at107
    · exact A174926Finite.at108
    · exact A174926Finite.at109
    · exact A174926Finite.at110
    · exact A174926Finite.at111
    · exact A174926Finite.at112
    · exact A174926Finite.at113
    · exact A174926Finite.at114
    · exact A174926Finite.at115
    · exact A174926Finite.at116
    · exact A174926Finite.at117
    · exact A174926Finite.at118
    · exact A174926Finite.at119
    · exact A174926Finite.at120
    · exact A174926Finite.at121
    · exact A174926Finite.at122
    · exact A174926Finite.at123
    · exact A174926Finite.at124
    · exact A174926Finite.at125
    · exact A174926Finite.at126
    · exact A174926Finite.at127
    · exact A174926Finite.at128
    · exact A174926Finite.at129
    · exact A174926Finite.at130
  have lower130 : 130 < n := by omega
  by_cases h : n ≤ 155
  · interval_cases n
    · exact A174926Finite.at131
    · exact A174926Finite.at132
    · exact A174926Finite.at133
    · exact A174926Finite.at134
    · exact A174926Finite.at135
    · exact A174926Finite.at136
    · exact A174926Finite.at137
    · exact A174926Finite.at138
    · exact A174926Finite.at139
    · exact A174926Finite.at140
    · exact A174926Finite.at141
    · exact A174926Finite.at142
    · exact A174926Finite.at143
    · exact A174926Finite.at144
    · exact A174926Finite.at145
    · exact A174926Finite.at146
    · exact A174926Finite.at147
    · exact A174926Finite.at148
    · exact A174926Finite.at149
    · exact A174926Finite.at150
    · exact A174926Finite.at151
    · exact A174926Finite.at152
    · exact A174926Finite.at153
    · exact A174926Finite.at154
    · exact A174926Finite.at155
  have lower155 : 155 < n := by omega
  by_cases h : n ≤ 180
  · interval_cases n
    · exact A174926Finite.at156
    · exact A174926Finite.at157
    · exact A174926Finite.at158
    · exact A174926Finite.at159
    · exact A174926Finite.at160
    · exact A174926Finite.at161
    · exact A174926Finite.at162
    · exact A174926Finite.at163
    · exact A174926Finite.at164
    · exact A174926Finite.at165
    · exact A174926Finite.at166
    · exact A174926Finite.at167
    · exact A174926Finite.at168
    · exact A174926Finite.at169
    · exact A174926Finite.at170
    · exact A174926Finite.at171
    · exact A174926Finite.at172
    · exact A174926Finite.at173
    · exact A174926Finite.at174
    · exact A174926Finite.at175
    · exact A174926Finite.at176
    · exact A174926Finite.at177
    · exact A174926Finite.at178
    · exact A174926Finite.at179
    · exact A174926Finite.at180
  have lower180 : 180 < n := by omega
  by_cases h : n ≤ 205
  · interval_cases n
    · exact A174926Finite.at181
    · exact A174926Finite.at182
    · exact A174926Finite.at183
    · exact A174926Finite.at184
    · exact A174926Finite.at185
    · exact A174926Finite.at186
    · exact A174926Finite.at187
    · exact A174926Finite.at188
    · exact A174926Finite.at189
    · exact A174926Finite.at190
    · exact A174926Finite.at191
    · exact A174926Finite.at192
    · exact A174926Finite.at193
    · exact A174926Finite.at194
    · exact A174926Finite.at195
    · exact A174926Finite.at196
    · exact A174926Finite.at197
    · exact A174926Finite.at198
    · exact A174926Finite.at199
    · exact A174926Finite.at200
    · exact A174926Finite.at201
    · exact A174926Finite.at202
    · exact A174926Finite.at203
    · exact A174926Finite.at204
    · exact A174926Finite.at205
  have lower205 : 205 < n := by omega
  by_cases h : n ≤ 230
  · interval_cases n
    · exact A174926Finite.at206
    · exact A174926Finite.at207
    · exact A174926Finite.at208
    · exact A174926Finite.at209
    · exact A174926Finite.at210
    · exact A174926Finite.at211
    · exact A174926Finite.at212
    · exact A174926Finite.at213
    · exact A174926Finite.at214
    · exact A174926Finite.at215
    · exact A174926Finite.at216
    · exact A174926Finite.at217
    · exact A174926Finite.at218
    · exact A174926Finite.at219
    · exact A174926Finite.at220
    · exact A174926Finite.at221
    · exact A174926Finite.at222
    · exact A174926Finite.at223
    · exact A174926Finite.at224
    · exact A174926Finite.at225
    · exact A174926Finite.at226
    · exact A174926Finite.at227
    · exact A174926Finite.at228
    · exact A174926Finite.at229
    · exact A174926Finite.at230
  have lower230 : 230 < n := by omega
  interval_cases n
  · exact A174926Finite.at231
  · exact A174926Finite.at232
  · exact A174926Finite.at233
  · exact A174926Finite.at234
  · exact A174926Finite.at235
  · exact A174926Finite.at236
  · exact A174926Finite.at237
  · exact A174926Finite.at238
  · exact A174926Finite.at239
  · exact A174926Finite.at240
  · exact A174926Finite.at241
  · exact A174926Finite.at242
  · exact A174926Finite.at243
  · exact A174926Finite.at244
  · exact A174926Finite.at245
  · exact A174926Finite.at246
  · exact A174926Finite.at247
  · exact A174926Finite.at248
  · exact A174926Finite.at249
  · exact A174926Finite.at250
  · exact A174926Finite.at251
  · exact A174926Finite.at252
  · exact A174926Finite.at253
  · exact A174926Finite.at254
  · exact A174926Finite.at255
