import OMAReductions.R_oeis_a391563_R1

theorem OMA.solution : OMA.R_oeis_a391563_R1.H1 := by
  unfold OMA.R_oeis_a391563_R1.H1
  -- generic packaging step: witnesses + precomputed reversal value
  have key : ∀ p r n m : ℕ, p.Prime → r.Prime →
      Nat.ofDigits 10 (Nat.digits 10 r).reverse = m → p + m = n →
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
    intro p r n m hp hr hm hpm
    exact ⟨p, r, hp, hr, by rw [hm]; exact hpm⟩
  -- primality facts (each used prime proved once)
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p23 : Nat.Prime 23 := by norm_num
  have p29 : Nat.Prime 29 := by norm_num
  have p31 : Nat.Prime 31 := by norm_num
  have p37 : Nat.Prime 37 := by norm_num
  have p41 : Nat.Prime 41 := by norm_num
  have p43 : Nat.Prime 43 := by norm_num
  have p47 : Nat.Prime 47 := by norm_num
  have p53 : Nat.Prime 53 := by norm_num
  have p59 : Nat.Prime 59 := by norm_num
  have p61 : Nat.Prime 61 := by norm_num
  have p67 : Nat.Prime 67 := by norm_num
  have p71 : Nat.Prime 71 := by norm_num
  have p73 : Nat.Prime 73 := by norm_num
  have p79 : Nat.Prime 79 := by norm_num
  have p83 : Nat.Prime 83 := by norm_num
  have p89 : Nat.Prime 89 := by norm_num
  have p97 : Nat.Prime 97 := by norm_num
  have p101 : Nat.Prime 101 := by norm_num
  have p103 : Nat.Prime 103 := by norm_num
  have p107 : Nat.Prime 107 := by norm_num
  have p109 : Nat.Prime 109 := by norm_num
  have p113 : Nat.Prime 113 := by norm_num
  have p127 : Nat.Prime 127 := by norm_num
  have p131 : Nat.Prime 131 := by norm_num
  have p137 : Nat.Prime 137 := by norm_num
  have p139 : Nat.Prime 139 := by norm_num
  have p149 : Nat.Prime 149 := by norm_num
  have p151 : Nat.Prime 151 := by norm_num
  have p157 : Nat.Prime 157 := by norm_num
  have p163 : Nat.Prime 163 := by norm_num
  have p167 : Nat.Prime 167 := by norm_num
  have p173 : Nat.Prime 173 := by norm_num
  have p179 : Nat.Prime 179 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have p191 : Nat.Prime 191 := by norm_num
  have p193 : Nat.Prime 193 := by norm_num
  have p197 : Nat.Prime 197 := by norm_num
  have p199 : Nat.Prime 199 := by norm_num
  have p211 : Nat.Prime 211 := by norm_num
  have p223 : Nat.Prime 223 := by norm_num
  have p227 : Nat.Prime 227 := by norm_num
  have p229 : Nat.Prime 229 := by norm_num
  have p233 : Nat.Prime 233 := by norm_num
  have p239 : Nat.Prime 239 := by norm_num
  have p241 : Nat.Prime 241 := by norm_num
  have p251 : Nat.Prime 251 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  have p263 : Nat.Prime 263 := by norm_num
  have p269 : Nat.Prime 269 := by norm_num
  have p271 : Nat.Prime 271 := by norm_num
  have p277 : Nat.Prime 277 := by norm_num
  have p281 : Nat.Prime 281 := by norm_num
  have p283 : Nat.Prime 283 := by norm_num
  have p293 : Nat.Prime 293 := by norm_num
  -- reversal facts (each used r computed once)
  have v2 : Nat.ofDigits 10 (Nat.digits 10 2).reverse = 2 := by
    norm_num [Nat.ofDigits]
  have v3 : Nat.ofDigits 10 (Nat.digits 10 3).reverse = 3 := by
    norm_num [Nat.ofDigits]
  have v5 : Nat.ofDigits 10 (Nat.digits 10 5).reverse = 5 := by
    norm_num [Nat.ofDigits]
  have v7 : Nat.ofDigits 10 (Nat.digits 10 7).reverse = 7 := by
    norm_num [Nat.ofDigits]
  have v11 : Nat.ofDigits 10 (Nat.digits 10 11).reverse = 11 := by
    norm_num [Nat.ofDigits]
  have v13 : Nat.ofDigits 10 (Nat.digits 10 13).reverse = 31 := by
    norm_num [Nat.ofDigits]
  have v17 : Nat.ofDigits 10 (Nat.digits 10 17).reverse = 71 := by
    norm_num [Nat.ofDigits]
  have v19 : Nat.ofDigits 10 (Nat.digits 10 19).reverse = 91 := by
    norm_num [Nat.ofDigits]
  have v23 : Nat.ofDigits 10 (Nat.digits 10 23).reverse = 32 := by
    norm_num [Nat.ofDigits]
  have v29 : Nat.ofDigits 10 (Nat.digits 10 29).reverse = 92 := by
    norm_num [Nat.ofDigits]
  have v31 : Nat.ofDigits 10 (Nat.digits 10 31).reverse = 13 := by
    norm_num [Nat.ofDigits]
  have v41 : Nat.ofDigits 10 (Nat.digits 10 41).reverse = 14 := by
    norm_num [Nat.ofDigits]
  have v43 : Nat.ofDigits 10 (Nat.digits 10 43).reverse = 34 := by
    norm_num [Nat.ofDigits]
  have v47 : Nat.ofDigits 10 (Nat.digits 10 47).reverse = 74 := by
    norm_num [Nat.ofDigits]
  have v61 : Nat.ofDigits 10 (Nat.digits 10 61).reverse = 16 := by
    norm_num [Nat.ofDigits]
  have v67 : Nat.ofDigits 10 (Nat.digits 10 67).reverse = 76 := by
    norm_num [Nat.ofDigits]
  have v83 : Nat.ofDigits 10 (Nat.digits 10 83).reverse = 38 := by
    norm_num [Nat.ofDigits]
  have v211 : Nat.ofDigits 10 (Nat.digits 10 211).reverse = 112 := by
    norm_num [Nat.ofDigits]
  have v241 : Nat.ofDigits 10 (Nat.digits 10 241).reverse = 142 := by
    norm_num [Nat.ofDigits]
  intro n hn h12
  interval_cases n
  · exact key 7 5 12 5 p7 p5 v5 rfl
  · exact key 11 2 13 2 p11 p2 v2 rfl
  · exact key 11 3 14 3 p11 p3 v3 rfl
  · exact key 13 2 15 2 p13 p2 v2 rfl
  · exact key 13 3 16 3 p13 p3 v3 rfl
  · exact key 3 41 17 14 p3 p41 v41 rfl
  · exact key 13 5 18 5 p13 p5 v5 rfl
  · exact key 17 2 19 2 p17 p2 v2 rfl
  · exact key 17 3 20 3 p17 p3 v3 rfl
  · exact key 19 2 21 2 p19 p2 v2 rfl
  · exact key 19 3 22 3 p19 p3 v3 rfl
  · exact key 7 61 23 16 p7 p61 v61 rfl
  · exact key 19 5 24 5 p19 p5 v5 rfl
  · exact key 23 2 25 2 p23 p2 v2 rfl
  · exact key 23 3 26 3 p23 p3 v3 rfl
  · exact key 13 41 27 14 p13 p41 v41 rfl
  · exact key 23 5 28 5 p23 p5 v5 rfl
  · exact key 13 61 29 16 p13 p61 v61 rfl
  · exact key 23 7 30 7 p23 p7 v7 rfl
  · exact key 29 2 31 2 p29 p2 v2 rfl
  · exact key 29 3 32 3 p29 p3 v3 rfl
  · exact key 31 2 33 2 p31 p2 v2 rfl
  · exact key 31 3 34 3 p31 p3 v3 rfl
  · exact key 3 23 35 32 p3 p23 v23 rfl
  · exact key 31 5 36 5 p31 p5 v5 rfl
  · exact key 5 23 37 32 p5 p23 v23 rfl
  · exact key 31 7 38 7 p31 p7 v7 rfl
  · exact key 37 2 39 2 p37 p2 v2 rfl
  · exact key 37 3 40 3 p37 p3 v3 rfl
  · exact key 7 43 41 34 p7 p43 v43 rfl
  · exact key 37 5 42 5 p37 p5 v5 rfl
  · exact key 41 2 43 2 p41 p2 v2 rfl
  · exact key 41 3 44 3 p41 p3 v3 rfl
  · exact key 43 2 45 2 p43 p2 v2 rfl
  · exact key 43 3 46 3 p43 p3 v3 rfl
  · exact key 13 43 47 34 p13 p43 v43 rfl
  · exact key 43 5 48 5 p43 p5 v5 rfl
  · exact key 47 2 49 2 p47 p2 v2 rfl
  · exact key 47 3 50 3 p47 p3 v3 rfl
  · exact key 19 23 51 32 p19 p23 v23 rfl
  · exact key 47 5 52 5 p47 p5 v5 rfl
  · exact key 19 43 53 34 p19 p43 v43 rfl
  · exact key 47 7 54 7 p47 p7 v7 rfl
  · exact key 53 2 55 2 p53 p2 v2 rfl
  · exact key 53 3 56 3 p53 p3 v3 rfl
  · exact key 43 41 57 14 p43 p41 v41 rfl
  · exact key 53 5 58 5 p53 p5 v5 rfl
  · exact key 43 61 59 16 p43 p61 v61 rfl
  · exact key 53 7 60 7 p53 p7 v7 rfl
  · exact key 59 2 61 2 p59 p2 v2 rfl
  · exact key 59 3 62 3 p59 p3 v3 rfl
  · exact key 61 2 63 2 p61 p2 v2 rfl
  · exact key 61 3 64 3 p61 p3 v3 rfl
  · exact key 31 43 65 34 p31 p43 v43 rfl
  · exact key 61 5 66 5 p61 p5 v5 rfl
  · exact key 53 41 67 14 p53 p41 v41 rfl
  · exact key 61 7 68 7 p61 p7 v7 rfl
  · exact key 67 2 69 2 p67 p2 v2 rfl
  · exact key 67 3 70 3 p67 p3 v3 rfl
  · exact key 37 43 71 34 p37 p43 v43 rfl
  · exact key 67 5 72 5 p67 p5 v5 rfl
  · exact key 71 2 73 2 p71 p2 v2 rfl
  · exact key 71 3 74 3 p71 p3 v3 rfl
  · exact key 73 2 75 2 p73 p2 v2 rfl
  · exact key 73 3 76 3 p73 p3 v3 rfl
  · exact key 43 43 77 34 p43 p43 v43 rfl
  · exact key 73 5 78 5 p73 p5 v5 rfl
  · exact key 47 23 79 32 p47 p23 v23 rfl
  · exact key 73 7 80 7 p73 p7 v7 rfl
  · exact key 79 2 81 2 p79 p2 v2 rfl
  · exact key 79 3 82 3 p79 p3 v3 rfl
  · exact key 67 61 83 16 p67 p61 v61 rfl
  · exact key 79 5 84 5 p79 p5 v5 rfl
  · exact key 83 2 85 2 p83 p2 v2 rfl
  · exact key 83 3 86 3 p83 p3 v3 rfl
  · exact key 73 41 87 14 p73 p41 v41 rfl
  · exact key 83 5 88 5 p83 p5 v5 rfl
  · exact key 73 61 89 16 p73 p61 v61 rfl
  · exact key 83 7 90 7 p83 p7 v7 rfl
  · exact key 89 2 91 2 p89 p2 v2 rfl
  · exact key 89 3 92 3 p89 p3 v3 rfl
  · exact key 2 19 93 91 p2 p19 v19 rfl
  · exact key 89 5 94 5 p89 p5 v5 rfl
  · exact key 3 29 95 92 p3 p29 v29 rfl
  · exact key 89 7 96 7 p89 p7 v7 rfl
  · exact key 5 29 97 92 p5 p29 v29 rfl
  · exact key 67 13 98 31 p67 p13 v13 rfl
  · exact key 97 2 99 2 p97 p2 v2 rfl
  · exact key 97 3 100 3 p97 p3 v3 rfl
  · exact key 67 43 101 34 p67 p43 v43 rfl
  · exact key 97 5 102 5 p97 p5 v5 rfl
  · exact key 101 2 103 2 p101 p2 v2 rfl
  · exact key 101 3 104 3 p101 p3 v3 rfl
  · exact key 103 2 105 2 p103 p2 v2 rfl
  · exact key 103 3 106 3 p103 p3 v3 rfl
  · exact key 73 43 107 34 p73 p43 v43 rfl
  · exact key 103 5 108 5 p103 p5 v5 rfl
  · exact key 107 2 109 2 p107 p2 v2 rfl
  · exact key 107 3 110 3 p107 p3 v3 rfl
  · exact key 109 2 111 2 p109 p2 v2 rfl
  · exact key 109 3 112 3 p109 p3 v3 rfl
  · exact key 79 43 113 34 p79 p43 v43 rfl
  · exact key 109 5 114 5 p109 p5 v5 rfl
  · exact key 113 2 115 2 p113 p2 v2 rfl
  · exact key 113 3 116 3 p113 p3 v3 rfl
  · exact key 103 41 117 14 p103 p41 v41 rfl
  · exact key 113 5 118 5 p113 p5 v5 rfl
  · exact key 103 61 119 16 p103 p61 v61 rfl
  · exact key 113 7 120 7 p113 p7 v7 rfl
  · exact key 89 23 121 32 p89 p23 v23 rfl
  · exact key 31 19 122 91 p31 p19 v19 rfl
  · exact key 31 29 123 92 p31 p29 v29 rfl
  · exact key 113 11 124 11 p113 p11 v11 rfl
  · exact key 109 61 125 16 p109 p61 v61 rfl
  · exact key 113 31 126 13 p113 p31 v31 rfl
  · exact key 113 41 127 14 p113 p41 v41 rfl
  · exact key 97 13 128 31 p97 p13 v13 rfl
  · exact key 127 2 129 2 p127 p2 v2 rfl
  · exact key 127 3 130 3 p127 p3 v3 rfl
  · exact key 97 43 131 34 p97 p43 v43 rfl
  · exact key 127 5 132 5 p127 p5 v5 rfl
  · exact key 131 2 133 2 p131 p2 v2 rfl
  · exact key 131 3 134 3 p131 p3 v3 rfl
  · exact key 103 23 135 32 p103 p23 v23 rfl
  · exact key 131 5 136 5 p131 p5 v5 rfl
  · exact key 103 43 137 34 p103 p43 v43 rfl
  · exact key 131 7 138 7 p131 p7 v7 rfl
  · exact key 137 2 139 2 p137 p2 v2 rfl
  · exact key 137 3 140 3 p137 p3 v3 rfl
  · exact key 139 2 141 2 p139 p2 v2 rfl
  · exact key 139 3 142 3 p139 p3 v3 rfl
  · exact key 109 43 143 34 p109 p43 v43 rfl
  · exact key 139 5 144 5 p139 p5 v5 rfl
  · exact key 113 23 145 32 p113 p23 v23 rfl
  · exact key 139 7 146 7 p139 p7 v7 rfl
  · exact key 113 43 147 34 p113 p43 v43 rfl
  · exact key 137 11 148 11 p137 p11 v11 rfl
  · exact key 73 67 149 76 p73 p67 v67 rfl
  · exact key 139 11 150 11 p139 p11 v11 rfl
  · exact key 149 2 151 2 p149 p2 v2 rfl
  · exact key 149 3 152 3 p149 p3 v3 rfl
  · exact key 151 2 153 2 p151 p2 v2 rfl
  · exact key 151 3 154 3 p151 p3 v3 rfl
  · exact key 139 61 155 16 p139 p61 v61 rfl
  · exact key 151 5 156 5 p151 p5 v5 rfl
  · exact key 83 47 157 74 p83 p47 v47 rfl
  · exact key 151 7 158 7 p151 p7 v7 rfl
  · exact key 157 2 159 2 p157 p2 v2 rfl
  · exact key 157 3 160 3 p157 p3 v3 rfl
  · exact key 127 43 161 34 p127 p43 v43 rfl
  · exact key 157 5 162 5 p157 p5 v5 rfl
  · exact key 131 23 163 32 p131 p23 v23 rfl
  · exact key 157 7 164 7 p157 p7 v7 rfl
  · exact key 163 2 165 2 p163 p2 v2 rfl
  · exact key 163 3 166 3 p163 p3 v3 rfl
  · exact key 151 61 167 16 p151 p61 v61 rfl
  · exact key 163 5 168 5 p163 p5 v5 rfl
  · exact key 167 2 169 2 p167 p2 v2 rfl
  · exact key 167 3 170 3 p167 p3 v3 rfl
  · exact key 139 23 171 32 p139 p23 v23 rfl
  · exact key 167 5 172 5 p167 p5 v5 rfl
  · exact key 139 43 173 34 p139 p43 v43 rfl
  · exact key 167 7 174 7 p167 p7 v7 rfl
  · exact key 173 2 175 2 p173 p2 v2 rfl
  · exact key 173 3 176 3 p173 p3 v3 rfl
  · exact key 163 41 177 14 p163 p41 v41 rfl
  · exact key 173 5 178 5 p173 p5 v5 rfl
  · exact key 163 61 179 16 p163 p61 v61 rfl
  · exact key 173 7 180 7 p173 p7 v7 rfl
  · exact key 179 2 181 2 p179 p2 v2 rfl
  · exact key 179 3 182 3 p179 p3 v3 rfl
  · exact key 181 2 183 2 p181 p2 v2 rfl
  · exact key 181 3 184 3 p181 p3 v3 rfl
  · exact key 151 43 185 34 p151 p43 v43 rfl
  · exact key 181 5 186 5 p181 p5 v5 rfl
  · exact key 173 41 187 14 p173 p41 v41 rfl
  · exact key 181 7 188 7 p181 p7 v7 rfl
  · exact key 157 23 189 32 p157 p23 v23 rfl
  · exact key 179 11 190 11 p179 p11 v11 rfl
  · exact key 157 43 191 34 p157 p43 v43 rfl
  · exact key 181 11 192 11 p181 p11 v11 rfl
  · exact key 191 2 193 2 p191 p2 v2 rfl
  · exact key 191 3 194 3 p191 p3 v3 rfl
  · exact key 193 2 195 2 p193 p2 v2 rfl
  · exact key 193 3 196 3 p193 p3 v3 rfl
  · exact key 163 43 197 34 p163 p43 v43 rfl
  · exact key 193 5 198 5 p193 p5 v5 rfl
  · exact key 197 2 199 2 p197 p2 v2 rfl
  · exact key 197 3 200 3 p197 p3 v3 rfl
  · exact key 199 2 201 2 p199 p2 v2 rfl
  · exact key 199 3 202 3 p199 p3 v3 rfl
  · exact key 127 67 203 76 p127 p67 v67 rfl
  · exact key 199 5 204 5 p199 p5 v5 rfl
  · exact key 173 23 205 32 p173 p23 v23 rfl
  · exact key 199 7 206 7 p199 p7 v7 rfl
  · exact key 193 41 207 14 p193 p41 v41 rfl
  · exact key 197 11 208 11 p197 p11 v11 rfl
  · exact key 193 61 209 16 p193 p61 v61 rfl
  · exact key 199 11 210 11 p199 p11 v11 rfl
  · exact key 179 23 211 32 p179 p23 v23 rfl
  · exact key 181 13 212 31 p181 p13 v13 rfl
  · exact key 211 2 213 2 p211 p2 v2 rfl
  · exact key 211 3 214 3 p211 p3 v3 rfl
  · exact key 181 43 215 34 p181 p43 v43 rfl
  · exact key 211 5 216 5 p211 p5 v5 rfl
  · exact key 179 83 217 38 p179 p83 v83 rfl
  · exact key 211 7 218 7 p211 p7 v7 rfl
  · exact key 127 29 219 92 p127 p29 v29 rfl
  · exact key 149 17 220 71 p149 p17 v17 rfl
  · exact key 109 211 221 112 p109 p211 v211 rfl
  · exact key 211 11 222 11 p211 p11 v11 rfl
  · exact key 191 23 223 32 p191 p23 v23 rfl
  · exact key 193 13 224 31 p193 p13 v13 rfl
  · exact key 223 2 225 2 p223 p2 v2 rfl
  · exact key 223 3 226 3 p223 p3 v3 rfl
  · exact key 193 43 227 34 p193 p43 v43 rfl
  · exact key 223 5 228 5 p223 p5 v5 rfl
  · exact key 227 2 229 2 p227 p2 v2 rfl
  · exact key 227 3 230 3 p227 p3 v3 rfl
  · exact key 229 2 231 2 p229 p2 v2 rfl
  · exact key 229 3 232 3 p229 p3 v3 rfl
  · exact key 199 43 233 34 p199 p43 v43 rfl
  · exact key 229 5 234 5 p229 p5 v5 rfl
  · exact key 233 2 235 2 p233 p2 v2 rfl
  · exact key 233 3 236 3 p233 p3 v3 rfl
  · exact key 223 41 237 14 p223 p41 v41 rfl
  · exact key 233 5 238 5 p233 p5 v5 rfl
  · exact key 223 61 239 16 p223 p61 v61 rfl
  · exact key 233 7 240 7 p233 p7 v7 rfl
  · exact key 239 2 241 2 p239 p2 v2 rfl
  · exact key 239 3 242 3 p239 p3 v3 rfl
  · exact key 241 2 243 2 p241 p2 v2 rfl
  · exact key 241 3 244 3 p241 p3 v3 rfl
  · exact key 211 43 245 34 p211 p43 v43 rfl
  · exact key 241 5 246 5 p241 p5 v5 rfl
  · exact key 233 41 247 14 p233 p41 v41 rfl
  · exact key 241 7 248 7 p241 p7 v7 rfl
  · exact key 157 29 249 92 p157 p29 v29 rfl
  · exact key 239 11 250 11 p239 p11 v11 rfl
  · exact key 139 211 251 112 p139 p211 v211 rfl
  · exact key 241 11 252 11 p241 p11 v11 rfl
  · exact key 251 2 253 2 p251 p2 v2 rfl
  · exact key 251 3 254 3 p251 p3 v3 rfl
  · exact key 223 23 255 32 p223 p23 v23 rfl
  · exact key 251 5 256 5 p251 p5 v5 rfl
  · exact key 223 43 257 34 p223 p43 v43 rfl
  · exact key 251 7 258 7 p251 p7 v7 rfl
  · exact key 257 2 259 2 p257 p2 v2 rfl
  · exact key 257 3 260 3 p257 p3 v3 rfl
  · exact key 229 23 261 32 p229 p23 v23 rfl
  · exact key 257 5 262 5 p257 p5 v5 rfl
  · exact key 229 43 263 34 p229 p43 v43 rfl
  · exact key 257 7 264 7 p257 p7 v7 rfl
  · exact key 263 2 265 2 p263 p2 v2 rfl
  · exact key 263 3 266 3 p263 p3 v3 rfl
  · exact key 233 43 267 34 p233 p43 v43 rfl
  · exact key 263 5 268 5 p263 p5 v5 rfl
  · exact key 193 67 269 76 p193 p67 v67 rfl
  · exact key 263 7 270 7 p263 p7 v7 rfl
  · exact key 269 2 271 2 p269 p2 v2 rfl
  · exact key 269 3 272 3 p269 p3 v3 rfl
  · exact key 271 2 273 2 p271 p2 v2 rfl
  · exact key 271 3 274 3 p271 p3 v3 rfl
  · exact key 241 43 275 34 p241 p43 v43 rfl
  · exact key 271 5 276 5 p271 p5 v5 rfl
  · exact key 263 41 277 14 p263 p41 v41 rfl
  · exact key 271 7 278 7 p271 p7 v7 rfl
  · exact key 277 2 279 2 p277 p2 v2 rfl
  · exact key 277 3 280 3 p277 p3 v3 rfl
  · exact key 139 241 281 142 p139 p241 v241 rfl
  · exact key 277 5 282 5 p277 p5 v5 rfl
  · exact key 281 2 283 2 p281 p2 v2 rfl
  · exact key 281 3 284 3 p281 p3 v3 rfl
  · exact key 283 2 285 2 p283 p2 v2 rfl
  · exact key 283 3 286 3 p283 p3 v3 rfl
  · exact key 271 61 287 16 p271 p61 v61 rfl
  · exact key 283 5 288 5 p283 p5 v5 rfl
  · exact key 257 23 289 32 p257 p23 v23 rfl
  · exact key 283 7 290 7 p283 p7 v7 rfl
  · exact key 199 29 291 92 p199 p29 v29 rfl
  · exact key 281 11 292 11 p281 p11 v11 rfl
  · exact key 277 61 293 16 p277 p61 v61 rfl
  · exact key 283 11 294 11 p283 p11 v11 rfl
  · exact key 293 2 295 2 p293 p2 v2 rfl
  · exact key 293 3 296 3 p293 p3 v3 rfl
  · exact key 283 41 297 14 p283 p41 v41 rfl
  · exact key 293 5 298 5 p293 p5 v5 rfl
  · exact key 283 61 299 16 p283 p61 v61 rfl
  · exact key 293 7 300 7 p293 p7 v7 rfl