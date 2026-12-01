import OMAReductions.R_oeis_a239884_R1
import Mathlib

-- Credit: @BerndAureliusBelmont
-- Method: finite check. Values of the prime counting function are built incrementally
-- (one lemma per argument up to the maximum needed), then each n has an explicit k.

namespace OMAHelpA239884

lemma sP (k a : ℕ) (h : Nat.primeCounting k = a) (hp : (k+1).Prime) :
    Nat.primeCounting (k+1) = a + 1 := by
  unfold Nat.primeCounting Nat.primeCounting' at *
  rw [Nat.count_succ]; simp [hp]; exact h

lemma sN (k a : ℕ) (h : Nat.primeCounting k = a) (hp : ¬ (k+1).Prime) :
    Nat.primeCounting (k+1) = a := by
  unfold Nat.primeCounting Nat.primeCounting' at *
  rw [Nat.count_succ]; simp [hp]; exact h

lemma pc0 : Nat.primeCounting 0 = 0 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.not_prime_zero]

set_option maxRecDepth 100000 in
lemma pc1 : Nat.primeCounting 1 = 0 := sN 0 0 pc0 (by decide)
set_option maxRecDepth 100000 in
lemma pc2 : Nat.primeCounting 2 = 1 := sP 1 0 pc1 (by decide)
set_option maxRecDepth 100000 in
lemma pc3 : Nat.primeCounting 3 = 2 := sP 2 1 pc2 (by decide)
set_option maxRecDepth 100000 in
lemma pc4 : Nat.primeCounting 4 = 2 := sN 3 2 pc3 (by decide)
set_option maxRecDepth 100000 in
lemma pc5 : Nat.primeCounting 5 = 3 := sP 4 2 pc4 (by decide)
set_option maxRecDepth 100000 in
lemma pc6 : Nat.primeCounting 6 = 3 := sN 5 3 pc5 (by decide)
set_option maxRecDepth 100000 in
lemma pc7 : Nat.primeCounting 7 = 4 := sP 6 3 pc6 (by decide)
set_option maxRecDepth 100000 in
lemma pc8 : Nat.primeCounting 8 = 4 := sN 7 4 pc7 (by decide)
set_option maxRecDepth 100000 in
lemma pc9 : Nat.primeCounting 9 = 4 := sN 8 4 pc8 (by decide)
set_option maxRecDepth 100000 in
lemma pc10 : Nat.primeCounting 10 = 4 := sN 9 4 pc9 (by decide)
set_option maxRecDepth 100000 in
lemma pc11 : Nat.primeCounting 11 = 5 := sP 10 4 pc10 (by decide)
set_option maxRecDepth 100000 in
lemma pc12 : Nat.primeCounting 12 = 5 := sN 11 5 pc11 (by decide)
set_option maxRecDepth 100000 in
lemma pc13 : Nat.primeCounting 13 = 6 := sP 12 5 pc12 (by decide)
set_option maxRecDepth 100000 in
lemma pc14 : Nat.primeCounting 14 = 6 := sN 13 6 pc13 (by decide)
set_option maxRecDepth 100000 in
lemma pc15 : Nat.primeCounting 15 = 6 := sN 14 6 pc14 (by decide)
set_option maxRecDepth 100000 in
lemma pc16 : Nat.primeCounting 16 = 6 := sN 15 6 pc15 (by decide)
set_option maxRecDepth 100000 in
lemma pc17 : Nat.primeCounting 17 = 7 := sP 16 6 pc16 (by decide)
set_option maxRecDepth 100000 in
lemma pc18 : Nat.primeCounting 18 = 7 := sN 17 7 pc17 (by decide)
set_option maxRecDepth 100000 in
lemma pc19 : Nat.primeCounting 19 = 8 := sP 18 7 pc18 (by decide)
set_option maxRecDepth 100000 in
lemma pc20 : Nat.primeCounting 20 = 8 := sN 19 8 pc19 (by decide)
set_option maxRecDepth 100000 in
lemma pc21 : Nat.primeCounting 21 = 8 := sN 20 8 pc20 (by decide)
set_option maxRecDepth 100000 in
lemma pc22 : Nat.primeCounting 22 = 8 := sN 21 8 pc21 (by decide)
set_option maxRecDepth 100000 in
lemma pc23 : Nat.primeCounting 23 = 9 := sP 22 8 pc22 (by decide)
set_option maxRecDepth 100000 in
lemma pc24 : Nat.primeCounting 24 = 9 := sN 23 9 pc23 (by decide)
set_option maxRecDepth 100000 in
lemma pc25 : Nat.primeCounting 25 = 9 := sN 24 9 pc24 (by decide)
set_option maxRecDepth 100000 in
lemma pc26 : Nat.primeCounting 26 = 9 := sN 25 9 pc25 (by decide)
set_option maxRecDepth 100000 in
lemma pc27 : Nat.primeCounting 27 = 9 := sN 26 9 pc26 (by decide)
set_option maxRecDepth 100000 in
lemma pc28 : Nat.primeCounting 28 = 9 := sN 27 9 pc27 (by decide)
set_option maxRecDepth 100000 in
lemma pc29 : Nat.primeCounting 29 = 10 := sP 28 9 pc28 (by decide)
set_option maxRecDepth 100000 in
lemma pc30 : Nat.primeCounting 30 = 10 := sN 29 10 pc29 (by decide)
set_option maxRecDepth 100000 in
lemma pc31 : Nat.primeCounting 31 = 11 := sP 30 10 pc30 (by decide)
set_option maxRecDepth 100000 in
lemma pc32 : Nat.primeCounting 32 = 11 := sN 31 11 pc31 (by decide)
set_option maxRecDepth 100000 in
lemma pc33 : Nat.primeCounting 33 = 11 := sN 32 11 pc32 (by decide)
set_option maxRecDepth 100000 in
lemma pc34 : Nat.primeCounting 34 = 11 := sN 33 11 pc33 (by decide)
set_option maxRecDepth 100000 in
lemma pc35 : Nat.primeCounting 35 = 11 := sN 34 11 pc34 (by decide)
set_option maxRecDepth 100000 in
lemma pc36 : Nat.primeCounting 36 = 11 := sN 35 11 pc35 (by decide)
set_option maxRecDepth 100000 in
lemma pc37 : Nat.primeCounting 37 = 12 := sP 36 11 pc36 (by decide)
set_option maxRecDepth 100000 in
lemma pc38 : Nat.primeCounting 38 = 12 := sN 37 12 pc37 (by decide)
set_option maxRecDepth 100000 in
lemma pc39 : Nat.primeCounting 39 = 12 := sN 38 12 pc38 (by decide)
set_option maxRecDepth 100000 in
lemma pc40 : Nat.primeCounting 40 = 12 := sN 39 12 pc39 (by decide)
set_option maxRecDepth 100000 in
lemma pc41 : Nat.primeCounting 41 = 13 := sP 40 12 pc40 (by decide)
set_option maxRecDepth 100000 in
lemma pc42 : Nat.primeCounting 42 = 13 := sN 41 13 pc41 (by decide)
set_option maxRecDepth 100000 in
lemma pc43 : Nat.primeCounting 43 = 14 := sP 42 13 pc42 (by decide)
set_option maxRecDepth 100000 in
lemma pc44 : Nat.primeCounting 44 = 14 := sN 43 14 pc43 (by decide)
set_option maxRecDepth 100000 in
lemma pc45 : Nat.primeCounting 45 = 14 := sN 44 14 pc44 (by decide)
set_option maxRecDepth 100000 in
lemma pc46 : Nat.primeCounting 46 = 14 := sN 45 14 pc45 (by decide)
set_option maxRecDepth 100000 in
lemma pc47 : Nat.primeCounting 47 = 15 := sP 46 14 pc46 (by decide)
set_option maxRecDepth 100000 in
lemma pc48 : Nat.primeCounting 48 = 15 := sN 47 15 pc47 (by decide)
set_option maxRecDepth 100000 in
lemma pc49 : Nat.primeCounting 49 = 15 := sN 48 15 pc48 (by decide)
set_option maxRecDepth 100000 in
lemma pc50 : Nat.primeCounting 50 = 15 := sN 49 15 pc49 (by decide)
set_option maxRecDepth 100000 in
lemma pc51 : Nat.primeCounting 51 = 15 := sN 50 15 pc50 (by decide)
set_option maxRecDepth 100000 in
lemma pc52 : Nat.primeCounting 52 = 15 := sN 51 15 pc51 (by decide)
set_option maxRecDepth 100000 in
lemma pc53 : Nat.primeCounting 53 = 16 := sP 52 15 pc52 (by decide)
set_option maxRecDepth 100000 in
lemma pc54 : Nat.primeCounting 54 = 16 := sN 53 16 pc53 (by decide)
set_option maxRecDepth 100000 in
lemma pc55 : Nat.primeCounting 55 = 16 := sN 54 16 pc54 (by decide)
set_option maxRecDepth 100000 in
lemma pc56 : Nat.primeCounting 56 = 16 := sN 55 16 pc55 (by decide)
set_option maxRecDepth 100000 in
lemma pc57 : Nat.primeCounting 57 = 16 := sN 56 16 pc56 (by decide)
set_option maxRecDepth 100000 in
lemma pc58 : Nat.primeCounting 58 = 16 := sN 57 16 pc57 (by decide)
set_option maxRecDepth 100000 in
lemma pc59 : Nat.primeCounting 59 = 17 := sP 58 16 pc58 (by decide)
set_option maxRecDepth 100000 in
lemma pc60 : Nat.primeCounting 60 = 17 := sN 59 17 pc59 (by decide)
set_option maxRecDepth 100000 in
lemma pc61 : Nat.primeCounting 61 = 18 := sP 60 17 pc60 (by decide)
set_option maxRecDepth 100000 in
lemma pc62 : Nat.primeCounting 62 = 18 := sN 61 18 pc61 (by decide)
set_option maxRecDepth 100000 in
lemma pc63 : Nat.primeCounting 63 = 18 := sN 62 18 pc62 (by decide)
set_option maxRecDepth 100000 in
lemma pc64 : Nat.primeCounting 64 = 18 := sN 63 18 pc63 (by decide)
set_option maxRecDepth 100000 in
lemma pc65 : Nat.primeCounting 65 = 18 := sN 64 18 pc64 (by decide)
set_option maxRecDepth 100000 in
lemma pc66 : Nat.primeCounting 66 = 18 := sN 65 18 pc65 (by decide)
set_option maxRecDepth 100000 in
lemma pc67 : Nat.primeCounting 67 = 19 := sP 66 18 pc66 (by decide)
set_option maxRecDepth 100000 in
lemma pc68 : Nat.primeCounting 68 = 19 := sN 67 19 pc67 (by decide)
set_option maxRecDepth 100000 in
lemma pc69 : Nat.primeCounting 69 = 19 := sN 68 19 pc68 (by decide)
set_option maxRecDepth 100000 in
lemma pc70 : Nat.primeCounting 70 = 19 := sN 69 19 pc69 (by decide)
set_option maxRecDepth 100000 in
lemma pc71 : Nat.primeCounting 71 = 20 := sP 70 19 pc70 (by decide)
set_option maxRecDepth 100000 in
lemma pc72 : Nat.primeCounting 72 = 20 := sN 71 20 pc71 (by decide)
set_option maxRecDepth 100000 in
lemma pc73 : Nat.primeCounting 73 = 21 := sP 72 20 pc72 (by decide)
set_option maxRecDepth 100000 in
lemma pc74 : Nat.primeCounting 74 = 21 := sN 73 21 pc73 (by decide)
set_option maxRecDepth 100000 in
lemma pc75 : Nat.primeCounting 75 = 21 := sN 74 21 pc74 (by decide)
set_option maxRecDepth 100000 in
lemma pc76 : Nat.primeCounting 76 = 21 := sN 75 21 pc75 (by decide)
set_option maxRecDepth 100000 in
lemma pc77 : Nat.primeCounting 77 = 21 := sN 76 21 pc76 (by decide)
set_option maxRecDepth 100000 in
lemma pc78 : Nat.primeCounting 78 = 21 := sN 77 21 pc77 (by decide)
set_option maxRecDepth 100000 in
lemma pc79 : Nat.primeCounting 79 = 22 := sP 78 21 pc78 (by decide)
set_option maxRecDepth 100000 in
lemma pc80 : Nat.primeCounting 80 = 22 := sN 79 22 pc79 (by decide)
set_option maxRecDepth 100000 in
lemma pc81 : Nat.primeCounting 81 = 22 := sN 80 22 pc80 (by decide)
set_option maxRecDepth 100000 in
lemma pc82 : Nat.primeCounting 82 = 22 := sN 81 22 pc81 (by decide)
set_option maxRecDepth 100000 in
lemma pc83 : Nat.primeCounting 83 = 23 := sP 82 22 pc82 (by decide)
set_option maxRecDepth 100000 in
lemma pc84 : Nat.primeCounting 84 = 23 := sN 83 23 pc83 (by decide)
set_option maxRecDepth 100000 in
lemma pc85 : Nat.primeCounting 85 = 23 := sN 84 23 pc84 (by decide)
set_option maxRecDepth 100000 in
lemma pc86 : Nat.primeCounting 86 = 23 := sN 85 23 pc85 (by decide)
set_option maxRecDepth 100000 in
lemma pc87 : Nat.primeCounting 87 = 23 := sN 86 23 pc86 (by decide)
set_option maxRecDepth 100000 in
lemma pc88 : Nat.primeCounting 88 = 23 := sN 87 23 pc87 (by decide)
set_option maxRecDepth 100000 in
lemma pc89 : Nat.primeCounting 89 = 24 := sP 88 23 pc88 (by decide)
set_option maxRecDepth 100000 in
lemma pc90 : Nat.primeCounting 90 = 24 := sN 89 24 pc89 (by decide)
set_option maxRecDepth 100000 in
lemma pc91 : Nat.primeCounting 91 = 24 := sN 90 24 pc90 (by decide)
set_option maxRecDepth 100000 in
lemma pc92 : Nat.primeCounting 92 = 24 := sN 91 24 pc91 (by decide)
set_option maxRecDepth 100000 in
lemma pc93 : Nat.primeCounting 93 = 24 := sN 92 24 pc92 (by decide)
set_option maxRecDepth 100000 in
lemma pc94 : Nat.primeCounting 94 = 24 := sN 93 24 pc93 (by decide)
set_option maxRecDepth 100000 in
lemma pc95 : Nat.primeCounting 95 = 24 := sN 94 24 pc94 (by decide)
set_option maxRecDepth 100000 in
lemma pc96 : Nat.primeCounting 96 = 24 := sN 95 24 pc95 (by decide)
set_option maxRecDepth 100000 in
lemma pc97 : Nat.primeCounting 97 = 25 := sP 96 24 pc96 (by decide)
set_option maxRecDepth 100000 in
lemma pc98 : Nat.primeCounting 98 = 25 := sN 97 25 pc97 (by decide)
set_option maxRecDepth 100000 in
lemma pc99 : Nat.primeCounting 99 = 25 := sN 98 25 pc98 (by decide)
set_option maxRecDepth 100000 in
lemma pc100 : Nat.primeCounting 100 = 25 := sN 99 25 pc99 (by decide)
set_option maxRecDepth 100000 in
lemma pc101 : Nat.primeCounting 101 = 26 := sP 100 25 pc100 (by decide)
set_option maxRecDepth 100000 in
lemma pc102 : Nat.primeCounting 102 = 26 := sN 101 26 pc101 (by decide)
set_option maxRecDepth 100000 in
lemma pc103 : Nat.primeCounting 103 = 27 := sP 102 26 pc102 (by decide)
set_option maxRecDepth 100000 in
lemma pc104 : Nat.primeCounting 104 = 27 := sN 103 27 pc103 (by decide)
set_option maxRecDepth 100000 in
lemma pc105 : Nat.primeCounting 105 = 27 := sN 104 27 pc104 (by decide)
set_option maxRecDepth 100000 in
lemma pc106 : Nat.primeCounting 106 = 27 := sN 105 27 pc105 (by decide)
set_option maxRecDepth 100000 in
lemma pc107 : Nat.primeCounting 107 = 28 := sP 106 27 pc106 (by decide)
set_option maxRecDepth 100000 in
lemma pc108 : Nat.primeCounting 108 = 28 := sN 107 28 pc107 (by decide)
set_option maxRecDepth 100000 in
lemma pc109 : Nat.primeCounting 109 = 29 := sP 108 28 pc108 (by decide)
set_option maxRecDepth 100000 in
lemma pc110 : Nat.primeCounting 110 = 29 := sN 109 29 pc109 (by decide)
set_option maxRecDepth 100000 in
lemma pc111 : Nat.primeCounting 111 = 29 := sN 110 29 pc110 (by decide)
set_option maxRecDepth 100000 in
lemma pc112 : Nat.primeCounting 112 = 29 := sN 111 29 pc111 (by decide)
set_option maxRecDepth 100000 in
lemma pc113 : Nat.primeCounting 113 = 30 := sP 112 29 pc112 (by decide)
set_option maxRecDepth 100000 in
lemma pc114 : Nat.primeCounting 114 = 30 := sN 113 30 pc113 (by decide)
set_option maxRecDepth 100000 in
lemma pc115 : Nat.primeCounting 115 = 30 := sN 114 30 pc114 (by decide)
set_option maxRecDepth 100000 in
lemma pc116 : Nat.primeCounting 116 = 30 := sN 115 30 pc115 (by decide)
set_option maxRecDepth 100000 in
lemma pc117 : Nat.primeCounting 117 = 30 := sN 116 30 pc116 (by decide)
set_option maxRecDepth 100000 in
lemma pc118 : Nat.primeCounting 118 = 30 := sN 117 30 pc117 (by decide)
set_option maxRecDepth 100000 in
lemma pc119 : Nat.primeCounting 119 = 30 := sN 118 30 pc118 (by decide)
set_option maxRecDepth 100000 in
lemma pc120 : Nat.primeCounting 120 = 30 := sN 119 30 pc119 (by decide)
set_option maxRecDepth 100000 in
lemma pc121 : Nat.primeCounting 121 = 30 := sN 120 30 pc120 (by decide)
set_option maxRecDepth 100000 in
lemma pc122 : Nat.primeCounting 122 = 30 := sN 121 30 pc121 (by decide)
set_option maxRecDepth 100000 in
lemma pc123 : Nat.primeCounting 123 = 30 := sN 122 30 pc122 (by decide)
set_option maxRecDepth 100000 in
lemma pc124 : Nat.primeCounting 124 = 30 := sN 123 30 pc123 (by decide)
set_option maxRecDepth 100000 in
lemma pc125 : Nat.primeCounting 125 = 30 := sN 124 30 pc124 (by decide)
set_option maxRecDepth 100000 in
lemma pc126 : Nat.primeCounting 126 = 30 := sN 125 30 pc125 (by decide)
set_option maxRecDepth 100000 in
lemma pc127 : Nat.primeCounting 127 = 31 := sP 126 30 pc126 (by decide)
set_option maxRecDepth 100000 in
lemma pc128 : Nat.primeCounting 128 = 31 := sN 127 31 pc127 (by decide)
set_option maxRecDepth 100000 in
lemma pc129 : Nat.primeCounting 129 = 31 := sN 128 31 pc128 (by decide)
set_option maxRecDepth 100000 in
lemma pc130 : Nat.primeCounting 130 = 31 := sN 129 31 pc129 (by decide)
set_option maxRecDepth 100000 in
lemma pc131 : Nat.primeCounting 131 = 32 := sP 130 31 pc130 (by decide)
set_option maxRecDepth 100000 in
lemma pc132 : Nat.primeCounting 132 = 32 := sN 131 32 pc131 (by decide)
set_option maxRecDepth 100000 in
lemma pc133 : Nat.primeCounting 133 = 32 := sN 132 32 pc132 (by decide)
set_option maxRecDepth 100000 in
lemma pc134 : Nat.primeCounting 134 = 32 := sN 133 32 pc133 (by decide)
set_option maxRecDepth 100000 in
lemma pc135 : Nat.primeCounting 135 = 32 := sN 134 32 pc134 (by decide)
set_option maxRecDepth 100000 in
lemma pc136 : Nat.primeCounting 136 = 32 := sN 135 32 pc135 (by decide)
set_option maxRecDepth 100000 in
lemma pc137 : Nat.primeCounting 137 = 33 := sP 136 32 pc136 (by decide)
set_option maxRecDepth 100000 in
lemma pc138 : Nat.primeCounting 138 = 33 := sN 137 33 pc137 (by decide)
set_option maxRecDepth 100000 in
lemma pc139 : Nat.primeCounting 139 = 34 := sP 138 33 pc138 (by decide)
set_option maxRecDepth 100000 in
lemma pc140 : Nat.primeCounting 140 = 34 := sN 139 34 pc139 (by decide)
set_option maxRecDepth 100000 in
lemma pc141 : Nat.primeCounting 141 = 34 := sN 140 34 pc140 (by decide)
set_option maxRecDepth 100000 in
lemma pc142 : Nat.primeCounting 142 = 34 := sN 141 34 pc141 (by decide)
set_option maxRecDepth 100000 in
lemma pc143 : Nat.primeCounting 143 = 34 := sN 142 34 pc142 (by decide)
set_option maxRecDepth 100000 in
lemma pc144 : Nat.primeCounting 144 = 34 := sN 143 34 pc143 (by decide)
set_option maxRecDepth 100000 in
lemma pc145 : Nat.primeCounting 145 = 34 := sN 144 34 pc144 (by decide)
set_option maxRecDepth 100000 in
lemma pc146 : Nat.primeCounting 146 = 34 := sN 145 34 pc145 (by decide)
set_option maxRecDepth 100000 in
lemma pc147 : Nat.primeCounting 147 = 34 := sN 146 34 pc146 (by decide)
set_option maxRecDepth 100000 in
lemma pc148 : Nat.primeCounting 148 = 34 := sN 147 34 pc147 (by decide)
set_option maxRecDepth 100000 in
lemma pc149 : Nat.primeCounting 149 = 35 := sP 148 34 pc148 (by decide)
set_option maxRecDepth 100000 in
lemma pc150 : Nat.primeCounting 150 = 35 := sN 149 35 pc149 (by decide)
set_option maxRecDepth 100000 in
lemma pc151 : Nat.primeCounting 151 = 36 := sP 150 35 pc150 (by decide)
set_option maxRecDepth 100000 in
lemma pc152 : Nat.primeCounting 152 = 36 := sN 151 36 pc151 (by decide)
set_option maxRecDepth 100000 in
lemma pc153 : Nat.primeCounting 153 = 36 := sN 152 36 pc152 (by decide)
set_option maxRecDepth 100000 in
lemma pc154 : Nat.primeCounting 154 = 36 := sN 153 36 pc153 (by decide)
set_option maxRecDepth 100000 in
lemma pc155 : Nat.primeCounting 155 = 36 := sN 154 36 pc154 (by decide)
set_option maxRecDepth 100000 in
lemma pc156 : Nat.primeCounting 156 = 36 := sN 155 36 pc155 (by decide)
set_option maxRecDepth 100000 in
lemma pc157 : Nat.primeCounting 157 = 37 := sP 156 36 pc156 (by decide)
set_option maxRecDepth 100000 in
lemma pc158 : Nat.primeCounting 158 = 37 := sN 157 37 pc157 (by decide)
set_option maxRecDepth 100000 in
lemma pc159 : Nat.primeCounting 159 = 37 := sN 158 37 pc158 (by decide)
set_option maxRecDepth 100000 in
lemma pc160 : Nat.primeCounting 160 = 37 := sN 159 37 pc159 (by decide)
set_option maxRecDepth 100000 in
lemma pc161 : Nat.primeCounting 161 = 37 := sN 160 37 pc160 (by decide)
set_option maxRecDepth 100000 in
lemma pc162 : Nat.primeCounting 162 = 37 := sN 161 37 pc161 (by decide)
set_option maxRecDepth 100000 in
lemma pc163 : Nat.primeCounting 163 = 38 := sP 162 37 pc162 (by decide)
set_option maxRecDepth 100000 in
lemma pc164 : Nat.primeCounting 164 = 38 := sN 163 38 pc163 (by decide)
set_option maxRecDepth 100000 in
lemma pc165 : Nat.primeCounting 165 = 38 := sN 164 38 pc164 (by decide)
set_option maxRecDepth 100000 in
lemma pc166 : Nat.primeCounting 166 = 38 := sN 165 38 pc165 (by decide)
set_option maxRecDepth 100000 in
lemma pc167 : Nat.primeCounting 167 = 39 := sP 166 38 pc166 (by decide)
set_option maxRecDepth 100000 in
lemma pc168 : Nat.primeCounting 168 = 39 := sN 167 39 pc167 (by decide)
set_option maxRecDepth 100000 in
lemma pc169 : Nat.primeCounting 169 = 39 := sN 168 39 pc168 (by decide)
set_option maxRecDepth 100000 in
lemma pc170 : Nat.primeCounting 170 = 39 := sN 169 39 pc169 (by decide)
set_option maxRecDepth 100000 in
lemma pc171 : Nat.primeCounting 171 = 39 := sN 170 39 pc170 (by decide)
set_option maxRecDepth 100000 in
lemma pc172 : Nat.primeCounting 172 = 39 := sN 171 39 pc171 (by decide)
set_option maxRecDepth 100000 in
lemma pc173 : Nat.primeCounting 173 = 40 := sP 172 39 pc172 (by decide)
set_option maxRecDepth 100000 in
lemma pc174 : Nat.primeCounting 174 = 40 := sN 173 40 pc173 (by decide)
set_option maxRecDepth 100000 in
lemma pc175 : Nat.primeCounting 175 = 40 := sN 174 40 pc174 (by decide)
set_option maxRecDepth 100000 in
lemma pc176 : Nat.primeCounting 176 = 40 := sN 175 40 pc175 (by decide)
set_option maxRecDepth 100000 in
lemma pc177 : Nat.primeCounting 177 = 40 := sN 176 40 pc176 (by decide)
set_option maxRecDepth 100000 in
lemma pc178 : Nat.primeCounting 178 = 40 := sN 177 40 pc177 (by decide)
set_option maxRecDepth 100000 in
lemma pc179 : Nat.primeCounting 179 = 41 := sP 178 40 pc178 (by decide)
set_option maxRecDepth 100000 in
lemma pc180 : Nat.primeCounting 180 = 41 := sN 179 41 pc179 (by decide)
set_option maxRecDepth 100000 in
lemma pc181 : Nat.primeCounting 181 = 42 := sP 180 41 pc180 (by decide)
set_option maxRecDepth 100000 in
lemma pc182 : Nat.primeCounting 182 = 42 := sN 181 42 pc181 (by decide)
set_option maxRecDepth 100000 in
lemma pc183 : Nat.primeCounting 183 = 42 := sN 182 42 pc182 (by decide)
set_option maxRecDepth 100000 in
lemma pc184 : Nat.primeCounting 184 = 42 := sN 183 42 pc183 (by decide)
set_option maxRecDepth 100000 in
lemma pc185 : Nat.primeCounting 185 = 42 := sN 184 42 pc184 (by decide)
set_option maxRecDepth 100000 in
lemma pc186 : Nat.primeCounting 186 = 42 := sN 185 42 pc185 (by decide)
set_option maxRecDepth 100000 in
lemma pc187 : Nat.primeCounting 187 = 42 := sN 186 42 pc186 (by decide)
set_option maxRecDepth 100000 in
lemma pc188 : Nat.primeCounting 188 = 42 := sN 187 42 pc187 (by decide)
set_option maxRecDepth 100000 in
lemma pc189 : Nat.primeCounting 189 = 42 := sN 188 42 pc188 (by decide)
set_option maxRecDepth 100000 in
lemma pc190 : Nat.primeCounting 190 = 42 := sN 189 42 pc189 (by decide)
set_option maxRecDepth 100000 in
lemma pc191 : Nat.primeCounting 191 = 43 := sP 190 42 pc190 (by decide)
set_option maxRecDepth 100000 in
lemma pc192 : Nat.primeCounting 192 = 43 := sN 191 43 pc191 (by decide)
set_option maxRecDepth 100000 in
lemma pc193 : Nat.primeCounting 193 = 44 := sP 192 43 pc192 (by decide)
set_option maxRecDepth 100000 in
lemma pc194 : Nat.primeCounting 194 = 44 := sN 193 44 pc193 (by decide)
set_option maxRecDepth 100000 in
lemma pc195 : Nat.primeCounting 195 = 44 := sN 194 44 pc194 (by decide)
set_option maxRecDepth 100000 in
lemma pc196 : Nat.primeCounting 196 = 44 := sN 195 44 pc195 (by decide)
set_option maxRecDepth 100000 in
lemma pc197 : Nat.primeCounting 197 = 45 := sP 196 44 pc196 (by decide)
set_option maxRecDepth 100000 in
lemma pc198 : Nat.primeCounting 198 = 45 := sN 197 45 pc197 (by decide)
set_option maxRecDepth 100000 in
lemma pc199 : Nat.primeCounting 199 = 46 := sP 198 45 pc198 (by decide)
set_option maxRecDepth 100000 in
lemma pc200 : Nat.primeCounting 200 = 46 := sN 199 46 pc199 (by decide)
set_option maxRecDepth 100000 in
lemma pc201 : Nat.primeCounting 201 = 46 := sN 200 46 pc200 (by decide)
set_option maxRecDepth 100000 in
lemma pc202 : Nat.primeCounting 202 = 46 := sN 201 46 pc201 (by decide)
set_option maxRecDepth 100000 in
lemma pc203 : Nat.primeCounting 203 = 46 := sN 202 46 pc202 (by decide)
set_option maxRecDepth 100000 in
lemma pc204 : Nat.primeCounting 204 = 46 := sN 203 46 pc203 (by decide)
set_option maxRecDepth 100000 in
lemma pc205 : Nat.primeCounting 205 = 46 := sN 204 46 pc204 (by decide)
set_option maxRecDepth 100000 in
lemma pc206 : Nat.primeCounting 206 = 46 := sN 205 46 pc205 (by decide)
set_option maxRecDepth 100000 in
lemma pc207 : Nat.primeCounting 207 = 46 := sN 206 46 pc206 (by decide)
set_option maxRecDepth 100000 in
lemma pc208 : Nat.primeCounting 208 = 46 := sN 207 46 pc207 (by decide)
set_option maxRecDepth 100000 in
lemma pc209 : Nat.primeCounting 209 = 46 := sN 208 46 pc208 (by decide)
set_option maxRecDepth 100000 in
lemma pc210 : Nat.primeCounting 210 = 46 := sN 209 46 pc209 (by decide)
set_option maxRecDepth 100000 in
lemma pc211 : Nat.primeCounting 211 = 47 := sP 210 46 pc210 (by decide)
set_option maxRecDepth 100000 in
lemma pc212 : Nat.primeCounting 212 = 47 := sN 211 47 pc211 (by decide)
set_option maxRecDepth 100000 in
lemma pc213 : Nat.primeCounting 213 = 47 := sN 212 47 pc212 (by decide)
set_option maxRecDepth 100000 in
lemma pc214 : Nat.primeCounting 214 = 47 := sN 213 47 pc213 (by decide)
set_option maxRecDepth 100000 in
lemma pc215 : Nat.primeCounting 215 = 47 := sN 214 47 pc214 (by decide)
set_option maxRecDepth 100000 in
lemma pc216 : Nat.primeCounting 216 = 47 := sN 215 47 pc215 (by decide)
set_option maxRecDepth 100000 in
lemma pc217 : Nat.primeCounting 217 = 47 := sN 216 47 pc216 (by decide)
set_option maxRecDepth 100000 in
lemma pc218 : Nat.primeCounting 218 = 47 := sN 217 47 pc217 (by decide)
set_option maxRecDepth 100000 in
lemma pc219 : Nat.primeCounting 219 = 47 := sN 218 47 pc218 (by decide)
set_option maxRecDepth 100000 in
lemma pc220 : Nat.primeCounting 220 = 47 := sN 219 47 pc219 (by decide)
set_option maxRecDepth 100000 in
lemma pc221 : Nat.primeCounting 221 = 47 := sN 220 47 pc220 (by decide)
set_option maxRecDepth 100000 in
lemma pc222 : Nat.primeCounting 222 = 47 := sN 221 47 pc221 (by decide)
set_option maxRecDepth 100000 in
lemma pc223 : Nat.primeCounting 223 = 48 := sP 222 47 pc222 (by decide)
set_option maxRecDepth 100000 in
lemma pc224 : Nat.primeCounting 224 = 48 := sN 223 48 pc223 (by decide)
set_option maxRecDepth 100000 in
lemma pc225 : Nat.primeCounting 225 = 48 := sN 224 48 pc224 (by decide)
set_option maxRecDepth 100000 in
lemma pc226 : Nat.primeCounting 226 = 48 := sN 225 48 pc225 (by decide)
set_option maxRecDepth 100000 in
lemma pc227 : Nat.primeCounting 227 = 49 := sP 226 48 pc226 (by decide)
set_option maxRecDepth 100000 in
lemma pc228 : Nat.primeCounting 228 = 49 := sN 227 49 pc227 (by decide)
set_option maxRecDepth 100000 in
lemma pc229 : Nat.primeCounting 229 = 50 := sP 228 49 pc228 (by decide)
set_option maxRecDepth 100000 in
lemma pc230 : Nat.primeCounting 230 = 50 := sN 229 50 pc229 (by decide)
set_option maxRecDepth 100000 in
lemma pc231 : Nat.primeCounting 231 = 50 := sN 230 50 pc230 (by decide)
set_option maxRecDepth 100000 in
lemma pc232 : Nat.primeCounting 232 = 50 := sN 231 50 pc231 (by decide)
set_option maxRecDepth 100000 in
lemma pc233 : Nat.primeCounting 233 = 51 := sP 232 50 pc232 (by decide)
set_option maxRecDepth 100000 in
lemma pc234 : Nat.primeCounting 234 = 51 := sN 233 51 pc233 (by decide)
set_option maxRecDepth 100000 in
lemma pc235 : Nat.primeCounting 235 = 51 := sN 234 51 pc234 (by decide)
set_option maxRecDepth 100000 in
lemma pc236 : Nat.primeCounting 236 = 51 := sN 235 51 pc235 (by decide)
set_option maxRecDepth 100000 in
lemma pc237 : Nat.primeCounting 237 = 51 := sN 236 51 pc236 (by decide)
set_option maxRecDepth 100000 in
lemma pc238 : Nat.primeCounting 238 = 51 := sN 237 51 pc237 (by decide)
set_option maxRecDepth 100000 in
lemma pc239 : Nat.primeCounting 239 = 52 := sP 238 51 pc238 (by decide)
set_option maxRecDepth 100000 in
lemma pc240 : Nat.primeCounting 240 = 52 := sN 239 52 pc239 (by decide)
set_option maxRecDepth 100000 in
lemma pc241 : Nat.primeCounting 241 = 53 := sP 240 52 pc240 (by decide)
set_option maxRecDepth 100000 in
lemma pc242 : Nat.primeCounting 242 = 53 := sN 241 53 pc241 (by decide)
set_option maxRecDepth 100000 in
lemma pc243 : Nat.primeCounting 243 = 53 := sN 242 53 pc242 (by decide)
set_option maxRecDepth 100000 in
lemma pc244 : Nat.primeCounting 244 = 53 := sN 243 53 pc243 (by decide)
set_option maxRecDepth 100000 in
lemma pc245 : Nat.primeCounting 245 = 53 := sN 244 53 pc244 (by decide)
set_option maxRecDepth 100000 in
lemma pc246 : Nat.primeCounting 246 = 53 := sN 245 53 pc245 (by decide)
set_option maxRecDepth 100000 in
lemma pc247 : Nat.primeCounting 247 = 53 := sN 246 53 pc246 (by decide)
set_option maxRecDepth 100000 in
lemma pc248 : Nat.primeCounting 248 = 53 := sN 247 53 pc247 (by decide)
set_option maxRecDepth 100000 in
lemma pc249 : Nat.primeCounting 249 = 53 := sN 248 53 pc248 (by decide)
set_option maxRecDepth 100000 in
lemma pc250 : Nat.primeCounting 250 = 53 := sN 249 53 pc249 (by decide)
set_option maxRecDepth 100000 in
lemma pc251 : Nat.primeCounting 251 = 54 := sP 250 53 pc250 (by decide)
set_option maxRecDepth 100000 in
lemma pc252 : Nat.primeCounting 252 = 54 := sN 251 54 pc251 (by decide)
set_option maxRecDepth 100000 in
lemma pc253 : Nat.primeCounting 253 = 54 := sN 252 54 pc252 (by decide)
set_option maxRecDepth 100000 in
lemma pc254 : Nat.primeCounting 254 = 54 := sN 253 54 pc253 (by decide)
set_option maxRecDepth 100000 in
lemma pc255 : Nat.primeCounting 255 = 54 := sN 254 54 pc254 (by decide)
set_option maxRecDepth 100000 in
lemma pc256 : Nat.primeCounting 256 = 54 := sN 255 54 pc255 (by decide)
set_option maxRecDepth 100000 in
lemma pc257 : Nat.primeCounting 257 = 55 := sP 256 54 pc256 (by decide)
set_option maxRecDepth 100000 in
lemma pc258 : Nat.primeCounting 258 = 55 := sN 257 55 pc257 (by decide)
set_option maxRecDepth 100000 in
lemma pc259 : Nat.primeCounting 259 = 55 := sN 258 55 pc258 (by decide)
set_option maxRecDepth 100000 in
lemma pc260 : Nat.primeCounting 260 = 55 := sN 259 55 pc259 (by decide)
set_option maxRecDepth 100000 in
lemma pc261 : Nat.primeCounting 261 = 55 := sN 260 55 pc260 (by decide)
set_option maxRecDepth 100000 in
lemma pc262 : Nat.primeCounting 262 = 55 := sN 261 55 pc261 (by decide)
set_option maxRecDepth 100000 in
lemma pc263 : Nat.primeCounting 263 = 56 := sP 262 55 pc262 (by decide)
set_option maxRecDepth 100000 in
lemma pc264 : Nat.primeCounting 264 = 56 := sN 263 56 pc263 (by decide)
set_option maxRecDepth 100000 in
lemma pc265 : Nat.primeCounting 265 = 56 := sN 264 56 pc264 (by decide)
set_option maxRecDepth 100000 in
lemma pc266 : Nat.primeCounting 266 = 56 := sN 265 56 pc265 (by decide)
set_option maxRecDepth 100000 in
lemma pc267 : Nat.primeCounting 267 = 56 := sN 266 56 pc266 (by decide)
set_option maxRecDepth 100000 in
lemma pc268 : Nat.primeCounting 268 = 56 := sN 267 56 pc267 (by decide)
set_option maxRecDepth 100000 in
lemma pc269 : Nat.primeCounting 269 = 57 := sP 268 56 pc268 (by decide)
set_option maxRecDepth 100000 in
lemma pc270 : Nat.primeCounting 270 = 57 := sN 269 57 pc269 (by decide)
set_option maxRecDepth 100000 in
lemma pc271 : Nat.primeCounting 271 = 58 := sP 270 57 pc270 (by decide)
set_option maxRecDepth 100000 in
lemma pc272 : Nat.primeCounting 272 = 58 := sN 271 58 pc271 (by decide)
set_option maxRecDepth 100000 in
lemma pc273 : Nat.primeCounting 273 = 58 := sN 272 58 pc272 (by decide)
set_option maxRecDepth 100000 in
lemma pc274 : Nat.primeCounting 274 = 58 := sN 273 58 pc273 (by decide)
set_option maxRecDepth 100000 in
lemma pc275 : Nat.primeCounting 275 = 58 := sN 274 58 pc274 (by decide)
set_option maxRecDepth 100000 in
lemma pc276 : Nat.primeCounting 276 = 58 := sN 275 58 pc275 (by decide)
set_option maxRecDepth 100000 in
lemma pc277 : Nat.primeCounting 277 = 59 := sP 276 58 pc276 (by decide)
set_option maxRecDepth 100000 in
lemma pc278 : Nat.primeCounting 278 = 59 := sN 277 59 pc277 (by decide)
set_option maxRecDepth 100000 in
lemma pc279 : Nat.primeCounting 279 = 59 := sN 278 59 pc278 (by decide)
set_option maxRecDepth 100000 in
lemma pc280 : Nat.primeCounting 280 = 59 := sN 279 59 pc279 (by decide)
set_option maxRecDepth 100000 in
lemma pc281 : Nat.primeCounting 281 = 60 := sP 280 59 pc280 (by decide)
set_option maxRecDepth 100000 in
lemma pc282 : Nat.primeCounting 282 = 60 := sN 281 60 pc281 (by decide)
set_option maxRecDepth 100000 in
lemma pc283 : Nat.primeCounting 283 = 61 := sP 282 60 pc282 (by decide)
set_option maxRecDepth 100000 in
lemma pc284 : Nat.primeCounting 284 = 61 := sN 283 61 pc283 (by decide)
set_option maxRecDepth 100000 in
lemma pc285 : Nat.primeCounting 285 = 61 := sN 284 61 pc284 (by decide)
set_option maxRecDepth 100000 in
lemma pc286 : Nat.primeCounting 286 = 61 := sN 285 61 pc285 (by decide)
set_option maxRecDepth 100000 in
lemma pc287 : Nat.primeCounting 287 = 61 := sN 286 61 pc286 (by decide)
set_option maxRecDepth 100000 in
lemma pc288 : Nat.primeCounting 288 = 61 := sN 287 61 pc287 (by decide)
set_option maxRecDepth 100000 in
lemma pc289 : Nat.primeCounting 289 = 61 := sN 288 61 pc288 (by decide)
set_option maxRecDepth 100000 in
lemma pc290 : Nat.primeCounting 290 = 61 := sN 289 61 pc289 (by decide)
set_option maxRecDepth 100000 in
lemma pc291 : Nat.primeCounting 291 = 61 := sN 290 61 pc290 (by decide)
set_option maxRecDepth 100000 in
lemma pc292 : Nat.primeCounting 292 = 61 := sN 291 61 pc291 (by decide)
set_option maxRecDepth 100000 in
lemma pc293 : Nat.primeCounting 293 = 62 := sP 292 61 pc292 (by decide)
set_option maxRecDepth 100000 in
lemma pc294 : Nat.primeCounting 294 = 62 := sN 293 62 pc293 (by decide)
set_option maxRecDepth 100000 in
lemma pc295 : Nat.primeCounting 295 = 62 := sN 294 62 pc294 (by decide)
set_option maxRecDepth 100000 in
lemma pc296 : Nat.primeCounting 296 = 62 := sN 295 62 pc295 (by decide)
set_option maxRecDepth 100000 in
lemma pc297 : Nat.primeCounting 297 = 62 := sN 296 62 pc296 (by decide)
set_option maxRecDepth 100000 in
lemma pc298 : Nat.primeCounting 298 = 62 := sN 297 62 pc297 (by decide)
set_option maxRecDepth 100000 in
lemma pc299 : Nat.primeCounting 299 = 62 := sN 298 62 pc298 (by decide)
set_option maxRecDepth 100000 in
lemma pc300 : Nat.primeCounting 300 = 62 := sN 299 62 pc299 (by decide)
set_option maxRecDepth 100000 in
lemma pc301 : Nat.primeCounting 301 = 62 := sN 300 62 pc300 (by decide)
set_option maxRecDepth 100000 in
lemma pc302 : Nat.primeCounting 302 = 62 := sN 301 62 pc301 (by decide)
set_option maxRecDepth 100000 in
lemma pc303 : Nat.primeCounting 303 = 62 := sN 302 62 pc302 (by decide)
set_option maxRecDepth 100000 in
lemma pc304 : Nat.primeCounting 304 = 62 := sN 303 62 pc303 (by decide)
set_option maxRecDepth 100000 in
lemma pc305 : Nat.primeCounting 305 = 62 := sN 304 62 pc304 (by decide)
set_option maxRecDepth 100000 in
lemma pc306 : Nat.primeCounting 306 = 62 := sN 305 62 pc305 (by decide)
set_option maxRecDepth 100000 in
lemma pc307 : Nat.primeCounting 307 = 63 := sP 306 62 pc306 (by decide)
set_option maxRecDepth 100000 in
lemma pc308 : Nat.primeCounting 308 = 63 := sN 307 63 pc307 (by decide)
set_option maxRecDepth 100000 in
lemma pc309 : Nat.primeCounting 309 = 63 := sN 308 63 pc308 (by decide)
set_option maxRecDepth 100000 in
lemma pc310 : Nat.primeCounting 310 = 63 := sN 309 63 pc309 (by decide)
set_option maxRecDepth 100000 in
lemma pc311 : Nat.primeCounting 311 = 64 := sP 310 63 pc310 (by decide)
set_option maxRecDepth 100000 in
lemma pc312 : Nat.primeCounting 312 = 64 := sN 311 64 pc311 (by decide)
set_option maxRecDepth 100000 in
lemma pc313 : Nat.primeCounting 313 = 65 := sP 312 64 pc312 (by decide)
set_option maxRecDepth 100000 in
lemma pc314 : Nat.primeCounting 314 = 65 := sN 313 65 pc313 (by decide)
set_option maxRecDepth 100000 in
lemma pc315 : Nat.primeCounting 315 = 65 := sN 314 65 pc314 (by decide)
set_option maxRecDepth 100000 in
lemma pc316 : Nat.primeCounting 316 = 65 := sN 315 65 pc315 (by decide)
set_option maxRecDepth 100000 in
lemma pc317 : Nat.primeCounting 317 = 66 := sP 316 65 pc316 (by decide)
set_option maxRecDepth 100000 in
lemma pc318 : Nat.primeCounting 318 = 66 := sN 317 66 pc317 (by decide)
set_option maxRecDepth 100000 in
lemma pc319 : Nat.primeCounting 319 = 66 := sN 318 66 pc318 (by decide)
set_option maxRecDepth 100000 in
lemma pc320 : Nat.primeCounting 320 = 66 := sN 319 66 pc319 (by decide)
set_option maxRecDepth 100000 in
lemma pc321 : Nat.primeCounting 321 = 66 := sN 320 66 pc320 (by decide)
set_option maxRecDepth 100000 in
lemma pc322 : Nat.primeCounting 322 = 66 := sN 321 66 pc321 (by decide)
set_option maxRecDepth 100000 in
lemma pc323 : Nat.primeCounting 323 = 66 := sN 322 66 pc322 (by decide)
set_option maxRecDepth 100000 in
lemma pc324 : Nat.primeCounting 324 = 66 := sN 323 66 pc323 (by decide)
set_option maxRecDepth 100000 in
lemma pc325 : Nat.primeCounting 325 = 66 := sN 324 66 pc324 (by decide)
set_option maxRecDepth 100000 in
lemma pc326 : Nat.primeCounting 326 = 66 := sN 325 66 pc325 (by decide)
set_option maxRecDepth 100000 in
lemma pc327 : Nat.primeCounting 327 = 66 := sN 326 66 pc326 (by decide)
set_option maxRecDepth 100000 in
lemma pc328 : Nat.primeCounting 328 = 66 := sN 327 66 pc327 (by decide)
set_option maxRecDepth 100000 in
lemma pc329 : Nat.primeCounting 329 = 66 := sN 328 66 pc328 (by decide)
set_option maxRecDepth 100000 in
lemma pc330 : Nat.primeCounting 330 = 66 := sN 329 66 pc329 (by decide)
set_option maxRecDepth 100000 in
lemma pc331 : Nat.primeCounting 331 = 67 := sP 330 66 pc330 (by decide)
set_option maxRecDepth 100000 in
lemma pc332 : Nat.primeCounting 332 = 67 := sN 331 67 pc331 (by decide)
set_option maxRecDepth 100000 in
lemma pc333 : Nat.primeCounting 333 = 67 := sN 332 67 pc332 (by decide)
set_option maxRecDepth 100000 in
lemma pc334 : Nat.primeCounting 334 = 67 := sN 333 67 pc333 (by decide)
set_option maxRecDepth 100000 in
lemma pc335 : Nat.primeCounting 335 = 67 := sN 334 67 pc334 (by decide)
set_option maxRecDepth 100000 in
lemma pc336 : Nat.primeCounting 336 = 67 := sN 335 67 pc335 (by decide)
set_option maxRecDepth 100000 in
lemma pc337 : Nat.primeCounting 337 = 68 := sP 336 67 pc336 (by decide)
set_option maxRecDepth 100000 in
lemma pc338 : Nat.primeCounting 338 = 68 := sN 337 68 pc337 (by decide)
set_option maxRecDepth 100000 in
lemma pc339 : Nat.primeCounting 339 = 68 := sN 338 68 pc338 (by decide)
set_option maxRecDepth 100000 in
lemma pc340 : Nat.primeCounting 340 = 68 := sN 339 68 pc339 (by decide)
set_option maxRecDepth 100000 in
lemma pc341 : Nat.primeCounting 341 = 68 := sN 340 68 pc340 (by decide)
set_option maxRecDepth 100000 in
lemma pc342 : Nat.primeCounting 342 = 68 := sN 341 68 pc341 (by decide)
set_option maxRecDepth 100000 in
lemma pc343 : Nat.primeCounting 343 = 68 := sN 342 68 pc342 (by decide)
set_option maxRecDepth 100000 in
lemma pc344 : Nat.primeCounting 344 = 68 := sN 343 68 pc343 (by decide)
set_option maxRecDepth 100000 in
lemma pc345 : Nat.primeCounting 345 = 68 := sN 344 68 pc344 (by decide)
set_option maxRecDepth 100000 in
lemma pc346 : Nat.primeCounting 346 = 68 := sN 345 68 pc345 (by decide)
set_option maxRecDepth 100000 in
lemma pc347 : Nat.primeCounting 347 = 69 := sP 346 68 pc346 (by decide)
set_option maxRecDepth 100000 in
lemma pc348 : Nat.primeCounting 348 = 69 := sN 347 69 pc347 (by decide)
set_option maxRecDepth 100000 in
lemma pc349 : Nat.primeCounting 349 = 70 := sP 348 69 pc348 (by decide)
set_option maxRecDepth 100000 in
lemma pc350 : Nat.primeCounting 350 = 70 := sN 349 70 pc349 (by decide)
set_option maxRecDepth 100000 in
lemma pc351 : Nat.primeCounting 351 = 70 := sN 350 70 pc350 (by decide)
set_option maxRecDepth 100000 in
lemma pc352 : Nat.primeCounting 352 = 70 := sN 351 70 pc351 (by decide)
set_option maxRecDepth 100000 in
lemma pc353 : Nat.primeCounting 353 = 71 := sP 352 70 pc352 (by decide)
set_option maxRecDepth 100000 in
lemma pc354 : Nat.primeCounting 354 = 71 := sN 353 71 pc353 (by decide)
set_option maxRecDepth 100000 in
lemma pc355 : Nat.primeCounting 355 = 71 := sN 354 71 pc354 (by decide)
set_option maxRecDepth 100000 in
lemma pc356 : Nat.primeCounting 356 = 71 := sN 355 71 pc355 (by decide)
set_option maxRecDepth 100000 in
lemma pc357 : Nat.primeCounting 357 = 71 := sN 356 71 pc356 (by decide)
set_option maxRecDepth 100000 in
lemma pc358 : Nat.primeCounting 358 = 71 := sN 357 71 pc357 (by decide)
set_option maxRecDepth 100000 in
lemma pc359 : Nat.primeCounting 359 = 72 := sP 358 71 pc358 (by decide)
set_option maxRecDepth 100000 in
lemma pc360 : Nat.primeCounting 360 = 72 := sN 359 72 pc359 (by decide)
set_option maxRecDepth 100000 in
lemma pc361 : Nat.primeCounting 361 = 72 := sN 360 72 pc360 (by decide)
set_option maxRecDepth 100000 in
lemma pc362 : Nat.primeCounting 362 = 72 := sN 361 72 pc361 (by decide)
set_option maxRecDepth 100000 in
lemma pc363 : Nat.primeCounting 363 = 72 := sN 362 72 pc362 (by decide)
set_option maxRecDepth 100000 in
lemma pc364 : Nat.primeCounting 364 = 72 := sN 363 72 pc363 (by decide)
set_option maxRecDepth 100000 in
lemma pc365 : Nat.primeCounting 365 = 72 := sN 364 72 pc364 (by decide)
set_option maxRecDepth 100000 in
lemma pc366 : Nat.primeCounting 366 = 72 := sN 365 72 pc365 (by decide)
set_option maxRecDepth 100000 in
lemma pc367 : Nat.primeCounting 367 = 73 := sP 366 72 pc366 (by decide)
set_option maxRecDepth 100000 in
lemma pc368 : Nat.primeCounting 368 = 73 := sN 367 73 pc367 (by decide)
set_option maxRecDepth 100000 in
lemma pc369 : Nat.primeCounting 369 = 73 := sN 368 73 pc368 (by decide)
set_option maxRecDepth 100000 in
lemma pc370 : Nat.primeCounting 370 = 73 := sN 369 73 pc369 (by decide)
set_option maxRecDepth 100000 in
lemma pc371 : Nat.primeCounting 371 = 73 := sN 370 73 pc370 (by decide)
set_option maxRecDepth 100000 in
lemma pc372 : Nat.primeCounting 372 = 73 := sN 371 73 pc371 (by decide)
set_option maxRecDepth 100000 in
lemma pc373 : Nat.primeCounting 373 = 74 := sP 372 73 pc372 (by decide)
set_option maxRecDepth 100000 in
lemma pc374 : Nat.primeCounting 374 = 74 := sN 373 74 pc373 (by decide)
set_option maxRecDepth 100000 in
lemma pc375 : Nat.primeCounting 375 = 74 := sN 374 74 pc374 (by decide)
set_option maxRecDepth 100000 in
lemma pc376 : Nat.primeCounting 376 = 74 := sN 375 74 pc375 (by decide)
set_option maxRecDepth 100000 in
lemma pc377 : Nat.primeCounting 377 = 74 := sN 376 74 pc376 (by decide)
set_option maxRecDepth 100000 in
lemma pc378 : Nat.primeCounting 378 = 74 := sN 377 74 pc377 (by decide)
set_option maxRecDepth 100000 in
lemma pc379 : Nat.primeCounting 379 = 75 := sP 378 74 pc378 (by decide)
set_option maxRecDepth 100000 in
lemma pc380 : Nat.primeCounting 380 = 75 := sN 379 75 pc379 (by decide)
set_option maxRecDepth 100000 in
lemma pc381 : Nat.primeCounting 381 = 75 := sN 380 75 pc380 (by decide)
set_option maxRecDepth 100000 in
lemma pc382 : Nat.primeCounting 382 = 75 := sN 381 75 pc381 (by decide)
set_option maxRecDepth 100000 in
lemma pc383 : Nat.primeCounting 383 = 76 := sP 382 75 pc382 (by decide)
set_option maxRecDepth 100000 in
lemma pc384 : Nat.primeCounting 384 = 76 := sN 383 76 pc383 (by decide)
set_option maxRecDepth 100000 in
lemma pc385 : Nat.primeCounting 385 = 76 := sN 384 76 pc384 (by decide)
set_option maxRecDepth 100000 in
lemma pc386 : Nat.primeCounting 386 = 76 := sN 385 76 pc385 (by decide)
set_option maxRecDepth 100000 in
lemma pc387 : Nat.primeCounting 387 = 76 := sN 386 76 pc386 (by decide)
set_option maxRecDepth 100000 in
lemma pc388 : Nat.primeCounting 388 = 76 := sN 387 76 pc387 (by decide)
set_option maxRecDepth 100000 in
lemma pc389 : Nat.primeCounting 389 = 77 := sP 388 76 pc388 (by decide)
set_option maxRecDepth 100000 in
lemma pc390 : Nat.primeCounting 390 = 77 := sN 389 77 pc389 (by decide)
set_option maxRecDepth 100000 in
lemma pc391 : Nat.primeCounting 391 = 77 := sN 390 77 pc390 (by decide)
set_option maxRecDepth 100000 in
lemma pc392 : Nat.primeCounting 392 = 77 := sN 391 77 pc391 (by decide)
set_option maxRecDepth 100000 in
lemma pc393 : Nat.primeCounting 393 = 77 := sN 392 77 pc392 (by decide)
set_option maxRecDepth 100000 in
lemma pc394 : Nat.primeCounting 394 = 77 := sN 393 77 pc393 (by decide)
set_option maxRecDepth 100000 in
lemma pc395 : Nat.primeCounting 395 = 77 := sN 394 77 pc394 (by decide)
set_option maxRecDepth 100000 in
lemma pc396 : Nat.primeCounting 396 = 77 := sN 395 77 pc395 (by decide)
set_option maxRecDepth 100000 in
lemma pc397 : Nat.primeCounting 397 = 78 := sP 396 77 pc396 (by decide)
set_option maxRecDepth 100000 in
lemma pc398 : Nat.primeCounting 398 = 78 := sN 397 78 pc397 (by decide)
set_option maxRecDepth 100000 in
lemma pc399 : Nat.primeCounting 399 = 78 := sN 398 78 pc398 (by decide)
set_option maxRecDepth 100000 in
lemma pc400 : Nat.primeCounting 400 = 78 := sN 399 78 pc399 (by decide)
set_option maxRecDepth 100000 in
lemma pc401 : Nat.primeCounting 401 = 79 := sP 400 78 pc400 (by decide)
set_option maxRecDepth 100000 in
lemma pc402 : Nat.primeCounting 402 = 79 := sN 401 79 pc401 (by decide)
set_option maxRecDepth 100000 in
lemma pc403 : Nat.primeCounting 403 = 79 := sN 402 79 pc402 (by decide)
set_option maxRecDepth 100000 in
lemma pc404 : Nat.primeCounting 404 = 79 := sN 403 79 pc403 (by decide)
set_option maxRecDepth 100000 in
lemma pc405 : Nat.primeCounting 405 = 79 := sN 404 79 pc404 (by decide)
set_option maxRecDepth 100000 in
lemma pc406 : Nat.primeCounting 406 = 79 := sN 405 79 pc405 (by decide)
set_option maxRecDepth 100000 in
lemma pc407 : Nat.primeCounting 407 = 79 := sN 406 79 pc406 (by decide)
set_option maxRecDepth 100000 in
lemma pc408 : Nat.primeCounting 408 = 79 := sN 407 79 pc407 (by decide)
set_option maxRecDepth 100000 in
lemma pc409 : Nat.primeCounting 409 = 80 := sP 408 79 pc408 (by decide)
set_option maxRecDepth 100000 in
lemma pc410 : Nat.primeCounting 410 = 80 := sN 409 80 pc409 (by decide)
set_option maxRecDepth 100000 in
lemma pc411 : Nat.primeCounting 411 = 80 := sN 410 80 pc410 (by decide)
set_option maxRecDepth 100000 in
lemma pc412 : Nat.primeCounting 412 = 80 := sN 411 80 pc411 (by decide)
set_option maxRecDepth 100000 in
lemma pc413 : Nat.primeCounting 413 = 80 := sN 412 80 pc412 (by decide)
set_option maxRecDepth 100000 in
lemma pc414 : Nat.primeCounting 414 = 80 := sN 413 80 pc413 (by decide)
set_option maxRecDepth 100000 in
lemma pc415 : Nat.primeCounting 415 = 80 := sN 414 80 pc414 (by decide)
set_option maxRecDepth 100000 in
lemma pc416 : Nat.primeCounting 416 = 80 := sN 415 80 pc415 (by decide)
set_option maxRecDepth 100000 in
lemma pc417 : Nat.primeCounting 417 = 80 := sN 416 80 pc416 (by decide)
set_option maxRecDepth 100000 in
lemma pc418 : Nat.primeCounting 418 = 80 := sN 417 80 pc417 (by decide)
set_option maxRecDepth 100000 in
lemma pc419 : Nat.primeCounting 419 = 81 := sP 418 80 pc418 (by decide)
set_option maxRecDepth 100000 in
lemma pc420 : Nat.primeCounting 420 = 81 := sN 419 81 pc419 (by decide)
set_option maxRecDepth 100000 in
lemma pc421 : Nat.primeCounting 421 = 82 := sP 420 81 pc420 (by decide)
set_option maxRecDepth 100000 in
lemma pc422 : Nat.primeCounting 422 = 82 := sN 421 82 pc421 (by decide)
set_option maxRecDepth 100000 in
lemma pc423 : Nat.primeCounting 423 = 82 := sN 422 82 pc422 (by decide)
set_option maxRecDepth 100000 in
lemma pc424 : Nat.primeCounting 424 = 82 := sN 423 82 pc423 (by decide)
set_option maxRecDepth 100000 in
lemma pc425 : Nat.primeCounting 425 = 82 := sN 424 82 pc424 (by decide)
set_option maxRecDepth 100000 in
lemma pc426 : Nat.primeCounting 426 = 82 := sN 425 82 pc425 (by decide)
set_option maxRecDepth 100000 in
lemma pc427 : Nat.primeCounting 427 = 82 := sN 426 82 pc426 (by decide)
set_option maxRecDepth 100000 in
lemma pc428 : Nat.primeCounting 428 = 82 := sN 427 82 pc427 (by decide)
set_option maxRecDepth 100000 in
lemma pc429 : Nat.primeCounting 429 = 82 := sN 428 82 pc428 (by decide)
set_option maxRecDepth 100000 in
lemma pc430 : Nat.primeCounting 430 = 82 := sN 429 82 pc429 (by decide)
set_option maxRecDepth 100000 in
lemma pc431 : Nat.primeCounting 431 = 83 := sP 430 82 pc430 (by decide)
set_option maxRecDepth 100000 in
lemma pc432 : Nat.primeCounting 432 = 83 := sN 431 83 pc431 (by decide)
set_option maxRecDepth 100000 in
lemma pc433 : Nat.primeCounting 433 = 84 := sP 432 83 pc432 (by decide)
set_option maxRecDepth 100000 in
lemma pc434 : Nat.primeCounting 434 = 84 := sN 433 84 pc433 (by decide)
set_option maxRecDepth 100000 in
lemma pc435 : Nat.primeCounting 435 = 84 := sN 434 84 pc434 (by decide)
set_option maxRecDepth 100000 in
lemma pc436 : Nat.primeCounting 436 = 84 := sN 435 84 pc435 (by decide)
set_option maxRecDepth 100000 in
lemma pc437 : Nat.primeCounting 437 = 84 := sN 436 84 pc436 (by decide)
set_option maxRecDepth 100000 in
lemma pc438 : Nat.primeCounting 438 = 84 := sN 437 84 pc437 (by decide)
set_option maxRecDepth 100000 in
lemma pc439 : Nat.primeCounting 439 = 85 := sP 438 84 pc438 (by decide)
set_option maxRecDepth 100000 in
lemma pc440 : Nat.primeCounting 440 = 85 := sN 439 85 pc439 (by decide)
set_option maxRecDepth 100000 in
lemma pc441 : Nat.primeCounting 441 = 85 := sN 440 85 pc440 (by decide)
set_option maxRecDepth 100000 in
lemma pc442 : Nat.primeCounting 442 = 85 := sN 441 85 pc441 (by decide)
set_option maxRecDepth 100000 in
lemma pc443 : Nat.primeCounting 443 = 86 := sP 442 85 pc442 (by decide)
set_option maxRecDepth 100000 in
lemma pc444 : Nat.primeCounting 444 = 86 := sN 443 86 pc443 (by decide)
set_option maxRecDepth 100000 in
lemma pc445 : Nat.primeCounting 445 = 86 := sN 444 86 pc444 (by decide)
set_option maxRecDepth 100000 in
lemma pc446 : Nat.primeCounting 446 = 86 := sN 445 86 pc445 (by decide)
set_option maxRecDepth 100000 in
lemma pc447 : Nat.primeCounting 447 = 86 := sN 446 86 pc446 (by decide)
set_option maxRecDepth 100000 in
lemma pc448 : Nat.primeCounting 448 = 86 := sN 447 86 pc447 (by decide)
set_option maxRecDepth 100000 in
lemma pc449 : Nat.primeCounting 449 = 87 := sP 448 86 pc448 (by decide)
set_option maxRecDepth 100000 in
lemma pc450 : Nat.primeCounting 450 = 87 := sN 449 87 pc449 (by decide)
set_option maxRecDepth 100000 in
lemma pc451 : Nat.primeCounting 451 = 87 := sN 450 87 pc450 (by decide)
set_option maxRecDepth 100000 in
lemma pc452 : Nat.primeCounting 452 = 87 := sN 451 87 pc451 (by decide)
set_option maxRecDepth 100000 in
lemma pc453 : Nat.primeCounting 453 = 87 := sN 452 87 pc452 (by decide)
set_option maxRecDepth 100000 in
lemma pc454 : Nat.primeCounting 454 = 87 := sN 453 87 pc453 (by decide)
set_option maxRecDepth 100000 in
lemma pc455 : Nat.primeCounting 455 = 87 := sN 454 87 pc454 (by decide)
set_option maxRecDepth 100000 in
lemma pc456 : Nat.primeCounting 456 = 87 := sN 455 87 pc455 (by decide)
set_option maxRecDepth 100000 in
lemma pc457 : Nat.primeCounting 457 = 88 := sP 456 87 pc456 (by decide)
set_option maxRecDepth 100000 in
lemma pc458 : Nat.primeCounting 458 = 88 := sN 457 88 pc457 (by decide)
set_option maxRecDepth 100000 in
lemma pc459 : Nat.primeCounting 459 = 88 := sN 458 88 pc458 (by decide)
set_option maxRecDepth 100000 in
lemma pc460 : Nat.primeCounting 460 = 88 := sN 459 88 pc459 (by decide)
set_option maxRecDepth 100000 in
lemma pc461 : Nat.primeCounting 461 = 89 := sP 460 88 pc460 (by decide)
set_option maxRecDepth 100000 in
lemma pc462 : Nat.primeCounting 462 = 89 := sN 461 89 pc461 (by decide)
set_option maxRecDepth 100000 in
lemma pc463 : Nat.primeCounting 463 = 90 := sP 462 89 pc462 (by decide)
set_option maxRecDepth 100000 in
lemma pc464 : Nat.primeCounting 464 = 90 := sN 463 90 pc463 (by decide)
set_option maxRecDepth 100000 in
lemma pc465 : Nat.primeCounting 465 = 90 := sN 464 90 pc464 (by decide)
set_option maxRecDepth 100000 in
lemma pc466 : Nat.primeCounting 466 = 90 := sN 465 90 pc465 (by decide)
set_option maxRecDepth 100000 in
lemma pc467 : Nat.primeCounting 467 = 91 := sP 466 90 pc466 (by decide)
set_option maxRecDepth 100000 in
lemma pc468 : Nat.primeCounting 468 = 91 := sN 467 91 pc467 (by decide)
set_option maxRecDepth 100000 in
lemma pc469 : Nat.primeCounting 469 = 91 := sN 468 91 pc468 (by decide)
set_option maxRecDepth 100000 in
lemma pc470 : Nat.primeCounting 470 = 91 := sN 469 91 pc469 (by decide)
set_option maxRecDepth 100000 in
lemma pc471 : Nat.primeCounting 471 = 91 := sN 470 91 pc470 (by decide)
set_option maxRecDepth 100000 in
lemma pc472 : Nat.primeCounting 472 = 91 := sN 471 91 pc471 (by decide)
set_option maxRecDepth 100000 in
lemma pc473 : Nat.primeCounting 473 = 91 := sN 472 91 pc472 (by decide)
set_option maxRecDepth 100000 in
lemma pc474 : Nat.primeCounting 474 = 91 := sN 473 91 pc473 (by decide)
set_option maxRecDepth 100000 in
lemma pc475 : Nat.primeCounting 475 = 91 := sN 474 91 pc474 (by decide)
set_option maxRecDepth 100000 in
lemma pc476 : Nat.primeCounting 476 = 91 := sN 475 91 pc475 (by decide)
set_option maxRecDepth 100000 in
lemma pc477 : Nat.primeCounting 477 = 91 := sN 476 91 pc476 (by decide)
set_option maxRecDepth 100000 in
lemma pc478 : Nat.primeCounting 478 = 91 := sN 477 91 pc477 (by decide)
set_option maxRecDepth 100000 in
lemma pc479 : Nat.primeCounting 479 = 92 := sP 478 91 pc478 (by decide)
set_option maxRecDepth 100000 in
lemma pc480 : Nat.primeCounting 480 = 92 := sN 479 92 pc479 (by decide)
set_option maxRecDepth 100000 in
lemma pc481 : Nat.primeCounting 481 = 92 := sN 480 92 pc480 (by decide)
set_option maxRecDepth 100000 in
lemma pc482 : Nat.primeCounting 482 = 92 := sN 481 92 pc481 (by decide)
set_option maxRecDepth 100000 in
lemma pc483 : Nat.primeCounting 483 = 92 := sN 482 92 pc482 (by decide)
set_option maxRecDepth 100000 in
lemma pc484 : Nat.primeCounting 484 = 92 := sN 483 92 pc483 (by decide)
set_option maxRecDepth 100000 in
lemma pc485 : Nat.primeCounting 485 = 92 := sN 484 92 pc484 (by decide)
set_option maxRecDepth 100000 in
lemma pc486 : Nat.primeCounting 486 = 92 := sN 485 92 pc485 (by decide)
set_option maxRecDepth 100000 in
lemma pc487 : Nat.primeCounting 487 = 93 := sP 486 92 pc486 (by decide)
set_option maxRecDepth 100000 in
lemma pc488 : Nat.primeCounting 488 = 93 := sN 487 93 pc487 (by decide)
set_option maxRecDepth 100000 in
lemma pc489 : Nat.primeCounting 489 = 93 := sN 488 93 pc488 (by decide)
set_option maxRecDepth 100000 in
lemma pc490 : Nat.primeCounting 490 = 93 := sN 489 93 pc489 (by decide)
set_option maxRecDepth 100000 in
lemma pc491 : Nat.primeCounting 491 = 94 := sP 490 93 pc490 (by decide)
set_option maxRecDepth 100000 in
lemma pc492 : Nat.primeCounting 492 = 94 := sN 491 94 pc491 (by decide)
set_option maxRecDepth 100000 in
lemma pc493 : Nat.primeCounting 493 = 94 := sN 492 94 pc492 (by decide)
set_option maxRecDepth 100000 in
lemma pc494 : Nat.primeCounting 494 = 94 := sN 493 94 pc493 (by decide)
set_option maxRecDepth 100000 in
lemma pc495 : Nat.primeCounting 495 = 94 := sN 494 94 pc494 (by decide)
set_option maxRecDepth 100000 in
lemma pc496 : Nat.primeCounting 496 = 94 := sN 495 94 pc495 (by decide)
set_option maxRecDepth 100000 in
lemma pc497 : Nat.primeCounting 497 = 94 := sN 496 94 pc496 (by decide)
set_option maxRecDepth 100000 in
lemma pc498 : Nat.primeCounting 498 = 94 := sN 497 94 pc497 (by decide)
set_option maxRecDepth 100000 in
lemma pc499 : Nat.primeCounting 499 = 95 := sP 498 94 pc498 (by decide)
set_option maxRecDepth 100000 in
lemma pc500 : Nat.primeCounting 500 = 95 := sN 499 95 pc499 (by decide)
set_option maxRecDepth 100000 in
lemma pc501 : Nat.primeCounting 501 = 95 := sN 500 95 pc500 (by decide)
set_option maxRecDepth 100000 in
lemma pc502 : Nat.primeCounting 502 = 95 := sN 501 95 pc501 (by decide)
set_option maxRecDepth 100000 in
lemma pc503 : Nat.primeCounting 503 = 96 := sP 502 95 pc502 (by decide)
set_option maxRecDepth 100000 in
lemma pc504 : Nat.primeCounting 504 = 96 := sN 503 96 pc503 (by decide)
set_option maxRecDepth 100000 in
lemma pc505 : Nat.primeCounting 505 = 96 := sN 504 96 pc504 (by decide)
set_option maxRecDepth 100000 in
lemma pc506 : Nat.primeCounting 506 = 96 := sN 505 96 pc505 (by decide)
set_option maxRecDepth 100000 in
lemma pc507 : Nat.primeCounting 507 = 96 := sN 506 96 pc506 (by decide)
set_option maxRecDepth 100000 in
lemma pc508 : Nat.primeCounting 508 = 96 := sN 507 96 pc507 (by decide)
set_option maxRecDepth 100000 in
lemma pc509 : Nat.primeCounting 509 = 97 := sP 508 96 pc508 (by decide)
set_option maxRecDepth 100000 in
lemma pc510 : Nat.primeCounting 510 = 97 := sN 509 97 pc509 (by decide)
set_option maxRecDepth 100000 in
lemma pc511 : Nat.primeCounting 511 = 97 := sN 510 97 pc510 (by decide)
set_option maxRecDepth 100000 in
lemma pc512 : Nat.primeCounting 512 = 97 := sN 511 97 pc511 (by decide)
set_option maxRecDepth 100000 in
lemma pc513 : Nat.primeCounting 513 = 97 := sN 512 97 pc512 (by decide)
set_option maxRecDepth 100000 in
lemma pc514 : Nat.primeCounting 514 = 97 := sN 513 97 pc513 (by decide)
set_option maxRecDepth 100000 in
lemma pc515 : Nat.primeCounting 515 = 97 := sN 514 97 pc514 (by decide)
set_option maxRecDepth 100000 in
lemma pc516 : Nat.primeCounting 516 = 97 := sN 515 97 pc515 (by decide)
set_option maxRecDepth 100000 in
lemma pc517 : Nat.primeCounting 517 = 97 := sN 516 97 pc516 (by decide)
set_option maxRecDepth 100000 in
lemma pc518 : Nat.primeCounting 518 = 97 := sN 517 97 pc517 (by decide)
set_option maxRecDepth 100000 in
lemma pc519 : Nat.primeCounting 519 = 97 := sN 518 97 pc518 (by decide)
set_option maxRecDepth 100000 in
lemma pc520 : Nat.primeCounting 520 = 97 := sN 519 97 pc519 (by decide)
set_option maxRecDepth 100000 in
lemma pc521 : Nat.primeCounting 521 = 98 := sP 520 97 pc520 (by decide)
set_option maxRecDepth 100000 in
lemma pc522 : Nat.primeCounting 522 = 98 := sN 521 98 pc521 (by decide)
set_option maxRecDepth 100000 in
lemma pc523 : Nat.primeCounting 523 = 99 := sP 522 98 pc522 (by decide)
set_option maxRecDepth 100000 in
lemma pc524 : Nat.primeCounting 524 = 99 := sN 523 99 pc523 (by decide)
set_option maxRecDepth 100000 in
lemma pc525 : Nat.primeCounting 525 = 99 := sN 524 99 pc524 (by decide)
set_option maxRecDepth 100000 in
lemma pc526 : Nat.primeCounting 526 = 99 := sN 525 99 pc525 (by decide)
set_option maxRecDepth 100000 in
lemma pc527 : Nat.primeCounting 527 = 99 := sN 526 99 pc526 (by decide)
set_option maxRecDepth 100000 in
lemma pc528 : Nat.primeCounting 528 = 99 := sN 527 99 pc527 (by decide)
set_option maxRecDepth 100000 in
lemma pc529 : Nat.primeCounting 529 = 99 := sN 528 99 pc528 (by decide)
set_option maxRecDepth 100000 in
lemma pc530 : Nat.primeCounting 530 = 99 := sN 529 99 pc529 (by decide)
set_option maxRecDepth 100000 in
lemma pc531 : Nat.primeCounting 531 = 99 := sN 530 99 pc530 (by decide)
set_option maxRecDepth 100000 in
lemma pc532 : Nat.primeCounting 532 = 99 := sN 531 99 pc531 (by decide)
set_option maxRecDepth 100000 in
lemma pc533 : Nat.primeCounting 533 = 99 := sN 532 99 pc532 (by decide)
set_option maxRecDepth 100000 in
lemma pc534 : Nat.primeCounting 534 = 99 := sN 533 99 pc533 (by decide)
set_option maxRecDepth 100000 in
lemma pc535 : Nat.primeCounting 535 = 99 := sN 534 99 pc534 (by decide)
set_option maxRecDepth 100000 in
lemma pc536 : Nat.primeCounting 536 = 99 := sN 535 99 pc535 (by decide)
set_option maxRecDepth 100000 in
lemma pc537 : Nat.primeCounting 537 = 99 := sN 536 99 pc536 (by decide)
set_option maxRecDepth 100000 in
lemma pc538 : Nat.primeCounting 538 = 99 := sN 537 99 pc537 (by decide)
set_option maxRecDepth 100000 in
lemma pc539 : Nat.primeCounting 539 = 99 := sN 538 99 pc538 (by decide)
set_option maxRecDepth 100000 in
lemma pc540 : Nat.primeCounting 540 = 99 := sN 539 99 pc539 (by decide)
set_option maxRecDepth 100000 in
lemma pc541 : Nat.primeCounting 541 = 100 := sP 540 99 pc540 (by decide)
set_option maxRecDepth 100000 in
lemma pc542 : Nat.primeCounting 542 = 100 := sN 541 100 pc541 (by decide)
set_option maxRecDepth 100000 in
lemma pc543 : Nat.primeCounting 543 = 100 := sN 542 100 pc542 (by decide)
set_option maxRecDepth 100000 in
lemma pc544 : Nat.primeCounting 544 = 100 := sN 543 100 pc543 (by decide)
set_option maxRecDepth 100000 in
lemma pc545 : Nat.primeCounting 545 = 100 := sN 544 100 pc544 (by decide)
set_option maxRecDepth 100000 in
lemma pc546 : Nat.primeCounting 546 = 100 := sN 545 100 pc545 (by decide)
set_option maxRecDepth 100000 in
lemma pc547 : Nat.primeCounting 547 = 101 := sP 546 100 pc546 (by decide)
set_option maxRecDepth 100000 in
lemma pc548 : Nat.primeCounting 548 = 101 := sN 547 101 pc547 (by decide)
set_option maxRecDepth 100000 in
lemma pc549 : Nat.primeCounting 549 = 101 := sN 548 101 pc548 (by decide)
set_option maxRecDepth 100000 in
lemma pc550 : Nat.primeCounting 550 = 101 := sN 549 101 pc549 (by decide)
set_option maxRecDepth 100000 in
lemma pc551 : Nat.primeCounting 551 = 101 := sN 550 101 pc550 (by decide)
set_option maxRecDepth 100000 in
lemma pc552 : Nat.primeCounting 552 = 101 := sN 551 101 pc551 (by decide)
set_option maxRecDepth 100000 in
lemma pc553 : Nat.primeCounting 553 = 101 := sN 552 101 pc552 (by decide)
set_option maxRecDepth 100000 in
lemma pc554 : Nat.primeCounting 554 = 101 := sN 553 101 pc553 (by decide)
set_option maxRecDepth 100000 in
lemma pc555 : Nat.primeCounting 555 = 101 := sN 554 101 pc554 (by decide)
set_option maxRecDepth 100000 in
lemma pc556 : Nat.primeCounting 556 = 101 := sN 555 101 pc555 (by decide)
set_option maxRecDepth 100000 in
lemma pc557 : Nat.primeCounting 557 = 102 := sP 556 101 pc556 (by decide)
set_option maxRecDepth 100000 in
lemma pc558 : Nat.primeCounting 558 = 102 := sN 557 102 pc557 (by decide)
set_option maxRecDepth 100000 in
lemma pc559 : Nat.primeCounting 559 = 102 := sN 558 102 pc558 (by decide)
set_option maxRecDepth 100000 in
lemma pc560 : Nat.primeCounting 560 = 102 := sN 559 102 pc559 (by decide)
set_option maxRecDepth 100000 in
lemma pc561 : Nat.primeCounting 561 = 102 := sN 560 102 pc560 (by decide)
set_option maxRecDepth 100000 in
lemma pc562 : Nat.primeCounting 562 = 102 := sN 561 102 pc561 (by decide)
set_option maxRecDepth 100000 in
lemma pc563 : Nat.primeCounting 563 = 103 := sP 562 102 pc562 (by decide)
set_option maxRecDepth 100000 in
lemma pc564 : Nat.primeCounting 564 = 103 := sN 563 103 pc563 (by decide)
set_option maxRecDepth 100000 in
lemma pc565 : Nat.primeCounting 565 = 103 := sN 564 103 pc564 (by decide)
set_option maxRecDepth 100000 in
lemma pc566 : Nat.primeCounting 566 = 103 := sN 565 103 pc565 (by decide)
set_option maxRecDepth 100000 in
lemma pc567 : Nat.primeCounting 567 = 103 := sN 566 103 pc566 (by decide)
set_option maxRecDepth 100000 in
lemma pc568 : Nat.primeCounting 568 = 103 := sN 567 103 pc567 (by decide)
set_option maxRecDepth 100000 in
lemma pc569 : Nat.primeCounting 569 = 104 := sP 568 103 pc568 (by decide)
set_option maxRecDepth 100000 in
lemma pc570 : Nat.primeCounting 570 = 104 := sN 569 104 pc569 (by decide)
set_option maxRecDepth 100000 in
lemma pc571 : Nat.primeCounting 571 = 105 := sP 570 104 pc570 (by decide)
set_option maxRecDepth 100000 in
lemma pc572 : Nat.primeCounting 572 = 105 := sN 571 105 pc571 (by decide)
set_option maxRecDepth 100000 in
lemma pc573 : Nat.primeCounting 573 = 105 := sN 572 105 pc572 (by decide)
set_option maxRecDepth 100000 in
lemma pc574 : Nat.primeCounting 574 = 105 := sN 573 105 pc573 (by decide)
set_option maxRecDepth 100000 in
lemma pc575 : Nat.primeCounting 575 = 105 := sN 574 105 pc574 (by decide)
set_option maxRecDepth 100000 in
lemma pc576 : Nat.primeCounting 576 = 105 := sN 575 105 pc575 (by decide)
set_option maxRecDepth 100000 in
lemma pc577 : Nat.primeCounting 577 = 106 := sP 576 105 pc576 (by decide)
set_option maxRecDepth 100000 in
lemma pc578 : Nat.primeCounting 578 = 106 := sN 577 106 pc577 (by decide)
set_option maxRecDepth 100000 in
lemma pc579 : Nat.primeCounting 579 = 106 := sN 578 106 pc578 (by decide)
set_option maxRecDepth 100000 in
lemma pc580 : Nat.primeCounting 580 = 106 := sN 579 106 pc579 (by decide)
set_option maxRecDepth 100000 in
lemma pc581 : Nat.primeCounting 581 = 106 := sN 580 106 pc580 (by decide)
set_option maxRecDepth 100000 in
lemma pc582 : Nat.primeCounting 582 = 106 := sN 581 106 pc581 (by decide)
set_option maxRecDepth 100000 in
lemma pc583 : Nat.primeCounting 583 = 106 := sN 582 106 pc582 (by decide)
set_option maxRecDepth 100000 in
lemma pc584 : Nat.primeCounting 584 = 106 := sN 583 106 pc583 (by decide)
set_option maxRecDepth 100000 in
lemma pc585 : Nat.primeCounting 585 = 106 := sN 584 106 pc584 (by decide)
set_option maxRecDepth 100000 in
lemma pc586 : Nat.primeCounting 586 = 106 := sN 585 106 pc585 (by decide)
set_option maxRecDepth 100000 in
lemma pc587 : Nat.primeCounting 587 = 107 := sP 586 106 pc586 (by decide)
set_option maxRecDepth 100000 in
lemma pc588 : Nat.primeCounting 588 = 107 := sN 587 107 pc587 (by decide)
set_option maxRecDepth 100000 in
lemma pc589 : Nat.primeCounting 589 = 107 := sN 588 107 pc588 (by decide)
set_option maxRecDepth 100000 in
lemma pc590 : Nat.primeCounting 590 = 107 := sN 589 107 pc589 (by decide)
set_option maxRecDepth 100000 in
lemma pc591 : Nat.primeCounting 591 = 107 := sN 590 107 pc590 (by decide)
set_option maxRecDepth 100000 in
lemma pc592 : Nat.primeCounting 592 = 107 := sN 591 107 pc591 (by decide)
set_option maxRecDepth 100000 in
lemma pc593 : Nat.primeCounting 593 = 108 := sP 592 107 pc592 (by decide)
set_option maxRecDepth 100000 in
lemma pc594 : Nat.primeCounting 594 = 108 := sN 593 108 pc593 (by decide)
set_option maxRecDepth 100000 in
lemma pc595 : Nat.primeCounting 595 = 108 := sN 594 108 pc594 (by decide)
set_option maxRecDepth 100000 in
lemma pc596 : Nat.primeCounting 596 = 108 := sN 595 108 pc595 (by decide)
set_option maxRecDepth 100000 in
lemma pc597 : Nat.primeCounting 597 = 108 := sN 596 108 pc596 (by decide)
set_option maxRecDepth 100000 in
lemma pc598 : Nat.primeCounting 598 = 108 := sN 597 108 pc597 (by decide)
set_option maxRecDepth 100000 in
lemma pc599 : Nat.primeCounting 599 = 109 := sP 598 108 pc598 (by decide)
set_option maxRecDepth 100000 in
lemma pc600 : Nat.primeCounting 600 = 109 := sN 599 109 pc599 (by decide)
set_option maxRecDepth 100000 in
lemma pc601 : Nat.primeCounting 601 = 110 := sP 600 109 pc600 (by decide)
set_option maxRecDepth 100000 in
lemma pc602 : Nat.primeCounting 602 = 110 := sN 601 110 pc601 (by decide)
set_option maxRecDepth 100000 in
lemma pc603 : Nat.primeCounting 603 = 110 := sN 602 110 pc602 (by decide)
set_option maxRecDepth 100000 in
lemma pc604 : Nat.primeCounting 604 = 110 := sN 603 110 pc603 (by decide)
set_option maxRecDepth 100000 in
lemma pc605 : Nat.primeCounting 605 = 110 := sN 604 110 pc604 (by decide)
set_option maxRecDepth 100000 in
lemma pc606 : Nat.primeCounting 606 = 110 := sN 605 110 pc605 (by decide)
set_option maxRecDepth 100000 in
lemma pc607 : Nat.primeCounting 607 = 111 := sP 606 110 pc606 (by decide)
set_option maxRecDepth 100000 in
lemma pc608 : Nat.primeCounting 608 = 111 := sN 607 111 pc607 (by decide)
set_option maxRecDepth 100000 in
lemma pc609 : Nat.primeCounting 609 = 111 := sN 608 111 pc608 (by decide)
set_option maxRecDepth 100000 in
lemma pc610 : Nat.primeCounting 610 = 111 := sN 609 111 pc609 (by decide)
set_option maxRecDepth 100000 in
lemma pc611 : Nat.primeCounting 611 = 111 := sN 610 111 pc610 (by decide)
set_option maxRecDepth 100000 in
lemma pc612 : Nat.primeCounting 612 = 111 := sN 611 111 pc611 (by decide)
set_option maxRecDepth 100000 in
lemma pc613 : Nat.primeCounting 613 = 112 := sP 612 111 pc612 (by decide)
set_option maxRecDepth 100000 in
lemma pc614 : Nat.primeCounting 614 = 112 := sN 613 112 pc613 (by decide)
set_option maxRecDepth 100000 in
lemma pc615 : Nat.primeCounting 615 = 112 := sN 614 112 pc614 (by decide)
set_option maxRecDepth 100000 in
lemma pc616 : Nat.primeCounting 616 = 112 := sN 615 112 pc615 (by decide)
set_option maxRecDepth 100000 in
lemma pc617 : Nat.primeCounting 617 = 113 := sP 616 112 pc616 (by decide)
set_option maxRecDepth 100000 in
lemma pc618 : Nat.primeCounting 618 = 113 := sN 617 113 pc617 (by decide)
set_option maxRecDepth 100000 in
lemma pc619 : Nat.primeCounting 619 = 114 := sP 618 113 pc618 (by decide)
set_option maxRecDepth 100000 in
lemma pc620 : Nat.primeCounting 620 = 114 := sN 619 114 pc619 (by decide)
set_option maxRecDepth 100000 in
lemma pc621 : Nat.primeCounting 621 = 114 := sN 620 114 pc620 (by decide)
set_option maxRecDepth 100000 in
lemma pc622 : Nat.primeCounting 622 = 114 := sN 621 114 pc621 (by decide)
set_option maxRecDepth 100000 in
lemma pc623 : Nat.primeCounting 623 = 114 := sN 622 114 pc622 (by decide)
set_option maxRecDepth 100000 in
lemma pc624 : Nat.primeCounting 624 = 114 := sN 623 114 pc623 (by decide)
set_option maxRecDepth 100000 in
lemma pc625 : Nat.primeCounting 625 = 114 := sN 624 114 pc624 (by decide)
set_option maxRecDepth 100000 in
lemma pc626 : Nat.primeCounting 626 = 114 := sN 625 114 pc625 (by decide)
set_option maxRecDepth 100000 in
lemma pc627 : Nat.primeCounting 627 = 114 := sN 626 114 pc626 (by decide)
set_option maxRecDepth 100000 in
lemma pc628 : Nat.primeCounting 628 = 114 := sN 627 114 pc627 (by decide)
set_option maxRecDepth 100000 in
lemma pc629 : Nat.primeCounting 629 = 114 := sN 628 114 pc628 (by decide)
set_option maxRecDepth 100000 in
lemma pc630 : Nat.primeCounting 630 = 114 := sN 629 114 pc629 (by decide)
set_option maxRecDepth 100000 in
lemma pc631 : Nat.primeCounting 631 = 115 := sP 630 114 pc630 (by decide)
set_option maxRecDepth 100000 in
lemma pc632 : Nat.primeCounting 632 = 115 := sN 631 115 pc631 (by decide)
set_option maxRecDepth 100000 in
lemma pc633 : Nat.primeCounting 633 = 115 := sN 632 115 pc632 (by decide)
set_option maxRecDepth 100000 in
lemma pc634 : Nat.primeCounting 634 = 115 := sN 633 115 pc633 (by decide)
set_option maxRecDepth 100000 in
lemma pc635 : Nat.primeCounting 635 = 115 := sN 634 115 pc634 (by decide)
set_option maxRecDepth 100000 in
lemma pc636 : Nat.primeCounting 636 = 115 := sN 635 115 pc635 (by decide)
set_option maxRecDepth 100000 in
lemma pc637 : Nat.primeCounting 637 = 115 := sN 636 115 pc636 (by decide)
set_option maxRecDepth 100000 in
lemma pc638 : Nat.primeCounting 638 = 115 := sN 637 115 pc637 (by decide)
set_option maxRecDepth 100000 in
lemma pc639 : Nat.primeCounting 639 = 115 := sN 638 115 pc638 (by decide)
set_option maxRecDepth 100000 in
lemma pc640 : Nat.primeCounting 640 = 115 := sN 639 115 pc639 (by decide)
set_option maxRecDepth 100000 in
lemma pc641 : Nat.primeCounting 641 = 116 := sP 640 115 pc640 (by decide)
set_option maxRecDepth 100000 in
lemma pc642 : Nat.primeCounting 642 = 116 := sN 641 116 pc641 (by decide)
set_option maxRecDepth 100000 in
lemma pc643 : Nat.primeCounting 643 = 117 := sP 642 116 pc642 (by decide)
set_option maxRecDepth 100000 in
lemma pc644 : Nat.primeCounting 644 = 117 := sN 643 117 pc643 (by decide)
set_option maxRecDepth 100000 in
lemma pc645 : Nat.primeCounting 645 = 117 := sN 644 117 pc644 (by decide)
set_option maxRecDepth 100000 in
lemma pc646 : Nat.primeCounting 646 = 117 := sN 645 117 pc645 (by decide)
set_option maxRecDepth 100000 in
lemma pc647 : Nat.primeCounting 647 = 118 := sP 646 117 pc646 (by decide)
set_option maxRecDepth 100000 in
lemma pc648 : Nat.primeCounting 648 = 118 := sN 647 118 pc647 (by decide)
set_option maxRecDepth 100000 in
lemma pc649 : Nat.primeCounting 649 = 118 := sN 648 118 pc648 (by decide)
set_option maxRecDepth 100000 in
lemma pc650 : Nat.primeCounting 650 = 118 := sN 649 118 pc649 (by decide)
set_option maxRecDepth 100000 in
lemma pc651 : Nat.primeCounting 651 = 118 := sN 650 118 pc650 (by decide)
set_option maxRecDepth 100000 in
lemma pc652 : Nat.primeCounting 652 = 118 := sN 651 118 pc651 (by decide)
set_option maxRecDepth 100000 in
lemma pc653 : Nat.primeCounting 653 = 119 := sP 652 118 pc652 (by decide)
set_option maxRecDepth 100000 in
lemma pc654 : Nat.primeCounting 654 = 119 := sN 653 119 pc653 (by decide)
set_option maxRecDepth 100000 in
lemma pc655 : Nat.primeCounting 655 = 119 := sN 654 119 pc654 (by decide)
set_option maxRecDepth 100000 in
lemma pc656 : Nat.primeCounting 656 = 119 := sN 655 119 pc655 (by decide)
set_option maxRecDepth 100000 in
lemma pc657 : Nat.primeCounting 657 = 119 := sN 656 119 pc656 (by decide)
set_option maxRecDepth 100000 in
lemma pc658 : Nat.primeCounting 658 = 119 := sN 657 119 pc657 (by decide)
set_option maxRecDepth 100000 in
lemma pc659 : Nat.primeCounting 659 = 120 := sP 658 119 pc658 (by decide)
set_option maxRecDepth 100000 in
lemma pc660 : Nat.primeCounting 660 = 120 := sN 659 120 pc659 (by decide)
set_option maxRecDepth 100000 in
lemma pc661 : Nat.primeCounting 661 = 121 := sP 660 120 pc660 (by decide)
set_option maxRecDepth 100000 in
lemma pc662 : Nat.primeCounting 662 = 121 := sN 661 121 pc661 (by decide)
set_option maxRecDepth 100000 in
lemma pc663 : Nat.primeCounting 663 = 121 := sN 662 121 pc662 (by decide)
set_option maxRecDepth 100000 in
lemma pc664 : Nat.primeCounting 664 = 121 := sN 663 121 pc663 (by decide)
set_option maxRecDepth 100000 in
lemma pc665 : Nat.primeCounting 665 = 121 := sN 664 121 pc664 (by decide)
set_option maxRecDepth 100000 in
lemma pc666 : Nat.primeCounting 666 = 121 := sN 665 121 pc665 (by decide)
set_option maxRecDepth 100000 in
lemma pc667 : Nat.primeCounting 667 = 121 := sN 666 121 pc666 (by decide)
set_option maxRecDepth 100000 in
lemma pc668 : Nat.primeCounting 668 = 121 := sN 667 121 pc667 (by decide)
set_option maxRecDepth 100000 in
lemma pc669 : Nat.primeCounting 669 = 121 := sN 668 121 pc668 (by decide)
set_option maxRecDepth 100000 in
lemma pc670 : Nat.primeCounting 670 = 121 := sN 669 121 pc669 (by decide)
set_option maxRecDepth 100000 in
lemma pc671 : Nat.primeCounting 671 = 121 := sN 670 121 pc670 (by decide)
set_option maxRecDepth 100000 in
lemma pc672 : Nat.primeCounting 672 = 121 := sN 671 121 pc671 (by decide)
set_option maxRecDepth 100000 in
lemma pc673 : Nat.primeCounting 673 = 122 := sP 672 121 pc672 (by decide)
set_option maxRecDepth 100000 in
lemma pc674 : Nat.primeCounting 674 = 122 := sN 673 122 pc673 (by decide)
set_option maxRecDepth 100000 in
lemma pc675 : Nat.primeCounting 675 = 122 := sN 674 122 pc674 (by decide)
set_option maxRecDepth 100000 in
lemma pc676 : Nat.primeCounting 676 = 122 := sN 675 122 pc675 (by decide)
set_option maxRecDepth 100000 in
lemma pc677 : Nat.primeCounting 677 = 123 := sP 676 122 pc676 (by decide)
set_option maxRecDepth 100000 in
lemma pc678 : Nat.primeCounting 678 = 123 := sN 677 123 pc677 (by decide)
set_option maxRecDepth 100000 in
lemma pc679 : Nat.primeCounting 679 = 123 := sN 678 123 pc678 (by decide)
set_option maxRecDepth 100000 in
lemma pc680 : Nat.primeCounting 680 = 123 := sN 679 123 pc679 (by decide)
set_option maxRecDepth 100000 in
lemma pc681 : Nat.primeCounting 681 = 123 := sN 680 123 pc680 (by decide)
set_option maxRecDepth 100000 in
lemma pc682 : Nat.primeCounting 682 = 123 := sN 681 123 pc681 (by decide)
set_option maxRecDepth 100000 in
lemma pc683 : Nat.primeCounting 683 = 124 := sP 682 123 pc682 (by decide)
set_option maxRecDepth 100000 in
lemma pc684 : Nat.primeCounting 684 = 124 := sN 683 124 pc683 (by decide)
set_option maxRecDepth 100000 in
lemma pc685 : Nat.primeCounting 685 = 124 := sN 684 124 pc684 (by decide)
set_option maxRecDepth 100000 in
lemma pc686 : Nat.primeCounting 686 = 124 := sN 685 124 pc685 (by decide)
set_option maxRecDepth 100000 in
lemma pc687 : Nat.primeCounting 687 = 124 := sN 686 124 pc686 (by decide)
set_option maxRecDepth 100000 in
lemma pc688 : Nat.primeCounting 688 = 124 := sN 687 124 pc687 (by decide)
set_option maxRecDepth 100000 in
lemma pc689 : Nat.primeCounting 689 = 124 := sN 688 124 pc688 (by decide)
set_option maxRecDepth 100000 in
lemma pc690 : Nat.primeCounting 690 = 124 := sN 689 124 pc689 (by decide)
set_option maxRecDepth 100000 in
lemma pc691 : Nat.primeCounting 691 = 125 := sP 690 124 pc690 (by decide)
set_option maxRecDepth 100000 in
lemma pc692 : Nat.primeCounting 692 = 125 := sN 691 125 pc691 (by decide)
set_option maxRecDepth 100000 in
lemma pc693 : Nat.primeCounting 693 = 125 := sN 692 125 pc692 (by decide)
set_option maxRecDepth 100000 in
lemma pc694 : Nat.primeCounting 694 = 125 := sN 693 125 pc693 (by decide)
set_option maxRecDepth 100000 in
lemma pc695 : Nat.primeCounting 695 = 125 := sN 694 125 pc694 (by decide)
set_option maxRecDepth 100000 in
lemma pc696 : Nat.primeCounting 696 = 125 := sN 695 125 pc695 (by decide)
set_option maxRecDepth 100000 in
lemma pc697 : Nat.primeCounting 697 = 125 := sN 696 125 pc696 (by decide)
set_option maxRecDepth 100000 in
lemma pc698 : Nat.primeCounting 698 = 125 := sN 697 125 pc697 (by decide)
set_option maxRecDepth 100000 in
lemma pc699 : Nat.primeCounting 699 = 125 := sN 698 125 pc698 (by decide)
set_option maxRecDepth 100000 in
lemma pc700 : Nat.primeCounting 700 = 125 := sN 699 125 pc699 (by decide)
set_option maxRecDepth 100000 in
lemma pc701 : Nat.primeCounting 701 = 126 := sP 700 125 pc700 (by decide)
set_option maxRecDepth 100000 in
lemma pc702 : Nat.primeCounting 702 = 126 := sN 701 126 pc701 (by decide)
set_option maxRecDepth 100000 in
lemma pc703 : Nat.primeCounting 703 = 126 := sN 702 126 pc702 (by decide)
set_option maxRecDepth 100000 in
lemma pc704 : Nat.primeCounting 704 = 126 := sN 703 126 pc703 (by decide)
set_option maxRecDepth 100000 in
lemma pc705 : Nat.primeCounting 705 = 126 := sN 704 126 pc704 (by decide)
set_option maxRecDepth 100000 in
lemma pc706 : Nat.primeCounting 706 = 126 := sN 705 126 pc705 (by decide)
set_option maxRecDepth 100000 in
lemma pc707 : Nat.primeCounting 707 = 126 := sN 706 126 pc706 (by decide)
set_option maxRecDepth 100000 in
lemma pc708 : Nat.primeCounting 708 = 126 := sN 707 126 pc707 (by decide)
set_option maxRecDepth 100000 in
lemma pc709 : Nat.primeCounting 709 = 127 := sP 708 126 pc708 (by decide)
set_option maxRecDepth 100000 in
lemma pc710 : Nat.primeCounting 710 = 127 := sN 709 127 pc709 (by decide)
set_option maxRecDepth 100000 in
lemma pc711 : Nat.primeCounting 711 = 127 := sN 710 127 pc710 (by decide)
set_option maxRecDepth 100000 in
lemma pc712 : Nat.primeCounting 712 = 127 := sN 711 127 pc711 (by decide)
set_option maxRecDepth 100000 in
lemma pc713 : Nat.primeCounting 713 = 127 := sN 712 127 pc712 (by decide)
set_option maxRecDepth 100000 in
lemma pc714 : Nat.primeCounting 714 = 127 := sN 713 127 pc713 (by decide)
set_option maxRecDepth 100000 in
lemma pc715 : Nat.primeCounting 715 = 127 := sN 714 127 pc714 (by decide)
set_option maxRecDepth 100000 in
lemma pc716 : Nat.primeCounting 716 = 127 := sN 715 127 pc715 (by decide)
set_option maxRecDepth 100000 in
lemma pc717 : Nat.primeCounting 717 = 127 := sN 716 127 pc716 (by decide)
set_option maxRecDepth 100000 in
lemma pc718 : Nat.primeCounting 718 = 127 := sN 717 127 pc717 (by decide)
set_option maxRecDepth 100000 in
lemma pc719 : Nat.primeCounting 719 = 128 := sP 718 127 pc718 (by decide)
set_option maxRecDepth 100000 in
lemma pc720 : Nat.primeCounting 720 = 128 := sN 719 128 pc719 (by decide)
set_option maxRecDepth 100000 in
lemma pc721 : Nat.primeCounting 721 = 128 := sN 720 128 pc720 (by decide)
set_option maxRecDepth 100000 in
lemma pc722 : Nat.primeCounting 722 = 128 := sN 721 128 pc721 (by decide)
set_option maxRecDepth 100000 in
lemma pc723 : Nat.primeCounting 723 = 128 := sN 722 128 pc722 (by decide)
set_option maxRecDepth 100000 in
lemma pc724 : Nat.primeCounting 724 = 128 := sN 723 128 pc723 (by decide)
set_option maxRecDepth 100000 in
lemma pc725 : Nat.primeCounting 725 = 128 := sN 724 128 pc724 (by decide)
set_option maxRecDepth 100000 in
lemma pc726 : Nat.primeCounting 726 = 128 := sN 725 128 pc725 (by decide)
set_option maxRecDepth 100000 in
lemma pc727 : Nat.primeCounting 727 = 129 := sP 726 128 pc726 (by decide)
set_option maxRecDepth 100000 in
lemma pc728 : Nat.primeCounting 728 = 129 := sN 727 129 pc727 (by decide)
set_option maxRecDepth 100000 in
lemma pc729 : Nat.primeCounting 729 = 129 := sN 728 129 pc728 (by decide)
set_option maxRecDepth 100000 in
lemma pc730 : Nat.primeCounting 730 = 129 := sN 729 129 pc729 (by decide)
set_option maxRecDepth 100000 in
lemma pc731 : Nat.primeCounting 731 = 129 := sN 730 129 pc730 (by decide)
set_option maxRecDepth 100000 in
lemma pc732 : Nat.primeCounting 732 = 129 := sN 731 129 pc731 (by decide)
set_option maxRecDepth 100000 in
lemma pc733 : Nat.primeCounting 733 = 130 := sP 732 129 pc732 (by decide)
set_option maxRecDepth 100000 in
lemma pc734 : Nat.primeCounting 734 = 130 := sN 733 130 pc733 (by decide)
set_option maxRecDepth 100000 in
lemma pc735 : Nat.primeCounting 735 = 130 := sN 734 130 pc734 (by decide)
set_option maxRecDepth 100000 in
lemma pc736 : Nat.primeCounting 736 = 130 := sN 735 130 pc735 (by decide)
set_option maxRecDepth 100000 in
lemma pc737 : Nat.primeCounting 737 = 130 := sN 736 130 pc736 (by decide)
set_option maxRecDepth 100000 in
lemma pc738 : Nat.primeCounting 738 = 130 := sN 737 130 pc737 (by decide)
set_option maxRecDepth 100000 in
lemma pc739 : Nat.primeCounting 739 = 131 := sP 738 130 pc738 (by decide)
set_option maxRecDepth 100000 in
lemma pc740 : Nat.primeCounting 740 = 131 := sN 739 131 pc739 (by decide)
set_option maxRecDepth 100000 in
lemma pc741 : Nat.primeCounting 741 = 131 := sN 740 131 pc740 (by decide)
set_option maxRecDepth 100000 in
lemma pc742 : Nat.primeCounting 742 = 131 := sN 741 131 pc741 (by decide)
set_option maxRecDepth 100000 in
lemma pc743 : Nat.primeCounting 743 = 132 := sP 742 131 pc742 (by decide)
set_option maxRecDepth 100000 in
lemma pc744 : Nat.primeCounting 744 = 132 := sN 743 132 pc743 (by decide)
set_option maxRecDepth 100000 in
lemma pc745 : Nat.primeCounting 745 = 132 := sN 744 132 pc744 (by decide)
set_option maxRecDepth 100000 in
lemma pc746 : Nat.primeCounting 746 = 132 := sN 745 132 pc745 (by decide)
set_option maxRecDepth 100000 in
lemma pc747 : Nat.primeCounting 747 = 132 := sN 746 132 pc746 (by decide)
set_option maxRecDepth 100000 in
lemma pc748 : Nat.primeCounting 748 = 132 := sN 747 132 pc747 (by decide)
set_option maxRecDepth 100000 in
lemma pc749 : Nat.primeCounting 749 = 132 := sN 748 132 pc748 (by decide)
set_option maxRecDepth 100000 in
lemma pc750 : Nat.primeCounting 750 = 132 := sN 749 132 pc749 (by decide)
set_option maxRecDepth 100000 in
lemma pc751 : Nat.primeCounting 751 = 133 := sP 750 132 pc750 (by decide)
set_option maxRecDepth 100000 in
lemma pc752 : Nat.primeCounting 752 = 133 := sN 751 133 pc751 (by decide)
set_option maxRecDepth 100000 in
lemma pc753 : Nat.primeCounting 753 = 133 := sN 752 133 pc752 (by decide)
set_option maxRecDepth 100000 in
lemma pc754 : Nat.primeCounting 754 = 133 := sN 753 133 pc753 (by decide)
set_option maxRecDepth 100000 in
lemma pc755 : Nat.primeCounting 755 = 133 := sN 754 133 pc754 (by decide)
set_option maxRecDepth 100000 in
lemma pc756 : Nat.primeCounting 756 = 133 := sN 755 133 pc755 (by decide)
set_option maxRecDepth 100000 in
lemma pc757 : Nat.primeCounting 757 = 134 := sP 756 133 pc756 (by decide)
set_option maxRecDepth 100000 in
lemma pc758 : Nat.primeCounting 758 = 134 := sN 757 134 pc757 (by decide)
set_option maxRecDepth 100000 in
lemma pc759 : Nat.primeCounting 759 = 134 := sN 758 134 pc758 (by decide)
set_option maxRecDepth 100000 in
lemma pc760 : Nat.primeCounting 760 = 134 := sN 759 134 pc759 (by decide)
set_option maxRecDepth 100000 in
lemma pc761 : Nat.primeCounting 761 = 135 := sP 760 134 pc760 (by decide)
set_option maxRecDepth 100000 in
lemma pc762 : Nat.primeCounting 762 = 135 := sN 761 135 pc761 (by decide)
set_option maxRecDepth 100000 in
lemma pc763 : Nat.primeCounting 763 = 135 := sN 762 135 pc762 (by decide)
set_option maxRecDepth 100000 in
lemma pc764 : Nat.primeCounting 764 = 135 := sN 763 135 pc763 (by decide)
set_option maxRecDepth 100000 in
lemma pc765 : Nat.primeCounting 765 = 135 := sN 764 135 pc764 (by decide)
set_option maxRecDepth 100000 in
lemma pc766 : Nat.primeCounting 766 = 135 := sN 765 135 pc765 (by decide)
set_option maxRecDepth 100000 in
lemma pc767 : Nat.primeCounting 767 = 135 := sN 766 135 pc766 (by decide)
set_option maxRecDepth 100000 in
lemma pc768 : Nat.primeCounting 768 = 135 := sN 767 135 pc767 (by decide)
set_option maxRecDepth 100000 in
lemma pc769 : Nat.primeCounting 769 = 136 := sP 768 135 pc768 (by decide)
set_option maxRecDepth 100000 in
lemma pc770 : Nat.primeCounting 770 = 136 := sN 769 136 pc769 (by decide)
set_option maxRecDepth 100000 in
lemma pc771 : Nat.primeCounting 771 = 136 := sN 770 136 pc770 (by decide)
set_option maxRecDepth 100000 in
lemma pc772 : Nat.primeCounting 772 = 136 := sN 771 136 pc771 (by decide)
set_option maxRecDepth 100000 in
lemma pc773 : Nat.primeCounting 773 = 137 := sP 772 136 pc772 (by decide)
set_option maxRecDepth 100000 in
lemma pc774 : Nat.primeCounting 774 = 137 := sN 773 137 pc773 (by decide)
set_option maxRecDepth 100000 in
lemma pc775 : Nat.primeCounting 775 = 137 := sN 774 137 pc774 (by decide)
set_option maxRecDepth 100000 in
lemma pc776 : Nat.primeCounting 776 = 137 := sN 775 137 pc775 (by decide)
set_option maxRecDepth 100000 in
lemma pc777 : Nat.primeCounting 777 = 137 := sN 776 137 pc776 (by decide)
set_option maxRecDepth 100000 in
lemma pc778 : Nat.primeCounting 778 = 137 := sN 777 137 pc777 (by decide)
set_option maxRecDepth 100000 in
lemma pc779 : Nat.primeCounting 779 = 137 := sN 778 137 pc778 (by decide)
set_option maxRecDepth 100000 in
lemma pc780 : Nat.primeCounting 780 = 137 := sN 779 137 pc779 (by decide)
set_option maxRecDepth 100000 in
lemma pc781 : Nat.primeCounting 781 = 137 := sN 780 137 pc780 (by decide)
set_option maxRecDepth 100000 in
lemma pc782 : Nat.primeCounting 782 = 137 := sN 781 137 pc781 (by decide)
set_option maxRecDepth 100000 in
lemma pc783 : Nat.primeCounting 783 = 137 := sN 782 137 pc782 (by decide)
set_option maxRecDepth 100000 in
lemma pc784 : Nat.primeCounting 784 = 137 := sN 783 137 pc783 (by decide)
set_option maxRecDepth 100000 in
lemma pc785 : Nat.primeCounting 785 = 137 := sN 784 137 pc784 (by decide)
set_option maxRecDepth 100000 in
lemma pc786 : Nat.primeCounting 786 = 137 := sN 785 137 pc785 (by decide)
set_option maxRecDepth 100000 in
lemma pc787 : Nat.primeCounting 787 = 138 := sP 786 137 pc786 (by decide)
set_option maxRecDepth 100000 in
lemma pc788 : Nat.primeCounting 788 = 138 := sN 787 138 pc787 (by decide)
set_option maxRecDepth 100000 in
lemma pc789 : Nat.primeCounting 789 = 138 := sN 788 138 pc788 (by decide)
set_option maxRecDepth 100000 in
lemma pc790 : Nat.primeCounting 790 = 138 := sN 789 138 pc789 (by decide)
set_option maxRecDepth 100000 in
lemma pc791 : Nat.primeCounting 791 = 138 := sN 790 138 pc790 (by decide)
set_option maxRecDepth 100000 in
lemma pc792 : Nat.primeCounting 792 = 138 := sN 791 138 pc791 (by decide)
set_option maxRecDepth 100000 in
lemma pc793 : Nat.primeCounting 793 = 138 := sN 792 138 pc792 (by decide)
set_option maxRecDepth 100000 in
lemma pc794 : Nat.primeCounting 794 = 138 := sN 793 138 pc793 (by decide)
set_option maxRecDepth 100000 in
lemma pc795 : Nat.primeCounting 795 = 138 := sN 794 138 pc794 (by decide)
set_option maxRecDepth 100000 in
lemma pc796 : Nat.primeCounting 796 = 138 := sN 795 138 pc795 (by decide)
set_option maxRecDepth 100000 in
lemma pc797 : Nat.primeCounting 797 = 139 := sP 796 138 pc796 (by decide)
set_option maxRecDepth 100000 in
lemma pc798 : Nat.primeCounting 798 = 139 := sN 797 139 pc797 (by decide)
set_option maxRecDepth 100000 in
lemma pc799 : Nat.primeCounting 799 = 139 := sN 798 139 pc798 (by decide)
set_option maxRecDepth 100000 in
lemma pc800 : Nat.primeCounting 800 = 139 := sN 799 139 pc799 (by decide)
set_option maxRecDepth 100000 in
lemma pc801 : Nat.primeCounting 801 = 139 := sN 800 139 pc800 (by decide)
set_option maxRecDepth 100000 in
lemma pc802 : Nat.primeCounting 802 = 139 := sN 801 139 pc801 (by decide)
set_option maxRecDepth 100000 in
lemma pc803 : Nat.primeCounting 803 = 139 := sN 802 139 pc802 (by decide)
set_option maxRecDepth 100000 in
lemma pc804 : Nat.primeCounting 804 = 139 := sN 803 139 pc803 (by decide)
set_option maxRecDepth 100000 in
lemma pc805 : Nat.primeCounting 805 = 139 := sN 804 139 pc804 (by decide)
set_option maxRecDepth 100000 in
lemma pc806 : Nat.primeCounting 806 = 139 := sN 805 139 pc805 (by decide)
set_option maxRecDepth 100000 in
lemma pc807 : Nat.primeCounting 807 = 139 := sN 806 139 pc806 (by decide)
set_option maxRecDepth 100000 in
lemma pc808 : Nat.primeCounting 808 = 139 := sN 807 139 pc807 (by decide)
set_option maxRecDepth 100000 in
lemma pc809 : Nat.primeCounting 809 = 140 := sP 808 139 pc808 (by decide)
set_option maxRecDepth 100000 in
lemma pc810 : Nat.primeCounting 810 = 140 := sN 809 140 pc809 (by decide)
set_option maxRecDepth 100000 in
lemma pc811 : Nat.primeCounting 811 = 141 := sP 810 140 pc810 (by decide)
set_option maxRecDepth 100000 in
lemma pc812 : Nat.primeCounting 812 = 141 := sN 811 141 pc811 (by decide)
set_option maxRecDepth 100000 in
lemma pc813 : Nat.primeCounting 813 = 141 := sN 812 141 pc812 (by decide)
set_option maxRecDepth 100000 in
lemma pc814 : Nat.primeCounting 814 = 141 := sN 813 141 pc813 (by decide)
set_option maxRecDepth 100000 in
lemma pc815 : Nat.primeCounting 815 = 141 := sN 814 141 pc814 (by decide)
set_option maxRecDepth 100000 in
lemma pc816 : Nat.primeCounting 816 = 141 := sN 815 141 pc815 (by decide)
set_option maxRecDepth 100000 in
lemma pc817 : Nat.primeCounting 817 = 141 := sN 816 141 pc816 (by decide)
set_option maxRecDepth 100000 in
lemma pc818 : Nat.primeCounting 818 = 141 := sN 817 141 pc817 (by decide)
set_option maxRecDepth 100000 in
lemma pc819 : Nat.primeCounting 819 = 141 := sN 818 141 pc818 (by decide)
set_option maxRecDepth 100000 in
lemma pc820 : Nat.primeCounting 820 = 141 := sN 819 141 pc819 (by decide)
set_option maxRecDepth 100000 in
lemma pc821 : Nat.primeCounting 821 = 142 := sP 820 141 pc820 (by decide)
set_option maxRecDepth 100000 in
lemma pc822 : Nat.primeCounting 822 = 142 := sN 821 142 pc821 (by decide)
set_option maxRecDepth 100000 in
lemma pc823 : Nat.primeCounting 823 = 143 := sP 822 142 pc822 (by decide)
set_option maxRecDepth 100000 in
lemma pc824 : Nat.primeCounting 824 = 143 := sN 823 143 pc823 (by decide)
set_option maxRecDepth 100000 in
lemma pc825 : Nat.primeCounting 825 = 143 := sN 824 143 pc824 (by decide)
set_option maxRecDepth 100000 in
lemma pc826 : Nat.primeCounting 826 = 143 := sN 825 143 pc825 (by decide)
set_option maxRecDepth 100000 in
lemma pc827 : Nat.primeCounting 827 = 144 := sP 826 143 pc826 (by decide)
set_option maxRecDepth 100000 in
lemma pc828 : Nat.primeCounting 828 = 144 := sN 827 144 pc827 (by decide)
set_option maxRecDepth 100000 in
lemma pc829 : Nat.primeCounting 829 = 145 := sP 828 144 pc828 (by decide)
set_option maxRecDepth 100000 in
lemma pc830 : Nat.primeCounting 830 = 145 := sN 829 145 pc829 (by decide)
set_option maxRecDepth 100000 in
lemma pc831 : Nat.primeCounting 831 = 145 := sN 830 145 pc830 (by decide)
set_option maxRecDepth 100000 in
lemma pc832 : Nat.primeCounting 832 = 145 := sN 831 145 pc831 (by decide)
set_option maxRecDepth 100000 in
lemma pc833 : Nat.primeCounting 833 = 145 := sN 832 145 pc832 (by decide)
set_option maxRecDepth 100000 in
lemma pc834 : Nat.primeCounting 834 = 145 := sN 833 145 pc833 (by decide)
set_option maxRecDepth 100000 in
lemma pc835 : Nat.primeCounting 835 = 145 := sN 834 145 pc834 (by decide)
set_option maxRecDepth 100000 in
lemma pc836 : Nat.primeCounting 836 = 145 := sN 835 145 pc835 (by decide)
set_option maxRecDepth 100000 in
lemma pc837 : Nat.primeCounting 837 = 145 := sN 836 145 pc836 (by decide)
set_option maxRecDepth 100000 in
lemma pc838 : Nat.primeCounting 838 = 145 := sN 837 145 pc837 (by decide)
set_option maxRecDepth 100000 in
lemma pc839 : Nat.primeCounting 839 = 146 := sP 838 145 pc838 (by decide)
set_option maxRecDepth 100000 in
lemma pc840 : Nat.primeCounting 840 = 146 := sN 839 146 pc839 (by decide)
set_option maxRecDepth 100000 in
lemma pc841 : Nat.primeCounting 841 = 146 := sN 840 146 pc840 (by decide)
set_option maxRecDepth 100000 in
lemma pc842 : Nat.primeCounting 842 = 146 := sN 841 146 pc841 (by decide)
set_option maxRecDepth 100000 in
lemma pc843 : Nat.primeCounting 843 = 146 := sN 842 146 pc842 (by decide)
set_option maxRecDepth 100000 in
lemma pc844 : Nat.primeCounting 844 = 146 := sN 843 146 pc843 (by decide)
set_option maxRecDepth 100000 in
lemma pc845 : Nat.primeCounting 845 = 146 := sN 844 146 pc844 (by decide)
set_option maxRecDepth 100000 in
lemma pc846 : Nat.primeCounting 846 = 146 := sN 845 146 pc845 (by decide)
set_option maxRecDepth 100000 in
lemma pc847 : Nat.primeCounting 847 = 146 := sN 846 146 pc846 (by decide)
set_option maxRecDepth 100000 in
lemma pc848 : Nat.primeCounting 848 = 146 := sN 847 146 pc847 (by decide)
set_option maxRecDepth 100000 in
lemma pc849 : Nat.primeCounting 849 = 146 := sN 848 146 pc848 (by decide)
set_option maxRecDepth 100000 in
lemma pc850 : Nat.primeCounting 850 = 146 := sN 849 146 pc849 (by decide)
set_option maxRecDepth 100000 in
lemma pc851 : Nat.primeCounting 851 = 146 := sN 850 146 pc850 (by decide)
set_option maxRecDepth 100000 in
lemma pc852 : Nat.primeCounting 852 = 146 := sN 851 146 pc851 (by decide)
set_option maxRecDepth 100000 in
lemma pc853 : Nat.primeCounting 853 = 147 := sP 852 146 pc852 (by decide)
set_option maxRecDepth 100000 in
lemma pc854 : Nat.primeCounting 854 = 147 := sN 853 147 pc853 (by decide)
set_option maxRecDepth 100000 in
lemma pc855 : Nat.primeCounting 855 = 147 := sN 854 147 pc854 (by decide)
set_option maxRecDepth 100000 in
lemma pc856 : Nat.primeCounting 856 = 147 := sN 855 147 pc855 (by decide)
set_option maxRecDepth 100000 in
lemma pc857 : Nat.primeCounting 857 = 148 := sP 856 147 pc856 (by decide)
set_option maxRecDepth 100000 in
lemma pc858 : Nat.primeCounting 858 = 148 := sN 857 148 pc857 (by decide)
set_option maxRecDepth 100000 in
lemma pc859 : Nat.primeCounting 859 = 149 := sP 858 148 pc858 (by decide)
set_option maxRecDepth 100000 in
lemma pc860 : Nat.primeCounting 860 = 149 := sN 859 149 pc859 (by decide)
set_option maxRecDepth 100000 in
lemma pc861 : Nat.primeCounting 861 = 149 := sN 860 149 pc860 (by decide)
set_option maxRecDepth 100000 in
lemma pc862 : Nat.primeCounting 862 = 149 := sN 861 149 pc861 (by decide)
set_option maxRecDepth 100000 in
lemma pc863 : Nat.primeCounting 863 = 150 := sP 862 149 pc862 (by decide)
set_option maxRecDepth 100000 in
lemma pc864 : Nat.primeCounting 864 = 150 := sN 863 150 pc863 (by decide)
set_option maxRecDepth 100000 in
lemma pc865 : Nat.primeCounting 865 = 150 := sN 864 150 pc864 (by decide)
set_option maxRecDepth 100000 in
lemma pc866 : Nat.primeCounting 866 = 150 := sN 865 150 pc865 (by decide)
set_option maxRecDepth 100000 in
lemma pc867 : Nat.primeCounting 867 = 150 := sN 866 150 pc866 (by decide)
set_option maxRecDepth 100000 in
lemma pc868 : Nat.primeCounting 868 = 150 := sN 867 150 pc867 (by decide)
set_option maxRecDepth 100000 in
lemma pc869 : Nat.primeCounting 869 = 150 := sN 868 150 pc868 (by decide)
set_option maxRecDepth 100000 in
lemma pc870 : Nat.primeCounting 870 = 150 := sN 869 150 pc869 (by decide)
set_option maxRecDepth 100000 in
lemma pc871 : Nat.primeCounting 871 = 150 := sN 870 150 pc870 (by decide)
set_option maxRecDepth 100000 in
lemma pc872 : Nat.primeCounting 872 = 150 := sN 871 150 pc871 (by decide)
set_option maxRecDepth 100000 in
lemma pc873 : Nat.primeCounting 873 = 150 := sN 872 150 pc872 (by decide)
set_option maxRecDepth 100000 in
lemma pc874 : Nat.primeCounting 874 = 150 := sN 873 150 pc873 (by decide)
set_option maxRecDepth 100000 in
lemma pc875 : Nat.primeCounting 875 = 150 := sN 874 150 pc874 (by decide)
set_option maxRecDepth 100000 in
lemma pc876 : Nat.primeCounting 876 = 150 := sN 875 150 pc875 (by decide)
set_option maxRecDepth 100000 in
lemma pc877 : Nat.primeCounting 877 = 151 := sP 876 150 pc876 (by decide)
set_option maxRecDepth 100000 in
lemma pc878 : Nat.primeCounting 878 = 151 := sN 877 151 pc877 (by decide)
set_option maxRecDepth 100000 in
lemma pc879 : Nat.primeCounting 879 = 151 := sN 878 151 pc878 (by decide)
set_option maxRecDepth 100000 in
lemma pc880 : Nat.primeCounting 880 = 151 := sN 879 151 pc879 (by decide)
set_option maxRecDepth 100000 in
lemma pc881 : Nat.primeCounting 881 = 152 := sP 880 151 pc880 (by decide)
set_option maxRecDepth 100000 in
lemma pc882 : Nat.primeCounting 882 = 152 := sN 881 152 pc881 (by decide)
set_option maxRecDepth 100000 in
lemma pc883 : Nat.primeCounting 883 = 153 := sP 882 152 pc882 (by decide)
set_option maxRecDepth 100000 in
lemma pc884 : Nat.primeCounting 884 = 153 := sN 883 153 pc883 (by decide)
set_option maxRecDepth 100000 in
lemma pc885 : Nat.primeCounting 885 = 153 := sN 884 153 pc884 (by decide)
set_option maxRecDepth 100000 in
lemma pc886 : Nat.primeCounting 886 = 153 := sN 885 153 pc885 (by decide)
set_option maxRecDepth 100000 in
lemma pc887 : Nat.primeCounting 887 = 154 := sP 886 153 pc886 (by decide)
set_option maxRecDepth 100000 in
lemma pc888 : Nat.primeCounting 888 = 154 := sN 887 154 pc887 (by decide)
set_option maxRecDepth 100000 in
lemma pc889 : Nat.primeCounting 889 = 154 := sN 888 154 pc888 (by decide)
set_option maxRecDepth 100000 in
lemma pc890 : Nat.primeCounting 890 = 154 := sN 889 154 pc889 (by decide)
set_option maxRecDepth 100000 in
lemma pc891 : Nat.primeCounting 891 = 154 := sN 890 154 pc890 (by decide)
set_option maxRecDepth 100000 in
lemma pc892 : Nat.primeCounting 892 = 154 := sN 891 154 pc891 (by decide)
set_option maxRecDepth 100000 in
lemma pc893 : Nat.primeCounting 893 = 154 := sN 892 154 pc892 (by decide)
set_option maxRecDepth 100000 in
lemma pc894 : Nat.primeCounting 894 = 154 := sN 893 154 pc893 (by decide)
set_option maxRecDepth 100000 in
lemma pc895 : Nat.primeCounting 895 = 154 := sN 894 154 pc894 (by decide)
set_option maxRecDepth 100000 in
lemma pc896 : Nat.primeCounting 896 = 154 := sN 895 154 pc895 (by decide)
set_option maxRecDepth 100000 in
lemma pc897 : Nat.primeCounting 897 = 154 := sN 896 154 pc896 (by decide)
set_option maxRecDepth 100000 in
lemma pc898 : Nat.primeCounting 898 = 154 := sN 897 154 pc897 (by decide)
set_option maxRecDepth 100000 in
lemma pc899 : Nat.primeCounting 899 = 154 := sN 898 154 pc898 (by decide)
set_option maxRecDepth 100000 in
lemma pc900 : Nat.primeCounting 900 = 154 := sN 899 154 pc899 (by decide)
set_option maxRecDepth 100000 in
lemma pc901 : Nat.primeCounting 901 = 154 := sN 900 154 pc900 (by decide)
set_option maxRecDepth 100000 in
lemma pc902 : Nat.primeCounting 902 = 154 := sN 901 154 pc901 (by decide)
set_option maxRecDepth 100000 in
lemma pc903 : Nat.primeCounting 903 = 154 := sN 902 154 pc902 (by decide)
set_option maxRecDepth 100000 in
lemma pc904 : Nat.primeCounting 904 = 154 := sN 903 154 pc903 (by decide)
set_option maxRecDepth 100000 in
lemma pc905 : Nat.primeCounting 905 = 154 := sN 904 154 pc904 (by decide)
set_option maxRecDepth 100000 in
lemma pc906 : Nat.primeCounting 906 = 154 := sN 905 154 pc905 (by decide)
set_option maxRecDepth 100000 in
lemma pc907 : Nat.primeCounting 907 = 155 := sP 906 154 pc906 (by decide)
set_option maxRecDepth 100000 in
lemma pc908 : Nat.primeCounting 908 = 155 := sN 907 155 pc907 (by decide)
set_option maxRecDepth 100000 in
lemma pc909 : Nat.primeCounting 909 = 155 := sN 908 155 pc908 (by decide)
set_option maxRecDepth 100000 in
lemma pc910 : Nat.primeCounting 910 = 155 := sN 909 155 pc909 (by decide)

end OMAHelpA239884

open OMAHelpA239884 in
theorem OMA.solution : OMA.R_oeis_a239884_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, ⟨0, by norm_num [pc1, pc0]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨0, by norm_num [pc2, pc1]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨1, by norm_num [pc3, pc2]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨1, by norm_num [pc4, pc2]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨2, by norm_num [pc20, pc8]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨2, by norm_num [pc18, pc7]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨2, by norm_num [pc21, pc8]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨2, by norm_num [pc24, pc9]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by norm_num [pc18, pc7]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by norm_num [pc20, pc8]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by norm_num [pc22, pc8]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by norm_num [pc24, pc9]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by norm_num [pc26, pc9]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by norm_num [pc28, pc9]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by norm_num [pc30, pc10]⟩⟩
  · exact ⟨6, by norm_num, by norm_num, ⟨3, by norm_num [pc96, pc24]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc17, pc7]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc18, pc7]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc19, pc8]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc20, pc8]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc21, pc8]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc22, pc8]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc23, pc9]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc24, pc9]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc25, pc9]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc26, pc9]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc27, pc9]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc28, pc9]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc29, pc10]⟩⟩
  · exact ⟨1, by norm_num, by norm_num, ⟨2, by norm_num [pc30, pc10]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨3, by norm_num [pc93, pc24]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨3, by norm_num [pc96, pc24]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨3, by norm_num [pc99, pc25]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨3, by norm_num [pc102, pc26]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨3, by norm_num [pc105, pc27]⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨3, by norm_num [pc108, pc28]⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨4, by norm_num [pc259, pc55]⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨4, by norm_num [pc266, pc56]⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨4, by norm_num [pc273, pc58]⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨5, by norm_num [pc520, pc97]⟩⟩
  · exact ⟨6, by norm_num, by norm_num, ⟨4, by norm_num [pc246, pc53]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc84, pc23]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc86, pc23]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc88, pc23]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc90, pc24]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc92, pc24]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc94, pc24]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc96, pc24]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc98, pc25]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc100, pc25]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc102, pc26]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc104, pc27]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc106, pc27]⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by norm_num [pc108, pc28]⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨4, by norm_num [pc275, pc58]⟩⟩
  · exact ⟨16, by norm_num, by norm_num, ⟨6, by norm_num [pc896, pc154]⟩⟩
  · exact ⟨9, by norm_num, by norm_num, ⟨5, by norm_num [pc513, pc97]⟩⟩
  · exact ⟨9, by norm_num, by norm_num, ⟨5, by norm_num [pc522, pc98]⟩⟩
  · exact ⟨9, by norm_num, by norm_num, ⟨5, by norm_num [pc531, pc99]⟩⟩
  · exact ⟨9, by norm_num, by norm_num, ⟨5, by norm_num [pc540, pc99]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc244, pc53]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc248, pc53]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc252, pc54]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc256, pc54]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc260, pc55]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc264, pc56]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc268, pc56]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc272, pc58]⟩⟩
  · exact ⟨4, by norm_num, by norm_num, ⟨4, by norm_num [pc276, pc58]⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨6, by norm_num [pc910, pc155]⟩⟩
