import OMAReductions.R_oeis_a082769_R1

-- Step oeis-a082769.R1.H1
-- Credit: @markgoho
-- One explicit palindromic prime for each of the 444 prefixes d * 10 ^ k + r (d in 1, 3, 7, 9 and k at most 2):
-- the prefix, a palindromic middle of one or three digits, then the prefix reversed.

open OMA.S_oeis_a082769

namespace OMA.A082769H1

lemma w_1 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 1 :=
  ⟨101, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩⟩

lemma w_3 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 3 :=
  ⟨313, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩⟩

lemma w_7 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 7 :=
  ⟨727, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩⟩

lemma w_9 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 9 :=
  ⟨919, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩⟩

lemma w_10 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 10 :=
  ⟨10301, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_11 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 11 :=
  ⟨11311, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_12 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 12 :=
  ⟨12421, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_13 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 13 :=
  ⟨13331, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_14 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 14 :=
  ⟨14341, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_15 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 15 :=
  ⟨15451, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_16 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 16 :=
  ⟨16061, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_17 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 17 :=
  ⟨17471, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_18 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 18 :=
  ⟨18181, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_19 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 19 :=
  ⟨19391, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_30 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 30 :=
  ⟨30103, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_31 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 31 :=
  ⟨31013, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_32 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 32 :=
  ⟨32323, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_33 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 33 :=
  ⟨33533, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_34 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 34 :=
  ⟨34543, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_35 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 35 :=
  ⟨35053, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_36 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 36 :=
  ⟨36263, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_37 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 37 :=
  ⟨37273, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_38 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 38 :=
  ⟨38083, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_39 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 39 :=
  ⟨39293, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_70 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 70 :=
  ⟨70207, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_71 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 71 :=
  ⟨71317, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_72 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 72 :=
  ⟨72227, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_73 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 73 :=
  ⟨73037, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_74 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 74 :=
  ⟨74047, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_75 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 75 :=
  ⟨75557, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_76 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 76 :=
  ⟨76367, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_77 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 77 :=
  ⟨77377, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_78 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 78 :=
  ⟨78487, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_79 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 79 :=
  ⟨79397, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_90 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 90 :=
  ⟨90709, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_91 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 91 :=
  ⟨91019, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_92 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 92 :=
  ⟨9200029, by norm_num, by unfold IsPalindrome; decide, ⟨5, by norm_num⟩⟩

lemma w_93 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 93 :=
  ⟨93139, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_94 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 94 :=
  ⟨94049, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_95 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 95 :=
  ⟨95959, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_96 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 96 :=
  ⟨96269, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_97 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 97 :=
  ⟨97379, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_98 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 98 :=
  ⟨98389, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩⟩

lemma w_99 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 99 :=
  ⟨9902099, by norm_num, by unfold IsPalindrome; decide, ⟨5, by norm_num⟩⟩

lemma w_100 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 100 :=
  ⟨1003001, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_101 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 101 :=
  ⟨101030101, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_102 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 102 :=
  ⟨1022201, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_103 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 103 :=
  ⟨1035301, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_104 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 104 :=
  ⟨1043401, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_105 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 105 :=
  ⟨1055501, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_106 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 106 :=
  ⟨1062601, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_107 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 107 :=
  ⟨1074701, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_108 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 108 :=
  ⟨1082801, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_109 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 109 :=
  ⟨1092901, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_110 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 110 :=
  ⟨110111011, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_111 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 111 :=
  ⟨1114111, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_112 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 112 :=
  ⟨1120211, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_113 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 113 :=
  ⟨1134311, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_114 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 114 :=
  ⟨1145411, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_115 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 115 :=
  ⟨1150511, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_116 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 116 :=
  ⟨1160611, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_117 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 117 :=
  ⟨1175711, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_118 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 118 :=
  ⟨1180811, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_119 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 119 :=
  ⟨1190911, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_120 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 120 :=
  ⟨1201021, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_121 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 121 :=
  ⟨1212121, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_122 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 122 :=
  ⟨1221221, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_123 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 123 :=
  ⟨1235321, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_124 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 124 :=
  ⟨1242421, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_125 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 125 :=
  ⟨1250521, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_126 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 126 :=
  ⟨1262621, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_127 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 127 :=
  ⟨1273721, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_128 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 128 :=
  ⟨1280821, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_129 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 129 :=
  ⟨129080921, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_130 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 130 :=
  ⟨1300031, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_131 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 131 :=
  ⟨1311131, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_132 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 132 :=
  ⟨1327231, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_133 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 133 :=
  ⟨1333331, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_134 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 134 :=
  ⟨1343431, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_135 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 135 :=
  ⟨135010531, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_136 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 136 :=
  ⟨1360631, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_137 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 137 :=
  ⟨1371731, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_138 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 138 :=
  ⟨138040831, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_139 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 139 :=
  ⟨1390931, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_140 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 140 :=
  ⟨1407041, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_141 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 141 :=
  ⟨1411141, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_142 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 142 :=
  ⟨1422241, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_143 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 143 :=
  ⟨1437341, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_144 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 144 :=
  ⟨1444441, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_145 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 145 :=
  ⟨1452541, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_146 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 146 :=
  ⟨1461641, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_147 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 147 :=
  ⟨147191741, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_148 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 148 :=
  ⟨1486841, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_149 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 149 :=
  ⟨1490941, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_150 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 150 :=
  ⟨1508051, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_151 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 151 :=
  ⟨1513151, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_152 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 152 :=
  ⟨1520251, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_153 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 153 :=
  ⟨1532351, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_154 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 154 :=
  ⟨1542451, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_155 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 155 :=
  ⟨1550551, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_156 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 156 :=
  ⟨1565651, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_157 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 157 :=
  ⟨1572751, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_158 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 158 :=
  ⟨1580851, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_159 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 159 :=
  ⟨1594951, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_160 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 160 :=
  ⟨1600061, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_161 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 161 :=
  ⟨1611161, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_162 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 162 :=
  ⟨1628261, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_163 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 163 :=
  ⟨1630361, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_164 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 164 :=
  ⟨1640461, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_165 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 165 :=
  ⟨1654561, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_166 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 166 :=
  ⟨1660661, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_167 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 167 :=
  ⟨1670761, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_168 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 168 :=
  ⟨1684861, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_169 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 169 :=
  ⟨1695961, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_170 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 170 :=
  ⟨1703071, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_171 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 171 :=
  ⟨1712171, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_172 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 172 :=
  ⟨172060271, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_173 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 173 :=
  ⟨1730371, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_174 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 174 :=
  ⟨1748471, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_175 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 175 :=
  ⟨1755571, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_176 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 176 :=
  ⟨1761671, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_177 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 177 :=
  ⟨1777771, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_178 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 178 :=
  ⟨178101871, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_179 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 179 :=
  ⟨1793971, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_180 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 180 :=
  ⟨1802081, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_181 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 181 :=
  ⟨181111181, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_182 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 182 :=
  ⟨1820281, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_183 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 183 :=
  ⟨1831381, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_184 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 184 :=
  ⟨1842481, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_185 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 185 :=
  ⟨1851581, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_186 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 186 :=
  ⟨1865681, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_187 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 187 :=
  ⟨1876781, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_188 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 188 :=
  ⟨1880881, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_189 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 189 :=
  ⟨1895981, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_190 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 190 :=
  ⟨1903091, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_191 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 191 :=
  ⟨1917191, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_192 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 192 :=
  ⟨1924291, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_193 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 193 :=
  ⟨1930391, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_194 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 194 :=
  ⟨1941491, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_195 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 195 :=
  ⟨1951591, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_196 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 196 :=
  ⟨1963691, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_197 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 197 :=
  ⟨1970791, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_198 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 198 :=
  ⟨1981891, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_199 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 199 :=
  ⟨1993991, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_300 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 300 :=
  ⟨3001003, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_301 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 301 :=
  ⟨3016103, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_302 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 302 :=
  ⟨3026203, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_303 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 303 :=
  ⟨303050303, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_304 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 304 :=
  ⟨304050403, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_305 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 305 :=
  ⟨305090503, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_306 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 306 :=
  ⟨3064603, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_307 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 307 :=
  ⟨3072703, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_308 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 308 :=
  ⟨3083803, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_309 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 309 :=
  ⟨3091903, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_310 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 310 :=
  ⟨3103013, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_311 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 311 :=
  ⟨311262113, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_312 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 312 :=
  ⟨3127213, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_313 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 313 :=
  ⟨3135313, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_314 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 314 :=
  ⟨3140413, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_315 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 315 :=
  ⟨3155513, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_316 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 316 :=
  ⟨3160613, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_317 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 317 :=
  ⟨317060713, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_318 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 318 :=
  ⟨3181813, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_319 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 319 :=
  ⟨3193913, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_320 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 320 :=
  ⟨320060023, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_321 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 321 :=
  ⟨3211123, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_322 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 322 :=
  ⟨3222223, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_323 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 323 :=
  ⟨3233323, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_324 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 324 :=
  ⟨3241423, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_325 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 325 :=
  ⟨3252523, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_326 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 326 :=
  ⟨3260623, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_327 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 327 :=
  ⟨3272723, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_328 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 328 :=
  ⟨3283823, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_329 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 329 :=
  ⟨3291923, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_330 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 330 :=
  ⟨3304033, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_331 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 331 :=
  ⟨3310133, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_332 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 332 :=
  ⟨3321233, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_333 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 333 :=
  ⟨3331333, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_334 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 334 :=
  ⟨3343433, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_335 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 335 :=
  ⟨3353533, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_336 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 336 :=
  ⟨3362633, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_337 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 337 :=
  ⟨337000733, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_338 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 338 :=
  ⟨3380833, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_339 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 339 :=
  ⟨3391933, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_340 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 340 :=
  ⟨3400043, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_341 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 341 :=
  ⟨3411143, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_342 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 342 :=
  ⟨3424243, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_343 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 343 :=
  ⟨3439343, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_344 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 344 :=
  ⟨3441443, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_345 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 345 :=
  ⟨3452543, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_346 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 346 :=
  ⟨3460643, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_347 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 347 :=
  ⟨3470743, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_348 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 348 :=
  ⟨3485843, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_349 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 349 :=
  ⟨349050943, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_350 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 350 :=
  ⟨3503053, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_351 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 351 :=
  ⟨3515153, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_352 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 352 :=
  ⟨3528253, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_353 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 353 :=
  ⟨353060353, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_354 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 354 :=
  ⟨3541453, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_355 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 355 :=
  ⟨3553553, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_356 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 356 :=
  ⟨3563653, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_357 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 357 :=
  ⟨357020753, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_358 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 358 :=
  ⟨3586853, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_359 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 359 :=
  ⟨3590953, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_360 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 360 :=
  ⟨3601063, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_361 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 361 :=
  ⟨3618163, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_362 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 362 :=
  ⟨3621263, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_363 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 363 :=
  ⟨3635363, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_364 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 364 :=
  ⟨3643463, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_365 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 365 :=
  ⟨365282563, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_366 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 366 :=
  ⟨366040663, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_367 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 367 :=
  ⟨3670763, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_368 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 368 :=
  ⟨3680863, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_369 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 369 :=
  ⟨3698963, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_370 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 370 :=
  ⟨3708073, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_371 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 371 :=
  ⟨3716173, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_372 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 372 :=
  ⟨3721273, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_373 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 373 :=
  ⟨3732373, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_374 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 374 :=
  ⟨3743473, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_375 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 375 :=
  ⟨375070573, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_376 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 376 :=
  ⟨3762673, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_377 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 377 :=
  ⟨3773773, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_378 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 378 :=
  ⟨3781873, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_379 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 379 :=
  ⟨3792973, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_380 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 380 :=
  ⟨3804083, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_381 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 381 :=
  ⟨3812183, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_382 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 382 :=
  ⟨3826283, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_383 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 383 :=
  ⟨3836383, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_384 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 384 :=
  ⟨3842483, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_385 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 385 :=
  ⟨3853583, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_386 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 386 :=
  ⟨3863683, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_387 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 387 :=
  ⟨3871783, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_388 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 388 :=
  ⟨388111883, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_389 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 389 :=
  ⟨3893983, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_390 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 390 :=
  ⟨390050093, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_391 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 391 :=
  ⟨3913193, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_392 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 392 :=
  ⟨3924293, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_393 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 393 :=
  ⟨3931393, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_394 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 394 :=
  ⟨3942493, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_395 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 395 :=
  ⟨395202593, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_396 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 396 :=
  ⟨3964693, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_397 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 397 :=
  ⟨3970793, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_398 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 398 :=
  ⟨3983893, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_399 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 399 :=
  ⟨3991993, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_700 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 700 :=
  ⟨700020007, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_701 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 701 :=
  ⟨7014107, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_702 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 702 :=
  ⟨702010207, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_703 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 703 :=
  ⟨7035307, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_704 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 704 :=
  ⟨7041407, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_705 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 705 :=
  ⟨7057507, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_706 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 706 :=
  ⟨7065607, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_707 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 707 :=
  ⟨7073707, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_708 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 708 :=
  ⟨7082807, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_709 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 709 :=
  ⟨7093907, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_710 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 710 :=
  ⟨7100017, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_711 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 711 :=
  ⟨7114117, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_712 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 712 :=
  ⟨7129217, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_713 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 713 :=
  ⟨7134317, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_714 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 714 :=
  ⟨7141417, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_715 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 715 :=
  ⟨7155517, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_716 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 716 :=
  ⟨716040617, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_717 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 717 :=
  ⟨7177717, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_718 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 718 :=
  ⟨718000817, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_719 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 719 :=
  ⟨7190917, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_720 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 720 :=
  ⟨720080027, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_721 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 721 :=
  ⟨7215127, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_722 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 722 :=
  ⟨7226227, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_723 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 723 :=
  ⟨723020327, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_724 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 724 :=
  ⟨7246427, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_725 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 725 :=
  ⟨7250527, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_726 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 726 :=
  ⟨7261627, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_727 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 727 :=
  ⟨7276727, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_728 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 728 :=
  ⟨728030827, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_729 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 729 :=
  ⟨7291927, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_730 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 730 :=
  ⟨7300037, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_731 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 731 :=
  ⟨7310137, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_732 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 732 :=
  ⟨7324237, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_733 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 733 :=
  ⟨733050337, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_734 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 734 :=
  ⟨7347437, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_735 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 735 :=
  ⟨7352537, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_736 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 736 :=
  ⟨7362637, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_737 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 737 :=
  ⟨737171737, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_738 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 738 :=
  ⟨7381837, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_739 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 739 :=
  ⟨7392937, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_740 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 740 :=
  ⟨7401047, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_741 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 741 :=
  ⟨7415147, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_742 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 742 :=
  ⟨742101247, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_743 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 743 :=
  ⟨7434347, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_744 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 744 :=
  ⟨744020447, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_745 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 745 :=
  ⟨7452547, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_746 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 746 :=
  ⟨7461647, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_747 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 747 :=
  ⟨7472747, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_748 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 748 :=
  ⟨7485847, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_749 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 749 :=
  ⟨7493947, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_750 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 750 :=
  ⟨7507057, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_751 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 751 :=
  ⟨7518157, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_752 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 752 :=
  ⟨7521257, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_753 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 753 :=
  ⟨753080357, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_754 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 754 :=
  ⟨7540457, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_755 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 755 :=
  ⟨755000557, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_756 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 756 :=
  ⟨7562657, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_757 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 757 :=
  ⟨7576757, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_758 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 758 :=
  ⟨7586857, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_759 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 759 :=
  ⟨7592957, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_760 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 760 :=
  ⟨7600067, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_761 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 761 :=
  ⟨7611167, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_762 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 762 :=
  ⟨7622267, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_763 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 763 :=
  ⟨7630367, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_764 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 764 :=
  ⟨7644467, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_765 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 765 :=
  ⟨7654567, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_766 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 766 :=
  ⟨7662667, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_767 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 767 :=
  ⟨7674767, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_768 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 768 :=
  ⟨7681867, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_769 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 769 :=
  ⟨7690967, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_770 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 770 :=
  ⟨770141077, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_771 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 771 :=
  ⟨7715177, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_772 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 772 :=
  ⟨7722277, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_773 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 773 :=
  ⟨7733377, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_774 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 774 :=
  ⟨7742477, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_775 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 775 :=
  ⟨7750577, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_776 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 776 :=
  ⟨7764677, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_777 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 777 :=
  ⟨7772777, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_778 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 778 :=
  ⟨7782877, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_779 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 779 :=
  ⟨7791977, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_780 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 780 :=
  ⟨7807087, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_781 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 781 :=
  ⟨7819187, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_782 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 782 :=
  ⟨7820287, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_783 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 783 :=
  ⟨7831387, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_784 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 784 :=
  ⟨7843487, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_785 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 785 :=
  ⟨7850587, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_786 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 786 :=
  ⟨7865687, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_787 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 787 :=
  ⟨7873787, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_788 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 788 :=
  ⟨7884887, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_789 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 789 :=
  ⟨7891987, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_790 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 790 :=
  ⟨790000097, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_791 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 791 :=
  ⟨7913197, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_792 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 792 :=
  ⟨792020297, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_793 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 793 :=
  ⟨7930397, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_794 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 794 :=
  ⟨7941497, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_795 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 795 :=
  ⟨7957597, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_796 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 796 :=
  ⟨7960697, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_797 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 797 :=
  ⟨7977797, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_798 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 798 :=
  ⟨7984897, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_799 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 799 :=
  ⟨7996997, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_900 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 900 :=
  ⟨9002009, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_901 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 901 :=
  ⟨9015109, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_902 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 902 :=
  ⟨9024209, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_903 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 903 :=
  ⟨9037309, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_904 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 904 :=
  ⟨9042409, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_905 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 905 :=
  ⟨905030509, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_906 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 906 :=
  ⟨9067609, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_907 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 907 :=
  ⟨9073709, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_908 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 908 :=
  ⟨908000809, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_909 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 909 :=
  ⟨9091909, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_910 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 910 :=
  ⟨9103019, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_911 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 911 :=
  ⟨9110119, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_912 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 912 :=
  ⟨9127219, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_913 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 913 :=
  ⟨9136319, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_914 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 914 :=
  ⟨9149419, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_915 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 915 :=
  ⟨915010519, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_916 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 916 :=
  ⟨9169619, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_917 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 917 :=
  ⟨9173719, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_918 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 918 :=
  ⟨9185819, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_919 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 919 :=
  ⟨9196919, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_920 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 920 :=
  ⟨9200029, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_921 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 921 :=
  ⟨9212129, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_922 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 922 :=
  ⟨9222229, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_923 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 923 :=
  ⟨9230329, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_924 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 924 :=
  ⟨924020429, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_925 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 925 :=
  ⟨9255529, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_926 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 926 :=
  ⟨9269629, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_927 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 927 :=
  ⟨9271729, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_928 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 928 :=
  ⟨9280829, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_929 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 929 :=
  ⟨929151929, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_930 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 930 :=
  ⟨930383039, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_931 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 931 :=
  ⟨9318139, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_932 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 932 :=
  ⟨9320239, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_933 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 933 :=
  ⟨9332339, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_934 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 934 :=
  ⟨934090439, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_935 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 935 :=
  ⟨9351539, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_936 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 936 :=
  ⟨936020639, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_937 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 937 :=
  ⟨9375739, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_938 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 938 :=
  ⟨9384839, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_939 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 939 :=
  ⟨9397939, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_940 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 940 :=
  ⟨9400049, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_941 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 941 :=
  ⟨9414149, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_942 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 942 :=
  ⟨942131249, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_943 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 943 :=
  ⟨9433349, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_944 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 944 :=
  ⟨9440449, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_945 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 945 :=
  ⟨9451549, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_946 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 946 :=
  ⟨946050649, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_947 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 947 :=
  ⟨9470749, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_948 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 948 :=
  ⟨948535849, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_949 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 949 :=
  ⟨9492949, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_950 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 950 :=
  ⟨9504059, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_951 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 951 :=
  ⟨9514159, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_952 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 952 :=
  ⟨9526259, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_953 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 953 :=
  ⟨953030359, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_954 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 954 :=
  ⟨9547459, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_955 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 955 :=
  ⟨9556559, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_956 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 956 :=
  ⟨9561659, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_957 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 957 :=
  ⟨9577759, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_958 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 958 :=
  ⟨9583859, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_959 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 959 :=
  ⟨959141959, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_960 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 960 :=
  ⟨9601069, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_961 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 961 :=
  ⟨9610169, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_962 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 962 :=
  ⟨9620269, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_963 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 963 :=
  ⟨9632369, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_964 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 964 :=
  ⟨9645469, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_965 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 965 :=
  ⟨9650569, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_966 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 966 :=
  ⟨966020669, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_967 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 967 :=
  ⟨9670769, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_968 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 968 :=
  ⟨9686869, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_969 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 969 :=
  ⟨969010969, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_970 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 970 :=
  ⟨9700079, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_971 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 971 :=
  ⟨9711179, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_972 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 972 :=
  ⟨9724279, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_973 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 973 :=
  ⟨9732379, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_974 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 974 :=
  ⟨9743479, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_975 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 975 :=
  ⟨9752579, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_976 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 976 :=
  ⟨9762679, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_977 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 977 :=
  ⟨9770779, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_978 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 978 :=
  ⟨9781879, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_979 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 979 :=
  ⟨9795979, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_980 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 980 :=
  ⟨9801089, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_981 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 981 :=
  ⟨9817189, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_982 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 982 :=
  ⟨9820289, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_983 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 983 :=
  ⟨9836389, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_984 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 984 :=
  ⟨9845489, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_985 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 985 :=
  ⟨9852589, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_986 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 986 :=
  ⟨986000689, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_987 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 987 :=
  ⟨9871789, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_988 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 988 :=
  ⟨9888889, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_989 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 989 :=
  ⟨9896989, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_990 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 990 :=
  ⟨9902099, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_991 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 991 :=
  ⟨9916199, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_992 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 992 :=
  ⟨9921299, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_993 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 993 :=
  ⟨9931399, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_994 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 994 :=
  ⟨994020499, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

lemma w_995 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 995 :=
  ⟨9957599, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_996 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 996 :=
  ⟨9965699, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_997 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 997 :=
  ⟨9978799, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

lemma w_998 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 998 :=
  ⟨9980899, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩⟩

set_option maxRecDepth 100000 in
lemma w_999 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 999 :=
  ⟨999070999, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩⟩

end OMA.A082769H1

open OMA.A082769H1 in
theorem OMA.solution : OMA.R_oeis_a082769_R1.H1 := by
  intro m hm hin
  obtain ⟨d, hd, k, hk0⟩ := hin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hk : k ≤ 2 := by
    by_contra h
    have h3 : 3 ≤ k := by omega
    have hp : 10 ^ 3 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) h3
    have hz : m / 10 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    omega
  obtain ⟨r, hr, rfl⟩ : ∃ r, r < 10 ^ k ∧ m = d * 10 ^ k + r := by
    refine ⟨m % 10 ^ k, Nat.mod_lt _ (by positivity), ?_⟩
    have h := Nat.div_add_mod m (10 ^ k)
    rw [hk0] at h
    rw [Nat.mul_comm d]
    exact h.symm
  clear hk0 hm
  rcases hd with rfl | rfl | rfl | rfl
  · interval_cases k
    · interval_cases r
      · exact w_1
    · interval_cases r
      · exact w_10
      · exact w_11
      · exact w_12
      · exact w_13
      · exact w_14
      · exact w_15
      · exact w_16
      · exact w_17
      · exact w_18
      · exact w_19
    · interval_cases r
      · exact w_100
      · exact w_101
      · exact w_102
      · exact w_103
      · exact w_104
      · exact w_105
      · exact w_106
      · exact w_107
      · exact w_108
      · exact w_109
      · exact w_110
      · exact w_111
      · exact w_112
      · exact w_113
      · exact w_114
      · exact w_115
      · exact w_116
      · exact w_117
      · exact w_118
      · exact w_119
      · exact w_120
      · exact w_121
      · exact w_122
      · exact w_123
      · exact w_124
      · exact w_125
      · exact w_126
      · exact w_127
      · exact w_128
      · exact w_129
      · exact w_130
      · exact w_131
      · exact w_132
      · exact w_133
      · exact w_134
      · exact w_135
      · exact w_136
      · exact w_137
      · exact w_138
      · exact w_139
      · exact w_140
      · exact w_141
      · exact w_142
      · exact w_143
      · exact w_144
      · exact w_145
      · exact w_146
      · exact w_147
      · exact w_148
      · exact w_149
      · exact w_150
      · exact w_151
      · exact w_152
      · exact w_153
      · exact w_154
      · exact w_155
      · exact w_156
      · exact w_157
      · exact w_158
      · exact w_159
      · exact w_160
      · exact w_161
      · exact w_162
      · exact w_163
      · exact w_164
      · exact w_165
      · exact w_166
      · exact w_167
      · exact w_168
      · exact w_169
      · exact w_170
      · exact w_171
      · exact w_172
      · exact w_173
      · exact w_174
      · exact w_175
      · exact w_176
      · exact w_177
      · exact w_178
      · exact w_179
      · exact w_180
      · exact w_181
      · exact w_182
      · exact w_183
      · exact w_184
      · exact w_185
      · exact w_186
      · exact w_187
      · exact w_188
      · exact w_189
      · exact w_190
      · exact w_191
      · exact w_192
      · exact w_193
      · exact w_194
      · exact w_195
      · exact w_196
      · exact w_197
      · exact w_198
      · exact w_199
  · interval_cases k
    · interval_cases r
      · exact w_3
    · interval_cases r
      · exact w_30
      · exact w_31
      · exact w_32
      · exact w_33
      · exact w_34
      · exact w_35
      · exact w_36
      · exact w_37
      · exact w_38
      · exact w_39
    · interval_cases r
      · exact w_300
      · exact w_301
      · exact w_302
      · exact w_303
      · exact w_304
      · exact w_305
      · exact w_306
      · exact w_307
      · exact w_308
      · exact w_309
      · exact w_310
      · exact w_311
      · exact w_312
      · exact w_313
      · exact w_314
      · exact w_315
      · exact w_316
      · exact w_317
      · exact w_318
      · exact w_319
      · exact w_320
      · exact w_321
      · exact w_322
      · exact w_323
      · exact w_324
      · exact w_325
      · exact w_326
      · exact w_327
      · exact w_328
      · exact w_329
      · exact w_330
      · exact w_331
      · exact w_332
      · exact w_333
      · exact w_334
      · exact w_335
      · exact w_336
      · exact w_337
      · exact w_338
      · exact w_339
      · exact w_340
      · exact w_341
      · exact w_342
      · exact w_343
      · exact w_344
      · exact w_345
      · exact w_346
      · exact w_347
      · exact w_348
      · exact w_349
      · exact w_350
      · exact w_351
      · exact w_352
      · exact w_353
      · exact w_354
      · exact w_355
      · exact w_356
      · exact w_357
      · exact w_358
      · exact w_359
      · exact w_360
      · exact w_361
      · exact w_362
      · exact w_363
      · exact w_364
      · exact w_365
      · exact w_366
      · exact w_367
      · exact w_368
      · exact w_369
      · exact w_370
      · exact w_371
      · exact w_372
      · exact w_373
      · exact w_374
      · exact w_375
      · exact w_376
      · exact w_377
      · exact w_378
      · exact w_379
      · exact w_380
      · exact w_381
      · exact w_382
      · exact w_383
      · exact w_384
      · exact w_385
      · exact w_386
      · exact w_387
      · exact w_388
      · exact w_389
      · exact w_390
      · exact w_391
      · exact w_392
      · exact w_393
      · exact w_394
      · exact w_395
      · exact w_396
      · exact w_397
      · exact w_398
      · exact w_399
  · interval_cases k
    · interval_cases r
      · exact w_7
    · interval_cases r
      · exact w_70
      · exact w_71
      · exact w_72
      · exact w_73
      · exact w_74
      · exact w_75
      · exact w_76
      · exact w_77
      · exact w_78
      · exact w_79
    · interval_cases r
      · exact w_700
      · exact w_701
      · exact w_702
      · exact w_703
      · exact w_704
      · exact w_705
      · exact w_706
      · exact w_707
      · exact w_708
      · exact w_709
      · exact w_710
      · exact w_711
      · exact w_712
      · exact w_713
      · exact w_714
      · exact w_715
      · exact w_716
      · exact w_717
      · exact w_718
      · exact w_719
      · exact w_720
      · exact w_721
      · exact w_722
      · exact w_723
      · exact w_724
      · exact w_725
      · exact w_726
      · exact w_727
      · exact w_728
      · exact w_729
      · exact w_730
      · exact w_731
      · exact w_732
      · exact w_733
      · exact w_734
      · exact w_735
      · exact w_736
      · exact w_737
      · exact w_738
      · exact w_739
      · exact w_740
      · exact w_741
      · exact w_742
      · exact w_743
      · exact w_744
      · exact w_745
      · exact w_746
      · exact w_747
      · exact w_748
      · exact w_749
      · exact w_750
      · exact w_751
      · exact w_752
      · exact w_753
      · exact w_754
      · exact w_755
      · exact w_756
      · exact w_757
      · exact w_758
      · exact w_759
      · exact w_760
      · exact w_761
      · exact w_762
      · exact w_763
      · exact w_764
      · exact w_765
      · exact w_766
      · exact w_767
      · exact w_768
      · exact w_769
      · exact w_770
      · exact w_771
      · exact w_772
      · exact w_773
      · exact w_774
      · exact w_775
      · exact w_776
      · exact w_777
      · exact w_778
      · exact w_779
      · exact w_780
      · exact w_781
      · exact w_782
      · exact w_783
      · exact w_784
      · exact w_785
      · exact w_786
      · exact w_787
      · exact w_788
      · exact w_789
      · exact w_790
      · exact w_791
      · exact w_792
      · exact w_793
      · exact w_794
      · exact w_795
      · exact w_796
      · exact w_797
      · exact w_798
      · exact w_799
  · interval_cases k
    · interval_cases r
      · exact w_9
    · interval_cases r
      · exact w_90
      · exact w_91
      · exact w_92
      · exact w_93
      · exact w_94
      · exact w_95
      · exact w_96
      · exact w_97
      · exact w_98
      · exact w_99
    · interval_cases r
      · exact w_900
      · exact w_901
      · exact w_902
      · exact w_903
      · exact w_904
      · exact w_905
      · exact w_906
      · exact w_907
      · exact w_908
      · exact w_909
      · exact w_910
      · exact w_911
      · exact w_912
      · exact w_913
      · exact w_914
      · exact w_915
      · exact w_916
      · exact w_917
      · exact w_918
      · exact w_919
      · exact w_920
      · exact w_921
      · exact w_922
      · exact w_923
      · exact w_924
      · exact w_925
      · exact w_926
      · exact w_927
      · exact w_928
      · exact w_929
      · exact w_930
      · exact w_931
      · exact w_932
      · exact w_933
      · exact w_934
      · exact w_935
      · exact w_936
      · exact w_937
      · exact w_938
      · exact w_939
      · exact w_940
      · exact w_941
      · exact w_942
      · exact w_943
      · exact w_944
      · exact w_945
      · exact w_946
      · exact w_947
      · exact w_948
      · exact w_949
      · exact w_950
      · exact w_951
      · exact w_952
      · exact w_953
      · exact w_954
      · exact w_955
      · exact w_956
      · exact w_957
      · exact w_958
      · exact w_959
      · exact w_960
      · exact w_961
      · exact w_962
      · exact w_963
      · exact w_964
      · exact w_965
      · exact w_966
      · exact w_967
      · exact w_968
      · exact w_969
      · exact w_970
      · exact w_971
      · exact w_972
      · exact w_973
      · exact w_974
      · exact w_975
      · exact w_976
      · exact w_977
      · exact w_978
      · exact w_979
      · exact w_980
      · exact w_981
      · exact w_982
      · exact w_983
      · exact w_984
      · exact w_985
      · exact w_986
      · exact w_987
      · exact w_988
      · exact w_989
      · exact w_990
      · exact w_991
      · exact w_992
      · exact w_993
      · exact w_994
      · exact w_995
      · exact w_996
      · exact w_997
      · exact w_998
      · exact w_999
