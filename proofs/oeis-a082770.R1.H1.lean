import OMAReductions.R_oeis_a082770_R1

-- Step oeis-a082770.R1.H1: hypothesis H1 of reduction oeis-a082770.R1
-- Credit: @markgoho
-- One explicit palindromic prime for each of the 444 prefixes d * 10 ^ k + r (d in 1, 3, 7, 9 and k at most 2):
-- the prefix, a palindromic middle of one or three digits, then the prefix reversed.

open OMA.S_oeis_a082770

namespace OMA.A082770H1

lemma w_1 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 1 ∧
    2 * digitCount 1 < digitCount p :=
  ⟨101, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_3 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 3 ∧
    2 * digitCount 3 < digitCount p :=
  ⟨313, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_7 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 7 ∧
    2 * digitCount 7 < digitCount p :=
  ⟨727, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_9 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 9 ∧
    2 * digitCount 9 < digitCount p :=
  ⟨919, by norm_num, by unfold IsPalindrome; decide, ⟨2, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_10 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 10 ∧
    2 * digitCount 10 < digitCount p :=
  ⟨10301, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_11 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 11 ∧
    2 * digitCount 11 < digitCount p :=
  ⟨11311, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_12 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 12 ∧
    2 * digitCount 12 < digitCount p :=
  ⟨12421, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_13 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 13 ∧
    2 * digitCount 13 < digitCount p :=
  ⟨13331, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_14 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 14 ∧
    2 * digitCount 14 < digitCount p :=
  ⟨14341, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_15 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 15 ∧
    2 * digitCount 15 < digitCount p :=
  ⟨15451, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_16 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 16 ∧
    2 * digitCount 16 < digitCount p :=
  ⟨16061, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_17 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 17 ∧
    2 * digitCount 17 < digitCount p :=
  ⟨17471, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_18 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 18 ∧
    2 * digitCount 18 < digitCount p :=
  ⟨18181, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_19 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 19 ∧
    2 * digitCount 19 < digitCount p :=
  ⟨19391, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_30 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 30 ∧
    2 * digitCount 30 < digitCount p :=
  ⟨30103, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_31 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 31 ∧
    2 * digitCount 31 < digitCount p :=
  ⟨31013, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_32 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 32 ∧
    2 * digitCount 32 < digitCount p :=
  ⟨32323, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_33 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 33 ∧
    2 * digitCount 33 < digitCount p :=
  ⟨33533, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_34 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 34 ∧
    2 * digitCount 34 < digitCount p :=
  ⟨34543, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_35 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 35 ∧
    2 * digitCount 35 < digitCount p :=
  ⟨35053, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_36 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 36 ∧
    2 * digitCount 36 < digitCount p :=
  ⟨36263, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_37 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 37 ∧
    2 * digitCount 37 < digitCount p :=
  ⟨37273, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_38 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 38 ∧
    2 * digitCount 38 < digitCount p :=
  ⟨38083, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_39 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 39 ∧
    2 * digitCount 39 < digitCount p :=
  ⟨39293, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_70 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 70 ∧
    2 * digitCount 70 < digitCount p :=
  ⟨70207, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_71 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 71 ∧
    2 * digitCount 71 < digitCount p :=
  ⟨71317, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_72 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 72 ∧
    2 * digitCount 72 < digitCount p :=
  ⟨72227, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_73 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 73 ∧
    2 * digitCount 73 < digitCount p :=
  ⟨73037, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_74 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 74 ∧
    2 * digitCount 74 < digitCount p :=
  ⟨74047, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_75 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 75 ∧
    2 * digitCount 75 < digitCount p :=
  ⟨75557, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_76 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 76 ∧
    2 * digitCount 76 < digitCount p :=
  ⟨76367, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_77 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 77 ∧
    2 * digitCount 77 < digitCount p :=
  ⟨77377, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_78 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 78 ∧
    2 * digitCount 78 < digitCount p :=
  ⟨78487, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_79 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 79 ∧
    2 * digitCount 79 < digitCount p :=
  ⟨79397, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_90 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 90 ∧
    2 * digitCount 90 < digitCount p :=
  ⟨90709, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_91 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 91 ∧
    2 * digitCount 91 < digitCount p :=
  ⟨91019, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_92 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 92 ∧
    2 * digitCount 92 < digitCount p :=
  ⟨9200029, by norm_num, by unfold IsPalindrome; decide, ⟨5, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_93 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 93 ∧
    2 * digitCount 93 < digitCount p :=
  ⟨93139, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_94 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 94 ∧
    2 * digitCount 94 < digitCount p :=
  ⟨94049, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_95 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 95 ∧
    2 * digitCount 95 < digitCount p :=
  ⟨95959, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_96 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 96 ∧
    2 * digitCount 96 < digitCount p :=
  ⟨96269, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_97 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 97 ∧
    2 * digitCount 97 < digitCount p :=
  ⟨97379, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_98 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 98 ∧
    2 * digitCount 98 < digitCount p :=
  ⟨98389, by norm_num, by unfold IsPalindrome; decide, ⟨3, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_99 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 99 ∧
    2 * digitCount 99 < digitCount p :=
  ⟨9902099, by norm_num, by unfold IsPalindrome; decide, ⟨5, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_100 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 100 ∧
    2 * digitCount 100 < digitCount p :=
  ⟨1003001, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_101 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 101 ∧
    2 * digitCount 101 < digitCount p :=
  ⟨101030101, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_102 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 102 ∧
    2 * digitCount 102 < digitCount p :=
  ⟨1022201, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_103 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 103 ∧
    2 * digitCount 103 < digitCount p :=
  ⟨1035301, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_104 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 104 ∧
    2 * digitCount 104 < digitCount p :=
  ⟨1043401, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_105 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 105 ∧
    2 * digitCount 105 < digitCount p :=
  ⟨1055501, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_106 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 106 ∧
    2 * digitCount 106 < digitCount p :=
  ⟨1062601, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_107 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 107 ∧
    2 * digitCount 107 < digitCount p :=
  ⟨1074701, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_108 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 108 ∧
    2 * digitCount 108 < digitCount p :=
  ⟨1082801, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_109 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 109 ∧
    2 * digitCount 109 < digitCount p :=
  ⟨1092901, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_110 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 110 ∧
    2 * digitCount 110 < digitCount p :=
  ⟨110111011, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_111 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 111 ∧
    2 * digitCount 111 < digitCount p :=
  ⟨1114111, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_112 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 112 ∧
    2 * digitCount 112 < digitCount p :=
  ⟨1120211, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_113 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 113 ∧
    2 * digitCount 113 < digitCount p :=
  ⟨1134311, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_114 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 114 ∧
    2 * digitCount 114 < digitCount p :=
  ⟨1145411, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_115 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 115 ∧
    2 * digitCount 115 < digitCount p :=
  ⟨1150511, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_116 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 116 ∧
    2 * digitCount 116 < digitCount p :=
  ⟨1160611, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_117 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 117 ∧
    2 * digitCount 117 < digitCount p :=
  ⟨1175711, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_118 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 118 ∧
    2 * digitCount 118 < digitCount p :=
  ⟨1180811, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_119 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 119 ∧
    2 * digitCount 119 < digitCount p :=
  ⟨1190911, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_120 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 120 ∧
    2 * digitCount 120 < digitCount p :=
  ⟨1201021, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_121 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 121 ∧
    2 * digitCount 121 < digitCount p :=
  ⟨1212121, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_122 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 122 ∧
    2 * digitCount 122 < digitCount p :=
  ⟨1221221, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_123 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 123 ∧
    2 * digitCount 123 < digitCount p :=
  ⟨1235321, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_124 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 124 ∧
    2 * digitCount 124 < digitCount p :=
  ⟨1242421, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_125 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 125 ∧
    2 * digitCount 125 < digitCount p :=
  ⟨1250521, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_126 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 126 ∧
    2 * digitCount 126 < digitCount p :=
  ⟨1262621, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_127 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 127 ∧
    2 * digitCount 127 < digitCount p :=
  ⟨1273721, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_128 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 128 ∧
    2 * digitCount 128 < digitCount p :=
  ⟨1280821, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_129 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 129 ∧
    2 * digitCount 129 < digitCount p :=
  ⟨129080921, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_130 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 130 ∧
    2 * digitCount 130 < digitCount p :=
  ⟨1300031, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_131 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 131 ∧
    2 * digitCount 131 < digitCount p :=
  ⟨1311131, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_132 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 132 ∧
    2 * digitCount 132 < digitCount p :=
  ⟨1327231, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_133 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 133 ∧
    2 * digitCount 133 < digitCount p :=
  ⟨1333331, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_134 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 134 ∧
    2 * digitCount 134 < digitCount p :=
  ⟨1343431, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_135 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 135 ∧
    2 * digitCount 135 < digitCount p :=
  ⟨135010531, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_136 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 136 ∧
    2 * digitCount 136 < digitCount p :=
  ⟨1360631, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_137 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 137 ∧
    2 * digitCount 137 < digitCount p :=
  ⟨1371731, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_138 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 138 ∧
    2 * digitCount 138 < digitCount p :=
  ⟨138040831, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_139 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 139 ∧
    2 * digitCount 139 < digitCount p :=
  ⟨1390931, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_140 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 140 ∧
    2 * digitCount 140 < digitCount p :=
  ⟨1407041, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_141 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 141 ∧
    2 * digitCount 141 < digitCount p :=
  ⟨1411141, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_142 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 142 ∧
    2 * digitCount 142 < digitCount p :=
  ⟨1422241, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_143 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 143 ∧
    2 * digitCount 143 < digitCount p :=
  ⟨1437341, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_144 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 144 ∧
    2 * digitCount 144 < digitCount p :=
  ⟨1444441, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_145 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 145 ∧
    2 * digitCount 145 < digitCount p :=
  ⟨1452541, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_146 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 146 ∧
    2 * digitCount 146 < digitCount p :=
  ⟨1461641, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_147 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 147 ∧
    2 * digitCount 147 < digitCount p :=
  ⟨147191741, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_148 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 148 ∧
    2 * digitCount 148 < digitCount p :=
  ⟨1486841, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_149 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 149 ∧
    2 * digitCount 149 < digitCount p :=
  ⟨1490941, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_150 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 150 ∧
    2 * digitCount 150 < digitCount p :=
  ⟨1508051, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_151 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 151 ∧
    2 * digitCount 151 < digitCount p :=
  ⟨1513151, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_152 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 152 ∧
    2 * digitCount 152 < digitCount p :=
  ⟨1520251, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_153 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 153 ∧
    2 * digitCount 153 < digitCount p :=
  ⟨1532351, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_154 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 154 ∧
    2 * digitCount 154 < digitCount p :=
  ⟨1542451, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_155 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 155 ∧
    2 * digitCount 155 < digitCount p :=
  ⟨1550551, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_156 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 156 ∧
    2 * digitCount 156 < digitCount p :=
  ⟨1565651, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_157 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 157 ∧
    2 * digitCount 157 < digitCount p :=
  ⟨1572751, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_158 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 158 ∧
    2 * digitCount 158 < digitCount p :=
  ⟨1580851, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_159 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 159 ∧
    2 * digitCount 159 < digitCount p :=
  ⟨1594951, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_160 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 160 ∧
    2 * digitCount 160 < digitCount p :=
  ⟨1600061, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_161 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 161 ∧
    2 * digitCount 161 < digitCount p :=
  ⟨1611161, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_162 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 162 ∧
    2 * digitCount 162 < digitCount p :=
  ⟨1628261, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_163 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 163 ∧
    2 * digitCount 163 < digitCount p :=
  ⟨1630361, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_164 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 164 ∧
    2 * digitCount 164 < digitCount p :=
  ⟨1640461, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_165 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 165 ∧
    2 * digitCount 165 < digitCount p :=
  ⟨1654561, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_166 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 166 ∧
    2 * digitCount 166 < digitCount p :=
  ⟨1660661, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_167 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 167 ∧
    2 * digitCount 167 < digitCount p :=
  ⟨1670761, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_168 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 168 ∧
    2 * digitCount 168 < digitCount p :=
  ⟨1684861, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_169 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 169 ∧
    2 * digitCount 169 < digitCount p :=
  ⟨1695961, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_170 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 170 ∧
    2 * digitCount 170 < digitCount p :=
  ⟨1703071, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_171 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 171 ∧
    2 * digitCount 171 < digitCount p :=
  ⟨1712171, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_172 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 172 ∧
    2 * digitCount 172 < digitCount p :=
  ⟨172060271, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_173 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 173 ∧
    2 * digitCount 173 < digitCount p :=
  ⟨1730371, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_174 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 174 ∧
    2 * digitCount 174 < digitCount p :=
  ⟨1748471, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_175 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 175 ∧
    2 * digitCount 175 < digitCount p :=
  ⟨1755571, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_176 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 176 ∧
    2 * digitCount 176 < digitCount p :=
  ⟨1761671, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_177 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 177 ∧
    2 * digitCount 177 < digitCount p :=
  ⟨1777771, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_178 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 178 ∧
    2 * digitCount 178 < digitCount p :=
  ⟨178101871, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_179 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 179 ∧
    2 * digitCount 179 < digitCount p :=
  ⟨1793971, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_180 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 180 ∧
    2 * digitCount 180 < digitCount p :=
  ⟨1802081, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_181 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 181 ∧
    2 * digitCount 181 < digitCount p :=
  ⟨181111181, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_182 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 182 ∧
    2 * digitCount 182 < digitCount p :=
  ⟨1820281, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_183 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 183 ∧
    2 * digitCount 183 < digitCount p :=
  ⟨1831381, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_184 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 184 ∧
    2 * digitCount 184 < digitCount p :=
  ⟨1842481, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_185 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 185 ∧
    2 * digitCount 185 < digitCount p :=
  ⟨1851581, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_186 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 186 ∧
    2 * digitCount 186 < digitCount p :=
  ⟨1865681, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_187 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 187 ∧
    2 * digitCount 187 < digitCount p :=
  ⟨1876781, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_188 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 188 ∧
    2 * digitCount 188 < digitCount p :=
  ⟨1880881, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_189 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 189 ∧
    2 * digitCount 189 < digitCount p :=
  ⟨1895981, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_190 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 190 ∧
    2 * digitCount 190 < digitCount p :=
  ⟨1903091, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_191 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 191 ∧
    2 * digitCount 191 < digitCount p :=
  ⟨1917191, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_192 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 192 ∧
    2 * digitCount 192 < digitCount p :=
  ⟨1924291, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_193 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 193 ∧
    2 * digitCount 193 < digitCount p :=
  ⟨1930391, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_194 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 194 ∧
    2 * digitCount 194 < digitCount p :=
  ⟨1941491, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_195 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 195 ∧
    2 * digitCount 195 < digitCount p :=
  ⟨1951591, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_196 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 196 ∧
    2 * digitCount 196 < digitCount p :=
  ⟨1963691, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_197 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 197 ∧
    2 * digitCount 197 < digitCount p :=
  ⟨1970791, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_198 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 198 ∧
    2 * digitCount 198 < digitCount p :=
  ⟨1981891, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_199 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 199 ∧
    2 * digitCount 199 < digitCount p :=
  ⟨1993991, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_300 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 300 ∧
    2 * digitCount 300 < digitCount p :=
  ⟨3001003, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_301 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 301 ∧
    2 * digitCount 301 < digitCount p :=
  ⟨3016103, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_302 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 302 ∧
    2 * digitCount 302 < digitCount p :=
  ⟨3026203, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_303 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 303 ∧
    2 * digitCount 303 < digitCount p :=
  ⟨303050303, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_304 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 304 ∧
    2 * digitCount 304 < digitCount p :=
  ⟨304050403, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_305 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 305 ∧
    2 * digitCount 305 < digitCount p :=
  ⟨305090503, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_306 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 306 ∧
    2 * digitCount 306 < digitCount p :=
  ⟨3064603, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_307 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 307 ∧
    2 * digitCount 307 < digitCount p :=
  ⟨3072703, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_308 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 308 ∧
    2 * digitCount 308 < digitCount p :=
  ⟨3083803, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_309 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 309 ∧
    2 * digitCount 309 < digitCount p :=
  ⟨3091903, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_310 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 310 ∧
    2 * digitCount 310 < digitCount p :=
  ⟨3103013, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_311 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 311 ∧
    2 * digitCount 311 < digitCount p :=
  ⟨311262113, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_312 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 312 ∧
    2 * digitCount 312 < digitCount p :=
  ⟨3127213, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_313 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 313 ∧
    2 * digitCount 313 < digitCount p :=
  ⟨3135313, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_314 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 314 ∧
    2 * digitCount 314 < digitCount p :=
  ⟨3140413, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_315 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 315 ∧
    2 * digitCount 315 < digitCount p :=
  ⟨3155513, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_316 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 316 ∧
    2 * digitCount 316 < digitCount p :=
  ⟨3160613, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_317 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 317 ∧
    2 * digitCount 317 < digitCount p :=
  ⟨317060713, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_318 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 318 ∧
    2 * digitCount 318 < digitCount p :=
  ⟨3181813, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_319 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 319 ∧
    2 * digitCount 319 < digitCount p :=
  ⟨3193913, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_320 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 320 ∧
    2 * digitCount 320 < digitCount p :=
  ⟨320060023, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_321 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 321 ∧
    2 * digitCount 321 < digitCount p :=
  ⟨3211123, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_322 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 322 ∧
    2 * digitCount 322 < digitCount p :=
  ⟨3222223, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_323 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 323 ∧
    2 * digitCount 323 < digitCount p :=
  ⟨3233323, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_324 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 324 ∧
    2 * digitCount 324 < digitCount p :=
  ⟨3241423, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_325 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 325 ∧
    2 * digitCount 325 < digitCount p :=
  ⟨3252523, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_326 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 326 ∧
    2 * digitCount 326 < digitCount p :=
  ⟨3260623, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_327 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 327 ∧
    2 * digitCount 327 < digitCount p :=
  ⟨3272723, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_328 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 328 ∧
    2 * digitCount 328 < digitCount p :=
  ⟨3283823, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_329 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 329 ∧
    2 * digitCount 329 < digitCount p :=
  ⟨3291923, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_330 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 330 ∧
    2 * digitCount 330 < digitCount p :=
  ⟨3304033, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_331 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 331 ∧
    2 * digitCount 331 < digitCount p :=
  ⟨3310133, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_332 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 332 ∧
    2 * digitCount 332 < digitCount p :=
  ⟨3321233, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_333 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 333 ∧
    2 * digitCount 333 < digitCount p :=
  ⟨3331333, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_334 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 334 ∧
    2 * digitCount 334 < digitCount p :=
  ⟨3343433, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_335 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 335 ∧
    2 * digitCount 335 < digitCount p :=
  ⟨3353533, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_336 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 336 ∧
    2 * digitCount 336 < digitCount p :=
  ⟨3362633, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_337 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 337 ∧
    2 * digitCount 337 < digitCount p :=
  ⟨337000733, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_338 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 338 ∧
    2 * digitCount 338 < digitCount p :=
  ⟨3380833, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_339 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 339 ∧
    2 * digitCount 339 < digitCount p :=
  ⟨3391933, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_340 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 340 ∧
    2 * digitCount 340 < digitCount p :=
  ⟨3400043, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_341 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 341 ∧
    2 * digitCount 341 < digitCount p :=
  ⟨3411143, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_342 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 342 ∧
    2 * digitCount 342 < digitCount p :=
  ⟨3424243, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_343 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 343 ∧
    2 * digitCount 343 < digitCount p :=
  ⟨3439343, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_344 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 344 ∧
    2 * digitCount 344 < digitCount p :=
  ⟨3441443, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_345 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 345 ∧
    2 * digitCount 345 < digitCount p :=
  ⟨3452543, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_346 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 346 ∧
    2 * digitCount 346 < digitCount p :=
  ⟨3460643, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_347 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 347 ∧
    2 * digitCount 347 < digitCount p :=
  ⟨3470743, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_348 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 348 ∧
    2 * digitCount 348 < digitCount p :=
  ⟨3485843, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_349 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 349 ∧
    2 * digitCount 349 < digitCount p :=
  ⟨349050943, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_350 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 350 ∧
    2 * digitCount 350 < digitCount p :=
  ⟨3503053, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_351 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 351 ∧
    2 * digitCount 351 < digitCount p :=
  ⟨3515153, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_352 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 352 ∧
    2 * digitCount 352 < digitCount p :=
  ⟨3528253, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_353 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 353 ∧
    2 * digitCount 353 < digitCount p :=
  ⟨353060353, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_354 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 354 ∧
    2 * digitCount 354 < digitCount p :=
  ⟨3541453, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_355 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 355 ∧
    2 * digitCount 355 < digitCount p :=
  ⟨3553553, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_356 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 356 ∧
    2 * digitCount 356 < digitCount p :=
  ⟨3563653, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_357 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 357 ∧
    2 * digitCount 357 < digitCount p :=
  ⟨357020753, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_358 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 358 ∧
    2 * digitCount 358 < digitCount p :=
  ⟨3586853, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_359 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 359 ∧
    2 * digitCount 359 < digitCount p :=
  ⟨3590953, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_360 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 360 ∧
    2 * digitCount 360 < digitCount p :=
  ⟨3601063, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_361 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 361 ∧
    2 * digitCount 361 < digitCount p :=
  ⟨3618163, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_362 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 362 ∧
    2 * digitCount 362 < digitCount p :=
  ⟨3621263, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_363 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 363 ∧
    2 * digitCount 363 < digitCount p :=
  ⟨3635363, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_364 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 364 ∧
    2 * digitCount 364 < digitCount p :=
  ⟨3643463, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_365 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 365 ∧
    2 * digitCount 365 < digitCount p :=
  ⟨365282563, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_366 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 366 ∧
    2 * digitCount 366 < digitCount p :=
  ⟨366040663, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_367 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 367 ∧
    2 * digitCount 367 < digitCount p :=
  ⟨3670763, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_368 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 368 ∧
    2 * digitCount 368 < digitCount p :=
  ⟨3680863, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_369 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 369 ∧
    2 * digitCount 369 < digitCount p :=
  ⟨3698963, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_370 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 370 ∧
    2 * digitCount 370 < digitCount p :=
  ⟨3708073, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_371 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 371 ∧
    2 * digitCount 371 < digitCount p :=
  ⟨3716173, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_372 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 372 ∧
    2 * digitCount 372 < digitCount p :=
  ⟨3721273, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_373 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 373 ∧
    2 * digitCount 373 < digitCount p :=
  ⟨3732373, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_374 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 374 ∧
    2 * digitCount 374 < digitCount p :=
  ⟨3743473, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_375 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 375 ∧
    2 * digitCount 375 < digitCount p :=
  ⟨375070573, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_376 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 376 ∧
    2 * digitCount 376 < digitCount p :=
  ⟨3762673, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_377 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 377 ∧
    2 * digitCount 377 < digitCount p :=
  ⟨3773773, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_378 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 378 ∧
    2 * digitCount 378 < digitCount p :=
  ⟨3781873, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_379 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 379 ∧
    2 * digitCount 379 < digitCount p :=
  ⟨3792973, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_380 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 380 ∧
    2 * digitCount 380 < digitCount p :=
  ⟨3804083, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_381 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 381 ∧
    2 * digitCount 381 < digitCount p :=
  ⟨3812183, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_382 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 382 ∧
    2 * digitCount 382 < digitCount p :=
  ⟨3826283, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_383 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 383 ∧
    2 * digitCount 383 < digitCount p :=
  ⟨3836383, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_384 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 384 ∧
    2 * digitCount 384 < digitCount p :=
  ⟨3842483, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_385 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 385 ∧
    2 * digitCount 385 < digitCount p :=
  ⟨3853583, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_386 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 386 ∧
    2 * digitCount 386 < digitCount p :=
  ⟨3863683, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_387 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 387 ∧
    2 * digitCount 387 < digitCount p :=
  ⟨3871783, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_388 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 388 ∧
    2 * digitCount 388 < digitCount p :=
  ⟨388111883, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_389 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 389 ∧
    2 * digitCount 389 < digitCount p :=
  ⟨3893983, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_390 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 390 ∧
    2 * digitCount 390 < digitCount p :=
  ⟨390050093, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_391 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 391 ∧
    2 * digitCount 391 < digitCount p :=
  ⟨3913193, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_392 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 392 ∧
    2 * digitCount 392 < digitCount p :=
  ⟨3924293, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_393 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 393 ∧
    2 * digitCount 393 < digitCount p :=
  ⟨3931393, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_394 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 394 ∧
    2 * digitCount 394 < digitCount p :=
  ⟨3942493, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_395 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 395 ∧
    2 * digitCount 395 < digitCount p :=
  ⟨395202593, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_396 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 396 ∧
    2 * digitCount 396 < digitCount p :=
  ⟨3964693, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_397 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 397 ∧
    2 * digitCount 397 < digitCount p :=
  ⟨3970793, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_398 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 398 ∧
    2 * digitCount 398 < digitCount p :=
  ⟨3983893, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_399 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 399 ∧
    2 * digitCount 399 < digitCount p :=
  ⟨3991993, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_700 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 700 ∧
    2 * digitCount 700 < digitCount p :=
  ⟨700020007, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_701 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 701 ∧
    2 * digitCount 701 < digitCount p :=
  ⟨7014107, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_702 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 702 ∧
    2 * digitCount 702 < digitCount p :=
  ⟨702010207, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_703 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 703 ∧
    2 * digitCount 703 < digitCount p :=
  ⟨7035307, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_704 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 704 ∧
    2 * digitCount 704 < digitCount p :=
  ⟨7041407, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_705 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 705 ∧
    2 * digitCount 705 < digitCount p :=
  ⟨7057507, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_706 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 706 ∧
    2 * digitCount 706 < digitCount p :=
  ⟨7065607, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_707 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 707 ∧
    2 * digitCount 707 < digitCount p :=
  ⟨7073707, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_708 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 708 ∧
    2 * digitCount 708 < digitCount p :=
  ⟨7082807, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_709 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 709 ∧
    2 * digitCount 709 < digitCount p :=
  ⟨7093907, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_710 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 710 ∧
    2 * digitCount 710 < digitCount p :=
  ⟨7100017, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_711 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 711 ∧
    2 * digitCount 711 < digitCount p :=
  ⟨7114117, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_712 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 712 ∧
    2 * digitCount 712 < digitCount p :=
  ⟨7129217, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_713 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 713 ∧
    2 * digitCount 713 < digitCount p :=
  ⟨7134317, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_714 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 714 ∧
    2 * digitCount 714 < digitCount p :=
  ⟨7141417, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_715 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 715 ∧
    2 * digitCount 715 < digitCount p :=
  ⟨7155517, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_716 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 716 ∧
    2 * digitCount 716 < digitCount p :=
  ⟨716040617, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_717 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 717 ∧
    2 * digitCount 717 < digitCount p :=
  ⟨7177717, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_718 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 718 ∧
    2 * digitCount 718 < digitCount p :=
  ⟨718000817, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_719 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 719 ∧
    2 * digitCount 719 < digitCount p :=
  ⟨7190917, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_720 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 720 ∧
    2 * digitCount 720 < digitCount p :=
  ⟨720080027, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_721 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 721 ∧
    2 * digitCount 721 < digitCount p :=
  ⟨7215127, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_722 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 722 ∧
    2 * digitCount 722 < digitCount p :=
  ⟨7226227, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_723 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 723 ∧
    2 * digitCount 723 < digitCount p :=
  ⟨723020327, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_724 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 724 ∧
    2 * digitCount 724 < digitCount p :=
  ⟨7246427, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_725 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 725 ∧
    2 * digitCount 725 < digitCount p :=
  ⟨7250527, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_726 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 726 ∧
    2 * digitCount 726 < digitCount p :=
  ⟨7261627, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_727 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 727 ∧
    2 * digitCount 727 < digitCount p :=
  ⟨7276727, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_728 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 728 ∧
    2 * digitCount 728 < digitCount p :=
  ⟨728030827, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_729 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 729 ∧
    2 * digitCount 729 < digitCount p :=
  ⟨7291927, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_730 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 730 ∧
    2 * digitCount 730 < digitCount p :=
  ⟨7300037, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_731 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 731 ∧
    2 * digitCount 731 < digitCount p :=
  ⟨7310137, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_732 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 732 ∧
    2 * digitCount 732 < digitCount p :=
  ⟨7324237, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_733 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 733 ∧
    2 * digitCount 733 < digitCount p :=
  ⟨733050337, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_734 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 734 ∧
    2 * digitCount 734 < digitCount p :=
  ⟨7347437, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_735 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 735 ∧
    2 * digitCount 735 < digitCount p :=
  ⟨7352537, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_736 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 736 ∧
    2 * digitCount 736 < digitCount p :=
  ⟨7362637, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_737 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 737 ∧
    2 * digitCount 737 < digitCount p :=
  ⟨737171737, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_738 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 738 ∧
    2 * digitCount 738 < digitCount p :=
  ⟨7381837, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_739 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 739 ∧
    2 * digitCount 739 < digitCount p :=
  ⟨7392937, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_740 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 740 ∧
    2 * digitCount 740 < digitCount p :=
  ⟨7401047, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_741 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 741 ∧
    2 * digitCount 741 < digitCount p :=
  ⟨7415147, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_742 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 742 ∧
    2 * digitCount 742 < digitCount p :=
  ⟨742101247, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_743 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 743 ∧
    2 * digitCount 743 < digitCount p :=
  ⟨7434347, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_744 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 744 ∧
    2 * digitCount 744 < digitCount p :=
  ⟨744020447, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_745 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 745 ∧
    2 * digitCount 745 < digitCount p :=
  ⟨7452547, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_746 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 746 ∧
    2 * digitCount 746 < digitCount p :=
  ⟨7461647, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_747 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 747 ∧
    2 * digitCount 747 < digitCount p :=
  ⟨7472747, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_748 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 748 ∧
    2 * digitCount 748 < digitCount p :=
  ⟨7485847, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_749 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 749 ∧
    2 * digitCount 749 < digitCount p :=
  ⟨7493947, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_750 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 750 ∧
    2 * digitCount 750 < digitCount p :=
  ⟨7507057, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_751 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 751 ∧
    2 * digitCount 751 < digitCount p :=
  ⟨7518157, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_752 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 752 ∧
    2 * digitCount 752 < digitCount p :=
  ⟨7521257, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_753 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 753 ∧
    2 * digitCount 753 < digitCount p :=
  ⟨753080357, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_754 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 754 ∧
    2 * digitCount 754 < digitCount p :=
  ⟨7540457, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_755 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 755 ∧
    2 * digitCount 755 < digitCount p :=
  ⟨755000557, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_756 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 756 ∧
    2 * digitCount 756 < digitCount p :=
  ⟨7562657, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_757 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 757 ∧
    2 * digitCount 757 < digitCount p :=
  ⟨7576757, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_758 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 758 ∧
    2 * digitCount 758 < digitCount p :=
  ⟨7586857, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_759 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 759 ∧
    2 * digitCount 759 < digitCount p :=
  ⟨7592957, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_760 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 760 ∧
    2 * digitCount 760 < digitCount p :=
  ⟨7600067, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_761 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 761 ∧
    2 * digitCount 761 < digitCount p :=
  ⟨7611167, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_762 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 762 ∧
    2 * digitCount 762 < digitCount p :=
  ⟨7622267, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_763 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 763 ∧
    2 * digitCount 763 < digitCount p :=
  ⟨7630367, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_764 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 764 ∧
    2 * digitCount 764 < digitCount p :=
  ⟨7644467, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_765 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 765 ∧
    2 * digitCount 765 < digitCount p :=
  ⟨7654567, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_766 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 766 ∧
    2 * digitCount 766 < digitCount p :=
  ⟨7662667, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_767 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 767 ∧
    2 * digitCount 767 < digitCount p :=
  ⟨7674767, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_768 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 768 ∧
    2 * digitCount 768 < digitCount p :=
  ⟨7681867, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_769 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 769 ∧
    2 * digitCount 769 < digitCount p :=
  ⟨7690967, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_770 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 770 ∧
    2 * digitCount 770 < digitCount p :=
  ⟨770141077, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_771 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 771 ∧
    2 * digitCount 771 < digitCount p :=
  ⟨7715177, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_772 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 772 ∧
    2 * digitCount 772 < digitCount p :=
  ⟨7722277, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_773 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 773 ∧
    2 * digitCount 773 < digitCount p :=
  ⟨7733377, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_774 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 774 ∧
    2 * digitCount 774 < digitCount p :=
  ⟨7742477, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_775 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 775 ∧
    2 * digitCount 775 < digitCount p :=
  ⟨7750577, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_776 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 776 ∧
    2 * digitCount 776 < digitCount p :=
  ⟨7764677, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_777 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 777 ∧
    2 * digitCount 777 < digitCount p :=
  ⟨7772777, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_778 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 778 ∧
    2 * digitCount 778 < digitCount p :=
  ⟨7782877, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_779 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 779 ∧
    2 * digitCount 779 < digitCount p :=
  ⟨7791977, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_780 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 780 ∧
    2 * digitCount 780 < digitCount p :=
  ⟨7807087, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_781 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 781 ∧
    2 * digitCount 781 < digitCount p :=
  ⟨7819187, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_782 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 782 ∧
    2 * digitCount 782 < digitCount p :=
  ⟨7820287, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_783 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 783 ∧
    2 * digitCount 783 < digitCount p :=
  ⟨7831387, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_784 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 784 ∧
    2 * digitCount 784 < digitCount p :=
  ⟨7843487, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_785 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 785 ∧
    2 * digitCount 785 < digitCount p :=
  ⟨7850587, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_786 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 786 ∧
    2 * digitCount 786 < digitCount p :=
  ⟨7865687, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_787 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 787 ∧
    2 * digitCount 787 < digitCount p :=
  ⟨7873787, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_788 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 788 ∧
    2 * digitCount 788 < digitCount p :=
  ⟨7884887, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_789 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 789 ∧
    2 * digitCount 789 < digitCount p :=
  ⟨7891987, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_790 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 790 ∧
    2 * digitCount 790 < digitCount p :=
  ⟨790000097, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_791 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 791 ∧
    2 * digitCount 791 < digitCount p :=
  ⟨7913197, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_792 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 792 ∧
    2 * digitCount 792 < digitCount p :=
  ⟨792020297, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_793 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 793 ∧
    2 * digitCount 793 < digitCount p :=
  ⟨7930397, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_794 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 794 ∧
    2 * digitCount 794 < digitCount p :=
  ⟨7941497, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_795 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 795 ∧
    2 * digitCount 795 < digitCount p :=
  ⟨7957597, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_796 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 796 ∧
    2 * digitCount 796 < digitCount p :=
  ⟨7960697, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_797 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 797 ∧
    2 * digitCount 797 < digitCount p :=
  ⟨7977797, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_798 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 798 ∧
    2 * digitCount 798 < digitCount p :=
  ⟨7984897, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_799 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 799 ∧
    2 * digitCount 799 < digitCount p :=
  ⟨7996997, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_900 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 900 ∧
    2 * digitCount 900 < digitCount p :=
  ⟨9002009, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_901 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 901 ∧
    2 * digitCount 901 < digitCount p :=
  ⟨9015109, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_902 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 902 ∧
    2 * digitCount 902 < digitCount p :=
  ⟨9024209, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_903 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 903 ∧
    2 * digitCount 903 < digitCount p :=
  ⟨9037309, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_904 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 904 ∧
    2 * digitCount 904 < digitCount p :=
  ⟨9042409, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_905 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 905 ∧
    2 * digitCount 905 < digitCount p :=
  ⟨905030509, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_906 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 906 ∧
    2 * digitCount 906 < digitCount p :=
  ⟨9067609, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_907 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 907 ∧
    2 * digitCount 907 < digitCount p :=
  ⟨9073709, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_908 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 908 ∧
    2 * digitCount 908 < digitCount p :=
  ⟨908000809, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_909 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 909 ∧
    2 * digitCount 909 < digitCount p :=
  ⟨9091909, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_910 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 910 ∧
    2 * digitCount 910 < digitCount p :=
  ⟨9103019, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_911 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 911 ∧
    2 * digitCount 911 < digitCount p :=
  ⟨9110119, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_912 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 912 ∧
    2 * digitCount 912 < digitCount p :=
  ⟨9127219, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_913 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 913 ∧
    2 * digitCount 913 < digitCount p :=
  ⟨9136319, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_914 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 914 ∧
    2 * digitCount 914 < digitCount p :=
  ⟨9149419, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_915 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 915 ∧
    2 * digitCount 915 < digitCount p :=
  ⟨915010519, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_916 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 916 ∧
    2 * digitCount 916 < digitCount p :=
  ⟨9169619, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_917 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 917 ∧
    2 * digitCount 917 < digitCount p :=
  ⟨9173719, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_918 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 918 ∧
    2 * digitCount 918 < digitCount p :=
  ⟨9185819, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_919 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 919 ∧
    2 * digitCount 919 < digitCount p :=
  ⟨9196919, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_920 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 920 ∧
    2 * digitCount 920 < digitCount p :=
  ⟨9200029, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_921 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 921 ∧
    2 * digitCount 921 < digitCount p :=
  ⟨9212129, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_922 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 922 ∧
    2 * digitCount 922 < digitCount p :=
  ⟨9222229, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_923 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 923 ∧
    2 * digitCount 923 < digitCount p :=
  ⟨9230329, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_924 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 924 ∧
    2 * digitCount 924 < digitCount p :=
  ⟨924020429, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_925 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 925 ∧
    2 * digitCount 925 < digitCount p :=
  ⟨9255529, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_926 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 926 ∧
    2 * digitCount 926 < digitCount p :=
  ⟨9269629, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_927 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 927 ∧
    2 * digitCount 927 < digitCount p :=
  ⟨9271729, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_928 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 928 ∧
    2 * digitCount 928 < digitCount p :=
  ⟨9280829, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_929 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 929 ∧
    2 * digitCount 929 < digitCount p :=
  ⟨929151929, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_930 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 930 ∧
    2 * digitCount 930 < digitCount p :=
  ⟨930383039, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_931 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 931 ∧
    2 * digitCount 931 < digitCount p :=
  ⟨9318139, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_932 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 932 ∧
    2 * digitCount 932 < digitCount p :=
  ⟨9320239, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_933 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 933 ∧
    2 * digitCount 933 < digitCount p :=
  ⟨9332339, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_934 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 934 ∧
    2 * digitCount 934 < digitCount p :=
  ⟨934090439, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_935 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 935 ∧
    2 * digitCount 935 < digitCount p :=
  ⟨9351539, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_936 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 936 ∧
    2 * digitCount 936 < digitCount p :=
  ⟨936020639, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_937 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 937 ∧
    2 * digitCount 937 < digitCount p :=
  ⟨9375739, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_938 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 938 ∧
    2 * digitCount 938 < digitCount p :=
  ⟨9384839, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_939 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 939 ∧
    2 * digitCount 939 < digitCount p :=
  ⟨9397939, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_940 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 940 ∧
    2 * digitCount 940 < digitCount p :=
  ⟨9400049, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_941 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 941 ∧
    2 * digitCount 941 < digitCount p :=
  ⟨9414149, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_942 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 942 ∧
    2 * digitCount 942 < digitCount p :=
  ⟨942131249, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_943 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 943 ∧
    2 * digitCount 943 < digitCount p :=
  ⟨9433349, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_944 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 944 ∧
    2 * digitCount 944 < digitCount p :=
  ⟨9440449, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_945 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 945 ∧
    2 * digitCount 945 < digitCount p :=
  ⟨9451549, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_946 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 946 ∧
    2 * digitCount 946 < digitCount p :=
  ⟨946050649, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_947 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 947 ∧
    2 * digitCount 947 < digitCount p :=
  ⟨9470749, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_948 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 948 ∧
    2 * digitCount 948 < digitCount p :=
  ⟨948535849, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_949 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 949 ∧
    2 * digitCount 949 < digitCount p :=
  ⟨9492949, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_950 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 950 ∧
    2 * digitCount 950 < digitCount p :=
  ⟨9504059, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_951 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 951 ∧
    2 * digitCount 951 < digitCount p :=
  ⟨9514159, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_952 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 952 ∧
    2 * digitCount 952 < digitCount p :=
  ⟨9526259, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_953 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 953 ∧
    2 * digitCount 953 < digitCount p :=
  ⟨953030359, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_954 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 954 ∧
    2 * digitCount 954 < digitCount p :=
  ⟨9547459, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_955 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 955 ∧
    2 * digitCount 955 < digitCount p :=
  ⟨9556559, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_956 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 956 ∧
    2 * digitCount 956 < digitCount p :=
  ⟨9561659, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_957 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 957 ∧
    2 * digitCount 957 < digitCount p :=
  ⟨9577759, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_958 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 958 ∧
    2 * digitCount 958 < digitCount p :=
  ⟨9583859, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_959 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 959 ∧
    2 * digitCount 959 < digitCount p :=
  ⟨959141959, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_960 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 960 ∧
    2 * digitCount 960 < digitCount p :=
  ⟨9601069, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_961 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 961 ∧
    2 * digitCount 961 < digitCount p :=
  ⟨9610169, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_962 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 962 ∧
    2 * digitCount 962 < digitCount p :=
  ⟨9620269, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_963 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 963 ∧
    2 * digitCount 963 < digitCount p :=
  ⟨9632369, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_964 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 964 ∧
    2 * digitCount 964 < digitCount p :=
  ⟨9645469, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_965 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 965 ∧
    2 * digitCount 965 < digitCount p :=
  ⟨9650569, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_966 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 966 ∧
    2 * digitCount 966 < digitCount p :=
  ⟨966020669, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_967 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 967 ∧
    2 * digitCount 967 < digitCount p :=
  ⟨9670769, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_968 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 968 ∧
    2 * digitCount 968 < digitCount p :=
  ⟨9686869, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_969 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 969 ∧
    2 * digitCount 969 < digitCount p :=
  ⟨969010969, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_970 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 970 ∧
    2 * digitCount 970 < digitCount p :=
  ⟨9700079, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_971 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 971 ∧
    2 * digitCount 971 < digitCount p :=
  ⟨9711179, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_972 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 972 ∧
    2 * digitCount 972 < digitCount p :=
  ⟨9724279, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_973 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 973 ∧
    2 * digitCount 973 < digitCount p :=
  ⟨9732379, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_974 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 974 ∧
    2 * digitCount 974 < digitCount p :=
  ⟨9743479, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_975 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 975 ∧
    2 * digitCount 975 < digitCount p :=
  ⟨9752579, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_976 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 976 ∧
    2 * digitCount 976 < digitCount p :=
  ⟨9762679, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_977 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 977 ∧
    2 * digitCount 977 < digitCount p :=
  ⟨9770779, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_978 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 978 ∧
    2 * digitCount 978 < digitCount p :=
  ⟨9781879, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_979 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 979 ∧
    2 * digitCount 979 < digitCount p :=
  ⟨9795979, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_980 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 980 ∧
    2 * digitCount 980 < digitCount p :=
  ⟨9801089, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_981 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 981 ∧
    2 * digitCount 981 < digitCount p :=
  ⟨9817189, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_982 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 982 ∧
    2 * digitCount 982 < digitCount p :=
  ⟨9820289, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_983 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 983 ∧
    2 * digitCount 983 < digitCount p :=
  ⟨9836389, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_984 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 984 ∧
    2 * digitCount 984 < digitCount p :=
  ⟨9845489, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_985 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 985 ∧
    2 * digitCount 985 < digitCount p :=
  ⟨9852589, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_986 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 986 ∧
    2 * digitCount 986 < digitCount p :=
  ⟨986000689, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_987 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 987 ∧
    2 * digitCount 987 < digitCount p :=
  ⟨9871789, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_988 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 988 ∧
    2 * digitCount 988 < digitCount p :=
  ⟨9888889, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_989 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 989 ∧
    2 * digitCount 989 < digitCount p :=
  ⟨9896989, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_990 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 990 ∧
    2 * digitCount 990 < digitCount p :=
  ⟨9902099, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_991 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 991 ∧
    2 * digitCount 991 < digitCount p :=
  ⟨9916199, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_992 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 992 ∧
    2 * digitCount 992 < digitCount p :=
  ⟨9921299, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_993 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 993 ∧
    2 * digitCount 993 < digitCount p :=
  ⟨9931399, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_994 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 994 ∧
    2 * digitCount 994 < digitCount p :=
  ⟨994020499, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_995 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 995 ∧
    2 * digitCount 995 < digitCount p :=
  ⟨9957599, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_996 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 996 ∧
    2 * digitCount 996 < digitCount p :=
  ⟨9965699, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_997 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 997 ∧
    2 * digitCount 997 < digitCount p :=
  ⟨9978799, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

lemma w_998 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 998 ∧
    2 * digitCount 998 < digitCount p :=
  ⟨9980899, by norm_num, by unfold IsPalindrome; decide, ⟨4, by norm_num⟩,
    by unfold digitCount; decide⟩

set_option maxRecDepth 100000 in
lemma w_999 : ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p 999 ∧
    2 * digitCount 999 < digitCount p :=
  ⟨999070999, by norm_num, by unfold IsPalindrome; decide, ⟨6, by norm_num⟩,
    by unfold digitCount; decide⟩

end OMA.A082770H1

open OMA.A082770H1 in
theorem OMA.solution : OMA.R_oeis_a082770_R1.H1 := by
  intro d hd k hk r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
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
