import OMAReductions.R_oeis_a014092_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a014092

theorem OMA.solution : OMA.R_oeis_a014092_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 hs
  interval_cases n
  · decide
  · exact absurd (by norm_num) (hs 13 739 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 751 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 751 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 751 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 757 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 757 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 761 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 761 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 761 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 757 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 769 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 769 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 773 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 773 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 773 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 769 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 773 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 773 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 769 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 787 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 787 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 787 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 23 773 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 787 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 797 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 797 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 797 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 787 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 797 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 797 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 809 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 811 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 811 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 811 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 809 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 811 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 821 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 823 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 823 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 827 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 829 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 829 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 829 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 827 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 829 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 839 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 839 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 839 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 829 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 839 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 839 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 31 823 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 853 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 853 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 857 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 859 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 859 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 863 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 863 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 863 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 859 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 863 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 863 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 859 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 877 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 877 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 881 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 883 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 883 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 887 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 887 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 887 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 883 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 887 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 887 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 883 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 887 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 887 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 31 877 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 907 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 907 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 911 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 911 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 911 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 907 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 919 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 919 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 919 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 911 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 919 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 929 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 929 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 929 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 919 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 937 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 937 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 941 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 941 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 941 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 947 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 947 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 947 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 953 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 953 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 953 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 43 919 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 953 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 953 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 31 937 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 967 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 967 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 971 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 971 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 971 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 977 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 977 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 977 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 983 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 983 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 983 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 73 919 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 991 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 991 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 991 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 997 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 997 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 997 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 23 983 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 997 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 997 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1009 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1009 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1013 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1013 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1013 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1019 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1021 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1021 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1021 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1019 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1021 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1031 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1033 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1033 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1033 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1039 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1039 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1039 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1031 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1039 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1049 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1051 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1051 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1051 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1049 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1051 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1061 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1063 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1063 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1063 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1069 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1069 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1069 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1061 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1069 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1069 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 23 1061 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1069 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1069 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1087 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1087 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1091 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1093 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1093 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1097 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1097 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1097 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1103 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1103 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1103 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1109 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1109 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1109 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 31 1087 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1117 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1117 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1117 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1123 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1123 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1123 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 29 1109 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 41 1103 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 41 1109 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 23 1129 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1151 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1153 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1153 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1153 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1151 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1153 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1163 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1163 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1163 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1153 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1171 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1171 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1171 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1163 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1171 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1181 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1181 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1181 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1187 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1187 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1187 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1193 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1193 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1193 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 31 1171 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1201 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1201 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1201 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1193 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1201 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1201 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1213 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1213 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1217 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1217 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1217 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1223 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1223 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1223 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1229 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1231 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1231 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1231 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1237 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1237 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1237 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1229 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1237 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1237 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1249 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1249 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1249 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 29 1229 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1249 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1259 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1259 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1259 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1249 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1259 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1259 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 37 1237 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1259 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1259 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1277 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1279 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1279 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1283 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1283 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1283 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1289 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1291 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1291 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1291 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1297 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1297 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1301 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1303 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1303 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1307 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1307 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1307 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1303 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1307 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1307 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1319 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1321 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1321 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1321 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1319 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 23 1319 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 29 1319 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 23 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 31 1321 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 47 1307 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 29 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 31 1327 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 41 1319 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 41 1321 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1361 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1361 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1361 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1367 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1367 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1367 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1373 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1373 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1373 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 61 1321 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1373 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 23 1373 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1399 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1399 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1399 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 41 1367 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1399 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1409 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1409 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1409 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1399 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1409 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1409 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 43 1381 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1423 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1423 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1427 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1429 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1429 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1433 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1433 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1433 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1439 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1439 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1439 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 19 1429 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1447 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1447 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1451 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1453 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1453 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1453 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1459 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1459 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1459 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 17 1451 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1459 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 13 1459 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1471 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1471 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1471 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 29 1451 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 11 1471 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1481 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1483 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1483 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1487 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1489 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1489 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 3 1493 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 5 1493 (by norm_num) (by norm_num))
  · decide
  · exact absurd (by norm_num) (hs 7 1493 (by norm_num) (by norm_num))
