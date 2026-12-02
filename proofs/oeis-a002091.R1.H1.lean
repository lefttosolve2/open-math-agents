import OMAReductions.R_oeis_a002091_R1
import Mathlib

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a002091_R1.H1 := by
  intro k hodd hgt hhi
  obtain ⟨m, hm⟩ := hodd
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 200 := by omega
  by_cases h_3_200 : m ≤ 101
  ·
    by_cases h_3_101 : m ≤ 52
    ·
      by_cases h_3_52 : m ≤ 27
      ·
        by_cases h_3_27 : m ≤ 15
        ·
          by_cases h_3_15 : m ≤ 9
          ·
            by_cases h_3_9 : m ≤ 6
            ·
              by_cases h_3_6 : m ≤ 4
              ·
                by_cases h_3_4 : m ≤ 3
                ·
                  have h_eq : m = 3 := by omega
                  subst h_eq
                  exact ⟨2, 3, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 4 := by omega
                  subst h_eq
                  exact ⟨2, 5, by norm_num, by norm_num, by omega⟩
              ·
                by_cases h_5_6 : m ≤ 5
                ·
                  have h_eq : m = 5 := by omega
                  subst h_eq
                  exact ⟨2, 7, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 6 := by omega
                  subst h_eq
                  exact ⟨3, 7, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_7_9 : m ≤ 8
              ·
                by_cases h_7_8 : m ≤ 7
                ·
                  have h_eq : m = 7 := by omega
                  subst h_eq
                  exact ⟨2, 11, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 8 := by omega
                  subst h_eq
                  exact ⟨2, 13, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 9 := by omega
                subst h_eq
                exact ⟨3, 13, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_10_15 : m ≤ 12
            ·
              by_cases h_10_12 : m ≤ 11
              ·
                by_cases h_10_11 : m ≤ 10
                ·
                  have h_eq : m = 10 := by omega
                  subst h_eq
                  exact ⟨2, 17, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 11 := by omega
                  subst h_eq
                  exact ⟨2, 19, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 12 := by omega
                subst h_eq
                exact ⟨3, 19, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_13_15 : m ≤ 14
              ·
                by_cases h_13_14 : m ≤ 13
                ·
                  have h_eq : m = 13 := by omega
                  subst h_eq
                  exact ⟨2, 23, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 14 := by omega
                  subst h_eq
                  exact ⟨3, 23, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 15 := by omega
                subst h_eq
                exact ⟨7, 17, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_16_27 : m ≤ 21
          ·
            by_cases h_16_21 : m ≤ 18
            ·
              by_cases h_16_18 : m ≤ 17
              ·
                by_cases h_16_17 : m ≤ 16
                ·
                  have h_eq : m = 16 := by omega
                  subst h_eq
                  exact ⟨2, 29, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 17 := by omega
                  subst h_eq
                  exact ⟨2, 31, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 18 := by omega
                subst h_eq
                exact ⟨3, 31, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_19_21 : m ≤ 20
              ·
                by_cases h_19_20 : m ≤ 19
                ·
                  have h_eq : m = 19 := by omega
                  subst h_eq
                  exact ⟨5, 29, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 20 := by omega
                  subst h_eq
                  exact ⟨2, 37, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 21 := by omega
                subst h_eq
                exact ⟨3, 37, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_22_27 : m ≤ 24
            ·
              by_cases h_22_24 : m ≤ 23
              ·
                by_cases h_22_23 : m ≤ 22
                ·
                  have h_eq : m = 22 := by omega
                  subst h_eq
                  exact ⟨2, 41, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 23 := by omega
                  subst h_eq
                  exact ⟨2, 43, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 24 := by omega
                subst h_eq
                exact ⟨3, 43, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_25_27 : m ≤ 26
              ·
                by_cases h_25_26 : m ≤ 25
                ·
                  have h_eq : m = 25 := by omega
                  subst h_eq
                  exact ⟨2, 47, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 26 := by omega
                  subst h_eq
                  exact ⟨3, 47, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 27 := by omega
                subst h_eq
                exact ⟨7, 41, by norm_num, by norm_num, by omega⟩
      ·
        by_cases h_28_52 : m ≤ 40
        ·
          by_cases h_28_40 : m ≤ 34
          ·
            by_cases h_28_34 : m ≤ 31
            ·
              by_cases h_28_31 : m ≤ 29
              ·
                by_cases h_28_29 : m ≤ 28
                ·
                  have h_eq : m = 28 := by omega
                  subst h_eq
                  exact ⟨2, 53, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 29 := by omega
                  subst h_eq
                  exact ⟨3, 53, by norm_num, by norm_num, by omega⟩
              ·
                by_cases h_30_31 : m ≤ 30
                ·
                  have h_eq : m = 30 := by omega
                  subst h_eq
                  exact ⟨7, 47, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 31 := by omega
                  subst h_eq
                  exact ⟨2, 59, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_32_34 : m ≤ 33
              ·
                by_cases h_32_33 : m ≤ 32
                ·
                  have h_eq : m = 32 := by omega
                  subst h_eq
                  exact ⟨2, 61, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 33 := by omega
                  subst h_eq
                  exact ⟨3, 61, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 34 := by omega
                subst h_eq
                exact ⟨5, 59, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_35_40 : m ≤ 37
            ·
              by_cases h_35_37 : m ≤ 36
              ·
                by_cases h_35_36 : m ≤ 35
                ·
                  have h_eq : m = 35 := by omega
                  subst h_eq
                  exact ⟨2, 67, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 36 := by omega
                  subst h_eq
                  exact ⟨3, 67, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 37 := by omega
                subst h_eq
                exact ⟨2, 71, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_38_40 : m ≤ 39
              ·
                by_cases h_38_39 : m ≤ 38
                ·
                  have h_eq : m = 38 := by omega
                  subst h_eq
                  exact ⟨2, 73, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 39 := by omega
                  subst h_eq
                  exact ⟨3, 73, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 40 := by omega
                subst h_eq
                exact ⟨5, 71, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_41_52 : m ≤ 46
          ·
            by_cases h_41_46 : m ≤ 43
            ·
              by_cases h_41_43 : m ≤ 42
              ·
                by_cases h_41_42 : m ≤ 41
                ·
                  have h_eq : m = 41 := by omega
                  subst h_eq
                  exact ⟨2, 79, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 42 := by omega
                  subst h_eq
                  exact ⟨3, 79, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 43 := by omega
                subst h_eq
                exact ⟨2, 83, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_44_46 : m ≤ 45
              ·
                by_cases h_44_45 : m ≤ 44
                ·
                  have h_eq : m = 44 := by omega
                  subst h_eq
                  exact ⟨3, 83, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 45 := by omega
                  subst h_eq
                  exact ⟨19, 53, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 46 := by omega
                subst h_eq
                exact ⟨2, 89, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_47_52 : m ≤ 49
            ·
              by_cases h_47_49 : m ≤ 48
              ·
                by_cases h_47_48 : m ≤ 47
                ·
                  have h_eq : m = 47 := by omega
                  subst h_eq
                  exact ⟨3, 89, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 48 := by omega
                  subst h_eq
                  exact ⟨7, 83, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 49 := by omega
                subst h_eq
                exact ⟨5, 89, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_50_52 : m ≤ 51
              ·
                by_cases h_50_51 : m ≤ 50
                ·
                  have h_eq : m = 50 := by omega
                  subst h_eq
                  exact ⟨2, 97, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 51 := by omega
                  subst h_eq
                  exact ⟨3, 97, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 52 := by omega
                subst h_eq
                exact ⟨2, 101, by norm_num, by norm_num, by omega⟩
    ·
      by_cases h_53_101 : m ≤ 77
      ·
        by_cases h_53_77 : m ≤ 65
        ·
          by_cases h_53_65 : m ≤ 59
          ·
            by_cases h_53_59 : m ≤ 56
            ·
              by_cases h_53_56 : m ≤ 54
              ·
                by_cases h_53_54 : m ≤ 53
                ·
                  have h_eq : m = 53 := by omega
                  subst h_eq
                  exact ⟨2, 103, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 54 := by omega
                  subst h_eq
                  exact ⟨3, 103, by norm_num, by norm_num, by omega⟩
              ·
                by_cases h_55_56 : m ≤ 55
                ·
                  have h_eq : m = 55 := by omega
                  subst h_eq
                  exact ⟨2, 107, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 56 := by omega
                  subst h_eq
                  exact ⟨2, 109, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_57_59 : m ≤ 58
              ·
                by_cases h_57_58 : m ≤ 57
                ·
                  have h_eq : m = 57 := by omega
                  subst h_eq
                  exact ⟨3, 109, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 58 := by omega
                  subst h_eq
                  exact ⟨2, 113, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 59 := by omega
                subst h_eq
                exact ⟨3, 113, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_60_65 : m ≤ 62
            ·
              by_cases h_60_62 : m ≤ 61
              ·
                by_cases h_60_61 : m ≤ 60
                ·
                  have h_eq : m = 60 := by omega
                  subst h_eq
                  exact ⟨7, 107, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 61 := by omega
                  subst h_eq
                  exact ⟨5, 113, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 62 := by omega
                subst h_eq
                exact ⟨11, 103, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_63_65 : m ≤ 64
              ·
                by_cases h_63_64 : m ≤ 63
                ·
                  have h_eq : m = 63 := by omega
                  subst h_eq
                  exact ⟨7, 113, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 64 := by omega
                  subst h_eq
                  exact ⟨11, 107, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 65 := by omega
                subst h_eq
                exact ⟨2, 127, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_66_77 : m ≤ 71
          ·
            by_cases h_66_71 : m ≤ 68
            ·
              by_cases h_66_68 : m ≤ 67
              ·
                by_cases h_66_67 : m ≤ 66
                ·
                  have h_eq : m = 66 := by omega
                  subst h_eq
                  exact ⟨3, 127, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 67 := by omega
                  subst h_eq
                  exact ⟨2, 131, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 68 := by omega
                subst h_eq
                exact ⟨3, 131, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_69_71 : m ≤ 70
              ·
                by_cases h_69_70 : m ≤ 69
                ·
                  have h_eq : m = 69 := by omega
                  subst h_eq
                  exact ⟨13, 113, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 70 := by omega
                  subst h_eq
                  exact ⟨2, 137, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 71 := by omega
                subst h_eq
                exact ⟨2, 139, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_72_77 : m ≤ 74
            ·
              by_cases h_72_74 : m ≤ 73
              ·
                by_cases h_72_73 : m ≤ 72
                ·
                  have h_eq : m = 72 := by omega
                  subst h_eq
                  exact ⟨3, 139, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 73 := by omega
                  subst h_eq
                  exact ⟨5, 137, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 74 := by omega
                subst h_eq
                exact ⟨5, 139, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_75_77 : m ≤ 76
              ·
                by_cases h_75_76 : m ≤ 75
                ·
                  have h_eq : m = 75 := by omega
                  subst h_eq
                  exact ⟨7, 137, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 76 := by omega
                  subst h_eq
                  exact ⟨2, 149, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 77 := by omega
                subst h_eq
                exact ⟨2, 151, by norm_num, by norm_num, by omega⟩
      ·
        by_cases h_78_101 : m ≤ 89
        ·
          by_cases h_78_89 : m ≤ 83
          ·
            by_cases h_78_83 : m ≤ 80
            ·
              by_cases h_78_80 : m ≤ 79
              ·
                by_cases h_78_79 : m ≤ 78
                ·
                  have h_eq : m = 78 := by omega
                  subst h_eq
                  exact ⟨3, 151, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 79 := by omega
                  subst h_eq
                  exact ⟨5, 149, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 80 := by omega
                subst h_eq
                exact ⟨2, 157, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_81_83 : m ≤ 82
              ·
                by_cases h_81_82 : m ≤ 81
                ·
                  have h_eq : m = 81 := by omega
                  subst h_eq
                  exact ⟨3, 157, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 82 := by omega
                  subst h_eq
                  exact ⟨7, 151, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 83 := by omega
                subst h_eq
                exact ⟨2, 163, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_84_89 : m ≤ 86
            ·
              by_cases h_84_86 : m ≤ 85
              ·
                by_cases h_84_85 : m ≤ 84
                ·
                  have h_eq : m = 84 := by omega
                  subst h_eq
                  exact ⟨3, 163, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 85 := by omega
                  subst h_eq
                  exact ⟨2, 167, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 86 := by omega
                subst h_eq
                exact ⟨3, 167, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_87_89 : m ≤ 88
              ·
                by_cases h_87_88 : m ≤ 87
                ·
                  have h_eq : m = 87 := by omega
                  subst h_eq
                  exact ⟨13, 149, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 88 := by omega
                  subst h_eq
                  exact ⟨2, 173, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 89 := by omega
                subst h_eq
                exact ⟨3, 173, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_90_101 : m ≤ 95
          ·
            by_cases h_90_95 : m ≤ 92
            ·
              by_cases h_90_92 : m ≤ 91
              ·
                by_cases h_90_91 : m ≤ 90
                ·
                  have h_eq : m = 90 := by omega
                  subst h_eq
                  exact ⟨7, 167, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 91 := by omega
                  subst h_eq
                  exact ⟨2, 179, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 92 := by omega
                subst h_eq
                exact ⟨2, 181, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_93_95 : m ≤ 94
              ·
                by_cases h_93_94 : m ≤ 93
                ·
                  have h_eq : m = 93 := by omega
                  subst h_eq
                  exact ⟨3, 181, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 94 := by omega
                  subst h_eq
                  exact ⟨5, 179, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 95 := by omega
                subst h_eq
                exact ⟨5, 181, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_96_101 : m ≤ 98
            ·
              by_cases h_96_98 : m ≤ 97
              ·
                by_cases h_96_97 : m ≤ 96
                ·
                  have h_eq : m = 96 := by omega
                  subst h_eq
                  exact ⟨7, 179, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 97 := by omega
                  subst h_eq
                  exact ⟨2, 191, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 98 := by omega
                subst h_eq
                exact ⟨2, 193, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_99_101 : m ≤ 100
              ·
                by_cases h_99_100 : m ≤ 99
                ·
                  have h_eq : m = 99 := by omega
                  subst h_eq
                  exact ⟨3, 193, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 100 := by omega
                  subst h_eq
                  exact ⟨2, 197, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 101 := by omega
                subst h_eq
                exact ⟨2, 199, by norm_num, by norm_num, by omega⟩
  ·
    by_cases h_102_200 : m ≤ 151
    ·
      by_cases h_102_151 : m ≤ 126
      ·
        by_cases h_102_126 : m ≤ 114
        ·
          by_cases h_102_114 : m ≤ 108
          ·
            by_cases h_102_108 : m ≤ 105
            ·
              by_cases h_102_105 : m ≤ 103
              ·
                by_cases h_102_103 : m ≤ 102
                ·
                  have h_eq : m = 102 := by omega
                  subst h_eq
                  exact ⟨3, 199, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 103 := by omega
                  subst h_eq
                  exact ⟨5, 197, by norm_num, by norm_num, by omega⟩
              ·
                by_cases h_104_105 : m ≤ 104
                ·
                  have h_eq : m = 104 := by omega
                  subst h_eq
                  exact ⟨5, 199, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 105 := by omega
                  subst h_eq
                  exact ⟨7, 197, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_106_108 : m ≤ 107
              ·
                by_cases h_106_107 : m ≤ 106
                ·
                  have h_eq : m = 106 := by omega
                  subst h_eq
                  exact ⟨7, 199, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 107 := by omega
                  subst h_eq
                  exact ⟨2, 211, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 108 := by omega
                subst h_eq
                exact ⟨3, 211, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_109_114 : m ≤ 111
            ·
              by_cases h_109_111 : m ≤ 110
              ·
                by_cases h_109_110 : m ≤ 109
                ·
                  have h_eq : m = 109 := by omega
                  subst h_eq
                  exact ⟨11, 197, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 110 := by omega
                  subst h_eq
                  exact ⟨5, 211, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 111 := by omega
                subst h_eq
                exact ⟨13, 197, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_112_114 : m ≤ 113
              ·
                by_cases h_112_113 : m ≤ 112
                ·
                  have h_eq : m = 112 := by omega
                  subst h_eq
                  exact ⟨7, 211, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 113 := by omega
                  subst h_eq
                  exact ⟨2, 223, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 114 := by omega
                subst h_eq
                exact ⟨3, 223, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_115_126 : m ≤ 120
          ·
            by_cases h_115_120 : m ≤ 117
            ·
              by_cases h_115_117 : m ≤ 116
              ·
                by_cases h_115_116 : m ≤ 115
                ·
                  have h_eq : m = 115 := by omega
                  subst h_eq
                  exact ⟨2, 227, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 116 := by omega
                  subst h_eq
                  exact ⟨2, 229, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 117 := by omega
                subst h_eq
                exact ⟨3, 229, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_118_120 : m ≤ 119
              ·
                by_cases h_118_119 : m ≤ 118
                ·
                  have h_eq : m = 118 := by omega
                  subst h_eq
                  exact ⟨2, 233, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 119 := by omega
                  subst h_eq
                  exact ⟨3, 233, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 120 := by omega
                subst h_eq
                exact ⟨7, 227, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_121_126 : m ≤ 123
            ·
              by_cases h_121_123 : m ≤ 122
              ·
                by_cases h_121_122 : m ≤ 121
                ·
                  have h_eq : m = 121 := by omega
                  subst h_eq
                  exact ⟨2, 239, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 122 := by omega
                  subst h_eq
                  exact ⟨2, 241, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 123 := by omega
                subst h_eq
                exact ⟨3, 241, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_124_126 : m ≤ 125
              ·
                by_cases h_124_125 : m ≤ 124
                ·
                  have h_eq : m = 124 := by omega
                  subst h_eq
                  exact ⟨5, 239, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 125 := by omega
                  subst h_eq
                  exact ⟨5, 241, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 126 := by omega
                subst h_eq
                exact ⟨7, 239, by norm_num, by norm_num, by omega⟩
      ·
        by_cases h_127_151 : m ≤ 139
        ·
          by_cases h_127_139 : m ≤ 133
          ·
            by_cases h_127_133 : m ≤ 130
            ·
              by_cases h_127_130 : m ≤ 128
              ·
                by_cases h_127_128 : m ≤ 127
                ·
                  have h_eq : m = 127 := by omega
                  subst h_eq
                  exact ⟨2, 251, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 128 := by omega
                  subst h_eq
                  exact ⟨3, 251, by norm_num, by norm_num, by omega⟩
              ·
                by_cases h_129_130 : m ≤ 129
                ·
                  have h_eq : m = 129 := by omega
                  subst h_eq
                  exact ⟨13, 233, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 130 := by omega
                  subst h_eq
                  exact ⟨2, 257, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_131_133 : m ≤ 132
              ·
                by_cases h_131_132 : m ≤ 131
                ·
                  have h_eq : m = 131 := by omega
                  subst h_eq
                  exact ⟨3, 257, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 132 := by omega
                  subst h_eq
                  exact ⟨7, 251, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 133 := by omega
                subst h_eq
                exact ⟨2, 263, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_134_139 : m ≤ 136
            ·
              by_cases h_134_136 : m ≤ 135
              ·
                by_cases h_134_135 : m ≤ 134
                ·
                  have h_eq : m = 134 := by omega
                  subst h_eq
                  exact ⟨3, 263, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 135 := by omega
                  subst h_eq
                  exact ⟨7, 257, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 136 := by omega
                subst h_eq
                exact ⟨2, 269, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_137_139 : m ≤ 138
              ·
                by_cases h_137_138 : m ≤ 137
                ·
                  have h_eq : m = 137 := by omega
                  subst h_eq
                  exact ⟨2, 271, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 138 := by omega
                  subst h_eq
                  exact ⟨3, 271, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 139 := by omega
                subst h_eq
                exact ⟨5, 269, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_140_151 : m ≤ 145
          ·
            by_cases h_140_145 : m ≤ 142
            ·
              by_cases h_140_142 : m ≤ 141
              ·
                by_cases h_140_141 : m ≤ 140
                ·
                  have h_eq : m = 140 := by omega
                  subst h_eq
                  exact ⟨2, 277, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 141 := by omega
                  subst h_eq
                  exact ⟨3, 277, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 142 := by omega
                subst h_eq
                exact ⟨2, 281, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_143_145 : m ≤ 144
              ·
                by_cases h_143_144 : m ≤ 143
                ·
                  have h_eq : m = 143 := by omega
                  subst h_eq
                  exact ⟨2, 283, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 144 := by omega
                  subst h_eq
                  exact ⟨3, 283, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 145 := by omega
                subst h_eq
                exact ⟨5, 281, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_146_151 : m ≤ 148
            ·
              by_cases h_146_148 : m ≤ 147
              ·
                by_cases h_146_147 : m ≤ 146
                ·
                  have h_eq : m = 146 := by omega
                  subst h_eq
                  exact ⟨5, 283, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 147 := by omega
                  subst h_eq
                  exact ⟨7, 281, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 148 := by omega
                subst h_eq
                exact ⟨2, 293, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_149_151 : m ≤ 150
              ·
                by_cases h_149_150 : m ≤ 149
                ·
                  have h_eq : m = 149 := by omega
                  subst h_eq
                  exact ⟨3, 293, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 150 := by omega
                  subst h_eq
                  exact ⟨19, 263, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 151 := by omega
                subst h_eq
                exact ⟨5, 293, by norm_num, by norm_num, by omega⟩
    ·
      by_cases h_152_200 : m ≤ 176
      ·
        by_cases h_152_176 : m ≤ 164
        ·
          by_cases h_152_164 : m ≤ 158
          ·
            by_cases h_152_158 : m ≤ 155
            ·
              by_cases h_152_155 : m ≤ 153
              ·
                by_cases h_152_153 : m ≤ 152
                ·
                  have h_eq : m = 152 := by omega
                  subst h_eq
                  exact ⟨11, 283, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 153 := by omega
                  subst h_eq
                  exact ⟨7, 293, by norm_num, by norm_num, by omega⟩
              ·
                by_cases h_154_155 : m ≤ 154
                ·
                  have h_eq : m = 154 := by omega
                  subst h_eq
                  exact ⟨13, 283, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 155 := by omega
                  subst h_eq
                  exact ⟨2, 307, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_156_158 : m ≤ 157
              ·
                by_cases h_156_157 : m ≤ 156
                ·
                  have h_eq : m = 156 := by omega
                  subst h_eq
                  exact ⟨3, 307, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 157 := by omega
                  subst h_eq
                  exact ⟨2, 311, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 158 := by omega
                subst h_eq
                exact ⟨2, 313, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_159_164 : m ≤ 161
            ·
              by_cases h_159_161 : m ≤ 160
              ·
                by_cases h_159_160 : m ≤ 159
                ·
                  have h_eq : m = 159 := by omega
                  subst h_eq
                  exact ⟨3, 313, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 160 := by omega
                  subst h_eq
                  exact ⟨2, 317, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 161 := by omega
                subst h_eq
                exact ⟨3, 317, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_162_164 : m ≤ 163
              ·
                by_cases h_162_163 : m ≤ 162
                ·
                  have h_eq : m = 162 := by omega
                  subst h_eq
                  exact ⟨7, 311, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 163 := by omega
                  subst h_eq
                  exact ⟨5, 317, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 164 := by omega
                subst h_eq
                exact ⟨11, 307, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_165_176 : m ≤ 170
          ·
            by_cases h_165_170 : m ≤ 167
            ·
              by_cases h_165_167 : m ≤ 166
              ·
                by_cases h_165_166 : m ≤ 165
                ·
                  have h_eq : m = 165 := by omega
                  subst h_eq
                  exact ⟨7, 317, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 166 := by omega
                  subst h_eq
                  exact ⟨11, 311, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 167 := by omega
                subst h_eq
                exact ⟨2, 331, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_168_170 : m ≤ 169
              ·
                by_cases h_168_169 : m ≤ 168
                ·
                  have h_eq : m = 168 := by omega
                  subst h_eq
                  exact ⟨3, 331, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 169 := by omega
                  subst h_eq
                  exact ⟨11, 317, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 170 := by omega
                subst h_eq
                exact ⟨2, 337, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_171_176 : m ≤ 173
            ·
              by_cases h_171_173 : m ≤ 172
              ·
                by_cases h_171_172 : m ≤ 171
                ·
                  have h_eq : m = 171 := by omega
                  subst h_eq
                  exact ⟨3, 337, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 172 := by omega
                  subst h_eq
                  exact ⟨7, 331, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 173 := by omega
                subst h_eq
                exact ⟨5, 337, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_174_176 : m ≤ 175
              ·
                by_cases h_174_175 : m ≤ 174
                ·
                  have h_eq : m = 174 := by omega
                  subst h_eq
                  exact ⟨19, 311, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 175 := by omega
                  subst h_eq
                  exact ⟨2, 347, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 176 := by omega
                subst h_eq
                exact ⟨2, 349, by norm_num, by norm_num, by omega⟩
      ·
        by_cases h_177_200 : m ≤ 188
        ·
          by_cases h_177_188 : m ≤ 182
          ·
            by_cases h_177_182 : m ≤ 179
            ·
              by_cases h_177_179 : m ≤ 178
              ·
                by_cases h_177_178 : m ≤ 177
                ·
                  have h_eq : m = 177 := by omega
                  subst h_eq
                  exact ⟨3, 349, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 178 := by omega
                  subst h_eq
                  exact ⟨2, 353, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 179 := by omega
                subst h_eq
                exact ⟨3, 353, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_180_182 : m ≤ 181
              ·
                by_cases h_180_181 : m ≤ 180
                ·
                  have h_eq : m = 180 := by omega
                  subst h_eq
                  exact ⟨7, 347, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 181 := by omega
                  subst h_eq
                  exact ⟨2, 359, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 182 := by omega
                subst h_eq
                exact ⟨3, 359, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_183_188 : m ≤ 185
            ·
              by_cases h_183_185 : m ≤ 184
              ·
                by_cases h_183_184 : m ≤ 183
                ·
                  have h_eq : m = 183 := by omega
                  subst h_eq
                  exact ⟨7, 353, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 184 := by omega
                  subst h_eq
                  exact ⟨5, 359, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 185 := by omega
                subst h_eq
                exact ⟨2, 367, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_186_188 : m ≤ 187
              ·
                by_cases h_186_187 : m ≤ 186
                ·
                  have h_eq : m = 186 := by omega
                  subst h_eq
                  exact ⟨3, 367, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 187 := by omega
                  subst h_eq
                  exact ⟨11, 353, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 188 := by omega
                subst h_eq
                exact ⟨2, 373, by norm_num, by norm_num, by omega⟩
        ·
          by_cases h_189_200 : m ≤ 194
          ·
            by_cases h_189_194 : m ≤ 191
            ·
              by_cases h_189_191 : m ≤ 190
              ·
                by_cases h_189_190 : m ≤ 189
                ·
                  have h_eq : m = 189 := by omega
                  subst h_eq
                  exact ⟨3, 373, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 190 := by omega
                  subst h_eq
                  exact ⟨7, 367, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 191 := by omega
                subst h_eq
                exact ⟨2, 379, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_192_194 : m ≤ 193
              ·
                by_cases h_192_193 : m ≤ 192
                ·
                  have h_eq : m = 192 := by omega
                  subst h_eq
                  exact ⟨3, 379, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 193 := by omega
                  subst h_eq
                  exact ⟨2, 383, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 194 := by omega
                subst h_eq
                exact ⟨3, 383, by norm_num, by norm_num, by omega⟩
          ·
            by_cases h_195_200 : m ≤ 197
            ·
              by_cases h_195_197 : m ≤ 196
              ·
                by_cases h_195_196 : m ≤ 195
                ·
                  have h_eq : m = 195 := by omega
                  subst h_eq
                  exact ⟨19, 353, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 196 := by omega
                  subst h_eq
                  exact ⟨2, 389, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 197 := by omega
                subst h_eq
                exact ⟨3, 389, by norm_num, by norm_num, by omega⟩
            ·
              by_cases h_198_200 : m ≤ 199
              ·
                by_cases h_198_199 : m ≤ 198
                ·
                  have h_eq : m = 198 := by omega
                  subst h_eq
                  exact ⟨7, 383, by norm_num, by norm_num, by omega⟩
                ·
                  have h_eq : m = 199 := by omega
                  subst h_eq
                  exact ⟨5, 389, by norm_num, by norm_num, by omega⟩
              ·
                have h_eq : m = 200 := by omega
                subst h_eq
                exact ⟨2, 397, by norm_num, by norm_num, by omega⟩
