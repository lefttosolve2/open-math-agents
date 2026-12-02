import OMAReductions.R_mo_509825_R1
import Mathlib

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_509825_R1.H1 := by
  intro n hlo hhi
  by_cases h_3_200 : n ≤ 101
  ·
    by_cases h_3_101 : n ≤ 52
    ·
      by_cases h_3_52 : n ≤ 27
      ·
        by_cases h_3_27 : n ≤ 15
        ·
          by_cases h_3_15 : n ≤ 9
          ·
            by_cases h_3_9 : n ≤ 6
            ·
              by_cases h_3_6 : n ≤ 4
              ·
                by_cases h_3_4 : n ≤ 3
                ·
                  have h_eq : n = 3 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 4 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                by_cases h_5_6 : n ≤ 5
                ·
                  have h_eq : n = 5 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 6 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_7_9 : n ≤ 8
              ·
                by_cases h_7_8 : n ≤ 7
                ·
                  have h_eq : n = 7 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 8 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 9 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_10_15 : n ≤ 12
            ·
              by_cases h_10_12 : n ≤ 11
              ·
                by_cases h_10_11 : n ≤ 10
                ·
                  have h_eq : n = 10 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 11 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 12 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_13_15 : n ≤ 14
              ·
                by_cases h_13_14 : n ≤ 13
                ·
                  have h_eq : n = 13 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 14 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 15 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_16_27 : n ≤ 21
          ·
            by_cases h_16_21 : n ≤ 18
            ·
              by_cases h_16_18 : n ≤ 17
              ·
                by_cases h_16_17 : n ≤ 16
                ·
                  have h_eq : n = 16 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 17 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 18 := by omega
                subst h_eq
                exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_19_21 : n ≤ 20
              ·
                by_cases h_19_20 : n ≤ 19
                ·
                  have h_eq : n = 19 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 20 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 21 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_22_27 : n ≤ 24
            ·
              by_cases h_22_24 : n ≤ 23
              ·
                by_cases h_22_23 : n ≤ 22
                ·
                  have h_eq : n = 22 := by omega
                  subst h_eq
                  exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 23 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 24 := by omega
                subst h_eq
                exact ⟨1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_25_27 : n ≤ 26
              ·
                by_cases h_25_26 : n ≤ 25
                ·
                  have h_eq : n = 25 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 26 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 27 := by omega
                subst h_eq
                exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
      ·
        by_cases h_28_52 : n ≤ 40
        ·
          by_cases h_28_40 : n ≤ 34
          ·
            by_cases h_28_34 : n ≤ 31
            ·
              by_cases h_28_31 : n ≤ 29
              ·
                by_cases h_28_29 : n ≤ 28
                ·
                  have h_eq : n = 28 := by omega
                  subst h_eq
                  exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 29 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                by_cases h_30_31 : n ≤ 30
                ·
                  have h_eq : n = 30 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 31 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_32_34 : n ≤ 33
              ·
                by_cases h_32_33 : n ≤ 32
                ·
                  have h_eq : n = 32 := by omega
                  subst h_eq
                  exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 33 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 34 := by omega
                subst h_eq
                exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_35_40 : n ≤ 37
            ·
              by_cases h_35_37 : n ≤ 36
              ·
                by_cases h_35_36 : n ≤ 35
                ·
                  have h_eq : n = 35 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 36 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 37 := by omega
                subst h_eq
                exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_38_40 : n ≤ 39
              ·
                by_cases h_38_39 : n ≤ 38
                ·
                  have h_eq : n = 38 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 39 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 40 := by omega
                subst h_eq
                exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_41_52 : n ≤ 46
          ·
            by_cases h_41_46 : n ≤ 43
            ·
              by_cases h_41_43 : n ≤ 42
              ·
                by_cases h_41_42 : n ≤ 41
                ·
                  have h_eq : n = 41 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 42 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 43 := by omega
                subst h_eq
                exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_44_46 : n ≤ 45
              ·
                by_cases h_44_45 : n ≤ 44
                ·
                  have h_eq : n = 44 := by omega
                  subst h_eq
                  exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 45 := by omega
                  subst h_eq
                  exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 46 := by omega
                subst h_eq
                exact ⟨1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_47_52 : n ≤ 49
            ·
              by_cases h_47_49 : n ≤ 48
              ·
                by_cases h_47_48 : n ≤ 47
                ·
                  have h_eq : n = 47 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 48 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 49 := by omega
                subst h_eq
                exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_50_52 : n ≤ 51
              ·
                by_cases h_50_51 : n ≤ 50
                ·
                  have h_eq : n = 50 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 51 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 52 := by omega
                subst h_eq
                exact ⟨1, 21, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
    ·
      by_cases h_53_101 : n ≤ 77
      ·
        by_cases h_53_77 : n ≤ 65
        ·
          by_cases h_53_65 : n ≤ 59
          ·
            by_cases h_53_59 : n ≤ 56
            ·
              by_cases h_53_56 : n ≤ 54
              ·
                by_cases h_53_54 : n ≤ 53
                ·
                  have h_eq : n = 53 := by omega
                  subst h_eq
                  exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 54 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                by_cases h_55_56 : n ≤ 55
                ·
                  have h_eq : n = 55 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 56 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_57_59 : n ≤ 58
              ·
                by_cases h_57_58 : n ≤ 57
                ·
                  have h_eq : n = 57 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 58 := by omega
                  subst h_eq
                  exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 59 := by omega
                subst h_eq
                exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_60_65 : n ≤ 62
            ·
              by_cases h_60_62 : n ≤ 61
              ·
                by_cases h_60_61 : n ≤ 60
                ·
                  have h_eq : n = 60 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 61 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 62 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_63_65 : n ≤ 64
              ·
                by_cases h_63_64 : n ≤ 63
                ·
                  have h_eq : n = 63 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 64 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 65 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_66_77 : n ≤ 71
          ·
            by_cases h_66_71 : n ≤ 68
            ·
              by_cases h_66_68 : n ≤ 67
              ·
                by_cases h_66_67 : n ≤ 66
                ·
                  have h_eq : n = 66 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 67 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 68 := by omega
                subst h_eq
                exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_69_71 : n ≤ 70
              ·
                by_cases h_69_70 : n ≤ 69
                ·
                  have h_eq : n = 69 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 70 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 71 := by omega
                subst h_eq
                exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_72_77 : n ≤ 74
            ·
              by_cases h_72_74 : n ≤ 73
              ·
                by_cases h_72_73 : n ≤ 72
                ·
                  have h_eq : n = 72 := by omega
                  subst h_eq
                  exact ⟨1, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 73 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 74 := by omega
                subst h_eq
                exact ⟨1, 27, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_75_77 : n ≤ 76
              ·
                by_cases h_75_76 : n ≤ 75
                ·
                  have h_eq : n = 75 := by omega
                  subst h_eq
                  exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 76 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 77 := by omega
                subst h_eq
                exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
      ·
        by_cases h_78_101 : n ≤ 89
        ·
          by_cases h_78_89 : n ≤ 83
          ·
            by_cases h_78_83 : n ≤ 80
            ·
              by_cases h_78_80 : n ≤ 79
              ·
                by_cases h_78_79 : n ≤ 78
                ·
                  have h_eq : n = 78 := by omega
                  subst h_eq
                  exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 79 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 80 := by omega
                subst h_eq
                exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_81_83 : n ≤ 82
              ·
                by_cases h_81_82 : n ≤ 81
                ·
                  have h_eq : n = 81 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 82 := by omega
                  subst h_eq
                  exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 83 := by omega
                subst h_eq
                exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_84_89 : n ≤ 86
            ·
              by_cases h_84_86 : n ≤ 85
              ·
                by_cases h_84_85 : n ≤ 84
                ·
                  have h_eq : n = 84 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 85 := by omega
                  subst h_eq
                  exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 86 := by omega
                subst h_eq
                exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_87_89 : n ≤ 88
              ·
                by_cases h_87_88 : n ≤ 87
                ·
                  have h_eq : n = 87 := by omega
                  subst h_eq
                  exact ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 88 := by omega
                  subst h_eq
                  exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 89 := by omega
                subst h_eq
                exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_90_101 : n ≤ 95
          ·
            by_cases h_90_95 : n ≤ 92
            ·
              by_cases h_90_92 : n ≤ 91
              ·
                by_cases h_90_91 : n ≤ 90
                ·
                  have h_eq : n = 90 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 91 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 92 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_93_95 : n ≤ 94
              ·
                by_cases h_93_94 : n ≤ 93
                ·
                  have h_eq : n = 93 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 94 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 95 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_96_101 : n ≤ 98
            ·
              by_cases h_96_98 : n ≤ 97
              ·
                by_cases h_96_97 : n ≤ 96
                ·
                  have h_eq : n = 96 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 97 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 98 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_99_101 : n ≤ 100
              ·
                by_cases h_99_100 : n ≤ 99
                ·
                  have h_eq : n = 99 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 100 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 101 := by omega
                subst h_eq
                exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
  ·
    by_cases h_102_200 : n ≤ 151
    ·
      by_cases h_102_151 : n ≤ 126
      ·
        by_cases h_102_126 : n ≤ 114
        ·
          by_cases h_102_114 : n ≤ 108
          ·
            by_cases h_102_108 : n ≤ 105
            ·
              by_cases h_102_105 : n ≤ 103
              ·
                by_cases h_102_103 : n ≤ 102
                ·
                  have h_eq : n = 102 := by omega
                  subst h_eq
                  exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 103 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                by_cases h_104_105 : n ≤ 104
                ·
                  have h_eq : n = 104 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 105 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_106_108 : n ≤ 107
              ·
                by_cases h_106_107 : n ≤ 106
                ·
                  have h_eq : n = 106 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 107 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 108 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_109_114 : n ≤ 111
            ·
              by_cases h_109_111 : n ≤ 110
              ·
                by_cases h_109_110 : n ≤ 109
                ·
                  have h_eq : n = 109 := by omega
                  subst h_eq
                  exact ⟨1, 22, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 110 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 111 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_112_114 : n ≤ 113
              ·
                by_cases h_112_113 : n ≤ 112
                ·
                  have h_eq : n = 112 := by omega
                  subst h_eq
                  exact ⟨1, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 113 := by omega
                  subst h_eq
                  exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 114 := by omega
                subst h_eq
                exact ⟨1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_115_126 : n ≤ 120
          ·
            by_cases h_115_120 : n ≤ 117
            ·
              by_cases h_115_117 : n ≤ 116
              ·
                by_cases h_115_116 : n ≤ 115
                ·
                  have h_eq : n = 115 := by omega
                  subst h_eq
                  exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 116 := by omega
                  subst h_eq
                  exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 117 := by omega
                subst h_eq
                exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_118_120 : n ≤ 119
              ·
                by_cases h_118_119 : n ≤ 118
                ·
                  have h_eq : n = 118 := by omega
                  subst h_eq
                  exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 119 := by omega
                  subst h_eq
                  exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 120 := by omega
                subst h_eq
                exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_121_126 : n ≤ 123
            ·
              by_cases h_121_123 : n ≤ 122
              ·
                by_cases h_121_122 : n ≤ 121
                ·
                  have h_eq : n = 121 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 122 := by omega
                  subst h_eq
                  exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 123 := by omega
                subst h_eq
                exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_124_126 : n ≤ 125
              ·
                by_cases h_124_125 : n ≤ 124
                ·
                  have h_eq : n = 124 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 125 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 126 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
      ·
        by_cases h_127_151 : n ≤ 139
        ·
          by_cases h_127_139 : n ≤ 133
          ·
            by_cases h_127_133 : n ≤ 130
            ·
              by_cases h_127_130 : n ≤ 128
              ·
                by_cases h_127_128 : n ≤ 127
                ·
                  have h_eq : n = 127 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 128 := by omega
                  subst h_eq
                  exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                by_cases h_129_130 : n ≤ 129
                ·
                  have h_eq : n = 129 := by omega
                  subst h_eq
                  exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 130 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_131_133 : n ≤ 132
              ·
                by_cases h_131_132 : n ≤ 131
                ·
                  have h_eq : n = 131 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 132 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 133 := by omega
                subst h_eq
                exact ⟨1, 16, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_134_139 : n ≤ 136
            ·
              by_cases h_134_136 : n ≤ 135
              ·
                by_cases h_134_135 : n ≤ 134
                ·
                  have h_eq : n = 134 := by omega
                  subst h_eq
                  exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 135 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 136 := by omega
                subst h_eq
                exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_137_139 : n ≤ 138
              ·
                by_cases h_137_138 : n ≤ 137
                ·
                  have h_eq : n = 137 := by omega
                  subst h_eq
                  exact ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 138 := by omega
                  subst h_eq
                  exact ⟨1, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 139 := by omega
                subst h_eq
                exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_140_151 : n ≤ 145
          ·
            by_cases h_140_145 : n ≤ 142
            ·
              by_cases h_140_142 : n ≤ 141
              ·
                by_cases h_140_141 : n ≤ 140
                ·
                  have h_eq : n = 140 := by omega
                  subst h_eq
                  exact ⟨1, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 141 := by omega
                  subst h_eq
                  exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 142 := by omega
                subst h_eq
                exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_143_145 : n ≤ 144
              ·
                by_cases h_143_144 : n ≤ 143
                ·
                  have h_eq : n = 143 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 144 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 145 := by omega
                subst h_eq
                exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_146_151 : n ≤ 148
            ·
              by_cases h_146_148 : n ≤ 147
              ·
                by_cases h_146_147 : n ≤ 146
                ·
                  have h_eq : n = 146 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 147 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 148 := by omega
                subst h_eq
                exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_149_151 : n ≤ 150
              ·
                by_cases h_149_150 : n ≤ 149
                ·
                  have h_eq : n = 149 := by omega
                  subst h_eq
                  exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 150 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 151 := by omega
                subst h_eq
                exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
    ·
      by_cases h_152_200 : n ≤ 176
      ·
        by_cases h_152_176 : n ≤ 164
        ·
          by_cases h_152_164 : n ≤ 158
          ·
            by_cases h_152_158 : n ≤ 155
            ·
              by_cases h_152_155 : n ≤ 153
              ·
                by_cases h_152_153 : n ≤ 152
                ·
                  have h_eq : n = 152 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 153 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                by_cases h_154_155 : n ≤ 154
                ·
                  have h_eq : n = 154 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 155 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_156_158 : n ≤ 157
              ·
                by_cases h_156_157 : n ≤ 156
                ·
                  have h_eq : n = 156 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 157 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 158 := by omega
                subst h_eq
                exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_159_164 : n ≤ 161
            ·
              by_cases h_159_161 : n ≤ 160
              ·
                by_cases h_159_160 : n ≤ 159
                ·
                  have h_eq : n = 159 := by omega
                  subst h_eq
                  exact ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 160 := by omega
                  subst h_eq
                  exact ⟨1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 161 := by omega
                subst h_eq
                exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_162_164 : n ≤ 163
              ·
                by_cases h_162_163 : n ≤ 162
                ·
                  have h_eq : n = 162 := by omega
                  subst h_eq
                  exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 163 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 164 := by omega
                subst h_eq
                exact ⟨1, 17, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_165_176 : n ≤ 170
          ·
            by_cases h_165_170 : n ≤ 167
            ·
              by_cases h_165_167 : n ≤ 166
              ·
                by_cases h_165_166 : n ≤ 165
                ·
                  have h_eq : n = 165 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 166 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 167 := by omega
                subst h_eq
                exact ⟨1, 14, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_168_170 : n ≤ 169
              ·
                by_cases h_168_169 : n ≤ 168
                ·
                  have h_eq : n = 168 := by omega
                  subst h_eq
                  exact ⟨1, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 169 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 170 := by omega
                subst h_eq
                exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_171_176 : n ≤ 173
            ·
              by_cases h_171_173 : n ≤ 172
              ·
                by_cases h_171_172 : n ≤ 171
                ·
                  have h_eq : n = 171 := by omega
                  subst h_eq
                  exact ⟨1, 26, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 172 := by omega
                  subst h_eq
                  exact ⟨1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 173 := by omega
                subst h_eq
                exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_174_176 : n ≤ 175
              ·
                by_cases h_174_175 : n ≤ 174
                ·
                  have h_eq : n = 174 := by omega
                  subst h_eq
                  exact ⟨1, 19, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 175 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 176 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
      ·
        by_cases h_177_200 : n ≤ 188
        ·
          by_cases h_177_188 : n ≤ 182
          ·
            by_cases h_177_182 : n ≤ 179
            ·
              by_cases h_177_179 : n ≤ 178
              ·
                by_cases h_177_178 : n ≤ 177
                ·
                  have h_eq : n = 177 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 178 := by omega
                  subst h_eq
                  exact ⟨1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 179 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_180_182 : n ≤ 181
              ·
                by_cases h_180_181 : n ≤ 180
                ·
                  have h_eq : n = 180 := by omega
                  subst h_eq
                  exact ⟨1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 181 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 182 := by omega
                subst h_eq
                exact ⟨1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_183_188 : n ≤ 185
            ·
              by_cases h_183_185 : n ≤ 184
              ·
                by_cases h_183_184 : n ≤ 183
                ·
                  have h_eq : n = 183 := by omega
                  subst h_eq
                  exact ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 184 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 185 := by omega
                subst h_eq
                exact ⟨1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_186_188 : n ≤ 187
              ·
                by_cases h_186_187 : n ≤ 186
                ·
                  have h_eq : n = 186 := by omega
                  subst h_eq
                  exact ⟨1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 187 := by omega
                  subst h_eq
                  exact ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 188 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
        ·
          by_cases h_189_200 : n ≤ 194
          ·
            by_cases h_189_194 : n ≤ 191
            ·
              by_cases h_189_191 : n ≤ 190
              ·
                by_cases h_189_190 : n ≤ 189
                ·
                  have h_eq : n = 189 := by omega
                  subst h_eq
                  exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 190 := by omega
                  subst h_eq
                  exact ⟨1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 191 := by omega
                subst h_eq
                exact ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_192_194 : n ≤ 193
              ·
                by_cases h_192_193 : n ≤ 192
                ·
                  have h_eq : n = 192 := by omega
                  subst h_eq
                  exact ⟨1, 31, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 193 := by omega
                  subst h_eq
                  exact ⟨1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 194 := by omega
                subst h_eq
                exact ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
          ·
            by_cases h_195_200 : n ≤ 197
            ·
              by_cases h_195_197 : n ≤ 196
              ·
                by_cases h_195_196 : n ≤ 195
                ·
                  have h_eq : n = 195 := by omega
                  subst h_eq
                  exact ⟨1, 16, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 196 := by omega
                  subst h_eq
                  exact ⟨1, 33, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 197 := by omega
                subst h_eq
                exact ⟨1, 44, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
            ·
              by_cases h_198_200 : n ≤ 199
              ·
                by_cases h_198_199 : n ≤ 198
                ·
                  have h_eq : n = 198 := by omega
                  subst h_eq
                  exact ⟨1, 25, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
                ·
                  have h_eq : n = 199 := by omega
                  subst h_eq
                  exact ⟨1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
              ·
                have h_eq : n = 200 := by omega
                subst h_eq
                exact ⟨1, 29, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
