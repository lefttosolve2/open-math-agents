import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2
import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3

-- Credit: @peimanbb-dotcom. The individual witnesses are from @Trlstanc's R3.
open OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2.H1 := by
  intro n hn hle
  interval_cases n <;> first
    | omega
    | exact latin1
    | exact latin4
    | exact latin7
    | exact latin10
    | exact latin13
    | exact latin16
    | exact latin19
    | exact latin22
    | exact latin25
    | exact latin28
    | exact latin31
    | exact latin34
    | exact latin37
    | exact latin40
    | exact latin43
    | exact latin46
    | exact latin49
    | exact latin52
