import OMAStatements.S_mo_393440

namespace D8SubstringSets
open OMA.S_mo_393440

set_option maxRecDepth 4096 in
lemma case_1_1 : best 1 1=2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_1_2 : best 1 2=2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_1_3 : best 1 3=2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_1_4 : best 1 4=2 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_2_2 : best 2 2=4 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_2_3 : best 2 3=4 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_2_4 : best 2 4=4 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_3_3 : best 3 3=7 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_3_4 : best 3 4=8 := by decide +kernel

set_option maxRecDepth 4096 in
lemma case_4_4 : best 4 4=11 := by decide +kernel

lemma whole : (best 1 1=2 ∧ best 1 2=2 ∧ best 1 3=2 ∧ best 1 4=2) ∧
    (best 2 2=4 ∧ best 2 3=4 ∧ best 2 4=4) ∧
    (best 3 3=7 ∧ best 3 4=8) ∧ best 4 4=11 :=
  ⟨⟨case_1_1,case_1_2,case_1_3,case_1_4⟩,
    ⟨case_2_2,case_2_3,case_2_4⟩,⟨case_3_3,case_3_4⟩,case_4_4⟩

end D8SubstringSets

theorem OMA.solution : type_of% @OMA.S_mo_393440.main := D8SubstringSets.whole
