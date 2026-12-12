import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1

-- Credit: @NathanNT
open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro S f p
  let T := S.filter fun q => p ∣ f q
  calc
    p ^ T.card = ∏ _q ∈ T, p := (prod_const p).symm
    _ ∣ ∏ q ∈ T, f q := prod_dvd_prod_of_dvd (fun _ => p) f
      (fun _ h => (mem_filter.mp h).2)
    _ ∣ ∏ q ∈ S, f q := prod_dvd_prod_of_subset T S f (filter_subset _ _)
