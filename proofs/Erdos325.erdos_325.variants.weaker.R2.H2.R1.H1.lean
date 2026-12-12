import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R2_H2_R1.H1 := by
  intro s f
  rw [card_eq_sum_card_image f s]
  simpa using sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1 : ℕ))
    (fun b => (s.filter fun a => f a = b).card)
