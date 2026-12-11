import OMAReductions.R_mse_2410720_R1_H2_R1

namespace OMA.Sol_mse_2410720_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2151 : ∀ m : ℕ, 2151 ≤ m → m ≤ 2300 → 
    ∃ e : ℕ, 0 < e ∧ e < m ∧ (m ^ 2 + e ^ 2).Prime := by
  intro m h1 h2 
  interval_cases m <;> [refine ⟨20,?_⟩; refine ⟨37,?_⟩; refine ⟨8,?_⟩; refine ⟨1,?_⟩; refine ⟨6,?_⟩; refine ⟨9,?_⟩; refine ⟨10,?_⟩; refine ⟨3,?_⟩; refine ⟨6,?_⟩; refine ⟨11,?_⟩; refine ⟨34,?_⟩; refine ⟨3,?_⟩; refine ⟨68,?_⟩; refine ⟨11,?_⟩; refine ⟨2,?_⟩; refine ⟨29,?_⟩; refine ⟨8,?_⟩; refine ⟨5,?_⟩; refine ⟨4,?_⟩; refine ⟨11,?_⟩; refine ⟨4,?_⟩; refine ⟨13,?_⟩; refine ⟨2,?_⟩; refine ⟨1,?_⟩; refine ⟨8,?_⟩; refine ⟨15,?_⟩; refine ⟨12,?_⟩; refine ⟨5,?_⟩; refine ⟨6,?_⟩; refine ⟨3,?_⟩; refine ⟨70,?_⟩; refine ⟨15,?_⟩; refine ⟨12,?_⟩; refine ⟨5,?_⟩; refine ⟨6,?_⟩; refine ⟨21,?_⟩; refine ⟨20,?_⟩; refine ⟨13,?_⟩; refine ⟨4,?_⟩; refine ⟨7,?_⟩; refine ⟨16,?_⟩; refine ⟨5,?_⟩; refine ⟨2,?_⟩; refine ⟨9,?_⟩; refine ⟨6,?_⟩; refine ⟨19,?_⟩; refine ⟨2,?_⟩; refine ⟨13,?_⟩; refine ⟨4,?_⟩; refine ⟨7,?_⟩; refine ⟨4,?_⟩; refine ⟨43,?_⟩; refine ⟨8,?_⟩; refine ⟨21,?_⟩; refine ⟨4,?_⟩; refine ⟨9,?_⟩; refine ⟨10,?_⟩; refine ⟨5,?_⟩; refine ⟨16,?_⟩; refine ⟨1,?_⟩; refine ⟨10,?_⟩; refine ⟨13,?_⟩; refine ⟨10,?_⟩; refine ⟨31,?_⟩; refine ⟨2,?_⟩; refine ⟨5,?_⟩; refine ⟨2,?_⟩; refine ⟨7,?_⟩; refine ⟨10,?_⟩; refine ⟨19,?_⟩; refine ⟨40,?_⟩; refine ⟨15,?_⟩; refine ⟨22,?_⟩; refine ⟨1,?_⟩; refine ⟨2,?_⟩; refine ⟨5,?_⟩; refine ⟨2,?_⟩; refine ⟨5,?_⟩; refine ⟨14,?_⟩; refine ⟨3,?_⟩; refine ⟨10,?_⟩; refine ⟨13,?_⟩; refine ⟨8,?_⟩; refine ⟨5,?_⟩; refine ⟨4,?_⟩; refine ⟨25,?_⟩; refine ⟨20,?_⟩; refine ⟨25,?_⟩; refine ⟨4,?_⟩; refine ⟨11,?_⟩; refine ⟨4,?_⟩; refine ⟨5,?_⟩; refine ⟨12,?_⟩; refine ⟨19,?_⟩; refine ⟨14,?_⟩; refine ⟨5,?_⟩; refine ⟨32,?_⟩; refine ⟨7,?_⟩; refine ⟨6,?_⟩; refine ⟨11,?_⟩; refine ⟨14,?_⟩; refine ⟨13,?_⟩; refine ⟨10,?_⟩; refine ⟨5,?_⟩; refine ⟨8,?_⟩; refine ⟨5,?_⟩; refine ⟨8,?_⟩; refine ⟨3,?_⟩; refine ⟨4,?_⟩; refine ⟨1,?_⟩; refine ⟨4,?_⟩; refine ⟨5,?_⟩; refine ⟨2,?_⟩; refine ⟨15,?_⟩; refine ⟨14,?_⟩; refine ⟨1,?_⟩; refine ⟨18,?_⟩; refine ⟨5,?_⟩; refine ⟨14,?_⟩; refine ⟨3,?_⟩; refine ⟨4,?_⟩; refine ⟨3,?_⟩; refine ⟨12,?_⟩; refine ⟨11,?_⟩; refine ⟨6,?_⟩; refine ⟨11,?_⟩; refine ⟨2,?_⟩; refine ⟨3,?_⟩; refine ⟨14,?_⟩; refine ⟨7,?_⟩; refine ⟨10,?_⟩; refine ⟨5,?_⟩; refine ⟨2,?_⟩; refine ⟨5,?_⟩; refine ⟨12,?_⟩; refine ⟨1,?_⟩; refine ⟨12,?_⟩; refine ⟨17,?_⟩; refine ⟨16,?_⟩; refine ⟨47,?_⟩; refine ⟨14,?_⟩; refine ⟨13,?_⟩; refine ⟨10,?_⟩; refine ⟨1,?_⟩; refine ⟨8,?_⟩; refine ⟨19,?_⟩; refine ⟨30,?_⟩; refine ⟨7,?_⟩; refine ⟨4,?_⟩; refine ⟨7,?_⟩] <;> norm_num

end OMA.Sol_mse_2410720_R1_H2_R1_H2

open OMA.Sol_mse_2410720_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mse_2410720_R1_H2_R1.H2 := by
  intro m h1 h2 
  exact C2151 m (by omega) h2 
