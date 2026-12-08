import OMAReductions.R_oeis_a055182_R1

/-! A finite certificate for A055180: the kernel computes stage 24 (959 terms) and checks that it
contains every `m` in `[1, 46]`. -/
namespace A055182Certificate

open OMA.S_oeis_a055182

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : OMA.R_oeis_a055182_R1.H1 := by
  intro m hm1 hm2
  have hall : (List.range' 1 46).all (fun j => (stage 24).contains j) = true := by decide +kernel
  refine ⟨24, ?_⟩
  have hmem : m ∈ List.range' 1 46 := by
    rw [List.mem_range'_1]
    omega
  have hm := List.all_eq_true.mp hall m hmem
  simpa using hm

end A055182Certificate

theorem OMA.solution : OMA.R_oeis_a055182_R1.H1 := A055182Certificate.result
