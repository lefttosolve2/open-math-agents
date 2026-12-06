import OMAReductions.R_Erdos830_erdos_830_parts_i_R2

-- Step Erdos830.erdos_830.parts.i.R2.H1
/-! Witness: the classical amicable pair (220, 284); σ(220) = σ(284) = 504 = 220 + 284. -/

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H1 := by
  refine ⟨(220, 284), ?_⟩
  show IsAmicable 220 284
  constructor <;> decide
