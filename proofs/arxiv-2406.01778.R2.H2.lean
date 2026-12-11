import OMAReductions.R_arxiv_2406_01778_R2
import Mathlib

namespace OMA.P_Arxiv240601778R2H2

theorem h2 : OMA.R_arxiv_2406_01778_R2.H2 := fun n => Nat.succ_ne_zero n

end OMA.P_Arxiv240601778R2H2

theorem OMA.solution : OMA.R_arxiv_2406_01778_R2.H2 :=
  OMA.P_Arxiv240601778R2H2.h2
