import OMAStatements.S_mo_283314
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_283314.main := by
  intro f fp w t fpp wp hf hfp hw
  have hprod : HasDerivAt (fun s => w s * f s) (wp * f t + w t * fp t) t :=
    hw.mul hf
  have hg : HasDerivAt (fun s => fp s - w s * f s)
      (fpp - (wp * f t + w t * fp t)) t :=
    hfp.sub hprod
  refine ⟨fpp - (wp * f t + w t * fp t), hg, ?_⟩
  ring
