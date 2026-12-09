import OMAReductions.R_oeis_a038664_R1
import Mathlib.Tactic

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n h1 h40
  interval_cases n <;> [refine ⟨3, ?_⟩; refine ⟨7, ?_⟩; refine ⟨23, ?_⟩; refine ⟨89, ?_⟩; refine ⟨139, ?_⟩;
    refine ⟨199, ?_⟩; refine ⟨113, ?_⟩; refine ⟨1831, ?_⟩; refine ⟨523, ?_⟩; refine ⟨887, ?_⟩;
    refine ⟨1129, ?_⟩; refine ⟨1669, ?_⟩; refine ⟨2477, ?_⟩; refine ⟨2971, ?_⟩; refine ⟨4297, ?_⟩;
    refine ⟨5591, ?_⟩; refine ⟨1327, ?_⟩; refine ⟨9551, ?_⟩; refine ⟨30593, ?_⟩; refine ⟨19333, ?_⟩;
    refine ⟨16141, ?_⟩; refine ⟨15683, ?_⟩; refine ⟨81463, ?_⟩; refine ⟨28229, ?_⟩; refine ⟨31907, ?_⟩;
    refine ⟨19609, ?_⟩; refine ⟨35617, ?_⟩; refine ⟨82073, ?_⟩; refine ⟨44293, ?_⟩; refine ⟨43331, ?_⟩;
    refine ⟨34061, ?_⟩; refine ⟨89689, ?_⟩; refine ⟨162143, ?_⟩; refine ⟨134513, ?_⟩; refine ⟨173359, ?_⟩;
    refine ⟨31397, ?_⟩; refine ⟨404597, ?_⟩; refine ⟨212701, ?_⟩; refine ⟨188029, ?_⟩; refine ⟨542603, ?_⟩] <;>
    refine ⟨by norm_num, by norm_num, fun q hq1 hq2 => ?_⟩ <;> interval_cases q <;> norm_num
