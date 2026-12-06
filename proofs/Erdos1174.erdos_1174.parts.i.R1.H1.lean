import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1
import Mathlib

namespace Erdos1174Part1R1H1

open scoped Classical

private theorem solve_H1 : OMA.R_Erdos1174_erdos_1174_parts_i_R1.H1 := by
  rintro ⟨V, E, hsym, hirr, hno4, hcol⟩
  let G : SimpleGraph V :=
    { Adj := E
      symm := ⟨fun _ _ h => hsym _ _ h⟩
      loopless := ⟨fun u h => hirr u h⟩ }
  refine ⟨V, G, ?_, ?_⟩
  · intro s ⟨hclique, hcard⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hs_eq⟩ := Finset.card_eq_four.mp hcard
    rw [hs_eq] at hclique
    have ha : a ∈ ({a, b, c, d} : Finset V) := by simp
    have hb : b ∈ ({a, b, c, d} : Finset V) := by simp
    have hc : c ∈ ({a, b, c, d} : Finset V) := by simp
    have hd : d ∈ ({a, b, c, d} : Finset V) := by simp
    exact hno4 a b c d (hclique ha hb hab) (hclique ha hc hac) (hclique ha hd had)
      (hclique hb hc hbc) (hclique hb hd hbd) (hclique hc hd hcd)
  · intro c
    exact hcol (fun u v => c s(u, v)) (fun u v => congrArg c (Sym2.eq_swap))

end Erdos1174Part1R1H1

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_i_R1.H1 :=
  Erdos1174Part1R1H1.solve_H1
