import AlternatingShellRecurrence
import SixfoldDensityWitness

open Fig8 TriLower.LatticeTable
namespace TriLower.Shell31

private def base : MarkedTable 15 0 where
  scale := 39
  pos := by decide
  tiles := catalogue
  valid := ⟨by decide,by decide +kernel,by decide,by decide +kernel,Fig8.cover⟩
  small := by decide +kernel
  points := ⟨Fin.elim0,fun a => Fin.elim0 a⟩
  nonnegative := fun a => Fin.elim0 a
  six := fun a => Fin.elim0 a

private def first : Ready 46 1 := prime base (by change Avoids 39 catalogue; unfold Avoids; decide +kernel)

/-- Each 31-tile enlargement preserves the old points and adds two more. -/
theorem alternating_shell_progression (j : ℕ) :
    HasManySixfoldVertices (46+31*j) (1+2*j) := by
  have it (i : ℕ) : Nonempty (Ready (46+31*i) (1+2*i)) := by
    induction i with
    | zero => exact ⟨first⟩
    | succ i h =>
      obtain ⟨B⟩ := h
      exact (show 31+(46+31*i)=46+31*(i+1) by omega) ▸
        (show (1+2*i)+2=1+2*(i+1) by omega) ▸ ⟨step B⟩
  obtain ⟨B⟩ := it j
  exact B.toMarkedTable.geometric

/-- The limiting density of sixfold vertices is at least two per 31 tiles. -/
theorem alternating_shell_density : (2:ℝ)/31 ≤ sixfoldDensity :=
  sixfold_density_of_progression (by decide) (by decide) alternating_shell_progression

end TriLower.Shell31
