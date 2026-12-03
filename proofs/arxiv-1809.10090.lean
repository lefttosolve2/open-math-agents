import OMAStatements.S_arxiv_1809_10090
import Mathlib

/-!
Positivity of the `d i` is inherited. For the pairing, write `weight i` as the sum of its two
components: the second component is orthogonal to `(rootI j, 0) = root j`, so the pairing of the
first component with `rootI j` is the pairing of `weight i` with `root j`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10090.main := by
  intro ι U W _ _ _ _ _ I B root weight d rootI horth hroot hweight
  obtain ⟨hd, hB⟩ := hweight
  unfold OMA.S_arxiv_1809_10090.QuasiFundamental
  refine ⟨fun i => hd i, fun i j => ?_⟩
  have h1 := hB i j
  rw [hroot j] at h1
  have h2 : weight i = ((weight i).1, 0) + (0, (weight i).2) := by simp
  rw [h2, map_add, LinearMap.add_apply, horth, add_zero] at h1
  simp only [LinearMap.BilinForm.comp_apply, LinearMap.inl_apply]
  rw [h1]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos (congrArg Subtype.val hij)]
  · rw [if_neg hij, if_neg (fun h => hij (Subtype.ext h))]
