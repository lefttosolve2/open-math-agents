import OMAStatements.S_mo_327662
import Mathlib

open Filter MeasureTheory OMA.S_mo_327662

private lemma subtop (d : ℕ) : Tendsto (fun n : ℕ => 2*n+d) atTop atTop :=
  tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun n hn => by omega⟩

private lemma evenTop : Tendsto (fun n : ℕ => 2*n) atTop atTop := by simpa using subtop 0
open scoped ENNReal Topology

 theorem OMA.solution : type_of% @OMA.S_mo_327662.main := by
  intro Ω _ μ _ p _ hp a b X P hmesh hlim
  classical
  have htag : ∀ n, Nonempty (P n).Tags := by
    intro n
    let f : (P n).Tags := fun i => ⟨(P n).endpoint i.castSucc, by
      exact ⟨le_rfl, le_of_lt ((P n).increasing Fin.castSucc_lt_succ)⟩⟩
    exact ⟨f⟩
  let z := fun n => Classical.choice (htag n)
  let z' : (n : ℕ) → (P n).Tags := z
  obtain ⟨I, hI⟩ := hlim z'
  refine ⟨I, ?_⟩
  intro tags
  obtain ⟨J, hJ⟩ := hlim tags
  let c : (n : ℕ) → (P n).Tags := fun n => if Even n then z n else tags n
  obtain ⟨K, hK⟩ := hlim c
  have heven : Tendsto (fun n : ℕ => riemannSum X (P (2*n)) (c (2*n))) atTop (𝓝 K) := by
    exact hK.comp evenTop
  have hzsub : Tendsto (fun n : ℕ => riemannSum X (P (2*n)) (z (2*n))) atTop (𝓝 I) := by
    exact hI.comp evenTop
  have heqz : (fun n : ℕ => riemannSum X (P (2*n)) (c (2*n))) =
      (fun n : ℕ => riemannSum X (P (2*n)) (z (2*n))) := by
    funext n
    simp [c]
  have hIK : I = K := by
    rw [heqz] at heven
    exact tendsto_nhds_unique hzsub heven
  have hodd : Tendsto (fun n : ℕ => riemannSum X (P (2*n+1)) (c (2*n+1))) atTop (𝓝 K) := by
    exact hK.comp (subtop 1)
  have htagsub : Tendsto (fun n : ℕ => riemannSum X (P (2*n+1)) (tags (2*n+1))) atTop (𝓝 J) := by
    exact hJ.comp (subtop 1)
  have heqt : (fun n : ℕ => riemannSum X (P (2*n+1)) (c (2*n+1))) =
      (fun n : ℕ => riemannSum X (P (2*n+1)) (tags (2*n+1))) := by
    funext n
    simp [c]
  have hJK : J = K := by
    rw [heqt] at hodd
    exact tendsto_nhds_unique htagsub hodd
  rw [hIK, ← hJK]
  exact hJ
