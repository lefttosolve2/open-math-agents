import SealedSevenSplitConfig
import GlobalSealedDown
import EightReflection

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem unequal_up_width {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane}
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u) {u v : Fin n} (uv : u≠v)
    (U : UpTriangle b (T u)) (V : UpTriangle b (T v)) : U.g≠V.g := by
  intro h
  obtain ⟨w,hw⟩ := U.translate_of_equal_width V h
  exact per u v uv w hw

private theorem unequal_corner_width {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane}
    (corn : ∀ l,0<t l ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    {v : Fin n} (out : v∉range f) (V : UpTriangle b (T v)) (l : Fin 3) : V.g ≠ t l := by
  let C := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.symm
  have w : C.g=t l := UpTriangle.castSet_g ..
  exact w ▸ unequal_up_width per (fun h => out ⟨l,h.symm⟩) V C

theorem sealed_split_big_i {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenSplitConfig b t f T i j k)
    (corn : ∀ l,0<t l ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (sealed : t i+t j=1) (width : G.E.a i=G.Q.g)
    (opt : G.E.a i=t j ∨ G.E.a i=G.R.a i+G.R.g ∨ G.E.a i=G.P.a i+G.P.g ∨ G.E.a i=t k) : False := by
  have P := G.P.sum_lower
  rw [sum_at_three _ ij ik jk,G.p_side,G.p_base] at P
  have Qj := unequal_corner_width corn per G.q_out G.Q j
  have Qk := unequal_corner_width corn per G.q_out G.Q k
  have qr := unequal_up_width per G.qr G.Q G.R
  rcases opt with h|h|h|h
  · exact Qj (by linarith)
  · exact qr (by linarith [G.r_side])
  · exact Qj (by linarith)
  · exact Qk (by linarith)

theorem sealed_split_big_j {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenSplitConfig b t f T i j k)
    (corn : ∀ l,0<t l ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (sealed : t i+t j=1) (reach : G.E.a j+G.E.g=t i) (width : G.E.a j=G.P.g)
    (opt : G.E.a j=t i ∨ G.E.a j=G.Q.a j+G.Q.g ∨ G.E.a j=G.R.a j+G.R.g ∨ G.E.a j=t k) : False := by
  have Q := G.Q.sum_lower
  rw [sum_at_three _ ij ik jk,G.q_side,G.q_base] at Q
  have R := G.R.sum_lower
  rw [sum_at_three _ ij ik jk,G.r_side,G.r_base] at R
  have Pi := unequal_corner_width corn per G.p_out G.P i
  have Pk := unequal_corner_width corn per G.p_out G.P k
  have qe := unequal_up_width per G.qe G.Q G.E
  rcases opt with h|h|h|h
  · exact Pi (by linarith)
  · exact Pi (by linarith)
  · exact qe (by linarith)
  · exact Pk (by linarith)

end TriLower
