import OMAStatements.S_mo_333567
import Mathlib

open OMA.S_mo_333567

lemma p1 {m d} (v : Fin (m + 1) → Fin d → ℝ) (r : Fin (m + 1) → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (∀ i j, dist (v i) (v j) ≤ r i + r j) ↔ ∀ i, dist (boxCenter v r) (v i) ≤ r i :=
  ⟨fun h k => (dist_pi_le_iff (hr k)).2 fun j => by
    rw [Real.dist_eq, abs_le]; unfold boxCenter
    exact ⟨by linarith [Finset.le_sup' (f := fun i => v i j - r i) (Finset.mem_univ k)],
      sub_le_iff_le_add.2 <| Finset.sup'_le Finset.univ_nonempty (fun i => v i j - r i) fun i _ => by
        have := dist_le_pi_dist (v i) (v k) j
        rw [Real.dist_eq] at this
        linarith [h i k, le_abs_self (v i j - v k j)]⟩,
   fun h i j => (dist_triangle _ (boxCenter v r) _).trans
     (by linarith [h i, h j, dist_comm (v i) (boxCenter v r)])⟩

theorem OMA.solution : type_of% @OMA.S_mo_333567.main := by
  refine ⟨fun m d => p1, fun d a b c => ?_⟩
  have t1 := dist_triangle a b c; have t2 := dist_triangle b a c; have t3 := dist_triangle a c b
  have c1 := dist_comm a b; have c2 := dist_comm a c; have c3 := dist_comm b c
  have hlo (x) : (dist a b + dist a c + dist b c) / 2 ≤ cost3 a b c x := by
    unfold cost3
    linarith [dist_triangle a x b, dist_triangle a x c, dist_triangle b x c,
      dist_comm a x, dist_comm b x]
  have hb := (p1 ![a, b, c] ![radius a b c, radius b c a, radius c a b]
    (fun i => by fin_cases i <;> simp [radius] <;> linarith)).1
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [radius] <;> linarith)
  have h0 : dist (center3 a b c) a ≤ radius a b c := hb 0
  have h1 : dist (center3 a b c) b ≤ radius b c a := hb 1
  have h2 : dist (center3 a b c) c ≤ radius c a b := hb 2
  have heq : cost3 a b c (center3 a b c) = (dist a b + dist a c + dist b c) / 2 :=
    le_antisymm (by unfold cost3; unfold radius at h0 h1 h2; linarith) (hlo _)
  have hca : cost3 a b c a = dist a b + dist a c := by simp [cost3]
  exact ⟨heq, fun x => heq ▸ hlo x,
    ⟨fun h => by have := h (center3 a b c); linarith,
     fun h x => by linarith [hlo x]⟩⟩
