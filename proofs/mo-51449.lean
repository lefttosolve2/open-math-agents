import OMAStatements.S_mo_51449
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Topology OMA.S_mo_51449

private lemma line_deriv {n : ℕ} (x y : Vec n) (i : Fin n) :
    HasDerivAt (fun s : ℝ => (x + s • y) i) (y i) 0 := by
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (y i)).const_add (x i))

private lemma coord {n : ℕ} (C : Mat n) (i : Fin n) (x : Vec n) :
    along C (fun y => y i) x = C x i := (line_deriv x (C x) i).deriv

private lemma first {n : ℕ} (C : Mat n) (i j : Fin n) (x : Vec n) (h : x j ≠ 0) :
    along C (fun y => y i / y j) x = quotientTerm i j x (C x) := by
  have hh : (x + (0 : ℝ) • C x) j ≠ 0 := by simpa
  have d := (line_deriv x (C x) i).fun_div (line_deriv x (C x) j) hh
  simpa only [zero_smul, add_zero, along, quotientTerm] using d.deriv

private lemma second {n : ℕ} (C : Mat n) (i j : Fin n) (x : Vec n) (h : x j ≠ 0) :
    along C (along C (fun y => y i / y j)) x = quotientTerm i j x (C (C x)) -
      2 * (C x j / x j) * quotientTerm i j x (C x) := by
  let z := fun s : ℝ => x + s • C x
  have hh : z 0 j ≠ 0 := by simpa [z]
  have he : (fun s => along C (fun y => y i / y j) (z s)) =ᶠ[𝓝 0]
      (fun s => quotientTerm i j (z s) (C (z s))) := by
    filter_upwards [(line_deriv x (C x) j).continuousAt.eventually_ne hh] with s hs
    exact first C i j _ hs
  have dx (a : Fin n) : HasDerivAt (fun s => z s a) (C x a) 0 := line_deriv _ _ _
  have dy (a : Fin n) : HasDerivAt (fun s => C (z s) a) (C (C x) a) 0 := by
    simp only [z, map_add, map_smul]
    exact line_deriv _ _ _
  have d := (((dy i).fun_mul (dx j)).fun_sub ((dx i).fun_mul (dy j))).fun_div
    ((dx j).fun_pow 2) (pow_ne_zero 2 hh)
  change deriv (fun s => along C (fun y => y i / y j) (z s)) 0 = _
  rw [he.deriv_eq]
  unfold quotientTerm
  rw [d.deriv]
  simp only [z, zero_smul, add_zero]
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_51449.main := by
  intro n m A B x
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold gen
    rw [coord]
    congr 2
    apply Finset.sum_congr rfl
    intro k _
    rw [show along (B k) (fun y => y i) = fun z => B k z i from funext (coord (B k) i)]
    unfold along
    simp only [map_add, map_smul]
    exact (line_deriv _ _ _).deriv
  · intro i j h
    unfold gen
    rw [first A i j x h]
    congr 2
    exact Finset.sum_congr rfl fun k _ => second (B k) i j x h
  · intro C ht
    have d : HasDerivAt (fun s : ℝ => ∑ i, ((x + s • C x) i)^2)
        (∑ i, 2 * x i * C x i) 0 := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa using (line_deriv x (C x) i).fun_pow 2
    unfold along radiusSq
    rw [d.deriv]
    simp_rw [mul_assoc, ← Finset.mul_sum, ht, mul_zero]
