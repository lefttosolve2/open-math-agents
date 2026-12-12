import OMAStatements.S_mo_225030

open Polynomial OMA.S_mo_225030
noncomputable section
namespace GraphExample

variable {R : Type} [CommRing R]

lemma proportional (x : Bool → R) (j : Bool) (t : R) :
    detRow x (row j t) = 0 ↔ ∃ c : R, ∀ k, x k = c * row j t k := by
  constructor
  · intro h
    refine ⟨x j, ?_⟩
    intro k
    cases j <;> cases k <;> simp [detRow, row, sub_eq_zero] at h ⊢ <;> grind
  · rintro ⟨c, h⟩
    unfold detRow
    rw [h false, h true]
    ring

lemma factor (x : Bool → R) (j : Bool) (t : R) :
    detRow x (row j t) = 0 ↔ ∃ c : R, ∀ v, q x v = c * q (row j t) v := by
  rw [proportional]
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, fun v => ?_⟩
    unfold q
    rw [h false, h true]
    ring
  · rintro ⟨c, h⟩
    refine ⟨c, fun k => ?_⟩
    cases k <;> simp [q] at * <;> first | simpa using h (fun l => if l then 0 else 1) | simpa using h (fun l => if l then 1 else 0)

lemma constantUnit (p : Planeˣ) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ t : ℂ, (((p : Plane).eval 0).eval t) = z := by
  have hu : IsUnit ((p : Plane).eval 0) := p.isUnit.map (evalRingHom (0 : ℂ[X]))
  obtain ⟨z, hz, he⟩ := Polynomial.isUnit_iff.mp hu
  exact ⟨z, hz.ne_zero, fun t => by rw [← he, eval_C]⟩

lemma obstruction (L M : Transition)
    (hl : ∀ b, L 1 b = (b : ℂ)) (hm : ∀ b, M 1 b = 1) :
    ¬ compatible L M := by
  rintro ⟨u, h⟩
  obtain ⟨z, hz, e⟩ := constantUnit (u false true)
  obtain ⟨w, _, f⟩ := constantUnit (u false false)
  have g (b : ℂˣ) (t : ℂ) (ht : (b : ℂ) * t = 1) : z * (b : ℂ) = w := by
    have hh := h false false false true 0 t 0 (b : ℂ) 1 b
      (by intro k; simp) (by intro k; cases k <;> simp [row, ht])
    simpa [hl, hm, e, f] using hh
  have h1 := g 1 1 (by simp)
  have h2 := g (-1) (-1) (by simp)
  simp at h1 h2
  apply hz
  linear_combination (h1 - h2) / 2

lemma overlap (i k : Bool) (s t : R) (a : Rˣ) :
    change (row i s) (row k t) a ↔
      row k t i = (a : R) ∧ row i s k = (↑a⁻¹ : R) ∧ (i = k → s = t) := by
  constructor
  · intro h
    refine ⟨by simpa [row] using h i, ?_, ?_⟩
    · have he := congrArg (fun z : R => (↑a⁻¹ : R) * z) (h k)
      simpa [row, ← mul_assoc] using he.symm
    · rintro rfl
      have ha : (a : R) = 1 := by simpa [row] using (h i).symm
      simpa [row, ha] using (h (!i)).symm
  · rintro ⟨h, g, e⟩ l
    by_cases hi : i = k
    · subst k
      have ha : (a : R) = 1 := by simpa [row] using h.symm
      rw [ha, one_mul, e rfl]
    by_cases he : l = i
    · subst l
      simpa [row] using h
    have hk : l = k := by cases i <;> cases k <;> cases l <;> simp_all
    subst l
    rw [g]
    simp [row]

end GraphExample

open GraphExample

theorem OMA.solution : type_of% @OMA.S_mo_225030.main := by
  refine ⟨?_, ?_, ?_, fun _ _ => overlap, ?_, ?_, ?_, obstruction _ _ ?_ ?_, obstruction _ _ ?_ ?_⟩
  · intro R _ j t
    constructor
    · intro z
      refine ⟨fun k => if k = j then C z else 0, ?_⟩
      cases j <;> simp [directImage, q, row]
    intro i s
    refine ⟨factor _ _ _, ?_⟩
    rw [proportional]
    constructor
    · rintro ⟨c, h⟩
      have he : c * row j t i = 1 := by simpa [row] using (h i).symm
      exact ⟨⟨c, row j t i, he, (mul_comm _ _).trans he⟩, h⟩
    · rintro ⟨c, h⟩
      exact ⟨c, h⟩
  · intro R _ x x' y y' a b hx hy
    refine ⟨?_, hx true, hy true, ?_⟩
    · intro v
      unfold directImage q
      rw [hy false, hy true]
      ring
    · unfold detRow
      rw [hx false, hx true, hy false, hy true]
      ring
  · intro i j
    refine ⟨?_, ?_, ?_⟩
    · cases i <;> simp [row]
    · cases j <;> simp [row]
    · intro h
      have e := congrArg (fun p : Plane => (p.eval 0).eval 1) h
      cases i <;> cases j <;> simp [detRow, row] at e
  · intro R _ x
    simp [detRow, row]
  · intro R _ y v w p
    constructor <;> simp [directImage, q] <;> ring
  · intro L
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        funext a b
        simpa [detRow, row, tensor, first, second] using
          (h (row false 0) (row true 0) a b).symm
      · rintro rfl x y a b
        simp only [detRow, tensor, first, second]
        ring
    · constructor
      · intro h
        funext a b
        simpa [first] using (h (fun _ => 1) (fun _ => 1) a b).symm
      · rintro rfl x y a b
        rfl
    · constructor
      · intro h
        funext a b
        simpa [second] using (h (fun _ => 1) (fun _ => 1) a b).symm
      · rintro rfl x y a b
        rfl
  all_goals intro b; simp [tensor, first, second]
