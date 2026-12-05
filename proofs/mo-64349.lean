import OMAStatements.S_mo_64349

open OMA.S_mo_64349

private theorem massAppend {X : Type} [DecidableEq X] (P Q : Particles X) (x : X) :
    mass (P ++ Q) x = mass P x + mass Q x := by
  simp [mass]

private theorem massCons {X : Type} [DecidableEq X] (p : X × ℝ) (P : Particles X) (x : X) :
    mass (p :: P) x = (if p.1 = x then p.2 else 0) + mass P x := rfl

private theorem matchMass {X : Type} [DecidableEq X] (P Q : Particles X) (x : X) :
    mass (matchParticles P Q) x = mass P x * mass Q x := by
  have hrow (p : X × ℝ) (L : Particles X) :
      mass ((L.filter fun q => decide (q.1 = p.1)).map fun q => (p.1, p.2 * q.2)) x =
        (if p.1 = x then p.2 else 0) * mass L x := by
    induction L with
    | nil => simp [mass]
    | cons q L ih =>
      by_cases hpx : p.1 = x <;> by_cases hqp : q.1 = p.1 <;>
        simp [List.filter_cons, hpx, hqp, massCons, ih, mul_add] <;> aesop
  induction P with
  | nil => simp [matchParticles, mass]
  | cons p P ih =>
    simp only [matchParticles, List.flatMap_cons, massAppend, massCons] at ih ⊢
    rw [hrow, ih, add_mul]

private theorem massNonneg {X : Type} [DecidableEq X] {P : Particles X}
    (hp : ∀ p ∈ P, 0 ≤ p.2) (x : X) : 0 ≤ mass P x := by
  unfold mass
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro _ ⟨p, hp', rfl⟩
  split
  · exact hp p hp'
  · exact le_rfl

private theorem positiveMass {X : Type} [DecidableEq X] {P : Particles X}
    (hp : ∀ p ∈ P, 0 ≤ p.2) :
    0 < total P ↔ ∃ x, 0 < mass P x := by
  induction P with
  | nil => simp [total, mass]
  | cons p P ih =>
    have hp' : ∀ q ∈ P, 0 ≤ q.2 := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hp0 := hp p (by simp)
    have hP0 : 0 ≤ total P := by
      apply List.sum_nonneg
      simp only [List.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      exact hp' q hq
    change 0 < p.2 + total P ↔ _
    constructor
    · intro h
      by_cases hpos : 0 < p.2
      · exact ⟨p.1, by have := massNonneg hp' p.1; simp [massCons]; linarith⟩
      · obtain ⟨x, hx⟩ := (ih hp').mp (by linarith)
        exact ⟨x, by rw [massCons]; split <;> linarith⟩
    · rintro ⟨x, hx⟩
      rw [massCons] at hx
      by_cases hpos : 0 < mass P x
      · have := (ih hp').mpr ⟨x, hpos⟩
        linarith
      · split at hx <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_64349.main := by
  intro X _ P Q hp hq
  dsimp only
  let R := matchParticles P Q
  have hR : ∀ r ∈ R, 0 ≤ r.2 := by
    intro r hr
    obtain ⟨p, hp', hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (hp p hp') (hq q (List.mem_filter.mp hq').1)
  refine ⟨matchMass P Q, ?_, ?_⟩
  · rw [positiveMass hR]
    change (∃ x, 0 < mass (matchParticles P Q) x) ↔ _
    simp_rw [matchMass]
    exact exists_congr (fun x => by
      constructor
      · intro h
        exact ⟨lt_of_le_of_ne (massNonneg hp x) (by
          intro hz
          rw [← hz, zero_mul] at h
          exact (lt_irrefl _ h)), lt_of_le_of_ne (massNonneg hq x) (by
          intro hz
          rw [← hz, mul_zero] at h
          exact (lt_irrefl _ h))⟩
      · rintro ⟨h1, h2⟩
        exact mul_pos h1 h2)
  · intro h
    have hnorm (x : X) : mass (OMA.S_mo_64349.normalize R) x = mass R x / total R := by
      simp only [OMA.S_mo_64349.normalize, mass, List.map_map, Function.comp_def, div_eq_mul_inv, ← List.sum_map_mul_right]
      congr 1
      apply List.map_congr_left
      intro p _
      split <;> simp_all
    refine ⟨?_, fun x => (hnorm x).trans (by rw [matchMass])⟩
    simpa only [total, OMA.S_mo_64349.normalize, List.map_map, Function.comp_def, div_eq_mul_inv, List.sum_map_mul_right] using
      div_self h.ne'
