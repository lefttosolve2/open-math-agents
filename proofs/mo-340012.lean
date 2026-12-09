import OMAStatements.S_mo_340012

open OMA.S_mo_340012

lemma l_ft {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s : K) (hs : s ≠ 0)
    (p : K × K × K × K) : fromW s (toW s p) = p := by
  obtain ⟨x0, y0, x1, y1⟩ := p
  simp only [fromW, toW, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma l_tf {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s : K) (hs : s ≠ 0)
    (q : K × K × K × K) : toW s (fromW s q) = q := by
  obtain ⟨u0, u1, v0, v1⟩ := q
  simp only [fromW, toW, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma l_equiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (s a0 a1 b0 b1 : K) (hs : s ≠ 0)
    (q : K × K × K × K) : OnW s a0 a1 b0 b1 q ↔ OnEE s a0 a1 b0 b1 (fromW s q) := by
  obtain ⟨u0, u1, v0, v1⟩ := q
  simp only [OnW, OnEE, fromW]
  have e1 : (v0 + v1 * s) ^ 2 - ((u0 + u1 * s) ^ 3 + (a0 + a1 * s) * (u0 + u1 * s) + (b0 + b1 * s))
      = (v0 ^ 2 + s ^ 2 * v1 ^ 2 - (u0 ^ 3 + 3 * s ^ 2 * u0 * u1 ^ 2 + a0 * u0 + a1 * s ^ 2 * u1 + b0))
        + s * (2 * v0 * v1 - (s ^ 2 * u1 ^ 3 + 3 * u0 ^ 2 * u1 + a0 * u1 + a1 * u0 + b1)) := by ring
  have e2 : (v0 - v1 * s) ^ 2 - ((u0 - u1 * s) ^ 3 + (a0 - a1 * s) * (u0 - u1 * s) + (b0 - b1 * s))
      = (v0 ^ 2 + s ^ 2 * v1 ^ 2 - (u0 ^ 3 + 3 * s ^ 2 * u0 * u1 ^ 2 + a0 * u0 + a1 * s ^ 2 * u1 + b0))
        - s * (2 * v0 * v1 - (s ^ 2 * u1 ^ 3 + 3 * u0 ^ 2 * u1 + a0 * u1 + a1 * u0 + b1)) := by ring
  set A := v0 ^ 2 + s ^ 2 * v1 ^ 2 - (u0 ^ 3 + 3 * s ^ 2 * u0 * u1 ^ 2 + a0 * u0 + a1 * s ^ 2 * u1 + b0)
    with hA
  set B := 2 * v0 * v1 - (s ^ 2 * u1 ^ 3 + 3 * u0 ^ 2 * u1 + a0 * u1 + a1 * u0 + b1) with hB
  have hsub : ∀ x y : K, x = y ↔ x - y = 0 := fun x y => sub_eq_zero.symm
  rw [hsub (v0 ^ 2 + s ^ 2 * v1 ^ 2), hsub (2 * v0 * v1), hsub ((v0 + v1 * s) ^ 2),
    hsub ((v0 - v1 * s) ^ 2)]
  rw [← hA, ← hB, e1, e2]
  constructor
  · rintro ⟨h1, h2'⟩
    rw [h1, h2']; simp
  · rintro ⟨h1, h2'⟩
    have hs2 : (2 * s) * B = 0 := by linear_combination h1 - h2'
    have hB0 : B = 0 := by
      rcases mul_eq_zero.1 hs2 with h | h
      · exact absurd h (mul_ne_zero h2 hs)
      · exact h
    refine ⟨?_, hB0⟩
    rw [hB0] at h1
    simpa using h1

theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro K _ h2 s a0 a1 b0 b1 hs
  refine ⟨l_ft h2 s hs, l_tf h2 s hs, ?_, l_equiv h2 s a0 a1 b0 b1 hs, ?_, ?_⟩
  · intro p
    rw [l_equiv h2 s a0 a1 b0 b1 hs, l_ft h2 s hs]
  · intro x0 y0 x1 y1
    simp only [toW, Prod.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> field_simp <;> ring
  · intro x0 y0 x1 y1
    simp only [toW, Prod.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> field_simp <;> ring
