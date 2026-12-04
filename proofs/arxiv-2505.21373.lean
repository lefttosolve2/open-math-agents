import OMAStatements.S_arxiv_2505_21373

namespace OMA.X_arxiv_2505_21373

open Matrix OMA.S_arxiv_2505_21373

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private theorem twist_formula (A : Mat) (n k : ℤ) :
    DbNeg n * A * DaPow k =
      !![A 0 0, A 0 1 + k * A 0 0; A 1 0 + n * A 0 0,
        A 1 1 + n * A 0 1 + k * (A 1 0 + n * A 0 0)] := by
  rw [DbNeg, DaPow]
  conv_lhs => rw [Matrix.eta_fin_two A, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [mul_comm, add_comm, add_left_comm, add_assoc]

private theorem flip_formula (A : Mat) (h : A.det = 1) :
    OMA.S_arxiv_2505_21373.J * A⁻¹ * OMA.S_arxiv_2505_21373.J = !![A 0 0, -A 1 0; -A 0 1, A 1 1] := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two, OMA.S_arxiv_2505_21373.J,
    Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp

private theorem twist_det (A : Mat) (n k : ℤ) :
    (DbNeg n * A * DaPow k).det = A.det := by
  rw [twist_formula, Matrix.det_fin_two_of, Matrix.det_fin_two A]
  ring

private theorem flip_det (A : Mat) (h : A.det = 1) : (OMA.S_arxiv_2505_21373.J * A⁻¹ * OMA.S_arxiv_2505_21373.J).det = 1 := by
  rw [flip_formula A h, Matrix.det_fin_two_of]
  rw [Matrix.det_fin_two] at h
  linarith [show (-A 1 0) * (-A 0 1) = A 0 1 * A 1 0 by ring]

private def invariant (A B : Mat) : Prop :=
  A 0 0 = B 0 0 ∧ (Int.ModEq (A 0 0) (A 1 0) (B 1 0) ∨
    Int.ModEq (A 0 0) (A 1 0 * B 1 0) 1)

private theorem step_info {A B : Mat} (hA : A.det = 1) (hAB : OneStep A B) :
    B.det = 1 ∧ invariant A B := by
  rcases hAB with ⟨n,k,rfl⟩ | rfl
  · refine ⟨(twist_det A n k).trans hA, ?_⟩
    rw [invariant, twist_formula]
    refine ⟨rfl, Or.inl ?_⟩
    change Int.ModEq (A 0 0) (A 1 0) (A 1 0 + n * A 0 0)
    exact Int.modEq_of_dvd ⟨n, by ring⟩
  · refine ⟨flip_det A hA, ?_⟩
    rw [invariant, flip_formula A hA]
    refine ⟨rfl, Or.inr ?_⟩
    change Int.ModEq (A 0 0) (A 1 0 * (-A 0 1)) 1
    rw [Matrix.det_fin_two] at hA
    exact Int.modEq_of_dvd ⟨A 1 1, by linear_combination -hA⟩

private theorem residue_trans (p a b c : ℤ)
    (h₁ : Int.ModEq p a b ∨ Int.ModEq p (a*b) 1)
    (h₂ : Int.ModEq p b c ∨ Int.ModEq p (b*c) 1) :
    Int.ModEq p a c ∨ Int.ModEq p (a*c) 1 := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr ((h₁.mul_right c).trans h₂)
  · exact Or.inr ((h₂.symm.mul_left a).trans h₁)
  · apply Or.inl
    have ha : Int.ModEq p (a*b*c) a := by
      simpa [mul_assoc] using h₂.mul_left a
    have hc : Int.ModEq p (a*b*c) c := by simpa using h₁.mul_right c
    exact ha.symm.trans hc

private theorem invariant_trans {A B C : Mat} (hAB : invariant A B) (hBC : invariant B C) :
    invariant A C := by
  obtain ⟨hp, h₁⟩ := hAB
  obtain ⟨hq, h₂⟩ := hBC
  rw [← hp] at h₂
  exact ⟨hp.trans hq, residue_trans _ _ _ _ h₁ h₂⟩

private theorem closure_info {A B : Mat} (hA : A.det = 1)
    (h : Relation.ReflTransGen OneStep A B) : B.det = 1 ∧ invariant A B := by
  induction h with
  | refl => exact ⟨hA, rfl, Or.inl Int.ModEq.rfl⟩
  | tail _ hstep ih =>
    exact ⟨(step_info ih.1 hstep).1, invariant_trans ih.2 (step_info ih.1 hstep).2⟩

private theorem same_step {A B : Mat} (hA : A.det = 1) (hB : B.det = 1)
    (hp : A 0 0 = B 0 0) (hq : Int.ModEq (A 0 0) (A 1 0) (B 1 0)) : OneStep A B := by
  obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp hq
  let p := A 0 0
  let q := B 1 0
  let r := A 0 1
  let R := B 0 1
  let s := A 1 1 + n * A 0 1
  let S := B 1 1
  let k := s * R - S * r
  have hdA : p*s-r*q = 1 := by
    rw [Matrix.det_fin_two] at hA
    have hq' : B 1 0 = A 1 0 + A 0 0*n := by linarith
    dsimp [p,s,r,q]
    rw [hq']
    linear_combination hA
  have hdB : p*S-R*q = 1 := by
    rw [Matrix.det_fin_two] at hB
    simpa [p,S,R,q,hp] using hB
  have hr : p*k = R-r := by
    dsimp [k]
    linear_combination R*hdA-r*hdB
  have hs : q*k = S-s := by
    dsimp [k]
    linear_combination S*hdA-s*hdB
  refine Or.inl ⟨n,k,?_⟩
  rw [twist_formula]
  ext i j
  fin_cases i <;> fin_cases j
  · exact hp.symm
  · change R = r+k*p
    linarith [mul_comm k p]
  · change q = A 1 0+n*p
    dsimp [q,p] at *
    linarith [mul_comm n (A 0 0)]
  · change S = s+k*(A 1 0+n*p)
    have hq' : A 1 0+n*p = q := by
      dsimp [p,q]
      linarith [mul_comm n (A 0 0)]
    rw [hq', mul_comm k q, hs]
    ring

theorem result : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A B hA hB _ _
  change Relation.ReflTransGen OneStep A B ↔ invariant A B
  constructor
  · exact fun h => (closure_info hA h).2
  · rintro ⟨hp, hq | hq⟩
    · exact Relation.ReflTransGen.single (same_step hA hB hp hq)
    · obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hq
      let C : Mat := !![A 0 0, -B 1 0; A 1 0, z]
      have hC : C.det = 1 := by
        dsimp only [C]
        rw [Matrix.det_fin_two_of]
        change A 0 0*z - (-B 1 0)*A 1 0 = 1
        linear_combination -hz
      let D := OMA.S_arxiv_2505_21373.J * C⁻¹ * OMA.S_arxiv_2505_21373.J
      have hD : D.det = 1 := flip_det C hC
      have he : D = !![A 0 0, -A 1 0; B 1 0, z] := by
        dsimp [D]
        rw [flip_formula C hC]
        simp [C]
      have h₁ : OneStep A C := same_step hA hC rfl Int.ModEq.rfl
      have h₂ : OneStep C D := Or.inr rfl
      have h₃ : OneStep D B := by
        apply same_step hD hB
        · simpa [he] using hp
        · rw [he]
          exact Int.ModEq.rfl
      exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃

end OMA.X_arxiv_2505_21373

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := OMA.X_arxiv_2505_21373.result
