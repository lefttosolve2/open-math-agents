import OMAStatements.S_oeis_a284486

/-!
The greedy rule allows at most two occurrences of a value on any line. On a line
with at most one occurrence of a given value, every sufficiently late cell is
blocked by a secant through two earlier occurrences outside that line. The two
remaining hypotheses rule out this covering of a tail for axial and nonaxial
lines, respectively.
-/

namespace OMA.R_oeis_a284486_R1

open OMA.S_oeis_a284486

private theorem different_coordinates {P Q : ℕ × ℕ} (hne : P ≠ Q) :
    P.1 ≠ Q.1 ∨ P.2 ≠ Q.2 := by
  by_contra! h
  exact hne (Prod.ext h.1 h.2)

private theorem precedes_total {P Q : ℕ × ℕ} (hne : P ≠ Q) :
    Precedes P Q ∨ Precedes Q P := by
  have h := different_coordinates hne
  unfold Precedes
  omega

private theorem precedes_trans {P Q R : ℕ × ℕ} (hP : Precedes P Q)
    (hQ : Precedes Q R) : Precedes P R := by
  unfold Precedes at *
  omega

private theorem precedes_ne {P Q : ℕ × ℕ} (h : Precedes P Q) : P ≠ Q := by
  rintro rfl
  simp [Precedes] at h

private theorem line_rebase {P Q A B R : ℕ × ℕ} (hPQ : P ≠ Q) (hAB : A ≠ B)
    (hA : Collinear3 P Q A) (hB : Collinear3 P Q B) :
    Collinear3 A B R ↔ Collinear3 P Q R := by
  have coordinates {X Y : ℕ × ℕ} (h : X ≠ Y) :
      (Y.1 : ℤ) - X.1 ≠ 0 ∨ (Y.2 : ℤ) - X.2 ≠ 0 := by
    have h' := different_coordinates h
    omega
  unfold Collinear3 at *
  constructor
  · intro h
    rcases coordinates hAB with hx | hy
    · apply (mul_eq_zero.mp ?_).resolve_left hx
      linear_combination ((Q.1 : ℤ) - P.1) * h + ((R.1 : ℤ) - A.1) * hB +
        ((B.1 : ℤ) - R.1) * hA
    · apply (mul_eq_zero.mp ?_).resolve_left hy
      linear_combination ((Q.2 : ℤ) - P.2) * h + ((R.2 : ℤ) - A.2) * hB +
        ((B.2 : ℤ) - R.2) * hA
  · intro h
    rcases coordinates hPQ with hx | hy
    · apply (mul_eq_zero.mp ?_).resolve_left hx
      linear_combination ((B.1 : ℤ) - A.1) * h - ((R.1 : ℤ) - A.1) * hB -
        ((B.1 : ℤ) - R.1) * hA
    · apply (mul_eq_zero.mp ?_).resolve_left hy
      linear_combination ((B.2 : ℤ) - A.2) * h - ((R.2 : ℤ) - A.2) * hB -
        ((B.2 : ℤ) - R.2) * hA

private theorem chosen_available {T : ℕ → ℕ → ℕ} (hT : IsTable T)
    {P : ℕ × ℕ} (hP : IsCell P) :
    1 ≤ T P.1 P.2 ∧ ¬ ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
      Precedes A P ∧ Precedes B P ∧ T A.1 A.2 = T P.1 P.2 ∧
      T B.1 B.2 = T P.1 P.2 ∧ Collinear3 P A B := by
  let candidates : Set ℕ := {v | 1 ≤ v ∧ ¬ ∃ A B : ℕ × ℕ,
    A ≠ B ∧ IsCell A ∧ IsCell B ∧ Precedes A P ∧ Precedes B P ∧
      T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 P A B}
  let indices := (Finset.range (P.1 + P.2 + 1)).product (Finset.range (P.1 + P.2 + 1))
  let top := indices.sup (fun A => T A.1 A.2)
  have hne : candidates.Nonempty := by
    refine ⟨top + 1, by omega, ?_⟩
    rintro ⟨A, B, _, _, _, hAP, _, hA, _, _⟩
    have hmem : A ∈ indices := by
      apply Finset.mem_product.mpr
      unfold Precedes at hAP
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have hle : T A.1 A.2 ≤ top := Finset.le_sup (f := fun X => T X.1 X.2) hmem
    omega
  have hchosen : T P.1 P.2 = sInf candidates := hT P hP
  exact hchosen ▸ Nat.sInf_mem hne

private theorem no_three {T : ℕ → ℕ → ℕ} (hT : IsTable T)
    {P Q A B C : ℕ × ℕ} (hPQ : P ≠ Q)
    (hA : A ∈ lineCells P Q) (hB : B ∈ lineCells P Q) (hC : C ∈ lineCells P Q)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (v : ℕ)
    (hvA : T A.1 A.2 = v) (hvB : T B.1 B.2 = v) (hvC : T C.1 C.2 = v) : False := by
  have forbidden {X Y Z : ℕ × ℕ} (hX : X ∈ lineCells P Q) (hY : Y ∈ lineCells P Q)
      (hZ : Z ∈ lineCells P Q) (hYZ : Y ≠ Z) (hYX : Precedes Y X) (hZX : Precedes Z X)
      (hvX : T X.1 X.2 = v) (hvY : T Y.1 Y.2 = v) (hvZ : T Z.1 Z.2 = v) : False :=
    (chosen_available hT hX.1).2 ⟨Y, Z, hYZ, hY.1, hZ.1, hYX, hZX,
      hvY.trans hvX.symm, hvZ.trans hvX.symm,
      (line_rebase hPQ (precedes_ne hYX).symm hX.2 hY.2).mpr hZ.2⟩
  rcases precedes_total hAB with hAB' | hBA'
  · rcases precedes_total hBC with hBC' | hCB'
    · exact forbidden hC hA hB hAB (precedes_trans hAB' hBC') hBC' hvC hvA hvB
    · exact forbidden hB hA hC hAC hAB' hCB' hvB hvA hvC
  · rcases precedes_total hAC with hAC' | hCA'
    · exact forbidden hC hA hB hAB hAC' (precedes_trans hBA' hAC') hvC hvA hvB
    · exact forbidden hA hB hC hBC hBA' hCA' hvA hvB hvC

/-- Every color class on a lattice line is finite and has size at most two. -/
theorem line_color_bound {T : ℕ → ℕ → ℕ} (hT : IsTable T) {P Q : ℕ × ℕ}
    (hPQ : P ≠ Q) (v : ℕ) :
    let S := {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}
    S.Finite ∧ S.ncard ≤ 2 := by
  classical
  intro S
  by_cases h : ∃ A ∈ S, ∃ B ∈ S, A ≠ B
  · obtain ⟨A, hA, B, hB, hAB⟩ := h
    have hS : S = {A, B} := by
      ext C
      constructor
      · intro hC
        by_contra hnot
        have hCA : C ≠ A := fun he => hnot (by simp [he])
        have hCB : C ≠ B := fun he => hnot (by simp [he])
        exact no_three hT hPQ hA.1 hB.1 hC.1 hAB hCA.symm hCB.symm v hA.2 hB.2 hC.2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact hA
        · exact hB
    rw [hS, Set.ncard_pair hAB]
    exact ⟨Set.Finite.insert A (Set.finite_singleton B), le_rfl⟩
  · have hs : S.Subsingleton := fun A hA B hB => by
      by_contra hAB
      exact h ⟨A, hA, B, hB, hAB⟩
    exact ⟨hs.finite, ((Set.ncard_le_one hs.finite).mpr hs).trans (by decide)⟩

/-- If a row or column has fewer than two cells of a given color, earlier off-line
secants of that color leave arbitrarily late cells uncovered. -/
def H1 : Prop :=
  ∀ (T : ℕ → ℕ → ℕ), IsTable T → ∀ P Q : ℕ × ℕ,
    P ≠ Q → (P.1 = Q.1 ∨ P.2 = Q.2) → (lineCells P Q).Infinite →
    ∀ v : ℕ, 1 ≤ v → {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}.Subsingleton →
    ∀ N : ℕ, ∃ R ∈ lineCells P Q, N < R.1 + R.2 ∧
      ¬ ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
        A ∉ lineCells P Q ∧ B ∉ lineCells P Q ∧ Precedes A R ∧ Precedes B R ∧
        T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 R A B

/-- The same escape from off-line secants on infinite nonaxial lattice lines. -/
def H2 : Prop :=
  ∀ (T : ℕ → ℕ → ℕ), IsTable T → ∀ P Q : ℕ × ℕ,
    P.1 ≠ Q.1 → P.2 ≠ Q.2 → (lineCells P Q).Infinite →
    ∀ v : ℕ, 1 ≤ v → {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}.Subsingleton →
    ∀ N : ℕ, ∃ R ∈ lineCells P Q, N < R.1 + R.2 ∧
      ¬ ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
        A ∉ lineCells P Q ∧ B ∉ lineCells P Q ∧ Precedes A R ∧ Precedes B R ∧
        T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 R A B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284486.main := by
  classical
  intro haxis hnonaxis T hT P Q _ _ hPQ hinf v hv
  obtain ⟨C, hC, hCv⟩ := hv
  have hvpos : 1 ≤ v := hCv ▸ (chosen_available hT hC).1
  let S := {R | R ∈ lineCells P Q ∧ T R.1 R.2 = v}
  change S.ncard = 2
  have hbound : S.Finite ∧ S.ncard ≤ 2 := line_color_bound hT hPQ v
  obtain ⟨hSfinite, hSle⟩ := hbound
  by_contra hneq
  have hSsub : S.Subsingleton := (Set.ncard_le_one hSfinite).mp (by omega)
  let U := {R | R ∈ lineCells P Q ∧ T R.1 R.2 ≤ v}
  have hU : U.Finite := by
    refine ((Set.finite_Iic v).biUnion (t := fun w =>
      {R | R ∈ lineCells P Q ∧ T R.1 R.2 = w}) (fun w _ =>
        (line_color_bound hT hPQ w).1)).subset ?_
    intro R hR
    exact Set.mem_iUnion₂.mpr ⟨T R.1 R.2, hR.2, hR.1, rfl⟩
  obtain ⟨N, hN⟩ := (hU.image (fun R => R.1 + R.2)).bddAbove
  have escape : ∃ R ∈ lineCells P Q, N < R.1 + R.2 ∧
      ¬ ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
        A ∉ lineCells P Q ∧ B ∉ lineCells P Q ∧ Precedes A R ∧ Precedes B R ∧
        T A.1 A.2 = v ∧ T B.1 B.2 = v ∧ Collinear3 R A B := by
    by_cases h : P.1 = Q.1 ∨ P.2 = Q.2
    · exact haxis T hT P Q hPQ h hinf v hvpos hSsub N
    · exact hnonaxis T hT P Q (fun he => h (Or.inl he)) (fun he => h (Or.inr he))
        hinf v hvpos hSsub N
  obtain ⟨R, hR, hRN, hfree⟩ := escape
  have hunblocked : ¬ ∃ A B : ℕ × ℕ, A ≠ B ∧ IsCell A ∧ IsCell B ∧
      Precedes A R ∧ Precedes B R ∧ T A.1 A.2 = v ∧ T B.1 B.2 = v ∧
      Collinear3 R A B := by
    rintro ⟨A, B, hAB, hA, hB, hAR, hBR, hAv, hBv, hcol⟩
    have off_line {X Y : ℕ × ℕ} (hXY : X ≠ Y) (hXR : Precedes X R) (hY : IsCell Y)
        (hXv : T X.1 X.2 = v) (hYv : T Y.1 Y.2 = v)
        (hcol : Collinear3 R X Y) : X ∉ lineCells P Q := by
      intro hX
      have hY' : Y ∈ lineCells P Q :=
        ⟨hY, (line_rebase hPQ (precedes_ne hXR).symm hR.2 hX.2).mp hcol⟩
      exact hXY (hSsub ⟨hX, hXv⟩ ⟨hY', hYv⟩)
    have hflip : Collinear3 R B A := by
      unfold Collinear3 at *
      linear_combination -hcol
    exact hfree ⟨A, B, hAB, hA, hB, off_line hAB hAR hB hAv hBv hcol,
      off_line hAB.symm hBR hA hBv hAv hflip, hAR, hBR, hAv, hBv, hcol⟩
  have hvalue : T R.1 R.2 ≤ v := by
    rw [hT R hR.1]
    exact csInf_le' ⟨hvpos, hunblocked⟩
  exact hRN.not_ge (hN ⟨R, ⟨hR, hvalue⟩, rfl⟩)

end OMA.R_oeis_a284486_R1
