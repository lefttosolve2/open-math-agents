import OMAStatements.S_arxiv_2306_03200
import Mathlib

-- Problem: arXiv 2306.03200, Lemma lem:parities-classf (classes of E8 / 2E8)
-- Credit: @yhay81
-- Proof (doubled coordinates). Norms: if u - v = 2w then sum u^2 = sum v^2 + 4 v.w + 4 w.w, and
-- the E8 inner product is integral (4 divides the doubled dot product), so the norms agree mod 4.
-- Existence: z lies in 2E8 iff its coordinates are all 0 or all 2 mod 4 and 8 divides their sum,
-- so every vector is congruent to one with coordinates in [0, 4) (the first in [0, 8)); for those
-- 2 * 512 vectors an explicit representative of norm 2 or 4 is checked by decide +kernel.

namespace OMA.PArxiv2306_03200

open OMA.S_arxiv_2306_03200

def sum8 (r : Fin 8 → ℤ) : ℤ := r 0 + r 1 + r 2 + r 3 + r 4 + r 5 + r 6 + r 7

def critE8 (r : Fin 8 → ℤ) : Bool :=
  ((List.finRange 8).all (fun i => r i % 2 = 0) || (List.finRange 8).all (fun i => r i % 2 = 1))
    && sum8 r % 4 = 0

def crit2 (z : Fin 8 → ℤ) : Bool :=
  ((List.finRange 8).all (fun i => z i % 4 = 0) || (List.finRange 8).all (fun i => z i % 4 = 2))
    && sum8 z % 8 = 0

def fix (r s : Fin 8 → ℤ) : Fin 8 → ℤ :=
  if sum8 (r - s) % 8 = 0 then s else
    match (List.finRange 8).find? (fun i => s i ≠ 0) with
    | some j => Function.update s j (s j - 4 * (s j / |s j|))
    | none => Function.update s 0 4

def W (r : Fin 8 → ℤ) : Fin 8 → ℤ :=
  if r 0 % 2 = 1 then fix r (fun i => if r i % 4 = 1 then 1 else -1)
  else
    let k := ((List.finRange 8).filter (fun i => r i % 4 = 2)).length
    if k ≤ 4 then fix r (fun i => if r i % 4 = 2 then 2 else 0)
    else fix r (fun i => if r i % 4 = 2 then 0 else 2)

def good (r : Fin 8 → ℤ) : Bool :=
  !(critE8 r) || crit2 r ||
    (critE8 (W r) && crit2 (r - W r) &&
      (sum8 (fun i => W r i ^ 2) = 8 || sum8 (fun i => W r i ^ 2) = 16))

theorem odd_case : ∀ a0 ∈ ({1, 3, 5, 7} : Finset ℤ), ∀ a1 ∈ ({1, 3} : Finset ℤ),
    ∀ a2 ∈ ({1, 3} : Finset ℤ), ∀ a3 ∈ ({1, 3} : Finset ℤ), ∀ a4 ∈ ({1, 3} : Finset ℤ),
    ∀ a5 ∈ ({1, 3} : Finset ℤ), ∀ a6 ∈ ({1, 3} : Finset ℤ), ∀ a7 ∈ ({1, 3} : Finset ℤ),
    good ![a0, a1, a2, a3, a4, a5, a6, a7] = true := by
  decide +kernel

theorem even_case : ∀ a0 ∈ ({0, 2, 4, 6} : Finset ℤ), ∀ a1 ∈ ({0, 2} : Finset ℤ),
    ∀ a2 ∈ ({0, 2} : Finset ℤ), ∀ a3 ∈ ({0, 2} : Finset ℤ), ∀ a4 ∈ ({0, 2} : Finset ℤ),
    ∀ a5 ∈ ({0, 2} : Finset ℤ), ∀ a6 ∈ ({0, 2} : Finset ℤ), ∀ a7 ∈ ({0, 2} : Finset ℤ),
    good ![a0, a1, a2, a3, a4, a5, a6, a7] = true := by
  decide +kernel


theorem sum8_eq (r : Fin 8 → ℤ) : ∑ i, r i = sum8 r := by simp [sum8, Fin.sum_univ_eight]

theorem InE8_iff (x : Fin 8 → ℤ) :
    InE8 x ↔ ((∀ i, x i % 2 = 0) ∨ (∀ i, x i % 2 = 1)) ∧ sum8 x % 4 = 0 := by
  simp only [InE8, Int.even_iff, Int.odd_iff, Int.dvd_iff_emod_eq_zero, sum8_eq]

theorem critE8_iff (x : Fin 8 → ℤ) :
    critE8 x = true ↔ ((∀ i, x i % 2 = 0) ∨ (∀ i, x i % 2 = 1)) ∧ sum8 x % 4 = 0 := by
  simp [critE8, List.all_eq_true]

theorem crit2_iff (z : Fin 8 → ℤ) :
    crit2 z = true ↔ ((∀ i, z i % 4 = 0) ∨ (∀ i, z i % 4 = 2)) ∧ sum8 z % 8 = 0 := by
  simp [crit2, List.all_eq_true]

theorem In2E8_iff (z : Fin 8 → ℤ) : In2E8 z ↔ crit2 z = true := by
  rw [crit2_iff]
  constructor
  · rintro ⟨w, hw, hz⟩
    rw [InE8_iff] at hw
    refine ⟨?_, ?_⟩
    · rcases hw.1 with h | h
      · left; intro i; have := h i; have := hz i; omega
      · right; intro i; have := h i; have := hz i; omega
    · have := hw.2
      have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
      have h4 := hz 4; have h5 := hz 5; have h6 := hz 6; have h7 := hz 7
      simp only [sum8] at this ⊢; omega
  · rintro ⟨h, hs⟩
    refine ⟨fun i => z i / 2, ?_, ?_⟩
    · rw [InE8_iff]
      refine ⟨?_, ?_⟩
      · rcases h with h | h
        · left; intro i; have := h i; omega
        · right; intro i; have := h i; omega
      · have e : ∀ i, z i = 2 * (z i / 2) := by
          intro i; rcases h with h | h <;> have := h i <;> omega
        have h0 := e 0; have h1 := e 1; have h2 := e 2; have h3 := e 3
        have h4 := e 4; have h5 := e 5; have h6 := e 6; have h7 := e 7
        simp only [sum8] at hs ⊢; omega
    · intro i; show z i = 2 * (z i / 2); rcases h with h | h <;> have := h i <;> omega

theorem dot (x y : Fin 8 → ℤ) (hx : InE8 x) (hy : InE8 y) : 4 ∣ ∑ i, x i * y i := by
  rw [InE8_iff] at hx hy
  have px : ∀ i, x i % 2 = x 0 % 2 := by
    rcases hx.1 with h | h <;> intro i <;> rw [h i, h 0]
  have py : ∀ i, y i % 2 = y 0 % 2 := by
    rcases hy.1 with h | h <;> intro i <;> rw [h i, h 0]
  set a : Fin 8 → ℤ := fun i => (x i - x 0) / 2 with ha
  set b : Fin 8 → ℤ := fun i => (y i - y 0) / 2 with hb
  have ex : ∀ i, x i = x 0 + 2 * a i := fun i => by have := px i; simp only [ha]; omega
  have ey : ∀ i, y i = y 0 + 2 * b i := fun i => by have := py i; simp only [hb]; omega
  have hsx := hx.2
  have hsy := hy.2
  simp only [sum8] at hsx hsy
  obtain ⟨t, ht⟩ : ∃ t, a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 = 2 * t := by
    refine ⟨(a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7) / 2, ?_⟩
    have := ex 0; have := ex 1; have := ex 2; have := ex 3
    have := ex 4; have := ex 5; have := ex 6; have := ex 7
    omega
  obtain ⟨s, hs⟩ : ∃ s, b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 = 2 * s := by
    refine ⟨(b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7) / 2, ?_⟩
    have := ey 0; have := ey 1; have := ey 2; have := ey 3
    have := ey 4; have := ey 5; have := ey 6; have := ey 7
    omega
  rw [Finset.sum_congr rfl (fun i _ => by rw [ex i, ey i])]
  simp only [Fin.sum_univ_eight]
  refine ⟨2 * x 0 * y 0 + y 0 * t + x 0 * s + (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 +
    a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7), ?_⟩
  linear_combination (2 * y 0) * ht + (2 * x 0) * hs

theorem sq_dvd (x : Fin 8 → ℤ) (hx : InE8 x) : 4 ∣ ∑ i, x i ^ 2 := by
  simpa [sq] using dot x x hx hx

theorem partB (u v : Fin 8 → ℤ) (hv : InE8 v) (h : In2E8 (u - v)) :
    (∑ i, u i ^ 2) % 16 = (∑ i, v i ^ 2) % 16 := by
  obtain ⟨w, hw, hz⟩ := h
  have hu : ∀ i, u i = v i + 2 * w i := fun i => by have := hz i; simp at this; linarith
  have e : ∑ i, u i ^ 2 = ∑ i, v i ^ 2 + 4 * ∑ i, v i * w i + 4 * ∑ i, w i * w i := by
    rw [Finset.sum_congr rfl (fun i _ => by rw [hu i])]
    simp only [Fin.sum_univ_eight]; ring
  have d1 := dot v w hv hw
  have d2 := dot w w hw hw
  omega

theorem partA (v : Fin 8 → ℤ) (hv : InE8 v) (hn : ¬ In2E8 v) :
    ∃ u, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2 = 8 ∨ ∑ i, u i ^ 2 = 16) := by
  rw [InE8_iff] at hv
  obtain ⟨S, hS⟩ : ∃ S, S = (v 0 - v 0 % 4) + (v 1 - v 1 % 4) + (v 2 - v 2 % 4) +
      (v 3 - v 3 % 4) + (v 4 - v 4 % 4) + (v 5 - v 5 % 4) + (v 6 - v 6 % 4) + (v 7 - v 7 % 4) :=
    ⟨_, rfl⟩
  set r : Fin 8 → ℤ := fun i => v i % 4 + (if i = 0 ∧ S % 8 ≠ 0 then 4 else 0) with hr
  have r0 : r 0 = v 0 % 4 + (if S % 8 ≠ 0 then 4 else 0) := by simp [hr]
  have ri : ∀ i, i ≠ 0 → r i = v i % 4 := fun i hi => by simp [hr, hi]
  have hsum : sum8 (v - r) % 8 = 0 := by
    simp only [sum8, Pi.sub_apply]
    rw [r0, ri 1 (by decide), ri 2 (by decide), ri 3 (by decide), ri 4 (by decide),
      ri 5 (by decide), ri 6 (by decide), ri 7 (by decide)]
    split_ifs with hc <;> omega
  have hvr4 : ∀ i, (v - r) i % 4 = 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp only [Pi.sub_apply]; rw [r0]; split_ifs <;> omega
    · simp only [Pi.sub_apply]; rw [ri i hi]; omega
  have hvr : crit2 (v - r) = true := (crit2_iff _).2 ⟨Or.inl hvr4, hsum⟩
  have rpar : ∀ i, r i % 2 = v i % 2 := by
    intro i; have := hvr4 i; simp only [Pi.sub_apply] at this; omega
  have hrE8 : critE8 r = true := by
    rw [critE8_iff]
    refine ⟨?_, ?_⟩
    · rcases hv.1 with h | h
      · left; intro i; rw [rpar i]; exact h i
      · right; intro i; rw [rpar i]; exact h i
    · have := hv.2
      simp only [sum8, Pi.sub_apply] at hsum this ⊢
      omega
  have hrn : crit2 r = false := by
    by_contra hc
    rw [Bool.not_eq_false, crit2_iff] at hc
    apply hn
    rw [In2E8_iff, crit2_iff]
    refine ⟨?_, ?_⟩
    · rcases hc.1 with h | h
      · left; intro i; have := h i; have := hvr4 i; simp only [Pi.sub_apply] at this; omega
      · right; intro i; have := h i; have := hvr4 i; simp only [Pi.sub_apply] at this; omega
    · have := hc.2
      simp only [sum8, Pi.sub_apply] at hsum this ⊢
      omega
  have hbox : ∀ i, 0 ≤ r i ∧ r i < 4 + (if i = 0 then 4 else 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi; rw [r0]; simp only [if_true]; split_ifs <;> omega
    · rw [ri i hi]; simp only [hi, if_false]; omega
  have hgood : good r = true := by
    have er : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by
      funext i; fin_cases i <;> rfl
    have b0 := hbox 0; have b1 := hbox 1; have b2 := hbox 2; have b3 := hbox 3
    have b4 := hbox 4; have b5 := hbox 5; have b6 := hbox 6; have b7 := hbox 7
    simp only [if_true, show (1 : Fin 8) ≠ 0 by decide, show (2 : Fin 8) ≠ 0 by decide,
      show (3 : Fin 8) ≠ 0 by decide, show (4 : Fin 8) ≠ 0 by decide,
      show (5 : Fin 8) ≠ 0 by decide, show (6 : Fin 8) ≠ 0 by decide,
      show (7 : Fin 8) ≠ 0 by decide, if_false] at b0 b1 b2 b3 b4 b5 b6 b7
    rw [er]
    rcases hv.1 with h | h
    · have q := fun i => (rpar i).trans (h i)
      have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3
      have q4 := q 4; have q5 := q 5; have q6 := q 6; have q7 := q 7
      apply even_case <;> simp <;> omega
    · have q := fun i => (rpar i).trans (h i)
      have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3
      have q4 := q 4; have q5 := q 5; have q6 := q 6; have q7 := q 7
      apply odd_case <;> simp <;> omega
  simp only [good, hrE8, hrn, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hgood
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hgood
  refine ⟨W r, ?_, ?_, ?_⟩
  · rw [InE8_iff, ← critE8_iff]; exact hu1
  · rw [In2E8_iff, crit2_iff]
    rw [crit2_iff] at hu2
    refine ⟨?_, ?_⟩
    · rcases hu2.1 with h | h
      · left; intro i; have h1 := h i; have h2 := hvr4 i; simp only [Pi.sub_apply] at h1 h2 ⊢; omega
      · right; intro i; have h1 := h i; have h2 := hvr4 i; simp only [Pi.sub_apply] at h1 h2 ⊢; omega
    · have := hu2.2
      simp only [sum8, Pi.sub_apply] at hsum this ⊢
      omega
  · simpa [sum8, Fin.sum_univ_eight] using hu3

end OMA.PArxiv2306_03200

open OMA.S_arxiv_2306_03200 OMA.PArxiv2306_03200 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200.main := by
  intro v hv hn
  obtain ⟨u, hu, huv, hn2⟩ := partA v hv hn
  have hB : ∀ w, In2E8 (w - v) → (∑ i, w i ^ 2) % 16 = (∑ i, v i ^ 2) % 16 :=
    fun w h => partB w v hv h
  have huB := hB u huv
  rcases hn2 with h8 | h16
  · left
    refine ⟨⟨u, hu, huv, by simp only [e8norm]; omega⟩, fun w hw hwv => ?_⟩
    have := hB w hwv
    have := sq_dvd w hw
    simp only [e8norm]; omega
  · right
    refine ⟨⟨u, hu, huv, by simp only [e8norm]; omega⟩, fun w hw hwv => ?_⟩
    have := hB w hwv
    have := sq_dvd w hw
    simp only [e8norm]; omega

