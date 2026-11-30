import FormalConjectures.ErdosProblems.«1070»

/-! Disjoint horizontal translates of the 7-vertex Moser spindle (`α = 2`) give `f(7m) ≤ 2m`. -/

open SimpleGraph Finset

private noncomputable def sx : Fin 7 → ℝ :=
  ![0, √3, √3 / 2, √3 / 2, 5 * √3 / 6, (5 * √3 - √11) / 12, (5 * √3 + √11) / 12]

private noncomputable def sy : Fin 7 → ℝ :=
  ![0, 0, 1 / 2, -1 / 2, √3 * √11 / 6, (√3 * √11 + 5) / 12, (√3 * √11 - 5) / 12]

private def E (a b : Fin 7) : Bool :=
  let L : List (ℕ × ℕ) :=
    [(0,2),(0,3),(2,3),(1,2),(1,3),(0,5),(0,6),(5,6),(4,5),(4,6),(1,4)]
  L.contains (a.1, b.1) || L.contains (b.1, a.1)

private noncomputable def pt (i : ℕ) (j : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sx j + 10 * i, sy j]

private lemma il : ∀ S : Finset (Fin 7), (∀ a ∈ S, ∀ b ∈ S, E a b = false) → S.card ≤ 2 := by
  decide +kernel

private lemma es (a b : Fin 7) (h : E a b = true) : (sx a - sx b) ^ 2 + (sy a - sy b) ^ 2 = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h33 : √3 ^ 2 * √11 ^ 2 = 33 := by rw [h3, h11]; norm_num
  fin_cases a <;> fin_cases b <;>
    first | (exfalso; revert h; decide) | (norm_num [sx, sy]; done) |
      (simp [sx, sy] <;> ring_nf <;> nlinarith [h3, h11, h33])

theorem OMA.solution : type_of% @Erdos1070.erdos_1070.variants.moser_spindle := by
  classical
  intro m
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have p3 := Real.sqrt_nonneg 3; have p11 := Real.sqrt_nonneg 11
  have b3 : 1.73 < √3 ∧ √3 < 1.74 := ⟨by nlinarith, by nlinarith⟩
  have b11 : 3.31 < √11 ∧ √11 < 3.32 := ⟨by nlinarith, by nlinarith⟩
  have sb (j : Fin 7) : 0 ≤ sx j ∧ sx j ≤ 2 := by
    fin_cases j <;> constructor <;> simp [sx] <;> linarith
  have hφ : Function.Injective (fun p : Fin m × Fin 7 => pt p.1 p.2) := by
    rintro ⟨i, a⟩ ⟨i', b⟩ h
    have h0 : sx a + 10 * (i.1 : ℝ) = sx b + 10 * (i'.1 : ℝ) := by
      simpa [pt] using congrArg (· 0) h
    have h1 : sy a = sy b := by simpa [pt] using congrArg (· 1) h
    have := sb a; have := sb b
    have hi : i = i' := Fin.ext (by
      have : (i.1 : ℕ) < i'.1 + 1 := by exact_mod_cast (by linarith : (i.1 : ℝ) < i'.1 + 1)
      have : (i'.1 : ℕ) < i.1 + 1 := by exact_mod_cast (by linarith : (i'.1 : ℝ) < i.1 + 1)
      omega)
    subst hi
    have hab : a = b := by
      fin_cases a <;> fin_cases b <;> simp [sx, sy] at h0 h1 ⊢ <;> linarith
    exact Prod.ext rfl hab
  let X : Finset (EuclideanSpace ℝ (Fin 2)) := univ.image fun p : Fin m × Fin 7 => pt p.1 p.2
  have hf := Erdos1070.f_le X
  rw [show X.card = 7 * m by rw [card_image_of_injective _ hφ]; simp [mul_comm]] at hf
  refine hf.trans ?_
  obtain ⟨s, hs⟩ := (UnitDistancePlaneGraph (X : Set (EuclideanSpace ℝ (Fin 2)))).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  let sv := s.image Subtype.val
  let S (i : Fin m) : Finset (Fin 7) := univ.filter fun j => pt i j ∈ sv
  have hS (i : Fin m) : (S i).card ≤ 2 := il (S i) fun a ha b hb => by
    by_contra hE
    have hE' : E a b = true := by simpa using hE
    have hab : a ≠ b := by rintro rfl; exact (by decide : ∀ x, E x x ≠ true) a hE'
    obtain ⟨va, hva, hva'⟩ := mem_image.1 (mem_filter.1 ha).2
    obtain ⟨vb, hvb, hvb'⟩ := mem_image.1 (mem_filter.1 hb).2
    refine hs.isIndepSet hva hvb (fun h => hab (Prod.mk.inj (hφ (hva'.symm.trans
      ((congrArg Subtype.val h).trans hvb')))).2) ?_
    show dist (va : EuclideanSpace ℝ (Fin 2)) vb = 1
    rw [hva', hvb', EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs]
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (sx a + 10 * i.1 - (sx b + 10 * i.1)) ^ 2 + (sy a - sy b) ^ 2 =
      (sx a - sx b) ^ 2 + (sy a - sy b) ^ 2 by ring, es a b hE', Real.sqrt_one]
  calc s.card = sv.card := (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (univ.biUnion fun i : Fin m => (S i).image (pt i)).card := card_le_card fun x hx => by
      obtain ⟨v, -, rfl⟩ := mem_image.1 hx
      obtain ⟨⟨i, j⟩, -, hij⟩ := mem_image.1 (mem_coe.1 v.2)
      exact mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hij ▸ hx⟩, hij⟩⟩
    _ ≤ ∑ i : Fin m, ((S i).image (pt i)).card := card_biUnion_le
    _ ≤ ∑ i : Fin m, (S i).card := sum_le_sum fun i _ => card_image_le
    _ ≤ ∑ _i : Fin m, 2 := sum_le_sum fun i _ => hS i
    _ = 2 * m := by simp [mul_comm]
