import OMAStatements.S_mo_126440

/-!
# Alon-Boppana Lower Bound for Regular Digraphs (MO 126440)

Proves `OMA.S_mo_126440.main`: for every `d ≥ 2`, `Λ(d) ≥ 2 * √(d - 1)`.
-/

namespace OMA.P_mo_126440

open scoped BigOperators
open OMA.S_mo_126440

section Algebra

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i, ∑ j ∈ s, (f i - f j) ^ 2 =
      (s.card : ℝ) * f i ^ 2 - (2 * f i) * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i => by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : ∑ i ∈ s, ((s.card : ℝ) * f i ^ 2 - (2 * f i) * (∑ j ∈ s, f j) +
        ∑ j ∈ s, f j ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  simp_rw [h1] at h
  rw [h2] at h
  linarith

private lemma sum_mul_sq_le_sq_mul_sq {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 =
      f i ^ 2 * (∑ j ∈ s, g j ^ 2) - (2 * f i * g i) * (∑ j ∈ s, f j * g j) +
        g i ^ 2 * (∑ j ∈ s, f j ^ 2) := fun i => by
    have hterm : ∀ j, (f i * g j - f j * g i) ^ 2 =
        f i ^ 2 * g j ^ 2 - (2 * f i * g i) * (f j * g j) + g i ^ 2 * f j ^ 2 := fun j => by
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 : ∑ i ∈ s, (f i ^ 2 * (∑ j ∈ s, g j ^ 2) - (2 * f i * g i) * (∑ j ∈ s, f j * g j) +
        g i ^ 2 * (∑ j ∈ s, f j ^ 2)) =
      2 * ((∑ i ∈ s, f i ^ 2) * (∑ j ∈ s, g j ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have htwo : ∑ i ∈ s, 2 * f i * g i = 2 * ∑ i ∈ s, f i * g i := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
    rw [htwo]
    ring
  simp_rw [h1] at h
  rw [h2] at h
  linarith

private lemma sum_sq_pos_of_ne_zero {m : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) :
    0 < ∑ v : Fin m, x v ^ 2 := by
  have hne : ∃ v : Fin m, x v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx (funext h)
  obtain ⟨v0, hv0⟩ := hne
  exact Finset.sum_pos' (fun v _ => sq_nonneg (x v)) ⟨v0, Finset.mem_univ v0, sq_pos_of_ne_zero hv0⟩

end Algebra

section BddAbove

private lemma rayleighQuotient_le_d {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (x : Fin m → ℝ) :
    rayleighQuotient E x ≤ (d : ℝ) := by
  dsimp [rayleighQuotient]
  have hrow : ∀ u : Fin m,
      (∑ v : Fin m, if E u v then x v else 0) ^ 2 ≤
        (d : ℝ) * ∑ v : Fin m, if E u v then x v ^ 2 else 0 := by
    intro u
    let s : Finset (Fin m) := Finset.univ.filter (fun v => E u v = true)
    have hcard : s.card = d := by
      rw [Finset.card_filter]
      exact hout u
    have hs1 : ∑ v : Fin m, (if E u v then x v else 0) = ∑ v ∈ s, x v := by
      rw [Finset.sum_filter]
    have hs2 : ∑ v : Fin m, (if E u v then x v ^ 2 else 0) = ∑ v ∈ s, x v ^ 2 := by
      rw [Finset.sum_filter]
    rw [hs1, hs2, ← hcard]
    exact sq_sum_le_card_mul_sum_sq s x
  have hsum : ∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2 ≤
      (d : ℝ) ^ 2 * ∑ v : Fin m, x v ^ 2 := by
    calc
      ∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2
          ≤ ∑ u : Fin m, (d : ℝ) * ∑ v : Fin m, (if E u v then x v ^ 2 else 0) :=
            Finset.sum_le_sum fun u _ => hrow u
      _ = (d : ℝ) * ∑ u : Fin m, ∑ v : Fin m, (if E u v then x v ^ 2 else 0) := by
            rw [← Finset.mul_sum]
      _ = (d : ℝ) * ∑ v : Fin m, ∑ u : Fin m, (if E u v then x v ^ 2 else 0) := by
            rw [Finset.sum_comm]
      _ = (d : ℝ) * ∑ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℝ) else 0) * x v ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            cases E u v <;> simp
      _ = (d : ℝ) ^ 2 * ∑ v : Fin m, x v ^ 2 := by
            have hcol : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℝ) else 0) = (d : ℝ) := by
              intro v
              have h := congrArg (fun n : ℕ => (n : ℝ)) (hin v)
              simpa [Nat.cast_sum] using h
            simp_rw [hcol, ← Finset.mul_sum]
            ring
  have hsq : Real.sqrt (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2) ≤
      (d : ℝ) * Real.sqrt (∑ v : Fin m, x v ^ 2) := by
    calc
      Real.sqrt (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2)
          ≤ Real.sqrt ((d : ℝ) ^ 2 * ∑ v : Fin m, x v ^ 2) := Real.sqrt_le_sqrt hsum
      _ = (d : ℝ) * Real.sqrt (∑ v : Fin m, x v ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg d)]
  by_cases hx : Real.sqrt (∑ v : Fin m, x v ^ 2) = 0
  · simp [hx]
  · have hpos : 0 < Real.sqrt (∑ v : Fin m, x v ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
    exact (div_le_iff₀ hpos).2 hsq

private lemma spectralLambda_bddAbove {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d) :
    BddAbove { r : ℝ | ∃ x : Fin m → ℝ, (∑ v : Fin m, x v = 0) ∧ x ≠ 0 ∧ r = rayleighQuotient E x } :=
  ⟨(d : ℝ), by rintro r ⟨x, _, _, rfl⟩; exact rayleighQuotient_le_d E hout hin x⟩

end BddAbove

section Bipartite

private def biAdj {m : ℕ} (E : Fin m → Fin m → Bool) :
    (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Bool
  | .inl u, .inr v => E u v
  | .inr v, .inl u => E u v
  | _, _ => false

private lemma biAdj_symm {m : ℕ} (E : Fin m → Fin m → Bool) (x y : Fin m ⊕ Fin m) :
    biAdj E x y = biAdj E y x := by
  cases x <;> cases y <;> simp [biAdj]

private lemma biAdj_irrefl {m : ℕ} (E : Fin m → Fin m → Bool) (x : Fin m ⊕ Fin m) :
    biAdj E x x = false := by
  cases x <;> simp [biAdj]

private def nbrs {m : ℕ} (E : Fin m → Fin m → Bool) (w : Fin m ⊕ Fin m) :
    Finset (Fin m ⊕ Fin m) :=
  Finset.univ.filter (fun y => biAdj E w y = true)

private lemma mem_nbrs_iff {m : ℕ} (E : Fin m → Fin m → Bool) (x y : Fin m ⊕ Fin m) :
    y ∈ nbrs E x ↔ biAdj E x y = true := by
  simp [nbrs]

private lemma mem_nbrs_symm {m : ℕ} (E : Fin m → Fin m → Bool) {x y : Fin m ⊕ Fin m} :
    y ∈ nbrs E x ↔ x ∈ nbrs E y := by
  simp [nbrs, biAdj_symm]

private lemma mem_nbrs_ne {m : ℕ} (E : Fin m → Fin m → Bool) {x y : Fin m ⊕ Fin m}
    (hy : y ∈ nbrs E x) : y ≠ x := by
  intro h
  subst h
  simp [nbrs, biAdj_irrefl] at hy

private lemma nbrs_card {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (w : Fin m ⊕ Fin m) :
    (nbrs E w).card = d := by
  rw [nbrs, Finset.card_filter, Fintype.sum_sum_type]
  cases w with
  | inl u =>
    have h0 : ∑ x : Fin m, (if biAdj E (.inl u) (.inl x) = true then 1 else 0) = 0 := by
      simp [biAdj]
    rw [h0, zero_add, ← hout u]
    refine Finset.sum_congr rfl fun v _ => by by_cases h : E u v = true <;> simp [biAdj, h]
  | inr v =>
    have h0 : ∑ x : Fin m, (if biAdj E (.inr v) (.inr x) = true then 1 else 0) = 0 := by
      simp [biAdj]
    rw [h0, add_zero, ← hin v]
    refine Finset.sum_congr rfl fun u _ => by by_cases h : E u v = true <;> simp [biAdj, h]

private lemma bipartite_quad_eq {m : ℕ} (E : Fin m → Fin m → Bool) (z : (Fin m ⊕ Fin m) → ℝ) :
    ∑ w : Fin m ⊕ Fin m, z w * ∑ y ∈ nbrs E w, z y =
      2 * ∑ u : Fin m, z (.inl u) * ∑ v : Fin m, (if E u v then z (.inr v) else 0) := by
  rw [Fintype.sum_sum_type]
  have hL : ∑ u : Fin m, z (.inl u) * ∑ y ∈ nbrs E (.inl u), z y =
      ∑ u : Fin m, z (.inl u) * ∑ v : Fin m, (if E u v then z (.inr v) else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    rw [nbrs, Finset.sum_filter, Fintype.sum_sum_type]
    have hz : ∑ x : Fin m, (if biAdj E (.inl u) (.inl x) = true then z (.inl x) else 0) = 0 := by
      simp [biAdj]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun v _ => by by_cases h : E u v = true <;> simp [biAdj, h]
  have hR : ∑ v : Fin m, z (.inr v) * ∑ y ∈ nbrs E (.inr v), z y =
      ∑ u : Fin m, z (.inl u) * ∑ v : Fin m, (if E u v then z (.inr v) else 0) := by
    have h1 : ∀ v : Fin m, ∑ y ∈ nbrs E (.inr v), z y =
        ∑ u : Fin m, (if E u v then z (.inl u) else 0) := by
      intro v
      rw [nbrs, Finset.sum_filter, Fintype.sum_sum_type]
      have hz : ∑ x : Fin m, (if biAdj E (.inr v) (.inr x) = true then z (.inr x) else 0) = 0 := by
        simp [biAdj]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun u _ => by by_cases h : E u v = true <;> simp [biAdj, h]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : E u v = true <;> simp [h, mul_comm]
  rw [hL, hR]
  ring

private lemma rayleigh_bipartite_bound {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hm : 1 ≤ m)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    {μ : ℝ} (hμ : 0 < μ)
    (z : (Fin m ⊕ Fin m) → ℝ)
    (hz_orth : ∑ w : Fin m ⊕ Fin m, z w = 0)
    (hz_pos : 0 < ∑ w : Fin m ⊕ Fin m, z w ^ 2)
    (hz_ray : μ * (∑ w : Fin m ⊕ Fin m, z w ^ 2) ≤
      ∑ w : Fin m ⊕ Fin m, z w * ∑ y ∈ nbrs E w, z y) :
    μ ≤ spectralLambda E := by
  let zL : Fin m → ℝ := fun u => z (.inl u)
  let zR : Fin m → ℝ := fun v => z (.inr v)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let α : ℝ := (∑ u : Fin m, zL u) / (m : ℝ)
  let xL : Fin m → ℝ := fun u => zL u - α
  let xR : Fin m → ℝ := fun v => zR v + α
  have hsum_split : ∑ u : Fin m, zL u + ∑ v : Fin m, zR v = 0 := by
    simpa [zL, zR, Fintype.sum_sum_type] using hz_orth
  have hxL_orth : ∑ u : Fin m, xL u = 0 := by
    simp only [xL, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, α]
    field_simp [hm_pos.ne']
    ring
  have hxR_orth : ∑ v : Fin m, xR v = 0 := by
    simp only [xR, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, α]
    have hα : (m : ℝ) * ((∑ u : Fin m, zL u) / (m : ℝ)) = ∑ u : Fin m, zL u := by
      field_simp [hm_pos.ne']
    linarith [hα, hsum_split]
  have hzL_sq : ∑ u : Fin m, zL u ^ 2 = (m : ℝ) * α ^ 2 + ∑ u : Fin m, xL u ^ 2 := by
    have h : ∀ u, zL u ^ 2 = xL u ^ 2 + 2 * α * xL u + α ^ 2 := fun u => by
      dsimp [xL]; ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hxL_orth, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hzR_sq : ∑ v : Fin m, zR v ^ 2 = (m : ℝ) * α ^ 2 + ∑ v : Fin m, xR v ^ 2 := by
    have h : ∀ v, zR v ^ 2 = xR v ^ 2 - 2 * α * xR v + α ^ 2 := fun v => by
      dsimp [xR]; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hxR_orth,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hz_sq_ge : ∑ u : Fin m, xL u ^ 2 + ∑ v : Fin m, xR v ^ 2 ≤
      ∑ w : Fin m ⊕ Fin m, z w ^ 2 := by
    rw [Fintype.sum_sum_type]
    change ∑ u : Fin m, zL u ^ 2 + ∑ v : Fin m, zR v ^ 2 ≥ _
    rw [hzL_sq, hzR_sq]
    linarith [mul_nonneg hm_pos.le (sq_nonneg α)]
  have hrow_xR : ∀ u : Fin m,
      (∑ v : Fin m, if E u v then zR v else 0) =
        (∑ v : Fin m, if E u v then xR v else 0) - (d : ℝ) * α := by
    intro u
    have hd : (∑ v : Fin m, if E u v then α else 0) = (d : ℝ) * α := by
      have h1 : ∀ v : Fin m, (if E u v then α else 0) = (if E u v then (1 : ℝ) else 0) * α :=
        fun v => by cases E u v <;> simp
      simp_rw [h1, ← Finset.sum_mul]
      have h2 := congrArg (fun n : ℕ => (n : ℝ)) (hout u)
      simp only [Nat.cast_sum] at h2
      have h2' : ∑ v : Fin m, (if E u v then (1 : ℝ) else 0) = (d : ℝ) := by
        simpa using h2
      rw [h2']
    have h3 : ∀ v : Fin m, (if E u v then zR v else 0) =
        (if E u v then xR v else 0) - (if E u v then α else 0) := by
      intro v
      cases E u v <;> simp [xR]
    simp_rw [h3, Finset.sum_sub_distrib, hd]
  have hcross_R : ∑ u : Fin m, α * (∑ v : Fin m, if E u v then xR v else 0) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcol : ∀ v : Fin m,
        ∑ u : Fin m, (if E u v then xR v else 0) = (d : ℝ) * xR v := by
      intro v
      have h1 : ∀ u : Fin m, (if E u v then xR v else 0) = (if E u v then (1 : ℝ) else 0) * xR v :=
        fun u => by cases E u v <;> simp
      simp_rw [h1, ← Finset.sum_mul]
      have h2 := congrArg (fun n : ℕ => (n : ℝ)) (hin v)
      have h2' : ∑ u : Fin m, (if E u v then (1 : ℝ) else 0) = (d : ℝ) := by
        simpa [Nat.cast_sum] using h2
      rw [h2']
    simp_rw [hcol, ← Finset.mul_sum, hxR_orth]
    ring
  have hquad_le : ∑ u : Fin m, zL u * ∑ v : Fin m, (if E u v then zR v else 0) ≤
      ∑ u : Fin m, xL u * ∑ v : Fin m, (if E u v then xR v else 0) := by
    have hexp : ∀ u : Fin m, zL u * ∑ v : Fin m, (if E u v then zR v else 0) =
        xL u * (∑ v : Fin m, if E u v then xR v else 0) +
          α * (∑ v : Fin m, if E u v then xR v else 0) -
          (d : ℝ) * α * xL u - (d : ℝ) * m * α ^ 2 / m := by
      intro u
      rw [hrow_xR u]
      have hzLu : zL u = xL u + α := by dsimp [xL]; ring
      rw [hzLu]
      field_simp [hm_pos.ne']
      ring
    have hexp' : ∑ u : Fin m, zL u * ∑ v : Fin m, (if E u v then zR v else 0) =
        ∑ u : Fin m, xL u * (∑ v : Fin m, if E u v then xR v else 0) - (d : ℝ) * m * α ^ 2 := by
      have h1 : ∀ u : Fin m, zL u * ∑ v : Fin m, (if E u v then zR v else 0) =
          xL u * (∑ v : Fin m, if E u v then xR v else 0) +
            α * (∑ v : Fin m, if E u v then xR v else 0) -
            (d : ℝ) * α * xL u - (d : ℝ) * α ^ 2 := by
        intro u
        rw [hrow_xR u]
        have hzLu : zL u = xL u + α := by dsimp [xL]; ring
        rw [hzLu]
        ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hxL_orth,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum, hcross_R]
      ring
    rw [hexp']
    have hnonneg : 0 ≤ (d : ℝ) * (m : ℝ) * α ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hm_pos.le) (sq_nonneg α)
    linarith
  have hbip := bipartite_quad_eq E z
  have hmain_ineq : μ * (∑ u : Fin m, xL u ^ 2 + ∑ v : Fin m, xR v ^ 2) ≤
      2 * ∑ u : Fin m, xL u * ∑ v : Fin m, (if E u v then xR v else 0) := by
    calc
      μ * (∑ u : Fin m, xL u ^ 2 + ∑ v : Fin m, xR v ^ 2)
          ≤ μ * (∑ w : Fin m ⊕ Fin m, z w ^ 2) := mul_le_mul_of_nonneg_left hz_sq_ge hμ.le
      _ ≤ ∑ w : Fin m ⊕ Fin m, z w * ∑ y ∈ nbrs E w, z y := hz_ray
      _ = 2 * ∑ u : Fin m, zL u * ∑ v : Fin m, (if E u v then zR v else 0) := by
            simpa [zL, zR] using hbip
      _ ≤ 2 * ∑ u : Fin m, xL u * ∑ v : Fin m, (if E u v then xR v else 0) :=
            mul_le_mul_of_nonneg_left hquad_le (by norm_num)
  have hpos_inner : 0 < 2 * ∑ u : Fin m, xL u * ∑ v : Fin m, (if E u v then xR v else 0) :=
    lt_of_lt_of_le (mul_pos hμ hz_pos) (le_trans hz_ray (by rw [hbip]; exact mul_le_mul_of_nonneg_left hquad_le (by norm_num)))
  have hxL_pos : 0 < ∑ u : Fin m, xL u ^ 2 := by
    by_contra hle
    push_neg at hle
    have h0 : ∑ u : Fin m, xL u ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hx0 : ∀ u, xL u = 0 := fun u => by
      have hu : xL u ^ 2 ≤ 0 := by
        simpa [h0] using Finset.single_le_sum (fun a _ => sq_nonneg (xL a)) (Finset.mem_univ u)
      exact sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _))
    simp [hx0] at hpos_inner
  have hxR_pos : 0 < ∑ v : Fin m, xR v ^ 2 := by
    by_contra hle
    push_neg at hle
    have h0 : ∑ v : Fin m, xR v ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hx0 : ∀ v, xR v = 0 := fun v => by
      have hv : xR v ^ 2 ≤ 0 := by
        simpa [h0] using Finset.single_le_sum (fun a _ => sq_nonneg (xR a)) (Finset.mem_univ v)
      exact sq_eq_zero_iff.mp (le_antisymm hv (sq_nonneg _))
    simp [hx0] at hpos_inner
  let A_xR : Fin m → ℝ := fun u => ∑ v : Fin m, if E u v then xR v else 0
  have hcs : ∑ u : Fin m, xL u * A_xR u ≤
      Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ u : Fin m, A_xR u ^ 2) := by
    have h1 := sum_mul_sq_le_sq_mul_sq Finset.univ xL A_xR
    calc
      ∑ u : Fin m, xL u * A_xR u
          ≤ Real.sqrt ((∑ u : Fin m, xL u * A_xR u) ^ 2) := Real.le_sqrt_of_sq_le (le_refl _)
      _ ≤ Real.sqrt ((∑ u : Fin m, xL u ^ 2) * (∑ u : Fin m, A_xR u ^ 2)) :=
            Real.sqrt_le_sqrt h1
      _ = Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ u : Fin m, A_xR u ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have ham : 2 * Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ v : Fin m, xR v ^ 2) ≤
      ∑ u : Fin m, xL u ^ 2 + ∑ v : Fin m, xR v ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (∑ u : Fin m, xL u ^ 2) - Real.sqrt (∑ v : Fin m, xR v ^ 2)) ^ 2 :=
      sq_nonneg _
    have hs1 : Real.sqrt (∑ u : Fin m, xL u ^ 2) ^ 2 = ∑ u : Fin m, xL u ^ 2 :=
      Real.sq_sqrt hxL_pos.le
    have hs2 : Real.sqrt (∑ v : Fin m, xR v ^ 2) ^ 2 = ∑ v : Fin m, xR v ^ 2 :=
      Real.sq_sqrt hxR_pos.le
    nlinarith [hs1, hs2]
  have hchain : 2 * μ * Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ v : Fin m, xR v ^ 2) ≤
      2 * Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ u : Fin m, A_xR u ^ 2) := by
    calc
      2 * μ * Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ v : Fin m, xR v ^ 2)
          = μ * (2 * Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ v : Fin m, xR v ^ 2)) := by ring
      _ ≤ μ * (∑ u : Fin m, xL u ^ 2 + ∑ v : Fin m, xR v ^ 2) :=
            mul_le_mul_of_nonneg_left ham hμ.le
      _ ≤ 2 * ∑ u : Fin m, xL u * A_xR u := hmain_ineq
      _ ≤ 2 * (Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ u : Fin m, A_xR u ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = 2 * Real.sqrt (∑ u : Fin m, xL u ^ 2) * Real.sqrt (∑ u : Fin m, A_xR u ^ 2) := by ring
  have hsL_pos : 0 < 2 * Real.sqrt (∑ u : Fin m, xL u ^ 2) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hxL_pos)
  have hsR_pos : 0 < Real.sqrt (∑ v : Fin m, xR v ^ 2) := Real.sqrt_pos.mpr hxR_pos
  have hA_ge : μ * Real.sqrt (∑ v : Fin m, xR v ^ 2) ≤ Real.sqrt (∑ u : Fin m, A_xR u ^ 2) := by
    have hmul : (2 * Real.sqrt (∑ u : Fin m, xL u ^ 2)) * (μ * Real.sqrt (∑ v : Fin m, xR v ^ 2)) ≤
        (2 * Real.sqrt (∑ u : Fin m, xL u ^ 2)) * Real.sqrt (∑ u : Fin m, A_xR u ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul hsL_pos
  have hquot : μ ≤ rayleighQuotient E xR := by
    dsimp [rayleighQuotient, A_xR]
    exact (le_div_iff₀ hsR_pos).mpr hA_ge
  have hxR_ne : xR ≠ 0 := by
    intro h0
    simp [h0] at hxR_pos
  exact le_trans hquot
    (le_csSup (spectralLambda_bddAbove E hout hin) ⟨xR, hxR_orth, hxR_ne, rfl⟩)

end Bipartite

section BFS

private def ball {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 : Fin m ⊕ Fin m) :
    ℕ → Finset (Fin m ⊕ Fin m)
  | 0 => {x0, y0}
  | i + 1 => ball E x0 y0 i ∪ (ball E x0 y0 i).biUnion (nbrs E)

private def layer {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 : Fin m ⊕ Fin m) :
    ℕ → Finset (Fin m ⊕ Fin m)
  | 0 => {x0, y0}
  | i + 1 => ball E x0 y0 (i + 1) \ ball E x0 y0 i

private lemma layer_subset_ball {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 : Fin m ⊕ Fin m) :
    ∀ i : ℕ, layer E x0 y0 i ⊆ ball E x0 y0 i
  | 0 => Finset.Subset.refl _
  | _ + 1 => Finset.sdiff_subset

private lemma ball_mono {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 : Fin m ⊕ Fin m)
    {i j : ℕ} (hij : i ≤ j) :
    ball E x0 y0 i ⊆ ball E x0 y0 j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih => exact Finset.Subset.trans ih Finset.subset_union_left

private lemma layer_disjoint {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 : Fin m ⊕ Fin m)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (layer E x0 y0 i) (layer E x0 y0 j) := by
  wlog hlt : i < j
  · exact (this E x0 y0 hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ j' =>
    have hle : i ≤ j' := Nat.lt_succ_iff.mp hlt
    have hsub : layer E x0 y0 i ⊆ ball E x0 y0 j' :=
      Finset.Subset.trans (layer_subset_ball E x0 y0 i) (ball_mono E x0 y0 hle)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact (Finset.mem_sdiff.mp hw2).2 (hsub hw1)

private lemma mem_ball_iff_exists_layer {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 w : Fin m ⊕ Fin m) :
    ∀ k : ℕ, w ∈ ball E x0 y0 k ↔ ∃ i ≤ k, w ∈ layer E x0 y0 i
  | 0 => ⟨fun h => ⟨0, le_refl _, h⟩, fun ⟨i, hi, hw⟩ => by
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0; exact hw⟩
  | k + 1 => by
    constructor
    · intro hw
      by_cases hprev : w ∈ ball E x0 y0 k
      · obtain ⟨i, hi, hw'⟩ := (mem_ball_iff_exists_layer E x0 y0 w k).mp hprev
        exact ⟨i, Nat.le_succ_of_le hi, hw'⟩
      · exact ⟨k + 1, le_refl _, Finset.mem_sdiff.mpr ⟨hw, hprev⟩⟩
    · rintro ⟨i, hi, hw⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact (layer_subset_ball E x0 y0 _) hw
      · exact ball_mono E x0 y0 (Nat.le_succ _)
          ((mem_ball_iff_exists_layer E x0 y0 w k).mpr ⟨i, Nat.lt_succ_iff.mp hlt, hw⟩)

private lemma nbr_mem_ball_succ {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 : Fin m ⊕ Fin m)
    {i : ℕ} {w u : Fin m ⊕ Fin m} (hw : w ∈ ball E x0 y0 i) (hu : u ∈ nbrs E w) :
    u ∈ ball E x0 y0 (i + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hu⟩)

private lemma layer_succ_has_prev_nbr {m : ℕ} (E : Fin m → Fin m → Bool) (x0 y0 : Fin m ⊕ Fin m)
    {i : ℕ} {w : Fin m ⊕ Fin m} (hw : w ∈ layer E x0 y0 (i + 1)) :
    ∃ u ∈ layer E x0 y0 i, u ∈ nbrs E w := by
  have hw_ball : w ∈ ball E x0 y0 (i + 1) := (Finset.mem_sdiff.mp hw).1
  have hw_not : w ∉ ball E x0 y0 i := (Finset.mem_sdiff.mp hw).2
  rcases Finset.mem_union.mp hw_ball with hw0 | hw_bi
  · exact absurd hw0 hw_not
  · obtain ⟨u, hu_ball, hwu⟩ := Finset.mem_biUnion.mp hw_bi
    refine ⟨u, ?_, (mem_nbrs_symm E).mp hwu⟩
    cases i with
    | zero => exact hu_ball
    | succ i' =>
      refine Finset.mem_sdiff.mpr ⟨hu_ball, fun hu_prev => ?_⟩
      exact hw_not (nbr_mem_ball_succ E x0 y0 hu_prev hwu)

private lemma nbrs_next_layer_card_le {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    {x0 y0 : Fin m ⊕ Fin m} (hy0 : y0 ∈ nbrs E x0) (i : ℕ)
    {w : Fin m ⊕ Fin m} (hw : w ∈ layer E x0 y0 i) :
    (nbrs E w ∩ layer E x0 y0 (i + 1)).card ≤ d - 1 := by
  have hprev : ∃ u ∈ nbrs E w, u ∉ layer E x0 y0 (i + 1) := by
    cases i with
    | zero =>
      have hw0 : w = x0 ∨ w = y0 := by simpa [layer] using hw
      rcases hw0 with rfl | rfl
      · exact ⟨y0, hy0, fun hy1 => (Finset.mem_sdiff.mp hy1).2 (by simp [ball])⟩
      · exact ⟨x0, (mem_nbrs_symm E).mp hy0, fun hx1 => (Finset.mem_sdiff.mp hx1).2 (by simp [ball])⟩
    | succ i' =>
      obtain ⟨u, hu_layer, hu_nbr⟩ := layer_succ_has_prev_nbr E x0 y0 hw
      refine ⟨u, hu_nbr, fun hu_next => ?_⟩
      exact Finset.disjoint_left.mp (layer_disjoint E x0 y0 (by omega)) hu_layer hu_next
  obtain ⟨u, hu_nbr, hu_not⟩ := hprev
  have hss : nbrs E w ∩ layer E x0 y0 (i + 1) ⊆ (nbrs E w).erase u := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hv_nbr, hv_layer⟩
    refine Finset.mem_erase.mpr ⟨fun hvu => hu_not (hvu ▸ hv_layer), hv_nbr⟩
  have hcard := Finset.card_le_card hss
  rw [Finset.card_erase_of_mem hu_nbr, nbrs_card E hout hin w] at hcard
  exact hcard

private lemma layer_card_step {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    {x0 y0 : Fin m ⊕ Fin m} (hy0 : y0 ∈ nbrs E x0) (i : ℕ) :
    (layer E x0 y0 (i + 1)).card ≤ (d - 1) * (layer E x0 y0 i).card := by
  have h1 : (layer E x0 y0 (i + 1)).card ≤
      ∑ v ∈ layer E x0 y0 (i + 1), (nbrs E v ∩ layer E x0 y0 i).card := by
    have hle : ∀ v ∈ layer E x0 y0 (i + 1), 1 ≤ (nbrs E v ∩ layer E x0 y0 i).card := by
      intro v hv
      obtain ⟨u, hu_l, hu_n⟩ := layer_succ_has_prev_nbr E x0 y0 hv
      exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu_n, hu_l⟩⟩
    calc
      (layer E x0 y0 (i + 1)).card = ∑ _ ∈ layer E x0 y0 (i + 1), 1 := by simp
      _ ≤ ∑ v ∈ layer E x0 y0 (i + 1), (nbrs E v ∩ layer E x0 y0 i).card :=
          Finset.sum_le_sum hle
  have hswap : ∑ v ∈ layer E x0 y0 (i + 1), (nbrs E v ∩ layer E x0 y0 i).card =
      ∑ w ∈ layer E x0 y0 i, (nbrs E w ∩ layer E x0 y0 (i + 1)).card := by
    simp_rw [Finset.card_eq_sum_ones]
    have hL : ∑ v ∈ layer E x0 y0 (i + 1), ∑ _ ∈ nbrs E v ∩ layer E x0 y0 i, 1 =
        ∑ v ∈ layer E x0 y0 (i + 1), ∑ w ∈ layer E x0 y0 i,
          if w ∈ nbrs E v then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext w
      simp [and_comm]
    have hR : ∑ w ∈ layer E x0 y0 i, ∑ _ ∈ nbrs E w ∩ layer E x0 y0 (i + 1), 1 =
        ∑ w ∈ layer E x0 y0 i, ∑ v ∈ layer E x0 y0 (i + 1),
          if w ∈ nbrs E v then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [mem_nbrs_symm, and_comm]
    rw [hL, hR, Finset.sum_comm]
  have h2 : ∑ w ∈ layer E x0 y0 i, (nbrs E w ∩ layer E x0 y0 (i + 1)).card ≤
      (d - 1) * (layer E x0 y0 i).card := by
    calc
      ∑ w ∈ layer E x0 y0 i, (nbrs E w ∩ layer E x0 y0 (i + 1)).card
          ≤ ∑ _ ∈ layer E x0 y0 i, (d - 1) :=
            Finset.sum_le_sum fun w hw => nbrs_next_layer_card_le E hout hin hy0 i hw
      _ = (d - 1) * (layer E x0 y0 i).card := by simp [Nat.mul_comm]
  exact le_trans h1 (hswap ▸ h2)

private lemma layer_card_le {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    {x0 y0 : Fin m ⊕ Fin m} (hy0 : y0 ∈ nbrs E x0) :
    ∀ i : ℕ, (layer E x0 y0 i).card ≤ 2 * (d - 1) ^ i
  | 0 => by
    have hne : x0 ≠ y0 := (mem_nbrs_ne E hy0).symm
    simp [layer, Finset.card_pair hne]
  | i + 1 => by
    have ih := layer_card_le E hout hin hy0 i
    have hstep := layer_card_step E hout hin hy0 i
    calc
      (layer E x0 y0 (i + 1)).card ≤ (d - 1) * (layer E x0 y0 i).card := hstep
      _ ≤ (d - 1) * (2 * (d - 1) ^ i) := Nat.mul_le_mul_left _ ih
      _ = 2 * (d - 1) ^ (i + 1) := by ring

private lemma ball_card_le {m d : ℕ} (E : Fin m → Fin m → Bool)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    {x0 y0 : Fin m ⊕ Fin m} (hy0 : y0 ∈ nbrs E x0) (r : ℕ) :
    (ball E x0 y0 r).card ≤ 2 * ∑ i ∈ Finset.range (r + 1), (d - 1) ^ i := by
  have hsub : ball E x0 y0 r ⊆ (Finset.range (r + 1)).biUnion (layer E x0 y0) := by
    intro w hw
    obtain ⟨i, hi, hw'⟩ := (mem_ball_iff_exists_layer E x0 y0 w r).mp hw
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hw'⟩
  calc
    (ball E x0 y0 r).card
        ≤ ((Finset.range (r + 1)).biUnion (layer E x0 y0)).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (r + 1), (layer E x0 y0 i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (r + 1), 2 * (d - 1) ^ i :=
        Finset.sum_le_sum fun i _ => layer_card_le E hout hin hy0 i
    _ = 2 * ∑ i ∈ Finset.range (r + 1), (d - 1) ^ i := by rw [← Finset.mul_sum]

private lemma ball_overlap_backtrack {m : ℕ} (E : Fin m → Fin m → Bool)
    (x1 y1 x2 y2 : Fin m ⊕ Fin m) :
    ∀ b r : ℕ, ∀ u : Fin m ⊕ Fin m,
      u ∈ ball E x2 y2 b → u ∈ ball E x1 y1 r →
      x2 ∈ ball E x1 y1 (r + b) ∨ y2 ∈ ball E x1 y1 (r + b)
  | 0, r, u, hu2, hu1 => by
    have hu : u = x2 ∨ u = y2 := by simpa [ball] using hu2
    rcases hu with rfl | rfl
    · exact Or.inl (by simpa using hu1)
    · exact Or.inr (by simpa using hu1)
  | b + 1, r, u, hu2, hu1 => by
    rcases Finset.mem_union.mp hu2 with hu_prev | hu_bi
    · have h := ball_overlap_backtrack E x1 y1 x2 y2 b r u hu_prev hu1
      rcases h with hx | hy
      · exact Or.inl (ball_mono E x1 y1 (by omega) hx)
      · exact Or.inr (ball_mono E x1 y1 (by omega) hy)
    · obtain ⟨v, hv2, hvu⟩ := Finset.mem_biUnion.mp hu_bi
      have hv1 : v ∈ ball E x1 y1 (r + 1) :=
        nbr_mem_ball_succ E x1 y1 hu1 ((mem_nbrs_symm E).mp hvu)
      have h := ball_overlap_backtrack E x1 y1 x2 y2 b (r + 1) v hv2 hv1
      have hadd : r + 1 + b = r + (b + 1) := by omega
      rwa [hadd] at h

private lemma disjoint_balls_of_not_mem {m : ℕ} (E : Fin m → Fin m → Bool)
    {x1 y1 x2 y2 : Fin m ⊕ Fin m} (hy2 : y2 ∈ nbrs E x2) (k : ℕ)
    (hx2_far : x2 ∉ ball E x1 y1 (2 * k + 2)) :
    Disjoint (ball E x1 y1 k) (ball E x2 y2 k) ∧
      ∀ p ∈ ball E x1 y1 k, ∀ q ∈ ball E x2 y2 k, q ∉ nbrs E p := by
  have no_reach : ∀ {p q : Fin m ⊕ Fin m}, p ∈ ball E x1 y1 k → q ∈ ball E x2 y2 k →
      q ∈ ball E x1 y1 (k + 1) → False := by
    intro p q _ hq2 hq1
    have hor := ball_overlap_backtrack E x1 y1 x2 y2 k (k + 1) q hq2 hq1
    have hk : k + 1 + k = 2 * k + 1 := by omega
    rw [hk] at hor
    rcases hor with hx | hy
    · exact hx2_far (ball_mono E x1 y1 (by omega) hx)
    · exact hx2_far (nbr_mem_ball_succ E x1 y1 hy ((mem_nbrs_symm E).mp hy2))
  constructor
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact no_reach hp1 hp2 (ball_mono E x1 y1 (by omega) hp1)
  · intro p hp1 q hq2 hqp
    exact no_reach hp1 hq2 (nbr_mem_ball_succ E x1 y1 hp1 hqp)

end BFS

section Nilli

private lemma single_ball_rayleigh {m d : ℕ} (E : Fin m → Fin m → Bool) (hd : 2 ≤ d)
    (hout : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (hin : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    {x0 y0 : Fin m ⊕ Fin m} (hy0 : y0 ∈ nbrs E x0) (k : ℕ) :
    let B := ball E x0 y0
    let L := layer E x0 y0
    let q : ℝ := (Real.sqrt ((d : ℝ) - 1))⁻¹
    let f : (Fin m ⊕ Fin m) → ℝ := fun w =>
      ∑ i ∈ Finset.range (k + 1), if w ∈ L i then q ^ i else 0
    (0 < ∑ w : Fin m ⊕ Fin m, f w ^ 2) ∧
      (∀ w ∉ B k, f w = 0) ∧
      (∀ w, 0 ≤ f w) ∧
      ((2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)) *
          (∑ w : Fin m ⊕ Fin m, f w ^ 2) ≤
        ∑ w : Fin m ⊕ Fin m, f w * ∑ u ∈ nbrs E w, f u) := by
  intro B L q f
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hd1_pos
  have hq_pos : 0 < q := inv_pos.mpr hsqrt_pos
  have hq_sq : ((d : ℝ) - 1) * q ^ 2 = 1 := by
    dsimp [q]
    rw [inv_pow, Real.sq_sqrt hd1_pos.le]
    field_simp [hd1_pos.ne']
  have hq_mul : ((d : ℝ) - 1) * q = Real.sqrt ((d : ℝ) - 1) := by
    dsimp [q]
    calc
      ((d : ℝ) - 1) * (Real.sqrt ((d : ℝ) - 1))⁻¹
          = (Real.sqrt ((d : ℝ) - 1) ^ 2) * (Real.sqrt ((d : ℝ) - 1))⁻¹ := by
            rw [Real.sq_sqrt hd1_pos.le]
      _ = Real.sqrt ((d : ℝ) - 1) := by
            field_simp [hsqrt_pos.ne']
  have hf_layer : ∀ {i : ℕ}, i ≤ k → ∀ {w : Fin m ⊕ Fin m}, w ∈ L i → f w = q ^ i := by
    intro i hi w hw
    dsimp [f]
    rw [Finset.sum_eq_single i]
    · exact if_pos hw
    · intro j _ hji
      refine if_neg fun hwj => ?_
      exact Finset.disjoint_left.mp (layer_disjoint E x0 y0 hji.symm) hw hwj
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  have hf_out : ∀ w ∉ B k, f w = 0 := by
    intro w hw
    dsimp [f]
    refine Finset.sum_eq_zero fun i hi => if_neg fun hwi => hw ?_
    exact ball_mono E x0 y0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      ((layer_subset_ball E x0 y0 i) hwi)
  have hf_nonneg : ∀ w, 0 ≤ f w := by
    intro w
    dsimp [f]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs <;> [exact pow_nonneg hq_pos.le _; exact le_refl 0]
  have hf_x0 : f x0 = 1 := by
    have hx0 : x0 ∈ L 0 := by simp [L, layer]
    simpa using hf_layer (Nat.zero_le k) hx0
  have hf_pos : 0 < ∑ w : Fin m ⊕ Fin m, f w ^ 2 :=
    Finset.sum_pos' (fun w _ => sq_nonneg (f w))
      ⟨x0, Finset.mem_univ x0, by rw [hf_x0]; norm_num⟩
  have hlayer_sq : ∀ i : ℕ, i ≤ k →
      ∑ w ∈ L i, f w ^ 2 = ((L i).card : ℝ) * (q ^ 2) ^ i := by
    intro i hi
    have hterm : ∀ w ∈ L i, f w ^ 2 = (q ^ 2) ^ i := by
      intro w hw
      rw [hf_layer hi hw]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hf_sum_layers : ∑ w : Fin m ⊕ Fin m, f w ^ 2 =
      ∑ i ∈ Finset.range (k + 1), ∑ w ∈ L i, f w ^ 2 := by
    have hsplit : ∑ w : Fin m ⊕ Fin m, f w ^ 2 = ∑ w ∈ B k, f w ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_not => ?_
      rw [hf_out w hw_not]; norm_num
    have hB : B k = (Finset.range (k + 1)).biUnion L := by
      ext w
      simp [B, L, mem_ball_iff_exists_layer, Nat.lt_succ_iff]
    rw [hsplit, hB, Finset.sum_biUnion]
    intro i _ j _ hij
    exact layer_disjoint E x0 y0 hij
  have hlayer_mono : ∀ i : ℕ, i + 1 ≤ k →
      ∑ w ∈ L (i + 1), f w ^ 2 ≤ ∑ w ∈ L i, f w ^ 2 := by
    intro i hi
    rw [hlayer_sq (i + 1) hi, hlayer_sq i (by omega)]
    have hcard : ((L (i + 1)).card : ℝ) ≤ ((d : ℝ) - 1) * ((L i).card : ℝ) := by
      have hc := layer_card_step E hout hin hy0 i
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hcr : ((L (i + 1)).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ((L i).card : ℝ) := by
        exact_mod_cast hc
      rwa [hd1] at hcr
    calc
      ((L (i + 1)).card : ℝ) * (q ^ 2) ^ (i + 1)
          ≤ (((d : ℝ) - 1) * ((L i).card : ℝ)) * ((q ^ 2) ^ i * q ^ 2) :=
            mul_le_mul hcard (by rw [pow_succ]) (pow_nonneg (sq_nonneg q) _)
              (mul_nonneg hd1_pos.le (Nat.cast_nonneg _))
      _ = ((L i).card : ℝ) * (q ^ 2) ^ i * (((d : ℝ) - 1) * q ^ 2) := by ring
      _ = ((L i).card : ℝ) * (q ^ 2) ^ i := by rw [hq_sq, mul_one]
  have hLk_le : ∀ i ∈ Finset.range (k + 1), ∑ w ∈ L k, f w ^ 2 ≤ ∑ w ∈ L i, f w ^ 2 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdesc : ∀ a b : ℕ, a ≤ b → b ≤ k → ∑ w ∈ L b, f w ^ 2 ≤ ∑ w ∈ L a, f w ^ 2 := by
      intro a b hab hbk
      induction hab with
      | refl => exact le_refl _
      | @step c hac ih => exact le_trans (hlayer_mono c hbk) (ih (by omega))
    exact hdesc i k hik (le_refl k)
  have hk_bound : ((k : ℝ) + 1) * (∑ w ∈ L k, f w ^ 2) ≤ ∑ w : Fin m ⊕ Fin m, f w ^ 2 := by
    rw [hf_sum_layers]
    calc
      ((k : ℝ) + 1) * (∑ w ∈ L k, f w ^ 2)
          = ∑ _ ∈ Finset.range (k + 1), ∑ w ∈ L k, f w ^ 2 := by
            simp [Finset.card_range, Nat.cast_add]
      _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ w ∈ L i, f w ^ 2 := Finset.sum_le_sum hLk_le
  -- Now relate Dirichlet energy to quadratic form
  have hdir : ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (f w - f u) ^ 2 =
      2 * ((d : ℝ) * ∑ w : Fin m ⊕ Fin m, f w ^ 2 -
        ∑ w : Fin m ⊕ Fin m, f w * ∑ u ∈ nbrs E w, f u) := by
    have hexp : ∀ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (f w - f u) ^ 2 =
        (d : ℝ) * f w ^ 2 - 2 * (f w * ∑ u ∈ nbrs E w, f u) + ∑ u ∈ nbrs E w, f u ^ 2 := by
      intro w
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nbrs_card E hout hin w, nsmul_eq_mul]
      have hm2 : ∑ u ∈ nbrs E w, 2 * f w * f u = 2 * (f w * ∑ u ∈ nbrs E w, f u) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hm2]
    have hswap : ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, f u ^ 2 =
        (d : ℝ) * ∑ u : Fin m ⊕ Fin m, f u ^ 2 := by
      calc
        ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, f u ^ 2
            = ∑ w : Fin m ⊕ Fin m, ∑ u : Fin m ⊕ Fin m,
                if biAdj E w u = true then f u ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [nbrs, Finset.sum_filter]
        _ = ∑ u : Fin m ⊕ Fin m, ∑ w : Fin m ⊕ Fin m,
                if biAdj E u w = true then f u ^ 2 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
              rw [biAdj_symm]
        _ = ∑ u : Fin m ⊕ Fin m, (d : ℝ) * f u ^ 2 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_filter]
              change ∑ _ ∈ nbrs E u, f u ^ 2 = (d : ℝ) * f u ^ 2
              rw [Finset.sum_const, nbrs_card E hout hin u, nsmul_eq_mul]
        _ = (d : ℝ) * ∑ u : Fin m ⊕ Fin m, f u ^ 2 := by rw [← Finset.mul_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
    ring
  -- Define layer rank rk w
  let rk : (Fin m ⊕ Fin m) → ℕ := fun w =>
    if h : ∃ i ≤ k, w ∈ L i then Nat.find h else k + 1
  have hrk_layer : ∀ {i : ℕ}, i ≤ k → ∀ {w : Fin m ⊕ Fin m}, w ∈ L i → rk w = i := by
    intro i hi w hw
    dsimp [rk]
    rw [dif_pos ⟨i, hi, hw⟩]
    refine le_antisymm (Nat.find_min' ⟨i, hi, hw⟩ ⟨hi, hw⟩) ?_
    have hspec := Nat.find_spec (⟨i, hi, hw⟩ : ∃ j ≤ k, w ∈ L j)
    by_contra hlt
    push_neg at hlt
    exact Finset.disjoint_left.mp (layer_disjoint E x0 y0 hlt.ne) hspec.2 hw
  have hrk_out : ∀ {w : Fin m ⊕ Fin m}, w ∉ B k → rk w = k + 1 := by
    intro w hw
    dsimp [rk]
    refine dif_neg fun ⟨i, hi, hwi⟩ => hw ?_
    exact ball_mono E x0 y0 hi ((layer_subset_ball E x0 y0 i) hwi)
  have hrk_le_k : ∀ {w : Fin m ⊕ Fin m}, rk w ≤ k → ∃ i ≤ k, w ∈ L i := by
    intro w hw
    by_cases hB : w ∈ B k
    · exact (mem_ball_iff_exists_layer E x0 y0 w k).mp hB
    · exfalso; rw [hrk_out hB] at hw; omega
  have hrk_eq_f : ∀ {w u : Fin m ⊕ Fin m}, rk w = rk u → f w = f u := by
    intro w u heq
    by_cases hB : w ∈ B k
    · obtain ⟨i, hi, hwi⟩ := (mem_ball_iff_exists_layer E x0 y0 w k).mp hB
      have hrw : rk w = i := hrk_layer hi hwi
      have hru : rk u = i := heq.symm.trans hrw
      obtain ⟨j, hj, huj⟩ := hrk_le_k (hru ▸ hi)
      have hj_eq : j = i := (hrk_layer hj huj).symm.trans hru
      subst hj_eq
      rw [hf_layer hi hwi, hf_layer hi huj]
    · have hw_rk : rk w = k + 1 := hrk_out hB
      have hu_not : u ∉ B k := fun huB => by
        obtain ⟨j, hj, huj⟩ := (mem_ball_iff_exists_layer E x0 y0 u k).mp huB
        have : j = k + 1 := (hrk_layer hj huj).symm.trans (heq.symm.trans hw_rk)
        omega
      rw [hf_out w hB, hf_out u hu_not]
  have hdir_fwd : ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (f w - f u) ^ 2 =
      2 * ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) := by
    have hsplit : ∀ w u : Fin m ⊕ Fin m, (f w - f u) ^ 2 =
        (if rk w < rk u then (f w - f u) ^ 2 else 0) +
          (if rk u < rk w then (f w - f u) ^ 2 else 0) := by
      intro w u
      rcases lt_trichotomy (rk w) (rk u) with h1 | h2 | h3
      · simp [h1, not_lt_of_gt h1]
      · simp [h2, hrk_eq_f h2]
      · simp [h3, not_lt_of_gt h3]
    have hsym : ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (if rk u < rk w then (f w - f u) ^ 2 else 0) =
        ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) := by
      calc
        ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (if rk u < rk w then (f w - f u) ^ 2 else 0)
            = ∑ w : Fin m ⊕ Fin m, ∑ u : Fin m ⊕ Fin m,
                if biAdj E w u = true ∧ rk u < rk w then (f w - f u) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [nbrs, Finset.sum_filter]
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases h1 : biAdj E w u = true <;> by_cases h2 : rk u < rk w <;> simp [h1, h2]
        _ = ∑ u : Fin m ⊕ Fin m, ∑ w : Fin m ⊕ Fin m,
                if biAdj E u w = true ∧ rk u < rk w then (f u - f w) ^ 2 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
              rw [biAdj_symm, sub_sq (f w) (f u), sub_sq (f u) (f w)]
              split_ifs <;> ring
        _ = ∑ u : Fin m ⊕ Fin m, ∑ w ∈ nbrs E u, (if rk u < rk w then (f u - f w) ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [nbrs, Finset.sum_filter]
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases h1 : biAdj E u w = true <;> by_cases h2 : rk u < rk w <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => hsplit w u]
    simp_rw [Finset.sum_add_distrib, hsym]
    ring
  -- Bound the forward sum layer by layer
  have hfwd_bound : ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) ≤
      (d - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w : Fin m ⊕ Fin m, f w ^ 2 +
        (2 * Real.sqrt ((d : ℝ) - 1) - 1) * ∑ w ∈ L k, f w ^ 2 := by
    have hrestrict : ∑ w : Fin m ⊕ Fin m, ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) =
        ∑ w ∈ B k, ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw_not => ?_
      refine Finset.sum_eq_zero fun u _ => if_neg ?_
      rw [hrk_out hw_not]
      have hu_le : rk u ≤ k + 1 := by
        dsimp [rk]
        split_ifs with hu
        · exact Nat.le_succ_of_le (Nat.find_spec hu).1
        · exact le_refl _
      omega
    have hB : B k = (Finset.range (k + 1)).biUnion L := by
      ext w
      simp [B, L, mem_ball_iff_exists_layer, Nat.lt_succ_iff]
    rw [hrestrict, hB, Finset.sum_biUnion (fun i _ j _ hij => layer_disjoint E x0 y0 hij)]
    have hlayer_bound : ∀ i ∈ Finset.range (k + 1),
        ∑ w ∈ L i, ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) ≤
          (if i = k then (d : ℝ) - 1 else (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) *
            ∑ w ∈ L i, f w ^ 2 := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hterm_w : ∀ w ∈ L i,
          ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) ≤
            (if i = k then (d : ℝ) - 1 else (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * f w ^ 2 := by
        intro w hw
        have hrw : rk w = i := hrk_layer hik hw
        have hu_iff : ∀ u ∈ nbrs E w, rk w < rk u ↔ u ∈ L (i + 1) := by
          intro u hu
          rw [hrw]
          constructor
          · intro hlt
            have hu_not_Bi : u ∉ B i := fun huBi => by
              obtain ⟨j, hj, huj⟩ := (mem_ball_iff_exists_layer E x0 y0 u i).mp huBi
              have hj_eq := hrk_layer (le_trans hj hik) huj
              omega
            have hu_Bsucc : u ∈ B (i + 1) :=
              nbr_mem_ball_succ E x0 y0 ((layer_subset_ball E x0 y0 i) hw) hu
            exact Finset.mem_sdiff.mpr ⟨hu_Bsucc, hu_not_Bi⟩
          · intro hu_next
            by_cases hik_lt : i < k
            · have hi1 : i + 1 ≤ k := Nat.succ_le_of_lt hik_lt
              rw [hrk_layer hi1 hu_next]
              omega
            · have hik_eq : i = k := le_antisymm hik (not_lt.mp hik_lt)
              have hu_not : u ∉ B k := by
                rw [← hik_eq]
                exact (Finset.mem_sdiff.mp hu_next).2
              rw [hrk_out hu_not]
              omega
        have hsum_eq : ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0) =
            ∑ u ∈ nbrs E w ∩ L (i + 1), (f w - f u) ^ 2 := by
          rw [← Finset.sum_filter]
          congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun ⟨hu, hlt⟩ => ⟨hu, (hu_iff u hu).mp hlt⟩,
            fun ⟨hu, huL⟩ => ⟨hu, (hu_iff u hu).mpr huL⟩⟩
        rw [hsum_eq]
        have hcard : ((nbrs E w ∩ L (i + 1)).card : ℝ) ≤ (d : ℝ) - 1 := by
          have hc := nbrs_next_layer_card_le E hout hin hy0 i hw
          have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          have hcr : ((nbrs E w ∩ L (i + 1)).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
            exact_mod_cast hc
          rwa [hd1] at hcr
        by_cases heqk : i = k
        · subst heqk
          rw [if_pos rfl]
          have hval : ∀ u ∈ nbrs E w ∩ L (i + 1), (f w - f u) ^ 2 = f w ^ 2 := by
            intro u hu
            have hu_not : u ∉ B i := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu).2).2
            rw [hf_out u hu_not, sub_zero]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        · rw [if_neg heqk]
          have hi1 : i + 1 ≤ k := by omega
          have hval : ∀ u ∈ nbrs E w ∩ L (i + 1), (f w - f u) ^ 2 = (1 - q) ^ 2 * f w ^ 2 := by
            intro u hu
            have huL : u ∈ L (i + 1) := (Finset.mem_inter.mp hu).2
            rw [hf_layer hik hw, hf_layer hi1 huL, pow_succ]
            ring
          have hconst : ((d : ℝ) - 1) * (1 - q) ^ 2 = (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) := by
            calc
              ((d : ℝ) - 1) * (1 - q) ^ 2
                  = ((d : ℝ) - 1) - 2 * (((d : ℝ) - 1) * q) + ((d : ℝ) - 1) * q ^ 2 := by ring
              _ = ((d : ℝ) - 1) - 2 * Real.sqrt ((d : ℝ) - 1) + 1 := by rw [hq_mul, hq_sq]
              _ = (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) := by ring
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← hconst]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) (sq_nonneg _)
      calc
        ∑ w ∈ L i, ∑ u ∈ nbrs E w, (if rk w < rk u then (f w - f u) ^ 2 else 0)
            ≤ ∑ w ∈ L i, (if i = k then (d : ℝ) - 1 else (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * f w ^ 2 :=
              Finset.sum_le_sum hterm_w
        _ = (if i = k then (d : ℝ) - 1 else (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w ∈ L i, f w ^ 2 := by
              rw [← Finset.mul_sum]
    have hsum_step : ∑ i ∈ Finset.range (k + 1),
          (if i = k then (d : ℝ) - 1 else (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w ∈ L i, f w ^ 2 =
        (d - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w : Fin m ⊕ Fin m, f w ^ 2 +
          (2 * Real.sqrt ((d : ℝ) - 1) - 1) * ∑ w ∈ L k, f w ^ 2 := by
      have hrewrite : ∀ i ∈ Finset.range (k + 1),
          (if i = k then (d : ℝ) - 1 else (d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w ∈ L i, f w ^ 2 =
            (d - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w ∈ L i, f w ^ 2 +
              (if i = k then (2 * Real.sqrt ((d : ℝ) - 1) - 1) * ∑ w ∈ L i, f w ^ 2 else 0) := by
        intro i _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.lt_succ_self k)), hf_sum_layers]
    exact le_trans (Finset.sum_le_sum hlayer_bound) hsum_step.le
  -- Combine hdir, hdir_fwd, hfwd_bound, hk_bound
  have h2sqrt_ge : 1 ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
    have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have : 1 ≤ Real.sqrt ((d : ℝ) - 1) := by
      simpa using Real.sqrt_le_sqrt hd1_ge1
    linarith
  have hk_div : ((k : ℝ) + 1) > 0 := by positivity
  have hLk_div : ∑ w ∈ L k, f w ^ 2 ≤ (∑ w : Fin m ⊕ Fin m, f w ^ 2) / ((k : ℝ) + 1) :=
    (le_div_iff₀ hk_div).mpr (by linarith [hk_bound])
  have hquad_final : ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) +
        (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)) * (∑ w : Fin m ⊕ Fin m, f w ^ 2) ≥
      (d : ℝ) * ∑ w : Fin m ⊕ Fin m, f w ^ 2 -
        ∑ w : Fin m ⊕ Fin m, f w * ∑ u ∈ nbrs E w, f u := by
    have h1 : (d : ℝ) * ∑ w : Fin m ⊕ Fin m, f w ^ 2 -
          ∑ w : Fin m ⊕ Fin m, f w * ∑ u ∈ nbrs E w, f u ≤
        ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w : Fin m ⊕ Fin m, f w ^ 2 +
          (2 * Real.sqrt ((d : ℝ) - 1) - 1) * ∑ w ∈ L k, f w ^ 2 := by
      linarith [hdir, hdir_fwd, hfwd_bound]
    have h2 : (2 * Real.sqrt ((d : ℝ) - 1) - 1) * ∑ w ∈ L k, f w ^ 2 ≤
        (2 * Real.sqrt ((d : ℝ) - 1) - 1) * ((∑ w : Fin m ⊕ Fin m, f w ^ 2) / ((k : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hLk_div (by linarith [h2sqrt_ge])
    have halg : ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1) +
          (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)) * (∑ w : Fin m ⊕ Fin m, f w ^ 2) =
        ((d : ℝ) - 2 * Real.sqrt ((d : ℝ) - 1)) * ∑ w : Fin m ⊕ Fin m, f w ^ 2 +
          (2 * Real.sqrt ((d : ℝ) - 1) - 1) * ((∑ w : Fin m ⊕ Fin m, f w ^ 2) / ((k : ℝ) + 1)) := by
      ring
    linarith [h1, h2, halg]
  refine ⟨hf_pos, hf_out, hf_nonneg, ?_⟩
  linarith

end Nilli

end OMA.P_mo_126440

open scoped BigOperators in
open OMA.P_mo_126440 in
theorem OMA.solution : type_of% @OMA.S_mo_126440.main := by
  classical
  intro d hd ε hε
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h2sqrt_ge : 2 ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
    have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have : 1 ≤ Real.sqrt ((d : ℝ) - 1) := by
      simpa using Real.sqrt_le_sqrt hd1_ge1
    linarith
  obtain ⟨k, hk_ge1, hk_eps⟩ : ∃ k : ℕ, 1 ≤ k ∧
      (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤ ε := by
    obtain ⟨k0, hk0⟩ := exists_nat_gt ((2 * Real.sqrt ((d : ℝ) - 1) - 1) / ε)
    refine ⟨max 1 k0, le_max_left 1 k0, ?_⟩
    have hk_pos : (0 : ℝ) < ((max 1 k0 : ℕ) : ℝ) + 1 := by positivity
    have hlt : (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ε < ((max 1 k0 : ℕ) : ℝ) + 1 := by
      have hk0_le : (k0 : ℝ) ≤ ((max 1 k0 : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 k0
      linarith
    have hmul : 2 * Real.sqrt ((d : ℝ) - 1) - 1 ≤ ε * (((max 1 k0 : ℕ) : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    exact (div_le_iff₀ hk_pos).mpr hmul
  let N : ℕ := 1 + ∑ i ∈ Finset.range (2 * k + 3), (d - 1) ^ i
  refine ⟨N, fun m hm E hout hin => ?_⟩
  have hm1 : 1 ≤ m := le_trans (Nat.le_add_right 1 _) hm
  let x1 : Fin m ⊕ Fin m := .inl ⟨0, hm1⟩
  have hnbr1 : (nbrs E x1).Nonempty := by
    rw [← Finset.card_pos, nbrs_card E hout hin x1]
    omega
  obtain ⟨y1, hy1⟩ := hnbr1
  have hcard1 : (ball E x1 y1 (2 * k + 2)).card < Fintype.card (Fin m ⊕ Fin m) := by
    have hb := ball_card_le E hout hin hy1 (2 * k + 2)
    have htot : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by simp; ring
    rw [htot]
    have hN : 2 * ∑ i ∈ Finset.range (2 * k + 2 + 1), (d - 1) ^ i < 2 * N := by
      have : 2 * k + 2 + 1 = 2 * k + 3 := by omega
      rw [this]
      dsimp [N]
      omega
    omega
  have hx2_exists : ∃ x2 : Fin m ⊕ Fin m, x2 ∉ ball E x1 y1 (2 * k + 2) := by
    by_contra h
    push_neg at h
    have hall : Finset.univ ⊆ ball E x1 y1 (2 * k + 2) := fun w _ => h w
    have := Finset.card_le_card hall
    rw [Finset.card_univ] at this
    omega
  obtain ⟨x2, hx2_far⟩ := hx2_exists
  have hnbr2 : (nbrs E x2).Nonempty := by
    rw [← Finset.card_pos, nbrs_card E hout hin x2]
    omega
  obtain ⟨y2, hy2⟩ := hnbr2
  obtain ⟨hdisj, hno_edge⟩ := disjoint_balls_of_not_mem E hy2 k hx2_far
  let B1 := ball E x1 y1 k
  let B2 := ball E x2 y2 k
  let q : ℝ := (Real.sqrt ((d : ℝ) - 1))⁻¹
  let f1 : (Fin m ⊕ Fin m) → ℝ := fun w =>
    ∑ i ∈ Finset.range (k + 1), if w ∈ layer E x1 y1 i then q ^ i else 0
  let f2 : (Fin m ⊕ Fin m) → ℝ := fun w =>
    ∑ i ∈ Finset.range (k + 1), if w ∈ layer E x2 y2 i then q ^ i else 0
  have hf1_props := single_ball_rayleigh E hd hout hin hy1 k
  have hf2_props := single_ball_rayleigh E hd hout hin hy2 k
  rcases hf1_props with ⟨hf1_pos, hf1_out, hf1_nn, hf1_ray⟩
  rcases hf2_props with ⟨hf2_pos, hf2_out, hf2_nn, hf2_ray⟩
  change 0 < ∑ w, f1 w ^ 2 at hf1_pos
  change ∀ w ∉ B1, f1 w = 0 at hf1_out
  change ∀ w, 0 ≤ f1 w at hf1_nn
  change (2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)) *
      ∑ w, f1 w ^ 2 ≤ ∑ w, f1 w * ∑ u ∈ nbrs E w, f1 u at hf1_ray
  change 0 < ∑ w, f2 w ^ 2 at hf2_pos
  change ∀ w ∉ B2, f2 w = 0 at hf2_out
  change ∀ w, 0 ≤ f2 w at hf2_nn
  change (2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)) *
      ∑ w, f2 w ^ 2 ≤ ∑ w, f2 w * ∑ u ∈ nbrs E w, f2 u at hf2_ray
  have hf2_sum_pos : 0 < ∑ w : Fin m ⊕ Fin m, f2 w := by
    have hx2_L : x2 ∈ layer E x2 y2 0 := by simp [layer]
    have hx2_f : f2 x2 = 1 := by
      dsimp [f2]
      rw [Finset.sum_eq_single 0]
      · simp [hx2_L]
      · intro j _ hj0
        exact if_neg fun hmem => Finset.disjoint_left.mp (layer_disjoint E x2 y2 hj0.symm) hx2_L hmem
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hnot
    exact Finset.sum_pos' (fun w _ => hf2_nn w) ⟨x2, Finset.mem_univ x2, by linarith⟩
  let c : ℝ := (∑ w : Fin m ⊕ Fin m, f1 w) / (∑ w : Fin m ⊕ Fin m, f2 w)
  let z : (Fin m ⊕ Fin m) → ℝ := fun w => f1 w - c * f2 w
  have hz_orth : ∑ w : Fin m ⊕ Fin m, z w = 0 := by
    simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum, c]
    field_simp [hf2_sum_pos.ne']
    ring
  have hf12_prod_zero : ∀ w, f1 w * f2 w = 0 := by
    intro w
    by_cases h1 : w ∈ B1
    · have h2 : w ∉ B2 := Finset.disjoint_left.mp hdisj h1
      rw [hf2_out w h2, mul_zero]
    · rw [hf1_out w h1, zero_mul]
  have hz_sq : ∑ w : Fin m ⊕ Fin m, z w ^ 2 =
      ∑ w : Fin m ⊕ Fin m, f1 w ^ 2 + c ^ 2 * ∑ w : Fin m ⊕ Fin m, f2 w ^ 2 := by
    have hexp : ∀ w, z w ^ 2 = f1 w ^ 2 + c ^ 2 * f2 w ^ 2 - 2 * c * (f1 w * f2 w) := fun w => by
      dsimp [z]; ring
    simp_rw [hexp, hf12_prod_zero, mul_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hz_pos : 0 < ∑ w : Fin m ⊕ Fin m, z w ^ 2 := by
    rw [hz_sq]
    have hc2 : 0 ≤ c ^ 2 * ∑ w : Fin m ⊕ Fin m, f2 w ^ 2 := mul_nonneg (sq_nonneg _) hf2_pos.le
    linarith
  have hcross12 : ∀ w, f1 w * ∑ u ∈ nbrs E w, f2 u = 0 := by
    intro w
    by_cases hw1 : w ∈ B1
    · have hsum0 : ∑ u ∈ nbrs E w, f2 u = 0 := by
        refine Finset.sum_eq_zero fun u hu => hf2_out u (hno_edge w hw1 u · hu)
      rw [hsum0, mul_zero]
    · rw [hf1_out w hw1, zero_mul]
  have hcross21 : ∀ w, f2 w * ∑ u ∈ nbrs E w, f1 u = 0 := by
    intro w
    by_cases hw2 : w ∈ B2
    · have hsum0 : ∑ u ∈ nbrs E w, f1 u = 0 := by
        refine Finset.sum_eq_zero fun u hu => hf1_out u fun hu1 => ?_
        exact hno_edge u hu1 w hw2 ((mem_nbrs_symm E).mp hu)
      rw [hsum0, mul_zero]
    · rw [hf2_out w hw2, zero_mul]
  have hz_quad : ∑ w : Fin m ⊕ Fin m, z w * ∑ u ∈ nbrs E w, z u =
      ∑ w : Fin m ⊕ Fin m, f1 w * ∑ u ∈ nbrs E w, f1 u +
        c ^ 2 * ∑ w : Fin m ⊕ Fin m, f2 w * ∑ u ∈ nbrs E w, f2 u := by
    have hexp : ∀ w, z w * ∑ u ∈ nbrs E w, z u =
        f1 w * ∑ u ∈ nbrs E w, f1 u + c ^ 2 * (f2 w * ∑ u ∈ nbrs E w, f2 u) -
          c * (f1 w * ∑ u ∈ nbrs E w, f2 u) - c * (f2 w * ∑ u ∈ nbrs E w, f1 u) := by
      intro w
      have hs : ∑ u ∈ nbrs E w, z u = ∑ u ∈ nbrs E w, f1 u - c * ∑ u ∈ nbrs E w, f2 u := by
        simp only [z, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp [z]
      rw [hs]
      ring
    simp_rw [hexp, hcross12, hcross21, mul_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  let μ : ℝ := 2 * Real.sqrt ((d : ℝ) - 1) - (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)
  have hμ_ge : 2 * Real.sqrt ((d : ℝ) - 1) - ε ≤ μ := by
    dsimp [μ]
    linarith
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
      linarith
    have hdiv : (2 * Real.sqrt ((d : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤
        (2 * Real.sqrt ((d : ℝ) - 1) - 1) / 2 :=
      div_le_div_of_nonneg_left (by linarith [h2sqrt_ge]) (by norm_num) hk2
    linarith [h2sqrt_ge]
  have hz_ray : μ * (∑ w : Fin m ⊕ Fin m, z w ^ 2) ≤
      ∑ w : Fin m ⊕ Fin m, z w * ∑ u ∈ nbrs E w, z u := by
    rw [hz_sq, hz_quad]
    have h1 : μ * ∑ w : Fin m ⊕ Fin m, f1 w ^ 2 ≤
        ∑ w : Fin m ⊕ Fin m, f1 w * ∑ u ∈ nbrs E w, f1 u := hf1_ray
    have h2 : c ^ 2 * (μ * ∑ w : Fin m ⊕ Fin m, f2 w ^ 2) ≤
        c ^ 2 * ∑ w : Fin m ⊕ Fin m, f2 w * ∑ u ∈ nbrs E w, f2 u :=
      mul_le_mul_of_nonneg_left hf2_ray (sq_nonneg c)
    linarith
  exact le_trans hμ_ge (rayleigh_bipartite_bound E hm1 hout hin hμ_pos z hz_orth hz_pos hz_ray)
