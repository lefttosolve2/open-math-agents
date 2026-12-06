import OMAStatements.S_arxiv_2609_31907
import Mathlib

/-!
# Abelianness of quotients of `∆` when a generator lies in `H` (arXiv:2609.31907, Lemma 6.9)

Let `u = a * c * b`, `v = b * a * c`, `w = c * b * a` in a group `G` satisfying
`b * c = a^2`, `c * a = b^2`, `a * b = c^2`.
1. `u * v = a^2 * b^2 * c^2 = v * u`, and cyclically `u, v, w` pairwise commute, so
   `H = ⟨u, v, w⟩` is abelian.
2. Conjugating by `a`, `b`, or `c` cyclically shifts `(u, v, w) ↦ (v, w, u)`.
3. If `a ∈ H` (and symmetrically for `b ∈ H` or `c ∈ H`), `a` commutes with `u, v, w`,
   forcing `u = v = w`. Hence `a, b, c` all centralize `H`; since `a ∈ H`, `a` commutes
   with `b` and `c`, and `a * c * b = u = v = b * a * c = a * b * c` cancels `a` to
   give `c * b = b * c`. Since `{a, b, c}` generates `G`, `G` is abelian.
-/

private lemma uv_comm {G : Type*} [Group G] (a b c : G)
    (hbc : b * c = a ^ 2) (hca : c * a = b ^ 2) (hab : a * b = c ^ 2) :
    (a * c * b) * (b * a * c) = (b * a * c) * (a * c * b) := by
  have h1 : (a * c * b) * (b * a * c) = a ^ 2 * b ^ 2 * c ^ 2 := by
    calc (a * c * b) * (b * a * c)
        = a * c * (b ^ 2) * a * c := by simp [sq, mul_assoc]
      _ = a * c * (c * a) * a * c := by rw [hca]
      _ = a * (c ^ 2) * (a ^ 2) * c := by simp [sq, mul_assoc]
      _ = a * (a * b) * (b * c) * c := by rw [hab, hbc]
      _ = a ^ 2 * b ^ 2 * c ^ 2 := by simp [sq, mul_assoc]
  have h2 : (b * a * c) * (a * c * b) = a ^ 2 * b ^ 2 * c ^ 2 := by
    calc (b * a * c) * (a * c * b)
        = b * a * (c * a) * c * b := by simp [mul_assoc]
      _ = b * a * (b ^ 2) * c * b := by rw [hca]
      _ = b * a * b * (b * c) * b := by simp [sq, mul_assoc]
      _ = b * a * b * (a ^ 2) * b := by rw [hbc]
      _ = b * (a * b) * a ^ 2 * b := by simp [mul_assoc]
      _ = b * (c ^ 2) * a ^ 2 * b := by rw [hab]
      _ = (b * c) * c * a ^ 2 * b := by simp [sq, mul_assoc]
      _ = (a ^ 2) * (c * a) * a * b := by rw [hbc]; simp [sq, mul_assoc]
      _ = a ^ 2 * b ^ 2 * (a * b) := by rw [hca]; simp [mul_assoc]
      _ = a ^ 2 * b ^ 2 * c ^ 2 := by rw [hab]
  exact h1.trans h2.symm

private lemma shift_a {G : Type*} [Group G] (a b c : G)
    (hbc : b * c = a ^ 2) (hca : c * a = b ^ 2) (hab : a * b = c ^ 2) :
    a * (a * c * b) = (b * a * c) * a ∧
    a * (b * a * c) = (c * b * a) * a ∧
    a * (c * b * a) = (a * c * b) * a := by
  refine ⟨?_, ?_, by simp [mul_assoc]⟩
  · calc a * (a * c * b)
        = (a ^ 2) * c * b := by simp [sq, mul_assoc]
      _ = (b * c) * c * b := by rw [hbc]
      _ = b * (c ^ 2) * b := by simp [sq, mul_assoc]
      _ = b * (a * b) * b := by rw [hab]
      _ = b * a * (b ^ 2) := by simp [sq, mul_assoc]
      _ = b * a * (c * a) := by rw [hca]
      _ = (b * a * c) * a := by simp [mul_assoc]
  · calc a * (b * a * c)
        = (a * b) * a * c := by simp [mul_assoc]
      _ = (c ^ 2) * a * c := by rw [hab]
      _ = c * (c * a) * c := by simp [sq, mul_assoc]
      _ = c * (b ^ 2) * c := by rw [hca]
      _ = c * b * (b * c) := by simp [sq, mul_assoc]
      _ = c * b * (a ^ 2) := by rw [hbc]
      _ = (c * b * a) * a := by simp [sq, mul_assoc]

private lemma solve_first {G : Type*} [Group G] (a b c : G)
    (hbc : b * c = a ^ 2) (hca : c * a = b ^ 2) (hab : a * b = c ^ 2)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (haH : a ∈ Subgroup.closure ({a * c * b, b * a * c, c * b * a} : Set G)) :
    ∀ x y : G, x * y = y * x := by
  let u := a * c * b
  let v := b * a * c
  let w := c * b * a
  let H := Subgroup.closure ({u, v, w} : Set G)
  have huv : u * v = v * u := uv_comm a b c hbc hca hab
  have hvw : v * w = w * v := uv_comm b c a hca hab hbc
  have hwu : w * u = u * w := uv_comm c a b hab hbc hca
  have hH_comm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    intro x hx
    refine Subgroup.closure_induction (p := fun x _ => ∀ y ∈ H, x * y = y * x) ?_ ?_ ?_ ?_ hx
    · intro x hx y hy
      refine Subgroup.closure_induction (p := fun y _ => x * y = y * x) ?_ ?_ ?_ ?_ hy
      · intro y hy'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy'
        rcases hx with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
        · rfl
        · exact huv
        · exact hwu.symm
        · exact huv.symm
        · rfl
        · exact hvw
        · exact hwu
        · exact hvw.symm
        · rfl
      · simp
      · intro y₁ y₂ _ _ h1 h2; calc x * (y₁ * y₂) = (x * y₁) * y₂ := (mul_assoc _ _ _).symm
          _ = (y₁ * x) * y₂ := by rw [h1]
          _ = y₁ * (x * y₂) := mul_assoc _ _ _
          _ = y₁ * (y₂ * x) := by rw [h2]
          _ = (y₁ * y₂) * x := (mul_assoc _ _ _).symm
      · intro y _ hy'
        calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by simp [mul_assoc]
          _ = y⁻¹ * (x * y) * y⁻¹ := by rw [hy']
          _ = y⁻¹ * x := by simp [mul_assoc]
    · simp
    · intro x₁ x₂ _ _ h1 h2 y hy
      calc (x₁ * x₂) * y = x₁ * (x₂ * y) := mul_assoc _ _ _
        _ = x₁ * (y * x₂) := by rw [h2 y hy]
        _ = (x₁ * y) * x₂ := (mul_assoc _ _ _).symm
        _ = (y * x₁) * x₂ := by rw [h1 y hy]
        _ = y * (x₁ * x₂) := mul_assoc _ _ _
    · intro x _ hx' y hy
      calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by simp [mul_assoc]
        _ = x⁻¹ * (x * y) * x⁻¹ := by rw [hx' y hy]
        _ = y * x⁻¹ := by simp [mul_assoc]
  obtain ⟨ha1, ha2, _⟩ := shift_a a b c hbc hca hab
  have hau : a * u = u * a := hH_comm a haH u (Subgroup.subset_closure (by simp [u]))
  have hav : a * v = v * a := hH_comm a haH v (Subgroup.subset_closure (by simp [v]))
  have huv_eq : u = v := mul_right_cancel (show u * a = v * a from hau.symm.trans ha1)
  have hvw_eq : v = w := mul_right_cancel (show v * a = w * a from hav.symm.trans ha2)
  obtain ⟨hb1, hb2, hb3⟩ := shift_a b c a hca hab hbc
  obtain ⟨hc1, hc2, hc3⟩ := shift_a c a b hab hbc hca
  -- note shift_a b c a gives b * v = w * b, b * w = u * b, b * u = v * b
  have hb_comm_H : ∀ z ∈ H, b * z = z * b := by
    intro z hz
    refine Subgroup.closure_induction (p := fun z _ => b * z = z * b) ?_ ?_ ?_ ?_ hz
    · intro z hz'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
      rcases hz' with rfl | rfl | rfl
      · simpa [u, v, w, huv_eq, hvw_eq] using hb3
      · simpa [u, v, w, huv_eq, hvw_eq] using hb1
      · simpa [u, v, w, huv_eq, hvw_eq] using hb2
    · simp
    · intro z₁ z₂ _ _ h1 h2; calc b * (z₁ * z₂) = (b * z₁) * z₂ := (mul_assoc _ _ _).symm
        _ = (z₁ * b) * z₂ := by rw [h1]
        _ = z₁ * (b * z₂) := mul_assoc _ _ _
        _ = z₁ * (z₂ * b) := by rw [h2]
        _ = (z₁ * z₂) * b := (mul_assoc _ _ _).symm
    · intro z _ hz'
      calc b * z⁻¹ = z⁻¹ * (z * b) * z⁻¹ := by simp [mul_assoc]
        _ = z⁻¹ * (b * z) * z⁻¹ := by rw [hz']
        _ = z⁻¹ * b := by simp [mul_assoc]
  have hc_comm_H : ∀ z ∈ H, c * z = z * c := by
    intro z hz
    refine Subgroup.closure_induction (p := fun z _ => c * z = z * c) ?_ ?_ ?_ ?_ hz
    · intro z hz'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
      rcases hz' with rfl | rfl | rfl
      · simpa [u, v, w, huv_eq, hvw_eq] using hc2
      · simpa [u, v, w, huv_eq, hvw_eq] using hc3
      · simpa [u, v, w, huv_eq, hvw_eq] using hc1
    · simp
    · intro z₁ z₂ _ _ h1 h2; calc c * (z₁ * z₂) = (c * z₁) * z₂ := (mul_assoc _ _ _).symm
        _ = (z₁ * c) * z₂ := by rw [h1]
        _ = z₁ * (c * z₂) := mul_assoc _ _ _
        _ = z₁ * (z₂ * c) := by rw [h2]
        _ = (z₁ * z₂) * c := (mul_assoc _ _ _).symm
    · intro z _ hz'
      calc c * z⁻¹ = z⁻¹ * (z * c) * z⁻¹ := by simp [mul_assoc]
        _ = z⁻¹ * (c * z) * z⁻¹ := by rw [hz']
        _ = z⁻¹ * c := by simp [mul_assoc]
  have hab_comm : a * b = b * a := (hb_comm_H a haH).symm
  have hac_comm : a * c = c * a := (hc_comm_H a haH).symm
  have hbc_comm : b * c = c * b := by
    apply mul_left_cancel (a := a)
    calc a * (b * c) = (a * b) * c := (mul_assoc _ _ _).symm
      _ = (b * a) * c := by rw [hab_comm]
      _ = v := by simp [v, mul_assoc]
      _ = u := huv_eq.symm
      _ = a * (c * b) := by simp [u, mul_assoc]
  have hgen_comm : ∀ x ∈ Subgroup.closure ({a, b, c} : Set G),
      ∀ y ∈ Subgroup.closure ({a, b, c} : Set G), x * y = y * x := by
    intro x hx
    refine Subgroup.closure_induction (p := fun x _ =>
        ∀ y ∈ Subgroup.closure ({a, b, c} : Set G), x * y = y * x) ?_ ?_ ?_ ?_ hx
    · intro x hx y hy
      refine Subgroup.closure_induction (p := fun y _ => x * y = y * x) ?_ ?_ ?_ ?_ hy
      · intro y hy'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy'
        rcases hx with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
        · rfl
        · exact hab_comm
        · exact hac_comm
        · exact hab_comm.symm
        · rfl
        · exact hbc_comm
        · exact hac_comm.symm
        · exact hbc_comm.symm
        · rfl
      · simp
      · intro y₁ y₂ _ _ h1 h2; calc x * (y₁ * y₂) = (x * y₁) * y₂ := (mul_assoc _ _ _).symm
          _ = (y₁ * x) * y₂ := by rw [h1]
          _ = y₁ * (x * y₂) := mul_assoc _ _ _
          _ = y₁ * (y₂ * x) := by rw [h2]
          _ = (y₁ * y₂) * x := (mul_assoc _ _ _).symm
      · intro y _ hy'
        calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by simp [mul_assoc]
          _ = y⁻¹ * (x * y) * y⁻¹ := by rw [hy']
          _ = y⁻¹ * x := by simp [mul_assoc]
    · simp
    · intro x₁ x₂ _ _ h1 h2 y hy
      calc (x₁ * x₂) * y = x₁ * (x₂ * y) := mul_assoc _ _ _
        _ = x₁ * (y * x₂) := by rw [h2 y hy]
        _ = (x₁ * y) * x₂ := (mul_assoc _ _ _).symm
        _ = (y * x₁) * x₂ := by rw [h1 y hy]
        _ = y * (x₁ * x₂) := mul_assoc _ _ _
    · intro x _ hx' y hy
      calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by simp [mul_assoc]
        _ = x⁻¹ * (x * y) * x⁻¹ := by rw [hx' y hy]
        _ = y * x⁻¹ := by simp [mul_assoc]
  intro x y
  exact hgen_comm x (hgen.symm ▸ Subgroup.mem_top x) y (hgen.symm ▸ Subgroup.mem_top y)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907.main := by
  intro G _ a b c hbc hca hab hgen hmem
  rcases hmem with ha | hb | hc
  · exact solve_first a b c hbc hca hab hgen ha
  · have hgen' : Subgroup.closure ({b, c, a} : Set G) = ⊤ := by
      convert hgen using 2; ext x; simp [or_comm, or_left_comm]
    have hb' : b ∈ Subgroup.closure ({b * a * c, c * b * a, a * c * b} : Set G) := by
      convert hb using 2; ext x; simp [or_comm, or_left_comm]
    exact solve_first b c a hca hab hbc hgen' hb'
  · have hgen' : Subgroup.closure ({c, a, b} : Set G) = ⊤ := by
      convert hgen using 2; ext x; simp [or_comm, or_left_comm]
    have hc' : c ∈ Subgroup.closure ({c * b * a, a * c * b, b * a * c} : Set G) := by
      convert hc using 2; ext x; simp [or_comm, or_assoc]
    exact solve_first c a b hab hbc hca hgen' hc'
