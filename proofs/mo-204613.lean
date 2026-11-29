import OMAStatements.S_mo_204613
import Mathlib

open OMA.S_mo_204613 Finset

theorem OMA.ys_mem_row {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    (σ : Equiv.Perm (Fin r)) :
    σ ∈ rowPerms T ↔ ∀ i, (T (σ i) : ℕ × ℕ).1 = (T i : ℕ × ℕ).1 := by
  simp [rowPerms]

theorem OMA.ys_mem_col {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    (σ : Equiv.Perm (Fin r)) :
    σ ∈ colPerms T ↔ ∀ i, (T (σ i) : ℕ × ℕ).2 = (T i : ℕ × ℕ).2 := by
  simp [colPerms]

theorem OMA.ys_row_mul {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {σ τ : Equiv.Perm (Fin r)} (hσ : σ ∈ rowPerms T) (hτ : τ ∈ rowPerms T) :
    σ * τ ∈ rowPerms T := by
  rw [OMA.ys_mem_row] at *
  intro i
  simp only [Equiv.Perm.mul_apply]
  rw [hσ, hτ]

theorem OMA.ys_row_inv {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {σ : Equiv.Perm (Fin r)} (hσ : σ ∈ rowPerms T) : σ⁻¹ ∈ rowPerms T := by
  rw [OMA.ys_mem_row] at *
  intro i
  have := hσ (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i by simp] at this
  exact this.symm

theorem OMA.ys_col_mul {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {σ τ : Equiv.Perm (Fin r)} (hσ : σ ∈ colPerms T) (hτ : τ ∈ colPerms T) :
    σ * τ ∈ colPerms T := by
  rw [OMA.ys_mem_col] at *
  intro i
  simp only [Equiv.Perm.mul_apply]
  rw [hσ, hτ]

theorem OMA.ys_col_inv {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {σ : Equiv.Perm (Fin r)} (hσ : σ ∈ colPerms T) : σ⁻¹ ∈ colPerms T := by
  rw [OMA.ys_mem_col] at *
  intro i
  have := hσ (σ⁻¹ i)
  rw [show σ (σ⁻¹ i) = i by simp] at this
  exact this.symm

theorem OMA.ys_inter {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {σ : Equiv.Perm (Fin r)} (h1 : σ ∈ rowPerms T) (h2 : σ ∈ colPerms T) : σ = 1 := by
  rw [OMA.ys_mem_row] at h1
  rw [OMA.ys_mem_col] at h2
  refine Equiv.ext fun i => ?_
  have : T (σ i) = T i := Subtype.ext (Prod.ext (h1 i) (h2 i))
  exact T.injective this

theorem OMA.ys_unique {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {p p' q q' : Equiv.Perm (Fin r)}
    (hp : p ∈ rowPerms T) (hp' : p' ∈ rowPerms T) (hq : q ∈ colPerms T) (hq' : q' ∈ colPerms T)
    (h : p * q = p' * q') : p = p' ∧ q = q' := by
  have e : p'⁻¹ * p = q' * q⁻¹ := by
    calc p'⁻¹ * p = p'⁻¹ * (p * q) * q⁻¹ := by group
      _ = p'⁻¹ * (p' * q') * q⁻¹ := by rw [h]
      _ = q' * q⁻¹ := by group
  have h1 : p'⁻¹ * p ∈ rowPerms T := OMA.ys_row_mul T (OMA.ys_row_inv T hp') hp
  have h2 : p'⁻¹ * p ∈ colPerms T := e ▸ OMA.ys_col_mul T hq' (OMA.ys_col_inv T hq)
  have h3 := OMA.ys_inter T h1 h2
  rw [inv_mul_eq_one] at h3
  subst h3
  exact ⟨rfl, mul_left_cancel h⟩

theorem OMA.ys_coeff {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    (g : Equiv.Perm (Fin r)) :
    (youngSym T).coeff g = ∑ p ∈ rowPerms T, ∑ q ∈ colPerms T,
      if p * q = g then ((Equiv.Perm.sign q : ℤ) : ℂ) else 0 := by
  simp [youngSym, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

theorem OMA.ys_coeff_pq {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {p q : Equiv.Perm (Fin r)} (hp : p ∈ rowPerms T) (hq : q ∈ colPerms T) :
    (youngSym T).coeff (p * q) = ((Equiv.Perm.sign q : ℤ) : ℂ) := by
  rw [OMA.ys_coeff]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp
    · intro q' hq' hne
      rw [if_neg]
      intro h
      exact hne (OMA.ys_unique T hp hp hq' hq h).2
    · intro h
      exact absurd hq h
  · intro p' hp' hne
    apply Finset.sum_eq_zero
    intro q' hq'
    rw [if_neg]
    intro h
    exact hne (OMA.ys_unique T hp' hp hq' hq h).1
  · intro h
    exact absurd hp h

theorem OMA.ys_coeff_not {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {g : Equiv.Perm (Fin r)} (hg : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) :
    (youngSym T).coeff g = 0 := by
  rw [OMA.ys_coeff]
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  rw [if_neg]
  intro h
  exact hg p hp q hq h.symm

theorem OMA.ys_left {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {p : Equiv.Perm (Fin r)} (hp : p ∈ rowPerms T) :
    MonoidAlgebra.single p (1 : ℂ) * youngSym T = youngSym T := by
  unfold youngSym
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  refine Finset.sum_nbij' (fun p' => p * p') (fun p' => p⁻¹ * p') ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact OMA.ys_row_mul T hp ha
  · intro a ha
    exact OMA.ys_row_mul T (OMA.ys_row_inv T hp) ha
  · intro a ha
    simp
  · intro a ha
    simp
  · intro a ha
    simp [mul_assoc]

theorem OMA.ys_sq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem OMA.ys_right {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    {q : Equiv.Perm (Fin r)} (hq : q ∈ colPerms T) :
    youngSym T * MonoidAlgebra.single q (1 : ℂ) =
      ((Equiv.Perm.sign q : ℤ) : ℂ) • youngSym T := by
  unfold youngSym
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_mul, Finset.smul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single]
  refine Finset.sum_nbij' (fun q' => q' * q) (fun q' => q' * q⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact OMA.ys_col_mul T ha hq
  · intro a ha
    exact OMA.ys_col_mul T ha (OMA.ys_col_inv T hq)
  · intro a ha
    simp
  · intro a ha
    simp
  · intro a ha
    rw [smul_eq_mul, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc]
    congr 1
    linear_combination (-((Equiv.Perm.sign a : ℤ) : ℂ)) * OMA.ys_sq (Equiv.Perm.sign q)

theorem OMA.ys_trace {G : Type*} [Group G] [Fintype G] (a b : MonoidAlgebra ℂ G) :
    (a * b).coeff 1 = ∑ g, a.coeff g * b.coeff g⁻¹ := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  · simp
  · intro i
    simp

theorem OMA.ys_trace_comm {G : Type*} [Group G] [Fintype G] (a b : MonoidAlgebra ℂ G) :
    (a * b).coeff 1 = (b * a).coeff 1 := by
  rw [OMA.ys_trace, OMA.ys_trace]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ ?_
  intro g
  rw [Equiv.inv_apply, inv_inv, mul_comm]

theorem OMA.ys_stepA {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells) (g : Equiv.Perm (Fin r))
    (H : ∀ u v, (T u : ℕ × ℕ).2 = (T v : ℕ × ℕ).2 →
      (T (g u) : ℕ × ℕ).1 = (T (g v) : ℕ × ℕ).1 → u = v) :
    ∀ u, (T (g u) : ℕ × ℕ).1 < μ.colLen (T u : ℕ × ℕ).2 := by
  classical
  have C1 : ∀ j, (univ.filter (fun w : Fin r => (T w : ℕ × ℕ).2 = j)).card ≤ μ.colLen j := by
    intro j
    calc (univ.filter (fun w : Fin r => (T w : ℕ × ℕ).2 = j)).card
        ≤ (range (μ.colLen j)).card := by
          apply Finset.card_le_card_of_injOn (fun w => (T w : ℕ × ℕ).1)
          · intro w hw
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hw ⊢
            have hm : ((T w : ℕ × ℕ).1, (T w : ℕ × ℕ).2) ∈ μ := (T w).2
            rw [← hw]
            exact YoungDiagram.mem_iff_lt_colLen.1 hm
          · intro w hw w' hw' h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
            exact T.injective (Subtype.ext (Prod.ext h (hw.trans hw'.symm)))
      _ = μ.colLen j := card_range _
  have C2 : ∀ j K, (univ.filter (fun u : Fin r =>
      (T (g u) : ℕ × ℕ).1 < K ∧ (T u : ℕ × ℕ).2 = j)).card ≤ K := by
    intro j K
    calc _ ≤ (range K).card := by
          apply Finset.card_le_card_of_injOn (fun u => (T (g u) : ℕ × ℕ).1)
          · intro u hu
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range] at hu ⊢
            exact hu.1
          · intro u hu v hv h
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
            exact H u v (hu.2.trans hv.2.symm) h
      _ = K := card_range _
  have C2' : ∀ j K, (univ.filter (fun u : Fin r =>
      (T (g u) : ℕ × ℕ).1 < K ∧ (T u : ℕ × ℕ).2 = j)).card ≤
      (univ.filter (fun w : Fin r => (T w : ℕ × ℕ).2 = j)).card := by
    intro j K
    apply Finset.card_le_card
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  have C3 : ∀ j K, min K (μ.colLen j) ≤ (univ.filter (fun w : Fin r =>
      (T w : ℕ × ℕ).1 < K ∧ (T w : ℕ × ℕ).2 = j)).card := by
    intro j K
    calc min K (μ.colLen j) = (range (min K (μ.colLen j))).card := (card_range _).symm
      _ ≤ ((univ.filter (fun w : Fin r => (T w : ℕ × ℕ).1 < K ∧ (T w : ℕ × ℕ).2 = j)).image
            (fun w => (T w : ℕ × ℕ).1)).card := by
          apply Finset.card_le_card
          intro k hk
          rw [Finset.mem_range, lt_min_iff] at hk
          have hm : (k, j) ∈ μ.cells := YoungDiagram.mem_iff_lt_colLen.2 hk.2
          rw [Finset.mem_image]
          refine ⟨T.symm ⟨(k, j), hm⟩, ?_, ?_⟩
          · simp [hk.1]
          · simp
      _ ≤ _ := Finset.card_image_le
  have hsum : ∀ K, ∑ j ∈ univ.image (fun w : Fin r => (T w : ℕ × ℕ).2),
      (univ.filter (fun u : Fin r => (T (g u) : ℕ × ℕ).1 < K ∧ (T u : ℕ × ℕ).2 = j)).card =
      ∑ j ∈ univ.image (fun w : Fin r => (T w : ℕ × ℕ).2),
      (univ.filter (fun w : Fin r => (T w : ℕ × ℕ).1 < K ∧ (T w : ℕ × ℕ).2 = j)).card := by
    intro K
    have e1 := Finset.card_eq_sum_card_fiberwise (f := fun w : Fin r => (T w : ℕ × ℕ).2)
      (s := univ.filter (fun u : Fin r => (T (g u) : ℕ × ℕ).1 < K))
      (t := univ.image (fun w : Fin r => (T w : ℕ × ℕ).2)) (by intro u _; simp)
    have e2 := Finset.card_eq_sum_card_fiberwise (f := fun w : Fin r => (T w : ℕ × ℕ).2)
      (s := univ.filter (fun w : Fin r => (T w : ℕ × ℕ).1 < K))
      (t := univ.image (fun w : Fin r => (T w : ℕ × ℕ).2)) (by intro u _; simp)
    simp only [Finset.filter_filter] at e1 e2
    rw [← e1, ← e2]
    exact Finset.card_equiv g (by intro u; simp)
  have heq : ∀ K, ∀ j ∈ univ.image (fun w : Fin r => (T w : ℕ × ℕ).2),
      (univ.filter (fun u : Fin r => (T (g u) : ℕ × ℕ).1 < K ∧ (T u : ℕ × ℕ).2 = j)).card =
      (univ.filter (fun w : Fin r => (T w : ℕ × ℕ).1 < K ∧ (T w : ℕ × ℕ).2 = j)).card := by
    intro K
    refine (Finset.sum_eq_sum_iff_of_le ?_).1 (hsum K)
    intro j _
    calc _ ≤ min K (μ.colLen j) := le_min (C2 j K) ((C2' j K).trans (C1 j))
      _ ≤ _ := C3 j K
  have final : ∀ j, ∀ u : Fin r, (T u : ℕ × ℕ).2 = j → (T (g u) : ℕ × ℕ).1 < μ.colLen j := by
    intro j u hu
    have hjmem : j ∈ univ.image (fun w : Fin r => (T w : ℕ × ℕ).2) :=
      Finset.mem_image.2 ⟨u, Finset.mem_univ _, hu⟩
    have h1 := heq (μ.colLen j) j hjmem
    have h2 := C3 j (μ.colLen j)
    rw [min_self] at h2
    have hsub : univ.filter (fun v : Fin r =>
        (T (g v) : ℕ × ℕ).1 < μ.colLen j ∧ (T v : ℕ × ℕ).2 = j) ⊆
        univ.filter (fun w : Fin r => (T w : ℕ × ℕ).2 = j) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact hv.2
    have hfeq := Finset.eq_of_subset_of_card_le hsub (by rw [h1]; exact (C1 j).trans h2)
    have hu' : u ∈ univ.filter (fun w : Fin r => (T w : ℕ × ℕ).2 = j) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
    rw [← hfeq] at hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    exact hu'.1
  intro u
  exact final _ u rfl

theorem OMA.ys_swap_row {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells) {a b : Fin r}
    (h : (T a : ℕ × ℕ).1 = (T b : ℕ × ℕ).1) : Equiv.swap a b ∈ rowPerms T := by
  rw [OMA.ys_mem_row]
  intro i
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact h.symm
  · rw [h2]
    exact h
  · rfl

theorem OMA.ys_swap_col {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells) {a b : Fin r}
    (h : (T a : ℕ × ℕ).2 = (T b : ℕ × ℕ).2) : Equiv.swap a b ∈ colPerms T := by
  rw [OMA.ys_mem_col]
  intro i
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]
    exact h.symm
  · rw [h2]
    exact h
  · rfl

theorem OMA.ys_vn {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells) (g : Equiv.Perm (Fin r))
    (hg : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) :
    ∃ u v, u ≠ v ∧ (T u : ℕ × ℕ).2 = (T v : ℕ × ℕ).2 ∧
      (T (g u) : ℕ × ℕ).1 = (T (g v) : ℕ × ℕ).1 := by
  by_contra hne
  have H : ∀ u v, (T u : ℕ × ℕ).2 = (T v : ℕ × ℕ).2 →
      (T (g u) : ℕ × ℕ).1 = (T (g v) : ℕ × ℕ).1 → u = v := by
    intro u v h1 h2
    by_contra h
    exact hne ⟨u, v, h, h1, h2⟩
  have hA := OMA.ys_stepA T g H
  have hmem : ∀ u, ((T (g u) : ℕ × ℕ).1, (T u : ℕ × ℕ).2) ∈ μ.cells := fun u =>
    YoungDiagram.mem_iff_lt_colLen.2 (hA u)
  let σf : Fin r → Fin r := fun u => T.symm ⟨((T (g u) : ℕ × ℕ).1, (T u : ℕ × ℕ).2), hmem u⟩
  have hσTf : ∀ u, (T (σf u) : ℕ × ℕ) = ((T (g u) : ℕ × ℕ).1, (T u : ℕ × ℕ).2) := by
    intro u
    simp [σf]
  have hinj : Function.Injective σf := by
    intro u v huv
    have h := congrArg (fun w => (T w : ℕ × ℕ)) huv
    simp only [hσTf, Prod.mk.injEq] at h
    exact H u v h.2 h.1
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hinj)
  have hσT : ∀ u, (T (σ u) : ℕ × ℕ) = ((T (g u) : ℕ × ℕ).1, (T u : ℕ × ℕ).2) :=
    fun u => hσTf u
  have hσ : σ ∈ colPerms T := by
    rw [OMA.ys_mem_col]
    intro i
    rw [hσT]
  have hp : g * σ⁻¹ ∈ rowPerms T := by
    rw [OMA.ys_mem_row]
    intro i
    have h1 := hσT (σ⁻¹ i)
    rw [show σ (σ⁻¹ i) = i by simp] at h1
    rw [Equiv.Perm.mul_apply, h1]
  exact hg (g * σ⁻¹) hp σ hσ (inv_mul_cancel_right g σ).symm

theorem OMA.ys_key {r : ℕ} {μ : YoungDiagram} (T : Fin r ≃ μ.cells)
    (y : MonoidAlgebra ℂ (Equiv.Perm (Fin r)))
    (hy : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T,
      MonoidAlgebra.single p (1 : ℂ) * y * MonoidAlgebra.single q (1 : ℂ) =
        ((Equiv.Perm.sign q : ℤ) : ℂ) • y) :
    y = y.coeff 1 • youngSym T := by
  have hc : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, ∀ h,
      y.coeff (p⁻¹ * (h * q⁻¹)) = ((Equiv.Perm.sign q : ℤ) : ℂ) * y.coeff h := by
    intro p hp q hq h
    have := congrArg (fun z => z.coeff h) (hy p hp q hq)
    simpa [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply] using this
  have ha : ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T,
      y.coeff (p * q) = ((Equiv.Perm.sign q : ℤ) : ℂ) * y.coeff 1 := by
    intro p hp q hq
    have := hc p⁻¹ (OMA.ys_row_inv T hp) q⁻¹ (OMA.ys_col_inv T hq) 1
    simpa using this
  have hb : ∀ g, (∀ p ∈ rowPerms T, ∀ q ∈ colPerms T, g ≠ p * q) → y.coeff g = 0 := by
    intro g hg
    obtain ⟨u, v, huv, hcol, hrow⟩ := OMA.ys_vn T g hg
    have ht := OMA.ys_swap_row T hrow
    have ht' := OMA.ys_swap_col T hcol
    have h3 := hc _ ht _ ht' g
    have e : (Equiv.swap (g u) (g v))⁻¹ * (g * (Equiv.swap u v)⁻¹) = g := by
      rw [Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_apply_apply]
      simp [mul_assoc]
    rw [e, Equiv.Perm.sign_swap huv] at h3
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h3
    linear_combination h3 / 2
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases hg : ∃ p ∈ rowPerms T, ∃ q ∈ colPerms T, g = p * q
  · obtain ⟨p, hp, q, hq, rfl⟩ := hg
    rw [OMA.ys_coeff_pq T hp hq, ha p hp q hq, mul_comm]
  · push_neg at hg
    rw [hb g hg, OMA.ys_coeff_not T hg, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_204613.main := by
  intro r μ T
  refine ⟨fun p hp q hq => OMA.ys_coeff_pq T hp hq, fun g hg => OMA.ys_coeff_not T hg, ?_⟩
  intro x
  have inv_y : ∀ y : MonoidAlgebra ℂ (Equiv.Perm (Fin r)), ∀ p ∈ rowPerms T, ∀ q ∈ colPerms T,
      MonoidAlgebra.single p (1:ℂ) * (youngSym T * y * youngSym T) *
          MonoidAlgebra.single q (1:ℂ) =
        ((Equiv.Perm.sign q : ℤ) : ℂ) • (youngSym T * y * youngSym T) := by
    intro y p hp q hq
    calc MonoidAlgebra.single p (1:ℂ) * (youngSym T * y * youngSym T) *
          MonoidAlgebra.single q (1:ℂ)
        = (MonoidAlgebra.single p (1:ℂ) * youngSym T) * y *
            (youngSym T * MonoidAlgebra.single q (1:ℂ)) := by
          simp only [mul_assoc]
      _ = youngSym T * y * (((Equiv.Perm.sign q : ℤ) : ℂ) • youngSym T) := by
          rw [OMA.ys_left T hp, OMA.ys_right T hq]
      _ = ((Equiv.Perm.sign q : ℤ) : ℂ) • (youngSym T * y * youngSym T) := by
          rw [mul_smul_comm]
  have h1 := OMA.ys_key T _ (inv_y x)
  have h2 := OMA.ys_key T _ (inv_y 1)
  rw [mul_one] at h2
  rw [h1]
  congr 1
  calc (youngSym T * x * youngSym T).coeff 1
      = (x * (youngSym T * youngSym T)).coeff 1 := by
        rw [mul_assoc (youngSym T) x (youngSym T),
          OMA.ys_trace_comm (youngSym T) (x * youngSym T), mul_assoc]
    _ = (x * ((youngSym T * youngSym T).coeff 1 • youngSym T)).coeff 1 := by
        rw [← h2]
    _ = (youngSym T * youngSym T).coeff 1 * (x * youngSym T).coeff 1 := by
        rw [mul_smul_comm, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    _ = _ := by rw [OMA.ys_trace x (youngSym T)]
