import OMAStatements.S_mo_203588

open OMA.S_mo_203588 Set
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_203588.main := by
  classical
  intro n a b
  let I := Diagonal n ⊕ Diagonal n
  let E := I → ℝ
  let target : E := Sum.elim a b
  let vertex : Cell n → E := fun p =>
    Pi.single (.inl (anti p)) 1 + Pi.single (.inr (diag p)) 1
  let H := convexHull ℝ (Set.range vertex)
  have hfeas : (∃ w, Feasible a b w) ↔ target ∈ H := by
    unfold H
    rw [convexHull_range_eq_exists_affineCombination]
    have hanti (i : Diagonal n) (p : Cell n) :
        vertex p (Sum.inl i) = if anti p = i then 1 else 0 := by
      change ((Pi.single (Sum.inl (anti p)) 1 + Pi.single (Sum.inr (diag p)) 1) :
        (Diagonal n ⊕ Diagonal n) → ℝ) (.inl i) = _
      simp [Pi.single_apply, eq_comm]
    have hdiag (i : Diagonal n) (p : Cell n) :
        vertex p (Sum.inr i) = if diag p = i then 1 else 0 := by
      change ((Pi.single (Sum.inl (anti p)) 1 + Pi.single (Sum.inr (diag p)) 1) :
        (Diagonal n ⊕ Diagonal n) → ℝ) (.inr i) = _
      simp [Pi.single_apply, eq_comm]
    have coordinate (w : Cell n → ℝ) (hw : (∑ p, w p) = 1) :
        (Finset.univ.affineCombination ℝ vertex w = target) ↔
          (∀ i, (∑ p with anti p = i, w p) = a i) ∧ (∀ i, (∑ p with diag p = i, w p) = b i) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      constructor
      · intro h
        constructor
        · intro i
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hanti, mul_ite, mul_one,
            mul_zero, ← Finset.sum_filter, target, Sum.elim_inl, Sum.elim_inr] using congrFun h (.inl i)
        · intro i
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdiag, mul_ite, mul_one,
            mul_zero, ← Finset.sum_filter, target, Sum.elim_inl, Sum.elim_inr] using congrFun h (.inr i)
      · rintro ⟨ha, hb⟩
        funext i
        cases i with
        | inl i =>
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hanti, mul_ite, mul_one,
            mul_zero, ← Finset.sum_filter, target, Sum.elim_inl, Sum.elim_inr] using ha i
        | inr i =>
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdiag, mul_ite, mul_one,
            mul_zero, ← Finset.sum_filter, target, Sum.elim_inl, Sum.elim_inr] using hb i
    constructor
    · rintro ⟨w, hp, hs, ha, hb⟩
      exact ⟨Finset.univ, w, fun p _ => (hp p).1, hs, (coordinate w hs).mpr ⟨ha, hb⟩⟩
    · rintro ⟨s, w, hw, hs, he⟩
      let W : Cell n → ℝ := fun p => if p ∈ s then w p else 0
      have hnonneg (p : Cell n) : 0 ≤ W p := by
        by_cases hp : p ∈ s <;> simp [W, hp, hw]
      have hsum : (∑ p, W p) = 1 := by
        calc
          _ = ∑ p ∈ s, W p := (Finset.sum_subset (Finset.subset_univ _) (by
            intro i _ hi
            simp [W, hi])).symm
          _ = ∑ p ∈ s, w p := Finset.sum_congr rfl (by intro i hi; simp [W, hi])
          _ = _ := hs
      have hupper (p : Cell n) : W p ≤ 1 :=
        hsum ▸ Finset.single_le_sum (fun q _ => hnonneg q) (Finset.mem_univ p)
      have hac : Finset.univ.affineCombination ℝ vertex W = target := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
        calc
          _ = ∑ p ∈ s, W p • vertex p := (Finset.sum_subset (Finset.subset_univ _) (by
            intro i _ hi
            simp [W, hi])).symm
          _ = ∑ p ∈ s, w p • vertex p := Finset.sum_congr rfl (by
            intro i hi
            simp [W, hi])
          _ = _ := he
      exact ⟨W, fun p => ⟨hnonneg p, hupper p⟩, hsum, (coordinate W hsum).mp hac⟩
  rw [hfeas]
  constructor
  · intro ht u v c hv
    let weight : I → ℝ := Sum.elim u v
    let l : E →ₗ[ℝ] ℝ := ∑ i : I, weight i • LinearMap.proj i
    have hL (x : E) : l x = ∑ i : I, weight i * x i := by
      simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rfl
    have hone (i : I) : l (Pi.single i 1) = weight i := by
      rw [hL, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    have hvertex (p : Cell n) : l (vertex p) = u (anti p) + v (diag p) := by
      simp [vertex, map_add, hone, weight]
    have htL : l target = (∑ i, u i * a i) + (∑ i, v i * b i) := by
      rw [hL, Fintype.sum_sum_type]
      rfl
    have hmem : target ∈ {x : E | l x ≤ c} := by
      apply (convexHull_min ?_ ((convex_Iic c).linear_preimage l)) ht
      rintro _ ⟨p, rfl⟩
      show l (vertex p) ≤ c
      rw [hvertex]
      exact hv p
    exact htL ▸ hmem
  · intro h
    by_contra ht
    obtain ⟨l, c, hbelow, habove⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range vertex))
      ((Set.finite_range vertex).isClosed_convexHull ℝ) ht
    let weight : I → ℝ := fun i => l (Pi.single i 1)
    have hL (x : E) : l x = ∑ i : I, weight i * x i := by
      have hrepr : (∑ i : I, x i • (Pi.single i (1 : ℝ) : E)) = x := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [hi.symm]
        · simp
      rw [← hrepr, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      change x i * weight i = weight i * (∑ j : I, x j • (Pi.single j (1 : ℝ) : E)) i
      rw [hrepr, mul_comm]
    let u : Diagonal n → ℝ := fun i => weight (.inl i)
    let v : Diagonal n → ℝ := fun i => weight (.inr i)
    have hvertex (p : Cell n) : u (anti p) + v (diag p) ≤ c := by
      have hv : vertex p ∈ H := subset_convexHull ℝ (Set.range vertex) (Set.mem_range_self p)
      simpa only [vertex, map_add, u, v, weight] using (hbelow _ hv).le
    have htarget := h u v c hvertex
    rw [hL, Fintype.sum_sum_type] at habove
    exact habove.not_ge htarget
