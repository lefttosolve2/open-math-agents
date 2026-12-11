import OMAStatements.S_mo_491075

/-!
# Proof of Zariski density of torsion points of a formal group law of finite height

Source: https://mathoverflow.net/questions/491075
-/

namespace OMA.P491075

open OMA.S_mo_491075 MvPowerSeries

section FormalGroupBasic

variable {R : Type*} [CommRing R] {d : ℕ}

lemma hasSubst_zero_const {σ τ : Type*} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero ha

lemma hasSubst_sumElim {σ₁ σ₂ τ : Type*} [Finite σ₁] [Finite σ₂]
    {a : σ₁ → MvPowerSeries τ R} {b : σ₂ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ j, constantCoeff (b j) = 0) :
    HasSubst (Sum.elim a b) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (i | j)
  · exact ha i
  · exact hb j

lemma subst_zero_series {σ τ : Type*} {a : σ → MvPowerSeries τ R} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries σ R) = 0 := by
  rw [← substAlgHom_apply ha, map_zero]

lemma fgl_constantCoeff_zero (F : FormalGroupLaw R d) (i : Fin d) :
    constantCoeff (F.series i) = 0 := by
  let u : Fin d ⊕ Fin d → MvPowerSeries (Fin d) R := Sum.elim (fun _ => 0) X
  have hu0 : ∀ s, constantCoeff (u s) = 0 := by
    rintro (j | j)
    · exact map_zero _
    · exact constantCoeff_X _
  have hs : HasSubst u := hasSubst_zero_const hu0
  have h := congrArg constantCoeff (F.left_id i)
  change constantCoeff (subst u (F.series i)) = constantCoeff (X i) at h
  rw [constantCoeff_X, constantCoeff_subst hs (F.series i)] at h
  rw [finsum_eq_single _ 0] at h
  · simpa [coeff_zero_eq_constantCoeff] using h
  · intro α hα
    obtain ⟨s, hs0⟩ : ∃ s, α s ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
    have hprod : constantCoeff (α.prod fun t k => (u t) ^ k) = 0 := by
      rw [map_finsuppProd, Finsupp.prod]
      apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs0)
      rw [map_pow, hu0 s, zero_pow hs0]
    rw [hprod, smul_zero]

lemma evalF_constantCoeff_zero (F : FormalGroupLaw R d) {τ : Type*}
    {a b : Fin d → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (i : Fin d) :
    constantCoeff (evalF F.series a b i) = 0 := by
  rw [evalF]
  exact constantCoeff_subst_eq_zero (hasSubst_sumElim ha hb)
    (by rintro (j | j); exacts [ha j, hb j]) (fgl_constantCoeff_zero F i)

lemma evalF_left_id (F : FormalGroupLaw R d) {τ : Type*}
    {b : Fin d → MvPowerSeries τ R} (hb : ∀ i, constantCoeff (b i) = 0) (i : Fin d) :
    evalF F.series (fun _ => 0) b i = b i := by
  have hs1 : HasSubst (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R))
      (X : Fin d → MvPowerSeries (Fin d) R)) :=
    hasSubst_sumElim (fun _ => map_zero _) (fun _ => constantCoeff_X _)
  have hs2 : HasSubst b := hasSubst_zero_const hb
  have h := congrArg (subst b) (F.left_id i)
  rw [evalF, subst_X hs2, subst_comp_subst_apply hs1 hs2] at h
  have heq : (fun s => subst b (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R))
      (X : Fin d → MvPowerSeries (Fin d) R) s)) = Sum.elim (fun _ => 0) b := by
    funext s
    cases s with
    | inl j => exact subst_zero_series hs2
    | inr j => exact subst_X hs2 j
  rw [heq] at h
  exact h

lemma evalF_right_id (F : FormalGroupLaw R d) {τ : Type*}
    {a : Fin d → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0) (i : Fin d) :
    evalF F.series a (fun _ => 0) i = a i := by
  have hs1 : HasSubst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R)
      (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R))) :=
    hasSubst_sumElim (fun _ => constantCoeff_X _) (fun _ => map_zero _)
  have hs2 : HasSubst a := hasSubst_zero_const ha
  have h := congrArg (subst a) (F.right_id i)
  rw [evalF, subst_X hs2, subst_comp_subst_apply hs1 hs2] at h
  have heq : (fun s => subst a (Sum.elim (X : Fin d → MvPowerSeries (Fin d) R)
      (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R)) s)) = Sum.elim a (fun _ => 0) := by
    funext s
    cases s with
    | inl j => exact subst_X hs2 j
    | inr j => exact subst_zero_series hs2
  rw [heq] at h
  exact h

lemma evalF_comm (F : FormalGroupLaw R d) {τ : Type*}
    {a b : Fin d → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (i : Fin d) :
    evalF F.series b a i = evalF F.series a b i := by
  have hs1 : HasSubst (Sum.elim (fun j : Fin d => (X (Sum.inr j) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (fun j : Fin d => X (Sum.inl j))) :=
    hasSubst_sumElim (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _)
  have hs2 : HasSubst (Sum.elim a b) := hasSubst_sumElim ha hb
  have h := congrArg (subst (Sum.elim a b)) (F.comm i)
  rw [evalF, subst_comp_subst_apply hs1 hs2] at h
  have heq : (fun s => subst (Sum.elim a b)
      (Sum.elim (fun j : Fin d => (X (Sum.inr j) : MvPowerSeries (Fin d ⊕ Fin d) R))
        (fun j : Fin d => X (Sum.inl j)) s)) = Sum.elim b a := by
    funext s
    cases s with
    | inl j => exact subst_X hs2 (Sum.inr j)
    | inr j => exact subst_X hs2 (Sum.inl j)
  rw [heq] at h
  exact h

lemma evalF_assoc (F : FormalGroupLaw R d) {τ : Type*}
    {a b c : Fin d → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0) (i : Fin d) :
    evalF F.series (evalF F.series a b) c i =
      evalF F.series a (evalF F.series b c) i := by
  let u : (Fin d ⊕ Fin d) ⊕ Fin d → MvPowerSeries τ R := Sum.elim (Sum.elim a b) c
  have hu : HasSubst u := by
    apply hasSubst_of_constantCoeff_zero
    rintro ((j | j) | j)
    · exact ha j
    · exact hb j
    · exact hc j
  let x1 : Fin d → MvPowerSeries ((Fin d ⊕ Fin d) ⊕ Fin d) R := fun j => X (Sum.inl (Sum.inl j))
  let x2 : Fin d → MvPowerSeries ((Fin d ⊕ Fin d) ⊕ Fin d) R := fun j => X (Sum.inl (Sum.inr j))
  let x3 : Fin d → MvPowerSeries ((Fin d ⊕ Fin d) ⊕ Fin d) R := fun j => X (Sum.inr j)
  have hx1 : ∀ j, constantCoeff (x1 j) = 0 := fun _ => constantCoeff_X _
  have hx2 : ∀ j, constantCoeff (x2 j) = 0 := fun _ => constantCoeff_X _
  have hx3 : ∀ j, constantCoeff (x3 j) = 0 := fun _ => constantCoeff_X _
  have hsL : HasSubst (Sum.elim (evalF F.series x1 x2) x3) :=
    hasSubst_sumElim (fun j => evalF_constantCoeff_zero F hx1 hx2 j) hx3
  have hsR : HasSubst (Sum.elim x1 (evalF F.series x2 x3)) :=
    hasSubst_sumElim hx1 (fun j => evalF_constantCoeff_zero F hx2 hx3 j)
  have h := congrArg (subst u) (F.assoc i)
  change subst u (subst (Sum.elim (evalF F.series x1 x2) x3) (F.series i)) =
    subst u (subst (Sum.elim x1 (evalF F.series x2 x3)) (F.series i)) at h
  rw [subst_comp_subst_apply hsL hu, subst_comp_subst_apply hsR hu] at h
  have hL : (fun s => subst u (Sum.elim (evalF F.series x1 x2) x3 s)) =
      Sum.elim (evalF F.series a b) c := by
    funext s
    cases s with
    | inl j =>
      change subst u (subst (Sum.elim x1 x2) (F.series j)) = subst (Sum.elim a b) (F.series j)
      rw [subst_comp_subst_apply (hasSubst_sumElim hx1 hx2) hu]
      congr 1
      funext t
      cases t with
      | inl k => exact subst_X hu (Sum.inl (Sum.inl k))
      | inr k => exact subst_X hu (Sum.inl (Sum.inr k))
    | inr j => exact subst_X hu (Sum.inr j)
  have hR : (fun s => subst u (Sum.elim x1 (evalF F.series x2 x3) s)) =
      Sum.elim a (evalF F.series b c) := by
    funext s
    cases s with
    | inl j => exact subst_X hu (Sum.inl (Sum.inl j))
    | inr j =>
      change subst u (subst (Sum.elim x2 x3) (F.series j)) = subst (Sum.elim b c) (F.series j)
      rw [subst_comp_subst_apply (hasSubst_sumElim hx2 hx3) hu]
      congr 1
      funext t
      cases t with
      | inl k => exact subst_X hu (Sum.inl (Sum.inr k))
      | inr k => exact subst_X hu (Sum.inr k)
  rw [hL, hR] at h
  exact h

lemma subst_evalF (F : FormalGroupLaw R d) {τ₁ τ₂ : Type*}
    {a b : Fin d → MvPowerSeries τ₁ R} {u : τ₁ → MvPowerSeries τ₂ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hu : HasSubst u) (i : Fin d) :
    subst u (evalF F.series a b i) =
      evalF F.series (fun j => subst u (a j)) (fun j => subst u (b j)) i := by
  rw [evalF, evalF, subst_comp_subst_apply (hasSubst_sumElim ha hb) hu]
  congr 1
  funext s
  cases s <;> rfl

lemma mulNat_constantCoeff_zero (F : FormalGroupLaw R d) :
    ∀ m i, constantCoeff (mulNat F m i) = 0
  | 0, _ => map_zero _
  | m + 1, i =>
    evalF_constantCoeff_zero F (mulNat_constantCoeff_zero F m) (fun _ => constantCoeff_X _) i

lemma mulNat_hom (F : FormalGroupLaw R d) (m : ℕ) {τ : Type*}
    {a b : Fin d → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (i : Fin d) :
    subst (evalF F.series a b) (mulNat F m i) =
      evalF F.series (fun j => subst a (mulNat F m j))
        (fun j => subst b (mulNat F m j)) i := by
  have hab : ∀ j, constantCoeff (evalF F.series a b j) = 0 :=
    fun j => evalF_constantCoeff_zero F ha hb j
  induction m generalizing i with
  | zero =>
    simp only [mulNat, subst_zero_series (hasSubst_zero_const hab),
      subst_zero_series (hasSubst_zero_const ha),
      subst_zero_series (hasSubst_zero_const hb)]
    exact (evalF_left_id F (fun _ => map_zero _) i).symm
  | succ m ih =>
    have hm : ∀ j, constantCoeff (mulNat F m j) = 0 := mulNat_constantCoeff_zero F m
    have hma : ∀ j, constantCoeff (subst a (mulNat F m j)) = 0 :=
      fun j => constantCoeff_subst_eq_zero (hasSubst_zero_const ha) ha (hm j)
    have hmb : ∀ j, constantCoeff (subst b (mulNat F m j)) = 0 :=
      fun j => constantCoeff_subst_eq_zero (hasSubst_zero_const hb) hb (hm j)
    change subst (evalF F.series a b) (evalF F.series (mulNat F m) X i) =
      evalF F.series (fun j => subst a (evalF F.series (mulNat F m) X j))
        (fun j => subst b (evalF F.series (mulNat F m) X j)) i
    rw [subst_evalF F hm (fun _ => constantCoeff_X _) (hasSubst_zero_const hab)]
    simp only [subst_X (hasSubst_zero_const hab), ih]
    have hL : (fun j => subst a (evalF F.series (mulNat F m) X j)) =
        evalF F.series (fun j => subst a (mulNat F m j)) a := by
      funext j
      rw [subst_evalF F hm (fun _ => constantCoeff_X _) (hasSubst_zero_const ha)]
      simp [subst_X (hasSubst_zero_const ha)]
    have hR : (fun j => subst b (evalF F.series (mulNat F m) X j)) =
        evalF F.series (fun j => subst b (mulNat F m j)) b := by
      funext j
      rw [subst_evalF F hm (fun _ => constantCoeff_X _) (hasSubst_zero_const hb)]
      simp [subst_X (hasSubst_zero_const hb)]
    rw [hL, hR]
    rw [evalF_assoc F hma hmb hab]
    have hmid : evalF F.series (fun j => subst b (mulNat F m j)) (evalF F.series a b) =
        evalF F.series a (evalF F.series (fun j => subst b (mulNat F m j)) b) := by
      funext j
      rw [← evalF_assoc F hmb ha hb]
      have hswap : evalF F.series (fun k => subst b (mulNat F m k)) a =
          evalF F.series a (fun k => subst b (mulNat F m k)) :=
        funext fun k => evalF_comm F ha hmb k
      rw [hswap, evalF_assoc F ha hmb hb]
    rw [hmid, ← evalF_assoc F hma ha (fun j => evalF_constantCoeff_zero F hmb hb j)]

lemma iterMulP_constantCoeff_zero {p : ℕ} [Fact (Nat.Prime p)] (F : FormalGroupLaw ℤ_[p] d) :
    ∀ n i, constantCoeff (iterMulP F n i) = 0
  | 0, _ => constantCoeff_X _
  | n + 1, i =>
    constantCoeff_subst_eq_zero (hasSubst_zero_const (iterMulP_constantCoeff_zero F n))
      (iterMulP_constantCoeff_zero F n) (mulNat_constantCoeff_zero F p i)

lemma iterMulP_hom {p : ℕ} [Fact (Nat.Prime p)] (F : FormalGroupLaw ℤ_[p] d) (n : ℕ) {τ : Type*}
    {a b : Fin d → MvPowerSeries τ ℤ_[p]}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (i : Fin d) :
    subst (evalF F.series a b) (iterMulP F n i) =
      evalF F.series (fun j => subst a (iterMulP F n j))
        (fun j => subst b (iterMulP F n j)) i := by
  induction n generalizing i with
  | zero =>
    have hab : ∀ j, constantCoeff (evalF F.series a b j) = 0 :=
      fun j => evalF_constantCoeff_zero F ha hb j
    simp only [iterMulP, subst_X (hasSubst_zero_const hab), subst_X (hasSubst_zero_const ha),
      subst_X (hasSubst_zero_const hb)]
  | succ n ih =>
    have hab : ∀ j, constantCoeff (evalF F.series a b j) = 0 :=
      fun j => evalF_constantCoeff_zero F ha hb j
    have hn : ∀ j, constantCoeff (iterMulP F n j) = 0 := iterMulP_constantCoeff_zero F n
    have hna : ∀ j, constantCoeff (subst a (iterMulP F n j)) = 0 :=
      fun j => constantCoeff_subst_eq_zero (hasSubst_zero_const ha) ha (hn j)
    have hnb : ∀ j, constantCoeff (subst b (iterMulP F n j)) = 0 :=
      fun j => constantCoeff_subst_eq_zero (hasSubst_zero_const hb) hb (hn j)
    change subst (evalF F.series a b) (subst (iterMulP F n) (mulNat F p i)) = _
    rw [subst_comp_subst_apply (hasSubst_zero_const hn) (hasSubst_zero_const hab)]
    have h1 : (fun j => subst (evalF F.series a b) (iterMulP F n j)) =
        evalF F.series (fun j => subst a (iterMulP F n j))
          (fun j => subst b (iterMulP F n j)) := funext ih
    rw [h1, mulNat_hom F p hna hnb]
    congr 1
    · funext j
      exact (subst_comp_subst_apply (hasSubst_zero_const hn) (hasSubst_zero_const ha)
        (mulNat F p j)).symm
    · funext j
      exact (subst_comp_subst_apply (hasSubst_zero_const hn) (hasSubst_zero_const hb)
        (mulNat F p j)).symm

lemma coeff_single_subst_zero_const {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    {a : σ → MvPowerSeries τ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries σ R) (k : τ) :
    coeff (Finsupp.single k 1) (subst a f) =
      ∑ s : σ, coeff (Finsupp.single s 1) f * coeff (Finsupp.single k 1) (a s) := by
  classical
  have hs := hasSubst_zero_const ha
  rw [coeff_subst hs f (Finsupp.single k 1)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (fun s : σ => Finsupp.single s 1))]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro s _
      simp [Finsupp.prod_single_index]
    · intro s₁ _ s₂ _ h
      by_contra hne
      have h1 : (Finsupp.single s₁ 1 : σ →₀ ℕ) s₁ = (Finsupp.single s₂ 1 : σ →₀ ℕ) s₁ :=
        congrArg (fun u : σ →₀ ℕ => u s₁) h
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
      exact one_ne_zero h1
  · intro α hα
    simp only [Function.mem_support, ne_eq] at hα
    by_contra hnot
    have hprod0 : coeff (Finsupp.single k 1) (α.prod fun s m => (a s) ^ m) = 0 := by
      by_cases h0 : α = 0
      · subst h0; simp [coeff_one]
      · have hmul : ∀ (u v : MvPowerSeries τ R),
            constantCoeff u = 0 → constantCoeff v = 0 →
            coeff (Finsupp.single k 1) (u * v) = 0 := by
          intro u v hu hv
          rw [coeff_mul]
          apply Finset.sum_eq_zero
          intro x hx
          have hx' : x.1 + x.2 = Finsupp.single k 1 :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hxy : x.1 = 0 ∨ x.2 = 0 := by
            have hsx : x.1.sum (fun _ m => m) + x.2.sum (fun _ m => m) = 1 := by
              have hsum := congrArg (fun w : τ →₀ ℕ => w.sum (fun _ m => m)) hx'
              rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                Finsupp.sum_single_index rfl] at hsum
              exact hsum
            by_cases hx1 : x.1.sum (fun _ m => m) = 0
            · left; ext t; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases ht : t ∈ x.1.support
              · have := Finset.single_le_sum (s := x.1.support) (f := fun i => x.1 i)
                  (fun _ _ => Nat.zero_le _) ht
                rw [show (∑ i ∈ x.1.support, x.1 i) = x.1.sum (fun _ m => m) from rfl, hx1] at this
                omega
              · exact Finsupp.notMem_support_iff.mp ht
            · right
              have hx2 : x.2.sum (fun _ m => m) = 0 := by omega
              ext t; simp only [Finsupp.coe_zero, Pi.zero_apply]
              by_cases ht : t ∈ x.2.support
              · have := Finset.single_le_sum (s := x.2.support) (f := fun i => x.2 i)
                  (fun _ _ => Nat.zero_le _) ht
                rw [show (∑ i ∈ x.2.support, x.2 i) = x.2.sum (fun _ m => m) from rfl, hx2] at this
                omega
              · exact Finsupp.notMem_support_iff.mp ht
          rcases hxy with h1 | h2
          · rw [h1, coeff_zero_eq_constantCoeff, hu, zero_mul]
          · rw [h2, coeff_zero_eq_constantCoeff, hv, mul_zero]
        obtain ⟨s, hs0⟩ : ∃ s, α s ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (Finsupp.ext hall)
        let β : σ →₀ ℕ := α - Finsupp.single s 1
        have hαeq : α = Finsupp.single s 1 + β := by
          ext t
          by_cases ht : t = s
          · subst ht; simp [β]; omega
          · simp [β, Finsupp.single_eq_of_ne ht]
        have hβne : β ≠ 0 := by
          intro hβ0
          rw [hβ0, add_zero] at hαeq
          exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hαeq.symm⟩)
        have hprod_eq : (α.prod fun t m => (a t) ^ m) =
            a s * (β.prod fun t m => (a t) ^ m) := by
          rw [hαeq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
        rw [hprod_eq]
        apply hmul _ _ (ha s)
        rw [map_finsuppProd]
        obtain ⟨t, ht0⟩ : ∃ t, β t ≠ 0 := by
          by_contra hall; push Not at hall; exact hβne (Finsupp.ext hall)
        rw [Finsupp.prod]
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ht0)
        rw [map_pow, ha t, zero_pow ht0]
    exact hα (by rw [hprod0, smul_zero])

lemma fgl_coeff_inl (F : FormalGroupLaw R d) (i j : Fin d) :
    coeff (Finsupp.single (Sum.inl j) 1) (F.series i) = if i = j then 1 else 0 := by
  have h := congrArg (coeff (Finsupp.single j 1)) (F.right_id i)
  rw [evalF, coeff_single_subst_zero_const
    (by rintro (k | k); exacts [constantCoeff_X _, map_zero _])] at h
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, Finset.sum_const_zero, add_zero,
    coeff_X] at h
  rw [Finset.sum_eq_single j] at h
  · simp only [↓reduceIte, mul_one] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Finsupp.single_eq_single_iff, Ne.symm hij]
  · intro k _ hkj
    rw [if_neg]
    · simp
    · intro heq
      have h1 : (Finsupp.single j 1 : Fin d →₀ ℕ) j = (Finsupp.single k 1 : Fin d →₀ ℕ) j :=
        congrArg (fun u : Fin d →₀ ℕ => u j) heq
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hkj)] at h1
      exact one_ne_zero h1
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma fgl_coeff_inr (F : FormalGroupLaw R d) (i j : Fin d) :
    coeff (Finsupp.single (Sum.inr j) 1) (F.series i) = if i = j then 1 else 0 := by
  have h := congrArg (coeff (Finsupp.single j 1)) (F.left_id i)
  rw [evalF, coeff_single_subst_zero_const
    (by rintro (k | k); exacts [map_zero _, constantCoeff_X _])] at h
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, Finset.sum_const_zero, zero_add,
    coeff_X] at h
  rw [Finset.sum_eq_single j] at h
  · simp only [↓reduceIte, mul_one] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Finsupp.single_eq_single_iff, Ne.symm hij]
  · intro k _ hkj
    rw [if_neg]
    · simp
    · intro heq
      have h1 : (Finsupp.single j 1 : Fin d →₀ ℕ) j = (Finsupp.single k 1 : Fin d →₀ ℕ) j :=
        congrArg (fun u : Fin d →₀ ℕ => u j) heq
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hkj)] at h1
      exact one_ne_zero h1
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma mulNat_coeff_single (F : FormalGroupLaw R d) (m : ℕ) (i j : Fin d) :
    coeff (Finsupp.single j 1) (mulNat F m i) = if i = j then (m : R) else 0 := by
  induction m generalizing i with
  | zero => simp [mulNat]
  | succ m ih =>
    change coeff (Finsupp.single j 1) (evalF F.series (mulNat F m) X i) = _
    rw [evalF, coeff_single_subst_zero_const
      (by rintro (k | k); exacts [mulNat_constantCoeff_zero F m k, constantCoeff_X _])]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, fgl_coeff_inl, fgl_coeff_inr, ih, coeff_X]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Finsupp.single_eq_single_iff, Ne.symm hij]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

lemma iterMulP_coeff_single {p : ℕ} [Fact (Nat.Prime p)] (F : FormalGroupLaw ℤ_[p] d)
    (n : ℕ) (i j : Fin d) :
    coeff (Finsupp.single j 1) (iterMulP F n i) = if i = j then (p : ℤ_[p]) ^ n else 0 := by
  induction n generalizing i with
  | zero =>
    simp only [iterMulP, coeff_X, pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Finsupp.single_eq_single_iff, Ne.symm hij]
  | succ n ih =>
    change coeff (Finsupp.single j 1) (subst (iterMulP F n) (mulNat F p i)) = _
    rw [coeff_single_subst_zero_const (iterMulP_constantCoeff_zero F n)]
    simp only [mulNat_coeff_single, ih]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [pow_succ']
      · simp [hij]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

end FormalGroupBasic

section WeightIdeal

variable {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}

/-- Total degree of a multi-index. -/
def totalDeg {σ : Type*} (α : σ →₀ ℕ) : ℕ := α.sum fun _ k => k

lemma totalDeg_zero {σ : Type*} : totalDeg (0 : σ →₀ ℕ) = 0 := by
  simp [totalDeg]

lemma totalDeg_add {σ : Type*} (α β : σ →₀ ℕ) :
    totalDeg (α + β) = totalDeg α + totalDeg β := by
  simp [totalDeg, Finsupp.sum_add_index']

lemma totalDeg_single {σ : Type*} (i : σ) (k : ℕ) :
    totalDeg (Finsupp.single i k) = k := by
  simp [totalDeg]

lemma totalDeg_eq_zero_iff {σ : Type*} {α : σ →₀ ℕ} : totalDeg α = 0 ↔ α = 0 := by
  constructor
  · intro h
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ α.support
    · have := Finset.single_le_sum (s := α.support) (f := fun j => α j)
        (fun _ _ => Nat.zero_le _) hi
      rw [show (∑ j ∈ α.support, α j) = totalDeg α from rfl, h] at this
      omega
    · exact Finsupp.notMem_support_iff.mp hi
  · rintro rfl; exact totalDeg_zero

lemma coord_le_totalDeg {σ : Type*} (α : σ →₀ ℕ) (i : σ) : α i ≤ totalDeg α := by
  by_cases hi : i ∈ α.support
  · exact Finset.single_le_sum (s := α.support) (f := fun j => α j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _

lemma totalDeg_eq_sum_univ (α : Fin d →₀ ℕ) : totalDeg α = ∑ i : Fin d, α i := by
  simp only [totalDeg, Finsupp.sum]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)

lemma padicInt_pow_p_dvd_iff {x : ℤ_[p]} (hx : x ≠ 0) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ x ↔ k ≤ x.valuation := by
  have hp_pos : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  constructor
  · rintro ⟨q, hq⟩
    have hnorm : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      rw [hq, norm_mul, PadicInt.norm_p_pow]
      calc (p : ℝ) ^ (-(k : ℤ)) * ‖q‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
        _ = (p : ℝ) ^ (-(k : ℤ)) := mul_one _
    rw [PadicInt.norm_eq_zpow_neg_valuation hx] at hnorm
    have hle : -(x.valuation : ℤ) ≤ -(k : ℤ) :=
      (zpow_le_zpow_iff_right₀ hp_pos).mp hnorm
    omega
  · intro hk
    have hq_norm : ‖(x : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := by
      rw [norm_div, norm_pow, PadicInt.padic_norm_e_of_padicInt,
        PadicInt.norm_eq_zpow_neg_valuation hx, Padic.norm_p]
      have h1 : (p : ℝ) ^ (-(x.valuation : ℤ)) / ((p : ℝ)⁻¹) ^ k =
          (p : ℝ) ^ ((k : ℤ) - (x.valuation : ℤ)) := by
        rw [inv_pow, div_inv_eq_mul, ← zpow_natCast (p : ℝ) k, ← zpow_add₀ (by positivity)]
        congr 1; omega
      rw [h1]
      exact zpow_le_one_of_nonpos₀ hp_pos.le (by omega)
    refine ⟨⟨(x : ℚ_[p]) / (p : ℚ_[p]) ^ k, hq_norm⟩, ?_⟩
    apply Subtype.ext
    change (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * ((x : ℚ_[p]) / (p : ℚ_[p]) ^ k)
    rw [mul_div_cancel₀ _ (pow_ne_zero k hp_ne)]

/-- Weight ideal `J_m = {f ∈ ℤ_[p][[x]] | ∀ α, |α| < m → p^(m - |α|) ∣ coeff α f}`. -/
def InWeight (m : ℕ) (f : MvPowerSeries (Fin d) ℤ_[p]) : Prop :=
  ∀ α : Fin d →₀ ℕ, totalDeg α < m → (p : ℤ_[p]) ^ (m - totalDeg α) ∣ coeff α f

lemma inWeight_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {f : MvPowerSeries (Fin d) ℤ_[p]}
    (hf : InWeight m₂ f) : InWeight m₁ f := by
  intro α hα
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : m₁ - totalDeg α ≤ m₂ - totalDeg α))
    (hf α (lt_of_lt_of_le hα h))

lemma inWeight_zero (m : ℕ) : InWeight (p := p) (d := d) m 0 := fun _ _ => by simp

lemma inWeight_add {m : ℕ} {f g : MvPowerSeries (Fin d) ℤ_[p]}
    (hf : InWeight m f) (hg : InWeight m g) : InWeight m (f + g) := by
  intro α hα
  rw [map_add]
  exact dvd_add (hf α hα) (hg α hα)

lemma inWeight_mul_left {m : ℕ} {f : MvPowerSeries (Fin d) ℤ_[p]} (g : MvPowerSeries (Fin d) ℤ_[p])
    (hf : InWeight m f) : InWeight m (g * f) := by
  intro α hα
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg α := by
    rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  have h2 : totalDeg x.2 < m := by omega
  have hdvd : (p : ℤ_[p]) ^ (m - totalDeg α) ∣ (p : ℤ_[p]) ^ (m - totalDeg x.2) :=
    pow_dvd_pow _ (by omega)
  exact dvd_mul_of_dvd_right (dvd_trans hdvd (hf x.2 h2)) _

lemma inWeight_mul {m₁ m₂ : ℕ} {f g : MvPowerSeries (Fin d) ℤ_[p]}
    (hf : InWeight m₁ f) (hg : InWeight m₂ g) : InWeight (m₁ + m₂) (f * g) := by
  intro α hα
  rw [coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg α := by
    rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  have h1 : (p : ℤ_[p]) ^ (m₁ - totalDeg x.1) ∣ coeff x.1 f := by
    by_cases hlt : totalDeg x.1 < m₁
    · exact hf x.1 hlt
    · have : m₁ - totalDeg x.1 = 0 := by omega
      rw [this, pow_zero]; exact one_dvd _
  have h2 : (p : ℤ_[p]) ^ (m₂ - totalDeg x.2) ∣ coeff x.2 g := by
    by_cases hlt : totalDeg x.2 < m₂
    · exact hg x.2 hlt
    · have : m₂ - totalDeg x.2 = 0 := by omega
      rw [this, pow_zero]; exact one_dvd _
  have hmul := mul_dvd_mul h1 h2
  rw [← pow_add] at hmul
  exact dvd_trans (pow_dvd_pow _ (by omega : m₁ + m₂ - totalDeg α ≤
    (m₁ - totalDeg x.1) + (m₂ - totalDeg x.2))) hmul

lemma inWeight_pow {m k : ℕ} {f : MvPowerSeries (Fin d) ℤ_[p]} (hf : InWeight m f) :
    InWeight (k * m) (f ^ k) := by
  induction k with
  | zero => intro α hα; omega
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact inWeight_mul ih hf

lemma inWeight_finsuppProd {m : ℕ} {g : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    (hg : ∀ i, InWeight m (g i)) (β : Fin d →₀ ℕ) :
    InWeight (totalDeg β * m) (β.prod fun i k => (g i) ^ k) := by
  classical
  induction β using Finsupp.induction with
  | zero => intro α hα; simp [totalDeg_zero] at hα
  | single_add i k β hi hk ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      totalDeg_add, totalDeg_single, Nat.add_mul]
    have hs : ((Finsupp.single i k).prod fun x m => (g x) ^ m) = (g i) ^ k :=
      Finsupp.prod_single_index (pow_zero (g i))
    rw [hs]
    exact inWeight_mul (inWeight_pow (hg i)) ih

lemma mulP_inWeight (F : FormalGroupLaw ℤ_[p] d) (i : Fin d) :
    InWeight 2 (mulNat F p i) := by
  intro α hα
  have hlt : totalDeg α = 0 ∨ totalDeg α = 1 := by omega
  rcases hlt with h0 | h1
  · rw [totalDeg_eq_zero_iff.mp h0, coeff_zero_eq_constantCoeff, mulNat_constantCoeff_zero]
    exact dvd_zero _
  · obtain ⟨j, rfl⟩ : ∃ j, α = Finsupp.single j 1 := by
      have hne : α ≠ 0 := by intro h; rw [h, totalDeg_zero] at h1; omega
      obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
      refine ⟨j, Finsupp.ext fun k => ?_⟩
      by_cases hkj : k = j
      · subst hkj
        have hle := coord_le_totalDeg α k
        simp [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hkj]
        by_contra hknz
        have h2 : α j + α k ≤ totalDeg α :=
          Finset.add_le_sum (s := α.support) (f := fun t => α t) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hj) (Finsupp.mem_support_iff.mpr hknz) (Ne.symm hkj)
        omega
    rw [h1, mulNat_coeff_single]
    split_ifs <;> simp

lemma iterMulP_inWeight (F : FormalGroupLaw ℤ_[p] d) (n : ℕ) (i : Fin d) :
    InWeight (n + 1) (iterMulP F n i) := by
  induction n generalizing i with
  | zero =>
    intro α hα
    have h0 : totalDeg α = 0 := by omega
    rw [totalDeg_eq_zero_iff.mp h0, coeff_zero_eq_constantCoeff, iterMulP, constantCoeff_X]
    exact dvd_zero _
  | succ n ih =>
    intro α hα
    change (p : ℤ_[p]) ^ (n + 1 + 1 - totalDeg α) ∣
      coeff α (subst (iterMulP F n) (mulNat F p i))
    have hs := hasSubst_zero_const (iterMulP_constantCoeff_zero F n)
    rw [coeff_subst hs (mulNat F p i) α]
    have hfin := coeff_subst_finite hs (mulNat F p i) α
    rw [finsum_eq_sum _ hfin]
    apply Finset.dvd_sum
    intro β _
    simp only [smul_eq_mul]
    by_cases hβ0 : totalDeg β = 0
    · rw [totalDeg_eq_zero_iff.mp hβ0, coeff_zero_eq_constantCoeff, mulNat_constantCoeff_zero,
        zero_mul]
      exact dvd_zero _
    · by_cases hβ1 : totalDeg β = 1
      · have hd1 : (p : ℤ_[p]) ^ 1 ∣ coeff β (mulNat F p i) := by
          have := mulP_inWeight F i β (by omega)
          rwa [hβ1] at this
        have hd2 : (p : ℤ_[p]) ^ (n + 1 - totalDeg α) ∣
            coeff α (β.prod fun j k => (iterMulP F n j) ^ k) := by
          by_cases hα' : totalDeg α < n + 1
          · have hprod := inWeight_finsuppProd ih β
            rw [hβ1, one_mul] at hprod
            exact hprod α hα'
          · have : n + 1 - totalDeg α = 0 := by omega
            rw [this, pow_zero]; exact one_dvd _
        have hmul := mul_dvd_mul hd1 hd2
        rw [← pow_add] at hmul
        exact dvd_trans (pow_dvd_pow _ (by omega : n + 1 + 1 - totalDeg α ≤
          1 + (n + 1 - totalDeg α))) hmul
      · have hβ2 : 2 ≤ totalDeg β := by omega
        have hprod := inWeight_finsuppProd ih β
        have hle : n + 1 + 1 ≤ totalDeg β * (n + 1) := by nlinarith
        exact dvd_mul_of_dvd_right (inWeight_mono hle hprod α hα) _

lemma ideal_span_iterMulP_inWeight (F : FormalGroupLaw ℤ_[p] d) (n : ℕ)
    {f : MvPowerSeries (Fin d) ℤ_[p]}
    (hf : f ∈ Ideal.span (Set.range (iterMulP F n))) : InWeight (n + 1) f := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  have hsum : ∀ (s : Finset (Fin d)),
      InWeight (n + 1) (∑ i ∈ s, c i • iterMulP F n i) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using inWeight_zero (p := p) (d := d) (n + 1)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact inWeight_add (inWeight_mul_left (c a) (iterMulP_inWeight F n a)) ih
  exact hsum Finset.univ

lemma eq_zero_of_mem_all_iterMulP (F : FormalGroupLaw ℤ_[p] d)
    {f : MvPowerSeries (Fin d) ℤ_[p]}
    (hf : ∀ n : ℕ, f ∈ Ideal.span (Set.range (iterMulP F n))) : f = 0 := by
  ext α
  simp only [map_zero]
  by_contra hne
  have hpos : 0 < ‖coeff α f‖ := norm_pos_iff.mpr hne
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt (p := p) hpos
  have hdvd : (p : ℤ_[p]) ^ k ∣ coeff α f := by
    have hw := ideal_span_iterMulP_inWeight F (totalDeg α + k) (hf (totalDeg α + k)) α (by omega)
    exact dvd_trans (pow_dvd_pow _ (by omega : k ≤ totalDeg α + k + 1 - totalDeg α)) hw
  obtain ⟨q, hq⟩ := hdvd
  have hnorm : ‖coeff α f‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [hq, norm_mul, PadicInt.norm_p_pow]
    calc (p : ℝ) ^ (-(k : ℤ)) * ‖q‖ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
      _ = (p : ℝ) ^ (-(k : ℤ)) := mul_one _
  linarith

end WeightIdeal

section FreeModuleStructure

variable {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}

/-- Power series with all coefficients of total degree `< k` vanishing. -/
def orderSubmodule (R : Type*) [CommRing R] (d k : ℕ) :
    Submodule R (MvPowerSeries (Fin d) R) where
  carrier := {f | ∀ α : Fin d →₀ ℕ, totalDeg α < k → coeff α f = 0}
  add_mem' hf hg α hα := by rw [map_add, hf α hα, hg α hα, add_zero]
  zero_mem' α _ := map_zero _
  smul_mem' r f hf α hα := by rw [map_smul, hf α hα, smul_zero]

lemma mem_orderSubmodule_mul_left {R : Type*} [CommRing R] {k : ℕ}
    {f : MvPowerSeries (Fin d) R} (g : MvPowerSeries (Fin d) R)
    (hf : f ∈ orderSubmodule R d k) : g * f ∈ orderSubmodule R d k := by
  intro α hα
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg α := by
    rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  rw [hf x.2 (by omega), mul_zero]

lemma mem_orderSubmodule_mul {R : Type*} [CommRing R] {k₁ k₂ : ℕ}
    {f g : MvPowerSeries (Fin d) R}
    (hf : f ∈ orderSubmodule R d k₁) (hg : g ∈ orderSubmodule R d k₂) :
    f * g ∈ orderSubmodule R d (k₁ + k₂) := by
  intro α hα
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg α := by
    rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  by_cases h1 : totalDeg x.1 < k₁
  · rw [hf x.1 h1, zero_mul]
  · rw [hg x.2 (by omega), mul_zero]

lemma mem_orderSubmodule_one_of_constantCoeff_zero {R : Type*} [CommRing R]
    {f : MvPowerSeries (Fin d) R} (hf : constantCoeff f = 0) :
    f ∈ orderSubmodule R d 1 := by
  intro α hα
  have h0 : totalDeg α = 0 := by omega
  rw [totalDeg_eq_zero_iff.mp h0, coeff_zero_eq_constantCoeff, hf]

lemma mem_orderSubmodule_finsuppProd {R : Type*} [CommRing R]
    {g : Fin d → MvPowerSeries (Fin d) R} (hg : ∀ i, constantCoeff (g i) = 0)
    (β : Fin d →₀ ℕ) :
    (β.prod fun i m => (g i) ^ m) ∈ orderSubmodule R d (totalDeg β) := by
  classical
  induction β using Finsupp.induction with
  | zero => intro α hα; simp [totalDeg_zero] at hα
  | single_add i m β' hi hm ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      totalDeg_add, totalDeg_single]
    have hs' : ((Finsupp.single i m).prod fun x u => (g x) ^ u) = (g i) ^ m :=
      Finsupp.prod_single_index (pow_zero _)
    rw [hs']
    have hpow : ∀ k : ℕ, (g i) ^ k ∈ orderSubmodule R d k := by
      intro k
      induction k with
      | zero => intro γ hγ; simp at hγ
      | succ k ihk =>
        rw [pow_succ]
        exact mem_orderSubmodule_mul ihk (mem_orderSubmodule_one_of_constantCoeff_zero (hg i))
    exact mem_orderSubmodule_mul (hpow m) ih

lemma subst_mem_orderSubmodule {R : Type*} [CommRing R] {K : ℕ}
    {g : Fin d → MvPowerSeries (Fin d) R} (hg : ∀ i, constantCoeff (g i) = 0)
    {w : MvPowerSeries (Fin d) R} (hw : w ∈ orderSubmodule R d K) :
    subst g w ∈ orderSubmodule R d K := by
  intro α hα
  have hs := hasSubst_zero_const hg
  rw [coeff_subst hs w α]
  apply finsum_eq_zero_of_forall_eq_zero
  intro β
  by_cases hβ : totalDeg β < K
  · rw [hw β hβ, zero_smul]
  · rw [mem_orderSubmodule_finsuppProd hg β α (lt_of_lt_of_le hα (le_of_not_gt hβ)), smul_zero]

lemma X_pow_eq_monomial {R : Type*} [CommRing R] (i : Fin d) (N : ℕ) :
    (X i : MvPowerSeries (Fin d) R) ^ N = monomial (Finsupp.single i N) 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ih, X, monomial_mul_monomial, mul_one]
    have hadd : (Finsupp.single i N : Fin d →₀ ℕ) + Finsupp.single i 1 =
        Finsupp.single i (N + 1) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Finsupp.single_eq_of_ne hji]
    rw [hadd]

lemma monomial_eq_finsuppProd_X {R : Type*} [CommRing R] (β : Fin d →₀ ℕ) :
    (monomial β (1 : R) : MvPowerSeries (Fin d) R) =
      β.prod fun i m => (X i : MvPowerSeries (Fin d) R) ^ m := by
  classical
  induction β using Finsupp.induction with
  | zero => simp
  | single_add i m β' hi hm ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have hs' : ((Finsupp.single i m).prod fun x u => (X x : MvPowerSeries (Fin d) R) ^ u) =
        (X i) ^ m := Finsupp.prod_single_index (pow_zero _)
    rw [hs', ← ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

/-- Finite set of multi-indices in `Fin d →₀ ℕ` of total degree `< L`. -/
noncomputable def degLtFinset (d L : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (L + 1))).image
    Finsupp.equivFunOnFinite.symm |>.filter (fun β => totalDeg β < L)

lemma mem_degLtFinset {L : ℕ} {β : Fin d →₀ ℕ} : β ∈ degLtFinset d L ↔ totalDeg β < L := by
  simp only [degLtFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hβ
  refine ⟨Finsupp.equivFunOnFinite β, fun i => ?_, by simp⟩
  change β i < L + 1
  have := coord_le_totalDeg β i; omega

/-- Every power series with `constantCoeff f = 0` lies in `Ideal.span (range X)`. -/
lemma mem_span_X_of_constantCoeff_zero {R : Type*} [CommRing R]
    {f : MvPowerSeries (Fin d) R} (hf : constantCoeff f = 0) :
    f ∈ Ideal.span (Set.range (X : Fin d → MvPowerSeries (Fin d) R)) := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun]
  have hex : ∀ α : Fin d →₀ ℕ, α ≠ 0 → ∃ i : Fin d, 1 ≤ α i := by
    intro α hα
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
    exact ⟨i, Nat.one_le_iff_ne_zero.mpr hi⟩
  let pick : (Fin d →₀ ℕ) → Option (Fin d) := fun α =>
    if h : α ≠ 0 then some (Classical.choose (hex α h)) else none
  let h : Fin d → MvPowerSeries (Fin d) R := fun i β =>
    if pick (β + Finsupp.single i 1) = some i then coeff (β + Finsupp.single i 1) f else 0
  refine ⟨h, ?_⟩
  ext α
  rw [map_sum]
  have hterm : ∀ i : Fin d, coeff α (h i • (X i : MvPowerSeries (Fin d) R)) =
      if pick α = some i then coeff α f else 0 := by
    intro i
    change coeff α (h i * X i) = _
    rw [X, coeff_mul_monomial]
    by_cases hle : Finsupp.single i 1 ≤ α
    · rw [if_pos hle]
      change (if pick (α - Finsupp.single i 1 + Finsupp.single i 1) = some i
        then coeff (α - Finsupp.single i 1 + Finsupp.single i 1) f else 0) * 1 = _
      rw [tsub_add_cancel_of_le hle, mul_one]
    · rw [if_neg hle]; symm; rw [if_neg]; intro hp
      simp only [pick] at hp
      split_ifs at hp with hα
      · injection hp with hi
        have h1 : 1 ≤ α i := hi ▸ Classical.choose_spec (hex α hα)
        apply hle; intro j
        by_cases hji : j = i
        · subst hji; simpa using h1
        · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
  trans (∑ i : Fin d, if pick α = some i then coeff α f else 0)
  · exact Finset.sum_congr rfl fun i _ => hterm i
  by_cases hα : α ≠ 0
  · have hpick : pick α = some (Classical.choose (hex α hα)) := dif_pos hα
    rw [Finset.sum_eq_single (Classical.choose (hex α hα))]
    · rw [if_pos hpick]
    · intro j _ hne; rw [if_neg]; rw [hpick]; intro heq; injection heq with h'; exact hne h'.symm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · push Not at hα
    subst hα
    have hpick : pick 0 = none := dif_neg (not_not.mpr rfl)
    simp only [hpick, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
      coeff_zero_eq_constantCoeff, hf]

/-- Partition a power series of order `≥ d * N` (with `d ≥ 1, N ≥ 1`) as `∑ i, (X i)^N * h_i`. -/
lemma mem_span_pow_X_of_order {R : Type*} [CommRing R] {N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {f : MvPowerSeries (Fin d) R} (hf : f ∈ orderSubmodule R d (d * N)) :
    f ∈ Ideal.span (Set.range fun i : Fin d => (X i : MvPowerSeries (Fin d) R) ^ N) := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun]
  have hex : ∀ α : Fin d →₀ ℕ, d * N ≤ totalDeg α → ∃ i : Fin d, N ≤ α i := by
    intro α hα
    by_contra hall
    push Not at hall
    have h1 := totalDeg_eq_sum_univ α
    have hle : ∑ i : Fin d, α i ≤ ∑ _i : Fin d, (N - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hall i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hlt : d * (N - 1) < d * N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  let pick : (Fin d →₀ ℕ) → Option (Fin d) := fun α =>
    if h : d * N ≤ totalDeg α then some (Classical.choose (hex α h)) else none
  let h : Fin d → MvPowerSeries (Fin d) R := fun i β =>
    if pick (β + Finsupp.single i N) = some i then coeff (β + Finsupp.single i N) f else 0
  refine ⟨h, ?_⟩
  ext α
  rw [map_sum]
  have hterm : ∀ i : Fin d, coeff α (h i • (X i : MvPowerSeries (Fin d) R) ^ N) =
      if pick α = some i then coeff α f else 0 := by
    intro i
    change coeff α (h i * (X i) ^ N) = _
    rw [X_pow_eq_monomial, coeff_mul_monomial]
    by_cases hle : Finsupp.single i N ≤ α
    · rw [if_pos hle]
      change (if pick (α - Finsupp.single i N + Finsupp.single i N) = some i
        then coeff (α - Finsupp.single i N + Finsupp.single i N) f else 0) * 1 = _
      rw [tsub_add_cancel_of_le hle, mul_one]
    · rw [if_neg hle]; symm; rw [if_neg]
      intro hpick
      simp only [pick] at hpick
      split_ifs at hpick with hα
      · injection hpick with hi
        have hNi : N ≤ α i := hi ▸ Classical.choose_spec (hex α hα)
        apply hle; intro j
        by_cases hji : j = i
        · subst hji; simpa using hNi
        · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
  trans (∑ i : Fin d, if pick α = some i then coeff α f else 0)
  · exact Finset.sum_congr rfl fun i _ => hterm i
  by_cases hα : d * N ≤ totalDeg α
  · have hpick : pick α = some (Classical.choose (hex α hα)) := dif_pos hα
    rw [Finset.sum_eq_single (Classical.choose (hex α hα))]
    · rw [if_pos hpick]
    · intro j _ hne; rw [if_neg]; rw [hpick]; intro heq; injection heq with h'; exact hne h'.symm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hpick : pick α = none := dif_neg hα
    simp only [hpick, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]
    exact (hf α (lt_of_not_ge hα)).symm

/-- Every `X i` has nilpotent image in any finite quotient of `k[[x_1, …, x_d]]`. -/
lemma isNilpotent_mk_X_of_finite {k : Type*} [Field k] {I : Ideal (MvPowerSeries (Fin d) k)}
    [Finite (MvPowerSeries (Fin d) k ⧸ I)] (i : Fin d) :
    IsNilpotent (Ideal.Quotient.mk I (X i)) := by
  have hnotinj : ¬ Function.Injective (fun m : ℕ => Ideal.Quotient.mk I ((X i) ^ m)) :=
    not_injective_infinite_finite _
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨a, b, hab, hne⟩ := hnotinj
  have hstep : ∀ u v : ℕ, u < v →
      Ideal.Quotient.mk I ((X i) ^ u) = Ideal.Quotient.mk I ((X i) ^ v) →
      IsNilpotent (Ideal.Quotient.mk I (X i)) := by
    intro u v huv heq
    have hsub : (X i : MvPowerSeries (Fin d) k) ^ u * (1 - (X i) ^ (v - u)) ∈ I := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le huv.le]
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr heq
    have hu : IsUnit (1 - (X i : MvPowerSeries (Fin d) k) ^ (v - u)) := by
      rw [isUnit_iff_constantCoeff, map_sub, map_one, map_pow, constantCoeff_X,
        zero_pow (by omega), sub_zero]
      exact isUnit_one
    obtain ⟨w, hw⟩ := hu
    have ha : (X i : MvPowerSeries (Fin d) k) ^ u ∈ I := by
      have := I.mul_mem_right (↑w⁻¹ : MvPowerSeries (Fin d) k) hsub
      rwa [mul_assoc, ← hw, Units.mul_inv, mul_one] at this
    refine ⟨u, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  rcases lt_or_gt_of_ne hne with h | h
  · exact hstep a b h hab
  · exact hstep b a h hab.symm

/-- Monomials form a `k`-basis of any finite quotient of `k[[x_1, …, x_d]]` (`d ≥ 1`). -/
lemma exists_monomial_basis_of_finite {k : Type*} [Field k] (hd : 1 ≤ d)
    {I : Ideal (MvPowerSeries (Fin d) k)} [Finite (MvPowerSeries (Fin d) k ⧸ I)] :
    ∃ (r : ℕ) (α : Fin r → (Fin d →₀ ℕ))
      (b : Module.Basis (Fin r) k (MvPowerSeries (Fin d) k ⧸ I)),
      ∀ j : Fin r, b j = Ideal.Quotient.mk I (monomial (α j) 1) := by
  classical
  have hnil : ∀ i : Fin d, ∃ n : ℕ, (Ideal.Quotient.mk I (X i)) ^ n = 0 :=
    fun i => isNilpotent_mk_X_of_finite i
  let N : ℕ := 1 + Finset.univ.sup (fun i : Fin d => Classical.choose (hnil i))
  have hN1 : 1 ≤ N := Nat.le_add_right 1 _
  have hXN : ∀ i : Fin d, (X i : MvPowerSeries (Fin d) k) ^ N ∈ I := by
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    have hle : Classical.choose (hnil i) ≤ N :=
      le_trans (Finset.le_sup (f := fun j : Fin d => Classical.choose (hnil j)) (Finset.mem_univ i))
        (Nat.le_add_left _ 1)
    rw [← Nat.add_sub_of_le hle, pow_add, Classical.choose_spec (hnil i), zero_mul]
  let S := degLtFinset d (d * N)
  have hspan : Submodule.span k
      (Set.range fun β : S => Ideal.Quotient.mk I (monomial β.val (1 : k))) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    let f₀ : MvPowerSeries (Fin d) k := ∑ β ∈ S, C (coeff β f) * monomial β 1
    have hdiff : f - f₀ ∈ orderSubmodule k d (d * N) := by
      intro β hβ
      rw [map_sub, map_sum, Finset.sum_eq_single β]
      · simp [coeff_C_mul]
      · intro γ _ hne; rw [coeff_C_mul, coeff_monomial, if_neg hne.symm, mul_zero]
      · intro hm; exact absurd (mem_degLtFinset.mpr hβ) hm
    have hmemI : f - f₀ ∈ I :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXN i) (mem_span_pow_X_of_order hd hN1 hdiff)
    have heq : Ideal.Quotient.mk I f = Ideal.Quotient.mk I f₀ := Ideal.Quotient.eq.mpr hmemI
    rw [heq]
    simp only [f₀, map_sum]
    refine Submodule.sum_mem _ fun β hβ => ?_
    rw [map_mul]
    change algebraMap k (MvPowerSeries (Fin d) k ⧸ I) (coeff β f) *
        Ideal.Quotient.mk I (monomial β 1) ∈ _
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ (coeff β f) (Submodule.subset_span ⟨⟨β, hβ⟩, rfl⟩)
  let Rset : Set (MvPowerSeries (Fin d) k ⧸ I) :=
    Set.range fun β : S => Ideal.Quotient.mk I (monomial β.val (1 : k))
  rcases exists_linearIndependent k Rset with ⟨t, ht_sub, ht_span, ht_indep⟩
  have hfin_t : t.Finite := (Set.finite_range _).subset ht_sub
  let _ : Fintype t := hfin_t.fintype
  let eFin : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  let b : Module.Basis (Fin (Fintype.card t)) k (MvPowerSeries (Fin d) k ⧸ I) :=
    Module.Basis.mk (v := fun j => (eFin j).val)
      (ht_indep.comp eFin eFin.injective)
      (by
        have hr : Set.range (fun j => (eFin j).val) = t := by
          ext x; constructor
          · rintro ⟨j, rfl⟩; exact (eFin j).property
          · intro hx; exact ⟨eFin.symm ⟨x, hx⟩, by simp⟩
        rw [hr, ht_span, hspan])
  let α : Fin (Fintype.card t) → (Fin d →₀ ℕ) := fun j =>
    (Classical.choose (ht_sub (eFin j).property)).val
  refine ⟨Fintype.card t, α, b, fun j => ?_⟩
  simp only [b, Module.Basis.mk_apply]
  exact (Classical.choose_spec (ht_sub (eFin j).property)).symm

/-- Surjectivity of `a ↦ ∑ k, subst g (a k) * e_k` when `g` has zero constant term and
`e_k` span `k[[x]] / (g)`. -/
lemma subst_module_surjective {k : Type*} [Field k] {r : ℕ}
    {g : Fin d → MvPowerSeries (Fin d) k} (hg : ∀ i, constantCoeff (g i) = 0)
    {e : Fin r → MvPowerSeries (Fin d) k}
    (he : Submodule.span k (Set.range fun j =>
        Ideal.Quotient.mk (Ideal.span (Set.range g)) (e j)) = ⊤) :
    ∀ f : MvPowerSeries (Fin d) k, ∃ a : Fin r → MvPowerSeries (Fin d) k,
      ∑ j : Fin r, subst g (a j) * e j = f := by
  classical
  have hstep : ∀ h : MvPowerSeries (Fin d) k,
      ∃ (c : Fin r → k) (rem : Fin d → MvPowerSeries (Fin d) k),
        h = (∑ j : Fin r, C (c j) * e j) + ∑ i : Fin d, g i * rem i := by
    intro h
    have hmem : Ideal.Quotient.mk (Ideal.span (Set.range g)) h ∈
        Submodule.span k (Set.range fun j =>
          Ideal.Quotient.mk (Ideal.span (Set.range g)) (e j)) := by
      rw [he]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hsub : h - ∑ j : Fin r, C (c j) * e j ∈ Ideal.span (Set.range g) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hc]
      rw [Finsupp.sum_fintype c (fun i a => a • Ideal.Quotient.mk (Ideal.span (Set.range g)) (e i))
        (fun _ => zero_smul _ _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_smul,
        show c j • e j = C (c j) * e j by ext α; simp [coeff_C_mul],
        map_mul, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.mem_span_range_iff_exists_fun] at hsub
    obtain ⟨rem, hrem⟩ := hsub
    refine ⟨fun j => c j, rem, ?_⟩
    have hrem' : h - ∑ j : Fin r, C (c j) * e j = ∑ i : Fin d, g i * rem i := by
      rw [← hrem]
      apply Finset.sum_congr rfl; intro i _; simp [mul_comm]
    exact eq_add_of_sub_eq' hrem'
  let stepC (h : MvPowerSeries (Fin d) k) : Fin r → k := Classical.choose (hstep h)
  let stepR (h : MvPowerSeries (Fin d) k) : Fin d → MvPowerSeries (Fin d) k :=
    Classical.choose (Classical.choose_spec (hstep h))
  have step_eq : ∀ h,
      h = (∑ j : Fin r, C (stepC h j) * e j) + ∑ i : Fin d, g i * stepR h i :=
    fun h => Classical.choose_spec (Classical.choose_spec (hstep h))
  intro f
  let remW : List (Fin d) → MvPowerSeries (Fin d) k :=
    List.rec f (fun i _ acc => stepR acc i)
  let prodG : List (Fin d) → MvPowerSeries (Fin d) k :=
    List.rec 1 (fun i _ acc => g i * acc)
  let wordDeg : List (Fin d) → (Fin d →₀ ℕ) :=
    List.rec 0 (fun i _ acc => Finsupp.single i 1 + acc)
  have hprodG_eq : ∀ w : List (Fin d), prodG w = (wordDeg w).prod fun i m => (g i) ^ m := by
    intro w
    induction w with
    | nil => simp [prodG, wordDeg]
    | cons i w ih =>
      change g i * prodG w = (Finsupp.single i 1 + wordDeg w).prod fun x m => (g x) ^ m
      rw [ih, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hs : ((Finsupp.single i 1).prod fun x m => (g x) ^ m) = g i := by
        rw [Finsupp.prod_single_index (h := fun x m => (g x) ^ m) (pow_zero (g i)), pow_one]
      rw [hs]
  have hwordDeg_total : ∀ w : List (Fin d), totalDeg (wordDeg w) = w.length := by
    intro w
    induction w with
    | nil => simp [wordDeg, totalDeg_zero]
    | cons i w ih =>
      change totalDeg (Finsupp.single i 1 + wordDeg w) = w.length + 1
      rw [totalDeg_add, totalDeg_single, ih, add_comm]
  have hprodG_ord : ∀ w : List (Fin d), prodG w ∈ orderSubmodule k d w.length := by
    intro w
    induction w with
    | nil => intro α hα; simp at hα
    | cons i w ih =>
      simp only [prodG, List.length_cons, add_comm w.length 1]
      exact mem_orderSubmodule_mul (mem_orderSubmodule_one_of_constantCoeff_zero (hg i)) ih
  have hexpand : ∀ m : ℕ,
      f = (∑ s ∈ Finset.range m, ∑ w : Fin s → Fin d,
            prodG (List.ofFn w) * ∑ j : Fin r, C (stepC (remW (List.ofFn w)) j) * e j) +
          ∑ w : Fin m → Fin d, prodG (List.ofFn w) * remW (List.ofFn w) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Fin d)]
      · simp [prodG, remW]
      · intro w _ hne; exact absurd (Subsingleton.elim _ _) hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | succ m ih =>
      rw [ih, Finset.sum_range_succ, add_assoc]
      congr 1
      have hsplit : ∑ w : Fin m → Fin d, prodG (List.ofFn w) * remW (List.ofFn w) =
          (∑ w : Fin m → Fin d,
            prodG (List.ofFn w) * ∑ j : Fin r, C (stepC (remW (List.ofFn w)) j) * e j) +
          ∑ w : Fin m → Fin d, ∑ i : Fin d,
            prodG (i :: List.ofFn w) * remW (i :: List.ofFn w) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w _
        conv_lhs => rw [step_eq (remW (List.ofFn w))]
        rw [mul_add]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [prodG, remW]
        ring
      rw [hsplit]
      congr 1
      rw [← Fintype.sum_prod_type']
      let eCons : (Fin m → Fin d) × Fin d ≃ (Fin (m + 1) → Fin d) :=
        { toFun := fun p t => Fin.cases p.2 p.1 t
          invFun := fun v => (fun t => v t.succ, v 0)
          left_inv := fun ⟨w, i⟩ => Prod.ext (funext fun t => by simp) (by simp)
          right_inv := fun v => funext fun t => by refine Fin.cases ?_ ?_ t <;> simp }
      refine Fintype.sum_equiv eCons _ _ ?_
      intro ⟨w, i⟩
      simp [eCons, List.ofFn_succ]
  let a : Fin r → MvPowerSeries (Fin d) k := fun (j : Fin r) (β : Fin d →₀ ℕ) =>
    ∑ w : Fin (totalDeg β) → Fin d,
      @ite k (wordDeg (List.ofFn w) = β) (Classical.propDecidable _)
        (stepC (remW (List.ofFn w)) j) 0
  refine ⟨a, ?_⟩
  ext α
  have hs := hasSubst_zero_const hg
  let m := totalDeg α + 1
  have hf_eq := congrArg (coeff α) (hexpand m)
  have hrem0 : coeff α (∑ w : Fin m → Fin d, prodG (List.ofFn w) * remW (List.ofFn w)) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro w _
    have ho := mem_orderSubmodule_mul_left (remW (List.ofFn w)) (hprodG_ord (List.ofFn w))
    rw [mul_comm]
    apply ho α
    simp [m]
  rw [map_add, hrem0, add_zero] at hf_eq
  rw [hf_eq, map_sum]
  have hLHS : ∀ j : Fin r,
      coeff α (subst g (a j) * e j) =
        ∑ s ∈ Finset.range m, ∑ w : Fin s → Fin d,
          coeff α (prodG (List.ofFn w) * (C (stepC (remW (List.ofFn w)) j) * e j)) := by
    intro j
    let S := degLtFinset d m
    have hsub_eq : coeff α (subst g (a j) * e j) =
        ∑ β ∈ S, coeff β (a j) * coeff α ((β.prod fun i t => (g i) ^ t) * e j) := by
      rw [coeff_mul]
      have htrunc : ∀ x : (Fin d →₀ ℕ) × (Fin d →₀ ℕ),
          x ∈ Finset.HasAntidiagonal.antidiagonal α →
          coeff x.1 (subst g (a j)) =
            ∑ β ∈ S, coeff β (a j) * coeff x.1 (β.prod fun i t => (g i) ^ t) := by
        intro x hx
        have hx1 : totalDeg x.1 < m := by
          have := congrArg totalDeg (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
          rw [totalDeg_add] at this; omega
        rw [coeff_subst hs (a j) x.1]
        rw [finsum_eq_sum_of_support_subset _ (s := S)]
        · apply Finset.sum_congr rfl; intro β _; rfl
        · intro β hβ
          simp only [Function.mem_support, ne_eq] at hβ
          by_contra hnot
          have hge : m ≤ totalDeg β := by
            by_contra hlt; exact hnot (mem_degLtFinset.mpr (lt_of_not_ge hlt))
          exact hβ (by rw [mem_orderSubmodule_finsuppProd hg β x.1 (lt_of_lt_of_le hx1 hge),
            smul_zero])
      calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α, coeff x.1 (subst g (a j)) * coeff x.2 (e j)
          = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
              (∑ β ∈ S, coeff β (a j) * coeff x.1 (β.prod fun i t => (g i) ^ t)) *
                coeff x.2 (e j) := Finset.sum_congr rfl fun x hx => by rw [htrunc x hx]
        _ = ∑ β ∈ S, coeff β (a j) *
              ∑ x ∈ Finset.HasAntidiagonal.antidiagonal α,
                coeff x.1 (β.prod fun i t => (g i) ^ t) * coeff x.2 (e j) := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro β _
            rw [← Finset.mul_sum]
        _ = ∑ β ∈ S, coeff β (a j) * coeff α ((β.prod fun i t => (g i) ^ t) * e j) := by
            simp_rw [coeff_mul]
    rw [hsub_eq]
    have hgroup : ∀ s ∈ Finset.range m,
        ∑ w : Fin s → Fin d,
          coeff α (prodG (List.ofFn w) * (C (stepC (remW (List.ofFn w)) j) * e j)) =
        ∑ β ∈ S.filter (fun β => totalDeg β = s),
          coeff β (a j) * coeff α ((β.prod fun i t => (g i) ^ t) * e j) := by
      intro s hs_mem
      have hs_lt : s < m := Finset.mem_range.mp hs_mem
      have hrhs : ∑ β ∈ S.filter (fun β => totalDeg β = s),
          coeff β (a j) * coeff α ((β.prod fun i t => (g i) ^ t) * e j) =
          ∑ β ∈ S.filter (fun β => totalDeg β = s),
            ∑ w : Fin s → Fin d,
              @ite k (wordDeg (List.ofFn w) = β) (Classical.propDecidable _)
                (stepC (remW (List.ofFn w)) j * coeff α ((β.prod fun i t => (g i) ^ t) * e j))
                0 := by
        apply Finset.sum_congr rfl
        intro β hβ
        have hβs : totalDeg β = s := (Finset.mem_filter.mp hβ).2
        subst hβs
        change (∑ w : Fin (totalDeg β) → Fin d,
          @ite k (wordDeg (List.ofFn w) = β) (Classical.propDecidable _)
            (stepC (remW (List.ofFn w)) j) 0) * _ = _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro w _
        rcases Classical.em (wordDeg (List.ofFn w) = β) with hw | hw
        · rw [if_pos hw, if_pos hw]
        · rw [if_neg hw, if_neg hw, zero_mul]
      rw [hrhs, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      have hwd : totalDeg (wordDeg (List.ofFn w)) = s := by
        rw [hwordDeg_total, List.length_ofFn]
      have hmem : wordDeg (List.ofFn w) ∈ S.filter (fun β => totalDeg β = s) :=
        Finset.mem_filter.mpr ⟨mem_degLtFinset.mpr (hwd.symm ▸ hs_lt), hwd⟩
      rw [Finset.sum_eq_single (wordDeg (List.ofFn w))]
      · rw [if_pos rfl, ← hprodG_eq (List.ofFn w)]
        have hC : prodG (List.ofFn w) * (C (stepC (remW (List.ofFn w)) j) * e j) =
            C (stepC (remW (List.ofFn w)) j) * (prodG (List.ofFn w) * e j) := by ring
        rw [hC, coeff_C_mul]
      · intro β _ hne; rw [if_neg (Ne.symm hne)]
      · intro hnot; exact absurd hmem hnot
    have hfib : ∑ β ∈ S, coeff β (a j) * coeff α ((β.prod fun i t => (g i) ^ t) * e j) =
        ∑ s ∈ Finset.range m, ∑ β ∈ S.filter (fun β => totalDeg β = s),
          coeff β (a j) * coeff α ((β.prod fun i t => (g i) ^ t) * e j) :=
      (Finset.sum_fiberwise_of_maps_to (g := totalDeg) (t := Finset.range m)
        (fun β hβ => Finset.mem_range.mpr (mem_degLtFinset.mp hβ))
        (fun β => coeff β (a j) * coeff α ((β.prod fun i t => (g i) ^ t) * e j))).symm
    rw [hfib]
    exact Finset.sum_congr rfl fun s hs => (hgroup s hs).symm
  simp_rw [hLHS]
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum, map_sum]

/-- Reduction of `iterMulP F n` mod `p`. -/
noncomputable def iterMulPBar (F : FormalGroupLaw ℤ_[p] d) (n : ℕ) (i : Fin d) :
    MvPowerSeries (Fin d) (ZMod p) :=
  MvPowerSeries.map PadicInt.toZMod (iterMulP F n i)

lemma iterMulPBar_constantCoeff_zero (F : FormalGroupLaw ℤ_[p] d) (n : ℕ) (i : Fin d) :
    constantCoeff (iterMulPBar F n i) = 0 := by
  rw [iterMulPBar, constantCoeff_map, iterMulP_constantCoeff_zero, map_zero]

lemma iterMulPBar_succ (F : FormalGroupLaw ℤ_[p] d) (n : ℕ) (i : Fin d) :
    iterMulPBar F (n + 1) i = subst (iterMulPBar F n) (mulPBar F i) := by
  rw [iterMulPBar, iterMulP, map_subst (hasSubst_zero_const (iterMulP_constantCoeff_zero F n))]
  rfl

/-- Finite height propagates from `[p]_F` to every iterate `[p^n]_F`. -/
lemma finite_quot_iterMulPBar (F : FormalGroupLaw ℤ_[p] d) (hF : HasFiniteHeight F) (hd : 1 ≤ d) :
    ∀ n : ℕ, Finite (MvPowerSeries (Fin d) (ZMod p) ⧸ Ideal.span (Set.range (iterMulPBar F n)))
  | 0 => by
    have hsurj : Function.Surjective (fun c : ZMod p =>
        Ideal.Quotient.mk (Ideal.span (Set.range (iterMulPBar F 0))) (C c)) := by
      intro q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨constantCoeff f, Ideal.Quotient.eq.mpr ?_⟩
      have h0 : constantCoeff (C (constantCoeff f) - f) = 0 := by simp
      have hmem := mem_span_X_of_constantCoeff_zero h0
      have hrange : Set.range (iterMulPBar F 0) =
          Set.range (X : Fin d → MvPowerSeries (Fin d) (ZMod p)) := by
        ext s; simp [iterMulPBar, iterMulP]
      rwa [hrange]
    exact Finite.of_surjective _ hsurj
  | n + 1 => by
    have hfin_n : Finite (MvPowerSeries (Fin d) (ZMod p) ⧸
        Ideal.span (Set.range (iterMulPBar F n))) := finite_quot_iterMulPBar F hF hd n
    have hfin_1 : Finite (MvPowerSeries (Fin d) (ZMod p) ⧸ Ideal.span (Set.range (mulPBar F))) := hF
    obtain ⟨rn, αn, bn, hbn⟩ := exists_monomial_basis_of_finite (k := ZMod p) hd
      (I := Ideal.span (Set.range (iterMulPBar F n)))
    obtain ⟨r1, α1, b1, hb1⟩ := exists_monomial_basis_of_finite (k := ZMod p) hd
      (I := Ideal.span (Set.range (mulPBar F)))
    let en : Fin rn → MvPowerSeries (Fin d) (ZMod p) := fun j => monomial (αn j) 1
    let e1 : Fin r1 → MvPowerSeries (Fin d) (ZMod p) := fun j => monomial (α1 j) 1
    have hsp_n : Submodule.span (ZMod p) (Set.range fun j =>
        Ideal.Quotient.mk (Ideal.span (Set.range (iterMulPBar F n))) (en j)) = ⊤ := by
      have hfun : (fun j => Ideal.Quotient.mk (Ideal.span (Set.range (iterMulPBar F n))) (en j)) =
          ⇑bn := funext fun j => (hbn j).symm
      rw [hfun, bn.span_eq]
    have hsp_1 : Submodule.span (ZMod p) (Set.range fun j =>
        Ideal.Quotient.mk (Ideal.span (Set.range (mulPBar F))) (e1 j)) = ⊤ := by
      have hfun : (fun j => Ideal.Quotient.mk (Ideal.span (Set.range (mulPBar F))) (e1 j)) =
          ⇑b1 := funext fun j => (hb1 j).symm
      rw [hfun, b1.span_eq]
    let I' := Ideal.span (Set.range (iterMulPBar F (n + 1)))
    let gen : Fin rn × Fin r1 → MvPowerSeries (Fin d) (ZMod p) ⧸ I' :=
      fun p => Ideal.Quotient.mk I' (subst (iterMulPBar F n) (e1 p.2) * en p.1)
    have hsurj : Function.Surjective (fun c : (Fin rn × Fin r1) → ZMod p =>
        ∑ p : Fin rn × Fin r1, c p • gen p) := by
      intro q
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      obtain ⟨a, ha⟩ := subst_module_surjective (iterMulPBar_constantCoeff_zero F n) hsp_n f
      have hdecomp1 : ∀ j : Fin rn,
          ∃ (c : Fin r1 → ZMod p) (u : Fin d → MvPowerSeries (Fin d) (ZMod p)),
            a j = (∑ l : Fin r1, C (c l) * e1 l) + ∑ i : Fin d, u i * mulPBar F i := by
        intro j
        have hmem : Ideal.Quotient.mk (Ideal.span (Set.range (mulPBar F))) (a j) ∈
            Submodule.span (ZMod p) (Set.range fun l =>
              Ideal.Quotient.mk (Ideal.span (Set.range (mulPBar F))) (e1 l)) := by
          rw [hsp_1]; trivial
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
        obtain ⟨c, hc⟩ := hmem
        have hsub : a j - ∑ l : Fin r1, C (c l) * e1 l ∈ Ideal.span (Set.range (mulPBar F)) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hc]
          rw [Finsupp.sum_fintype c
            (fun l v => v • Ideal.Quotient.mk (Ideal.span (Set.range (mulPBar F))) (e1 l))
            (fun _ => zero_smul _ _)]
          apply Finset.sum_congr rfl; intro l _
          rw [← Ideal.Quotient.mkₐ_eq_mk (ZMod p), ← map_smul,
            show c l • e1 l = C (c l) * e1 l by ext α; simp [coeff_C_mul],
            map_mul, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.mem_span_range_iff_exists_fun] at hsub
        obtain ⟨u, hu⟩ := hsub
        exact ⟨fun l => c l, u, eq_add_of_sub_eq' (by simpa [smul_eq_mul] using hu.symm)⟩
      choose c u hcu using hdecomp1
      refine ⟨fun p => c p.1 p.2, ?_⟩
      dsimp only
      rw [← ha, Fintype.sum_prod_type]
      simp only [gen]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hs := hasSubst_zero_const (iterMulPBar_constantCoeff_zero F n)
      rw [hcu j, subst_add hs, add_mul, map_add]
      have htail : Ideal.Quotient.mk I'
          (subst (iterMulPBar F n) (∑ i : Fin d, u j i * mulPBar F i) * en j) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        apply Ideal.mul_mem_right
        rw [← substAlgHom_apply hs, map_sum]
        apply Ideal.sum_mem
        intro i _
        rw [map_mul, substAlgHom_apply hs, substAlgHom_apply hs, ← iterMulPBar_succ]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      rw [htail, add_zero, ← substAlgHom_apply hs, map_sum, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [substAlgHom_apply hs, subst_mul hs, subst_C, mul_assoc,
        ← Ideal.Quotient.mkₐ_eq_mk (ZMod p), ← map_smul,
        show c j l • (subst (iterMulPBar F n) (e1 l) * en j) =
          C (c j l) * (subst (iterMulPBar F n) (e1 l) * en j) by ext α; simp [coeff_C_mul],
        Ideal.Quotient.mkₐ_eq_mk]
    exact Finite.of_surjective _ hsurj

/-- `B̄ ⧸ orderSubmodule k d L ≃ₗ[k] (degLtFinset d L → k)`. -/
noncomputable def orderQuotEquiv (k : Type*) [Field k] (d L : ℕ) :
    (MvPowerSeries (Fin d) k ⧸ orderSubmodule k d L) ≃ₗ[k] (degLtFinset d L → k) := by
  classical
  let φ : MvPowerSeries (Fin d) k →ₗ[k] (degLtFinset d L → k) :=
    { toFun := fun f α => coeff α.val f
      map_add' := fun f g => by ext α; exact map_add _ f g
      map_smul' := fun c f => by ext α; exact map_smul _ c f }
  have hker : LinearMap.ker φ = orderSubmodule k d L := by
    ext f
    simp only [LinearMap.mem_ker, funext_iff, φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Subtype.forall, mem_degLtFinset, orderSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  have hsurj : Function.Surjective φ := by
    intro v
    refine ⟨fun β => if h : β ∈ degLtFinset d L then v ⟨β, h⟩ else 0, ?_⟩
    ext ⟨β, hβ⟩
    change (if h : β ∈ degLtFinset d L then v ⟨β, h⟩ else 0) = v ⟨β, hβ⟩
    exact dif_pos hβ
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective φ hsurj)

/-- Lower bound `t^d ≤ #(degLtFinset d (d * t))` for `d ≥ 1`. -/
lemma pow_le_card_degLtFinset (hd : 1 ≤ d) (t : ℕ) : t ^ d ≤ (degLtFinset d (d * t)).card := by
  by_cases ht : t = 0
  · subst ht; rw [zero_pow (by omega)]; exact Nat.zero_le _
  let inj : (Fin d → Fin t) → (Fin d →₀ ℕ) :=
    fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i).val)
  have hinj : Function.Injective inj := by
    intro f₁ f₂ h
    ext i
    exact congrArg (fun α : Fin d →₀ ℕ => α i) h
  have hmaps : ∀ f : Fin d → Fin t, inj f ∈ degLtFinset d (d * t) := by
    intro f
    rw [mem_degLtFinset, totalDeg_eq_sum_univ]
    have hle : ∑ i : Fin d, (inj f) i ≤ ∑ _i : Fin d, (t - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (f i).isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hlt : d * (t - 1) < d * t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  calc t ^ d = Fintype.card (Fin d → Fin t) := by simp
    _ ≤ (degLtFinset d (d * t)).card :=
        Finset.card_le_card_of_injOn inj (fun f _ => hmaps f) (fun f₁ _ f₂ _ h => hinj h)

/-- Upper bound `#(degLtFinset d K) - #(degLtFinset d (K - m)) ≤ m * K^(d - 1)`
for `d ≥ 1, m ≤ K`. -/
lemma card_degLtFinset_sub_le (hd : 1 ≤ d) {K m : ℕ} (hmK : m ≤ K) :
    (degLtFinset d K).card - (degLtFinset d (K - m)).card ≤ m * K ^ (d - 1) := by
  classical
  have hsub : degLtFinset d (K - m) ⊆ degLtFinset d K := by
    intro α hα; rw [mem_degLtFinset] at hα ⊢; omega
  rw [← Finset.card_sdiff_of_subset hsub]
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hKpos : 0 < K := by omega
  let last : Fin d := ⟨d - 1, by omega⟩
  let enc : (Fin d →₀ ℕ) → Fin m × (Fin (d - 1) → Fin K) := fun α =>
    (⟨if h : totalDeg α - (K - m) < m then totalDeg α - (K - m) else 0,
        by split_ifs with h; exacts [h, by omega]⟩,
     fun i => ⟨if h : α ⟨i.val, by omega⟩ < K then α ⟨i.val, by omega⟩ else 0,
        by split_ifs with h; exacts [h, hKpos]⟩)
  have hinj : Set.InjOn enc ↑(degLtFinset d K \ degLtFinset d (K - m)) := by
    intro α₁ hα₁ α₂ hα₂ heq
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_degLtFinset, mem_degLtFinset] at hα₁ hα₂
    have h1 : totalDeg α₁ - (K - m) < m := by omega
    have h2 : totalDeg α₂ - (K - m) < m := by omega
    have hdeg_eq : totalDeg α₁ = totalDeg α₂ := by
      have := congrArg (fun p => p.1.val) heq
      simp only [enc, h1, h2, ↓reduceDIte] at this
      omega
    have hcoord_lt : ∀ i : Fin (d - 1), α₁ ⟨i.val, by omega⟩ = α₂ ⟨i.val, by omega⟩ := by
      intro i
      have hα₁i : α₁ ⟨i.val, by omega⟩ < K := lt_of_le_of_lt (coord_le_totalDeg α₁ _) hα₁.1
      have hα₂i : α₂ ⟨i.val, by omega⟩ < K := lt_of_le_of_lt (coord_le_totalDeg α₂ _) hα₂.1
      have := congrArg (fun p => (p.2 i).val) heq
      simpa only [enc, hα₁i, hα₂i, ↓reduceDIte] using this
    ext j
    by_cases hj : j.val < d - 1
    · exact hcoord_lt ⟨j.val, hj⟩
    · have hjlast : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
      subst hjlast
      have hs1 := totalDeg_eq_sum_univ α₁
      have hs2 := totalDeg_eq_sum_univ α₂
      have hsplit : ∀ α : Fin d →₀ ℕ,
          ∑ i : Fin d, α i = α last + ∑ i ∈ Finset.univ.erase last, α i := by
        intro α; rw [Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      have hrest : ∑ i ∈ Finset.univ.erase last, α₁ i = ∑ i ∈ Finset.univ.erase last, α₂ i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have hlt : i.val < d - 1 := by
          have := i.isLt; have : i.val ≠ d - 1 := fun h => hne (Fin.ext h); omega
        exact hcoord_lt ⟨i.val, hlt⟩
      rw [hs1, hs2, hsplit α₁, hsplit α₂, hrest] at hdeg_eq
      omega
  calc (degLtFinset d K \ degLtFinset d (K - m)).card
      ≤ Fintype.card (Fin m × (Fin (d - 1) → Fin K)) :=
        Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
    _ = m * K ^ (d - 1) := by simp

/-- Hilbert-Samuel injectivity of `subst g` on `k[[x_1, …, x_d]]` when `k[[x]]/(g)` is finite
(`d ≥ 1`). -/
lemma subst_injective_of_finite_quot {k : Type*} [Field k] [Finite k] (hd : 1 ≤ d)
    {g : Fin d → MvPowerSeries (Fin d) k} (hg : ∀ i, constantCoeff (g i) = 0)
    [Finite (MvPowerSeries (Fin d) k ⧸ Ideal.span (Set.range g))] :
    Function.Injective (subst g : MvPowerSeries (Fin d) k → MvPowerSeries (Fin d) k) := by
  classical
  have hs := hasSubst_zero_const hg
  rw [show (subst g : MvPowerSeries (Fin d) k → MvPowerSeries (Fin d) k) =
      (substAlgHom hs).toRingHom from by funext f; exact (substAlgHom_apply hs f).symm]
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply hs] at ha
  by_contra hane
  let J := Ideal.span (Set.range g)
  obtain ⟨r, αb, bb, hbb⟩ := exists_monomial_basis_of_finite (k := k) hd (I := J)
  let e : Fin r → MvPowerSeries (Fin d) k := fun j => monomial (αb j) 1
  have hsp : Submodule.span k (Set.range fun j => Ideal.Quotient.mk J (e j)) = ⊤ := by
    have hfun : (fun j => Ideal.Quotient.mk J (e j)) = ⇑bb := funext fun j => (hbb j).symm
    rw [hfun, bb.span_eq]
  have hex_m : ∃ m : ℕ, ∃ α : Fin d →₀ ℕ, totalDeg α = m ∧ coeff α a ≠ 0 := by
    obtain ⟨α, hα⟩ : ∃ α, coeff α a ≠ 0 := by
      by_contra hall; push Not at hall; exact hane (MvPowerSeries.ext hall)
    exact ⟨totalDeg α, α, rfl, hα⟩
  let m : ℕ := Nat.find hex_m
  have hm_spec : ∃ α : Fin d →₀ ℕ, totalDeg α = m ∧ coeff α a ≠ 0 := Nat.find_spec hex_m
  have hm_min : ∀ α : Fin d →₀ ℕ, totalDeg α < m → coeff α a = 0 := by
    intro α hα; by_contra hne; exact Nat.find_min hex_m hα ⟨α, rfl, hne⟩
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    obtain ⟨α, hα0, hαne⟩ := hm_spec
    have hαz : α = 0 := totalDeg_eq_zero_iff.mp (hα0.trans hm0)
    subst hαz
    have hc : constantCoeff (subst g a) = constantCoeff a := by
      rw [constantCoeff_subst hs a, finsum_eq_single _ 0]
      · simp [coeff_zero_eq_constantCoeff]
      · intro β hβ
        obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
          by_contra hall; push Not at hall; exact hβ (Finsupp.ext hall)
        rw [map_finsuppProd, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)]
        · simp
        · rw [map_pow, hg i, zero_pow hi]
    rw [ha, map_zero, ← coeff_zero_eq_constantCoeff] at hc
    exact hαne hc.symm
  have hmul_cancel : ∀ (K : ℕ) (u : MvPowerSeries (Fin d) k),
      m ≤ K → a * u ∈ orderSubmodule k d K → u ∈ orderSubmodule k d (K - m) := by
    intro K u hK hau
    by_contra hnot
    simp only [orderSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, not_forall] at hnot
    obtain ⟨β₀, hβ₀lt, hβ₀ne⟩ := hnot
    have hex_s : ∃ s : ℕ, ∃ β : Fin d →₀ ℕ, totalDeg β = s ∧ coeff β u ≠ 0 :=
      ⟨totalDeg β₀, β₀, rfl, hβ₀ne⟩
    let s : ℕ := Nat.find hex_s
    have hs_le : s ≤ totalDeg β₀ := Nat.find_min' hex_s ⟨β₀, rfl, hβ₀ne⟩
    have hs_lt : m + s < K := by omega
    have hs_min : ∀ β : Fin d →₀ ℕ, totalDeg β < s → coeff β u = 0 := by
      intro β hβ; by_contra hne; exact Nat.find_min hex_s hβ ⟨β, rfl, hne⟩
    let Sdeg (L : ℕ) : Finset (Fin d →₀ ℕ) :=
      (degLtFinset d (L + 1)).filter (fun γ => totalDeg γ = L)
    have hmemSdeg : ∀ L γ, totalDeg γ = L → γ ∈ Sdeg L := fun L γ hγ =>
      Finset.mem_filter.mpr ⟨mem_degLtFinset.mpr (by omega), hγ⟩
    let Pa : MvPolynomial (Fin d) k := ∑ γ ∈ Sdeg m, MvPolynomial.monomial γ (coeff γ a)
    let Pu : MvPolynomial (Fin d) k := ∑ γ ∈ Sdeg s, MvPolynomial.monomial γ (coeff γ u)
    have hPa_c : ∀ δ, MvPolynomial.coeff δ Pa = if totalDeg δ = m then coeff δ a else 0 := by
      intro δ
      simp only [Pa, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hδ : totalDeg δ = m
      · rw [if_pos hδ, Finset.sum_eq_single δ]
        · exact if_pos rfl
        · intro ε _ hne; exact if_neg hne
        · intro hm; exact absurd (hmemSdeg m δ hδ) hm
      · rw [if_neg hδ]
        apply Finset.sum_eq_zero; intro ε hε
        have hεm : totalDeg ε = m := (Finset.mem_filter.mp hε).2
        exact if_neg (by rintro rfl; exact hδ hεm)
    have hPu_c : ∀ δ, MvPolynomial.coeff δ Pu = if totalDeg δ = s then coeff δ u else 0 := by
      intro δ
      simp only [Pu, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hδ : totalDeg δ = s
      · rw [if_pos hδ, Finset.sum_eq_single δ]
        · exact if_pos rfl
        · intro ε _ hne; exact if_neg hne
        · intro hm; exact absurd (hmemSdeg s δ hδ) hm
      · rw [if_neg hδ]
        apply Finset.sum_eq_zero; intro ε hε
        have hεs : totalDeg ε = s := (Finset.mem_filter.mp hε).2
        exact if_neg (by rintro rfl; exact hδ hεs)
    have hPa : Pa ≠ 0 := by
      obtain ⟨γ, hγm, hγne⟩ := hm_spec
      intro h0
      have hc := congrArg (MvPolynomial.coeff γ) h0
      rw [hPa_c, if_pos hγm, MvPolynomial.coeff_zero] at hc
      exact hγne hc
    have hPu : Pu ≠ 0 := by
      obtain ⟨γ, hγs, hγne⟩ := Nat.find_spec hex_s
      intro h0
      have hc := congrArg (MvPolynomial.coeff γ) h0
      rw [hPu_c, if_pos hγs, MvPolynomial.coeff_zero] at hc
      exact hγne hc
    have hprod_ne : Pa * Pu ≠ 0 := mul_ne_zero hPa hPu
    obtain ⟨γ, hγne⟩ : ∃ γ, MvPolynomial.coeff γ (Pa * Pu) ≠ 0 := by
      by_contra hall; push Not at hall; exact hprod_ne (MvPolynomial.ext _ _ hall)
    have hcoeff_eq : MvPolynomial.coeff γ (Pa * Pu) =
        if totalDeg γ = m + s then coeff γ (a * u) else 0 := by
      rw [MvPolynomial.coeff_mul, coeff_mul]
      simp_rw [hPa_c, hPu_c]
      split_ifs with hγms
      · apply Finset.sum_congr rfl
        intro x hx
        have hsum : totalDeg x.1 + totalDeg x.2 = m + s := by
          rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx, hγms]
        by_cases h1 : totalDeg x.1 = m
        · have h2 : totalDeg x.2 = s := by omega
          simp [h1, h2]
        · rw [if_neg h1, zero_mul]
          by_cases h1lt : totalDeg x.1 < m
          · rw [hm_min x.1 h1lt, zero_mul]
          · rw [hs_min x.2 (by omega), mul_zero]
      · apply Finset.sum_eq_zero
        intro x hx
        have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg γ := by
          rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
        by_cases h1 : totalDeg x.1 = m
        · have h2 : totalDeg x.2 ≠ s := by omega
          simp [h1, h2]
        · simp [h1]
    rw [hcoeff_eq] at hγne
    split_ifs at hγne with hγms
    · exact hγne (hau γ (hγms ▸ hs_lt))
    · exact hγne rfl
  -- Choose `t = max m (r * m * d ^ (d - 1) + 1)` and `K = d * t`
  let t : ℕ := max m (r * m * d ^ (d - 1) + 1)
  let K : ℕ := d * t
  have hmK : m ≤ K := le_trans (le_max_left _ _) (Nat.le_mul_of_pos_left t (by omega))
  have ht_big : r * m * d ^ (d - 1) < t := Nat.lt_of_succ_le (le_max_right _ _)
  let IK := orderSubmodule k d K
  let Lsub : Submodule k (MvPowerSeries (Fin d) k) :=
    (Ideal.span {a} : Ideal (MvPowerSeries (Fin d) k)).restrictScalars k ⊔ IK
  let φ_base : (Fin r → MvPowerSeries (Fin d) k) →ₗ[k] (MvPowerSeries (Fin d) k ⧸ IK) :=
    { toFun := fun v => Submodule.Quotient.mk (∑ j : Fin r, subst g (v j) * e j)
      map_add' := fun v w => by
        simp only [Pi.add_apply, subst_add hs, add_mul, Finset.sum_add_distrib]
        rfl
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, subst_smul hs, smul_mul_assoc, ← Finset.smul_sum,
          RingHom.id_apply]
        exact Submodule.Quotient.mk_smul _ _ _ }
  let Lpi : Submodule k (Fin r → MvPowerSeries (Fin d) k) :=
    Submodule.pi Set.univ (fun _ => Lsub)
  have hker_le : Lpi ≤ LinearMap.ker φ_base := by
    intro v hv
    simp only [LinearMap.mem_ker, φ_base, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero]
    apply Submodule.sum_mem
    intro j _
    have hvj : v j ∈ Lsub := hv j (Set.mem_univ _)
    rw [Submodule.mem_sup] at hvj
    obtain ⟨u, hu, w, hw, hvuw⟩ := hvj
    rw [← hvuw, subst_add hs, add_mul]
    have hu0 : subst g u = 0 := by
      change u ∈ Ideal.span {a} at hu
      rw [Ideal.mem_span_singleton] at hu
      obtain ⟨q, rfl⟩ := hu
      rw [subst_mul hs, ha, zero_mul]
    rw [hu0, zero_mul, zero_add, mul_comm]
    exact mem_orderSubmodule_mul_left (e j) (subst_mem_orderSubmodule hg hw)
  let φ_quot : ((Fin r → MvPowerSeries (Fin d) k) ⧸ Lpi) →ₗ[k] (MvPowerSeries (Fin d) k ⧸ IK) :=
    Submodule.liftQ Lpi φ_base hker_le
  have hφ_surj : Function.Surjective φ_quot := by
    intro q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨v, hv⟩ := subst_module_surjective hg hsp f
    exact ⟨Submodule.Quotient.mk v, by simp [φ_quot, φ_base, hv]⟩
  have hdim_IK : Module.finrank k (MvPowerSeries (Fin d) k ⧸ IK) = (degLtFinset d K).card := by
    rw [(orderQuotEquiv k d K).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hdim_IKm : Module.finrank k (MvPowerSeries (Fin d) k ⧸ orderSubmodule k d (K - m)) =
      (degLtFinset d (K - m)).card := by
    rw [(orderQuotEquiv k d (K - m)).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  have hfd_IK : FiniteDimensional k (MvPowerSeries (Fin d) k ⧸ IK) :=
    (orderQuotEquiv k d K).symm.finiteDimensional
  have hfd_IKm : FiniteDimensional k (MvPowerSeries (Fin d) k ⧸ orderSubmodule k d (K - m)) :=
    (orderQuotEquiv k d (K - m)).symm.finiteDimensional
  let qMap : (MvPowerSeries (Fin d) k ⧸ IK) →ₗ[k] (MvPowerSeries (Fin d) k ⧸ Lsub) :=
    Submodule.mapQ IK Lsub LinearMap.id (by intro x hx; exact Submodule.mem_sup_right hx)
  have hqMap_surj : Function.Surjective qMap := by
    intro q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk f, rfl⟩
  have hfd_Lsub : FiniteDimensional k (MvPowerSeries (Fin d) k ⧸ Lsub) :=
    Module.Finite.of_surjective qMap hqMap_surj
  let mulA_base : MvPowerSeries (Fin d) k →ₗ[k] (MvPowerSeries (Fin d) k ⧸ IK) :=
    { toFun := fun u => Submodule.Quotient.mk (a * u)
      map_add' := fun u v => by rw [mul_add]; rfl
      map_smul' := fun c u => by
        rw [mul_smul_comm, RingHom.id_apply]; exact Submodule.Quotient.mk_smul _ _ _ }
  have hmulA_ker : orderSubmodule k d (K - m) ≤ LinearMap.ker mulA_base := by
    intro u hu
    simp only [LinearMap.mem_ker, mulA_base, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero]
    have ha_ord : a ∈ orderSubmodule k d m := hm_min
    have := mem_orderSubmodule_mul ha_ord hu
    rwa [Nat.add_sub_of_le hmK] at this
  let mulA : (MvPowerSeries (Fin d) k ⧸ orderSubmodule k d (K - m)) →ₗ[k]
      (MvPowerSeries (Fin d) k ⧸ IK) :=
    Submodule.liftQ _ mulA_base hmulA_ker
  have hmulA_inj : Function.Injective mulA := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [mulA, Submodule.liftQ_apply, mulA_base, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero] at hq ⊢
    exact hmul_cancel K u hmK hq
  have hmulA_range : LinearMap.range mulA ≤ LinearMap.ker qMap := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_ker, mulA, Submodule.liftQ_apply, mulA_base, LinearMap.coe_mk,
      AddHom.coe_mk, qMap, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
    apply Submodule.mem_sup_left
    exact Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
  have hdim_Lsub : Module.finrank k (MvPowerSeries (Fin d) k ⧸ Lsub) ≤
      (degLtFinset d K).card - (degLtFinset d (K - m)).card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker qMap
    have hrange_eq : LinearMap.range qMap = ⊤ := LinearMap.range_eq_top.mpr hqMap_surj
    rw [hrange_eq, finrank_top] at hrn
    have hker_ge : Module.finrank k (MvPowerSeries (Fin d) k ⧸ orderSubmodule k d (K - m)) ≤
        Module.finrank k (LinearMap.ker qMap) := by
      calc Module.finrank k (MvPowerSeries (Fin d) k ⧸ orderSubmodule k d (K - m))
          = Module.finrank k (LinearMap.range mulA) :=
            (LinearEquiv.ofInjective mulA hmulA_inj).finrank_eq
        _ ≤ Module.finrank k (LinearMap.ker qMap) := Submodule.finrank_mono hmulA_range
    rw [hdim_IK] at hrn
    rw [hdim_IKm] at hker_ge
    omega
  let piMap : (Fin r → MvPowerSeries (Fin d) k) →ₗ[k] (Fin r → MvPowerSeries (Fin d) k ⧸ Lsub) :=
    { toFun := fun v j => Submodule.Quotient.mk (v j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpiKer : LinearMap.ker piMap = Lpi := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_pi, funext_iff]
    exact forall_congr' fun j => by
      simp only [Pi.zero_apply, Set.mem_univ, forall_const]
      exact Submodule.Quotient.mk_eq_zero Lsub
  have hpiSurj : Function.Surjective piMap := by
    intro w
    have hex : ∀ j, ∃ f, Submodule.Quotient.mk f = w j :=
      fun j => Submodule.Quotient.mk_surjective _ (w j)
    choose f hf using hex
    exact ⟨f, funext hf⟩
  let piEquiv : ((Fin r → MvPowerSeries (Fin d) k) ⧸ Lpi) ≃ₗ[k]
      (Fin r → MvPowerSeries (Fin d) k ⧸ Lsub) :=
    (Submodule.quotEquivOfEq _ _ hpiKer.symm).trans
      (LinearMap.quotKerEquivOfSurjective piMap hpiSurj)
  have hfd_Lpi : FiniteDimensional k ((Fin r → MvPowerSeries (Fin d) k) ⧸ Lpi) :=
    piEquiv.symm.finiteDimensional
  have hdim_Lpi : Module.finrank k ((Fin r → MvPowerSeries (Fin d) k) ⧸ Lpi) =
      r * Module.finrank k (MvPowerSeries (Fin d) k ⧸ Lsub) := by
    rw [piEquiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hle_finrank : Module.finrank k (MvPowerSeries (Fin d) k ⧸ IK) ≤
      Module.finrank k ((Fin r → MvPowerSeries (Fin d) k) ⧸ Lpi) :=
    LinearMap.finrank_le_finrank_of_surjective hφ_surj
  rw [hdim_IK, hdim_Lpi] at hle_finrank
  have h1 : t ^ d ≤ (degLtFinset d K).card := pow_le_card_degLtFinset hd t
  have h2 : (degLtFinset d K).card - (degLtFinset d (K - m)).card ≤ m * K ^ (d - 1) :=
    card_degLtFinset_sub_le hd hmK
  have h3 : t ^ d ≤ r * (m * K ^ (d - 1)) :=
    le_trans h1 (le_trans hle_finrank (Nat.mul_le_mul_left r (le_trans hdim_Lsub h2)))
  have hKpow : K ^ (d - 1) = d ^ (d - 1) * t ^ (d - 1) := mul_pow d t (d - 1)
  have htpow : t ^ d = t * t ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [hKpow, htpow] at h3
  have h3' : t * t ^ (d - 1) ≤ (r * m * d ^ (d - 1)) * t ^ (d - 1) := by
    linarith [show r * (m * (d ^ (d - 1) * t ^ (d - 1))) = (r * m * d ^ (d - 1)) * t ^ (d - 1)
      by ring]
  have htpos : 0 < t ^ (d - 1) := pow_pos (by omega) _
  have hle_t : t ≤ r * m * d ^ (d - 1) := Nat.le_of_mul_le_mul_right h3' htpos
  omega

/-- Helper 1 for shear map: substituting `C (mkH (X i))` into `map mapZ f` equals `C (mkH f)`. -/
lemma subst_CZ_eq_C_mk {k : Type*} [Field k] (hd : 1 ≤ d)
    {I : Ideal (MvPowerSeries (Fin d) k)} [Finite (MvPowerSeries (Fin d) k ⧸ I)]
    (f : MvPowerSeries (Fin d) k) :
    subst (fun i : Fin d => (C (Ideal.Quotient.mk I (X i)) :
        MvPowerSeries (Fin d) (MvPowerSeries (Fin d) k ⧸ I)))
      (MvPowerSeries.map (algebraMap k (MvPowerSeries (Fin d) k ⧸ I)) f) =
      C (Ideal.Quotient.mk I f) := by
  classical
  let H := MvPowerSeries (Fin d) k ⧸ I
  let mkH : MvPowerSeries (Fin d) k →+* H := Ideal.Quotient.mk I
  let mapZ : k →+* H := algebraMap k H
  let Z : Fin d → H := fun i => mkH (X i)
  have hZ_nil : ∀ i : Fin d, IsNilpotent (Z i) := fun i => isNilpotent_mk_X_of_finite i
  have hCZ : HasSubst (fun i : Fin d => (C (Z i) : MvPowerSeries (Fin d) H)) :=
    hasSubst_of_constantCoeff_nilpotent (fun i => by simpa using hZ_nil i)
  let N : ℕ := 1 + Finset.univ.sup (fun i : Fin d => Classical.choose (hZ_nil i))
  have hN1 : 1 ≤ N := Nat.le_add_right 1 _
  have hZN : ∀ i : Fin d, (Z i) ^ N = 0 := by
    intro i
    have hle : Classical.choose (hZ_nil i) ≤ N :=
      le_trans
        (Finset.le_sup (f := fun j : Fin d => Classical.choose (hZ_nil j)) (Finset.mem_univ i))
        (Nat.le_add_left _ 1)
    rw [← Nat.add_sub_of_le hle, pow_add, Classical.choose_spec (hZ_nil i), zero_mul]
  have hXN : ∀ i : Fin d, (X i : MvPowerSeries (Fin d) k) ^ N ∈ I := by
    intro i; rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]; exact hZN i
  let S := degLtFinset d (d * N)
  let f₀ : MvPowerSeries (Fin d) k := ∑ β ∈ S, C (coeff β f) * monomial β 1
  have hdiff : f - f₀ ∈ orderSubmodule k d (d * N) := by
    intro β hβ
    rw [map_sub, map_sum, Finset.sum_eq_single β]
    · simp [coeff_C_mul]
    · intro γ _ hne; rw [coeff_C_mul, coeff_monomial, if_neg hne.symm, mul_zero]
    · intro hm; exact absurd (mem_degLtFinset.mpr hβ) hm
  have hsp := mem_span_pow_X_of_order hd hN1 hdiff
  have hmemI : f - f₀ ∈ I :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXN i) hsp
  have hmk_eq : mkH f = mkH f₀ := Ideal.Quotient.eq.mpr hmemI
  have hsub_diff : subst (fun i => (C (Z i) : MvPowerSeries (Fin d) H))
      (MvPowerSeries.map mapZ (f - f₀)) = 0 := by
    rw [Ideal.mem_span_range_iff_exists_fun] at hsp
    obtain ⟨c, hc⟩ := hsp
    rw [← hc, map_sum, ← substAlgHom_apply hCZ, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change substAlgHom hCZ (MvPowerSeries.map mapZ (c i * (X i) ^ N)) = 0
    rw [map_mul, map_pow, map_X, map_mul, map_pow, substAlgHom_X hCZ, ← map_pow, hZN i, map_zero,
      mul_zero]
  have hsub_eq : subst (fun i => (C (Z i) : MvPowerSeries (Fin d) H)) (MvPowerSeries.map mapZ f) =
      subst (fun i => (C (Z i) : MvPowerSeries (Fin d) H)) (MvPowerSeries.map mapZ f₀) := by
    rw [← sub_eq_zero, ← subst_sub hCZ, ← map_sub]
    exact hsub_diff
  rw [hsub_eq, hmk_eq]
  simp only [f₀, map_sum, ← substAlgHom_apply hCZ]
  apply Finset.sum_congr rfl
  intro β _
  rw [map_mul, map_C, map_monomial, map_one, map_mul, substAlgHom_apply hCZ, subst_C,
    substAlgHom_monomial hCZ, map_one, map_mul]
  have hCmk : (C (mkH (C (coeff β f))) : MvPowerSeries (Fin d) H) =
      (C (mapZ (coeff β f)) : MvPowerSeries (Fin d) H) := rfl
  rw [one_mul, map_mul, hCmk]
  congr 1
  rw [monomial_eq_finsuppProd_X, map_finsuppProd, map_finsuppProd]
  apply Finsupp.prod_congr
  intro i _; rw [map_pow, map_pow]

/-- Helper 2 for shear map: `θ (g i) = map mapZ (g i)` and `constantCoeff (wShear j) = Z j`. -/
lemma shear_map_properties (F : FormalGroupLaw ℤ_[p] d) (hd : 1 ≤ d) (n : ℕ)
    [Finite (MvPowerSeries (Fin d) (ZMod p) ⧸ Ideal.span (Set.range (iterMulPBar F n)))] :
    let g := iterMulPBar F n
    let I := Ideal.span (Set.range g)
    let H := MvPowerSeries (Fin d) (ZMod p) ⧸ I
    let mapZ : ZMod p →+* H := algebraMap (ZMod p) H
    let Z : Fin d → H := fun i => Ideal.Quotient.mk I (X i)
    let FH : Fin d → MvPowerSeries (Fin d ⊕ Fin d) H :=
      fun i => MvPowerSeries.map (mapZ.comp PadicInt.toZMod) (F.series i)
    let uShear : Fin d ⊕ Fin d → MvPowerSeries (Fin d) H := Sum.elim (fun j => C (Z j)) X
    let wShear : Fin d → MvPowerSeries (Fin d) H := fun j => subst uShear (FH j)
    (∀ j : Fin d, constantCoeff (wShear j) = Z j) ∧
    HasSubst wShear ∧
    (∀ i : Fin d, subst wShear (MvPowerSeries.map mapZ (g i)) = MvPowerSeries.map mapZ (g i)) := by
  classical
  intro g I H mapZ Z FH uShear wShear
  have hg : ∀ i, constantCoeff (g i) = 0 := iterMulPBar_constantCoeff_zero F n
  have hZ_nil : ∀ i : Fin d, IsNilpotent (Z i) := fun i => isNilpotent_mk_X_of_finite i
  have huShear : HasSubst uShear := by
    apply hasSubst_of_constantCoeff_nilpotent
    rintro (j | j)
    · simpa [uShear] using hZ_nil j
    · simp only [uShear, Sum.elim_inr, constantCoeff_X]; exact IsNilpotent.zero
  have hwShear_const : ∀ j : Fin d, constantCoeff (wShear j) = Z j := by
    intro j
    have hCZ : HasSubst (fun i : Fin d => (C (Z i) : MvPowerSeries (Fin d) H)) :=
      hasSubst_of_constantCoeff_nilpotent (fun i => by simpa using hZ_nil i)
    have h0 : HasSubst (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) := HasSubst.zero
    have hrid := congrArg (MvPowerSeries.map (mapZ.comp PadicInt.toZMod)) (F.right_id j)
    rw [evalF, map_subst (hasSubst_sumElim (fun _ => constantCoeff_X _) (fun _ => map_zero _))]
      at hrid
    have hrid' : subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) H) (fun _ => 0)) (FH j) =
        X j := by
      convert hrid using 1
      · congr 1; funext s; cases s <;> simp
      · simp
    have hsub0 := congrArg (subst (fun i : Fin d => (C (Z i) : MvPowerSeries (Fin d) H))) hrid'
    rw [subst_X hCZ, subst_comp_subst_apply
      (hasSubst_sumElim (fun _ => constantCoeff_X _) (fun _ => map_zero _)) hCZ] at hsub0
    have heq1 : (fun s : Fin d ⊕ Fin d =>
        subst (fun i : Fin d => (C (Z i) : MvPowerSeries (Fin d) H))
          (Sum.elim (X : Fin d → MvPowerSeries (Fin d) H)
            (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) s)) =
        Sum.elim (fun i => C (Z i)) (fun _ => 0) := by
      funext s; cases s with
      | inl i => exact subst_X hCZ i
      | inr i => exact subst_zero_series hCZ
    rw [heq1] at hsub0
    have hsubZ := subst_comp_subst_apply huShear h0 (FH j)
    have heq2 : (fun s => subst (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) (uShear s)) =
        Sum.elim (fun i => C (Z i)) (fun _ => 0) := by
      funext s; cases s with
      | inl i => simp [uShear, subst_C]
      | inr i => exact subst_X h0 i
    rw [heq2, hsub0] at hsubZ
    have hcc := congrArg constantCoeff hsubZ
    rw [show (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) = 0 from rfl,
      subst_zero_eq_C_constantCoeff, show algebraMap H H = RingHom.id H from rfl,
      MvPowerSeries.map_id, RingHom.id_apply, constantCoeff_C, constantCoeff_C] at hcc
    exact hcc
  have hwShear : HasSubst wShear :=
    hasSubst_of_constantCoeff_nilpotent (fun j => by rw [hwShear_const j]; exact hZ_nil j)
  refine ⟨hwShear_const, hwShear, fun i => ?_⟩
  let xL : Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p] := fun j => X (Sum.inl j)
  let xR : Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p] := fun j => X (Sum.inr j)
  have hhom := iterMulP_hom F n (a := xL) (b := xR)
    (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _) i
  have hhom_H := congrArg (MvPowerSeries.map (mapZ.comp PadicInt.toZMod)) hhom
  have hFx : evalF F.series xL xR = F.series := by
    funext j; rw [evalF]
    have : Sum.elim xL xR = (X : Fin d ⊕ Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p]) := by
      funext s; cases s <;> rfl
    rw [this, subst_self]; rfl
  rw [hFx] at hhom_H
  have hsF : HasSubst F.series := hasSubst_zero_const (fgl_constantCoeff_zero F)
  have hsxL : HasSubst xL := hasSubst_zero_const (fun _ => constantCoeff_X _)
  have hsxR : HasSubst xR := hasSubst_zero_const (fun _ => constantCoeff_X _)
  have hgnL : ∀ j, constantCoeff (subst xL (iterMulP F n j)) = 0 := fun j =>
    constantCoeff_subst_eq_zero hsxL (fun _ => constantCoeff_X _)
      (iterMulP_constantCoeff_zero F n j)
  have hgnR : ∀ j, constantCoeff (subst xR (iterMulP F n j)) = 0 := fun j =>
    constantCoeff_subst_eq_zero hsxR (fun _ => constantCoeff_X _)
      (iterMulP_constantCoeff_zero F n j)
  rw [map_subst hsF, evalF, map_subst (hasSubst_sumElim hgnL hgnR)] at hhom_H
  have hsub := congrArg (subst uShear) hhom_H
  have hsFH : HasSubst FH := hasSubst_zero_const fun j => by
    rw [constantCoeff_map, fgl_constantCoeff_zero, map_zero]
  have hsRHS : HasSubst (fun s => MvPowerSeries.map (mapZ.comp PadicInt.toZMod)
      (Sum.elim (fun j => subst xL (iterMulP F n j)) (fun j => subst xR (iterMulP F n j)) s)) := by
    apply hasSubst_zero_const
    rintro (j | j)
    · rw [Sum.elim_inl, constantCoeff_map, hgnL j, map_zero]
    · rw [Sum.elim_inr, constantCoeff_map, hgnR j, map_zero]
  rw [subst_comp_subst_apply hsFH huShear, subst_comp_subst_apply hsRHS huShear] at hsub
  have hLHS_eq : subst (fun j => subst uShear (FH j))
      (MvPowerSeries.map (mapZ.comp PadicInt.toZMod) (iterMulP F n i)) =
      subst wShear (MvPowerSeries.map mapZ (g i)) := by
    rw [← MvPowerSeries.map_map]; rfl
  rw [hLHS_eq] at hsub
  rw [hsub]
  have hRHS_arg : (fun s => subst uShear (MvPowerSeries.map (mapZ.comp PadicInt.toZMod)
      (Sum.elim (fun j => subst xL (iterMulP F n j)) (fun j => subst xR (iterMulP F n j)) s))) =
      Sum.elim (fun _ => 0) (fun j => MvPowerSeries.map mapZ (g j)) := by
    funext s
    cases s with
    | inl j =>
      simp only [Sum.elim_inl]
      rw [map_subst hsxL, subst_comp_subst_apply
        (hasSubst_zero_const fun k => by simp [xL]) huShear]
      have hcomp : (fun k : Fin d => subst uShear
          (MvPowerSeries.map (mapZ.comp PadicInt.toZMod) (xL k))) = fun k => C (Z k) := by
        funext k; simp [xL, subst_X huShear, uShear]
      rw [hcomp, ← MvPowerSeries.map_map,
        show MvPowerSeries.map PadicInt.toZMod (iterMulP F n j) = g j from rfl,
        subst_CZ_eq_C_mk hd (g j)]
      have hmk0 : Ideal.Quotient.mk I (g j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
      rw [hmk0, map_zero]
    | inr j =>
      simp only [Sum.elim_inr]
      rw [map_subst hsxR, subst_comp_subst_apply
        (hasSubst_zero_const fun k => by simp [xR]) huShear]
      have hcomp : (fun k : Fin d => subst uShear
          (MvPowerSeries.map (mapZ.comp PadicInt.toZMod) (xR k))) = X := by
        funext k; simp [xR, subst_X huShear, uShear]
      rw [hcomp, subst_self, id_eq, ← MvPowerSeries.map_map]; rfl
  rw [hRHS_arg]
  have hlid := congrArg (MvPowerSeries.map (mapZ.comp PadicInt.toZMod)) (F.left_id i)
  rw [evalF, map_subst
    (hasSubst_sumElim (fun _ => map_zero _) (fun _ => constantCoeff_X _))] at hlid
  have hlid' : subst (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) X) (FH i) =
      X i := by
    convert hlid using 1
    · congr 1; funext s; cases s <;> simp
    · simp
  have hsgH : HasSubst (fun j : Fin d => MvPowerSeries.map mapZ (g j)) :=
    hasSubst_zero_const fun j => by rw [constantCoeff_map, hg j, map_zero]
  have hsubL := congrArg (subst (fun j : Fin d => MvPowerSeries.map mapZ (g j))) hlid'
  rw [subst_X hsgH, subst_comp_subst_apply
    (hasSubst_sumElim (fun _ => map_zero _) (fun _ => constantCoeff_X _)) hsgH] at hsubL
  have heqL : (fun s => subst (fun j : Fin d => MvPowerSeries.map mapZ (g j))
      (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) X s)) =
      Sum.elim (fun _ => 0) (fun j => MvPowerSeries.map mapZ (g j)) := by
    funext s; cases s with
    | inl j => exact subst_zero_series hsgH
    | inr j => exact subst_X hsgH j
  rw [heqL] at hsubL
  exact hsubL

/-- Shear-map proof: for `F` of finite height and `d ≥ 1`,
`a ↦ ∑ j, subst (iterMulPBar F n) (a j) * e j` is bijective on `𝔽_p[[x]]`. -/
lemma subst_iterMulPBar_bijective (F : FormalGroupLaw ℤ_[p] d) (hF : HasFiniteHeight F)
    (hd : 1 ≤ d) (n : ℕ) :
    ∃ (r : ℕ) (α : Fin r → (Fin d →₀ ℕ)),
      Function.Bijective (fun a : Fin r → MvPowerSeries (Fin d) (ZMod p) =>
        ∑ j : Fin r, subst (iterMulPBar F n) (a j) * monomial (α j) 1) := by
  classical
  have hfin : Finite (MvPowerSeries (Fin d) (ZMod p) ⧸
      Ideal.span (Set.range (iterMulPBar F n))) := finite_quot_iterMulPBar F hF hd n
  let g := iterMulPBar F n
  have hg : ∀ i, constantCoeff (g i) = 0 := iterMulPBar_constantCoeff_zero F n
  let I := Ideal.span (Set.range g)
  let H := MvPowerSeries (Fin d) (ZMod p) ⧸ I
  let mkH : MvPowerSeries (Fin d) (ZMod p) →+* H := Ideal.Quotient.mk I
  obtain ⟨r, α, bH, hbH⟩ := exists_monomial_basis_of_finite (k := ZMod p) hd (I := I)
  let e : Fin r → MvPowerSeries (Fin d) (ZMod p) := fun j => monomial (α j) 1
  have hsp : Submodule.span (ZMod p) (Set.range fun j => mkH (e j)) = ⊤ := by
    have hfun : (fun j => mkH (e j)) = ⇑bH := funext fun j => (hbH j).symm
    rw [hfun, bH.span_eq]
  refine ⟨r, α, ?_, subst_module_surjective hg hsp⟩
  have hφ_inj : Function.Injective (subst g) := subst_injective_of_finite_quot hd hg
  let mapZ : ZMod p →+* H := algebraMap (ZMod p) H
  let Z : Fin d → H := fun i => mkH (X i)
  let FH : Fin d → MvPowerSeries (Fin d ⊕ Fin d) H :=
    fun i => MvPowerSeries.map (mapZ.comp PadicInt.toZMod) (F.series i)
  let uShear : Fin d ⊕ Fin d → MvPowerSeries (Fin d) H := Sum.elim (fun j => C (Z j)) X
  let wShear : Fin d → MvPowerSeries (Fin d) H := fun j => subst uShear (FH j)
  obtain ⟨hwShear_const, hwShear, hθ_g⟩ := shear_map_properties F hd n
  let θ : MvPowerSeries (Fin d) (ZMod p) →+* MvPowerSeries (Fin d) H :=
    (substAlgHom hwShear).toRingHom.comp (MvPowerSeries.map mapZ)
  have hθ_subst : ∀ f : MvPowerSeries (Fin d) (ZMod p),
      θ (subst g f) = MvPowerSeries.map mapZ (subst g f) := by
    intro f
    have hsg := hasSubst_zero_const hg
    have hsgH : HasSubst (fun j : Fin d => MvPowerSeries.map mapZ (g j)) :=
      hasSubst_zero_const fun j => by rw [constantCoeff_map, hg j, map_zero]
    simp only [θ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      substAlgHom_apply hwShear]
    rw [map_subst hsg, subst_comp_subst_apply hsgH hwShear]
    congr 1
    funext j
    exact hθ_g j
  have hlin_inj : ∀ a : Fin r → MvPowerSeries (Fin d) (ZMod p),
      (∑ j : Fin r, subst g (a j) * e j) = 0 → a = 0 := by
    intro a ha
    have hθa := congrArg θ ha
    rw [map_zero, map_sum] at hθa
    simp_rw [map_mul, hθ_subst] at hθa
    let M : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin d) (ZMod p)) :=
      fun j l γ => bH.repr (coeff γ (θ (e j))) l
    have hM0 : M.map constantCoeff = (1 : Matrix (Fin r) (Fin r) (ZMod p)) := by
      ext j l
      simp only [Matrix.one_apply]
      change bH.repr (constantCoeff (θ (e j))) l = if j = l then 1 else 0
      have hcc_θ : constantCoeff (θ (e j)) = bH j := by
        have h0 : HasSubst (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) := HasSubst.zero
        have hsub0 : subst (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) (θ (e j)) =
            C (mkH (e j)) := by
          simp only [θ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            substAlgHom_apply hwShear]
          rw [subst_comp_subst_apply hwShear h0]
          have hcomp : (fun i : Fin d => subst (0 : Fin d → MvPowerSeries (Fin d) H)
              (wShear i)) = fun i => C (Z i) := by
            funext i
            rw [subst_zero_eq_C_constantCoeff, show algebraMap H H = RingHom.id H from rfl,
              MvPowerSeries.map_id, RingHom.id_apply, hwShear_const i]
          rw [show (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) = 0 from rfl, hcomp,
            subst_CZ_eq_C_mk hd]
        have hcc := congrArg constantCoeff hsub0
        rw [show (fun _ : Fin d => (0 : MvPowerSeries (Fin d) H)) = 0 from rfl,
          subst_zero_eq_C_constantCoeff, show algebraMap H H = RingHom.id H from rfl,
          MvPowerSeries.map_id, RingHom.id_apply, constantCoeff_C, constantCoeff_C] at hcc
        rw [hcc, ← hbH j]
      rw [hcc_θ, bH.repr_self, Finsupp.single_apply]
    have hdet_unit : IsUnit M.det := by
      rw [isUnit_iff_constantCoeff]
      have hdet : constantCoeff M.det = (M.map constantCoeff).det := by
        simpa using RingHom.map_det constantCoeff M
      rw [hdet, hM0, Matrix.det_one]
      exact isUnit_one
    have hvec : Matrix.vecMul (fun j => subst g (a j)) M = 0 := by
      ext l γ
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, map_zero]
      have hcoeff0 : coeff γ
          (∑ j : Fin r, MvPowerSeries.map mapZ (subst g (a j)) * θ (e j)) = 0 := by
        rw [hθa, map_zero]
      have hrepr0 : (∑ j : Fin r,
          bH.repr (coeff γ (MvPowerSeries.map mapZ (subst g (a j)) * θ (e j))) l) = 0 := by
        have := congrArg (fun x : H => bH.repr x l) hcoeff0
        rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, map_sum,
          Finsupp.finsetSum_apply] at this
        exact this
      rw [← hrepr0, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff_mul, coeff_mul, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro x _
      rw [coeff_map]
      change coeff x.1 (subst g (a j)) * bH.repr (coeff x.2 (θ (e j))) l =
        bH.repr (algebraMap (ZMod p) H (coeff x.1 (subst g (a j))) * coeff x.2 (θ (e j))) l
      rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hmul_adj : Matrix.vecMul (fun j => subst g (a j)) (M * M.adjugate) = 0 := by
      rw [← Matrix.vecMul_vecMul, hvec, Matrix.zero_vecMul]
    rw [Matrix.mul_adjugate] at hmul_adj
    funext j
    have hj : M.det * subst g (a j) = 0 := by
      have := congrFun hmul_adj j
      simpa [Matrix.vecMul_smul, Matrix.vecMul_one, smul_eq_mul] using this
    have hsg0 : subst g (a j) = 0 := by
      obtain ⟨u, hu⟩ := hdet_unit
      have h1 : (u : MvPowerSeries (Fin d) (ZMod p)) * subst g (a j) = 0 := by
        rw [hu]; exact hj
      calc subst g (a j) = ↑u⁻¹ * ((u : MvPowerSeries (Fin d) (ZMod p)) * subst g (a j)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 0 := by rw [h1, mul_zero]
    exact hφ_inj (by rw [hsg0]; exact (subst_zero_series (hasSubst_zero_const hg)).symm)
  intro a₁ a₂ h
  have hsub : (∑ j : Fin r, subst g (a₁ j - a₂ j) * e j) = 0 := by
    have hsg := hasSubst_zero_const hg
    simp_rw [subst_sub hsg, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (hlin_inj (a₁ - a₂) hsub)

/-- Lift the `𝔽_p[[x]]`-basis to a `ℤ_[p][[t]]`-basis of `ℤ_[p][[x]]`, and mod out by
`Ideal.span (range (iterMulP F n))` to obtain a `ℤ_[p]`-basis of `R_n` consisting of monomials! -/
lemma exists_padic_quot_basis (F : FormalGroupLaw ℤ_[p] d) (hF : HasFiniteHeight F)
    (hd : 1 ≤ d) (n : ℕ) :
    ∃ (r : ℕ) (α : Fin r → (Fin d →₀ ℕ))
      (b : Module.Basis (Fin r) ℤ_[p]
        (MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span (Set.range (iterMulP F n)))),
      ∀ j : Fin r,
        b j = Ideal.Quotient.mk (Ideal.span (Set.range (iterMulP F n))) (monomial (α j) 1) := by
  classical
  obtain ⟨r, α, hbij_bar⟩ := subst_iterMulPBar_bijective F hF hd n
  let g := iterMulP F n
  have hg : ∀ i, constantCoeff (g i) = 0 := iterMulP_constantCoeff_zero F n
  have hsg : HasSubst g := hasSubst_zero_const hg
  let e : Fin r → MvPowerSeries (Fin d) ℤ_[p] := fun j => monomial (α j) 1
  let eBar : Fin r → MvPowerSeries (Fin d) (ZMod p) := fun j => monomial (α j) 1
  let π : (Fin r → MvPowerSeries (Fin d) ℤ_[p]) → MvPowerSeries (Fin d) ℤ_[p] :=
    fun a => ∑ j : Fin r, subst g (a j) * e j
  let πBar : (Fin r → MvPowerSeries (Fin d) (ZMod p)) → MvPowerSeries (Fin d) (ZMod p) :=
    fun a => ∑ j : Fin r, subst (iterMulPBar F n) (a j) * eBar j
  have hbij_πBar : Function.Bijective πBar := hbij_bar
  have hmap_π : ∀ a : Fin r → MvPowerSeries (Fin d) ℤ_[p],
      MvPowerSeries.map PadicInt.toZMod (π a) =
        πBar (fun j => MvPowerSeries.map PadicInt.toZMod (a j)) := by
    intro a
    simp only [π, πBar, map_sum, map_mul, map_subst hsg]
    apply Finset.sum_congr rfl; intro j _
    simp only [e, eBar, map_monomial, map_one]; rfl
  have htoZMod_zero : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
    intro x
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  -- Step 1: `π` is injective!
  have hπ_inj : Function.Injective π := by
    have hlin : ∀ a : Fin r → MvPowerSeries (Fin d) ℤ_[p], π a = 0 → a = 0 := by
      intro a ha
      by_contra hane
      have hex : ∃ v : ℕ, ∃ (j : Fin r) (β : Fin d →₀ ℕ),
          coeff β (a j) ≠ 0 ∧ (coeff β (a j)).valuation = v := by
        have : ∃ j β, coeff β (a j) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hane (funext fun j => MvPowerSeries.ext fun β => hall j β)
        obtain ⟨j, β, hne⟩ := this
        exact ⟨(coeff β (a j)).valuation, j, β, hne, rfl⟩
      let v₀ : ℕ := Nat.find hex
      have hv₀_spec := Nat.find_spec hex
      have hv₀_dvd : ∀ j β, (p : ℤ_[p]) ^ v₀ ∣ coeff β (a j) := by
        intro j β
        by_cases hc0 : coeff β (a j) = 0
        · rw [hc0]; exact dvd_zero _
        · have hle : v₀ ≤ (coeff β (a j)).valuation := Nat.find_min' hex ⟨j, β, hc0, rfl⟩
          exact (padicInt_pow_p_dvd_iff hc0 v₀).mpr hle
      let a' : Fin r → MvPowerSeries (Fin d) ℤ_[p] := fun j β => Classical.choose (hv₀_dvd j β)
      have ha_eq : ∀ j, a j = C ((p : ℤ_[p]) ^ v₀) * a' j := by
        intro j; ext β
        rw [coeff_C_mul]
        exact Classical.choose_spec (hv₀_dvd j β)
      have hπ_eq : π a = C ((p : ℤ_[p]) ^ v₀) * π a' := by
        simp only [π, ha_eq, subst_mul hsg, subst_C, mul_assoc, Finset.mul_sum]
      have hπa' : π a' = 0 := by
        rw [hπ_eq] at ha
        ext β
        have hβ := congrArg (coeff β) ha
        rw [coeff_C_mul, map_zero] at hβ
        exact (mul_eq_zero.mp hβ).resolve_left (pow_ne_zero v₀ hp_ne)
      have hbar0 : πBar (fun j => MvPowerSeries.map PadicInt.toZMod (a' j)) = 0 := by
        rw [← hmap_π, hπa', map_zero]
      have hbar_zero : πBar 0 = 0 := by
        simp [πBar, subst_zero_series (hasSubst_zero_const (iterMulPBar_constantCoeff_zero F n))]
      have ha'bar : (fun j => MvPowerSeries.map PadicInt.toZMod (a' j)) = 0 :=
        hbij_πBar.1 (hbar0.trans hbar_zero.symm)
      obtain ⟨j₀, β₀, hne₀, hval₀⟩ := hv₀_spec
      have hbar_jβ : PadicInt.toZMod (coeff β₀ (a' j₀)) = 0 := by
        have := congrArg (fun u : Fin r → MvPowerSeries (Fin d) (ZMod p) => coeff β₀ (u j₀)) ha'bar
        simpa [coeff_map] using this
      rw [htoZMod_zero] at hbar_jβ
      obtain ⟨q, hq⟩ := hbar_jβ
      have hdvd_succ : (p : ℤ_[p]) ^ (v₀ + 1) ∣ coeff β₀ (a j₀) := by
        have hspec := Classical.choose_spec (hv₀_dvd j₀ β₀)
        change coeff β₀ (a j₀) = (p : ℤ_[p]) ^ v₀ * coeff β₀ (a' j₀) at hspec
        rw [hspec, hq, pow_succ]; exact ⟨q, by ring⟩
      have hle_succ := (padicInt_pow_p_dvd_iff hne₀ (v₀ + 1)).mp hdvd_succ
      omega
    intro a₁ a₂ h
    have hsub : π (a₁ - a₂) = 0 := by
      simp only [π, Pi.sub_apply, subst_sub hsg, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (hlin (a₁ - a₂) hsub)
  -- Step 2: `π` is surjective (explicit `p`-adic lifting)!
  have hπ_surj : Function.Surjective π := by
    have hlift_step : ∀ rem : MvPowerSeries (Fin d) ℤ_[p],
        ∃ (b : Fin r → MvPowerSeries (Fin d) ℤ_[p]) (rem' : MvPowerSeries (Fin d) ℤ_[p]),
          rem = π b + C (p : ℤ_[p]) * rem' := by
      intro rem
      obtain ⟨bBar, hbBar⟩ := hbij_πBar.2 (MvPowerSeries.map PadicInt.toZMod rem)
      let b : Fin r → MvPowerSeries (Fin d) ℤ_[p] := fun j β => ((coeff β (bBar j)).val : ℤ_[p])
      have hb_map : (fun j => MvPowerSeries.map PadicInt.toZMod (b j)) = bBar := by
        funext j; ext β
        rw [coeff_map]
        change PadicInt.toZMod ((coeff β (bBar j)).val : ℤ_[p]) = coeff β (bBar j)
        rw [map_natCast, ZMod.natCast_zmod_val]
      have hdvd : ∀ β, (p : ℤ_[p]) ∣ coeff β (rem - π b) := by
        intro β
        rw [← htoZMod_zero, ← coeff_map, map_sub, hmap_π, hb_map, hbBar, sub_self, map_zero]
      let rem' : MvPowerSeries (Fin d) ℤ_[p] := fun β => Classical.choose (hdvd β)
      refine ⟨b, rem', ?_⟩
      ext β
      rw [map_add, coeff_C_mul]
      have hsp : coeff β rem - coeff β (π b) = (p : ℤ_[p]) * rem' β := by
        have hspec : coeff β (rem - π b) = (p : ℤ_[p]) * rem' β := Classical.choose_spec (hdvd β)
        rwa [map_sub] at hspec
      exact eq_add_of_sub_eq' hsp
    let liftB (rem : MvPowerSeries (Fin d) ℤ_[p]) : Fin r → MvPowerSeries (Fin d) ℤ_[p] :=
      Classical.choose (hlift_step rem)
    let liftR (rem : MvPowerSeries (Fin d) ℤ_[p]) : MvPowerSeries (Fin d) ℤ_[p] :=
      Classical.choose (Classical.choose_spec (hlift_step rem))
    have hlift_eq : ∀ rem, rem = π (liftB rem) + C (p : ℤ_[p]) * liftR rem :=
      fun rem => Classical.choose_spec (Classical.choose_spec (hlift_step rem))
    intro f
    let seqR : ℕ → MvPowerSeries (Fin d) ℤ_[p] := Nat.rec f (fun _ r => liftR r)
    let seqB : ℕ → Fin r → MvPowerSeries (Fin d) ℤ_[p] := fun m => liftB (seqR m)
    have hiter : ∀ M : ℕ,
        f = (∑ m ∈ Finset.range M, C ((p : ℤ_[p]) ^ m) * π (seqB m)) +
          C ((p : ℤ_[p]) ^ M) * seqR M := by
      intro M
      induction M with
      | zero => simp [seqR]
      | succ M ih =>
        rw [ih, Finset.sum_range_succ, add_assoc]
        congr 1
        conv_lhs => rw [hlift_eq (seqR M)]
        rw [mul_add, ← mul_assoc, ← map_mul, ← pow_succ]
    have hsumm : ∀ (j : Fin r) (β : Fin d →₀ ℕ),
        Summable (fun m : ℕ => (p : ℤ_[p]) ^ m * coeff β (seqB m j)) := by
      intro j β
      apply Summable.of_norm_bounded (g := fun m : ℕ => ((p : ℝ)⁻¹) ^ m)
      · exact summable_geometric_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt))
      · intro m
        rw [norm_mul, norm_pow, PadicInt.norm_p]
        calc ((p : ℝ)⁻¹) ^ m * ‖coeff β (seqB m j)‖
            ≤ ((p : ℝ)⁻¹) ^ m * 1 :=
              mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
          _ = ((p : ℝ)⁻¹) ^ m := mul_one _
    let a : Fin r → MvPowerSeries (Fin d) ℤ_[p] := fun j β =>
      ∑' m : ℕ, (p : ℤ_[p]) ^ m * coeff β (seqB m j)
    refine ⟨a, ?_⟩
    have hdvd_tail : ∀ (M : ℕ) (j : Fin r) (β : Fin d →₀ ℕ),
        (p : ℤ_[p]) ^ M ∣
          coeff β (a j - ∑ m ∈ Finset.range M, C ((p : ℤ_[p]) ^ m) * seqB m j) := by
      intro M j β
      rw [map_sub, map_sum]
      simp_rw [coeff_C_mul]
      change (p : ℤ_[p]) ^ M ∣
        (∑' m : ℕ, (p : ℤ_[p]) ^ m * coeff β (seqB m j)) -
          ∑ m ∈ Finset.range M, (p : ℤ_[p]) ^ m * coeff β (seqB m j)
      rw [← (hsumm j β).sum_add_tsum_nat_add M, add_sub_cancel_left]
      have hsumm_shift : Summable (fun m : ℕ => (p : ℤ_[p]) ^ m * coeff β (seqB (m + M) j)) := by
        apply Summable.of_norm_bounded (g := fun m : ℕ => ((p : ℝ)⁻¹) ^ m)
        · exact summable_geometric_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt))
        · intro m
          rw [norm_mul, norm_pow, PadicInt.norm_p]
          calc ((p : ℝ)⁻¹) ^ m * ‖coeff β (seqB (m + M) j)‖
              ≤ ((p : ℝ)⁻¹) ^ m * 1 :=
                mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
            _ = ((p : ℝ)⁻¹) ^ m := mul_one _
      refine ⟨∑' m : ℕ, (p : ℤ_[p]) ^ m * coeff β (seqB (m + M) j), ?_⟩
      rw [← hsumm_shift.tsum_mul_left]
      congr 1; funext m; rw [pow_add]; ring
    ext β
    by_contra hne
    have hpos : 0 < ‖coeff β (π a - f)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨M, hM⟩ := PadicInt.exists_pow_neg_lt (p := p) hpos
    let tail : Fin r → MvPowerSeries (Fin d) ℤ_[p] := fun j γ =>
      Classical.choose (hdvd_tail M j γ)
    have ha_split : ∀ j, a j =
        (∑ m ∈ Finset.range M, C ((p : ℤ_[p]) ^ m) * seqB m j) + C ((p : ℤ_[p]) ^ M) * tail j := by
      intro j; ext γ
      rw [map_add, coeff_C_mul]
      exact eq_add_of_sub_eq' (Classical.choose_spec (hdvd_tail M j γ))
    have hπ_split : π a =
        (∑ m ∈ Finset.range M, C ((p : ℤ_[p]) ^ m) * π (seqB m)) +
          C ((p : ℤ_[p]) ^ M) * π tail := by
      simp only [π, ha_split, subst_add hsg, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [← substAlgHom_apply hsg, map_sum, map_mul, substAlgHom_apply hsg, subst_C,
          Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [← Finset.mul_sum]
      · simp_rw [subst_mul hsg, subst_C, mul_assoc, ← Finset.mul_sum]
    have hdiff_eq : π a - f = C ((p : ℤ_[p]) ^ M) * (π tail - seqR M) := by
      conv_lhs => rw [hπ_split, hiter M]
      ring
    have hnorm : ‖coeff β (π a - f)‖ ≤ (p : ℝ) ^ (-(M : ℤ)) := by
      rw [hdiff_eq, coeff_C_mul, norm_mul, PadicInt.norm_p_pow]
      calc (p : ℝ) ^ (-(M : ℤ)) * ‖coeff β (π tail - seqR M)‖
          ≤ (p : ℝ) ^ (-(M : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = (p : ℝ) ^ (-(M : ℤ)) := mul_one _
    linarith
  -- Step 3: Build `R_n ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])` via `f ↦ (fun j => constantCoeff (π⁻¹(f) j))`!
  let πEquiv := Equiv.ofBijective π ⟨hπ_inj, hπ_surj⟩
  have hπ_add : ∀ a₁ a₂, π (a₁ + a₂) = π a₁ + π a₂ := fun a₁ a₂ => by
    simp only [π, Pi.add_apply, subst_add hsg, add_mul, Finset.sum_add_distrib]
  have hπ_smul : ∀ (c : ℤ_[p]) a, π (c • a) = c • π a := fun c a => by
    simp only [π, Pi.smul_apply, subst_smul hsg, smul_mul_assoc, ← Finset.smul_sum]
  let πLin : (Fin r → MvPowerSeries (Fin d) ℤ_[p]) ≃ₗ[ℤ_[p]] MvPowerSeries (Fin d) ℤ_[p] :=
    { toFun := π
      invFun := πEquiv.symm
      left_inv := πEquiv.left_inv
      right_inv := πEquiv.right_inv
      map_add' := hπ_add
      map_smul' := hπ_smul }
  let ev0 : MvPowerSeries (Fin d) ℤ_[p] →ₗ[ℤ_[p]] (Fin r → ℤ_[p]) :=
    { toFun := fun f j => constantCoeff (πLin.symm f j)
      map_add' := fun f₁ f₂ => by ext j; simp [map_add]
      map_smul' := fun c f => by ext j; simp [map_smul] }
  have hev0_ker : LinearMap.ker ev0 = (Ideal.span (Set.range g)).restrictScalars ℤ_[p] := by
    ext f
    simp only [LinearMap.mem_ker, ev0, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
    constructor
    · intro h0
      change f ∈ Ideal.span (Set.range g)
      have hf : f = π (πLin.symm f) := (πLin.apply_symm_apply f).symm
      rw [hf]
      apply Ideal.sum_mem
      intro j _
      apply Ideal.mul_mem_right
      have hmemX := mem_span_X_of_constantCoeff_zero (h0 j)
      rw [Ideal.mem_span_range_iff_exists_fun] at hmemX
      obtain ⟨c, hc⟩ := hmemX
      rw [← hc, ← substAlgHom_apply hsg, map_sum]
      apply Ideal.sum_mem; intro i _
      rw [map_mul, substAlgHom_X hsg]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · intro hmem j
      change f ∈ Ideal.span (Set.range g) at hmem
      rw [Ideal.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨u, rfl⟩ := hmem
      have hsub : ∀ i : Fin d,
          π (fun k => X i * πLin.symm (u i) k) = u i • g i := by
        intro i
        change (∑ k : Fin r, subst g (X i * πLin.symm (u i) k) * e k) = u i * g i
        simp_rw [subst_mul hsg, subst_X hsg, mul_assoc, ← Finset.mul_sum]
        have hrec : (∑ k : Fin r, subst g (πLin.symm (u i) k) * e k) = u i :=
          πLin.apply_symm_apply (u i)
        rw [hrec, mul_comm]
      have hsum_eq : π (∑ i : Fin d, fun k => X i * πLin.symm (u i) k) =
          ∑ i : Fin d, u i • g i := by
        rw [show π = πLin from rfl, map_sum]
        exact Finset.sum_congr rfl fun i _ => hsub i
      have hsymm : πLin.symm (∑ i : Fin d, u i * g i) =
          ∑ i : Fin d, fun k => X i * πLin.symm (u i) k := by
        apply πLin.injective
        rw [πLin.apply_symm_apply]
        exact hsum_eq.symm
      rw [hsymm, Finset.sum_apply, map_sum]
      apply Finset.sum_eq_zero; intro i _
      rw [map_mul, constantCoeff_X, zero_mul]
  have hev0_surj : Function.Surjective ev0 := by
    intro v
    refine ⟨π (fun j => C (v j)), ?_⟩
    ext j
    simp only [ev0, LinearMap.coe_mk, AddHom.coe_mk]
    have : πLin.symm (π (fun k => C (v k))) = fun k => C (v k) := πLin.symm_apply_apply _
    rw [this, constantCoeff_C]
  let quotEquiv : (MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span (Set.range g)) ≃ₗ[ℤ_[p]]
      (Fin r → ℤ_[p]) :=
    (Submodule.quotEquivOfEq _ _ hev0_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective ev0 hev0_surj)
  let b : Module.Basis (Fin r) ℤ_[p] (MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span (Set.range g)) :=
    Module.Basis.ofEquivFun quotEquiv
  refine ⟨r, α, b, fun j => ?_⟩
  apply quotEquiv.injective
  have hej : π (fun k => if k = j then 1 else 0) = e j := by
    simp only [π]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, ← substAlgHom_apply hsg, map_one, one_mul]
    · intro k _ hkj; simp [hkj, subst_zero_series hsg]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hsymm_ej : πLin.symm (e j) = fun k => if k = j then 1 else 0 := by
    apply πLin.injective
    rw [πLin.apply_symm_apply]; exact hej.symm
  ext l
  change b.repr (b j) l = constantCoeff (πLin.symm (e j) l)
  rw [b.repr_self, hsymm_ej, Finsupp.single_apply]
  by_cases hlj : l = j
  · subst hlj; simp
  · simp [hlj, Ne.symm hlj]

end FreeModuleStructure

section AnalyticEvalAndDeriv

variable {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}

lemma padicIntToComplex_norm_le_one (x : ℤ_[p]) : ‖padicIntToComplex p x‖ ≤ 1 := by
  change ‖((x : ℚ_[p]) : ℂ_[p])‖ ≤ 1
  rw [PadicComplex.norm_extends']
  exact x.2

lemma padicIntToComplex_norm_p : ‖padicIntToComplex p (p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
  change ‖(((p : ℤ_[p]) : ℚ_[p]) : ℂ_[p])‖ = (p : ℝ)⁻¹
  rw [PadicComplex.norm_extends']
  exact PadicInt.norm_p

lemma padicIntToComplex_natCast (n : ℕ) : padicIntToComplex p (n : ℤ_[p]) = (n : ℂ_[p]) :=
  map_natCast (padicIntToComplex p) n

lemma summable_finsupp_pow : ∀ (d : ℕ) {r : ℝ}, 0 ≤ r → r < 1 →
    Summable (fun α : Fin d →₀ ℕ => r ^ totalDeg α)
  | 0, _, _, _ => Summable.of_finite
  | d + 1, r, hr0, hr1 => by
    classical
    let e : (Fin (d + 1) →₀ ℕ) ≃ ℕ × (Fin d →₀ ℕ) :=
      { toFun := fun α => (α 0, Finsupp.equivFunOnFinite.symm (fun i => α i.succ))
        invFun := fun q => Finsupp.equivFunOnFinite.symm
          (Fin.cons (α := fun _ => ℕ) q.1 (fun i => q.2 i))
        left_inv := fun α => by
          ext i
          refine Fin.cases ?_ ?_ i
          · change Fin.cons (α := fun _ => ℕ) (α 0) (fun j => α j.succ) 0 = α 0
            exact Fin.cons_zero _ _
          · intro j
            change Fin.cons (α := fun _ => ℕ) (α 0) (fun k => α k.succ) j.succ = α j.succ
            exact Fin.cons_succ _ _ j
        right_inv := fun ⟨k, β⟩ => by
          apply Prod.ext
          · change Fin.cons (α := fun _ => ℕ) k (fun i => β i) 0 = k
            exact Fin.cons_zero _ _
          · ext i
            change Fin.cons (α := fun _ => ℕ) k (fun j => β j) i.succ = β i
            exact Fin.cons_succ _ _ i }
    rw [← e.symm.summable_iff]
    have hdeg : ∀ q : ℕ × (Fin d →₀ ℕ), totalDeg (e.symm q) = q.1 + totalDeg q.2 := by
      rintro ⟨k, β⟩
      rw [totalDeg_eq_sum_univ, Fin.sum_univ_succ, totalDeg_eq_sum_univ]
      have h0 : (e.symm (k, β)) 0 = k := Fin.cons_zero (α := fun _ => ℕ) k (fun i => β i)
      have hs : ∀ i : Fin d, (e.symm (k, β)) i.succ = β i :=
        fun i => Fin.cons_succ (α := fun _ => ℕ) k (fun j => β j) i
      rw [h0]
      exact congrArg (k + ·) (Finset.sum_congr rfl fun i _ => hs i)
    have hfun : (fun q : ℕ × (Fin d →₀ ℕ) => r ^ totalDeg (e.symm q)) =
        fun q => r ^ q.1 * r ^ totalDeg q.2 := by
      funext q; rw [hdeg q, pow_add]
    change Summable (fun q : ℕ × (Fin d →₀ ℕ) => r ^ totalDeg (e.symm q))
    rw [hfun]
    have ih := summable_finsupp_pow d hr0 hr1
    rw [summable_prod_of_nonneg (fun q => by positivity)]
    refine ⟨fun k => ih.mul_left (r ^ k), ?_⟩
    simp_rw [tsum_mul_left]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_right _

/-- Maximum coordinate norm on the open unit polydisk (`d ≥ 1`). -/
noncomputable def diskRadius (hd : 1 ≤ d) (a : Fin d → ℂ_[p]) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i => ‖a i‖)

lemma diskRadius_nonneg (hd : 1 ≤ d) (a : Fin d → ℂ_[p]) : 0 ≤ diskRadius hd a :=
  le_trans (norm_nonneg (a ⟨0, hd⟩)) (Finset.le_sup' (fun i => ‖a i‖) (Finset.mem_univ ⟨0, hd⟩))

lemma norm_le_diskRadius (hd : 1 ≤ d) (a : Fin d → ℂ_[p]) (i : Fin d) :
    ‖a i‖ ≤ diskRadius hd a :=
  Finset.le_sup' (fun j => ‖a j‖) (Finset.mem_univ i)

lemma diskRadius_lt_one (hd : 1 ≤ d) {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) :
    diskRadius hd a < 1 :=
  (Finset.sup'_lt_iff (H := ⟨⟨0, hd⟩, Finset.mem_univ _⟩)).mpr fun i _ => ha i

lemma norm_finsuppProd_le_diskRadius (hd : 1 ≤ d) (a : Fin d → ℂ_[p]) (α : Fin d →₀ ℕ) :
    ‖α.prod fun i k => (a i) ^ k‖ ≤ (diskRadius hd a) ^ totalDeg α := by
  rw [Finsupp.prod, norm_prod, totalDeg, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro i _; exact norm_nonneg _
  · intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_diskRadius hd a i) _

lemma summable_evalDisk (hd : 1 ≤ d) (f : MvPowerSeries (Fin d) ℤ_[p])
    {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) :
    Summable (fun α : Fin d →₀ ℕ =>
      padicIntToComplex p (coeff α f) * (α.prod fun i k => (a i) ^ k)) := by
  apply Summable.of_norm_bounded
    (summable_finsupp_pow d (diskRadius_nonneg hd a) (diskRadius_lt_one hd ha))
  intro α
  rw [norm_mul]
  calc ‖padicIntToComplex p (coeff α f)‖ * ‖α.prod fun i k => (a i) ^ k‖
      ≤ 1 * (diskRadius hd a) ^ totalDeg α :=
        mul_le_mul (padicIntToComplex_norm_le_one _)
          (norm_finsuppProd_le_diskRadius hd a α) (norm_nonneg _) zero_le_one
    _ = (diskRadius hd a) ^ totalDeg α := one_mul _

lemma norm_finset_sum_le_of_nonarch {ι : Type*} (s : Finset ι) (g : ι → ℂ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ x ∈ s, ‖g x‖ ≤ B) : ‖∑ x ∈ s, g x‖ ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hB
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact le_trans (PadicComplex.isNonarchimedean p _ _)
      (max_le (hg x (Finset.mem_insert_self x s))
        (ih (fun y hy => hg y (Finset.mem_insert_of_mem hy))))

lemma norm_evalDisk_le_of_order (hd : 1 ≤ d) {N : ℕ} {f : MvPowerSeries (Fin d) ℤ_[p]}
    (hf : f ∈ orderSubmodule ℤ_[p] d N) {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) :
    ‖evalDisk f a‖ ≤ (diskRadius hd a) ^ N := by
  have hsumm := summable_evalDisk hd f ha
  have hr0 := diskRadius_nonneg hd a
  have hr1 := (diskRadius_lt_one hd ha).le
  have hbound : ∀ s : Finset (Fin d →₀ ℕ),
      ‖∑ α ∈ s, padicIntToComplex p (coeff α f) * (α.prod fun i k => (a i) ^ k)‖ ≤
        (diskRadius hd a) ^ N := by
    intro s
    apply norm_finset_sum_le_of_nonarch s _ (pow_nonneg hr0 N)
    intro α _
    by_cases hlt : totalDeg α < N
    · rw [hf α hlt, map_zero, zero_mul, norm_zero]; exact pow_nonneg hr0 N
    · rw [norm_mul]
      calc ‖padicIntToComplex p (coeff α f)‖ * ‖α.prod fun i k => (a i) ^ k‖
          ≤ 1 * (diskRadius hd a) ^ totalDeg α :=
            mul_le_mul (padicIntToComplex_norm_le_one _)
              (norm_finsuppProd_le_diskRadius hd a α) (norm_nonneg _) zero_le_one
        _ = (diskRadius hd a) ^ totalDeg α := one_mul _
        _ ≤ (diskRadius hd a) ^ N := pow_le_pow_of_le_one hr0 hr1 (le_of_not_gt hlt)
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsumm.hasSum)
    (Filter.Eventually.of_forall hbound)

lemma evalDisk_add (hd : 1 ≤ d) (f g : MvPowerSeries (Fin d) ℤ_[p])
    {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) :
    evalDisk (f + g) a = evalDisk f a + evalDisk g a := by
  simp only [evalDisk, map_add, add_mul]
  exact (summable_evalDisk hd f ha).tsum_add (summable_evalDisk hd g ha)

lemma evalDisk_sub (hd : 1 ≤ d) (f g : MvPowerSeries (Fin d) ℤ_[p])
    {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) :
    evalDisk (f - g) a = evalDisk f a - evalDisk g a := by
  simp only [evalDisk, map_sub, sub_mul]
  exact (summable_evalDisk hd f ha).tsum_sub (summable_evalDisk hd g ha)

lemma evalDisk_zero (a : Fin d → ℂ_[p]) : evalDisk (p := p) 0 a = 0 := by
  simp [evalDisk]

lemma evalDisk_C (c : ℤ_[p]) (a : Fin d → ℂ_[p]) :
    evalDisk (C c) a = padicIntToComplex p c := by
  rw [evalDisk, tsum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro α hα; simp [coeff_C, hα]

lemma evalDisk_monomial (β : Fin d →₀ ℕ) (c : ℤ_[p]) (a : Fin d → ℂ_[p]) :
    evalDisk (monomial β c) a = padicIntToComplex p c * (β.prod fun i k => (a i) ^ k) := by
  rw [evalDisk, tsum_eq_single β]
  · simp
  · intro α hα; simp [coeff_monomial, hα]

lemma evalDisk_X (i : Fin d) (a : Fin d → ℂ_[p]) :
    evalDisk (p := p) (X i) a = a i := by
  rw [X, evalDisk_monomial, map_one, one_mul,
    Finsupp.prod_single_index (h := fun j k => (a j) ^ k) (pow_zero (a i)), pow_one]

lemma evalDisk_sum (hd : 1 ≤ d) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin d) ℤ_[p]) {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) :
    evalDisk (∑ x ∈ s, f x) a = ∑ x ∈ s, evalDisk (f x) a := by
  classical
  induction s using Finset.induction with
  | empty => simp [evalDisk_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, evalDisk_add hd _ _ ha, ih, Finset.sum_insert hx]

/-- Polynomial truncation of `f` to total degree `< N`. -/
noncomputable def truncDeg {R : Type*} [CommRing R] (N : ℕ) (f : MvPowerSeries (Fin d) R) :
    MvPowerSeries (Fin d) R :=
  ∑ α ∈ degLtFinset d N, monomial α (coeff α f)

lemma coeff_truncDeg {R : Type*} [CommRing R] (N : ℕ) (f : MvPowerSeries (Fin d) R)
    (α : Fin d →₀ ℕ) :
    coeff α (truncDeg N f) = if totalDeg α < N then coeff α f else 0 := by
  classical
  simp only [truncDeg, map_sum, coeff_monomial]
  by_cases hα : totalDeg α < N
  · rw [if_pos hα, Finset.sum_eq_single α]
    · exact if_pos rfl
    · intro β _ hne; exact if_neg hne.symm
    · intro hm; exact absurd (mem_degLtFinset.mpr hα) hm
  · rw [if_neg hα]
    apply Finset.sum_eq_zero; intro β hβ
    have hβlt := mem_degLtFinset.mp hβ
    exact if_neg (by rintro rfl; exact hα hβlt)

lemma sub_truncDeg_mem_order {R : Type*} [CommRing R] (N : ℕ) (f : MvPowerSeries (Fin d) R) :
    f - truncDeg N f ∈ orderSubmodule R d N := by
  intro α hα
  rw [map_sub, coeff_truncDeg, if_pos hα, sub_self]

lemma evalDisk_mul (hd : 1 ≤ d) (f g : MvPowerSeries (Fin d) ℤ_[p])
    {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) :
    evalDisk (f * g) a = evalDisk f a * evalDisk g a := by
  -- Truncations satisfy multiplicativity, then pass to the limit as `N → ∞`.
  have hpoly_mul : ∀ (N : ℕ),
      evalDisk (truncDeg N f * truncDeg N g) a =
        evalDisk (truncDeg N f) a * evalDisk (truncDeg N g) a := by
    intro N
    simp only [truncDeg, Finset.sum_mul, Finset.mul_sum, evalDisk_sum hd _ _ ha]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    rw [monomial_mul_monomial, evalDisk_monomial, evalDisk_monomial, evalDisk_monomial, map_mul,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    ring
  have hdiff_ord : ∀ (N : ℕ),
      f * g - truncDeg N f * truncDeg N g ∈ orderSubmodule ℤ_[p] d N := by
    intro N
    have h1 : f * g - truncDeg N f * truncDeg N g =
        (f - truncDeg N f) * g + truncDeg N f * (g - truncDeg N g) := by ring
    rw [h1]
    apply Submodule.add_mem
    · rw [mul_comm]; exact mem_orderSubmodule_mul_left g (sub_truncDeg_mem_order N f)
    · exact mem_orderSubmodule_mul_left (truncDeg N f) (sub_truncDeg_mem_order N g)
  have hlim_r : Filter.Tendsto (fun N : ℕ => (diskRadius hd a) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (diskRadius_nonneg hd a) (diskRadius_lt_one hd ha)
  have htend : ∀ (h : MvPowerSeries (Fin d) ℤ_[p]),
      Filter.Tendsto (fun N : ℕ => evalDisk (truncDeg N h) a)
        Filter.atTop (nhds (evalDisk h a)) := by
    intro h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim_r
    rw [norm_sub_rev, ← evalDisk_sub hd _ _ ha]
    exact norm_evalDisk_le_of_order hd (sub_truncDeg_mem_order N h) ha
  have htend_fg : Filter.Tendsto (fun N : ℕ => evalDisk (truncDeg N f * truncDeg N g) a)
      Filter.atTop (nhds (evalDisk (f * g) a)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim_r
    rw [norm_sub_rev, ← evalDisk_sub hd _ _ ha]
    exact norm_evalDisk_le_of_order hd (hdiff_ord N) ha
  have htend_prod : Filter.Tendsto (fun N : ℕ => evalDisk (truncDeg N f * truncDeg N g) a)
      Filter.atTop (nhds (evalDisk f a * evalDisk g a)) := by
    simp_rw [hpoly_mul]
    exact (htend f).mul (htend g)
  exact tendsto_nhds_unique htend_fg htend_prod

lemma evalDisk_eq_zero_of_mem_ideal (hd : 1 ≤ d) {g : Fin d → MvPowerSeries (Fin d) ℤ_[p]}
    {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1) (hg : ∀ i, evalDisk (g i) a = 0)
    {f : MvPowerSeries (Fin d) ℤ_[p]} (hf : f ∈ Ideal.span (Set.range g)) :
    evalDisk f a = 0 := by
  classical
  rw [Ideal.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, rfl⟩ := hf
  rw [evalDisk_sum hd _ _ ha]
  apply Finset.sum_eq_zero; intro i _
  change evalDisk (c i * g i) a = 0
  rw [evalDisk_mul hd _ _ ha, hg i, mul_zero]

/-- Chain rule for `MvPowerSeries.pderiv` on `subst u h` when `∀ s, constantCoeff (u s) = 0`. -/
lemma pderiv_subst_zero_const {R : Type*} [CommRing R] {σ τ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    {u : σ → MvPowerSeries τ R} (hu : ∀ s, constantCoeff (u s) = 0)
    (h : MvPowerSeries σ R) (t : τ) :
    pderiv R t (subst u h) = ∑ s : σ, subst u (pderiv R s h) * pderiv R t (u s) := by
  classical
  have hsu : HasSubst u := hasSubst_zero_const hu
  -- Step 1: Chain rule on monomials `monomial β 1`
  have hmon : ∀ β : σ →₀ ℕ,
      pderiv R t (subst u (monomial β (1 : R))) =
        ∑ s : σ, subst u (pderiv R s (monomial β 1)) * pderiv R t (u s) := by
    intro β
    induction β using Finsupp.induction with
    | zero =>
      simp only [monomial_zero_eq_C, subst_C, pderiv_C, subst_zero_series hsu, zero_mul,
        Finset.sum_const_zero]
    | single_add i m β' hi hm ih =>
      have hsplit : (monomial (Finsupp.single i m + β') (1 : R) : MvPowerSeries σ R) =
          (X i : MvPowerSeries σ R) ^ m * monomial β' 1 := by
        have hXm : ∀ k : ℕ, (X i : MvPowerSeries σ R) ^ k = monomial (Finsupp.single i k) 1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, ihk, X, monomial_mul_monomial, mul_one]
            have hadd : (Finsupp.single i k : σ →₀ ℕ) + Finsupp.single i 1 =
                Finsupp.single i (k + 1) := by
              ext j
              by_cases hji : j = i
              · subst hji; simp
              · simp [Finsupp.single_eq_of_ne hji]
            rw [hadd]
        rw [hXm m, monomial_mul_monomial, mul_one]
      have hpow_rule : pderiv R t (subst u ((X i : MvPowerSeries σ R) ^ m)) =
          ∑ s : σ, subst u (pderiv R s ((X i : MvPowerSeries σ R) ^ m)) * pderiv R t (u s) := by
        rw [subst_pow hsu, subst_X hsu, pderiv_pow]
        rw [Finset.sum_eq_single i]
        · rw [pderiv_pow, pderiv_X_self, mul_one, ← substAlgHom_apply hsu, map_mul,
            show substAlgHom hsu (m : MvPowerSeries σ R) = m from
              map_natCast (substAlgHom hsu).toRingHom m,
            map_pow, substAlgHom_X hsu]
        · intro s _ hsi
          rw [pderiv_pow, pderiv_X_of_ne (Ne.symm hsi), mul_zero, subst_zero_series hsu, zero_mul]
        · intro hm'; exact absurd (Finset.mem_univ i) hm'
      rw [hsplit, subst_mul hsu, Derivation.leibniz, hpow_rule, ih]
      have hRHS : (∑ s : σ,
          subst u (pderiv R s ((X i : MvPowerSeries σ R) ^ m * monomial β' (1 : R))) *
            pderiv R t (u s)) =
          (∑ s : σ, subst u ((X i : MvPowerSeries σ R) ^ m) *
              subst u (pderiv R s (monomial β' (1 : R))) * pderiv R t (u s)) +
            (∑ s : σ, subst u (monomial β' (1 : R)) *
              subst u (pderiv R s ((X i : MvPowerSeries σ R) ^ m)) * pderiv R t (u s)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        rw [subst_add hsu, subst_mul hsu, subst_mul hsu]
        ring
      simp only [smul_eq_mul]
      rw [hRHS, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro s _ <;> ring
  -- Step 2: Match every coefficient `e : τ →₀ ℕ` by truncating `h` to `totalDeg β < totalDeg e + 2`
  ext e
  let M : ℕ := totalDeg e + 2
  let S : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset (fun _ : σ => Finset.range (M + 1))).image
      Finsupp.equivFunOnFinite.symm |>.filter (fun β => totalDeg β < M)
  have hmemS : ∀ β : σ →₀ ℕ, totalDeg β < M → β ∈ S := by
    intro β hβ
    simp only [S, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨Finsupp.equivFunOnFinite β, fun s => ?_, by simp⟩, hβ⟩
    change β s < M + 1
    have := coord_le_totalDeg β s; omega
  let h₀ : MvPowerSeries σ R := ∑ β ∈ S, C (coeff β h) * monomial β 1
  have htail : ∀ β : σ →₀ ℕ, totalDeg β < M → coeff β (h - h₀) = 0 := by
    intro β hβ
    rw [map_sub, map_sum, Finset.sum_eq_single β]
    · simp [coeff_C_mul]
    · intro γ _ hne; rw [coeff_C_mul, coeff_monomial, if_neg hne.symm, mul_zero]
    · intro hm; exact absurd (hmemS β hβ) hm
  -- Helper: any product `β.prod (u · ^ ·)` has `coeff γ = 0` whenever `totalDeg γ < totalDeg β`
  have hprod_vanish : ∀ (β : σ →₀ ℕ) (γ : τ →₀ ℕ),
      totalDeg γ < totalDeg β → coeff γ (β.prod fun s m => (u s) ^ m) = 0 := by
    intro β
    induction β using Finsupp.induction with
    | zero => intro γ hγ; simp [totalDeg_zero] at hγ
    | single_add i m β' hi hm ih =>
      intro γ hγ
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hs' : ((Finsupp.single i m).prod fun x k => (u x) ^ k) = (u i) ^ m :=
        Finsupp.prod_single_index (pow_zero _)
      rw [hs', coeff_mul]
      rw [totalDeg_add, totalDeg_single] at hγ
      have hpow_vanish : ∀ (k : ℕ) (δ : τ →₀ ℕ), totalDeg δ < k → coeff δ ((u i) ^ k) = 0 := by
        intro k
        induction k with
        | zero => intro δ hδ; omega
        | succ k ihk =>
          intro δ hδ
          rw [pow_succ, coeff_mul]
          apply Finset.sum_eq_zero; intro x hx
          have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg δ := by
            rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
          by_cases h1 : totalDeg x.1 < k
          · rw [ihk x.1 h1, zero_mul]
          · have h2 : totalDeg x.2 = 0 := by omega
            rw [totalDeg_eq_zero_iff.mp h2, coeff_zero_eq_constantCoeff, hu i, mul_zero]
      apply Finset.sum_eq_zero; intro x hx
      have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg γ := by
        rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
      by_cases h1 : totalDeg x.1 < m
      · rw [hpow_vanish m x.1 h1, zero_mul]
      · rw [ih x.2 (by omega), mul_zero]
  -- Chain rule holds for `h₀` by linearity + `hmon`
  have hh₀_rule : pderiv R t (subst u h₀) =
      ∑ s : σ, subst u (pderiv R s h₀) * pderiv R t (u s) := by
    simp only [h₀, ← substAlgHom_apply hsu, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro β _
    rw [map_mul, substAlgHom_apply hsu, substAlgHom_apply hsu, subst_C, Derivation.leibniz,
      pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hmon β, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_mul,
      substAlgHom_apply hsu, substAlgHom_apply hsu, subst_C, mul_assoc]
  -- Show `coeff e` of LHS and RHS vanish on `h - h₀`
  have hLHS_tail : coeff e (pderiv R t (subst u (h - h₀))) = 0 := by
    rw [coeff_pderiv, coeff_subst hsu (h - h₀) (e + Finsupp.single t 1)]
    have hzero : (∑ᶠ β : σ →₀ ℕ,
        coeff β (h - h₀) • coeff (e + Finsupp.single t 1) (β.prod fun s m => (u s) ^ m)) = 0 := by
      apply finsum_eq_zero_of_forall_eq_zero; intro β
      by_cases hβ : totalDeg β < M
      · rw [htail β hβ, zero_smul]
      · have hlt : totalDeg (e + Finsupp.single t 1) < totalDeg β := by
          rw [totalDeg_add, totalDeg_single]; omega
        rw [hprod_vanish β _ hlt, smul_zero]
    rw [hzero, zero_mul]
  have hRHS_tail : coeff e (∑ s : σ, subst u (pderiv R s (h - h₀)) * pderiv R t (u s)) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero; intro s _
    rw [coeff_mul]
    apply Finset.sum_eq_zero; intro x hx
    have hsum : totalDeg x.1 + totalDeg x.2 = totalDeg e := by
      rw [← totalDeg_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    have hsub0 : coeff x.1 (subst u (pderiv R s (h - h₀))) = 0 := by
      rw [coeff_subst hsu]
      apply finsum_eq_zero_of_forall_eq_zero; intro β
      by_cases hβ : totalDeg β < totalDeg e + 1
      · rw [coeff_pderiv,
          htail (β + Finsupp.single s 1) (by rw [totalDeg_add, totalDeg_single]; omega),
          zero_mul, zero_smul]
      · rw [hprod_vanish β x.1 (by omega), smul_zero]
    rw [hsub0, zero_mul]
  -- Combine `h = h₀ + (h - h₀)`
  have hEq : h = h₀ + (h - h₀) := (add_sub_cancel h₀ h).symm
  have hLHS_eq : coeff e (pderiv R t (subst u h)) = coeff e (pderiv R t (subst u h₀)) := by
    rw [hEq, subst_add hsu, map_add, map_add, hLHS_tail, add_zero]
  have hRHS_eq : coeff e (∑ s : σ, subst u (pderiv R s h) * pderiv R t (u s)) =
      coeff e (∑ s : σ, subst u (pderiv R s h₀) * pderiv R t (u s)) := by
    have hsum_split : (∑ s : σ, subst u (pderiv R s (h₀ + (h - h₀))) * pderiv R t (u s)) =
        (∑ s : σ, subst u (pderiv R s h₀) * pderiv R t (u s)) +
          (∑ s : σ, subst u (pderiv R s (h - h₀)) * pderiv R t (u s)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro s _
      rw [map_add, subst_add hsu, add_mul]
    rw [hEq, hsum_split, map_add, hRHS_tail, add_zero]
  rw [hLHS_eq, hRHS_eq, hh₀_rule]

/-- Jacobian right-invertibility identity at any `p^n`-torsion point `a`. -/
lemma jacobian_iterMulP_mul_right (F : FormalGroupLaw ℤ_[p] d) (hd : 1 ≤ d) (n : ℕ)
    {a : Fin d → ℂ_[p]} (ha : ∀ i, ‖a i‖ < 1)
    (hzero : ∀ i : Fin d, evalDisk (iterMulP F n i) a = 0) :
    ∃ B : Matrix (Fin d) (Fin d) ℂ_[p],
      (Matrix.of fun i j => evalDisk (pderiv ℤ_[p] j (iterMulP F n i)) a) * B =
        ((p : ℂ_[p]) ^ n) • (1 : Matrix (Fin d) (Fin d) ℂ_[p]) := by
  let g := iterMulP F n
  let xL : Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p] := fun j => X (Sum.inl j)
  let xR : Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p] := fun j => X (Sum.inr j)
  let derivY : Fin d → Fin d → MvPowerSeries (Fin d) ℤ_[p] :=
    fun j k => subst (Sum.elim X (fun _ => 0)) (pderiv ℤ_[p] (Sum.inr k) (F.series j))
  refine ⟨Matrix.of fun j k => evalDisk (derivY j k) a, ?_⟩
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  -- Differentiate `iterMulP_hom` w.r.t. `Sum.inr k` and set `Y = 0` via `subst (Sum.elim X 0)`
  have hhom := iterMulP_hom F n (a := xL) (b := xR)
    (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _) i
  have hFx : evalF F.series xL xR = F.series := by
    funext j; rw [evalF]
    have : Sum.elim xL xR = (X : Fin d ⊕ Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p]) := by
      funext s; cases s <;> rfl
    rw [this, subst_self]; rfl
  rw [hFx] at hhom
  have hsxL : HasSubst xL := hasSubst_zero_const (fun _ => constantCoeff_X _)
  have hsxR : HasSubst xR := hasSubst_zero_const (fun _ => constantCoeff_X _)
  have hgnL : ∀ j, constantCoeff (subst xL (g j)) = 0 := fun j =>
    constantCoeff_subst_eq_zero hsxL (fun _ => constantCoeff_X _)
      (iterMulP_constantCoeff_zero F n j)
  have hgnR : ∀ j, constantCoeff (subst xR (g j)) = 0 := fun j =>
    constantCoeff_subst_eq_zero hsxR (fun _ => constantCoeff_X _)
      (iterMulP_constantCoeff_zero F n j)
  have hpd := congrArg (pderiv ℤ_[p] (Sum.inr k)) hhom
  rw [pderiv_subst_zero_const (fgl_constantCoeff_zero F), evalF,
    pderiv_subst_zero_const (by rintro (j | j); exacts [hgnL j, hgnR j])] at hpd
  have hsX0 : HasSubst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) ℤ_[p]) (fun _ => 0)) :=
    hasSubst_sumElim (σ₁ := Fin d) (σ₂ := Fin d) (fun _ => constantCoeff_X _)
      (fun _ => map_zero _)
  have hsub :=
    congrArg (subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) ℤ_[p]) (fun _ => 0))) hpd
  rw [← substAlgHom_apply hsX0, map_sum, ← substAlgHom_apply hsX0, map_sum] at hsub
  -- Simplify LHS of `hsub` to `∑ j, pderiv j (g i) * derivY j k`
  have hLHS : (∑ j : Fin d, substAlgHom hsX0 (subst F.series (pderiv ℤ_[p] j (g i)) *
      pderiv ℤ_[p] (Sum.inr k) (F.series j))) =
      ∑ j : Fin d, pderiv ℤ_[p] j (g i) * derivY j k := by
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul, substAlgHom_apply hsX0, substAlgHom_apply hsX0,
      subst_comp_subst_apply (hasSubst_zero_const (fgl_constantCoeff_zero F)) hsX0]
    have hrid : (fun l : Fin d => subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) ℤ_[p])
        (fun _ => 0)) (F.series l)) = X := funext F.right_id
    rw [hrid, subst_self, id_eq]
  -- Simplify RHS of `hsub`
  have hRHS : (∑ s : Fin d ⊕ Fin d,
      substAlgHom hsX0 (subst (Sum.elim (fun j => subst xL (g j)) (fun j => subst xR (g j)))
        (pderiv ℤ_[p] s (F.series i)) *
        pderiv ℤ_[p] (Sum.inr k)
          (Sum.elim (fun j => subst xL (g j)) (fun j => subst xR (g j)) s))) =
      subst (Sum.elim g (fun _ => 0)) (pderiv ℤ_[p] (Sum.inr k) (F.series i)) *
        C ((p : ℤ_[p]) ^ n) := by
    rw [Fintype.sum_sum_type]
    have hL0 : ∀ j : Fin d, pderiv ℤ_[p] (Sum.inr k) (subst xL (g j)) = 0 := by
      intro j
      rw [pderiv_subst_zero_const (fun _ => constantCoeff_X _)]
      apply Finset.sum_eq_zero; intro l _
      rw [pderiv_X_of_ne Sum.inl_ne_inr, mul_zero]
    have hR : ∀ j : Fin d,
        subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) ℤ_[p]) (fun _ => 0))
          (pderiv ℤ_[p] (Sum.inr k) (subst xR (g j))) =
        C (if j = k then (p : ℤ_[p]) ^ n else 0) := by
      intro j
      rw [pderiv_subst_zero_const (fun _ => constantCoeff_X _)]
      rw [Finset.sum_eq_single k]
      · rw [pderiv_X_self, mul_one, subst_comp_subst_apply hsxR hsX0]
        have hcomp : (fun l : Fin d => subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) ℤ_[p])
            (fun _ => 0)) (xR l)) = 0 := by
          funext l; exact subst_X hsX0 (Sum.inr l)
        rw [hcomp, subst_zero_eq_C_constantCoeff, show algebraMap ℤ_[p] ℤ_[p] = RingHom.id ℤ_[p]
          from rfl, MvPowerSeries.map_id, RingHom.id_apply]
        congr 1
        rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add, Finsupp.coe_zero,
          Pi.zero_apply, Nat.cast_zero, zero_add, mul_one, iterMulP_coeff_single]
      · intro l _ hlk; rw [pderiv_X_of_ne (by intro h; exact hlk (Sum.inr.inj h)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    have hsumL : (∑ j : Fin d, substAlgHom hsX0
        (subst (Sum.elim (fun l => subst xL (g l)) (fun l => subst xR (g l)))
          (pderiv ℤ_[p] (Sum.inl j) (F.series i)) *
          pderiv ℤ_[p] (Sum.inr k) (subst xL (g j)))) = 0 := by
      apply Finset.sum_eq_zero; intro j _; rw [hL0 j, mul_zero, map_zero]
    simp only [Sum.elim_inl, Sum.elim_inr, hsumL, zero_add]
    rw [Finset.sum_eq_single k]
    · rw [map_mul, substAlgHom_apply hsX0, substAlgHom_apply hsX0, hR k, if_pos rfl,
        subst_comp_subst_apply (hasSubst_sumElim hgnL hgnR) hsX0]
      congr 2
      funext s; cases s with
      | inl j =>
        simp only [Sum.elim_inl]
        rw [subst_comp_subst_apply hsxL hsX0]
        have : (fun l : Fin d => subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) ℤ_[p])
            (fun _ => 0)) (xL l)) = X := funext fun l => subst_X hsX0 (Sum.inl l)
        rw [this, subst_self]; rfl
      | inr j =>
        simp only [Sum.elim_inr]
        rw [subst_comp_subst_apply hsxR hsX0]
        have : (fun l : Fin d => subst (Sum.elim (X : Fin d → MvPowerSeries (Fin d) ℤ_[p])
            (fun _ => 0)) (xR l)) = 0 := funext fun l => subst_X hsX0 (Sum.inr l)
        rw [this, subst_zero_of_constantCoeff_zero (iterMulP_constantCoeff_zero F n j)]
    · intro j _ hjk
      rw [map_mul, substAlgHom_apply hsX0, substAlgHom_apply hsX0, hR j, if_neg hjk, map_zero,
        mul_zero]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  rw [hLHS, hRHS] at hsub
  -- Now apply `evalDisk · a` to `hsub`!
  have hev := congrArg (fun f => evalDisk f a) hsub
  rw [evalDisk_sum hd _ _ ha, evalDisk_mul hd _ _ ha, evalDisk_C] at hev
  simp_rw [evalDisk_mul hd _ _ ha] at hev
  rw [hev]
  -- Evaluate `subst (Sum.elim g 0) (pderiv (Sum.inr k) (F.series i))` at `a` using `hzero`!
  have hconst : constantCoeff (pderiv ℤ_[p] (Sum.inr k) (F.series i)) =
      if i = k then 1 else 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply,
      Nat.cast_zero, zero_add, mul_one, fgl_coeff_inr]
  have hmem_ideal : subst (Sum.elim g (fun _ => 0)) (pderiv ℤ_[p] (Sum.inr k) (F.series i)) -
      C (if i = k then (1 : ℤ_[p]) else 0) ∈ Ideal.span (Set.range g) := by
    let q := pderiv ℤ_[p] (Sum.inr k) (F.series i) - C (if i = k then (1 : ℤ_[p]) else 0)
    have hq0 : constantCoeff q = 0 := by simp [q, hconst]
    have hsg0 : HasSubst (Sum.elim g (fun _ => (0 : MvPowerSeries (Fin d) ℤ_[p]))) :=
      hasSubst_sumElim (σ₁ := Fin d) (σ₂ := Fin d) (iterMulP_constantCoeff_zero F n)
        (fun _ => map_zero _)
    have hsub_eq : subst (Sum.elim g (fun _ => 0)) (pderiv ℤ_[p] (Sum.inr k) (F.series i)) -
        C (if i = k then (1 : ℤ_[p]) else 0) = subst (Sum.elim g (fun _ => 0)) q := by
      rw [show q = pderiv ℤ_[p] (Sum.inr k) (F.series i) - C (if i = k then (1 : ℤ_[p]) else 0)
        from rfl, subst_sub hsg0, subst_C]
    rw [hsub_eq]
    have hmem_q : ∀ s : Fin d ⊕ Fin d,
        subst (Sum.elim g (fun _ => 0)) (X s : MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p]) ∈
          Ideal.span (Set.range g) := by
      rintro (j | j)
      · rw [subst_X hsg0, Sum.elim_inl]; exact Ideal.subset_span ⟨j, rfl⟩
      · rw [subst_X hsg0, Sum.elim_inr]; exact Ideal.zero_mem _
    have hq_span : q ∈
        Ideal.span (Set.range (X : Fin d ⊕ Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p])) := by
      classical
      rw [Ideal.mem_span_range_iff_exists_fun]
      have hex : ∀ α : Fin d ⊕ Fin d →₀ ℕ, α ≠ 0 → ∃ s, 1 ≤ α s := fun α hα => by
        obtain ⟨s, hs⟩ : ∃ s, α s ≠ 0 := by
          by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
        exact ⟨s, Nat.one_le_iff_ne_zero.mpr hs⟩
      let pick : (Fin d ⊕ Fin d →₀ ℕ) → Option (Fin d ⊕ Fin d) := fun α =>
        if h : α ≠ 0 then some (Classical.choose (hex α h)) else none
      let c : Fin d ⊕ Fin d → MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p] := fun s β =>
        if pick (β + Finsupp.single s 1) = some s then coeff (β + Finsupp.single s 1) q else 0
      refine ⟨c, ?_⟩
      ext α; rw [map_sum]
      have ht : ∀ s, coeff α (c s • (X s : MvPowerSeries (Fin d ⊕ Fin d) ℤ_[p])) =
          if pick α = some s then coeff α q else 0 := by
        intro s; change coeff α (c s * X s) = _; rw [X, coeff_mul_monomial]
        by_cases hle : Finsupp.single s 1 ≤ α
        · rw [if_pos hle]
          change (if pick (α - Finsupp.single s 1 + Finsupp.single s 1) = some s
            then coeff (α - Finsupp.single s 1 + Finsupp.single s 1) q else 0) * 1 = _
          rw [tsub_add_cancel_of_le hle, mul_one]
        · rw [if_neg hle]; symm; rw [if_neg]; intro hp; simp only [pick] at hp
          split_ifs at hp with hα
          · injection hp with hs
            have h1 : 1 ≤ α s := hs ▸ Classical.choose_spec (hex α hα)
            apply hle; intro t
            by_cases hts : t = s
            · subst hts; simpa using h1
            · rw [Finsupp.single_eq_of_ne hts]; exact Nat.zero_le _
      trans (∑ s : Fin d ⊕ Fin d, if pick α = some s then coeff α q else 0)
      · exact Finset.sum_congr rfl fun s _ => ht s
      by_cases hα : α ≠ 0
      · have hp : pick α = some (Classical.choose (hex α hα)) := dif_pos hα
        rw [Finset.sum_eq_single (Classical.choose (hex α hα))]
        · rw [if_pos hp]
        · intro s _ hne; rw [if_neg]; rw [hp]; intro heq; injection heq with h'; exact hne h'.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · push Not at hα; subst hα
        have hp : pick 0 = none := dif_neg (not_not.mpr rfl)
        simp only [hp, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero,
          coeff_zero_eq_constantCoeff, hq0]
    rw [Ideal.mem_span_range_iff_exists_fun] at hq_span
    obtain ⟨c, hc⟩ := hq_span
    rw [← hc, ← substAlgHom_apply hsg0, map_sum]
    apply Ideal.sum_mem; intro s _
    change substAlgHom hsg0 (c s * X s) ∈ Ideal.span (Set.range g)
    rw [map_mul, substAlgHom_apply hsg0 (X s)]
    exact Ideal.mul_mem_left _ _ (hmem_q s)
  have hev0 := evalDisk_eq_zero_of_mem_ideal hd ha hzero hmem_ideal
  rw [evalDisk_sub hd _ _ ha, evalDisk_C] at hev0
  rw [sub_eq_zero.mp hev0, map_pow, padicIntToComplex_natCast]
  split_ifs <;> simp

end AnalyticEvalAndDeriv

section ReducedAlgebraAndMain

open scoped TensorProduct

variable {p : ℕ} [Fact (Nat.Prime p)] {d : ℕ}

/-- Diamond-free local `Algebra ℤ_[p] ℂ_[p]` instance reusing Mathlib's `SMul ℤ_[p] ℂ_[p]`. -/
noncomputable local instance padicIntComplexAlgebra : Algebra ℤ_[p] ℂ_[p] where
  algebraMap := padicIntToComplex p
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    have hsmul_eq : ∀ (c : ℤ_[p]) (a : PadicAlgCl p), c • a = (c : ℚ_[p]) • a := fun c a => by
      rw [← smul_one_smul ℚ_[p] c a]
      congr 1
      exact mul_one (c : ℚ_[p])
    let _ : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) :=
      ⟨fun c => by
        simpa only [hsmul_eq c] using
          uniformContinuous_const_smul (M := ℚ_[p]) (X := PadicAlgCl p) (c : ℚ_[p])⟩
    change r • x = ((r : ℚ_[p]) : ℂ_[p]) * x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq (continuous_const_smul r) (continuous_const.mul continuous_id)
    · intro a
      rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_mul]
      congr 1
      rw [hsmul_eq r a, Algebra.smul_def]

lemma tmul_smul_padicInt {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] (c : ℤ_[p]) (w : M) :
    (1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] (c • w) = padicIntToComplex p c • ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] w) := by
  rw [← TensorProduct.smul_tmul,
    show c • (1 : ℂ_[p]) = padicIntToComplex p c • (1 : ℂ_[p]) by
      rw [Algebra.smul_def, smul_eq_mul]; rfl,
    TensorProduct.smul_tmul']

/-- Every root in `ℂ_[p]` of a monic polynomial over `ℤ_[p]` has norm `≤ 1`. -/
lemma norm_le_one_of_aeval_monic {q : Polynomial ℤ_[p]} (hq : q.Monic) {z : ℂ_[p]}
    (hz : Polynomial.aeval z (q.map (padicIntToComplex p)) = 0) : ‖z‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hz_pos : 0 < ‖z‖ := lt_trans zero_lt_one hgt
  let m := q.natDegree
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm : m = 0 := by omega
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq hm
    rw [hq1, Polynomial.map_one, map_one] at hz
    exact one_ne_zero hz
  have hsum : z ^ m + ∑ k ∈ Finset.range m,
      padicIntToComplex p (q.coeff k) * z ^ k = 0 := by
    have hdeg : (q.map (padicIntToComplex p)).natDegree = m :=
      hq.natDegree_map (padicIntToComplex p)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hdeg, Finset.sum_range_succ,
      show algebraMap ℂ_[p] ℂ_[p] = RingHom.id ℂ_[p] from rfl] at hz
    simp only [RingHom.id_apply, Polynomial.coeff_map] at hz
    rw [show q.coeff m = 1 from hq.coeff_natDegree, map_one, one_mul, add_comm] at hz
    exact hz
  have hzm : z ^ m = -(∑ k ∈ Finset.range m, padicIntToComplex p (q.coeff k) * z ^ k) :=
    eq_neg_of_add_eq_zero_left hsum
  have hle : ‖z ^ m‖ ≤ ‖z‖ ^ (m - 1) := by
    rw [hzm, norm_neg]
    apply norm_finset_sum_le_of_nonarch (Finset.range m) _ (pow_nonneg hz_pos.le _)
    intro k hk
    have hk_le : k ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
    rw [norm_mul, norm_pow]
    calc ‖padicIntToComplex p (q.coeff k)‖ * ‖z‖ ^ k
        ≤ 1 * ‖z‖ ^ k := mul_le_mul_of_nonneg_right (padicIntToComplex_norm_le_one _)
          (pow_nonneg hz_pos.le _)
      _ = ‖z‖ ^ k := one_mul _
      _ ≤ ‖z‖ ^ (m - 1) := pow_le_pow_right₀ hgt.le hk_le
  rw [norm_pow] at hle
  have hlt : ‖z‖ ^ (m - 1) < ‖z‖ ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hz_pos _) hgt
  linarith

/-- Step A: Common exponent `N ≥ 1` with `(mk (X i))^N ∈ p • R`, and consequence for high-order
series. -/
lemma exists_pow_X_dvd_p_in_quot (F : FormalGroupLaw ℤ_[p] d) (hF : HasFiniteHeight F)
    (hd : 1 ≤ d) (n : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ i : Fin d, ∃ w : MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span (Set.range (iterMulP F n)),
        (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span (Set.range (iterMulP F n))) (X i)) ^ N =
          (p : ℤ_[p]) • w) ∧
      (∀ (k : ℕ) (f : MvPowerSeries (Fin d) ℤ_[p]), 1 ≤ k →
        f ∈ orderSubmodule ℤ_[p] d (d * (N * k)) →
        ∃ w : MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span (Set.range (iterMulP F n)),
          Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span (Set.range (iterMulP F n))) f =
            (p : ℤ_[p]) ^ k • w) := by
  classical
  let g := iterMulP F n
  let In := Ideal.span (Set.range g)
  have hfin_H : Finite (MvPowerSeries (Fin d) (ZMod p) ⧸
      Ideal.span (Set.range (iterMulPBar F n))) := finite_quot_iterMulPBar F hF hd n
  have hnil_H : ∀ i : Fin d, ∃ m : ℕ,
      (Ideal.Quotient.mk (Ideal.span (Set.range (iterMulPBar F n))) (X i)) ^ m = 0 :=
    fun i => isNilpotent_mk_X_of_finite i
  let N : ℕ := 1 + Finset.univ.sup (fun i : Fin d => Classical.choose (hnil_H i))
  have hN1 : 1 ≤ N := Nat.le_add_right 1 _
  have hXN_dvd : ∀ i : Fin d, ∃ w : MvPowerSeries (Fin d) ℤ_[p] ⧸ In,
      (Ideal.Quotient.mkₐ ℤ_[p] In (X i)) ^ N = (p : ℤ_[p]) • w := by
    intro i
    have hle : Classical.choose (hnil_H i) ≤ N :=
      le_trans (Finset.le_sup (f := fun j : Fin d => Classical.choose (hnil_H j))
        (Finset.mem_univ i)) (Nat.le_add_left _ 1)
    have hmem_bar : (X i : MvPowerSeries (Fin d) (ZMod p)) ^ N ∈
        Ideal.span (Set.range (iterMulPBar F n)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ← Nat.add_sub_of_le hle, pow_add,
        Classical.choose_spec (hnil_H i), zero_mul]
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem_bar
    obtain ⟨cBar, hcBar⟩ := hmem_bar
    let c : Fin d → MvPowerSeries (Fin d) ℤ_[p] := fun j β => ((coeff β (cBar j)).val : ℤ_[p])
    have hc_map : ∀ j, MvPowerSeries.map PadicInt.toZMod (c j) = cBar j := fun j => by
      ext β; rw [coeff_map]; change PadicInt.toZMod ((coeff β (cBar j)).val : ℤ_[p]) = _
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hdvd : ∀ β, (p : ℤ_[p]) ∣ coeff β ((X i) ^ N - ∑ j : Fin d, c j * g j) := by
      intro β
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
        RingHom.mem_ker, ← coeff_map, map_sub, map_pow, map_X, map_sum]
      simp_rw [map_mul, hc_map]
      change coeff β ((X i : MvPowerSeries (Fin d) (ZMod p)) ^ N -
        ∑ j : Fin d, cBar j * iterMulPBar F n j) = 0
      have : (∑ j : Fin d, cBar j * iterMulPBar F n j) = (X i) ^ N := by
        simpa [smul_eq_mul] using hcBar
      rw [this, sub_self, map_zero]
    let u : MvPowerSeries (Fin d) ℤ_[p] := fun β => Classical.choose (hdvd β)
    have hu_eq : (X i : MvPowerSeries (Fin d) ℤ_[p]) ^ N =
        (∑ j : Fin d, c j * g j) + (p : ℤ_[p]) • u := by
      ext β
      rw [map_add, map_smul, smul_eq_mul]
      have hsp : coeff β ((X i) ^ N - ∑ j : Fin d, c j * g j) = (p : ℤ_[p]) * u β :=
        Classical.choose_spec (hdvd β)
      rw [map_sub] at hsp
      exact eq_add_of_sub_eq' hsp
    refine ⟨Ideal.Quotient.mkₐ ℤ_[p] In u, ?_⟩
    rw [← map_pow, hu_eq, map_add]
    have hsum0 : Ideal.Quotient.mkₐ ℤ_[p] In (∑ j : Fin d, c j * g j) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      apply Ideal.sum_mem; intro j _
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [hsum0, zero_add, map_smul]
  refine ⟨N, hN1, hXN_dvd, fun k f hk hf => ?_⟩
  have hsp := mem_span_pow_X_of_order hd
    (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1) hk) hf
  rw [Ideal.mem_span_range_iff_exists_fun] at hsp
  obtain ⟨c, hc⟩ := hsp
  choose w hw using hXN_dvd
  refine ⟨∑ i : Fin d, Ideal.Quotient.mkₐ ℤ_[p] In (c i) * (w i) ^ k, ?_⟩
  rw [← hc, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  change Ideal.Quotient.mkₐ ℤ_[p] In (c i * (X i) ^ (N * k)) =
    (p : ℤ_[p]) ^ k • (Ideal.Quotient.mkₐ ℤ_[p] In (c i) * (w i) ^ k)
  rw [map_mul, map_pow, pow_mul, hw i, smul_pow, mul_smul_comm]

/-- Step B (generic `R`): Every `χ : (ℂ_[p] ⊗[ℤ_[p]] R) →ₐ[ℂ_[p]] ℂ_[p]` has `‖χ (1 ⊗ₜ u)‖ ≤ 1`. -/
lemma char_norm_le_one {R : Type} [CommRing R] [Algebra ℤ_[p] R] {r : ℕ}
    (bR : Module.Basis (Fin r) ℤ_[p] R)
    (χ : (ℂ_[p] ⊗[ℤ_[p]] R) →ₐ[ℂ_[p]] ℂ_[p]) (u : R) :
    ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] u)‖ ≤ 1 := by
  let mulU : R →ₗ[ℤ_[p]] R := LinearMap.mulLeft ℤ_[p] u
  let M : Matrix (Fin r) (Fin r) ℤ_[p] := LinearMap.toMatrix bR bR mulU
  have hmonic : M.charpoly.Monic := Matrix.charpoly_monic M
  have hch : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
  have hch_lin : Polynomial.aeval mulU M.charpoly = 0 := by
    apply (LinearMap.toMatrixAlgEquiv bR).injective
    rw [map_zero, ← Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv bR) mulU]
    exact hch
  have hpow : ∀ k : ℕ, (mulU ^ k) (1 : R) = u ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ', Module.End.mul_apply, ihk, pow_succ']; rfl
  have hch_u : Polynomial.aeval u M.charpoly = 0 := by
    have h1 : (Polynomial.aeval mulU M.charpoly) (1 : R) = 0 := by rw [hch_lin]; rfl
    have hrel : ∀ q : Polynomial ℤ_[p],
        (Polynomial.aeval mulU q) (1 : R) = Polynomial.aeval u q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial m c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
          Module.algebraMap_end_apply, hpow m, ← Algebra.smul_def]
    rw [← hrel, h1]
  let φ : R →+* ℂ_[p] :=
    χ.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := ℂ_[p]) (B := R)).toRingHom
  have hφ_eval : Polynomial.aeval (χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] u))
      (M.charpoly.map (padicIntToComplex p)) = 0 := by
    have h0 := congrArg φ hch_u
    rw [map_zero] at h0
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert h0 using 1
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    ext x
    simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [Algebra.algebraMap_eq_smul_one (R := ℤ_[p]) (A := R) x, tmul_smul_padicInt, map_smul,
      show χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] (1 : R)) = 1 from map_one χ]
    change padicIntToComplex p x = padicIntToComplex p x * 1
    rw [mul_one]
  exact norm_le_one_of_aeval_monic hmonic hφ_eval

/-- Step C (generic `R`): Every `χ : (ℂ_[p] ⊗[ℤ_[p]] R) →ₐ[ℂ_[p]] ℂ_[p]` evaluates `mkR f` via
`evalDisk f a` at a torsion point `a ∈ torsionPoints F`. -/
lemma char_eval_eq_evalDisk (F : FormalGroupLaw ℤ_[p] d) (hd : 1 ≤ d) (n : ℕ)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] {r : ℕ}
    (bR : Module.Basis (Fin r) ℤ_[p] R)
    (mkR : MvPowerSeries (Fin d) ℤ_[p] →ₐ[ℤ_[p]] R)
    (hmkR_g : ∀ i : Fin d, mkR (iterMulP F n i) = 0)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hXN_dvd : ∀ i : Fin d, ∃ w : R, (mkR (X i)) ^ N = (p : ℤ_[p]) • w)
    (hord_dvd : ∀ (k : ℕ) (f : MvPowerSeries (Fin d) ℤ_[p]), 1 ≤ k →
      f ∈ orderSubmodule ℤ_[p] d (d * (N * k)) → ∃ w : R, mkR f = (p : ℤ_[p]) ^ k • w)
    (χ : (ℂ_[p] ⊗[ℤ_[p]] R) →ₐ[ℂ_[p]] ℂ_[p]) :
    let a : Fin d → ℂ_[p] := fun i => χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X i))
    (∀ i : Fin d, ‖a i‖ < 1) ∧
    (∀ f : MvPowerSeries (Fin d) ℤ_[p], χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) = evalDisk f a) ∧
    a ∈ torsionPoints F := by
  intro a
  have hχ_le := char_norm_le_one bR χ
  have ha_lt : ∀ i : Fin d, ‖a i‖ < 1 := by
    intro i
    obtain ⟨w, hw⟩ := hXN_dvd i
    have hpow : ‖a i‖ ^ N ≤ (p : ℝ)⁻¹ := by
      rw [← norm_pow]
      have h1 : (a i) ^ N = padicIntToComplex p (p : ℤ_[p]) * χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] w) := by
        change (χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X i))) ^ N = _
        rw [← map_pow, Algebra.TensorProduct.tmul_pow, one_pow, hw, tmul_smul_padicInt, map_smul,
          smul_eq_mul]
      rw [h1, norm_mul, padicIntToComplex_norm_p]
      calc (p : ℝ)⁻¹ * ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] w)‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left (hχ_le w) (by positivity)
        _ = (p : ℝ)⁻¹ := mul_one _
    have hp_inv : (p : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt)
    by_contra hge
    push Not at hge
    have : (1 : ℝ) ≤ ‖a i‖ ^ N := one_le_pow₀ hge
    linarith
  have hprod_tmul : ∀ β : Fin d →₀ ℕ,
      (1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (β.prod fun i k => (X i : MvPowerSeries (Fin d) ℤ_[p]) ^ k) =
        β.prod fun i k => ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X i)) ^ k := by
    intro β
    rw [map_finsuppProd]
    induction β using Finsupp.induction with
    | zero => simp; rfl
    | single_add i k β' hi hk ih =>
      rw [Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => by simp [pow_add]),
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      have hs1 : ((Finsupp.single i k).prod fun x m =>
          mkR ((X x : MvPowerSeries (Fin d) ℤ_[p]) ^ m)) = (mkR (X i)) ^ k := by
        rw [Finsupp.prod_single_index (by simp), map_pow]
      have hs2 : ((Finsupp.single i k).prod fun x m =>
          ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X x)) ^ m) = ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X i)) ^ k :=
        Finsupp.prod_single_index (pow_zero _)
      rw [hs1, hs2, ← ih, Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have heval_eq : ∀ f : MvPowerSeries (Fin d) ℤ_[p],
      χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) = evalDisk f a := by
    intro f
    have htrunc_eq : ∀ M : ℕ,
        χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f)) = evalDisk (truncDeg M f) a := by
      intro M
      simp only [truncDeg, map_sum, TensorProduct.tmul_sum, evalDisk_sum hd _ _ ha_lt]
      apply Finset.sum_congr rfl; intro β _
      rw [evalDisk_monomial, show monomial β (coeff β f) =
        coeff β f • monomial β 1 by ext γ; simp [coeff_monomial],
        monomial_eq_finsuppProd_X, map_smul, tmul_smul_padicInt, map_smul, smul_eq_mul,
        hprod_tmul β, map_finsuppProd]
      congr 1
      apply Finsupp.prod_congr; intro i _; rw [map_pow]
    by_contra hne
    have hpos : 0 < ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - evalDisk f a‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have htend_p : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt))
    have htend_r : Filter.Tendsto (fun k : ℕ => (diskRadius hd a) ^ (d * (N * k)))
        Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (diskRadius_nonneg hd a)
        (diskRadius_lt_one hd ha_lt)
      have hdN_pos : 0 < d * N := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
      exact h1.comp (Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun k hk => by
          rw [← mul_assoc]
          exact le_trans hk (Nat.le_mul_of_pos_left k hdN_pos)⟩)
    have htend_sum := htend_p.add htend_r
    rw [add_zero] at htend_sum
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend_sum _ hpos
    let k := max k₀ 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hk_small : ((p : ℝ)⁻¹) ^ k + (diskRadius hd a) ^ (d * (N * k)) <
        ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - evalDisk f a‖ := by
      have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ k + (diskRadius hd a) ^ (d * (N * k)) :=
        add_nonneg (pow_nonneg (by positivity) k) (pow_nonneg (diskRadius_nonneg hd a) _)
      have := hk₀ k (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
      exact this
    let M := d * (N * k)
    obtain ⟨w, hw⟩ := hord_dvd k (f - truncDeg M f) hk1 (sub_truncDeg_mem_order M f)
    have hb1 : ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f))‖ ≤
        ((p : ℝ)⁻¹) ^ k := by
      rw [← map_sub, ← TensorProduct.tmul_sub, ← map_sub, hw, tmul_smul_padicInt, map_smul,
        norm_smul, map_pow, norm_pow, padicIntToComplex_norm_p]
      calc ((p : ℝ)⁻¹) ^ k * ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] w)‖ ≤ ((p : ℝ)⁻¹) ^ k * 1 :=
            mul_le_mul_of_nonneg_left (hχ_le w) (by positivity)
        _ = ((p : ℝ)⁻¹) ^ k := mul_one _
    have hb2 : ‖evalDisk (truncDeg M f) a - evalDisk f a‖ ≤ (diskRadius hd a) ^ M := by
      rw [norm_sub_rev, ← evalDisk_sub hd _ _ ha_lt]
      exact norm_evalDisk_le_of_order hd (sub_truncDeg_mem_order M f) ha_lt
    have htri : ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - evalDisk f a‖ ≤
        ((p : ℝ)⁻¹) ^ k + (diskRadius hd a) ^ M := by
      calc ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - evalDisk f a‖
          = ‖(χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f))) +
              (evalDisk (truncDeg M f) a - evalDisk f a)‖ := by rw [htrunc_eq M]; ring_nf
        _ ≤ ‖χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f))‖ +
            ‖evalDisk (truncDeg M f) a - evalDisk f a‖ := norm_add_le _ _
        _ ≤ ((p : ℝ)⁻¹) ^ k + (diskRadius hd a) ^ M := add_le_add hb1 hb2
    linarith
  refine ⟨ha_lt, heval_eq, ha_lt, n, fun i => ?_⟩
  rw [← heval_eq (iterMulP F n i), hmkR_g i, TensorProduct.tmul_zero, map_zero]

/-- Step D (generic `R`): Every `ℂ_[p]`-linear derivation `D` at `χ` on
`ℂ_[p] ⊗[ℤ_[p]] R` is `0`. -/
lemma char_deriv_eq_zero (F : FormalGroupLaw ℤ_[p] d) (hd : 1 ≤ d) (n : ℕ)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] {r : ℕ} {α : Fin r → (Fin d →₀ ℕ)}
    (bR : Module.Basis (Fin r) ℤ_[p] R)
    (mkR : MvPowerSeries (Fin d) ℤ_[p] →ₐ[ℤ_[p]] R)
    (hbR : ∀ j : Fin r, bR j = mkR (monomial (α j) 1))
    (hmkR_g : ∀ i : Fin d, mkR (iterMulP F n i) = 0)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hXN_dvd : ∀ i : Fin d, ∃ w : R, (mkR (X i)) ^ N = (p : ℤ_[p]) • w)
    (hord_dvd : ∀ (k : ℕ) (f : MvPowerSeries (Fin d) ℤ_[p]), 1 ≤ k →
      f ∈ orderSubmodule ℤ_[p] d (d * (N * k)) → ∃ w : R, mkR f = (p : ℤ_[p]) ^ k • w)
    (χ : (ℂ_[p] ⊗[ℤ_[p]] R) →ₐ[ℂ_[p]] ℂ_[p]) (D : (ℂ_[p] ⊗[ℤ_[p]] R) →ₗ[ℂ_[p]] ℂ_[p])
    (hD : ∀ x y : ℂ_[p] ⊗[ℤ_[p]] R, D (x * y) = χ x * D y + χ y * D x) : D = 0 := by
  let g := iterMulP F n
  let bE : Module.Basis (Fin r) ℂ_[p] (ℂ_[p] ⊗[ℤ_[p]] R) := bR.baseChange ℂ_[p]
  let a : Fin d → ℂ_[p] := fun i => χ ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X i))
  obtain ⟨ha_lt, heval_eq, _⟩ :=
    char_eval_eq_evalDisk F hd n bR mkR hmkR_g hN1 hXN_dvd hord_dvd χ
  have hzero_n : ∀ i : Fin d, evalDisk (g i) a = 0 := fun i => by
    rw [← heval_eq (g i), hmkR_g i, TensorProduct.tmul_zero, map_zero]
  let Cbound : ℝ := ∑ j : Fin r, ‖D (bE j)‖
  have hC_nn : 0 ≤ Cbound := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD_bound : ∀ w : R, ‖D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] w)‖ ≤ Cbound := by
    intro w
    have hw : (1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] w = ∑ j : Fin r,
        padicIntToComplex p (bR.repr w j) • bE j := by
      conv_lhs => rw [← bR.sum_repr w, TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [tmul_smul_padicInt, ← Module.Basis.baseChange_apply ℂ_[p] bR j]
    rw [hw, map_sum]
    calc ‖∑ j : Fin r, D (padicIntToComplex p (bR.repr w j) • bE j)‖
        ≤ ∑ j : Fin r, ‖D (padicIntToComplex p (bR.repr w j) • bE j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin r, ‖D (bE j)‖ := by
          apply Finset.sum_le_sum; intro j _
          rw [map_smul, norm_smul]
          calc ‖padicIntToComplex p (bR.repr w j)‖ * ‖D (bE j)‖
              ≤ 1 * ‖D (bE j)‖ := mul_le_mul_of_nonneg_right
                (padicIntToComplex_norm_le_one _) (norm_nonneg _)
            _ = ‖D (bE j)‖ := one_mul _
  let v : Fin d → ℂ_[p] := fun j => D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X j))
  have hD_one : D 1 = 0 := by
    have h1 := hD 1 1
    rw [mul_one, map_one χ, one_mul] at h1
    exact add_eq_left.mp h1.symm
  have hD_pow : ∀ (x : ℂ_[p] ⊗[ℤ_[p]] R) (m : ℕ),
      D (x ^ m) = (m : ℂ_[p]) * (χ x) ^ (m - 1) * D x := by
    intro x m
    induction m with
    | zero => simp [hD_one]
    | succ m ih =>
      rw [pow_succ, hD, map_pow, ih]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
        ring
  have hD_mon1 : ∀ β : Fin d →₀ ℕ,
      D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (monomial β 1)) =
        ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j (monomial β 1)) a * v j := by
    intro β
    induction β using Finsupp.induction with
    | zero =>
      simp only [monomial_zero_eq_C, pderiv_C, evalDisk_zero, zero_mul, Finset.sum_const_zero]
      rw [map_one, map_one]
      exact hD_one
    | single_add i m β' hi hm ih =>
      have hsp : (monomial (Finsupp.single i m + β') (1 : ℤ_[p]) : MvPowerSeries (Fin d) ℤ_[p]) =
          (X i) ^ m * monomial β' 1 := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one]
      rw [hsp, map_mul]
      have htm : (1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] (mkR ((X i) ^ m) * mkR (monomial β' 1)) =
          ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X i)) ^ m * ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (monomial β' 1)) := by
        rw [map_pow, Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul]
      rw [htm, hD, hD_pow, ih, map_pow, heval_eq (monomial β' 1)]
      have hRHS : (∑ j : Fin d, evalDisk (pderiv ℤ_[p] j ((X i) ^ m * monomial β' 1)) a * v j) =
          (∑ j : Fin d, evalDisk ((X i) ^ m) a *
              evalDisk (pderiv ℤ_[p] j (monomial β' 1)) a * v j) +
            (∑ j : Fin d, evalDisk (monomial β' 1) a *
              evalDisk (pderiv ℤ_[p] j ((X i) ^ m)) a * v j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        rw [Derivation.leibniz]
        simp only [smul_eq_mul]
        rw [evalDisk_add hd _ _ ha_lt, evalDisk_mul hd _ _ ha_lt, evalDisk_mul hd _ _ ha_lt,
          add_mul]
      rw [hRHS]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        have hpow_ev : evalDisk ((X i : MvPowerSeries (Fin d) ℤ_[p]) ^ m) a = (a i) ^ m := by
          rw [X_pow_eq_monomial, evalDisk_monomial, map_one, one_mul,
            Finsupp.prod_single_index (h := fun j k => (a j) ^ k) (pow_zero (a i))]
        rw [hpow_ev]
        change (a i) ^ m * (evalDisk (pderiv ℤ_[p] j (monomial β' 1)) a * v j) = _
        ring
      · rw [Finset.sum_eq_single i]
        · rw [pderiv_pow, pderiv_X_self, mul_one,
            show (m : MvPowerSeries (Fin d) ℤ_[p]) = C (m : ℤ_[p]) by rw [map_natCast],
            evalDisk_mul hd _ _ ha_lt, evalDisk_C, padicIntToComplex_natCast]
          have hpow_ev : evalDisk ((X i : MvPowerSeries (Fin d) ℤ_[p]) ^ (m - 1)) a =
              (a i) ^ (m - 1) := by
            rw [X_pow_eq_monomial, evalDisk_monomial, map_one, one_mul,
              Finsupp.prod_single_index (h := fun j k => (a j) ^ k) (pow_zero (a i))]
          rw [hpow_ev]
          change evalDisk (monomial β' 1) a * ((m : ℂ_[p]) * (a i) ^ (m - 1) * v i) =
            evalDisk (monomial β' 1) a * ((m : ℂ_[p]) * (a i) ^ (m - 1)) * v i
          ring
        · intro j _ hji
          rw [pderiv_pow, pderiv_X_of_ne (Ne.symm hji), mul_zero, evalDisk_zero, mul_zero, zero_mul]
        · intro hm'; exact absurd (Finset.mem_univ i) hm'
  have hD_mon : ∀ (β : Fin d →₀ ℕ) (c : ℤ_[p]),
      D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (monomial β c)) =
        ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j (monomial β c)) a * v j := by
    intro β c
    have hmc : monomial β c = c • monomial β 1 := by ext γ; simp [coeff_monomial]
    have hmc' : c • monomial β (1 : ℤ_[p]) = C c * monomial β 1 := by
      ext γ; simp [coeff_C_mul]
    rw [hmc, map_smul, tmul_smul_padicInt, map_smul, smul_eq_mul, hD_mon1 β, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [hmc', Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      evalDisk_mul hd _ _ ha_lt, evalDisk_C, mul_assoc]
  have hD_all : ∀ f : MvPowerSeries (Fin d) ℤ_[p],
      D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) = ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j := by
    intro f
    have hD_trunc : ∀ M : ℕ,
        D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f)) =
          ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j (truncDeg M f)) a * v j := by
      intro M
      simp only [truncDeg, map_sum, TensorProduct.tmul_sum, hD_mon]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [evalDisk_sum hd _ _ ha_lt, Finset.sum_mul]
    by_contra hne
    have hpos : 0 < ‖D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) -
        ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let Vbound : ℝ := ∑ j : Fin d, ‖v j‖
    have hV_nn : 0 ≤ Vbound := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have htend_p : Filter.Tendsto (fun k : ℕ => ((p : ℝ)⁻¹) ^ k * Cbound)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀
          (Nat.one_lt_cast.mpr (Fact.out : Nat.Prime p).one_lt))).mul_const Cbound
    have htend_r : Filter.Tendsto (fun k : ℕ => (diskRadius hd a) ^ (d * (N * k)) * Vbound)
        Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (diskRadius_nonneg hd a)
        (diskRadius_lt_one hd ha_lt)
      have hdN_pos : 0 < d * N := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
      simpa using (h1.comp (Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun k hk => by
          rw [← mul_assoc]
          exact le_trans hk (Nat.le_mul_of_pos_left k hdN_pos)⟩)).mul_const Vbound
    have htend_sum := htend_p.add htend_r
    rw [add_zero] at htend_sum
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend_sum _ hpos
    let k := max k₀ 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hk_small : ((p : ℝ)⁻¹) ^ k * Cbound + (diskRadius hd a) ^ (d * (N * k)) * Vbound <
        ‖D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) -
          ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j‖ := by
      have hnn : 0 ≤ ((p : ℝ)⁻¹) ^ k * Cbound + (diskRadius hd a) ^ (d * (N * k)) * Vbound :=
        add_nonneg (mul_nonneg (pow_nonneg (by positivity) k) hC_nn)
          (mul_nonneg (pow_nonneg (diskRadius_nonneg hd a) _) hV_nn)
      have := hk₀ k (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
      exact this
    let M := d * (N * k) + 1
    have htail_ord : f - truncDeg M f ∈ orderSubmodule ℤ_[p] d (d * (N * k)) :=
      fun β hβ => sub_truncDeg_mem_order M f β (by omega)
    obtain ⟨w, hw⟩ := hord_dvd k (f - truncDeg M f) hk1 htail_ord
    have hb1 : ‖D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f))‖ ≤
        ((p : ℝ)⁻¹) ^ k * Cbound := by
      rw [← map_sub, ← TensorProduct.tmul_sub, ← map_sub, hw, tmul_smul_padicInt, map_smul,
        norm_smul, map_pow, norm_pow, padicIntToComplex_norm_p]
      exact mul_le_mul_of_nonneg_left (hD_bound w) (by positivity)
    have hb2 : ‖(∑ j : Fin d, evalDisk (pderiv ℤ_[p] j (truncDeg M f)) a * v j) -
        ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j‖ ≤
        (diskRadius hd a) ^ (d * (N * k)) * Vbound := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ j : Fin d, (evalDisk (pderiv ℤ_[p] j (truncDeg M f)) a * v j -
              evalDisk (pderiv ℤ_[p] j f) a * v j)‖
          ≤ ∑ j : Fin d, ‖evalDisk (pderiv ℤ_[p] j (truncDeg M f)) a * v j -
              evalDisk (pderiv ℤ_[p] j f) a * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, (diskRadius hd a) ^ (d * (N * k)) * ‖v j‖ := by
            apply Finset.sum_le_sum; intro j _
            rw [← sub_mul, norm_mul, norm_sub_rev, ← evalDisk_sub hd _ _ ha_lt, ← map_sub]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            apply norm_evalDisk_le_of_order hd _ ha_lt
            intro β hβ
            rw [coeff_pderiv,
              sub_truncDeg_mem_order M f _ (by rw [totalDeg_add, totalDeg_single]; omega),
              zero_mul]
        _ = (diskRadius hd a) ^ (d * (N * k)) * Vbound := by rw [← Finset.mul_sum]
    have htri : ‖D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) -
        ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j‖ ≤
        ((p : ℝ)⁻¹) ^ k * Cbound + (diskRadius hd a) ^ (d * (N * k)) * Vbound := by
      calc ‖D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j‖
          = ‖(D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f))) +
              ((∑ j : Fin d, evalDisk (pderiv ℤ_[p] j (truncDeg M f)) a * v j) -
                ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j)‖ := by rw [hD_trunc M]; ring_nf
        _ ≤ ‖D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR f) - D ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (truncDeg M f))‖ +
            ‖(∑ j : Fin d, evalDisk (pderiv ℤ_[p] j (truncDeg M f)) a * v j) -
              ∑ j : Fin d, evalDisk (pderiv ℤ_[p] j f) a * v j‖ := norm_add_le _ _
        _ ≤ ((p : ℝ)⁻¹) ^ k * Cbound + (diskRadius hd a) ^ (d * (N * k)) * Vbound :=
            add_le_add hb1 hb2
    linarith
  let Jg : Matrix (Fin d) (Fin d) ℂ_[p] :=
    Matrix.of fun i j => evalDisk (pderiv ℤ_[p] j (g i)) a
  have hJv : Jg.mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Jg, Matrix.of_apply, Pi.zero_apply]
    rw [← hD_all (g i), hmkR_g i, TensorProduct.tmul_zero, map_zero]
  obtain ⟨B, hJB⟩ := jacobian_iterMulP_mul_right F hd n ha_lt hzero_n
  have hpn_ne : ((p : ℂ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  have hright_inv : Jg * (((p : ℂ_[p]) ^ n)⁻¹ • B) = 1 := by
    rw [Matrix.mul_smul, hJB, smul_smul, inv_mul_cancel₀ hpn_ne, one_smul]
  have hleft_inv : (((p : ℂ_[p]) ^ n)⁻¹ • B) * Jg = 1 := mul_eq_one_comm.mp hright_inv
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin d) (Fin d) ℂ_[p]).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((((p : ℂ_[p]) ^ n)⁻¹ • B) * Jg).mulVec v := by rw [hleft_inv]
      _ = (((p : ℂ_[p]) ^ n)⁻¹ • B).mulVec (Jg.mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hJv, Matrix.mulVec_zero]
  apply bE.ext
  intro j
  rw [LinearMap.zero_apply, Module.Basis.baseChange_apply, hbR j, hD_mon1, hv0]
  simp

/-- Step E (pure abstract commutative algebra): any finite-dimensional commutative `ℂ_[p]`-algebra
with zero derivations at every character `χ : E →ₐ[ℂ_[p]] ℂ_[p]` is reduced. -/
lemma reduced_of_deriv_zero {E : Type} [CommRing E] [Algebra ℂ_[p] E] [FiniteDimensional ℂ_[p] E]
    (hderiv : ∀ (χ : E →ₐ[ℂ_[p]] ℂ_[p]) (D : E →ₗ[ℂ_[p]] ℂ_[p]),
      (∀ x y : E, D (x * y) = χ x * D y + χ y * D x) → D = 0)
    (z : E) (hz : ∀ χ : E →ₐ[ℂ_[p]] ℂ_[p], χ z = 0) : z = 0 := by
  classical
  have hmax_char : ∀ 𝔪 : Ideal E, 𝔪.IsMaximal →
      ∃ χ : E →ₐ[ℂ_[p]] ℂ_[p], RingHom.ker χ.toRingHom = 𝔪 := by
    intro 𝔪 h𝔪
    let _ : Field (E ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    have hfd_q : FiniteDimensional ℂ_[p] (E ⧸ 𝔪) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℂ_[p] 𝔪).toLinearMap
        Ideal.Quotient.mk_surjective
    have hbij : Function.Bijective (algebraMap ℂ_[p] (E ⧸ 𝔪)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let eField : ℂ_[p] ≃ₐ[ℂ_[p]] (E ⧸ 𝔪) := AlgEquiv.ofBijective (Algebra.ofId ℂ_[p] _) hbij
    let χ : E →ₐ[ℂ_[p]] ℂ_[p] := eField.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ_[p] 𝔪)
    refine ⟨χ, ?_⟩
    ext x
    change eField.symm (Ideal.Quotient.mk 𝔪 x) = 0 ↔ x ∈ 𝔪
    rw [map_eq_zero_iff eField.symm eField.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  have hnil_of_zero : ∀ x : E, (∀ χ : E →ₐ[ℂ_[p]] ℂ_[p], χ x = 0) → IsNilpotent x := by
    intro x hx
    have hint : IsIntegral ℂ_[p] x := Algebra.IsIntegral.isIntegral x
    let μ := minpoly ℂ_[p] x
    have hμ_mon : μ.Monic := minpoly.monic hint
    have hroots0 : ∀ c : ℂ_[p], μ.IsRoot c → c = 0 := by
      intro c hc
      have hnotu : ¬ IsUnit (x - algebraMap ℂ_[p] E c) := by
        intro hu
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
        have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hμ_mon.ne_zero hq
        have hq_deg : q.natDegree < μ.natDegree := by
          have hdeg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq0
          rw [← hq, Polynomial.natDegree_X_sub_C] at hdeg; omega
        have hqx : Polynomial.aeval x q = 0 := by
          have h0 : Polynomial.aeval x μ = 0 := minpoly.aeval ℂ_[p] x
          rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at h0
          obtain ⟨u, hu'⟩ := hu
          rw [← hu'] at h0
          calc Polynomial.aeval x q = ↑u⁻¹ * ((u : E) * Polynomial.aeval x q) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = 0 := by rw [h0, mul_zero]
        have hq_mon : q.Monic := (Polynomial.monic_X_sub_C c).of_mul_monic_left (hq ▸ hμ_mon)
        have hdeg_le : μ.degree ≤ q.degree := minpoly.min ℂ_[p] x hq_mon hqx
        have hnat_le : μ.natDegree ≤ q.natDegree := Polynomial.natDegree_le_natDegree hdeg_le
        omega
      have hne_top : Ideal.span ({x - algebraMap ℂ_[p] E c} : Set E) ≠ ⊤ := by
        rw [ne_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
        rintro ⟨u, hu⟩
        exact hnotu (isUnit_iff_exists_inv.mpr ⟨u, hu.symm⟩)
      obtain ⟨𝔪, h𝔪_max, h𝔪_le⟩ := Ideal.exists_le_maximal _ hne_top
      obtain ⟨χ, hχ⟩ := hmax_char 𝔪 h𝔪_max
      have hmem : x - algebraMap ℂ_[p] E c ∈ RingHom.ker χ.toRingHom :=
        hχ.symm ▸ h𝔪_le (Ideal.subset_span rfl)
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hx χ,
        AlgHom.commutes] at hmem
      change 0 - c = 0 at hmem
      rwa [zero_sub, neg_eq_zero] at hmem
    have hsplits : μ.Splits := IsAlgClosed.splits μ
    have hμ_eq : μ = Polynomial.X ^ μ.natDegree := by
      have hprod := hsplits.eq_prod_roots_of_monic hμ_mon
      conv_lhs => rw [hprod]
      have hall0 : ∀ r ∈ μ.roots, r = 0 := fun r hr =>
        hroots0 r (Polynomial.isRoot_of_mem_roots hr)
      have hmap : (μ.roots.map fun a => Polynomial.X - Polynomial.C a) =
          Multiset.replicate μ.roots.card Polynomial.X := by
        rw [Multiset.eq_replicate]
        refine ⟨by simp, ?_⟩
        intro q hq
        rw [Multiset.mem_map] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        rw [hall0 r hr, map_zero, sub_zero]
      rw [hmap, Multiset.prod_replicate, hsplits.natDegree_eq_card_roots]
    refine ⟨μ.natDegree, ?_⟩
    have h0 : Polynomial.aeval x μ = 0 := minpoly.aeval ℂ_[p] x
    rw [hμ_eq, map_pow, Polynomial.aeval_X] at h0
    exact h0
  have hmax_idem : ∀ χ : E →ₐ[ℂ_[p]] ℂ_[p],
      RingHom.ker χ.toRingHom = (RingHom.ker χ.toRingHom) ^ 2 := by
    intro χ
    let 𝔪 := RingHom.ker χ.toRingHom
    apply le_antisymm _ (Ideal.pow_le_self (by norm_num : 2 ≠ 0))
    by_contra hnotle
    rw [SetLike.not_le_iff_exists] at hnotle
    obtain ⟨y, hy, hy2⟩ := hnotle
    let Q := E ⧸ (𝔪 ^ 2).restrictScalars ℂ_[p]
    let qy : Q := Submodule.Quotient.mk y
    have hqy_ne : qy ≠ 0 := fun h0 => hy2 ((Submodule.Quotient.mk_eq_zero _).mp h0)
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl (Submodule.span ℂ_[p] {qy})
    let proj : Q →ₗ[ℂ_[p]] Submodule.span ℂ_[p] {qy} := Submodule.projectionOnto _ K hK
    let coord : Submodule.span ℂ_[p] {qy} →ₗ[ℂ_[p]] ℂ_[p] :=
      (LinearEquiv.toSpanNonzeroSingleton ℂ_[p] Q qy hqy_ne).symm.toLinearMap
    let φ : Q →ₗ[ℂ_[p]] ℂ_[p] := coord.comp proj
    have hφ_qy : φ qy = 1 := by
      simp only [φ, LinearMap.comp_apply, proj, coord, LinearEquiv.coe_coe]
      have hproj : Submodule.projectionOnto (Submodule.span ℂ_[p] {qy}) K hK qy =
          ⟨qy, Submodule.subset_span rfl⟩ :=
        Submodule.projectionOnto_apply_left hK ⟨qy, Submodule.subset_span rfl⟩
      rw [hproj]
      exact (LinearEquiv.toSpanNonzeroSingleton ℂ_[p] Q qy hqy_ne).symm_apply_eq.mpr
        (Subtype.ext (one_smul ℂ_[p] qy).symm)
    let D : E →ₗ[ℂ_[p]] ℂ_[p] :=
      { toFun := fun u => φ (Submodule.Quotient.mk (u - algebraMap ℂ_[p] E (χ u)))
        map_add' := fun u v => by
          have : u + v - algebraMap ℂ_[p] E (χ (u + v)) =
              (u - algebraMap ℂ_[p] E (χ u)) + (v - algebraMap ℂ_[p] E (χ v)) := by
            rw [map_add, map_add]; ring
          rw [this, Submodule.Quotient.mk_add _, map_add]
        map_smul' := fun c u => by
          have : c • u - algebraMap ℂ_[p] E (χ (c • u)) =
              c • (u - algebraMap ℂ_[p] E (χ u)) := by
            rw [map_smul, smul_eq_mul, map_mul, smul_sub, Algebra.smul_def, Algebra.smul_def]
          rw [this, Submodule.Quotient.mk_smul, map_smul, RingHom.id_apply] }
    have hD_leib : ∀ u v : E, D (u * v) = χ u * D v + χ v * D u := by
      intro u v
      let u' := u - algebraMap ℂ_[p] E (χ u)
      let v' := v - algebraMap ℂ_[p] E (χ v)
      have hu' : u' ∈ 𝔪 := by simp [𝔪, u', RingHom.mem_ker, map_sub]
      have hv' : v' ∈ 𝔪 := by simp [𝔪, v', RingHom.mem_ker, map_sub]
      have huv : u * v - algebraMap ℂ_[p] E (χ (u * v)) = χ u • v' + χ v • u' + u' * v' := by
        simp only [u', v', map_mul, Algebra.smul_def]; ring
      have huv2 : u' * v' ∈ (𝔪 ^ 2).restrictScalars ℂ_[p] := by
        change u' * v' ∈ 𝔪 ^ 2
        rw [sq]; exact Ideal.mul_mem_mul hu' hv'
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, huv]
      rw [Submodule.Quotient.mk_add _, Submodule.Quotient.mk_add _,
        (Submodule.Quotient.mk_eq_zero _).mpr huv2, add_zero, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hD0 := hderiv χ D hD_leib
    have hDy : D y = 1 := by
      have hχy : χ y = 0 := hy
      simp only [D, LinearMap.coe_mk, AddHom.coe_mk, hχy, map_zero, sub_zero]
      exact hφ_qy
    rw [hD0, LinearMap.zero_apply] at hDy
    exact zero_ne_one hDy
  have hmax_pow : ∀ (χ : E →ₐ[ℂ_[p]] ℂ_[p]) (M : ℕ), 1 ≤ M →
      (RingHom.ker χ.toRingHom) ^ M = RingHom.ker χ.toRingHom := by
    intro χ M hM
    induction M with
    | zero => omega
    | succ M ih =>
      cases M with
      | zero => exact pow_one _
      | succ M => rw [pow_succ, ih (by omega), ← sq, ← hmax_idem χ]
  have hfin_hom : Finite (E →ₐ[ℂ_[p]] ℂ_[p]) :=
    (linearIndependent_algHom_toLinearMap ℂ_[p] E ℂ_[p]).finite
  let _ : Fintype (E →ₐ[ℂ_[p]] ℂ_[p]) := Fintype.ofFinite _
  let Nideal : Ideal E := ⨅ χ : E →ₐ[ℂ_[p]] ℂ_[p], RingHom.ker χ.toRingHom
  have hN_nil : ∃ M : ℕ, 1 ≤ M ∧ Nideal ^ M = ⊥ := by
    let Nsub : Submodule ℂ_[p] E := Nideal.restrictScalars ℂ_[p]
    have hfd_N : FiniteDimensional ℂ_[p] Nsub := inferInstance
    let s := Module.finrank ℂ_[p] Nsub
    let bN : Module.Basis (Fin s) ℂ_[p] Nsub := Module.finBasis ℂ_[p] Nsub
    have hbN_nil : ∀ j : Fin s, ∃ m : ℕ, ((bN j : E)) ^ m = 0 := by
      intro j
      apply hnil_of_zero (bN j : E)
      intro χ
      exact Ideal.mem_iInf.mp (bN j).property χ
    let expN : Fin s → ℕ := fun j => Classical.choose (hbN_nil j)
    let M : ℕ := 1 + ∑ j : Fin s, expN j
    refine ⟨M, Nat.le_add_right 1 _, ?_⟩
    rw [eq_bot_iff]
    have hprod0 : ∀ (L : ℕ) (xs : Fin L → E), M ≤ L → (∀ t, xs t ∈ Nideal) →
        (∏ t : Fin L, xs t) = 0 := by
      intro L xs hML hxs
      have hexp : ∀ t : Fin L,
          xs t = ∑ j : Fin s, bN.repr ⟨xs t, show xs t ∈ Nsub from hxs t⟩ j • (bN j : E) := by
        intro t
        have h1 := bN.sum_repr ⟨xs t, show xs t ∈ Nsub from hxs t⟩
        have h2 := congrArg Subtype.val h1
        rw [Submodule.coe_sum] at h2
        exact h2.symm
      conv_lhs =>
        arg 2; ext t; rw [hexp t]
      rw [Fintype.prod_sum]
      apply Finset.sum_eq_zero; intro f _
      have hpig : ∃ j₀ : Fin s, expN j₀ ≤ (Finset.univ.filter fun t : Fin L => f t = j₀).card := by
        by_contra hall
        push Not at hall
        have hsum_card : (∑ j : Fin s,
            (Finset.univ.filter fun t : Fin L => f t = j).card) = L := by
          have := Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
            (t := (Finset.univ : Finset (Fin s))) (g := f)
          simpa using this
        have hlt : ∑ j : Fin s, (Finset.univ.filter fun t : Fin L => f t = j).card ≤
            ∑ j : Fin s, expN j :=
          Finset.sum_le_sum fun j _ => le_of_lt (hall j)
        omega
      obtain ⟨j₀, hj₀⟩ := hpig
      let S₀ := Finset.univ.filter fun t : Fin L => f t = j₀
      let cN (t : Fin L) : ℂ_[p] := bN.repr ⟨xs t, show xs t ∈ Nsub from hxs t⟩ (f t)
      have hsplit : (∏ t : Fin L, cN t • (bN (f t) : E)) =
          (∏ t ∈ S₀, cN t • (bN (f t) : E)) * ∏ t ∈ S₀ᶜ, cN t • (bN (f t) : E) :=
        (Finset.prod_mul_prod_compl S₀ _).symm
      change (∏ t : Fin L, cN t • (bN (f t) : E)) = 0
      rw [hsplit]
      have hS₀ : (∏ t ∈ S₀, cN t • (bN (f t) : E)) = 0 := by
        have hprod_smul : ∀ (T : Finset (Fin L)) (c : Fin L → ℂ_[p]) (v : Fin L → E),
            (∏ t ∈ T, c t • v t) = (∏ t ∈ T, c t) • (∏ t ∈ T, v t) := by
          intro T c v
          induction T using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih,
              smul_mul_smul_comm]
        have heq : (∏ t ∈ S₀, cN t • (bN (f t) : E)) =
            (∏ t ∈ S₀, cN t) • ((bN j₀ : E) ^ S₀.card) := by
          rw [hprod_smul]
          congr 1
          have hconst : (∏ t ∈ S₀, (bN (f t) : E)) = ∏ _t ∈ S₀, (bN j₀ : E) :=
            Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
          rw [hconst, Finset.prod_const]
        rw [heq, ← Nat.add_sub_of_le hj₀, pow_add, Classical.choose_spec (hbN_nil j₀), zero_mul,
          smul_zero]
      rw [hS₀, zero_mul]
    intro x hx
    rw [Ideal.mem_bot]
    have hpow_mem : ∀ (k : ℕ) (y : E), y ∈ Nideal ^ k →
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → E) (xs : ι → Fin k → E),
          (∀ i t, xs i t ∈ Nideal) ∧ y = ∑ i : ι, c i * ∏ t : Fin k, xs i t := by
      intro k
      induction k with
      | zero =>
        intro y _
        exact ⟨Unit, inferInstance, fun _ => y, fun _ => Fin.elim0, fun _ t => Fin.elim0 t, by simp⟩
      | succ k ih =>
        intro y hy
        rw [pow_succ'] at hy
        refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun u v ihu ihv => ?_)
        · obtain ⟨ι, hfin, c, xs, hxs, rfl⟩ := ih b hb
          refine ⟨ι, hfin, c, fun i => Fin.cases a (xs i), ?_, ?_⟩
          · intro i t; refine Fin.cases ?_ ?_ t
            · simpa using ha
            · intro s; simpa using hxs i s
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Fin.prod_univ_succ]
            simp only [Fin.cases_zero, Fin.cases_succ]; ring
        · obtain ⟨ι₁, hf₁, c₁, xs₁, hxs₁, rfl⟩ := ihu
          obtain ⟨ι₂, hf₂, c₂, xs₂, hxs₂, rfl⟩ := ihv
          refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim c₁ c₂, Sum.elim xs₁ xs₂, ?_, ?_⟩
          · rintro (i | i) t; exacts [hxs₁ i t, hxs₂ i t]
          · rw [Fintype.sum_sum_type]; rfl
    obtain ⟨ι, _, c, xs, hxs, rfl⟩ := hpow_mem M x hx
    apply Finset.sum_eq_zero; intro i _
    rw [hprod0 M (xs i) le_rfl (hxs i), mul_zero]
  have hcoprime : ∀ {χ₁ χ₂ : E →ₐ[ℂ_[p]] ℂ_[p]}, χ₁ ≠ χ₂ →
      IsCoprime (RingHom.ker χ₁.toRingHom) (RingHom.ker χ₂.toRingHom) := by
    intro χ₁ χ₂ hne
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff]
    intro u _
    obtain ⟨w, hw⟩ : ∃ w : E, χ₁ w ≠ χ₂ w := by
      by_contra hall; push Not at hall; exact hne (AlgHom.ext hall)
    let δ : ℂ_[p] := χ₂ w - χ₁ w
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hw.symm
    have h1 : w - algebraMap ℂ_[p] E (χ₁ w) ∈ RingHom.ker χ₁.toRingHom := by
      simp [RingHom.mem_ker, map_sub]
    have h2 : w - algebraMap ℂ_[p] E (χ₂ w) ∈ RingHom.ker χ₂.toRingHom := by
      simp [RingHom.mem_ker, map_sub]
    have hδ_mem : algebraMap ℂ_[p] E δ ∈
        RingHom.ker χ₁.toRingHom ⊔ RingHom.ker χ₂.toRingHom := by
      have heq : algebraMap ℂ_[p] E δ =
          (w - algebraMap ℂ_[p] E (χ₁ w)) - (w - algebraMap ℂ_[p] E (χ₂ w)) := by
        simp only [δ, map_sub]; ring
      rw [heq]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
    have h1_mem : (1 : E) ∈ RingHom.ker χ₁.toRingHom ⊔ RingHom.ker χ₂.toRingHom := by
      have := Ideal.mul_mem_left _ (algebraMap ℂ_[p] E δ⁻¹) hδ_mem
      rwa [← map_mul, inv_mul_cancel₀ hδ, map_one] at this
    have := Ideal.mul_mem_left _ u h1_mem
    rwa [mul_one] at this
  have hiInf_eq_prod : ∀ S : Finset (E →ₐ[ℂ_[p]] ℂ_[p]),
      (⨅ χ ∈ S, RingHom.ker χ.toRingHom) = ∏ χ ∈ S, RingHom.ker χ.toRingHom := by
    intro S
    induction S using Finset.induction with
    | empty => simp [Ideal.one_eq_top]
    | insert χ₀ S hχ₀ ih =>
      rw [Finset.iInf_insert, Finset.prod_insert hχ₀, ih]
      exact (Ideal.mul_eq_inf_of_isCoprime
        (IsCoprime.prod_right fun χ hχ => hcoprime (by rintro rfl; exact hχ₀ hχ))).symm
  obtain ⟨M, hM1, hNM⟩ := hN_nil
  have hN_eq_bot : Nideal = ⊥ := by
    have h1 : Nideal = ∏ χ : E →ₐ[ℂ_[p]] ℂ_[p], RingHom.ker χ.toRingHom := by
      have := hiInf_eq_prod Finset.univ
      simpa [Nideal] using this
    have h2 : (∏ χ : E →ₐ[ℂ_[p]] ℂ_[p], RingHom.ker χ.toRingHom) ^ M =
        ∏ χ : E →ₐ[ℂ_[p]] ℂ_[p], RingHom.ker χ.toRingHom := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl; intro χ _
      exact hmax_pow χ M hM1
    rw [h1, ← h2, ← h1, hNM]
  have hzN : z ∈ Nideal := Ideal.mem_iInf.mpr hz
  rw [hN_eq_bot, Ideal.mem_bot] at hzN
  exact hzN

/-- Generic-`R` vanishing of `mkR (Ql l₀)` from vanishing of `P` on `torsionPoints F`. -/
lemma poly_coeff_zero_in_ring (F : FormalGroupLaw ℤ_[p] d) (hd : 1 ≤ d) (n : ℕ)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] {r : ℕ} {α : Fin r → (Fin d →₀ ℕ)}
    (bR : Module.Basis (Fin r) ℤ_[p] R)
    (mkR : MvPowerSeries (Fin d) ℤ_[p] →ₐ[ℤ_[p]] R)
    (hbR : ∀ j : Fin r, bR j = mkR (monomial (α j) 1))
    (hmkR_g : ∀ i : Fin d, mkR (iterMulP F n i) = 0)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hXN_dvd : ∀ i : Fin d, ∃ w : R, (mkR (X i)) ^ N = (p : ℤ_[p]) • w)
    (hord_dvd : ∀ (k : ℕ) (f : MvPowerSeries (Fin d) ℤ_[p]), 1 ≤ k →
      f ∈ orderSubmodule ℤ_[p] d (d * (N * k)) → ∃ w : R, mkR f = (p : ℤ_[p]) ^ k • w)
    (P : MvPolynomial (Fin d) ℂ_[p])
    (hP : ∀ a ∈ torsionPoints F, MvPolynomial.eval a P = 0)
    {t : ℕ} (vW : Fin t → ℂ_[p]) (hvW : LinearIndependent ℚ_[p] vW)
    (S : ℕ) (Ql : Fin t → MvPolynomial (Fin d) ℤ_[p])
    (hPS : MvPolynomial.C ((p : ℂ_[p]) ^ S) * P =
      ∑ l : Fin t, MvPolynomial.C (vW l) * MvPolynomial.map (padicIntToComplex p) (Ql l))
    (l₀ : Fin t) :
    mkR (Ql l₀ : MvPowerSeries (Fin d) ℤ_[p]) = 0 := by
  let bE : Module.Basis (Fin r) ℂ_[p] (ℂ_[p] ⊗[ℤ_[p]] R) := bR.baseChange ℂ_[p]
  have hfd_E : FiniteDimensional ℂ_[p] (ℂ_[p] ⊗[ℤ_[p]] R) := Module.Finite.of_basis bE
  let img : MvPolynomial (Fin d) ℂ_[p] →ₐ[ℂ_[p]] (ℂ_[p] ⊗[ℤ_[p]] R) :=
    MvPolynomial.aeval (fun i : Fin d => ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (X i) : ℂ_[p] ⊗[ℤ_[p]] R))
  have hP0 : img P = 0 := by
    apply reduced_of_deriv_zero
      (char_deriv_eq_zero F hd n bR mkR hbR hmkR_g hN1 hXN_dvd hord_dvd)
    intro χ
    obtain ⟨_, _, htor⟩ := char_eval_eq_evalDisk F hd n bR mkR hmkR_g hN1 hXN_dvd hord_dvd χ
    rw [MvPolynomial.comp_aeval_apply]
    exact hP _ htor
  have himg_Q : ∀ Q : MvPolynomial (Fin d) ℤ_[p],
      img (MvPolynomial.map (padicIntToComplex p) Q) =
        (1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (Q : MvPowerSeries (Fin d) ℤ_[p]) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp only [img, MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.coe_C]
      rw [Algebra.algebraMap_eq_smul_one,
        show mkR (C c) = algebraMap ℤ_[p] R c from mkR.commutes c,
        Algebra.algebraMap_eq_smul_one, tmul_smul_padicInt]
      rfl
    | add q₁ q₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, MvPolynomial.coe_add, map_add, TensorProduct.tmul_add]
    | mul_X q i ih =>
      rw [map_mul, MvPolynomial.map_X, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.coe_mul,
        MvPolynomial.coe_X, map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hsum0 : (∑ l : Fin t, vW l •
      ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (Ql l : MvPowerSeries (Fin d) ℤ_[p]))) = 0 := by
    have h1 : img (MvPolynomial.C ((p : ℂ_[p]) ^ S) * P) = 0 := by rw [map_mul, hP0, mul_zero]
    rw [hPS, map_sum] at h1
    rw [← h1]
    apply Finset.sum_congr rfl; intro l _
    rw [map_mul, himg_Q, MvPolynomial.aeval_C, Algebra.smul_def]
  apply bR.repr.injective
  ext j
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hrepr0 : (∑ l : Fin t, bE.repr (vW l •
      ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (Ql l : MvPowerSeries (Fin d) ℤ_[p]))) j) = 0 := by
    have := congrArg (fun x : ℂ_[p] ⊗[ℤ_[p]] R => bE.repr x j) hsum0
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, Finsupp.finsetSum_apply] at this
    exact this
  have hcoord : ∀ l : Fin t,
      bE.repr (vW l • ((1 : ℂ_[p]) ⊗ₜ[ℤ_[p]] mkR (Ql l : MvPowerSeries (Fin d) ℤ_[p]))) j =
        (PadicInt.Coe.ringHom (bR.repr (mkR (Ql l : MvPowerSeries (Fin d) ℤ_[p])) j)) • vW l := by
    intro l
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, mul_comm, Algebra.smul_def]
    rfl
  simp_rw [hcoord] at hrepr0
  have hzero_coeff := Fintype.linearIndependent_iff.mp hvW
    (fun l => PadicInt.Coe.ringHom (bR.repr (mkR (Ql l : MvPowerSeries (Fin d) ℤ_[p])) j))
    hrepr0 l₀
  exact PadicInt.coe_eq_zero.mp hzero_coeff

/-- Complete proof of MO 491075 (Zariski density of `F[p^∞]`). -/
theorem main_proved :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (d : ℕ) (F : FormalGroupLaw ℤ_[p] d),
      HasFiniteHeight F →
      ∀ P : MvPolynomial (Fin d) ℂ_[p],
        (∀ a ∈ torsionPoints F, MvPolynomial.eval a P = 0) → P = 0 := by
  classical
  intro p _ d F hF P hP
  by_cases hd0 : d = 0
  · subst hd0
    have h0_tor : (0 : Fin 0 → ℂ_[p]) ∈ torsionPoints F :=
      ⟨fun i => Fin.elim0 i, 0, fun i => Fin.elim0 i⟩
    have hev0 := hP 0 h0_tor
    ext α
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    rw [MvPolynomial.coeff_zero]
    rw [show MvPolynomial.eval (0 : Fin 0 → ℂ_[p]) P = MvPolynomial.coeff 0 P by
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single 0]
      · simp
      · intro β _ hβ; exact absurd (Subsingleton.elim β 0) hβ
      · intro h0; simp [MvPolynomial.notMem_support_iff.mp h0]] at hev0
    exact hev0
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  by_contra hPne
  let W : Submodule ℚ_[p] ℂ_[p] :=
    Submodule.span ℚ_[p] ((P.support.image fun β => MvPolynomial.coeff β P) : Set ℂ_[p])
  have hfd_W : FiniteDimensional ℚ_[p] W :=
    Module.Finite.span_of_finite ℚ_[p] (Finset.finite_toSet _)
  let t := Module.finrank ℚ_[p] W
  let bW : Module.Basis (Fin t) ℚ_[p] W := Module.finBasis ℚ_[p] W
  have hcoeff_mem : ∀ β : Fin d →₀ ℕ, MvPolynomial.coeff β P ∈ W := by
    intro β
    by_cases hβ : β ∈ P.support
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hβ))
    · rw [MvPolynomial.notMem_support_iff.mp hβ]; exact Submodule.zero_mem W
  let Pl : Fin t → MvPolynomial (Fin d) ℚ_[p] := fun l =>
    ∑ β ∈ P.support, MvPolynomial.monomial β (bW.repr ⟨MvPolynomial.coeff β P, hcoeff_mem β⟩ l)
  have hP_decomp : P = ∑ l : Fin t,
      MvPolynomial.C (bW l : ℂ_[p]) * MvPolynomial.map (algebraMap ℚ_[p] ℂ_[p]) (Pl l) := by
    ext β
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Pl, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    by_cases hβ : β ∈ P.support
    · have hsum_β : ∀ l : Fin t,
          (∑ γ ∈ P.support, if γ = β then
            bW.repr ⟨MvPolynomial.coeff γ P, hcoeff_mem γ⟩ l else 0) =
            bW.repr ⟨MvPolynomial.coeff β P, hcoeff_mem β⟩ l := by
        intro l
        rw [Finset.sum_eq_single β]
        · exact if_pos rfl
        · intro γ _ hne; exact if_neg hne
        · intro hm; exact absurd hβ hm
      simp_rw [hsum_β]
      have hrepr := congrArg Subtype.val (bW.sum_repr ⟨MvPolynomial.coeff β P, hcoeff_mem β⟩)
      change (⟨MvPolynomial.coeff β P, hcoeff_mem β⟩ : W).val = _
      rw [← hrepr, Submodule.coe_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [Submodule.coe_smul, Algebra.smul_def, mul_comm]
    · have h0 : MvPolynomial.coeff β P = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [h0]; symm
      apply Finset.sum_eq_zero; intro l _
      have hsum0 : (∑ γ ∈ P.support, if γ = β then
          bW.repr ⟨MvPolynomial.coeff γ P, hcoeff_mem γ⟩ l else 0) = 0 := by
        apply Finset.sum_eq_zero; intro γ hγ
        exact if_neg (by rintro rfl; exact hβ hγ)
      rw [hsum0, map_zero, mul_zero]
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin t, Pl l₀ ≠ 0 := by
    by_contra hall; push Not at hall
    rw [hP_decomp] at hPne
    apply hPne
    apply Finset.sum_eq_zero; intro l _
    rw [hall l, map_zero, mul_zero]
  have hex_S : ∃ S : ℕ, ∀ (l : Fin t) (β : Fin d →₀ ℕ),
      ‖(p : ℚ_[p]) ^ S * MvPolynomial.coeff β (Pl l)‖ ≤ 1 := by
    let Bmax : ℝ := 1 + ∑ l : Fin t, ∑ β ∈ P.support, ‖MvPolynomial.coeff β (Pl l)‖
    have hBpos : 0 < Bmax := by positivity
    obtain ⟨S, hS⟩ := PadicInt.exists_pow_neg_lt (p := p) (inv_pos.mpr hBpos)
    refine ⟨S, fun l β => ?_⟩
    by_cases hβ : β ∈ P.support
    · have hleB : ‖MvPolynomial.coeff β (Pl l)‖ ≤ Bmax := by
        have h1 : ‖MvPolynomial.coeff β (Pl l)‖ ≤
            ∑ γ ∈ P.support, ‖MvPolynomial.coeff γ (Pl l)‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) hβ
        have h2 : (∑ γ ∈ P.support, ‖MvPolynomial.coeff γ (Pl l)‖) ≤
            ∑ l' : Fin t, ∑ γ ∈ P.support, ‖MvPolynomial.coeff γ (Pl l')‖ :=
          Finset.single_le_sum
            (f := fun l' : Fin t => ∑ γ ∈ P.support, ‖MvPolynomial.coeff γ (Pl l')‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l)
        linarith
      rw [norm_mul, norm_pow, Padic.norm_p]
      have hpow_eq : ((p : ℝ)⁻¹) ^ S = (p : ℝ) ^ (-(S : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [hpow_eq]
      calc (p : ℝ) ^ (-(S : ℤ)) * ‖MvPolynomial.coeff β (Pl l)‖
          ≤ Bmax⁻¹ * Bmax := mul_le_mul hS.le hleB (norm_nonneg _) (by positivity)
        _ = 1 := inv_mul_cancel₀ hBpos.ne'
    · have hc0 : MvPolynomial.coeff β (Pl l) = 0 := by
        simp only [Pl, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        apply Finset.sum_eq_zero; intro γ hγ
        exact if_neg (by rintro rfl; exact hβ hγ)
      rw [hc0, mul_zero, norm_zero]; exact zero_le_one
  obtain ⟨S, hS⟩ := hex_S
  let mkZ (l : Fin t) (β : Fin d →₀ ℕ) : ℤ_[p] :=
    ⟨(p : ℚ_[p]) ^ S * MvPolynomial.coeff β (Pl l), hS l β⟩
  let Ql : Fin t → MvPolynomial (Fin d) ℤ_[p] := fun l =>
    ∑ β ∈ P.support, MvPolynomial.monomial β (mkZ l β)
  have hQl_map : ∀ l : Fin t,
      MvPolynomial.map (padicIntToComplex p) (Ql l) =
        MvPolynomial.C ((p : ℂ_[p]) ^ S) * MvPolynomial.map (algebraMap ℚ_[p] ℂ_[p]) (Pl l) := by
    intro l; ext β
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    by_cases hβ : β ∈ P.support
    · have hQβ : MvPolynomial.coeff β (Ql l) = mkZ l β := by
        rw [show Ql l = ∑ γ ∈ P.support, MvPolynomial.monomial γ (mkZ l γ) from rfl,
          MvPolynomial.coeff_sum, Finset.sum_eq_single β]
        · rw [MvPolynomial.coeff_monomial, if_pos rfl]
        · intro γ _ hne; rw [MvPolynomial.coeff_monomial, if_neg hne]
        · intro hm; exact absurd hβ hm
      rw [hQβ]
      change algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ S * MvPolynomial.coeff β (Pl l)) = _
      rw [map_mul, map_pow, map_natCast]
    · have hQβ : MvPolynomial.coeff β (Ql l) = 0 := by
        rw [show Ql l = ∑ γ ∈ P.support, MvPolynomial.monomial γ (mkZ l γ) from rfl,
          MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero; intro γ hγ
        rw [MvPolynomial.coeff_monomial, if_neg (by rintro rfl; exact hβ hγ)]
      have hPβ : MvPolynomial.coeff β (Pl l) = 0 := by
        simp only [Pl, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        apply Finset.sum_eq_zero; intro γ hγ
        exact if_neg (by rintro rfl; exact hβ hγ)
      rw [hQβ, hPβ, map_zero, map_zero, mul_zero]
  have hPS : MvPolynomial.C ((p : ℂ_[p]) ^ S) * P =
      ∑ l : Fin t,
        MvPolynomial.C (bW l : ℂ_[p]) * MvPolynomial.map (padicIntToComplex p) (Ql l) := by
    conv_lhs => rw [hP_decomp]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [hQl_map l]; ring
  have hQl₀_ne : (Ql l₀ : MvPowerSeries (Fin d) ℤ_[p]) ≠ 0 := by
    intro h0
    have hQ0 : Ql l₀ = 0 := by
      ext β
      have := congrArg (MvPowerSeries.coeff β) h0
      rwa [MvPolynomial.coeff_coe, map_zero] at this
    have hmap0 := hQl_map l₀
    rw [hQ0, map_zero] at hmap0
    have hpS_ne : ((p : ℂ_[p]) ^ S) ≠ 0 :=
      pow_ne_zero S (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
    have hPl0 : MvPolynomial.map (algebraMap ℚ_[p] ℂ_[p]) (Pl l₀) = 0 := by
      ext β
      have := congrArg (MvPolynomial.coeff β) hmap0.symm
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hpS_ne
    apply hl₀
    ext β
    have := congrArg (MvPolynomial.coeff β) hPl0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    exact (algebraMap ℚ_[p] ℂ_[p]).injective (by simpa using this)
  have hli : LinearIndependent ℚ_[p] (fun l : Fin t => (bW l : ℂ_[p])) :=
    bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hmem_all : ∀ n : ℕ,
      (Ql l₀ : MvPowerSeries (Fin d) ℤ_[p]) ∈ Ideal.span (Set.range (iterMulP F n)) := by
    intro n
    obtain ⟨r, α, bRn, hbRn⟩ := exists_padic_quot_basis F hF hd n
    obtain ⟨N, hN1, hXN_dvd, hord_dvd⟩ := exists_pow_X_dvd_p_in_quot F hF hd n
    have hmkQ0 := poly_coeff_zero_in_ring F hd n bRn
      (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span (Set.range (iterMulP F n))))
      (fun j => by rw [hbRn j]; rfl)
      (fun i => by
        rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨i, rfl⟩)
      hN1 hXN_dvd hord_dvd P hP (fun l => (bW l : ℂ_[p])) hli S Ql hPS l₀
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hmkQ0
    exact hmkQ0
  exact hQl₀_ne (eq_zero_of_mem_all_iterMulP F hmem_all)

end ReducedAlgebraAndMain

end OMA.P491075

theorem OMA.solution : type_of% @OMA.S_mo_491075.main :=
  OMA.P491075.main_proved
