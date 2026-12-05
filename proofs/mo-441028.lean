import OMAStatements.S_mo_441028

namespace MO441028

open MvPolynomial OMA.S_mo_441028

private lemma totalDegree_sub_le {m : ℕ} (a b : Poly m) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b]
  exact (totalDegree_add a _).trans (max_le_max_left _ (totalDegree_smul_le _ _))

private lemma totalDegree_le_mul_of_ne_zero {m : ℕ} {p : Poly m} (hp : p ≠ 0) (t : Poly m) :
    t.totalDegree ≤ (p * t).totalDegree := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [totalDegree_mul_of_isDomain hp ht]
    exact Nat.le_add_left _ _

private lemma mk_eq_mk_iff_exists_mul {m : ℕ} (p x y : Poly m) :
    Ideal.Quotient.mk (Ideal.span {p}) x = Ideal.Quotient.mk (Ideal.span {p}) y ↔
      ∃ t : Poly m, x - y = p * t := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rfl

private lemma scalarMod_iff_scalarAt {m D : ℕ} {p a : Poly m} (ha : a.totalDegree ≤ D) :
    scalarMod p a ↔ scalarAt D p a := by
  constructor
  · rintro ⟨c, hc⟩
    rw [mk_eq_mk_iff_exists_mul] at hc
    obtain ⟨t, ht⟩ := hc
    by_cases hp : p = 0
    · refine ⟨c, 0, Nat.zero_le D, ?_⟩
      simpa [hp] using ht
    · refine ⟨c, t, ?_, ht⟩
      calc t.totalDegree ≤ (p * t).totalDegree := totalDegree_le_mul_of_ne_zero hp t
        _ = (a - C c).totalDegree := by rw [← ht]
        _ ≤ max a.totalDegree (C c).totalDegree := totalDegree_sub_le a (C c)
        _ ≤ D := by simpa [totalDegree_C] using ha
  · rintro ⟨c, t, _, ht⟩
    refine ⟨c, ?_⟩
    rw [mk_eq_mk_iff_exists_mul]
    exact ⟨t, ht⟩

private lemma passes_iff_forall_not_failsAt {m : ℕ} (p : Poly m) :
    passes p ↔ ∀ D, ¬ failsAt D p := by
  constructor
  · intro hpass D ⟨a, b, t, ha, hb, _, hab, hna, hnb⟩
    have hq : Ideal.Quotient.mk (Ideal.span {p}) (q m) =
        Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b := by
      rw [← map_mul, mk_eq_mk_iff_exists_mul]
      exact ⟨t, hab⟩
    rcases hpass a b hq with ha' | hb'
    · exact hna ((scalarMod_iff_scalarAt ha).mp ha')
    · exact hnb ((scalarMod_iff_scalarAt hb).mp hb')
  · intro hnf a b hq
    rw [← map_mul, mk_eq_mk_iff_exists_mul] at hq
    obtain ⟨t, ht⟩ := hq
    by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨hna, hnb⟩
    set D := max a.totalDegree (max b.totalDegree t.totalDegree)
    have haD : a.totalDegree ≤ D := le_max_left _ _
    have hbD : b.totalDegree ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    have htD : t.totalDegree ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
    apply hnf D
    refine ⟨a, b, t, haD, hbD, htD, ht, ?_, ?_⟩
    · intro hs; exact hna ((scalarMod_iff_scalarAt haD).mpr hs)
    · intro hs; exact hnb ((scalarMod_iff_scalarAt hbD).mpr hs)

private lemma homogeneousComponent_mem_span_of_mem {m D : ℕ} {p f : Poly m}
    (hp : p.IsHomogeneous D) (hf : f ∈ Ideal.span {p}) (k : ℕ) :
    homogeneousComponent k f ∈ Ideal.span {p} := by
  rw [Ideal.mem_span_singleton] at hf
  obtain ⟨t, rfl⟩ := hf
  have hmul : homogeneousComponent k (p * t) =
      ∑ j ∈ Finset.range (t.totalDegree + 1),
        homogeneousComponent k (p * homogeneousComponent j t) := by
    conv_lhs => rw [← sum_homogeneousComponent t, Finset.mul_sum]
    rw [map_sum]
  rw [hmul]
  refine Ideal.sum_mem _ fun j _ => ?_
  have hhom : (p * homogeneousComponent j t).IsHomogeneous (D + j) :=
    hp.mul (homogeneousComponent_isHomogeneous j t)
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule (D + j) _).mpr hhom)]
  split_ifs
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton p))
  · exact Ideal.zero_mem _

private lemma homogeneousComponent_add_mul {m : ℕ} (a b : Poly m) :
    homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) =
      homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
  have hab : a * b =
      ∑ i ∈ Finset.range (a.totalDegree + 1),
        ∑ j ∈ Finset.range (b.totalDegree + 1),
          homogeneousComponent i a * homogeneousComponent j b := by
    calc a * b
        = (∑ i ∈ Finset.range (a.totalDegree + 1), homogeneousComponent i a) *
          (∑ j ∈ Finset.range (b.totalDegree + 1), homogeneousComponent j b) := by
            rw [sum_homogeneousComponent, sum_homogeneousComponent]
      _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  rw [hab, map_sum]
  simp_rw [map_sum]
  have hterm : ∀ i ∈ Finset.range (a.totalDegree + 1), ∀ j ∈ Finset.range (b.totalDegree + 1),
      homogeneousComponent (a.totalDegree + b.totalDegree)
        (homogeneousComponent i a * homogeneousComponent j b) =
        if i = a.totalDegree ∧ j = b.totalDegree then
          homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b
        else 0 := by
    intro i hi j hj
    have hi' : i ≤ a.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ b.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hhom : (homogeneousComponent i a * homogeneousComponent j b).IsHomogeneous (i + j) :=
      (homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b)
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule (i + j) _).mpr hhom)]
    split_ifs with h1 h2 h2
    · rcases h2 with ⟨rfl, rfl⟩; rfl
    · omega
    · omega
    · rfl
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj]
  rw [Finset.sum_eq_single a.totalDegree]
  · rw [Finset.sum_eq_single b.totalDegree]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro h; simp [Finset.mem_range] at h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro h; simp [Finset.mem_range] at h

private lemma isHomogeneous_X_inl_mul_inr (m : ℕ) (i : Fin m) :
    (X (R := ℂ) (σ := Fin m ⊕ Fin m) (.inl i) *
      X (R := ℂ) (σ := Fin m ⊕ Fin m) (.inr i)).IsHomogeneous 2 := by
  rw [X, X, monomial_mul, one_mul]
  exact isHomogeneous_monomial (1 : ℂ) (by simp [map_add, Finsupp.degree_single])

private lemma isHomogeneous_q (m : ℕ) : (q m).IsHomogeneous 2 :=
  (homogeneousSubmodule (Fin m ⊕ Fin m) ℂ 2).sum_mem fun i _ =>
    isHomogeneous_X_inl_mul_inr m i

private lemma exists_min_rep {m : ℕ} {p : Poly m} (a₀ : Poly m) (hna : ¬ scalarMod p a₀) :
    ∃ a : Poly m, Ideal.Quotient.mk (Ideal.span {p}) a = Ideal.Quotient.mk (Ideal.span {p}) a₀ ∧
      1 ≤ a.totalDegree ∧ homogeneousComponent a.totalDegree a ∉ Ideal.span {p} := by
  classical
  have hex : ∃ n : ℕ, ∃ a : Poly m,
      Ideal.Quotient.mk (Ideal.span {p}) a = Ideal.Quotient.mk (Ideal.span {p}) a₀ ∧
        a.totalDegree = n :=
    ⟨a₀.totalDegree, a₀, rfl, rfl⟩
  let n := Nat.find hex
  obtain ⟨a, ha_mk, ha_deg⟩ := Nat.find_spec hex
  have ha_pos : 1 ≤ a.totalDegree := by
    by_contra h0
    have hz : a.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at hz
    apply hna
    refine ⟨a.coeff 0, ?_⟩
    rw [← ha_mk]
    exact congrArg (Ideal.Quotient.mk (Ideal.span {p})) hz
  refine ⟨a, ha_mk, ha_pos, ?_⟩
  intro hmem
  let a' := a - homogeneousComponent a.totalDegree a
  have ha'_mk : Ideal.Quotient.mk (Ideal.span {p}) a' = Ideal.Quotient.mk (Ideal.span {p}) a₀ := by
    rw [← ha_mk, Ideal.Quotient.eq]
    simpa [a'] using (Ideal.span {p}).neg_mem hmem
  have ha'_eq : a' = ∑ i ∈ Finset.range a.totalDegree, homogeneousComponent i a := by
    have hsum := sum_homogeneousComponent a
    rw [Finset.sum_range_succ] at hsum
    dsimp [a']
    nth_rw 1 [← hsum]
    exact add_sub_cancel_right _ _
  have ha'_deg : a'.totalDegree < a.totalDegree := by
    rw [ha'_eq]
    refine Nat.lt_of_le_of_lt (totalDegree_finsetSum_le fun i hi => ?_)
      (by omega : a.totalDegree - 1 < a.totalDegree)
    have hi_lt : i < a.totalDegree := Finset.mem_range.mp hi
    exact (homogeneousComponent_isHomogeneous i a).totalDegree_le.trans (by omega)
  exact Nat.find_min hex (ha_deg ▸ ha'_deg) ⟨a', ha'_mk, rfl⟩

private lemma exists_deg_one_factors_of_not_passes {m D : ℕ} {p : Poly m}
    (hpD : p.IsHomogeneous D) (hp_irr : Irreducible p) (hnp : ¬ passes p) :
    ∃ a b : Poly m, a.totalDegree = 1 ∧ b.totalDegree = 1 ∧ q m - a * b ∈ Ideal.span {p} := by
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hI : (Ideal.span {p}).IsPrime := Ideal.isPrime_span_singleton_of_prime hprime
  simp only [passes, not_forall, not_or] at hnp
  obtain ⟨a₀, b₀, hq, hna, hnb⟩ := hnp
  obtain ⟨a, ha_mk, ha_pos, ha_top⟩ := exists_min_rep a₀ hna
  obtain ⟨b, hb_mk, hb_pos, hb_top⟩ := exists_min_rep b₀ hnb
  have hqab : q m - a * b ∈ Ideal.span {p} := by
    rw [← Ideal.Quotient.eq, map_mul, ha_mk, hb_mk, hq]
  have hdeg_le : a.totalDegree + b.totalDegree ≤ 2 := by
    by_contra hgt
    have hgt' : 2 < a.totalDegree + b.totalDegree := by omega
    have hmem : homogeneousComponent (a.totalDegree + b.totalDegree) (q m - a * b) ∈ Ideal.span {p} :=
      homogeneousComponent_mem_span_of_mem hpD hqab _
    have hq0 : homogeneousComponent (a.totalDegree + b.totalDegree) (q m) = 0 :=
      homogeneousComponent_eq_zero _ _ ((isHomogeneous_q m).totalDegree_le.trans_lt hgt')
    have hmem' := (Ideal.span {p}).neg_mem hmem
    rw [map_sub, hq0, zero_sub, neg_neg, homogeneousComponent_add_mul] at hmem'
    rcases hI.mem_or_mem hmem' with ha_mem | hb_mem
    · exact ha_top ha_mem
    · exact hb_top hb_mem
  refine ⟨a, b, by omega, by omega, hqab⟩

private lemma isHomogeneous_one_eval_add {m : ℕ} {f : Poly m} (hf : f.IsHomogeneous 1)
    (u v : Fin m ⊕ Fin m → ℂ) :
    eval (u + v) f = eval u f + eval v f := by
  classical
  rw [← f.support_sum_monomial_coeff, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1' : ∑ x ∈ d.support, d x = 1 := by
    have h := hf (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  have hne : d ≠ 0 := by
    intro h0; simp [h0] at hd1'
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hne
  have hs_pos : 0 < d s := Nat.pos_of_ne_zero hs
  have hs_le : d s ≤ 1 := by
    have hle : d s ≤ ∑ x ∈ d.support, d x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs)
    omega
  have hs1 : d s = 1 := by omega
  have hd_eq : d = Finsupp.single s 1 := by
    ext t
    by_cases hst : t = s
    · subst hst; simp [hs1]
    · have hsub : ∑ x ∈ ({s, t} : Finset (Fin m ⊕ Fin m)), d x ≤ ∑ x ∈ d.support ∪ {s, t}, d x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_right
      have hsum_eq : ∑ x ∈ d.support ∪ {s, t}, d x = ∑ x ∈ d.support, d x :=
        (Finset.sum_subset Finset.subset_union_left
          (fun x _ hx => Finsupp.notMem_support_iff.mp hx)).symm
      rw [hsum_eq, hd1', Finset.sum_pair (Ne.symm hst)] at hsub
      have hdt0 : d t = 0 := by omega
      simp [Finsupp.single_eq_of_ne hst, hdt0]
  rw [hd_eq, eval_monomial, eval_monomial, eval_monomial]
  simp [Finsupp.prod_single_index, mul_add]

private lemma q_ne_mul_of_deg_one {m : ℕ} (hm : 2 ≤ m) {a b : Poly m}
    (ha : a.totalDegree = 1) (hb : b.totalDegree = 1) : q m ≠ a * b := by
  intro hqab
  have hcomp : q m = homogeneousComponent 1 a * homogeneousComponent 1 b := by
    have hq2 := homogeneousComponent_eq_self (isHomogeneous_q m)
    rw [← hq2, hqab, show (2 : ℕ) = a.totalDegree + b.totalDegree by omega,
      homogeneousComponent_add_mul, ha, hb]
  set a₁ := homogeneousComponent 1 a
  set b₁ := homogeneousComponent 1 b
  have ha₁ : a₁.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 a
  have hb₁ : b₁.IsHomogeneous 1 := homogeneousComponent_isHomogeneous 1 b
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ℂ := fun s t => if t = s then 1 else 0
  have heq : ∀ v : Fin m ⊕ Fin m → ℂ,
      ∑ i : Fin m, v (.inl i) * v (.inr i) = eval v a₁ * eval v b₁ := by
    intro v
    have h := congrArg (eval v) hcomp
    simpa [q, eval_sum, eval_mul, eval_X] using h
  let α := eval (e (.inl i₀)) a₁
  let β := eval (e (.inr i₀)) a₁
  let γ := eval (e (.inl i₁)) a₁
  let δ := eval (e (.inr i₁)) a₁
  let α' := eval (e (.inl i₀)) b₁
  let β' := eval (e (.inr i₀)) b₁
  let γ' := eval (e (.inl i₁)) b₁
  let δ' := eval (e (.inr i₁)) b₁
  have h1 : α * α' = 0 := by
    have h := (heq (e (.inl i₀))).symm
    simpa [e] using h
  have h2 : β * β' = 0 := by
    have h := (heq (e (.inr i₀))).symm
    simpa [e] using h
  have h3 : γ * γ' = 0 := by
    have h := (heq (e (.inl i₁))).symm
    simpa [e] using h
  have h4 : δ * δ' = 0 := by
    have h := (heq (e (.inr i₁))).symm
    simpa [e] using h
  have h5 : (α + β) * (α' + β') = 1 := by
    have h := (heq (e (.inl i₀) + e (.inr i₀))).symm
    rw [isHomogeneous_one_eval_add ha₁, isHomogeneous_one_eval_add hb₁] at h
    have hsum : ∑ i : Fin m, (e (.inl i₀) + e (.inr i₀)) (.inl i) *
        (e (.inl i₀) + e (.inr i₀)) (.inr i) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [e]
      · intro i _ hi; simp [e, hi]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    exact h.trans hsum
  have h6 : (γ + δ) * (γ' + δ') = 1 := by
    have h := (heq (e (.inl i₁) + e (.inr i₁))).symm
    rw [isHomogeneous_one_eval_add ha₁, isHomogeneous_one_eval_add hb₁] at h
    have hsum : ∑ i : Fin m, (e (.inl i₁) + e (.inr i₁)) (.inl i) *
        (e (.inl i₁) + e (.inr i₁)) (.inr i) = 1 := by
      rw [Finset.sum_eq_single i₁]
      · simp [e]
      · intro i _ hi; simp [e, hi]
      · intro hi; exact (hi (Finset.mem_univ i₁)).elim
    exact h.trans hsum
  have h7 : (α + γ) * (α' + γ') = 0 := by
    have h := (heq (e (.inl i₀) + e (.inl i₁))).symm
    rw [isHomogeneous_one_eval_add ha₁, isHomogeneous_one_eval_add hb₁] at h
    simpa [e] using h
  have h8 : (α + δ) * (α' + δ') = 0 := by
    have h := (heq (e (.inl i₀) + e (.inr i₁))).symm
    rw [isHomogeneous_one_eval_add ha₁, isHomogeneous_one_eval_add hb₁] at h
    have hsum : ∑ i : Fin m, (e (.inl i₀) + e (.inr i₁)) (.inl i) *
        (e (.inl i₀) + e (.inr i₁)) (.inr i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [e, hi01]
      · simp [e, hi]
    exact h.trans hsum
  have h9 : (β + γ) * (β' + γ') = 0 := by
    have h := (heq (e (.inr i₀) + e (.inl i₁))).symm
    rw [isHomogeneous_one_eval_add ha₁, isHomogeneous_one_eval_add hb₁] at h
    have hsum : ∑ i : Fin m, (e (.inr i₀) + e (.inl i₁)) (.inl i) *
        (e (.inr i₀) + e (.inl i₁)) (.inr i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi; simp [e, hi01]
      · simp [e, hi]
    exact h.trans hsum
  have h10 : (β + δ) * (β' + δ') = 0 := by
    have h := (heq (e (.inr i₀) + e (.inr i₁))).symm
    rw [isHomogeneous_one_eval_add ha₁, isHomogeneous_one_eval_add hb₁] at h
    simpa [e] using h
  rcases mul_eq_zero.mp h1 with hα | hα'
  · have hβα' : β * α' = 1 := by
      have : α * α' + α * β' + β * α' + β * β' = 1 := by linear_combination h5
      rw [hα, zero_mul, zero_mul, h2] at this
      simpa using this
    have hα'_nz : α' ≠ 0 := right_ne_zero_of_mul (by rw [hβα']; exact one_ne_zero)
    have hγ0 : γ = 0 := by
      have hγα' : γ * α' = 0 := by
        have : α * α' + α * γ' + γ * α' + γ * γ' = 0 := by linear_combination h7
        rw [hα, zero_mul, zero_mul, h3] at this
        simpa using this
      exact (mul_eq_zero.mp hγα').resolve_right hα'_nz
    have hδ0 : δ = 0 := by
      have hδα' : δ * α' = 0 := by
        have : α * α' + α * δ' + δ * α' + δ * δ' = 0 := by linear_combination h8
        rw [hα, zero_mul, zero_mul, h4] at this
        simpa using this
      exact (mul_eq_zero.mp hδα').resolve_right hα'_nz
    rw [hγ0, hδ0, add_zero, zero_mul] at h6
    exact zero_ne_one h6
  · have hαβ' : α * β' = 1 := by
      have : α * α' + α * β' + β * α' + β * β' = 1 := by linear_combination h5
      rw [hα', mul_zero, mul_zero, h2] at this
      simpa using this
    have hβ'_nz : β' ≠ 0 := right_ne_zero_of_mul (by rw [hαβ']; exact one_ne_zero)
    have hβ : β = 0 := (mul_eq_zero.mp h2).resolve_right hβ'_nz
    have hγ0 : γ = 0 := by
      have hγβ' : γ * β' = 0 := by
        have : β * β' + β * γ' + γ * β' + γ * γ' = 0 := by linear_combination h9
        rw [hβ, zero_mul, zero_mul, h3] at this
        simpa using this
      exact (mul_eq_zero.mp hγβ').resolve_right hβ'_nz
    have hδ0 : δ = 0 := by
      have hδβ' : δ * β' = 0 := by
        have : β * β' + β * δ' + δ * β' + δ * δ' = 0 := by linear_combination h10
        rw [hβ, zero_mul, zero_mul, h4] at this
        simpa using this
      exact (mul_eq_zero.mp hδβ').resolve_right hβ'_nz
    rw [hγ0, hδ0, add_zero, zero_mul] at h6
    exact zero_ne_one h6

private lemma not_scalarMod_of_deg_one {m : ℕ} {p u : Poly m}
    (hp2 : p.IsHomogeneous 2) (hp_irr : Irreducible p) (hu : u.totalDegree = 1) :
    ¬ scalarMod p u := by
  rintro ⟨k, hk⟩
  rw [mk_eq_mk_iff_exists_mul] at hk
  obtain ⟨t, ht⟩ := hk
  by_cases ht0 : t = 0
  · rw [ht0, mul_zero, sub_eq_zero] at ht
    have hdeg := congrArg totalDegree ht
    rw [hu, totalDegree_C] at hdeg
    omega
  · have hmul : (p * t).totalDegree = 2 + t.totalDegree := by
      rw [totalDegree_mul_of_isDomain hp_irr.ne_zero ht0, hp2.totalDegree hp_irr.ne_zero]
    have hsub : (u - C k).totalDegree ≤ 1 := by
      calc (u - C k).totalDegree ≤ max u.totalDegree (C k).totalDegree := totalDegree_sub_le u (C k)
        _ = 1 := by simp [hu, totalDegree_C]
    rw [ht, hmul] at hsub
    omega

end MO441028

theorem OMA.solution : type_of% @OMA.S_mo_441028.main := by
  intro m p
  refine ⟨MO441028.passes_iff_forall_not_failsAt p, ?_, ?_⟩
  · intro hm D hD hpD hp_irr
    by_contra hnp
    obtain ⟨a, b, ha, hb, hmem⟩ := MO441028.exists_deg_one_factors_of_not_passes hpD hp_irr hnp
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have hsub : (OMA.S_mo_441028.q m - a * b).totalDegree ≤ 2 := by
      calc (OMA.S_mo_441028.q m - a * b).totalDegree
          ≤ max (OMA.S_mo_441028.q m).totalDegree (a * b).totalDegree :=
              MO441028.totalDegree_sub_le _ _
        _ ≤ 2 := max_le (MO441028.isHomogeneous_q m).totalDegree_le
              ((MvPolynomial.totalDegree_mul a b).trans (by omega))
    have ht0 : t = 0 := by
      by_contra htnz
      have hmul : (p * t).totalDegree = D + t.totalDegree := by
        rw [MvPolynomial.totalDegree_mul_of_isDomain hp_irr.ne_zero htnz,
          hpD.totalDegree hp_irr.ne_zero]
      rw [ht, hmul] at hsub
      omega
    rw [ht0, mul_zero, sub_eq_zero] at ht
    exact MO441028.q_ne_mul_of_deg_one hm ha hb ht
  · intro hp2 hp_irr _
    constructor
    · intro hnp
      obtain ⟨a, b, ha, hb, hmem⟩ := MO441028.exists_deg_one_factors_of_not_passes hp2 hp_irr hnp
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨t, ht⟩ := hmem
      have hsub : (OMA.S_mo_441028.q m - a * b).totalDegree ≤ 2 := by
        calc (OMA.S_mo_441028.q m - a * b).totalDegree
            ≤ max (OMA.S_mo_441028.q m).totalDegree (a * b).totalDegree :=
                MO441028.totalDegree_sub_le _ _
          _ ≤ 2 := max_le (MO441028.isHomogeneous_q m).totalDegree_le
                ((MvPolynomial.totalDegree_mul a b).trans (by omega))
      have ht_deg : t.totalDegree = 0 := by
        by_cases htnz : t = 0
        · simp [htnz]
        · have hmul : (p * t).totalDegree = 2 + t.totalDegree := by
            rw [MvPolynomial.totalDegree_mul_of_isDomain hp_irr.ne_zero htnz,
              hp2.totalDegree hp_irr.ne_zero]
          rw [ht, hmul] at hsub
          omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ht_deg
      refine ⟨a, b, t.coeff 0, ha, hb, ?_⟩
      rw [ht_deg] at ht
      linear_combination ht
    · rintro ⟨a, b, c, ha, hb, heq⟩ hpass
      have hq : Ideal.Quotient.mk (Ideal.span {p}) (OMA.S_mo_441028.q m) =
          Ideal.Quotient.mk (Ideal.span {p}) a * Ideal.Quotient.mk (Ideal.span {p}) b := by
        rw [← map_mul, MO441028.mk_eq_mk_iff_exists_mul]
        refine ⟨MvPolynomial.C c, ?_⟩
        linear_combination heq
      rcases hpass a b hq with ha' | hb'
      · exact MO441028.not_scalarMod_of_deg_one hp2 hp_irr ha ha'
      · exact MO441028.not_scalarMod_of_deg_one hp2 hp_irr hb hb'
