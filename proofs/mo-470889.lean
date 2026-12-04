import OMAStatements.S_mo_470889
import Mathlib

open MvPolynomial

namespace OMA.P470889

variable {σ : Type*}

lemma sum_hc_le (φ : MvPolynomial σ ℂ) (a : ℕ) (h : φ.totalDegree ≤ a) :
    ∑ i ∈ Finset.range (a + 1), homogeneousComponent i φ = φ := by
  rw [← Finset.sum_subset (s₁ := Finset.range (φ.totalDegree + 1))
    (fun x hx => by simp at hx ⊢; omega)]
  · exact sum_homogeneousComponent φ
  · intro i _ hni
    apply homogeneousComponent_eq_zero
    simp at hni; omega

lemma hc_hom (φ : MvPolynomial σ ℂ) (k n : ℕ) (h : φ.IsHomogeneous n) :
    homogeneousComponent k φ = if k = n then φ else 0 :=
  homogeneousComponent_of_mem ((mem_homogeneousSubmodule n φ).2 h)

lemma hc_mul (φ ψ : MvPolynomial σ ℂ) (a b : ℕ) (ha : φ.totalDegree ≤ a)
    (hb : ψ.totalDegree ≤ b) :
    homogeneousComponent (a + b) (φ * ψ) = homogeneousComponent a φ * homogeneousComponent b ψ := by
  conv_lhs => rw [← sum_hc_le φ a ha, ← sum_hc_le ψ b hb]
  rw [Finset.sum_mul_sum, map_sum]
  simp_rw [map_sum]
  have key : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
      homogeneousComponent (a + b) (homogeneousComponent i φ * homogeneousComponent j ψ) =
        if i = a ∧ j = b then homogeneousComponent a φ * homogeneousComponent b ψ else 0 := by
    intro i hi j hj
    simp only [Finset.mem_range] at hi hj
    rw [hc_hom _ _ (i + j) ((homogeneousComponent_isHomogeneous i φ).mul
      (homogeneousComponent_isHomogeneous j ψ))]
    by_cases hij : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hij
      simp
    · rw [if_neg hij, if_neg]
      omega
  rw [Finset.sum_eq_single_of_mem a (by simp)]
  · rw [Finset.sum_eq_single_of_mem b (by simp)]
    · rw [key a (by simp) b (by simp)]; simp
    · intro j hj hjb
      rw [key a (by simp) j hj, if_neg (by tauto)]
  · intro i hi hia
    exact Finset.sum_eq_zero fun j hj => by rw [key i hi j hj, if_neg (by tauto)]

lemma hc_prod (s : Multiset (MvPolynomial σ ℂ)) (hs : ∀ q ∈ s, q.totalDegree ≤ 1) :
    homogeneousComponent (Multiset.card s) s.prod = (s.map (homogeneousComponent 1)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [homogeneousComponent_zero]
  | cons q t ih =>
    have hq := hs q (Multiset.mem_cons_self q t)
    have ht : ∀ r ∈ t, r.totalDegree ≤ 1 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have htd : t.prod.totalDegree ≤ Multiset.card t := by
      refine (totalDegree_multiset_prod t).trans ?_
      have := Multiset.sum_le_card_nsmul (t.map totalDegree) 1 (by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
        exact ht r hr)
      simpa using this
    rw [Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
      add_comm, hc_mul q t.prod 1 _ hq htd, ih ht]

lemma unit_eq_C {P : MvPolynomial σ ℂ} (h : IsUnit P) : ∃ c : ℂ, c ≠ 0 ∧ P = C c := by
  obtain ⟨r, hr, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 h
  exact ⟨r, hr.ne_zero, rfl⟩

lemma deg_unit {P : MvPolynomial σ ℂ} (h : IsUnit P) : P.totalDegree = 0 := by
  obtain ⟨c, _, rfl⟩ := unit_eq_C h
  simp

lemma irr_of_deg1 (L : MvPolynomial σ ℂ) (hL : L.totalDegree = 1) : Irreducible L := by
  refine ⟨fun hu => by rw [deg_unit hu] at hL; exact absurd hL (by norm_num), ?_⟩
  intro x y hxy
  have hx : x ≠ 0 := by rintro rfl; simp at hxy; subst hxy; simp at hL
  have hy : y ≠ 0 := by rintro rfl; simp at hxy; subst hxy; simp at hL
  have hd := totalDegree_mul_of_isDomain hx hy
  rw [← hxy, hL] at hd
  rcases Nat.eq_zero_or_pos x.totalDegree with h0 | h0
  · left
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0]
    exact isUnit_iff_eq_C_of_isReduced.2
      ⟨_, isUnit_iff_ne_zero.2 (fun hc => hx (by rw [h0, hc, map_zero])), rfl⟩
  · right
    have h1 : y.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h1
    rw [h1]
    exact isUnit_iff_eq_C_of_isReduced.2
      ⟨_, isUnit_iff_ne_zero.2 (fun hc => hy (by rw [h1, hc, map_zero])), rfl⟩

lemma hc1_ne (q : MvPolynomial σ ℂ) (hq : q.totalDegree = 1) : homogeneousComponent 1 q ≠ 0 := by
  intro h
  have e := sum_hc_le q 1 hq.le
  rw [Finset.sum_range_succ, h, add_zero, Finset.sum_range_one, homogeneousComponent_zero] at e
  rw [← e] at hq
  simp at hq

lemma build (t : Multiset (MvPolynomial σ ℂ)) (ht : ∀ q ∈ t, q ≠ 0 ∧ q.IsHomogeneous 1) :
    ∃ L : Fin (Multiset.card t) → MvPolynomial σ ℂ,
      (∀ i, L i ≠ 0 ∧ (L i).IsHomogeneous 1) ∧ t.prod = ∏ i, L i := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨Fin.elim0, fun i => Fin.elim0 i, (Fin.prod_univ_zero _).symm⟩
  | cons q t ih =>
    obtain ⟨L, hL, he⟩ := ih fun r hr => ht r (Multiset.mem_cons_of_mem hr)
    have hq := ht q (Multiset.mem_cons_self q t)
    rw [Multiset.card_cons]
    refine ⟨Fin.cons q L, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hq
      · simpa using hL j
    · rw [Fin.prod_cons, Multiset.prod_cons, he]

theorem solution : type_of% @OMA.S_mo_470889.main := by
  intro m n p hp hhom
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hdeg : ∀ i, (L i).totalDegree = 1 := fun i => (hL i).2.totalDegree (hL i).1
    refine ⟨fun hn => by subst hn; simp, fun q hq => ?_⟩
    have hqp := UniqueFactorizationMonoid.prime_of_factor q hq
    have hdvd := UniqueFactorizationMonoid.dvd_of_mem_factors hq
    obtain ⟨i, _, hi⟩ := (hqp.dvd_finsetProd_iff _).1 hdvd
    obtain ⟨u, hu⟩ := (hqp.irreducible.associated_of_dvd (irr_of_deg1 _ (hdeg i)) hi)
    have hq0 : q ≠ 0 := hqp.ne_zero
    have := totalDegree_mul_of_isDomain hq0 u.ne_zero
    rw [hu, hdeg i, deg_unit u.isUnit, add_zero] at this
    exact this.symm
  · rintro ⟨h0, hdeg⟩
    set s := UniqueFactorizationMonoid.factors p with hs
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hp
    obtain ⟨c, hc, hcu⟩ := unit_eq_C u.isUnit
    rw [hcu] at hu
    have hs1 : ∀ q ∈ s, q.totalDegree ≤ 1 := fun q hq => (hdeg q hq).le
    have hprod := hc_prod s hs1
    have hne : (s.map (homogeneousComponent 1)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0' => ?_
      obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.1 h0'
      exact hc1_ne q (hdeg q hq) hq0
    have hpc : homogeneousComponent (Multiset.card s) p =
        C c * (s.map (homogeneousComponent 1)).prod := by
      rw [← hu, mul_comm, homogeneousComponent_C_mul, hprod]
    have hcard : Multiset.card s = n := by
      by_contra hne'
      rw [hc_hom p _ n hhom, if_neg hne'] at hpc
      exact mul_ne_zero (by simpa using hc) hne hpc.symm
    have hpe : p = C c * (s.map (homogeneousComponent 1)).prod := by
      rw [← hpc, hc_hom p _ n hhom, if_pos hcard]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [h0 rfl]⟩
    · obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.1 (hcard ▸ hn)
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hq
      set t' := (C c * homogeneousComponent 1 q) ::ₘ t.map (homogeneousComponent 1) with ht'
      have hall : ∀ r ∈ t', r ≠ 0 ∧ r.IsHomogeneous 1 := by
        intro r hr
        rw [ht', Multiset.mem_cons] at hr
        rcases hr with rfl | hr
        · exact ⟨mul_ne_zero (by simpa using hc) (hc1_ne q (hdeg q hq)),
            (homogeneousComponent_isHomogeneous 1 q).C_mul c⟩
        · obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hr
          have : r' ∈ s := by rw [ht]; exact Multiset.mem_cons_of_mem hr'
          exact ⟨hc1_ne r' (hdeg r' this), homogeneousComponent_isHomogeneous 1 r'⟩
      have hcard' : Multiset.card t' = n := by
        rw [← hcard, ht', ht]; simp
      obtain ⟨L, hL, hLe⟩ := build t' hall
      subst hcard'
      refine ⟨L, hL, ?_⟩
      rw [← hLe, hpe, ht', ht, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
        mul_assoc]

end OMA.P470889

theorem OMA.solution : type_of% @OMA.S_mo_470889.main := OMA.P470889.solution
