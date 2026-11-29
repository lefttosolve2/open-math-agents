import OMAStatements.S_arxiv_2403_20111
import Mathlib

-- Credit: @xor2k
-- Proof of Theorem 1.5 (gap theorem for integral Laurent polynomials), arXiv:2403.20111.

open scoped BigOperators
open OMA.S_arxiv_2403_20111

namespace OMA.P_arxiv_2403_20111

private def natToIntHom (d : ℕ) : (Fin d →₀ ℕ) →+ Exponent d where
  toFun m i := (m i : ℤ)
  map_zero' := by ext i; simp
  map_add' m₁ m₂ := by ext i; simp

private lemma natToIntHom_injective (d : ℕ) : Function.Injective (natToIntHom d) := by
  intro m₁ m₂ h
  ext i
  exact Int.ofNat.inj (congr_fun h i)

private noncomputable def toLaurent (d : ℕ) : MvPolynomial (Fin d) ℤ →+* Laurent d :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (natToIntHom d)

private lemma toLaurent_injective (d : ℕ) : Function.Injective (toLaurent d) := by
  intro p q h
  exact AddMonoidAlgebra.mapDomain_injective (natToIntHom_injective d) h

private lemma isUnit_single_one {d : ℕ} (e : Exponent d) :
    IsUnit (AddMonoidAlgebra.single e (1 : ℤ) : Laurent d) := by
  refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-e) (1 : ℤ), ?_⟩
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
  rfl

private noncomputable def allX (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun _ => 1)) 1

private lemma toLaurent_allX_pow (d k : ℕ) :
    toLaurent d (allX d ^ k) = AddMonoidAlgebra.single (fun _ => (k : ℤ)) (1 : ℤ) := by
  rw [map_pow]
  have h1 : toLaurent d (allX d) = AddMonoidAlgebra.single (fun _ => (1 : ℤ)) (1 : ℤ) := by
    change AddMonoidAlgebra.mapDomain (natToIntHom d) (AddMonoidAlgebra.single _ (1 : ℤ)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
  rw [h1]
  induction k with
  | zero =>
    rw [pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1

private lemma exists_shift_toLaurent {d : ℕ} (f : Laurent d) :
    ∃ (k : ℕ) (P : MvPolynomial (Fin d) ℤ),
      AddMonoidAlgebra.single (fun _ => (k : ℤ)) (1 : ℤ) * f = toLaurent d P := by
  classical
  let k : ℕ := f.coeff.support.sup fun a => Finset.univ.sup fun i : Fin d => (a i).natAbs
  have hk : ∀ a ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ (k : ℤ) + a i := by
    intro a ha i
    have h1 : (a i).natAbs ≤ k := by
      calc (a i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (a j).natAbs) :=
            Finset.le_sup (f := fun j : Fin d => (a j).natAbs) (Finset.mem_univ i)
        _ ≤ k := Finset.le_sup (f := fun x => Finset.univ.sup fun j : Fin d => (x j).natAbs) ha
    omega
  let shift : Exponent d := fun _ => (k : ℤ)
  let P : MvPolynomial (Fin d) ℤ :=
    ∑ a ∈ f.coeff.support, MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i => ((k : ℤ) + a i).toNat) (f.coeff a)
  refine ⟨k, P, ?_⟩
  have hf_sum : f = ∑ a ∈ f.coeff.support, AddMonoidAlgebra.single a (f.coeff a) := by
    ext x
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    by_cases hx : x ∈ f.coeff.support
    · rw [Finset.sum_eq_single x]
      · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      · intro a _ hax
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hax]
      · intro hnot; exact absurd hx hnot
    · have h0 : f.coeff x = 0 := by simpa [Finsupp.mem_support_iff] using hx
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have hax : a ≠ x := fun heq => hx (heq ▸ ha)
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hax]
  have hg : AddMonoidAlgebra.single shift (1 : ℤ) * f =
      ∑ a ∈ f.coeff.support, AddMonoidAlgebra.single (shift + a) (f.coeff a) := by
    conv_lhs => rw [hf_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hg, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  change AddMonoidAlgebra.single (shift + a) (f.coeff a) =
    AddMonoidAlgebra.mapDomain (natToIntHom d) (AddMonoidAlgebra.single _ (f.coeff a))
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext i
  simp [natToIntHom, shift, Int.toNat_of_nonneg (hk a ha i)]

private lemma prime_toLaurent_of_prime {d : ℕ} {q : MvPolynomial (Fin d) ℤ}
    (hq : Prime q) (hnu : ¬ IsUnit (toLaurent d q)) :
    Prime (toLaurent d q) := by
  refine ⟨?_, hnu, ?_⟩
  · intro h0
    apply hq.ne_zero
    exact toLaurent_injective d (by simpa using h0)
  · intro a b ⟨c, hc⟩
    obtain ⟨ka, A, hA⟩ := exists_shift_toLaurent a
    obtain ⟨kb, B, hB⟩ := exists_shift_toLaurent b
    obtain ⟨kc, C, hC⟩ := exists_shift_toLaurent c
    have hmul : toLaurent d (allX d ^ (ka + kb) * (q * C)) =
        toLaurent d (allX d ^ kc * (A * B)) := by
      simp only [map_mul, toLaurent_allX_pow]
      rw [← hA, ← hB, ← hC]
      have h1 : (AddMonoidAlgebra.single (fun _ : Fin d => ((ka + kb : ℕ) : ℤ)) (1 : ℤ) : Laurent d) =
          AddMonoidAlgebra.single (fun _ => (ka : ℤ)) 1 *
            AddMonoidAlgebra.single (fun _ => (kb : ℤ)) 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1
      rw [h1]
      calc AddMonoidAlgebra.single (fun _ => (ka : ℤ)) (1 : ℤ) *
              AddMonoidAlgebra.single (fun _ => (kb : ℤ)) 1 *
              (toLaurent d q * (AddMonoidAlgebra.single (fun _ => (kc : ℤ)) 1 * c))
          = AddMonoidAlgebra.single (fun _ => (kc : ℤ)) 1 *
              (AddMonoidAlgebra.single (fun _ => (ka : ℤ)) 1 *
                AddMonoidAlgebra.single (fun _ => (kb : ℤ)) 1 * (toLaurent d q * c)) := by ring
        _ = AddMonoidAlgebra.single (fun _ => (kc : ℤ)) 1 *
              (AddMonoidAlgebra.single (fun _ => (ka : ℤ)) 1 *
                AddMonoidAlgebra.single (fun _ => (kb : ℤ)) 1 * (a * b)) := by rw [← hc]
        _ = AddMonoidAlgebra.single (fun _ => (kc : ℤ)) 1 *
              (AddMonoidAlgebra.single (fun _ => (ka : ℤ)) 1 * a *
                (AddMonoidAlgebra.single (fun _ => (kb : ℤ)) 1 * b)) := by ring
    have heq : allX d ^ (ka + kb) * (q * C) = allX d ^ kc * (A * B) :=
      toLaurent_injective d hmul
    have hdvd1 : q ∣ allX d ^ kc * (A * B) := ⟨allX d ^ (ka + kb) * C, by rw [← heq]; ring⟩
    have hndvd_allX : ¬ q ∣ allX d := by
      rintro ⟨r, hr⟩
      apply hnu
      have hunit : IsUnit (toLaurent d (allX d)) := by
        have hpow := toLaurent_allX_pow d 1
        rw [pow_one] at hpow
        rw [hpow]
        exact isUnit_single_one _
      have : toLaurent d (allX d) = toLaurent d q * toLaurent d r := by rw [hr, map_mul]
      rw [this] at hunit
      exact isUnit_of_mul_isUnit_left hunit
    have hndvd_pow : ¬ q ∣ allX d ^ kc := fun h => hndvd_allX (hq.dvd_of_dvd_pow h)
    have hdvdAB : q ∣ A * B := (hq.dvd_or_dvd hdvd1).resolve_left hndvd_pow
    rcases hq.dvd_or_dvd hdvdAB with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      have h1 : toLaurent d q ∣ AddMonoidAlgebra.single (fun _ => (ka : ℤ)) (1 : ℤ) * a := by
        rw [hA, hr, map_mul]
        exact dvd_mul_right _ _
      exact ((isUnit_single_one (d := d) (fun _ => (ka : ℤ))).dvd_mul_left).mp h1
    · right
      have h1 : toLaurent d q ∣ AddMonoidAlgebra.single (fun _ => (kb : ℤ)) (1 : ℤ) * b := by
        rw [hB, hr, map_mul]
        exact dvd_mul_right _ _
      exact ((isUnit_single_one (d := d) (fun _ => (kb : ℤ))).dvd_mul_left).mp h1

private lemma irreducible_of_associated_multiset_prod {R : Type*} [CommMonoidWithZero R]
    {x : R} (hx : Irreducible x) :
    ∀ (s : Multiset R), Associated s.prod x → ∃ y ∈ s, Associated y x := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro hassoc
    exfalso
    rw [Multiset.prod_zero] at hassoc
    exact hx.not_isUnit (hassoc.isUnit_iff.mp isUnit_one)
  | cons a t ih =>
    intro hassoc
    rw [Multiset.prod_cons] at hassoc
    rcases hassoc with ⟨u, hu⟩
    have hirr_prod : Irreducible (a * t.prod) := by
      have : Associated (a * t.prod) x := ⟨u, hu⟩
      exact (this.irreducible_iff).mpr hx
    rcases hirr_prod.isUnit_or_isUnit rfl with ha | ht
    · have hassoc_t : Associated t.prod x := by
        rcases ha with ⟨ua, hua⟩
        refine ⟨ua * u, ?_⟩
        calc t.prod * ↑(ua * u) = (↑ua * t.prod) * ↑u := by simp [mul_assoc, mul_left_comm]
          _ = (a * t.prod) * ↑u := by rw [hua]
          _ = x := hu
      obtain ⟨y, hy, hyx⟩ := ih hassoc_t
      exact ⟨y, Multiset.mem_cons_of_mem hy, hyx⟩
    · refine ⟨a, Multiset.mem_cons_self a t, ?_⟩
      rcases ht with ⟨ut, hut⟩
      refine ⟨ut * u, ?_⟩
      calc a * ↑(ut * u) = (a * ↑ut) * ↑u := by simp [mul_assoc]
        _ = (a * t.prod) * ↑u := by rw [hut]
        _ = x := hu

private lemma prime_of_irreducible_laurent {d : ℕ} {f : Laurent d} (hf : Irreducible f) :
    Prime f := by
  obtain ⟨k, P, hP⟩ := exists_shift_toLaurent f
  have hfP : Associated (toLaurent d P) f := by
    rw [← hP]
    exact associated_unit_mul_left f _ (isUnit_single_one _)
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hfP
    exact hf.ne_zero (hfP.eq_zero_iff.mp rfl)
  obtain ⟨F, hFprime, hFassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hPne
  have hFmap' : Associated (F.map (toLaurent d)).prod (toLaurent d P) := by
    rw [← map_multiset_prod]
    exact hFassoc.map (toLaurent d).toMonoidHom
  have hFmap : Associated (F.map (toLaurent d)).prod f := hFmap'.trans hfP
  obtain ⟨y, hy_mem, hyf⟩ := irreducible_of_associated_multiset_prod hf _ hFmap
  rcases Multiset.mem_map.mp hy_mem with ⟨q, hqF, rfl⟩
  have hnu : ¬ IsUnit (toLaurent d q) := fun hu => hf.not_isUnit (hyf.isUnit_iff.mp hu)
  have hprime_q : Prime (toLaurent d q) := prime_toLaurent_of_prime (hFprime q hqF) hnu
  exact hyf.prime hprime_q

private noncomputable def conv {d : ℕ} (p : Laurent d) (g : Exponent d → ℝ) (a : Exponent d) : ℝ :=
  ∑ b ∈ p.coeff.support, (p.coeff b : ℝ) * g (a - b)

private lemma conv_eq_sum_of_subset {d : ℕ} (p : Laurent d) (g : Exponent d → ℝ)
    (a : Exponent d) {F : Finset (Exponent d)} (hF : p.coeff.support ⊆ F) :
    conv p g a = ∑ b ∈ F, (p.coeff b : ℝ) * g (a - b) := by
  unfold conv
  refine Finset.sum_subset hF fun b _ hb => ?_
  have h0 : p.coeff b = 0 := by simpa [Finsupp.mem_support_iff] using hb
  simp [h0]

private lemma conv_add {d : ℕ} (p q : Laurent d) (g : Exponent d → ℝ) (a : Exponent d) :
    conv (p + q) g a = conv p g a + conv q g a := by
  classical
  let F := p.coeff.support ∪ q.coeff.support
  have hpq : (p + q).coeff.support ⊆ F := by
    intro b hb
    simp only [F, Finset.mem_union, Finsupp.mem_support_iff] at hb ⊢
    by_contra h
    push Not at h
    apply hb
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h.1, h.2, add_zero]
  rw [conv_eq_sum_of_subset (p + q) g a hpq,
      conv_eq_sum_of_subset p g a Finset.subset_union_left,
      conv_eq_sum_of_subset q g a Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  push_cast
  ring

private lemma coeff_mul_eq_sum {d : ℕ} (p q : Laurent d) (a : Exponent d) :
    ((p * q).coeff a : ℝ) = ∑ b ∈ p.coeff.support, (p.coeff b : ℝ) * (q.coeff (a - b) : ℝ) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum]
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.sum]
  push_cast
  by_cases hmem : a - b ∈ q.coeff.support
  · rw [Finset.sum_eq_single (a - b)]
    · simp
    · intro c _ hne
      have hne' : b + c ≠ a := fun heq => hne (eq_sub_of_add_eq' heq)
      simp [hne']
    · intro hnot
      exact absurd hmem hnot
  · have hq0 : q.coeff (a - b) = 0 := by simpa [Finsupp.mem_support_iff] using hmem
    rw [hq0]
    simp only [Int.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne' : b + c ≠ a := by
      intro heq
      apply hmem
      have : c = a - b := eq_sub_of_add_eq' heq
      rwa [← this]
    simp [hne']

private lemma conv_mul {d : ℕ} (p q : Laurent d) (g : Exponent d → ℝ) (a : Exponent d) :
    conv (p * q) g a = ∑ b ∈ p.coeff.support, (p.coeff b : ℝ) * conv q g (a - b) := by
  classical
  let F : Finset (Exponent d) := p.coeff.support.biUnion fun b => q.coeff.support.image fun c => b + c
  have hsub : (p * q).coeff.support ⊆ F := by
    intro x hx
    have hne : (p * q).coeff x ≠ 0 := Finsupp.mem_support_iff.mp hx
    have hmul := coeff_mul_eq_sum p q x
    have hneR : ((p * q).coeff x : ℝ) ≠ 0 := by exact_mod_cast hne
    rw [hmul] at hneR
    obtain ⟨b, hb, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hneR
    have hqne : q.coeff (x - b) ≠ 0 := by
      intro h0
      apply hterm
      simp [h0]
    exact Finset.mem_biUnion.mpr ⟨b, hb,
      Finset.mem_image.mpr ⟨x - b, Finsupp.mem_support_iff.mpr hqne, add_sub_cancel b x⟩⟩
  rw [conv_eq_sum_of_subset (p * q) g a hsub]
  simp_rw [coeff_mul_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  unfold conv
  have h1 : ∑ x ∈ F, (p.coeff b : ℝ) * (q.coeff (x - b) : ℝ) * g (a - x) =
      (p.coeff b : ℝ) * ∑ x ∈ F, (q.coeff (x - b) : ℝ) * g (a - x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  congr 1
  have hsub2 : q.coeff.support.image (fun c => b + c) ⊆ F := fun x hx =>
    Finset.mem_biUnion.mpr ⟨b, hb, hx⟩
  rw [← Finset.sum_subset hsub2]
  · rw [Finset.sum_image (by intro c₁ _ c₂ _ h; exact add_left_cancel h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc1 : b + c - b = c := add_sub_cancel_left b c
    have hc2 : a - (b + c) = a - b - c := by ext i; dsimp; ring
    rw [hc1, hc2]
  · intro x _ hx
    have hq0 : q.coeff (x - b) = 0 := by
      by_contra hne
      apply hx
      exact Finset.mem_image.mpr ⟨x - b, Finsupp.mem_support_iff.mpr hne, add_sub_cancel b x⟩
    simp [hq0]

private lemma exists_tail_bound {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hsum : Summable w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀ : Finset α, ∀ F : Finset α, Disjoint F F₀ → ∑ a ∈ F, w a < ε := by
  classical
  have hhas : HasSum w (∑' a, w a) := hsum.hasSum
  have hlt : ∑' a, w a - ε < ∑' a, w a := by linarith
  have hev : ∀ᶠ F : Finset α in Filter.atTop, ∑' a, w a - ε < ∑ a ∈ F, w a :=
    hhas.eventually (Ioi_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨F₀, hF₀⟩ := hev
  have hF₀_val : ∑' a, w a - ε < ∑ a ∈ F₀, w a := hF₀ F₀ Finset.Subset.rfl
  refine ⟨F₀, fun F hdisj => ?_⟩
  have hunion : ∑ a ∈ F ∪ F₀, w a = ∑ a ∈ F, w a + ∑ a ∈ F₀, w a :=
    Finset.sum_union hdisj
  have hle : ∑ a ∈ F ∪ F₀, w a ≤ ∑' a, w a :=
    hsum.sum_le_tsum (F ∪ F₀) (fun a _ => hw a)
  linarith

theorem gap_theorem : type_of% @OMA.S_arxiv_2403_20111.main := by
  classical
  intro d hd f hf hqi H hH
  rcases hqi with ⟨g, h, hg_sum, hndvd, hconv⟩
  let Sf : ℝ := ∑ b ∈ f.coeff.support, |(f.coeff b : ℝ)|
  have hSf_nonneg : 0 ≤ Sf := Finset.sum_nonneg fun b _ => abs_nonneg _
  have hden_pos : 0 < (H : ℝ) * (Sf + 1) := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    positivity
  have hε_pos : 0 < 1 / ((H : ℝ) * (Sf + 1)) := one_div_pos.mpr hden_pos
  obtain ⟨F₀, hF₀⟩ := exists_tail_bound (fun a => abs_nonneg (g a)) hg_sum hε_pos
  let R : ℕ := F₀.sup (fun c => Finset.univ.sup fun i : Fin d => (c i).natAbs) + 1
  refine ⟨2 * R + 1, by omega, ?_⟩
  intro S T _ _ hsep p q hp hq hdvd
  rcases hdvd with ⟨r, hr⟩
  let A : Set (Exponent d) := {a | ∃ s ∈ S, ∀ i : Fin d, (a i - s i).natAbs < R}
  let hr_prod : Laurent d := h * r
  let u₁ : Laurent d :=
    ∑ a ∈ hr_prod.coeff.support,
      if a ∈ A then AddMonoidAlgebra.single a (hr_prod.coeff a) else 0
  have hu₁_coeff : ∀ a : Exponent d, u₁.coeff a = if a ∈ A then hr_prod.coeff a else 0 := by
    intro a
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    by_cases hmem : a ∈ hr_prod.coeff.support
    · rw [Finset.sum_eq_single a]
      · split_ifs <;> simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      · intro x _ hxa
        split_ifs
        · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hxa]
        · simp
      · intro hnot
        exact absurd hmem hnot
    · have h0 : hr_prod.coeff a = 0 := by simpa [Finsupp.mem_support_iff] using hmem
      rw [h0]
      have hzero : (if a ∈ A then (0 : ℤ) else 0) = 0 := by split_ifs <;> rfl
      rw [hzero]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxa : x ≠ a := fun heq => hmem (heq ▸ hx)
      split_ifs
      · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hxa]
      · simp
  have hconv_fg : ∀ a : Exponent d, conv f g a = (h.coeff a : ℝ) := hconv
  have hconv_pq : ∀ a : Exponent d, conv p g a + conv q g a = (hr_prod.coeff a : ℝ) := by
    intro a
    rw [← conv_add, hr, mul_comm, conv_mul]
    simp_rw [hconv_fg]
    rw [← coeff_mul_eq_sum]
    simp [hr_prod, mul_comm]
  have h_not_mem_F₀ : ∀ c : Exponent d, (∃ i : Fin d, R ≤ (c i).natAbs) → c ∉ F₀ := by
    intro c ⟨i, hi⟩ hcF
    have hle : (c i).natAbs ≤ F₀.sup (fun x => Finset.univ.sup fun j : Fin d => (x j).natAbs) := by
      calc (c i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (c j).natAbs) :=
            Finset.le_sup (f := fun j : Fin d => (c j).natAbs) (Finset.mem_univ i)
        _ ≤ _ := Finset.le_sup (f := fun x => Finset.univ.sup fun j : Fin d => (x j).natAbs) hcF
    omega
  have hbound_tail : ∀ (u : Laurent d) (a : Exponent d),
      (∀ b ∈ u.coeff.support, (u.coeff b).natAbs ≤ H) →
      (∀ b ∈ u.coeff.support, a - b ∉ F₀) →
      |conv u g a| < 1 / (Sf + 1) := by
    intro u a huH huF
    have h1 : |conv u g a| ≤ ∑ b ∈ u.coeff.support, |(u.coeff b : ℝ) * g (a - b)| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ b ∈ u.coeff.support, |(u.coeff b : ℝ) * g (a - b)| ≤
        (H : ℝ) * ∑ b ∈ u.coeff.support, |g (a - b)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [abs_mul]
      have hHle : |(u.coeff b : ℝ)| ≤ (H : ℝ) := by
        have hnat : ((u.coeff b).natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast huH b hb
        have habs : |(u.coeff b : ℝ)| = ((u.coeff b).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          simp
        linarith
      exact mul_le_mul_of_nonneg_right hHle (abs_nonneg _)
    have hinj : Set.InjOn (fun b : Exponent d => a - b) (u.coeff.support : Set (Exponent d)) := by
      intro b₁ _ b₂ _ heq
      exact sub_right_injective heq
    have hdisj : Disjoint (u.coeff.support.image fun b => a - b) F₀ := by
      rw [Finset.disjoint_left]
      intro c hc hcF
      rcases Finset.mem_image.mp hc with ⟨b, hb, rfl⟩
      exact huF b hb hcF
    have hsum_eq : ∑ c ∈ u.coeff.support.image (fun b => a - b), |g c| =
        ∑ b ∈ u.coeff.support, |g (a - b)| :=
      Finset.sum_image hinj
    have hsum_lt : ∑ b ∈ u.coeff.support, |g (a - b)| < 1 / ((H : ℝ) * (Sf + 1)) := by
      rw [← hsum_eq]
      exact hF₀ _ hdisj
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have h3 : (H : ℝ) * ∑ b ∈ u.coeff.support, |g (a - b)| <
        (H : ℝ) * (1 / ((H : ℝ) * (Sf + 1))) :=
      mul_lt_mul_of_pos_left hsum_lt hH_pos
    have h4 : (H : ℝ) * (1 / ((H : ℝ) * (Sf + 1))) = 1 / (Sf + 1) := by
      field_simp
    linarith
  have hdiff_bound : ∀ a : Exponent d, |conv p g a - (u₁.coeff a : ℝ)| < 1 / (Sf + 1) := by
    intro a
    rw [hu₁_coeff a]
    by_cases ha : a ∈ A
    · rw [if_pos ha]
      have heq : conv p g a - (hr_prod.coeff a : ℝ) = -conv q g a := by
        linarith [hconv_pq a]
      rw [heq, abs_neg]
      refine hbound_tail q a (fun b _ => hq.2 b) (fun b hb => ?_)
      have hbT : b ∈ T := hq.1 hb
      rcases ha with ⟨s, hsS, hsR⟩
      obtain ⟨i, hiM⟩ := hsep s hsS b hbT
      apply h_not_mem_F₀
      refine ⟨i, ?_⟩
      have hsi := hsR i
      have htri : (s i - b i).natAbs ≤ (a i - s i).natAbs + (a i - b i).natAbs := by
        have h1 : s i - b i = -(a i - s i) + (a i - b i) := by ring
        calc (s i - b i).natAbs
            = (-(a i - s i) + (a i - b i)).natAbs := by rw [h1]
          _ ≤ (-(a i - s i)).natAbs + (a i - b i).natAbs := Int.natAbs_add_le _ _
          _ = (a i - s i).natAbs + (a i - b i).natAbs := by rw [Int.natAbs_neg]
      change R ≤ (a i - b i).natAbs
      omega
    · rw [if_neg ha, Int.cast_zero, sub_zero]
      refine hbound_tail p a (fun b _ => hp.2 b) (fun b hb => ?_)
      have hbS : b ∈ S := hp.1 hb
      have hnot : ¬ ∀ i : Fin d, (a i - b i).natAbs < R := fun hall => ha ⟨b, hbS, hall⟩
      push Not at hnot
      exact h_not_mem_F₀ (a - b) hnot
  have hph_eq : p * h = f * u₁ := by
    ext a
    have hreal : (((p * h - f * u₁).coeff a : ℤ) : ℝ) =
        ∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * (conv p g (a - b) - (u₁.coeff (a - b) : ℝ)) := by
      have hsub : ((p * h - f * u₁).coeff a : ℝ) =
          ((p * h).coeff a : ℝ) - ((f * u₁).coeff a : ℝ) := by
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        push_cast
        rfl
      rw [hsub]
      have hph : ((p * h).coeff a : ℝ) =
          ∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * conv p g (a - b) := by
        have h1 : ∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * conv p g (a - b) =
            conv (f * p) g a := (conv_mul f p g a).symm
        rw [h1, mul_comm f p, conv_mul p f g a]
        simp_rw [hconv_fg]
        rw [← coeff_mul_eq_sum]
      rw [hph, coeff_mul_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    have habs_lt : |(((p * h - f * u₁).coeff a : ℤ) : ℝ)| < 1 := by
      rw [hreal]
      have h1 : |∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * (conv p g (a - b) - (u₁.coeff (a - b) : ℝ))| ≤
          ∑ b ∈ f.coeff.support, |(f.coeff b : ℝ) * (conv p g (a - b) - (u₁.coeff (a - b) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ b ∈ f.coeff.support, |(f.coeff b : ℝ) * (conv p g (a - b) - (u₁.coeff (a - b) : ℝ))| ≤
          ∑ b ∈ f.coeff.support, |(f.coeff b : ℝ)| * (1 / (Sf + 1)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (le_of_lt (hdiff_bound (a - b))) (abs_nonneg _)
      rw [← Finset.sum_mul] at h2
      have h3 : Sf * (1 / (Sf + 1)) < 1 := by
        have hpos : 0 < Sf + 1 := by linarith
        rw [mul_one_div, div_lt_one hpos]
        linarith
      linarith
    have hint0 : (p * h - f * u₁).coeff a = 0 := by
      by_contra hne
      have hge1 : (1 : ℝ) ≤ |(((p * h - f * u₁).coeff a : ℤ) : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(p * h - f * u₁).coeff a| := Int.one_le_abs hne
        exact_mod_cast h1
      linarith
    have hsub0 : (p * h).coeff a - (f * u₁).coeff a = 0 := by
      simpa [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] using hint0
    exact sub_eq_zero.mp hsub0
  have hdvd_ph : f ∣ p * h := ⟨u₁, hph_eq⟩
  have hprime : Prime f := prime_of_irreducible_laurent hf
  have hdvd_p : f ∣ p := (hprime.dvd_or_dvd hdvd_ph).resolve_right hndvd
  have hdvd_q : f ∣ q := by
    have h1 : f ∣ (p + q) - p := dvd_sub ⟨r, hr⟩ hdvd_p
    simpa using h1
  exact ⟨hdvd_p, hdvd_q⟩

end OMA.P_arxiv_2403_20111

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_20111.main :=
  OMA.P_arxiv_2403_20111.gap_theorem
