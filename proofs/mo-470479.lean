import OMAStatements.S_mo_470479

namespace OMA

open OMA.S_mo_470479

private lemma part1_nodal {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ t : K, nodalCubic K (nodalNorm t)) ∧
    (∀ p : K × K, nodalCubic K p → p ≠ (0, 0) → ∃! t : K, nodalNorm t = p) ∧
    (∀ t : K, nodalNorm t = (0, 0) ↔ t = 1 ∨ t = -1) ∧
    (1 : K) ≠ -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    unfold nodalCubic nodalNorm
    dsimp only
    ring
  · rintro ⟨x, y⟩ hcub hne
    have hx : x ≠ 0 := by
      intro hx0
      apply hne
      have hy2 : y ^ 2 = 0 := by
        unfold nodalCubic at hcub
        dsimp only at hcub
        rw [hx0] at hcub
        simpa using hcub
      have hy0 : y = 0 := mul_self_eq_zero.mp (by simpa [sq] using hy2)
      exact Prod.ext hx0 hy0
    refine ⟨y / x, ?_, ?_⟩
    · unfold nodalNorm
      have hsq : (y / x) ^ 2 - 1 = x := by
        rw [div_pow, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 hx)]
        unfold nodalCubic at hcub
        dsimp only at hcub
        calc y ^ 2 = x ^ 2 * (x + 1) := hcub
          _ = (x + 1) * x ^ 2 := by ring
      refine Prod.ext hsq ?_
      rw [hsq, div_mul_cancel₀ y hx]
    · intro t ht
      unfold nodalNorm at ht
      have ht1 : t ^ 2 - 1 = x := congrArg Prod.fst ht
      have ht2 : t * (t ^ 2 - 1) = y := congrArg Prod.snd ht
      rw [ht1] at ht2
      exact (eq_div_iff hx).mpr ht2
  · intro t
    unfold nodalNorm
    constructor
    · intro ht
      have ht1 : t ^ 2 - 1 = 0 := congrArg Prod.fst ht
      have hfac : (t - 1) * (t + 1) = 0 := by
        calc (t - 1) * (t + 1) = t ^ 2 - 1 := by ring
          _ = 0 := ht1
      rcases mul_eq_zero.mp hfac with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    · rintro (rfl | rfl)
      · exact Prod.ext (by ring) (by ring)
      · exact Prod.ext (by ring) (by ring)
  · intro h1
    apply h2
    calc (2 : K) = 1 + 1 := by ring
      _ = 1 + (-1) := by nth_rw 2 [h1]
      _ = 0 := by ring

private lemma exists_separating_pairs {k B Ω : Type*} [Field k] [Infinite k]
    [CommRing B] [Field Ω] (sB : k →+* B) (sΩ : k →+* Ω)
    (P : Finset ((B →+* Ω) × (B →+* Ω)))
    (hP : ∀ p ∈ P, p.1.comp sB = sΩ ∧ p.2.comp sB = sΩ ∧ p.1 ≠ p.2) :
    ∃ b : B, ∀ p ∈ P, p.1 b ≠ p.2 b := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert q P hq ih =>
    have hq' := hP q (Finset.mem_insert_self q P)
    obtain ⟨b, hb⟩ := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
    obtain ⟨c, hc⟩ : ∃ c : B, q.1 c ≠ q.2 c := by
      by_contra hall
      push Not at hall
      exact hq'.2.2 (RingHom.ext hall)
    let bad : (B →+* Ω) × (B →+* Ω) → k := fun p =>
      if h : ∃ t : k, p.1 (b + sB t * c) = p.2 (b + sB t * c) then Classical.choose h else 0
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert q P).image bad)
    refine ⟨b + sB t * c, ?_⟩
    intro p hp heq
    have hp' := hP p hp
    have hlin : ∀ u : k, p.1 (b + sB u * c) = p.2 (b + sB u * c) →
        sΩ u * (p.1 c - p.2 c) = p.2 b - p.1 b := by
      intro u hu
      have h1 : p.1 (sB u) = sΩ u := by
        have := RingHom.congr_fun hp'.1 u; simpa using this
      have h2 : p.2 (sB u) = sΩ u := by
        have := RingHom.congr_fun hp'.2.1 u; simpa using this
      rw [map_add, map_mul, h1, map_add, map_mul, h2] at hu
      calc sΩ u * (p.1 c - p.2 c)
          = (p.1 b + sΩ u * p.1 c) - (p.1 b + sΩ u * p.2 c) := by ring
        _ = (p.2 b + sΩ u * p.2 c) - (p.1 b + sΩ u * p.2 c) := by rw [hu]
        _ = p.2 b - p.1 b := by ring
    have hpc : p.1 c ≠ p.2 c := by
      intro hceq
      have h0 : p.2 b - p.1 b = 0 := by
        have := hlin t heq
        rw [sub_eq_zero.mpr hceq, mul_zero] at this
        exact this.symm
      have hbeq : p.1 b = p.2 b := (sub_eq_zero.mp h0).symm
      rcases Finset.mem_insert.mp hp with rfl | hpP
      · exact hc hceq
      · exact hb p hpP hbeq
    have hex : ∃ u : k, p.1 (b + sB u * c) = p.2 (b + sB u * c) := ⟨t, heq⟩
    have hbad_eq : bad p = t := by
      have hdef : bad p = Classical.choose hex := dif_pos hex
      rw [hdef]
      have hch := hlin (Classical.choose hex) (Classical.choose_spec hex)
      have ht' := hlin t heq
      have hmul : sΩ (Classical.choose hex) * (p.1 c - p.2 c) = sΩ t * (p.1 c - p.2 c) :=
        hch.trans ht'.symm
      exact sΩ.injective (mul_right_cancel₀ (sub_ne_zero.mpr hpc) hmul)
    exact ht (Finset.mem_image.mpr ⟨p, hp, hbad_eq⟩)

private lemma poly_roots_card_le {K : Type*} [Field K] (f : Polynomial K) (hf : f ≠ 0)
    (R : Finset K) (hR : ∀ x ∈ R, f.eval x = 0) : R.card ≤ f.natDegree := by
  classical
  have hsub : R ⊆ f.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hR x hx
  calc R.card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f

private lemma part2_normal_fiber_bound {k A B Ω : Type*} [Field k] [Infinite k]
    [CommRing A] [CommRing B] [Field Ω]
    (ι : A →+* B) (sB : k →+* B) (sΩ : k →+* Ω) (d : ℕ)
    (hmonic : SatisfiesMonicBound ι d)
    (S : Finset (B →+* Ω))
    (hS_k : ∀ φ ∈ S, φ.comp sB = sΩ)
    (hS_A : ∀ φ ∈ S, ∀ ψ ∈ S, φ.comp ι = ψ.comp ι) :
    S.card ≤ d := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨φ₀, hφ₀⟩ := hne
    let P : Finset ((B →+* Ω) × (B →+* Ω)) :=
      (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
    have hP : ∀ p ∈ P, p.1.comp sB = sΩ ∧ p.2.comp sB = sΩ ∧ p.1 ≠ p.2 := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨hS_k p.1 hp.1.1, hS_k p.2 hp.1.2, hp.2⟩
    obtain ⟨b, hb⟩ := exists_separating_pairs sB sΩ P hP
    obtain ⟨F, hFmon, hFdeg, hFeval⟩ := hmonic b
    let α : A →+* Ω := φ₀.comp ι
    let Q : Polynomial Ω := F.map α
    have hQmon : Q.Monic := hFmon.map α
    have hQne : Q ≠ 0 := hQmon.ne_zero
    have hQdeg : Q.natDegree ≤ d := by
      rw [hFmon.natDegree_map α]
      exact hFdeg
    have hinj : Set.InjOn (fun φ : B →+* Ω => φ b) S := by
      intro φ hφ ψ hψ heq
      by_contra hneq
      have hmem : (φ, ψ) ∈ P := by
        simp only [P, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hφ, hψ⟩, hneq⟩
      exact hb (φ, ψ) hmem heq
    have hroots : ∀ x ∈ S.image (fun φ => φ b), Q.eval x = 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨φ, hφ, rfl⟩
      have hcomp : φ.comp ι = α := hS_A φ hφ φ₀ hφ₀
      show (F.map α).eval (φ b) = 0
      rw [Polynomial.eval_map, ← hcomp, ← Polynomial.hom_eval₂ F ι φ b, hFeval, map_zero]
    calc S.card = (S.image (fun φ => φ b)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Q.natDegree := poly_roots_card_le Q hQne _ hroots
      _ ≤ d := hQdeg
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma dvd_prod_of_roots {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → K) (hr : Set.InjOn r s) (g : Polynomial K)
    (hg : ∀ i ∈ s, g.eval (r i) = 0) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) ∣ g := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_root : g.IsRoot (r a) := hg a (Finset.mem_insert_self a s)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
    have hq_roots : ∀ i ∈ s, q.eval (r i) = 0 := by
      intro i hi
      have hgi : g.eval (r i) = 0 := hg i (Finset.mem_insert_of_mem hi)
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hgi
      have hne : r i - r a ≠ 0 := sub_ne_zero.mpr (fun heq => ha (by
        have := hr (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) heq
        rwa [this] at hi))
      exact (mul_eq_zero.mp hgi).resolve_left hne
    have hsub_inj : Set.InjOn r s := hr.mono (Finset.subset_insert a s)
    obtain ⟨w, hw⟩ := ih hsub_inj q hq_roots
    refine ⟨w, ?_⟩
    rw [hq, hw]
    ring

private lemma derivative_prod_linear {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → K) :
    Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i))) =
      ∑ i ∈ s, ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (r j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih]
    have hderiv_lin : Polynomial.derivative (Polynomial.X - Polynomial.C (r a)) = 1 := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hderiv_lin, one_mul, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]

private lemma part3_split_coprime {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    (c : K) (hc : c ≠ 0) (r : Fin d → K) :
    (Finset.univ.image r).card = d ↔
      AreCoprimePoly (splitPoly c r) (Polynomial.derivative (splitPoly c r)) := by
  have hcard_iff : (Finset.univ.image r).card = d ↔ Function.Injective r := by
    constructor
    · intro hcard x y hxy
      have hinj : Set.InjOn r (Finset.univ : Finset (Fin d)) :=
        Finset.injOn_of_card_image_eq (by simpa using hcard)
      exact hinj (Finset.mem_univ x) (Finset.mem_univ y) hxy
    · intro hinj
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  rw [hcard_iff]
  have hderiv : Polynomial.derivative (splitPoly c r) =
      Polynomial.C c * ∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)) := by
    unfold splitPoly
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      derivative_prod_linear]
  constructor
  · intro hinj
    let P : Fin d → Polynomial K := fun i =>
      ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))
    have hP_eval_ne : ∀ i : Fin d, (P i).eval (r i) ≠ 0 := by
      intro i
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hj).1 (hinj heq.symm))
    have hP_eval_other : ∀ i k : Fin d, i ≠ k → (P i).eval (r k) = 0 := by
      intro i k hik
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) (sub_self _)
    have hf'_eval : ∀ k : Fin d,
        (Polynomial.derivative (splitPoly c r)).eval (r k) = c * (P k).eval (r k) := by
      intro k
      rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      congr 1
      rw [Finset.sum_eq_single k]
      · intro i _ hik; exact hP_eval_other i k hik
      · intro hk; exact absurd (Finset.mem_univ k) hk
    let V : Polynomial K := ∑ i : Fin d,
      Polynomial.C ((c * (P i).eval (r i))⁻¹ * ((P i).eval (r i))⁻¹) * P i
    have hroots : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        (1 - V * Polynomial.derivative (splitPoly c r)).eval (r k) = 0 := by
      intro k _
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, hf'_eval k]
      have hVeval : V.eval (r k) = (c * (P k).eval (r k))⁻¹ := by
        simp only [V, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_eq_single k]
        · rw [mul_assoc, inv_mul_cancel₀ (hP_eval_ne k), mul_one]
        · intro i _ hik
          rw [hP_eval_other i k hik, mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hVeval, inv_mul_cancel₀ (mul_ne_zero hc (hP_eval_ne k)), sub_self]
    obtain ⟨Q, hQ⟩ := dvd_prod_of_roots Finset.univ r (fun a _ b _ h => hinj h)
      (1 - V * Polynomial.derivative (splitPoly c r)) hroots
    refine ⟨Polynomial.C c⁻¹ * Q, V, ?_⟩
    unfold splitPoly
    have hmul : Polynomial.C c⁻¹ * Q * (Polynomial.C c * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))) =
        1 - V * Polynomial.derivative (splitPoly c r) := by
      calc Polynomial.C c⁻¹ * Q * (Polynomial.C c * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i)))
          = (Polynomial.C c⁻¹ * Polynomial.C c) *
              ((∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))) * Q) := by ring
        _ = 1 * (1 - V * Polynomial.derivative (splitPoly c r)) := by
              rw [← map_mul, inv_mul_cancel₀ hc, map_one, ← hQ]
        _ = 1 - V * Polynomial.derivative (splitPoly c r) := one_mul _
    calc Polynomial.C c⁻¹ * Q * (Polynomial.C c * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i))) +
            V * Polynomial.derivative (Polynomial.C c * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i)))
        = (1 - V * Polynomial.derivative (splitPoly c r)) +
            V * Polynomial.derivative (splitPoly c r) := by
              rw [hmul]; rfl
      _ = 1 := by ring
  · rintro ⟨U, V, hUV⟩ i j hij
    by_contra hne
    have hf_eval : (splitPoly c r).eval (r i) = 0 := by
      unfold splitPoly
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
    have hf'_eval : (Polynomial.derivative (splitPoly c r)).eval (r i) = 0 := by
      rw [hderiv, Polynomial.eval_mul, Polynomial.eval_finsetSum]
      have hsum : ∑ k : Fin d, (∏ l ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (r l))).eval (r i) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [Polynomial.eval_prod]
        by_cases hki : k = i
        · subst hki
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
            (by simp [hij])
        · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩)
            (by simp)
      rw [hsum, mul_zero]
    have h01 : (0 : K) = 1 := by
      have := congrArg (Polynomial.eval (r i)) hUV
      simp [hf_eval, hf'_eval] at this
    exact zero_ne_one h01

private lemma part4_fermat {K : Type*} [Field K] [DecidableEq K] (d : ℕ)
    (hd1 : 1 ≤ d) (hd0 : (d : K) ≠ 0) :
    (∀ (c : K), c ^ d ≠ 1 →
      AreCoprimePoly (fermatSlice d c) (Polynomial.derivative (fermatSlice d c)) ∧
      ∀ (u ζ : K), u ^ d = 1 - c ^ d → ζ ^ d = 1 →
        (∀ m : ℕ, 0 < m → m < d → ζ ^ m ≠ 1) →
        (∀ x : K, (fermatSlice d c).eval x = 0 ↔
          ∃ i : Fin d, x = u * ζ ^ (i : ℕ)) ∧
        (Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))).card = d) ∧
    (2 ≤ d → ∀ (c : K), c ^ d = 1 →
      fermatSlice d c ≠ 0 ∧ ∀ x : K, (fermatSlice d c).eval x = 0 ↔ x = 0) := by
  constructor
  · intro c hc
    have ha : (1 - c ^ d : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    constructor
    · refine ⟨Polynomial.C (-(1 - c ^ d)⁻¹), Polynomial.C ((d : K)⁻¹ * (1 - c ^ d)⁻¹) * Polynomial.X, ?_⟩
      unfold fermatSlice
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
      have hpow : Polynomial.X * (Polynomial.X : Polynomial K) ^ (d - 1) = Polynomial.X ^ d := by
        have hsub : d = (d - 1) + 1 := by omega
        conv_rhs => rw [hsub, pow_succ']
      calc Polynomial.C (-(1 - c ^ d)⁻¹) * (Polynomial.X ^ d - Polynomial.C (1 - c ^ d)) +
              Polynomial.C ((d : K)⁻¹ * (1 - c ^ d)⁻¹) * Polynomial.X *
                (Polynomial.C (d : K) * Polynomial.X ^ (d - 1))
          = Polynomial.C ((d : K)⁻¹ * (d : K) * (1 - c ^ d)⁻¹) *
                (Polynomial.X * Polynomial.X ^ (d - 1)) -
              Polynomial.C (1 - c ^ d)⁻¹ * Polynomial.X ^ d +
              Polynomial.C ((1 - c ^ d)⁻¹ * (1 - c ^ d)) := by
            simp only [Polynomial.C_mul, Polynomial.C_neg]
            ring
        _ = Polynomial.C (1 * (1 - c ^ d)⁻¹) * Polynomial.X ^ d -
              Polynomial.C (1 - c ^ d)⁻¹ * Polynomial.X ^ d + Polynomial.C 1 := by
            rw [inv_mul_cancel₀ hd0, inv_mul_cancel₀ ha, hpow]
        _ = 1 := by
            rw [one_mul, map_one]
            ring
    · intro u ζ hu hζ hprim
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega : d ≠ 0)] at hu
        exact ha hu.symm
      have hζ0 : ζ ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega : d ≠ 0)] at hζ
        exact zero_ne_one hζ
      have hinj : Function.Injective (fun i : Fin d => u * ζ ^ (i : ℕ)) := by
        intro i j hij
        have hpow_eq : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := mul_left_cancel₀ hu0 hij
        by_contra hne
        have hlt_or : (i : ℕ) < (j : ℕ) ∨ (j : ℕ) < (i : ℕ) :=
          lt_or_gt_of_ne (fun h => hne (Fin.ext h))
        rcases hlt_or with hlt | hlt
        · have hdiff : ζ ^ ((j : ℕ) - (i : ℕ)) = 1 := by
            apply mul_right_cancel₀ (pow_ne_zero (i : ℕ) hζ0)
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), one_mul, hpow_eq]
          exact hprim ((j : ℕ) - (i : ℕ)) (Nat.sub_pos_of_lt hlt) (by omega) hdiff
        · have hdiff : ζ ^ ((i : ℕ) - (j : ℕ)) = 1 := by
            apply mul_right_cancel₀ (pow_ne_zero (j : ℕ) hζ0)
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), one_mul, hpow_eq.symm]
          exact hprim ((i : ℕ) - (j : ℕ)) (Nat.sub_pos_of_lt hlt) (by omega) hdiff
      have hcard : (Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))).card = d := by
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      have hmem_root : ∀ i : Fin d, (fermatSlice d c).eval (u * ζ ^ (i : ℕ)) = 0 := by
        intro i
        unfold fermatSlice
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          mul_pow, hu, ← pow_mul, mul_comm (i : ℕ) d, pow_mul, hζ, one_pow, mul_one, sub_self]
      refine ⟨?_, hcard⟩
      intro x
      constructor
      · intro hx
        by_contra hnot
        let S : Finset K := Finset.univ.image (fun i : Fin d => u * ζ ^ (i : ℕ))
        have hxS : x ∉ S := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, rfl⟩
          exact hnot ⟨i, rfl⟩
        have hne_f : fermatSlice d c ≠ 0 := by
          intro hf0
          have := congrArg (Polynomial.eval 0) hf0
          unfold fermatSlice at this
          rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            zero_pow (by omega : d ≠ 0), zero_sub, Polynomial.eval_zero] at this
          exact ha (neg_eq_zero.mp this)
        have hdeg_f : (fermatSlice d c).natDegree ≤ d := by
          unfold fermatSlice
          calc (Polynomial.X ^ d - Polynomial.C (1 - c ^ d)).natDegree
              ≤ max (Polynomial.X ^ d : Polynomial K).natDegree
                  (Polynomial.C (1 - c ^ d)).natDegree := Polynomial.natDegree_sub_le _ _
            _ ≤ d := by
              rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]
              exact max_le (le_refl d) (Nat.zero_le d)
        have hall : ∀ y ∈ insert x S, (fermatSlice d c).eval y = 0 := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact hx
          · rcases Finset.mem_image.mp hyS with ⟨i, _, rfl⟩
            exact hmem_root i
        have hle := poly_roots_card_le (fermatSlice d c) hne_f (insert x S) hall
        rw [Finset.card_insert_of_notMem hxS, hcard] at hle
        omega
      · rintro ⟨i, rfl⟩
        exact hmem_root i
  · intro hd2 c hc
    have hslice : fermatSlice d c = Polynomial.X ^ d := by
      unfold fermatSlice
      rw [hc, sub_self, map_zero, sub_zero]
    rw [hslice]
    refine ⟨pow_ne_zero d Polynomial.X_ne_zero, ?_⟩
    intro x
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    exact pow_eq_zero_iff (by omega : d ≠ 0)

end OMA

open OMA OMA.S_mo_470479 in
theorem OMA.solution : type_of% @OMA.S_mo_470479.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2
    exact part1_nodal h2
  · intro k A B Ω _ _ _ _ _ ι sB sΩ d hmonic S hSk hSA
    exact part2_normal_fiber_bound ι sB sΩ d hmonic S hSk hSA
  · intro K _ _ d
    refine ⟨?_, ?_⟩
    · intro f hf hdeg R hR
      exact (poly_roots_card_le f hf R hR).trans hdeg
    · intro c hc r
      exact part3_split_coprime c hc r
  · intro K _ _ d hd1 hd0
    exact part4_fermat d hd1 hd0
