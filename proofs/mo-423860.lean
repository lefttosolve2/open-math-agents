import OMAStatements.S_mo_423860
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators
open Mo423860

private def vecNat {d : ℕ} (u : Exponents d) (k : Fin (d + 1)) : ℕ :=
  if u.a ≤ k.val then u.c.choose (k.val - u.a) else 0

private lemma sum_vecNat_mul {d : ℕ} (u v : Exponents d) :
    ∑ k : Fin (d + 1), vecNat u k * vecNat v k = decorationCount u v := by
  unfold decorationCount
  split_ifs with h
  · rw [Nat.add_choose_eq]
    have hv_eq : ∀ k : Fin (d + 1), vecNat v k =
        if k.val ≤ d - v.b then v.c.choose (d - v.b - k.val) else 0 := by
      intro k
      unfold vecNat
      have hv : v.a + v.b + v.c = d := v.total
      by_cases h1 : v.a ≤ k.val
      · by_cases h2 : k.val ≤ d - v.b
        · rw [if_pos h1, if_pos h2]
          have hle : k.val - v.a ≤ v.c := by omega
          rw [← Nat.choose_symm hle]
          congr 1; omega
        · rw [if_pos h1, if_neg h2]
          exact Nat.choose_eq_zero_of_lt (by omega)
      · by_cases h2 : k.val ≤ d - v.b
        · rw [if_neg h1, if_pos h2]
          exact (Nat.choose_eq_zero_of_lt (by omega)).symm
        · rw [if_neg h1, if_neg h2]
    simp_rw [hv_eq]
    have hrestrict :
        ∑ k : Fin (d + 1), vecNat u k * (if k.val ≤ d - v.b then v.c.choose (d - v.b - k.val) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => u.a ≤ k.val ∧ k.val ≤ d - v.b),
          u.c.choose (k.val - u.a) * v.c.choose (d - v.b - k.val) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (d + 1) => u.a ≤ k.val ∧ k.val ≤ d - v.b)]
      have hzero :
          ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬(u.a ≤ k.val ∧ k.val ≤ d - v.b)),
            vecNat u k * (if k.val ≤ d - v.b then v.c.choose (d - v.b - k.val) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk
        rcases hk with hlt | hgt
        · unfold vecNat; rw [if_neg (by omega), zero_mul]
        · rw [if_neg (by omega), mul_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      unfold vecNat
      rw [if_pos hk.1, if_pos hk.2]
    rw [hrestrict]
    refine Finset.sum_bij (fun k _ => (k.val - u.a, d - v.b - k.val)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_antidiagonal]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      simp only [Prod.mk.injEq] at heq
      ext; omega
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      refine ⟨⟨u.a + ij.1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext <;> dsimp <;> omega
    · intro k _; rfl
  · apply Finset.sum_eq_zero
    intro k _
    unfold vecNat
    by_cases h1 : u.a ≤ k.val
    · have hv : v.a + v.b + v.c = d := v.total
      by_cases h2 : v.a ≤ k.val
      · have hv0 : v.c.choose (k.val - v.a) = 0 := Nat.choose_eq_zero_of_lt (by omega); rw [if_pos h1, if_pos h2, hv0, mul_zero]
      · rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private noncomputable def vecC {d : ℕ} (u : Exponents d) : EuclideanSpace ℂ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun k : Fin (d + 1) => (vecNat u k : ℂ))

private noncomputable def evalLin (d : ℕ) :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun v := ∑ k : Fin (d + 1), v k • (MvPolynomial.X 0 ^ k.val * MvPolynomial.X 1 ^ (d - k.val))
  map_add' v w := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

private lemma evalLin_injective (d : ℕ) : Function.Injective (evalLin d) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  ext k
  have hcoeff := congr_arg (MvPolynomial.coeff (Finsupp.single 0 k.val + Finsupp.single 1 (d - k.val))) hv
  dsimp only [evalLin, LinearMap.coe_mk, AddHom.coe_mk] at hcoeff
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
  simp only [MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
  have hterm : ∀ j : Fin (d + 1),
      MvPolynomial.coeff (Finsupp.single 0 k.val + Finsupp.single 1 (d - k.val))
        (MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ (d - j.val) : MvPolynomial (Fin 2) ℂ) =
      if j = k then 1 else 0 := by
    intro j
    have hmon : (MvPolynomial.X 0 ^ j.val * MvPolynomial.X 1 ^ (d - j.val) : MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.monomial (Finsupp.single 0 j.val + Finsupp.single 1 (d - j.val)) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero] at this
      exact h2 (Fin.ext this)
    · exfalso; subst h2; exact h1 rfl
    · rfl
  simp_rw [hterm] at hcoeff
  simpa using hcoeff

private lemma evalLin_vecC {d : ℕ} (u : Exponents d) : evalLin d (vecC u) = binary u := by
  unfold evalLin vecC binary
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_pow, Finset.mul_sum]
  have hsum :
      ∑ k : Fin (d + 1), (vecNat u k : ℂ) •
        ((MvPolynomial.X 0 ^ k.val * MvPolynomial.X 1 ^ (d - k.val) : MvPolynomial (Fin 2) ℂ)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => u.a ≤ k.val ∧ k.val ≤ u.a + u.c),
        (u.c.choose (k.val - u.a) : ℂ) •
          ((MvPolynomial.X 0 ^ k.val * MvPolynomial.X 1 ^ (d - k.val) : MvPolynomial (Fin 2) ℂ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (d + 1) => u.a ≤ k.val ∧ k.val ≤ u.a + u.c)]
    have hzero :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬(u.a ≤ k.val ∧ k.val ≤ u.a + u.c)),
          (vecNat u k : ℂ) •
            ((MvPolynomial.X 0 ^ k.val * MvPolynomial.X 1 ^ (d - k.val) : MvPolynomial (Fin 2) ℂ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk
      rcases hk with hlt | hgt
      · unfold vecNat; rw [if_neg (by omega)]; simp
      · unfold vecNat
        by_cases h1 : u.a ≤ k.val
        · rw [if_pos h1, Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rw [if_neg h1]; simp
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    unfold vecNat; rw [if_pos hk.1]
  rw [hsum]
  refine Finset.sum_bij (fun k _ => k.val - u.a) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    ext; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨⟨u.a + i, by have := u.total; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · dsimp; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have htot := u.total
    have h1 : k.val = u.a + (k.val - u.a) := by omega
    have h2 : d - k.val = u.b + (u.c - (k.val - u.a)) := by omega
    rw [h2, pow_add, Algebra.smul_def]; conv_lhs => rw [h1, pow_add]
    simp only [MvPolynomial.algebraMap_eq, map_natCast, add_tsub_cancel_left]
    ring

private lemma matchingBalance_ne_zero_iff {d : ℕ} (t : Finset (Exponents d)) :
    matchingBalance t ≠ 0 ↔ LinearIndependent ℂ (fun i : t => binary i.val) := by
  have hgram : Matrix.gram ℂ (fun i : t => vecC i.val) =
      Matrix.of (fun i j : t => (decorationCount i.val j.val : ℂ)) := by
    ext i j
    simp only [Matrix.gram, Matrix.of_apply, PiLp.inner_apply, vecC, RCLike.inner_apply,
      map_natCast]
    have hsum := sum_vecNat_mul j.val i.val
    have hsymm : decorationCount j.val i.val = decorationCount i.val j.val := by
      rw [← sum_vecNat_mul, ← sum_vecNat_mul]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [hsymm] at hsum
    have hcast : (∑ k : Fin (d + 1), (vecNat j.val k : ℂ) * (vecNat i.val k : ℂ)) =
        ((∑ k : Fin (d + 1), vecNat j.val k * vecNat i.val k : ℕ) : ℂ) := by
      push_cast; rfl
    rw [hcast, ← hsymm, sum_vecNat_mul, hsymm]
  have hdet : (matchingBalance t : ℂ) = (Matrix.gram ℂ (fun i : t => vecC i.val)).det := by
    rw [hgram, Matrix.det_apply]
    unfold matchingBalance
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  have hne : matchingBalance t ≠ 0 ↔ (Matrix.gram ℂ (fun i : t => vecC i.val)).det ≠ 0 := by
    rw [← hdet, Int.cast_ne_zero]
  rw [hne, Matrix.det_gram_ne_zero_iff_linearIndependent]
  have hcomp : (fun i : t => binary i.val) = (evalLin d) ∘ (fun i : t => vecC i.val) := by
    funext i; exact (evalLin_vecC i.val).symm
  rw [hcomp]
  exact ⟨fun h => h.map' (evalLin d) (LinearMap.ker_eq_bot.mpr (evalLin_injective d)),
    fun h => h.of_comp (evalLin d)⟩

theorem OMA.solution : type_of% @OMA.S_mo_423860.main := by
  intro d s
  set W := Submodule.span ℂ (binary '' (s : Set (Exponents d)))
  have hfin : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ ((s.finite_toSet).image binary)
  apply le_antisymm
  · obtain ⟨B, hBsub, hBspan, hBind⟩ :=
      exists_linearIndependent ℂ (binary '' (s : Set (Exponents d)))
    have hBfin : B.Finite := ((s.finite_toSet).image binary).subset hBsub
    have hchoice : ∀ b : B, ∃ u ∈ s, binary u = b.val := by
      intro b
      obtain ⟨u, hu, hbu⟩ := hBsub b.prop
      exact ⟨u, hu, hbu⟩
    choose f hf_mem hf_eq using hchoice
    have hf_inj : Function.Injective f := by
      intro b₁ b₂ heq
      apply Subtype.ext
      rw [← hf_eq b₁, ← hf_eq b₂, heq]
    let t : Finset (Exponents d) := hBfin.toFinset.attach.image (fun b => f ⟨b.val, hBfin.mem_toFinset.mp b.prop⟩)
    have ht_sub : t ⊆ s := by
      intro u hu
      simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hu
      obtain ⟨b, hb, rfl⟩ := hu
      exact hf_mem _
    have ht_card : t.card = hBfin.toFinset.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b hab
        have := hf_inj hab
        simp only [Subtype.mk.injEq] at this
        exact Subtype.ext this
    have ht_ind : LinearIndependent ℂ (fun i : t => binary i.val) := by
      let e : t ≃ B :=
        Equiv.ofBijective
          (fun i => ⟨binary i.val, by
            have hi := i.prop
            simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi
            obtain ⟨b, hb, hfb⟩ := hi
            rw [← hfb, hf_eq]
            exact hBfin.mem_toFinset.mp hb⟩)
          ⟨by
            intro i₁ i₂ heq
            have hi₁ := i₁.prop; have hi₂ := i₂.prop
            simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi₁ hi₂
            obtain ⟨b₁, hb₁, hfb₁⟩ := hi₁
            obtain ⟨b₂, hb₂, hfb₂⟩ := hi₂
            simp only [Subtype.mk.injEq] at heq
            rw [← hfb₁, hf_eq] at heq
            rw [← hfb₂, hf_eq] at heq
            apply Subtype.ext
            rw [← hfb₁, ← hfb₂]
            congr 1; exact Subtype.ext heq,
          by
            intro b
            have hmem : f b ∈ t := by
              simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨b.val, hBfin.mem_toFinset.mpr b.prop, rfl⟩
            refine ⟨⟨f b, hmem⟩, ?_⟩
            apply Subtype.ext
            exact hf_eq b⟩
      have hcomp : (fun i : t => binary i.val) = ((↑) : B → MvPolynomial (Fin 2) ℂ) ∘ e := by
        funext i; rfl
      rw [hcomp]
      exact hBind.comp e e.injective
    have hbal : matchingBalance t ≠ 0 := (matchingBalance_ne_zero_iff t).mpr ht_ind
    have hrank : Module.finrank ℂ W = t.card := by
      have hrange : Set.range (fun i : t => binary i.val) = B := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          have hi := i.prop
          simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hi
          obtain ⟨b, hb, hfb⟩ := hi
          dsimp only; rw [← hfb, hf_eq]
          exact hBfin.mem_toFinset.mp hb
        · intro hx
          have hmem : f ⟨x, hx⟩ ∈ t := by
            simp only [t, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨x, hBfin.mem_toFinset.mpr hx, rfl⟩
          exact ⟨⟨f ⟨x, hx⟩, hmem⟩, hf_eq ⟨x, hx⟩⟩
      have hW : W = Submodule.span ℂ (Set.range (fun i : t => binary i.val)) := by
        rw [hrange, hBspan]
      rw [hW, finrank_span_eq_card ht_ind, Fintype.card_coe]
    rw [hrank]
    have hmem : t ∈ s.powerset := Finset.mem_powerset.mpr ht_sub
    have hle := Finset.le_sup (f := fun t => if matchingBalance t = 0 then 0 else t.card) hmem
    simpa [hbal] using hle
  · apply Finset.sup_le
    intro t ht
    split_ifs with hbal
    · exact Nat.zero_le _
    · have ht_sub : t ⊆ s := Finset.mem_powerset.mp ht
      have ht_ind : LinearIndependent ℂ (fun i : t => binary i.val) :=
        (matchingBalance_ne_zero_iff t).mp hbal
      have hsub : Submodule.span ℂ (Set.range (fun i : t => binary i.val)) ≤ W := by
        apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨i.val, ht_sub i.prop, rfl⟩
      have hle := Submodule.finrank_mono hsub
      rw [finrank_span_eq_card ht_ind, Fintype.card_coe] at hle
      exact hle
