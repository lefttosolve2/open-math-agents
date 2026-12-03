import OMAStatements.S_mo_211000
import Mathlib

open OMA.S_mo_211000

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro hperf χ
    ext g
    have hcomm : commutator G ≤ χ.ker := by
      rw [commutator, Subgroup.commutator_le]
      rintro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
      rw [mul_right_comm (χ a), mul_inv_cancel, one_mul, mul_inv_cancel]
    have hg : g ∈ χ.ker := hcomm (hperf.symm ▸ Subgroup.mem_top g)
    exact congrArg Units.val (MonoidHom.mem_ker.mp hg)
  · intro hAll
    by_contra hne
    have hex_g : ∃ g : G, g ∉ commutator G := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr (fun g _ => hall g))
    rcases hex_g with ⟨g₀, hg₀⟩
    let A := Abelianization G
    have : Fintype A := Fintype.ofFinite A
    classical
    have ha₀_ne : (Abelianization.of g₀ : A) ≠ 1 := by
      intro h1
      change QuotientGroup.mk' (commutator G) g₀ = 1 at h1
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
      exact hg₀ h1
    let cardSub : Subgroup A → ℕ := fun H => (Finset.univ.filter (· ∈ H)).card
    let S : Set ℕ := {n | ∃ H : Subgroup A, H ≠ ⊤ ∧ cardSub H = n}
    have hbot_ne : (⊥ : Subgroup A) ≠ ⊤ := by
      intro hbt
      have hmem : Abelianization.of g₀ ∈ (⊥ : Subgroup A) := hbt.symm ▸ Subgroup.mem_top _
      exact ha₀_ne (Subgroup.mem_bot.mp hmem)
    have hS_ne : S.Nonempty := ⟨cardSub ⊥, ⊥, hbot_ne, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨Fintype.card A, ?_⟩
      rintro n ⟨H, _, rfl⟩
      exact Finset.card_filter_le _ _
    rcases Nat.sSup_mem hS_ne hS_bdd with ⟨H, hH_ne, hH_max⟩
    have hH_maximal : ∀ K : Subgroup A, H < K → K = ⊤ := by
      intro K hHK
      by_contra hK_ne
      have hlt : cardSub H < cardSub K := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · rcases SetLike.exists_of_lt hHK with ⟨x, hxK, hxH⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩,
            fun hx => hxH (Finset.mem_filter.mp hx).2⟩
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHK.le (Finset.mem_filter.mp hx).2⟩
      have hle : cardSub K ≤ sSup S := le_csSup hS_bdd ⟨K, hK_ne, rfl⟩
      omega
    have hex_a : ∃ a : A, a ∉ H := by
      by_contra hall
      push Not at hall
      exact hH_ne (eq_top_iff.mpr (fun a _ => hall a))
    rcases hex_a with ⟨a, haH⟩
    let Q := A ⧸ H
    let q : Q := QuotientGroup.mk a
    have hq1 : q ≠ 1 := by
      intro h1
      change QuotientGroup.mk' H a = 1 at h1
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
      exact haH h1
    have hq_gen : ∀ x : Q, ∃ k : ℤ, q ^ k = x := by
      let K : Subgroup A := (Subgroup.zpowers q).comap (QuotientGroup.mk' H)
      have hHK : H < K := by
        refine lt_of_le_of_ne ?_ ?_
        · intro h hh
          change QuotientGroup.mk' H h ∈ Subgroup.zpowers q
          have h1 : QuotientGroup.mk' H h = 1 := by
            rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            exact hh
          rw [h1]
          exact Subgroup.one_mem _
        · intro heq
          have haK : a ∈ K := ⟨1, zpow_one q⟩
          rw [← heq] at haK
          exact haH haK
      have hK_top : K = ⊤ := hH_maximal K hHK
      intro x
      rcases QuotientGroup.mk_surjective x with ⟨y, rfl⟩
      have hy : y ∈ K := hK_top.symm ▸ Subgroup.mem_top y
      exact hy
    let m : ℕ := orderOf q
    have hm_pos : 0 < m := orderOf_pos_iff.mpr (isOfFinOrder_of_finite q)
    have hm_ne1 : m ≠ 1 := fun h => hq1 (orderOf_eq_one_iff.mp h)
    have hm2 : 2 ≤ m := by omega
    let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) (Complex.exp_ne_zero _)
    have hζ_pow : ζ ^ m = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, ζ]
      rw [← Complex.exp_nat_mul]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hm0]
      exact Complex.exp_two_pi_mul_I
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      have he : Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) = 1 := congrArg Units.val h1
      rw [Complex.exp_eq_one_iff] at he
      rcases he with ⟨k, hk⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (1 : ℂ) / (m : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi
        calc (1 : ℂ) / (m : ℂ) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I / (m : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      have hre := congrArg Complex.re hdiv
      simp only [one_div, Complex.inv_re, Complex.natCast_re,
        Complex.intCast_re, Complex.normSq_natCast] at hre
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hreal : (1 : ℝ) / (m : ℝ) = (k : ℝ) := by
        field_simp [hm0] at hre ⊢
        linarith
      have h0 : (0 : ℝ) < (k : ℝ) := by rw [← hreal]; positivity
      have hlt : (k : ℝ) < 1 := by
        rw [← hreal, div_lt_one (by positivity : (0 : ℝ) < (m : ℝ))]
        exact_mod_cast (by omega : 1 < m)
      have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast Int.cast_pos.mp h0
      have hk0 : k < 1 := by exact_mod_cast hlt
      omega
    have hwd : ∀ k₁ k₂ : ℤ, q ^ k₁ = q ^ k₂ → ζ ^ k₁ = ζ ^ k₂ := by
      intro k₁ k₂ h
      have hsub : q ^ (k₁ - k₂) = 1 := by rw [zpow_sub, h, mul_inv_cancel]
      have hdvd : (m : ℤ) ∣ (k₁ - k₂) := orderOf_dvd_iff_zpow_eq_one.mpr hsub
      rcases hdvd with ⟨t, ht⟩
      have hζsub : ζ ^ (k₁ - k₂) = 1 := by
        rw [ht, zpow_mul, zpow_natCast, hζ_pow, one_zpow]
      rw [zpow_sub, mul_inv_eq_one] at hζsub
      exact hζsub
    let ψ : Q →* ℂˣ :=
      { toFun := fun x => ζ ^ (Classical.choose (hq_gen x))
        map_one' := by
          have := hwd (Classical.choose (hq_gen 1)) 0
            (by rw [Classical.choose_spec (hq_gen 1), zpow_zero])
          simpa using this
        map_mul' := fun x y => by
          have := hwd (Classical.choose (hq_gen (x * y)))
            (Classical.choose (hq_gen x) + Classical.choose (hq_gen y))
            (by rw [Classical.choose_spec (hq_gen (x * y)), zpow_add,
              Classical.choose_spec (hq_gen x), Classical.choose_spec (hq_gen y)])
          simpa [zpow_add] using this }
    let χ : G →* ℂˣ := (ψ.comp (QuotientGroup.mk' H)).comp Abelianization.of
    rcases QuotientGroup.mk_surjective a with ⟨g₁, hg₁⟩
    have hχg : χ g₁ = ζ := by
      change ψ (QuotientGroup.mk (Abelianization.of g₁)) = ζ
      have hmk : Abelianization.of g₁ = a := hg₁
      rw [hmk]
      have := hwd (Classical.choose (hq_gen q)) 1
        (by rw [Classical.choose_spec (hq_gen q), zpow_one])
      simpa [ψ, q] using this
    have hχ1 : χ g₁ = 1 := by rw [hAll χ]; rfl
    exact hζ_ne1 (hχg.symm.trans hχ1)
