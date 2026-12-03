import OMAStatements.S_mo_211000
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Subgroup.Simple

namespace OMA.P_mo_211000

open scoped commutatorElement

theorem solution :
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ ↔ ∀ χ : G →* ℂˣ, χ = 1 := by
  intro G _ _
  classical
  haveI : Fintype G := Fintype.ofFinite G
  constructor
  · intro hperf χ
    apply MonoidHom.ext
    intro g
    have hg : g ∈ commutator G := by rw [hperf]; trivial
    -- Every homomorphism into an abelian group kills commutator G!
    have hle : commutator G ≤ χ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul,
        map_inv, map_inv]
      rw [mul_comm (χ a) (χ b), mul_assoc, mul_assoc]
      simp [mul_left_comm]
    exact MonoidHom.mem_ker.mp (hle hg)
  · intro htriv
    by_contra hne
    -- Consider the finite nontrivial abelian group A = G ⧸ commutator G.
    let A := G ⧸ commutator G
    have hAcomm : ∀ x y : A, x * y = y * x := fun x y => by
      induction x using QuotientGroup.induction_on with
      | H a =>
        induction y using QuotientGroup.induction_on with
        | H b =>
          show QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
          rw [QuotientGroup.eq]
          have hcomm : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
            simp [commutatorElement_def, mul_assoc]
          rw [hcomm]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    haveI : Fintype A := Fintype.ofFinite A
    have hAnt : Nontrivial A := by
      have hex : ∃ g : G, g ∉ commutator G := by
        by_contra hall
        push Not at hall
        exact hne (eq_top_iff.mpr fun x _ => hall x)
      rcases hex with ⟨g, hg⟩
      refine ⟨QuotientGroup.mk g, 1, ?_⟩
      intro h1
      exact hg ((QuotientGroup.eq_one_iff g).mp h1)
    -- Pick a proper subgroup H < ⊤ of A of maximum cardinality!
    have hbot_ne : (⊥ : Subgroup A) ≠ ⊤ := by
      intro hbot
      rcases hAnt with ⟨x, y, hxy⟩
      have hx : x ∈ (⊥ : Subgroup A) := by rw [hbot]; trivial
      have hy : y ∈ (⊥ : Subgroup A) := by rw [hbot]; trivial
      rw [Subgroup.mem_bot] at hx hy
      exact hxy (hx.trans hy.symm)
    let sizes : Finset ℕ := (Finset.range (Nat.card A + 1)).filter fun k =>
      ∃ H : Subgroup A, H ≠ ⊤ ∧ Nat.card H = k
    have h1_mem : Nat.card (⊥ : Subgroup A) ∈ sizes := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective),
        ⊥, hbot_ne, rfl⟩
    let kmax := sizes.max' ⟨_, h1_mem⟩
    have hkmax_mem : kmax ∈ sizes := Finset.max'_mem sizes _
    obtain ⟨H, hHne, hHcard⟩ := (Finset.mem_filter.mp hkmax_mem).2
    have hHmax : ∀ K : Subgroup A, K ≠ ⊤ → Nat.card K ≤ Nat.card H := by
      intro K hKne
      have hKmem : Nat.card K ∈ sizes := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective),
          K, hKne, rfl⟩
      rw [hHcard]
      exact Finset.le_max' sizes _ hKmem
    haveI : H.Normal := ⟨fun n hn g => by
      rw [hAcomm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
    -- Then Q = A ⧸ H is a nontrivial finite abelian group with no proper nontrivial subgroups!
    let Q := A ⧸ H
    haveI : Fintype Q := Fintype.ofFinite Q
    have hQnt : Nontrivial Q := by
      have hex : ∃ a : A, a ∉ H := by
        by_contra hall
        push Not at hall
        exact hHne (eq_top_iff.mpr fun x _ => hall x)
      rcases hex with ⟨a, ha⟩
      refine ⟨QuotientGroup.mk a, 1, ?_⟩
      intro h1
      exact ha ((QuotientGroup.eq_one_iff a).mp h1)
    -- Pick any q ≠ 1 in Q; its cyclic subgroup zpowers q must equal ⊤!
    obtain ⟨q, hq1⟩ : ∃ q : Q, q ≠ 1 := exists_ne 1
    have hzq_top : Subgroup.zpowers q = ⊤ := by
      -- Pull back zpowers q to A; it strictly contains H, so it must be ⊤!
      let K : Subgroup A := (Subgroup.zpowers q).comap (QuotientGroup.mk' H)
      have hHK : H < K := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          change QuotientGroup.mk x ∈ Subgroup.zpowers q
          rw [(QuotientGroup.eq_one_iff x).mpr hx]
          exact one_mem _
        · intro hEq
          obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective q
          have haK : a ∈ K := by
            change QuotientGroup.mk a ∈ Subgroup.zpowers q
            rw [ha]; exact Subgroup.mem_zpowers q
          rw [← hEq] at haK
          exact hq1 (ha.symm.trans ((QuotientGroup.eq_one_iff a).mpr haK))
      have hKtop : K = ⊤ := by
        by_contra hKne
        have hle := hHmax K hKne
        have hlt : Nat.card H < Nat.card K := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          have hsub : (Finset.univ.filter (· ∈ H)) ⊂ (Finset.univ.filter (· ∈ K)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHK.le (Finset.mem_filter.mp hx).2⟩, ?_⟩
            intro hEq
            apply hHK.ne
            ext x
            have := Finset.ext_iff.mp hEq x
            simpa using this
          have hclt := Finset.card_lt_card hsub
          rwa [← Fintype.card_subtype, ← Fintype.card_subtype] at hclt
        omega
      ext x
      simp only [Subgroup.mem_top, iff_true]
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      have haK : a ∈ K := by rw [hKtop]; trivial
      exact haK
    -- Let m = orderOf q ≥ 2!
    set m : ℕ := orderOf q
    have hm_pos : 0 < m := orderOf_pos q
    have hm_ge2 : 2 ≤ m := by
      have hm_ne1 : m ≠ 1 := by
        intro h1
        exact hq1 (orderOf_eq_one_iff.mp h1)
      omega
    -- Construct a nontrivial character ψ : Q →* ℂˣ sending q ↦ exp(2πi / m)!
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
    let ζu : ℂˣ := Units.mk0 ζ hζ_ne0
    have hζ_pow : ζ ^ m = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [hmC]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζ_ne1 : ζ ≠ 1 := by
      dsimp only [ζ]
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkm : (k : ℂ) * (m : ℂ) = 1 := by
        have h2 : (2 * Real.pi * Complex.I) * ((k : ℂ) * (m : ℂ)) = 2 * Real.pi * Complex.I := by
          calc (2 * Real.pi * Complex.I) * ((k : ℂ) * (m : ℂ))
              = (k : ℂ) * (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
            _ = (2 * Real.pi * Complex.I / (m : ℂ)) * (m : ℂ) := by rw [← hk]
            _ = 2 * Real.pi * Complex.I := div_mul_cancel₀ _ hmC
        exact mul_left_cancel₀ hpi (by simpa using h2)
      have hkmZ : k * (m : ℤ) = 1 := by exact_mod_cast hkm
      have h1 := Int.eq_one_or_neg_one_of_mul_eq_one' hkmZ
      omega
    have hζu_pow : ζu ^ m = 1 := Units.ext (by simpa [ζu] using hζ_pow)
    -- Every element of Q is uniquely q^k for k : Fin m (or k : ℕ with k < m).
    have hex_pow : ∀ x : Q, ∃ k : ℕ, q ^ k = x := by
      intro x
      have hx : x ∈ Subgroup.zpowers q := by rw [hzq_top]; trivial
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨n, hn⟩
      refine ⟨(n % (m : ℤ)).toNat, ?_⟩
      have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg n (by omega)
      have hmod : q ^ (n % (m : ℤ)) = q ^ n := by
        have hdiv : n = (m : ℤ) * (n / (m : ℤ)) + n % (m : ℤ) := (Int.mul_ediv_add_emod n (m : ℤ)).symm
        conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
      rw [← hn, ← hmod, ← zpow_natCast, Int.toNat_of_nonneg hnn]
    let f : Q → ℂˣ := fun x => ζu ^ (Classical.choose (hex_pow x))
    have hf_pow : ∀ k : ℕ, f (q ^ k) = ζu ^ k := by
      intro k
      dsimp only [f]
      set j := Classical.choose (hex_pow (q ^ k))
      have hj : q ^ j = q ^ k := Classical.choose_spec (hex_pow (q ^ k))
      have hmod : j ≡ k [MOD m] := pow_eq_pow_iff_modEq.mp hj
      -- Directly: ζu ^ j = ζu ^ (j % m) = ζu ^ (k % m) = ζu ^ k!
      have hpow_mod : ∀ n : ℕ, ζu ^ n = ζu ^ (n % m) := by
        intro n
        have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, hζu_pow, one_pow, one_mul]
      rw [hpow_mod j, hpow_mod k, hmod]
    let ψ : Q →* ℂˣ :=
      { toFun := f
        map_one' := by simpa using hf_pow 0
        map_mul' := fun x y => by
          rcases hex_pow x with ⟨i, rfl⟩
          rcases hex_pow y with ⟨j, rfl⟩
          rw [← pow_add, hf_pow, hf_pow, hf_pow, pow_add] }
    let χ : G →* ℂˣ := ψ.comp ((QuotientGroup.mk' H).comp (QuotientGroup.mk' (commutator G)))
    have hχ1 : χ = 1 := htriv χ
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a
    have hval : χ g = ζu := by
      change ψ (QuotientGroup.mk (QuotientGroup.mk g)) = ζu
      rw [hg, ha]
      change f q = ζu
      simpa using hf_pow 1
    have h1 : χ g = 1 := by rw [hχ1]; rfl
    rw [h1] at hval
    exact hζ_ne1 (congrArg Units.val hval.symm)

end OMA.P_mo_211000

theorem OMA.solution : type_of% @OMA.S_mo_211000.main :=
  OMA.P_mo_211000.solution
