import OMAStatements.S_mo_211000
import Mathlib

/-!
# Characterization of perfect finite groups via 1-dimensional complex characters

We prove `OMA.S_mo_211000.main`: a finite group `G` satisfies `commutator G = ⊤` iff every
homomorphism `χ : G →* ℂˣ` is trivial.
- Forward: since `ℂˣ` is abelian, `commutator G ≤ χ.ker`, so `commutator G = ⊤` forces `χ = 1`.
- Backward: if `commutator G ≠ ⊤`, the finite abelian quotient `G ⧸ commutator G` is nontrivial;
  by strong induction on cardinality (picking a cyclic subgroup `⟨a⟩` and either mapping `⟨a⟩`
  onto roots of unity `exp(2πi / orderOf a)` or recursing to the smaller quotient `A ⧸ ⟨a⟩`),
  it admits a nontrivial homomorphism to `ℂˣ`, pulling back to a nontrivial character of `G`.
-/

namespace OMA.S_mo_211000_proof

private lemma exists_nontrivial_char_of_commGroup :
    ∀ n : ℕ, ∀ (A : Type) [CommGroup A] [Finite A],
      Nontrivial A → Nat.card A ≤ n → ∃ ψ : A →* ℂˣ, ψ ≠ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ _ hn_le
    obtain ⟨a, ha1⟩ := exists_ne (1 : A)
    let H : Subgroup A := Subgroup.zpowers a
    by_cases hH : H = ⊤
    · let m : ℕ := orderOf a
      have hm_pos : 0 < m := orderOf_pos a
      have hm_ne1 : m ≠ 1 := by
        intro hm1
        exact ha1 (orderOf_eq_one_iff.mp hm1)
      have hm_gt1 : 1 < m := by omega
      let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
      have hζ₀_ne : ζ₀ ≠ 0 := Complex.exp_ne_zero _
      let ζ : ℂˣ := Units.mk0 ζ₀ hζ₀_ne
      have hζ_pow : ζ ^ m = 1 := by
        ext
        dsimp [ζ, ζ₀]
        rw [← Complex.exp_nat_mul]
        have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_div_cancel₀ _ hm0, Complex.exp_two_pi_mul_I]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        have h1' : ζ₀ = 1 := congrArg Units.val h1
        rw [show ζ₀ = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) from rfl,
          Complex.exp_eq_one_iff] at h1'
        rcases h1' with ⟨k, hk⟩
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk' : (2 * (Real.pi : ℂ) * Complex.I) * (1 : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (m : ℂ)) := by
          have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hk'' := congrArg (· * (m : ℂ)) hk
          rw [div_mul_cancel₀ _ hm0] at hk''
          calc
            (2 * (Real.pi : ℂ) * Complex.I) * 1
              = 2 * (Real.pi : ℂ) * Complex.I := mul_one _
            _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := hk''
            _ = (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (m : ℂ)) := by ring
        have hkm : (1 : ℂ) = ((k * (m : ℤ) : ℤ) : ℂ) := by
          simpa [Int.cast_mul, Int.cast_natCast] using mul_left_cancel₀ h2pi hk'
        have hkm_int : (1 : ℤ) = k * (m : ℤ) := by exact_mod_cast hkm
        have hm_le1 : (m : ℤ) ≤ 1 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hkm_int.symm with ⟨_, h⟩ | ⟨_, h⟩ <;>
            omega
        omega
      have hex : ∀ x : A, ∃ k : ℤ, a ^ k = x := by
        intro x
        have hx : x ∈ H := by rw [hH]; trivial
        exact Subgroup.mem_zpowers_iff.mp hx
      let toExp : A → ℤ := fun x => Classical.choose (hex x)
      have h_toExp : ∀ x : A, a ^ toExp x = x := fun x => Classical.choose_spec (hex x)
      have h_cong : ∀ k₁ k₂ : ℤ, a ^ k₁ = a ^ k₂ → ζ ^ k₁ = ζ ^ k₂ := by
        intro k₁ k₂ hk
        have hsub : a ^ (k₁ - k₂) = 1 := by
          rw [zpow_sub, hk, mul_inv_cancel]
        have hdvd : (m : ℤ) ∣ k₁ - k₂ := orderOf_dvd_iff_zpow_eq_one.mpr hsub
        rcases hdvd with ⟨q, hq⟩
        have hdiv : ζ ^ (k₁ - k₂) = 1 := by
          rw [hq, zpow_mul, zpow_natCast, hζ_pow, one_zpow]
        rw [zpow_sub, mul_inv_eq_one] at hdiv
        exact hdiv
      refine ⟨{
        toFun := fun x => ζ ^ toExp x
        map_one' := by
          have h0 : a ^ toExp 1 = a ^ (0 : ℤ) := by rw [h_toExp, zpow_zero]
          rw [h_cong _ _ h0, zpow_zero]
        map_mul' := fun x y => by
          have hm : a ^ toExp (x * y) = a ^ (toExp x + toExp y) := by
            rw [h_toExp, zpow_add, h_toExp, h_toExp]
          rw [h_cong _ _ hm, zpow_add]
      }, ?_⟩
      intro htriv
      have ha_triv := DFunLike.congr_fun htriv a
      have ha1' : a ^ toExp a = a ^ (1 : ℤ) := by rw [h_toExp, zpow_one]
      have hζ_a : ζ ^ toExp a = ζ := by rw [h_cong _ _ ha1', zpow_one]
      exact hζ_ne1 (hζ_a.symm.trans ha_triv)
    · have hQ_nontriv : Nontrivial (A ⧸ H) := by
        have hex_b : ∃ b : A, b ∉ H := by
          by_contra hall
          exact hH (eq_top_iff.mpr fun x _ => Classical.by_contradiction fun hx => hall ⟨x, hx⟩)
        rcases hex_b with ⟨b, hb⟩
        refine ⟨⟨(b : A ⧸ H), 1, ?_⟩⟩
        intro h
        exact hb ((QuotientGroup.eq_one_iff b).mp h)
      have hH_card : 2 ≤ Nat.card H := by
        let _ := Fintype.ofFinite H
        rw [Nat.card_eq_fintype_card]
        refine Fintype.one_lt_card_iff.mpr ⟨⟨1, H.one_mem⟩, ⟨a, Subgroup.mem_zpowers a⟩, ?_⟩
        intro h
        exact ha1 (congrArg Subtype.val h).symm
      have hQ_pos : 0 < Nat.card (A ⧸ H) := Nat.card_pos
      have h_mul : Nat.card H * Nat.card (A ⧸ H) = Nat.card A := by
        simpa [Subgroup.index_eq_card] using Subgroup.card_mul_index H
      have hlt : Nat.card (A ⧸ H) < n := by
        have : Nat.card (A ⧸ H) < Nat.card A := by nlinarith
        exact lt_of_lt_of_le this hn_le
      obtain ⟨φ, hφ⟩ := ih (Nat.card (A ⧸ H)) hlt (A ⧸ H) hQ_nontriv le_rfl
      refine ⟨φ.comp (QuotientGroup.mk' H), ?_⟩
      intro hcomp
      apply hφ
      exact MonoidHom.ext fun q => QuotientGroup.induction_on q fun x =>
        DFunLike.congr_fun hcomp x

end OMA.S_mo_211000_proof

open scoped commutatorElement in
open OMA.S_mo_211000_proof in
theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro hcomm χ
    have hle : commutator G ≤ χ.ker := by
      rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      simp
    rw [hcomm, top_le_iff] at hle
    exact MonoidHom.ext fun g => MonoidHom.mem_ker.mp (hle ▸ Subgroup.mem_top g)
  · intro htriv
    by_contra hne
    let Q := G ⧸ commutator G
    let _ : CommGroup Q :=
      { (inferInstance : Group Q) with
        mul_comm := fun x y => by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
          obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
          change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
          rw [QuotientGroup.eq]
          have hmem : ⁅b⁻¹, a⁻¹⁆ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
          simpa [commutatorElement_def, mul_assoc] using hmem }
    have hQ_nontriv : Nontrivial Q := by
      have hex_g : ∃ g : G, g ∉ commutator G := by
        by_contra hall
        exact hne (eq_top_iff.mpr fun x _ => Classical.by_contradiction fun hx => hall ⟨x, hx⟩)
      rcases hex_g with ⟨g, hg⟩
      refine ⟨⟨(g : Q), 1, ?_⟩⟩
      intro h
      exact hg ((QuotientGroup.eq_one_iff g).mp h)
    obtain ⟨ψ, hψ⟩ := exists_nontrivial_char_of_commGroup (Nat.card Q) Q hQ_nontriv le_rfl
    apply hψ
    exact MonoidHom.ext fun q => QuotientGroup.induction_on q fun g =>
      DFunLike.congr_fun (htriv (ψ.comp (QuotientGroup.mk' (commutator G)))) g
