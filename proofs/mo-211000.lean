import OMAStatements.S_mo_211000
import Mathlib

namespace OMA.S_mo_211000

open scoped commutatorElement

private lemma nontrivial_quotient_of_ne_top {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊤) : Nontrivial (G ⧸ N) := by
  have hex : ∃ x : G, x ∉ N := by
    by_contra hall
    push Not at hall
    exact hN (eq_top_iff.2 fun x _ => hall x)
  rcases hex with ⟨x, hx⟩
  exact ⟨QuotientGroup.mk x, 1, fun h => hx ((QuotientGroup.eq_one_iff x).1 h)⟩

private lemma exists_char_of_nontrivial_comm {Q : Type} [CommGroup Q] [Finite Q] [Nontrivial Q] :
    ∃ ψ : Q →* ℂˣ, ψ ≠ 1 := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let propSubs : Finset (Subgroup Q) := Finset.univ.filter (fun H : Subgroup Q => H ≠ ⊤)
  have hne : propSubs.Nonempty := ⟨⊥, Finset.mem_filter.2 ⟨Finset.mem_univ ⊥, bot_ne_top⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image propSubs (fun H => Fintype.card H) hne
  have hM_ne_top : M ≠ ⊤ := (Finset.mem_filter.1 hM_mem).2
  have : Nontrivial (Q ⧸ M) := nontrivial_quotient_of_ne_top M hM_ne_top
  obtain ⟨g, hg_ne⟩ := exists_ne (1 : Q ⧸ M)
  have hgen : Subgroup.zpowers g = ⊤ := by
    by_contra hne_top
    let H : Subgroup Q := (Subgroup.zpowers g).comap (QuotientGroup.mk' M)
    have hM_lt_H : M < H := by
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        change QuotientGroup.mk' M x ∈ Subgroup.zpowers g
        have : QuotientGroup.mk' M x = 1 := (QuotientGroup.eq_one_iff x).2 hx
        rw [this]
        exact Subgroup.one_mem _
      · intro hEq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M g
        have hxH : x ∈ H := ⟨1, by simp⟩
        rw [← hEq] at hxH
        exact hg_ne ((QuotientGroup.eq_one_iff x).2 hxH)
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      apply hne_top
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M q
      have hx : x ∈ H := by rw [htop]; trivial
      exact hx
    have hcard_lt : Fintype.card M < Fintype.card H :=
      Set.card_lt_card (SetLike.coe_ssubset_coe.2 hM_lt_H)
    have hle := hM_max H (Finset.mem_filter.2 ⟨Finset.mem_univ H, hH_ne_top⟩)
    omega
  let _ : Fintype (Q ⧸ M) := Fintype.ofFinite (Q ⧸ M)
  set m : ℕ := orderOf g
  have hm_pos : 0 < m := orderOf_pos g
  have hm_gt1 : 1 < m := by
    have hne1 : m ≠ 1 := fun h1 => hg_ne (orderOf_eq_one_iff.1 h1)
    omega
  let ζ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / m)) (Complex.exp_ne_zero _)
  have hζ_pow : ζ ^ m = 1 := by
    apply Units.ext
    change Complex.exp (2 * Real.pi * Complex.I / m) ^ m = 1
    rw [← Complex.exp_nat_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hm_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    have hval : Complex.exp (2 * Real.pi * Complex.I / m) = 1 := congrArg Units.val h1
    rw [Complex.exp_eq_one_iff] at hval
    rcases hval with ⟨k, hk⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1eq : (1 / (m : ℂ)) = (k : ℂ) := by
      have : (1 / (m : ℂ)) * (2 * Real.pi * Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        calc (1 / (m : ℂ)) * (2 * Real.pi * Complex.I) = 2 * Real.pi * Complex.I / (m : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      exact mul_right_cancel₀ hpi this
    have hkm : (k : ℂ) * (m : ℂ) = 1 := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
      calc (k : ℂ) * (m : ℂ) = (1 / (m : ℂ)) * (m : ℂ) := by rw [← h1eq]
        _ = 1 := one_div_mul_cancel hm_ne
    have hkmZ : k * (m : ℤ) = 1 := by exact_mod_cast hkm
    have hm_dvd : (m : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have hm_le : m ≤ 1 := by
      have := Int.le_of_dvd one_pos hm_dvd
      omega
    omega
  have hpow_well : ∀ a b : ℤ, g ^ a = g ^ b → ζ ^ a = ζ ^ b := by
    intro a b hab
    have hdvd : (m : ℤ) ∣ (a - b) := by
      have h1 : g ^ (a - b) = 1 := by rw [zpow_sub, hab, mul_inv_cancel]
      exact orderOf_dvd_iff_zpow_eq_one.2 h1
    rcases hdvd with ⟨c, hc⟩
    have hdiff : ζ ^ (a - b) = 1 := by
      rw [hc, zpow_mul, zpow_natCast, hζ_pow, one_zpow]
    rw [zpow_sub] at hdiff
    exact mul_inv_eq_one.1 hdiff
  have hex : ∀ q : Q ⧸ M, ∃ a : ℤ, g ^ a = q := fun q => by
    have : q ∈ Subgroup.zpowers g := by rw [hgen]; trivial
    exact this
  let φ : (Q ⧸ M) →* ℂˣ :=
    { toFun := fun q => ζ ^ (Classical.choose (hex q))
      map_one' := by
        have h0 : g ^ (Classical.choose (hex 1)) = g ^ (0 : ℤ) := by
          simpa using Classical.choose_spec (hex 1)
        simpa using hpow_well _ 0 h0
      map_mul' := fun q1 q2 => by
        have h1 := Classical.choose_spec (hex q1)
        have h2 := Classical.choose_spec (hex q2)
        have h12 := Classical.choose_spec (hex (q1 * q2))
        have hsum : g ^ (Classical.choose (hex (q1 * q2))) =
            g ^ (Classical.choose (hex q1) + Classical.choose (hex q2)) := by
          rw [zpow_add, h1, h2, h12]
        rw [hpow_well _ _ hsum, zpow_add] }
  refine ⟨φ.comp (QuotientGroup.mk' M), ?_⟩
  intro h1
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective M g
  have hval := congrArg (fun f : Q →* ℂˣ => f x) h1
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply, hx] at hval
  have hg1 : g ^ (Classical.choose (hex g)) = g ^ (1 : ℤ) := by
    simpa using Classical.choose_spec (hex g)
  have hφg : φ g = ζ := by
    change ζ ^ (Classical.choose (hex g)) = ζ
    simpa using hpow_well _ 1 hg1
  rw [hφg] at hval
  exact hζ_ne1 hval

private theorem main_proof :
    ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ ↔ ∀ χ : G →* ℂˣ, χ = 1 := by
  intro G _ _
  constructor
  · intro hperf χ
    have hle : commutator G ≤ χ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      change χ ⁅a, b⁆ = 1
      simp only [commutatorElement_def, map_mul, map_inv]
      rw [mul_comm (χ a) (χ b)]
      group
    rw [hperf] at hle
    exact MonoidHom.ext fun g => hle (Subgroup.mem_top g)
  · intro hall
    by_contra hne
    have : Nontrivial (G ⧸ commutator G) := nontrivial_quotient_of_ne_top (commutator G) hne
    let _ : CommGroup (G ⧸ commutator G) :=
      { (inferInstance : Group (G ⧸ commutator G)) with
        mul_comm := fun a b => by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) a
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) b
          rw [← map_mul, ← map_mul]
          change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
          rw [QuotientGroup.eq]
          have hmem : ⁅y⁻¹, x⁻¹⁆ ∈ commutator G := by
            rw [commutator_eq_closure]
            exact Subgroup.subset_closure ⟨y⁻¹, x⁻¹, rfl⟩
          have heq : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
            simp only [commutatorElement_def]
            group
          rw [heq]
          exact hmem }
    obtain ⟨ψ, hψ⟩ := exists_char_of_nontrivial_comm (Q := G ⧸ commutator G)
    have htriv := hall (ψ.comp (QuotientGroup.mk' (commutator G)))
    apply hψ
    apply MonoidHom.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) q
    have := congrArg (fun f : G →* ℂˣ => f x) htriv
    simpa using this

end OMA.S_mo_211000

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := OMA.S_mo_211000.main_proof
