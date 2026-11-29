import OMAStatements.S_mo_306151
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Proof of OMA.S_mo_306151.main: characterization of ideal separation by
comaximal ideals with zero product, and a counterexample in ℤ × ℤ showing
that pairwise comaximality and lifting do not imply separation. -/

namespace OMA.P_mo_306151

private lemma separates_iff {R : Type} [CommRing R] (I K : Ideal R) :
    OMA.S_mo_306151.Separates I K ↔
      ∃ U V : Ideal R, U ≤ I ∧ V ≤ K ∧ IsCoprime U V ∧ U * V = ⊥ := by
  constructor
  · rintro ⟨h, hI, hidem, hK⟩
    refine ⟨Ideal.span {h}, Ideal.span {1 - h}, ?_, ?_, ?_, ?_⟩
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hI)
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hK)
    · rw [Ideal.isCoprime_iff_exists]
      exact ⟨h, Ideal.subset_span rfl, 1 - h, Ideal.subset_span rfl, by ring⟩
    · rw [Ideal.span_mul_span, Set.singleton_mul_singleton]
      have hmul : h * (1 - h) = 0 := by
        calc
          h * (1 - h) = h - h * h := by ring
          _ = h - h := by rw [hidem.eq]
          _ = 0 := sub_self h
      rw [hmul, Ideal.span_singleton_eq_bot]
  · rintro ⟨U, V, hUI, hVK, hcop, hmul⟩
    rw [Ideal.isCoprime_iff_exists] at hcop
    rcases hcop with ⟨u, huU, v, hvV, huv⟩
    have huv0 : u * v = 0 := by
      have hmem : u * v ∈ U * V := Ideal.mul_mem_mul huU hvV
      rw [hmul, Ideal.mem_bot] at hmem
      exact hmem
    have h1u : 1 - u = v := by
      calc
        1 - u = (u + v) - u := by rw [huv]
        _ = v := by ring
    refine ⟨u, hUI huU, ?_, ?_⟩
    · show u * u = u
      calc
        u * u = u * (u + v) - u * v := by ring
        _ = u * 1 - 0 := by rw [huv, huv0]
        _ = u := by ring
    · rw [h1u]
      exact hVK hvV

private def idealI : Ideal (ℤ × ℤ) where
  carrier := {x | (2 : ℤ) ∣ x.1}
  add_mem' := fun hx hy => dvd_add hx hy
  zero_mem' := dvd_zero 2
  smul_mem' := fun c _ hx => dvd_mul_of_dvd_right hx c.1

private def idealK : Ideal (ℤ × ℤ) where
  carrier := {x | (3 : ℤ) ∣ x.1}
  add_mem' := fun hx hy => dvd_add hx hy
  zero_mem' := dvd_zero 3
  smul_mem' := fun c _ hx => dvd_mul_of_dvd_right hx c.1

private def idealJ : Ideal (ℤ × ℤ) where
  carrier := {x | x.2 = 0}
  add_mem' := fun hx hy => by
    change _ + _ = 0
    change _ = 0 at hx hy
    rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c _ hx => by
    change c.2 * _ = 0
    change _ = 0 at hx
    rw [hx, mul_zero]

private lemma lifts_I_J : OMA.S_mo_306151.Lifts idealI idealJ := by
  intro x _
  have hmod : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · refine ⟨(0, 0), rfl, by ext <;> norm_num, ?_⟩
    change (2 : ℤ) ∣ x.1 - 0
    exact ⟨x.1 / 2, by omega⟩
  · refine ⟨(1, 0), rfl, by ext <;> norm_num, ?_⟩
    change (2 : ℤ) ∣ x.1 - 1
    exact ⟨x.1 / 2, by omega⟩

private lemma lifts_K_J : OMA.S_mo_306151.Lifts idealK idealJ := by
  intro x hx
  rcases hx with ⟨k, hk⟩
  have hk' : x.1 ^ 2 - x.1 = 3 * k := hk
  have hmod : x.1 % 3 = 0 ∨ x.1 % 3 = 1 ∨ x.1 % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · refine ⟨(0, 0), rfl, by ext <;> norm_num, ?_⟩
    change (3 : ℤ) ∣ x.1 - 0
    exact ⟨x.1 / 3, by omega⟩
  · refine ⟨(1, 0), rfl, by ext <;> norm_num, ?_⟩
    change (3 : ℤ) ∣ x.1 - 1
    exact ⟨x.1 / 3, by omega⟩
  · exfalso
    have hx1 : x.1 = 3 * (x.1 / 3) + 2 := by omega
    have hcontra : 3 * (3 * (x.1 / 3) ^ 2 + 3 * (x.1 / 3) - k) + 2 = 0 := by
      rw [hx1] at hk'
      linarith
    omega

private lemma not_separates_I_K : ¬ OMA.S_mo_306151.Separates idealI idealK := by
  rintro ⟨h, hI, hidem, hK⟩
  have h1 : h.1 * h.1 = h.1 := congrArg Prod.fst hidem.eq
  have hfac : h.1 * (h.1 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1'
  · have hK' : (3 : ℤ) ∣ 1 - h.1 := hK
    rw [h0, sub_zero] at hK'
    exact (by decide : ¬ ((3 : ℤ) ∣ 1)) hK'
  · have h1'' : h.1 = 1 := sub_eq_zero.mp h1'
    have hI' : (2 : ℤ) ∣ h.1 := hI
    rw [h1''] at hI'
    exact (by decide : ¬ ((2 : ℤ) ∣ 1)) hI'

end OMA.P_mo_306151

theorem OMA.solution : type_of% @OMA.S_mo_306151.main := by
  refine ⟨fun R _ I K => OMA.P_mo_306151.separates_iff I K, ?_⟩
  refine ⟨ℤ × ℤ, inferInstance, OMA.P_mo_306151.idealI, OMA.P_mo_306151.idealJ,
    OMA.P_mo_306151.idealK, ?_, ?_, ?_, ?_, ?_, ?_,
    OMA.P_mo_306151.lifts_I_J, OMA.P_mo_306151.lifts_K_J, OMA.P_mo_306151.not_separates_I_K⟩
  · intro h
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ OMA.P_mo_306151.idealI := h.symm ▸ Submodule.mem_top
    exact (by decide : ¬ ((2 : ℤ) ∣ 1)) h1
  · intro h
    have h1 : ((0 : ℤ), (1 : ℤ)) ∈ OMA.P_mo_306151.idealJ := h.symm ▸ Submodule.mem_top
    exact (by decide : (1 : ℤ) ≠ 0) h1
  · intro h
    have h1 : ((1 : ℤ), (0 : ℤ)) ∈ OMA.P_mo_306151.idealK := h.symm ▸ Submodule.mem_top
    exact (by decide : ¬ ((3 : ℤ) ∣ 1)) h1
  · rw [Ideal.isCoprime_iff_exists]
    exact ⟨(0, 1), dvd_zero 2, (1, 0), rfl, by ext <;> norm_num⟩
  · rw [Ideal.isCoprime_iff_exists]
    exact ⟨(-2, 1), ⟨-1, by norm_num⟩, (3, 0), ⟨1, by norm_num⟩, by ext <;> norm_num⟩
  · rw [Ideal.isCoprime_iff_exists]
    exact ⟨(1, 0), rfl, (0, 1), dvd_zero 3, by ext <;> norm_num⟩
