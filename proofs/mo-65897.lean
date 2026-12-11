import OMAStatements.S_mo_65897
import Mathlib

namespace OMA.Helper
open Cardinal

lemma card_pi_real (m : ℕ) (hm : 1 ≤ m) : #(Fin m → ℝ) = 𝔠 := by
  rw [← Cardinal.mk_real]
  simp [Cardinal.power_nat_eq (Cardinal.aleph0_le_mk ℝ) hm]

lemma rank_of_card (E : Type) [AddCommGroup E] [Module ℚ E] (h : #E = 𝔠) :
    Module.rank ℚ E = 𝔠 := by
  rw [← h]
  apply Module.Free.rank_eq_mk_of_infinite_lt
  simp [h, Cardinal.aleph0_lt_continuum]

lemma part1 (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : Nonempty ((Fin m → ℝ) ≃+ (Fin n → ℝ)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq
    ((rank_of_card _ (card_pi_real m hm)).trans (rank_of_card _ (card_pi_real n hn)).symm)
  exact ⟨e.toAddEquiv⟩

lemma exists_equiv {E F : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
    (hE : #E = 𝔠) (hF : #F = 𝔠) (x : E) (y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ ψ : E ≃ₗ[ℚ] F, ψ x = y := by
  have compl : ∀ {G : Type} [AddCommGroup G] [Module ℚ G] (z : G) (hz : z ≠ 0) (W : Submodule ℚ G),
      #G = 𝔠 → IsCompl (ℚ ∙ z) W → Module.rank ℚ W = 𝔠 := by
    intro G _ _ z hz W hG hW
    apply rank_of_card
    have h1 := Cardinal.mk_congr (Submodule.prodEquivOfIsCompl _ _ hW).toEquiv
    rw [Cardinal.mk_prod, lift_id, lift_id, hG] at h1
    have hU : #(ℚ ∙ z) = ℵ₀ := by
      rw [← Cardinal.mk_congr (LinearEquiv.toSpanNonzeroSingleton ℚ G z hz).toEquiv]
      simp
    rw [hU] at h1
    rcases le_or_gt #W ℵ₀ with h | h
    · exfalso
      have : ℵ₀ * #W ≤ ℵ₀ * ℵ₀ := mul_le_mul' le_rfl h
      rw [h1, aleph0_mul_aleph0] at this
      exact absurd this (not_le.2 aleph0_lt_continuum)
    · rw [← h1, aleph0_mul_eq h.le]
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℚ ∙ x)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (ℚ ∙ y)
  obtain ⟨eW⟩ := nonempty_linearEquiv_of_rank_eq
    ((compl x hx W hE hW).trans (compl y hy W' hF hW').symm)
  let eU : (ℚ ∙ x) ≃ₗ[ℚ] (ℚ ∙ y) := (LinearEquiv.toSpanNonzeroSingleton ℚ E x hx).symm.trans
    (LinearEquiv.toSpanNonzeroSingleton ℚ F y hy)
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hW).symm.trans
    ((eU.prodCongr eW).trans (Submodule.prodEquivOfIsCompl _ _ hW')), ?_⟩
  have hxm : x ∈ (ℚ ∙ x) := Submodule.mem_span_singleton_self x
  have := Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hW (⟨x, hxm⟩ : ℚ ∙ x)
  have h1 : (LinearEquiv.toSpanNonzeroSingleton ℚ E x hx).symm ⟨x, hxm⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  simp only [LinearEquiv.trans_apply]
  rw [this]
  simp [eU, h1]

lemma key (k : ℕ) : Nonempty (AddCircle (1:ℝ) ≃+ AddCircle (1:ℝ) × (Fin k → ℝ)) := by
  have hF : #(ℝ × (Fin k → ℝ)) = 𝔠 := by
    rw [Cardinal.mk_congr (Fin.consEquiv (fun _ => ℝ))]
    exact card_pi_real (k+1) (by omega)
  obtain ⟨ψ, hψ⟩ := exists_equiv Cardinal.mk_real hF (1:ℝ) ((1:ℝ), (0 : Fin k → ℝ))
    one_ne_zero (by simp)
  have hψn : ∀ n : ℤ, ψ (n : ℝ) = ((n : ℝ), 0) := by
    intro n
    have := map_zsmul ψ n 1
    simpa [hψ] using this
  let f0 : ℝ →+ AddCircle (1:ℝ) × (Fin k → ℝ) :=
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))).prodMap (AddMonoidHom.id _)).comp
      ψ.toLinearMap.toAddMonoidHom
  have hf0 : ∀ x, f0 x = ((((ψ x).1 : ℝ) : AddCircle (1:ℝ)), (ψ x).2) := fun x => rfl
  have hker : AddSubgroup.zmultiples (1:ℝ) ≤ f0.ker := by
    rintro _ ⟨n, rfl⟩
    rw [AddMonoidHom.mem_ker, hf0]
    simp [hψn]
  let f : AddCircle (1:ℝ) →+ AddCircle (1:ℝ) × (Fin k → ℝ) := QuotientAddGroup.lift _ f0 hker
  have hf : ∀ x : ℝ, f (x : AddCircle (1:ℝ)) = f0 x := fun x => rfl
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    induction a using QuotientAddGroup.induction_on with
    | H x =>
    rw [hf, hf0, Prod.ext_iff] at ha
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 h1
    have : ψ x = ψ (n : ℝ) := by
      rw [hψn]
      refine Prod.ext ?_ ?_
      · simpa using hn.symm
      · simpa using h2
    have hx : x = n := ψ.injective this
    show ((x : ℝ) : AddCircle (1:ℝ)) = 0
    rw [hx, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  · rintro ⟨a, v⟩
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    refine ⟨((ψ.symm (a, v) : ℝ) : AddCircle (1:ℝ)), ?_⟩
    rw [hf, hf0]
    simp

lemma piT (m k : ℕ) :
    Nonempty ((Fin (m+1) → AddCircle (1:ℝ)) ≃+ OMA.S_mo_65897.AbelianLieGroup (m+1) k) := by
  obtain ⟨φ⟩ := key k
  let s : (Fin (m+1) → AddCircle (1:ℝ)) ≃+ (Fin m → AddCircle (1:ℝ)) × AddCircle (1:ℝ) :=
    ((LinearEquiv.piCongrLeft ℤ (fun _ : Fin (m+1) => AddCircle (1:ℝ)) finSumFinEquiv).symm.trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin 1) ℤ (AddCircle (1:ℝ))).trans
        ((LinearEquiv.refl ℤ _).prodCongr
          (LinearEquiv.funUnique (Fin 1) ℤ (AddCircle (1:ℝ)))))).toAddEquiv
  exact ⟨s.trans (((AddEquiv.refl _).prodCongr φ).trans
    (AddEquiv.prodAssoc.symm.trans (s.symm.prodCongr (AddEquiv.refl _))))⟩

lemma torsT : Nat.card {t : AddCircle (1:ℝ) // t + t = 0} = 2 := by
  have h : ∀ t : AddCircle (1:ℝ), t + t = 0 ↔
      t ∈ ({0, ((1/2:ℝ) : AddCircle (1:ℝ))} : Set (AddCircle (1:ℝ))) := by
    intro t
    induction t using QuotientAddGroup.induction_on with
    | H x =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change ((x : ℝ) : AddCircle (1:ℝ)) + (x : AddCircle (1:ℝ)) = 0 ↔
      ((x : ℝ) : AddCircle (1:ℝ)) = 0 ∨ ((x : ℝ) : AddCircle (1:ℝ)) = ((1/2:ℝ) : AddCircle (1:ℝ))
    rw [← AddCircle.coe_add, ← sub_eq_zero (b := ((1/2:ℝ) : AddCircle (1:ℝ))), ← AddCircle.coe_sub,
      AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
    constructor
    · rintro ⟨n, hn⟩
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left; exact ⟨m, by push_cast at hn; linarith⟩
      · right; exact ⟨m, by push_cast at hn; linarith⟩
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
      · exact ⟨2 * n, by push_cast; linarith⟩
      · exact ⟨2 * n + 1, by push_cast; linarith⟩
  have hne : (0 : AddCircle (1:ℝ)) ≠ ((1/2:ℝ) : AddCircle (1:ℝ)) := by
    intro h0
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 h0.symm
    simp only [zsmul_eq_mul, mul_one] at hn
    have : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; rw [hn]; norm_num
    have : (2 * n : ℤ) = 1 := by exact_mod_cast this
    omega
  calc Nat.card {t : AddCircle (1:ℝ) // t + t = 0}
      = Nat.card (({0, ((1/2:ℝ) : AddCircle (1:ℝ))} : Set (AddCircle (1:ℝ)))) :=
        Nat.card_congr (Equiv.subtypeEquivRight h)
    _ = 2 := by rw [Nat.card_coe_set_eq, Set.ncard_pair hne]

lemma tors (n k : ℕ) : Nat.card {x : OMA.S_mo_65897.AbelianLieGroup n k // x + x = 0} = 2 ^ n := by
  have e : {x : OMA.S_mo_65897.AbelianLieGroup n k // x + x = 0} ≃
      (Fin n → {t : AddCircle (1:ℝ) // t + t = 0}) × (Fin k → {r : ℝ // r + r = 0}) :=
    (Equiv.subtypeEquivRight (fun x => by simp only [Prod.ext_iff, funext_iff]; rfl)).trans
      ((Equiv.subtypeProdEquivProd).trans
        (Equiv.prodCongr Equiv.subtypePiEquivPi Equiv.subtypePiEquivPi))
  have h1 : Nat.card {r : ℝ // r + r = 0} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, by simp⟩, fun ⟨r, hr⟩ => by ext; simp only; linarith⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_pi, Nat.card_pi, torsT, h1]
  simp

end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_65897.main := by
  refine ⟨part1, tors, ?_, ?_⟩
  · intro n k hn hk
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨piT m k, ⟨fun h => ?_⟩⟩
    have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
    have hc : IsCompact (Set.range (fun x => (h x).2 ⟨0, hk⟩)) :=
      isCompact_range ((continuous_apply _).comp (continuous_snd.comp h.continuous))
    have hr : Set.range (fun x => (h x).2 ⟨0, hk⟩) = Set.univ :=
      Set.eq_univ_of_forall (fun r => ⟨h.symm (0, fun _ => r), by simp⟩)
    rw [hr] at hc
    exact noncompact_univ ℝ hc
  · intro n₁ k₁ n₂ k₂ h1 h2
    constructor
    · rintro ⟨e⟩
      have := Nat.card_congr (e.toEquiv.subtypeEquiv (p := fun x => x + x = 0)
        (q := fun y => y + y = 0) (fun x => by
          show x + x = 0 ↔ e x + e x = 0
          rw [← map_add, AddEquiv.map_eq_zero_iff]))
      rw [tors, tors] at this
      exact Nat.pow_right_injective le_rfl this
    · rintro rfl
      cases n₁ with
      | zero =>
        obtain ⟨e⟩ := part1 k₁ k₂ (by omega) (by omega)
        let u : ∀ k, OMA.S_mo_65897.AbelianLieGroup 0 k ≃+ (Fin k → ℝ) :=
          fun k => (LinearEquiv.uniqueProd (R := ℤ)).toAddEquiv
        exact ⟨(u k₁).trans (e.trans (u k₂).symm)⟩
      | succ m => exact ⟨(piT m k₁).some.symm.trans (piT m k₂).some⟩
