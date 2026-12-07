import OMAReductions.R_OpenQuantumProblem35_ame_10_6_open_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Proof of `H2` for `OpenQuantumProblem35.ame_10_6_open.R1` (35 points).
-/

open scoped BigOperators
open OpenQuantumProblem35

private lemma mul_conjTranspose_eq_smul_one_iff {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (c : ℂ) (hc : c ≠ 0) :
    A * A.conjTranspose = c • (1 : Matrix α α ℂ) →
      A.conjTranspose * A = c • (1 : Matrix α α ℂ) := by
  intro h
  have h1 : A * (c⁻¹ • A.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hdet : IsUnit A.det := by
    have hd : A.det * (c⁻¹ • A.conjTranspose).det = 1 := by
      rw [← Matrix.det_mul, h1, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  have hinv_left : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hinv_eq : A⁻¹ = c⁻¹ • A.conjTranspose := by
    calc
      A⁻¹ = A⁻¹ * (A * (c⁻¹ • A.conjTranspose)) := by rw [h1, Matrix.mul_one]
      _ = (A⁻¹ * A) * (c⁻¹ • A.conjTranspose) := by rw [Matrix.mul_assoc]
      _ = c⁻¹ • A.conjTranspose := by rw [hinv_left, Matrix.one_mul]
  have h2 : (c⁻¹ • A.conjTranspose) * A = 1 := hinv_eq ▸ hinv_left
  calc
    A.conjTranspose * A = c • ((c⁻¹ • A.conjTranspose) * A) := by
      rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • (1 : Matrix α α ℂ) := by rw [h2]

private lemma cut_transpose_mul {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k) :
    let A : Matrix (Config k d) (Config k d) ℂ := fun x z =>
      ψ (fun t =>
        if ht : t ∈ S then
          x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else
          z ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩))
    let B : Matrix (Config k d) (Config k d) ℂ := fun x z =>
      ψ (fun t =>
        if ht : t ∈ Sᶜ then
          x ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, ht⟩)
        else
          z ((S.orderIsoOfFin hS).symm ⟨t, by simpa using ht⟩))
    ∀ x y : Config k d, (A * A.conjTranspose) x y = (B.conjTranspose * B) y x := by
  intro A B x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hAx : A x z = B z x := by
    dsimp [A, B]
    refine congrArg ψ (funext fun t => ?_)
    by_cases ht : t ∈ S
    · have htc : t ∉ Sᶜ := by simpa using ht
      simp [ht, htc]
    · have htc : t ∈ Sᶜ := by simpa using ht
      simp [ht, htc]
  have hAy : A y z = B z y := by
    dsimp [A, B]
    refine congrArg ψ (funext fun t => ?_)
    by_cases ht : t ∈ S
    · have htc : t ∉ Sᶜ := by simpa using ht
      simp [ht, htc]
    · have htc : t ∈ Sᶜ := by simpa using ht
      simp [ht, htc]
  rw [hAx, hAy, mul_comm]

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_6_open_R1.H2 := by
  classical
  intro k d hk hd ψ hcuts
  have hd_pos : 0 < d := by omega
  have hcard_ne : (Fintype.card (Config k d) : ℂ) ≠ 0 := by
    simp [Config, hd_pos.ne']
  have hc_ne : ((Fintype.card (Config k d) : ℂ)⁻¹) ≠ 0 := inv_ne_zero hcard_ne
  -- Helper: any k-subset S (with or without 0) satisfies A_S * A_Sᴴ = maximallyMixed k d
  have hcut_any : ∀ (S : Finset (Fin (2 * k))) (hS : S.card = k),
      let hSc : Sᶜ.card = k := by
        have hc := Finset.card_compl S
        simp only [Fintype.card_fin] at hc
        omega
      let A : Matrix (Config k d) (Config k d) ℂ := fun x z =>
        ψ (fun t =>
          if ht : t ∈ S then
            x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else
            z ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩))
      A * A.conjTranspose = maximallyMixed k d := by
    intro S hS hSc A
    by_cases h0 : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S
    · exact hcuts S hS h0
    · have h0c : (⟨0, by omega⟩ : Fin (2 * k)) ∈ Sᶜ := by simpa using h0
      have hB := hcuts Sᶜ hSc h0c
      have hB' := mul_conjTranspose_eq_smul_one_iff _ _ hc_ne hB
      let B : Matrix (Config k d) (Config k d) ℂ := fun x z =>
        ψ (fun t =>
          if ht : t ∈ Sᶜ then
            x ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, ht⟩)
          else
            z ((S.orderIsoOfFin hS).symm ⟨t, by simpa using ht⟩))
      have hB_eq : B = fun x z =>
          ψ (fun t =>
            if ht : t ∈ Sᶜ then
              x ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, ht⟩)
            else
              z ((Sᶜᶜ.orderIsoOfFin (by simpa [compl_compl] using hS)).symm ⟨t, by simpa using ht⟩)) := by
        have h_iso : ∀ (T : Finset (Fin (2 * k))) (hT : T.card = k) (hTS : T = S) (t : Fin (2 * k))
            (htT : t ∈ T), (T.orderIsoOfFin hT).symm ⟨t, htT⟩ = (S.orderIsoOfFin hS).symm ⟨t, hTS ▸ htT⟩ := by
          rintro T hT rfl t htT
          rfl
        ext x z
        refine congrArg ψ (funext fun t => ?_)
        by_cases ht : t ∈ Sᶜ
        · simp [ht]
        · simp only [ht, ↓reduceDIte]
          exact congrArg z (h_iso Sᶜᶜ _ (compl_compl S) t (by simpa using ht)).symm
      ext x y
      rw [cut_transpose_mul ψ S hS hSc x y]
      change (B.conjTranspose * B) y x = maximallyMixed k d x y
      rw [hB_eq]
      have hyx := congrArg (fun M : Matrix (Config k d) (Config k d) ℂ => M y x) hB'
      rw [hyx]
      simp [maximallyMixed, Matrix.one_apply, eq_comm]
  -- Part 1: IsNormalized ψ
  have hnorm : IsNormalized ψ := by
    rw [isNormalized_iff_norm_sq_eq_one]
    let S0 : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => t.1 < k)
    have hS0 : S0.card = k := by
      have himg : S0 = Finset.univ.image (fun i : Fin k => (⟨i.1, by omega⟩ : Fin (2 * k))) := by
        ext t
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ht
          exact ⟨⟨t.1, ht⟩, rfl⟩
        · rintro ⟨i, rfl⟩
          exact i.2
      rw [himg, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (Fin.mk.inj hab)), Finset.card_fin]
    have hS0c : S0ᶜ.card = k := by
      have hc := Finset.card_compl S0
      simp only [Fintype.card_fin] at hc
      omega
    have hA0 := hcut_any S0 hS0
    dsimp only at hA0
    let e : Config k d × Config k d ≃ Config (2 * k) d :=
      { toFun := fun xz t =>
          if ht : t ∈ S0 then
            xz.1 ((S0.orderIsoOfFin hS0).symm ⟨t, ht⟩)
          else
            xz.2 ((S0ᶜ.orderIsoOfFin hS0c).symm ⟨t, by simpa using ht⟩)
        invFun := fun c =>
          (fun i => c (S0.orderIsoOfFin hS0 i).1, fun j => c (S0ᶜ.orderIsoOfFin hS0c j).1)
        left_inv := fun ⟨x, z⟩ => Prod.ext
          (funext fun i => by
            dsimp only
            have hi : (S0.orderIsoOfFin hS0 i).1 ∈ S0 := (S0.orderIsoOfFin hS0 i).2
            rw [dif_pos hi]
            exact congrArg x ((S0.orderIsoOfFin hS0).symm_apply_apply i))
          (funext fun j => by
            dsimp only
            have hj : (S0ᶜ.orderIsoOfFin hS0c j).1 ∉ S0 :=
              Finset.mem_compl.mp (S0ᶜ.orderIsoOfFin hS0c j).2
            rw [dif_neg hj]
            exact congrArg z ((S0ᶜ.orderIsoOfFin hS0c).symm_apply_apply j))
        right_inv := fun c => by
          funext t
          dsimp only
          by_cases ht : t ∈ S0
          · rw [dif_pos ht]
            exact congrArg c (congrArg Subtype.val ((S0.orderIsoOfFin hS0).apply_symm_apply ⟨t, ht⟩))
          · rw [dif_neg ht]
            exact congrArg c (congrArg Subtype.val ((S0ᶜ.orderIsoOfFin hS0c).apply_symm_apply ⟨t, by simpa using ht⟩)) }
    have htr : (∑ x : Config k d, ∑ z : Config k d, (‖ψ (e (x, z))‖ ^ 2 : ℂ)) =
        (∑ x : Config k d, (maximallyMixed k d x x : ℂ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hxx' : (∑ z : Config k d, ψ (e (x, z)) * star (ψ (e (x, z)))) = maximallyMixed k d x x :=
        congrArg (fun M : Matrix (Config k d) (Config k d) ℂ => M x x) hA0
      rw [← hxx']
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have htr_rhs : (∑ x : Config k d, (maximallyMixed k d x x : ℂ)) = 1 := by
      simp only [maximallyMixed, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_ne]
    rw [htr_rhs] at htr
    have hsum_prod : (∑ xz : Config k d × Config k d, ‖ψ (e xz)‖ ^ 2) = 1 := by
      have hre : ((∑ xz : Config k d × Config k d, ‖ψ (e xz)‖ ^ 2 : ℝ) : ℂ) = 1 := by
        push_cast
        rw [Fintype.sum_prod_type]
        exact htr
      exact_mod_cast hre
    have hsum_all : (∑ c : Config (2 * k) d, ‖ψ c‖ ^ 2) = 1 := by
      rw [← hsum_prod]
      exact (Equiv.sum_comp e (fun c => ‖ψ c‖ ^ 2)).symm
    rw [PiLp.norm_sq_eq_of_L2]
    simpa [Real.norm_eq_abs, sq_abs] using hsum_all
  -- Part 2: HasMaximallyMixedFirstReduction for every permutation π
  refine ⟨hnorm, fun π => ?_⟩
  have h2k : (2 * k) / 2 = k := by omega
  have hk_le : (2 * k) / 2 ≤ 2 * k := Nat.div_le_self (2 * k) 2
  rw [HasMaximallyMixedFirstReduction]
  let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => (π t).1 < k)
  have hS : S.card = k := by
    let f : Fin k → Fin (2 * k) := fun i => π.symm ⟨i.1, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab => by
      have := π.symm.injective hab
      exact Fin.ext (Fin.mk.inj this)
    have himg : S = Finset.univ.image f := by
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro ht
        exact ⟨⟨(π t).1, ht⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        simp
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hSc : Sᶜ.card = k := by
    have hc := Finset.card_compl S
    simp only [Fintype.card_fin] at hc
    omega
  have hAS := hcut_any S hS
  dsimp only at hAS
  let pS : Fin k ≃ S :=
    { toFun := fun i => ⟨π.symm ⟨i.1, by omega⟩, by simp [S]⟩
      invFun := fun t => ⟨(π t.1).1, (Finset.mem_filter.mp t.2).2⟩
      left_inv := fun i => by ext; simp
      right_inv := fun t => by ext; simp }
  let pSc : Fin (2 * k - (2 * k) / 2) ≃ ↥(Sᶜ) :=
    { toFun := fun j => ⟨π.symm ⟨(2 * k) / 2 + j.1, by omega⟩, by
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply]
        omega⟩
      invFun := fun t => ⟨(π t.1).1 - (2 * k) / 2, by
        have ht := Finset.mem_compl.mp t.2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
        omega⟩
      left_inv := fun j => by
        ext
        simp only [Equiv.apply_symm_apply]
        omega
      right_inv := fun t => by
        have ht := Finset.mem_compl.mp t.2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
        have h1 : (2 * k) / 2 + ((π t.1).1 - (2 * k) / 2) = (π t.1).1 := by omega
        have h2 : (⟨(2 * k) / 2 + ((π t.1).1 - (2 * k) / 2), by omega⟩ : Fin (2 * k)) = π t.1 :=
          Fin.ext h1
        apply Subtype.ext
        change π.symm ⟨(2 * k) / 2 + ((π t.1).1 - (2 * k) / 2), _⟩ = t.1
        rw [h2, Equiv.symm_apply_apply] }
  let eL : Fin ((2 * k) / 2) ≃ Fin k := (Fin.castOrderIso h2k).toEquiv
  let qS : Fin ((2 * k) / 2) ≃ Fin k := eL.trans (pS.trans (S.orderIsoOfFin hS).symm.toEquiv)
  let qSc : Fin (2 * k - (2 * k) / 2) ≃ Fin k := pSc.trans (Sᶜ.orderIsoOfFin hSc).symm.toEquiv
  let σL : Config ((2 * k) / 2) d ≃ Config k d := Equiv.piCongrLeft' (fun _ => Fin d) qS
  let σR : Config (2 * k - (2 * k) / 2) d ≃ Config k d := Equiv.piCongrLeft' (fun _ => Fin d) qSc
  have hmatch : ∀ (u : Config ((2 * k) / 2) d) (w : Config (2 * k - (2 * k) / 2) d) (t : Fin (2 * k)),
      combineFirst ((2 * k) / 2) hk_le u w (π t) =
        if ht : t ∈ S then
          (σL u) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else
          (σR w) ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩) := by
    intro u w t
    by_cases ht : t ∈ S
    · have hlt : (π t).1 < (2 * k) / 2 := by
        have := (Finset.mem_filter.mp ht).2
        omega
      rw [dif_pos ht]
      simp only [combineFirst, hlt, ↓reduceDIte]
      have hq : qS ⟨(π t).1, hlt⟩ = (S.orderIsoOfFin hS).symm ⟨t, ht⟩ := by
        dsimp [qS, eL, pS]
        congr 1
        apply Subtype.ext
        change π.symm ⟨(π t).1, _⟩ = t
        have h2 : (⟨(π t).1, by omega⟩ : Fin (2 * k)) = π t := Fin.ext rfl
        rw [h2, Equiv.symm_apply_apply]
      rw [← hq]
      dsimp only [σL]
      rw [Equiv.piCongrLeft'_apply, qS.symm_apply_apply]
    · have hge : ¬ (π t).1 < (2 * k) / 2 := by
        have hmem := Finset.mem_compl.mp (by simpa using ht : t ∈ Sᶜ)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hmem
        omega
      rw [dif_neg ht]
      simp only [combineFirst, hge, ↓reduceDIte]
      have hq : qSc ⟨(π t).1 - (2 * k) / 2, by omega⟩ = (Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩ := by
        dsimp [qSc, pSc]
        congr 1
        apply Subtype.ext
        change π.symm ⟨(2 * k) / 2 + ((π t).1 - (2 * k) / 2), _⟩ = t
        have h1 : (2 * k) / 2 + ((π t).1 - (2 * k) / 2) = (π t).1 := by omega
        have h2 : (⟨(2 * k) / 2 + ((π t).1 - (2 * k) / 2), by omega⟩ : Fin (2 * k)) = π t :=
          Fin.ext h1
        rw [h2, Equiv.symm_apply_apply]
      rw [← hq]
      dsimp only [σR]
      rw [Equiv.piCongrLeft'_apply, qSc.symm_apply_apply]
  ext x y
  simp only [reducedDensityFirst, permuteState_apply]
  have hsum : (∑ z : Config (2 * k - (2 * k) / 2) d,
      ψ (permuteConfig π (combineFirst ((2 * k) / 2) hk_le x z)) *
        star (ψ (permuteConfig π (combineFirst ((2 * k) / 2) hk_le y z)))) =
      (∑ z' : Config k d,
        ψ (fun t =>
          if ht : t ∈ S then (σL x) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else z' ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)) *
        star (ψ (fun t =>
          if ht : t ∈ S then (σL y) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else z' ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)))) := by
    have hrew : ∀ z : Config (2 * k - (2 * k) / 2) d,
        ψ (permuteConfig π (combineFirst ((2 * k) / 2) hk_le x z)) *
          star (ψ (permuteConfig π (combineFirst ((2 * k) / 2) hk_le y z))) =
        ψ (fun t =>
          if ht : t ∈ S then (σL x) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
          else (σR z) ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)) *
          star (ψ (fun t =>
            if ht : t ∈ S then (σL y) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
            else (σR z) ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩))) := by
      intro z
      congr 1
      · refine congrArg ψ (funext fun t => ?_)
        exact hmatch x z t
      · refine congrArg (fun a => star (ψ a)) (funext fun t => ?_)
        exact hmatch y z t
    simp_rw [hrew]
    exact Equiv.sum_comp σR (fun z' =>
      ψ (fun t =>
        if ht : t ∈ S then (σL x) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else z' ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)) *
      star (ψ (fun t =>
        if ht : t ∈ S then (σL y) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else z' ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩))))
  rw [hsum]
  have hxy : (∑ z' : Config k d,
      ψ (fun t =>
        if ht : t ∈ S then (σL x) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else z' ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)) *
      star (ψ (fun t =>
        if ht : t ∈ S then (σL y) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
        else z' ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)))) =
      maximallyMixed k d (σL x) (σL y) :=
    congrArg (fun M : Matrix (Config k d) (Config k d) ℂ => M (σL x) (σL y)) hAS
  rw [hxy]
  have hcard_eq : Fintype.card (Config ((2 * k) / 2) d) = Fintype.card (Config k d) := by
    simp [Config, h2k]
  change (Fintype.card (Config k d) : ℂ)⁻¹ * (if σL x = σL y then 1 else 0) =
    (Fintype.card (Config ((2 * k) / 2) d) : ℂ)⁻¹ * (if x = y then 1 else 0)
  rw [hcard_eq]
  simp only [σL.injective.eq_iff]
