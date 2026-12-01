import OMAStatements.S_mo_452736
import Mathlib

theorem OMA.mo452736_key {K : Type} [Field K] (σ1 σ2 : K →+* K) (a b c : K)
    (hab : a - b ≠ 0) (hbc : b - c ≠ 0) (hac : a - c ≠ 0)
    (h1a : σ1 a = b) (h1b : σ1 b = a) (h1c : σ1 c = c)
    (h2a : σ2 a = a) (h2b : σ2 b = c) (h2c : σ2 c = b)
    (inv1 : ∀ f, σ1 (σ1 f) = f) (inv2 : ∀ f, σ2 (σ2 f) = f)
    (br : ∀ f, σ1 (σ2 (σ1 f)) = σ2 (σ1 (σ2 f))) (f : K) :
    ((σ2 ((f - σ1 f) / (a - b))) - σ1 (σ2 ((f - σ1 f) / (a - b)))) / (a - b) =
      σ2 ((((f - σ2 f) / (b - c)) - σ1 ((f - σ2 f) / (b - c))) / (a - b)) +
      ((σ2 f - σ1 (σ2 f)) / (a - b) - σ2 ((σ2 f - σ1 (σ2 f)) / (a - b))) / (b - c) ∧
    σ1 ((((f - σ1 f) / (a - b)) - σ2 ((f - σ1 f) / (a - b))) / (b - c)) =
      ((σ2 f - σ1 (σ2 f)) / (a - b) - σ2 ((σ2 f - σ1 (σ2 f)) / (a - b))) / (b - c) +
      (((f - σ2 f) / (b - c)) - σ1 ((f - σ2 f) / (b - c))) / (a - b) := by
  have hba : b - a ≠ 0 := fun h => hab (by linear_combination -h)
  have hcb : c - b ≠ 0 := fun h => hbc (by linear_combination -h)
  have hca : c - a ≠ 0 := fun h => hac (by linear_combination -h)
  simp only [map_div₀, map_sub, h1a, h1b, h1c, h2a, h2b, h2c, inv1, inv2, br]
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem OMA.mo452736_ext (m : ℕ) (φ ψ : OMA.S_mo_452736.F m →+* OMA.S_mo_452736.F m)
    (h : ∀ p : OMA.S_mo_452736.R m, φ (algebraMap _ _ p) = ψ (algebraMap _ _ p)) : φ = ψ :=
  IsLocalization.ringHom_ext (nonZeroDivisors (OMA.S_mo_452736.R m)) (RingHom.ext h)

theorem OMA.mo452736_swalg (m : ℕ) (a b : Fin (m + 3)) (p : OMA.S_mo_452736.R m) :
    OMA.S_mo_452736.sw m a b (algebraMap _ _ p) =
      algebraMap _ _ (MvPolynomial.rename (Equiv.swap a b) p) := by
  unfold OMA.S_mo_452736.sw
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

theorem OMA.mo452736_swx (m : ℕ) (a b c : Fin (m + 3)) :
    OMA.S_mo_452736.sw m a b (OMA.S_mo_452736.x m c) = OMA.S_mo_452736.x m (Equiv.swap a b c) := by
  unfold OMA.S_mo_452736.x
  rw [OMA.mo452736_swalg, MvPolynomial.rename_X]

theorem OMA.mo452736_inv (m : ℕ) (a b : Fin (m + 3)) (f : OMA.S_mo_452736.F m) :
    OMA.S_mo_452736.sw m a b (OMA.S_mo_452736.sw m a b f) = f := by
  have h := OMA.mo452736_ext m ((OMA.S_mo_452736.sw m a b).toRingHom.comp
    (OMA.S_mo_452736.sw m a b).toRingHom) (RingHom.id _) (by
      intro p
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingHom.id_apply]
      rw [OMA.mo452736_swalg, OMA.mo452736_swalg, MvPolynomial.rename_rename]
      have : (⇑(Equiv.swap a b) ∘ ⇑(Equiv.swap a b)) = id := by
        funext k; simp
      rw [this, MvPolynomial.rename_id_apply])
  exact congrArg (fun φ : _ →+* _ => φ f) h

theorem OMA.mo452736_br (m : ℕ) (f : OMA.S_mo_452736.F m) :
    OMA.S_mo_452736.sw m 0 1 (OMA.S_mo_452736.sw m 1 2 (OMA.S_mo_452736.sw m 0 1 f)) =
      OMA.S_mo_452736.sw m 1 2 (OMA.S_mo_452736.sw m 0 1 (OMA.S_mo_452736.sw m 1 2 f)) := by
  have h := OMA.mo452736_ext m
    ((OMA.S_mo_452736.sw m 0 1).toRingHom.comp ((OMA.S_mo_452736.sw m 1 2).toRingHom.comp
      (OMA.S_mo_452736.sw m 0 1).toRingHom))
    ((OMA.S_mo_452736.sw m 1 2).toRingHom.comp ((OMA.S_mo_452736.sw m 0 1).toRingHom.comp
      (OMA.S_mo_452736.sw m 1 2).toRingHom)) (by
      intro p
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [OMA.mo452736_swalg, OMA.mo452736_swalg, OMA.mo452736_swalg, OMA.mo452736_swalg,
        OMA.mo452736_swalg, OMA.mo452736_swalg, MvPolynomial.rename_rename,
        MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
      congr 3
      have h01 : (0 : Fin (m + 3)) ≠ 1 := by simp [Fin.ext_iff]
      have h12 : (1 : Fin (m + 3)) ≠ 2 := by
        simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
      have h02 : (0 : Fin (m + 3)) ≠ 2 := by
        simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
      funext k
      simp only [Function.comp_apply]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
      rcases eq_or_ne k 1 with rfl | hk1
      · simp [Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
      rcases eq_or_ne k 2 with rfl | hk2
      · simp [Equiv.swap_apply_of_ne_of_ne, h01, h12, h02, h01.symm, h12.symm, h02.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne, hk0, hk1, hk2])
  exact congrArg (fun φ : _ →+* _ => φ f) h

theorem OMA.mo452736_xne (m : ℕ) (a b : Fin (m + 3)) (h : a ≠ b) :
    OMA.S_mo_452736.x m a - OMA.S_mo_452736.x m b ≠ 0 := by
  rw [sub_ne_zero]
  intro hx
  unfold OMA.S_mo_452736.x at hx
  have := IsFractionRing.injective (OMA.S_mo_452736.R m) (OMA.S_mo_452736.F m) hx
  exact h (MvPolynomial.X_injective this)

theorem OMA.solution : type_of% @OMA.S_mo_452736.main := by
  intro m f
  have key := OMA.mo452736_key (OMA.S_mo_452736.sw m 0 1 : _ →+* _)
    (OMA.S_mo_452736.sw m 1 2 : _ →+* _) (OMA.S_mo_452736.x m 0) (OMA.S_mo_452736.x m 1)
    (OMA.S_mo_452736.x m 2)
    (OMA.mo452736_xne m 0 1 (by simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])) (OMA.mo452736_xne m 1 2 (by simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]))
    (OMA.mo452736_xne m 0 2 (by simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]))
    (by simp [OMA.mo452736_swx]) (by simp [OMA.mo452736_swx])
    (by rw [RingEquiv.coe_toRingHom, OMA.mo452736_swx, Equiv.swap_apply_of_ne_of_ne] <;>
          simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])
    (by rw [RingEquiv.coe_toRingHom, OMA.mo452736_swx, Equiv.swap_apply_of_ne_of_ne] <;>
          simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)])
    (by simp [OMA.mo452736_swx]) (by simp [OMA.mo452736_swx])
    (fun g => OMA.mo452736_inv m 0 1 g) (fun g => OMA.mo452736_inv m 1 2 g)
    (fun g => OMA.mo452736_br m g) f
  exact key
