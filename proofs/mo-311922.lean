import OMAStatements.S_mo_311922
import Mathlib

/-!
The map (z, A) ↦ z • A is a monoid hom from U(1) × SU(n) to U(n). It is onto: for U unitary,
pick an n-th root w of det U on the unit circle; then w⁻¹ • U lies in SU(n). Its kernel maps
injectively (by the scalar component) onto the n-th roots of unity in ℂˣ, a cyclic group of
order n, hence it is isomorphic to Z/nZ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311922.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hnz : NeZero n := ⟨hn0⟩
  have hU : ∀ z : ℂ, ‖z‖ = 1 → z ∈ unitary ℂ := fun z hz =>
    Unitary.mem_iff.2 ⟨by rw [Complex.star_def, Complex.conj_mul', hz]; simp,
      by rw [Complex.star_def, Complex.mul_conj', hz]; simp⟩
  have hmem : ∀ (z : unitary ℂ) (A : Matrix.specialUnitaryGroup (Fin n) ℂ),
      (z : ℂ) • (A : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := fun z A =>
    Unitary.smul_mem_of_mem z.2 (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1
  let φ : unitary ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin n) ℂ :=
    { toFun := fun p => ⟨(p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ), hmem p.1 p.2⟩
      map_one' := Subtype.ext (one_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ))
      map_mul' := fun p q => Subtype.ext
        (smul_mul_smul_comm (p.1 : ℂ) (p.2 : Matrix (Fin n) (Fin n) ℂ) (q.1 : ℂ)
          (q.2 : Matrix (Fin n) (Fin n) ℂ)).symm }
  refine ⟨φ, fun p => rfl, ?_, ?_⟩
  · intro U
    have hd := Matrix.det_of_mem_unitary U.2
    have hdn : ‖(U : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := CStarRing.norm_of_mem_unitary hd
    obtain ⟨w, hw1, hwn⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ n = (U : Matrix (Fin n) (Fin n) ℂ).det := by
      refine ⟨Complex.exp ((((U : Matrix (Fin n) (Fin n) ℂ).det.arg / n : ℝ) : ℂ) * Complex.I),
        Complex.norm_exp_ofReal_mul_I _, ?_⟩
      rw [← Complex.exp_nat_mul]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (U : Matrix (Fin n) (Fin n) ℂ).det]
      rw [hdn, Complex.ofReal_one, one_mul]
      congr 1
      push_cast
      linear_combination (((U : Matrix (Fin n) (Fin n) ℂ).det.arg : ℂ) * Complex.I) *
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn0 : (n : ℂ) ≠ 0)
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw1]; norm_num)
    have hd0 : (U : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := hwn ▸ pow_ne_zero n hw0
    have hwinv : w⁻¹ ∈ unitary ℂ := hU _ (by rw [norm_inv, hw1, inv_one])
    have hA : w⁻¹ • (U : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ :=
      Matrix.mem_specialUnitaryGroup_iff.2 ⟨Unitary.smul_mem_of_mem hwinv U.2, by
        rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hwn, inv_mul_cancel₀ hd0]⟩
    refine ⟨(⟨w, hU w hw1⟩, ⟨_, hA⟩), Subtype.ext ?_⟩
    show w • w⁻¹ • (U : Matrix (Fin n) (Fin n) ℂ) = U
    rw [smul_smul, mul_inv_cancel₀ hw0, one_smul]
  · have hker : ∀ x : unitary ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ,
        x ∈ φ.ker ↔ (x.1 : ℂ) • (x.2 : Matrix (Fin n) (Fin n) ℂ) = 1 := fun x => by
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      rfl
    have hz0 : ∀ z : unitary ℂ, (z : ℂ) ≠ 0 := fun z h => by
      have := Unitary.star_mul_self_of_mem z.2
      rw [h, mul_zero] at this
      exact zero_ne_one this
    have hA : ∀ x ∈ φ.ker, (x.2 : Matrix (Fin n) (Fin n) ℂ) = (x.1 : ℂ)⁻¹ • 1 := fun x hx => by
      rw [← (hker x).1 hx, smul_smul, inv_mul_cancel₀ (hz0 _), one_smul]
    have hpow : ∀ x ∈ φ.ker, (x.1 : ℂ) ^ n = 1 := fun x hx => by
      have h1 := (Matrix.mem_specialUnitaryGroup_iff.1 x.2.2).2
      rw [hA x hx, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, inv_pow] at h1
      exact inv_eq_one.1 h1
    let ψ : φ.ker →* ℂˣ :=
      { toFun := fun x => Units.mk0 (x.1.1 : ℂ) (hz0 _)
        map_one' := Units.ext rfl
        map_mul' := fun _ _ => Units.ext rfl }
    have hinj : Function.Injective ψ := fun x y h => by
      have h1 : (x.1.1 : ℂ) = y.1.1 := congrArg Units.val h
      exact Subtype.ext (Prod.ext (Subtype.ext h1)
        (Subtype.ext (by rw [hA _ x.2, hA _ y.2, h1])))
    have hrange : ψ.range = rootsOfUnity n ℂ := by
      ext ζ
      constructor
      · rintro ⟨x, rfl⟩
        rw [mem_rootsOfUnity]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact hpow _ x.2)
      · intro hζ
        rw [mem_rootsOfUnity] at hζ
        have hζn : (ζ : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
        have hζ1 := Complex.norm_eq_one_of_pow_eq_one hζn hn0
        have hζi : (ζ : ℂ)⁻¹ ∈ unitary ℂ := hU _ (by rw [norm_inv, hζ1, inv_one])
        have hS : (ζ : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) ∈
            Matrix.specialUnitaryGroup (Fin n) ℂ :=
          Matrix.mem_specialUnitaryGroup_iff.2 ⟨Unitary.smul_mem_of_mem hζi (one_mem _), by
            rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, inv_pow, hζn,
              inv_one]⟩
        refine ⟨⟨(⟨ζ, hU _ hζ1⟩, ⟨_, hS⟩), (hker _).2 ?_⟩, Units.ext rfl⟩
        show (ζ : ℂ) • (ζ : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
        rw [smul_smul, mul_inv_cancel₀ ζ.ne_zero, one_smul]
    have E : φ.ker ≃* rootsOfUnity n ℂ :=
      (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
    have hcyc : IsCyclic φ.ker := isCyclic_of_surjective E.symm E.symm.surjective
    have hcard : Nat.card φ.ker = n :=
      (Nat.card_congr E.toEquiv).trans (Complex.card_rootsOfUnity n)
    exact ⟨(zmodCyclicMulEquiv hcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)⟩
