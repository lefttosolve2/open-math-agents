import OMAStatements.S_mo_177678

namespace OMA.X_mo_177678
open OMA.S_mo_177678 FreeAbelianGroup

noncomputable def divNat : DivisibleBy (Additive ℂˣ) ℕ :=
  divisibleByOfSMulRightSurj _ _ (fun {n} hn x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : ℂˣ) : ℂ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact (Additive.toMul x).ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    show n • Additive.ofMul (Units.mk0 z hz0) = x
    rw [← ofMul_pow]
    apply Additive.toMul.injective
    simp only [toMul_ofMul]
    ext
    simp [hz])

noncomputable def divInt : DivisibleBy (Additive ℂˣ) ℤ :=
  @AddGroup.divisibleByIntOfDivisibleByNat _ _ divNat

lemma baer : Module.Baer ℤ (Additive ℂˣ) :=
  @Module.Baer.of_divisible _ _ divInt

end OMA.X_mo_177678

open OMA.S_mo_177678 OMA.X_mo_177678 FreeAbelianGroup in
theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  intro G _ _ K b hb j
  constructor
  · intro hker
    obtain ⟨g, hg⟩ := baer.extension_property_addMonoidHom (QuotientAddGroup.kerLift j)
      (QuotientAddGroup.kerLift_injective j) (QuotientAddGroup.lift j.ker (FreeAbelianGroup.lift b) hker)
    refine ⟨fun p => g (QuotientAddGroup.mk (of p)), ?_, fun _ => 0, ?_⟩
    · intro x y z
      have hr : of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z)) ∈ relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have h0 : (QuotientAddGroup.mk (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) :
          FreeAbelianGroup (G × G) ⧸ relations G) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hr
      have h1 := congrArg g h0
      simp only [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, map_sub, map_add, map_zero] at h1
      exact sub_eq_zero.mp h1
    · intro x y
      have := congrArg (fun φ => φ (QuotientAddGroup.mk (of (x, y)))) hg
      simp only [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk, QuotientAddGroup.lift_mk,
        FreeAbelianGroup.lift_apply_of] at this
      simp only [j, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, FreeAbelianGroup.map_of_apply] at this
      simp [this]
  · rintro ⟨a, ha, c, hc⟩
    classical
    let c' : G → Additive ℂˣ := fun g => if h : g ∈ K then c ⟨g, h⟩ else 0
    let a' : G × G → Additive ℂˣ := fun p => a p - (c' p.1 + c' p.2 - c' (p.1 * p.2))
    have ha' : Cocycle a' := by
      intro x y z
      simp only [a']
      have := ha x y z
      rw [mul_assoc]
      linear_combination (norm := abel_nf) this
    have hrel : relations G ≤ (FreeAbelianGroup.lift a').ker := by
      apply AddSubgroup.closure_le _ |>.mpr
      rintro r ⟨x, y, z, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      rw [ha' x y z, sub_self]
    let gq := QuotientAddGroup.lift (relations G) (FreeAbelianGroup.lift a') hrel
    have hb' : FreeAbelianGroup.lift b =
        (FreeAbelianGroup.lift a').comp (FreeAbelianGroup.map fun p : K × K => ((p.1 : G), (p.2 : G))) := by
      ext ⟨x, y⟩
      simp only [FreeAbelianGroup.lift_apply_of, AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply, a', c']
      have := hc x y
      simp only [x.2, y.2, (K.mul_mem x.2 y.2), dif_pos, Subtype.coe_eta]
      have e : c ⟨(x : G) * y, K.mul_mem x.2 y.2⟩ = c (x * y) := rfl
      rw [e, ← this, sub_sub_cancel]
    intro w hw
    rw [AddMonoidHom.mem_ker] at hw ⊢
    rw [hb', AddMonoidHom.comp_apply]
    have : gq (j w) = 0 := by rw [hw, map_zero]
    simpa [gq, j] using this
