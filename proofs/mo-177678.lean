import OMAStatements.S_mo_177678

open OMA.S_mo_177678
open scoped BigOperators

open CategoryTheory FreeAbelianGroup

private noncomputable abbrev unitsDivisible : DivisibleBy (Additive ℂˣ) ℤ := by
  classical
  apply divisibleByOfSMulRightSurj
  intro n hn a
  let u : ℂˣ := a.toMul
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ)
    (Int.natAbs_pos.mpr hn)
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [Nat.ne_of_gt (Int.natAbs_pos.mpr hn)] at hv
    exact Units.ne_zero u hv.symm
  let w := Units.mk0 v hv0
  have hpow : w ^ n.natAbs = u := Units.ext (by simpa [w] using hv)
  cases n with
  | ofNat m => exact ⟨Additive.ofMul w, hpow⟩
  | negSucc m =>
    refine ⟨Additive.ofMul w⁻¹, ?_⟩
    change w⁻¹ ^ (Int.negSucc m) = u
    simpa [Int.natAbs, zpow_negSucc, inv_pow] using hpow

private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (j : A →+ B) (b : A →+ Additive ℂˣ) (h : j.ker ≤ b.ker) :
    ∃ a : B →+ Additive ℂˣ, a.comp j = b := by
  let := unitsDivisible
  let f := AddCommGrpCat.ofHom (QuotientAddGroup.kerLift j)
  let g := AddCommGrpCat.ofHom (QuotientAddGroup.lift j.ker b h)
  have : Mono f := (AddCommGrpCat.mono_iff_injective f).2
    (QuotientAddGroup.kerLift_injective j)
  refine ⟨(Injective.factorThru g f).hom, ?_⟩
  apply AddMonoidHom.ext
  intro x
  have e := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (Injective.comp_factorThru g f))
    ((QuotientAddGroup.mk' j.ker) x)
  change (Injective.factorThru g f).hom (j x) = b x
  exact e

theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  intro G _ _ K b _ j
  constructor
  · intro h
    obtain ⟨A, hA⟩ := factor j (FreeAbelianGroup.lift b) h
    let q := QuotientAddGroup.mk' (relations G)
    refine ⟨fun p => A (q (of p)), ?_, 0, ?_⟩
    · intro x y z
      apply sub_eq_zero.mp
      change (A.comp q) (of (x, y)) + (A.comp q) (of (x * y, z)) -
        ((A.comp q) (of (x, y * z)) + (A.comp q) (of (y, z))) = 0
      rw [← map_add, ← map_add, ← map_sub]
      change A (q _) = 0
      have hrel : of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z)) ∈ relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have hz : (of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) ∈ q.ker := by simpa [q, QuotientAddGroup.ker_mk'] using hrel
      rw [show q _ = 0 from hz, map_zero]
    · intro x y
      have e := DFunLike.congr_fun hA (of (x, y))
      simpa [j, q] using sub_eq_zero.mpr e
  · rintro ⟨a, ha, c, hc⟩
    classical
    let d : G → Additive ℂˣ := fun x => if h : x ∈ K then c ⟨x, h⟩ else 0
    let a' : G × G → Additive ℂˣ := fun p =>
      a p - (d p.1 + d p.2 - d (p.1 * p.2))
    have hd : Cocycle a' := by
      intro x y z
      dsimp [a']
      rw [mul_assoc]
      have e := ha x y z
      abel_nf at e ⊢
      rw [← add_assoc, ← add_assoc, e]
      abel
    have hrest (x y : K) : a' ((x : G), (y : G)) = b (x, y) := by
      have hmul : (x : G) * (y : G) ∈ K := K.mul_mem x.property y.property
      simp only [a', d, dif_pos x.property, dif_pos y.property, dif_pos hmul]
      change a ((x : G), (y : G)) - (c x + c y - c (x * y)) = b (x, y)
      rw [← hc x y]
      abel
    have hrel : relations G ≤ (FreeAbelianGroup.lift a').ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨x, y, z, rfl⟩
      simp [hd x y z]
    let A := QuotientAddGroup.lift (relations G) (FreeAbelianGroup.lift a') hrel
    have heq : A.comp j = FreeAbelianGroup.lift b := by
      apply FreeAbelianGroup.lift_ext
      rintro ⟨x, y⟩
      simpa [A, j] using hrest x y
    intro x hx
    have hz : j x = 0 := hx
    change FreeAbelianGroup.lift b x = 0
    rw [← heq]
    simp [hz]
