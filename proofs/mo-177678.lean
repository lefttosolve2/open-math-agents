import OMAStatements.S_mo_177678
import Mathlib

lemma OMA.baer : Module.Baer ℤ (Additive ℂˣ) := by
  have H : ∀ {n : ℕ}, n ≠ 0 → Function.Surjective (fun a : Additive ℂˣ => n • a) := by
    intro n hn a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : ℂˣ) : ℂ)
      (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact (Units.ne_zero _) hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    show n • Additive.ofMul (Units.mk0 z hz0) = Additive.ofMul (Additive.toMul a)
    rw [← ofMul_pow]
    congr 1
    exact Units.ext (by simpa using hz)
  letI : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ H
  letI : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  exact Module.Baer.of_divisible _

open FreeAbelianGroup OMA.S_mo_177678 in
theorem OMA.solution : type_of% @OMA.S_mo_177678.main := by
  intro G _ _ K b hb j
  constructor
  · intro hle
    obtain ⟨h, hh⟩ := OMA.baer.extension_property_addMonoidHom (QuotientAddGroup.kerLift j)
      (QuotientAddGroup.kerLift_injective j)
      (QuotientAddGroup.lift j.ker (FreeAbelianGroup.lift b) hle)
    refine ⟨fun p => h (QuotientAddGroup.mk (of p)), ?_, fun _ => 0, ?_⟩
    · intro x y z
      have hmem : of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z)) ∈ relations G :=
        AddSubgroup.subset_closure ⟨x, y, z, rfl⟩
      have hq : (QuotientAddGroup.mk (of (x, y) + of (x * y, z)) :
          FreeAbelianGroup (G × G) ⧸ relations G)
          = QuotientAddGroup.mk (of (x, y * z) + of (y, z)) := by
        rw [QuotientAddGroup.eq]
        have h2 := (relations G).neg_mem hmem
        have e : -(of (x, y) + of (x * y, z)) + (of (x, y * z) + of (y, z))
            = -(of (x, y) + of (x * y, z) - (of (x, y * z) + of (y, z))) := by abel
        rw [e]
        exact h2
      show h (QuotientAddGroup.mk (of (x, y))) + h (QuotientAddGroup.mk (of (x * y, z)))
        = h (QuotientAddGroup.mk (of (x, y * z))) + h (QuotientAddGroup.mk (of (y, z)))
      rw [← map_add, ← map_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, hq]
    · intro x y
      have h2 := DFunLike.congr_fun hh (QuotientAddGroup.mk (of (x, y)))
      rw [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk, QuotientAddGroup.lift_mk,
        lift_apply_of] at h2
      have h3 : j (of (x, y)) = QuotientAddGroup.mk (of ((x : G), (y : G))) := by
        simp [j, map_of_apply]
      rw [h3] at h2
      show h (QuotientAddGroup.mk (of ((x : G), (y : G)))) - b (x, y) = 0 + 0 - 0
      rw [h2]
      abel
  · rintro ⟨a, ha, c, hc⟩
    classical
    obtain ⟨c', hcK⟩ : ∃ c' : G → Additive ℂˣ, ∀ k : K, c' (k : G) = c k :=
      ⟨fun g => if hg : g ∈ K then c ⟨g, hg⟩ else 0, fun k => by simp⟩
    have hrel : relations G ≤ (FreeAbelianGroup.lift
        (fun p : G × G => a p - (c' p.1 + c' p.2 - c' (p.1 * p.2)))).ker := by
      unfold relations
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x, y, z, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, lift_apply_of]
      have e : a (x, y) = a (x, y * z) + a (y, z) - a (x * y, z) := eq_sub_of_add_eq (ha x y z)
      rw [e, mul_assoc]
      abel
    have hfac : FreeAbelianGroup.lift b = ((QuotientAddGroup.lift (relations G)
        (FreeAbelianGroup.lift (fun p : G × G => a p - (c' p.1 + c' p.2 - c' (p.1 * p.2))))
        hrel).comp j) := by
      apply FreeAbelianGroup.lift_ext
      rintro ⟨x, y⟩
      have h3 : j (of (x, y)) = QuotientAddGroup.mk (of ((x : G), (y : G))) := by
        simp [j, map_of_apply]
      rw [AddMonoidHom.comp_apply, h3, QuotientAddGroup.lift_mk, lift_apply_of, lift_apply_of]
      have e3 := hcK (x * y)
      rw [Subgroup.coe_mul] at e3
      show b (x, y) = a ((x : G), (y : G)) - (c' (x : G) + c' (y : G) - c' ((x : G) * (y : G)))
      rw [hcK x, hcK y, e3, ← hc x y]
      abel
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    rw [hfac, AddMonoidHom.comp_apply, hz, map_zero]
