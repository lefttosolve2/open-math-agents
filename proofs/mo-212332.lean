import OMAStatements.S_mo_212332
import Mathlib

open OMA.S_mo_212332 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212332.main) := by
  rintro ⟨m, hm, _⟩
  obtain ⟨r, s, n, L, _, ⟨e1⟩, ⟨e2⟩, _⟩ := hm
  have hle : autotopismGroup L ≤ autoparatopismGroup L := by
    intro g hg
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    refine Subgroup.mem_inf.2 ⟨?_, h2⟩
    rw [Subgroup.mem_iInf] at h1
    rw [MulAction.mem_stabilizer_iff]
    unfold blocks
    rw [Set.smul_set_range]
    congr 1
    funext t
    exact h1 t
  have hn : ∀ h ∈ autoparatopismGroup L, ∀ g ∈ autotopismGroup L,
      h * g * h⁻¹ ∈ autotopismGroup L := by
    intro h hh g hg
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
    rw [Subgroup.mem_iInf] at h1
    have hP := (Subgroup.mem_inf.1 hh).2
    refine Subgroup.mem_inf.2 ⟨Subgroup.mem_iInf.2 fun t => ?_,
      mul_mem (mul_mem hP h2) (inv_mem hP)⟩
    have : h⁻¹ • (blk t : Set (Idx r s n)) ∈ blocks r s n := by
      have hb := (Subgroup.mem_inf.1 (inv_mem hh)).1
      rw [MulAction.mem_stabilizer_iff] at hb
      rw [← hb]
      exact Set.smul_mem_smul_set ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := this
    simp only at hu
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hu,
      MulAction.mem_stabilizer_iff.1 (h1 u), hu, smul_inv_smul]
  have key : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  obtain ⟨a, ha⟩ : ∃ a, e1 a = Multiplicative.ofAdd 1 := e1.surjective _
  have ha1 : (a : Equiv.Perm (Idx r s n)) ≠ 1 := by
    intro h
    have : a = 1 := Subtype.ext h
    rw [this, map_one] at ha
    exact hne ha.symm
  let b : autoparatopismGroup L := ⟨a.1, hle a.2⟩
  have hc : ∀ c : autoparatopismGroup L, c * b = b * c := by
    intro c
    have hm' := hn c.1 c.2 a.1 a.2
    have : c.1 * a.1 * c.1⁻¹ = a.1 := by
      rcases key (e1 ⟨_, hm'⟩) with h | h
      · have h' := (MulEquiv.map_eq_one_iff e1).1 h
        have h'' : c.1 * a.1 * c.1⁻¹ = 1 := congrArg Subtype.val h'
        exact absurd (conj_eq_one_iff.1 h'') ha1
      · exact congrArg Subtype.val (e1.injective (h.trans ha.symm))
    apply Subtype.ext
    exact mul_inv_eq_iff_eq_mul.1 this
  have center : ∀ z : Equiv.Perm (Fin 3), (∀ σ, σ * z = z * σ) → z = 1 := by decide
  have hz : e2 b = 1 := by
    apply center
    intro σ
    obtain ⟨c, rfl⟩ := e2.surjective σ
    rw [← map_mul, ← map_mul, hc c]
  have hb1 := (MulEquiv.map_eq_one_iff e2).1 hz
  exact ha1 (congrArg Subtype.val hb1)
