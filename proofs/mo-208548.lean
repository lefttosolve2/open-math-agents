import OMAStatements.S_mo_208548
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208548.main) := by
  intro h
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let red : ℤ_[5]ˣ →* (ZMod 5)ˣ := Units.map PadicInt.toZMod.toMonoidHom
  let c : ℤ_[5]ˣ →* (ZMod 5)ˣ := (powMonoidHom 2).comp red
  let t : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  have hc : ∃ n : ℕ, 0 < n ∧ ∀ u : ℤ_[5]ˣ,
      (u : ℤ_[5]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[5] ^ n → c u = 1 := by
    refine ⟨1, by decide, ?_⟩
    intro u hu
    rw [pow_one, ← PadicInt.ker_toZMod] at hu
    have hz := RingHom.mem_ker.mp hu
    have hu' : red u = 1 := by
      apply Units.ext
      change PadicInt.toZMod (u : ℤ_[5]) = (1 : ZMod 5)
      simpa [sub_eq_zero] using hz
    simp [c, hu']
  have hg : ∀ g : (ZMod 5)ˣ, ∃ u : ℤ_[5]ˣ, ∃ k : ℤ, g = c u * t ^ k := by
    have hall : ∀ g : (ZMod 5)ˣ, ∃ i : Fin 4, g = t ^ (i : ℕ) := by decide
    intro g
    obtain ⟨i, hi⟩ := hall g
    exact ⟨1, (i : ℕ), by simpa using hi⟩
  have he := h 5 ℚ_[5] ℤ_[5] (ZMod 5)ˣ c t hc hg
  have hred : PadicInt.toZMod (2 : ℤ_[5]) = 2 := map_ofNat _ _
  have hu : IsUnit (2 : ℤ_[5]) := by
    by_contra hn
    have hm := (IsLocalRing.mem_maximalIdeal (2 : ℤ_[5])).mpr (mem_nonunits_iff.mpr hn)
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hred] at hm
    exact (by decide : (2 : ZMod 5) ≠ 0) hm
  let u : ℤ_[5]ˣ := hu.unit
  have huval : (u : ℤ_[5]) = 2 := hu.unit_spec
  have hx : c u = t ^ 2 := by
    apply Units.ext
    change (PadicInt.toZMod (u : ℤ_[5])) ^ 2 = (2 : ZMod 5) ^ 2
    rw [huval, hred]
  have hm : t ^ 2 ∈ c.range ⊓ Subgroup.zpowers t := by
    refine ⟨?_, (Subgroup.zpowers t).pow_mem (Subgroup.mem_zpowers t) 2⟩
    exact ⟨u, hx⟩
  rw [he, Subgroup.mem_bot] at hm
  exact (by decide : t ^ 2 ≠ 1) hm
