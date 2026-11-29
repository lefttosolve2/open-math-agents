import OMAStatements.S_mo_227829
import Mathlib

namespace MO227829

/-- The additive group of the 2-adic integers, written multiplicatively. -/
abbrev Zp := Multiplicative ℤ_[2]

/-- In a countable locally compact subgroup the singleton of one is open (Baire category). -/
lemma isOpen_one (H : Subgroup Zp) (hc : (H : Set Zp).Countable) [LocallyCompactSpace H] :
    IsOpen ({1} : Set H) := by
  have : Countable H := hc.to_subtype
  obtain ⟨h, hh⟩ : ∃ h : H, (interior ({h} : Set H)).Nonempty := by
    have := nonempty_interior_of_iUnion_of_closed (f := fun h : H => ({h} : Set H))
      (fun _ => isClosed_singleton) (by ext x; simp)
    exact this
  have ho : IsOpen ({h} : Set H) := by
    obtain ⟨y, hy⟩ := hh
    have hy' : y = h := Set.mem_singleton_iff.mp (interior_subset hy)
    subst hy'
    have : interior ({y} : Set H) = {y} := by
      apply Set.Subset.antisymm interior_subset
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact hy
    rw [← this]; exact isOpen_interior
  have := (Homeomorph.mulLeft h⁻¹).isOpenMap _ ho
  simpa using this

lemma tendsto_pow (a : ℤ_[2]) :
    Filter.Tendsto (fun k : ℕ => (2 : ℤ_[2]) ^ k * a) Filter.atTop (nhds 0) := by
  have h1 : ‖(2 : ℤ_[2])‖ < 1 := by
    have := PadicInt.norm_p (p := 2)
    push_cast at this
    rw [this]; norm_num
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).mul_const a
  simpa using this

/-- A countable locally compact subgroup of the 2-adic integers is trivial: it is discrete,
while the powers x ^ (2 ^ k) of any element tend to one and are different from one unless
x is one (no torsion). -/
lemma eq_bot (H : Subgroup Zp) (hc : (H : Set Zp).Countable) [LocallyCompactSpace H] :
    ∀ x ∈ H, x = 1 := by
  have ho := isOpen_one H hc
  rw [isOpen_induced_iff] at ho
  obtain ⟨U, hU, hUH⟩ := ho
  intro x hx
  have h1U : (1 : Zp) ∈ U := by
    have : (⟨1, H.one_mem⟩ : H) ∈ Subtype.val ⁻¹' U := by rw [hUH]; rfl
    exact this
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (2 : ℤ_[2]) ^ k * Multiplicative.toAdd x ∈
      (Multiplicative.ofAdd ⁻¹' U : Set ℤ_[2]) :=
    tendsto_pow (Multiplicative.toAdd x) (hU.mem_nhds h1U)
  obtain ⟨k, hk⟩ := hev.exists
  have hmem : x ^ (2 ^ k) ∈ H := H.pow_mem hx _
  have hxk : (⟨x ^ (2 ^ k), hmem⟩ : H) ∈ Subtype.val ⁻¹' U := by
    show x ^ (2 ^ k) ∈ U
    have : x ^ (2 ^ k) = Multiplicative.ofAdd ((2 : ℤ_[2]) ^ k * Multiplicative.toAdd x) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      push_cast
      rfl
    rw [this]; exact hk
  rw [hUH] at hxk
  have h0 : (2 : ℤ_[2]) ^ k * Multiplicative.toAdd x = 0 := by
    have : x ^ (2 ^ k) = 1 := congrArg Subtype.val hxk
    have h2 : Multiplicative.toAdd (x ^ (2 ^ k)) = 0 := by rw [this]; rfl
    rw [toAdd_pow, nsmul_eq_mul] at h2
    exact_mod_cast h2
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (pow_ne_zero _ two_ne_zero)
  · exact h

end MO227829

open MO227829 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829.main) := by
  intro hmain
  obtain ⟨H, -, hc, hlc, -, hd⟩ := hmain Zp
  have hsub : (⋃ n, (H n : Set Zp)) ⊆ {1} := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have := hlc n
    exact eq_bot (H n) (hc n) x hn
  have hcl : closure (⋃ n, (H n : Set Zp)) ⊆ {1} :=
    closure_minimal hsub isClosed_singleton
  have : Multiplicative.ofAdd (1 : ℤ_[2]) ∈ ({1} : Set Zp) := hcl (hd.closure_eq ▸ Set.mem_univ _)
  have h2 : (1 : ℤ_[2]) = 0 := congrArg Multiplicative.toAdd this
  exact one_ne_zero h2
