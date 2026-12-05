import OMAStatements.S_mo_335606
import Mathlib

/-!
Write `n = m + 3`. Expansion: take `x ∈ S`. If `S` meets both layers, every vertex outside `S`
is adjacent to a vertex of `S`, so the boundary is the complement, of size `2n - |S| ≥ |S|`.
Otherwise the whole other layer (of size `n`) lies in the boundary.
Four-cycles: pick `t ≠ y.2` with `t ≠ x.2 + z.2 - y.2` (among `y.2 + 1`, `y.2 + 2`) and `w = (y.1, t)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335606.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have one_ne : (1 : ZMod (m + 3)) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 1 (m + 3)).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd one_pos h'
    omega
  have two_ne : (2 : ZMod (m + 3)) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 (m + 3)).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos h'
    omega
  have z2b : ∀ a b c : ZMod 2, a ≠ b → a ≠ c ∨ b ≠ c := by decide
  have z2c : ∀ a : ZMod 2, a ≠ a + 1 := by decide
  constructor
  · intro S hS hcard
    obtain ⟨x, hx⟩ := hS
    by_cases hA : ∃ y ∈ S, x.1 ≠ y.1
    · obtain ⟨y, hy, hxy⟩ := hA
      have hsub : Sᶜ ⊆ OMA.S_mo_335606.boundary S := by
        intro u hu
        show u ∉ S ∧ ∃ x ∈ S, OMA.S_mo_335606.adjacent x u
        rcases z2b x.1 y.1 u.1 hxy with h | h
        · exact ⟨hu, x, hx, h⟩
        · exact ⟨hu, y, hy, h⟩
      have h1 := Set.ncard_le_ncard hsub
      have h2 := Set.ncard_add_ncard_compl S
      rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at h2
      omega
    · have hsub : Set.range (fun t : ZMod (m + 3) =>
            ((x.1 + 1, t) : OMA.S_mo_335606.Vertex (m + 3))) ⊆ OMA.S_mo_335606.boundary S := by
        rintro u ⟨t, rfl⟩
        show (x.1 + 1, t) ∉ S ∧ ∃ x' ∈ S, OMA.S_mo_335606.adjacent x' (x.1 + 1, t)
        exact ⟨fun hu => hA ⟨_, hu, z2c x.1⟩, x, hx, z2c x.1⟩
      have h1 := Set.ncard_le_ncard hsub
      rw [Set.ncard_range_of_injective (fun a b h => congrArg Prod.snd h), Nat.card_zmod] at h1
      omega
  · intro x y z hxy hyz _
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ZMod (m + 3), t ≠ y.2 ∧ t ≠ x.2 + z.2 - y.2 := by
      by_cases h : y.2 + 1 = x.2 + z.2 - y.2
      · refine ⟨y.2 + 2, fun h' => two_ne ?_, fun h' => one_ne ?_⟩
        · linear_combination h'
        · linear_combination h' - h
      · exact ⟨y.2 + 1, fun h' => one_ne (by linear_combination h'), h⟩
    have hwy : ((y.1, t) : OMA.S_mo_335606.Vertex (m + 3)) ≠ y :=
      fun h => ht1 (congrArg Prod.snd h)
    refine ⟨(y.1, t), hwy, hxy, hyz, ?_, ?_, ?_⟩
    · abel
    · intro h
      exact hwy (sub_left_inj.mp h)
    · intro h
      apply ht2
      have h2 : t - x.2 = z.2 - y.2 := congrArg Prod.snd h
      linear_combination h2
