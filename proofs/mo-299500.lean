import OMAStatements.S_mo_299500
import Mathlib

open OMA.S_mo_299500 in
theorem OMA.solution : type_of% @OMA.S_mo_299500.main := by
  intro n
  classical
  have hcard : Fintype.card (Ambient n) = 2 * 2 ^ n := by
    simp [Ambient, Fintype.card_prod, Fintype.card_fun, ZMod.card]
  refine ⟨⟨Finset.univ.image (fun v : Fin n → ZMod 2 => ((1 : ZMod 2), v)), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro h
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp h
    have := congrArg Prod.fst hv
    simp at this
  · intro x hx y hy z hz _ _ _ hxyz
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hz
    have := congrArg Prod.fst hxyz
    simp at this
  · rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    simp [Fintype.card_fun, ZMod.card]
  · rintro k ⟨s, ⟨h0, hcl⟩, rfl⟩
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    · set t := s.image (· + x) with ht
      have htc : t.card = s.card :=
        Finset.card_image_of_injective _ (add_left_injective x)
      have hdisj : Disjoint s t := by
        rw [Finset.disjoint_left]
        intro z hz hzt
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzt
        by_cases hyx : y = x
        · subst hyx
          apply h0
          have : y + y = 0 := by
            ext <;> simp [← two_mul, show (2 : ZMod 2) = 0 from rfl]
          rw [← this]; exact hz
        · have h1 : y + x ≠ y := by
            intro h; apply h0; rw [add_eq_left.mp h] at hx; exact hx
          have h2 : x ≠ y + x := by
            intro h; apply h0
            have : y = 0 := by
              have := congrArg (· - x) h; simpa using this.symm
            rw [this] at hy; exact hy
          exact hcl y hy x hx (y + x) hz hyx (Ne.symm h1) h2 rfl
      have := Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_univ (s ∪ t)
      rw [this, htc, hcard] at hle
      omega
