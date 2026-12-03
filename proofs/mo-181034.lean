import OMAStatements.S_mo_181034
import Mathlib

theorem OMA.W242.aux181034.{u} : ∀ (G : Type u) [Group G] (M : ℕ),
    (∀ g : G, IsOfFinOrder g) →
    (∀ H : Subgroup G, (H : Set G).Finite → Nat.card H ≤ M) →
    ∀ g : G, g ^ M.factorial = 1 := by
  intro G _ M hfin hcard g
  have hf : ((Subgroup.zpowers g : Subgroup G) : Set G).Finite := by
    have := (hfin g).finite_zpowers
    exact this
  have h1 := hcard _ hf
  rw [Nat.card_zpowers] at h1
  have hpos : 0 < orderOf g := (hfin g).orderOf_pos
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hpos h1)

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := OMA.W242.aux181034
