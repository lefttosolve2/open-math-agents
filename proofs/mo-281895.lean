import OMAStatements.S_mo_281895
open OMA.S_mo_281895
namespace OMAAux_S_mo_281895

theorem main_aux : ¬ (∀ (C D : Type) [PartialOrder C] [PartialOrder D] (f : C →o D),
    ∃ r : C →o D, Pres r ∧ f ≤ r ∧ ∀ g : C →o D, Pres g → f ≤ g → r ≤ g) := by
  intro h
  let C := WithTop ℕ
  let D := WithTop (WithTop ℕ)
  let f : C →o D :=
    { toFun := fun x => x.recTopCoe (⊤ : D) (fun n => (((n : WithTop ℕ)) : D))
      monotone' := by
        intro a b hab
        induction b using WithTop.recTopCoe with
        | top => exact le_top
        | coe m =>
          induction a using WithTop.recTopCoe with
          | top => exact absurd hab (WithTop.not_top_le_coe m)
          | coe k =>
            have : k ≤ m := WithTop.coe_le_coe.mp hab
            exact WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr this) }
  obtain ⟨r, hr, hfr, hmin⟩ := h C D f
  have hftop : f ⊤ = ⊤ := rfl
  have hfn : ∀ n : ℕ, f (n : C) = (((n : WithTop ℕ)) : D) := fun n => rfl
  let g : ℕ → C →o D := fun N =>
    { toFun := fun x => if x < (N : C) then f x else ⊤
      monotone' := by
        intro a b hab
        dsimp only
        split_ifs with h1 h2
        · exact f.monotone hab
        · exact le_top
        · exact absurd (lt_of_le_of_lt hab (by assumption)) h1
        · exact le_rfl }
  have hg_apply : ∀ N x, g N x = if x < (N : C) then f x else ⊤ := fun N x => rfl
  have hfg : ∀ N, f ≤ g N := by
    intro N x
    rw [hg_apply]
    split_ifs
    · exact le_rfl
    · exact le_top
  have hfin : ∀ (s : Set C), s.Nonempty → ∀ a : ℕ, IsLUB s (a : C) → (a : C) ∈ s := by
    intro s hs a ha
    by_contra hc
    cases a with
    | zero =>
      obtain ⟨x, hx⟩ := hs
      have : x ≤ ((0:ℕ) : C) := ha.1 hx
      have e : x = ((0:ℕ) : C) := le_antisymm this (by
        show (⊥ : C) ≤ x
        exact bot_le)
      exact hc (e ▸ hx)
    | succ m =>
      have : ((m+1 : ℕ) : C) ≤ (m : C) := by
        refine ha.2 (fun x hx => ?_)
        have h1 : x ≤ ((m+1 : ℕ) : C) := ha.1 hx
        have h2 : x ≠ ((m+1 : ℕ) : C) := fun e => hc (e ▸ hx)
        induction x using WithTop.recTopCoe with
        | top => exact absurd h1 (WithTop.not_top_le_coe _)
        | coe k =>
          have h3 : k ≤ m+1 := WithTop.coe_le_coe.mp h1
          have h4 : k ≠ m+1 := fun e => h2 (by subst e; rfl)
          exact (Nat.cast_le (α := C)).mpr (show k ≤ m by omega)
      have : m + 1 ≤ m := Nat.cast_le.mp this
      omega
  have hgP : ∀ N, Pres (g N) := by
    intro N s hs hdir a ha
    refine ⟨(g N).monotone.mem_upperBounds_image ha.1, fun b hb => ?_⟩
    by_cases has : a ∈ s
    · exact hb ⟨a, has, rfl⟩
    have hatop : a = ⊤ := by
      induction a using WithTop.recTopCoe with
      | top => rfl
      | coe n => exact absurd (hfin s hs n ha) has
    have : ∃ x ∈ s, ¬ x < (N : C) := by
      by_contra hc
      push Not at hc
      have : a ≤ (N : C) := ha.2 (fun x hx => (hc x hx).le)
      rw [hatop] at this
      exact WithTop.not_top_le_coe _ this
    obtain ⟨x, hx, hxN⟩ := this
    have h1 : g N x ≤ b := hb ⟨x, hx, rfl⟩
    rw [hg_apply, if_neg hxN] at h1
    exact le_trans le_top h1
  have hrn : ∀ n : ℕ, r (n : C) = (((n : WithTop ℕ)) : D) := by
    intro n
    refine le_antisymm ?_ (hfr (n : C))
    have h1 := hmin (g (n+1)) (hgP _) (hfg _) (n : C)
    rw [hg_apply, if_pos (show (n : C) < ((n+1 : ℕ) : C) from Nat.cast_lt.mpr (Nat.lt_succ_self n))] at h1
    exact h1
  have hrtop : r ⊤ = ⊤ := top_le_iff.mp (hfr ⊤)
  let s : Set C := Set.range (fun n : ℕ => (n : C))
  have hlub : IsLUB s ⊤ := by
    refine ⟨fun x _ => le_top, fun b hb => ?_⟩
    induction b using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe m =>
      have h1 : ((m+1 : ℕ) : C) ≤ (m : C) := hb ⟨m+1, rfl⟩
      have : m + 1 ≤ m := Nat.cast_le.mp h1
      omega
  have hdir : DirectedOn (· ≤ ·) s := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨_, ⟨max a b, rfl⟩, WithTop.coe_le_coe.mpr (le_max_left _ _),
      WithTop.coe_le_coe.mpr (le_max_right _ _)⟩
  have h2 := hr s ⟨_, ⟨0, rfl⟩⟩ hdir ⊤ hlub
  rw [hrtop] at h2
  have h3 : (⊤ : D) ≤ ((⊤ : WithTop ℕ) : D) := by
    refine h2.2 ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [hrn]
    exact WithTop.coe_le_coe.mpr le_top
  exact WithTop.not_top_le_coe _ h3
end OMAAux_S_mo_281895

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281895.main) := by exact @OMAAux_S_mo_281895.main_aux
