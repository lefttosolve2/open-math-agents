import OMAStatements.S_mo_466282

/-!
# Proof for MO 466282

Because `f` and `g` are strictly monotone, `code f g` (`inl i ↦ 2 * f i`,
`inr j ↦ 2 * g j + 1`) is injective and its range `S` is infinite. Counting elements
of `S` strictly below `code f g a` via `Nat.count (· ∈ S)` yields an order-preserving
bijection `rank : (ℕ ⊕ ℕ) ≃ ℕ` satisfying `rank a < rank b ↔ code f g a < code f g b`,
from which both strict monotonicity conditions and both cross-comparisons follow.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  classical
  intro f g hf hg
  let c := OMA.S_mo_466282.code f g
  have hc_inj : Function.Injective c := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · simp only [c, OMA.S_mo_466282.code] at h
      exact congrArg Sum.inl (hf.injective (by omega))
    · simp only [c, OMA.S_mo_466282.code] at h
      omega
    · simp only [c, OMA.S_mo_466282.code] at h
      omega
    · simp only [c, OMA.S_mo_466282.code] at h
      exact congrArg Sum.inr (hg.injective (by omega))
  let S : Set ℕ := Set.range c
  have hS_inf : S.Infinite := Set.infinite_range_of_injective hc_inj
  let cnt : ℕ → ℕ := fun x => (Finset.filter (· ∈ S) (Finset.range x)).card
  have hcnt_mono : Monotone cnt := by
    intro x y hxy
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hxy))
  have hcnt_succ_of_mem : ∀ {x : ℕ}, x ∈ S → cnt (x + 1) = cnt x + 1 := by
    intro x hx
    simp only [cnt, Finset.range_add_one, Finset.filter_insert, if_pos hx]
    exact Finset.card_insert_of_notMem (by simp)
  have hcnt_succ_of_notMem : ∀ {x : ℕ}, x ∉ S → cnt (x + 1) = cnt x := by
    intro x hx
    simp only [cnt, Finset.range_add_one, Finset.filter_insert, if_neg hx]
  have hcnt_lt : ∀ {x y : ℕ}, x ∈ S → x < y → cnt x < cnt y := by
    intro x y hx hxy
    have h1 : cnt x + 1 = cnt (x + 1) := (hcnt_succ_of_mem hx).symm
    have h2 : cnt (x + 1) ≤ cnt y := hcnt_mono (Nat.succ_le_of_lt hxy)
    omega
  have hcnt_lt_iff : ∀ {x y : ℕ}, x ∈ S → y ∈ S → (cnt x < cnt y ↔ x < y) := by
    intro x y hx hy
    constructor
    · intro hlt
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hyx
      · exact lt_irrefl _ hlt
      · exact (lt_asymm hlt (hcnt_lt hy hyx)).elim
    · exact hcnt_lt hx
  have hcnt_injOn : Set.InjOn cnt S := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (ne_of_lt (hcnt_lt hx hlt))
    · rfl
    · exact absurd hxy.symm (ne_of_lt (hcnt_lt hy hgt))
  have hcnt_surj : ∀ n : ℕ, ∃ x ∈ S, cnt x = n := by
    intro n
    induction n with
    | zero =>
      have hex : (∃ x : ℕ, x ∈ S) := by
        obtain ⟨x, hx⟩ := hS_inf.nonempty
        exact ⟨x, hx⟩
      let x₀ := Nat.find hex
      have hx₀ : x₀ ∈ S := Nat.find_spec hex
      have h0 : cnt x₀ = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz
        rw [Finset.mem_range] at hz
        exact Nat.find_min hex hz
      exact ⟨x₀, hx₀, h0⟩
    | succ n ih =>
      obtain ⟨x, hx, hxn⟩ := ih
      have hex : ∃ y : ℕ, x < y ∧ y ∈ S := by
        obtain ⟨y, hyS, hxy⟩ := hS_inf.exists_gt x
        exact ⟨y, hxy, hyS⟩
      let y := Nat.find hex
      have hy_spec : x < y ∧ y ∈ S := Nat.find_spec hex
      have hy_step : ∀ k : ℕ, k ≤ y - (x + 1) → cnt (x + 1 + k) = cnt (x + 1) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          have hle : k ≤ y - (x + 1) := Nat.le_of_succ_le hk
          have hnot : x + 1 + k ∉ S := by
            intro hmem
            have hmin := Nat.find_min hex (show x + 1 + k < y by omega)
            exact hmin ⟨by omega, hmem⟩
          rw [← add_assoc, hcnt_succ_of_notMem hnot, ihk hle]
      have hy_eq : x + 1 + (y - (x + 1)) = y := by omega
      have hyn : cnt y = n + 1 := by
        rw [← hy_eq, hy_step _ le_rfl, hcnt_succ_of_mem hx, hxn]
      exact ⟨y, hy_spec.2, hyn⟩
  have hbij : Function.Bijective (fun a : ℕ ⊕ ℕ => cnt (c a)) := by
    constructor
    · intro a b h
      exact hc_inj (hcnt_injOn ⟨a, rfl⟩ ⟨b, rfl⟩ h)
    · intro n
      obtain ⟨x, ⟨a, rfl⟩, hxa⟩ := hcnt_surj n
      exact ⟨a, hxa⟩
  let rank : (ℕ ⊕ ℕ) ≃ ℕ := Equiv.ofBijective (fun a => cnt (c a)) hbij
  refine ⟨rank, ?_, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ hi
    change cnt (c (.inl i₁)) < cnt (c (.inl i₂))
    rw [hcnt_lt_iff ⟨_, rfl⟩ ⟨_, rfl⟩]
    simp only [c, OMA.S_mo_466282.code]
    have hfi := hf hi
    omega
  · intro j₁ j₂ hj
    change cnt (c (.inr j₁)) < cnt (c (.inr j₂))
    rw [hcnt_lt_iff ⟨_, rfl⟩ ⟨_, rfl⟩]
    simp only [c, OMA.S_mo_466282.code]
    have hgj := hg hj
    omega
  · intro i j
    change cnt (c (.inl i)) < cnt (c (.inr j)) ↔ f i ≤ g j
    rw [hcnt_lt_iff ⟨_, rfl⟩ ⟨_, rfl⟩]
    simp only [c, OMA.S_mo_466282.code]
    omega
  · intro i j
    change cnt (c (.inr j)) < cnt (c (.inl i)) ↔ g j < f i
    rw [hcnt_lt_iff ⟨_, rfl⟩ ⟨_, rfl⟩]
    simp only [c, OMA.S_mo_466282.code]
    omega
  · intro a b
    exact hcnt_lt_iff ⟨a, rfl⟩ ⟨b, rfl⟩
