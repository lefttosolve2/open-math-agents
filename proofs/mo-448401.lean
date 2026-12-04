import OMAStatements.S_mo_448401
import Mathlib

/-!
Write `(a, b, c)` for the coordinates and `ζ m` for the central element `(0, 0, m)`; then
`g * h = h * g * ζ (a g * b h - a h * b g)`. For a retraction `r` that is not the identity, take
`k` nontrivial in its kernel: commuting `k` with a suitable element gives `d ≠ 0` with
`r (ζ d) = 1`, hence a fixed point of `r` with `a = b = 0` is trivial (compare `d`-th and
`m`-th powers). So the larger retract is commutative and embeds in the plane by `(a, b)`.
With `u` in the larger retract killed by the smaller retraction and `h₁` nontrivial in the smaller
one, the vectors of `u` and `h₁` are parallel, so `u ^ m = h₁ ^ n` with `n ≠ 0`; applying the
smaller retraction gives `h₁ ^ n = 1`, which is impossible.
-/

private lemma mo_448401_zpow {G : Type} [Group G] (f : G → ℤ)
    (hf : ∀ g h, f (g * h) = f g + f h) (g : G) (n : ℤ) : f (g ^ n) = n * f g := by
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one] at h
    linarith
  have hinv : ∀ x, f x⁻¹ = -f x := by
    intro x
    have h := hf x x⁻¹
    rw [mul_inv_cancel, h1] at h
    linarith
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, h1, zero_mul]
  | succ k ih =>
    rw [zpow_add_one, hf, ih]
    ring
  | pred k ih =>
    rw [zpow_sub_one, hf, hinv, ih]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_448401.main := by
  intro G _ e hmul
  have ha : ∀ g h : G, (e (g * h)).1 = (e g).1 + (e h).1 := fun g h => by rw [hmul]
  have hb : ∀ g h : G, (e (g * h)).2.1 = (e g).2.1 + (e h).2.1 := fun g h => by rw [hmul]
  have hc : ∀ g h : G, (e (g * h)).2.2 = (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1 :=
    fun g h => by rw [hmul]
  have hext : ∀ g h : G, (e g).1 = (e h).1 → (e g).2.1 = (e h).2.1 →
      (e g).2.2 = (e h).2.2 → g = h :=
    fun g h h1 h2 h3 => e.injective (Prod.ext h1 (Prod.ext h2 h3))
  have ha1 : (e (1 : G)).1 = 0 := by
    have h := ha 1 1
    rw [mul_one] at h
    linarith
  have hb1 : (e (1 : G)).2.1 = 0 := by
    have h := hb 1 1
    rw [mul_one] at h
    linarith
  have hc1 : (e (1 : G)).2.2 = 0 := by
    have h := hc 1 1
    rw [mul_one, ha1, hb1] at h
    linarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℤ → G, ∀ m, e (ζ m) = (0, 0, m) :=
    ⟨fun m => e.symm (0, 0, m), fun m => e.apply_symm_apply _⟩
  obtain ⟨X, hX⟩ : ∃ X : G, e X = (1, 0, 0) := ⟨e.symm (1, 0, 0), e.apply_symm_apply _⟩
  obtain ⟨Y, hY⟩ : ∃ Y : G, e Y = (0, 1, 0) := ⟨e.symm (0, 1, 0), e.apply_symm_apply _⟩
  have haζ : ∀ m, (e (ζ m)).1 = 0 := fun m => by rw [hζ]
  have hbζ : ∀ m, (e (ζ m)).2.1 = 0 := fun m => by rw [hζ]
  have hcζ : ∀ m, (e (ζ m)).2.2 = m := fun m => by rw [hζ]
  have haX : (e X).1 = 1 := by rw [hX]
  have hbX : (e X).2.1 = 0 := by rw [hX]
  have haY : (e Y).1 = 0 := by rw [hY]
  have hbY : (e Y).2.1 = 1 := by rw [hY]
  have hζ0 : ζ 0 = 1 := by
    apply hext
    · rw [haζ, ha1]
    · rw [hbζ, hb1]
    · rw [hcζ, hc1]
  have hζadd : ∀ m n : ℤ, ζ m * ζ n = ζ (m + n) := by
    intro m n
    apply hext
    · linarith [ha (ζ m) (ζ n), haζ m, haζ n, haζ (m + n)]
    · linarith [hb (ζ m) (ζ n), hbζ m, hbζ n, hbζ (m + n)]
    · have h := hc (ζ m) (ζ n)
      rw [haζ m, zero_mul] at h
      linarith [hcζ m, hcζ n, hcζ (m + n)]
  have hζinv : ∀ m : ℤ, (ζ m)⁻¹ = ζ (-m) := by
    intro m
    apply inv_eq_of_mul_eq_one_right
    rw [hζadd, add_neg_cancel, hζ0]
  have hζpow : ∀ m n : ℤ, ζ m ^ n = ζ (m * n) := by
    intro m n
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, mul_zero, hζ0]
    | succ k ih => rw [zpow_add_one, ih, hζadd, mul_add, mul_one]
    | pred k ih => rw [zpow_sub_one, ih, hζinv, hζadd, mul_sub, mul_one, sub_eq_add_neg]
  have hcomm : ∀ (g h : G) (δ : ℤ), δ = (e g).1 * (e h).2.1 - (e h).1 * (e g).2.1 →
      g * h = h * g * ζ δ := by
    intro g h δ hδ
    apply hext
    · linarith [ha g h, ha (h * g) (ζ δ), ha h g, haζ δ]
    · linarith [hb g h, hb (h * g) (ζ δ), hb h g, hbζ δ]
    · have h1 := hc (h * g) (ζ δ)
      rw [hbζ δ, mul_zero] at h1
      linarith [hc g h, hc h g, hcζ δ]
  have hK : ∀ r : G →* G, (∀ g, r (r g) = r g) → (∃ g₀, r g₀ ≠ g₀) →
      ∀ g, r g = g → (e g).1 = 0 → (e g).2.1 = 0 → g = 1 := by
    rintro r hid ⟨g₀, hg₀⟩
    have hk1 : r (g₀⁻¹ * r g₀) = 1 := by rw [map_mul, map_inv, hid, inv_mul_cancel]
    have hkne : g₀⁻¹ * r g₀ ≠ 1 := fun h => hg₀ (inv_mul_eq_one.mp h).symm
    generalize g₀⁻¹ * r g₀ = k at hk1 hkne
    have hstar : ∀ (t : G) (δ : ℤ), δ = (e k).1 * (e t).2.1 - (e t).1 * (e k).2.1 →
        r (ζ δ) = 1 := by
      intro t δ hδ
      have h := congrArg r (hcomm k t δ hδ)
      rw [map_mul, map_mul, map_mul, hk1, one_mul, mul_one] at h
      have h' : r t * r (ζ δ) = r t * 1 := by
        rw [mul_one]
        exact h.symm
      exact mul_left_cancel h'
    obtain ⟨d, hd0, hd⟩ : ∃ d : ℤ, d ≠ 0 ∧ r (ζ d) = 1 := by
      by_cases hak : (e k).1 = 0
      · by_cases hbk : (e k).2.1 = 0
        · refine ⟨(e k).2.2, ?_, ?_⟩
          · intro hck
            apply hkne
            apply hext
            · rw [hak, ha1]
            · rw [hbk, hb1]
            · rw [hck, hc1]
          · have hkζ : k = ζ (e k).2.2 := by
              apply hext
              · rw [hak, haζ]
              · rw [hbk, hbζ]
              · rw [hcζ]
            rw [← hkζ]
            exact hk1
        · refine ⟨-(e k).2.1, neg_ne_zero.mpr hbk, ?_⟩
          apply hstar X
          rw [haX, hbX]
          ring
      · refine ⟨(e k).1, hak, ?_⟩
        apply hstar Y
        rw [haY, hbY]
        ring
    intro g hrg hag hbg
    obtain ⟨m, hm⟩ : ∃ m : ℤ, g = ζ m := by
      refine ⟨(e g).2.2, ?_⟩
      apply hext
      · rw [hag, haζ]
      · rw [hbg, hbζ]
      · rw [hcζ]
    rw [hm] at hrg
    have h1 : r (ζ m ^ d) = ζ m ^ d := by rw [map_zpow, hrg]
    have h2 : r (ζ m ^ d) = 1 := by
      rw [hζpow, mul_comm, ← hζpow, map_zpow, hd, one_zpow]
    have h3 : ζ (m * d) = 1 := by
      rw [← hζpow]
      exact h1.symm.trans h2
    have h4 : m * d = 0 := by
      have h := hcζ (m * d)
      rw [h3, hc1] at h
      exact h.symm
    have hm0 : m = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · exact h
      · exact absurd h hd0
    rw [hm, hm0, hζ0]
  rintro ⟨H₁, H₂, ⟨r₁, hr₁mem, hr₁fix⟩, ⟨r₂, hr₂mem, hr₂fix⟩, hbot, h12, htop⟩
  obtain ⟨h₁, hh₁, hh₁ne⟩ := SetLike.exists_of_lt hbot
  obtain ⟨h₂, hh₂, hh₂ne⟩ := SetLike.exists_of_lt h12
  obtain ⟨g₀, -, hg₀⟩ := SetLike.exists_of_lt htop
  have hh₁ne' : h₁ ≠ 1 := fun h => hh₁ne (Subgroup.mem_bot.mpr h)
  have hK₂ := hK r₂ (fun g => hr₂fix _ (hr₂mem g))
    ⟨g₀, fun h => hg₀ (by rw [← h]; exact hr₂mem g₀)⟩
  have hr₁h₂ : r₁ h₂ ≠ h₂ := fun h => hh₂ne (by rw [← h]; exact hr₁mem h₂)
  obtain ⟨u, hu⟩ : ∃ u, u = h₂ * (r₁ h₂)⁻¹ := ⟨_, rfl⟩
  have hu2 : u ∈ H₂ := by
    rw [hu]
    exact H₂.mul_mem hh₂ (H₂.inv_mem (h12.le (hr₁mem h₂)))
  have hu1 : r₁ u = 1 := by
    rw [hu, map_mul, map_inv, hr₁fix _ (hr₁mem h₂), mul_inv_cancel]
  have hune : u ≠ 1 := by
    intro h
    rw [hu] at h
    exact hr₁h₂ (mul_inv_eq_one.mp h).symm
  have hfu : r₂ u = u := hr₂fix u hu2
  have hfh₁ : r₂ h₁ = h₁ := hr₂fix h₁ (h12.le hh₁)
  have hpar : (e u).1 * (e h₁).2.1 - (e h₁).1 * (e u).2.1 = 0 := by
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, δ = (e u).1 * (e h₁).2.1 - (e h₁).1 * (e u).2.1 := ⟨_, rfl⟩
    have hc' := hcomm u h₁ δ hδ
    have h := congrArg r₂ hc'
    rw [map_mul, map_mul, map_mul, hfu, hfh₁] at h
    have hfix : r₂ (ζ δ) = ζ δ := mul_left_cancel (h.symm.trans hc')
    have h0 := hK₂ (ζ δ) hfix (haζ δ) (hbζ δ)
    have h4 := hcζ δ
    rw [h0, hc1] at h4
    rw [← hδ]
    exact h4.symm
  have hu_nz : ¬ ((e u).1 = 0 ∧ (e u).2.1 = 0) := fun h => hune (hK₂ u hfu h.1 h.2)
  have hh_nz : ¬ ((e h₁).1 = 0 ∧ (e h₁).2.1 = 0) := fun h => hh₁ne' (hK₂ h₁ hfh₁ h.1 h.2)
  obtain ⟨m, n, hn0, hma, hmb⟩ : ∃ m n : ℤ, n ≠ 0 ∧ m * (e u).1 = n * (e h₁).1 ∧
      m * (e u).2.1 = n * (e h₁).2.1 := by
    by_cases ha0 : (e h₁).1 = 0
    · have hb0 : (e h₁).2.1 ≠ 0 := fun h => hh_nz ⟨ha0, h⟩
      have hau : (e u).1 = 0 := by
        have hp := hpar
        rw [ha0, zero_mul, sub_zero] at hp
        rcases mul_eq_zero.mp hp with h | h
        · exact h
        · exact absurd h hb0
      have hbu : (e u).2.1 ≠ 0 := fun h => hu_nz ⟨hau, h⟩
      refine ⟨(e h₁).2.1, (e u).2.1, hbu, ?_, ?_⟩
      · rw [hau, ha0, mul_zero, mul_zero]
      · ring
    · have hau : (e u).1 ≠ 0 := by
        intro h
        have hp := hpar
        rw [h, zero_mul, zero_sub, neg_eq_zero] at hp
        rcases mul_eq_zero.mp hp with h' | h'
        · exact ha0 h'
        · exact hu_nz ⟨h, h'⟩
      refine ⟨(e h₁).1, (e u).1, hau, ?_, ?_⟩
      · ring
      · linarith
  have hw : u ^ m * (h₁ ^ n)⁻¹ = 1 := by
    apply hK₂
    · rw [map_mul, map_inv, map_zpow, map_zpow, hfu, hfh₁]
    · have e1 : (e (u ^ m)).1 = m * (e u).1 := mo_448401_zpow (fun g => (e g).1) ha u m
      have e2 : (e (h₁ ^ n)).1 = n * (e h₁).1 := mo_448401_zpow (fun g => (e g).1) ha h₁ n
      have e3 := ha (u ^ m * (h₁ ^ n)⁻¹) (h₁ ^ n)
      rw [inv_mul_cancel_right] at e3
      linarith
    · have e1 : (e (u ^ m)).2.1 = m * (e u).2.1 :=
        mo_448401_zpow (fun g => (e g).2.1) hb u m
      have e2 : (e (h₁ ^ n)).2.1 = n * (e h₁).2.1 :=
        mo_448401_zpow (fun g => (e g).2.1) hb h₁ n
      have e3 := hb (u ^ m * (h₁ ^ n)⁻¹) (h₁ ^ n)
      rw [inv_mul_cancel_right] at e3
      linarith
  have hpow : h₁ ^ n = 1 := by
    have h1 : u ^ m = h₁ ^ n := mul_inv_eq_one.mp hw
    have h2 := congrArg r₁ h1
    rw [map_zpow, map_zpow, hu1, one_zpow, hr₁fix h₁ hh₁] at h2
    exact h2.symm
  have e1 : (e (h₁ ^ n)).1 = n * (e h₁).1 := mo_448401_zpow (fun g => (e g).1) ha h₁ n
  have e2 : (e (h₁ ^ n)).2.1 = n * (e h₁).2.1 := mo_448401_zpow (fun g => (e g).2.1) hb h₁ n
  rw [hpow, ha1] at e1
  rw [hpow, hb1] at e2
  apply hh_nz
  constructor
  · rcases mul_eq_zero.mp e1.symm with h | h
    · exact absurd h hn0
    · exact h
  · rcases mul_eq_zero.mp e2.symm with h | h
    · exact absurd h hn0
    · exact h
