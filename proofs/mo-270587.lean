import OMAStatements.S_mo_270587
import Mathlib
-- Credit: @pankajarm

namespace OMA.X270587

theorem part1 : ((∀ (n : ℤ), n ≠ 0 → ∀ x : ℚ, ∃ y : ℚ, (n : ℚ) * y = x) ∧
     (let tMul : (ℕ → ℚ) → (ℕ → ℚ) := fun q k =>
        match k with
        | 0 => 0
        | k + 1 => q k
      let onePoly : ℕ → ℚ := fun k => if k = 0 then 1 else 0
      (∀ q₁ q₂, tMul q₁ = tMul q₂ → q₁ = q₂) ∧
      (¬ ∃ q : ℕ → ℚ, tMul q = onePoly))) := by
  refine ⟨fun n hn x => ⟨x / n, ?_⟩, ?_, ?_⟩
  · have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    field_simp
  · intro q₁ q₂ h
    funext k
    exact congrFun h (k + 1)
  · rintro ⟨q, hq⟩
    have := congrFun hq 0
    simp at this

theorem part2 (TK TL TM TZ TH : Type)
      [AddCommGroup TK] [AddCommGroup TL] [AddCommGroup TM]
      [AddCommGroup TZ] [AddCommGroup TH]
      (Tf : TK →+ TL) (Tg : TL →+ TM)
      (Tι : TZ →+ TL) (Tf' : TK →+ TZ) (Tπ : TZ →+ TH) :
      (∀ x, Tι (Tf' x) = Tf x) →
      (∀ z, Tg (Tι z) = 0) →
      (∀ z₁ z₂, Tι z₁ = Tι z₂ → z₁ = z₂) →
      (∀ y, Tg y = 0 → ∃ z, Tι z = y) →
      (∀ h, ∃ z, Tπ z = h) →
      (∀ x, Tπ (Tf' x) = 0) →
      (∀ z, Tπ z = 0 → ∃ x, Tf' x = z) →
      (∀ h : TH, ∃ y : TL, Tg y = 0 ∧ ∃ z : TZ, Tι z = y ∧ Tπ z = h) ∧
      (∀ (y₁ y₂ : TL) (z₁ z₂ : TZ), Tι z₁ = y₁ → Tι z₂ = y₂ →
        (Tπ z₁ = Tπ z₂ ↔ ∃ x : TK, y₁ - y₂ = Tf x)) := by
  intro h1 h2 h3 _h4 h5 h6 h7
  refine ⟨fun h => ?_, fun y₁ y₂ z₁ z₂ e₁ e₂ => ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := h5 h
    exact ⟨Tι z, h2 z, z, rfl, rfl⟩
  · obtain ⟨x, hx⟩ := h7 (z₁ - z₂) (by rw [map_sub, h, sub_self])
    refine ⟨x, ?_⟩
    rw [← h1, hx, map_sub, e₁, e₂]
  · have : z₁ - z₂ = Tf' x := h3 _ _ (by rw [map_sub, e₁, e₂, hx, h1])
    have h' : Tπ (z₁ - z₂) = 0 := by rw [this, h6]
    rw [map_sub, sub_eq_zero] at h'
    exact h'

theorem shift (H : ℕ → ℕ → Type) [∀ q k, AddCommGroup (H q k)]
    (δ : ∀ q k, 1 ≤ q → H q (k + 1) →+ H (q + 1) k)
    (hi : ∀ q k (hq : 1 ≤ q) x, δ q k hq x = 0 → x = 0)
    (hs : ∀ q k (hq : 1 ≤ q) y, ∃ x, δ q k hq x = y) :
    ∀ m k, ∃ (f : H 1 (k + m) →+ H (m + 1) k),
        (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y) := by
  intro m
  induction m with
  | zero => intro k; exact ⟨AddMonoidHom.id _, fun x hx => hx, fun y => ⟨y, rfl⟩⟩
  | succ m ih =>
    intro k
    obtain ⟨f, fi, fs⟩ := ih (k + 1)
    rw [show k + (m + 1) = k + 1 + m by omega]
    refine ⟨(δ (m + 1) k (by omega)).comp f, fun x hx => fi x (hi _ _ _ _ hx), fun y => ?_⟩
    obtain ⟨u, rfl⟩ := hs (m + 1) k (by omega) y
    obtain ⟨x, rfl⟩ := fs u
    exact ⟨x, rfl⟩

theorem inj_of {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (f : G →+ G')
    (h : ∀ x, f x = 0 → x = 0) (a b : G) (e : f a = f b) : a = b := by
  have := h (a - b) (by rw [map_sub, e, sub_self])
  exact sub_eq_zero.mp this

theorem part3 (H0Z H0J : ℕ → Type) (H : ℕ → ℕ → Type)
      [∀ k, AddCommGroup (H0Z k)] [∀ k, AddCommGroup (H0J k)]
      [∀ q k, AddCommGroup (H q k)]
      (ι0 : ∀ k, H0Z k →+ H0J k)
      (π0 : ∀ k, H0J k →+ H0Z (k + 1))
      (δ0 : ∀ k, H0Z (k + 1) →+ H 1 k)
      (δ : ∀ q k, 1 ≤ q → H q (k + 1) →+ H (q + 1) k) :
      (∀ k x, ι0 k x = 0 → x = 0) →
      (∀ k x, π0 k (ι0 k x) = 0) →
      (∀ k y, π0 k y = 0 → ∃ x, ι0 k x = y) →
      (∀ k y, δ0 k (π0 k y) = 0) →
      (∀ k z, δ0 k z = 0 → ∃ y, π0 k y = z) →
      (∀ k h, ∃ z, δ0 k z = h) →
      (∀ q k (hq : 1 ≤ q) x, δ q k hq x = 0 → x = 0) →
      (∀ q k (hq : 1 ≤ q) y, ∃ x, δ q k hq x = y) →
      let d : ∀ k, H0J k →+ H0J (k + 1) := fun k => (ι0 (k + 1)).comp (π0 k)
      (∀ k y, d (k + 1) (d k y) = 0) ∧
      ((∀ x, d 0 (ι0 0 x) = 0) ∧
       (∀ x₁ x₂, ι0 0 x₁ = ι0 0 x₂ → x₁ = x₂) ∧
       (∀ y, d 0 y = 0 → ∃ x, ι0 0 x = y)) ∧
      (∀ m k, ∃ (f : H 1 (k + m) →+ H (m + 1) k),
        (∀ x, f x = 0 → x = 0) ∧ (∀ y, ∃ x, f x = y)) ∧
      (∀ m,
        (∀ y : H0J (m + 1), d (m + 1) y = 0 ↔ ∃ z : H0Z (m + 1), ι0 (m + 1) z = y) ∧
        ∃ (ψ : H0Z (m + 1) →+ H (m + 1) 0),
          (∀ h : H (m + 1) 0, ∃ z : H0Z (m + 1), ψ z = h) ∧
          (∀ z : H0Z (m + 1), ψ z = 0 ↔ ∃ x : H0J m, d m x = ι0 (m + 1) z)) := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 d
  have dd : ∀ k y, d k y = ι0 (k + 1) (π0 k y) := fun k y => rfl
  have hsh := shift H δ h7 h8
  refine ⟨fun k y => ?_, ⟨fun x => ?_, inj_of _ (h1 0), fun y hy => ?_⟩, hsh, fun m => ⟨?_, ?_⟩⟩
  · rw [dd, dd, h2, map_zero]
  · rw [dd, h2, map_zero]
  · rw [dd] at hy
    exact h3 0 y (h1 _ _ hy)
  · intro y
    rw [dd]
    constructor
    · intro hy; exact h3 _ y (h1 _ _ hy)
    · rintro ⟨z, rfl⟩; rw [h2, map_zero]
  · have hc := hsh m 0
    rw [Nat.zero_add] at hc
    obtain ⟨f, fi, fs⟩ := hc
    refine ⟨f.comp (δ0 m), fun h => ?_, fun z => ⟨fun hz => ?_, fun ⟨x, hx⟩ => ?_⟩⟩
    · obtain ⟨u, rfl⟩ := fs h
      obtain ⟨z, rfl⟩ := h6 m u
      exact ⟨z, rfl⟩
    · obtain ⟨y, hy⟩ := h5 m z (fi _ hz)
      exact ⟨y, by rw [dd, hy]⟩
    · rw [dd] at hx
      have := inj_of _ (h1 _) _ _ hx
      show f (δ0 m z) = 0
      rw [← this, h4, map_zero]

theorem part4 (A₀ A₁ A₂ B₀ B₁ B₂ ZA ZB HA HB : Type)
      [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂]
      [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
      [AddCommGroup ZA] [AddCommGroup ZB]
      [AddCommGroup HA] [AddCommGroup HB]
      (dA0 : A₀ →+ A₁) (dA1 : A₁ →+ A₂)
      (dB0 : B₀ →+ B₁) (dB1 : B₁ →+ B₂)
      (e0 : A₀ ≃+ B₀) (e1 : A₁ ≃+ B₁) (e2 : A₂ ≃+ B₂)
      (ιA : ZA →+ A₁) (qA : ZA →+ HA)
      (ιB : ZB →+ B₁) (qB : ZB →+ HB) :
      (∀ x, e1 (dA0 x) = dB0 (e0 x)) →
      (∀ y, e2 (dA1 y) = dB1 (e1 y)) →
      (∀ z₁ z₂, ιA z₁ = ιA z₂ → z₁ = z₂) →
      (∀ y, dA1 y = 0 ↔ ∃ z, ιA z = y) →
      (∀ h : HA, ∃ z : ZA, qA z = h) →
      (∀ z : ZA, qA z = 0 ↔ ∃ x : A₀, dA0 x = ιA z) →
      (∀ z₁ z₂, ιB z₁ = ιB z₂ → z₁ = z₂) →
      (∀ y, dB1 y = 0 ↔ ∃ z, ιB z = y) →
      (∀ h : HB, ∃ z : ZB, qB z = h) →
      (∀ z : ZB, qB z = 0 ↔ ∃ x : B₀, dB0 x = ιB z) →
      ∃ R : HA → HB → Prop,
        (∀ hA, ∃! hB, R hA hB) ∧
        (∀ hB, ∃! hA, R hA hB) ∧
        (R 0 0) ∧
        (∀ hA₁ hA₂ hB₁ hB₂, R hA₁ hB₁ → R hA₂ hB₂ → R (hA₁ + hA₂) (hB₁ + hB₂)) := by
  intro c0 c1 _iA zA sA kA _iB zB sB kB
  refine ⟨fun hA hB => ∃ a b, qA a = hA ∧ qB b = hB ∧ e1 (ιA a) = ιB b, ?_, ?_,
    ⟨0, 0, map_zero _, map_zero _, by simp⟩, ?_⟩
  · intro hA
    obtain ⟨a, rfl⟩ := sA hA
    have ha : dA1 (ιA a) = 0 := (zA _).2 ⟨a, rfl⟩
    have hb : dB1 (e1 (ιA a)) = 0 := by rw [← c1, ha, map_zero]
    obtain ⟨b, hb'⟩ := (zB _).1 hb
    refine ⟨qB b, ⟨a, b, rfl, rfl, hb'.symm⟩, ?_⟩
    rintro _ ⟨a', b', ha', rfl, hab'⟩
    obtain ⟨x, hx⟩ := (kA (a' - a)).1 (by rw [map_sub, ha', sub_self])
    have : dB0 (e0 x) = ιB (b' - b) := by
      rw [← c0, hx, map_sub, map_sub, map_sub, hab', hb']
    have := (kB _).2 ⟨_, this⟩
    rw [map_sub, sub_eq_zero] at this
    exact this
  · intro hB
    obtain ⟨b, rfl⟩ := sB hB
    have hb : dB1 (ιB b) = 0 := (zB _).2 ⟨b, rfl⟩
    have ha : dA1 (e1.symm (ιB b)) = 0 := by
      apply e2.injective
      rw [c1, AddEquiv.apply_symm_apply, hb, map_zero]
    obtain ⟨a, ha'⟩ := (zA _).1 ha
    refine ⟨qA a, ⟨a, b, rfl, rfl, by rw [ha', AddEquiv.apply_symm_apply]⟩, ?_⟩
    rintro _ ⟨a', b', rfl, hb', hab'⟩
    obtain ⟨x, hx⟩ := (kB (b' - b)).1 (by rw [map_sub, hb', sub_self])
    have : dA0 (e0.symm x) = ιA (a' - a) := by
      apply e1.injective
      rw [c0, AddEquiv.apply_symm_apply, hx, map_sub, map_sub, map_sub, hab', ha',
        AddEquiv.apply_symm_apply]
    have := (kA _).2 ⟨_, this⟩
    rw [map_sub, sub_eq_zero] at this
    exact this
  · rintro _ _ _ _ ⟨a₁, b₁, rfl, rfl, h₁⟩ ⟨a₂, b₂, rfl, rfl, h₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, map_add _ _ _, map_add _ _ _, by rw [map_add, map_add, h₁, h₂,
      map_add]⟩

end OMA.X270587

theorem OMA.solution : type_of% @OMA.S_mo_270587.main :=
  ⟨OMA.X270587.part1, OMA.X270587.part2, OMA.X270587.part3, OMA.X270587.part4⟩
