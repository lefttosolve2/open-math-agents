import OMAStatements.S_mo_402371
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

open OMA.S_mo_402371

namespace OMA.P_mo_402371

def sign (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

theorem sign_cases (k : ℤ) : sign k = 1 ∨ sign k = -1 := by
  unfold sign
  split <;> simp

theorem sign_flip (k : ℤ) : sign (k - 1) = -sign k := by
  unfold sign
  split <;> split <;> omega

theorem sign_prod (j k : ℤ) :
    sign (j * k) = if j % 2 = 0 ∨ k % 2 = 0 then 1 else -1 := by
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  unfold sign
  rw [Int.mul_emod]
  rcases hj with hj | hj <;> rcases hk with hk | hk <;> simp [hj, hk]

theorem skew_sign (j k ε : ℤ) :
    sign k * (sign ((j - 1) * (k - 1)) * ε) = (sign (j * k) * -ε) * sign j := by
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hj' : (j - 1) % 2 = 1 - j % 2 := by omega
  have hk' : (k - 1) % 2 = 1 - k % 2 := by omega
  rw [sign_prod, sign_prod]
  rcases hj with hj | hj <;> rcases hk with hk | hk <;>
    simp [sign, hj, hk, hj', hk']

theorem chain_at {A : Type} [AddCommGroup A] {C : ℤ → Type}
    [∀ k, AddCommGroup (C k)] (d : ∀ j k, C j →+ C k) (B : ∀ j k, C j →+ C k →+ A)
    (h : ∀ j k x y, B (j - 1) k (d j (j - 1) x) y +
      sign j • B j (k - 1) x (d k (k - 1) y) = 0)
    {j k a b : ℤ} (ha : a = j - 1) (hb : b = k - 1) (x : C j) (y : C k) :
    B a k (d j a x) y + sign j • B j b x (d k b y) = 0 := by
  subst a
  subst b
  exact h j k x y

theorem shift_two {A : Type} [AddCommGroup A] (τ : A →+ A) (n ε : ℤ)
    (C : ℤ → Type) [∀ k, AddCommGroup (C k)]
    (d : ∀ j k, C j →+ C k) (B : ∀ j k, C j →+ C k →+ A)
    (q : ∀ k, C k → A) (L : ∀ k, C k → Prop)
    (hd : ∀ j k, k ≠ j - 1 → ∀ x, d j k x = 0)
    (hdd : ∀ j k l x, d k l (d j k x) = 0)
    (hb : ∀ j k, j + k ≠ n → ∀ x y, B j k x y = 0)
    (hs : ∀ j k x y, B k j y x = (sign (j * k) * ε) • τ (B j k x y))
    (hc : ∀ j k x y, B (j - 1) k (d j (j - 1) x) y +
      sign j • B j (k - 1) x (d k (k - 1) y) = 0)
    (hn : ∀ j x, (∀ k y, B j k x y = 0) → x = 0)
    (hq : ∀ k x y, q k (x + y) - q k x - q k y = B k k x y)
    (hl : ∀ j k x, L j x → L k (d j k x))
    (hi : ∀ j k x y, L j x → L k y → B j k x y = 0)
    (ho : ∀ j x, (∀ k y, L k y → B j k x y = 0) → L j x)
    (f : ℤ → ℤ) (m : ℤ)
    (hf : ∀ j k, f k = f j - 1 ↔ k = j - 1)
    (hm : ∀ j k, f j + f k = n → j + k = m)
    (hp : ∀ j, f j % 2 = j % 2) (hr : Function.Surjective f) :
    (∀ j k, k ≠ j - 1 → ∀ x, d (f j) (f k) x = 0) ∧
    (∀ j k l x, d (f k) (f l) (d (f j) (f k) x) = 0) ∧
    (∀ j k, j + k ≠ m → ∀ x y, (-B (f j) (f k)) x y = 0) ∧
    (∀ j k x y, (-B (f k) (f j)) y x = (sign (j * k) * ε) • τ ((-B (f j) (f k)) x y)) ∧
    (∀ j k x y, (-B (f (j - 1)) (f k)) (d (f j) (f (j - 1)) x) y +
      sign j • (-B (f j) (f (k - 1))) x (d (f k) (f (k - 1)) y) = 0) ∧
    (∀ j x, (∀ k y, (-B (f j) (f k)) x y = 0) → x = 0) ∧
    (∀ k x y, -q (f k) (x + y) - (-q (f k) x) - (-q (f k) y) = (-B (f k) (f k)) x y) ∧
    (∀ j k x, L (f j) x → L (f k) (d (f j) (f k) x)) ∧
    (∀ j k x y, L (f j) x → L (f k) y → (-B (f j) (f k)) x y = 0) ∧
    (∀ j x, (∀ k y, L (f k) y → (-B (f j) (f k)) x y = 0) → L (f j) x) := by
  refine ⟨?_, fun j k l => hdd (f j) (f k) (f l), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j k h => hd _ _ (h ∘ (hf j k).mp)
  · intro j k h x y
    simp [hb _ _ (h ∘ hm j k)]
  · intro j k x y
    have hs' : sign (f j * f k) = sign (j * k) := by rw [sign_prod, sign_prod, hp, hp]
    simp [hs (f j) (f k) x y, hs']
  · intro j k x y
    have e := chain_at d B hc ((hf j (j - 1)).mpr rfl) ((hf k (k - 1)).mpr rfl) x y
    have hsign : sign (f j) = sign j := by unfold sign; rw [hp]
    rw [hsign] at e
    simp only [AddMonoidHom.neg_apply, smul_neg, ← neg_add, e, neg_zero]
  · intro j x h
    apply hn (f j) x
    intro k y
    obtain ⟨l, rfl⟩ := hr k
    simpa using h l y
  · intro k x y
    simp only [AddMonoidHom.neg_apply, ← hq (f k) x y]
    abel
  · exact fun j k => hl (f j) (f k)
  · intro j k x y hx hy
    simp [hi _ _ x y hx hy]
  · intro j x h
    apply ho (f j) x
    intro k y hy
    obtain ⟨l, rfl⟩ := hr k
    simpa using h l y hy

theorem pair_eval (f : (ℤ × ℤ) →+ ℤ) (a b : ℤ) :
    f (a, b) = a * f (1, 0) + b * f (0, 1) := by
  have h : (a, b) = a • ((1, 0) : ℤ × ℤ) + b • ((0, 1) : ℤ × ℤ) := by
    ext <;> simp
  conv_lhs => rw [h, map_add, map_zsmul, map_zsmul]
  rfl

end OMA.P_mo_402371

open OMA.P_mo_402371

theorem OMA.solution : type_of% @OMA.S_mo_402371.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ τ hτ ε hε
    refine ⟨?_, ?_, ?_⟩
    · intro M₁ M₂ _ _ B₁ B₂ hs₁ hs₂ hn₁ hn₂
      refine ⟨fun p q => ?_, fun p hp => Prod.ext (hn₁ _ ?_) (hn₂ _ ?_)⟩
      · simp [hs₁ p.1 q.1, hs₂ p.2 q.2, smul_add]
      · intro y
        simpa using hp (y, 0)
      · intro y
        simpa using hp (0, y)
    · intro M _ B hn
      refine ⟨fun p q hp hq => ?_, fun p hp => ?_⟩
      · change p.1 = p.2 at hp
        change q.1 = q.2 at hq
        simp [hp, hq]
      · have h : p.1 - p.2 = 0 := hn _ (fun y => by simpa using hp (y, y) rfl)
        exact sub_eq_zero.mp h
    · intro M _
      refine ⟨fun p q => ?_, fun p q hp hq => ?_, fun p hp => ?_⟩
      · dsimp only
        simp [hτ, smul_add, smul_smul, hε, add_comm]
      · change p.2 = 0 at hp
        change q.2 = 0 at hq
        simp [hp, hq]
      · apply AddMonoidHom.ext
        intro x
        simpa using hp (x, 0) rfl
  · intro A _ τ hτ n ε hε C _ d B L s hd hdd hb hs hc hn hl hi ho
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k h x
      simp [hd (j - 1) (k - 1) (by omega : k - 1 ≠ j - 1 - 1) x]
    · intro j k l x
      simp [hdd (j - 1) (k - 1) (l - 1) x]
    · intro j k h x y
      simp [hb (j - 1) (k - 1) (by omega : j - 1 + (k - 1) ≠ n) x y]
    · intro j k x y
      change (sign k • B (k - 1) (j - 1)) y x =
        (sign (j * k) * -ε) • τ ((sign j • B (j - 1) (k - 1)) x y)
      simp only [AddMonoidHom.zsmul_apply, map_zsmul, smul_smul]
      rw [hs (j - 1) (k - 1) x y, smul_smul, show s = sign from rfl, skew_sign]
    · intro j k x y
      have e := chain_at d B hc rfl rfl x y
      change (sign (j - 1) • B (j - 1 - 1) (k - 1)) ((-d (j - 1) (j - 1 - 1)) x) y +
        sign j • (sign j • B (j - 1) (k - 1 - 1)) x ((-d (k - 1) (k - 1 - 1)) y) = 0
      rcases sign_cases j with hj | hj
      · simpa [sign_flip j, hj] using e
      · simp only [AddMonoidHom.zsmul_apply, AddMonoidHom.neg_apply, map_neg,
          sign_flip j, hj, neg_neg, one_smul, neg_smul, ← neg_add, neg_eq_zero]
        simpa only [sign_flip j, hj, neg_neg, one_smul] using e
    · intro j x h
      apply hn (j - 1) x
      intro k y
      have e : k + 1 - 1 = k := by omega
      have hh : ∀ y : C (k + 1 - 1), sign j • B (j - 1) (k + 1 - 1) x y = 0 :=
        fun y => h (k + 1) y
      rw [e] at hh
      rcases sign_cases j with hj | hj <;> simpa [hj] using hh y
    · intro j k x hx
      apply ho (k - 1)
      intro l y hy
      change B (k - 1) l ((-d (j - 1) (k - 1)) x) y = 0
      simp [hi _ _ _ y (hl _ _ x hx) hy]
    · intro j k x y hx hy
      simp [hi (j - 1) (k - 1) x y hx hy]
    · intro j x h
      apply ho (j - 1) x
      intro k y hy
      have hh : ∀ y : C (k + 1 - 1), L (k + 1 - 1) y → sign j • B (j - 1) (k + 1 - 1) x y = 0 :=
        fun y hy => h (k + 1) y hy
      rw [show k + 1 - 1 = k by omega] at hh
      rcases sign_cases j with hj | hj <;> simpa [hj] using hh y hy
  · intro A _ τ hτ n ε hε C _ d B q L s hd hdd hb hs hc hn hq hl hi ho
    constructor
    · exact shift_two τ n ε C d B q L hd hdd hb hs hc hn hq hl hi ho (· - 2) (n + 4)
        (by intro j k; omega) (by intro j k; omega)
        (by intro j; omega) (fun k => ⟨k + 2, by change k + 2 - 2 = k; omega⟩)
    · exact shift_two τ n ε C d B q L hd hdd hb hs hc hn hq hl hi ho (· + 2) (n - 4)
        (by intro j k; omega) (by intro j k; omega)
        (by intro j; omega) (fun k => ⟨k - 2, by change k - 2 + 2 = k; omega⟩)
  · refine ⟨⟨fun x y => mul_comm y x, fun x h => by simpa using h 1, ?_, ?_⟩, ?_, ?_⟩
    · intro x h
      exact (mul_eq_zero.mp h).elim id id
    · rintro ⟨L, hi, ho⟩
      have h : ∀ y, L y → y = 0 := fun y hy => (mul_eq_zero.mp (hi y y hy hy)).elim id id
      have h1 : L 1 := ho 1 (fun y hy => by simp [h y hy])
      have e := h 1 h1
      omega
    · rintro ⟨B, hs, hn⟩
      have h₁ : B 1 1 = 0 := by have e := hs 1 1; omega
      have h : (1 : ℤ) = 0 := hn 1 (fun y => by simpa [h₁] using map_zsmul (B 1) y (1 : ℤ))
      omega
    · intro B ha hb hs hn
      have hdiag (p) : B p p = 0 := by have h := hs p p; omega
      have hleft (q : ℤ × ℤ) (a b : ℤ) :
          B (a, b) q = a * B (1, 0) q + b * B (0, 1) q :=
        pair_eval (AddMonoidHom.mk' (fun p => B p q) fun p r => ha p r q) a b
      have hright (p : ℤ × ℤ) (a b : ℤ) :
          B p (a, b) = a * B p (1, 0) + b * B p (0, 1) :=
        pair_eval (AddMonoidHom.mk' (B p) (hb p)) a b
      have hcross : B (0, 1) (1, 0) ≠ 0 := by
        intro h
        have e : ((0, 1) : ℤ × ℤ) = (0, 0) := hn _ (fun ⟨a, b⟩ => by
          rw [hright]
          simp [h, hdiag])
        exact (by decide : ((0, 1) : ℤ × ℤ) ≠ (0, 0)) e
      refine ⟨?_, ?_⟩
      · rintro ⟨a, b⟩ ⟨c, e⟩ hb₀ he₀
        change b = 0 at hb₀
        change e = 0 at he₀
        subst b
        subst e
        rw [hleft (c, 0) a 0, hright (1, 0) c 0]
        simp [hdiag]
      · rintro ⟨a, b⟩ h
        have e := h (1, 0) rfl
        dsimp only at e ⊢
        rw [hleft, hdiag, mul_zero, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hcross
