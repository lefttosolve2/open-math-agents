import OMAStatements.S_mo_402371
import Mathlib

-- Problem: mo-402371
-- Upstream: https://mathoverflow.net/questions/402371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_402371

theorem part1 :
    (∀ (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
      (ε : ℤ) (_hε : ε * ε = 1),
      (∀ (M₁ M₂ : Type) [AddCommGroup M₁] [AddCommGroup M₂]
        (B₁ : M₁ →+ M₁ →+ A) (B₂ : M₂ →+ M₂ →+ A),
        (∀ x y, B₁ y x = ε • τ (B₁ x y)) →
        (∀ x y, B₂ y x = ε • τ (B₂ x y)) →
        (∀ x, (∀ y, B₁ x y = 0) → x = 0) →
        (∀ x, (∀ y, B₂ x y = 0) → x = 0) →
        let Bsum : (M₁ × M₂) → (M₁ × M₂) → A :=
          fun p q => B₁ p.1 q.1 + B₂ p.2 q.2
        (∀ p q, Bsum q p = ε • τ (Bsum p q)) ∧
        (∀ p, (∀ q, Bsum p q = 0) → p = (0, 0))) ∧
      (∀ (M : Type) [AddCommGroup M] (B : M →+ M →+ A),
        (∀ x, (∀ y, B x y = 0) → x = 0) →
        let Bdiff : (M × M) → (M × M) → A :=
          fun p q => B p.1 q.1 - B p.2 q.2
        let Δ : M × M → Prop := fun p => p.1 = p.2
        (∀ p q, Δ p → Δ q → Bdiff p q = 0) ∧
        (∀ p, (∀ q, Δ q → Bdiff p q = 0) → Δ p)) ∧
      (∀ (M : Type) [AddCommGroup M],
        let H : (M × (M →+ A)) → (M × (M →+ A)) → A :=
          fun p q => p.2 q.1 + ε • τ (q.2 p.1)
        let L : M × (M →+ A) → Prop := fun p => p.2 = 0
        (∀ p q, H q p = ε • τ (H p q)) ∧
        (∀ p q, L p → L q → H p q = 0) ∧
        (∀ p, (∀ q, L q → H p q = 0) → L p))) := by
  intro A _ τ ht e he
  refine ⟨?_, ?_, ?_⟩
  · intro M N _ _ B D s t u v
    dsimp only
    constructor
    · intro p q
      rw [s, t, map_add, smul_add]
    · intro p h
      exact Prod.ext (u _ fun y => by simpa using h (y, 0))
        (v _ fun y => by simpa using h (0, y))
  · intro M _ B u
    dsimp only
    constructor
    · intro p q hp hq
      rw [hp, hq, sub_self]
    · intro p h
      apply sub_eq_zero.mp
      apply u
      intro y
      rw [map_sub, AddMonoidHom.sub_apply]
      exact h (y, y) rfl
  · intro M _
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro p q
      rw [map_add, map_zsmul, ht, smul_add, ← mul_smul, he, one_smul, add_comm]
    · intro p q hp hq
      simp [hp, hq]
    · intro p h
      ext x
      simpa using h (x, 0) rfl

theorem part4 :
    ((let Bsym : ℤ → ℤ → ℤ := fun x y => x * y
      (∀ x y, Bsym y x = Bsym x y) ∧
      (∀ x, (∀ y, Bsym x y = 0) → x = 0) ∧
      (∀ x, Bsym x x = 0 → x = 0) ∧
      ¬ ∃ L : ℤ → Prop, (∀ x y, L x → L y → Bsym x y = 0) ∧
        (∀ x, (∀ y, L y → Bsym x y = 0) → L x)) ∧
     (¬ ∃ B : ℤ →+ ℤ →+ ℤ,
        (∀ x y, B y x = -B x y) ∧ (∀ x, (∀ y, B x y = 0) → x = 0)) ∧
     (∀ B : (ℤ × ℤ) → (ℤ × ℤ) → ℤ,
        (∀ p₁ p₂ q, B (p₁.1 + p₂.1, p₁.2 + p₂.2) q = B p₁ q + B p₂ q) →
        (∀ p q₁ q₂, B p (q₁.1 + q₂.1, q₁.2 + q₂.2) = B p q₁ + B p q₂) →
        (∀ p q, B q p = -B p q) →
        (∀ p, (∀ q, B p q = 0) → p = (0, 0)) →
        let L : ℤ × ℤ → Prop := fun p => p.2 = 0
        (∀ p q, L p → L q → B p q = 0) ∧
        (∀ p, (∀ q, L q → B p q = 0) → L p))) := by
  have line (B : ℤ →+ ℤ →+ ℤ) (s : ∀ x y, B y x = -B x y) (x y : ℤ) :
      B x y = 0 := by
    have z : B 1 1 = 0 := by have := s 1 1; omega
    calc
      _ = B (x • (1 : ℤ)) (y • (1 : ℤ)) := by simp
      _ = 0 := by rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, z, smul_zero, smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    refine ⟨fun _ _ => mul_comm _ _, fun x h => by simpa using h 1,
      fun x h => mul_self_eq_zero.mp h, ?_⟩
    rintro ⟨L, i, m⟩
    have h : L 1 := m 1 fun y hy => by rw [mul_self_eq_zero.mp (i y y hy hy), mul_zero]
    exact one_ne_zero (mul_self_eq_zero.mp (i 1 1 h h))
  · rintro ⟨B, s, u⟩
    exact one_ne_zero (u 1 (line B s 1))
  · intro B a b s u
    have axis (f : ℤ →+ ℤ × ℤ) (x y : ℤ) : B (f x) (f y) = 0 := by
      let F : ℤ →+ ℤ →+ ℤ := AddMonoidHom.mk' (fun r =>
        AddMonoidHom.mk' (fun t => B (f r) (f t)) (by
          intro v w
          rw [map_add]
          exact b _ _ _)) (by
            intro v w
            apply AddMonoidHom.ext
            intro t
            change B (f (v+w)) (f t) = B (f v) (f t) + B (f w) (f t)
            rw [map_add]
            exact a _ _ _)
      exact line F (fun r t => s (f r) (f t)) x y
    have horiz (x y : ℤ) : B (x,0) (y,0) = 0 :=
      axis (AddMonoidHom.inl ℤ ℤ) x y
    dsimp only
    constructor
    · rintro ⟨x, z⟩ ⟨y, w⟩ (rfl : z = 0) (rfl : w = 0)
      exact horiz x y
    · rintro ⟨x,z⟩ h
      suffices (0,z) = ((0,0) : ℤ × ℤ) from congrArg Prod.snd this
      apply u
      rintro ⟨y,w⟩
      have t := a (x,0) (0,z) (y,0)
      have v : B (0,z) (0,w) = 0 := axis (AddMonoidHom.inr ℤ ℤ) z w
      have r := b (0,z) (y,0) (0,w)
      simp only [zero_add, add_zero, horiz, v, h (y,0) rfl] at t r
      omega

theorem part2 :
    (∀ (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
      (n ε : ℤ) (_hε : ε * ε = 1)
      (C : ℤ → Type) [∀ k, AddCommGroup (C k)]
      (d : ∀ j k, C j →+ C k)
      (B : ∀ j k, C j →+ C k →+ A)
      (L : ∀ k, C k → Prop),
      let sgn : ℤ → ℤ := fun k => if k % 2 = 0 then 1 else -1
      (∀ j k, k ≠ j - 1 → ∀ x, d j k x = 0) →
      (∀ j k l x, d k l (d j k x) = 0) →
      (∀ j k, j + k ≠ n → ∀ x y, B j k x y = 0) →
      (∀ j k x y, B k j y x = (sgn (j * k) * ε) • τ (B j k x y)) →
      (∀ j k x y, B (j - 1) k (d j (j - 1) x) y + sgn j • B j (k - 1) x (d k (k - 1) y) = 0) →
      (∀ j x, (∀ k y, B j k x y = 0) → x = 0) →
      (∀ j k x, L j x → L k (d j k x)) →
      (∀ j k x y, L j x → L k y → B j k x y = 0) →
      (∀ j x, (∀ k y, L k y → B j k x y = 0) → L j x) →
      let C' : ℤ → Type := fun k => C (k - 1)
      let d' : ∀ j k, C' j →+ C' k := fun j k => -d (j - 1) (k - 1)
      let B' : ∀ j k, C' j →+ C' k →+ A := fun j k => sgn j • B (j - 1) (k - 1)
      let L' : ∀ k, C' k → Prop := fun k => L (k - 1)
      (∀ j k, k ≠ j - 1 → ∀ x, d' j k x = 0) ∧
      (∀ j k l x, d' k l (d' j k x) = 0) ∧
      (∀ j k, j + k ≠ n + 2 → ∀ x y, B' j k x y = 0) ∧
      (∀ j k x y, B' k j y x = (sgn (j * k) * (-ε)) • τ (B' j k x y)) ∧
      (∀ j k x y, B' (j - 1) k (d' j (j - 1) x) y + sgn j • B' j (k - 1) x (d' k (k - 1) y) = 0) ∧
      (∀ j x, (∀ k y, B' j k x y = 0) → x = 0) ∧
      (∀ j k x, L' j x → L' k (d' j k x)) ∧
      (∀ j k x y, L' j x → L' k y → B' j k x y = 0) ∧
      (∀ j x, (∀ k y, L' k y → B' j k x y = 0) → L' j x)) := by
  intro A _ τ _ n e _ C _ d B L s hd dd hb sym ch nd ld iso lag
  have parity (j k : ℤ) :
      s k * (s ((j-1)*(k-1)) * e) = (s (j*k) * -e) * s j := by
    unfold s
    rw [Int.mul_emod (j-1), Int.mul_emod j]
    rcases (show j % 2 = 0 ∧ (j-1) % 2 = 1 ∨ j % 2 = 1 ∧ (j-1) % 2 = 0 by omega) with
      ⟨a,b⟩ | ⟨a,b⟩ <;>
      rcases (show k % 2 = 0 ∧ (k-1) % 2 = 1 ∨ k % 2 = 1 ∧ (k-1) % 2 = 0 by omega) with
      ⟨c,f⟩ | ⟨c,f⟩ <;> simp [a,b,c,f]
  have cancel (j : ℤ) (x : A) (h : s j • x = 0) : x = 0 := by
    unfold s at h
    split at h <;> simpa using h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k h x
    rw [AddMonoidHom.neg_apply, hd _ _ (by omega), neg_zero]
  · intro j k l x
    simp only [AddMonoidHom.neg_apply, map_neg, dd, neg_zero]
  · intro j k h x y
    rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, hb _ _ (by omega), smul_zero]
  · intro j k x y
    simp only [AddMonoidHom.smul_apply, map_zsmul]
    rw [sym (j-1), ← mul_smul, ← mul_smul, parity]
  · intro j k x y
    have h := ch (j-1) (k-1) x y
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.neg_apply, map_neg]
    rcases (show s j = 1 ∧ s (j-1) = -1 ∨ s j = -1 ∧ s (j-1) = 1 by
      unfold s
      split_ifs <;> omega) with ⟨a,b⟩ | ⟨a,b⟩
    · simpa [a,b] using h
    · simpa [a,b,add_comm] using congrArg Neg.neg h
  · intro j x h
    apply nd
    intro k
    obtain ⟨t,rfl⟩ : ∃ t : ℤ, k = t-1 := ⟨k+1, by omega⟩
    intro y
    apply cancel j
    simpa only [AddMonoidHom.smul_apply] using h t y
  · intro j k x hx
    apply lag
    intro l y hy
    rw [AddMonoidHom.neg_apply, map_neg, AddMonoidHom.neg_apply, iso _ _ _ _ (ld _ _ _ hx) hy, neg_zero]
  · intro j k x y hx hy
    rw [AddMonoidHom.smul_apply, AddMonoidHom.smul_apply, iso _ _ _ _ hx hy, smul_zero]
  · intro j x h
    apply lag
    intro k
    obtain ⟨t,rfl⟩ : ∃ t : ℤ, k = t-1 := ⟨k+1, by omega⟩
    intro y hy
    apply cancel j
    simpa only [AddMonoidHom.smul_apply] using h t y hy

theorem part3 :
    (∀ (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
      (n ε : ℤ) (_hε : ε * ε = 1)
      (C : ℤ → Type) [∀ k, AddCommGroup (C k)]
      (d : ∀ j k, C j →+ C k)
      (B : ∀ j k, C j →+ C k →+ A)
      (q : ∀ k, C k → A)
      (L : ∀ k, C k → Prop),
      let sgn : ℤ → ℤ := fun k => if k % 2 = 0 then 1 else -1
      (∀ j k, k ≠ j - 1 → ∀ x, d j k x = 0) →
      (∀ j k l x, d k l (d j k x) = 0) →
      (∀ j k, j + k ≠ n → ∀ x y, B j k x y = 0) →
      (∀ j k x y, B k j y x = (sgn (j * k) * ε) • τ (B j k x y)) →
      (∀ j k x y, B (j - 1) k (d j (j - 1) x) y + sgn j • B j (k - 1) x (d k (k - 1) y) = 0) →
      (∀ j x, (∀ k y, B j k x y = 0) → x = 0) →
      (∀ k x y, q k (x + y) - q k x - q k y = B k k x y) →
      (∀ j k x, L j x → L k (d j k x)) →
      (∀ j k x y, L j x → L k y → B j k x y = 0) →
      (∀ j x, (∀ k y, L k y → B j k x y = 0) → L j x) →
      (let C2 : ℤ → Type := fun k => C (k - 2)
       let d2 : ∀ j k, C2 j →+ C2 k := fun j k => d (j - 2) (k - 2)
       let B2 : ∀ j k, C2 j →+ C2 k →+ A := fun j k => -B (j - 2) (k - 2)
       let q2 : ∀ k, C2 k → A := fun k x => -q (k - 2) x
       let L2 : ∀ k, C2 k → Prop := fun k => L (k - 2)
       (∀ j k, k ≠ j - 1 → ∀ x, d2 j k x = 0) ∧
       (∀ j k l x, d2 k l (d2 j k x) = 0) ∧
       (∀ j k, j + k ≠ n + 4 → ∀ x y, B2 j k x y = 0) ∧
       (∀ j k x y, B2 k j y x = (sgn (j * k) * ε) • τ (B2 j k x y)) ∧
       (∀ j k x y, B2 (j - 1) k (d2 j (j - 1) x) y + sgn j • B2 j (k - 1) x (d2 k (k - 1) y) = 0) ∧
       (∀ j x, (∀ k y, B2 j k x y = 0) → x = 0) ∧
       (∀ k x y, q2 k (x + y) - q2 k x - q2 k y = B2 k k x y) ∧
       (∀ j k x, L2 j x → L2 k (d2 j k x)) ∧
       (∀ j k x y, L2 j x → L2 k y → B2 j k x y = 0) ∧
       (∀ j x, (∀ k y, L2 k y → B2 j k x y = 0) → L2 j x)) ∧
      (let C0 : ℤ → Type := fun k => C (k + 2)
       let d0 : ∀ j k, C0 j →+ C0 k := fun j k => d (j + 2) (k + 2)
       let B0 : ∀ j k, C0 j →+ C0 k →+ A := fun j k => -B (j + 2) (k + 2)
       let q0 : ∀ k, C0 k → A := fun k x => -q (k + 2) x
       let L0 : ∀ k, C0 k → Prop := fun k => L (k + 2)
       (∀ j k, k ≠ j - 1 → ∀ x, d0 j k x = 0) ∧
       (∀ j k l x, d0 k l (d0 j k x) = 0) ∧
       (∀ j k, j + k ≠ n - 4 → ∀ x y, B0 j k x y = 0) ∧
       (∀ j k x y, B0 k j y x = (sgn (j * k) * ε) • τ (B0 j k x y)) ∧
       (∀ j k x y, B0 (j - 1) k (d0 j (j - 1) x) y + sgn j • B0 j (k - 1) x (d0 k (k - 1) y) = 0) ∧
       (∀ j x, (∀ k y, B0 j k x y = 0) → x = 0) ∧
       (∀ k x y, q0 k (x + y) - q0 k x - q0 k y = B0 k k x y) ∧
       (∀ j k x, L0 j x → L0 k (d0 j k x)) ∧
       (∀ j k x y, L0 j x → L0 k y → B0 j k x y = 0) ∧
       (∀ j x, (∀ k y, L0 k y → B0 j k x y = 0) → L0 j x))) := by
  intro A _ τ _ n e _ C _ d B q L s hd dd hb sym ch nd quad ld iso lag
  have shift (f : ℤ → ℤ) (m : ℤ) (sur : Function.Surjective f)
      (step : ∀ j, f (j-1) = f j - 1)
      (deg : ∀ j k, k ≠ j-1 → f k ≠ f j - 1)
      (wt : ∀ j k, j+k ≠ m → f j + f k ≠ n)
      (even : ∀ j, f j % 2 = j % 2) :
      (let C2 : ℤ → Type := fun k => C (f k)
       let d2 : ∀ j k, C2 j →+ C2 k := fun j k => d (f j) (f k)
       let B2 : ∀ j k, C2 j →+ C2 k →+ A := fun j k => -B (f j) (f k)
       let q2 : ∀ k, C2 k → A := fun k x => -q (f k) x
       let L2 : ∀ k, C2 k → Prop := fun k => L (f k)
       (∀ j k, k ≠ j - 1 → ∀ x, d2 j k x = 0) ∧
       (∀ j k l x, d2 k l (d2 j k x) = 0) ∧
       (∀ j k, j + k ≠ m → ∀ x y, B2 j k x y = 0) ∧
       (∀ j k x y, B2 k j y x = (s (j * k) * e) • τ (B2 j k x y)) ∧
       (∀ j k x y, B2 (j - 1) k (d2 j (j - 1) x) y + s j • B2 j (k - 1) x (d2 k (k - 1) y) = 0) ∧
       (∀ j x, (∀ k y, B2 j k x y = 0) → x = 0) ∧
       (∀ k x y, q2 k (x + y) - q2 k x - q2 k y = B2 k k x y) ∧
       (∀ j k x, L2 j x → L2 k (d2 j k x)) ∧
       (∀ j k x y, L2 j x → L2 k y → B2 j k x y = 0) ∧
       (∀ j x, (∀ k y, L2 k y → B2 j k x y = 0) → L2 j x)) := by
    have sign (j : ℤ) : s (f j) = s j := by unfold s; rw [even]
    have prod (j k : ℤ) : s (f j * f k) = s (j*k) := by
      unfold s
      rw [Int.mul_emod, even, even, ← Int.mul_emod]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun j k h => hd _ _ (deg j k h)
    · exact fun j k l => dd _ _ _
    · intro j k h x y
      rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hb _ _ (wt j k h), neg_zero]
    · intro j k x y
      simp only [AddMonoidHom.neg_apply, map_neg, smul_neg]
      rw [sym (f j), prod]
    · intro j k x y
      simp only [AddMonoidHom.neg_apply, smul_neg]
      have h := ch (f j) (f k) x y
      rw [← step j, ← step k, sign] at h
      simpa [add_comm]
        using congrArg Neg.neg h
    · intro j x h
      apply nd
      intro k
      obtain ⟨t,rfl⟩ := sur k
      intro y
      simpa using h t y
    · intro k x y
      rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, ← quad]
      abel
    · exact fun j k x => ld _ _ x
    · intro j k x y hx hy
      rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, iso _ _ _ _ hx hy, neg_zero]
    · intro j x h
      apply lag
      intro k
      obtain ⟨t,rfl⟩ := sur k
      intro y hy
      simpa using h t y hy
  constructor
  · refine shift (fun k => k - 2) (n + 4) ?_ ?_ ?_ ?_ ?_
    · exact fun k => ⟨k+2, by dsimp; omega⟩
    all_goals intros; omega
  · refine shift (fun k => k + 2) (n - 4) ?_ ?_ ?_ ?_ ?_
    · exact fun k => ⟨k-2, by dsimp; omega⟩
    all_goals intros; omega

end OMA.Aux_mo_402371

theorem OMA.solution : type_of% @OMA.S_mo_402371.main := by
  exact ⟨OMA.Aux_mo_402371.part1, OMA.Aux_mo_402371.part2, OMA.Aux_mo_402371.part3, OMA.Aux_mo_402371.part4⟩
