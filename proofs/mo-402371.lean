import OMAStatements.S_mo_402371

namespace OMA.P_mo_402371

private lemma zsmul_eq_zero_of_unit {A : Type} [AddCommGroup A] {s : ℤ} (hs : s * s = 1)
    {a : A} (h : s • a = 0) : a = 0 := by
  have h1 : (1 : ℤ) • a = a := one_zsmul a
  rw [← h1, ← hs, mul_zsmul, h, zsmul_zero]

private lemma neg_sub_sub {A : Type} [AddCommGroup A] (a b c : A) :
    -a - -b - -c = -(a - b - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
    neg_add, neg_add, neg_neg, neg_neg]

private lemma sgn_sub_one (k : ℤ) :
    (if (k - 1) % 2 = 0 then (1 : ℤ) else -1) = -(if k % 2 = 0 then (1 : ℤ) else -1) := by
  split <;> split <;> omega

private lemma sgn_sub_two (k : ℤ) :
    (if (k - 2) % 2 = 0 then (1 : ℤ) else -1) = (if k % 2 = 0 then (1 : ℤ) else -1) := by
  split <;> split <;> omega

private lemma sgn_add_two (k : ℤ) :
    (if (k + 2) % 2 = 0 then (1 : ℤ) else -1) = (if k % 2 = 0 then (1 : ℤ) else -1) := by
  split <;> split <;> omega

private lemma sgn_mul_self (k : ℤ) :
    (if k % 2 = 0 then (1 : ℤ) else -1) * (if k % 2 = 0 then (1 : ℤ) else -1) = 1 := by
  split <;> decide

private lemma sgn_skew (j k : ℤ) :
    (if k % 2 = 0 then (1 : ℤ) else -1) * (if ((j - 1) * (k - 1)) % 2 = 0 then (1 : ℤ) else -1) =
      (if (j * k) % 2 = 0 then (1 : ℤ) else -1) * (-1) * (if j % 2 = 0 then (1 : ℤ) else -1) := by
  have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hj with hj0 | hj1 <;> rcases hk with hk0 | hk1
  · have h1 : (j - 1) % 2 = 1 := by omega
    have h2 : (k - 1) % 2 = 1 := by omega
    rw [Int.mul_emod (j - 1) (k - 1), Int.mul_emod j k, hj0, hk0, h1, h2]
    decide
  · have h1 : (j - 1) % 2 = 1 := by omega
    have h2 : (k - 1) % 2 = 0 := by omega
    rw [Int.mul_emod (j - 1) (k - 1), Int.mul_emod j k, hj0, hk1, h1, h2]
    decide
  · have h1 : (j - 1) % 2 = 0 := by omega
    have h2 : (k - 1) % 2 = 1 := by omega
    rw [Int.mul_emod (j - 1) (k - 1), Int.mul_emod j k, hj1, hk0, h1, h2]
    decide
  · have h1 : (j - 1) % 2 = 0 := by omega
    have h2 : (k - 1) % 2 = 0 := by omega
    rw [Int.mul_emod (j - 1) (k - 1), Int.mul_emod j k, hj1, hk1, h1, h2]
    decide

private lemma sgn_mul_sub_two (j k : ℤ) :
    (if ((j - 2) * (k - 2)) % 2 = 0 then (1 : ℤ) else -1) =
      (if (j * k) % 2 = 0 then (1 : ℤ) else -1) := by
  have h1 : (j - 2) % 2 = j % 2 := by omega
  have h2 : (k - 2) % 2 = k % 2 := by omega
  rw [Int.mul_emod (j - 2) (k - 2), Int.mul_emod j k, h1, h2]

private lemma sgn_mul_add_two (j k : ℤ) :
    (if ((j + 2) * (k + 2)) % 2 = 0 then (1 : ℤ) else -1) =
      (if (j * k) % 2 = 0 then (1 : ℤ) else -1) := by
  have h1 : (j + 2) % 2 = j % 2 := by omega
  have h2 : (k + 2) % 2 = k % 2 := by omega
  rw [Int.mul_emod (j + 2) (k + 2), Int.mul_emod j k, h1, h2]

private lemma part1
    (A : Type) [AddCommGroup A] (τ : A →+ A) (hτ : ∀ a, τ (τ a) = a)
    (ε : ℤ) (hε : ε * ε = 1) :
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
      (∀ p, (∀ q, L q → H p q = 0) → L p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M₁ M₂ _ _ B₁ B₂ hsym₁ hsym₂ hnd₁ hnd₂
    constructor
    · intro p q
      dsimp only
      rw [map_add, zsmul_add, hsym₁, hsym₂]
    · intro p hp
      have hp1 : p.1 = 0 := hnd₁ p.1 (fun y => by
        have h := hp (y, 0)
        dsimp only at h
        rw [map_zero, add_zero] at h
        exact h)
      have hp2 : p.2 = 0 := hnd₂ p.2 (fun y => by
        have h := hp (0, y)
        dsimp only at h
        rw [map_zero, zero_add] at h
        exact h)
      exact Prod.ext hp1 hp2
  · intro M _ B hnd
    constructor
    · intro p q hp hq
      dsimp only at hp hq ⊢
      rw [hp, hq, sub_self]
    · intro p hp
      have hsub : p.1 - p.2 = 0 := hnd (p.1 - p.2) (fun y => by
        have h := hp (y, y) rfl
        dsimp only at h
        rw [map_sub, AddMonoidHom.sub_apply]
        exact h)
      exact sub_eq_zero.mp hsub
  · intro M _
    refine ⟨?_, ?_, ?_⟩
    · intro p q
      dsimp only
      rw [map_add, map_zsmul, hτ, zsmul_add, ← mul_zsmul, hε, one_zsmul, add_comm]
    · intro p q hp hq
      dsimp only at hp hq ⊢
      rw [hp, hq, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, map_zero, zsmul_zero, add_zero]
    · intro p hp
      ext x
      have h := hp (x, 0) rfl
      dsimp only at h
      rw [AddMonoidHom.zero_apply, map_zero, zsmul_zero, add_zero] at h
      exact h

private lemma part2
    (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
    (n ε : ℤ) (_hε : ε * ε = 1)
    (C : ℤ → Type) [∀ k, AddCommGroup (C k)]
    (d : ∀ j k, C j →+ C k)
    (B : ∀ j k, C j →+ C k →+ A)
    (L : ∀ k, C k → Prop) :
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
    (∀ j x, (∀ k y, L' k y → B' j k x y = 0) → L' j x) := by
  intro sgn hdsupp hd2 hBsupp hBsym hBchain hBnd hLd hLiso hLself C' d' B' L'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k hjk x
    change -(d (j - 1) (k - 1) x) = 0
    rw [hdsupp (j - 1) (k - 1) (by omega) x, neg_zero]
  · intro j k l x
    change -(d (k - 1) (l - 1) (-(d (j - 1) (k - 1) x))) = 0
    rw [map_neg, neg_neg, hd2]
  · intro j k hjk x y
    change sgn j • B (j - 1) (k - 1) x y = 0
    rw [hBsupp (j - 1) (k - 1) (by omega) x y, zsmul_zero]
  · intro j k x y
    change sgn k • B (k - 1) (j - 1) y x =
      (sgn (j * k) * (-ε)) • τ (sgn j • B (j - 1) (k - 1) x y)
    rw [hBsym (j - 1) (k - 1) x y, map_zsmul, ← mul_zsmul, ← mul_zsmul]
    congr 1
    have hsk : sgn k * sgn ((j - 1) * (k - 1)) = sgn (j * k) * (-1) * sgn j := sgn_skew j k
    calc
      sgn k * (sgn ((j - 1) * (k - 1)) * ε)
          = (sgn k * sgn ((j - 1) * (k - 1))) * ε := (Int.mul_assoc _ _ _).symm
      _ = (sgn (j * k) * (-1) * sgn j) * ε := by rw [hsk]
      _ = sgn (j * k) * (-ε) * sgn j := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm (sgn j) ε, ← Int.mul_assoc (-1) ε (sgn j)]
        simp [Int.mul_assoc]
  · intro j k x y
    change sgn (j - 1) • B (j - 1 - 1) (k - 1) (-(d (j - 1) (j - 1 - 1) x)) y +
      sgn j • (sgn j • B (j - 1) (k - 1 - 1) x (-(d (k - 1) (k - 1 - 1) y))) = 0
    have hs1 : sgn (j - 1) = -sgn j := sgn_sub_one j
    have hsq : sgn j * sgn j = 1 := sgn_mul_self j
    rw [map_neg, AddMonoidHom.neg_apply, map_neg, zsmul_neg, zsmul_neg, zsmul_neg,
      ← mul_zsmul, hsq, one_zsmul, hs1, neg_zsmul, neg_neg]
    have hc := hBchain (j - 1) (k - 1) x y
    have hmul : sgn j • (B (j - 1 - 1) (k - 1) (d (j - 1) (j - 1 - 1) x) y +
        sgn (j - 1) • B (j - 1) (k - 1 - 1) x (d (k - 1) (k - 1 - 1) y)) = 0 := by
      rw [hc, zsmul_zero]
    rw [zsmul_add, ← mul_zsmul, hs1, Int.mul_neg, hsq, neg_zsmul, one_zsmul] at hmul
    exact hmul
  · intro j x hx
    apply hBnd (j - 1) x
    intro k' y
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, k' = k - 1 := ⟨k' + 1, (add_sub_cancel_right k' 1).symm⟩
    have h := hx k y
    change sgn j • B (j - 1) (k - 1) x y = 0 at h
    exact zsmul_eq_zero_of_unit (sgn_mul_self j) h
  · intro j k x hx
    change L (k - 1) (-(d (j - 1) (k - 1) x))
    have hdx : L (k - 1) (d (j - 1) (k - 1) x) := hLd (j - 1) (k - 1) x hx
    apply hLself (k - 1) (-(d (j - 1) (k - 1) x))
    intro l y hy
    rw [map_neg, AddMonoidHom.neg_apply, hLiso (k - 1) l _ y hdx hy, neg_zero]
  · intro j k x y hx hy
    change sgn j • B (j - 1) (k - 1) x y = 0
    rw [hLiso (j - 1) (k - 1) x y hx hy, zsmul_zero]
  · intro j x hx
    apply hLself (j - 1) x
    intro k' y hy
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, k' = k - 1 := ⟨k' + 1, (add_sub_cancel_right k' 1).symm⟩
    have h := hx k y hy
    change sgn j • B (j - 1) (k - 1) x y = 0 at h
    exact zsmul_eq_zero_of_unit (sgn_mul_self j) h

private lemma part3
    (A : Type) [AddCommGroup A] (τ : A →+ A) (_hτ : ∀ a, τ (τ a) = a)
    (n ε : ℤ) (_hε : ε * ε = 1)
    (C : ℤ → Type) [∀ k, AddCommGroup (C k)]
    (d : ∀ j k, C j →+ C k)
    (B : ∀ j k, C j →+ C k →+ A)
    (q : ∀ k, C k → A)
    (L : ∀ k, C k → Prop) :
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
     (∀ j x, (∀ k y, L0 k y → B0 j k x y = 0) → L0 j x)) := by
  intro sgn hdsupp hd2 hBsupp hBsym hBchain hBnd hq hLd hLiso hLself
  constructor
  · intro C2 d2 B2 q2 L2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k hjk x
      exact hdsupp (j - 2) (k - 2) (by omega) x
    · intro j k l x
      exact hd2 (j - 2) (k - 2) (l - 2) x
    · intro j k hjk x y
      change -(B (j - 2) (k - 2) x y) = 0
      rw [hBsupp (j - 2) (k - 2) (by omega) x y, neg_zero]
    · intro j k x y
      change -(B (k - 2) (j - 2) y x) = (sgn (j * k) * ε) • τ (-(B (j - 2) (k - 2) x y))
      have hsm : sgn ((j - 2) * (k - 2)) = sgn (j * k) := sgn_mul_sub_two j k
      rw [hBsym (j - 2) (k - 2) x y, map_neg, zsmul_neg, hsm]
    · intro j k x y
      change -(B (j - 1 - 2) (k - 2) (d (j - 2) (j - 1 - 2) x) y) +
        sgn j • (-(B (j - 2) (k - 1 - 2) x (d (k - 2) (k - 1 - 2) y))) = 0
      have hj : j - 1 - 2 = j - 2 - 1 := by omega
      have hk : k - 1 - 2 = k - 2 - 1 := by omega
      have hs2 : sgn (j - 2) = sgn j := sgn_sub_two j
      have hch := hBchain (j - 2) (k - 2) x y
      rw [← hj, ← hk, hs2] at hch
      rw [zsmul_neg, ← neg_add, hch, neg_zero]
    · intro j x hx
      apply hBnd (j - 2) x
      intro k' y
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, k' = k - 2 := ⟨k' + 2, (add_sub_cancel_right k' 2).symm⟩
      have h := hx k y
      change -(B (j - 2) (k - 2) x y) = 0 at h
      exact neg_eq_zero.mp h
    · intro k x y
      change -q (k - 2) (x + y) - -q (k - 2) x - -q (k - 2) y = -B (k - 2) (k - 2) x y
      rw [← hq (k - 2) x y]
      exact neg_sub_sub _ _ _
    · intro j k x hx
      exact hLd (j - 2) (k - 2) x hx
    · intro j k x y hx hy
      change -(B (j - 2) (k - 2) x y) = 0
      rw [hLiso (j - 2) (k - 2) x y hx hy, neg_zero]
    · intro j x hx
      apply hLself (j - 2) x
      intro k' y hy
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, k' = k - 2 := ⟨k' + 2, (add_sub_cancel_right k' 2).symm⟩
      have h := hx k y hy
      change -(B (j - 2) (k - 2) x y) = 0 at h
      exact neg_eq_zero.mp h
  · intro C0 d0 B0 q0 L0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k hjk x
      exact hdsupp (j + 2) (k + 2) (by omega) x
    · intro j k l x
      exact hd2 (j + 2) (k + 2) (l + 2) x
    · intro j k hjk x y
      change -(B (j + 2) (k + 2) x y) = 0
      rw [hBsupp (j + 2) (k + 2) (by omega) x y, neg_zero]
    · intro j k x y
      change -(B (k + 2) (j + 2) y x) = (sgn (j * k) * ε) • τ (-(B (j + 2) (k + 2) x y))
      have hsa : sgn ((j + 2) * (k + 2)) = sgn (j * k) := sgn_mul_add_two j k
      rw [hBsym (j + 2) (k + 2) x y, map_neg, zsmul_neg, hsa]
    · intro j k x y
      change -(B (j - 1 + 2) (k + 2) (d (j + 2) (j - 1 + 2) x) y) +
        sgn j • (-(B (j + 2) (k - 1 + 2) x (d (k + 2) (k - 1 + 2) y))) = 0
      have hj : j - 1 + 2 = j + 2 - 1 := by omega
      have hk : k - 1 + 2 = k + 2 - 1 := by omega
      have hs2 : sgn (j + 2) = sgn j := sgn_add_two j
      have hch := hBchain (j + 2) (k + 2) x y
      rw [← hj, ← hk, hs2] at hch
      rw [zsmul_neg, ← neg_add, hch, neg_zero]
    · intro j x hx
      apply hBnd (j + 2) x
      intro k' y
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, k' = k + 2 := ⟨k' - 2, (sub_add_cancel k' 2).symm⟩
      have h := hx k y
      change -(B (j + 2) (k + 2) x y) = 0 at h
      exact neg_eq_zero.mp h
    · intro k x y
      change -q (k + 2) (x + y) - -q (k + 2) x - -q (k + 2) y = -B (k + 2) (k + 2) x y
      rw [← hq (k + 2) x y]
      exact neg_sub_sub _ _ _
    · intro j k x hx
      exact hLd (j + 2) (k + 2) x hx
    · intro j k x y hx hy
      change -(B (j + 2) (k + 2) x y) = 0
      rw [hLiso (j + 2) (k + 2) x y hx hy, neg_zero]
    · intro j x hx
      apply hLself (j + 2) x
      intro k' y hy
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, k' = k + 2 := ⟨k' - 2, (sub_add_cancel k' 2).symm⟩
      have h := hx k y hy
      change -(B (j + 2) (k + 2) x y) = 0 at h
      exact neg_eq_zero.mp h

private lemma add_int_hom (f : ℤ → ℤ) (hf : ∀ a b, f (a + b) = f a + f b) (x : ℤ) :
    f x = x * f 1 := by
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [Int.add_zero] at h
    omega
  have hneg : ∀ a, f (-a) = -f a := by
    intro a
    have h := hf a (-a)
    rw [Int.add_right_neg, h0] at h
    omega
  have hnat : ∀ n : ℕ, f n = (n : ℤ) * f 1 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hk, hf, ih, Int.add_mul, Int.one_mul]
  cases x with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hns, hneg, hnat (n + 1), Int.neg_mul]

private lemma part4 :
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
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x y => Int.mul_comm y x, ?_, ?_, ?_⟩
    · intro x hx
      have h := hx 1
      dsimp only at h
      omega
    · intro x hx
      dsimp only at hx
      rcases Int.mul_eq_zero.mp hx with h | h <;> exact h
    · rintro ⟨L, hiso, hself⟩
      have hL0 : ∀ y, L y → y = 0 := by
        intro y hy
        have h := hiso y y hy hy
        dsimp only at h
        rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0
      have hL1 : L 1 := hself 1 (fun y hy => by
        dsimp only
        rw [hL0 y hy, Int.mul_zero])
      have h10 := hL0 1 hL1
      omega
  · rintro ⟨B, hskew, hnd⟩
    have h11 : B 1 1 = 0 := by
      have h := hskew 1 1
      omega
    have h1y : ∀ y : ℤ, B 1 y = 0 := by
      intro y
      have h := add_int_hom (fun z => B 1 z) (fun a b => map_add (B 1) a b) y
      rw [h, h11, Int.mul_zero]
    have h10 : (1 : ℤ) = 0 := hnd 1 h1y
    omega
  · intro B haddL haddR hskew hnd
    have hdiag : ∀ p, B p p = 0 := by
      intro p
      have h := hskew p p
      omega
    have hlinL1 : ∀ x q, B (x, 0) q = x * B (1, 0) q := fun x q =>
      add_int_hom (fun t => B (t, 0) q) (fun a b => by
        have h := haddL (a, 0) (b, 0) q
        simpa using h) x
    have hlinL2 : ∀ x q, B (0, x) q = x * B (0, 1) q := fun x q =>
      add_int_hom (fun t => B (0, t) q) (fun a b => by
        have h := haddL (0, a) (0, b) q
        simpa using h) x
    have hlinR1 : ∀ p y, B p (y, 0) = y * B p (1, 0) := fun p y =>
      add_int_hom (fun t => B p (t, 0)) (fun a b => by
        have h := haddR p (a, 0) (b, 0)
        simpa using h) y
    have hlinR2 : ∀ p y, B p (0, y) = y * B p (0, 1) := fun p y =>
      add_int_hom (fun t => B p (0, t)) (fun a b => by
        have h := haddR p (0, a) (0, b)
        simpa using h) y
    have hform : ∀ p q, B p q = (p.1 * q.2 - p.2 * q.1) * B (1, 0) (0, 1) := by
      intro p q
      have hp : (p.1 + 0, 0 + p.2) = p := by
        cases p; simp
      have hq : (q.1 + 0, 0 + q.2) = q := by
        cases q; simp
      have h1 : B p q = B (p.1, 0) q + B (0, p.2) q := by
        have h := haddL (p.1, 0) (0, p.2) q
        rwa [hp] at h
      have h2 : B (1, 0) q = q.2 * B (1, 0) (0, 1) := by
        have ha : B (1, 0) q = B (1, 0) (q.1, 0) + B (1, 0) (0, q.2) := by
          have h := haddR (1, 0) (q.1, 0) (0, q.2)
          rwa [hq] at h
        rw [ha, hlinR1, hlinR2, hdiag (1, 0), Int.mul_zero, Int.zero_add]
      have h3 : B (0, 1) q = -(q.1 * B (1, 0) (0, 1)) := by
        have ha : B (0, 1) q = B (0, 1) (q.1, 0) + B (0, 1) (0, q.2) := by
          have h := haddR (0, 1) (q.1, 0) (0, q.2)
          rwa [hq] at h
        rw [ha, hlinR1, hlinR2, hdiag (0, 1), Int.mul_zero, Int.add_zero, hskew (1, 0) (0, 1),
          Int.mul_neg]
      rw [h1, hlinL1, hlinL2, h2, h3, Int.mul_neg, Int.sub_mul,
        Int.mul_assoc, Int.mul_assoc, Int.sub_eq_add_neg]
    have hc : B (1, 0) (0, 1) ≠ 0 := by
      intro hc0
      have h10 : ((1 : ℤ), (0 : ℤ)) = (0, 0) := hnd (1, 0) (fun q => by
        rw [hform, hc0, Int.mul_zero])
      have h1 : (1 : ℤ) = 0 := congrArg Prod.fst h10
      omega
    constructor
    · intro p q hp hq
      rw [hform, hp, hq, Int.mul_zero, Int.zero_mul, Int.sub_self, Int.zero_mul]
    · intro p hp
      have h := hp (1, 0) rfl
      rw [hform, Int.mul_zero, Int.mul_one, Int.zero_sub, Int.neg_mul, Int.neg_eq_zero] at h
      rcases Int.mul_eq_zero.mp h with hp2 | hc0
      · exact hp2
      · exact absurd hc0 hc

end OMA.P_mo_402371

theorem OMA.solution : type_of% @OMA.S_mo_402371.main :=
  ⟨OMA.P_mo_402371.part1, OMA.P_mo_402371.part2, OMA.P_mo_402371.part3, OMA.P_mo_402371.part4⟩
