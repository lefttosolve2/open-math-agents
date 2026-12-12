import OMAStatements.S_mo_402371
import Mathlib

/-!
All parts are direct verifications. Sums, differences and hyperbolic forms are checked by
expanding the definitions and using `τ ∘ τ = id`, `ε * ε = 1`. The shifted complexes are checked
index by index; the sign bookkeeping uses the parity of the indices, and nondegeneracy and the
Lagrangian condition are transported along the reindexing (which is a substitution of the index
variable). For the last part: the form `x * y` on `ℤ` has no Lagrangian (it would contain `0`,
hence only `0`, hence `1`), an antisymmetric form on `ℤ` vanishes, and on `ℤ²` the first axis is
Lagrangian because a nondegenerate antisymmetric form has `B (e₂, e₁) ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402371.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ τ hτ ε hε
    refine ⟨?_, ?_, ?_⟩
    · intro M₁ M₂ _ _ B₁ B₂ h1 h2 n1 n2 Bsum
      refine ⟨fun p q => ?_, fun p hp => ?_⟩
      · show B₁ q.1 p.1 + B₂ q.2 p.2 = ε • τ (B₁ p.1 q.1 + B₂ p.2 q.2)
        rw [h1 p.1 q.1, h2 p.2 q.2, map_add, smul_add]
      · exact Prod.ext (n1 _ fun y => by simpa [Bsum] using hp (y, 0))
          (n2 _ fun y => by simpa [Bsum] using hp (0, y))
    · intro M _ B hB Bdiff Δ
      refine ⟨fun p q hp hq => ?_, fun p hp => ?_⟩
      · have hp' : p.1 = p.2 := hp
        have hq' : q.1 = q.2 := hq
        show B p.1 q.1 - B p.2 q.2 = 0
        rw [hp', hq', sub_self]
      · show p.1 = p.2
        rw [← sub_eq_zero]
        apply hB
        intro y
        simpa [Bdiff] using hp (y, y) rfl
    · intro M _ H L
      refine ⟨fun p q => ?_, fun p q hp hq => ?_, fun p hp => ?_⟩
      · show q.2 p.1 + ε • τ (p.2 q.1) = ε • τ (p.2 q.1 + ε • τ (q.2 p.1))
        rw [map_add, map_zsmul, hτ, smul_add, smul_smul, hε, one_smul]
        abel
      · have hp' : p.2 = 0 := hp
        have hq' : q.2 = 0 := hq
        show p.2 q.1 + ε • τ (q.2 p.1) = 0
        rw [hp', hq']
        simp
      · show p.2 = 0
        ext y
        simpa [H] using hp (y, 0) rfl
  · intro A _ τ _ n ε _ C _ d B L sgn hd1 hdd hBn hBsym hLeib hnd hL1 hL2 hL3 _ _ _ _
    have hss : ∀ m, sgn m * sgn m = 1 := by
      intro m
      show (if m % 2 = 0 then (1 : ℤ) else -1) * (if m % 2 = 0 then 1 else -1) = 1
      split_ifs <;> norm_num
    have hcancel : ∀ (j : ℤ) (z : A), sgn j • z = 0 → z = 0 := by
      intro j z h
      calc z = (sgn j * sgn j) • z := by rw [hss, one_smul]
        _ = 0 := by rw [mul_smul, h, smul_zero]
    have hs : ∀ m, sgn m = 1 - 2 * (m % 2) := by
      intro m
      show (if m % 2 = 0 then (1 : ℤ) else -1) = 1 - 2 * (m % 2)
      split_ifs <;> omega
    have hsc : ∀ j k : ℤ, sgn k * (sgn ((j - 1) * (k - 1)) * ε) = sgn (j * k) * -ε * sgn j := by
      intro j k
      rw [hs, hs, hs, hs, Int.mul_emod j k, Int.mul_emod (j - 1) (k - 1),
        show (j - 1) % 2 = 1 - j % 2 by omega, show (k - 1) % 2 = 1 - k % 2 by omega]
      rcases Int.emod_two_eq_zero_or_one j with hj | hj <;>
        rcases Int.emod_two_eq_zero_or_one k with hk | hk <;> rw [hj, hk] <;> norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j k hk x
      show -(d (j - 1) (k - 1) x) = 0
      rw [hd1 (j - 1) (k - 1) (by omega) x, neg_zero]
    · intro j k l x
      show -(d (k - 1) (l - 1) (-(d (j - 1) (k - 1) x))) = 0
      rw [map_neg, neg_neg, hdd]
    · intro j k hjk x y
      show sgn j • B (j - 1) (k - 1) x y = 0
      rw [hBn (j - 1) (k - 1) (by omega), smul_zero]
    · intro j k x y
      show sgn k • B (k - 1) (j - 1) y x = (sgn (j * k) * -ε) • τ (sgn j • B (j - 1) (k - 1) x y)
      rw [hBsym (j - 1) (k - 1) x y, map_zsmul, smul_smul, smul_smul, hsc]
    · intro j k x y
      have h := hLeib (j - 1) (k - 1) x y
      have hs1 := hss (j - 1)
      have hs2 := hss j
      show sgn (j - 1) • B (j - 1 - 1) (k - 1) (-(d (j - 1) (j - 1 - 1) x)) y +
        sgn j • (sgn j • B (j - 1) (k - 1 - 1) x (-(d (k - 1) (k - 1 - 1) y))) = 0
      simp only [map_neg, AddMonoidHom.neg_apply, smul_neg, smul_smul, hs2, one_smul]
      rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, hs1, one_smul, neg_neg,
        add_neg_cancel]
    · intro j x hx
      apply hnd (j - 1) x
      intro m y
      obtain ⟨k', rfl⟩ : ∃ k', k' - 1 = m := ⟨m + 1, by ring⟩
      exact hcancel j (B (j - 1) (k' - 1) x y) (hx k' y)
    · intro j k x hx
      show L (k - 1) (-(d (j - 1) (k - 1) x))
      apply hL3
      intro m y hy
      rw [map_neg, AddMonoidHom.neg_apply, hL2 _ _ _ _ (hL1 _ _ _ hx) hy, neg_zero]
    · intro j k x y hx hy
      show sgn j • B (j - 1) (k - 1) x y = 0
      rw [hL2 _ _ _ _ hx hy, smul_zero]
    · intro j x hx
      show L (j - 1) x
      apply hL3
      intro m y hy
      obtain ⟨k', rfl⟩ : ∃ k', k' - 1 = m := ⟨m + 1, by ring⟩
      exact hcancel j (B (j - 1) (k' - 1) x y) (hx k' y hy)
  · intro A _ τ _ n ε _ C _ d B q L sgn hd1 hdd hBn hBsym hLeib hnd hq hL1 hL2 hL3
    have hshift : ∀ m t : ℤ, sgn (m + 2 * t) = sgn m := by
      intro m t
      show (if (m + 2 * t) % 2 = 0 then (1 : ℤ) else -1) = if m % 2 = 0 then 1 else -1
      rw [Int.add_mul_emod_self_left]
    have hL' : ∀ (J K a b : ℤ), a = J - 1 → b = K - 1 → ∀ (x : C J) (y : C K),
        B a K (d J a x) y + sgn J • B J b x (d K b y) = 0 := by
      intro J K a b ha hb x y
      subst ha hb
      exact hLeib J K x y
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j k hk x
        exact hd1 (j - 2) (k - 2) (by omega) x
      · intro j k l x
        exact hdd (j - 2) (k - 2) (l - 2) x
      · intro j k hjk x y
        show -(B (j - 2) (k - 2) x y) = 0
        rw [hBn _ _ (by omega), neg_zero]
      · intro j k x y
        show -(B (k - 2) (j - 2) y x) = (sgn (j * k) * ε) • τ (-(B (j - 2) (k - 2) x y))
        rw [hBsym (j - 2) (k - 2) x y, map_neg, smul_neg,
          show (j - 2) * (k - 2) = j * k + 2 * (2 - j - k) by ring, hshift]
      · intro j k x y
        have h := hL' (j - 2) (k - 2) (j - 1 - 2) (k - 1 - 2) (by ring) (by ring) x y
        have hsg : sgn (j - 2) = sgn j := by rw [show j - 2 = j + 2 * (-1) by ring, hshift]
        rw [hsg] at h
        show -(B (j - 1 - 2) (k - 2) (d (j - 2) (j - 1 - 2) x) y) +
          sgn j • -(B (j - 2) (k - 1 - 2) x (d (k - 2) (k - 1 - 2) y)) = 0
        rw [smul_neg, ← neg_add, h, neg_zero]
      · intro j x hx
        apply hnd (j - 2) x
        intro m y
        obtain ⟨k', rfl⟩ : ∃ k', k' - 2 = m := ⟨m + 2, by ring⟩
        have h3 : -(B (j - 2) (k' - 2) x y) = 0 := hx k' y
        exact neg_eq_zero.mp h3
      · rintro k (x : C (k - 2)) (y : C (k - 2))
        have h := hq (k - 2) x y
        exact (show -(q (k - 2) (x + y)) - -(q (k - 2) x) - -(q (k - 2) y) =
          -(B (k - 2) (k - 2) x y) by rw [← h]; abel)
      · intro j k x hx
        exact hL1 (j - 2) (k - 2) x hx
      · intro j k x y hx hy
        show -(B (j - 2) (k - 2) x y) = 0
        rw [hL2 _ _ _ _ hx hy, neg_zero]
      · intro j x hx
        apply hL3 (j - 2) x
        intro m y hy
        obtain ⟨k', rfl⟩ : ∃ k', k' - 2 = m := ⟨m + 2, by ring⟩
        have h3 : -(B (j - 2) (k' - 2) x y) = 0 := hx k' y hy
        exact neg_eq_zero.mp h3
    · intro _ _ _ _ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j k hk x
        exact hd1 (j + 2) (k + 2) (by omega) x
      · intro j k l x
        exact hdd (j + 2) (k + 2) (l + 2) x
      · intro j k hjk x y
        show -(B (j + 2) (k + 2) x y) = 0
        rw [hBn _ _ (by omega), neg_zero]
      · intro j k x y
        show -(B (k + 2) (j + 2) y x) = (sgn (j * k) * ε) • τ (-(B (j + 2) (k + 2) x y))
        rw [hBsym (j + 2) (k + 2) x y, map_neg, smul_neg,
          show (j + 2) * (k + 2) = j * k + 2 * (j + k + 2) by ring, hshift]
      · intro j k x y
        have h := hL' (j + 2) (k + 2) (j - 1 + 2) (k - 1 + 2) (by ring) (by ring) x y
        have hsg : sgn (j + 2) = sgn j := by rw [show j + 2 = j + 2 * 1 by ring, hshift]
        rw [hsg] at h
        show -(B (j - 1 + 2) (k + 2) (d (j + 2) (j - 1 + 2) x) y) +
          sgn j • -(B (j + 2) (k - 1 + 2) x (d (k + 2) (k - 1 + 2) y)) = 0
        rw [smul_neg, ← neg_add, h, neg_zero]
      · intro j x hx
        apply hnd (j + 2) x
        intro m y
        obtain ⟨k', rfl⟩ : ∃ k', k' + 2 = m := ⟨m - 2, by ring⟩
        have h3 : -(B (j + 2) (k' + 2) x y) = 0 := hx k' y
        exact neg_eq_zero.mp h3
      · rintro k (x : C (k + 2)) (y : C (k + 2))
        have h := hq (k + 2) x y
        exact (show -(q (k + 2) (x + y)) - -(q (k + 2) x) - -(q (k + 2) y) =
          -(B (k + 2) (k + 2) x y) by rw [← h]; abel)
      · intro j k x hx
        exact hL1 (j + 2) (k + 2) x hx
      · intro j k x y hx hy
        show -(B (j + 2) (k + 2) x y) = 0
        rw [hL2 _ _ _ _ hx hy, neg_zero]
      · intro j x hx
        apply hL3 (j + 2) x
        intro m y hy
        obtain ⟨k', rfl⟩ : ∃ k', k' + 2 = m := ⟨m - 2, by ring⟩
        have h3 : -(B (j + 2) (k' + 2) x y) = 0 := hx k' y hy
        exact neg_eq_zero.mp h3
  · refine ⟨?_, ?_, ?_⟩
    · intro Bsym
      refine ⟨fun x y => mul_comm y x, fun x hx => ?_, fun x hx => mul_self_eq_zero.mp hx, ?_⟩
      · have h : x * 1 = 0 := hx 1
        rwa [mul_one] at h
      · rintro ⟨L, h1, h2⟩
        have L1 : L 1 := h2 1 fun y hy => by
          have h : y * y = 0 := h1 y y hy hy
          have hy0 : y = 0 := mul_self_eq_zero.mp h
          show 1 * y = 0
          rw [hy0, mul_zero]
        have h := h1 1 1 L1 L1
        change (1 : ℤ) * 1 = 0 at h
        norm_num at h
    · rintro ⟨B, hanti, hnd⟩
      have h11 : B 1 1 = 0 := by
        have := hanti 1 1
        omega
      have hB1 : ∀ y : ℤ, B 1 y = 0 := fun y => by
        have h := map_zsmul (B 1) y 1
        rw [smul_eq_mul, mul_one, h11, smul_zero] at h
        exact h
      exact one_ne_zero (hnd 1 hB1)
    · intro B hl hr hanti hnd L
      have addlin : ∀ g : ℤ → ℤ, (∀ a b, g (a + b) = g a + g b) → ∀ a, g a = a * g 1 := by
        intro g hg a
        have := map_zsmul (AddMonoidHom.mk' g hg) a 1
        simpa using this
      have lin1 : ∀ (a : ℤ) (q : ℤ × ℤ), B (a, 0) q = a * B (1, 0) q := fun a q =>
        addlin (fun a => B (a, 0) q) (fun a b => by simpa using hl (a, 0) (b, 0) q) a
      have lin2 : ∀ (a : ℤ) (q : ℤ × ℤ), B (0, a) q = a * B (0, 1) q := fun a q =>
        addlin (fun a => B (0, a) q) (fun a b => by simpa using hl (0, a) (0, b) q) a
      have rlin1 : ∀ (a : ℤ) (p : ℤ × ℤ), B p (a, 0) = a * B p (1, 0) := fun a p =>
        addlin (fun a => B p (a, 0)) (fun a b => by simpa using hr p (a, 0) (b, 0)) a
      have rlin2 : ∀ (a : ℤ) (p : ℤ × ℤ), B p (0, a) = a * B p (0, 1) := fun a p =>
        addlin (fun a => B p (0, a)) (fun a b => by simpa using hr p (0, a) (0, b)) a
      have hdec : ∀ (p1 p2 : ℤ) (q : ℤ × ℤ), B (p1, p2) q = p1 * B (1, 0) q + p2 * B (0, 1) q := by
        intro p1 p2 q
        have h := hl (p1, 0) (0, p2) q
        simp only [add_zero, zero_add] at h
        rw [h, lin1, lin2]
      have hdecR : ∀ (p : ℤ × ℤ) (q1 q2 : ℤ),
          B p (q1, q2) = q1 * B p (1, 0) + q2 * B p (0, 1) := by
        intro p q1 q2
        have h := hr p (q1, 0) (0, q2)
        simp only [add_zero, zero_add] at h
        rw [h, rlin1, rlin2]
      have e11 : B (1, 0) (1, 0) = 0 := by
        have := hanti (1, 0) (1, 0)
        omega
      refine ⟨?_, ?_⟩
      · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hp hq
        have hp' : p2 = 0 := hp
        have hq' : q2 = 0 := hq
        subst hp' hq'
        rw [lin1, rlin1, e11, mul_zero, mul_zero]
      · rintro ⟨p1, p2⟩ hp
        show p2 = 0
        have e21 : B (0, 1) (1, 0) ≠ 0 := by
          intro h0
          have h10 : ((1 : ℤ), (0 : ℤ)) = (0, 0) := hnd (1, 0) fun q => by
            obtain ⟨q1, q2⟩ := q
            rw [hdecR, e11, hanti (0, 1) (1, 0), h0]
            ring
          have h1 := congrArg Prod.fst h10
          simp at h1
        have h := hp (1, 0) rfl
        rw [hdec, e11, mul_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_right e21
