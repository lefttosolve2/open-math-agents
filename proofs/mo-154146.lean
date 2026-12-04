import OMAStatements.S_mo_154146

open OMA.S_mo_154146
open Matrix

private lemma mo154146_mulVec_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.det ≠ 0) {v : Vector} (h : M *ᵥ v = 0) : v = 0 := by
  have hh := congrArg (fun w : Vector => M⁻¹ *ᵥ w) h
  change M⁻¹ *ᵥ (M *ᵥ v) = M⁻¹ *ᵥ 0 at hh
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hh

private lemma mo154146_zpow {X Y : Type*} (d : Equiv.Perm X) (T : Equiv.Perm Y)
    (f : X → Y) (hf : ∀ x, f (d x) = T (f x)) :
    ∀ (k : ℤ) (x : X), f ((d ^ k) x) = (T ^ k) (f x) := by
  have hi (x : X) : f (d⁻¹ x) = T⁻¹ (f x) := by
    apply T.injective
    rw [← hf]
    simp
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      intro x
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by omega]
      simp only [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, hf, ih]
  | pred k ih =>
      intro x
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega]
      simp only [_root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply, hi, ih]

theorem OMA.solution : type_of% @OMA.S_mo_154146.main := by
  classical
  intro q A _ _ _ _ h0 hA
  have hz (u : ℝ → Vector) (hu : Solutions q A u) : u 0 = 0 := by
    have hu0 := hu 0
    rw [mul_zero] at hu0
    apply mo154146_mulVec_eq_zero h0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← hu0, sub_self]
  constructor
  · intro hq u
    constructor
    · intro hu
      have hu0 := hz u hu
      funext x
      change u x = 0
      by_cases hx : x = 0
      · simpa only [hx] using hu0
      · apply mo154146_mulVec_eq_zero (hA x hx)
        simpa only [hq, zero_mul, hu0] using (hu x).symm
    · rintro rfl x
      simp
  · intro hq
    let d := dilation q hq
    let T := step q hq A hA
    change ∃ r : NonzeroReal → NonzeroReal,
        (∀ x, ∃ k : ℤ, (d ^ k) (r x) = x) ∧
        (∀ x, r (d x) = r x) ∧
        ∀ u, Solutions q A u ↔
          u 0 = 0 ∧ ∃ b : NonzeroReal → Vector,
            ∀ (x : NonzeroReal) (k : ℤ), (d ^ k) (r x) = x →
              u x = ((T ^ k) (r x, b (r x))).2
    let orbit (x : NonzeroReal) : Set NonzeroReal := Set.range fun k : ℤ => (d ^ k) x
    have hx (x : NonzeroReal) : ∃ y, y ∈ orbit x := ⟨x, ⟨0, by simp⟩⟩
    let r (x : NonzeroReal) : NonzeroReal := Classical.choose (hx x)
    have hr (x : NonzeroReal) : r x ∈ orbit x := Classical.choose_spec (hx x)
    have hreach (x : NonzeroReal) : ∃ k : ℤ, (d ^ k) (r x) = x := by
      obtain ⟨k, hk⟩ := hr x
      change (d ^ k) x = r x at hk
      refine ⟨-k, ?_⟩
      rw [← hk, ← Equiv.Perm.mul_apply, ← _root_.zpow_add]
      simp
    have hinv (x : NonzeroReal) : r (d x) = r x := by
      have he : orbit (d x) = orbit x := by
        ext y
        change (∃ k : ℤ, (d ^ k) (d x) = y) ↔ ∃ k : ℤ, (d ^ k) x = y
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          simpa only [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply] using hk
        · rintro ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          calc
            (d ^ (k - 1)) (d x) = (d ^ ((k - 1) + 1)) x := by
              rw [_root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
            _ = y := by simpa only [sub_add_cancel] using hk
      unfold r
      congr 1
    refine ⟨r, hreach, hinv, ?_⟩
    intro u
    constructor
    · intro hu
      refine ⟨hz u hu, fun x => u x, ?_⟩
      intro x k hk
      let f (y : NonzeroReal) : NonzeroReal × Vector := (y, u y)
      have hf (y : NonzeroReal) : f (d y) = T (f y) :=
        Prod.ext rfl (hu y)
      have hh := mo154146_zpow d T f hf k (r x)
      rw [hk] at hh
      exact congrArg Prod.snd hh
    · rintro ⟨hu0, b, hb⟩ x
      by_cases hx0 : x = 0
      · simp [hx0, hu0]
      let y : NonzeroReal := ⟨x, hx0⟩
      obtain ⟨k, hk⟩ := hreach y
      have hk' : (d ^ (1 + k)) (r (d y)) = d y := by
        rw [hinv, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply, hk]
      change u (d y) = A y *ᵥ u y
      rw [hb (d y) (1 + k) hk', hb y k hk, hinv, _root_.zpow_add, zpow_one,
        Equiv.Perm.mul_apply]
      let p := (T ^ k) (r y, b (r y))
      have hf (z : NonzeroReal × Vector) : (T z).1 = d z.1 := rfl
      have hp : p.1 = y :=
        (mo154146_zpow T d Prod.fst hf k (r y, b (r y))).trans hk
      change A p.1 *ᵥ p.2 = A y *ᵥ p.2
      rw [hp]
