-- Upstream: statements/mo-300513.lean (declaration OMA.S_mo_300513.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_300513
import Mathlib

namespace OMA.S_mo_300513



theorem sb_add {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {f : U → V} (hf : IsLinearMap f) (x y : U) : f (x + y) = f x + f y := hf.1 x y

theorem sb_sub {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {f : U → V} (hf : IsLinearMap f) (x y : U) : f (x - y) = f x - f y :=
  (AddMonoidHom.mk' f hf.1).map_sub x y

theorem sb_zero {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {f : U → V} (hf : IsLinearMap f) : f 0 = 0 :=
  (AddMonoidHom.mk' f hf.1).map_zero

theorem sb_main :
    -- Part 1: General cohomological exactness criterion for `rho : H^1(B) -> H^1(C)`
    (∀ (A0 A1 A2 B0 B1 B2 C0 C1 C2 : Type)
      [AddCommGroup A0] [Module ℝ A0] [AddCommGroup A1] [Module ℝ A1] [AddCommGroup A2] [Module ℝ A2]
      [AddCommGroup B0] [Module ℝ B0] [AddCommGroup B1] [Module ℝ B1] [AddCommGroup B2] [Module ℝ B2]
      [AddCommGroup C0] [Module ℝ C0] [AddCommGroup C1] [Module ℝ C1] [AddCommGroup C2] [Module ℝ C2]
      (dA0 : A0 → A1) (dA1 : A1 → A2)
      (dB0 : B0 → B1) (dB1 : B1 → B2)
      (dC0 : C0 → C1) (dC1 : C1 → C2)
      (i0 : A0 → B0) (i1 : A1 → B1) (i2 : A2 → B2)
      (r0 : B0 → C0) (r1 : B1 → C1),
      IsLinearMap dA0 → IsLinearMap dA1 →
      IsLinearMap dB0 → IsLinearMap dB1 →
      IsLinearMap dC0 → IsLinearMap dC1 →
      IsLinearMap i0 → IsLinearMap i1 → IsLinearMap i2 →
      IsLinearMap r0 → IsLinearMap r1 →
      IsCochainSegment dA0 dA1 → IsCochainSegment dB0 dB1 → IsCochainSegment dC0 dC1 →
      (∀ x, i1 (dA0 x) = dB0 (i0 x)) →
      (∀ x, i2 (dA1 x) = dB1 (i1 x)) →
      (∀ x, r1 (dB0 x) = dC0 (r0 x)) →
      HasTrivialKernel i2 →
      (∀ c : C0, ∃ b0 : B0, r0 b0 = c) →
      IsExactAt i1 r1 →
      (∀ b : B1, dB1 b = 0 →
        (IsCoboundary dC0 (r1 b) ↔
          ∃ a : A1, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a))) ∧
      ((∀ a : A1, dA1 a = 0 → IsCoboundary dB0 (i1 a)) →
        ∀ b : B1, dB1 b = 0 → IsCoboundary dC0 (r1 b) → IsCoboundary dB0 b)) ∧
    -- Part 2: Fundamental-class obstruction vs negative-bidegree (`q = 0`) injectivity
    (∀ (HA HB HC : Type) [AddCommGroup HA] [Module ℝ HA]
      [AddCommGroup HB] [Module ℝ HB] [AddCommGroup HC] [Module ℝ HC]
      (iStar : HA → HB) (rho : HB → HC),
      IsLinearMap iStar → IsLinearMap rho →
      IsExactAt iStar rho →
      ((HasTrivialKernel rho ↔ ∀ a : HA, iStar a = 0) ∧
       ((∀ a : HA, a = 0) → HasTrivialKernel rho) ∧
       (∀ dClass : HA, iStar dClass ≠ 0 →
         ∃ x : HB, x ≠ 0 ∧ rho x = 0))) ∧
    -- Part 3: Complete `(p, q)` classification for `(CP^n, CP^{n-1})`
    (∀ (n p q : ℕ),
      (p = q ∧ p ≤ n →
        IsExactAt (cpGysinPush n p q) (cpRestrict p q) ∧
        (HasTrivialKernel (cpRestrict p q) ↔ p = 0)) ∧
      (∀ (x : ℝ), p = q ∧ 1 ≤ p ∧ p ≤ n →
        cpGysinPush n p q x = x ∧ cpRestrict p q x = 0) ∧
      (q = 0 → ∀ x : ℝ, cpGysinPush n p q x = 0)) ∧
    -- Part 4: Explicit Kähler surface `(CP^1 x CP^1, D)` polarization characterization
    (∀ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) →
      IsLinearMap (quadricGysinPush a b) ∧
      IsLinearMap (quadricRestrict a b) ∧
      IsExactAt (quadricGysinPush a b) (quadricRestrict a b) ∧
      ¬ HasTrivialKernel (quadricRestrict a b) ∧
      (a ≠ 0 → b ≠ 0 →
        quadricRestrict a b (a, -b) = 2 * a * b ∧
        quadricRestrict a b (a, -b) ≠ 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A0 A1 A2 B0 B1 B2 C0 C1 C2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dA0 dA1 dB0 dB1 dC0 dC1
      i0 i1 i2 r0 r1 _ _ hdB0 hdB1 _ _ _ hi1 _ _ hr1 _ cB _ _ c12 cr0 tk sr ex
    have key : ∀ b, dB1 b = 0 →
        (IsCoboundary dC0 (r1 b) ↔ ∃ a, dA1 a = 0 ∧ Cohomologous dB0 b (i1 a)) := by
      intro b hb
      constructor
      · rintro ⟨c, hc⟩
        obtain ⟨b0, rfl⟩ := sr c
        have h0 : r1 (b - dB0 b0) = 0 := by rw [sb_sub hr1, cr0, hc, sub_self]
        obtain ⟨a, ha⟩ := ex.2 _ h0
        refine ⟨a, tk _ ?_, b0, ?_⟩
        · rw [c12, ha, sb_sub hdB1, hb, cB b0, sub_self]
        · rw [ha, sub_sub_cancel]
      · rintro ⟨a, _, x, hx⟩
        refine ⟨r0 x, ?_⟩
        have hb' : b = i1 a + dB0 x := by rw [← hx]; abel
        rw [hb', sb_add hr1, ex.1 a, zero_add, cr0]
    refine ⟨fun b hb => key b hb, fun hall b hb hc => ?_⟩
    obtain ⟨a, ha, x, hx⟩ := (key b hb).1 hc
    obtain ⟨y, hy⟩ := hall a ha
    exact ⟨x + y, by rw [sb_add hdB0, hy, ← hx]; abel⟩
  · intro HA HB HC _ _ _ _ _ _ iS rho hi _ ex
    refine ⟨⟨fun h a => h _ (ex.1 a), fun h v hv => ?_⟩, fun h v hv => ?_,
      fun d hd => ⟨iS d, hd, ex.1 d⟩⟩
    · obtain ⟨u, rfl⟩ := ex.2 v hv
      exact h u
    · obtain ⟨u, rfl⟩ := ex.2 v hv
      rw [h u]
      exact sb_zero hi
  · intro n p q
    refine ⟨fun ⟨hpq, hpn⟩ => ?_, fun x ⟨hpq, h1, hn⟩ => ?_, fun hq x => ?_⟩
    · subst hpq
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · refine ⟨⟨fun u => ?_, fun v hv => ⟨0, ?_⟩⟩, ⟨fun _ => rfl, fun _ v hv => ?_⟩⟩
        · simp [cpGysinPush, cpRestrict]
        · simp_all [cpGysinPush, cpRestrict]
        · simp_all [cpRestrict]
      · have hp1 : 1 ≤ p := hp
        refine ⟨⟨fun u => by simp [cpRestrict, hp.ne'], fun v _ => ⟨v, by simp [cpGysinPush, hpn, hp1]⟩⟩,
          ⟨fun h => absurd (h 1 (by simp [cpRestrict, hp.ne'])) one_ne_zero, fun h => absurd h hp.ne'⟩⟩
    · subst hpq
      have hp0 : p ≠ 0 := by omega
      exact ⟨by simp [cpGysinPush, h1, hn], by simp [cpRestrict, hp0]⟩
    · subst hq
      unfold cpGysinPush
      rw [if_neg (show ¬(p = 0 ∧ 1 ≤ p ∧ p ≤ n) by omega)]
  · intro a b hab
    refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, ⟨fun x y => ?_, fun c x => ?_⟩,
      ⟨fun c => ?_, fun ⟨v1, v2⟩ hv => ?_⟩, fun h => ?_, fun ha hb => ⟨?_, ?_⟩⟩
    · simp only [quadricGysinPush, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> ring
    · simp only [quadricGysinPush, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring
    · simp only [quadricRestrict, Prod.fst_add, Prod.snd_add]
      ring
    · simp only [quadricRestrict, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · simp only [quadricRestrict, quadricGysinPush]
      ring
    · simp only [quadricRestrict] at hv
      rcases hab with ha | hb
      · refine ⟨v1 / a, ?_⟩
        simp only [quadricGysinPush, Prod.mk.injEq]
        refine ⟨div_mul_cancel₀ v1 ha, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff ha]
        linear_combination hv
      · refine ⟨v2 / b, ?_⟩
        simp only [quadricGysinPush, Prod.mk.injEq]
        refine ⟨?_, div_mul_cancel₀ v2 hb⟩
        rw [div_mul_eq_mul_div, div_eq_iff hb]
        linear_combination (-1 : ℝ) * hv
    · have h0 := h (a, b) (by simp only [quadricRestrict]; ring)
      rw [Prod.mk_eq_zero] at h0
      rcases hab with h1 | h1
      exacts [h1 h0.1, h1 h0.2]
    · simp only [quadricRestrict]
      ring
    · simp only [quadricRestrict]
      have e : b * a - a * -b = 2 * a * b := by ring
      rw [e]
      exact mul_ne_zero (mul_ne_zero two_ne_zero ha) hb

end OMA.S_mo_300513

theorem OMA.solution : type_of% @OMA.S_mo_300513.main := OMA.S_mo_300513.sb_main
