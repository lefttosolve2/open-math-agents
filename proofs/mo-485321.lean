import OMAStatements.S_mo_485321

/-!
# Proof of `OMA.S_mo_485321.main`

Self-contained algebraic and combinatorial proof (zero extra imports) of all 5 parts
of `OMA.S_mo_485321.main` on the orbifold structure of $\overline{\mathcal{M}}_{0,n} / S_n$.
-/

namespace OMA.P_mo_485321

open OMA.S_mo_485321

universe u

/-!
## Section 1: Möbius Group $\mathrm{PGL}_2(K)$, Sharp 3-Transitivity, Rigidity, and Exact Differentials
-/

private def mobiusInv {K : Type u} [Field K] (g : Mobius K) : Mobius K where
  a := g.d
  b := -g.b
  c := -g.c
  d := g.a
  det_ne := by
    have h : g.d * g.a - -g.b * -g.c = g.a * g.d - g.b * g.c := by
      rw [mul_comm g.d g.a, neg_mul_neg]
    rw [h]
    exact g.det_ne

private lemma mobiusEquiv_refl {K : Type u} [Field K] (g : Mobius K) :
    MobiusEquiv g g :=
  ⟨1, one_ne_zero, by simp, by simp, by simp, by simp⟩

private lemma mobiusEquiv_symm {K : Type u} [Field K] {g h : Mobius K}
    (hgh : MobiusEquiv g h) : MobiusEquiv h g := by
  rcases hgh with ⟨t, ht, ha, hb, hc, hd⟩
  refine ⟨t⁻¹, inv_ne_zero ht, ?_, ?_, ?_, ?_⟩
  · rw [ha, inv_mul_cancel_left₀ ht]
  · rw [hb, inv_mul_cancel_left₀ ht]
  · rw [hc, inv_mul_cancel_left₀ ht]
  · rw [hd, inv_mul_cancel_left₀ ht]

private lemma mobiusEquiv_trans {K : Type u} [Field K] {g h k : Mobius K}
    (h1 : MobiusEquiv g h) (h2 : MobiusEquiv h k) : MobiusEquiv g k := by
  rcases h1 with ⟨t1, ht1, ha1, hb1, hc1, hd1⟩
  rcases h2 with ⟨t2, ht2, ha2, hb2, hc2, hd2⟩
  refine ⟨t2 * t1, mul_ne_zero ht2 ht1, ?_, ?_, ?_, ?_⟩
  · rw [ha2, ha1, mul_assoc]
  · rw [hb2, hb1, mul_assoc]
  · rw [hc2, hc1, mul_assoc]
  · rw [hd2, hd1, mul_assoc]

private lemma mobiusMul_inv_left {K : Type u} [Field K] (g : Mobius K) :
    MobiusEquiv mobiusId (mobiusMul (mobiusInv g) g) := by
  refine ⟨g.a * g.d - g.b * g.c, g.det_ne, ?_, ?_, ?_, ?_⟩
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_one, neg_mul, sub_eq_add_neg, mul_comm g.d g.a]
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_zero, neg_mul]
    rw [mul_comm g.d g.b, add_neg_cancel]
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_zero, neg_mul]
    rw [mul_comm g.c g.a, neg_add_cancel]
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_one, neg_mul, sub_eq_add_neg]
    rw [mul_comm g.c g.b, add_comm]

private lemma mobiusMul_inv_right {K : Type u} [Field K] (g : Mobius K) :
    MobiusEquiv mobiusId (mobiusMul g (mobiusInv g)) := by
  refine ⟨g.a * g.d - g.b * g.c, g.det_ne, ?_, ?_, ?_, ?_⟩
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_one, mul_neg, sub_eq_add_neg]
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_zero, mul_neg]
    rw [mul_comm g.b g.a, neg_add_cancel]
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_zero, mul_neg]
    rw [mul_comm g.d g.c, add_neg_cancel]
  · simp only [mobiusMul, mobiusInv, mobiusId, mul_one, mul_neg, sub_eq_add_neg]
    rw [mul_comm g.d g.a, mul_comm g.c g.b, add_comm]

private lemma mobiusMul_congr_left {K : Type u} [Field K] {g1 g2 : Mobius K} (h : Mobius K)
    (heq : MobiusEquiv g1 g2) : MobiusEquiv (mobiusMul g1 h) (mobiusMul g2 h) := by
  rcases heq with ⟨t, ht, ha, hb, hc, hd⟩
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mobiusMul, ha, hb, hc, hd, mul_add, mul_assoc]

private lemma mobiusMul_congr_right {K : Type u} [Field K] (g : Mobius K) {h1 h2 : Mobius K}
    (heq : MobiusEquiv h1 h2) : MobiusEquiv (mobiusMul g h1) (mobiusMul g h2) := by
  rcases heq with ⟨t, ht, ha, hb, hc, hd⟩
  refine ⟨t, ht, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mobiusMul, ha, hb, hc, hd, mul_add, mul_left_comm]

private lemma mobiusMul_assoc {K : Type u} [Field K] (f g h : Mobius K) :
    mobiusMul (mobiusMul f g) h = mobiusMul f (mobiusMul g h) := by
  cases f; cases g; cases h
  simp only [mobiusMul, Mobius.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm]

private lemma mobiusMul_id_left {K : Type u} [Field K] (g : Mobius K) :
    mobiusMul mobiusId g = g := by
  cases g; simp [mobiusMul, mobiusId]

private lemma mobiusMul_id_right {K : Type u} [Field K] (g : Mobius K) :
    mobiusMul g mobiusId = g := by
  cases g; simp [mobiusMul, mobiusId]

private lemma mobiusAct_id {K : Type u} [Field K] [DecidableEq K] (p : ProjLine K) :
    mobiusAct mobiusId p = p := by
  cases p <;> simp [mobiusAct, mobiusId]

private lemma mobiusAct_congr {K : Type u} [Field K] [DecidableEq K] {g h : Mobius K}
    (heq : MobiusEquiv g h) (p : ProjLine K) : mobiusAct g p = mobiusAct h p := by
  rcases heq with ⟨t, ht, ha, hb, hc, hd⟩
  cases p with
  | none =>
    simp only [mobiusAct, ha, hc]
    by_cases hgc : g.c = 0
    · simp [hgc]
    · simp [hgc, ht, mul_div_mul_left _ _ ht]
  | some z =>
    simp only [mobiusAct, ha, hb, hc, hd]
    have h1 : t * g.c * z + t * g.d = t * (g.c * z + g.d) := by rw [mul_add, mul_assoc]
    have h2 : t * g.a * z + t * g.b = t * (g.a * z + g.b) := by rw [mul_add, mul_assoc]
    simp only [h1, h2]
    by_cases hden : g.c * z + g.d = 0
    · simp [hden]
    · simp [hden, ht, mul_div_mul_left _ _ ht]

private lemma mobiusAct_mul {K : Type u} [Field K] [DecidableEq K]
    (g h : Mobius K) (p : ProjLine K) :
    mobiusAct (mobiusMul g h) p = mobiusAct g (mobiusAct h p) := by
  cases p with
  | none =>
    simp only [mobiusAct, mobiusMul]
    by_cases hc : h.c = 0
    · have hha : h.a ≠ 0 := by intro ha; apply h.det_ne; rw [ha, hc]; simp
      simp only [hc, ↓reduceIte, mul_zero, add_zero]
      by_cases hgc0 : g.c = 0
      · simp [hgc0]
      · simp [hgc0, hha, mul_div_mul_right _ _ hha]
    · simp only [hc, ↓reduceIte]
      have h1 : g.c * (h.a / h.c) + g.d = (g.c * h.a + g.d * h.c) / h.c := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hc]
      have h2 : g.a * (h.a / h.c) + g.b = (g.a * h.a + g.b * h.c) / h.c := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hc]
      simp only [h1, h2]
      by_cases hnum : g.c * h.a + g.d * h.c = 0
      · simp [hnum]
      · simp [hnum, hc, div_div_div_cancel_right₀ hc]
  | some z =>
    simp only [mobiusAct, mobiusMul]
    have hden : (g.c * h.a + g.d * h.c) * z + (g.c * h.b + g.d * h.d) =
        g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) := by
      simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
    have hnum : (g.a * h.a + g.b * h.c) * z + (g.a * h.b + g.b * h.d) =
        g.a * (h.a * z + h.b) + g.b * (h.c * z + h.d) := by
      simp only [add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
    simp only [hden, hnum]
    by_cases hhz : h.c * z + h.d = 0
    · have hha : h.a * z + h.b ≠ 0 := by
        intro hab; apply h.det_ne
        have e1 : h.a * h.d - h.b * h.c =
            h.a * (h.c * z + h.d) - h.c * (h.a * z + h.b) := by
          rw [mul_add, mul_add, mul_left_comm h.c h.a z, mul_comm h.c h.b,
              sub_eq_add_neg, sub_eq_add_neg, neg_add,
              add_comm (h.a * (h.c * z)), add_assoc, add_neg_cancel_left]
        rw [e1, hhz, hab]; simp
      simp only [hhz, ↓reduceIte, mul_zero, add_zero]
      by_cases hgc : g.c = 0
      · simp [hgc]
      · simp [hgc, hha, mul_div_mul_right _ _ hha]
    · simp only [hhz, ↓reduceIte]
      have h1 : g.c * ((h.a * z + h.b) / (h.c * z + h.d)) + g.d =
          (g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d)) / (h.c * z + h.d) := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhz]
      have h2 : g.a * ((h.a * z + h.b) / (h.c * z + h.d)) + g.b =
          (g.a * (h.a * z + h.b) + g.b * (h.c * z + h.d)) / (h.c * z + h.d) := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhz]
      simp only [h1, h2]
      by_cases hgd : g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) = 0
      · simp [hgd]
      · simp [hgd, hhz, div_div_div_cancel_right₀ hhz]

private lemma mobiusAct_inv_left {K : Type u} [Field K] [DecidableEq K]
    (g : Mobius K) (p : ProjLine K) :
    mobiusAct (mobiusInv g) (mobiusAct g p) = p := by
  rw [← mobiusAct_mul, ← mobiusAct_congr (mobiusMul_inv_left g), mobiusAct_id]

private lemma mobiusAct_inv_right {K : Type u} [Field K] [DecidableEq K]
    (g : Mobius K) (p : ProjLine K) :
    mobiusAct g (mobiusAct (mobiusInv g) p) = p := by
  rw [← mobiusAct_mul, ← mobiusAct_congr (mobiusMul_inv_right g), mobiusAct_id]

private lemma mobiusAct_injective {K : Type u} [Field K] [DecidableEq K] (g : Mobius K) :
    Function.Injective (mobiusAct g) := by
  intro p q h
  have := congrArg (mobiusAct (mobiusInv g)) h
  rwa [mobiusAct_inv_left, mobiusAct_inv_left] at this

/-- Explicit Möbius map sending any 3 distinct points `(p0, p1, p2)` to `(0, 1, ∞)`. -/
private lemma mobius_to_01inf {K : Type u} [Field K] [DecidableEq K]
    (p0 p1 p2 : ProjLine K) (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    ∃ g : Mobius K,
      mobiusAct g p0 = some 0 ∧ mobiusAct g p1 = some 1 ∧ mobiusAct g p2 = none := by
  cases p0 with
  | none =>
    cases p1 with
    | none => exact absurd rfl h01
    | some z1 =>
      cases p2 with
      | none => exact absurd rfl h02
      | some z2 =>
        have hne : z1 - z2 ≠ 0 := sub_ne_zero.mpr (fun h => h12 (by rw [h]))
        refine ⟨⟨0, z1 - z2, 1, -z2, by rw [zero_mul, mul_one, zero_sub, neg_ne_zero]; exact hne⟩, ?_, ?_, ?_⟩
        · simp [mobiusAct]
        · simp [mobiusAct, ← sub_eq_add_neg, hne]
        · simp [mobiusAct]
  | some z0 =>
    cases p1 with
    | none =>
      cases p2 with
      | none => exact absurd rfl h12
      | some z2 =>
        have hne : z0 - z2 ≠ 0 := sub_ne_zero.mpr (fun h => h02 (by rw [h]))
        refine ⟨⟨1, -z0, 1, -z2, by
          have : (1 : K) * -z2 - -z0 * 1 = z0 - z2 := by
            rw [one_mul, mul_one, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
          rw [this]; exact hne⟩, ?_, ?_, ?_⟩
        · simp [mobiusAct, ← sub_eq_add_neg, hne]
        · simp [mobiusAct]
        · simp [mobiusAct]
    | some z1 =>
      cases p2 with
      | none =>
        have hne : z1 - z0 ≠ 0 := sub_ne_zero.mpr (fun h => h01 (by rw [h]))
        refine ⟨⟨1, -z0, 0, z1 - z0, by simp [hne]⟩, ?_, ?_, ?_⟩
        · simp [mobiusAct, hne]
        · simp [mobiusAct, ← sub_eq_add_neg, hne]
        · simp [mobiusAct]
      | some z2 =>
        have h10 : z1 - z0 ≠ 0 := sub_ne_zero.mpr (fun h => h01 (by rw [h]))
        have h12' : z1 - z2 ≠ 0 := sub_ne_zero.mpr (fun h => h12 (by rw [h]))
        have h02' : z0 - z2 ≠ 0 := sub_ne_zero.mpr (fun h => h02 (by rw [h]))
        have hdet : (z1 - z2) * (-z2 * (z1 - z0)) - (-z0 * (z1 - z2)) * (z1 - z0) ≠ 0 := by
          have e : (z1 - z2) * (-z2 * (z1 - z0)) - (-z0 * (z1 - z2)) * (z1 - z0) =
              (z1 - z2) * (z1 - z0) * (z0 - z2) := by
            rw [neg_mul, neg_mul, mul_neg, neg_mul, sub_neg_eq_add,
                mul_left_comm (z1 - z2) z2, mul_comm z2 ((z1 - z2) * (z1 - z0)),
                mul_comm z0 (z1 - z2), mul_assoc (z1 - z2) z0, mul_comm z0 (z1 - z0),
                ← mul_assoc (z1 - z2) (z1 - z0) z0, ← mul_neg, ← mul_add,
                add_comm (-z2) z0, ← sub_eq_add_neg]
          rw [e]
          exact mul_ne_zero (mul_ne_zero h12' h10) h02'
        refine ⟨⟨z1 - z2, -z0 * (z1 - z2), z1 - z0, -z2 * (z1 - z0), hdet⟩, ?_, ?_, ?_⟩
        · simp only [mobiusAct]
          have hd : (z1 - z0) * z0 + -z2 * (z1 - z0) = (z1 - z0) * (z0 - z2) := by
            rw [mul_comm (-z2), ← mul_add, ← sub_eq_add_neg]
          have hn : (z1 - z2) * z0 + -z0 * (z1 - z2) = 0 := by
            rw [mul_comm (-z0), mul_neg, add_neg_cancel]
          rw [hd, hn, if_neg (mul_ne_zero h10 h02'), zero_div]
        · simp only [mobiusAct]
          have hd : (z1 - z0) * z1 + -z2 * (z1 - z0) = (z1 - z0) * (z1 - z2) := by
            rw [mul_comm (-z2), ← mul_add, ← sub_eq_add_neg]
          have hn : (z1 - z2) * z1 + -z0 * (z1 - z2) = (z1 - z2) * (z1 - z0) := by
            rw [mul_comm (-z0), ← mul_add, ← sub_eq_add_neg]
          rw [hd, hn, mul_comm (z1 - z2) (z1 - z0), if_neg (mul_ne_zero h10 h12'),
              div_self (mul_ne_zero h10 h12')]
        · simp only [mobiusAct]
          have hd : (z1 - z0) * z2 + -z2 * (z1 - z0) = 0 := by
            rw [mul_comm (-z2), mul_neg, add_neg_cancel]
          rw [hd, if_pos rfl]

/-- Rigidity at `(0, 1, ∞)`: any Möbius map fixing `0, 1, ∞` is projectively the identity. -/
private lemma mobius_fix_01inf {K : Type u} [Field K] [DecidableEq K] (g : Mobius K)
    (h0 : mobiusAct g (some 0) = some 0)
    (h1 : mobiusAct g (some 1) = some 1)
    (hinf : mobiusAct g none = none) : MobiusEquiv mobiusId g := by
  have hc : g.c = 0 := by
    by_contra hne
    simp [mobiusAct, hne] at hinf
  have hd : g.d ≠ 0 := by
    intro hd0; apply g.det_ne; rw [hc, hd0]; simp
  have ha : g.a ≠ 0 := by
    intro ha0; apply g.det_ne; rw [hc, ha0]; simp
  have hb : g.b = 0 := by
    simp [mobiusAct, hc, hd] at h0
    exact h0
  have had : g.a = g.d := by
    simp [mobiusAct, hc, hb, hd] at h1
    exact (div_eq_one_iff_eq hd).mp h1
  exact ⟨g.d, hd, by simp [mobiusId, had], by simp [mobiusId, hb],
         by simp [mobiusId, hc], by simp [mobiusId]⟩

/-- Part 1a: Sharp 3-transitivity and rigidity of `PGL₂(K)` on `ℙ¹(K)`. -/
private lemma part1a_proved {K : Type u} [Field K] [DecidableEq K]
    (p0 p1 p2 q0 q1 q2 : ProjLine K)
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2)
    (hq01 : q0 ≠ q1) (hq02 : q0 ≠ q2) (hq12 : q1 ≠ q2) :
    ∃ g : Mobius K,
      mobiusAct g p0 = q0 ∧ mobiusAct g p1 = q1 ∧ mobiusAct g p2 = q2 ∧
      ∀ h : Mobius K,
        mobiusAct h p0 = q0 → mobiusAct h p1 = q1 → mobiusAct h p2 = q2 →
        MobiusEquiv g h := by
  obtain ⟨gp, hp0, hp1, hp2⟩ := mobius_to_01inf p0 p1 p2 hp01 hp02 hp12
  obtain ⟨gq, hq0, hq1, hq2⟩ := mobius_to_01inf q0 q1 q2 hq01 hq02 hq12
  let g := mobiusMul (mobiusInv gq) gp
  have hg0 : mobiusAct g p0 = q0 := by
    rw [mobiusAct_mul, hp0, ← hq0, mobiusAct_inv_left]
  have hg1 : mobiusAct g p1 = q1 := by
    rw [mobiusAct_mul, hp1, ← hq1, mobiusAct_inv_left]
  have hg2 : mobiusAct g p2 = q2 := by
    rw [mobiusAct_mul, hp2, ← hq2, mobiusAct_inv_left]
  refine ⟨g, hg0, hg1, hg2, fun h hh0 hh1 hh2 => ?_⟩
  let u := mobiusMul gq (mobiusMul h (mobiusInv gp))
  have hu0 : mobiusAct u (some 0) = some 0 := by
    dsimp only [u]
    rw [mobiusAct_mul, mobiusAct_mul]
    have h0' : mobiusAct (mobiusInv gp) (some 0) = p0 := by
      rw [← hp0, mobiusAct_inv_left]
    rw [h0', hh0, hq0]
  have hu1 : mobiusAct u (some 1) = some 1 := by
    dsimp only [u]
    rw [mobiusAct_mul, mobiusAct_mul]
    have h1' : mobiusAct (mobiusInv gp) (some 1) = p1 := by
      rw [← hp1, mobiusAct_inv_left]
    rw [h1', hh1, hq1]
  have hu2 : mobiusAct u none = none := by
    dsimp only [u]
    rw [mobiusAct_mul, mobiusAct_mul]
    have h2' : mobiusAct (mobiusInv gp) none = p2 := by
      rw [← hp2, mobiusAct_inv_left]
    rw [h2', hh2, hq2]
  have hid : MobiusEquiv mobiusId u := mobius_fix_01inf u hu0 hu1 hu2
  have h1 : MobiusEquiv g (mobiusMul (mobiusInv gq) (mobiusMul u gp)) := by
    have hstep := mobiusMul_congr_right (mobiusInv gq) (mobiusMul_congr_left gp hid)
    rw [mobiusMul_id_left] at hstep
    exact hstep
  have h2 : MobiusEquiv (mobiusMul (mobiusInv gq) (mobiusMul u gp)) h := by
    have hassoc : mobiusMul (mobiusInv gq) (mobiusMul u gp) =
        mobiusMul (mobiusMul (mobiusInv gq) gq) (mobiusMul h (mobiusMul (mobiusInv gp) gp)) := by
      simp only [u, mobiusMul_assoc]
    rw [hassoc]
    have hl := mobiusEquiv_symm (mobiusMul_inv_left gq)
    have hr := mobiusEquiv_symm (mobiusMul_inv_left gp)
    have hstep1 := mobiusMul_congr_left (mobiusMul h (mobiusMul (mobiusInv gp) gp)) hl
    rw [mobiusMul_id_left] at hstep1
    have hstep2 := mobiusMul_congr_right h hr
    rw [mobiusMul_id_right] at hstep2
    exact mobiusEquiv_trans hstep1 hstep2
  exact mobiusEquiv_trans h1 h2

private lemma mobius_eq_of_three_pts {K : Type u} [Field K] [DecidableEq K]
    {g h : Mobius K} (p0 p1 p2 : ProjLine K)
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2)
    (h0 : mobiusAct g p0 = mobiusAct h p0)
    (h1 : mobiusAct g p1 = mobiusAct h p1)
    (h2 : mobiusAct g p2 = mobiusAct h p2) : MobiusEquiv g h := by
  obtain ⟨u, hu0, hu1, hu2, huniq⟩ := part1a_proved p0 p1 p2
    (mobiusAct g p0) (mobiusAct g p1) (mobiusAct g p2)
    hp01 hp02 hp12
    (fun e => hp01 (mobiusAct_injective g e))
    (fun e => hp02 (mobiusAct_injective g e))
    (fun e => hp12 (mobiusAct_injective g e))
  exact mobiusEquiv_trans (mobiusEquiv_symm (huniq g rfl rfl rfl)) (huniq h h0.symm h1.symm h2.symm)

private lemma mobius_fix_three_pts {K : Type u} [Field K] [DecidableEq K]
    {g : Mobius K} (p0 p1 p2 : ProjLine K)
    (hp01 : p0 ≠ p1) (hp02 : p0 ≠ p2) (hp12 : p1 ≠ p2)
    (h0 : mobiusAct g p0 = p0) (h1 : mobiusAct g p1 = p1) (h2 : mobiusAct g p2 = p2) :
    MobiusEquiv mobiusId g :=
  mobius_eq_of_three_pts p0 p1 p2 hp01 hp02 hp12
    (by rw [mobiusAct_id, h0]) (by rw [mobiusAct_id, h1]) (by rw [mobiusAct_id, h2])

private lemma mobiusDeriv_id {K : Type u} [Field K] [DecidableEq K] (p : ProjLine K) :
    mobiusDeriv mobiusId p = 1 := by
  cases p <;> simp [mobiusDeriv, mobiusId]

private lemma mobiusDeriv_mul {K : Type u} [Field K] [DecidableEq K]
    (g h : Mobius K) (p : ProjLine K) :
    mobiusDeriv (mobiusMul g h) p = mobiusDeriv g (mobiusAct h p) * mobiusDeriv h p := by
  have hdet_mul :
      (mobiusMul g h).a * (mobiusMul g h).d - (mobiusMul g h).b * (mobiusMul g h).c =
      (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) := by
    have p1 : (g.a * h.a + g.b * h.c) * (g.c * h.b + g.d * h.d) =
        g.a * g.c * h.a * h.b + g.a * g.d * h.a * h.d +
        g.b * g.c * h.b * h.c + g.b * g.d * h.c * h.d := by
      simp only [add_mul, mul_add, mul_assoc]
      rw [mul_left_comm h.a g.c h.b, mul_left_comm h.c g.c h.b, mul_comm h.c h.b,
          mul_left_comm h.a g.d h.d, mul_left_comm h.c g.d h.d]
      simp only [add_assoc, add_left_comm]
    have p2 : (g.a * h.b + g.b * h.d) * (g.c * h.a + g.d * h.c) =
        g.a * g.c * h.a * h.b + g.a * g.d * h.b * h.c +
        g.b * g.c * h.a * h.d + g.b * g.d * h.c * h.d := by
      simp only [add_mul, mul_add, mul_assoc]
      rw [mul_left_comm h.b g.c h.a, mul_comm h.b h.a,
          mul_left_comm h.d g.c h.a, mul_comm h.d h.a,
          mul_left_comm h.b g.d h.c, mul_left_comm h.d g.d h.c, mul_comm h.d h.c]
      simp only [add_assoc, add_left_comm]
    have p3 : (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) =
        g.a * g.d * h.a * h.d + -(g.a * g.d * h.b * h.c) +
        (-(g.b * g.c * h.a * h.d) + g.b * g.c * h.b * h.c) := by
      rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg]
      simp only [mul_assoc]
    simp only [mobiusMul]
    rw [p1, p2, p3]
    have hcancel : ∀ x1 x2 x3 x4 x5 x6 : K,
        (x1 + x2 + x3 + x4) - (x1 + x5 + x6 + x4) = x2 + -x5 + (-x6 + x3) := by
      intro x1 x2 x3 x4 x5 x6
      simp only [sub_eq_add_neg, neg_add, add_assoc]
      rw [add_left_comm x1 x2, add_left_comm x1 x3, add_left_comm x1 x4, add_neg_cancel_left]
      rw [add_left_comm x4 (-x5), add_left_comm x4 (-x6), add_neg_cancel, add_zero]
      simp only [add_left_comm, add_comm]
    exact hcancel _ _ _ _ _ _
  have dg : g.a * g.d - g.b * g.c ≠ 0 := g.det_ne
  have dh : h.a * h.d - h.b * h.c ≠ 0 := h.det_ne
  cases p with
  | none =>
    simp only [mobiusDeriv, mobiusAct, hdet_mul]
    by_cases hhc : h.c = 0
    · have hha : h.a ≠ 0 := by intro ha; apply dh; rw [ha, hhc]; simp
      have hgc_eq : (mobiusMul g h).c = g.c * h.a := by simp [mobiusMul, hhc]
      have hga_eq : (mobiusMul g h).a = g.a * h.a := by simp [mobiusMul, hhc]
      simp only [hhc, ↓reduceIte, hgc_eq, hga_eq]
      by_cases hgc : g.c = 0
      · have hga : g.a ≠ 0 := by intro ha; apply dg; rw [ha, hgc]; simp
        simp only [hgc, ↓reduceIte, zero_mul]
        rw [div_mul_div_comm]
        congr 1
        simp only [mul_assoc, mul_left_comm]
      · simp only [hgc, ↓reduceIte, mul_eq_zero, hha, or_false]
        rw [div_mul_div_comm, neg_mul]
        congr 1
        simp only [mul_assoc, mul_left_comm]
    · simp only [hhc, ↓reduceIte]
      have hlin : g.c * (h.a / h.c) + g.d = (mobiusMul g h).c / h.c := by
        simp only [mobiusMul]
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhc]
      simp only [hlin]
      by_cases hmc : (mobiusMul g h).c = 0
      · have hma : (mobiusMul g h).a = (g.a * g.d - g.b * g.c) * h.c / (-g.c) := by
          -- Actually simpler: compute (mobiusMul g h).a * h.c directly!
          have : g.c * h.a + g.d * h.c = 0 := hmc
          have hgc : g.c ≠ 0 := by
            intro hgc0
            have hgd0 : g.d = 0 := by
              have : g.d * h.c = 0 := by simpa [hgc0] using this
              exact (mul_eq_zero.mp this).resolve_right hhc
            apply dg; rw [hgc0, hgd0]; simp
          have h1 : (g.a * h.a + g.b * h.c) * g.c = -(g.a * g.d - g.b * g.c) * h.c := by
            have h2 : g.c * h.a = -(g.d * h.c) := eq_neg_of_add_eq_zero_left this
            rw [add_mul, mul_assoc g.a, mul_comm h.a g.c, h2, mul_neg,
                ← mul_assoc g.a g.d h.c, mul_right_comm g.b h.c g.c,
                neg_mul, sub_mul, neg_sub, sub_eq_add_neg, add_comm]
          have h3 : (g.a * h.a + g.b * h.c) = (-(g.a * g.d - g.b * g.c) * h.c) / g.c :=
            eq_div_of_mul_eq hgc h1
          rw [show (mobiusMul g h).a = g.a * h.a + g.b * h.c from rfl, h3, neg_mul, neg_div, div_neg]
        have hgc : g.c ≠ 0 := by
          intro hgc0
          have hgd0 : g.d = 0 := by
            have : g.d * h.c = 0 := by simpa [mobiusMul, hgc0] using hmc
            exact (mul_eq_zero.mp this).resolve_right hhc
          apply dg; rw [hgc0, hgd0]; simp
        simp only [hmc, zero_div, ↓reduceIte]
        have hsq : (mobiusMul g h).a * (mobiusMul g h).a =
            ((g.a * g.d - g.b * g.c) * (g.a * g.d - g.b * g.c)) * (h.c * h.c) / (g.c * g.c) := by
          rw [hma, div_mul_div_comm, neg_mul_neg]
          congr 1
          simp only [mul_assoc, mul_left_comm]
        rw [hsq, div_div_eq_mul_div, div_mul_div_comm, neg_mul_neg]
        have hnum : (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) * (g.c * g.c) =
            (g.a * g.d - g.b * g.c) * ((g.c * g.c) * (h.a * h.d - h.b * h.c)) := by
          rw [mul_assoc, mul_comm (h.a * h.d - h.b * h.c) (g.c * g.c)]
        have hden : (g.a * g.d - g.b * g.c) * (g.a * g.d - g.b * g.c) * (h.c * h.c) =
            (g.a * g.d - g.b * g.c) * ((g.a * g.d - g.b * g.c) * (h.c * h.c)) := by
          simp only [mul_assoc]
        rw [hnum, hden, mul_div_mul_left _ _ dg]
      · simp only [hmc, div_eq_zero_iff, hhc, or_false, ↓reduceIte]
        rw [div_mul_div_comm, div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hhc hhc),
            mul_neg, neg_div]
  | some z =>
    simp only [mobiusDeriv, mobiusAct, hdet_mul]
    have hden_eq : (mobiusMul g h).c * z + (mobiusMul g h).d =
        g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) := by
      simp only [mobiusMul, add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
    by_cases hhz : h.c * z + h.d = 0
    · have hha : h.a * z + h.b ≠ 0 := by
        intro hab; apply dh
        have e1 : h.a * h.d - h.b * h.c =
            h.a * (h.c * z + h.d) - h.c * (h.a * z + h.b) := by
          rw [mul_add, mul_add, mul_left_comm h.c h.a z, mul_comm h.c h.b,
              sub_eq_add_neg, sub_eq_add_neg, neg_add,
              add_comm (h.a * (h.c * z)), add_assoc, add_neg_cancel_left]
        rw [e1, hhz, hab]; simp
      have hhc : h.c ≠ 0 := by
        intro hhc0
        have hhd0 : h.d = 0 := by simpa [hhc0] using hhz
        apply dh; rw [hhc0, hhd0]; simp
      have hha_eq : h.a * z + h.b = -(h.a * h.d - h.b * h.c) / h.c := by
        have e1 : h.c * (h.a * z + h.b) = -(h.a * h.d - h.b * h.c) := by
          have e2 : h.a * h.d - h.b * h.c =
              h.a * (h.c * z + h.d) - h.c * (h.a * z + h.b) := by
            rw [mul_add, mul_add, mul_left_comm h.c h.a z, mul_comm h.c h.b,
                sub_eq_add_neg, sub_eq_add_neg, neg_add,
                add_comm (h.a * (h.c * z)), add_assoc, add_neg_cancel_left]
          rw [e2, hhz, mul_zero, zero_sub, neg_neg]
        exact eq_div_of_mul_eq hhc (by rwa [mul_comm])
      simp only [hhz, ↓reduceIte, hden_eq, mul_zero, add_zero]
      by_cases hgc : g.c = 0
      · have hga : g.a ≠ 0 := by intro ha; apply dg; rw [ha, hgc]; simp
        have hmc : (mobiusMul g h).c = g.d * h.c := by simp [mobiusMul, hgc]
        have hgd : g.d ≠ 0 := by intro hd0; apply dg; rw [hgc, hd0]; simp
        simp only [hgc, zero_mul, ↓reduceIte, hmc]
        rw [div_mul_div_comm]
        have hnum : -((g.d * h.c) * (g.d * h.c)) =
            (g.d * g.d) * -(h.c * h.c) := by
          rw [mul_neg]; congr 1; simp only [mul_assoc, mul_left_comm]
        have hdg : g.a * g.d - g.b * 0 = g.a * g.d := by simp
        rw [hnum, hdg]
        have h1 : (g.a * g.d) * -(h.c * h.c) / ((g.a * g.a) * (h.a * h.d - h.b * h.c)) =
            (g.d * -(h.c * h.c)) / (g.a * (h.a * h.d - h.b * h.c)) := by
          rw [mul_assoc g.a g.d, mul_assoc g.a g.a, mul_div_mul_left _ _ hga]
        have h2 : (g.d * g.d) * -(h.c * h.c) / ((g.a * g.d) * (h.a * h.d - h.b * h.c)) =
            (g.d * -(h.c * h.c)) / (g.a * (h.a * h.d - h.b * h.c)) := by
          rw [mul_assoc g.d g.d, mul_comm g.a g.d, mul_assoc g.d g.a, mul_div_mul_left _ _ hgd]
        rw [h1, h2]
      · simp only [hgc, mul_eq_zero, hha, or_false, ↓reduceIte]
        have hsq : (g.c * (h.a * z + h.b)) * (g.c * (h.a * z + h.b)) =
            (g.c * g.c) * ((h.a * h.d - h.b * h.c) * (h.a * h.d - h.b * h.c)) / (h.c * h.c) := by
          rw [hha_eq, mul_div_assoc', div_mul_div_comm, mul_neg, neg_mul_neg]
          congr 1; simp only [mul_assoc, mul_left_comm]
        rw [hsq, div_div_eq_mul_div, div_mul_div_comm, neg_mul_neg]
        have hnum : (g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c) * (h.c * h.c) =
            (h.a * h.d - h.b * h.c) * ((g.a * g.d - g.b * g.c) * (h.c * h.c)) := by
          simp only [mul_assoc, mul_left_comm]
        have hden : (g.c * g.c) * ((h.a * h.d - h.b * h.c) * (h.a * h.d - h.b * h.c)) =
            (h.a * h.d - h.b * h.c) * ((g.c * g.c) * (h.a * h.d - h.b * h.c)) := by
          simp only [mul_assoc, mul_left_comm]
        rw [hnum, hden, mul_div_mul_left _ _ dh]
    · simp only [hhz, ↓reduceIte, hden_eq]
      have hlin : g.c * ((h.a * z + h.b) / (h.c * z + h.d)) + g.d =
          (g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d)) / (h.c * z + h.d) := by
        rw [mul_div_assoc', add_div, mul_div_cancel_right₀ _ hhz]
      simp only [hlin]
      by_cases hgd : g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d) = 0
      · simp only [hgd, zero_div, ↓reduceIte]
        have hmc : (mobiusMul g h).c = g.c * (h.a * h.d - h.b * h.c) / (h.c * z + h.d) := by
          have e1 : (g.c * h.a + g.d * h.c) * (h.c * z + h.d) =
              g.c * (h.a * h.d - h.b * h.c) + h.c * (g.c * (h.a * z + h.b) + g.d * (h.c * z + h.d)) := by
            simp only [add_mul, mul_add, mul_sub, mul_assoc]
            have s1 : g.c * (h.a * (h.c * z)) = h.c * (g.c * (h.a * z)) := by
              simp only [mul_left_comm]
            have s2 : g.d * (h.c * (h.c * z)) = h.c * (g.d * (h.c * z)) := by
              simp only [mul_left_comm]
            have s3 : g.d * (h.c * h.d) = h.c * (g.d * h.d) := by
              simp only [mul_left_comm]
            have s4 : g.c * (h.b * h.c) = h.c * (g.c * h.b) := by
              simp only [mul_left_comm, mul_comm]
            rw [s1, s2, s3, s4]
            have hcan : ∀ u1 u2 u3 u4 u5 : K,
                u1 + u2 + (u3 + u4) = u3 - u5 + (u1 + u5 + (u2 + u4)) := by
              intro u1 u2 u3 u4 u5
              simp only [sub_eq_add_neg, add_assoc]
              rw [add_left_comm (-u5) u1, neg_add_cancel_left,
                  add_left_comm u3 u1, add_left_comm u3 u2]
            exact hcan _ _ _ _ _
          rw [hgd, mul_zero, add_zero] at e1
          exact eq_div_of_mul_eq hhz e1
        rw [hmc, div_mul_div_comm, neg_div, div_div, div_mul_div_comm, neg_mul, neg_div]
        congr 1
        have hnum : (g.c * (h.a * h.d - h.b * h.c)) * (g.c * (h.a * h.d - h.b * h.c)) =
            (h.a * h.d - h.b * h.c) * ((g.c * g.c) * (h.a * h.d - h.b * h.c)) := by
          simp only [mul_assoc, mul_left_comm]
        have hden : (h.c * z + h.d) * (h.c * z + h.d) * ((g.a * g.d - g.b * g.c) * (h.a * h.d - h.b * h.c)) =
            (h.a * h.d - h.b * h.c) * ((g.a * g.d - g.b * g.c) * ((h.c * z + h.d) * (h.c * z + h.d))) := by
          rw [mul_comm ((h.c * z + h.d) * (h.c * z + h.d)), mul_comm (g.a * g.d - g.b * g.c) (h.a * h.d - h.b * h.c),
              mul_assoc]
        rw [hnum, hden, mul_div_mul_left _ _ dh]
      · simp only [hgd, div_eq_zero_iff, hhz, or_false, ↓reduceIte]
        rw [div_mul_div_comm, div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hhz hhz)]

/-- Exact adjoint pushforward of an infinitesimal `𝔭𝔤𝔩₂(K)` vector field under `g : Mobius K`. -/
private lemma pgl2Eval_pushforward {K : Type u} [Field K] [DecidableEq K]
    (g : Mobius K) (α β γ : K) :
    ∃ α' β' γ' : K, ∀ p : ProjLine K,
      mobiusDeriv g p * pgl2Eval α β γ p = pgl2Eval α' β' γ' (mobiusAct g p) := by
  let D := g.a * g.d - g.b * g.c
  have hD : D ≠ 0 := g.det_ne
  let α' := (α * (g.a * g.a) - β * (g.a * g.b) + γ * (g.b * g.b)) / D
  let β' := (-(α * (g.a * g.c) + α * (g.a * g.c)) + β * (g.a * g.d + g.b * g.c) -
              (γ * (g.b * g.d) + γ * (g.b * g.d))) / D
  let γ' := (α * (g.c * g.c) - β * (g.c * g.d) + γ * (g.d * g.d)) / D
  have hpoly : ∀ u : K,
      α' + β' * u + γ' * (u * u) =
      (α * ((g.a - g.c * u) * (g.a - g.c * u)) +
       β * ((g.d * u - g.b) * (g.a - g.c * u)) +
       γ * ((g.d * u - g.b) * (g.d * u - g.b))) / D := by
    intro u
    dsimp only [α', β', γ']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div]
    congr 1
    have h1 : (g.a - g.c * u) * (g.a - g.c * u) =
        g.a * g.a + (-(g.a * g.c) + -(g.a * g.c)) * u + (g.c * g.c) * (u * u) := by
      rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg, add_mul, neg_mul]
      have t1 : g.a * (g.c * u) = g.a * g.c * u := (mul_assoc g.a g.c u).symm
      have t2 : g.c * u * g.a = g.a * g.c * u := by rw [mul_comm (g.c * u) g.a, ← mul_assoc]
      have t3 : g.c * u * (g.c * u) = g.c * g.c * (u * u) := by
        rw [mul_assoc g.c, mul_left_comm u g.c u, ← mul_assoc]
      rw [t1, t2, t3, add_assoc, add_assoc, add_assoc]
    have h2 : (g.d * u - g.b) * (g.a - g.c * u) =
        -(g.a * g.b) + (g.a * g.d + g.b * g.c) * u + -(g.c * g.d) * (u * u) := by
      rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg, add_mul, neg_mul]
      have s1 : g.d * u * g.a = g.a * g.d * u := by rw [mul_comm (g.d * u) g.a, ← mul_assoc]
      have s2 : g.d * u * (g.c * u) = g.c * g.d * (u * u) := by
        rw [mul_assoc g.d, mul_left_comm u g.c u, ← mul_assoc g.d g.c, mul_comm g.d g.c]
      have s3 : g.b * g.a = g.a * g.b := mul_comm g.b g.a
      have s4 : g.b * (g.c * u) = g.b * g.c * u := (mul_assoc g.b g.c u).symm
      rw [s1, s2, s3, s4]
      have hr : ∀ p q r s : K, p + q + (r + s) = r + (p + s) + q := by
        intro p q r s
        simp only [add_assoc]
        rw [add_left_comm q r, add_left_comm p r, add_comm q s]
      exact hr _ _ _ _
    have h3 : (g.d * u - g.b) * (g.d * u - g.b) =
        g.b * g.b + (-(g.b * g.d) + -(g.b * g.d)) * u + (g.d * g.d) * (u * u) := by
      rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add, neg_neg, add_mul, neg_mul]
      have s1 : g.d * u * (g.d * u) = g.d * g.d * (u * u) := by
        rw [mul_assoc g.d, mul_left_comm u g.d u, ← mul_assoc]
      have s2 : g.d * u * g.b = g.b * g.d * u := by rw [mul_comm (g.d * u) g.b, ← mul_assoc]
      have s3 : g.b * (g.d * u) = g.b * g.d * u := (mul_assoc g.b g.d u).symm
      rw [s1, s2, s3]
      have hr : ∀ p q r : K, p + q + (q + r) = r + (q + q) + p := by
        intro p q r
        simp only [add_assoc]
        rw [add_comm p, add_assoc, add_assoc, add_left_comm q r, add_left_comm q r]
      exact hr _ _ _
    rw [h1, h2, h3]
    have hsum : ∀ x1 y1 z1 x2 y2 z2 x3 y3 z3 : K,
        (x1 + y1 + z1) + (x2 + y2 + z2) + (x3 + y3 + z3) =
        (x1 + x2 + x3) + (y1 + y2 + y3) + (z1 + z2 + z3) := by
      intro x1 y1 z1 x2 y2 z2 x3 y3 z3
      have h23 : ∀ a1 b1 a2 b2 : K, (a1 + b1) + (a2 + b2) = (a1 + a2) + (b1 + b2) := by
        intro a1 b1 a2 b2
        rw [add_assoc, add_left_comm b1 a2, ← add_assoc]
      rw [h23 (x1 + y1) z1 (x2 + y2) z2, h23 x1 y1 x2 y2,
          h23 ((x1 + x2) + (y1 + y2)) (z1 + z2) (x3 + y3) z3,
          h23 (x1 + x2) (y1 + y2) x3 y3]
    have eA : α * (g.a * g.a) - β * (g.a * g.b) + γ * (g.b * g.b) =
        α * (g.a * g.a) + β * -(g.a * g.b) + γ * (g.b * g.b) := by
      rw [mul_neg, sub_eq_add_neg]
    have eB : (-(α * (g.a * g.c) + α * (g.a * g.c)) + β * (g.a * g.d + g.b * g.c) -
              (γ * (g.b * g.d) + γ * (g.b * g.d))) * u =
        α * ((-(g.a * g.c) + -(g.a * g.c)) * u) + β * ((g.a * g.d + g.b * g.c) * u) +
        γ * ((-(g.b * g.d) + -(g.b * g.d)) * u) := by
      rw [sub_eq_add_neg, add_mul, add_mul, neg_mul, neg_mul,
          ← mul_add α, ← mul_add γ, mul_assoc α, mul_assoc β, mul_assoc γ,
          ← mul_neg α, ← mul_neg γ, ← neg_mul, ← neg_mul, neg_add, neg_add]
    have eC : (α * (g.c * g.c) - β * (g.c * g.d) + γ * (g.d * g.d)) * (u * u) =
        α * (g.c * g.c * (u * u)) + β * (-(g.c * g.d) * (u * u)) + γ * (g.d * g.d * (u * u)) := by
      rw [sub_eq_add_neg, add_mul, add_mul, neg_mul, mul_assoc α, mul_assoc β, mul_assoc γ, ← mul_neg β, ← neg_mul]
    rw [eA, eB, eC, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, ← hsum]
  refine ⟨α', β', γ', fun p => ?_⟩
  cases p with
  | none =>
    simp only [mobiusDeriv, mobiusAct, pgl2Eval]
    by_cases hgc : g.c = 0
    · have hga : g.a ≠ 0 := by intro ha; apply hD; simp [D, ha, hgc]
      have hgd : g.d ≠ 0 := by intro hd; apply hD; simp [D, hd, hgc]
      simp only [hgc, ↓reduceIte]
      have hD' : D = g.a * g.d := by simp [D, hgc]
      have hγ' : γ' = γ * (g.d * g.d) / (g.a * g.d) := by simp [γ', hgc, hD']
      rw [hγ', mul_zero, sub_zero, div_mul_eq_mul_div, mul_neg, neg_div]
      congr 1
      rw [mul_assoc g.a g.d, mul_div_mul_left _ _ hga,
          mul_comm γ (g.d * g.d), mul_assoc g.d g.d γ, mul_comm g.a g.d,
          mul_div_mul_left _ _ hgd, mul_comm g.d γ]
    · simp only [hgc, ↓reduceIte]
      rw [hpoly (g.a / g.c)]
      have hz1 : g.a - g.c * (g.a / g.c) = 0 := by rw [mul_div_cancel₀ _ hgc, sub_self]
      have hz2 : g.d * (g.a / g.c) - g.b = D / g.c := by
        rw [mul_div_assoc', sub_div, mul_div_cancel_right₀ _ hgc, mul_comm g.d g.a]
      rw [hz1, hz2]
      simp only [mul_zero, zero_add]
      rw [div_mul_div_comm, mul_div_assoc', div_div, div_mul_eq_mul_div, mul_neg, neg_mul, neg_neg]
      have h1 : γ * (D * D) / (g.c * g.c * D) = D * γ / (g.c * g.c) := by
        rw [mul_comm (g.c * g.c) D, ← mul_assoc γ D D, mul_comm (γ * D) D,
            mul_div_mul_left _ _ hD, mul_comm γ D]
      exact h1.symm
  | some z =>
    simp only [mobiusDeriv, mobiusAct, pgl2Eval]
    by_cases hcz : g.c * z + g.d = 0
    · have hgd : g.d = -(g.c * z) := eq_neg_of_add_eq_zero_right hcz
      simp only [hcz, ↓reduceIte]
      dsimp only [γ']
      have hnum : α * (g.c * g.c) - β * (g.c * g.d) + γ * (g.d * g.d) =
          (g.c * g.c) * (α + β * z + γ * (z * z)) := by
        rw [hgd, mul_neg, mul_neg, sub_neg_eq_add, neg_mul_neg, mul_add, mul_add]
        have s1 : α * (g.c * g.c) = g.c * g.c * α := mul_comm _ _
        have s2 : β * (g.c * (g.c * z)) = g.c * g.c * (β * z) := by
          rw [← mul_assoc g.c g.c z, mul_left_comm β (g.c * g.c) z]
        have s3 : γ * (g.c * z * (g.c * z)) = g.c * g.c * (γ * (z * z)) := by
          rw [mul_assoc g.c z, mul_left_comm z g.c z, ← mul_assoc g.c g.c, mul_left_comm γ (g.c * g.c)]
        rw [s1, s2, s3]
      rw [hnum, neg_div, neg_mul, div_mul_eq_mul_div]
    · simp only [hcz, ↓reduceIte]
      rw [hpoly ((g.a * z + g.b) / (g.c * z + g.d))]
      have h1 : g.a - g.c * ((g.a * z + g.b) / (g.c * z + g.d)) = D / (g.c * z + g.d) := by
        have e : g.a * (g.c * z + g.d) - g.c * (g.a * z + g.b) = D := by
          dsimp only [D]
          rw [mul_add, mul_add, mul_left_comm g.c g.a z, mul_comm g.c g.b,
              sub_eq_add_neg, sub_eq_add_neg, neg_add,
              add_comm (g.a * (g.c * z)), add_assoc, add_neg_cancel_left]
        rw [mul_div_assoc', ← e, sub_div, mul_div_cancel_right₀ _ hcz]
      have h2 : g.d * ((g.a * z + g.b) / (g.c * z + g.d)) - g.b = (D * z) / (g.c * z + g.d) := by
        have e : g.d * (g.a * z + g.b) - g.b * (g.c * z + g.d) = D * z := by
          dsimp only [D]
          rw [mul_add, mul_add, sub_mul, mul_comm g.d g.b, mul_left_comm g.d g.a z,
              mul_assoc g.a g.d z, mul_assoc g.b g.c z,
              sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc,
              add_comm (g.b * g.d), add_assoc (-(g.b * (g.c * z))),
              add_comm (-(g.b * g.d)), add_neg_cancel, add_zero]
        rw [mul_div_assoc', ← e, sub_div, mul_div_cancel_right₀ _ hcz]
      rw [h1, h2]
      have hden_sq : ∀ x y : K, x / (g.c * z + g.d) * (y / (g.c * z + g.d)) =
          (x * y) / ((g.c * z + g.d) * (g.c * z + g.d)) := fun x y => div_mul_div_comm x _ y _
      rw [hden_sq D D, hden_sq (D * z) D, hden_sq (D * z) (D * z),
          mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, div_div]
      have hnum : α * (D * D) + β * (D * z * D) + γ * (D * z * (D * z)) =
          (D * D) * (α + β * z + γ * (z * z)) := by
        rw [mul_add, mul_add]
        have s1 : α * (D * D) = D * D * α := mul_comm _ _
        have s2 : β * (D * z * D) = D * D * (β * z) := by
          rw [mul_right_comm D z D, mul_left_comm β (D * D) z]
        have s3 : γ * (D * z * (D * z)) = D * D * (γ * (z * z)) := by
          rw [mul_assoc D z, mul_left_comm z D z, ← mul_assoc D D, mul_left_comm γ (D * D)]
        rw [s1, s2, s3]
      rw [hnum, div_mul_eq_mul_div,
          mul_comm ((g.c * z + g.d) * (g.c * z + g.d)) D,
          mul_assoc D D, mul_div_mul_left _ _ hD]


/-! ## Section 2: Counting Helpers, Part 4a, Part 1c, Finite Trees, Part 1b & Part 4b -/

private lemma foldr_add_distrib {α : Type*} (f g : α → ℕ) (L : List α) :
    L.foldr (fun x acc => (f x + g x) + acc) 0 =
    L.foldr (fun x acc => f x + acc) 0 + L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    omega

private lemma foldr_add_zero {α : Type*} (L : List α) :
    L.foldr (fun _ acc => 0 + acc) 0 = 0 := by
  induction L with
  | nil => rfl
  | cons _ t ih => simp only [List.foldr_cons, ih]

private lemma foldr_add_const {α : Type*} (c : ℕ) (L : List α) :
    L.foldr (fun _ acc => c + acc) 0 = c * L.length := by
  induction L with
  | nil => simp
  | cons _ t ih =>
    simp only [List.foldr_cons, List.length_cons, ih, Nat.mul_succ]
    omega

private lemma foldr_add_congr {α : Type*} {f g : α → ℕ} {L : List α}
    (h : ∀ x ∈ L, f x = g x) :
    L.foldr (fun x acc => f x + acc) 0 = L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma foldr_add_le {α : Type*} {f g : α → ℕ} {L : List α}
    (h : ∀ x ∈ L, f x ≤ g x) :
    L.foldr (fun x acc => f x + acc) 0 ≤ L.foldr (fun x acc => g x + acc) 0 := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.foldr_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private lemma foldr_indicator_eq_one {m : ℕ} (y : Fin m) :
    (List.finRange m).foldr (fun v acc => (if y = v then 1 else 0) + acc) 0 = 1 := by
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      L.foldr (fun v acc => (if y = v then 1 else 0) + acc) 0 = if y ∈ L then 1 else 0 := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.foldr_cons, ih hnd.2, List.mem_cons]
      by_cases hya : y = a
      · subst hya
        simp [hnd.1]
      · simp [hya]
  rw [hgen (List.finRange m) (List.nodup_finRange m)]
  simp [List.mem_finRange]

private lemma foldr_countP_map {k m : ℕ} (f : Fin k → Fin m) :
    (List.finRange m).foldr
      (fun v acc => (List.finRange k).countP (fun i => decide (f i = v)) + acc) 0 = k := by
  have hgen : ∀ (L : List (Fin k)),
      (List.finRange m).foldr
        (fun v acc => L.countP (fun i => decide (f i = v)) + acc) 0 = L.length := by
    intro L
    induction L with
    | nil =>
      simp only [List.countP_nil, List.length_nil]
      exact foldr_add_zero _
    | cons a t ih =>
      have hstep : ∀ v : Fin m,
          (a :: t).countP (fun i => decide (f i = v)) =
          (if f a = v then 1 else 0) + t.countP (fun i => decide (f i = v)) := by
        intro v
        simp only [List.countP_cons]
        by_cases h : f a = v
        · simp [h]; omega
        · simp [h]
      rw [foldr_add_congr (fun v _ => hstep v), foldr_add_distrib,
          foldr_indicator_eq_one (f a), ih]
      simp [Nat.add_comm]
  rw [hgen (List.finRange k), List.length_finRange]

private lemma foldr_countP_sub {k m : ℕ} (P : Fin k → Bool) (f : Fin k → Fin m) :
    (List.finRange m).foldr
      (fun v acc => (List.finRange k).countP (fun i => P i && decide (f i = v)) + acc) 0 =
    (List.finRange k).countP P := by
  have hgen : ∀ (L : List (Fin k)),
      (List.finRange m).foldr
        (fun v acc => L.countP (fun i => P i && decide (f i = v)) + acc) 0 = L.countP P := by
    intro L
    induction L with
    | nil =>
      simp only [List.countP_nil]
      exact foldr_add_zero _
    | cons a t ih =>
      cases hPa : P a with
      | false =>
        have hstep : ∀ v : Fin m,
            (a :: t).countP (fun i => P i && decide (f i = v)) =
            t.countP (fun i => P i && decide (f i = v)) := by
          intro v; simp [hPa]
        rw [foldr_add_congr (fun v _ => hstep v), ih]
        simp [hPa]
      | true =>
        have hstep : ∀ v : Fin m,
            (a :: t).countP (fun i => P i && decide (f i = v)) =
            (if f a = v then 1 else 0) + t.countP (fun i => P i && decide (f i = v)) := by
          intro v
          simp only [List.countP_cons, hPa, Bool.true_and]
          by_cases h : f a = v
          · simp [h]; omega
          · simp [h]
        rw [foldr_add_congr (fun v _ => hstep v), foldr_add_distrib,
            foldr_indicator_eq_one (f a), ih]
        simp [hPa, Nat.add_comm]
  exact hgen (List.finRange k)

private lemma nodup_map_on {α β : Type*} {f : α → β} {xs : List α} (hnd : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hfb⟩
    have hab := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    exact hnd.1 (hab ▸ hb)

private lemma countP_finRange_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : Fin m → Bool) :
    (List.finRange m).countP (fun i => P (σ i)) = (List.finRange m).countP P := by
  have hperm : ((List.finRange m).map σ).Perm (List.finRange m) := by
    have hnd : ((List.finRange m).map σ).Nodup :=
      nodup_map_on (List.nodup_finRange m) (fun _ _ _ _ h => σ.injective h)
    exact (List.perm_ext_iff_of_nodup hnd (List.nodup_finRange m)).2 (fun x => by
      simp only [List.mem_map, List.mem_finRange, iff_true]
      exact ⟨σ.symm x, trivial, σ.apply_symm_apply x⟩)
  have hcm : ((List.finRange m).map σ).countP P = (List.finRange m).countP (fun i => P (σ i)) :=
    List.countP_map ..
  rw [← hcm, hperm.countP_eq]

private lemma countP_eq_of_iff {α : Type*} {L : List α} {p q : α → Bool}
    (h : ∀ x ∈ L, p x = q x) : L.countP p = L.countP q := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, h a (List.mem_cons_self ..),
               ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma countP_sub_one {m : ℕ} (P : Fin m → Bool) (x0 : Fin m) (hx0 : P x0 = true) :
    (List.finRange m).countP (fun x => P x && decide (x ≠ x0)) + 1 =
    (List.finRange m).countP P := by
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      L.countP (fun x => P x && decide (x ≠ x0)) + (if x0 ∈ L then 1 else 0) = L.countP P := by
    intro L hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have iht := ih hnd.2
      simp only [List.countP_cons, List.mem_cons]
      by_cases ha : a = x0
      · subst ha
        simp [hx0, hnd.1] at iht ⊢
        omega
      · have hne : x0 ≠ a := fun h => ha h.symm
        have hdec : decide (a ≠ x0) = true := by simp [ha]
        simp only [hdec, Bool.and_true, hne, false_or]
        cases hPa : P a <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have h := hgen (List.finRange m) (List.nodup_finRange m)
  simp only [List.mem_finRange, ↓reduceIte] at h
  exact h

private lemma exists_unique_of_countP_eq_one {m : ℕ} (P : Fin m → Bool)
    (h : (List.finRange m).countP P = 1) :
    ∃ x0 : Fin m, P x0 = true ∧ ∀ x : Fin m, P x = true → x = x0 := by
  have hpos : 0 < (List.finRange m).countP P := by omega
  rw [List.countP_pos_iff] at hpos
  rcases hpos with ⟨x0, _, hx0⟩
  refine ⟨x0, hx0, fun x hx => ?_⟩
  by_contra hne
  have hsub := countP_sub_one P x0 hx0
  have hpos2 : 0 < (List.finRange m).countP (fun y => P y && decide (y ≠ x0)) := by
    rw [List.countP_pos_iff]
    exact ⟨x, List.mem_finRange x, by simp [hx, hne]⟩
  omega

private lemma exists_mem_of_countP_pos {m : ℕ} {P : Fin m → Bool}
    (h : 0 < (List.finRange m).countP P) : ∃ x : Fin m, P x = true := by
  rw [List.countP_pos_iff] at h
  rcases h with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

private lemma countP_eq_zero_of_forall {m : ℕ} {P : Fin m → Bool}
    (h : ∀ x : Fin m, P x = false) : (List.finRange m).countP P = 0 := by
  rw [List.countP_eq_zero]
  intro x _
  simp [h x]

private lemma countP_le_of_imp {m : ℕ} {P Q : Fin m → Bool}
    (h : ∀ x : Fin m, P x = true → Q x = true) :
    (List.finRange m).countP P ≤ (List.finRange m).countP Q := by
  have hgen : ∀ (L : List (Fin m)), L.countP P ≤ L.countP Q := by
    intro L
    induction L with
    | nil => exact Nat.le_refl 0
    | cons a t ih =>
      simp only [List.countP_cons]
      cases hPa : P a with
      | false => simp; omega
      | true =>
        have hQa := h a hPa
        simp [hQa]; omega
  exact hgen (List.finRange m)

private lemma countP_disjoint_add {m : ℕ} (P Q : Fin m → Bool)
    (hdisj : ∀ x : Fin m, ¬ (P x = true ∧ Q x = true)) :
    (List.finRange m).countP (fun x => P x || Q x) =
    (List.finRange m).countP P + (List.finRange m).countP Q := by
  have hgen : ∀ (L : List (Fin m)),
      L.countP (fun x => P x || Q x) = L.countP P + L.countP Q := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, ih]
      cases hPa : P a <;> cases hQa : Q a
      · simp
      · simp; omega
      · simp; omega
      · exact False.elim (hdisj a ⟨hPa, hQa⟩)
  exact hgen (List.finRange m)

/-- **Part 4a**: Euler / dimension formula for every stable `n`-pointed genus-0 curve (`n ≥ 3`). -/
private theorem part4a_proved {K : Type u} [Field K] [DecidableEq K]
    (n : ℕ) (C : StableCurve K n) (hn : 3 ≤ n) :
    (List.finRange (C.numEdges + 1)).foldr (fun v acc => (compValence C v - 3) + acc) 0 +
      C.numEdges = n - 3 := by
  have hsum_val :
      (List.finRange (C.numEdges + 1)).foldr (fun v acc => compValence C v + acc) 0 =
      n + C.numEdges + C.numEdges := by
    unfold compValence
    rw [foldr_add_distrib, foldr_add_distrib,
        foldr_countP_map C.markVert, foldr_countP_map C.end0, foldr_countP_map C.end1]
  have hsplit :
      (List.finRange (C.numEdges + 1)).foldr (fun v acc => (compValence C v - 3) + acc) 0 +
      3 * (C.numEdges + 1) =
      (List.finRange (C.numEdges + 1)).foldr (fun v acc => compValence C v + acc) 0 := by
    have hconst : (List.finRange (C.numEdges + 1)).foldr (fun _ acc => 3 + acc) 0 =
        3 * (C.numEdges + 1) := by
      rw [foldr_add_const, List.length_finRange]
    rw [← hconst, ← foldr_add_distrib]
    exact foldr_add_congr (fun v _ => by
      have hv : 3 ≤ compValence C v := C.stable v
      omega)
  omega

/-- **Part 1c (first half)**: No nontrivial smooth isotropy element fixes 3 distinct markings. -/
private theorem part1c_fix3_proved {K : Type u} [Field K] [DecidableEq K]
    (n : ℕ) (p : SmoothConfig K n) (σ : Equiv.Perm (Fin n))
    (hσ : InSmoothIsotropy p σ)
    (hfix : ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ σ i = i ∧ σ j = j ∧ σ k = k) :
    σ = Equiv.refl (Fin n) := by
  rcases hσ with ⟨g, hg⟩
  rcases hfix with ⟨i, j, k, hij, hik, hjk, hsi, hsj, hsk⟩
  have h1 : mobiusAct g (p.pts i) = p.pts i := by rw [hg i, hsi]
  have h2 : mobiusAct g (p.pts j) = p.pts j := by rw [hg j, hsj]
  have h3 : mobiusAct g (p.pts k) = p.pts k := by rw [hg k, hsk]
  have heq : MobiusEquiv mobiusId g :=
    mobius_fix_three_pts (p.pts i) (p.pts j) (p.pts k)
      (fun h => hij (p.inj h)) (fun h => hik (p.inj h)) (fun h => hjk (p.inj h)) h1 h2 h3
  exact Equiv.ext fun x => p.inj (by rw [← hg x, ← mobiusAct_congr heq, mobiusAct_id]; rfl)

/-- **Part 1c (second half)**: For `n ≥ 5`, no transposition lies in `InSmoothIsotropy p`. -/
private theorem part1c_swap_proved {K : Type u} [Field K] [DecidableEq K]
    (n : ℕ) (hn : 5 ≤ n) (p : SmoothConfig K n) (i j : Fin n) (hij : i ≠ j) :
    ¬ InSmoothIsotropy p (Equiv.swap i j) := by
  intro hswap
  let L := (List.finRange n).filter (fun x => decide (x ≠ i) && decide (x ≠ j))
  have hlen : 3 ≤ L.length := by
    have hcount : L.length = (List.finRange n).countP (fun x => decide (x ≠ i) && decide (x ≠ j)) := by
      simp [L, List.countP_eq_length_filter]
    have h1 := countP_sub_one (fun _ : Fin n => true) i rfl
    have h2 := countP_sub_one (fun x : Fin n => true && decide (x ≠ i)) j (by simp [hij.symm])
    have hall : (List.finRange n).countP (fun _ : Fin n => true) = n := by simp
    have hcongr : (List.finRange n).countP (fun x => (true && decide (x ≠ i)) && decide (x ≠ j)) =
        (List.finRange n).countP (fun x => decide (x ≠ i) && decide (x ≠ j)) :=
      countP_eq_of_iff (fun x _ => by simp)
    omega
  have hnd : L.Nodup := (List.nodup_finRange n).filter _
  match hL : L with
  | a :: b :: c :: _ =>
    rw [List.nodup_cons] at hnd
    have hab : a ≠ b := fun h => hnd.1 (by simp [h])
    have hac : a ≠ c := fun h => hnd.1 (by simp [h])
    have hnd2 := hnd.2
    rw [List.nodup_cons] at hnd2
    have hbc : b ≠ c := fun h => hnd2.1 (by simp [h])
    have hmem : ∀ x ∈ L, x ≠ i ∧ x ≠ j := by
      intro x hx
      simp only [L, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact hx.2
    have ha := hmem a (by rw [hL]; simp)
    have hb := hmem b (by rw [hL]; simp)
    have hc := hmem c (by rw [hL]; simp)
    have hid : Equiv.swap i j = Equiv.refl (Fin n) :=
      part1c_fix3_proved n p (Equiv.swap i j) hswap
        ⟨a, b, c, hab, hac, hbc,
         Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
         Equiv.swap_apply_of_ne_of_ne hb.1 hb.2,
         Equiv.swap_apply_of_ne_of_ne hc.1 hc.2⟩
    have hji : Equiv.swap i j i = i := by rw [hid]; rfl
    rw [Equiv.swap_apply_left] at hji
    exact hij hji.symm
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen

/-! ### Finite-Tree Combinatorics (Leaf-Peeling for Part 1b & Part 4b) -/

/-- A walk of edges in an edge subset `E : Fin m → Bool` from `u` to `v`. -/
private inductive SubWalk {m : ℕ} (end0 end1 : Fin m → Fin (m + 1)) (E : Fin m → Bool) :
    Fin (m + 1) → Fin (m + 1) → List (Fin m) → Prop
  | nil (u : Fin (m + 1)) : SubWalk end0 end1 E u u []
  | cons {u v w : Fin (m + 1)} {e : Fin m} {es : List (Fin m)} :
      E e = true →
      ((end0 e = u ∧ end1 e = v) ∨ (end0 e = v ∧ end1 e = u)) →
      SubWalk end0 end1 E v w es →
      SubWalk end0 end1 E u w (e :: es)

private lemma subWalk_append {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)} {E : Fin m → Bool}
    {u v w : Fin (m + 1)} {p q : List (Fin m)}
    (hp : SubWalk end0 end1 E u v p) (hq : SubWalk end0 end1 E v w q) :
    SubWalk end0 end1 E u w (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons he hadj _ ih => exact SubWalk.cons he hadj (ih hq)

private lemma dualReach_to_subWalk {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    {u v : Fin (m + 1)} (h : DualReach end0 end1 u v) :
    ∃ p : List (Fin m), SubWalk end0 end1 (fun _ => true) u v p := by
  induction h with
  | refl => exact ⟨[], SubWalk.nil _⟩
  | step _ hadj ih =>
    rcases ih with ⟨p, hp⟩
    rcases hadj with ⟨e, he⟩
    exact ⟨p ++ [e], subWalk_append hp (SubWalk.cons rfl he (SubWalk.nil _))⟩

/-- Degree of vertex `v` in edge subset `E`. -/
private def subDeg {m : ℕ} (end0 end1 : Fin m → Fin (m + 1)) (E : Fin m → Bool)
    (v : Fin (m + 1)) : ℕ :=
  (List.finRange m).countP (fun e => E e && decide (end0 e = v)) +
  (List.finRange m).countP (fun e => E e && decide (end1 e = v))

/-- A connected subgraph `(V, E)` with `|V| = |E| + 1` (a finite subtree). -/
private structure SubTree {m : ℕ} (end0 end1 : Fin m → Fin (m + 1)) where
  V : Fin (m + 1) → Bool
  E : Fin m → Bool
  edge_in_V : ∀ e : Fin m, E e = true → V (end0 e) = true ∧ V (end1 e) = true
  no_loop : ∀ e : Fin m, E e = true → end0 e ≠ end1 e
  conn : ∀ u v : Fin (m + 1), V u = true → V v = true →
    ∃ p : List (Fin m), SubWalk end0 end1 E u v p
  card_eq : (List.finRange (m + 1)).countP V = (List.finRange m).countP E + 1

private lemma subDeg_zero_outside {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    (T : SubTree end0 end1) (v : Fin (m + 1)) (hv : T.V v = false) :
    subDeg end0 end1 T.E v = 0 := by
  unfold subDeg
  have h0 : (List.finRange m).countP (fun e => T.E e && decide (end0 e = v)) = 0 := by
    apply countP_eq_zero_of_forall
    intro e
    cases hEe : T.E e with
    | false => simp
    | true =>
      have hne : end0 e ≠ v := by
        intro heq
        have hV := (T.edge_in_V e hEe).1
        rw [heq, hv] at hV
        exact Bool.false_ne_true hV
      simp [hne]
  have h1 : (List.finRange m).countP (fun e => T.E e && decide (end1 e = v)) = 0 := by
    apply countP_eq_zero_of_forall
    intro e
    cases hEe : T.E e with
    | false => simp
    | true =>
      have hne : end1 e ≠ v := by
        intro heq
        have hV := (T.edge_in_V e hEe).2
        rw [heq, hv] at hV
        exact Bool.false_ne_true hV
      simp [hne]
  omega

private lemma sum_subDeg {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)} (T : SubTree end0 end1) :
    (List.finRange (m + 1)).foldr (fun v acc => subDeg end0 end1 T.E v + acc) 0 =
    2 * (List.finRange m).countP T.E := by
  unfold subDeg
  rw [foldr_add_distrib, foldr_countP_sub T.E end0, foldr_countP_sub T.E end1]
  omega

private lemma subDeg_pos_of_edges_pos {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    (T : SubTree end0 end1) (hE : 0 < (List.finRange m).countP T.E)
    (v : Fin (m + 1)) (hv : T.V v = true) :
    1 ≤ subDeg end0 end1 T.E v := by
  have hV2 : 2 ≤ (List.finRange (m + 1)).countP T.V := by have := T.card_eq; omega
  have hsub := countP_sub_one T.V v hv
  have hpos : 0 < (List.finRange (m + 1)).countP (fun x => T.V x && decide (x ≠ v)) := by omega
  rcases exists_mem_of_countP_pos hpos with ⟨w, hw⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases T.conn v w hv hw.1 with ⟨p, hp⟩
  cases hp with
  | nil _ => exact False.elim (hw.2 rfl)
  | @cons _ u _ e _ hEe hadj _ =>
    unfold subDeg
    rcases hadj with ⟨h0, _⟩ | ⟨_, h1⟩
    · have hpos0 : 0 < (List.finRange m).countP (fun f => T.E f && decide (end0 f = v)) := by
        rw [List.countP_pos_iff]
        exact ⟨e, List.mem_finRange e, by simp [hEe, h0]⟩
      omega
    · have hpos1 : 0 < (List.finRange m).countP (fun f => T.E f && decide (end1 f = v)) := by
        rw [List.countP_pos_iff]
        exact ⟨e, List.mem_finRange e, by simp [hEe, h1]⟩
      omega

private lemma exists_leaf {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    (T : SubTree end0 end1) (hE : 0 < (List.finRange m).countP T.E) :
    ∃ v : Fin (m + 1), T.V v = true ∧ subDeg end0 end1 T.E v = 1 := by
  by_contra hno
  have hge2 : ∀ v : Fin (m + 1), (if T.V v then 2 else 0) ≤ subDeg end0 end1 T.E v := by
    intro v
    cases hVv : T.V v with
    | false => simp
    | true =>
      have h1 := subDeg_pos_of_edges_pos T hE v hVv
      have hne1 : subDeg end0 end1 T.E v ≠ 1 := fun h => hno ⟨v, hVv, h⟩
      simp only [↓reduceIte]
      omega
  have hsum_le := foldr_add_le (L := List.finRange (m + 1)) (fun v _ => hge2 v)
  have hsum2 : (List.finRange (m + 1)).foldr (fun v acc => (if T.V v then 2 else 0) + acc) 0 =
      2 * (List.finRange (m + 1)).countP T.V := by
    have hgen : ∀ (L : List (Fin (m + 1))),
        L.foldr (fun v acc => (if T.V v then 2 else 0) + acc) 0 = 2 * L.countP T.V := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.foldr_cons, List.countP_cons, ih]
        cases T.V a
        · simp
        · simp; omega
    exact hgen (List.finRange (m + 1))
  rw [hsum2, sum_subDeg T, T.card_eq] at hsum_le
  omega

private lemma leaf_unique_edge {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    (T : SubTree end0 end1) (v : Fin (m + 1)) (hdeg : subDeg end0 end1 T.E v = 1) :
    ∃ e : Fin m, T.E e = true ∧ (end0 e = v ∨ end1 e = v) ∧
      ∀ f : Fin m, T.E f = true → (end0 f = v ∨ end1 f = v) → f = e := by
  unfold subDeg at hdeg
  by_cases h0 : (List.finRange m).countP (fun e => T.E e && decide (end0 e = v)) = 1
  · have h1 : (List.finRange m).countP (fun e => T.E e && decide (end1 e = v)) = 0 := by omega
    rcases exists_unique_of_countP_eq_one _ h0 with ⟨e, he, heuniq⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    refine ⟨e, he.1, Or.inl he.2, fun f hEf hinc => ?_⟩
    rcases hinc with hf0 | hf1
    · exact heuniq f (by simp [hEf, hf0])
    · have hpos : 0 < (List.finRange m).countP (fun e => T.E e && decide (end1 e = v)) := by
        rw [List.countP_pos_iff]
        exact ⟨f, List.mem_finRange f, by simp [hEf, hf1]⟩
      omega
  · have h0z : (List.finRange m).countP (fun e => T.E e && decide (end0 e = v)) = 0 := by omega
    have h1 : (List.finRange m).countP (fun e => T.E e && decide (end1 e = v)) = 1 := by omega
    rcases exists_unique_of_countP_eq_one _ h1 with ⟨e, he, heuniq⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    refine ⟨e, he.1, Or.inr he.2, fun f hEf hinc => ?_⟩
    rcases hinc with hf0 | hf1
    · have hpos : 0 < (List.finRange m).countP (fun e => T.E e && decide (end0 e = v)) := by
        rw [List.countP_pos_iff]
        exact ⟨f, List.mem_finRange f, by simp [hEf, hf0]⟩
      omega
    · exact heuniq f (by simp [hEf, hf1])

/-- Peeling a single leaf `v` and its unique incident edge `e` preserves `SubTree`. -/
private def peelLeaf {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    (T : SubTree end0 end1) (v : Fin (m + 1)) (hv : T.V v = true)
    (e : Fin m) (he : T.E e = true) (heInc : end0 e = v ∨ end1 e = v)
    (huniq : ∀ f : Fin m, T.E f = true → (end0 f = v ∨ end1 f = v) → f = e) :
    SubTree end0 end1 where
  V := fun x => T.V x && decide (x ≠ v)
  E := fun f => T.E f && decide (f ≠ e)
  edge_in_V := fun f hf => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
    have hV := T.edge_in_V f hf.1
    refine ⟨⟨hV.1, fun h0 => hf.2 (huniq f hf.1 (Or.inl h0))⟩,
            ⟨hV.2, fun h1 => hf.2 (huniq f hf.1 (Or.inr h1))⟩⟩
  no_loop := fun f hf => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    exact T.no_loop f hf.1
  conn := fun x y hx hy => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx hy
    have hremove : ∀ (k : ℕ) (x' y' : Fin (m + 1)) (p : List (Fin m)),
        p.length ≤ k → x' ≠ v → y' ≠ v → SubWalk end0 end1 T.E x' y' p →
        ∃ q : List (Fin m), SubWalk end0 end1 (fun f => T.E f && decide (f ≠ e)) x' y' q := by
      intro k
      induction k with
      | zero =>
        intro x' y' p hlen _ _ hp
        cases hp with
        | nil _ => exact ⟨[], SubWalk.nil _⟩
        | cons _ _ _ => simp at hlen
      | succ k ih =>
        intro x' y' p hlen hx' hy' hp
        cases hp with
        | nil _ => exact ⟨[], SubWalk.nil _⟩
        | @cons _ z _ f fs hEf hadj hrest =>
          by_cases hfe : f = e
          · rw [hfe] at hadj hEf
            have hz : z = v := by
              rcases heInc with he0 | he1 <;> rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
              · exact False.elim (hx' (h0.symm.trans he0))
              · exact h0.symm.trans he0
              · exact h1.symm.trans he1
              · exact False.elim (hx' (h1.symm.trans he1))
            cases hrest with
            | nil _ => exact False.elim (hy' hz)
            | @cons _ w _ f2 fs2 hEf2 hadj2 hrest2 =>
              have hf2 : f2 = e := by
                apply huniq f2 hEf2
                rcases hadj2 with ⟨h0, _⟩ | ⟨_, h1⟩
                · exact Or.inl (h0.trans hz)
                · exact Or.inr (h1.trans hz)
              rw [hf2] at hadj2
              have hwx : w = x' := by
                have hnl := T.no_loop e hEf
                rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hadj2 with ⟨k0, k1⟩ | ⟨k0, k1⟩
                · exact False.elim (hnl (h0.trans (hx' (h0.symm.trans (k0.trans hz))).elim))
                · rw [← k0, h0]
                · rw [← k1, h1]
                · exact False.elim (hnl (h0.trans k1.symm))
              rw [hwx] at hrest2
              exact ih x' y' fs2 (by simp at hlen; omega) hx' hy' hrest2
          · have hzv : z ≠ v := by
              intro hzv
              apply hfe
              apply huniq f hEf
              rcases hadj with ⟨_, h1⟩ | ⟨h0, _⟩
              · exact Or.inr (h1.trans hzv)
              · exact Or.inl (h0.trans hzv)
            rcases ih z y' fs (by simp at hlen; omega) hzv hy' hrest with ⟨q, hq⟩
            exact ⟨f :: q, SubWalk.cons (by simp [hEf, hfe]) hadj hq⟩
    rcases T.conn x y hx.1 hy.1 with ⟨p, hp⟩
    exact hremove p.length x y p (Nat.le_refl _) hx.2 hy.2 hp
  card_eq := by
    have hV := countP_sub_one T.V v hv
    have hE := countP_sub_one T.E e he
    have hc := T.card_eq
    omega

/-- Inverse of an automorphism of a stable curve `C`. -/
private def stableCurveAutInv {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    {C : StableCurve K n} (φ : StableCurveAut C) : StableCurveAut C where
  perm := φ.perm.symm
  vertPerm := φ.vertPerm.symm
  edgePerm := φ.edgePerm.symm
  edgeFlip := fun e => φ.edgeFlip (φ.edgePerm.symm e)
  compMap := fun v => mobiusInv (φ.compMap (φ.vertPerm.symm v))
  mark_vert_compat := fun i => by
    apply φ.vertPerm.injective
    rw [φ.vertPerm.apply_symm_apply, ← φ.mark_vert_compat, φ.perm.apply_symm_apply]
  mark_pos_compat := fun i => by
    have hv : φ.vertPerm.symm (C.markVert i) = C.markVert (φ.perm.symm i) := by
      apply φ.vertPerm.injective
      rw [φ.vertPerm.apply_symm_apply, ← φ.mark_vert_compat, φ.perm.apply_symm_apply]
    rw [hv]
    have h := φ.mark_pos_compat (φ.perm.symm i)
    rw [φ.perm.apply_symm_apply] at h
    rw [← h, mobiusAct_inv_left]
  edge_compat := fun e => by
    have hφ := φ.edge_compat (φ.edgePerm.symm e)
    rw [φ.edgePerm.apply_symm_apply] at hφ
    cases hfe : φ.edgeFlip (φ.edgePerm.symm e) with
    | false =>
      simp only [hfe] at hφ ⊢
      rcases hφ with ⟨h1, h2, h3, h4⟩
      have hv0 : φ.vertPerm.symm (C.end0 e) = C.end0 (φ.edgePerm.symm e) := by
        rw [h1, φ.vertPerm.symm_apply_apply]
      have hv1 : φ.vertPerm.symm (C.end1 e) = C.end1 (φ.edgePerm.symm e) := by
        rw [h2, φ.vertPerm.symm_apply_apply]
      refine ⟨hv0.symm, hv1.symm, ?_, ?_⟩
      · rw [hv0, ← h3, mobiusAct_inv_left]
      · rw [hv1, ← h4, mobiusAct_inv_left]
    | true =>
      simp only [hfe] at hφ ⊢
      rcases hφ with ⟨h1, h2, h3, h4⟩
      have hv0 : φ.vertPerm.symm (C.end0 e) = C.end1 (φ.edgePerm.symm e) := by
        rw [h1, φ.vertPerm.symm_apply_apply]
      have hv1 : φ.vertPerm.symm (C.end1 e) = C.end0 (φ.edgePerm.symm e) := by
        rw [h2, φ.vertPerm.symm_apply_apply]
      refine ⟨hv1.symm, hv0.symm, ?_, ?_⟩
      · rw [hv0, ← h4, mobiusAct_inv_left]
      · rw [hv1, ← h3, mobiusAct_inv_left]

/-- Every vertex of a stable curve `C` has at least 3 pairwise distinct special points. -/
private lemma stableCurve_three_special_pts {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (C : StableCurve K n) (v : Fin (C.numEdges + 1)) (g : Mobius K)
    (hmark : ∀ i : Fin n, C.markVert i = v → mobiusAct g (C.markPos i) = C.markPos i)
    (hnode0 : ∀ e : Fin C.numEdges, C.end0 e = v → mobiusAct g (C.nodePos0 e) = C.nodePos0 e)
    (hnode1 : ∀ e : Fin C.numEdges, C.end1 e = v → mobiusAct g (C.nodePos1 e) = C.nodePos1 e) :
    MobiusEquiv g mobiusId := by
  let L1 := ((List.finRange n).filter (fun i => decide (C.markVert i = v))).map C.markPos
  let L2 := ((List.finRange C.numEdges).filter (fun e => decide (C.end0 e = v))).map C.nodePos0
  let L3 := ((List.finRange C.numEdges).filter (fun e => decide (C.end1 e = v))).map C.nodePos1
  let L := L1 ++ L2 ++ L3
  have hlen : 3 ≤ L.length := by
    have h1 : L1.length = (List.finRange n).countP (fun i => decide (C.markVert i = v)) := by
      simp [L1, List.countP_eq_length_filter]
    have h2 : L2.length = (List.finRange C.numEdges).countP (fun e => decide (C.end0 e = v)) := by
      simp [L2, List.countP_eq_length_filter]
    have h3 : L3.length = (List.finRange C.numEdges).countP (fun e => decide (C.end1 e = v)) := by
      simp [L3, List.countP_eq_length_filter]
    have hst := C.stable v
    simp only [L, List.length_append, h1, h2, h3]
    omega
  have hnd1 : L1.Nodup := nodup_map_on (xs := (List.finRange n).filter (fun i => decide (C.markVert i = v)))
    ((List.nodup_finRange n).filter _) (fun i hi j hj hij => by
      simp only [List.mem_filter, decide_eq_true_eq] at hi hj
      exact C.mark_disj i j (hi.2.trans hj.2.symm) hij)
  have hnd2 : L2.Nodup := nodup_map_on (xs := (List.finRange C.numEdges).filter (fun e => decide (C.end0 e = v)))
    ((List.nodup_finRange C.numEdges).filter _) (fun e1 h1 e2 h2 heq => by
      simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
      exact C.node0_disj e1 e2 (h1.2.trans h2.2.symm) heq)
  have hnd3 : L3.Nodup := nodup_map_on (xs := (List.finRange C.numEdges).filter (fun e => decide (C.end1 e = v)))
    ((List.nodup_finRange C.numEdges).filter _) (fun e1 h1 e2 h2 heq => by
      simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
      exact C.node1_disj e1 e2 (h1.2.trans h2.2.symm) heq)
  have hdisj12 : ∀ x ∈ L1, x ∉ L2 := by
    intro x hx1 hx2
    simp only [L1, L2, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx1 hx2
    rcases hx1 with ⟨i, ⟨_, hvi⟩, rfl⟩
    rcases hx2 with ⟨e, ⟨_, hve⟩, heq⟩
    exact C.mark_node0_disj i e (hvi.trans hve.symm) heq.symm
  have hdisj13 : ∀ x ∈ L1, x ∉ L3 := by
    intro x hx1 hx3
    simp only [L1, L3, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx1 hx3
    rcases hx1 with ⟨i, ⟨_, hvi⟩, rfl⟩
    rcases hx3 with ⟨e, ⟨_, hve⟩, heq⟩
    exact C.mark_node1_disj i e (hvi.trans hve.symm) heq.symm
  have hdisj23 : ∀ x ∈ L2, x ∉ L3 := by
    intro x hx2 hx3
    simp only [L2, L3, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx2 hx3
    rcases hx2 with ⟨e1, ⟨_, hv1⟩, rfl⟩
    rcases hx3 with ⟨e2, ⟨_, hv2⟩, heq⟩
    exact C.node01_disj e1 e2 (hv1.trans hv2.symm) heq.symm
  have hnd12 : (L1 ++ L2).Nodup := List.nodup_append.2 ⟨hnd1, hnd2, fun x hx1 y hx2 hxy =>
    hdisj12 x hx1 (hxy ▸ hx2)⟩
  have hnd : L.Nodup := List.nodup_append.2 ⟨hnd12, hnd3, fun x hx12 y hx3 hxy => by
    rw [List.mem_append] at hx12
    rcases hx12 with hx1 | hx2
    · exact hdisj13 x hx1 (hxy ▸ hx3)
    · exact hdisj23 x hx2 (hxy ▸ hx3)⟩
  have hfix : ∀ x ∈ L, mobiusAct g x = x := by
    intro x hx
    simp only [L, List.mem_append] at hx
    rcases hx with (hx1 | hx2) | hx3
    · simp only [L1, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx1
      rcases hx1 with ⟨i, ⟨_, hvi⟩, rfl⟩; exact hmark i hvi
    · simp only [L2, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx2
      rcases hx2 with ⟨e, ⟨_, hve⟩, rfl⟩; exact hnode0 e hve
    · simp only [L3, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx3
      rcases hx3 with ⟨e, ⟨_, hve⟩, rfl⟩; exact hnode1 e hve
  match hL : L with
  | p0 :: p1 :: p2 :: _ =>
    rw [List.nodup_cons] at hnd
    have h01 : p0 ≠ p1 := fun h => hnd.1 (by simp [h])
    have h02 : p0 ≠ p2 := fun h => hnd.1 (by simp [h])
    have hnd' := hnd.2
    rw [List.nodup_cons] at hnd'
    have h12 : p1 ≠ p2 := fun h => hnd'.1 (by simp [h])
    exact mobiusEquiv_symm (mobius_fix_three_pts p0 p1 p2 h01 h02 h12
      (hfix p0 (by simp)) (hfix p1 (by simp)) (hfix p2 (by simp)))
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen

/-- An automorphism of `C` with `φ.perm = id` is equivalent to `stableCurveAutId C`. -/
private theorem part1b_id_proved {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (C : StableCurve K n) (φ : StableCurveAut C) (hperm : φ.perm = Equiv.refl (Fin n)) :
    StableCurveAutEquiv φ (stableCurveAutId C) := by
  -- Induction on the number of edges of a φ-invariant subtree with the Leaf-Fix Property
  have hind : ∀ (k : ℕ) (T : SubTree C.end0 C.end1),
      (List.finRange C.numEdges).countP T.E = k →
      (∀ v : Fin (C.numEdges + 1), T.V (φ.vertPerm v) = T.V v) →
      (∀ e : Fin C.numEdges, T.E (φ.edgePerm e) = T.E e) →
      (∀ v : Fin (C.numEdges + 1), T.V v = true → subDeg C.end0 C.end1 T.E v ≤ 1 →
        φ.vertPerm v = v) →
      (∀ v : Fin (C.numEdges + 1), T.V v = true → φ.vertPerm v = v) ∧
      (∀ e : Fin C.numEdges, T.E e = true → φ.edgePerm e = e ∧ φ.edgeFlip e = false) := by
    intro k
    induction k with
    | zero =>
      intro T hEk _ _ hleaf
      refine ⟨fun v hv => hleaf v hv ?_, fun e he => ?_⟩
      · have h0 : subDeg C.end0 C.end1 T.E v = 0 := by
          have hsum := sum_subDeg T
          rw [hEk] at hsum
          have hle : subDeg C.end0 C.end1 T.E v ≤
              (List.finRange (C.numEdges + 1)).foldr (fun x acc => subDeg C.end0 C.end1 T.E x + acc) 0 := by
            have hgen : ∀ (L : List (Fin (C.numEdges + 1))), v ∈ L →
                subDeg C.end0 C.end1 T.E v ≤ L.foldr (fun x acc => subDeg C.end0 C.end1 T.E x + acc) 0 := by
              intro L hvL
              induction L with
              | nil => simp at hvL
              | cons a t ih =>
                simp only [List.foldr_cons]
                rcases List.mem_cons.1 hvL with rfl | hvt
                · omega
                · have := ih hvt; omega
            exact hgen (List.finRange (C.numEdges + 1)) (List.mem_finRange v)
          omega
        omega
      · have hpos : 0 < (List.finRange C.numEdges).countP T.E := by
          rw [List.countP_pos_iff]; exact ⟨e, List.mem_finRange e, he⟩
        omega
    | succ k ih =>
      intro T hEk hVinv hEinv hleaf
      rcases exists_leaf T (by omega) with ⟨u, huV, huDeg⟩
      rcases leaf_unique_edge T u huDeg with ⟨e, heE, heInc, heUniq⟩
      have hφu : φ.vertPerm u = u := hleaf u huV (by omega)
      have hφe : φ.edgePerm e = e := by
        apply heUniq (φ.edgePerm e) (by rw [hEinv]; exact heE)
        have hcompat := φ.edge_compat e
        cases hfe : φ.edgeFlip e <;> simp only [hfe] at hcompat
        · rcases heInc with h0 | h1
          · exact Or.inl (by rw [hcompat.1, h0, hφu])
          · exact Or.inr (by rw [hcompat.2.1, h1, hφu])
        · rcases heInc with h0 | h1
          · exact Or.inr (by rw [hcompat.2.1, h0, hφu])
          · exact Or.inl (by rw [hcompat.1, h1, hφu])
      have hflip : φ.edgeFlip e = false := by
        by_contra htr
        have hfe : φ.edgeFlip e = true := by cases h : φ.edgeFlip e <;> simp_all
        have hcompat := φ.edge_compat e
        simp only [hfe, hφe] at hcompat
        rcases heInc with h0 | h1
        · exact T.no_loop e heE (by rw [h0, ← hφu, ← h0, ← hcompat.2.1])
        · exact T.no_loop e heE (by rw [h1, ← hφu, ← h1, ← hcompat.1])
      have hcompat := φ.edge_compat e
      simp only [hflip, hφe] at hcompat
      have hφend0 : φ.vertPerm (C.end0 e) = C.end0 e := hcompat.1.symm
      have hφend1 : φ.vertPerm (C.end1 e) = C.end1 e := hcompat.2.1.symm
      let T' := peelLeaf T u huV e heE heInc heUniq
      have hEk' : (List.finRange C.numEdges).countP T'.E = k := by
        have hsub := countP_sub_one T.E e heE
        change (List.finRange C.numEdges).countP T'.E + 1 = (List.finRange C.numEdges).countP T.E at hsub
        omega
      have hVinv' : ∀ v, T'.V (φ.vertPerm v) = T'.V v := by
        intro v
        change (T.V (φ.vertPerm v) && decide (φ.vertPerm v ≠ u)) = (T.V v && decide (v ≠ u))
        rw [hVinv v]
        have hiff : φ.vertPerm v ≠ u ↔ v ≠ u := by
          constructor <;> intro h hv
          · exact h (by rw [hv, hφu])
          · exact h (φ.vertPerm.injective (hv.trans hφu.symm))
        by_cases hv : v = u
        · simp [hv, hφu]
        · have hne : φ.vertPerm v ≠ u := hiff.2 hv
          simp [hv, hne]
      have hEinv' : ∀ f, T'.E (φ.edgePerm f) = T'.E f := by
        intro f
        change (T.E (φ.edgePerm f) && decide (φ.edgePerm f ≠ e)) = (T.E f && decide (f ≠ e))
        rw [hEinv f]
        by_cases hf : f = e
        · simp [hf, hφe]
        · have hne : φ.edgePerm f ≠ e := fun h => hf (φ.edgePerm.injective (h.trans hφe.symm))
          simp [hf, hne]
      have hleaf' : ∀ v, T'.V v = true → subDeg C.end0 C.end1 T'.E v ≤ 1 → φ.vertPerm v = v := by
        intro v hvV' hvDeg'
        by_cases hve0 : v = C.end0 e
        · rw [hve0]; exact hφend0
        · by_cases hve1 : v = C.end1 e
          · rw [hve1]; exact hφend1
          · have hdeg_eq : subDeg C.end0 C.end1 T'.E v = subDeg C.end0 C.end1 T.E v := by
              unfold subDeg
              have h0 : (List.finRange C.numEdges).countP (fun f => T'.E f && decide (C.end0 f = v)) =
                  (List.finRange C.numEdges).countP (fun f => T.E f && decide (C.end0 f = v)) :=
                countP_eq_of_iff (fun f _ => by
                  change ((T.E f && decide (f ≠ e)) && decide (C.end0 f = v)) = _
                  by_cases hf : f = e
                  · subst hf; simp [Ne.symm hve0]
                  · simp [hf])
              have h1 : (List.finRange C.numEdges).countP (fun f => T'.E f && decide (C.end1 f = v)) =
                  (List.finRange C.numEdges).countP (fun f => T.E f && decide (C.end1 f = v)) :=
                countP_eq_of_iff (fun f _ => by
                  change ((T.E f && decide (f ≠ e)) && decide (C.end1 f = v)) = _
                  by_cases hf : f = e
                  · subst hf; simp [Ne.symm hve1]
                  · simp [hf])
              omega
            simp only [T', peelLeaf, Bool.and_eq_true, decide_eq_true_eq] at hvV'
            exact hleaf v hvV'.1 (by omega)
      rcases ih T' hEk' hVinv' hEinv' hleaf' with ⟨ihV, ihE⟩
      refine ⟨fun v hv => ?_, fun f hf => ?_⟩
      · by_cases hvu : v = u
        · rw [hvu]; exact hφu
        · exact ihV v (by change (T.V v && decide (v ≠ u)) = true; simp [hv, hvu])
      · by_cases hfe : f = e
        · rw [hfe]; exact ⟨hφe, hflip⟩
        · exact ihE f (by change (T.E f && decide (f ≠ e)) = true; simp [hf, hfe])
  let Tfull : SubTree C.end0 C.end1 :=
    { V := fun _ => true
      E := fun _ => true
      edge_in_V := fun _ _ => ⟨rfl, rfl⟩
      no_loop := fun e _ => C.no_loop e
      conn := fun u v _ _ => dualReach_to_subWalk (C.connected u v)
      card_eq := by simp }
  have hfull_leaf : ∀ v : Fin (C.numEdges + 1), Tfull.V v = true →
      subDeg C.end0 C.end1 Tfull.E v ≤ 1 → φ.vertPerm v = v := by
    intro v _ hdeg
    have hst := C.stable v
    have hdeg_eq : subDeg C.end0 C.end1 Tfull.E v =
        (List.finRange C.numEdges).countP (fun e => decide (C.end0 e = v)) +
        (List.finRange C.numEdges).countP (fun e => decide (C.end1 e = v)) := by
      unfold subDeg; simp [Tfull]
    have hmark_pos : 0 < (List.finRange n).countP (fun i => decide (C.markVert i = v)) := by omega
    rw [List.countP_pos_iff] at hmark_pos
    rcases hmark_pos with ⟨i, _, hi⟩
    simp only [decide_eq_true_eq] at hi
    have hmv := φ.mark_vert_compat i
    rw [hperm] at hmv
    change C.markVert i = φ.vertPerm (C.markVert i) at hmv
    rw [← hi]; exact hmv.symm
  rcases hind C.numEdges Tfull (by simp [Tfull]) (fun _ => rfl) (fun _ => rfl) hfull_leaf with
    ⟨hV, hE⟩
  have hvp : φ.vertPerm = Equiv.refl _ := Equiv.ext fun v => hV v rfl
  have hep : φ.edgePerm = Equiv.refl _ := Equiv.ext fun e => (hE e rfl).1
  have hfl : φ.edgeFlip = fun _ => false := by funext e; exact (hE e rfl).2
  refine ⟨hperm, hvp, hep, hfl, fun v => ?_⟩
  apply stableCurve_three_special_pts C v (φ.compMap v)
  · intro i hvi
    have h := φ.mark_pos_compat i
    rw [hvi, hperm] at h
    exact h
  · intro e hve
    have h := φ.edge_compat e
    have hfe : φ.edgeFlip e = false := (hE e rfl).2
    have hee : φ.edgePerm e = e := (hE e rfl).1
    simp only [hfe, hee, hve] at h
    exact h.2.2.1
  · intro e hve
    have h := φ.edge_compat e
    have hfe : φ.edgeFlip e = false := (hE e rfl).2
    have hee : φ.edgePerm e = e := (hE e rfl).1
    simp only [hfe, hee, hve] at h
    exact h.2.2.2

/-- **Part 1b**: Faithfulness `Aut(C) ↪ S_n` for every stable genus-0 curve `C`. -/
private theorem part1b_proved {K : Type u} [Field K] [DecidableEq K]
    (n : ℕ) (C : StableCurve K n) (φ ψ : StableCurveAut C)
    (hperm : φ.perm = ψ.perm) : StableCurveAutEquiv φ ψ := by
  let χ := stableCurveAutComp (stableCurveAutInv ψ) φ
  have hχp : χ.perm = Equiv.refl (Fin n) := Equiv.ext fun i => by
    change ψ.perm.symm (φ.perm i) = i
    rw [hperm, ψ.perm.symm_apply_apply]
  rcases part1b_id_proved C χ hχp with ⟨_, hvp, hep, hfl, hcm⟩
  have hvp' : φ.vertPerm = ψ.vertPerm := Equiv.ext fun v => by
    have h : ψ.vertPerm.symm (φ.vertPerm v) = v := congrArg (fun f => f v) hvp
    exact (Equiv.symm_apply_eq ψ.vertPerm).1 h
  have hep' : φ.edgePerm = ψ.edgePerm := Equiv.ext fun e => by
    have h : ψ.edgePerm.symm (φ.edgePerm e) = e := congrArg (fun f => f e) hep
    exact (Equiv.symm_apply_eq ψ.edgePerm).1 h
  have hfl' : φ.edgeFlip = ψ.edgeFlip := by
    funext e
    have h : xor (φ.edgeFlip e) (ψ.edgeFlip (ψ.edgePerm.symm (φ.edgePerm e))) = false := by
      have := congrFun hfl e; exact this
    rw [hep', ψ.edgePerm.symm_apply_apply] at h
    cases h1 : φ.edgeFlip e <;> cases h2 : ψ.edgeFlip e <;> simp_all
  refine ⟨hperm, hvp', hep', hfl', fun v => ?_⟩
  have hmv : MobiusEquiv (mobiusMul (mobiusInv (ψ.compMap (ψ.vertPerm.symm (φ.vertPerm v))))
      (φ.compMap v)) mobiusId := hcm v
  rw [hvp', ψ.vertPerm.symm_apply_apply] at hmv
  have h1 := mobiusMul_congr_right (ψ.compMap v) hmv
  rw [← mobiusMul_assoc] at h1
  have h3 := mobiusEquiv_trans (mobiusMul_congr_left (φ.compMap v)
      (mobiusMul_inv_right (ψ.compMap v))) h1
  rw [mobiusMul_id_left] at h3
  rw [mobiusMul_id_right] at h3
  exact h3

/-- Auxiliary lemma: in a subtree with `≥ 2` edges, no two leaves are adjacent. -/
private lemma leaf_adj_nonleaf {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    (T : SubTree end0 end1) (hE2 : 2 ≤ (List.finRange m).countP T.E)
    (u v : Fin (m + 1)) (huV : T.V u = true) (hvV : T.V v = true)
    (huDeg : subDeg end0 end1 T.E u = 1) (hvDeg : subDeg end0 end1 T.E v = 1)
    (e : Fin m) (heE : T.E e = true) :
    ¬ ((end0 e = u ∧ end1 e = v) ∨ (end0 e = v ∧ end1 e = u)) := by
  intro hadj
  rcases leaf_unique_edge T u huDeg with ⟨eu, _, _, heuUniq⟩
  rcases leaf_unique_edge T v hvDeg with ⟨ev, _, _, hevUniq⟩
  have heu : e = eu := heuUniq e heE (by rcases hadj with ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)
  have hev : e = ev := hevUniq e heE (by rcases hadj with ⟨_, h⟩ | ⟨h, _⟩; exact Or.inr h; exact Or.inl h)
  subst heu
  have huv : u ≠ v := by
    have hnl := T.no_loop e heE
    rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [← h0, ← h1]; exact hnl
    · rw [← h0, ← h1]; exact hnl.symm
  -- Since |V| ≥ 3, there is a vertex w ∈ V with w ≠ u and w ≠ v
  have hV3 : 3 ≤ (List.finRange (m + 1)).countP T.V := by have := T.card_eq; omega
  have h1 := countP_sub_one T.V u huV
  have h2 := countP_sub_one (fun x => T.V x && decide (x ≠ u)) v (by simp [hvV, huv.symm])
  have hpos : 0 < (List.finRange (m + 1)).countP
      (fun x => (T.V x && decide (x ≠ u)) && decide (x ≠ v)) := by omega
  rcases exists_mem_of_countP_pos hpos with ⟨w, hw⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  rcases T.conn u w huV hw.1.1 with ⟨p, hp⟩
  -- Any walk starting at u or v stays in {u, v}!
  have hstay : ∀ (x y : Fin (m + 1)) (q : List (Fin m)),
      SubWalk end0 end1 T.E x y q → (x = u ∨ x = v) → (y = u ∨ y = v) := by
    intro x y q hq
    induction hq with
    | nil _ => exact id
    | @cons x0 z _ f _ hEf hadjf _ ih =>
      intro hx
      apply ih
      rcases hx with rfl | rfl
      · have hfe : f = e := heuUniq f hEf (by rcases hadjf with ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)
        subst hfe
        rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hadjf with ⟨k0, k1⟩ | ⟨k0, k1⟩
        · exact Or.inr (k1.symm.trans h1)
        · exact Or.inl (k0.symm.trans h0)
        · exact Or.inl (k1.symm.trans h1)
        · exact Or.inr (k0.symm.trans h0)
      · have hfe : f = e := (hevUniq f hEf (by rcases hadjf with ⟨h, _⟩ | ⟨_, h⟩; exact Or.inl h; exact Or.inr h)).trans hev.symm
        subst hfe
        rcases hadj with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hadjf with ⟨k0, k1⟩ | ⟨k0, k1⟩
        · exact Or.inr (k1.symm.trans h1)
        · exact Or.inl (k0.symm.trans h0)
        · exact Or.inl (k1.symm.trans h1)
        · exact Or.inr (k0.symm.trans h0)
  rcases hstay u w p hp (Or.inl rfl) with rfl | rfl
  · exact hw.1.2 rfl
  · exact hw.2 rfl

/-- Automorphism of a subtree preserves `subDeg`. -/
private lemma subDeg_aut_eq {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (C : StableCurve K n) (φ : StableCurveAut C) (E : Fin C.numEdges → Bool)
    (hEinv : ∀ e, E (φ.edgePerm e) = E e) (v : Fin (C.numEdges + 1)) :
    subDeg C.end0 C.end1 E (φ.vertPerm v) = subDeg C.end0 C.end1 E v := by
  -- Both sides count edges e with E e = true and (end0 e = w ∨ end1 e = w), since no_loop!
  have hcount_inc : ∀ w : Fin (C.numEdges + 1),
      subDeg C.end0 C.end1 E w =
      (List.finRange C.numEdges).countP
        (fun e => (E e && decide (C.end0 e = w)) || (E e && decide (C.end1 e = w))) := by
    intro w
    unfold subDeg
    rw [countP_disjoint_add]
    intro e ⟨h0, h1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 h1
    exact C.no_loop e (h0.2.trans h1.2.symm)
  rw [hcount_inc (φ.vertPerm v), hcount_inc v, ← countP_finRange_perm φ.edgePerm]
  apply countP_eq_of_iff
  intro e _
  rw [hEinv e]
  have hcompat := φ.edge_compat e
  cases hfe : φ.edgeFlip e <;> simp only [hfe] at hcompat
  · rw [hcompat.1, hcompat.2.1]
    have h0 : (φ.vertPerm (C.end0 e) = φ.vertPerm v) ↔ (C.end0 e = v) :=
      φ.vertPerm.injective.eq_iff
    have h1 : (φ.vertPerm (C.end1 e) = φ.vertPerm v) ↔ (C.end1 e = v) :=
      φ.vertPerm.injective.eq_iff
    by_cases hc0 : C.end0 e = v <;> by_cases hc1 : C.end1 e = v <;> simp [h0, h1, hc0, hc1]
  · rw [hcompat.1, hcompat.2.1]
    have h0 : (φ.vertPerm (C.end0 e) = φ.vertPerm v) ↔ (C.end0 e = v) :=
      φ.vertPerm.injective.eq_iff
    have h1 : (φ.vertPerm (C.end1 e) = φ.vertPerm v) ↔ (C.end1 e = v) :=
      φ.vertPerm.injective.eq_iff
    by_cases hc0 : C.end0 e = v <;> by_cases hc1 : C.end1 e = v <;> simp [h0, h1, hc0, hc1, Bool.or_comm]

/-- Peeling a list of leaves one by one from a subtree with `|E| ≥ 2`. -/
private lemma peel_leaf_list {m : ℕ} {end0 end1 : Fin m → Fin (m + 1)}
    (T : SubTree end0 end1) (hE2 : 2 ≤ (List.finRange m).countP T.E)
    (L : List (Fin (m + 1))) (hnd : L.Nodup)
    (hL : ∀ v ∈ L, T.V v = true ∧ subDeg end0 end1 T.E v = 1) :
    ∃ T' : SubTree end0 end1,
      (∀ x, T'.V x = (T.V x && decide (x ∉ L))) ∧
      (∀ e, T'.E e = (T.E e && decide (end0 e ∉ L) && decide (end1 e ∉ L))) := by
  induction L with
  | nil =>
    refine ⟨T, fun x => by simp, fun e => by simp⟩
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    rcases ih hnd.2 (fun v hv => hL v (List.mem_cons_of_mem _ hv)) with ⟨T1, hT1V, hT1E⟩
    rcases hL u (List.mem_cons_self ..) with ⟨huV, huDeg⟩
    rcases leaf_unique_edge T u huDeg with ⟨e, heE, heInc, heUniq⟩
    have huV1 : T1.V u = true := by rw [hT1V u]; simp [huV, hnd.1]
    -- Show neither endpoint of e is in us (since u ∉ us and the other endpoint of e is not a leaf!)
    have hnot_us : end0 e ∉ us ∧ end1 e ∉ us := by
      constructor
      · intro hmem
        have hvL := hL (end0 e) (List.mem_cons_of_mem _ hmem)
        rcases heInc with h0 | h1
        · exact hnd.1 (h0 ▸ hmem)
        · exact leaf_adj_nonleaf T hE2 u (end0 e) huV hvL.1 huDeg hvL.2 e heE (Or.inr ⟨rfl, h1⟩)
      · intro hmem
        have hvL := hL (end1 e) (List.mem_cons_of_mem _ hmem)
        rcases heInc with h0 | h1
        · exact leaf_adj_nonleaf T hE2 u (end1 e) huV hvL.1 huDeg hvL.2 e heE (Or.inl ⟨h0, rfl⟩)
        · exact hnd.1 (h1 ▸ hmem)
    have heE1 : T1.E e = true := by rw [hT1E e]; simp [heE, hnot_us.1, hnot_us.2]
    have heUniq1 : ∀ f, T1.E f = true → (end0 f = u ∨ end1 f = u) → f = e := by
      intro f hf hinc
      rw [hT1E f] at hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact heUniq f hf.1.1 hinc
    let T2 := peelLeaf T1 u huV1 e heE1 heInc heUniq1
    refine ⟨T2, fun x => ?_, fun f => ?_⟩
    · change (T1.V x && decide (x ≠ u)) = _
      rw [hT1V x]
      by_cases hxu : x = u <;> by_cases hxus : x ∈ us <;> simp [hxu, hxus]
    · change (T1.E f && decide (f ≠ e)) = _
      rw [hT1E f]
      by_cases hfe : f = e
      · subst hfe
        rcases heInc with h0 | h1
        · simp [heE, h0, hnot_us.2]
        · simp [heE, h1, hnot_us.1]
      · cases hTf : T.E f with
        | false => simp
        | true =>
          have h0 : end0 f ≠ u := fun h => hfe (heUniq f hTf (Or.inl h))
          have h1 : end1 f ≠ u := fun h => hfe (heUniq f hTf (Or.inr h))
          simp [hfe, h0, h1]

/-- **Part 4b**: Tree-center dichotomy — every automorphism fixes a vertex or preserves an edge. -/
private theorem part4b_proved {K : Type u} [Field K] [DecidableEq K]
    (n : ℕ) (C : StableCurve K n) (φ : StableCurveAut C) :
    (∃ v : Fin (C.numEdges + 1), φ.vertPerm v = v) ∨
    (∃ e : Fin C.numEdges, φ.edgePerm e = e) := by
  have hind : ∀ (k : ℕ) (T : SubTree C.end0 C.end1),
      (List.finRange C.numEdges).countP T.E ≤ k →
      (∀ v, T.V (φ.vertPerm v) = T.V v) →
      (∀ e, T.E (φ.edgePerm e) = T.E e) →
      (∃ v, T.V v = true ∧ φ.vertPerm v = v) ∨ (∃ e, T.E e = true ∧ φ.edgePerm e = e) := by
    intro k
    induction k with
    | zero =>
      intro T hEk hVinv _
      have hV1 : (List.finRange (C.numEdges + 1)).countP T.V = 1 := by
        have := T.card_eq; omega
      rcases exists_unique_of_countP_eq_one T.V hV1 with ⟨v0, hv0, huniq⟩
      exact Or.inl ⟨v0, hv0, huniq (φ.vertPerm v0) (by rw [hVinv]; exact hv0)⟩
    | succ k ih =>
      intro T hEk hVinv hEinv
      by_cases hE0 : (List.finRange C.numEdges).countP T.E = 0
      · exact ih T (by omega) hVinv hEinv
      · by_cases hE1 : (List.finRange C.numEdges).countP T.E = 1
        · rcases exists_unique_of_countP_eq_one T.E hE1 with ⟨e0, he0, huniq⟩
          exact Or.inr ⟨e0, he0, huniq (φ.edgePerm e0) (by rw [hEinv]; exact he0)⟩
        · have hE2 : 2 ≤ (List.finRange C.numEdges).countP T.E := by omega
          let L := (List.finRange (C.numEdges + 1)).filter
            (fun v => T.V v && decide (subDeg C.end0 C.end1 T.E v = 1))
          have hLnd : L.Nodup := (List.nodup_finRange _).filter _
          have hLprop : ∀ v ∈ L, T.V v = true ∧ subDeg C.end0 C.end1 T.E v = 1 := by
            intro v hv
            simp only [L, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact hv.2
          rcases peel_leaf_list T hE2 L hLnd hLprop with ⟨T', hT'V, hT'E⟩
          have hLinv : ∀ v, (φ.vertPerm v ∈ L) ↔ (v ∈ L) := by
            intro v
            simp only [L, List.mem_filter, List.mem_finRange, true_and,
                       Bool.and_eq_true, decide_eq_true_eq,
                       hVinv v, subDeg_aut_eq C φ T.E hEinv v]
          have hVinv' : ∀ v, T'.V (φ.vertPerm v) = T'.V v := by
            intro v
            rw [hT'V, hT'V, hVinv v]
            by_cases hv : v ∈ L
            · have hφv : φ.vertPerm v ∈ L := (hLinv v).2 hv
              simp [hv, hφv]
            · have hφv : φ.vertPerm v ∉ L := fun h => hv ((hLinv v).1 h)
              simp [hv, hφv]
          have hEinv' : ∀ e, T'.E (φ.edgePerm e) = T'.E e := by
            intro e
            rw [hT'E, hT'E, hEinv e]
            have hcompat := φ.edge_compat e
            cases hfe : φ.edgeFlip e <;> simp only [hfe] at hcompat
            · rw [hcompat.1, hcompat.2.1]
              simp [hLinv]
            · rw [hcompat.1, hcompat.2.1]
              simp [hLinv, Bool.and_right_comm]
          -- Show |T'.E| < |T.E| because there is at least one leaf u ∈ L, whose incident edge is removed!
          rcases exists_leaf T (by omega) with ⟨u, huV, huDeg⟩
          rcases leaf_unique_edge T u huDeg with ⟨eu, heuE, heuInc, _⟩
          have huL : u ∈ L := by
            simp only [L, List.mem_filter, List.mem_finRange, true_and,
                       Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨huV, huDeg⟩
          have heu_out : T'.E eu = false := by
            rw [hT'E eu]
            rcases heuInc with h0 | h1
            · simp [h0, huL]
            · simp [h1, huL]
          have hE_lt : (List.finRange C.numEdges).countP T'.E <
              (List.finRange C.numEdges).countP T.E := by
            have hle : (List.finRange C.numEdges).countP T'.E ≤
                (List.finRange C.numEdges).countP (fun f => T.E f && decide (f ≠ eu)) := by
              apply countP_le_of_imp
              intro f hf
              have hne : f ≠ eu := fun h => by rw [h, heu_out] at hf; exact Bool.false_ne_true hf
              rw [hT'E f] at hf
              simp only [Bool.and_eq_true] at hf ⊢
              exact ⟨hf.1.1, by simp [hne]⟩
            have hsub := countP_sub_one T.E eu heuE
            omega
          rcases ih T' (by omega) hVinv' hEinv' with ⟨v, hv, hfv⟩ | ⟨e, he, hfe⟩
          · rw [hT'V v] at hv; simp only [Bool.and_eq_true] at hv
            exact Or.inl ⟨v, hv.1, hfv⟩
          · rw [hT'E e] at he; simp only [Bool.and_eq_true] at he
            exact Or.inr ⟨e, he.1.1, hfe⟩
  let Tfull : SubTree C.end0 C.end1 :=
    { V := fun _ => true
      E := fun _ => true
      edge_in_V := fun _ _ => ⟨rfl, rfl⟩
      no_loop := fun e _ => C.no_loop e
      conn := fun u v _ _ => dualReach_to_subWalk (C.connected u v)
      card_eq := by simp }
  rcases hind C.numEdges Tfull (by simp [Tfull]) (fun _ => rfl) (fun _ => rfl) with
    ⟨v, _, hv⟩ | ⟨e, _, he⟩
  · exact Or.inl ⟨v, hv⟩
  · exact Or.inr ⟨e, he⟩


/-! ## Section 3: Part 2a ($n=4$ $V_4$), Part 2b ($n \ge 5$ Effective), Part 3a & Part 3b ($S_4$) -/

private lemma fin4_all {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private lemma mobiusDeriv_congr {K : Type u} [Field K] [DecidableEq K]
    {g h : Mobius K} (heq : MobiusEquiv g h) (p : ProjLine K) :
    mobiusDeriv h p = mobiusDeriv g p := by
  rcases heq with ⟨t, ht, ha, hb, hc, hd⟩
  have ht2 : t * t ≠ 0 := mul_ne_zero ht ht
  have hdet : h.a * h.d - h.b * h.c = (t * t) * (g.a * g.d - g.b * g.c) := by
    rw [ha, hb, hc, hd, mul_sub]
    have s1 : t * g.a * (t * g.d) = t * t * (g.a * g.d) := by
      rw [mul_assoc t, mul_left_comm g.a t g.d, ← mul_assoc]
    have s2 : t * g.b * (t * g.c) = t * t * (g.b * g.c) := by
      rw [mul_assoc t, mul_left_comm g.b t g.c, ← mul_assoc]
    rw [s1, s2]
  cases p with
  | none =>
    simp only [mobiusDeriv, hdet]
    by_cases hgc : g.c = 0
    · have hhc : h.c = 0 := by rw [hc, hgc, mul_zero]
      simp only [hgc, hhc, ↓reduceIte, ha]
      have s : t * g.a * (t * g.a) = t * t * (g.a * g.a) := by
        rw [mul_assoc t, mul_left_comm g.a t g.a, ← mul_assoc]
      rw [s, mul_div_mul_left _ _ ht2]
    · have hhc : h.c ≠ 0 := by rw [hc]; exact mul_ne_zero ht hgc
      simp only [hgc, hhc, ↓reduceIte]
      have s : t * g.c * (t * g.c) = t * t * (g.c * g.c) := by
        rw [mul_assoc t, mul_left_comm g.c t g.c, ← mul_assoc]
      rw [hc, s, ← mul_neg, mul_div_mul_left _ _ ht2]
  | some z =>
    simp only [mobiusDeriv, hdet]
    have hcz : h.c * z + h.d = t * (g.c * z + g.d) := by rw [hc, hd, mul_add, mul_assoc]
    rw [hcz]
    by_cases hz : g.c * z + g.d = 0
    · simp only [hz, mul_zero, ↓reduceIte, hc]
      have s : t * g.c * (t * g.c) = t * t * (g.c * g.c) := by
        rw [mul_assoc t, mul_left_comm g.c t g.c, ← mul_assoc]
      rw [s, ← mul_neg, mul_div_mul_left _ _ ht2]
    · have htz : t * (g.c * z + g.d) ≠ 0 := mul_ne_zero ht hz
      simp only [hz, htz, ↓reduceIte]
      have s : t * (g.c * z + g.d) * (t * (g.c * z + g.d)) =
          t * t * ((g.c * z + g.d) * (g.c * z + g.d)) := by
        rw [mul_assoc t, mul_left_comm (g.c * z + g.d) t, ← mul_assoc]
      rw [s, mul_div_mul_left _ _ ht2]

private lemma fin6_all {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

/-- The cross-ratio `crossRatio p` is the unique finite value `lam` such that the Möbius map
sending `(p0, p1, p2) ↦ (0, 1, ∞)` sends `p3 ↦ some lam`. -/
private lemma mobiusAct_to_01inf_p3 {K : Type u} [Field K] [DecidableEq K]
    (p : SmoothConfig K 4) (g : Mobius K)
    (h0 : mobiusAct g (p.pts 0) = some 0)
    (h1 : mobiusAct g (p.pts 1) = some 1)
    (h2 : mobiusAct g (p.pts 2) = none) :
    mobiusAct g (p.pts 3) = some (crossRatio p) ∧
    crossRatio p ≠ 0 ∧ crossRatio p ≠ 1 := by
  have hp01 : p.pts 0 ≠ p.pts 1 := fun h => by have := p.inj h; simp at this
  have hp02 : p.pts 0 ≠ p.pts 2 := fun h => by have := p.inj h; simp at this
  have hp12 : p.pts 1 ≠ p.pts 2 := fun h => by have := p.inj h; simp at this
  have hp03 : p.pts 0 ≠ p.pts 3 := fun h => by have := p.inj h; simp at this
  have hp13 : p.pts 1 ≠ p.pts 3 := fun h => by have := p.inj h; simp at this
  have hp23 : p.pts 2 ≠ p.pts 3 := fun h => by have := p.inj h; simp at this
  have hval : mobiusAct g (p.pts 3) = some (crossRatio p) := by
    unfold crossRatio
    cases e0 : p.pts 0 with
    | none =>
      cases e1 : p.pts 1 with
      | none => exact False.elim (hp01 (e0.trans e1.symm))
      | some z1 =>
        cases e2 : p.pts 2 with
        | none => exact False.elim (hp02 (e0.trans e2.symm))
        | some z2 =>
          cases e3 : p.pts 3 with
          | none => exact False.elim (hp03 (e0.trans e3.symm))
          | some z3 =>
            have h12 : z1 - z2 ≠ 0 := sub_ne_zero.2 (fun h => hp12 (by rw [e1, e2, h]))
            have h32 : z3 - z2 ≠ 0 := sub_ne_zero.2 (fun h => hp23 (by rw [e2, e3, h]))
            let m : Mobius K := ⟨0, z1 - z2, 1, -z2, by
              rw [zero_mul, zero_sub, mul_one, neg_ne_zero]; exact h12⟩
            have hm0 : mobiusAct m (p.pts 0) = some 0 := by simp [e0, m, mobiusAct]
            have hm1 : mobiusAct m (p.pts 1) = some 1 := by
              simp [e1, m, mobiusAct, ← sub_eq_add_neg, h12]
            have hm2 : mobiusAct m (p.pts 2) = none := by
              simp [e2, m, mobiusAct]
            have heq : MobiusEquiv g m :=
              mobius_eq_of_three_pts (p.pts 0) (p.pts 1) (p.pts 2) hp01 hp02 hp12
                (h0.trans hm0.symm) (h1.trans hm1.symm) (h2.trans hm2.symm)
            rw [mobiusAct_congr heq]
            simp [m, mobiusAct, ← sub_eq_add_neg, h32]
    | some z0 =>
      cases e1 : p.pts 1 with
      | none =>
        cases e2 : p.pts 2 with
        | none => exact False.elim (hp12 (e1.trans e2.symm))
        | some z2 =>
          cases e3 : p.pts 3 with
          | none => exact False.elim (hp13 (e1.trans e3.symm))
          | some z3 =>
            have h02 : z0 - z2 ≠ 0 := sub_ne_zero.2 (fun h => hp02 (by rw [e0, e2, h]))
            have h32 : z3 - z2 ≠ 0 := sub_ne_zero.2 (fun h => hp23 (by rw [e2, e3, h]))
            let m : Mobius K := ⟨1, -z0, 1, -z2, by
              have : 1 * (-z2) - (-z0) * 1 = z0 - z2 := by
                rw [one_mul, mul_one, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
              rw [this]; exact h02⟩
            have hm0 : mobiusAct m (p.pts 0) = some 0 := by
              simp [e0, m, mobiusAct, ← sub_eq_add_neg, h02]
            have hm1 : mobiusAct m (p.pts 1) = some 1 := by simp [e1, m, mobiusAct]
            have hm2 : mobiusAct m (p.pts 2) = none := by simp [e2, m, mobiusAct]
            have heq : MobiusEquiv g m :=
              mobius_eq_of_three_pts (p.pts 0) (p.pts 1) (p.pts 2) hp01 hp02 hp12
                (h0.trans hm0.symm) (h1.trans hm1.symm) (h2.trans hm2.symm)
            rw [mobiusAct_congr heq]
            simp [m, mobiusAct, ← sub_eq_add_neg, h32]
      | some z1 =>
        cases e2 : p.pts 2 with
        | none =>
          cases e3 : p.pts 3 with
          | none => exact False.elim (hp23 (e2.trans e3.symm))
          | some z3 =>
            have h10 : z1 - z0 ≠ 0 := sub_ne_zero.2 (fun h => hp01 (by rw [e0, e1, h]))
            let m : Mobius K := ⟨1, -z0, 0, z1 - z0, by simp [h10]⟩
            have hm0 : mobiusAct m (p.pts 0) = some 0 := by
              simp [e0, m, mobiusAct, h10]
            have hm1 : mobiusAct m (p.pts 1) = some 1 := by
              simp [e1, m, mobiusAct, ← sub_eq_add_neg, h10]
            have hm2 : mobiusAct m (p.pts 2) = none := by simp [e2, m, mobiusAct]
            have heq : MobiusEquiv g m :=
              mobius_eq_of_three_pts (p.pts 0) (p.pts 1) (p.pts 2) hp01 hp02 hp12
                (h0.trans hm0.symm) (h1.trans hm1.symm) (h2.trans hm2.symm)
            rw [mobiusAct_congr heq]
            simp [m, mobiusAct, ← sub_eq_add_neg, h10]
        | some z2 =>
          have h10 : z1 - z0 ≠ 0 := sub_ne_zero.2 (fun h => hp01 (by rw [e0, e1, h]))
          have h12 : z1 - z2 ≠ 0 := sub_ne_zero.2 (fun h => hp12 (by rw [e1, e2, h]))
          have h02 : z0 - z2 ≠ 0 := sub_ne_zero.2 (fun h => hp02 (by rw [e0, e2, h]))
          let m : Mobius K := ⟨z1 - z2, -z0 * (z1 - z2), z1 - z0, -z2 * (z1 - z0), by
            have hdet : (z1 - z2) * (-z2 * (z1 - z0)) - (-z0 * (z1 - z2)) * (z1 - z0) =
                (z1 - z2) * (z1 - z0) * (z0 - z2) := by
              rw [mul_left_comm (z1 - z2) (-z2) (z1 - z0),
                  mul_assoc (-z0) (z1 - z2) (z1 - z0),
                  mul_comm (-z0) ((z1 - z2) * (z1 - z0)),
                  mul_comm (-z2) ((z1 - z2) * (z1 - z0)),
                  ← mul_sub, sub_neg_eq_add, add_comm (-z2) z0, ← sub_eq_add_neg]
            rw [hdet]; exact mul_ne_zero (mul_ne_zero h12 h10) h02⟩
          have hm0 : mobiusAct m (p.pts 0) = some 0 := by
            simp only [e0, m, mobiusAct]
            have hd : (z1 - z0) * z0 + -z2 * (z1 - z0) = (z0 - z2) * (z1 - z0) := by
              rw [mul_comm (z1 - z0) z0, ← add_mul, ← sub_eq_add_neg]
            have hn : (z1 - z2) * z0 + -z0 * (z1 - z2) = 0 := by
              rw [mul_comm (z1 - z2) z0, ← add_mul, add_neg_cancel, zero_mul]
            rw [hd, hn, if_neg (mul_ne_zero h02 h10), zero_div]
          have hm1 : mobiusAct m (p.pts 1) = some 1 := by
            simp only [e1, m, mobiusAct]
            have hd : (z1 - z0) * z1 + -z2 * (z1 - z0) = (z1 - z2) * (z1 - z0) := by
              rw [mul_comm (z1 - z0) z1, ← add_mul, ← sub_eq_add_neg]
            have hn : (z1 - z2) * z1 + -z0 * (z1 - z2) = (z1 - z0) * (z1 - z2) := by
              rw [mul_comm (z1 - z2) z1, ← add_mul, ← sub_eq_add_neg]
            rw [hd, hn, mul_comm (z1 - z0) (z1 - z2), if_neg (mul_ne_zero h12 h10),
                div_self (mul_ne_zero h12 h10)]
          have hm2 : mobiusAct m (p.pts 2) = none := by
            simp only [e2, m, mobiusAct]
            have hd : (z1 - z0) * z2 + -z2 * (z1 - z0) = 0 := by
              rw [mul_comm (z1 - z0) z2, ← add_mul, add_neg_cancel, zero_mul]
            rw [hd, if_pos rfl]
          have heq : MobiusEquiv g m :=
            mobius_eq_of_three_pts (p.pts 0) (p.pts 1) (p.pts 2) hp01 hp02 hp12
              (h0.trans hm0.symm) (h1.trans hm1.symm) (h2.trans hm2.symm)
          rw [mobiusAct_congr heq]
          cases e3 : p.pts 3 with
          | none =>
            simp only [m, mobiusAct, h10, ↓reduceIte]
          | some z3 =>
            have h32 : z3 - z2 ≠ 0 := sub_ne_zero.2 (fun h => hp23 (by rw [e2, e3, h]))
            simp only [m, mobiusAct]
            have hd : (z1 - z0) * z3 + -z2 * (z1 - z0) = (z3 - z2) * (z1 - z0) := by
              rw [mul_comm (z1 - z0) z3, ← add_mul, ← sub_eq_add_neg]
            have hn : (z1 - z2) * z3 + -z0 * (z1 - z2) = (z3 - z0) * (z1 - z2) := by
              rw [mul_comm (z1 - z2) z3, ← add_mul, ← sub_eq_add_neg]
            rw [hd, hn, if_neg (mul_ne_zero h32 h10)]
  refine ⟨hval, ?_, ?_⟩
  · intro hz
    rw [hz] at hval
    exact hp03 (mobiusAct_injective g (h0.trans hval.symm))
  · intro ho
    rw [ho] at hval
    exact hp13 (mobiusAct_injective g (h1.trans hval.symm))

/-- **Part 2a**: For `n = 4`, every `σ ∈ kleinV4` lies in `InSmoothIsotropy p`, preserves
`crossRatio p`, and acts trivially on `T_{[p]} ℳ_{0,4}`. -/
private theorem part2a_proved {K : Type u} [Field K] [DecidableEq K]
    (p : SmoothConfig K 4) (σ : Equiv.Perm (Fin 4)) (hσ : σ ∈ kleinV4) :
    InSmoothIsotropy p σ ∧
    crossRatio ⟨fun i => p.pts (σ i), p.inj.comp σ.injective⟩ = crossRatio p ∧
    ∃ φ : StableCurveAut (smoothAsStable (le_refl 3 |>.trans (by decide : 3 ≤ 4)) p),
      φ.perm = σ ∧
      ∀ u : PreTangent K (smoothAsStable (by decide : 3 ≤ 4) p),
        GaugeEquiv (smoothAsStable (by decide : 3 ≤ 4) p) (preTangentPush φ u) u := by
  have hp01 : p.pts 0 ≠ p.pts 1 := fun h => by have := p.inj h; simp at this
  have hp02 : p.pts 0 ≠ p.pts 2 := fun h => by have := p.inj h; simp at this
  have hp12 : p.pts 1 ≠ p.pts 2 := fun h => by have := p.inj h; simp at this
  rcases mobius_to_01inf (p.pts 0) (p.pts 1) (p.pts 2) hp01 hp02 hp12 with ⟨g0, hg0, hg1, hg2⟩
  rcases mobiusAct_to_01inf_p3 p g0 hg0 hg1 hg2 with ⟨hg3, hlam0, hlam1⟩
  let lam := crossRatio p
  have hlam0' : lam ≠ 0 := hlam0
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.2 (Ne.symm hlam1)
  have hlam1' : lam - 1 ≠ 0 := sub_ne_zero.2 hlam1
  let q : Fin 4 → ProjLine K := fun i =>
    match i with
    | ⟨0, _⟩ => some 0
    | ⟨1, _⟩ => some 1
    | ⟨2, _⟩ => none
    | ⟨3, _⟩ => some lam
  have hgp : ∀ i : Fin 4, mobiusAct g0 (p.pts i) = q i :=
    fin4_all hg0 hg1 hg2 hg3
  have hconclude : ∀ (h : Mobius K),
      (∀ i : Fin 4, mobiusAct h (q i) = q (σ i)) →
      (∀ i : Fin 4, mobiusAct h (q (σ i)) = q i) →
      (∀ c : K, ∃ α β γ : K, ∀ i : Fin 4,
        (if σ.symm i = 3 then mobiusDeriv h (q 3) * c else 0) -
        (if i = 3 then c else 0) = pgl2Eval α β γ (q i)) →
      InSmoothIsotropy p σ ∧
      crossRatio ⟨fun i => p.pts (σ i), p.inj.comp σ.injective⟩ = crossRatio p ∧
      ∃ φ : StableCurveAut (smoothAsStable (le_refl 3 |>.trans (by decide : 3 ≤ 4)) p),
        φ.perm = σ ∧
        ∀ u : PreTangent K (smoothAsStable (by decide : 3 ≤ 4) p),
          GaugeEquiv (smoothAsStable (by decide : 3 ≤ 4) p) (preTangentPush φ u) u := by
    intro h hhq hhq_inv htriv
    let g := mobiusMul (mobiusInv g0) (mobiusMul h g0)
    have hgp_act : ∀ i : Fin 4, mobiusAct g (p.pts i) = p.pts (σ i) := by
      intro i
      rw [mobiusAct_mul, mobiusAct_mul, hgp i, hhq i, ← hgp (σ i), mobiusAct_inv_left]
    refine ⟨⟨g, hgp_act⟩, ?_, ?_⟩
    · let p' : SmoothConfig K 4 := ⟨fun i => p.pts (σ i), p.inj.comp σ.injective⟩
      have hcr' := mobiusAct_to_01inf_p3 p' (mobiusMul h g0)
        (by change mobiusAct (mobiusMul h g0) (p.pts (σ 0)) = q 0; rw [mobiusAct_mul, hgp (σ 0), hhq_inv 0])
        (by change mobiusAct (mobiusMul h g0) (p.pts (σ 1)) = q 1; rw [mobiusAct_mul, hgp (σ 1), hhq_inv 1])
        (by change mobiusAct (mobiusMul h g0) (p.pts (σ 2)) = q 2; rw [mobiusAct_mul, hgp (σ 2), hhq_inv 2])
      have h3' : mobiusAct (mobiusMul h g0) (p'.pts 3) = some lam := by
        change mobiusAct (mobiusMul h g0) (p.pts (σ 3)) = q 3; rw [mobiusAct_mul, hgp (σ 3), hhq_inv 3]
      exact Option.some.inj (hcr'.1.symm.trans h3')
    · let C := smoothAsStable (le_refl 3 |>.trans (by decide : 3 ≤ 4)) p
      let φ : StableCurveAut C :=
        { perm := σ
          vertPerm := Equiv.refl _
          edgePerm := Equiv.refl _
          edgeFlip := fun _ => false
          compMap := fun _ => g
          mark_vert_compat := fun _ => rfl
          mark_pos_compat := hgp_act
          edge_compat := fun e => Fin.elim0 e }
      refine ⟨φ, rfl, fun u => ?_⟩
      let v : Fin 4 → K := fun i => mobiusDeriv g0 (p.pts i) * u.dMark i
      let α0 := v 0
      let γ0 := -(v 2)
      let β0 := v 1 - v 0 + v 2
      have hkill0 : pgl2Eval α0 β0 γ0 (q 0) = v 0 := by simp [q, pgl2Eval, α0]
      have hkill1 : pgl2Eval α0 β0 γ0 (q 1) = v 1 := by
        simp only [q, pgl2Eval, α0, β0, γ0, mul_one]
        rw [sub_eq_add_neg, add_assoc (v 0), add_assoc (v 1 + -v 0), add_neg_cancel, add_zero,
            add_comm (v 1), ← add_assoc, add_neg_cancel, zero_add]
      have hkill2 : pgl2Eval α0 β0 γ0 (q 2) = v 2 := by simp [q, pgl2Eval, γ0]
      let c := v 3 - pgl2Eval α0 β0 γ0 (q 3)
      have hw : ∀ i : Fin 4, v i - pgl2Eval α0 β0 γ0 (q i) = if i = 3 then c else 0 :=
        fin4_all (by simp [hkill0]) (by simp [hkill1]) (by simp [hkill2]) (by simp [c])
      rcases pgl2Eval_pushforward h α0 β0 γ0 with ⟨α1, β1, γ1, hpf1⟩
      rcases htriv c with ⟨α2, β2, γ2, htriv2⟩
      rcases pgl2Eval_pushforward (mobiusInv g0) (α1 - α0 + α2) (β1 - β0 + β2) (γ1 - γ0 + γ2) with
        ⟨αp, βp, γp, hpfp⟩
      refine ⟨fun _ => (αp, βp, γp), fun i => ?_, fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun e => Fin.elim0 e⟩
      let j := σ.symm i
      have hji : σ j = i := σ.apply_symm_apply i
      have hd_g : mobiusDeriv g (p.pts j) =
          mobiusDeriv (mobiusInv g0) (q i) * (mobiusDeriv h (q j) * mobiusDeriv g0 (p.pts j)) := by
        dsimp only [g]
        rw [mobiusDeriv_mul, mobiusDeriv_mul, mobiusAct_mul, hgp j, hhq j, hji]
      have hd_inv : mobiusDeriv (mobiusInv g0) (q i) * mobiusDeriv g0 (p.pts i) = 1 := by
        have hm := mobiusDeriv_mul (mobiusInv g0) g0 (p.pts i)
        rw [hgp i] at hm
        rw [← hm, mobiusDeriv_congr (mobiusMul_inv_left g0), mobiusDeriv_id]
      have hpfp_i : mobiusDeriv (mobiusInv g0) (q i) *
          pgl2Eval (α1 - α0 + α2) (β1 - β0 + β2) (γ1 - γ0 + γ2) (q i) =
          pgl2Eval αp βp γp (p.pts i) := by
        have h' := hpfp (q i)
        have hact : mobiusAct (mobiusInv g0) (q i) = p.pts i := by rw [← hgp i, mobiusAct_inv_left]
        rw [hact] at h'
        exact h'
      change (preTangentPush φ u).dMark i - u.dMark i = pgl2Eval αp βp γp (p.pts i)
      rw [← hpfp_i]
      have hpgl_lin : pgl2Eval (α1 - α0 + α2) (β1 - β0 + β2) (γ1 - γ0 + γ2) (q i) =
          pgl2Eval α1 β1 γ1 (q i) - pgl2Eval α0 β0 γ0 (q i) + pgl2Eval α2 β2 γ2 (q i) := by
        cases q i with
        | none =>
          simp only [pgl2Eval, neg_add, sub_eq_add_neg, neg_neg]
        | some z =>
          simp only [pgl2Eval, add_mul, sub_eq_add_neg, neg_mul]
          have h2 : ∀ x y z w : K, (x + y) + (z + w) = (x + z) + (y + w) := by
            intro x y z w
            rw [add_assoc x, ← add_assoc y, add_comm y z, add_assoc z, ← add_assoc x]
          have h3 : ∀ a b c d e f : K, (a + b + c) + (d + e + f) = (a + d) + (b + e) + (c + f) := by
            intro a b c d e f
            rw [h2 (a + b) c (d + e) f, h2 a b d e]
          have h9 : ∀ x1 x0 x2 y1 y0 y2 z1 z0 z2 : K,
              x1 + -x0 + x2 + (y1 + -y0 + y2) + (z1 + -z0 + z2) =
              x1 + y1 + z1 + -(x0 + y0 + z0) + (x2 + y2 + z2) := by
            intro x1 x0 x2 y1 y0 y2 z1 z0 z2
            rw [neg_add, neg_add, h3 x1 (-x0) x2 y1 (-y0) y2, h3 (x1 + y1) (-x0 + -y0) (x2 + y2) z1 (-z0) z2]
          exact h9 _ _ _ _ _ _ _ _ _
      rw [hpgl_lin]
      have hpf1_j : mobiusDeriv h (q j) * pgl2Eval α0 β0 γ0 (q j) = pgl2Eval α1 β1 γ1 (q i) := by
        have h' := hpf1 (q j)
        rw [hhq j, hji] at h'
        exact h'
      have hlhs : (preTangentPush φ u).dMark i - u.dMark i =
          mobiusDeriv (mobiusInv g0) (q i) * (mobiusDeriv h (q j) * v j - v i) := by
        change mobiusDeriv g (p.pts j) * u.dMark j - u.dMark i = _
        rw [hd_g, mul_sub, mul_assoc (mobiusDeriv (mobiusInv g0) (q i)),
            mul_assoc (mobiusDeriv h (q j)),
            ← mul_assoc (mobiusDeriv (mobiusInv g0) (q i)) (mobiusDeriv g0 (p.pts i)),
            hd_inv, one_mul]
      rw [hlhs]
      congr 1
      have hwj : v j = pgl2Eval α0 β0 γ0 (q j) + (if j = 3 then c else 0) :=
        eq_add_of_sub_eq' (hw j)
      have hwi : v i = pgl2Eval α0 β0 γ0 (q i) + (if i = 3 then c else 0) :=
        eq_add_of_sub_eq' (hw i)
      have htriv_i := htriv2 i
      rw [← hpf1_j, ← htriv_i, hwj, hwi, mul_add]
      have hterm : mobiusDeriv h (q j) * (if j = 3 then c else 0) =
          if j = 3 then mobiusDeriv h (q 3) * c else 0 := by
        by_cases hj3 : j = 3
        · rw [hj3]; simp
        · simp [hj3]
      rw [hterm]
      have h4 : ∀ a b c d : K, a + b - (c + d) = a - c + (b - d) := by
        intro a b c d
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
            add_assoc a, ← add_assoc b, add_comm b (-c), add_assoc (-c), ← add_assoc a]
      exact h4 _ _ _ _
  simp only [kleinV4, List.mem_cons, List.not_mem_nil, or_false] at hσ
  rcases hσ with rfl | rfl | rfl | rfl
  · apply hconclude mobiusId
    · intro i; rw [mobiusAct_id]; rfl
    · intro i; rw [mobiusAct_id]; rfl
    · intro c
      refine ⟨0, 0, 0, fun i => ?_⟩
      rw [mobiusDeriv_id, one_mul]
      have : (Equiv.refl (Fin 4)).symm i = i := rfl
      rw [this, sub_self]
      cases q i <;> simp [pgl2Eval]
  · let τ1 := (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap 2 3)
    have ht0 : τ1 0 = 1 := by decide
    have ht1 : τ1 1 = 0 := by decide
    have ht2 : τ1 2 = 3 := by decide
    have ht3 : τ1 3 = 2 := by decide
    have hs0 : τ1.symm 0 = 1 := by decide
    have hs1 : τ1.symm 1 = 0 := by decide
    have hs2 : τ1.symm 2 = 3 := by decide
    have hs3 : τ1.symm 3 = 2 := by decide
    let h1 : Mobius K := ⟨lam, -lam, 1, -lam, by
      have : lam * (-lam) - (-lam) * 1 = lam * (1 - lam) := by
        rw [mul_one, mul_neg, sub_neg_eq_add, add_comm, mul_sub, mul_one, sub_eq_add_neg]
      rw [this]; exact mul_ne_zero hlam0 h1lam⟩
    have hh1 : ∀ i : Fin 4, mobiusAct h1 (q i) = q (τ1 i) :=
      fin4_all
        (by rw [ht0]; simp [q, h1, mobiusAct, hlam0'])
        (by rw [ht1]; simp [q, h1, mobiusAct, ← sub_eq_add_neg, h1lam])
        (by rw [ht2]; simp [q, h1, mobiusAct])
        (by rw [ht3]; simp [q, h1, mobiusAct])
    apply hconclude h1 hh1
    · intro i; rw [hh1]; revert i; exact fin4_all (by rw [ht0, ht1]) (by rw [ht1, ht0]) (by rw [ht2, ht3]) (by rw [ht3, ht2])
    · intro c
      let γ := c / (lam * (1 - lam))
      have hd3 : mobiusDeriv h1 (q 3) = -1 / (lam * (1 - lam)) := by
        simp only [q, h1, mobiusDeriv, one_mul, add_neg_cancel, ↓reduceIte]
        have hdet : lam * (-lam) - (-lam) * 1 = lam * (1 - lam) := by
          rw [mul_one, mul_neg, sub_neg_eq_add, add_comm, mul_sub, mul_one, sub_eq_add_neg]
        rw [hdet]
      refine ⟨0, -γ, γ, fin4_all
        (by change (if τ1.symm 0 = 3 then _ else 0) - _ = _; rw [hs0]; simp [q, pgl2Eval])
        (by change (if τ1.symm 1 = 3 then _ else 0) - _ = _; rw [hs1]; simp [q, pgl2Eval])
        (by
          change (if τ1.symm 2 = 3 then mobiusDeriv h1 (q 3) * c else 0) - (if (2 : Fin 4) = 3 then c else 0) = pgl2Eval 0 (-γ) γ (q 2)
          rw [hs2, hd3]
          simp only [q, pgl2Eval, γ, ↓reduceIte, show (2 : Fin 4) ≠ 3 by decide, sub_zero,
                     neg_mul, one_mul, div_eq_mul_inv, mul_comm, mul_neg])
        (by
          change (if τ1.symm 3 = 3 then mobiusDeriv h1 (q 3) * c else 0) - (if (3 : Fin 4) = 3 then c else 0) = pgl2Eval 0 (-γ) γ (q 3)
          rw [hs3]
          simp only [q, pgl2Eval, γ, show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, zero_sub, zero_add, neg_mul]
          have hcalc : -(c / (lam * (1 - lam)) * lam) + c / (lam * (1 - lam)) * (lam * lam) = -c := by
            have hfac : -(lam) + lam * lam = -(lam * (1 - lam)) := by
              rw [mul_sub, mul_one, neg_sub, sub_eq_add_neg, add_comm]
            rw [← mul_neg, ← mul_add, hfac, mul_neg, div_mul_cancel₀ _ (mul_ne_zero hlam0 h1lam)]
          exact hcalc.symm)⟩
  · let τ2 := (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)
    have ht0 : τ2 0 = 2 := by decide
    have ht1 : τ2 1 = 3 := by decide
    have ht2 : τ2 2 = 0 := by decide
    have ht3 : τ2 3 = 1 := by decide
    have hs0 : τ2.symm 0 = 2 := by decide
    have hs1 : τ2.symm 1 = 3 := by decide
    have hs2 : τ2.symm 2 = 0 := by decide
    have hs3 : τ2.symm 3 = 1 := by decide
    let h2 : Mobius K := ⟨0, lam, 1, 0, by rw [zero_mul, zero_sub, mul_one, neg_ne_zero]; exact hlam0⟩
    have hh2 : ∀ i : Fin 4, mobiusAct h2 (q i) = q (τ2 i) :=
      fin4_all
        (by rw [ht0]; simp [q, h2, mobiusAct])
        (by rw [ht1]; simp [q, h2, mobiusAct])
        (by rw [ht2]; simp [q, h2, mobiusAct])
        (by rw [ht3]; simp [q, h2, mobiusAct, hlam0'])
    apply hconclude h2 hh2
    · intro i; rw [hh2]; revert i; exact fin4_all (by rw [ht0, ht2]) (by rw [ht1, ht3]) (by rw [ht2, ht0]) (by rw [ht3, ht1])
    · intro c
      have hd3 : mobiusDeriv h2 (q 3) = -1 / lam := by
        simp only [q, h2, mobiusDeriv, one_mul, add_zero, hlam0', ↓reduceIte, zero_mul, mul_one, zero_sub]
        rw [neg_div, neg_div, div_mul_eq_div_div, div_self hlam0']
      refine ⟨0, -(c / lam), 0, fin4_all
        (by change (if τ2.symm 0 = 3 then _ else 0) - _ = _; rw [hs0]; simp [q, pgl2Eval])
        (by
          change (if τ2.symm 1 = 3 then mobiusDeriv h2 (q 3) * c else 0) - (if (1 : Fin 4) = 3 then c else 0) = pgl2Eval 0 (-(c / lam)) 0 (q 1)
          rw [hs1, hd3]
          simp only [q, pgl2Eval, ↓reduceIte, show (1 : Fin 4) ≠ 3 by decide, sub_zero, zero_add,
                     mul_one, add_zero, neg_mul, one_mul, div_eq_mul_inv, mul_comm, mul_neg])
        (by change (if τ2.symm 2 = 3 then _ else 0) - _ = _; rw [hs2]; simp [q, pgl2Eval])
        (by
          change (if τ2.symm 3 = 3 then mobiusDeriv h2 (q 3) * c else 0) - (if (3 : Fin 4) = 3 then c else 0) = pgl2Eval 0 (-(c / lam)) 0 (q 3)
          rw [hs3]
          simp only [q, pgl2Eval, show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte, zero_sub, zero_add,
                     zero_mul, add_zero, neg_mul, div_mul_cancel₀ _ hlam0'])⟩
  · let τ3 := (Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap 1 2)
    have ht0 : τ3 0 = 3 := by decide
    have ht1 : τ3 1 = 2 := by decide
    have ht2 : τ3 2 = 1 := by decide
    have ht3 : τ3 3 = 0 := by decide
    have hs0 : τ3.symm 0 = 3 := by decide
    have hs1 : τ3.symm 1 = 2 := by decide
    have hs2 : τ3.symm 2 = 1 := by decide
    have hs3 : τ3.symm 3 = 0 := by decide
    let h3 : Mobius K := ⟨1, -lam, 1, -1, by
      have : (1 : K) * (-1) - (-lam) * 1 = lam - 1 := by
        rw [one_mul, mul_one, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
      rw [this]; exact hlam1'⟩
    have hh3 : ∀ i : Fin 4, mobiusAct h3 (q i) = q (τ3 i) :=
      fin4_all
        (by rw [ht0]; simp [q, h3, mobiusAct])
        (by rw [ht1]; simp [q, h3, mobiusAct])
        (by rw [ht2]; simp [q, h3, mobiusAct])
        (by rw [ht3]; simp [q, h3, mobiusAct, ← sub_eq_add_neg, hlam1'])
    apply hconclude h3 hh3
    · intro i; rw [hh3]; revert i; exact fin4_all (by rw [ht0, ht3]) (by rw [ht1, ht2]) (by rw [ht2, ht1]) (by rw [ht3, ht0])
    · intro c
      have hd3 : mobiusDeriv h3 (q 3) = 1 / (lam - 1) := by
        simp only [q, h3, mobiusDeriv, one_mul, ← sub_eq_add_neg, hlam1', ↓reduceIte]
        have hdet : (-1 : K) - -lam * 1 = lam - 1 := by
          rw [mul_one, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
        rw [hdet, div_mul_eq_div_div, div_self hlam1']
      refine ⟨c / (lam - 1), -(c / (lam - 1)), 0, fin4_all
        (by
          change (if τ3.symm 0 = 3 then mobiusDeriv h3 (q 3) * c else 0) - (if (0 : Fin 4) = 3 then c else 0) = pgl2Eval (c / (lam - 1)) (-(c / (lam - 1))) 0 (q 0)
          rw [hs0, hd3]
          simp only [q, pgl2Eval, ↓reduceIte, show (0 : Fin 4) ≠ 3 by decide, sub_zero, zero_mul, add_zero,
                     div_eq_mul_inv, one_mul, mul_comm])
        (by change (if τ3.symm 1 = 3 then _ else 0) - _ = _; rw [hs1]; simp [q, pgl2Eval])
        (by change (if τ3.symm 2 = 3 then _ else 0) - _ = _; rw [hs2]; simp [q, pgl2Eval])
        (by
          change (if τ3.symm 3 = 3 then mobiusDeriv h3 (q 3) * c else 0) - (if (3 : Fin 4) = 3 then c else 0) = pgl2Eval (c / (lam - 1)) (-(c / (lam - 1))) 0 (q 3)
          rw [hs3]
          simp only [q, pgl2Eval, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, zero_sub, zero_mul, add_zero, neg_mul]
          have hcalc : c / (lam - 1) + -(c / (lam - 1) * lam) = -c := by
            rw [← sub_eq_add_neg, ← mul_one (c / (lam - 1)), mul_assoc, one_mul,
                ← mul_sub, ← neg_sub lam 1, mul_neg, div_mul_cancel₀ _ hlam1']
          exact hcalc.symm)⟩

/-! ### Part 2b: Effective Orbifold for `n ≥ 5` over `HasCharZero K` -/

private lemma natCast_mul_K {K : Type u} [Field K] (a b : ℕ) :
    ((a * b : ℕ) : K) = (a : K) * (b : K) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_add, Nat.cast_succ, ih, add_mul, one_mul]

private lemma intCast_mul_K {K : Type u} [Field K] (a b : ℤ) :
    ((a * b : ℤ) : K) = (a : K) * (b : K) := by
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb
  · rw [ha, hb, ← Int.natCast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, natCast_mul_K]
  · rw [ha, hb, Int.mul_neg, ← Int.natCast_mul, Int.cast_neg, Int.cast_neg,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, natCast_mul_K, mul_neg]
  · rw [ha, hb, Int.neg_mul, ← Int.natCast_mul, Int.cast_neg, Int.cast_neg,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, natCast_mul_K, neg_mul]
  · rw [ha, hb, Int.neg_mul_neg, ← Int.natCast_mul, Int.cast_neg, Int.cast_neg,
        Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, natCast_mul_K, neg_mul_neg]

/-- Under `HasCharZero K`, `ℤ → K` is injective. -/
private lemma intCast_inj_of_hasCharZero {K : Type u} [Field K] (hcz : HasCharZero K)
    {a b : ℤ} (h : (a : K) = (b : K)) : a = b := by
  have hsub : ((a - b : ℤ) : K) = 0 := by rw [Int.cast_sub, h, sub_self]
  have hnat : ((a - b).natAbs : K) = 0 := by
    rcases Int.natAbs_eq (a - b) with heq | heq
    · have := congrArg (Int.cast (R := K)) heq
      simp only [hsub, Int.cast_natCast] at this
      exact this.symm
    · have := congrArg (Int.cast (R := K)) heq
      simp only [hsub, Int.cast_neg, Int.cast_natCast] at this
      exact neg_eq_zero.1 this.symm
  have habs0 : (a - b).natAbs = 0 := by
    by_contra hne
    exact hcz _ hne hnat
  have hab0 : a - b = 0 := Int.natAbs_eq_zero.1 habs0
  omega

/-- Every Möbius transformation preserves the cross-ratio of 4 finite points whose images are finite. -/
private lemma mobiusAct_preserves_cr4 {K : Type u} [Field K] [DecidableEq K]
    (g : Mobius K) (z0 z1 z2 z3 w0 w1 w2 w3 : K)
    (h0 : mobiusAct g (some z0) = some w0)
    (h1 : mobiusAct g (some z1) = some w1)
    (h2 : mobiusAct g (some z2) = some w2)
    (h3 : mobiusAct g (some z3) = some w3) :
    ((w3 - w0) * (w1 - w2)) * ((z3 - z2) * (z1 - z0)) =
    ((w3 - w2) * (w1 - w0)) * ((z3 - z0) * (z1 - z2)) := by
  have hfin : ∀ z w : K, mobiusAct g (some z) = some w →
      g.c * z + g.d ≠ 0 ∧ w = (g.a * z + g.b) / (g.c * z + g.d) := by
    intro z w h
    simp only [mobiusAct] at h
    by_cases hd : g.c * z + g.d = 0
    · rw [if_pos hd] at h; cases h
    · rw [if_neg hd] at h; exact ⟨hd, (Option.some.inj h).symm⟩
  rcases hfin z0 w0 h0 with ⟨d0, hw0⟩
  rcases hfin z1 w1 h1 with ⟨d1, hw1⟩
  rcases hfin z2 w2 h2 with ⟨d2, hw2⟩
  rcases hfin z3 w3 h3 with ⟨d3, hw3⟩
  let D := g.a * g.d - g.b * g.c
  have hdiff : ∀ x y : K, g.c * x + g.d ≠ 0 → g.c * y + g.d ≠ 0 →
      (g.a * x + g.b) / (g.c * x + g.d) - (g.a * y + g.b) / (g.c * y + g.d) =
      (D * (x - y)) / ((g.c * x + g.d) * (g.c * y + g.d)) := by
    intro x y hx hy
    rw [div_sub_div _ _ hx hy]
    congr 1
    dsimp only [D]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
    have t1 : g.a * x * (g.c * y) = g.a * g.c * (x * y) := by
      rw [mul_assoc g.a, mul_left_comm x g.c y, ← mul_assoc]
    have t2 : g.c * x * (g.a * y) = g.a * g.c * (x * y) := by
      rw [mul_assoc g.c, mul_left_comm x g.a y, ← mul_assoc g.c g.a, mul_comm g.c g.a]
    have t3 : g.a * x * g.d = g.a * g.d * x := mul_right_comm g.a x g.d
    have t4 : g.b * (g.c * y) = g.b * g.c * y := (mul_assoc g.b g.c y).symm
    have t5 : g.d * (g.a * y) = g.a * g.d * y := by rw [← mul_assoc, mul_comm g.d g.a]
    have t6 : g.c * x * g.b = g.b * g.c * x := by rw [mul_comm (g.c * x) g.b, ← mul_assoc]
    have t7 : g.d * g.b = g.b * g.d := mul_comm g.d g.b
    rw [t1, t2, t3, t4, t5, t6, t7]
    simp only [sub_eq_add_neg, neg_add, add_assoc]
    rw [add_left_comm (g.a * g.c * (x * y)) (g.a * g.d * x),
        add_left_comm (g.a * g.c * (x * y)) (g.b * g.c * y),
        add_left_comm (g.a * g.c * (x * y)) (g.b * g.d),
        add_neg_cancel_left]
    rw [add_left_comm (g.b * g.d) (-(g.b * g.c * x)),
        add_left_comm (g.b * g.d) (-(g.a * g.d * y)),
        add_neg_cancel, add_zero, neg_neg]
    simp only [add_left_comm, add_comm]
  rw [hw0, hw1, hw2, hw3, hdiff z3 z0 d3 d0, hdiff z1 z2 d1 d2,
      hdiff z3 z2 d3 d2, hdiff z1 z0 d1 d0,
      div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div]
  have hden : (g.c * z3 + g.d) * (g.c * z0 + g.d) * ((g.c * z1 + g.d) * (g.c * z2 + g.d)) =
      (g.c * z3 + g.d) * (g.c * z2 + g.d) * ((g.c * z1 + g.d) * (g.c * z0 + g.d)) := by
    simp only [mul_left_comm, mul_comm]
  rw [hden]
  congr 1
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Powers of 2 helper: `2 ^ e * odd` uniquely determines the exponent `e`. -/
private lemma two_pow_mul_odd_eq {e1 e2 m1 m2 : ℕ}
    (hm1 : m1 % 2 = 1) (hm2 : m2 % 2 = 1)
    (heq : 2 ^ e1 * m1 = 2 ^ e2 * m2) : e1 = e2 := by
  have hpow_even : ∀ d : ℕ, 1 ≤ d → 2 ^ d % 2 = 0 := by
    intro d hd
    rw [← Nat.add_sub_cancel' hd, Nat.pow_add, Nat.pow_one]
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : 2 ^ e1 * m1 = 2 ^ e1 * (2 ^ (e2 - e1) * m2) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]; exact heq
    have hm : m1 = 2 ^ (e2 - e1) * m2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hdiv
    have h0 := hpow_even (e2 - e1) (by omega)
    have hmod : m1 % 2 = 0 := by rw [hm, Nat.mul_mod, h0]; simp
    omega
  · have hdiv : 2 ^ e2 * (2 ^ (e1 - e2) * m1) = 2 ^ e2 * m2 := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]; exact heq
    have hm : 2 ^ (e1 - e2) * m1 = m2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hdiv
    have h0 := hpow_even (e1 - e2) (by omega)
    have hmod : m2 % 2 = 0 := by rw [← hm, Nat.mul_mod, h0]; simp
    omega

/-- `3 ^ y - 3 ^ x` (`x < y`) uniquely determines both `x` and `y`. -/
private lemma three_pow_sub_inj {x1 y1 x2 y2 : ℕ} (h1 : x1 < y1) (h2 : x2 < y2)
    (heq : 3 ^ y1 - 3 ^ x1 = 3 ^ y2 - 3 ^ x2) : x1 = x2 ∧ y1 = y2 := by
  have hpow3 : ∀ d : ℕ, 1 ≤ d → 3 ^ d % 3 = 0 := by
    intro d hd
    rw [← Nat.add_sub_cancel' hd, Nat.pow_add, Nat.pow_one]
    omega
  have hfac : ∀ x y : ℕ, x < y → 3 ^ y - 3 ^ x = 3 ^ x * (3 ^ (y - x) - 1) ∧ (3 ^ (y - x) - 1) % 3 = 2 := by
    intro x y hxy
    have hpow : 3 ^ y = 3 ^ x * 3 ^ (y - x) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hxy)]
    have h3 : 3 ^ (y - x) % 3 = 0 := hpow3 (y - x) (by omega)
    have hpos : 1 ≤ 3 ^ (y - x) := Nat.one_le_pow _ _ (by omega)
    refine ⟨by rw [Nat.mul_sub, Nat.mul_one, hpow], ?_⟩
    omega
  rcases hfac x1 y1 h1 with ⟨hf1, hm1⟩
  rcases hfac x2 y2 h2 with ⟨hf2, hm2⟩
  rw [hf1, hf2] at heq
  have hx : x1 = x2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv : 3 ^ x1 * (3 ^ (y1 - x1) - 1) = 3 ^ x1 * (3 ^ (x2 - x1) * (3 ^ (y2 - x2) - 1)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]; exact heq
      have hm := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hdiv
      have h0 := hpow3 (x2 - x1) (by omega)
      have hmod : (3 ^ (y1 - x1) - 1) % 3 = 0 := by rw [hm, Nat.mul_mod, h0]; simp
      omega
    · have hdiv : 3 ^ x2 * (3 ^ (x1 - x2) * (3 ^ (y1 - x1) - 1)) = 3 ^ x2 * (3 ^ (y2 - x2) - 1) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]; exact heq
      have hm := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega)) hdiv
      have h0 := hpow3 (x1 - x2) (by omega)
      have hmod : (3 ^ (y2 - x2) - 1) % 3 = 0 := by rw [← hm, Nat.mul_mod, h0]; simp
      omega
  subst hx
  have hy_pow : 3 ^ y1 = 3 ^ y2 := by
    have h1' : 3 ^ x1 ≤ 3 ^ y1 := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt h1)
    have h2' : 3 ^ x1 ≤ 3 ^ y2 := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt h2)
    rw [← hf1, ← hf2] at heq
    omega
  exact ⟨rfl, Nat.pow_right_injective (by omega : 2 ≤ 3) hy_pow⟩

/-- Absolute value of `2 ^ (3 ^ b) - 2 ^ (3 ^ a)` factors as `2 ^ (3 ^ min a b) * odd`. -/
private lemma two_pow_three_pow_diff_val (a b : ℕ) (hab : a ≠ b) :
    ∃ m : ℕ, m % 2 = 1 ∧
      Int.natAbs (((2 ^ (3 ^ b) : ℕ) : ℤ) - ((2 ^ (3 ^ a) : ℕ) : ℤ)) = 2 ^ (3 ^ min a b) * m := by
  have hlt_case : ∀ x y : ℕ, x < y →
      ∃ m : ℕ, m % 2 = 1 ∧ 2 ^ (3 ^ y) - 2 ^ (3 ^ x) = 2 ^ (3 ^ x) * m := by
    intro x y hxy
    have h3 : 3 ^ x < 3 ^ y := Nat.pow_lt_pow_right (by omega) hxy
    have hge1 : 1 ≤ 3 ^ y - 3 ^ x := by omega
    refine ⟨2 ^ (3 ^ y - 3 ^ x) - 1, ?_, ?_⟩
    · have h2 : 2 ^ (3 ^ y - 3 ^ x) % 2 = 0 := by
        rw [← Nat.add_sub_cancel' hge1, Nat.pow_add, Nat.pow_one]; omega
      have hpos : 1 ≤ 2 ^ (3 ^ y - 3 ^ x) := Nat.one_le_pow _ _ (by omega)
      omega
    · rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt h3)]
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · rcases hlt_case a b hlt with ⟨m, hm, heq⟩
    have hle : 2 ^ (3 ^ a) ≤ 2 ^ (3 ^ b) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hlt))
    refine ⟨m, hm, ?_⟩
    rw [Nat.min_eq_left (Nat.le_of_lt hlt), ← heq, ← Int.ofNat_sub hle, Int.natAbs_natCast]
  · rcases hlt_case b a hgt with ⟨m, hm, heq⟩
    have hle : 2 ^ (3 ^ b) ≤ 2 ^ (3 ^ a) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hgt))
    refine ⟨m, hm, ?_⟩
    rw [Nat.min_eq_right (Nat.le_of_lt hgt), ← heq]
    have hsub : (((2 ^ (3 ^ b) : ℕ) : ℤ) - ((2 ^ (3 ^ a) : ℕ) : ℤ)) =
        -(((2 ^ (3 ^ a) - 2 ^ (3 ^ b) : ℕ) : ℤ)) := by
      rw [Int.ofNat_sub hle]; omega
    rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]

/-- **Part 2b**: For `HasCharZero K` and `5 ≤ n`, there exists `p : SmoothConfig K n`
with trivial isotropy `G_p = {1}`. -/
private theorem part2b_proved {K : Type u} [Field K] [DecidableEq K]
    (hcz : HasCharZero K) (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : SmoothConfig K n, ∀ σ : Equiv.Perm (Fin n),
      InSmoothIsotropy p σ → σ = Equiv.refl (Fin n) := by
  let a : ℕ → ℕ := fun k => 2 ^ (3 ^ k)
  have ha_strict : StrictMono a := fun i j hij =>
    Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) hij)
  let p : SmoothConfig K n :=
    { pts := fun k => some ((a k.1 : ℕ) : K)
      inj := fun i j h => by
        have hK : ((a i.1 : ℤ) : K) = ((a j.1 : ℤ) : K) := by
          simpa using Option.some.inj h
        have hZ : (a i.1 : ℤ) = (a j.1 : ℤ) := intCast_inj_of_hasCharZero hcz hK
        have hN : a i.1 = a j.1 := Int.ofNat.inj hZ
        exact Fin.ext (ha_strict.injective hN) }
  refine ⟨p, fun σ hσ => ?_⟩
  rcases hσ with ⟨g, hg⟩
  have hcr_int : ∀ (i j k l : Fin n),
      (((a (σ l).1 : ℤ) - (a (σ i).1 : ℤ)) * ((a (σ j).1 : ℤ) - (a (σ k).1 : ℤ))) *
      (((a l.1 : ℤ) - (a k.1 : ℤ)) * ((a j.1 : ℤ) - (a i.1 : ℤ))) =
      (((a (σ l).1 : ℤ) - (a (σ k).1 : ℤ)) * ((a (σ j).1 : ℤ) - (a (σ i).1 : ℤ))) *
      (((a l.1 : ℤ) - (a i.1 : ℤ)) * ((a j.1 : ℤ) - (a k.1 : ℤ))) := by
    intro i j k l
    have hcrK := mobiusAct_preserves_cr4 g
      ((a i.1 : ℕ) : K) ((a j.1 : ℕ) : K) ((a k.1 : ℕ) : K) ((a l.1 : ℕ) : K)
      ((a (σ i).1 : ℕ) : K) ((a (σ j).1 : ℕ) : K) ((a (σ k).1 : ℕ) : K) ((a (σ l).1 : ℕ) : K)
      (hg i) (hg j) (hg k) (hg l)
    apply intCast_inj_of_hasCharZero hcz
    simp only [intCast_mul_K, Int.cast_sub, Int.cast_natCast]
    exact hcrK
  have hval_eq : ∀ (i j k l : Fin n),
      i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      3 ^ min (σ l).1 (σ i).1 + 3 ^ min (σ j).1 (σ k).1 + 3 ^ min l.1 k.1 + 3 ^ min j.1 i.1 =
      3 ^ min (σ l).1 (σ k).1 + 3 ^ min (σ j).1 (σ i).1 + 3 ^ min l.1 i.1 + 3 ^ min j.1 k.1 := by
    intro i j k l hij hik hil hjk hjl hkl
    have habs := congrArg Int.natAbs (hcr_int i j k l)
    simp only [Int.natAbs_mul] at habs
    have hne : ∀ x y : Fin n, x ≠ y → (σ x).1 ≠ (σ y).1 :=
      fun x y hxy h => hxy (σ.injective (Fin.ext h))
    rcases two_pow_three_pow_diff_val (σ i).1 (σ l).1 (hne i l hil) with ⟨m1, hm1, e1⟩
    rcases two_pow_three_pow_diff_val (σ k).1 (σ j).1 (hne k j hjk.symm) with ⟨m2, hm2, e2⟩
    rcases two_pow_three_pow_diff_val k.1 l.1 (fun h => hkl (Fin.ext h)) with ⟨m3, hm3, e3⟩
    rcases two_pow_three_pow_diff_val i.1 j.1 (fun h => hij (Fin.ext h)) with ⟨m4, hm4, e4⟩
    rcases two_pow_three_pow_diff_val (σ k).1 (σ l).1 (hne k l hkl) with ⟨n1, hn1, f1⟩
    rcases two_pow_three_pow_diff_val (σ i).1 (σ j).1 (hne i j hij) with ⟨n2, hn2, f2⟩
    rcases two_pow_three_pow_diff_val i.1 l.1 (fun h => hil (Fin.ext h)) with ⟨n3, hn3, f3⟩
    rcases two_pow_three_pow_diff_val k.1 j.1 (fun h => hjk (Fin.ext h).symm) with ⟨n4, hn4, f4⟩
    dsimp only [a] at habs
    rw [e1, e2, e3, e4, f1, f2, f3, f4] at habs
    have hrearr : ∀ p1 p2 p3 p4 q1 q2 q3 q4 : ℕ,
        p1 * q1 * (p2 * q2) * (p3 * q3 * (p4 * q4)) = p1 * p2 * p3 * p4 * (q1 * q2 * (q3 * q4)) := by
      intro p1 p2 p3 p4 q1 q2 q3 q4
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    have hL :
        2 ^ (3 ^ min (σ i).1 (σ l).1) * m1 * (2 ^ (3 ^ min (σ k).1 (σ j).1) * m2) *
        (2 ^ (3 ^ min k.1 l.1) * m3 * (2 ^ (3 ^ min i.1 j.1) * m4)) =
        2 ^ (3 ^ min (σ i).1 (σ l).1 + 3 ^ min (σ k).1 (σ j).1 + 3 ^ min k.1 l.1 + 3 ^ min i.1 j.1) *
        (m1 * m2 * (m3 * m4)) := by
      simp only [Nat.pow_add]
      exact hrearr _ _ _ _ _ _ _ _
    have hR :
        2 ^ (3 ^ min (σ k).1 (σ l).1) * n1 * (2 ^ (3 ^ min (σ i).1 (σ j).1) * n2) *
        (2 ^ (3 ^ min i.1 l.1) * n3 * (2 ^ (3 ^ min k.1 j.1) * n4)) =
        2 ^ (3 ^ min (σ k).1 (σ l).1 + 3 ^ min (σ i).1 (σ j).1 + 3 ^ min i.1 l.1 + 3 ^ min k.1 j.1) *
        (n1 * n2 * (n3 * n4)) := by
      simp only [Nat.pow_add]
      exact hrearr _ _ _ _ _ _ _ _
    rw [hL, hR] at habs
    have hoddM : (m1 * m2 * (m3 * m4)) % 2 = 1 := by
      simp [Nat.mul_mod, hm1, hm2, hm3, hm4]
    have hoddN : (n1 * n2 * (n3 * n4)) % 2 = 1 := by
      simp [Nat.mul_mod, hn1, hn2, hn3, hn4]
    have hexp := two_pow_mul_odd_eq hoddM hoddN habs
    rw [Nat.min_comm (σ i).1 (σ l).1, Nat.min_comm (σ k).1 (σ j).1,
        Nat.min_comm k.1 l.1, Nat.min_comm i.1 j.1,
        Nat.min_comm (σ k).1 (σ l).1, Nat.min_comm (σ i).1 (σ j).1,
        Nat.min_comm i.1 l.1, Nat.min_comm k.1 j.1] at hexp
    exact hexp
  have hmid : ∀ (i j k l : Fin n), i.1 < j.1 → j.1 < k.1 → k.1 < l.1 →
      (∃ x ∈ [σ i, σ j, σ k, σ l], x.1 < j.1) ∧
      (∃ y ∈ [σ i, σ j, σ k, σ l], y.1 = j.1) ∧
      (∃ z ∈ [σ i, σ j, σ k, σ l], z.1 = k.1) ∧
      (∃ w ∈ [σ i, σ j, σ k, σ l], k.1 < w.1) := by
    intro i j k l hij hjk hkl
    have hval := hval_eq i j k l
      (fun h => by omega) (fun h => by omega) (fun h => by omega)
      (fun h => by omega) (fun h => by omega) (fun h => by omega)
    have hmin_li : min l.1 i.1 = i.1 := Nat.min_eq_right (by omega)
    have hmin_jk : min j.1 k.1 = j.1 := Nat.min_eq_left (by omega)
    have hmin_lk : min l.1 k.1 = k.1 := Nat.min_eq_right (by omega)
    have hmin_ji : min j.1 i.1 = i.1 := Nat.min_eq_right (by omega)
    rw [hmin_li, hmin_jk, hmin_lk, hmin_ji] at hval
    let u0 := (σ i).1; let u1 := (σ j).1; let u2 := (σ k).1; let u3 := (σ l).1
    have hu_disj : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by
      refine ⟨fun h => by have := σ.injective (Fin.ext h); omega,
              fun h => by have := σ.injective (Fin.ext h); omega,
              fun h => by have := σ.injective (Fin.ext h); omega,
              fun h => by have := σ.injective (Fin.ext h); omega,
              fun h => by have := σ.injective (Fin.ext h); omega,
              fun h => by have := σ.injective (Fin.ext h); omega⟩
    have hcancel_pair : ∀ (a b c d : ℕ),
        (a = c ∨ a = d ∨ b = c ∨ b = d) →
        3 ^ a + 3 ^ b + 3 ^ k.1 = 3 ^ c + 3 ^ d + 3 ^ j.1 →
        (a = c ∧ b = j.1 ∧ d = k.1) ∨ (a = d ∧ b = j.1 ∧ c = k.1) ∨
        (b = c ∧ a = j.1 ∧ d = k.1) ∨ (b = d ∧ a = j.1 ∧ c = k.1) := by
      intro a b c d hmatch heq
      have h3jk : 3 ^ j.1 < 3 ^ k.1 := Nat.pow_lt_pow_right (by omega) hjk
      rcases hmatch with rfl | rfl | rfl | rfl
      · have hbd : b < d := by
          by_contra hge
          have hle : 3 ^ d ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hsub : 3 ^ d - 3 ^ b = 3 ^ k.1 - 3 ^ j.1 := by omega
        rcases three_pow_sub_inj hbd hjk hsub with ⟨rfl, rfl⟩
        exact Or.inl ⟨rfl, rfl, rfl⟩
      · have hbc : b < c := by
          by_contra hge
          have hle : 3 ^ c ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hsub : 3 ^ c - 3 ^ b = 3 ^ k.1 - 3 ^ j.1 := by omega
        rcases three_pow_sub_inj hbc hjk hsub with ⟨rfl, rfl⟩
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · have had : a < d := by
          by_contra hge
          have hle : 3 ^ d ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hsub : 3 ^ d - 3 ^ a = 3 ^ k.1 - 3 ^ j.1 := by omega
        rcases three_pow_sub_inj had hjk hsub with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · have hac : a < c := by
          by_contra hge
          have hle : 3 ^ c ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hsub : 3 ^ c - 3 ^ a = 3 ^ k.1 - 3 ^ j.1 := by omega
        rcases three_pow_sub_inj hac hjk hsub with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    have hmatch : min u3 u0 = min u3 u2 ∨ min u3 u0 = min u1 u0 ∨
                  min u1 u2 = min u3 u2 ∨ min u1 u2 = min u1 u0 := by
      simp only [Nat.min_def]
      split_ifs <;> omega
    have hheq : 3 ^ min u3 u0 + 3 ^ min u1 u2 + 3 ^ k.1 =
        3 ^ min u3 u2 + 3 ^ min u1 u0 + 3 ^ j.1 := by
      dsimp only [u0, u1, u2, u3]
      omega
    have hcases := hcancel_pair _ _ _ _ hmatch hheq
    have hall4 : (u0 < j.1 ∨ u1 < j.1 ∨ u2 < j.1 ∨ u3 < j.1) ∧
                 (u0 = j.1 ∨ u1 = j.1 ∨ u2 = j.1 ∨ u3 = j.1) ∧
                 (u0 = k.1 ∨ u1 = k.1 ∨ u2 = k.1 ∨ u3 = k.1) ∧
                 (k.1 < u0 ∨ k.1 < u1 ∨ k.1 < u2 ∨ k.1 < u3) := by
      simp only [Nat.min_def] at hcases
      split_ifs at hcases <;> omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hall4.1 with h | h | h | h
      · exact ⟨σ i, by simp, h⟩
      · exact ⟨σ j, by simp, h⟩
      · exact ⟨σ k, by simp, h⟩
      · exact ⟨σ l, by simp, h⟩
    · rcases hall4.2.1 with h | h | h | h
      · exact ⟨σ i, by simp, h⟩
      · exact ⟨σ j, by simp, h⟩
      · exact ⟨σ k, by simp, h⟩
      · exact ⟨σ l, by simp, h⟩
    · rcases hall4.2.2.1 with h | h | h | h
      · exact ⟨σ i, by simp, h⟩
      · exact ⟨σ j, by simp, h⟩
      · exact ⟨σ k, by simp, h⟩
      · exact ⟨σ l, by simp, h⟩
    · rcases hall4.2.2.2 with h | h | h | h
      · exact ⟨σ i, by simp, h⟩
      · exact ⟨σ j, by simp, h⟩
      · exact ⟨σ k, by simp, h⟩
      · exact ⟨σ l, by simp, h⟩
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  let f4 : Fin n := ⟨4, by omega⟩
  have hm0123 := hmid f0 f1 f2 f3 (by dsimp [f0, f1]; omega) (by dsimp [f1, f2]; omega) (by dsimp [f2, f3]; omega)
  have hm0124 := hmid f0 f1 f2 f4 (by dsimp [f0, f1]; omega) (by dsimp [f1, f2]; omega) (by dsimp [f2, f4]; omega)
  have hmem012 : ∀ t : ℕ, t ≤ 2 → t = (σ f0).1 ∨ t = (σ f1).1 ∨ t = (σ f2).1 := by
    intro t ht
    have h3 : t = (σ f0).1 ∨ t = (σ f1).1 ∨ t = (σ f2).1 ∨ t = (σ f3).1 := by
      have hcase : ∃ x ∈ [σ f0, σ f1, σ f2, σ f3], x.1 = t := by
        by_cases ht0 : t = 0
        · rcases hm0123.1 with ⟨x, hx, hlt⟩; exact ⟨x, hx, by dsimp [f1] at hlt; omega⟩
        · by_cases ht1 : t = 1
          · rcases hm0123.2.1 with ⟨x, hx, heq⟩; exact ⟨x, hx, by dsimp [f1] at heq; omega⟩
          · rcases hm0123.2.2.1 with ⟨x, hx, heq⟩; exact ⟨x, hx, by dsimp [f2] at heq; omega⟩
      rcases hcase with ⟨x, hx, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have h4 : t = (σ f0).1 ∨ t = (σ f1).1 ∨ t = (σ f2).1 ∨ t = (σ f4).1 := by
      have hcase : ∃ x ∈ [σ f0, σ f1, σ f2, σ f4], x.1 = t := by
        by_cases ht0 : t = 0
        · rcases hm0124.1 with ⟨x, hx, hlt⟩; exact ⟨x, hx, by dsimp [f1] at hlt; omega⟩
        · by_cases ht1 : t = 1
          · rcases hm0124.2.1 with ⟨x, hx, heq⟩; exact ⟨x, hx, by dsimp [f1] at heq; omega⟩
          · rcases hm0124.2.2.1 with ⟨x, hx, heq⟩; exact ⟨x, hx, by dsimp [f2] at heq; omega⟩
      rcases hcase with ⟨x, hx, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have h34 : (σ f3).1 ≠ (σ f4).1 := fun h => by
      have := σ.injective (Fin.ext h); simp [f3, f4] at this
    rcases h3 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rcases h4 with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
      · exact False.elim (h34 (h.symm.trans h'))
  have h012_bound : (σ f0).1 ≤ 2 ∧ (σ f1).1 ≤ 2 ∧ (σ f2).1 ≤ 2 ∧ 2 < (σ f3).1 := by
    have h0 := hmem012 0 (by omega)
    have h1 := hmem012 1 (by omega)
    have h2 := hmem012 2 (by omega)
    have hd01 : (σ f0).1 ≠ (σ f1).1 := fun h => by have := σ.injective (Fin.ext h); simp [f0, f1] at this
    have hd02 : (σ f0).1 ≠ (σ f2).1 := fun h => by have := σ.injective (Fin.ext h); simp [f0, f2] at this
    have hd12 : (σ f1).1 ≠ (σ f2).1 := fun h => by have := σ.injective (Fin.ext h); simp [f1, f2] at this
    have hd03 : (σ f0).1 ≠ (σ f3).1 := fun h => by have := σ.injective (Fin.ext h); simp [f0, f3] at this
    have hd13 : (σ f1).1 ≠ (σ f3).1 := fun h => by have := σ.injective (Fin.ext h); simp [f1, f3] at this
    have hd23 : (σ f2).1 ≠ (σ f3).1 := fun h => by have := σ.injective (Fin.ext h); simp [f2, f3] at this
    omega
  have hv0123 := hval_eq f0 f1 f2 f3
    (by simp [f0, f1]) (by simp [f0, f2]) (by simp [f0, f3])
    (by simp [f1, f2]) (by simp [f1, f3]) (by simp [f2, f3])
  have hfix2 : (σ f2).1 = 2 := by
    have hmin30 : min (σ f3).1 (σ f0).1 = (σ f0).1 := Nat.min_eq_right (by omega)
    have hmin32 : min (σ f3).1 (σ f2).1 = (σ f2).1 := Nat.min_eq_right (by omega)
    have h0 := hmem012 0 (by omega); have h1 := hmem012 1 (by omega); have h2 := hmem012 2 (by omega)
    have hd01 : (σ f0).1 ≠ (σ f1).1 := fun h => by have := σ.injective (Fin.ext h); simp [f0, f1] at this
    have hd02 : (σ f0).1 ≠ (σ f2).1 := fun h => by have := σ.injective (Fin.ext h); simp [f0, f2] at this
    have hd12 : (σ f1).1 ≠ (σ f2).1 := fun h => by have := σ.injective (Fin.ext h); simp [f1, f2] at this
    rw [hmin30, hmin32] at hv0123
    have hmin_c : min f3.1 f2.1 = 2 ∧ min f1.1 f0.1 = 0 ∧ min f3.1 f0.1 = 0 ∧ min f1.1 f2.1 = 1 := by
      simp [f0, f1, f2, f3]
    rw [hmin_c.1, hmin_c.2.1, hmin_c.2.2.1, hmin_c.2.2.2] at hv0123
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    all_goals try omega
    all_goals (rw [← h0, ← h1, ← h2] at hv0123; simp at hv0123)
  have hfix01 : (σ f0).1 = 0 ∧ (σ f1).1 = 1 := by
    have h0 := hmem012 0 (by omega); have h1 := hmem012 1 (by omega)
    have hd01 : (σ f0).1 ≠ (σ f1).1 := fun h => by have := σ.injective (Fin.ext h); simp [f0, f1] at this
    by_cases hs0 : (σ f0).1 = 0
    · exact ⟨hs0, by omega⟩
    · have hs0' : (σ f0).1 = 1 := by omega
      have hs1' : (σ f1).1 = 0 := by omega
      exfalso
      have hcrZ := hcr_int f0 f1 f2 f3
      rw [hs0', hs1', hfix2] at hcrZ
      have ha01 : (a 0 : ℤ) < (a 1 : ℤ) := Int.ofNat_lt.2 (ha_strict (by omega))
      have ha12 : (a 1 : ℤ) < (a 2 : ℤ) := Int.ofNat_lt.2 (ha_strict (by omega))
      have ha23 : (a 2 : ℤ) < (a 3 : ℤ) := Int.ofNat_lt.2 (ha_strict (by omega))
      have ha2s3 : (a 2 : ℤ) < (a (σ f3).1 : ℤ) := Int.ofNat_lt.2 (ha_strict h012_bound.2.2.2)
      have hmul_pos_neg : ∀ x y : ℤ, 0 < x → y < 0 → x * y < 0 := fun x y hx hy => by
        have := Int.mul_pos hx (Int.neg_pos.2 hy); rw [Int.mul_neg] at this; omega
      have hmul_neg_pos : ∀ x y : ℤ, x < 0 → 0 < y → x * y < 0 := fun x y hx hy => by
        have := Int.mul_pos (Int.neg_pos.2 hx) hy; rw [Int.neg_mul] at this; omega
      have hmul_neg_neg : ∀ x y : ℤ, x < 0 → y < 0 → 0 < x * y := fun x y hx hy => by
        have := Int.mul_pos (Int.neg_pos.2 hx) (Int.neg_pos.2 hy); rwa [Int.neg_mul_neg] at this
      have hlhs_neg :
          (((a (σ f3).1 : ℤ) - (a 1 : ℤ)) * ((a 0 : ℤ) - (a 2 : ℤ))) *
          (((a 3 : ℤ) - (a 2 : ℤ)) * ((a 1 : ℤ) - (a 0 : ℤ))) < 0 :=
        hmul_neg_pos _ _ (hmul_pos_neg _ _ (by omega) (by omega))
          (Int.mul_pos (by omega) (by omega))
      have hrhs_pos :
          0 < (((a (σ f3).1 : ℤ) - (a 2 : ℤ)) * ((a 0 : ℤ) - (a 1 : ℤ))) *
          (((a 3 : ℤ) - (a 0 : ℤ)) * ((a 1 : ℤ) - (a 2 : ℤ))) :=
        hmul_neg_neg _ _ (hmul_pos_neg _ _ (by omega) (by omega))
          (hmul_pos_neg _ _ (by omega) (by omega))
      change (((a (σ f3).1 : ℤ) - (a 1 : ℤ)) * ((a 0 : ℤ) - (a 2 : ℤ))) *
          (((a 3 : ℤ) - (a 2 : ℤ)) * ((a 1 : ℤ) - (a 0 : ℤ))) =
          (((a (σ f3).1 : ℤ) - (a 2 : ℤ)) * ((a 0 : ℤ) - (a 1 : ℤ))) *
          (((a 3 : ℤ) - (a 0 : ℤ)) * ((a 1 : ℤ) - (a 2 : ℤ))) at hcrZ
      omega
  exact part1c_fix3_proved n p σ ⟨g, hg⟩
    ⟨f0, f1, f2, by simp [f0, f1], by simp [f0, f2], by simp [f1, f2],
     Fin.ext hfix01.1, Fin.ext hfix01.2, Fin.ext hfix2⟩

/-! ### Part 3a: Smooth-Stratum Fixed-Point Bound -/

/-- **Part 3a**: Every finite subgroup `H ≤ G_p` satisfies `∑_{σ ∈ H \ {1}} |Fix(σ)| ≤ 2 |H \ {1}|`. -/
private theorem part3a_proved {K : Type u} [Field K] [DecidableEq K]
    (n : ℕ) (p : SmoothConfig K n) (H : List (Equiv.Perm (Fin n)))
    (_hnd : H.Nodup) (hH : ∀ σ ∈ H, InSmoothIsotropy p σ) :
    (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).foldr
      (fun σ acc => (List.finRange n).countP (fun i => decide (σ i = i)) + acc) 0 ≤
    2 * (H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))).length := by
  let L := H.filter (fun σ => !(List.finRange n).all (fun i => decide (σ i = i)))
  have hle : ∀ σ ∈ L, (List.finRange n).countP (fun i => decide (σ i = i)) ≤ 2 := by
    intro σ hσ
    simp only [L, List.mem_filter, Bool.not_eq_true'] at hσ
    by_contra hgt
    let F := (List.finRange n).filter (fun i => decide (σ i = i))
    have hge3 : 3 ≤ F.length := by
      simp only [F, ← List.countP_eq_length_filter]; omega
    have hndF : F.Nodup := (List.nodup_finRange n).filter _
    have hmem : ∀ x ∈ F, σ x = x := by
      intro x hx; simp only [F, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
    match hF : F with
    | a :: b :: c :: _ =>
      rw [List.nodup_cons] at hndF
      have hab : a ≠ b := fun h => hndF.1 (by simp [h])
      have hac : a ≠ c := fun h => hndF.1 (by simp [h])
      have hndF2 := hndF.2
      rw [List.nodup_cons] at hndF2
      have hbc : b ≠ c := fun h => hndF2.1 (by simp [h])
      have hid : σ = Equiv.refl (Fin n) :=
        part1c_fix3_proved n p σ (hH σ hσ.1)
          ⟨a, b, c, hab, hac, hbc,
           hmem a (by simp), hmem b (by simp), hmem c (by simp)⟩
      have hall : (List.finRange n).all (fun i => decide (σ i = i)) = true := by
        rw [hid]; simp
      rw [hall] at hσ
      cases hσ.2
    | [] => simp at hge3
    | [_] => simp at hge3
    | [_, _] => simp at hge3
  calc L.foldr (fun σ acc => (List.finRange n).countP (fun i => decide (σ i = i)) + acc) 0
      ≤ L.foldr (fun _ acc => 2 + acc) 0 := foldr_add_le hle
    _ = 2 * L.length := foldr_add_const 2 L

/-! ### Part 3b: Octahedral `S₄` of Order 24 on `ℳ_{0,6}(K)` -/

private lemma inSmoothIsotropy_refl {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    (p : SmoothConfig K n) : InSmoothIsotropy p (Equiv.refl (Fin n)) :=
  ⟨mobiusId, fun i => by rw [mobiusAct_id]; rfl⟩

private lemma inSmoothIsotropy_trans {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    {p : SmoothConfig K n} {σ τ : Equiv.Perm (Fin n)}
    (hσ : InSmoothIsotropy p σ) (hτ : InSmoothIsotropy p τ) :
    InSmoothIsotropy p (σ.trans τ) := by
  rcases hσ with ⟨g, hg⟩
  rcases hτ with ⟨h, hh⟩
  refine ⟨mobiusMul h g, fun i => ?_⟩
  rw [mobiusAct_mul, hg i, hh (σ i)]
  rfl

/-- **Part 3b**: Over any field `K` with `2 ≠ 0` and `iK² = -1`, the octahedral group of order 24
is realized in `InSmoothIsotropy p` for `p = (∞, 0, 1, -1, iK, -iK) ∈ ℳ_{0,6}(K)`. -/
private theorem part3b_proved {K : Type u} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (iK : K) (hi : iK * iK = -1) :
    ∃ (p : SmoothConfig K 6) (G : List (Equiv.Perm (Fin 6))),
      G.Nodup ∧ G.length = 24 ∧ ∀ σ ∈ G, InSmoothIsotropy p σ := by
  have h1ne0 : (1 : K) ≠ 0 := one_ne_zero
  have hi0 : iK ≠ 0 := fun h => by rw [h, zero_mul] at hi; exact one_ne_zero (neg_eq_zero.1 hi.symm)
  have h1neg1 : (1 : K) ≠ -1 := fun h => h2 (by
    have : (1 : K) + 1 = 0 := by rw [← sub_neg_eq_add, ← h, sub_self]
    rwa [one_add_one_eq_two] at this)
  have hi1 : iK ≠ 1 := fun h => h1neg1 (by rw [← hi, h, mul_one])
  have hi_neg1 : iK ≠ -1 := fun h => h1neg1 (by
    have := hi; rw [h, neg_mul_neg, one_mul] at this; exact this)
  have hi_negi : iK ≠ -iK := fun h => by
    have hsum : (2 : K) * iK = 0 := by
      have h1 : iK + iK = 0 := by rw [← sub_neg_eq_add, ← h, sub_self]
      rw [← one_mul iK, ← add_mul, one_add_one_eq_two] at h1
      exact h1
    rcases mul_eq_zero.1 hsum with h20 | hi0'
    · exact h2 h20
    · exact hi0 hi0'
  let pts : Fin 6 → ProjLine K := fun k =>
    match k with
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some 0
    | ⟨2, _⟩ => some 1
    | ⟨3, _⟩ => some (-1)
    | ⟨4, _⟩ => some iK
    | ⟨5, _⟩ => some (-iK)
  have hp_inj : Function.Injective pts := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    match a, ha, b, hb with
    | 0, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
    | 2, _, 2, _ => rfl
    | 3, _, 3, _ => rfl
    | 4, _, 4, _ => rfl
    | 5, _, 5, _ => rfl
    | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
    | 1, _, 0, _ | 2, _, 0, _ | 3, _, 0, _ | 4, _, 0, _ | 5, _, 0, _ =>
      cases hab
    | 1, _, 2, _ => exact False.elim (h1ne0 (Option.some.inj hab).symm)
    | 2, _, 1, _ => exact False.elim (h1ne0 (Option.some.inj hab))
    | 1, _, 3, _ => exact False.elim (neg_ne_zero.2 h1ne0 (Option.some.inj hab).symm)
    | 3, _, 1, _ => exact False.elim (neg_ne_zero.2 h1ne0 (Option.some.inj hab))
    | 1, _, 4, _ => exact False.elim (hi0 (Option.some.inj hab).symm)
    | 4, _, 1, _ => exact False.elim (hi0 (Option.some.inj hab))
    | 1, _, 5, _ => exact False.elim (neg_ne_zero.2 hi0 (Option.some.inj hab).symm)
    | 5, _, 1, _ => exact False.elim (neg_ne_zero.2 hi0 (Option.some.inj hab))
    | 2, _, 3, _ => exact False.elim (h1neg1 (Option.some.inj hab))
    | 3, _, 2, _ => exact False.elim (h1neg1 (Option.some.inj hab).symm)
    | 2, _, 4, _ => exact False.elim (hi1 (Option.some.inj hab).symm)
    | 4, _, 2, _ => exact False.elim (hi1 (Option.some.inj hab))
    | 2, _, 5, _ => exact False.elim (hi_neg1 (neg_inj.1 (by rw [neg_neg]; exact (Option.some.inj hab).symm)))
    | 5, _, 2, _ => exact False.elim (hi_neg1 (neg_inj.1 (by rw [neg_neg]; exact Option.some.inj hab)))
    | 3, _, 4, _ => exact False.elim (hi_neg1 (Option.some.inj hab).symm)
    | 4, _, 3, _ => exact False.elim (hi_neg1 (Option.some.inj hab))
    | 3, _, 5, _ => exact False.elim (hi1 (neg_inj.1 (Option.some.inj hab).symm))
    | 5, _, 3, _ => exact False.elim (hi1 (neg_inj.1 (Option.some.inj hab)))
    | 4, _, 5, _ => exact False.elim (hi_negi (Option.some.inj hab))
    | 5, _, 4, _ => exact False.elim (hi_negi (Option.some.inj hab).symm)
  let p : SmoothConfig K 6 := ⟨pts, hp_inj⟩
  -- Generator r: z ↦ iK * z, perm (2 4 3 5)
  let rM : Mobius K := ⟨iK, 0, 0, 1, by simp [hi0]⟩
  let rP : Equiv.Perm (Fin 6) :=
    ((Equiv.swap (3 : Fin 6) 5).trans (Equiv.swap 4 3)).trans (Equiv.swap 2 4)
  have hr0 : rP 0 = 0 := by decide
  have hr1 : rP 1 = 1 := by decide
  have hr2 : rP 2 = 4 := by decide
  have hr3 : rP 3 = 5 := by decide
  have hr4 : rP 4 = 3 := by decide
  have hr5 : rP 5 = 2 := by decide
  have hr : InSmoothIsotropy p rP :=
    ⟨rM, fin6_all
      (by change mobiusAct rM (pts 0) = pts (rP 0); rw [hr0]; simp [pts, rM, mobiusAct])
      (by change mobiusAct rM (pts 1) = pts (rP 1); rw [hr1]; simp [pts, rM, mobiusAct])
      (by change mobiusAct rM (pts 2) = pts (rP 2); rw [hr2]; simp [pts, rM, mobiusAct])
      (by change mobiusAct rM (pts 3) = pts (rP 3); rw [hr3]; simp [pts, rM, mobiusAct])
      (by change mobiusAct rM (pts 4) = pts (rP 4); rw [hr4]; simp [pts, rM, mobiusAct, hi])
      (by change mobiusAct rM (pts 5) = pts (rP 5); rw [hr5]; simp [pts, rM, mobiusAct, hi])⟩
  -- Generator s: z ↦ (z - iK) / (z + iK), perm (0 2 5)(1 3 4)
  let sM : Mobius K := ⟨1, -iK, 1, iK, by
    have : (1 : K) * iK - (-iK) * 1 = 2 * iK := by
      rw [one_mul, mul_one, sub_neg_eq_add, two_mul]
    rw [this]; exact mul_ne_zero h2 hi0⟩
  let sP : Equiv.Perm (Fin 6) :=
    ((Equiv.swap (2 : Fin 6) 5).trans (Equiv.swap 0 2)).trans
    ((Equiv.swap (3 : Fin 6) 4).trans (Equiv.swap 1 3))
  have hs0 : sP 0 = 2 := by decide
  have hs1 : sP 1 = 3 := by decide
  have hs2 : sP 2 = 5 := by decide
  have hs3 : sP 3 = 4 := by decide
  have hs4 : sP 4 = 1 := by decide
  have hs5 : sP 5 = 0 := by decide
  have hs : InSmoothIsotropy p sP := by
    have h1pi : (1 : K) + iK ≠ 0 := fun h => hi_neg1 (eq_neg_of_add_eq_zero_right h)
    have h1mi : (-1 : K) + iK ≠ 0 := fun h => hi1 (by
      have := eq_neg_of_add_eq_zero_right h; rwa [neg_neg] at this)
    have hdiv1 : (1 + -iK) / (1 + iK) = -iK := by
      rw [div_eq_iff h1pi, mul_add, mul_one, neg_mul, hi, neg_neg, add_comm]
    have hdiv2 : (-1 + -iK) / (-1 + iK) = iK := by
      rw [div_eq_iff h1mi, mul_add, mul_neg, mul_one, hi, add_comm]
    have h2i : iK + iK ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2 hi0
    refine ⟨sM, fin6_all
      (by change mobiusAct sM (pts 0) = pts (sP 0); rw [hs0]; simp [pts, sM, mobiusAct])
      (by change mobiusAct sM (pts 1) = pts (sP 1); rw [hs1]; simp [pts, sM, mobiusAct, hi0])
      (by change mobiusAct sM (pts 2) = pts (sP 2); rw [hs2]; simp [pts, sM, mobiusAct, h1pi, hdiv1])
      (by change mobiusAct sM (pts 3) = pts (sP 3); rw [hs3]; simp [pts, sM, mobiusAct, h1mi, hdiv2])
      (by change mobiusAct sM (pts 4) = pts (sP 4); rw [hs4]; simp [pts, sM, mobiusAct, h2i])
      (by change mobiusAct sM (pts 5) = pts (sP 5); rw [hs5]; simp [pts, sM, mobiusAct])⟩
  let r0 := Equiv.refl (Fin 6)
  let r1 := rP
  let r2 := rP.trans rP
  let r3 := r2.trans rP
  let c0 := r0
  let c1 := sP
  let c2 := sP.trans sP
  let c3 := sP.trans r1
  let c4 := sP.trans r2
  let c5 := (sP.trans r1).trans sP
  let rs := [r0, r1, r2, r3]
  let cs := [c0, c1, c2, c3, c4, c5]
  let G : List (Equiv.Perm (Fin 6)) := rs.flatMap (fun a => cs.map (fun b => a.trans b))
  have hGnd : G.Nodup := by
    have nodup_of_map : ∀ (f : Equiv.Perm (Fin 6) → Fin 6 × Fin 6) (l : List (Equiv.Perm (Fin 6))),
        (l.map f).Nodup → l.Nodup := by
      intro f l h
      induction l with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        rw [List.map_cons, List.nodup_cons] at h
        exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩
    have hmap : (G.map (fun σ => (σ 0, σ 2))).Nodup := by
      simp only [G, rs, cs, r0, r1, r2, r3, c0, c1, c2, c3, c4, c5,
        List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, List.cons_append, List.nil_append,
        Equiv.refl_apply, Equiv.trans_apply,
        hr0, hr1, hr2, hr3, hr4, hr5, hs0, hs1, hs2, hs3, hs4, hs5]
      decide
    exact nodup_of_map (fun σ => (σ 0, σ 2)) G hmap
  have hGlen : G.length = 24 := by rfl
  have hr_all : ∀ a ∈ rs, InSmoothIsotropy p a := by
    intro a ha
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact inSmoothIsotropy_refl p
    · exact hr
    · exact inSmoothIsotropy_trans hr hr
    · exact inSmoothIsotropy_trans (inSmoothIsotropy_trans hr hr) hr
  have hc_all : ∀ b ∈ cs, InSmoothIsotropy p b := by
    intro b hb
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact inSmoothIsotropy_refl p
    · exact hs
    · exact inSmoothIsotropy_trans hs hs
    · exact inSmoothIsotropy_trans hs hr
    · exact inSmoothIsotropy_trans hs (inSmoothIsotropy_trans hr hr)
    · exact inSmoothIsotropy_trans (inSmoothIsotropy_trans hs hr) hs
  refine ⟨p, G, hGnd, hGlen, fun σ hσ => ?_⟩
  simp only [G, List.mem_flatMap, List.mem_map] at hσ
  rcases hσ with ⟨a, ha, b, hb, rfl⟩
  exact inSmoothIsotropy_trans (hr_all a ha) (hc_all b hb)


/-! ### Section 4: Parts 4c, 4d, 5a, 5b, 5c and Final Assembly -/

private lemma natCast_inj_hz {K : Type u} [Field K] (hcz : HasCharZero K) {a b : ℕ}
    (h : (a : K) = (b : K)) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : b - a ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
    have h0 : ((b - a : ℕ) : K) = 0 := by
      have : ((b - a : ℕ) : K) + (a : K) = (b : K) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
      rw [h] at this
      exact add_right_cancel (this.trans (zero_add _).symm)
    exact hcz (b - a) hpos h0
  · have hpos : a - b ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hgt)
    have h0 : ((a - b : ℕ) : K) = 0 := by
      have : ((a - b : ℕ) : K) + (b : K) = (a : K) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt hgt)]
      rw [h] at this
      exact add_right_cancel (this.trans (zero_add _).symm)
    exact hcz (a - b) hpos h0

private def swap01Mobius {K : Type u} [Field K] : Mobius K where
  a := -1
  b := 1
  c := 0
  d := 1
  det_ne := by simp

private lemma swap01Mobius_none {K : Type u} [Field K] [DecidableEq K] :
    mobiusAct (swap01Mobius (K := K)) none = none := by
  simp [swap01Mobius, mobiusAct]

private lemma swap01Mobius_zero {K : Type u} [Field K] [DecidableEq K] :
    mobiusAct (swap01Mobius (K := K)) (some 0) = some 1 := by
  simp [swap01Mobius, mobiusAct]

private lemma swap01Mobius_one {K : Type u} [Field K] [DecidableEq K] :
    mobiusAct (swap01Mobius (K := K)) (some 1) = some 0 := by
  simp [swap01Mobius, mobiusAct]

private lemma swap01Mobius_deriv_none {K : Type u} [Field K] [DecidableEq K] :
    mobiusDeriv (swap01Mobius (K := K)) none = -1 := by
  simp [swap01Mobius, mobiusDeriv]

private lemma countP_eq_one_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {a : α} (ha : a ∈ l) :
    l.countP (fun x => decide (x = a)) = 1 := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | hat
    · have hz : t.countP (fun z => decide (z = a)) = 0 := by
        rw [List.countP_eq_zero]
        intro z hz
        simp only [decide_eq_true_eq]
        exact fun h => hnd.1 (h ▸ hz)
      rw [hz]; simp
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hat)
      simp [hne, ih hnd.2 hat]

private lemma countP_or_disj {α : Type*} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x, p x = true → q x = false) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
    cases hp : p x
    · cases hq : q x
      · simp
      · simp; omega
    · rw [hdisj x hp]; simp; omega

private lemma countP_eq_two_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {a b : α} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) :
    l.countP (fun x => decide (x = a ∨ x = b)) = 2 := by
  have heq : (fun x => decide (x = a ∨ x = b)) = (fun x => decide (x = a) || decide (x = b)) := by
    funext x; by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]
  rw [heq, countP_or_disj l (fun x => decide (x = a)) (fun x => decide (x = b))
      (fun x hx => by simp only [decide_eq_true_eq] at hx; subst hx; simp [hab]),
      countP_eq_one_of_nodup hnd ha, countP_eq_one_of_nodup hnd hb]

private lemma countP_add_not {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

private def oneEdgeSwapCurve {K : Type u} [Field K] [DecidableEq K]
    (hcz : HasCharZero K) {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    StableCurve K n where
  numEdges := 1
  end0 := fun _ => (0 : Fin 2)
  end1 := fun _ => (1 : Fin 2)
  no_loop := fun _ => by decide
  connected := fun u v => by
    match u, v with
    | ⟨0, _⟩, ⟨0, _⟩ => exact DualReach.refl 0
    | ⟨1, _⟩, ⟨1, _⟩ => exact DualReach.refl 1
    | ⟨0, _⟩, ⟨1, _⟩ => exact DualReach.step (DualReach.refl 0) ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    | ⟨1, _⟩, ⟨0, _⟩ => exact DualReach.step (DualReach.refl 1) ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  markVert := fun k => if k = i ∨ k = j then (0 : Fin 2) else (1 : Fin 2)
  markPos := fun k => if k = i then some (0 : K) else if k = j then some (1 : K) else some ((k.1 : ℕ) : K)
  nodePos0 := fun _ => none
  nodePos1 := fun _ => none
  mark_disj := fun k1 k2 hv hpos => by
    by_cases h1 : k1 = i ∨ k1 = j
    · by_cases h2 : k2 = i ∨ k2 = j
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · rfl
        · simp [hij.symm] at hpos
        · simp [hij.symm] at hpos
        · rfl
      · simp [h1, h2] at hv
    · by_cases h2 : k2 = i ∨ k2 = j
      · simp [h1, h2] at hv
      · have h1i : k1 ≠ i := fun h => h1 (Or.inl h)
        have h1j : k1 ≠ j := fun h => h1 (Or.inr h)
        have h2i : k2 ≠ i := fun h => h2 (Or.inl h)
        have h2j : k2 ≠ j := fun h => h2 (Or.inr h)
        simp only [h1i, h1j, h2i, h2j, ↓reduceIte] at hpos
        exact Fin.ext (natCast_inj_hz hcz (Option.some.inj hpos))
  node0_disj := fun e1 e2 _ _ => Fin.ext (by omega)
  node1_disj := fun e1 e2 _ _ => Fin.ext (by omega)
  node01_disj := fun _ _ h => by simp at h
  mark_node0_disj := fun k _ _ h => by split_ifs at h
  mark_node1_disj := fun k _ _ h => by split_ifs at h
  stable := fun v => by
    have h2 : (List.finRange n).countP (fun k : Fin n => decide (k = i ∨ k = j)) = 2 :=
      countP_eq_two_of_nodup (List.nodup_finRange n) hij (List.mem_finRange i) (List.mem_finRange j)
    match v with
    | ⟨0, _⟩ =>
      have hm : (List.finRange n).countP
          (fun k : Fin n => decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = (0 : Fin 2))) = 2 := by
        have heq : (fun k : Fin n => decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = (0 : Fin 2))) =
            (fun k : Fin n => decide (k = i ∨ k = j)) := by
          funext k; by_cases h : k = i ∨ k = j <;> simp [h]
        rw [heq, h2]
      have he0 : (List.finRange 1).countP (fun _ : Fin 1 => decide ((0 : Fin 2) = (0 : Fin 2))) = 1 := by decide
      have he1 : (List.finRange 1).countP (fun _ : Fin 1 => decide ((1 : Fin 2) = (0 : Fin 2))) = 0 := by decide
      show (List.finRange n).countP
          (fun k : Fin n => decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = (0 : Fin 2))) +
        (List.finRange 1).countP (fun _ : Fin 1 => decide ((0 : Fin 2) = (0 : Fin 2))) +
        (List.finRange 1).countP (fun _ : Fin 1 => decide ((1 : Fin 2) = (0 : Fin 2))) ≥ 3
      rw [hm, he0, he1]
    | ⟨1, _⟩ =>
      have htot := countP_add_not (List.finRange n) (fun k : Fin n => decide (k = i ∨ k = j))
      rw [List.length_finRange, h2] at htot
      have hm : (List.finRange n).countP
          (fun k : Fin n => decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = (1 : Fin 2))) = n - 2 := by
        have heq : (fun k : Fin n => decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = (1 : Fin 2))) =
            (fun k : Fin n => !decide (k = i ∨ k = j)) := by
          funext k; by_cases h : k = i ∨ k = j <;> simp [h]
        rw [heq]; omega
      have he0 : (List.finRange 1).countP (fun _ : Fin 1 => decide ((0 : Fin 2) = (1 : Fin 2))) = 0 := by decide
      have he1 : (List.finRange 1).countP (fun _ : Fin 1 => decide ((1 : Fin 2) = (1 : Fin 2))) = 1 := by decide
      show (List.finRange n).countP
          (fun k : Fin n => decide ((if k = i ∨ k = j then (0 : Fin 2) else 1) = (1 : Fin 2))) +
        (List.finRange 1).countP (fun _ : Fin 1 => decide ((0 : Fin 2) = (1 : Fin 2))) +
        (List.finRange 1).countP (fun _ : Fin 1 => decide ((1 : Fin 2) = (1 : Fin 2))) ≥ 3
      rw [hm, he0, he1]; omega

private def oneEdgeSwapAut {K : Type u} [Field K] [DecidableEq K]
    (hcz : HasCharZero K) {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    StableCurveAut (oneEdgeSwapCurve hcz hn i j hij) where
  perm := Equiv.swap i j
  vertPerm := Equiv.refl (Fin 2)
  edgePerm := Equiv.refl (Fin 1)
  edgeFlip := fun _ => false
  compMap := fun v => if v = 0 then swap01Mobius else mobiusId
  mark_vert_compat := fun k => by
    show (if Equiv.swap i j k = i ∨ Equiv.swap i j k = j then (0 : Fin 2) else 1) =
         (if k = i ∨ k = j then (0 : Fin 2) else 1)
    by_cases hki : k = i
    · subst hki; simp
    · by_cases hkj : k = j
      · subst hkj; simp
      · have hne : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
        rw [hne]
  mark_pos_compat := fun k => by
    show mobiusAct (if (if k = i ∨ k = j then (0 : Fin 2) else 1) = 0 then swap01Mobius else mobiusId)
        (if k = i then some (0 : K) else if k = j then some (1 : K) else some ((k.1 : ℕ) : K)) =
      if Equiv.swap i j k = i then some (0 : K) else if Equiv.swap i j k = j then some (1 : K) else some (((Equiv.swap i j k).1 : ℕ) : K)
    by_cases hki : k = i
    · subst hki; simp [hij.symm, swap01Mobius_zero]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm, swap01Mobius_one]
      · have hne : Equiv.swap i j k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
        simp [hki, hkj, hne, mobiusAct_id]
  edge_compat := fun _ => by
    refine ⟨rfl, rfl, swap01Mobius_none, mobiusAct_id none⟩

/-! ### Part 4c: Boundary Transpositions for `n ≥ 4` -/

private theorem part4c_proved {K : Type u} [Field K] [DecidableEq K]
    (hcz : HasCharZero K) (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ∃ C : StableCurve K n, C.numEdges = 1 ∧ InCurveIsotropy C (Equiv.swap i j) :=
  ⟨oneEdgeSwapCurve hcz hn i j hij, rfl, ⟨oneEdgeSwapAut hcz hn i j hij, rfl⟩⟩

/-! ### Part 4d: Exponential `C₂^k` Boundary Isotropy on `M̄_{0,2k}` for `k ≥ 2` -/

private def maskFun (k : ℕ) (mask : Fin k → Bool) (x : Fin (2 * k)) : Fin (2 * k) :=
  if mask ⟨x.1 / 2, by have := x.2; omega⟩ then
    if h : x.1 % 2 = 0 then ⟨x.1 + 1, by have := x.2; omega⟩ else ⟨x.1 - 1, by have := x.2; omega⟩
  else x

private lemma maskFun_invol (k : ℕ) (mask : Fin k → Bool) (x : Fin (2 * k)) :
    maskFun k mask (maskFun k mask x) = x := by
  have hx := x.2
  unfold maskFun
  by_cases hm : mask ⟨x.1 / 2, by omega⟩ = true
  · by_cases hp : x.1 % 2 = 0
    · have hdiv : (x.1 + 1) / 2 = x.1 / 2 := by omega
      have hmod : (x.1 + 1) % 2 ≠ 0 := by omega
      have hidx : (⟨(x.1 + 1) / 2, by omega⟩ : Fin k) = ⟨x.1 / 2, by omega⟩ := Fin.ext hdiv
      simp only [hm, hp, ↓reduceIte, ↓reduceDIte, hidx, hmod]
      exact Fin.ext (Nat.add_sub_cancel x.1 1)
    · have hdiv : (x.1 - 1) / 2 = x.1 / 2 := by omega
      have hmod : (x.1 - 1) % 2 = 0 := by omega
      have hidx : (⟨(x.1 - 1) / 2, by omega⟩ : Fin k) = ⟨x.1 / 2, by omega⟩ := Fin.ext hdiv
      simp only [hm, hp, ↓reduceIte, ↓reduceDIte, hidx, hmod]
      exact Fin.ext (by dsimp; omega)
  · simp [hm]

private def maskPerm (k : ℕ) (mask : Fin k → Bool) : Equiv.Perm (Fin (2 * k)) where
  toFun := maskFun k mask
  invFun := maskFun k mask
  left_inv := maskFun_invol k mask
  right_inv := maskFun_invol k mask

private lemma maskPerm_inj (k : ℕ) {m1 m2 : Fin k → Bool}
    (h : maskPerm k m1 = maskPerm k m2) : m1 = m2 := by
  funext e
  have he := e.2
  have hev : maskPerm k m1 ⟨2 * e.1, by omega⟩ = maskPerm k m2 ⟨2 * e.1, by omega⟩ :=
    congrArg (fun σ => σ ⟨2 * e.1, by omega⟩) h
  dsimp only [maskPerm, Equiv.coe_fn_mk, maskFun] at hev
  have hdiv : (⟨2 * e.1 / 2, by omega⟩ : Fin k) = e := Fin.ext (by dsimp; omega)
  have hmod : (2 * e.1) % 2 = 0 := by omega
  simp only [hdiv, hmod, ↓reduceDIte] at hev
  cases hm1 : m1 e <;> cases hm2 : m2 e
  · rfl
  · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte] at hev
    exact False.elim (by have := congrArg Fin.val hev; dsimp at this; omega)
  · simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte] at hev
    exact False.elim (by have := congrArg Fin.val hev; dsimp at this; omega)
  · rfl

private def allMasks : (k : ℕ) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    (allMasks k).map (fun f i => if h : i.1 < k then f ⟨i.1, h⟩ else false) ++
    (allMasks k).map (fun f i => if h : i.1 < k then f ⟨i.1, h⟩ else true)

private lemma allMasks_length (k : ℕ) : (allMasks k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allMasks, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ, Nat.mul_two]

private lemma allMasks_nodup (k : ℕ) : (allMasks k).Nodup := by
  induction k with
  | zero => simp [allMasks]
  | succ k ih =>
    simp only [allMasks, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_on ih (fun f1 _ f2 _ heq => by
        funext i
        have := congrFun heq ⟨i.1, by have := i.2; omega⟩
        simp only [i.2, ↓reduceDIte] at this
        exact this)
    · exact nodup_map_on ih (fun f1 _ f2 _ heq => by
        funext i
        have := congrFun heq ⟨i.1, by have := i.2; omega⟩
        simp only [i.2, ↓reduceDIte] at this
        exact this)
    · intro a ha b hb hab
      rw [List.mem_map] at ha hb
      rcases ha with ⟨f1, _, rfl⟩
      rcases hb with ⟨f2, _, rfl⟩
      have := congrFun hab ⟨k, Nat.lt_succ_self k⟩
      simp at this

private lemma countP_ge_two_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup) (p : α → Bool)
    {a b : α} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l) (hpa : p a = true) (hpb : p b = true) :
    2 ≤ l.countP p := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.countP_cons]
    have hcount_ge_one : ∀ y ∈ t, p y = true → 1 ≤ t.countP p := by
      intro y hy hpy
      exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨y, hy, hpy⟩)
    rcases List.mem_cons.mp ha with rfl | hat
    · rcases List.mem_cons.mp hb with rfl | hbt
      · exact False.elim (hab rfl)
      · have h1 := hcount_ge_one b hbt hpb
        rw [hpa]; dsimp; omega
    · rcases List.mem_cons.mp hb with rfl | hbt
      · have h1 := hcount_ge_one a hat hpa
        rw [hpb]; dsimp; omega
      · have h2 := ih hnd.2 hat hbt
        cases p x <;> dsimp <;> omega

private theorem part4d_proved {K : Type u} [Field K] [DecidableEq K]
    (hcz : HasCharZero K) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (C : StableCurve K (2 * k)) (G : List (Equiv.Perm (Fin (2 * k)))),
      G.Nodup ∧ G.length = 2 ^ k ∧ ∀ σ ∈ G, InCurveIsotropy C σ := by
  let G : List (Equiv.Perm (Fin (2 * k))) := (allMasks k).map (maskPerm k)
  have hGnd : G.Nodup := nodup_map_on (allMasks_nodup k) (fun m1 _ m2 _ h => maskPerm_inj k h)
  have hGlen : G.length = 2 ^ k := by rw [List.length_map, allMasks_length]
  by_cases hk2 : k = 2
  · subst hk2
    let C : StableCurve K (2 * 2) :=
      { numEdges := 1
        end0 := fun _ => (0 : Fin 2)
        end1 := fun _ => (1 : Fin 2)
        no_loop := fun _ => by decide
        connected := fun u v => by
          match u, v with
          | ⟨0, _⟩, ⟨0, _⟩ => exact DualReach.refl 0
          | ⟨1, _⟩, ⟨1, _⟩ => exact DualReach.refl 1
          | ⟨0, _⟩, ⟨1, _⟩ => exact DualReach.step (DualReach.refl 0) ⟨0, Or.inl ⟨rfl, rfl⟩⟩
          | ⟨1, _⟩, ⟨0, _⟩ => exact DualReach.step (DualReach.refl 1) ⟨0, Or.inr ⟨rfl, rfl⟩⟩
        markVert := fun x => ⟨x.1 / 2, by omega⟩
        markPos := fun x => if x.1 % 2 = 0 then some (0 : K) else some (1 : K)
        nodePos0 := fun _ => none
        nodePos1 := fun _ => none
        mark_disj := fun x y hv hpos => by
          have hdiv : x.1 / 2 = y.1 / 2 := congrArg Fin.val hv
          by_cases hx : x.1 % 2 = 0 <;> by_cases hy : y.1 % 2 = 0
          · exact Fin.ext (by omega)
          · simp [hx, hy] at hpos
          · simp [hx, hy] at hpos
          · exact Fin.ext (by omega)
        node0_disj := fun e1 e2 _ _ => Fin.ext (by omega)
        node1_disj := fun e1 e2 _ _ => Fin.ext (by omega)
        node01_disj := fun _ _ h => by simp at h
        mark_node0_disj := fun _ _ _ h => by split_ifs at h
        mark_node1_disj := fun _ _ _ h => by split_ifs at h
        stable := fun v => by
          have h0 : v = 0 ∨ v = 1 := by
            match v with
            | ⟨0, _⟩ => left; rfl
            | ⟨1, _⟩ => right; rfl
          rcases h0 with rfl | rfl <;> decide }
    refine ⟨C, G, hGnd, hGlen, fun σ hσ => ?_⟩
    rw [List.mem_map] at hσ
    rcases hσ with ⟨mask, _, rfl⟩
    refine ⟨{
      perm := maskPerm 2 mask
      vertPerm := Equiv.refl (Fin 2)
      edgePerm := Equiv.refl (Fin 1)
      edgeFlip := fun _ => false
      compMap := fun v => if mask v then swap01Mobius else mobiusId
      mark_vert_compat := fun x => by
        have hx := x.2
        show (⟨(maskFun 2 mask x).1 / 2, _⟩ : Fin 2) = ⟨x.1 / 2, _⟩
        unfold maskFun
        by_cases hm : mask ⟨x.1 / 2, by omega⟩ = true
        · by_cases hp : x.1 % 2 = 0
          · simp only [hm, hp, ↓reduceIte, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          · simp only [hm, hp, ↓reduceIte, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
        · simp [hm]
      mark_pos_compat := fun x => by
        have hx := x.2
        show mobiusAct (if mask ⟨x.1 / 2, _⟩ then swap01Mobius else mobiusId)
            (if x.1 % 2 = 0 then some (0 : K) else some (1 : K)) =
          if (maskFun 2 mask x).1 % 2 = 0 then some (0 : K) else some (1 : K)
        unfold maskFun
        by_cases hm : mask ⟨x.1 / 2, by omega⟩ = true
        · by_cases hp : x.1 % 2 = 0
          · have hmod : (x.1 + 1) % 2 ≠ 0 := by omega
            simp [hm, hp, hmod, swap01Mobius_zero]
          · have hmod : (x.1 - 1) % 2 = 0 := by omega
            simp [hm, hp, hmod, swap01Mobius_one]
        · simp [hm, mobiusAct_id]
      edge_compat := fun _ => by
        refine ⟨rfl, rfl, ?_, ?_⟩
        · show mobiusAct (if mask 0 = true then swap01Mobius else mobiusId) none = none
          by_cases hm : mask 0 = true <;> simp [hm, swap01Mobius_none, mobiusAct_id]
        · show mobiusAct (if mask 1 = true then swap01Mobius else mobiusId) none = none
          by_cases hm : mask 1 = true <;> simp [hm, swap01Mobius_none, mobiusAct_id]
    }, rfl⟩
  · have hk3 : 3 ≤ k := by omega
    let end0F : Fin k → Fin (k + 1) := fun e => ⟨e.1, by have := e.2; omega⟩
    let end1F : Fin k → Fin (k + 1) := fun _ => ⟨k, by omega⟩
    let C : StableCurve K (2 * k) :=
      { numEdges := k
        end0 := end0F
        end1 := end1F
        no_loop := fun e h => by have := congrArg Fin.val h; dsimp [end0F, end1F] at this; have := e.2; omega
        connected := fun u v => by
          have toCenter : ∀ w : Fin (k + 1), DualReach end0F end1F w ⟨k, by omega⟩ := by
            intro w
            have hwlt := w.2
            by_cases hw : w.1 < k
            · exact DualReach.step (DualReach.refl w)
                ⟨⟨w.1, hw⟩, Or.inl ⟨Fin.ext rfl, rfl⟩⟩
            · have heq : w = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]; exact DualReach.refl _
          have fromCenter : ∀ w : Fin (k + 1), DualReach end0F end1F ⟨k, by omega⟩ w := by
            intro w
            have hwlt := w.2
            by_cases hw : w.1 < k
            · exact DualReach.step (DualReach.refl ⟨k, by omega⟩)
                ⟨⟨w.1, hw⟩, Or.inr ⟨Fin.ext rfl, rfl⟩⟩
            · have heq : w = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]; exact DualReach.refl _
          have transReach : ∀ {a b c : Fin (k + 1)},
              DualReach end0F end1F a b → DualReach end0F end1F b c → DualReach end0F end1F a c := by
            intro a b c h1 h2
            induction h2 with
            | refl => exact h1
            | step _ hadj ih => exact DualReach.step ih hadj
          exact transReach (toCenter u) (fromCenter v)
        markVert := fun x => ⟨x.1 / 2, by have := x.2; omega⟩
        markPos := fun x => if x.1 % 2 = 0 then some (0 : K) else some (1 : K)
        nodePos0 := fun _ => none
        nodePos1 := fun e => some ((e.1 : ℕ) : K)
        mark_disj := fun x y hv hpos => by
          have hdiv : x.1 / 2 = y.1 / 2 := congrArg Fin.val hv
          by_cases hx : x.1 % 2 = 0 <;> by_cases hy : y.1 % 2 = 0
          · exact Fin.ext (by omega)
          · simp [hx, hy] at hpos
          · simp [hx, hy] at hpos
          · exact Fin.ext (by omega)
        node0_disj := fun e1 e2 hv _ => Fin.ext (by have := congrArg Fin.val hv; dsimp [end0F] at this; exact this)
        node1_disj := fun e1 e2 _ hpos => Fin.ext (natCast_inj_hz hcz (Option.some.inj hpos))
        node01_disj := fun e1 _ h => by
          have := congrArg Fin.val h; dsimp [end0F, end1F] at this; have := e1.2; omega
        mark_node0_disj := fun _ _ _ h => by split_ifs at h
        mark_node1_disj := fun x _ h => by
          have := congrArg Fin.val h; dsimp [end1F] at this; have := x.2; omega
        stable := fun v => by
          have hvlt := v.2
          by_cases hv : v.1 < k
          · have hm : 2 ≤ (List.finRange (2 * k)).countP
                (fun x : Fin (2 * k) => decide ((⟨x.1 / 2, by have := x.2; omega⟩ : Fin (k + 1)) = v)) := by
              apply countP_ge_two_of_nodup (List.nodup_finRange (2 * k)) _
                (a := ⟨2 * v.1, by omega⟩) (b := ⟨2 * v.1 + 1, by omega⟩)
              · intro h; have := congrArg Fin.val h; dsimp at this; omega
              · exact List.mem_finRange _
              · exact List.mem_finRange _
              · simp only [decide_eq_true_eq]; exact Fin.ext (by dsimp; omega)
              · simp only [decide_eq_true_eq]; exact Fin.ext (by dsimp; omega)
            have he0 : 1 ≤ (List.finRange k).countP
                (fun e : Fin k => decide (end0F e = v)) := by
              exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr
                ⟨⟨v.1, hv⟩, List.mem_finRange _, by simp only [decide_eq_true_eq]; exact Fin.ext rfl⟩)
            show 3 ≤ (List.finRange (2 * k)).countP
                (fun x : Fin (2 * k) => decide ((⟨x.1 / 2, by have := x.2; omega⟩ : Fin (k + 1)) = v)) +
              (List.finRange k).countP (fun e : Fin k => decide (end0F e = v)) +
              (List.finRange k).countP (fun e : Fin k => decide (end1F e = v))
            omega
          · have hvk : v = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
            have he1 : (List.finRange k).countP (fun e : Fin k => decide (end1F e = v)) = k := by
              have heq : (fun e : Fin k => decide (end1F e = v)) = (fun _ => true) := by
                funext e; simp [end1F, hvk]
              rw [heq]; simp
            show 3 ≤ (List.finRange (2 * k)).countP
                (fun x : Fin (2 * k) => decide ((⟨x.1 / 2, by have := x.2; omega⟩ : Fin (k + 1)) = v)) +
              (List.finRange k).countP (fun e : Fin k => decide (end0F e = v)) +
              (List.finRange k).countP (fun e : Fin k => decide (end1F e = v))
            rw [he1]; omega }
    refine ⟨C, G, hGnd, hGlen, fun σ hσ => ?_⟩
    rw [List.mem_map] at hσ
    rcases hσ with ⟨mask, _, rfl⟩
    refine ⟨{
      perm := maskPerm k mask
      vertPerm := Equiv.refl (Fin (k + 1))
      edgePerm := Equiv.refl (Fin k)
      edgeFlip := fun _ => false
      compMap := fun v => if h : v.1 < k then (if mask ⟨v.1, h⟩ then swap01Mobius else mobiusId) else mobiusId
      mark_vert_compat := fun x => by
        have hx := x.2
        show (⟨(maskFun k mask x).1 / 2, _⟩ : Fin (k + 1)) = ⟨x.1 / 2, _⟩
        unfold maskFun
        by_cases hm : mask ⟨x.1 / 2, by omega⟩ = true
        · by_cases hp : x.1 % 2 = 0
          · simp only [hm, hp, ↓reduceIte, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          · simp only [hm, hp, ↓reduceIte, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
        · simp [hm]
      mark_pos_compat := fun x => by
        have hx := x.2
        have hlt : x.1 / 2 < k := by omega
        show mobiusAct (if h : x.1 / 2 < k then (if mask ⟨x.1 / 2, h⟩ then swap01Mobius else mobiusId) else mobiusId)
            (if x.1 % 2 = 0 then some (0 : K) else some (1 : K)) =
          if (maskFun k mask x).1 % 2 = 0 then some (0 : K) else some (1 : K)
        simp only [hlt, ↓reduceDIte]
        unfold maskFun
        by_cases hm : mask ⟨x.1 / 2, hlt⟩ = true
        · by_cases hp : x.1 % 2 = 0
          · have hmod : (x.1 + 1) % 2 ≠ 0 := by omega
            simp [hm, hp, hmod, swap01Mobius_zero]
          · have hmod : (x.1 - 1) % 2 = 0 := by omega
            simp [hm, hp, hmod, swap01Mobius_one]
        · simp [hm, mobiusAct_id]
      edge_compat := fun e => by
        refine ⟨rfl, rfl, ?_, ?_⟩
        · change mobiusAct (if h : e.1 < k then (if mask ⟨e.1, h⟩ then swap01Mobius else mobiusId) else mobiusId) none = none
          rw [dif_pos e.2]
          by_cases hm : mask e = true <;> simp [hm, swap01Mobius_none, mobiusAct_id]
        · change mobiusAct (if h : k < k then (if mask ⟨k, h⟩ then swap01Mobius else mobiusId) else mobiusId)
            (some ((e.1 : ℕ) : K)) = some ((e.1 : ℕ) : K)
          rw [dif_neg (Nat.lt_irrefl k), mobiusAct_id]
    }, rfl⟩

/-! ### Part 5a: Well-Definedness, Linearity & Functoriality of `preTangentPush` -/

private lemma pgl2Eval_zero {K : Type u} [Field K] (q : ProjLine K) :
    pgl2Eval (0 : K) 0 0 q = 0 := by
  cases q <;> simp [pgl2Eval]

private lemma gaugeEquiv_of_eq {K : Type u} [Field K] [DecidableEq K] {n : ℕ}
    {C : StableCurve K n} {u v : PreTangent K C}
    (hm : ∀ i, u.dMark i = v.dMark i)
    (h0 : ∀ e, u.dNode0 e = v.dNode0 e)
    (h1 : ∀ e, u.dNode1 e = v.dNode1 e)
    (hs : ∀ e, u.smooth e = v.smooth e) :
    GaugeEquiv C u v :=
  ⟨fun _ => (0, 0, 0),
    fun i => by rw [hm i, sub_self, pgl2Eval_zero],
    fun e => by rw [h0 e, sub_self, pgl2Eval_zero],
    fun e => by rw [h1 e, sub_self, pgl2Eval_zero],
    hs⟩

private theorem part5a_proved {K : Type u} [Field K] [DecidableEq K]
    (n : ℕ) (C : StableCurve K n) (φ ψ : StableCurveAut C)
    (u v : PreTangent K C) (c : K) :
    (GaugeEquiv C u v → GaugeEquiv C (preTangentPush φ u) (preTangentPush φ v)) ∧
    GaugeEquiv C (preTangentPush φ (preTangentAdd u v))
      (preTangentAdd (preTangentPush φ u) (preTangentPush φ v)) ∧
    GaugeEquiv C (preTangentPush φ (preTangentSmul c u))
      (preTangentSmul c (preTangentPush φ u)) ∧
    GaugeEquiv C (preTangentPush (stableCurveAutId C) u) u ∧
    GaugeEquiv C (preTangentPush (stableCurveAutComp ψ φ) u)
      (preTangentPush ψ (preTangentPush φ u)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- GaugeEquiv preservation
    rintro ⟨X, hm, h0, h1, hs⟩
    let X' : Fin (C.numEdges + 1) → K × K × K := fun w =>
      let v0 := φ.vertPerm.symm w
      let t := X v0
      let h := pgl2Eval_pushforward (φ.compMap v0) t.1 t.2.1 t.2.2
      (Classical.choose h, Classical.choose (Classical.choose_spec h),
       Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
    have hX' : ∀ (w : Fin (C.numEdges + 1)) (q : ProjLine K),
        let v0 := φ.vertPerm.symm w
        let t := X v0
        mobiusDeriv (φ.compMap v0) q * pgl2Eval t.1 t.2.1 t.2.2 q =
        pgl2Eval (X' w).1 (X' w).2.1 (X' w).2.2 (mobiusAct (φ.compMap v0) q) := by
      intro w q
      let v0 := φ.vertPerm.symm w
      let t := X v0
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (pgl2Eval_pushforward (φ.compMap v0) t.1 t.2.1 t.2.2))) q
    refine ⟨X', ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [preTangentPush]
      rw [← mul_sub, hm (φ.perm.symm i)]
      have hmv : C.markVert i = φ.vertPerm (C.markVert (φ.perm.symm i)) := by
        have := φ.mark_vert_compat (φ.perm.symm i)
        rwa [φ.perm.apply_symm_apply] at this
      have hsym : φ.vertPerm.symm (C.markVert i) = C.markVert (φ.perm.symm i) := by
        rw [hmv, Equiv.symm_apply_apply]
      have hmp : mobiusAct (φ.compMap (C.markVert (φ.perm.symm i))) (C.markPos (φ.perm.symm i)) = C.markPos i := by
        have := φ.mark_pos_compat (φ.perm.symm i)
        rwa [φ.perm.apply_symm_apply] at this
      have hstep := hX' (C.markVert i) (C.markPos (φ.perm.symm i))
      dsimp only at hstep
      rw [hsym, hmp] at hstep
      exact hstep
    · intro e
      dsimp only [preTangentPush]
      have hec := φ.edge_compat (φ.edgePerm.symm e)
      rw [φ.edgePerm.apply_symm_apply] at hec
      by_cases hfl : φ.edgeFlip (φ.edgePerm.symm e) = true
      · simp only [hfl, ↓reduceIte]
        rw [hfl] at hec
        rcases hec with ⟨hv1, _, _, hp1⟩
        have hsym : φ.vertPerm.symm (C.end0 e) = C.end1 (φ.edgePerm.symm e) := by
          rw [hv1, Equiv.symm_apply_apply]
        rw [← mul_sub, h1 (φ.edgePerm.symm e)]
        have hstep := hX' (C.end0 e) (C.nodePos1 (φ.edgePerm.symm e))
        dsimp only at hstep
        rw [hsym, hp1] at hstep
        exact hstep
      · have hfl' : φ.edgeFlip (φ.edgePerm.symm e) = false := Bool.eq_false_iff.mpr hfl
        simp only [hfl', Bool.false_eq_true, ↓reduceIte]
        rw [hfl'] at hec
        rcases hec with ⟨hv0, _, hp0, _⟩
        have hsym : φ.vertPerm.symm (C.end0 e) = C.end0 (φ.edgePerm.symm e) := by
          rw [hv0, Equiv.symm_apply_apply]
        rw [← mul_sub, h0 (φ.edgePerm.symm e)]
        have hstep := hX' (C.end0 e) (C.nodePos0 (φ.edgePerm.symm e))
        dsimp only at hstep
        rw [hsym, hp0] at hstep
        exact hstep
    · intro e
      dsimp only [preTangentPush]
      have hec := φ.edge_compat (φ.edgePerm.symm e)
      rw [φ.edgePerm.apply_symm_apply] at hec
      by_cases hfl : φ.edgeFlip (φ.edgePerm.symm e) = true
      · simp only [hfl, ↓reduceIte]
        rw [hfl] at hec
        rcases hec with ⟨_, hv0, hp0, _⟩
        have hsym : φ.vertPerm.symm (C.end1 e) = C.end0 (φ.edgePerm.symm e) := by
          rw [hv0, Equiv.symm_apply_apply]
        rw [← mul_sub, h0 (φ.edgePerm.symm e)]
        have hstep := hX' (C.end1 e) (C.nodePos0 (φ.edgePerm.symm e))
        dsimp only at hstep
        rw [hsym, hp0] at hstep
        exact hstep
      · have hfl' : φ.edgeFlip (φ.edgePerm.symm e) = false := Bool.eq_false_iff.mpr hfl
        simp only [hfl', Bool.false_eq_true, ↓reduceIte]
        rw [hfl'] at hec
        rcases hec with ⟨_, hv1, _, hp1⟩
        have hsym : φ.vertPerm.symm (C.end1 e) = C.end1 (φ.edgePerm.symm e) := by
          rw [hv1, Equiv.symm_apply_apply]
        rw [← mul_sub, h1 (φ.edgePerm.symm e)]
        have hstep := hX' (C.end1 e) (C.nodePos1 (φ.edgePerm.symm e))
        dsimp only at hstep
        rw [hsym, hp1] at hstep
        exact hstep
    · intro e
      dsimp only [preTangentPush]
      rw [hs (φ.edgePerm.symm e)]
  · -- Additivity
    apply gaugeEquiv_of_eq
    · intro i; simp [preTangentPush, preTangentAdd, mul_add]
    · intro e; dsimp only [preTangentPush, preTangentAdd]; split_ifs <;> rw [mul_add]
    · intro e; dsimp only [preTangentPush, preTangentAdd]; split_ifs <;> rw [mul_add]
    · intro e; simp [preTangentPush, preTangentAdd, mul_add]
  · -- Scalar multiplication
    apply gaugeEquiv_of_eq
    · intro i; simp [preTangentPush, preTangentSmul, mul_left_comm]
    · intro e; dsimp only [preTangentPush, preTangentSmul]; split_ifs <;> rw [mul_left_comm]
    · intro e; dsimp only [preTangentPush, preTangentSmul]; split_ifs <;> rw [mul_left_comm]
    · intro e; simp [preTangentPush, preTangentSmul, mul_left_comm]
  · -- Identity
    apply gaugeEquiv_of_eq
    · intro i; simp [preTangentPush, stableCurveAutId, mobiusDeriv_id]
    · intro e; simp [preTangentPush, stableCurveAutId, mobiusDeriv_id]
    · intro e; simp [preTangentPush, stableCurveAutId, mobiusDeriv_id]
    · intro e; simp [preTangentPush, stableCurveAutId, mobiusDeriv_id]
  · -- Composition
    apply gaugeEquiv_of_eq
    · intro i
      dsimp only [preTangentPush, stableCurveAutComp]
      have hsym : (φ.perm.trans ψ.perm).symm i = φ.perm.symm (ψ.perm.symm i) := rfl
      rw [hsym]
      have hmv : C.markVert (ψ.perm.symm i) = φ.vertPerm (C.markVert (φ.perm.symm (ψ.perm.symm i))) := by
        have := φ.mark_vert_compat (φ.perm.symm (ψ.perm.symm i)); rwa [φ.perm.apply_symm_apply] at this
      have hmp : mobiusAct (φ.compMap (C.markVert (φ.perm.symm (ψ.perm.symm i))))
          (C.markPos (φ.perm.symm (ψ.perm.symm i))) = C.markPos (ψ.perm.symm i) := by
        have := φ.mark_pos_compat (φ.perm.symm (ψ.perm.symm i)); rwa [φ.perm.apply_symm_apply] at this
      rw [mobiusDeriv_mul, ← hmv, hmp, mul_assoc]
    · intro e
      dsimp only [preTangentPush, stableCurveAutComp]
      have hsym : (φ.edgePerm.trans ψ.edgePerm).symm e = φ.edgePerm.symm (ψ.edgePerm.symm e) := rfl
      simp only [hsym, φ.edgePerm.apply_symm_apply]
      have hec := φ.edge_compat (φ.edgePerm.symm (ψ.edgePerm.symm e))
      rw [φ.edgePerm.apply_symm_apply] at hec
      by_cases hfl0 : φ.edgeFlip (φ.edgePerm.symm (ψ.edgePerm.symm e)) = true
      · rw [hfl0] at hec
        rcases hec with ⟨hv1, hv0, hp0, hp1⟩
        by_cases hfl1 : ψ.edgeFlip (ψ.edgePerm.symm e) = true
        · simp only [hfl0, hfl1, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv0, hp0, mul_assoc]
        · have hfl1' : ψ.edgeFlip (ψ.edgePerm.symm e) = false := Bool.eq_false_iff.mpr hfl1
          simp only [hfl0, hfl1', Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv1, hp1, mul_assoc]
      · have hfl0' : φ.edgeFlip (φ.edgePerm.symm (ψ.edgePerm.symm e)) = false := Bool.eq_false_iff.mpr hfl0
        rw [hfl0'] at hec
        rcases hec with ⟨hv0, hv1, hp0, hp1⟩
        by_cases hfl1 : ψ.edgeFlip (ψ.edgePerm.symm e) = true
        · simp only [hfl0', hfl1, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv1, hp1, mul_assoc]
        · have hfl1' : ψ.edgeFlip (ψ.edgePerm.symm e) = false := Bool.eq_false_iff.mpr hfl1
          simp only [hfl0', hfl1', Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv0, hp0, mul_assoc]
    · intro e
      dsimp only [preTangentPush, stableCurveAutComp]
      have hsym : (φ.edgePerm.trans ψ.edgePerm).symm e = φ.edgePerm.symm (ψ.edgePerm.symm e) := rfl
      simp only [hsym, φ.edgePerm.apply_symm_apply]
      have hec := φ.edge_compat (φ.edgePerm.symm (ψ.edgePerm.symm e))
      rw [φ.edgePerm.apply_symm_apply] at hec
      by_cases hfl0 : φ.edgeFlip (φ.edgePerm.symm (ψ.edgePerm.symm e)) = true
      · rw [hfl0] at hec
        rcases hec with ⟨hv1, hv0, hp0, hp1⟩
        by_cases hfl1 : ψ.edgeFlip (ψ.edgePerm.symm e) = true
        · simp only [hfl0, hfl1, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv1, hp1, mul_assoc]
        · have hfl1' : ψ.edgeFlip (ψ.edgePerm.symm e) = false := Bool.eq_false_iff.mpr hfl1
          simp only [hfl0, hfl1', Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv0, hp0, mul_assoc]
      · have hfl0' : φ.edgeFlip (φ.edgePerm.symm (ψ.edgePerm.symm e)) = false := Bool.eq_false_iff.mpr hfl0
        rw [hfl0'] at hec
        rcases hec with ⟨hv0, hv1, hp0, hp1⟩
        by_cases hfl1 : ψ.edgeFlip (ψ.edgePerm.symm e) = true
        · simp only [hfl0', hfl1, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv0, hp0, mul_assoc]
        · have hfl1' : ψ.edgeFlip (ψ.edgePerm.symm e) = false := Bool.eq_false_iff.mpr hfl1
          simp only [hfl0', hfl1', Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
          rw [mobiusDeriv_mul, ← hv1, hp1, mul_assoc]
    · intro e
      dsimp only [preTangentPush, stableCurveAutComp]
      have hsym : (φ.edgePerm.trans ψ.edgePerm).symm e = φ.edgePerm.symm (ψ.edgePerm.symm e) := rfl
      rw [hsym]
      have hec := φ.edge_compat (φ.edgePerm.symm (ψ.edgePerm.symm e))
      rw [φ.edgePerm.apply_symm_apply] at hec
      have h4a : ∀ a b c d x : K, a * b * (c * d) * x = a * c * (b * d * x) := by
        intro a b c d x
        rw [mul_assoc (a * b), mul_assoc a b, ← mul_assoc b, mul_left_comm b c,
            mul_assoc c, ← mul_assoc a c]
      have h4b : ∀ a b c d x : K, a * b * (c * d) * x = c * a * (b * d * x) := by
        intro a b c d x
        rw [h4a a b c d x, mul_comm a c]
      by_cases hfl0 : φ.edgeFlip (φ.edgePerm.symm (ψ.edgePerm.symm e)) = true
      · rw [hfl0] at hec
        rcases hec with ⟨hv1, hv0, hp0, hp1⟩
        rw [mobiusDeriv_mul, mobiusDeriv_mul, ← hv0, ← hv1, hp0, hp1]
        exact h4b _ _ _ _ _
      · have hfl0' : φ.edgeFlip (φ.edgePerm.symm (ψ.edgePerm.symm e)) = false := Bool.eq_false_iff.mpr hfl0
        rw [hfl0'] at hec
        rcases hec with ⟨hv0, hv1, hp0, hp1⟩
        rw [mobiusDeriv_mul, mobiusDeriv_mul, ← hv0, ← hv1, hp0, hp1]
        exact h4a _ _ _ _ _

/-! ### Part 5b: Boundary Transposition Acts as a Complex Reflection -/

private theorem part5b_proved {K : Type u} [Field K] [DecidableEq K]
    (hcz : HasCharZero K) (n : ℕ) (hn : 5 ≤ n) :
    ∃ (C : StableCurve K n) (φ : StableCurveAut C) (uNeg : PreTangent K C),
      C.numEdges = 1 ∧
      φ.perm = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      ¬ GaugeEquiv C uNeg ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ ∧
      GaugeEquiv C (preTangentPush φ uNeg) (preTangentSmul (-1 : K) uNeg) ∧
      ∀ w : PreTangent K C,
        ∃ α : K, ∃ wPos : PreTangent K C,
          GaugeEquiv C (preTangentPush φ wPos) wPos ∧
          GaugeEquiv C w (preTangentAdd (preTangentSmul α uNeg) wPos) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let C := oneEdgeSwapCurve hcz (by omega : 4 ≤ n) i0 i1 h01
  let φ := oneEdgeSwapAut hcz (by omega : 4 ≤ n) i0 i1 h01
  let e0 : Fin C.numEdges := ⟨0, by change 0 < 1; omega⟩
  have he_eq : ∀ e : Fin C.numEdges, e = e0 := fun e => Fin.ext (by have : e.1 < 1 := e.2; dsimp [e0]; omega)
  let uNeg : PreTangent K C := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1⟩
  refine ⟨C, φ, uNeg, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, hs⟩
    exact one_ne_zero (hs e0)
  · apply gaugeEquiv_of_eq
    · intro i; simp [preTangentPush, preTangentSmul, uNeg]
    · intro e; simp [preTangentPush, preTangentSmul, φ, oneEdgeSwapAut, uNeg]
    · intro e; simp [preTangentPush, preTangentSmul, φ, oneEdgeSwapAut, uNeg]
    · intro e
      change mobiusDeriv (if (0 : Fin 2) = 0 then swap01Mobius else mobiusId) none *
        mobiusDeriv (if (1 : Fin 2) = 0 then swap01Mobius else mobiusId) none * (1 : K) = (-1 : K) * 1
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, swap01Mobius_deriv_none, mobiusDeriv_id, mul_one]
  · intro w
    let α : K := w.smooth e0
    let wPos : PreTangent K C :=
      { dMark := fun k => if k = i0 ∨ k = i1 then 0 else w.dMark k
        dNode0 := fun _ => 0
        dNode1 := w.dNode1
        smooth := fun _ => 0 }
    refine ⟨α, wPos, ?_, ?_⟩
    · apply gaugeEquiv_of_eq
      · intro k
        dsimp only [preTangentPush, wPos]
        by_cases hk0 : k = i0
        · subst hk0
          have hs : φ.perm.symm i0 = i1 := by simp [φ, oneEdgeSwapAut]
          simp [hs]
        · by_cases hk1 : k = i1
          · subst hk1
            have hs : φ.perm.symm i1 = i0 := by simp [φ, oneEdgeSwapAut]
            simp [hs]
          · have hs : φ.perm.symm k = k := by
              change Equiv.swap i0 i1 k = k
              exact Equiv.swap_apply_of_ne_of_ne hk0 hk1
            rw [hs]
            have hcomp : φ.compMap (C.markVert k) = mobiusId := by
              change (if (if k = i0 ∨ k = i1 then (0 : Fin 2) else 1) = 0 then swap01Mobius else mobiusId) = mobiusId
              simp [hk0, hk1]
            rw [hcomp, mobiusDeriv_id, one_mul]
      · intro e; simp [preTangentPush, φ, oneEdgeSwapAut, wPos]
      · intro e
        have hcomp : φ.compMap (C.end1 (φ.edgePerm.symm e)) = mobiusId := by
          change (if (1 : Fin 2) = 0 then swap01Mobius else mobiusId) = mobiusId
          simp
        change mobiusDeriv (φ.compMap (C.end1 (φ.edgePerm.symm e))) (C.nodePos1 (φ.edgePerm.symm e)) *
          w.dNode1 (φ.edgePerm.symm e) = w.dNode1 e
        rw [hcomp, mobiusDeriv_id, one_mul, he_eq (φ.edgePerm.symm e), he_eq e]
      · intro e; simp [preTangentPush, wPos]
    · let t0 : K × K × K := (w.dMark i0, w.dMark i1 - w.dMark i0 + w.dNode0 e0, -w.dNode0 e0)
      let X : Fin (C.numEdges + 1) → K × K × K := fun v => if v.1 = 0 then t0 else (0, 0, 0)
      refine ⟨X, ?_, ?_, ?_, ?_⟩
      · intro k
        dsimp only [preTangentAdd, preTangentSmul, uNeg, wPos]
        by_cases hk0 : k = i0
        · subst hk0
          have hmv : (C.markVert i0).1 = 0 := by change (if i0 = i0 ∨ i0 = i1 then (0 : Fin 2) else 1).1 = 0; simp
          have hmp : C.markPos i0 = some (0 : K) := by simp [C, oneEdgeSwapCurve]
          have hX : X (C.markVert i0) = t0 := by dsimp only [X]; rw [hmv]; simp
          rw [hX, hmp]; simp [t0, pgl2Eval]
        · by_cases hk1 : k = i1
          · subst hk1
            have hmv : (C.markVert i1).1 = 0 := by change (if i1 = i0 ∨ i1 = i1 then (0 : Fin 2) else 1).1 = 0; simp
            have hmp : C.markPos i1 = some (1 : K) := by simp [C, oneEdgeSwapCurve, h01.symm]
            have hX : X (C.markVert i1) = t0 := by dsimp only [X]; rw [hmv]; simp
            rw [hX, hmp]
            simp only [or_true, ↓reduceIte, mul_zero, zero_add, sub_zero, t0, pgl2Eval, mul_one]
            rw [sub_eq_add_neg, add_assoc (w.dMark i0), add_assoc (w.dMark i1 + -w.dMark i0),
                add_neg_cancel, add_zero, add_comm (w.dMark i1), ← add_assoc, add_neg_cancel, zero_add]
          · have hmv : (C.markVert k).1 = 1 := by
              change (if k = i0 ∨ k = i1 then (0 : Fin 2) else 1).1 = 1; simp [hk0, hk1]
            have hX : X (C.markVert k) = (0, 0, 0) := by dsimp only [X]; rw [hmv]; simp
            rw [hX]
            simp [hk0, hk1, pgl2Eval_zero]
      · intro e
        rw [he_eq e]
        have hmv : (C.end0 e0).1 = 0 := rfl
        have hX : X (C.end0 e0) = t0 := by dsimp only [X]; rw [hmv]; simp
        have hnp0 : C.nodePos0 e0 = none := rfl
        rw [hX, hnp0]
        simp [preTangentAdd, preTangentSmul, uNeg, wPos, t0, pgl2Eval]
      · intro e
        have hmv : (C.end1 e).1 = 1 := rfl
        have hX : X (C.end1 e) = (0, 0, 0) := by dsimp only [X]; rw [hmv]; simp
        rw [hX]
        simp [preTangentAdd, preTangentSmul, uNeg, wPos, pgl2Eval_zero]
      · intro e
        rw [he_eq e]
        simp [preTangentAdd, preTangentSmul, uNeg, wPos, α]

/-! ### Part 5c: Smooth Involution `(2 3)(4 5)` on `ℳ_{0,6}(K)` Has a 2D `(-1)`-Eigenspace -/

private theorem part5c_proved {K : Type u} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ (p : SmoothConfig K 6) (φ : StableCurveAut (smoothAsStable (by decide : 3 ≤ 6) p))
      (u1 u2 : PreTangent K (smoothAsStable (by decide : 3 ≤ 6) p)),
      φ.perm = (Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 4 5) ∧
      GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
        (preTangentPush φ u1) (preTangentSmul (-1 : K) u1) ∧
      GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
        (preTangentPush φ u2) (preTangentSmul (-1 : K) u2) ∧
      ∀ c1 c2 : K,
        GaugeEquiv (smoothAsStable (by decide : 3 ≤ 6) p)
          (preTangentAdd (preTangentSmul c1 u1) (preTangentSmul c2 u2))
          ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩ →
        c1 = 0 ∧ c2 = 0 := by
  have h1ne0 : (1 : K) ≠ 0 := one_ne_zero
  have h1ne_neg1 : (1 : K) ≠ -1 := fun h => h2 (by
    have : (1 : K) + 1 = 0 := by rw [← sub_neg_eq_add, ← h, sub_self]
    rwa [← two_mul, mul_one] at this)
  have h1ne2 : (1 : K) ≠ 2 := fun h => h1ne0 (by
    have : (2 : K) - 1 = 1 := by rw [← one_add_one_eq_two, add_sub_cancel_right]
    rw [← h, sub_self] at this; exact this.symm)
  have h2ne_neg1 : (2 : K) ≠ -1 := fun h => h3 (by
    have h21 : (2 : K) + 1 = 3 := by
      have hcast : ((2 + 1 : ℕ) : K) = (3 : K) := rfl
      rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hcast
      exact hcast
    rw [← h21, h, neg_add_cancel])
  have h2ne_neg2 : (2 : K) ≠ -2 := fun h => h2 (by
    have h4 : (2 : K) * 2 = 0 := by
      rw [two_mul, ← sub_neg_eq_add, ← h, sub_self]
    rcases mul_eq_zero.mp h4 with h' | h' <;> exact h')
  let pts : Fin 6 → ProjLine K
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some 0
    | ⟨2, _⟩ => some 1
    | ⟨3, _⟩ => some (-1)
    | ⟨4, _⟩ => some 2
    | ⟨5, _⟩ => some (-2)
  have hp_inj : Function.Injective pts := by
    intro a b hab
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨4, _⟩, ⟨4, _⟩ => rfl
    | ⟨5, _⟩, ⟨5, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨0, _⟩, ⟨4, _⟩ | ⟨0, _⟩, ⟨5, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨4, _⟩, ⟨0, _⟩ | ⟨5, _⟩, ⟨0, _⟩ => cases hab
    | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (h1ne0 (Option.some.inj hab).symm)
    | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (h1ne0 (Option.some.inj hab))
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (h1ne0 (neg_eq_zero.mp (Option.some.inj hab).symm))
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (h1ne0 (neg_eq_zero.mp (Option.some.inj hab)))
    | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim (h2 (Option.some.inj hab).symm)
    | ⟨4, _⟩, ⟨1, _⟩ => exact False.elim (h2 (Option.some.inj hab))
    | ⟨1, _⟩, ⟨5, _⟩ => exact False.elim (h2 (neg_eq_zero.mp (Option.some.inj hab).symm))
    | ⟨5, _⟩, ⟨1, _⟩ => exact False.elim (h2 (neg_eq_zero.mp (Option.some.inj hab)))
    | ⟨2, _⟩, ⟨3, _⟩ => exact False.elim (h1ne_neg1 (Option.some.inj hab))
    | ⟨3, _⟩, ⟨2, _⟩ => exact False.elim (h1ne_neg1 (Option.some.inj hab).symm)
    | ⟨2, _⟩, ⟨4, _⟩ => exact False.elim (h1ne2 (Option.some.inj hab))
    | ⟨4, _⟩, ⟨2, _⟩ => exact False.elim (h1ne2 (Option.some.inj hab).symm)
    | ⟨2, _⟩, ⟨5, _⟩ => exact False.elim (h2ne_neg1 (neg_inj.1 (by rw [neg_neg]; exact (Option.some.inj hab).symm)))
    | ⟨5, _⟩, ⟨2, _⟩ => exact False.elim (h2ne_neg1 (neg_inj.1 (by rw [neg_neg]; exact Option.some.inj hab)))
    | ⟨3, _⟩, ⟨4, _⟩ => exact False.elim (h2ne_neg1 (Option.some.inj hab).symm)
    | ⟨4, _⟩, ⟨3, _⟩ => exact False.elim (h2ne_neg1 (Option.some.inj hab))
    | ⟨3, _⟩, ⟨5, _⟩ => exact False.elim (h1ne2 (neg_inj.1 (Option.some.inj hab)))
    | ⟨5, _⟩, ⟨3, _⟩ => exact False.elim (h1ne2 (neg_inj.1 (Option.some.inj hab).symm))
    | ⟨4, _⟩, ⟨5, _⟩ => exact False.elim (h2ne_neg2 (Option.some.inj hab))
    | ⟨5, _⟩, ⟨4, _⟩ => exact False.elim (h2ne_neg2 (Option.some.inj hab).symm)
  let p : SmoothConfig K 6 := ⟨pts, hp_inj⟩
  let C := smoothAsStable (by decide : 3 ≤ 6) p
  let g : Mobius K := ⟨-1, 0, 0, 1, by simp⟩
  have hg_deriv : ∀ q : ProjLine K, mobiusDeriv g q = -1 := fun q => by
    cases q <;> simp [g, mobiusDeriv]
  let σ : Equiv.Perm (Fin 6) := (Equiv.swap (2 : Fin 6) 3).trans (Equiv.swap 4 5)
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 1 := by decide
  have hσ2 : σ 2 = 3 := by decide
  have hσ3 : σ 3 = 2 := by decide
  have hσ4 : σ 4 = 5 := by decide
  have hσ5 : σ 5 = 4 := by decide
  have hs0 : σ.symm 0 = 0 := by decide
  have hs1 : σ.symm 1 = 1 := by decide
  have hs2 : σ.symm 2 = 3 := by decide
  have hs3 : σ.symm 3 = 2 := by decide
  have hs4 : σ.symm 4 = 5 := by decide
  have hs5 : σ.symm 5 = 4 := by decide
  let φ : StableCurveAut C :=
    { perm := σ
      vertPerm := Equiv.refl (Fin 1)
      edgePerm := Equiv.refl (Fin 0)
      edgeFlip := fun e => Fin.elim0 e
      compMap := fun _ => g
      mark_vert_compat := fun _ => rfl
      mark_pos_compat := fin6_all
        (by change mobiusAct g (pts 0) = pts (σ 0); rw [hσ0]; simp [pts, g, mobiusAct])
        (by change mobiusAct g (pts 1) = pts (σ 1); rw [hσ1]; simp [pts, g, mobiusAct])
        (by change mobiusAct g (pts 2) = pts (σ 2); rw [hσ2]; simp [pts, g, mobiusAct])
        (by change mobiusAct g (pts 3) = pts (σ 3); rw [hσ3]; simp [pts, g, mobiusAct])
        (by change mobiusAct g (pts 4) = pts (σ 4); rw [hσ4]; simp [pts, g, mobiusAct])
        (by change mobiusAct g (pts 5) = pts (σ 5); rw [hσ5]; simp [pts, g, mobiusAct])
      edge_compat := fun e => Fin.elim0 e }
  let d1 : Fin 6 → K
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
    | _ => 0
  let d2 : Fin 6 → K
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 1
    | _ => 0
  let u1 : PreTangent K C :=
    { dMark := d1
      dNode0 := fun e => Fin.elim0 e
      dNode1 := fun e => Fin.elim0 e
      smooth := fun e => Fin.elim0 e }
  let u2 : PreTangent K C :=
    { dMark := d2
      dNode0 := fun e => Fin.elim0 e
      dNode1 := fun e => Fin.elim0 e
      smooth := fun e => Fin.elim0 e }
  refine ⟨p, φ, u1, u2, rfl, ?_, ?_, ?_⟩
  · apply gaugeEquiv_of_eq
    · exact fin6_all
        (by change mobiusDeriv g _ * d1 (σ.symm 0) = (-1 : K) * d1 0; rw [hg_deriv, hs0])
        (by change mobiusDeriv g _ * d1 (σ.symm 1) = (-1 : K) * d1 1; rw [hg_deriv, hs1])
        (by change mobiusDeriv g _ * d1 (σ.symm 2) = (-1 : K) * d1 2; rw [hg_deriv, hs2]; rfl)
        (by change mobiusDeriv g _ * d1 (σ.symm 3) = (-1 : K) * d1 3; rw [hg_deriv, hs3]; rfl)
        (by change mobiusDeriv g _ * d1 (σ.symm 4) = (-1 : K) * d1 4; rw [hg_deriv, hs4]; rfl)
        (by change mobiusDeriv g _ * d1 (σ.symm 5) = (-1 : K) * d1 5; rw [hg_deriv, hs5]; rfl)
    · intro e; exact Fin.elim0 e
    · intro e; exact Fin.elim0 e
    · intro e; exact Fin.elim0 e
  · apply gaugeEquiv_of_eq
    · exact fin6_all
        (by change mobiusDeriv g _ * d2 (σ.symm 0) = (-1 : K) * d2 0; rw [hg_deriv, hs0])
        (by change mobiusDeriv g _ * d2 (σ.symm 1) = (-1 : K) * d2 1; rw [hg_deriv, hs1])
        (by change mobiusDeriv g _ * d2 (σ.symm 2) = (-1 : K) * d2 2; rw [hg_deriv, hs2]; rfl)
        (by change mobiusDeriv g _ * d2 (σ.symm 3) = (-1 : K) * d2 3; rw [hg_deriv, hs3]; rfl)
        (by change mobiusDeriv g _ * d2 (σ.symm 4) = (-1 : K) * d2 4; rw [hg_deriv, hs4]; rfl)
        (by change mobiusDeriv g _ * d2 (σ.symm 5) = (-1 : K) * d2 5; rw [hg_deriv, hs5]; rfl)
    · intro e; exact Fin.elim0 e
    · intro e; exact Fin.elim0 e
    · intro e; exact Fin.elim0 e
  · rintro c1 c2 ⟨X, hm, _, _, _⟩
    let α := (X 0).1
    let β := (X 0).2.1
    let γ := (X 0).2.2
    have hm0 : (0 : K) = -γ := by
      have h := hm 0
      change c1 * 0 + c2 * 0 - 0 = -γ at h
      simpa using h
    have hm1 : (0 : K) = α := by
      have h := hm 1
      change c1 * 0 + c2 * 0 - 0 = α + β * 0 + γ * (0 * 0) at h
      simpa using h
    have hm2 : c1 = α + β + γ := by
      have h := hm 2
      change c1 * 1 + c2 * 0 - 0 = α + β * 1 + γ * (1 * 1) at h
      simpa using h
    have hm3 : c1 = α + -β + γ := by
      have h := hm 3
      change c1 * 1 + c2 * 0 - 0 = α + β * (-1) + γ * ((-1) * (-1)) at h
      simpa using h
    have hm4 : c2 = α + β * 2 + γ * (2 * 2) := by
      have h := hm 4
      change c1 * 0 + c2 * 1 - 0 = α + β * 2 + γ * (2 * 2) at h
      simpa using h
    have hγ : γ = 0 := neg_eq_zero.mp hm0.symm
    have hα : α = 0 := hm1.symm
    rw [hα, hγ, zero_add, add_zero] at hm2 hm3
    have h2c1 : (2 : K) * c1 = 0 := by
      rw [two_mul, congrArg₂ (· + ·) hm2 hm3, add_neg_cancel]
    have hc1 : c1 = 0 := (mul_eq_zero.mp h2c1).resolve_left h2
    have hβ : β = 0 := by rw [← hm2, hc1]
    rw [hα, hβ, hγ, zero_add, zero_mul, zero_mul, add_zero] at hm4
    exact ⟨hc1, hm4⟩

end OMA.P_mo_485321

open OMA.S_mo_485321 in
theorem OMA.solution : type_of% @OMA.S_mo_485321.main :=
  ⟨fun _ _ _ =>
    ⟨fun p0 p1 p2 q0 q1 q2 h01 h02 h12 hq01 hq02 hq12 =>
      OMA.P_mo_485321.part1a_proved p0 p1 p2 q0 q1 q2 h01 h02 h12 hq01 hq02 hq12,
     fun n C φ ψ hperm => OMA.P_mo_485321.part1b_proved n C φ ψ hperm,
     fun n p σ hσ hfix => OMA.P_mo_485321.part1c_fix3_proved n p σ hσ hfix,
     fun n hn p i j hij => OMA.P_mo_485321.part1c_swap_proved n hn p i j hij⟩,
   fun _ _ _ =>
    ⟨fun p σ hσ => OMA.P_mo_485321.part2a_proved p σ hσ,
     fun hcz n hn => OMA.P_mo_485321.part2b_proved hcz n hn⟩,
   fun _ _ _ =>
    ⟨fun n p H hnd hH => OMA.P_mo_485321.part3a_proved n p H hnd hH,
     fun h2 iK hi => OMA.P_mo_485321.part3b_proved h2 iK hi⟩,
   fun _ _ _ =>
    ⟨fun n C hn => OMA.P_mo_485321.part4a_proved n C hn,
     fun n C φ => OMA.P_mo_485321.part4b_proved n C φ,
     fun hcz n hn i j hij => OMA.P_mo_485321.part4c_proved hcz n hn i j hij,
     fun hcz k hk => OMA.P_mo_485321.part4d_proved hcz k hk⟩,
   fun _ _ _ =>
    ⟨fun n C φ ψ u v c => OMA.P_mo_485321.part5a_proved n C φ ψ u v c,
     fun hcz n hn => OMA.P_mo_485321.part5b_proved hcz n hn,
     fun h2 h3 => OMA.P_mo_485321.part5c_proved h2 h3⟩⟩
