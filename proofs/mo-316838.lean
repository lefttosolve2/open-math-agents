import OMAStatements.S_mo_316838
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Ordinal

/-! Proof of `mo-316838`: the unit 2-sphere `S² ⊂ ℝ³` can be covered by great circles such that
every point on `S²` lies on either 1 or 2 of them.

We well-order `S²` in order type `ord 𝔠` (so every initial segment has cardinality `< 𝔠`) and
construct the family `𝒞` by transfinite recursion. At stage `α ∈ S²`:
- If `α` is already covered by a previously chosen great circle, we add nothing.
- Otherwise, let `P` be the set of previously chosen great circles (`#P < 𝔠`), and let `B` be the
  set of all points lying on at least two distinct circles in `P`. Since any two distinct great
  circles intersect in at most 2 antipodal points, `#B < 𝔠`. Neither `α` nor `-α` lies in `B`
  (since great circles are antipodally symmetric and `α` is not yet covered). Because the `𝔠` great
  circles through `α` intersect pairwise only at `{α, -α}`, each point of `B` forbids at most one
  great circle through `α`, leaving a great circle through `α` disjoint from `B`.

By construction, every point of `S²` is covered by at least one circle in `𝒞`, and no point can lie
on three distinct circles in `𝒞` (the latest of the three would have avoided their pairwise
intersection). -/

namespace MO316838Proof

open Cardinal OMA.S_mo_316838

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def mkR3 (a b c : ℝ) : R3 :=
  WithLp.toLp 2 ![a, b, c]

@[local simp] private lemma mkR3_zero (a b c : ℝ) : mkR3 a b c 0 = a := rfl
@[local simp] private lemma mkR3_one (a b c : ℝ) : mkR3 a b c 1 = b := rfl
@[local simp] private lemma mkR3_two (a b c : ℝ) : mkR3 a b c 2 = c := rfl

private lemma r3_ext {x y : R3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma inner_r3 (u x : R3) :
    inner ℝ u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_r3 (x : R3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_eq_one_iff (x : R3) :
    ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  constructor
  · intro h
    have := norm_sq_r3 x
    rw [h, one_pow] at this
    exact this.symm
  · intro h
    have hsq : ‖x‖ ^ 2 = 1 := by rw [norm_sq_r3, h]
    nlinarith [norm_nonneg x]

private noncomputable def cross (u v : R3) : R3 :=
  mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

private lemma cross_eq_zero_iff_smul {u v : R3} (hu : u ≠ 0) :
    cross u v = 0 ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by
      have := congrArg (fun z : R3 => z 0) h
      simpa [cross] using this
    have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by
      have := congrArg (fun z : R3 => z 1) h
      simpa [cross] using this
    have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by
      have := congrArg (fun z : R3 => z 2) h
      simpa [cross] using this
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu
      exact r3_ext hall.1 hall.2.1 hall.2.2
    rcases hne with hu0 | hu1 | hu2
    · refine ⟨v 0 / u 0, r3_ext ?_ ?_ ?_⟩
      · simp [PiLp.smul_apply]; field_simp
      · simp [PiLp.smul_apply]; field_simp; linarith
      · simp [PiLp.smul_apply]; field_simp; linarith
    · refine ⟨v 1 / u 1, r3_ext ?_ ?_ ?_⟩
      · simp [PiLp.smul_apply]; field_simp; linarith
      · simp [PiLp.smul_apply]; field_simp
      · simp [PiLp.smul_apply]; field_simp; linarith
    · refine ⟨v 2 / u 2, r3_ext ?_ ?_ ?_⟩
      · simp [PiLp.smul_apply]; field_simp; linarith
      · simp [PiLp.smul_apply]; field_simp; linarith
      · simp [PiLp.smul_apply]; field_simp
  · rintro ⟨c, rfl⟩
    apply r3_ext <;> simp [cross, PiLp.smul_apply] <;> ring

private lemma cross_cross_eq_zero {u₁ u₂ x : R3}
    (h1 : inner ℝ u₁ x = 0) (h2 : inner ℝ u₂ x = 0) :
    cross (cross u₁ u₂) x = 0 := by
  rw [inner_r3] at h1 h2
  apply r3_ext
  · simp only [cross, mkR3_zero, mkR3_one, mkR3_two, PiLp.zero_apply]
    linear_combination u₂ 0 * h1 - u₁ 0 * h2
  · simp only [cross, mkR3_zero, mkR3_one, mkR3_two, PiLp.zero_apply]
    linear_combination u₂ 1 * h1 - u₁ 1 * h2
  · simp only [cross, mkR3_zero, mkR3_one, mkR3_two, PiLp.zero_apply]
    linear_combination u₂ 2 * h1 - u₁ 2 * h2

private lemma greatCircle_inter_le_two {C₁ C₂ : Set R3}
    (hC₁ : IsGreatCircle C₁) (hC₂ : IsGreatCircle C₂) (hne : C₁ ≠ C₂) :
    ∃ w : R3, ∀ x ∈ C₁ ∩ C₂, x = w ∨ x = -w := by
  rcases hC₁ with ⟨u₁, hu₁, rfl⟩
  rcases hC₂ with ⟨u₂, hu₂, rfl⟩
  have hcr : cross u₁ u₂ ≠ 0 := by
    intro h0
    rcases (cross_eq_zero_iff_smul hu₁).mp h0 with ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      intro hc0
      apply hu₂
      simp [hc0]
    apply hne
    ext x
    simp [inner_smul_left, hc]
  have hnorm : ‖cross u₁ u₂‖ ≠ 0 := norm_ne_zero_iff.mpr hcr
  refine ⟨‖cross u₁ u₂‖⁻¹ • cross u₁ u₂, fun x hx => ?_⟩
  rcases hx with ⟨⟨hx1, hix1⟩, ⟨_, hix2⟩⟩
  have hcx : cross (cross u₁ u₂) x = 0 := cross_cross_eq_zero hix1 hix2
  rcases (cross_eq_zero_iff_smul hcr).mp hcx with ⟨c, rfl⟩
  have hcn : |c| * ‖cross u₁ u₂‖ = 1 := by
    simpa [norm_smul, Real.norm_eq_abs] using hx1
  have habs : |c * ‖cross u₁ u₂‖| = 1 := by
    rw [abs_mul, abs_of_nonneg (norm_nonneg _), hcn]
  rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
  · left
    have hc : c = ‖cross u₁ u₂‖⁻¹ := by
      field_simp [hnorm]
      linarith
    rw [hc]
  · right
    have hc : c = -‖cross u₁ u₂‖⁻¹ := by
      field_simp [hnorm]
      linarith
    rw [hc, neg_smul]

private lemma greatCircle_neg_mem {C : Set R3} (hC : IsGreatCircle C) {x : R3} :
    x ∈ C → -x ∈ C := by
  rcases hC with ⟨u, _, rfl⟩
  rintro ⟨h1, h2⟩
  exact ⟨by simpa using h1, by simp [inner_neg_right, h2]⟩

private lemma exists_orthonormal_perp (p : R3) (hp : ‖p‖ = 1) :
    ∃ v w : R3, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ v p = 0 ∧ inner ℝ w p = 0 ∧ inner ℝ v w = 0 := by
  have hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := (norm_eq_one_iff p).mp hp
  by_cases h01 : p 0 ^ 2 + p 1 ^ 2 = 0
  · have hp0 : p 0 = 0 := by nlinarith
    have hp1 : p 1 = 0 := by nlinarith
    refine ⟨mkR3 1 0 0, mkR3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_eq_one_iff]; simp
    · rw [norm_eq_one_iff]; simp
    · rw [inner_r3]; simp [hp0]
    · rw [inner_r3]; simp [hp1]
    · rw [inner_r3]; simp
  · have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
    have hrne : r ≠ 0 := hrpos.ne'
    have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt hpos.le
    set v : R3 := mkR3 (-p 1 / r) (p 0 / r) 0
    set w : R3 := cross p v
    refine ⟨v, w, ?_, ?_, ?_, ?_, ?_⟩
    · rw [norm_eq_one_iff]
      simp only [v, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hrne]
      linarith
    · rw [norm_eq_one_iff]
      simp only [w, cross, v, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hrne]
      nlinarith
    · rw [inner_r3]
      simp only [v, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hrne]
      ring
    · rw [inner_r3]
      simp only [w, cross, v, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hrne]
      ring
    · rw [inner_r3]
      simp only [w, cross, v, mkR3_zero, mkR3_one, mkR3_two]
      field_simp [hrne]
      ring

private lemma exists_greatCircle_avoiding (p : R3) (hp : ‖p‖ = 1)
    (B : Set R3) (hpB : p ∉ B) (hnpB : -p ∉ B) (hB : #B < 𝔠) :
    ∃ C : Set R3, IsGreatCircle C ∧ p ∈ C ∧ ∀ q ∈ B, q ∉ C := by
  rcases exists_orthonormal_perp p hp with ⟨v, w, hv1, hw1, hvp, hwp, hvw⟩
  let u : ℝ → R3 := fun t => v + t • w
  let circ : ℝ → Set R3 := fun t => {x : R3 | ‖x‖ = 1 ∧ inner ℝ (u t) x = 0}
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := by
    intro t ht
    have h1 : inner ℝ v (u t) = 0 := by rw [ht, inner_zero_right]
    have h2 : inner ℝ v (u t) = 1 := by
      simp only [u, inner_add_right, inner_smul_right, hvw, mul_zero, add_zero,
        real_inner_self_eq_norm_sq, hv1, one_pow]
    linarith
  have hcirc_gc : ∀ t : ℝ, IsGreatCircle (circ t) :=
    fun t => ⟨u t, hu_ne t, rfl⟩
  have hp_mem : ∀ t : ℝ, p ∈ circ t := by
    intro t
    refine ⟨hp, ?_⟩
    simp only [u, inner_add_left, inner_smul_left, hvp, hwp, mul_zero, add_zero]
  have huniq : ∀ q ∈ B, ∀ t₁ t₂ : ℝ, q ∈ circ t₁ → q ∈ circ t₂ → t₁ = t₂ := by
    intro q hqB t₁ t₂ h1 h2
    by_contra hne
    have hq1 : ‖q‖ = 1 := h1.1
    have hi1 : inner ℝ v q + t₁ * inner ℝ w q = 0 := by
      simpa [u, inner_add_left, inner_smul_left] using h1.2
    have hi2 : inner ℝ v q + t₂ * inner ℝ w q = 0 := by
      simpa [u, inner_add_left, inner_smul_left] using h2.2
    have hdiff : (t₁ - t₂) * inner ℝ w q = 0 := by linarith
    have hwq : inner ℝ w q = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hvq : inner ℝ v q = 0 := by rw [hwq, mul_zero, add_zero] at hi1; exact hi1
    have hcvw : cross v w ≠ 0 := by
      intro h0
      have hvne : v ≠ 0 := by intro hv0; rw [hv0, norm_zero] at hv1; norm_num at hv1
      rcases (cross_eq_zero_iff_smul hvne).mp h0 with ⟨c, rfl⟩
      have : c = 0 := by
        have := hvw
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hv1] at this
        linarith
      rw [this, zero_smul, norm_zero] at hw1
      norm_num at hw1
    have hcp : cross (cross v w) p = 0 := cross_cross_eq_zero hvp hwp
    have hcq : cross (cross v w) q = 0 := cross_cross_eq_zero hvq hwq
    rcases (cross_eq_zero_iff_smul hcvw).mp hcp with ⟨cp, hcp_eq⟩
    rcases (cross_eq_zero_iff_smul hcvw).mp hcq with ⟨cq, hcq_eq⟩
    have hcp_ne : cp ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hcp_eq; rw [hcp_eq, norm_zero] at hp; norm_num at hp
    have hqp : q = (cq / cp) • p := by
      rw [hcq_eq, hcp_eq, smul_smul]
      congr 1
      field_simp [hcp_ne]
    have habs : |cq / cp| = 1 := by
      have := hq1
      rw [hqp, norm_smul, hp, mul_one, Real.norm_eq_abs] at this
      exact this
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs with hpos | hneg
    · rw [hpos, one_smul] at hqp
      exact hpB (hqp ▸ hqB)
    · rw [hneg, neg_one_smul] at hqp
      exact hnpB (hqp ▸ hqB)
  let bad : Set ℝ := {t : ℝ | ∃ q ∈ B, q ∈ circ t}
  have hbad_le : #bad ≤ #B := by
    have hchoice : ∀ t : bad, ∃ q : B, q.1 ∈ circ t.1 := fun ⟨t, q, hq, hqt⟩ => ⟨⟨q, hq⟩, hqt⟩
    choose f hf using hchoice
    refine Cardinal.mk_le_of_injective (f := f) ?_
    intro t₁ t₂ heq
    apply Subtype.ext
    have h1 := hf t₁
    have h2 := hf t₂
    rw [heq] at h1
    exact huniq (f t₂).1 (f t₂).2 t₁.1 t₂.1 h1 h2
  have hbad_lt : #bad < #ℝ := by
    rw [Cardinal.mk_real]
    exact lt_of_le_of_lt hbad_le hB
  have hne_univ : bad ≠ Set.univ := by
    intro huniv
    rw [huniv, Cardinal.mk_univ] at hbad_lt
    exact lt_irrefl _ hbad_lt
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext t
    simp [hall t]
  refine ⟨circ t, hcirc_gc t, hp_mem t, fun q hq hqc => ht ⟨q, hq, hqc⟩⟩

private noncomputable def chooseCircle (p : R3) (hp : ‖p‖ = 1)
    (B : Set R3) (hpB : p ∉ B) (hnpB : -p ∉ B) (hB : #B < 𝔠) :
    {C : Set R3 // IsGreatCircle C} :=
  ⟨Classical.choose (exists_greatCircle_avoiding p hp B hpB hnpB hB),
    (Classical.choose_spec (exists_greatCircle_avoiding p hp B hpB hnpB hB)).1⟩

private lemma mem_chooseCircle {p : R3} {hp : ‖p‖ = 1}
    {B : Set R3} {hpB : p ∉ B} {hnpB : -p ∉ B} {hB : #B < 𝔠} :
    p ∈ (chooseCircle p hp B hpB hnpB hB).1 :=
  (Classical.choose_spec (exists_greatCircle_avoiding p hp B hpB hnpB hB)).2.1

private lemma not_mem_chooseCircle {p : R3} {hp : ‖p‖ = 1}
    {B : Set R3} {hpB : p ∉ B} {hnpB : -p ∉ B} {hB : #B < 𝔠}
    {q : R3} (hq : q ∈ B) :
    q ∉ (chooseCircle p hp B hpB hnpB hB).1 :=
  (Classical.choose_spec (exists_greatCircle_avoiding p hp B hpB hnpB hB)).2.2 q hq

private lemma mk_sphere_le_continuum : #{x : R3 // ‖x‖ = 1} ≤ 𝔠 := by
  have h1 : #{x : R3 // ‖x‖ = 1} ≤ #R3 := Cardinal.mk_subtype_le _
  have h2 : #R3 = #(ℝ × ℝ × ℝ) :=
    Cardinal.mk_congr
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun t => mkR3 t.1 t.2.1 t.2.2
        left_inv := fun x => r3_ext rfl rfl rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  have h3 : #(ℝ × ℝ × ℝ) = 𝔠 := by
    simp [Cardinal.mk_real, Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  exact h1.trans (h2.trans h3).le

private lemma mk_double_inter_lt_continuum (P : Set (Set R3))
    (hPgc : ∀ C ∈ P, IsGreatCircle C) (hP : #P < 𝔠) :
    #{q : R3 | ∃ C₁ ∈ P, ∃ C₂ ∈ P, C₁ ≠ C₂ ∧ q ∈ C₁ ∧ q ∈ C₂} < 𝔠 := by
  let pairs := {x : P × P // x.1.1 ≠ x.2.1}
  have hpick : ∀ p : pairs, ∃ w : R3, ∀ q ∈ p.1.1.1 ∩ p.1.2.1, q = w ∨ q = -w :=
    fun p => greatCircle_inter_le_two (hPgc _ p.1.1.2) (hPgc _ p.1.2.2) p.2
  choose w hw using hpick
  let B := {q : R3 | ∃ C₁ ∈ P, ∃ C₂ ∈ P, C₁ ≠ C₂ ∧ q ∈ C₁ ∧ q ∈ C₂}
  have hB_le : #B ≤ #(pairs × Bool) := by
    have hmap : ∀ q : B, ∃ x : pairs × Bool,
        q.1 = if x.2 then w x.1 else -w x.1 := by
      rintro ⟨q, C₁, hC₁, C₂, hC₂, hne, hq1, hq2⟩
      let p : pairs := ⟨(⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩), hne⟩
      rcases hw p q ⟨hq1, hq2⟩ with hpos | hneg
      · exact ⟨(p, true), by simpa using hpos⟩
      · exact ⟨(p, false), by simpa using hneg⟩
    choose g hg using hmap
    refine Cardinal.mk_le_of_injective (f := g) ?_
    intro q₁ q₂ heq
    apply Subtype.ext
    rw [hg q₁, hg q₂, heq]
  have hpairs_le : #pairs ≤ #P * #P := by
    calc #pairs ≤ #(P × P) := Cardinal.mk_subtype_le _
      _ = #P * #P := by simp
  have hprod_lt : #P * #P < 𝔠 :=
    Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hP hP
  have h2_lt : (#Bool : Cardinal) < 𝔠 := by
    rw [Cardinal.mk_bool]
    exact lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 2)) Cardinal.aleph0_le_continuum
  calc #B ≤ #(pairs × Bool) := hB_le
    _ = #pairs * #Bool := by simp
    _ ≤ (#P * #P) * #Bool := mul_le_mul_left hpairs_le _
    _ < 𝔠 := Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hprod_lt h2_lt

private lemma encard_eq_one_or_two {α : Type*} {S : Set α}
    (hne : S.Nonempty)
    (hle : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a = b ∨ a = c ∨ b = c) :
    S.encard = 1 ∨ S.encard = 2 := by
  rcases hne with ⟨a, ha⟩
  by_cases hother : ∃ b ∈ S, b ≠ a
  · right
    rcases hother with ⟨b, hb, hba⟩
    have hEq : S = {a, b} := by
      ext x
      constructor
      · intro hx
        rcases hle a ha b hb x hx with hab | hax | hbx
        · exact (hba hab.symm).elim
        · exact Or.inl hax.symm
        · exact Or.inr hbx.symm
      · rintro (rfl | rfl)
        · exact ha
        · exact hb
    rw [hEq, Set.encard_pair hba.symm]
  · left
    push Not at hother
    have hEq : S = {a} := by
      ext x
      exact ⟨fun hx => hother x hx, fun hx => by rw [Set.mem_singleton_iff.mp hx]; exact ha⟩
    rw [hEq, Set.encard_singleton]

private noncomputable def nextCircle (p : R3) (hp : ‖p‖ = 1) (P : Set (Set R3)) :
    Option {C : Set R3 // IsGreatCircle C} :=
  open Classical in
  if h : (∀ C ∈ P, IsGreatCircle C) ∧ #P < 𝔠 ∧ ¬∃ C ∈ P, p ∈ C then
    let B : Set R3 := {q | ∃ C₁ ∈ P, ∃ C₂ ∈ P, C₁ ≠ C₂ ∧ q ∈ C₁ ∧ q ∈ C₂}
    have hpB : p ∉ B := fun ⟨C₁, hC₁, _, _, _, hp1, _⟩ => h.2.2 ⟨C₁, hC₁, hp1⟩
    have hnpB : -p ∉ B := fun ⟨C₁, hC₁, _, _, _, hnp1, _⟩ =>
      h.2.2 ⟨C₁, hC₁, by simpa using greatCircle_neg_mem (h.1 C₁ hC₁) hnp1⟩
    have hB : #B < 𝔠 := mk_double_inter_lt_continuum P h.1 h.2.1
    some (chooseCircle p hp B hpB hnpB hB)
  else
    none

private lemma nextCircle_covers {p : R3} (hp : ‖p‖ = 1) {P : Set (Set R3)}
    (hPgc : ∀ C ∈ P, IsGreatCircle C) (hPlt : #P < 𝔠) :
    (∃ C ∈ P, p ∈ C) ∨ (∃ C hgc, nextCircle p hp P = some ⟨C, hgc⟩ ∧ p ∈ C) := by
  by_cases hcov : ∃ C ∈ P, p ∈ C
  · exact Or.inl hcov
  · right
    have h : (∀ C ∈ P, IsGreatCircle C) ∧ #P < 𝔠 ∧ ¬∃ C ∈ P, p ∈ C := ⟨hPgc, hPlt, hcov⟩
    unfold nextCircle
    rw [dif_pos h]
    dsimp only
    let B : Set R3 := {q | ∃ C₁ ∈ P, ∃ C₂ ∈ P, C₁ ≠ C₂ ∧ q ∈ C₁ ∧ q ∈ C₂}
    have hpB : p ∉ B := fun ⟨C₁, hC₁, _, _, _, hp1, _⟩ => hcov ⟨C₁, hC₁, hp1⟩
    have hnpB : -p ∉ B := fun ⟨C₁, hC₁, _, _, _, hnp1, _⟩ =>
      hcov ⟨C₁, hC₁, by simpa using greatCircle_neg_mem (hPgc C₁ hC₁) hnp1⟩
    have hB : #B < 𝔠 := mk_double_inter_lt_continuum P hPgc hPlt
    exact ⟨_, _, rfl, mem_chooseCircle (hp := hp) (B := B) (hpB := hpB) (hnpB := hnpB) (hB := hB)⟩

private lemma nextCircle_avoids {p : R3} {hp : ‖p‖ = 1} {P : Set (Set R3)}
    {C : Set R3} {hgc : IsGreatCircle C} (hEq : nextCircle p hp P = some ⟨C, hgc⟩)
    {C₁ C₂ : Set R3} (hC₁ : C₁ ∈ P) (hC₂ : C₂ ∈ P) (hne : C₁ ≠ C₂)
    {q : R3} (hq1 : q ∈ C₁) (hq2 : q ∈ C₂) : q ∉ C := by
  unfold nextCircle at hEq
  split_ifs at hEq with h
  have hsub := Option.some.inj hEq
  have hC_eq : C = (chooseCircle p hp _ _ _ _).1 := congrArg Subtype.val hsub.symm
  rw [hC_eq]
  exact not_mem_chooseCircle ⟨C₁, hC₁, C₂, hC₂, hne, hq1, hq2⟩

end MO316838Proof

open Cardinal OMA.S_mo_316838 MO316838Proof in
theorem OMA.solution : type_of% @OMA.S_mo_316838.main := by
  let S2 := {x : EuclideanSpace ℝ (Fin 3) // ‖x‖ = 1}
  obtain ⟨linOrd, wfLT, hord⟩ := Cardinal.exists_ord_eq_type_lt S2
  let : LinearOrder S2 := linOrd
  let : WellFoundedLT S2 := wfLT
  have hlt_card : ∀ α : S2, #{β : S2 // β < α} < 𝔠 := by
    intro α
    have h1 : #{β : S2 // β < α} = (Ordinal.typein ((· < ·) : S2 → S2 → Prop) α).card := by
      rw [Ordinal.card_typein]
    have h2 : Ordinal.typein ((· < ·) : S2 → S2 → Prop) α <
        Ordinal.type ((· < ·) : S2 → S2 → Prop) :=
      Ordinal.typein_lt_type (· < ·) α
    rw [← hord] at h2
    have h3 : (Ordinal.typein ((· < ·) : S2 → S2 → Prop) α).card < #S2 :=
      Cardinal.lt_ord.mp h2
    rw [h1]
    exact lt_of_lt_of_le h3 mk_sphere_le_continuum
  let G : (α : S2) →
      ((β : S2) → β < α → Option {C : Set (EuclideanSpace ℝ (Fin 3)) // IsGreatCircle C}) →
      Option {C : Set (EuclideanSpace ℝ (Fin 3)) // IsGreatCircle C} := fun α prev =>
    nextCircle α.1 α.2
      {C | ∃ β : S2, ∃ h : β < α, ∃ hgc : IsGreatCircle C, prev β h = some ⟨C, hgc⟩}
  let step : S2 → Option {C : Set (EuclideanSpace ℝ (Fin 3)) // IsGreatCircle C} :=
    WellFoundedLT.fix G
  have hstep_eq : ∀ α : S2, step α =
      nextCircle α.1 α.2
        {C | ∃ β : S2, ∃ _ : β < α, ∃ hgc : IsGreatCircle C, step β = some ⟨C, hgc⟩} :=
    fun α => WellFoundedLT.fix_eq G α
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
    {C | ∃ α : S2, ∃ hgc : IsGreatCircle C, step α = some ⟨C, hgc⟩}
  refine ⟨𝒞, ?_, ?_⟩
  · rintro C ⟨_, hgc, _⟩
    exact hgc
  · intro x hx
    apply encard_eq_one_or_two
    · let α : S2 := ⟨x, hx⟩
      let P : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
        {C | ∃ β : S2, ∃ _ : β < α, ∃ hgc : IsGreatCircle C, step β = some ⟨C, hgc⟩}
      have hPgc : ∀ C ∈ P, IsGreatCircle C := by rintro C ⟨_, _, hgc, _⟩; exact hgc
      have hPlt : #P < 𝔠 := by
        have hchoice : ∀ C : P, ∃ β : {β : S2 // β < α},
            ∃ hgc : IsGreatCircle C.1, step β.1 = some ⟨C.1, hgc⟩ := by
          rintro ⟨C, β, hβ, hgc, hEq⟩
          exact ⟨⟨β, hβ⟩, hgc, hEq⟩
        choose f hf using hchoice
        have h1 : #P ≤ #{β : S2 // β < α} := by
          refine Cardinal.mk_le_of_injective (f := f) ?_
          intro C₁ C₂ heq
          apply Subtype.ext
          rcases hf C₁ with ⟨hgc₁, h1⟩
          rcases hf C₂ with ⟨hgc₂, h2⟩
          rw [heq] at h1
          exact congrArg (fun z : {C : Set (EuclideanSpace ℝ (Fin 3)) // IsGreatCircle C} => z.1)
            (Option.some.inj (h1.symm.trans h2))
        exact lt_of_le_of_lt h1 (hlt_card α)
      rcases nextCircle_covers α.2 hPgc hPlt with ⟨C, ⟨β, _, hgc, hβeq⟩, hxC⟩ | ⟨C, hgc, hEq, hxC⟩
      · exact ⟨C, ⟨β, hgc, hβeq⟩, hxC⟩
      · exact ⟨C, ⟨α, hgc, (hstep_eq α).trans hEq⟩, hxC⟩
    · rintro C₁ ⟨⟨α₁, hgc₁, h1⟩, hx1⟩ C₂ ⟨⟨α₂, hgc₂, h2⟩, hx2⟩ C₃ ⟨⟨α₃, hgc₃, h3⟩, hx3⟩
      have hcontra : ∀ (β₁ β₂ γ : S2) (D₁ D₂ D₃ : Set (EuclideanSpace ℝ (Fin 3)))
          (hD₁ : IsGreatCircle D₁) (hD₂ : IsGreatCircle D₂) (hD₃ : IsGreatCircle D₃),
          β₁ < γ → β₂ < γ → D₁ ≠ D₂ →
          step β₁ = some ⟨D₁, hD₁⟩ → step β₂ = some ⟨D₂, hD₂⟩ → step γ = some ⟨D₃, hD₃⟩ →
          x ∈ D₁ → x ∈ D₂ → x ∈ D₃ → False := by
        intro β₁ β₂ γ D₁ D₂ D₃ hD₁ hD₂ hD₃ hβ₁ hβ₂ hne hs1 hs2 hs3 hxd1 hxd2 hxd3
        have hEq := (hstep_eq γ).symm.trans hs3
        exact nextCircle_avoids hEq ⟨β₁, hβ₁, hD₁, hs1⟩ ⟨β₂, hβ₂, hD₂, hs2⟩ hne hxd1 hxd2 hxd3
      by_contra hall
      push Not at hall
      rcases hall with ⟨h12, h13, h23⟩
      have hα12 : α₁ ≠ α₂ := fun h => h12 (by
        rw [h] at h1
        exact congrArg Subtype.val (Option.some.inj (h1.symm.trans h2)))
      have hα13 : α₁ ≠ α₃ := fun h => h13 (by
        rw [h] at h1
        exact congrArg Subtype.val (Option.some.inj (h1.symm.trans h3)))
      have hα23 : α₂ ≠ α₃ := fun h => h23 (by
        rw [h] at h2
        exact congrArg Subtype.val (Option.some.inj (h2.symm.trans h3)))
      rcases lt_or_gt_of_ne hα12 with h12lt | h21lt
      · rcases lt_or_gt_of_ne hα23 with h23lt | h32lt
        · exact hcontra α₁ α₂ α₃ C₁ C₂ C₃ hgc₁ hgc₂ hgc₃
            (h12lt.trans h23lt) h23lt h12 h1 h2 h3 hx1 hx2 hx3
        · exact hcontra α₁ α₃ α₂ C₁ C₃ C₂ hgc₁ hgc₃ hgc₂
            h12lt h32lt h13 h1 h3 h2 hx1 hx3 hx2
      · rcases lt_or_gt_of_ne hα13 with h13lt | h31lt
        · exact hcontra α₂ α₁ α₃ C₂ C₁ C₃ hgc₂ hgc₁ hgc₃
            (h21lt.trans h13lt) h13lt h12.symm h2 h1 h3 hx2 hx1 hx3
        · exact hcontra α₂ α₃ α₁ C₂ C₃ C₁ hgc₂ hgc₃ hgc₁
            h21lt h31lt h23 h2 h3 h1 hx2 hx3 hx1
