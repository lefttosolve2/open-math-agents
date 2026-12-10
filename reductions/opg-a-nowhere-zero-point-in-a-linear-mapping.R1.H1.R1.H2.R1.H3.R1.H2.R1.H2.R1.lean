import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Reduction of `opg-a-nowhere-zero-point-in-a-linear-mapping.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2`
by unconditionally proving Alon–Jaeger–Tarsi for every prime `p ≥ 37` (discharging all eight
remaining primes `p ∈ {37, 41, 43, 47, 53, 59, 61, 79}` in every matrix dimension `n`), leaving
only the eight small primes `7 ≤ p ≤ 31` split into `7 ≤ p ≤ 17` (`H1`) and `19 ≤ p ≤ 31` (`H2`).

Proof architecture for `p ≥ 37`:
1. Weighted-alphabet Fourier translation: if every nonzero frequency admits a strictly positive
   probability distribution on an alphabet `A ⊆ ZMod p` with zero character mean, then in any
   minimal covering hyperplane arrangement of `2n` normals the deleted sumset fills the spanned
   coordinate space, giving `p ^ r ≤ |A| ^ (|s| - 1) ≤ |A| ^ (2r)` and contradicting `|A| ^ 2 ≤ p`.
2. Discrete cyclic-gap criterion: for odd `p`, if no translated half-arc of length `(p - 1) / 2`
   contains a nonzero dilation `b · A`, then every point of `b · A` participates in a strictly
   positive zero-sum triangle of unit-circle characters, whose sum yields full-support balancing
   weights.
3. For every prime `p ≥ 53`, the dyadic alphabet `{0} ∪ {2^i : 0 ≤ i ≤ ⌊log₂ p⌋}` satisfies
   the cyclic-gap criterion and has `|A| ^ 2 < p`; for `p ∈ {37, 41, 43, 47}`, explicit
   `6`-element alphabets satisfy the cyclic-gap criterion with `6 ^ 2 = 36 < p`.
-/

namespace OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Finset Matrix
open scoped BigOperators

private noncomputable def character {p : ℕ} (z : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (p : ℂ))

private theorem character_eq_std {p : ℕ} [NeZero p] (z : ZMod p) :
    character z = ZMod.stdAddChar z :=
  (ZMod.toCircle_apply z).symm

private theorem character_add {p : ℕ} [NeZero p] (u v : ZMod p) :
    character (u + v) = character u * character v := by
  simp only [character_eq_std, AddChar.map_add_eq_mul]

private def IsBalancing (p : ℕ) (A : Finset (ZMod p)) : Prop :=
  A.Nonempty ∧ ∀ b : ZMod p, b ≠ 0 → ∃ μ : ZMod p → ℝ,
    (∀ a ∈ A, 0 < μ a) ∧ (∀ a ∉ A, μ a = 0) ∧
    (∑ a ∈ A, μ a = 1) ∧ (∑ a ∈ A, (μ a : ℂ) * character (b * a) = 0)

private theorem character_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, g i) = ∏ i ∈ s, ZMod.stdAddChar (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

private theorem character_orthogonality {p r : ℕ} [NeZero p] (w : Fin r → ZMod p) :
    ∑ ξ : Fin r → ZMod p, ZMod.stdAddChar (dotProduct ξ w) = if w = 0 then (p : ℂ) ^ r else 0 := by
  classical
  by_cases hw : w = 0
  · simp [hw, ZMod.card]
  · obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    rw [if_neg hw]
    simp only [dotProduct, character_sum]
    rw [← Fintype.prod_sum (fun (i : Fin r) (x : ZMod p) => ZMod.stdAddChar (x * w i))]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simpa [hk] using AddChar.sum_mulShift (w k) (ZMod.isPrimitive_stdAddChar p)

private noncomputable def mass {p r : ℕ} {X : Type*} [Fintype X] [DecidableEq (Fin r → ZMod p)]
    (f : X → Fin r → ZMod p) (weight : X → ℝ) (t : Fin r → ZMod p) : ℝ :=
  ∑ x, if f x = t then weight x else 0

private noncomputable def transform {p r : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → Fin r → ZMod p) (weight : X → ℝ) (ξ : Fin r → ZMod p) : ℂ :=
  ∑ x, (weight x : ℂ) * ZMod.stdAddChar (dotProduct ξ (f x))

private theorem inversion {p r : ℕ} [NeZero p] {X : Type*} [Fintype X]
    [DecidableEq (Fin r → ZMod p)]
    (f : X → Fin r → ZMod p) (weight : X → ℝ) (t : Fin r → ZMod p) :
    ∑ ξ : Fin r → ZMod p, transform f weight ξ * ZMod.stdAddChar (dotProduct ξ (-t)) =
      (p : ℂ) ^ r * (mass f weight t : ℂ) := by
  classical
  simp only [transform, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul,
    ← dotProduct_add, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, character_orthogonality, sub_eq_zero]
  simp only [mass, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = t <;> simp [h, mul_comm]

private theorem mass_pos_iff {p r : ℕ} {X : Type*} [Fintype X] [DecidableEq (Fin r → ZMod p)]
    (f : X → Fin r → ZMod p) (weight : X → ℝ)
    (hw : ∀ x, 0 < weight x) (t : Fin r → ZMod p) :
    0 < mass f weight t ↔ t ∈ Set.range f := by
  classical
  constructor
  · intro h
    by_contra hmiss
    have hzero (x : X) : f x ≠ t := fun he => hmiss ⟨x, he⟩
    simp [mass, hzero] at h
  · rintro ⟨x, rfl⟩
    apply Finset.sum_pos' (fun y _ => ?_) ⟨x, Finset.mem_univ _, by simp [hw]⟩
    split_ifs
    · exact (hw y).le
    · exact le_rfl

private theorem translate_support {p r : ℕ} [NeZero p] {X : Type*} [Fintype X]
    (f : X → Fin r → ZMod p) (weight : X → ℝ)
    (hw : ∀ x, 0 < weight x) (v : Fin r → ZMod p)
    (hz : ∀ ξ : Fin r → ZMod p, dotProduct ξ v ≠ 0 → transform f weight ξ = 0)
    (c : ZMod p) (t : Fin r → ZMod p) : t + c • v ∈ Set.range f ↔ t ∈ Set.range f := by
  classical
  have h :
      (p : ℂ) ^ r * (mass f weight (t + c • v) : ℂ) =
      (p : ℂ) ^ r * (mass f weight t : ℂ) := by
    rw [← inversion, ← inversion]
    apply Finset.sum_congr rfl
    intro ξ _
    by_cases he : dotProduct ξ v = 0
    · simp only [dotProduct_neg, dotProduct_add, dotProduct_smul, he, smul_zero, add_zero]
    · simp [hz ξ he]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hm := Complex.ofReal_injective (mul_left_cancel₀ (pow_ne_zero r hp) h)
  rw [← mass_pos_iff f weight hw, ← mass_pos_iff f weight hw, hm]

private def alphabetSumset {p r : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin r → ZMod p) (A : ι → Finset (ZMod p)) : Set (Fin r → ZMod p) :=
  Set.range fun c : ∀ i, A i => ∑ i, (c i : ZMod p) • v i

private def deletedSumset {p r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin r → ZMod p) (A : ι → Finset (ZMod p)) (j : ι) : Set (Fin r → ZMod p) :=
  alphabetSumset (fun i : {i // i ≠ j} => v i) (fun i => A i)

private theorem deleted_invariant {p r : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin r → ZMod p) (A : ι → Finset (ZMod p))
    (bal : ∀ i, IsBalancing p (A i))
    (cover : ∀ ξ, ∃ i, dotProduct ξ (v i) = 0)
    (j : ι) (ell : Fin r → ZMod p) (hj : dotProduct ell (v j) = 0)
    (hrest : ∀ i ≠ j, dotProduct ell (v i) ≠ 0)
    (c : ZMod p) (t : Fin r → ZMod p) :
    t + c • v j ∈ deletedSumset v A j ↔ t ∈ deletedSumset v A j := by
  classical
  let J := {i : ι // i ≠ j}
  let B (i : J) := A i.val
  let g (i : J) := v i.val
  choose μ hpos _ _ hzero using fun i : J =>
    (bal i.val).2 (dotProduct ell (g i)) (hrest i.val i.property)
  let f (a : ∀ i, B i) := ∑ i : J, (a i : ZMod p) • g i
  let weight (a : ∀ i, B i) := ∏ i : J, μ i (a i)
  apply translate_support f weight
    (fun a => Finset.prod_pos (fun i _ => hpos i (a i) (a i).property)) (v j) _ c t
  intro ξ hξ
  obtain ⟨i, hi⟩ := cover (ξ - ell)
  rw [sub_dotProduct, sub_eq_zero] at hi
  have hij : i ≠ j := by
    rintro rfl
    exact hξ (hi.trans hj)
  let k : J := ⟨i, hij⟩
  let factor (l : J) (a : B l) : ℂ :=
    (μ l a : ℂ) * ZMod.stdAddChar (dotProduct ξ (g l) * (a : ZMod p))
  have hk : ∑ a : B k, factor k a = 0 := by
    change ∑ a : A i, (μ k a : ℂ) * ZMod.stdAddChar (dotProduct ξ (v i) * (a : ZMod p)) = 0
    rw [hi, Finset.sum_coe_sort (A i)
      (fun a => (μ k a : ℂ) * ZMod.stdAddChar (dotProduct ell (v i) * a))]
    simpa only [character_eq_std] using hzero k
  calc
    transform f weight ξ = ∑ a : ∀ l, B l, ∏ l, factor l (a l) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [weight, f, dotProduct_sum, dotProduct_smul, smul_eq_mul,
        character_sum, factor, Complex.ofReal_prod, Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro l _
      rw [mul_comm]
    _ = ∏ l, ∑ a : B l, factor l a := (Fintype.prod_sum factor).symm
    _ = 0 := Finset.prod_eq_zero (Finset.mem_univ k) hk

private theorem split_sum {p r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin r → ZMod p) (A : ι → Finset (ZMod p)) (c : ∀ i, A i) (j : ι) :
    ∑ i, (c i : ZMod p) • v i =
      (∑ i : {i // i ≠ j}, (c i.val : ZMod p) • v i.val) + (c j : ZMod p) • v j := by
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => (c i : ZMod p) • v i) j, add_comm]

private theorem full_eq_deleted {p r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin r → ZMod p) (A : ι → Finset (ZMod p))
    (j : ι) (hne : (A j).Nonempty)
    (hinv : ∀ (c : ZMod p) t, t + c • v j ∈ deletedSumset v A j ↔ t ∈ deletedSumset v A j) :
    alphabetSumset v A = deletedSumset v A j := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    change (∑ i, (a i : ZMod p) • v i) ∈ _
    rw [split_sum v A a j]
    exact (hinv _ _).2 ⟨fun i => a i.val, rfl⟩
  · intro t ht
    obtain ⟨a, ha⟩ := hne
    obtain ⟨d, hd⟩ := (hinv (-a) t).2 ht
    let e (i : ι) : A i := if h : i = j then h.symm ▸ (⟨a, ha⟩ : A j) else d ⟨i, h⟩
    refine ⟨e, ?_⟩
    change (∑ i, (e i : ZMod p) • v i) = t
    change (∑ i : {i // i ≠ j}, (d i : ZMod p) • v i.val) = _ at hd
    rw [split_sum v A e j]
    have herest (i : {i // i ≠ j}) : e i.val = d i := by simp [e, i.property]
    simp [herest, e, hd, neg_smul, add_assoc]

private theorem weighted_alphabet_translation {p r : ℕ} [NeZero p] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (v : ι → Fin r → ZMod p) (A : ι → Finset (ZMod p))
    (hspan : Submodule.span (ZMod p) (Set.range v) = ⊤)
    (cover : ∀ ξ, ∃ i, dotProduct ξ (v i) = 0)
    (minimal : ∀ j, ∃ ell, dotProduct ell (v j) = 0 ∧ ∀ i ≠ j, dotProduct ell (v i) ≠ 0)
    (bal : ∀ i, IsBalancing p (A i)) (j : ι) :
    deletedSumset v A j = Set.univ := by
  classical
  have hinv (i : ι) (c : ZMod p) (t : Fin r → ZMod p) :
      t + c • v i ∈ deletedSumset v A i ↔ t ∈ deletedSumset v A i := by
    obtain ⟨ell, hj, hrest⟩ := minimal i
    exact deleted_invariant v A bal cover i ell hj hrest c t
  have heq i := full_eq_deleted v A i (bal i).1 (hinv i)
  let S := alphabetSumset v A
  have line (i : ι) (c : ZMod p) (t) (ht : t ∈ S) : t + c • v i ∈ S := by
    change t + c • v i ∈ alphabetSumset v A
    rw [heq i]
    exact (hinv i c t).2 (heq i ▸ ht)
  have translate (w : Fin r → ZMod p) (hw : w ∈ Submodule.span (ZMod p) (Set.range v)) :
      ∀ (c : ZMod p) t, t ∈ S → t + c • w ∈ S := by
    induction hw using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact line i
    | zero => simp
    | add x y _ _ hx hy =>
      intro c t ht
      simpa [smul_add, add_assoc] using hy c _ (hx c t ht)
    | smul a x _ hx =>
      intro c t ht
      simpa [smul_smul] using hx (c * a) t ht
  choose a ha using fun i => (bal i).1
  let s := ∑ i, a i • v i
  have hs : s ∈ S := ⟨fun i => ⟨a i, ha i⟩, rfl⟩
  rw [← heq j, Set.eq_univ_iff_forall]
  intro t
  have hm : t - s ∈ Submodule.span (ZMod p) (Set.range v) := hspan ▸ Submodule.mem_top
  simpa [S] using translate (t - s) hm 1 s hs

private theorem deleted_card_bound {p r : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → Fin r → ZMod p) (A₀ : Finset (ZMod p))
    (hspan : Submodule.span (ZMod p) (Set.range v) = ⊤)
    (cover : ∀ ξ, ∃ i, dotProduct ξ (v i) = 0)
    (minimal : ∀ j, ∃ ell, dotProduct ell (v j) = 0 ∧ ∀ i ≠ j, dotProduct ell (v i) ≠ 0)
    (bal : IsBalancing p A₀) (j : ι) :
    p ^ r ≤ A₀.card ^ (Fintype.card ι - 1) := by
  classical
  have h := weighted_alphabet_translation v (fun _ => A₀) hspan cover minimal (fun _ => bal) j
  let f (a : {i : ι // i ≠ j} → A₀) := ∑ i, (a i : ZMod p) • v i.val
  have hsurj : Function.Surjective f := Set.range_eq_univ.mp h
  have hc := Fintype.card_le_of_surjective f hsurj
  simpa [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq] using hc

private def NoHalfArc (p : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ b : ZMod p, b ≠ 0 → ∀ x : ZMod p, ∃ a ∈ A, (p - 1) / 2 < (b * a - x).val

private theorem bracket {p : ℕ} [NeZero p] (odd : Odd p) {A : Finset (ZMod p)}
    (arc : NoHalfArc p A) {b : ZMod p} (hb : b ≠ 0) (a₀ : ZMod p) :
    ∃ u ∈ A, ∃ v ∈ A,
      let m := (b * u - b * a₀).val
      let n := (b * v - b * a₀).val
      0 < m ∧ 2 * m < p ∧ p < 2 * n ∧ m < n ∧ 2 * n < 2 * m + p := by
  classical
  let h := (p - 1) / 2
  let d (a : ZMod p) := b * a - b * a₀
  have hp : 2 * h + 1 = p := by obtain ⟨k, hk⟩ := odd; dsimp [h]; omega
  let lower := A.filter (fun a => h < (d a).val)
  obtain ⟨a, ha, hda⟩ := arc b hb (b * a₀)
  have hne : lower.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hda⟩⟩
  obtain ⟨v, hvl, hmin⟩ := lower.exists_min_image (fun a => (d a).val) hne
  obtain ⟨hv, hdv⟩ := Finset.mem_filter.mp hvl
  obtain ⟨u, hu, hdu⟩ := arc b hb (b * v)
  change h < (b * u - b * v).val at hdu
  rw [show b * u - b * v = d u - d v by dsimp [d]; ring] at hdu
  have huv : (d u).val < (d v).val := by
    by_contra! hn
    rw [ZMod.val_sub hn] at hdu
    have := (d u).val_lt
    omega
  have huh : (d u).val ≤ h := by
    by_contra! hn
    exact huv.not_ge (hmin u (Finset.mem_filter.mpr ⟨hu, hn⟩))
  have hdiff : d v - d u ≠ 0 := fun he => huv.ne (congrArg ZMod.val (sub_eq_zero.mp he).symm)
  rw [← neg_sub (d v) (d u), ZMod.neg_val, if_neg hdiff, ZMod.val_sub huv.le] at hdu
  refine ⟨u, hu, v, hv, ?_⟩
  change 0 < (d u).val ∧ 2 * (d u).val < p ∧ p < 2 * (d v).val ∧
    (d u).val < (d v).val ∧ 2 * (d v).val < 2 * (d u).val + p
  omega

private theorem sine_relation (α β : ℝ) :
    (Real.sin (β - α) : ℂ) + ((-Real.sin β : ℝ) : ℂ) * Complex.exp (α * Complex.I) +
      (Real.sin α : ℂ) * Complex.exp (β * Complex.I) = 0 := by
  rw [Real.sin_sub, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  push_cast
  ring

private theorem positive_triangle {p : ℕ} [NeZero p] (odd : Odd p) {A : Finset (ZMod p)}
    (arc : NoHalfArc p A) {b : ZMod p} (hb : b ≠ 0) (a₀ : A) :
    ∃ u v : A, ∃ c₀ cu cv : ℝ, 0 < c₀ ∧ 0 < cu ∧ 0 < cv ∧
      (c₀ : ℂ) * character (b * a₀.val) + (cu : ℂ) * character (b * u.val) +
        (cv : ℂ) * character (b * v.val) = 0 := by
  obtain ⟨u, hu, v, hv, hm₀, hm, hn, hmn, hgap⟩ := bracket odd arc hb a₀.val
  let d (a : ZMod p) := b * a - b * a₀.val
  let m := (d u).val
  let n := (d v).val
  change 0 < m at hm₀
  change 2 * m < p at hm
  change p < 2 * n at hn
  change m < n at hmn
  change 2 * n < 2 * m + p at hgap
  let T (k : ℕ) : ℝ := k * (Real.pi / p)
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have mono : StrictMono T := fun _ _ h =>
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (div_pos Real.pi_pos hp)
  have hT : T p = Real.pi := by dsimp [T]; field_simp
  have hTadd (i j : ℕ) : T (i + j) = T i + T j := by simp [T, add_mul]
  let α := T (2 * m)
  let β := T (2 * n)
  have hα : 0 < α := by simpa [α, T] using mono (show 0 < 2 * m by omega)
  have hαπ : α < Real.pi := hT ▸ mono hm
  have hπβ : Real.pi < β := hT ▸ mono hn
  have hβ : β < Real.pi + Real.pi := by
    rw [← hT, ← hTadd]
    exact mono (by have := (d v).val_lt; change n < p at this; omega)
  have hαβ : α < β := mono (by omega)
  have hβα : β < α + Real.pi := by rw [← hT, ← hTadd]; exact mono hgap
  have hu' : 0 < -Real.sin β := by
    simpa only [Real.sin_sub_pi] using
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hπβ) (by linarith : β - Real.pi < Real.pi)
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, Real.sin (β - α), -Real.sin β, Real.sin α,
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hαβ) (by linarith), hu',
    Real.sin_pos_of_pos_of_lt_pi hα hαπ, ?_⟩
  have hangle (z : ZMod p) : character z = Complex.exp ((T (2 * z.val) : ℂ) * Complex.I) := by
    unfold character T
    push_cast
    congr 1
    ring
  have rotate (a : ZMod p) : character (b * a) = character (d a) * character (b * a₀.val) := by
    rw [← character_add, sub_add_cancel]
  rw [rotate u, rotate v, hangle (d u), hangle (d v)]
  change _ + _ * (Complex.exp (α * Complex.I) * _) + _ * (Complex.exp (β * Complex.I) * _) = 0
  linear_combination (character (b * a₀.val)) * sine_relation α β

private theorem weights_of_triangles {X : Type*} [Fintype X] [Nonempty X] (z : X → ℂ)
    (tri : ∀ x : X, ∃ u v : X, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (a : ℂ) * z x + (b : ℂ) * z u + (c : ℂ) * z v = 0) :
    ∃ w : X → ℝ, (∀ x, 0 < w x) ∧ (∑ x, w x = 1) ∧ ∑ x, (w x : ℂ) * z x = 0 := by
  classical
  choose u v a b c ha hb hc hz using tri
  let spike (i : X) (d : ℝ) (x : X) := if x = i then d else 0
  have spike_nonneg (i x : X) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ spike i d x := by
    dsimp [spike]
    split_ifs
    · exact hd
    · exact le_rfl
  have spike_sum (i : X) (d : ℝ) : ∑ x, (spike i d x : ℂ) * z x = d * z i := by
    simp [spike, apply_ite, ite_mul]
  let row (i x : X) := spike i (a i) x + spike (u i) (b i) x + spike (v i) (c i) x
  have hrow (i x : X) : 0 ≤ row i x :=
    add_nonneg (add_nonneg (spike_nonneg _ _ (ha i).le) (spike_nonneg _ _ (hb i).le))
      (spike_nonneg _ _ (hc i).le)
  have hdiag (i : X) : 0 < row i i := by
    have h₁ : 0 < spike i (a i) i := by simpa [spike] using ha i
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h₁ (spike_nonneg _ _ (hb i).le))
      (spike_nonneg _ _ (hc i).le)
  let w (x : X) := ∑ i, row i x
  have hw (x : X) : 0 < w x :=
    Finset.sum_pos' (fun i _ => hrow i x) ⟨x, Finset.mem_univ _, hdiag x⟩
  have hsum : ∑ x, (w x : ℂ) * z x = 0 := by
    simp only [w, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simpa only [row, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, spike_sum] using hz i
  let total := ∑ x, w x
  have htotal : 0 < total := Finset.sum_pos (fun x _ => hw x) Finset.univ_nonempty
  refine ⟨fun x => w x / total, fun x => div_pos (hw x) htotal, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self htotal.ne']
  · simp only [Complex.ofReal_div, div_mul_eq_mul_div, ← Finset.sum_div, hsum, zero_div]

private theorem isBalancing_of_noHalfArc {p : ℕ} [NeZero p] (odd : Odd p) {A : Finset (ZMod p)}
    (hne : A.Nonempty) (arc : NoHalfArc p A) : IsBalancing p A := by
  classical
  refine ⟨hne, fun b hb => ?_⟩
  have : Nonempty (↥A) := hne.to_subtype
  obtain ⟨w, hpos, hsum, hmean⟩ := weights_of_triangles (fun a : A => character (b * a.val))
    (positive_triangle odd arc hb)
  let μ (a : ZMod p) : ℝ := if ha : a ∈ A then w ⟨a, ha⟩ else 0
  refine ⟨μ, fun a ha => by simpa [μ, ha] using hpos ⟨a, ha⟩,
    fun a ha => by simp [μ, ha], ?_, ?_⟩
  · rw [← Finset.sum_coe_sort A μ]
    simpa [μ] using hsum
  · rw [← Finset.sum_coe_sort A (fun a => (μ a : ℂ) * character (b * a))]
    simpa [μ] using hmean

private def dyadicAlphabet (p : ℕ) : Finset (ZMod p) :=
  insert 0 ((Finset.range (Nat.log 2 p + 1)).image (fun i => ((2 ^ i : ℕ) : ZMod p)))

private theorem dyadic_nonempty (p : ℕ) : (dyadicAlphabet p).Nonempty :=
  Finset.insert_nonempty _ _

private theorem dyadic_card_le (p : ℕ) : (dyadicAlphabet p).card ≤ Nat.log 2 p + 2 := by
  apply (Finset.card_insert_le _ _).trans
  have h := Finset.card_image_le (s := Finset.range (Nat.log 2 p + 1))
    (f := fun i => ((2 ^ i : ℕ) : ZMod p))
  rw [Finset.card_range] at h
  omega

private theorem dyadic_noHalfArc (p : ℕ) [NeZero p] : NoHalfArc p (dyadicAlphabet p) := by
  intro b hb x
  by_contra! confined
  let s := Nat.log 2 p
  let h := (p - 1) / 2
  let c := b * 0 - x
  let u (i : ℕ) := b * (2 : ZMod p) ^ i - x
  have hc : c.val ≤ h := confined 0 (Finset.mem_insert_self _ _)
  have hu (i : ℕ) (hi : i ≤ s) : (u i).val ≤ h := by
    apply confined
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), by simp⟩
  have hp : 0 < p := NeZero.pos p
  have hlen : h + h < p := by dsimp [h]; omega
  let d (i : ℕ) : ℤ := ((u i).val : ℤ) - c.val
  have step (i : ℕ) (hi : i < s) : d (i + 1) = 2 * d i := by
    have hm : u i + u i = c + u (i + 1) := by dsimp [u, c]; rw [pow_succ]; ring
    have he := congrArg ZMod.val hm
    have h₀ := hu i hi.le
    have h₁ := hu (i + 1) hi
    rw [ZMod.val_add_of_lt (by omega), ZMod.val_add_of_lt (by omega)] at he
    dsimp [d]
    omega
  have growth (i : ℕ) (hi : i ≤ s) : d i = (2 : ℤ) ^ i * d 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step i (by omega), ih (by omega), pow_succ]
      ring
  have hne : d 0 ≠ 0 := by
    intro he
    have hval : (u 0).val = c.val := by dsimp [d] at he; omega
    have heq := ZMod.val_injective p hval
    simp [u, c] at heq
    exact hb heq
  have hpow : h < (2 : ℕ) ^ s := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    rw [pow_succ] at hlog
    change p < 2 ^ s * 2 at hlog
    dsimp [h]
    omega
  have hpow' : (h : ℤ) < (2 : ℤ) ^ s := by exact_mod_cast hpow
  have hend := growth s le_rfl
  have bounds : -(h : ℤ) ≤ d s ∧ d s ≤ (h : ℤ) := by
    have := hu s le_rfl
    dsimp [d]
    omega
  have hpos : 0 ≤ (2 : ℤ) ^ s := by positivity
  rcases lt_or_gt_of_ne hne with hn | hn
  · have hn' : d 0 ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left hn' hpos]
  · have hn' : 1 ≤ d 0 := by omega
    linarith [mul_le_mul_of_nonneg_left hn' hpos]

private theorem square_lt_pow (s : ℕ) (hs : 7 ≤ s) : (s + 2) ^ 2 < 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ (2 : ℕ) s]
    nlinarith

private theorem log_square_lt_prime {p : ℕ} (hp : Nat.Prime p) (hlarge : 53 ≤ p) :
    (Nat.log 2 p + 2) ^ 2 < p := by
  let s := Nat.log 2 p
  change (s + 2) ^ 2 < p
  have hpow : 2 ^ s ≤ p := Nat.pow_log_le_self _ hp.ne_zero
  by_cases hs : s ≤ 5
  · have h := Nat.pow_le_pow_left (show s + 2 ≤ 7 by omega) 2
    omega
  by_cases he : s = 6
  · rw [he] at hpow ⊢
    have hne : p ≠ 64 := fun e => (by decide : ¬ Nat.Prime 64) (e ▸ hp)
    omega
  exact (square_lt_pow s (by omega)).trans_le hpow

private theorem dyadic_card_sq_lt {p : ℕ} (hp : Nat.Prime p) (hlarge : 53 ≤ p) :
    (dyadicAlphabet p).card ^ 2 < p :=
  (Nat.pow_le_pow_left (dyadic_card_le p) 2).trans_lt (log_square_lt_prime hp hlarge)

private def alphabet37 : Finset (ZMod 37) := {0, 1, 2, 5, 21, 31}
private theorem alphabet37_noHalfArc : NoHalfArc 37 alphabet37 := by
  unfold NoHalfArc alphabet37; decide
private theorem alphabet37_card : alphabet37.card = 6 := by decide

private def alphabet41 : Finset (ZMod 41) := {0, 1, 10, 16, 18, 37}
private theorem alphabet41_noHalfArc : NoHalfArc 41 alphabet41 := by
  unfold NoHalfArc alphabet41; decide
private theorem alphabet41_card : alphabet41.card = 6 := by decide

private def alphabet43 : Finset (ZMod 43) := {0, 1, 2, 11, 31, 37}
private theorem alphabet43_noHalfArc : NoHalfArc 43 alphabet43 := by
  unfold NoHalfArc alphabet43; decide
private theorem alphabet43_card : alphabet43.card = 6 := by decide

private def alphabet47 : Finset (ZMod 47) := {0, 1, 2, 5, 20, 40}
private theorem alphabet47_noHalfArc : NoHalfArc 47 alphabet47 := by
  unfold NoHalfArc alphabet47; decide
private theorem alphabet47_card : alphabet47.card = 6 := by decide

private theorem minimal_subcover {X ι : Type*} [Fintype ι] (hits : X → ι → Prop)
    (h : ∀ x, ∃ i, hits x i) :
    ∃ s : Finset ι, (∀ x, ∃ i : s, hits x i.val) ∧
      ∀ j : s, ∃ x, hits x j.val ∧ ∀ i : s, i ≠ j → ¬ hits x i.val := by
  classical
  let covers (s : Finset ι) := ∀ x, ∃ i ∈ s, hits x i
  let family := (Finset.univ : Finset (Finset ι)).filter covers
  have hfull : Finset.univ ∈ family := by simpa [family, covers] using h
  obtain ⟨s, hs, hmin⟩ := family.exists_min_image Finset.card ⟨_, hfull⟩
  have hcov : covers s := (Finset.mem_filter.mp hs).2
  refine ⟨s, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi, hix⟩ := hcov x
    exact ⟨⟨i, hi⟩, hix⟩
  · intro j
    have hdel : ¬ covers (s.erase j.val) := by
      intro hd
      exact (Finset.card_erase_lt_of_mem j.property).not_ge
        (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))
    change ¬ ∀ x, ∃ i ∈ s.erase j.val, hits x i at hdel
    push Not at hdel
    obtain ⟨x, hx⟩ := hdel
    have only_j (i : s) (hi : i ≠ j) := hx i.val
      (Finset.mem_erase.mpr ⟨fun he => hi (Subtype.ext he), i.property⟩)
    obtain ⟨i, hi, hix⟩ := hcov x
    have he : i = j.val := by
      by_contra hn
      exact hx i (Finset.mem_erase.mpr ⟨hn, hi⟩) hix
    exact ⟨x, he ▸ hix, only_j⟩

private theorem bound_in_span {p n : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ZMod p) (A : Finset (ZMod p)) (bal : IsBalancing p A)
    (cover : ∀ x, ∃ i, dotProduct x (v i) = 0)
    (minimal : ∀ j, ∃ x, dotProduct x (v j) = 0 ∧ ∀ i ≠ j, dotProduct x (v i) ≠ 0)
    (j : ι) :
    p ^ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v)) ≤
      A.card ^ (Fintype.card ι - 1) := by
  classical
  let W := Submodule.span (ZMod p) (Set.range v)
  let r := Module.finrank (ZMod p) W
  have hmem (i : ι) : v i ∈ W := Submodule.subset_span ⟨i, rfl⟩
  let w (i : ι) : W := ⟨v i, hmem i⟩
  let e : W ≃ₗ[ZMod p] (Fin r → ZMod p) := (Module.finBasis (ZMod p) W).equivFun
  let g (i : ι) := e (w i)
  have hspanW : Submodule.span (ZMod p) (Set.range w) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff W hmem).2 rfl
  have hspan : Submodule.span (ZMod p) (Set.range g) = ⊤ := by
    change Submodule.span (ZMod p) (Set.range (e ∘ w)) = ⊤
    rw [Set.range_comp, Submodule.span_image_linearEquiv, hspanW]
    simp
  have extend (ξ : Fin r → ZMod p) :
      ∃ x : Fin n → ZMod p, ∀ i, dotProduct x (v i) = dotProduct ξ (g i) := by
    let L := (dotProductEquiv (ZMod p) (Fin r) ξ).comp e.toLinearMap
    obtain ⟨L', hext⟩ := L.exists_extend
    obtain ⟨x, hx⟩ := (dotProductEquiv (ZMod p) (Fin n)).surjective L'
    refine ⟨x, fun i => ?_⟩
    calc
      dotProduct x (v i) = (dotProductEquiv (ZMod p) (Fin n) x) (v i) := rfl
      _ = L' (v i) := by rw [hx]
      _ = L (w i) := LinearMap.congr_fun hext (w i)
      _ = dotProduct ξ (g i) := rfl
  have restrict (x : Fin n → ZMod p) :
      ∃ ξ : Fin r → ZMod p, ∀ i, dotProduct ξ (g i) = dotProduct x (v i) := by
    let L := ((dotProductEquiv (ZMod p) (Fin n) x).comp W.subtype).comp e.symm.toLinearMap
    obtain ⟨ξ, hξ⟩ := (dotProductEquiv (ZMod p) (Fin r)).surjective L
    refine ⟨ξ, fun i => ?_⟩
    change (dotProductEquiv (ZMod p) (Fin r) ξ) (g i) = _
    rw [hξ]
    change dotProduct x ((e.symm (e (w i)) : W) : Fin n → ZMod p) = _
    rw [e.symm_apply_apply]
  apply deleted_card_bound g A hspan _ _ bal j
  · intro ξ
    obtain ⟨x, hx⟩ := extend ξ
    obtain ⟨i, hi⟩ := cover x
    exact ⟨i, (hx i).symm.trans hi⟩
  · intro k
    obtain ⟨x, hx, hother⟩ := minimal k
    obtain ⟨ξ, hξ⟩ := restrict x
    exact ⟨ξ, (hξ k).trans hx, fun i hi he => hother i hi ((hξ i).symm.trans he)⟩

private theorem independent_count {p n : ℕ} [Fact p.Prime] (v : Fin n → Fin n → ZMod p)
    (hind : LinearIndependent (ZMod p) v) (s : Finset (Fin n))
    (W : Submodule (ZMod p) (Fin n → ZMod p)) (hmem : ∀ i : s, v i.val ∈ W) :
    s.card ≤ Module.finrank (ZMod p) W := by
  have hi := hind.comp (Subtype.val : s → Fin n) Subtype.val_injective
  rw [← Fintype.card_coe, ← finrank_span_eq_card hi]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i))

private theorem ajt_of_balancing {p : ℕ} [hp : Fact p.Prime] {A : Finset (ZMod p)}
    (hbal : IsBalancing p A) (hcard : A.card ^ 2 ≤ p)
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p)) (hdet : IsUnit M.det) :
    ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ M.mulVec x = y := by
  classical
  suffices ∃ x : Fin n → ZMod p, ∀ i : Fin n, x i ≠ 0 ∧ (M.mulVec x) i ≠ 0 by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, M.mulVec x, fun i => (hx i).1, fun i => (hx i).2, rfl⟩
  by_contra hfail
  let basis := Pi.basisFun (ZMod p) (Fin n)
  let normal : Fin n ⊕ Fin n → Fin n → ZMod p := Sum.elim basis (fun i => M i)
  have cover (x : Fin n → ZMod p) : ∃ i, dotProduct x (normal i) = 0 := by
    by_contra! hn
    apply hfail
    refine ⟨x, fun i => ⟨?_, ?_⟩⟩
    · simpa [normal, basis] using hn (Sum.inl i)
    · change dotProduct (M i) x ≠ 0
      rw [dotProduct_comm]
      exact hn (Sum.inr i)
  obtain ⟨s, hs, hmin⟩ := minimal_subcover (fun x i => dotProduct x (normal i) = 0) cover
  let v (i : s) := normal i.val
  let W := Submodule.span (ZMod p) (Set.range v)
  let r := Module.finrank (ZMod p) W
  have hleft : s.toLeft.card ≤ r := by
    apply independent_count basis basis.linearIndependent s.toLeft W
    intro i
    exact Submodule.subset_span ⟨⟨Sum.inl i.val, Finset.mem_toLeft.mp i.property⟩, rfl⟩
  have hright : s.toRight.card ≤ r := by
    apply independent_count (fun i => M i) (Matrix.linearIndependent_rows_of_det_ne_zero hdet.ne_zero)
      s.toRight W
    intro i
    exact Submodule.subset_span ⟨⟨Sum.inr i.val, Finset.mem_toRight.mp i.property⟩, rfl⟩
  have hm : s.card ≤ 2 * r := by
    have he := Finset.card_toLeft_add_card_toRight (u := s)
    omega
  obtain ⟨j, _⟩ := hs 0
  have hsize : 0 < s.card := Finset.card_pos.mpr ⟨j.val, j.property⟩
  have hr : r ≠ 0 := by omega
  have hlt : A.card ^ 2 < p := hcard.lt_of_ne (fun he =>
    (by decide : (2 : ℕ) ≠ 1) ((hp.out.pow_eq_iff.mp he).2))
  have hbound : p ^ r ≤ A.card ^ (s.card - 1) := by
    simpa only [Fintype.card_coe] using bound_in_span v A hbal hs hmin j
  exact (lt_irrefl (p ^ r)) (calc
    p ^ r ≤ A.card ^ (s.card - 1) := hbound
    _ ≤ A.card ^ (2 * r) := Nat.pow_le_pow_right (Finset.card_pos.mpr hbal.1) (by omega)
    _ = (A.card ^ 2) ^ r := pow_mul _ _ _
    _ < p ^ r := Nat.pow_lt_pow_left hlt hr)

private theorem of_six {p : ℕ} [hp : Fact p.Prime] (hlarge : 37 ≤ p) {A : Finset (ZMod p)}
    (arc : NoHalfArc p A) (hc : A.card = 6)
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p)) (hdet : IsUnit M.det) :
    ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ M.mulVec x = y := by
  apply ajt_of_balancing (isBalancing_of_noHalfArc (hp.out.odd_of_ne_two (by omega))
    (Finset.card_pos.mp (by omega)) arc)
  · rw [hc]; omega
  · exact hdet

private theorem ajt_ge_37 (p : ℕ) [hp : Fact p.Prime] (hlarge : 37 ≤ p)
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod p)) (hdet : IsUnit M.det) :
    ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ M.mulVec x = y := by
  by_cases h : 53 ≤ p
  · exact ajt_of_balancing (isBalancing_of_noHalfArc (hp.out.odd_of_ne_two (by omega))
      (dyadic_nonempty p) (dyadic_noHalfArc p)) (dyadic_card_sq_lt hp.out h).le n M hdet
  have classify : ∀ k : Fin 53, 37 ≤ k.val → k.val.Prime →
      k.val = 37 ∨ k.val = 41 ∨ k.val = 43 ∨ k.val = 47 := by decide
  rcases classify ⟨p, by omega⟩ hlarge hp.out with he | he | he | he
  all_goals change p = _ at he; subst p
  · exact of_six hlarge alphabet37_noHalfArc alphabet37_card n M hdet
  · exact of_six hlarge alphabet41_noHalfArc alphabet41_card n M hdet
  · exact of_six hlarge alphabet43_noHalfArc alphabet43_card n M hdet
  · exact of_six hlarge alphabet47_noHalfArc alphabet47_card n M hdet

/-- Small primes `p ∈ {7, 11, 13, 17}` with `p < n`, four nonzero entries per row of `A` and
`A⁻¹`, and strictly increasing span rank of short row combinations. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → p ≤ 17 →
    ∀ (n : ℕ), p < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A l a ≠ 0 ∧ A l b ≠ 0 ∧ A l c ≠ 0 ∧ A l d ≠ 0)) →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A⁻¹ l a ≠ 0 ∧ A⁻¹ l b ≠ 0 ∧ A⁻¹ l c ≠ 0 ∧ A⁻¹ l d ≠ 0)) →
      (∀ r : ℕ, r < p - 1 → 4 * r + 1 ≤ n → r < Module.finrank (ZMod p) (Submodule.span (ZMod p) {y : Fin n → ZMod p | (Finset.univ.filter (fun i => y i ≠ 0)).card + (Finset.univ.filter (fun i => Matrix.vecMul y A i ≠ 0)).card ≤ 2 * ((n - 1) / (2 * p / 7)) + 1 + 4 * r})) →
      ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

/-- Intermediate primes `p ∈ {19, 23, 29, 31}` with `p < n`, four nonzero entries per row of `A`
and `A⁻¹`, and strictly increasing span rank of short row combinations. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 19 ≤ p → p ≤ 31 →
    ∀ (n : ℕ), p < n → ∀ (A : Matrix (Fin n) (Fin n) (ZMod p)), IsUnit A.det →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A l a ≠ 0 ∧ A l b ≠ 0 ∧ A l c ≠ 0 ∧ A l d ≠ 0)) →
      (∀ l, (∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ A⁻¹ l a ≠ 0 ∧ A⁻¹ l b ≠ 0 ∧ A⁻¹ l c ≠ 0 ∧ A⁻¹ l d ≠ 0)) →
      (∀ r : ℕ, r < p - 1 → 4 * r + 1 ≤ n → r < Module.finrank (ZMod p) (Submodule.span (ZMod p) {y : Fin n → ZMod p | (Finset.univ.filter (fun i => y i ≠ 0)).card + (Finset.univ.filter (fun i => Matrix.vecMul y A i ≠ 0)).card ≤ 2 * ((n - 1) / (2 * p / 7)) + 1 + 4 * r})) →
      ∃ x y : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y

theorem main : H1 → H2 →
    OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro hsmall hmid p hp h4 _ hne5 n hpn A hdet rows invrows ranks
  by_cases h37 : 37 ≤ p
  · exact ajt_ge_37 p h37 n A hdet
  · have hrange : (7 ≤ p ∧ p ≤ 17) ∨ (19 ≤ p ∧ p ≤ 31) := by
      have hchk : ∀ k : Fin 37, 4 ≤ k.val → k.val ≠ 5 → k.val.Prime →
          (7 ≤ k.val ∧ k.val ≤ 17) ∨ (19 ≤ k.val ∧ k.val ≤ 31) := by decide
      exact hchk ⟨p, by omega⟩ h4 hne5 hp.out
    rcases hrange with ⟨h7, h17⟩ | ⟨h19, h31⟩
    · exact hsmall p h7 h17 n hpn A hdet rows invrows ranks
    · exact hmid p h19 h31 n hpn A hdet rows invrows ranks

end OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
