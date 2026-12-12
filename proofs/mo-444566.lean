import OMAStatements.S_mo_444566

/-!
# Proof of MathOverflow 444566: Composition of Correspondences Pulled Back to CH₀

This file proves `OMA.S_mo_444566.main` with zero extra imports beyond
`OMAStatements.S_mo_444566`:
1. Using the pushforward action `act` and the Chow moving lemma (`r α = 0 → act α z = 0`),
   we prove that `ker(r)` is a two-sided ideal of `S.Corr` and that correspondence
   composition descends uniquely to a unital associative ring multiplication `star` on
   `S.CH0` compatible with `S.deg`.
2. For any group `G` of birational automorphisms with graph correspondences `B`, we prove
   `r([Γ_{f ∘ g}]) = r([Γ_f] ∘ [Γ_g])`, establish the circle-group law
   `t_{f ∘ g} = t_f + t_g + t_f ⋆ t_g`, involution identity `t_f ⋆ t_f = -(t_f + t_f)`,
   torsion-order divisibility on products, and the square-zero additivity criterion.
3. We construct the `ℙ²` Cremona involution model `ℤ³` with orthogonal idempotent
   composition reproducing `[Γ_ι]² = [Δ] + 3[ℓ×ℓ] ≠ [Δ]` while `r([Γ_ι]²) = r([Δ])`.
4. We construct the uniformly 3-torsion witness `ℤ × Fin 3` with `B.graph ι = (1, 2)`
   giving `t_ι = (0, 1) ≠ 0`, `t_ι ⋆ t_ι = (0, 1) ≠ 0`, and `t_{ι²} = 0 ≠ t_ι + t_ι`.
-/

namespace OMA.P_mo_444566

open OMA.S_mo_444566

/-! ## Section 1: Basic Additive, Multiplicative, and Ring Helpers -/

private theorem add_hom_zero {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 : f 0 + f 0 = f 0 + 0 := by rw [← hf 0 0, zero_add, add_zero]
  have h2 := congrArg (fun x => -f 0 + x) h1
  simpa only [← add_assoc, neg_add_cancel, zero_add] using h2

private theorem add_hom_neg {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x : A) : f (-x) = -f x := by
  have h1 : f (-x) + f x = 0 := by rw [← hf (-x) x, neg_add_cancel, add_hom_zero f hf]
  have h2 := congrArg (fun u => u + -f x) h1
  simpa only [add_assoc, add_neg_cancel, add_zero, zero_add] using h2

private theorem add_hom_sub {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A → B) (hf : ∀ x y, f (x + y) = f x + f y) (x y : A) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, hf, add_hom_neg f hf]

private theorem add_eq_zero_imp_eq_neg {A : Type} [AddCommGroup A] {a b : A}
    (h : a + b = 0) : b = -a := by
  have h1 := congrArg (fun u => -a + u) h
  simpa only [← add_assoc, neg_add_cancel, zero_add, add_zero] using h1

private theorem sub_eq_zero_iff_eq {A : Type} [AddCommGroup A] {a b : A} :
    a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun u => u + b) h
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h
    rw [h, sub_eq_add_neg, add_neg_cancel]

private abbrev mkAddCommGroup {G : Type} (zero : G) (add : G → G → G) (neg : G → G)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (zero_add : ∀ a, add zero a = a)
    (add_zero : ∀ a, add a zero = a)
    (add_comm : ∀ a b, add a b = add b a)
    (neg_add_cancel : ∀ a, add (neg a) a = zero) : AddCommGroup G :=
  letI : Zero G := ⟨zero⟩
  letI : Add G := ⟨add⟩
  letI : Neg G := ⟨neg⟩
  { add := add, add_assoc := add_assoc, zero := zero, zero_add := zero_add,
    add_zero := add_zero, nsmul := nsmulRec, add_comm := add_comm,
    neg := neg, zsmul := zsmulRec, neg_add_cancel := neg_add_cancel }

private abbrev mkRing {R : Type} (zero one : R) (add mul : R → R → R) (neg : R → R)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (zero_add : ∀ a, add zero a = a)
    (add_zero : ∀ a, add a zero = a)
    (add_comm : ∀ a b, add a b = add b a)
    (neg_add_cancel : ∀ a, add (neg a) a = zero)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a, mul one a = a)
    (mul_one : ∀ a, mul a one = a)
    (left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c))
    (zero_mul : ∀ a, mul zero a = zero)
    (mul_zero : ∀ a, mul a zero = zero) : Ring R :=
  letI : Zero R := ⟨zero⟩
  letI : One R := ⟨one⟩
  letI : Add R := ⟨add⟩
  letI : Mul R := ⟨mul⟩
  letI : Neg R := ⟨neg⟩
  { add := add, add_assoc := add_assoc, zero := zero, zero_add := zero_add,
    add_zero := add_zero, nsmul := nsmulRec, add_comm := add_comm,
    neg := neg, zsmul := zsmulRec, neg_add_cancel := neg_add_cancel,
    mul := mul, mul_assoc := mul_assoc, one := one, one_mul := one_mul,
    mul_one := mul_one, npow := npowRec, left_distrib := left_distrib,
    right_distrib := right_distrib, zero_mul := zero_mul, mul_zero := mul_zero }

private abbrev mkGroup {G : Type} (one : G) (mul : G → G → G) (inv : G → G)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a, mul one a = a)
    (mul_one : ∀ a, mul a one = a)
    (inv_mul_cancel : ∀ a, mul (inv a) a = one) : Group G :=
  letI : One G := ⟨one⟩
  letI : Mul G := ⟨mul⟩
  letI : Inv G := ⟨inv⟩
  { mul := mul, mul_assoc := mul_assoc, one := one, one_mul := one_mul,
    mul_one := mul_one, npow := npowRec, inv := inv, zpow := zpowRec,
    inv_mul_cancel := inv_mul_cancel }

/-! ## Section 2: Part 1 — Two-Sided Ideal `ker(r)` and Descended Ring Structure -/

private theorem act_zero_right (S : CorrespondenceRing) (α : S.Corr) :
    S.act α 0 = 0 :=
  add_hom_zero (S.act α) (S.act_add_right α)

private theorem ker_r_right_ideal (S : CorrespondenceRing) (α β : S.Corr)
    (hα : S.r α = 0) : S.r (α * β) = 0 := by
  rw [S.r_eq_act_eta, S.act_mul]
  exact S.moving_lemma α (S.act β (S.r 1)) hα

private theorem ker_r_left_ideal (S : CorrespondenceRing) (α β : S.Corr)
    (hβ : S.r β = 0) : S.r (α * β) = 0 := by
  rw [S.r_eq_act_eta, S.act_mul, ← S.r_eq_act_eta, hβ, act_zero_right]

private theorem act_eq_of_r_eq (S : CorrespondenceRing) {α₁ α₂ : S.Corr}
    (h : S.r α₁ = S.r α₂) (z : S.CH0) : S.act α₁ z = S.act α₂ z := by
  have hsub : S.r (α₁ - α₂) = 0 := by
    rw [add_hom_sub S.r S.r_add, h, sub_eq_add_neg, add_neg_cancel]
  have hact : S.act (α₁ - α₂) z = 0 := S.moving_lemma (α₁ - α₂) z hsub
  have hact_sub : S.act (α₁ - α₂) z = S.act α₁ z - S.act α₂ z :=
    add_hom_sub (fun u => S.act u z) (fun u v => S.act_add_left u v z) α₁ α₂
  rw [hact_sub] at hact
  exact sub_eq_zero_iff_eq.mp hact

private noncomputable def descendedStar (S : CorrespondenceRing) (x y : S.CH0) : S.CH0 :=
  S.act (Classical.choose (S.r_surj x)) y

private theorem descendedStar_r_left (S : CorrespondenceRing) (α : S.Corr) (y : S.CH0) :
    descendedStar S (S.r α) y = S.act α y := by
  unfold descendedStar
  exact act_eq_of_r_eq S (Classical.choose_spec (S.r_surj (S.r α))) y

private theorem descendedStar_isDescended (S : CorrespondenceRing) :
    IsDescendedMul S (descendedStar S) := by
  have hr_mul : ∀ α β, descendedStar S (S.r α) (S.r β) = S.r (α * β) := by
    intro α β
    rw [descendedStar_r_left, S.r_eq_act_eta β, ← S.act_mul, ← S.r_eq_act_eta]
  refine ⟨hr_mul, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    obtain ⟨γ, rfl⟩ := S.r_surj z
    rw [hr_mul α β, hr_mul (α * β) γ, hr_mul β γ, hr_mul α (β * γ), mul_assoc]
  · intro x
    obtain ⟨α, rfl⟩ := S.r_surj x
    rw [hr_mul 1 α, one_mul]
  · intro x
    obtain ⟨α, rfl⟩ := S.r_surj x
    rw [hr_mul α 1, mul_one]
  · intro x y z
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    obtain ⟨γ, rfl⟩ := S.r_surj z
    rw [← S.r_add α β, hr_mul (α + β) γ, right_distrib, S.r_add, hr_mul α γ, hr_mul β γ]
  · intro x y z
    obtain ⟨α, rfl⟩ := S.r_surj x
    obtain ⟨β, rfl⟩ := S.r_surj y
    obtain ⟨γ, rfl⟩ := S.r_surj z
    rw [← S.r_add β γ, hr_mul α (β + γ), left_distrib, S.r_add, hr_mul α β, hr_mul α γ]
  · intro x y
    obtain ⟨α, rfl⟩ := S.r_surj x
    rw [descendedStar_r_left, S.deg_act]

private theorem part1_main (S : CorrespondenceRing) :
    (∀ α β, S.r α = 0 → S.r (α * β) = 0) ∧
    (∀ α β, S.r β = 0 → S.r (α * β) = 0) ∧
    (∃ star : S.CH0 → S.CH0 → S.CH0,
      IsDescendedMul S star ∧
      ∀ star', IsDescendedMul S star' → ∀ x y, star' x y = star x y) := by
  refine ⟨ker_r_right_ideal S, ker_r_left_ideal S, descendedStar S, descendedStar_isDescended S, ?_⟩
  intro star' hstar' x y
  obtain ⟨α, rfl⟩ := S.r_surj x
  obtain ⟨β, rfl⟩ := S.r_surj y
  rw [hstar'.1 α β, (descendedStar_isDescended S).1 α β]

/-! ## Section 3: Part 2 — Birational Multiplicativity and Torsion Composition Laws -/

private theorem star_zero_left (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0)
    (hstar : IsDescendedMul S star) (y : S.CH0) : star 0 y = 0 :=
  add_hom_zero (fun x => star x y) (fun a b => hstar.2.2.2.2.1 a b y)

private theorem star_zero_right (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0)
    (hstar : IsDescendedMul S star) (x : S.CH0) : star x 0 = 0 :=
  add_hom_zero (fun y => star x y) (fun a b => hstar.2.2.2.2.2.1 x a b)

private theorem natMul_star_left (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0)
    (hstar : IsDescendedMul S star) (m : Nat) (x y : S.CH0) :
    natMul m (star x y) = star (natMul m x) y := by
  induction m with
  | zero => exact (star_zero_left S star hstar y).symm
  | succ k ih =>
    change natMul k (star x y) + star x y = star (natMul k x + x) y
    rw [ih, hstar.2.2.2.2.1]

private theorem natMul_star_right (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0)
    (hstar : IsDescendedMul S star) (n : Nat) (x y : S.CH0) :
    natMul n (star x y) = star x (natMul n y) := by
  induction n with
  | zero => exact (star_zero_right S star hstar x).symm
  | succ k ih =>
    change natMul k (star x y) + star x y = star x (natMul k y + y)
    rw [ih, hstar.2.2.2.2.2.1]

private theorem part2_main (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0)
    (hstar : IsDescendedMul S star) :
    (∀ x y, S.deg x = 0 → S.deg (star x y) = 0) ∧
    (∀ x y, S.deg y = 0 → S.deg (star x y) = 0) ∧
    (∀ m n x y, natMul m x = 0 → natMul n y = 0 →
      natMul m (star x y) = 0 ∧ natMul n (star x y) = 0) ∧
    (∀ (G : Type) [Group G] (B : BirGraph S G),
      (∀ f g, S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g)) ∧
      (∀ f g, star (S.r (B.graph f)) (S.r (B.graph g)) = S.r (B.graph (f * g))) ∧
      (torsionClass S B 1 = 0) ∧
      (∀ f, S.deg (torsionClass S B f) = 0) ∧
      (∀ f g, torsionClass S B (f * g) =
        torsionClass S B f + torsionClass S B g +
        star (torsionClass S B f) (torsionClass S B g)) ∧
      (∀ f, torsionClass S B f + torsionClass S B f⁻¹ +
        star (torsionClass S B f) (torsionClass S B f⁻¹) = 0) ∧
      (∀ f, f * f = 1 →
        star (torsionClass S B f) (torsionClass S B f) =
        -(torsionClass S B f + torsionClass S B f)) ∧
      ((∀ x y, S.deg x = 0 → S.deg y = 0 → star x y = 0) →
        ∀ f g, torsionClass S B (f * g) =
          torsionClass S B f + torsionClass S B g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx; rw [hstar.2.2.2.2.2.2, hx, Int.zero_mul]
  · intro x y hy; rw [hstar.2.2.2.2.2.2, hy, Int.mul_zero]
  · intro m n x y hmx hny
    constructor
    · rw [natMul_star_left S star hstar, hmx, star_zero_left S star hstar]
    · rw [natMul_star_right S star hstar, hny, star_zero_right S star hstar]
  · intro G _ B
    have hr_mul : ∀ f g, S.r (B.graph (f * g)) = S.r (B.graph f * B.graph g) := by
      intro f g
      rw [B.r_graph_mul, S.r_eq_act_eta (B.graph g), ← S.act_mul, ← S.r_eq_act_eta]
    have hstar_mul : ∀ f g, star (S.r (B.graph f)) (S.r (B.graph g)) = S.r (B.graph (f * g)) := by
      intro f g
      rw [hstar.1, hr_mul]
    have ht_one : torsionClass S B 1 = 0 := by
      unfold torsionClass
      rw [B.graph_one, sub_eq_add_neg, add_neg_cancel]
    have hdeg_t : ∀ f, S.deg (torsionClass S B f) = 0 := by
      intro f
      unfold torsionClass
      have hsub : S.deg (S.r (B.graph f) - S.r 1) = S.deg (S.r (B.graph f)) - S.deg (S.r 1) := by
        have hneg : ∀ x : S.CH0, S.deg (-x) = -S.deg x := by
          intro x
          have h0 : S.deg 0 = 0 := by
            have h1 : S.deg 0 + S.deg 0 = S.deg 0 + 0 := by
              rw [← S.deg_add 0 0, zero_add, Int.add_zero]
            omega
          have h1 : S.deg (-x) + S.deg x = 0 := by
            rw [← S.deg_add (-x) x, neg_add_cancel, h0]
          omega
        rw [sub_eq_add_neg, S.deg_add, hneg]; omega
      rw [hsub, B.deg_graph, S.deg_eta]; decide
    have ht_mul : ∀ f g, torsionClass S B (f * g) =
        torsionClass S B f + torsionClass S B g +
        star (torsionClass S B f) (torsionClass S B g) := by
      intro f g
      have hrf : S.r (B.graph f) = S.r 1 + torsionClass S B f := by
        unfold torsionClass
        rw [sub_eq_add_neg, add_comm (S.r (B.graph f)), ← add_assoc, add_neg_cancel, zero_add]
      have hrg : S.r (B.graph g) = S.r 1 + torsionClass S B g := by
        unfold torsionClass
        rw [sub_eq_add_neg, add_comm (S.r (B.graph g)), ← add_assoc, add_neg_cancel, zero_add]
      have hprod : S.r (B.graph (f * g)) =
          S.r 1 + (torsionClass S B f + torsionClass S B g +
            star (torsionClass S B f) (torsionClass S B g)) := by
        rw [← hstar_mul f g, hrf, hrg, hstar.2.2.2.2.1, hstar.2.2.2.2.2.1, hstar.2.2.2.2.2.1,
          hstar.2.2.1, hstar.2.2.1, hstar.2.2.2.1, add_assoc, add_assoc,
          ← add_assoc (torsionClass S B g), add_comm (torsionClass S B g) (torsionClass S B f),
          add_assoc]
      change S.r (B.graph (f * g)) - S.r 1 = _
      rw [hprod, sub_eq_add_neg, add_comm (S.r 1), add_assoc, add_neg_cancel, add_zero]
    have ht_inv : ∀ f, torsionClass S B f + torsionClass S B f⁻¹ +
        star (torsionClass S B f) (torsionClass S B f⁻¹) = 0 := by
      intro f
      have h1 := ht_mul f f⁻¹
      rw [mul_inv_cancel, ht_one] at h1
      exact h1.symm
    have ht_invol : ∀ f, f * f = 1 →
        star (torsionClass S B f) (torsionClass S B f) =
        -(torsionClass S B f + torsionClass S B f) := by
      intro f hf
      have h1 := ht_mul f f
      rw [hf, ht_one] at h1
      exact add_eq_zero_imp_eq_neg h1.symm
    have ht_sq0 : (∀ x y, S.deg x = 0 → S.deg y = 0 → star x y = 0) →
        ∀ f g, torsionClass S B (f * g) = torsionClass S B f + torsionClass S B g := by
      intro hsq f g
      rw [ht_mul f g, hsq _ _ (hdeg_t f) (hdeg_t g), add_zero]
    exact ⟨hr_mul, hstar_mul, ht_one, hdeg_t, ht_mul, ht_inv, ht_invol, ht_sq0⟩

/-! ## Section 4: Part 3 — Concrete `ℙ²` Cremona Involution Witness -/

private instance instACGInt : AddCommGroup Int :=
  mkAddCommGroup 0 Int.add Int.neg
    Int.add_assoc Int.zero_add Int.add_zero Int.add_comm Int.add_left_neg

private instance instRingInt3 : Ring (Int × Int × Int) :=
  mkRing (0, 0, 0) (1, 1, 1)
    (fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2))
    (fun a b => (a.1 * b.1, a.2.1 * b.2.1, a.2.2 * b.2.2))
    (fun a => (-a.1, -a.2.1, -a.2.2))
    (fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)))
    (fun _ => Prod.ext (Int.zero_add _) (Prod.ext (Int.zero_add _) (Int.zero_add _)))
    (fun _ => Prod.ext (Int.add_zero _) (Prod.ext (Int.add_zero _) (Int.add_zero _)))
    (fun _ _ => Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)))
    (fun _ => Prod.ext (Int.add_left_neg _) (Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)))
    (fun _ _ _ => Prod.ext (Int.mul_assoc _ _ _) (Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)))
    (fun _ => Prod.ext (Int.one_mul _) (Prod.ext (Int.one_mul _) (Int.one_mul _)))
    (fun _ => Prod.ext (Int.mul_one _) (Prod.ext (Int.mul_one _) (Int.mul_one _)))
    (fun _ _ _ => Prod.ext (Int.mul_add _ _ _) (Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)))
    (fun _ _ _ => Prod.ext (Int.add_mul _ _ _) (Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)))
    (fun _ => Prod.ext (Int.zero_mul _) (Prod.ext (Int.zero_mul _) (Int.zero_mul _)))
    (fun _ => Prod.ext (Int.mul_zero _) (Prod.ext (Int.mul_zero _) (Int.mul_zero _)))

private def p2CorrRing : CorrespondenceRing where
  Corr := Int × Int × Int
  CH0 := Int
  instRing := instRingInt3
  instAddCommGroup := instACGInt
  r α := α.2.2
  r_add _ _ := rfl
  r_surj z := ⟨(0, 0, z), rfl⟩
  act α z := α.2.2 * z
  act_one z := Int.one_mul z
  act_mul α β z := Int.mul_assoc α.2.2 β.2.2 z
  act_add_left α β z := Int.add_mul α.2.2 β.2.2 z
  act_add_right α z₁ z₂ := Int.mul_add α.2.2 z₁ z₂
  r_eq_act_eta α := (Int.mul_one α.2.2).symm
  moving_lemma α z hα := by change α.2.2 = 0 at hα; change α.2.2 * z = 0; rw [hα, Int.zero_mul]
  deg z := z
  deg_add _ _ := rfl
  deg_eta := rfl
  deg_act _ _ := rfl

private instance instGroupBoolXor : Group Bool :=
  mkGroup false xor id
    (fun a b c => by cases a <;> cases b <;> cases c <;> rfl)
    (fun a => by cases a <;> rfl)
    (fun a => by cases a <;> rfl)
    (fun a => by cases a <;> rfl)

private def cremonaGraph : BirGraph p2CorrRing Bool where
  graph b := if b then (1, 2, 1) else (1, 1, 1)
  graph_one := rfl
  deg_graph b := by cases b <;> rfl
  r_graph_mul f g := by cases f <;> cases g <;> rfl

private theorem part3_main :
    ∃ (S : CorrespondenceRing) (ellSq : S.Corr) (G : Type) (_ : Group G)
      (B : BirGraph S G) (ι : G),
      ι * ι = 1 ∧
      B.graph ι = 1 + ellSq ∧
      B.graph ι * B.graph ι = 1 + (ellSq + ellSq + ellSq) ∧
      B.graph ι * B.graph ι ≠ B.graph (ι * ι) ∧
      S.r ellSq = 0 ∧
      S.r (B.graph ι * B.graph ι) = S.r (B.graph (ι * ι)) := by
  refine ⟨p2CorrRing, ((0, 1, 0) : Int × Int × Int), Bool, instGroupBoolXor,
    cremonaGraph, true, rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro h
  have h2 : (4 : Int) = 1 := congrArg (fun x : Int × Int × Int => x.2.1) h
  omega

/-! ## Section 5: Part 4 — Concrete Uniformly 3-Torsion Witness with `T ⋆ T ≠ 0` -/

private inductive Z3 : Type
  | z0 | z1 | z2

private def z3Add : Z3 → Z3 → Z3
  | .z0, x => x
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def z3Neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def z3Mul : Z3 → Z3 → Z3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, x => x
  | x, .z1 => x
  | .z2, .z2 => .z1

private theorem z3Add_assoc (a b c : Z3) : z3Add (z3Add a b) c = z3Add a (z3Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem z3Add_zero (a : Z3) : z3Add a .z0 = a := by cases a <;> rfl
private theorem z3Zero_add (a : Z3) : z3Add .z0 a = a := by cases a <;> rfl
private theorem z3Add_comm (a b : Z3) : z3Add a b = z3Add b a := by cases a <;> cases b <;> rfl
private theorem z3Neg_add (a : Z3) : z3Add (z3Neg a) a = .z0 := by cases a <;> rfl

private theorem z3Mul_assoc (a b c : Z3) : z3Mul (z3Mul a b) c = z3Mul a (z3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem z3One_mul (a : Z3) : z3Mul .z1 a = a := by cases a <;> rfl
private theorem z3Mul_one (a : Z3) : z3Mul a .z1 = a := by cases a <;> rfl
private theorem z3Zero_mul (a : Z3) : z3Mul .z0 a = .z0 := by cases a <;> rfl
private theorem z3Mul_zero (a : Z3) : z3Mul a .z0 = .z0 := by cases a <;> rfl

private theorem z3Mul_add (a b c : Z3) : z3Mul a (z3Add b c) = z3Add (z3Mul a b) (z3Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem z3Add_mul (a b c : Z3) : z3Mul (z3Add a b) c = z3Add (z3Mul a c) (z3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private instance instRingIntZ3 : Ring (Int × Z3) :=
  mkRing (0, .z0) (1, .z1)
    (fun a b => (a.1 + b.1, z3Add a.2 b.2))
    (fun a b => (a.1 * b.1, z3Mul a.2 b.2))
    (fun a => (-a.1, z3Neg a.2))
    (fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (z3Add_assoc _ _ _))
    (fun _ => Prod.ext (Int.zero_add _) (z3Zero_add _))
    (fun _ => Prod.ext (Int.add_zero _) (z3Add_zero _))
    (fun _ _ => Prod.ext (Int.add_comm _ _) (z3Add_comm _ _))
    (fun _ => Prod.ext (Int.add_left_neg _) (z3Neg_add _))
    (fun _ _ _ => Prod.ext (Int.mul_assoc _ _ _) (z3Mul_assoc _ _ _))
    (fun a => Prod.ext (Int.one_mul a.1) (z3One_mul a.2))
    (fun a => Prod.ext (Int.mul_one a.1) (z3Mul_one a.2))
    (fun _ _ _ => Prod.ext (Int.mul_add _ _ _) (z3Mul_add _ _ _))
    (fun _ _ _ => Prod.ext (Int.add_mul _ _ _) (z3Add_mul _ _ _))
    (fun a => Prod.ext (Int.zero_mul a.1) (z3Zero_mul a.2))
    (fun a => Prod.ext (Int.mul_zero a.1) (z3Mul_zero a.2))

private def tor3CorrRing : CorrespondenceRing where
  Corr := Int × Z3
  CH0 := Int × Z3
  instRing := instRingIntZ3
  instAddCommGroup := instRingIntZ3.toAddCommGroup
  r α := α
  r_add _ _ := rfl
  r_surj z := ⟨z, rfl⟩
  act α z := (α.1 * z.1, z3Mul α.2 z.2)
  act_one _ := Prod.ext (Int.one_mul _) (z3One_mul _)
  act_mul _ _ _ := Prod.ext (Int.mul_assoc _ _ _) (z3Mul_assoc _ _ _)
  act_add_left _ _ _ := Prod.ext (Int.add_mul _ _ _) (z3Add_mul _ _ _)
  act_add_right _ _ _ := Prod.ext (Int.mul_add _ _ _) (z3Mul_add _ _ _)
  r_eq_act_eta _ := Prod.ext (Int.mul_one _).symm (z3Mul_one _).symm
  moving_lemma α z hα := by
    change α = (0, .z0) at hα
    rw [hα]
    exact Prod.ext (Int.zero_mul z.1) (z3Zero_mul z.2)
  deg z := z.1
  deg_add _ _ := rfl
  deg_eta := rfl
  deg_act _ _ := rfl

private def tor3Star (x y : tor3CorrRing.CH0) : tor3CorrRing.CH0 :=
  (x.1 * y.1, z3Mul x.2 y.2)

private def tor3Graph : BirGraph tor3CorrRing Bool where
  graph b := if b then (1, .z2) else (1, .z1)
  graph_one := rfl
  deg_graph b := by cases b <;> rfl
  r_graph_mul f g := by cases f <;> cases g <;> rfl

private theorem tor3Star_isDescended : IsDescendedMul tor3CorrRing tor3Star :=
  ⟨fun _ _ => rfl,
   fun _ _ _ => Prod.ext (Int.mul_assoc _ _ _) (z3Mul_assoc _ _ _),
   fun _ => Prod.ext (Int.one_mul _) (z3One_mul _),
   fun _ => Prod.ext (Int.mul_one _) (z3Mul_one _),
   fun _ _ _ => Prod.ext (Int.add_mul _ _ _) (z3Add_mul _ _ _),
   fun _ _ _ => Prod.ext (Int.mul_add _ _ _) (z3Mul_add _ _ _),
   fun _ _ => rfl⟩

private theorem part4_main :
    ∃ (S : CorrespondenceRing) (star : S.CH0 → S.CH0 → S.CH0) (G : Type) (_ : Group G)
      (B : BirGraph S G) (f : G),
      IsDescendedMul S star ∧
      f * f = 1 ∧
      (∀ x, S.deg x = 0 → natMul 3 x = 0) ∧
      torsionClass S B f ≠ 0 ∧
      star (torsionClass S B f) (torsionClass S B f) ≠ 0 ∧
      torsionClass S B (f * f) ≠ torsionClass S B f + torsionClass S B f := by
  refine ⟨tor3CorrRing, tor3Star, Bool, instGroupBoolXor,
    tor3Graph, true, tor3Star_isDescended, rfl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases x with ⟨a, u⟩
    change a = 0 at hx
    subst hx
    cases u <;> rfl
  · intro h
    have hv := congrArg (fun x : Int × Z3 => x.2) h
    cases hv
  · intro h
    have hv := congrArg (fun x : Int × Z3 => x.2) h
    cases hv
  · intro h
    have hv := congrArg (fun x : Int × Z3 => x.2) h
    cases hv

/-! ## Section 6: Assembly of `OMA.S_mo_444566.main` -/

private theorem main_proved : type_of% @OMA.S_mo_444566.main :=
  ⟨part1_main, part2_main, part3_main, part4_main⟩

end OMA.P_mo_444566

theorem OMA.solution : type_of% @OMA.S_mo_444566.main :=
  OMA.P_mo_444566.main_proved
