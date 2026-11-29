import OMAStatements.S_oeis_a329512
import Mathlib

/-!
# Coordination sequences of even honeycomb cylinders (OEIS A329512)

We prove that for every positive integer `n`, the growth series of the honeycomb
cylinder of circumference `2 * n` satisfies `(1 - X) * growth n n = numerator (2 * n)`.

The proof proceeds in four elementary steps:
1. Characterize `reached r (x, y) = true` as an explicit hexagon in `ℤ × ℤ` for
   both even and odd `r`.
2. Show that `endpoints (r - 2) ⊆ endpoints r`, so `sphere n n r` is the
   cardinality difference of the balls of radius `r` and `r - 2`.
3. Project `Quotient (orbit n n)` injectively into `ℤ × ℤ` via
   `(x, y) ↦ (x - y, y % n)` and evaluate `(ball n n r).card` in closed form by
   summing the fiber cardinalities over `d = x - y`.
4. Deduce the exact formula for `sphere n n r` and verify the power series
   identity coefficientwise.
-/

namespace OMA.A329512Proof

open OMA.S_oeis_a329512

private lemma reached_step_odd (m : ℕ)
    (ih : ∀ p : Point, reached (2 * m) p = true ↔
      -(m : ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) ≤ p.2 ∧ p.2 ≤ m ∧
      -(m : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m)
    (p : Point) :
    reached (2 * m + 1) p = true ↔
      -(m : ℤ) - 1 ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) - 1 ≤ p.2 ∧ p.2 ≤ m ∧
      -(m : ℤ) - 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m := by
  have hmod : (2 * m) % 2 = 0 := by omega
  simp only [reached, hmod, ↓reduceIte, Bool.or_eq_true, ih]
  constructor
  · rintro ((h | h) | h) <;> omega
  · intro h
    by_cases hx : p.1 = -(m : ℤ) - 1
    · left; right; omega
    · by_cases hy : p.2 = -(m : ℤ) - 1
      · right; omega
      · by_cases hs : p.1 + p.2 = -(m : ℤ) - 1
        · left; right; omega
        · left; left; omega

private lemma reached_step_even (m : ℕ)
    (ih : ∀ p : Point, reached (2 * m + 1) p = true ↔
      -(m : ℤ) - 1 ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) - 1 ≤ p.2 ∧ p.2 ≤ m ∧
      -(m : ℤ) - 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m)
    (p : Point) :
    reached (2 * (m + 1)) p = true ↔
      -((m + 1 : ℕ) : ℤ) ≤ p.1 ∧ p.1 ≤ (m + 1 : ℕ) ∧
      -((m + 1 : ℕ) : ℤ) ≤ p.2 ∧ p.2 ≤ (m + 1 : ℕ) ∧
      -((m + 1 : ℕ) : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (m + 1 : ℕ) := by
  have hrew : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [hrew, reached]
  simp only [hmod, ↓reduceIte, Bool.or_eq_true, ih]
  constructor
  · rintro ((h | h) | h) <;> omega
  · intro h
    by_cases hx : p.1 = ((m + 1 : ℕ) : ℤ)
    · left; right; omega
    · by_cases hy : p.2 = ((m + 1 : ℕ) : ℤ)
      · right; omega
      · by_cases hs : p.1 + p.2 = ((m + 1 : ℕ) : ℤ)
        · left; right; omega
        · left; left; omega

private lemma reached_two_mul (m : ℕ) (p : Point) :
    reached (2 * m) p = true ↔
      -(m : ℤ) ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) ≤ p.2 ∧ p.2 ≤ m ∧
      -(m : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m := by
  induction m generalizing p with
  | zero =>
    simp only [reached, decide_eq_true_eq, Nat.cast_zero, neg_zero]
    rcases p with ⟨x, y⟩
    simp only [Prod.mk.injEq]
    omega
  | succ m ih =>
    exact reached_step_even m (reached_step_odd m ih) p

private lemma reached_two_mul_add_one (m : ℕ) (p : Point) :
    reached (2 * m + 1) p = true ↔
      -(m : ℤ) - 1 ≤ p.1 ∧ p.1 ≤ m ∧ -(m : ℤ) - 1 ≤ p.2 ∧ p.2 ≤ m ∧
      -(m : ℤ) - 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ m :=
  reached_step_odd m (reached_two_mul m) p

private lemma mem_endpoints_iff (r : ℕ) (p : Point) :
    p ∈ endpoints r ↔ reached r p = true := by
  simp only [endpoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h' := (reached_two_mul m p).mp (by simpa [two_mul] using h)
    omega
  · have h' := (reached_two_mul_add_one m p).mp h
    omega

private lemma endpoints_sub_two_subset (r : ℕ) (hr : 2 ≤ r) :
    endpoints (r - 2) ⊆ endpoints r := by
  intro p hp
  rw [mem_endpoints_iff] at hp ⊢
  rcases Nat.even_or_odd (r - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hr2 : r - 2 = 2 * m := by omega
    have hr' : r = 2 * (m + 1) := by omega
    rw [hr2, reached_two_mul] at hp
    rw [hr', reached_two_mul]
    omega
  · have hr' : r = 2 * (m + 1) + 1 := by omega
    rw [hm, reached_two_mul_add_one] at hp
    rw [hr', reached_two_mul_add_one]
    omega

private lemma sphere_eq_sub (n r : ℕ) (hr : 2 ≤ r) :
    sphere n n r = (ball n n r).card - (ball n n (r - 2)).card := by
  classical
  have hlt : ¬ r < 2 := by omega
  simp only [sphere, hlt, ↓reduceIte]
  have hsub : ball n n (r - 2) ⊆ ball n n r := by
    simpa [ball] using Finset.image_subset_image (endpoints_sub_two_subset r hr)
  exact Finset.card_sdiff_of_subset hsub

private def proj (n : ℕ) (p : Point) : ℤ × ℤ :=
  (p.1 - p.2, p.2 % (n : ℤ))

private lemma orbit_iff_proj (n : ℕ) (p q : Point) :
    (orbit n n).r p q ↔ proj n p = proj n q := by
  simp only [proj, Prod.mk.injEq]
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [h2, Int.add_mul_emod_self_right]
  · rintro ⟨h1, h2⟩
    have hdvd : (n : ℤ) ∣ (p.2 - q.2) :=
      Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp h2)
    rcases hdvd with ⟨k, hk⟩
    exact ⟨k, by linarith, by linarith⟩

private lemma ball_card_eq_image_proj (n r : ℕ) :
    (ball n n r).card = ((endpoints r).image (proj n)).card := by
  classical
  let f : Quotient (orbit n n) → ℤ × ℤ :=
    Quotient.lift (proj n) (fun _ _ h => (orbit_iff_proj n _ _).mp h)
  have hf : Function.Injective f := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun p q hpq => ?_) hab
    exact Quotient.sound ((orbit_iff_proj n p q).mpr hpq)
  have himg : (ball n n r).image f = (endpoints r).image (proj n) := by
    simp only [ball, Finset.image_image]
    rfl
  rw [← himg, Finset.card_image_of_injective _ hf]

private lemma card_image_emod_Icc_of_le (n : ℕ) (_hn : 0 < n) (L U : ℤ)
    (hLU : L ≤ U) (hkle : (U + 1 - L).toNat ≤ n) :
    ((Finset.Icc L U).image (fun y : ℤ => y % (n : ℤ))).card = (U + 1 - L).toNat := by
  have hinj : Set.InjOn (fun y : ℤ => y % (n : ℤ)) (Finset.Icc L U : Set ℤ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hy₁ hy₂
    have hdvd : (n : ℤ) ∣ (y₁ - y₂) :=
      Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp heq)
    rcases hdvd with ⟨k, hk⟩
    have hlt1 : y₁ - y₂ < (n : ℤ) := by omega
    have hlt2 : -(n : ℤ) < y₁ - y₂ := by omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  rw [Finset.card_image_of_injOn hinj, Int.card_Icc]

private lemma card_image_emod_Icc (n : ℕ) (hn : 0 < n) (L U : ℤ) :
    ((Finset.Icc L U).image (fun y : ℤ => y % (n : ℤ))).card =
      min n (U + 1 - L).toNat := by
  by_cases hLU : L ≤ U
  · by_cases hle : (U + 1 - L).toNat ≤ n
    · rw [card_image_emod_Icc_of_le n hn L U hLU hle, min_eq_right hle]
    · have hge : n ≤ (U + 1 - L).toNat := by omega
      rw [min_eq_left hge]
      apply le_antisymm
      · have hsub : (Finset.Icc L U).image (fun y : ℤ => y % (n : ℤ)) ⊆
            Finset.Ico 0 (n : ℤ) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
          rw [Finset.mem_Ico]
          exact ⟨Int.emod_nonneg y (by omega), Int.emod_lt_of_pos y (by omega)⟩
        calc ((Finset.Icc L U).image (fun y : ℤ => y % (n : ℤ))).card
            ≤ (Finset.Ico (0 : ℤ) (n : ℤ)).card := Finset.card_le_card hsub
          _ = n := by rw [Int.card_Ico]; omega
      · have hsub : Finset.Icc L (L + (n : ℤ) - 1) ⊆ Finset.Icc L U := by
          intro y hy
          simp only [Finset.mem_Icc] at hy ⊢
          omega
        have hcard := card_image_emod_Icc_of_le n hn L (L + (n : ℤ) - 1) (by omega) (by omega)
        have hcard' : ((Finset.Icc L (L + (n : ℤ) - 1)).image (fun y : ℤ => y % (n : ℤ))).card = n := by
          rw [hcard]; omega
        calc n = ((Finset.Icc L (L + (n : ℤ) - 1)).image (fun y : ℤ => y % (n : ℤ))).card :=
              hcard'.symm
          _ ≤ ((Finset.Icc L U).image (fun y : ℤ => y % (n : ℤ))).card :=
              Finset.card_le_card (Finset.image_subset_image hsub)
  · have hemp : Finset.Icc L U = ∅ := Finset.Icc_eq_empty hLU
    rw [hemp, Finset.image_empty, Finset.card_empty]
    have h0 : (U + 1 - L).toNat = 0 := by omega
    rw [h0, Nat.min_zero]

private lemma fiber_card_eq (n r : ℕ) (hn : 0 < n) (d L U : ℤ)
    (hfib : ∀ y : ℤ, (y + d, y) ∈ endpoints r ↔ L ≤ y ∧ y ≤ U) :
    (((endpoints r).image (proj n)).filter (fun z => z.1 = d)).card =
      min n (U + 1 - L).toNat := by
  have hset : ((endpoints r).image (proj n)).filter (fun z => z.1 = d) =
      (Finset.Icc L U).image (fun y : ℤ => (d, y % (n : ℤ))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, proj, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨x, y⟩, hxy, rfl, rfl⟩, rfl⟩
      refine ⟨y, ?_, rfl, rfl⟩
      rw [← hfib y]
      have hx : y + (x - y) = x := by omega
      simpa [hx] using hxy
    · rintro ⟨y, hy, rfl, rfl⟩
      refine ⟨⟨(y + d, y), (hfib y).mpr hy, by omega, rfl⟩, rfl⟩
  rw [hset]
  have hcomp : (Finset.Icc L U).image (fun y : ℤ => (d, y % (n : ℤ))) =
      ((Finset.Icc L U).image (fun y : ℤ => y % (n : ℤ))).image (fun r => (d, r)) := by
    rw [Finset.image_image]
    rfl
  rw [hcomp, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  exact card_image_emod_Icc n hn L U

private lemma sum_Icc_alt (m a b : ℕ) :
    ∑ d ∈ Finset.Icc (-(m : ℤ)) m, (if ((m : ℤ) - d) % 2 = 0 then a else b) =
      (m + 1) * a + m * b := by
  induction m generalizing a b with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 : (-((m + 1 : ℕ) : ℤ)) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2]
    have he1 : (((m + 1 : ℕ) : ℤ) - -((m + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
    have he2 : (((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
    simp only [he1, he2, ↓reduceIte]
    have hflip : ∀ d ∈ Finset.Icc (-(m : ℤ)) m,
        (if (((m + 1 : ℕ) : ℤ) - d) % 2 = 0 then a else b) =
        (if ((m : ℤ) - d) % 2 = 0 then b else a) := by
      intro d _
      by_cases h : ((m : ℤ) - d) % 2 = 0
      · have h' : (((m + 1 : ℕ) : ℤ) - d) % 2 ≠ 0 := by omega
        rw [if_neg h', if_pos h]
      · have h' : (((m + 1 : ℕ) : ℤ) - d) % 2 = 0 := by omega
        rw [if_pos h', if_neg h]
    rw [Finset.sum_congr rfl hflip, ih b a]
    ring

private lemma two_mul_sum_min (n m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, min n k =
      if m < n then m * (m + 1) else n * (n - 1) + 2 * (m + 1 - n) * n := by
  induction m with
  | zero =>
    cases n <;> simp
  | succ m ih =>
    have h1 : 1 ≤ m + 1 := by omega
    rw [Finset.sum_Icc_succ_top h1, mul_add, ih]
    split_ifs with hlt1 hlt2 hlt3
    · have hmin : min n (m + 1) = m + 1 := Nat.min_eq_right (by omega)
      rw [hmin]; ring
    · have hmn : n = m + 1 := by omega
      subst hmn
      rw [min_self]
      zify [show 1 ≤ m + 1 by omega, show m + 1 ≤ m + 1 + 1 by omega]
      ring
    · omega
    · have hmin : min n (m + 1) = n := Nat.min_eq_left (by omega)
      rw [hmin]
      zify [show n ≤ m + 1 by omega, show n ≤ m + 1 + 1 by omega]
      linarith

private lemma sum_Ioc_min (n m : ℕ) (c : ℤ) :
    ∑ d ∈ Finset.Ioc (c - m) c, min n (c + 1 - d).toNat =
      ∑ k ∈ Finset.Icc 1 m, min n k := by
  refine Finset.sum_bij (fun d _ => (c + 1 - d).toNat) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_Ioc, Finset.mem_Icc] at hd ⊢
    omega
  · intro d₁ hd₁ d₂ hd₂ h
    simp only [Finset.mem_Ioc] at hd₁ hd₂
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨c + 1 - (k : ℤ), ?_, ?_⟩
    · simp only [Finset.mem_Ioc]; omega
    · omega
  · intro d _; rfl

private lemma sum_Ico_min (n m : ℕ) (c : ℤ) :
    ∑ d ∈ Finset.Ico (-c) (-c + m), min n (c + 1 + d).toNat =
      ∑ k ∈ Finset.Icc 1 m, min n k := by
  refine Finset.sum_bij (fun d _ => (c + 1 + d).toNat) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hd ⊢
    omega
  · intro d₁ hd₁ d₂ hd₂ h
    simp only [Finset.mem_Ico] at hd₁ hd₂
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(k : ℤ) - c - 1, ?_, ?_⟩
    · simp only [Finset.mem_Ico]; omega
    · omega
  · intro d _; rfl

private lemma ball_card_two_mul (n m : ℕ) (hn : 0 < n) :
    (ball n n (2 * m)).card =
      if m < n then 3 * m ^ 2 + 3 * m + 1 else n * (4 * m + 2 - n) := by
  rw [ball_card_eq_image_proj]
  have hmaps : ∀ z ∈ (endpoints (2 * m)).image (proj n),
      z.1 ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m : ℤ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [mem_endpoints_iff, reached_two_mul] at hp
    simp only [proj, Finset.mem_Icc]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsplit1 : Finset.Icc (-(2 * m : ℤ)) (2 * m : ℤ) =
      Finset.Ico (-(2 * m : ℤ)) (-(m : ℤ)) ∪ Finset.Icc (-(m : ℤ)) (2 * m : ℤ) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.Ico (-(2 * m : ℤ)) (-(m : ℤ)))
      (Finset.Icc (-(m : ℤ)) (2 * m : ℤ)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hsplit2 : Finset.Icc (-(m : ℤ)) (2 * m : ℤ) =
      Finset.Icc (-(m : ℤ)) (m : ℤ) ∪ Finset.Ioc (m : ℤ) (2 * m : ℤ) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj2 : Disjoint (Finset.Icc (-(m : ℤ)) (m : ℤ))
      (Finset.Ioc (m : ℤ) (2 * m : ℤ)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  have hleft : ∑ d ∈ Finset.Ico (-(2 * m : ℤ)) (-(m : ℤ)),
      (((endpoints (2 * m)).image (proj n)).filter (fun z => z.1 = d)).card =
      ∑ k ∈ Finset.Icc 1 m, min n k := by
    have hcongr : ∑ d ∈ Finset.Ico (-(2 * m : ℤ)) (-(m : ℤ)),
        (((endpoints (2 * m)).image (proj n)).filter (fun z => z.1 = d)).card =
        ∑ d ∈ Finset.Ico (-(2 * m : ℤ)) (-(2 * m : ℤ) + m),
          min n ((2 * m : ℤ) + 1 + d).toNat := by
      have hdom : Finset.Ico (-(2 * m : ℤ)) (-(m : ℤ)) =
          Finset.Ico (-(2 * m : ℤ)) (-(2 * m : ℤ) + m) := by
        congr 1; omega
      rw [hdom]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Ico] at hd
      have hfib : ∀ y : ℤ, (y + d, y) ∈ endpoints (2 * m) ↔ -(m : ℤ) - d ≤ y ∧ y ≤ m := by
        intro y
        rw [mem_endpoints_iff, reached_two_mul]
        omega
      rw [fiber_card_eq n (2 * m) hn d (-(m : ℤ) - d) m hfib]
      congr 2; omega
    rw [hcongr, sum_Ico_min n m (2 * m : ℤ)]
  have hright : ∑ d ∈ Finset.Ioc (m : ℤ) (2 * m : ℤ),
      (((endpoints (2 * m)).image (proj n)).filter (fun z => z.1 = d)).card =
      ∑ k ∈ Finset.Icc 1 m, min n k := by
    have hcongr : ∑ d ∈ Finset.Ioc (m : ℤ) (2 * m : ℤ),
        (((endpoints (2 * m)).image (proj n)).filter (fun z => z.1 = d)).card =
        ∑ d ∈ Finset.Ioc ((2 * m : ℤ) - m) (2 * m : ℤ),
          min n ((2 * m : ℤ) + 1 - d).toNat := by
      have hdom : Finset.Ioc (m : ℤ) (2 * m : ℤ) =
          Finset.Ioc ((2 * m : ℤ) - m) (2 * m : ℤ) := by
        congr 1; omega
      rw [hdom]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Ioc] at hd
      have hfib : ∀ y : ℤ, (y + d, y) ∈ endpoints (2 * m) ↔ -(m : ℤ) ≤ y ∧ y ≤ (m : ℤ) - d := by
        intro y
        rw [mem_endpoints_iff, reached_two_mul]
        omega
      rw [fiber_card_eq n (2 * m) hn d (-(m : ℤ)) ((m : ℤ) - d) hfib]
      congr 2; omega
    rw [hcongr, sum_Ioc_min n m (2 * m : ℤ)]
  have hmid : ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (((endpoints (2 * m)).image (proj n)).filter (fun z => z.1 = d)).card =
      (m + 1) * min n (m + 1) + m * min n m := by
    have hcongr : ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        (((endpoints (2 * m)).image (proj n)).filter (fun z => z.1 = d)).card =
        ∑ d ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (if ((m : ℤ) - d) % 2 = 0 then min n (m + 1) else min n m) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Icc] at hd
      have hfib : ∀ y : ℤ, (y + d, y) ∈ endpoints (2 * m) ↔
          -(((m : ℤ) + d) / 2) ≤ y ∧ y ≤ ((m : ℤ) - d) / 2 := by
        intro y
        rw [mem_endpoints_iff, reached_two_mul]
        omega
      rw [fiber_card_eq n (2 * m) hn d (-(((m : ℤ) + d) / 2)) (((m : ℤ) - d) / 2) hfib]
      split_ifs with hev
      · congr 1; omega
      · congr 1; omega
    rw [hcongr, sum_Icc_alt]
  rw [hleft, hright, hmid]
  have h2 := two_mul_sum_min n m
  have hrearr : (∑ k ∈ Finset.Icc 1 m, min n k) +
      ((m + 1) * min n (m + 1) + m * min n m + ∑ k ∈ Finset.Icc 1 m, min n k) =
      (m + 1) * min n (m + 1) + m * min n m + 2 * ∑ k ∈ Finset.Icc 1 m, min n k := by ring
  rw [hrearr, h2]
  split_ifs with hlt
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
    ring
  · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    zify [show 1 ≤ n by omega, show n ≤ m + 1 by omega, show n ≤ 4 * m + 2 by omega]
    ring

private lemma ball_card_two_mul_add_one (n m : ℕ) (hn : 0 < n) :
    (ball n n (2 * m + 1)).card =
      if m < n then 3 * (m + 1) ^ 2 else n * (4 * m + 4 - n) := by
  rw [ball_card_eq_image_proj]
  have hmaps : ∀ z ∈ (endpoints (2 * m + 1)).image (proj n),
      z.1 ∈ Finset.Icc (-(2 * m + 1 : ℤ)) (2 * m + 1 : ℤ) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [mem_endpoints_iff, reached_two_mul_add_one] at hp
    simp only [proj, Finset.mem_Icc]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hsplit1 : Finset.Icc (-(2 * m + 1 : ℤ)) (2 * m + 1 : ℤ) =
      Finset.Ico (-(2 * m + 1 : ℤ)) (-(m : ℤ) - 1) ∪
      Finset.Icc (-(m : ℤ) - 1) (2 * m + 1 : ℤ) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.Ico (-(2 * m + 1 : ℤ)) (-(m : ℤ) - 1))
      (Finset.Icc (-(m : ℤ) - 1) (2 * m + 1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hsplit2 : Finset.Icc (-(m : ℤ) - 1) (2 * m + 1 : ℤ) =
      Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1) ∪
      Finset.Ioc ((m : ℤ) + 1) (2 * m + 1 : ℤ) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj2 : Disjoint (Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1))
      (Finset.Ioc ((m : ℤ) + 1) (2 * m + 1 : ℤ)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  have hleft : ∑ d ∈ Finset.Ico (-(2 * m + 1 : ℤ)) (-(m : ℤ) - 1),
      (((endpoints (2 * m + 1)).image (proj n)).filter (fun z => z.1 = d)).card =
      ∑ k ∈ Finset.Icc 1 m, min n k := by
    have hcongr : ∑ d ∈ Finset.Ico (-(2 * m + 1 : ℤ)) (-(m : ℤ) - 1),
        (((endpoints (2 * m + 1)).image (proj n)).filter (fun z => z.1 = d)).card =
        ∑ d ∈ Finset.Ico (-(2 * m + 1 : ℤ)) (-(2 * m + 1 : ℤ) + m),
          min n ((2 * m + 1 : ℤ) + 1 + d).toNat := by
      have hdom : Finset.Ico (-(2 * m + 1 : ℤ)) (-(m : ℤ) - 1) =
          Finset.Ico (-(2 * m + 1 : ℤ)) (-(2 * m + 1 : ℤ) + m) := by
        congr 1; omega
      rw [hdom]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Ico] at hd
      have hfib : ∀ y : ℤ, (y + d, y) ∈ endpoints (2 * m + 1) ↔
          -(m : ℤ) - 1 - d ≤ y ∧ y ≤ m := by
        intro y
        rw [mem_endpoints_iff, reached_two_mul_add_one]
        omega
      rw [fiber_card_eq n (2 * m + 1) hn d (-(m : ℤ) - 1 - d) m hfib]
      congr 2; omega
    rw [hcongr, sum_Ico_min n m (2 * m + 1 : ℤ)]
  have hright : ∑ d ∈ Finset.Ioc ((m : ℤ) + 1) (2 * m + 1 : ℤ),
      (((endpoints (2 * m + 1)).image (proj n)).filter (fun z => z.1 = d)).card =
      ∑ k ∈ Finset.Icc 1 m, min n k := by
    have hcongr : ∑ d ∈ Finset.Ioc ((m : ℤ) + 1) (2 * m + 1 : ℤ),
        (((endpoints (2 * m + 1)).image (proj n)).filter (fun z => z.1 = d)).card =
        ∑ d ∈ Finset.Ioc ((2 * m + 1 : ℤ) - m) (2 * m + 1 : ℤ),
          min n ((2 * m + 1 : ℤ) + 1 - d).toNat := by
      have hdom : Finset.Ioc ((m : ℤ) + 1) (2 * m + 1 : ℤ) =
          Finset.Ioc ((2 * m + 1 : ℤ) - m) (2 * m + 1 : ℤ) := by
        congr 1; omega
      rw [hdom]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Ioc] at hd
      have hfib : ∀ y : ℤ, (y + d, y) ∈ endpoints (2 * m + 1) ↔
          -(m : ℤ) - 1 ≤ y ∧ y ≤ (m : ℤ) - d := by
        intro y
        rw [mem_endpoints_iff, reached_two_mul_add_one]
        omega
      rw [fiber_card_eq n (2 * m + 1) hn d (-(m : ℤ) - 1) ((m : ℤ) - d) hfib]
      congr 2; omega
    rw [hcongr, sum_Ioc_min n m (2 * m + 1 : ℤ)]
  have hmid : ∑ d ∈ Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1),
      (((endpoints (2 * m + 1)).image (proj n)).filter (fun z => z.1 = d)).card =
      (2 * m + 3) * min n (m + 1) := by
    have hcongr : ∑ d ∈ Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1),
        (((endpoints (2 * m + 1)).image (proj n)).filter (fun z => z.1 = d)).card =
        ∑ _d ∈ Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1), min n (m + 1) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [Finset.mem_Icc] at hd
      have hfib : ∀ y : ℤ, (y + d, y) ∈ endpoints (2 * m + 1) ↔
          -(((m : ℤ) + 1 + d) / 2) ≤ y ∧ y ≤ ((m : ℤ) - d) / 2 := by
        intro y
        rw [mem_endpoints_iff, reached_two_mul_add_one]
        omega
      rw [fiber_card_eq n (2 * m + 1) hn d (-(((m : ℤ) + 1 + d) / 2)) (((m : ℤ) - d) / 2) hfib]
      congr 1; omega
    rw [hcongr, Finset.sum_const, Int.card_Icc, smul_eq_mul]
    congr 1; omega
  rw [hleft, hright, hmid]
  have h2 := two_mul_sum_min n m
  have hrearr : (∑ k ∈ Finset.Icc 1 m, min n k) +
      ((2 * m + 3) * min n (m + 1) + ∑ k ∈ Finset.Icc 1 m, min n k) =
      (2 * m + 3) * min n (m + 1) + 2 * ∑ k ∈ Finset.Icc 1 m, min n k := by ring
  rw [hrearr, h2]
  split_ifs with hlt
  · rw [Nat.min_eq_right (by omega)]
    ring
  · rw [Nat.min_eq_left (by omega)]
    zify [show 1 ≤ n by omega, show n ≤ m + 1 by omega, show n ≤ 4 * m + 4 by omega]
    ring

private lemma sphere_eq (n r : ℕ) (hn : 0 < n) :
    sphere n n r =
      if r = 0 then 1
      else if r = 1 then 3
      else if r < 2 * n then 3 * r
      else if r = 2 * n then 5 * n - 1
      else 4 * n := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [sphere, show (0 : ℕ) < 2 by omega, ↓reduceIte]
    simpa [hn] using ball_card_two_mul n 0 hn
  · by_cases hr1 : r = 1
    · subst hr1
      simp only [sphere, show (1 : ℕ) < 2 by omega, ↓reduceIte]
      simpa [hn] using ball_card_two_mul_add_one n 0 hn
    · have hr2 : 2 ≤ r := by omega
      rw [sphere_eq_sub n r hr2]
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hr_eq : r = 2 * m := by omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
        have hrsub : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [hr_eq, hrsub, ball_card_two_mul n (k + 1) hn, ball_card_two_mul n k hn]
        by_cases hlt : k + 1 < n
        · have hlt' : k < n := by omega
          simp only [hlt, hlt', ↓reduceIte, show 2 * (k + 1) ≠ 0 by omega,
            show 2 * (k + 1) ≠ 1 by omega, show 2 * (k + 1) < 2 * n by omega]
          exact Nat.sub_eq_of_eq_add (by simp only [Nat.succ_eq_add_one]; ring)
        · by_cases hmeq : k + 1 = n
          · subst hmeq
            have hlt' : k < k + 1 := by omega
            simp only [lt_irrefl, hlt', ↓reduceIte, show 2 * (k + 1) ≠ 0 by omega,
              show 2 * (k + 1) ≠ 1 by omega]
            apply Nat.sub_eq_of_eq_add
            zify [show k + 1 ≤ 4 * (k + 1) + 2 by omega, show 1 ≤ 5 * (k + 1) by omega]
            ring
          · have hlt' : ¬ k < n := by omega
            simp only [hlt, hlt', ↓reduceIte, show 2 * (k + 1) ≠ 0 by omega,
              show 2 * (k + 1) ≠ 1 by omega, show ¬ 2 * (k + 1) < 2 * n by omega,
              show 2 * (k + 1) ≠ 2 * n by omega]
            apply Nat.sub_eq_of_eq_add
            zify [show n ≤ 4 * (k + 1) + 2 by omega, show n ≤ 4 * k + 2 by omega]
            ring
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
        have hrsub : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
        rw [hm, hrsub, ball_card_two_mul_add_one n (k + 1) hn, ball_card_two_mul_add_one n k hn]
        by_cases hlt : k + 1 < n
        · have hlt' : k < n := by omega
          simp only [hlt, hlt', ↓reduceIte, show 2 * (k + 1) + 1 ≠ 0 by omega,
            show 2 * (k + 1) + 1 ≠ 1 by omega, show 2 * (k + 1) + 1 < 2 * n by omega]
          exact Nat.sub_eq_of_eq_add (by simp only [Nat.succ_eq_add_one]; ring)
        · by_cases hmeq : k + 1 = n
          · subst hmeq
            have hlt' : k < k + 1 := by omega
            simp only [lt_irrefl, hlt', ↓reduceIte, show 2 * (k + 1) + 1 ≠ 0 by omega,
              show 2 * (k + 1) + 1 ≠ 1 by omega, show ¬ 2 * (k + 1) + 1 < 2 * (k + 1) by omega,
              show 2 * (k + 1) + 1 ≠ 2 * (k + 1) by omega]
            apply Nat.sub_eq_of_eq_add
            zify [show k + 1 ≤ 4 * (k + 1) + 4 by omega]
            ring
          · have hlt' : ¬ k < n := by omega
            simp only [hlt, hlt', ↓reduceIte, show 2 * (k + 1) + 1 ≠ 0 by omega,
              show 2 * (k + 1) + 1 ≠ 1 by omega, show ¬ 2 * (k + 1) + 1 < 2 * n by omega,
              show 2 * (k + 1) + 1 ≠ 2 * n by omega]
            apply Nat.sub_eq_of_eq_add
            zify [show n ≤ 4 * (k + 1) + 4 by omega, show n ≤ 4 * k + 4 by omega]
            ring

private lemma coeff_numerator_two_mul (n r : ℕ) (hn : 0 < n) :
    PowerSeries.coeff r (numerator (2 * n)) =
      if r = 0 then 1
      else if r = 1 then 2
      else if r < 2 * n then 3
      else if r = 2 * n then 2 - (n : ℤ)
      else if r = 2 * n + 1 then 1 - (n : ℤ)
      else 0 := by
  unfold numerator
  simp only [map_add, map_sum, PowerSeries.coeff_one, PowerSeries.coeff_monomial]
  have hdiv1 : (2 * n) / 2 = n := by omega
  have hdiv2 : (2 * n + 1) / 2 = n := by omega
  rw [hdiv1, hdiv2]
  have hsum : ∑ x ∈ Finset.Ico 2 (2 * n), (if r = x then (3 : ℤ) else 0) =
      if 2 ≤ r ∧ r < 2 * n then 3 else 0 := by
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Ico]
  rw [hsum]
  split_ifs <;> omega

end OMA.A329512Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329512.main := by
  intro n hn
  ext r
  rw [sub_mul, one_mul, map_sub]
  rw [OMA.A329512Proof.coeff_numerator_two_mul n r hn]
  cases r with
  | zero =>
    simp only [OMA.S_oeis_a329512.growth, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul,
      sub_zero, ↓reduceIte]
    rw [OMA.A329512Proof.sphere_eq n 0 hn]
    simp
  | succ r =>
    simp only [OMA.S_oeis_a329512.growth, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
    rw [OMA.A329512Proof.sphere_eq n (r + 1) hn, OMA.A329512Proof.sphere_eq n r hn]
    have h15 : 1 ≤ 5 * n := by omega
    by_cases h0 : r = 0
    · subst h0; simp
    · by_cases h1 : r + 1 < 2 * n
      · by_cases hr1 : r = 1
        · subst hr1
          simp [h1]
        · simp only [show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega, h1,
            h0, hr1, show r < 2 * n by omega, ↓reduceIte]
          push_cast; omega
      · by_cases h2 : r + 1 = 2 * n
        · by_cases hr1 : r = 1
          · have hn1 : n = 1 := by omega
            subst hr1 hn1; simp
          · simp only [h2, h0, hr1, show r < 2 * n by omega,
              show 2 * n ≠ 0 by omega, show 2 * n ≠ 1 by omega, lt_irrefl, ↓reduceIte]
            push_cast [h15]; omega
        · by_cases h3 : r + 1 = 2 * n + 1
          · have hr2n : r = 2 * n := by omega
            simp only [hr2n, show 2 * n + 1 ≠ 0 by omega, show 2 * n + 1 ≠ 1 by omega,
              show ¬ 2 * n + 1 < 2 * n by omega, show 2 * n + 1 ≠ 2 * n by omega,
              show 2 * n ≠ 0 by omega, show 2 * n ≠ 1 by omega, lt_irrefl, ↓reduceIte]
            push_cast [h15]; omega
          · simp only [show r + 1 ≠ 0 by omega, show r + 1 ≠ 1 by omega, h1, h2, h3,
              show r ≠ 0 by omega, show r ≠ 1 by omega, show ¬ r < 2 * n by omega,
              show r ≠ 2 * n by omega, ↓reduceIte]
            omega
