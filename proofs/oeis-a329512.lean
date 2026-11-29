import OMAStatements.S_oeis_a329512

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_a329512_proof

open OMA.S_oeis_a329512

private def hexA (r : ℕ) : ℤ := ((r + 1) / 2 : ℕ)
private def hexB (r : ℕ) : ℤ := (r / 2 : ℕ)

private def inHex (r : ℕ) (p : Point) : Prop :=
  -hexA r ≤ p.1 ∧ p.1 ≤ hexB r ∧
  -hexA r ≤ p.2 ∧ p.2 ≤ hexB r ∧
  -hexA r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ hexB r

private lemma reached_iff_inHex (r : ℕ) (p : Point) :
    reached r p = true ↔ inHex r p := by
  induction r generalizing p with
  | zero =>
    simp [reached, inHex, hexA, hexB]
    constructor
    · rintro ⟨rfl, rfl⟩; omega
    · intro h; ext <;> omega
  | succ r ih =>
    simp only [reached]
    by_cases hr : r % 2 = 0
    · simp only [hr, ↓reduceIte, Bool.or_eq_true, ih]
      have ha : hexA (r + 1) = hexA r + 1 := by simp [hexA]; omega
      have hb : hexB (r + 1) = hexB r := by simp [hexB]; omega
      have hab : hexA r = hexB r := by simp [hexA, hexB]; omega
      constructor
      · rintro ((h | h) | h) <;>
        · simp only [inHex] at h ⊢
          omega
      · intro h
        simp only [inHex] at h ⊢
        by_cases hx : p.1 = -hexA (r + 1)
        · left; right; omega
        · by_cases hy : p.2 = -hexA (r + 1)
          · right; omega
          · by_cases hxy : p.1 + p.2 = -hexA (r + 1)
            · left; right; omega
            · left; left; omega
    · simp only [hr, ↓reduceIte, Bool.or_eq_true, ih]
      have ha : hexA (r + 1) = hexA r := by simp [hexA]; omega
      have hb : hexB (r + 1) = hexB r + 1 := by simp [hexB]; omega
      have hab : hexA r = hexB r + 1 := by simp [hexA, hexB]; omega
      have hb0 : 0 ≤ hexB r := by simp [hexB]; omega
      constructor
      · rintro ((h | h) | h) <;>
        · simp only [inHex] at h ⊢
          omega
      · intro h
        simp only [inHex] at h ⊢
        by_cases hx : p.1 = hexB (r + 1)
        · left; right; omega
        · by_cases hy : p.2 = hexB (r + 1)
          · right; omega
          · by_cases hxy : p.1 + p.2 = hexB (r + 1)
            · left; right; omega
            · left; left; omega

private lemma mem_endpoints_iff (r : ℕ) (p : Point) :
    p ∈ endpoints r ↔ inHex r p := by
  simp only [endpoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    reached_iff_inHex]
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · simp only [inHex, hexA, hexB] at h; omega
    · simp only [inHex, hexA, hexB] at h; omega

private lemma ball_subset_ball_of_le_two (u v r : ℕ) (hr : 2 ≤ r) :
    ball u v (r - 2) ⊆ ball u v r := by
  classical
  simp only [ball]
  apply Finset.image_subset_image
  intro p hp
  rw [mem_endpoints_iff] at hp ⊢
  simp only [inHex, hexA, hexB] at hp ⊢
  omega

private lemma sphere_eq_sub (u v r : ℕ) (hr : 2 ≤ r) :
    sphere u v r = (ball u v r).card - (ball u v (r - 2)).card := by
  classical
  have hlt : ¬ r < 2 := by omega
  simp only [sphere, hlt, ↓reduceIte]
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (ball_subset_ball_of_le_two u v r hr)]

private lemma sum_range_add_mul_two (a c : ℕ) :
    2 * ∑ j ∈ Finset.range a, (c + j) = a * (2 * c + a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases a with
    | zero => simp
    | succ a =>
      have : 2 * c + (a + 1) - 1 = 2 * c + a := by omega
      have : 2 * c + (a + 1 + 1) - 1 = 2 * c + a + 1 := by omega
      nlinarith

private lemma sum_range_sub_mul_two (b c : ℕ) (hbc : b ≤ c) :
    2 * ∑ j ∈ Finset.range (b + 1), (c - j) = (b + 1) * (2 * c - b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have h1 : b + 1 ≤ c := hbc
    have h2 : b ≤ 2 * c := by omega
    have h3 : b + 1 ≤ 2 * c := by omega
    zify [h1, h2, h3]
    ring

private lemma card_endpoints (r : ℕ) :
    (endpoints r).card =
      if r % 2 = 0 then 3 * (r / 2) ^ 2 + 3 * (r / 2) + 1
      else 3 * (r / 2 + 1) ^ 2 := by
  set a : ℕ := (r + 1) / 2
  set b : ℕ := r / 2
  have heq : endpoints r =
      (Finset.Icc (-(a : ℤ)) (b : ℤ)).biUnion fun x =>
        (Finset.Icc (max (-(a : ℤ)) (-(a : ℤ) - x)) (min (b : ℤ) ((b : ℤ) - x))).image
          (fun y => (x, y)) := by
    ext ⟨x, y⟩
    simp only [mem_endpoints_iff, inHex, hexA, hexB, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨x, ⟨by omega, by omega⟩, y, ⟨by omega, by omega⟩, rfl, rfl⟩
    · rintro ⟨x', hx', y', hy', rfl, rfl⟩
      omega
  rw [heq, Finset.card_biUnion]
  · have hinner : ∀ x ∈ Finset.Icc (-(a : ℤ)) (b : ℤ),
        ((Finset.Icc (max (-(a : ℤ)) (-(a : ℤ) - x)) (min (b : ℤ) ((b : ℤ) - x))).image
          (fun y => (x, y))).card =
        (min (b : ℤ) ((b : ℤ) - x) + 1 - max (-(a : ℤ)) (-(a : ℤ) - x)).toNat := by
      intro x _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      simp [Int.card_Icc]
    rw [Finset.sum_congr rfl hinner]
    have hsplit : Finset.Icc (-(a : ℤ)) (b : ℤ) =
        Finset.Ico (-(a : ℤ)) 0 ∪ Finset.Icc 0 (b : ℤ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico (-(a : ℤ)) 0) (Finset.Icc 0 (b : ℤ)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsum1 : ∑ x ∈ Finset.Ico (-(a : ℤ)) 0,
        (min (b : ℤ) ((b : ℤ) - x) + 1 - max (-(a : ℤ)) (-(a : ℤ) - x)).toNat =
        ∑ j ∈ Finset.range a, (b + 1 + j) := by
      refine Finset.sum_bij (fun x _ => (x + a).toNat) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - a, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; omega
        · omega
      · intro x hx; simp only [Finset.mem_Ico] at hx; omega
    have hsum2 : ∑ x ∈ Finset.Icc 0 (b : ℤ),
        (min (b : ℤ) ((b : ℤ) - x) + 1 - max (-(a : ℤ)) (-(a : ℤ) - x)).toNat =
        ∑ j ∈ Finset.range (b + 1), (a + b + 1 - j) := by
      refine Finset.sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Icc] at hx₁ hx₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ), ?_, ?_⟩
        · simp only [Finset.mem_Icc]; omega
        · omega
      · intro x hx; simp only [Finset.mem_Icc] at hx; omega
    rw [hsum1, hsum2]
    have h1 := sum_range_add_mul_two a (b + 1)
    have h2 := sum_range_sub_mul_two b (a + b + 1) (by omega)
    split_ifs with hpar
    · have hab : a = b := by omega
      rw [hab] at h1 h2 ⊢
      have hmul : 2 * (∑ j ∈ Finset.range b, (b + 1 + j) +
          ∑ j ∈ Finset.range (b + 1), (b + b + 1 - j)) =
          2 * (3 * b ^ 2 + 3 * b + 1) := by
        rw [mul_add, h1, h2]
        have : 2 * (b + 1) + b - 1 = 3 * b + 1 := by omega
        have : 2 * (b + b + 1) - b = 3 * b + 2 := by omega
        nlinarith
      omega
    · have hab : a = b + 1 := by omega
      rw [hab] at h1 h2 ⊢
      have hmul : 2 * (∑ j ∈ Finset.range (b + 1), (b + 1 + j) +
          ∑ j ∈ Finset.range (b + 1), (b + 1 + b + 1 - j)) =
          2 * (3 * (b + 1) ^ 2) := by
        rw [mul_add, h1, h2]
        have : 2 * (b + 1) + (b + 1) - 1 = 3 * b + 2 := by omega
        have : 2 * (b + 1 + b + 1) - b = 3 * b + 4 := by omega
        nlinarith
      omega
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨y₁, _, rfl⟩
    rcases hp2 with ⟨y₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private lemma card_ball_lt (n r : ℕ) (hr : r < 2 * n) :
    (ball n n r).card = (endpoints r).card := by
  classical
  simp only [ball]
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  simp only [Finset.mem_coe, mem_endpoints_iff] at hp hq
  have hrel : (orbit n n).r p q := Quotient.exact heq
  rcases hrel with ⟨k, h1, h2⟩
  have hsum : p.1 + p.2 = q.1 + q.2 + 2 * k * (n : ℤ) := by linarith
  have hbound1 : -hexA r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ hexB r := ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hbound2 : -hexA r ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ hexB r := ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
  have hrab : hexA r + hexB r = (r : ℤ) := by simp [hexA, hexB]; omega
  have hkn : -(r : ℤ) ≤ 2 * k * (n : ℤ) ∧ 2 * k * (n : ℤ) ≤ (r : ℤ) := by
    constructor <;> linarith
  have hk0 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : k ≤ -1 := by omega
      have : 2 * k * (n : ℤ) ≤ -2 * (n : ℤ) := by nlinarith
      omega
    · have : 1 ≤ k := by omega
      have : 2 * (n : ℤ) ≤ 2 * k * (n : ℤ) := by nlinarith
      omega
  subst hk0
  ext <;> simp [h1, h2]

private lemma orbit_iff_mod_sub (n : ℕ) (p q : Point) :
    (orbit n n).r p q ↔ p.1 % (n : ℤ) = q.1 % (n : ℤ) ∧ p.1 - p.2 = q.1 - q.2 := by
  constructor
  · rintro ⟨k, h1, h2⟩
    refine ⟨?_, by linarith⟩
    rw [h1, Int.add_mul_emod_self_right]
  · rintro ⟨hmod, hdiff⟩
    have hdvd : (n : ℤ) ∣ (p.1 - q.1) := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, by linarith, by linarith⟩

private lemma card_ball_eq_card_image (n r : ℕ) :
    (ball n n r).card =
      ((endpoints r).image (fun p => (p.1 % (n : ℤ), p.1 - p.2))).card := by
  classical
  let f : Quotient (orbit n n) → ℤ × ℤ :=
    Quotient.lift (fun p => (p.1 % (n : ℤ), p.1 - p.2)) (by
      intro p q h
      have ⟨h1, h2⟩ := (orbit_iff_mod_sub n p q).mp h
      exact Prod.ext h1 h2)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun p q h => ?_) hxy
    apply Quotient.sound
    change (orbit n n).r p q
    rw [orbit_iff_mod_sub n]
    exact Prod.mk.inj h
  have himg : ((endpoints r).image (fun p => (p.1 % (n : ℤ), p.1 - p.2))) =
      (ball n n r).image f := by
    simp [ball, Finset.image_image, f]
  rw [himg, Finset.card_image_of_injective _ hf_inj]

private def sliceL (r : ℕ) (d : ℤ) : ℤ :=
  max (-hexA r) (max (d - hexA r) ((d - hexA r + 1) / 2))

private def sliceU (r : ℕ) (d : ℤ) : ℤ :=
  min (hexB r) (min (d + hexB r) ((d + hexB r) / 2))

private lemma inHex_sub_iff (r : ℕ) (x d : ℤ) :
    inHex r (x, x - d) ↔ sliceL r d ≤ x ∧ x ≤ sliceU r d := by
  simp only [inHex, sliceL, sliceU, max_le_iff, le_min_iff]
  omega

private lemma card_image_emod_Icc_ge (L U : ℤ) (n : ℕ) (hn : 0 < n)
    (hlen : (n : ℤ) ≤ U - L + 1) :
    ((Finset.Icc L U).image (fun x => x % (n : ℤ))).card = n := by
  have heq : (Finset.Icc L U).image (fun x => x % (n : ℤ)) = Finset.Ico 0 (n : ℤ) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x (by omega)⟩
    · rintro ⟨hy0, hyn⟩
      refine ⟨L + (y - L) % (n : ℤ), ⟨?_, ?_⟩, ?_⟩
      · have := Int.emod_nonneg (y - L) (by omega : (n : ℤ) ≠ 0)
        omega
      · have := Int.emod_lt_of_pos (y - L) (by omega : (0 : ℤ) < n)
        omega
      · have h1 : (L + (y - L) % (n : ℤ)) % (n : ℤ) = (L + (y - L)) % (n : ℤ) := by
          rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        rw [h1]
        have : L + (y - L) = y := by ring
        rw [this, Int.emod_eq_of_lt hy0 hyn]
  rw [heq]
  simp [Int.card_Ico]

private lemma card_image_emod_Icc_le (L U : ℤ) (n : ℕ) (_hn : 0 < n)
    (hlen : U - L + 1 ≤ (n : ℤ)) :
    ((Finset.Icc L U).image (fun x => x % (n : ℤ))).card = (U + 1 - L).toNat := by
  rw [Finset.card_image_of_injOn]
  · simp [Int.card_Icc]
  · intro x₁ hx₁ x₂ hx₂ hmod
    simp only [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂
    dsimp only at hmod
    have hdvd : (n : ℤ) ∣ (x₁ - x₂) := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    subst hk0
    omega

private lemma card_ball_ge (n r : ℕ) (hn : 0 < n) (hr : 2 * n ≤ r) :
    (ball n n r).card = 2 * n * r + 2 * n - n ^ 2 := by
  rw [card_ball_eq_card_image n r]
  have hbi : (endpoints r).image (fun p => (p.1 % (n : ℤ), p.1 - p.2)) =
      (Finset.Icc (-(r : ℤ)) (r : ℤ)).biUnion fun d =>
        ((Finset.Icc (sliceL r d) (sliceU r d)).image (fun x => x % (n : ℤ))).image
          (fun x₀ => (x₀, d)) := by
    ext ⟨x₀, d⟩
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc, Prod.mk.injEq,
      mem_endpoints_iff]
    constructor
    · rintro ⟨⟨x, y⟩, hhex, rfl, rfl⟩
      refine ⟨x - y, ?_, x % (n : ℤ), ⟨x, ?_, rfl⟩, rfl, rfl⟩
      · simp only [inHex, hexA, hexB] at hhex; omega
      · have hxy : (x, x - (x - y)) = (x, y) := by ext <;> omega
        rw [← inHex_sub_iff, hxy]
        exact hhex
    · rintro ⟨d', _, x₀', ⟨x, hx, rfl⟩, rfl, rfl⟩
      refine ⟨(x, x - d'), ?_, rfl, by omega⟩
      exact (inHex_sub_iff r x d').mpr hx
  rw [hbi, Finset.card_biUnion]
  · have hinner : ∀ d ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (((Finset.Icc (sliceL r d) (sliceU r d)).image (fun x => x % (n : ℤ))).image
          (fun x₀ => (x₀, d))).card =
        ((Finset.Icc (sliceL r d) (sliceU r d)).image (fun x => x % (n : ℤ))).card := by
      intro d _
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    rw [Finset.sum_congr rfl hinner]
    set m : ℤ := (r : ℤ) - (n : ℤ)
    have hsplit1 : Finset.Icc (-(r : ℤ)) (r : ℤ) =
        Finset.Ico (-(r : ℤ)) (-m) ∪ Finset.Icc (-m) (r : ℤ) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.Ico (-(r : ℤ)) (-m)) (Finset.Icc (-m) (r : ℤ)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
    have hsplit2 : Finset.Icc (-m) (r : ℤ) =
        Finset.Icc (-m) m ∪ Finset.Ioc m (r : ℤ) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj2 : Disjoint (Finset.Icc (-m) m) (Finset.Ioc m (r : ℤ)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
    have hleft : ∑ d ∈ Finset.Ico (-(r : ℤ)) (-m),
        ((Finset.Icc (sliceL r d) (sliceU r d)).image (fun x => x % (n : ℤ))).card =
        ∑ j ∈ Finset.range n, (1 + j) := by
      refine Finset.sum_bij (fun d _ => (d + r).toNat) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Ico, Finset.mem_range] at hd ⊢; omega
      · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_Ico] at hd₁ hd₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨(j : ℤ) - r, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro d hd
        simp only [Finset.mem_Ico] at hd
        have hL : sliceL r d = -hexA r := by simp only [sliceL, hexA]; omega
        have hU : sliceU r d = d + hexB r := by simp only [sliceU, hexB]; omega
        rw [card_image_emod_Icc_le _ _ n hn (by rw [hL, hU]; simp [hexA, hexB]; omega)]
        rw [hL, hU]; simp only [hexA, hexB]; omega
    have hmid : ∑ d ∈ Finset.Icc (-m) m,
        ((Finset.Icc (sliceL r d) (sliceU r d)).image (fun x => x % (n : ℤ))).card =
        (2 * (r - n) + 1) * n := by
      have hconst : ∀ d ∈ Finset.Icc (-m) m,
          ((Finset.Icc (sliceL r d) (sliceU r d)).image (fun x => x % (n : ℤ))).card = n := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        apply card_image_emod_Icc_ge _ _ n hn
        simp only [sliceL, sliceU, hexA, hexB]
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      congr 1
      simp only [Int.card_Icc, m]
      omega
    have hright : ∑ d ∈ Finset.Ioc m (r : ℤ),
        ((Finset.Icc (sliceL r d) (sliceU r d)).image (fun x => x % (n : ℤ))).card =
        ∑ j ∈ Finset.range n, (1 + j) := by
      refine Finset.sum_bij (fun d _ => (r - d).toNat) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_Ioc, Finset.mem_range] at hd ⊢; omega
      · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_Ioc] at hd₁ hd₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨(r : ℤ) - j, by simp only [Finset.mem_Ioc]; omega, by omega⟩
      · intro d hd
        simp only [Finset.mem_Ioc] at hd
        have hL : sliceL r d = d - hexA r := by simp only [sliceL, hexA]; omega
        have hU : sliceU r d = hexB r := by simp only [sliceU, hexB]; omega
        rw [card_image_emod_Icc_le _ _ n hn (by rw [hL, hU]; simp [hexA, hexB]; omega)]
        rw [hL, hU]; simp only [hexA, hexB]; omega
    rw [hleft, hmid, hright]
    have htri := sum_range_add_mul_two n 1
    have htri' : 2 * ∑ j ∈ Finset.range n, (1 + j) = n * (n + 1) := by
      rw [htri]; congr 1; omega
    have hle1 : n ^ 2 ≤ 2 * n * r + 2 * n := by nlinarith
    have hle2 : n ≤ r := by omega
    zify [hle1, hle2] at htri' ⊢
    nlinarith
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨x₁, _, rfl⟩
    rcases hp2 with ⟨x₂, _, h⟩
    exact hne (Prod.mk.inj h).2.symm

private lemma sphere_formula (n r : ℕ) (hn : 0 < n) :
    sphere n n r =
      if r = 0 then 1
      else if r = 1 then 3
      else if r < 2 * n then 3 * r
      else if r = 2 * n then 5 * n - 1
      else 4 * n := by
  by_cases h0 : r = 0
  · subst h0
    simp only [sphere, Nat.ofNat_pos, ↓reduceIte]
    rw [card_ball_lt n 0 (by omega), card_endpoints]
    simp
  · by_cases h1 : r = 1
    · subst h1
      simp only [sphere, Nat.one_lt_ofNat, ↓reduceIte, Nat.one_ne_zero]
      rw [card_ball_lt n 1 (by omega), card_endpoints]
      simp
    · have hr2 : 2 ≤ r := by omega
      rw [sphere_eq_sub n n r hr2]
      by_cases hlt : r < 2 * n
      · simp only [h0, h1, hlt, ↓reduceIte]
        rw [card_ball_lt n r hlt, card_ball_lt n (r - 2) (by omega),
          card_endpoints r, card_endpoints (r - 2)]
        have hpar : (r - 2) % 2 = r % 2 := by omega
        have hdiv : (r - 2) / 2 + 1 = r / 2 := by omega
        rw [hpar]
        split_ifs with hp
        · have hk : r = 2 * (r / 2) := by omega
          zify [show 3 * ((r - 2) / 2) ^ 2 + 3 * ((r - 2) / 2) + 1 ≤
            3 * (r / 2) ^ 2 + 3 * (r / 2) + 1 by nlinarith]
          zify at hdiv hk
          nlinarith
        · have hk : r = 2 * (r / 2) + 1 := by omega
          zify [show 3 * ((r - 2) / 2 + 1) ^ 2 ≤ 3 * (r / 2 + 1) ^ 2 by nlinarith]
          zify at hdiv hk
          nlinarith
      · by_cases heq : r = 2 * n
        · subst heq
          simp only [h0, h1, hlt, ↓reduceIte]
          rw [card_ball_ge n (2 * n) hn (le_refl _),
            card_ball_lt n (2 * n - 2) (by omega), card_endpoints (2 * n - 2)]
          have hpar : (2 * n - 2) % 2 = 0 := by omega
          have hdiv : (2 * n - 2) / 2 = n - 1 := by omega
          rw [hpar, if_pos rfl, hdiv]
          have hle1 : n ^ 2 ≤ 2 * n * (2 * n) + 2 * n := by nlinarith
          have hle2 : 3 * (n - 1) ^ 2 + 3 * (n - 1) + 1 ≤
              2 * n * (2 * n) + 2 * n - n ^ 2 := by
            have : 1 ≤ n := hn
            zify [hle1, this]
            nlinarith
          have hn1 : 1 ≤ n := hn
          have hn5 : 1 ≤ 5 * n := by omega
          zify [hle2, hle1, hn1, hn5]
          nlinarith
        · by_cases heq1 : r = 2 * n + 1
          · subst heq1
            simp only [h0, h1, hlt, heq, ↓reduceIte]
            rw [card_ball_ge n (2 * n + 1) hn (by omega),
              card_ball_lt n (2 * n + 1 - 2) (by omega), card_endpoints (2 * n + 1 - 2)]
            have hpar : (2 * n + 1 - 2) % 2 ≠ 0 := by omega
            have hdiv : (2 * n + 1 - 2) / 2 + 1 = n := by omega
            rw [if_neg hpar, hdiv]
            have hle1 : n ^ 2 ≤ 2 * n * (2 * n + 1) + 2 * n := by nlinarith
            have hle2 : 3 * n ^ 2 ≤ 2 * n * (2 * n + 1) + 2 * n - n ^ 2 := by
              zify [hle1]; nlinarith
            zify [hle2, hle1]
            nlinarith
          · simp only [h0, h1, hlt, heq, ↓reduceIte]
            have hr2' : 2 * n ≤ r - 2 := by omega
            rw [card_ball_ge n r hn (by omega), card_ball_ge n (r - 2) hn hr2']
            have hle1 : n ^ 2 ≤ 2 * n * r + 2 * n := by nlinarith
            have hle2 : n ^ 2 ≤ 2 * n * (r - 2) + 2 * n := by nlinarith
            have hle3 : 2 * n * (r - 2) + 2 * n - n ^ 2 ≤ 2 * n * r + 2 * n - n ^ 2 := by
              zify [hle1, hle2, hr2]; nlinarith
            zify [hle3, hle1, hle2, hr2]
            nlinarith

private lemma coeff_numerator (w r : ℕ) (hw : 2 ≤ w) :
    PowerSeries.coeff r (numerator w) =
      if r = 0 then 1
      else if r = 1 then 2
      else if r < w then 3
      else if r = w then 2 - ((w / 2 : ℕ) : ℤ)
      else if r = w + 1 then 1 - (((w + 1) / 2 : ℕ) : ℤ)
      else 0 := by
  simp only [numerator, map_add, PowerSeries.coeff_one, PowerSeries.coeff_monomial, map_sum,
    Finset.sum_ite_eq, Finset.mem_Ico]
  split_ifs <;> omega

private lemma coeff_X_mul_zero (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_X]

private lemma coeff_X_mul_succ (r : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff (r + 1) (PowerSeries.X * f) = PowerSeries.coeff r f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, r)]
  · simp [PowerSeries.coeff_X]
  · intro b hb hne
    simp at hb
    rw [PowerSeries.coeff_X]
    have h1 : b.1 ≠ 1 := by
      intro h
      apply hne
      ext
      · exact h
      · omega
    simp [h1]
  · intro h
    exfalso
    apply h
    simp
    omega

end OMA_a329512_proof

open OMA.S_oeis_a329512 OMA_a329512_proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a329512.main := by
  intro n hn
  ext r
  rw [sub_mul, one_mul, map_sub]
  rw [coeff_numerator (2 * n) r (by omega)]
  cases r with
  | zero =>
    rw [coeff_X_mul_zero]
    simp [growth, sphere_formula n 0 hn]
  | succ r =>
    rw [coeff_X_mul_succ]
    simp only [growth, PowerSeries.coeff_mk]
    rw [sphere_formula n (r + 1) hn, sphere_formula n r hn]
    have hdiv1 : (2 * n) / 2 = n := by omega
    have hdiv2 : (2 * n + 1) / 2 = n := by omega
    rw [hdiv1, hdiv2]
    split_ifs <;> first | contradiction | omega
