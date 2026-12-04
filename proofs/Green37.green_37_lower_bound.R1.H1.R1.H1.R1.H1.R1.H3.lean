import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Basic

-- Step H3 of reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1
-- Credit: @estebanlearns
-- Proves Lemma A.2 & Corollary A.3 of Green & Ruzsa, arXiv:1712.02108, in dimension n = 1:
-- Greedy translate covering D + T = ZMod q and K-term AP amplification.

/-!
# Step H3 of Reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1
-/

lemma q1 {a b : ℕ} (hab : a ≤ b) : ∀ m : ℕ, a ^ m ≤ b ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul ih hab

lemma q2 {a : ℕ} (ha : 0 < a) : ∀ m : ℕ, 0 < a ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact Nat.mul_pos ih ha

lemma q3 (B : ℕ) (hB : 1 ≤ B) :
    ∀ r : ℕ, (B - 1) ^ (r + 1) + (r + 1) * (B - 1) ^ r ≤ B ^ (r + 1) := by
  intro r
  induction r with
  | zero =>
    simp
    omega
  | succ r ih =>
    have z10 : ((B - 1) ^ (r + 1) + (r + 1) * (B - 1) ^ r) * B ≤ B ^ (r + 1) * B :=
      Nat.mul_le_mul_right B ih
    rw [← pow_succ B (r + 1)] at z10
    rw [add_mul] at z10
    have h1 : (B - 1) ^ (r + 2) + (B - 1) ^ (r + 1) = (B - 1) ^ (r + 1) * B := by
      have z22 : (B - 1) + 1 = B := by omega
      calc
        (B - 1) ^ (r + 2) + (B - 1) ^ (r + 1)
            = (B - 1) ^ (r + 1) * (B - 1) + (B - 1) ^ (r + 1) * 1 := by
              rw [pow_succ (B - 1) (r + 1), mul_one]
        _ = (B - 1) ^ (r + 1) * ((B - 1) + 1) := by rw [← mul_add]
        _ = (B - 1) ^ (r + 1) * B := by rw [z22]
    have h2 : (r + 1) * (B - 1) ^ (r + 1) ≤ ((r + 1) * (B - 1) ^ r) * B := by
      have z20 : ((r + 1) * (B - 1) ^ r) * (B - 1) ≤ ((r + 1) * (B - 1) ^ r) * B :=
        Nat.mul_le_mul_left _ (by omega)
      have z35 : ((r + 1) * (B - 1) ^ r) * (B - 1) = (r + 1) * (B - 1) ^ (r + 1) := by
        rw [mul_assoc, ← pow_succ (B - 1) r]
      rwa [z35] at z20
    have z27 :
        (B - 1) ^ (r + 2) + (r + 2) * (B - 1) ^ (r + 1) =
          ((B - 1) ^ (r + 2) + (B - 1) ^ (r + 1)) + (r + 1) * (B - 1) ^ (r + 1) := by
      ring
    rw [z27, h1]
    exact le_trans (Nat.add_le_add_left h2 _) z10

lemma q4 (B : ℕ) (hB : 1 ≤ B) : 2 * (B - 1) ^ B ≤ B ^ B := by
  by_cases h1 : B = 1
  · subst h1
    simp
  · set r : ℕ := B - 1
    have hr : r + 1 = B := by omega
    have z12 := q3 B hB r
    rw [hr] at z12
    have z20 : (B - 1) ^ B ≤ B * (B - 1) ^ r := by
      have z29 : (B - 1) ^ B = (B - 1) ^ r * (B - 1) := by
        calc
          (B - 1) ^ B = (B - 1) ^ (r + 1) := by rw [hr]
          _ = (B - 1) ^ r * (B - 1) := pow_succ (B - 1) r
      have hm : (B - 1) ^ r * (B - 1) ≤ (B - 1) ^ r * B :=
        Nat.mul_le_mul_left _ (by omega)
      have hc : (B - 1) ^ r * B = B * (B - 1) ^ r := by ring
      rw [z29]
      exact le_trans hm (le_of_eq hc)
    have z30 : 2 * (B - 1) ^ B = (B - 1) ^ B + (B - 1) ^ B := by ring
    rw [z30]
    exact le_trans (Nat.add_le_add_left z20 _) z12

lemma q5 {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) (M : ℕ) (hsum : ∑ x ∈ s, f x ≤ M) :
    ∃ x ∈ s, s.card * f x ≤ M := by
  by_contra hno
  have z25 : ∀ x ∈ s, M + 1 ≤ s.card * f x := by
    intro x hx
    by_contra hlt
    exact hno ⟨x, hx, by omega⟩
  have h1 : ∑ _x ∈ s, (M + 1) ≤ ∑ x ∈ s, s.card * f x := Finset.sum_le_sum z25
  simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h1
  have z28 : 0 < s.card := Finset.card_pos.mpr hs
  have h2 : s.card * ∑ x ∈ s, f x ≤ s.card * M := Nat.mul_le_mul_left _ hsum
  have h3 : M + 1 ≤ M := Nat.le_of_mul_le_mul_left (le_trans h1 h2) z28
  omega

lemma q6 (q : ℕ) [NeZero q] (D U : Finset (ZMod q)) :
    ∃ t : ZMod q,
      Fintype.card (ZMod q) *
        (U.filter (fun u => ∀ d ∈ D, d + t ≠ u)).card ≤
          U.card * (Fintype.card (ZMod q) - D.card) := by
  classical
  let G := ZMod q
  have z5 : ∀ u : G,
      ((Finset.univ : Finset G).filter (fun t => ∀ d ∈ D, d + t ≠ u)).card =
        Fintype.card G - D.card := by
    intro u
    let z1 : Finset G := (Finset.univ : Finset G).filter (fun t => ∃ d ∈ D, d + t = u)
    let z0 : Finset G := (Finset.univ : Finset G).filter (fun t => ∀ d ∈ D, d + t ≠ u)
    have z16 : z1 = D.image (fun d => u - d) := by
      ext t
      simp only [z1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨d, hd, hdt⟩
        refine ⟨d, hd, ?_⟩
        rw [← hdt]
        abel
      · rintro ⟨d, hd, rfl⟩
        refine ⟨d, hd, ?_⟩
        abel
    have z26 : Function.Injective (fun d : G => u - d) := by
      intro d₁ d₂ h
      have h' := congr_arg (fun z => u - z) h
      simpa [sub_sub_cancel] using h'
    have z6 : z1.card = D.card := by
      rw [z16, Finset.card_image_of_injective D z26]
    have z23 : Disjoint z1 z0 := by
      rw [Finset.disjoint_left]
      intro t z7 z3
      simp only [z1, z0, Finset.mem_filter, Finset.mem_univ, true_and] at z7 z3
      obtain ⟨d, hd, hdt⟩ := z7
      exact z3 d hd hdt
    have z21 : z1 ∪ z0 = (Finset.univ : Finset G) := by
      ext t
      simp only [z1, z0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases hex : ∃ d ∈ D, d + t = u
      · exact Or.inl hex
      · right
        intro d hd z34
        exact hex ⟨d, hd, z34⟩
    have z2 : z1.card + z0.card = Fintype.card G := by
      rw [← Finset.card_union_of_disjoint z23, z21, Finset.card_univ]
    rw [z6] at z2
    change z0.card = Fintype.card G - D.card
    rw [← z2, Nat.add_sub_cancel_left]
  have z15 :
      ∑ t ∈ (Finset.univ : Finset G), (U.filter (fun u => ∀ d ∈ D, d + t ≠ u)).card =
        U.card * (Fintype.card G - D.card) := by
    calc
      ∑ t ∈ (Finset.univ : Finset G), (U.filter (fun u => ∀ d ∈ D, d + t ≠ u)).card
          = ∑ u ∈ U, ((Finset.univ : Finset G).filter (fun t => ∀ d ∈ D, d + t ≠ u)).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
      _ = ∑ _u ∈ U, (Fintype.card G - D.card) := by
            refine Finset.sum_congr rfl (fun u _ => z5 u)
      _ = U.card * (Fintype.card G - D.card) := by
            simp only [Finset.sum_const, smul_eq_mul]
  have z11 : (Finset.univ : Finset G).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨t, _, ht_le⟩ :=
    q5 (Finset.univ : Finset G) z11
      (fun t => (U.filter (fun u => ∀ d ∈ D, d + t ≠ u)).card)
      (U.card * (Fintype.card G - D.card))
      (le_of_eq z15)
  rw [Finset.card_univ] at ht_le
  exact ⟨t, ht_le⟩

lemma q7 (q B : ℕ) [NeZero q] (hq : Nat.Prime q) (_hB : 1 ≤ B)
    (D : Finset (ZMod q))
    (hD : q ≤ B * D.card) :
    ∀ n : ℕ, ∃ T : Finset (ZMod q),
      T.card ≤ n ∧
      B ^ n *
        ((Finset.univ : Finset (ZMod q)).filter
          (fun u => ∀ d ∈ D, ∀ t ∈ T, d + t ≠ u)).card ≤
        (B - 1) ^ n * q := by
  classical
  let G := ZMod q
  have z4 : Fintype.card G = q := ZMod.card q
  have z19 : 0 < Fintype.card G := by
    rw [z4]
    exact hq.pos
  have z13 : D.card ≤ Fintype.card G := Finset.card_le_univ D
  have z18 : B * (Fintype.card G - D.card) ≤ (B - 1) * Fintype.card G := by
    rw [Nat.mul_sub_left_distrib, Nat.sub_mul, one_mul]
    have z31 : B * D.card ≤ B * Fintype.card G := Nat.mul_le_mul_left B z13
    have z24 : Fintype.card G ≤ B * D.card := by rwa [z4]
    omega
  intro n
  induction n with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    simp only [pow_zero, one_mul]
    exact le_trans (Finset.card_le_univ _) (le_of_eq z4)
  | succ n ih =>
    obtain ⟨T, hT_card, hT_bound⟩ := ih
    let U : Finset G :=
      (Finset.univ : Finset G).filter (fun u => ∀ d ∈ D, ∀ t ∈ T, d + t ≠ u)
    obtain ⟨t₀, ht₀⟩ := q6 q D U
    let T' : Finset G := insert t₀ T
    let U' : Finset G :=
      (Finset.univ : Finset G).filter (fun u => ∀ d ∈ D, ∀ t ∈ T', d + t ≠ u)
    have z8 : T'.card ≤ n + 1 :=
      le_trans (Finset.card_insert_le t₀ T) (by omega)
    have z14 : U' ⊆ U.filter (fun u => ∀ d ∈ D, d + t₀ ≠ u) := by
      intro u hu
      simp only [U', T', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hu
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun d hd t ht => hu d hd t (Or.inr ht), fun d hd => hu d hd t₀ (Or.inl rfl)⟩
    have z9 : U'.card ≤ (U.filter (fun u => ∀ d ∈ D, d + t₀ ≠ u)).card :=
      Finset.card_le_card z14
    have z17 : B * U'.card ≤ (B - 1) * U.card := by
      have h1 : Fintype.card G * (B * U'.card) ≤ B * (U.card * (Fintype.card G - D.card)) := by
        have z36 : Fintype.card G * U'.card ≤ U.card * (Fintype.card G - D.card) :=
          le_trans (Nat.mul_le_mul_left _ z9) ht₀
        have z37 := Nat.mul_le_mul_left B z36
        have hc : B * (Fintype.card G * U'.card) = Fintype.card G * (B * U'.card) := by ring
        rwa [hc] at z37
      have h2 : B * (U.card * (Fintype.card G - D.card)) ≤ Fintype.card G * ((B - 1) * U.card) := by
        have z32 : B * (U.card * (Fintype.card G - D.card)) =
            U.card * (B * (Fintype.card G - D.card)) := by ring
        have z38 : U.card * (B * (Fintype.card G - D.card)) ≤
            U.card * ((B - 1) * Fintype.card G) := Nat.mul_le_mul_left U.card z18
        have z33 : U.card * ((B - 1) * Fintype.card G) =
            Fintype.card G * ((B - 1) * U.card) := by ring
        rw [z32]
        exact le_trans z38 (le_of_eq z33)
      exact Nat.le_of_mul_le_mul_left (le_trans h1 h2) z19
    refine ⟨T', z8, ?_⟩
    change B ^ (n + 1) * U'.card ≤ (B - 1) ^ (n + 1) * q
    have h3 : B ^ (n + 1) * U'.card ≤ (B - 1) * (B ^ n * U.card) := by
      have hm := Nat.mul_le_mul_left (B ^ n) z17
      have hl : B ^ (n + 1) * U'.card = B ^ n * (B * U'.card) := by
        rw [pow_succ B n]
        ring
      have hr : B ^ n * ((B - 1) * U.card) = (B - 1) * (B ^ n * U.card) := by ring
      rw [hl]
      exact le_trans hm (le_of_eq hr)
    have h4 : (B - 1) * (B ^ n * U.card) ≤ (B - 1) ^ (n + 1) * q := by
      have hm := Nat.mul_le_mul_left (B - 1) hT_bound
      have hr : (B - 1) * ((B - 1) ^ n * q) =
          (B - 1) ^ (n + 1) * q := by
        rw [pow_succ (B - 1) n]
        ring
      exact le_trans hm (le_of_eq hr)
    exact le_trans h3 h4

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro q K B L hq hK hB z18 S₀ D z2 z5
  have : NeZero q := ⟨hq.ne_zero⟩
  let G := ZMod q
  obtain ⟨T, hT_card, hT_rem⟩ := q7 q B hq hB D z2 (B * L)
  have z10 :
      ((Finset.univ : Finset G).filter (fun u => ∀ d ∈ D, ∀ t ∈ T, d + t ≠ u)).card = 0 := by
    set z11 := ((Finset.univ : Finset G).filter (fun u => ∀ d ∈ D, ∀ t ∈ T, d + t ≠ u)).card
    by_contra hne
    have z3 : 1 ≤ z11 := by omega
    have z4 : 0 < B ^ (B * L) := q2 (by omega) (B * L)
    have z14 : (B - 1) ^ (B * L) * q < B ^ (B * L) := by
      by_cases hpred0 : (B - 1) ^ (B * L) = 0
      · rw [hpred0, zero_mul]
        exact z4
      · have z1 : 0 < (B - 1) ^ (B * L) := by omega
        have z7 : (B - 1) ^ (B * L) * q < (B - 1) ^ (B * L) * 2 ^ L :=
          Nat.mul_lt_mul_of_pos_left z18 z1
        have z8 : (B - 1) ^ (B * L) * 2 ^ L ≤ B ^ (B * L) := by
          have z12 : (B - 1) ^ (B * L) * 2 ^ L = (2 * (B - 1) ^ B) ^ L := by
            rw [pow_mul (B - 1) B L, ← mul_pow, Nat.mul_comm]
          have z13 : B ^ (B * L) = (B ^ B) ^ L := pow_mul B B L
          rw [z12, z13]
          exact q1 (q4 B hB) L
        exact lt_of_lt_of_le z7 z8
    have z17 : B ^ (B * L) ≤ B ^ (B * L) * z11 := by
      have hm := Nat.mul_le_mul_left (B ^ (B * L)) z3
      simpa using hm
    exact absurd (lt_of_le_of_lt (le_trans z17 hT_rem) z14) (lt_irrefl _)
  have z0 : ∀ v : G, ∃ d ∈ D, ∃ t ∈ T, d + t = v := by
    intro v
    by_contra hmiss
    have z15 :
        v ∈ (Finset.univ : Finset G).filter (fun u => ∀ d ∈ D, ∀ t ∈ T, d + t ≠ u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro d hd t ht z6
      exact hmiss ⟨d, hd, t, ht, z6⟩
    have z19 :
        0 < ((Finset.univ : Finset G).filter (fun u => ∀ d ∈ D, ∀ t ∈ T, d + t ≠ u)).card :=
      Finset.card_pos.mpr ⟨v, z15⟩
    omega
  let S : Finset G :=
    (Finset.range K).biUnion (fun j => T.biUnion (fun t => S₀.image (fun x => x + j • t)))
  refine ⟨S, ?_, ?_⟩
  · have h1 : S.card ≤ ∑ j ∈ Finset.range K, (T.biUnion (fun t => S₀.image (fun x => x + j • t))).card :=
      Finset.card_biUnion_le
    have h2 :
        ∑ j ∈ Finset.range K, (T.biUnion (fun t => S₀.image (fun x => x + j • t))).card ≤
          ∑ _j ∈ Finset.range K, T.card * S₀.card := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have z16 :
          (T.biUnion (fun t => S₀.image (fun x => x + j • t))).card ≤
            ∑ t ∈ T, (S₀.image (fun x => x + j • t)).card :=
        Finset.card_biUnion_le
      have z9 :
          ∑ t ∈ T, (S₀.image (fun x => x + j • t)).card ≤ ∑ _t ∈ T, S₀.card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      simp only [Finset.sum_const, smul_eq_mul] at z9
      exact le_trans z16 z9
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    have h3 : K * (T.card * S₀.card) ≤ K * ((B * L) * S₀.card) :=
      Nat.mul_le_mul_left K (Nat.mul_le_mul_right S₀.card hT_card)
    have h4 : K * ((B * L) * S₀.card) = K * B * L * S₀.card := by ring
    exact le_trans h1 (le_trans h2 (le_trans h3 (le_of_eq h4)))
  · intro v z20
    obtain ⟨d, hd, t, ht, rfl⟩ := z0 v
    obtain ⟨a, ha_cov⟩ := z5 d hd
    refine ⟨a, fun j hj => ?_⟩
    have hx : a + j • d ∈ S₀ := ha_cov j hj
    have z6 : (a + j • d) + j • t = a + j • (d + t) := by
      rw [smul_add, add_assoc]
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr hj,
        Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨a + j • d, hx, z6⟩⟩⟩
