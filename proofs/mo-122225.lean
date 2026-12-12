import OMAStatements.S_mo_122225

namespace OMA.P_mo_122225

open OMA.S_mo_122225

/-! ## Section 1: Basic Commutative Ring & Finite Sum Lemmas -/

section RingLemmas

variable {R : Type} (r : CommRingData R)

private theorem r_add_zero (a : R) : r.add a r.zero = a := by
  rw [r.add_comm, r.zero_add]

private theorem r_add_right_neg (a : R) : r.add a (r.neg a) = r.zero := by
  rw [r.add_comm, r.add_left_neg]

private theorem r_add_left_cancel {a b c : R} (h : r.add a b = r.add a c) : b = c := by
  have h1 : r.add (r.neg a) (r.add a b) = r.add (r.neg a) (r.add a c) := by rw [h]
  rw [← r.add_assoc, ← r.add_assoc, r.add_left_neg, r.zero_add, r.zero_add] at h1
  exact h1

private theorem r_mul_one (a : R) : r.mul a r.one = a := by
  rw [r.mul_comm, r.one_mul]

private theorem r_right_distrib (a b c : R) :
    r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c) := by
  rw [r.mul_comm, r.left_distrib, r.mul_comm c a, r.mul_comm c b]

private theorem r_mul_zero (a : R) : r.mul a r.zero = r.zero := by
  apply r_add_left_cancel r (a := r.mul a r.zero)
  rw [← r.left_distrib, r.zero_add, r_add_zero]

private theorem r_zero_mul (a : R) : r.mul r.zero a = r.zero := by
  rw [r.mul_comm, r_mul_zero]

private theorem r_neg_unique {a b : R} (h : r.add a b = r.zero) : b = r.neg a := by
  apply r_add_left_cancel r (a := a)
  rw [h, r_add_right_neg]

private theorem r_neg_zero : r.neg r.zero = r.zero := by
  symm
  exact r_neg_unique r (r.zero_add r.zero)

private theorem r_neg_neg (a : R) : r.neg (r.neg a) = a := by
  symm
  exact r_neg_unique r (r.add_left_neg a)

private theorem r_mul_neg (a b : R) : r.mul a (r.neg b) = r.neg (r.mul a b) := by
  apply r_neg_unique r
  rw [← r.left_distrib, r_add_right_neg, r_mul_zero]

private theorem r_neg_mul (a b : R) : r.mul (r.neg a) b = r.neg (r.mul a b) := by
  rw [r.mul_comm, r_mul_neg, r.mul_comm]

private theorem r_sub_zero (a : R) : r.sub a r.zero = a := by
  unfold CommRingData.sub
  rw [r_neg_zero, r_add_zero]

private theorem r_add_sub_cancel (a b : R) : r.sub (r.add a b) b = a := by
  unfold CommRingData.sub
  rw [r.add_assoc, r_add_right_neg, r_add_zero]

private theorem r_sub_add_cancel (a b : R) : r.add (r.sub a b) b = a := by
  unfold CommRingData.sub
  rw [r.add_assoc, r.add_left_neg, r_add_zero]

private theorem r_mul_sub (a b c : R) :
    r.mul a (r.sub b c) = r.sub (r.mul a b) (r.mul a c) := by
  unfold CommRingData.sub
  rw [r.left_distrib, r_mul_neg]

private theorem r_sub_mul (a b c : R) :
    r.mul (r.sub a b) c = r.sub (r.mul a c) (r.mul b c) := by
  unfold CommRingData.sub
  rw [r_right_distrib, r_neg_mul]

private theorem r_pow_one (a : R) : r.pow a 1 = a := by
  simp [CommRingData.pow, r_mul_one]

private theorem r_pow_zero_of_pos (k : Nat) (hk : k ≥ 1) : r.pow r.zero k = r.zero := by
  cases k with
  | zero => exact False.elim (by omega)
  | succ m => exact r_zero_mul r (r.pow r.zero m)

private theorem natSum_congr (n : Nat) (f g : Nat → R) (h : ∀ i, i < n → f i = g i) :
    natSum r n f = natSum r n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem natSum_zero (n : Nat) (f : Nat → R) (h : ∀ i, i < n → f i = r.zero) :
    natSum r n f = r.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), r.zero_add]

private theorem natSum_add (n : Nat) (f g : Nat → R) :
    natSum r n (fun i => r.add (f i) (g i)) = r.add (natSum r n f) (natSum r n g) := by
  induction n with
  | zero => symm; exact r.zero_add r.zero
  | succ m ih =>
    simp only [natSum]
    rw [ih]
    rw [r.add_assoc, ← r.add_assoc (natSum r m g) (f m) (g m),
        r.add_comm (natSum r m g) (f m), r.add_assoc (f m) (natSum r m g) (g m),
        ← r.add_assoc]

private theorem natSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    natSum r n (fun i => r.mul c (f i)) = r.mul c (natSum r n f) := by
  induction n with
  | zero => symm; exact r_mul_zero r c
  | succ m ih =>
    simp only [natSum]
    rw [ih, ← r.left_distrib]

private theorem natSum_mul_right (n : Nat) (f : Nat → R) (c : R) :
    natSum r n (fun i => r.mul (f i) c) = r.mul (natSum r n f) c := by
  induction n with
  | zero => symm; exact r_zero_mul r c
  | succ m ih =>
    simp only [natSum]
    rw [ih, ← r_right_distrib]

private theorem natSum_single (n j : Nat) (hj : j < n) (f : Nat → R)
    (h : ∀ i, i < n → i ≠ j → f i = r.zero) :
    natSum r n f = f j := by
  induction n with
  | zero => exact False.elim (by omega)
  | succ m ih =>
    simp only [natSum]
    refine Decidable.byCases (p := j = m) (fun hjm => ?_) (fun hjm => ?_)
    · subst hjm
      have hz : natSum r j f = r.zero :=
        natSum_zero r j f (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [hz, r.zero_add]
    · have hj' : j < m := by omega
      have hfm : f m = r.zero := h m (Nat.lt_succ_self m) (Ne.symm hjm)
      rw [ih hj' (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne), hfm, r_add_zero]

private theorem natSum_succ_shift (n : Nat) (f : Nat → R) :
    natSum r (n + 1) f = r.add (f 0) (natSum r n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    simp only [natSum]
    rw [r.zero_add, r_add_zero]
  | succ m ih =>
    change r.add (natSum r (m + 1) f) (f (m + 1)) =
      r.add (f 0) (r.add (natSum r m (fun i => f (i + 1))) (f (m + 1)))
    rw [ih, r.add_assoc]

private theorem natSum_reverse (n : Nat) (f : Nat → R) :
    natSum r n (fun i => f (n - 1 - i)) = natSum r n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hsimp : natSum r (m + 1) (fun i => f (m + 1 - 1 - i)) =
        natSum r (m + 1) (fun i => f (m - i)) := by
      apply natSum_congr
      intro i _
      have : m + 1 - 1 - i = m - i := by omega
      rw [this]
    rw [hsimp, natSum_succ_shift r m (fun i => f (m - i))]
    have h0 : m - 0 = m := Nat.sub_zero m
    rw [h0]
    have hcongr : natSum r m (fun i => f (m - (i + 1))) = natSum r m (fun i => f (m - 1 - i)) := by
      apply natSum_congr
      intro i _
      have : m - (i + 1) = m - 1 - i := by omega
      rw [this]
    rw [hcongr, ih, r.add_comm]
    rfl

private theorem natSum_triangle_swap (n : Nat) (F : Nat → Nat → Nat → R) :
    natSum r (n + 1) (fun i => natSum r (i + 1) (fun j => F j (i - j) (n - i))) =
    natSum r (n + 1) (fun j => natSum r (n - j + 1) (fun k => F j k (n - j - k))) := by
  induction n generalizing F with
  | zero =>
    simp only [natSum, Nat.sub_zero, Nat.zero_sub]
  | succ m ih =>
    have hlhs :
        natSum r (m + 2) (fun i => natSum r (i + 1) (fun j => F j (i - j) (m + 1 - i))) =
        r.add
          (natSum r (m + 1) (fun i => natSum r (i + 1) (fun j => F j (i - j) (m + 1 - i))))
          (natSum r (m + 2) (fun j => F j (m + 1 - j) 0)) := by
      simp only [natSum, Nat.sub_self]
    rw [hlhs]
    have h1 :
        natSum r (m + 1) (fun i => natSum r (i + 1) (fun j => F j (i - j) (m + 1 - i))) =
        natSum r (m + 1) (fun i => natSum r (i + 1) (fun j => F j (i - j) ((m - i) + 1))) := by
      apply natSum_congr
      intro i hi
      apply natSum_congr
      intro j _
      have : m + 1 - i = (m - i) + 1 := by omega
      rw [this]
    rw [h1, ih (fun a b c => F a b (c + 1))]
    have h2 :
        natSum r (m + 2) (fun j => F j (m + 1 - j) 0) =
        r.add (natSum r (m + 1) (fun j => F j (m + 1 - j) 0)) (F (m + 1) 0 0) := by
      simp only [natSum, Nat.sub_self]
    rw [h2, ← r.add_assoc, ← natSum_add]
    have hcomb :
        natSum r (m + 1) (fun j =>
          r.add (natSum r (m - j + 1) (fun k => F j k ((m - j - k) + 1))) (F j (m + 1 - j) 0)) =
        natSum r (m + 1) (fun j => natSum r (m + 1 - j + 1) (fun k => F j k (m + 1 - j - k))) := by
      apply natSum_congr
      intro j hj
      have hlen : m + 1 - j = (m - j) + 1 := by omega
      rw [hlen]
      change r.add (natSum r (m - j + 1) (fun k => F j k ((m - j - k) + 1))) (F j ((m - j) + 1) 0) =
        r.add (natSum r (m - j + 1) (fun k => F j k ((m - j) + 1 - k)))
              (F j ((m - j) + 1) ((m - j) + 1 - ((m - j) + 1)))
      have hsub1 : (m - j) + 1 - ((m - j) + 1) = 0 := Nat.sub_self _
      rw [hsub1]
      congr 1
      apply natSum_congr
      intro k hk
      have hsub2 : (m - j) + 1 - k = (m - j - k) + 1 := by omega
      rw [hsub2]
    rw [hcomb]
    have hrhs :
        natSum r (m + 2) (fun j => natSum r (m + 1 - j + 1) (fun k => F j k (m + 1 - j - k))) =
        r.add
          (natSum r (m + 1) (fun j => natSum r (m + 1 - j + 1) (fun k => F j k (m + 1 - j - k))))
          (r.add r.zero (F (m + 1) 0 0)) := by
      simp only [natSum, Nat.sub_self, Nat.zero_sub]
    rw [hrhs, r.zero_add]

end RingLemmas

/-! ## Section 2: Part 1 — Line-Bundle Cohomology on `ℙ¹` and Calabi–Yau Adjunction -/

private theorem part1_line_cohomology (d : Int) :
    h1Line d = h0Line (-2 - d) ∧
    (h0Line d : Int) - (h1Line d : Int) = d + 1 := by
  unfold h0Line h1Line
  constructor
  · refine Decidable.byCases (p := d ≤ -2) (fun h => ?_) (fun h => ?_)
    · have h' : 0 ≤ -2 - d := by omega
      simp only [h, h', ↓reduceIte]
      omega
    · have h' : ¬ (0 ≤ -2 - d) := by omega
      simp only [h, h', ↓reduceIte]
  · refine Decidable.byCases (p := 0 ≤ d) (fun h0 => ?_) (fun h0 => ?_)
    · have h1 : ¬ (d ≤ -2) := by omega
      simp [h0, h1]
      omega
    · refine Decidable.byCases (p := d ≤ -2) (fun h1 => ?_) (fun h1 => ?_)
      · simp [h0, h1]
        omega
      · have hd : d = -1 := by omega
        subst hd
        simp

private theorem part1_adjunction (g : Nat) :
    (cy3NormalDeg g = -2 ↔ g = 0) ∧
    (g ≥ 1 → cy3NormalDeg g ≥ 0) := by
  unfold cy3NormalDeg
  exact ⟨⟨fun h => by omega, fun h => by omega⟩, fun h => by omega⟩

private theorem part1_split_cy3 (a b : Int) (hab : a + b = -2) :
    h0Split a b = h1Split a b ∧
    (h0Split a b = 0 ↔ a = -1 ∧ b = -1) ∧
    (a ≥ 0 → h0Split a b = (a + 1).toNat ∧ h1Split a b = (a + 1).toNat) := by
  have hba : b = -2 - a := by omega
  have hab' : a = -2 - b := by omega
  have ha := (part1_line_cohomology a).1
  have hb := (part1_line_cohomology b).1
  have heq : h0Split a b = h1Split a b := by
    unfold h0Split h1Split
    rw [ha, hb, ← hba, ← hab', Nat.add_comm]
  refine ⟨heq, ?_, ?_⟩
  · unfold h0Split h0Line
    constructor
    · intro hz
      have h1 : (if 0 ≤ a then (a + 1).toNat else 0) = 0 := by omega
      have h2 : (if 0 ≤ b then (b + 1).toNat else 0) = 0 := by omega
      have ha_neg : ¬ (0 ≤ a) := by
        intro hpos
        rw [if_pos hpos] at h1
        omega
      have hb_neg : ¬ (0 ≤ b) := by
        intro hpos
        rw [if_pos hpos] at h2
        omega
      exact ⟨by omega, by omega⟩
    · intro ⟨ha1, hb1⟩
      subst ha1; subst hb1; decide
  · intro ha0
    have hb_neg : ¬ (0 ≤ b) := by omega
    have h0val : h0Split a b = (a + 1).toNat := by
      unfold h0Split h0Line
      simp [ha0, hb_neg]
    exact ⟨h0val, heq.symm.trans h0val⟩

private theorem part1_examples :
    h0Split 0 (-2) = 1 ∧ h1Split 0 (-2) = 1 ∧
    h0Split 1 (-3) = 2 ∧ h1Split 1 (-3) = 2 := by
  decide

/-! ## Section 3: Part 2 — Reid's Pagoda Family `Y_k`, Small Resolutions & Flop -/

section PagodaGeometry

variable {R : Type} (r : CommRingData R) (k : Nat)

private theorem piPlus0_on_hypersurface (p : ChartPoint R) :
    let q := piPlus0 r k p
    OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  cases p with
  | mk s u w =>
  dsimp only [piPlus0, OnPagodaHypersurface]
  rw [r.left_distrib, r.left_distrib]
  congr 1
  · calc
      r.mul u (r.mul (r.mul s s) u)
          = r.mul (r.mul u s) (r.mul s u) := by
            rw [← r.mul_assoc, ← r.mul_assoc u s s, r.mul_assoc (r.mul u s) s u]
      _ = r.mul (r.mul s u) (r.mul s u) := by rw [r.mul_comm u s]
  · rw [← r.mul_assoc, r.mul_comm u s]

private theorem piPlusInf_on_hypersurface (p : ChartPoint R) :
    let q := piPlusInf r k p
    OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  cases p with
  | mk t v w =>
  dsimp only [piPlusInf, OnPagodaHypersurface]
  rw [r_sub_add_cancel, r_sub_mul, r_sub_mul]
  congr 1
  · calc
      r.mul (r.mul (r.mul t t) v) v
          = r.mul (r.mul t (r.mul t v)) v := by rw [r.mul_assoc t t v]
      _ = r.mul (r.mul t v) (r.mul t v) := by
            rw [r.mul_comm t (r.mul t v), r.mul_assoc (r.mul t v) t v]
  · rw [r.mul_assoc, r.mul_comm (r.pow w k) v, ← r.mul_assoc, r.mul_comm]

private theorem piMinus0_on_hypersurface (p : ChartPoint R) :
    let q := piMinus0 r k p
    OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  cases p with
  | mk s u w =>
  dsimp only [piMinus0, OnPagodaHypersurface]
  rw [r_sub_add_cancel, r_mul_sub, r_sub_mul]
  congr 1
  · calc
      r.mul u (r.mul (r.mul s s) u)
          = r.mul (r.mul u s) (r.mul s u) := by
            rw [← r.mul_assoc, ← r.mul_assoc u s s, r.mul_assoc (r.mul u s) s u]
      _ = r.mul (r.mul s u) (r.mul s u) := by rw [r.mul_comm u s]
  · rw [← r.mul_assoc, r.mul_comm u s, r.mul_assoc, r.mul_comm u (r.pow w k),
        ← r.mul_assoc, r.mul_comm s (r.pow w k), r.mul_assoc]

private theorem piMinusInf_on_hypersurface (p : ChartPoint R) :
    let q := piMinusInf r k p
    OnPagodaHypersurface r k q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  cases p with
  | mk t v w =>
  dsimp only [piMinusInf, OnPagodaHypersurface]
  rw [r_right_distrib, r.left_distrib]
  congr 1
  · calc
      r.mul (r.mul (r.mul t t) v) v
          = r.mul (r.mul t (r.mul t v)) v := by rw [r.mul_assoc t t v]
      _ = r.mul (r.mul t v) (r.mul t v) := by
            rw [r.mul_comm t (r.mul t v), r.mul_assoc (r.mul t v) t v]
  · rw [r.mul_assoc, r.mul_comm (r.pow w k) v, ← r.mul_assoc]

private theorem gluing_cancel_pos (s t u w : R) (hst : r.mul s t = r.one) :
    r.sub (r.mul (r.mul t t) (r.add (r.mul (r.mul s s) u) (r.mul s (r.pow w k))))
          (r.mul t (r.pow w k)) = u := by
  have hts : r.mul t s = r.one := by rw [r.mul_comm, hst]
  have h1 : r.mul (r.mul t t) (r.mul (r.mul s s) u) = u := by
    calc
      r.mul (r.mul t t) (r.mul (r.mul s s) u)
          = r.mul (r.mul (r.mul t t) (r.mul s s)) u := by rw [← r.mul_assoc]
      _ = r.mul (r.mul t (r.mul (r.mul t s) s)) u := by
            rw [r.mul_assoc t t (r.mul s s), ← r.mul_assoc t s s]
      _ = r.mul (r.mul t (r.mul r.one s)) u := by rw [hts]
      _ = r.mul (r.mul t s) u := by rw [r.one_mul]
      _ = u := by rw [hts, r.one_mul]
  have h2 : r.mul (r.mul t t) (r.mul s (r.pow w k)) = r.mul t (r.pow w k) := by
    calc
      r.mul (r.mul t t) (r.mul s (r.pow w k))
          = r.mul (r.mul (r.mul t t) s) (r.pow w k) := by rw [← r.mul_assoc]
      _ = r.mul (r.mul t (r.mul t s)) (r.pow w k) := by rw [r.mul_assoc t t s]
      _ = r.mul t (r.pow w k) := by rw [hts, r_mul_one]
  rw [r.left_distrib, h1, h2, r_add_sub_cancel]

private theorem gluing_cancel_neg (s t v w : R) (hst : r.mul s t = r.one) :
    r.add (r.mul (r.mul s s) (r.sub (r.mul (r.mul t t) v) (r.mul t (r.pow w k))))
          (r.mul s (r.pow w k)) = v := by
  have h1 : r.mul (r.mul s s) (r.mul (r.mul t t) v) = v := by
    calc
      r.mul (r.mul s s) (r.mul (r.mul t t) v)
          = r.mul (r.mul (r.mul s s) (r.mul t t)) v := by rw [← r.mul_assoc]
      _ = r.mul (r.mul s (r.mul (r.mul s t) t)) v := by
            rw [r.mul_assoc s s (r.mul t t), ← r.mul_assoc s t t]
      _ = r.mul (r.mul s (r.mul r.one t)) v := by rw [hst]
      _ = r.mul (r.mul s t) v := by rw [r.one_mul]
      _ = v := by rw [hst, r.one_mul]
  have h2 : r.mul (r.mul s s) (r.mul t (r.pow w k)) = r.mul s (r.pow w k) := by
    calc
      r.mul (r.mul s s) (r.mul t (r.pow w k))
          = r.mul (r.mul (r.mul s s) t) (r.pow w k) := by rw [← r.mul_assoc]
      _ = r.mul (r.mul s (r.mul s t)) (r.pow w k) := by rw [r.mul_assoc s s t]
      _ = r.mul s (r.pow w k) := by rw [hst, r_mul_one]
  rw [r_mul_sub, h1, h2, r_sub_add_cancel]

private theorem gluing_z_pos (s t u w : R) (hst : r.mul s t = r.one) :
    r.sub (r.mul t (r.add (r.mul (r.mul s s) u) (r.mul s (r.pow w k)))) (r.pow w k) =
    r.mul s u := by
  have hts : r.mul t s = r.one := by rw [r.mul_comm, hst]
  have h1 : r.mul t (r.mul (r.mul s s) u) = r.mul s u := by
    rw [← r.mul_assoc, ← r.mul_assoc, hts, r.one_mul]
  have h2 : r.mul t (r.mul s (r.pow w k)) = r.pow w k := by
    rw [← r.mul_assoc, hts, r.one_mul]
  rw [r.left_distrib, h1, h2, r_add_sub_cancel]

private theorem gluing_z_neg (s t u w : R) (hst : r.mul s t = r.one) :
    r.mul t (r.sub (r.mul (r.mul s s) u) (r.mul s (r.pow w k))) =
    r.sub (r.mul s u) (r.pow w k) := by
  have hts : r.mul t s = r.one := by rw [r.mul_comm, hst]
  have h1 : r.mul t (r.mul (r.mul s s) u) = r.mul s u := by
    rw [← r.mul_assoc, ← r.mul_assoc, hts, r.one_mul]
  have h2 : r.mul t (r.mul s (r.pow w k)) = r.pow w k := by
    rw [← r.mul_assoc, hts, r.one_mul]
  rw [r_mul_sub, h1, h2]

private theorem gluing_plus_minus_0 (p : ChartPoint R) (t : R) (hst : r.mul p.c1 t = r.one) :
    transPlusInfTo0 r k p.c1 (transPlus0ToInf r k t p) = p ∧
    piPlusInf r k (transPlus0ToInf r k t p) = piPlus0 r k p ∧
    transMinusInfTo0 r k p.c1 (transMinus0ToInf r k t p) = p ∧
    piMinusInf r k (transMinus0ToInf r k t p) = piMinus0 r k p := by
  cases p with
  | mk s u w =>
    dsimp only at hst
    have hts : r.mul t s = r.one := by rw [r.mul_comm, hst]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold transPlusInfTo0 transPlus0ToInf
      dsimp only
      rw [gluing_cancel_pos r k s t u w hst]
    · unfold piPlusInf transPlus0ToInf piPlus0
      dsimp only
      rw [gluing_cancel_pos r k s t u w hst, gluing_z_pos r k s t u w hst]
    · unfold transMinusInfTo0 transMinus0ToInf
      dsimp only
      rw [gluing_cancel_neg r k t s u w hts]
    · unfold piMinusInf transMinus0ToInf piMinus0
      dsimp only
      rw [gluing_cancel_neg r k t s u w hts, gluing_z_neg r k s t u w hst]

private theorem gluing_plus_minus_inf (q : ChartPoint R) (s : R) (hst : r.mul s q.c1 = r.one) :
    transPlus0ToInf r k q.c1 (transPlusInfTo0 r k s q) = q ∧
    transMinus0ToInf r k q.c1 (transMinusInfTo0 r k s q) = q := by
  cases q with
  | mk t v w =>
    dsimp only at hst
    have hts : r.mul t s = r.one := by rw [r.mul_comm, hst]
    constructor
    · unfold transPlus0ToInf transPlusInfTo0
      dsimp only
      rw [gluing_cancel_neg r k s t v w hst]
    · unfold transMinus0ToInf transMinusInfTo0
      dsimp only
      rw [gluing_cancel_pos r k t s v w hts]

private theorem zero_fiber_charts (hk : k ≥ 1) (p : ChartPoint R) :
    (piPlus0 r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero) ∧
    (piPlusInf r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero) ∧
    (piMinus0 r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero) ∧
    (piMinusInf r k p = (r.zero, r.zero, r.zero, r.zero) ↔ p.c2 = r.zero ∧ p.c3 = r.zero) := by
  have hpow0 : r.pow r.zero k = r.zero := r_pow_zero_of_pos r k hk
  cases p with
  | mk c1 c2 c3 =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold piPlus0
      dsimp only
      constructor
      · intro h
        injection h with h1 h2
        injection h2 with _ h3
        injection h3 with _ h4
        exact ⟨h1, h4⟩
      · intro ⟨h2, h3⟩
        rw [h2, h3, hpow0, r_mul_zero, r_mul_zero, r.zero_add]
    · unfold piPlusInf
      dsimp only
      constructor
      · intro h
        injection h with _ h2
        injection h2 with h2' h3
        injection h3 with _ h4
        exact ⟨h2', h4⟩
      · intro ⟨h2, h3⟩
        rw [h2, h3, hpow0, r_mul_zero, r_mul_zero, r_sub_zero]
    · unfold piMinus0
      dsimp only
      constructor
      · intro h
        injection h with h1 h2
        injection h2 with _ h3
        injection h3 with _ h4
        exact ⟨h1, h4⟩
      · intro ⟨h2, h3⟩
        rw [h2, h3, hpow0, r_mul_zero, r_mul_zero, r_sub_zero]
    · unfold piMinusInf
      dsimp only
      constructor
      · intro h
        injection h with _ h2
        injection h2 with h2' h3
        injection h3 with _ h4
        exact ⟨h2', h4⟩
      · intro ⟨h2, h3⟩
        rw [h2, h3, hpow0, r_mul_zero, r_mul_zero, r.zero_add]

private theorem preimage_u_unit (u v z w uInv : R)
    (hY : OnPagodaHypersurface r k u v z w) (hu : r.mul u uInv = r.one) :
    (∃ p : ChartPoint R, piPlus0 r k p = (u, v, z, w) ∧
      ∀ p' : ChartPoint R, piPlus0 r k p' = (u, v, z, w) → p' = p) ∧
    (∃ q : ChartPoint R, piMinus0 r k q = (u, v, z, w) ∧
      ∀ q' : ChartPoint R, piMinus0 r k q' = (u, v, z, w) → q' = q) := by
  have hu' : r.mul uInv u = r.one := by rw [r.mul_comm, hu]
  unfold OnPagodaHypersurface at hY
  constructor
  · refine ⟨⟨r.mul z uInv, u, w⟩, ?_, ?_⟩
    · unfold piPlus0
      dsimp only
      have hzu : r.mul (r.mul z uInv) u = z := by
        rw [r.mul_assoc, hu', r_mul_one]
      have hv : r.add (r.mul (r.mul (r.mul z uInv) (r.mul z uInv)) u)
                      (r.mul (r.mul z uInv) (r.pow w k)) = v := by
        calc
          r.add (r.mul (r.mul (r.mul z uInv) (r.mul z uInv)) u)
                (r.mul (r.mul z uInv) (r.pow w k))
              = r.add (r.mul (r.mul z uInv) (r.mul (r.mul z uInv) u))
                      (r.mul (r.mul z uInv) (r.pow w k)) := by rw [r.mul_assoc]
          _ = r.mul (r.mul z uInv) (r.add z (r.pow w k)) := by
                rw [hzu, ← r.left_distrib]
          _ = r.mul uInv (r.mul z (r.add z (r.pow w k))) := by
                rw [r.mul_comm z uInv, r.mul_assoc]
          _ = r.mul uInv (r.mul u v) := by rw [← hY]
          _ = v := by rw [← r.mul_assoc, hu', r.one_mul]
      rw [hv, hzu]
    · intro p' hp'
      cases p' with
      | mk s' u' w' =>
        unfold piPlus0 at hp'
        dsimp only at hp'
        injection hp' with hu_eq hrest
        injection hrest with _ hrest2
        injection hrest2 with hz_eq hw_eq
        subst hu_eq; subst hw_eq
        have hs' : s' = r.mul z uInv := by
          rw [← hz_eq, r.mul_assoc, hu, r_mul_one]
        rw [hs']
  · refine ⟨⟨r.mul (r.add z (r.pow w k)) uInv, u, w⟩, ?_, ?_⟩
    · unfold piMinus0
      dsimp only
      have hsu : r.mul (r.mul (r.add z (r.pow w k)) uInv) u = r.add z (r.pow w k) := by
        rw [r.mul_assoc, hu', r_mul_one]
      have hz' : r.sub (r.mul (r.mul (r.add z (r.pow w k)) uInv) u) (r.pow w k) = z := by
        rw [hsu, r_add_sub_cancel]
      have hv' : r.sub (r.mul (r.mul (r.mul (r.add z (r.pow w k)) uInv)
                                     (r.mul (r.add z (r.pow w k)) uInv)) u)
                       (r.mul (r.mul (r.add z (r.pow w k)) uInv) (r.pow w k)) = v := by
        calc
          r.sub (r.mul (r.mul (r.mul (r.add z (r.pow w k)) uInv)
                              (r.mul (r.add z (r.pow w k)) uInv)) u)
                (r.mul (r.mul (r.add z (r.pow w k)) uInv) (r.pow w k))
              = r.sub (r.mul (r.mul (r.add z (r.pow w k)) uInv)
                             (r.mul (r.mul (r.add z (r.pow w k)) uInv) u))
                      (r.mul (r.mul (r.add z (r.pow w k)) uInv) (r.pow w k)) := by
                rw [r.mul_assoc]
          _ = r.mul (r.mul (r.add z (r.pow w k)) uInv)
                    (r.sub (r.add z (r.pow w k)) (r.pow w k)) := by
                rw [hsu, ← r_mul_sub]
          _ = r.mul uInv (r.mul z (r.add z (r.pow w k))) := by
                rw [r_add_sub_cancel, r.mul_comm (r.add z (r.pow w k)) uInv,
                    r.mul_assoc, r.mul_comm (r.add z (r.pow w k)) z]
          _ = r.mul uInv (r.mul u v) := by rw [← hY]
          _ = v := by rw [← r.mul_assoc, hu', r.one_mul]
      rw [hv', hz']
    · intro q' hq'
      cases q' with
      | mk s' u' w' =>
        unfold piMinus0 at hq'
        dsimp only at hq'
        injection hq' with hu_eq hrest
        injection hrest with _ hrest2
        injection hrest2 with hz_eq hw_eq
        subst hu_eq; subst hw_eq
        have hsu' : r.mul s' u' = r.add z (r.pow w' k) := by
          rw [← hz_eq, r_sub_add_cancel]
        have hs' : s' = r.mul (r.add z (r.pow w' k)) uInv := by
          rw [← hsu', r.mul_assoc, hu, r_mul_one]
        rw [hs']

private theorem preimage_v_unit (u v z w vInv : R)
    (hY : OnPagodaHypersurface r k u v z w) (hv : r.mul v vInv = r.one) :
    ∃ q : ChartPoint R, piPlusInf r k q = (u, v, z, w) ∧
      ∀ q' : ChartPoint R, piPlusInf r k q' = (u, v, z, w) → q' = q := by
  have hv' : r.mul vInv v = r.one := by rw [r.mul_comm, hv]
  unfold OnPagodaHypersurface at hY
  refine ⟨⟨r.mul (r.add z (r.pow w k)) vInv, v, w⟩, ?_, ?_⟩
  · unfold piPlusInf
    dsimp only
    have htv : r.mul (r.mul (r.add z (r.pow w k)) vInv) v = r.add z (r.pow w k) := by
      rw [r.mul_assoc, hv', r_mul_one]
    have hz' : r.sub (r.mul (r.mul (r.add z (r.pow w k)) vInv) v) (r.pow w k) = z := by
      rw [htv, r_add_sub_cancel]
    have hu' : r.sub (r.mul (r.mul (r.mul (r.add z (r.pow w k)) vInv)
                                   (r.mul (r.add z (r.pow w k)) vInv)) v)
                     (r.mul (r.mul (r.add z (r.pow w k)) vInv) (r.pow w k)) = u := by
      calc
        r.sub (r.mul (r.mul (r.mul (r.add z (r.pow w k)) vInv)
                            (r.mul (r.add z (r.pow w k)) vInv)) v)
              (r.mul (r.mul (r.add z (r.pow w k)) vInv) (r.pow w k))
            = r.sub (r.mul (r.mul (r.add z (r.pow w k)) vInv)
                           (r.mul (r.mul (r.add z (r.pow w k)) vInv) v))
                    (r.mul (r.mul (r.add z (r.pow w k)) vInv) (r.pow w k)) := by
              rw [r.mul_assoc]
        _ = r.mul (r.mul (r.add z (r.pow w k)) vInv)
                  (r.sub (r.add z (r.pow w k)) (r.pow w k)) := by
              rw [htv, ← r_mul_sub]
        _ = r.mul vInv (r.mul z (r.add z (r.pow w k))) := by
              rw [r_add_sub_cancel, r.mul_comm (r.add z (r.pow w k)) vInv,
                  r.mul_assoc, r.mul_comm (r.add z (r.pow w k)) z]
        _ = r.mul vInv (r.mul u v) := by rw [← hY]
        _ = u := by rw [r.mul_comm u v, ← r.mul_assoc, hv', r.one_mul]
    rw [hu', hz']
  · intro q' hq'
    cases q' with
    | mk t' v' w' =>
      unfold piPlusInf at hq'
      dsimp only at hq'
      injection hq' with _ hrest
      injection hrest with hv_eq hrest2
      injection hrest2 with hz_eq hw_eq
      subst hv_eq; subst hw_eq
      have htv' : r.mul t' v' = r.add z (r.pow w' k) := by
        rw [← hz_eq, r_sub_add_cancel]
      have ht' : t' = r.mul (r.add z (r.pow w' k)) vInv := by
        rw [← htv', r.mul_assoc, hv, r_mul_one]
      rw [ht']

private theorem flop_map_properties (p : ChartPoint R) (uInv : R) (hu : r.mul p.c2 uInv = r.one) :
    piMinus0 r k (flopMap0 r k uInv p) = piPlus0 r k p ∧
    flopMap0Inv r k uInv (flopMap0 r k uInv p) = p ∧
    flopMap0 r k uInv (flopMap0Inv r k uInv p) = p := by
  cases p with
  | mk s u w =>
    dsimp only at hu
    have hu' : r.mul uInv u = r.one := by rw [r.mul_comm, hu]
    refine ⟨?_, ?_, ?_⟩
    · unfold piMinus0 flopMap0 piPlus0
      dsimp only
      let s' := r.add s (r.mul (r.pow w k) uInv)
      have h1 : r.mul s' u = r.add (r.mul s u) (r.pow w k) := by
        rw [r_right_distrib, r.mul_assoc, hu', r_mul_one]
      have hz : r.sub (r.mul s' u) (r.pow w k) = r.mul s u := by
        rw [h1, r_add_sub_cancel]
      have hv : r.sub (r.mul (r.mul s' s') u) (r.mul s' (r.pow w k)) =
                r.add (r.mul (r.mul s s) u) (r.mul s (r.pow w k)) := by
        calc
          r.sub (r.mul (r.mul s' s') u) (r.mul s' (r.pow w k))
              = r.sub (r.mul s' (r.mul s' u)) (r.mul s' (r.pow w k)) := by rw [r.mul_assoc]
          _ = r.mul s' (r.sub (r.mul s' u) (r.pow w k)) := by rw [← r_mul_sub]
          _ = r.mul s' (r.mul s u) := by rw [hz]
          _ = r.add (r.mul s (r.mul s u)) (r.mul (r.mul (r.pow w k) uInv) (r.mul s u)) := by
                rw [r_right_distrib]
          _ = r.add (r.mul (r.mul s s) u) (r.mul s (r.pow w k)) := by
                congr 1
                · rw [← r.mul_assoc]
                · calc
                    r.mul (r.mul (r.pow w k) uInv) (r.mul s u)
                        = r.mul (r.pow w k) (r.mul uInv (r.mul u s)) := by
                          rw [r.mul_assoc, r.mul_comm s u]
                    _ = r.mul (r.pow w k) (r.mul (r.mul uInv u) s) := by
                          rw [← r.mul_assoc uInv u s]
                    _ = r.mul (r.pow w k) s := by rw [hu', r.one_mul]
                    _ = r.mul s (r.pow w k) := r.mul_comm _ _
      rw [hv, hz]
    · unfold flopMap0Inv flopMap0
      dsimp only
      rw [r_add_sub_cancel]
    · unfold flopMap0 flopMap0Inv
      dsimp only
      rw [r_sub_add_cancel]

end PagodaGeometry

/-! ## Section 4: Part 3 — Normal Bundle Classification & Non-Atiyah Separation -/

section NormalBundle

variable {R : Type} (r : CommRingData R)

private def polyVar : Nat → R
  | 1 => r.one
  | _ => r.zero

private def polyNegVar : Nat → R
  | 1 => r.neg r.one
  | _ => r.zero

private def polyNegOne : Nat → R
  | 0 => r.neg r.one
  | _ + 1 => r.zero

private theorem polyAdd_zero_left (f : Nat → R) : polyAdd r (polyZero r) f = f := by
  funext n
  exact r.zero_add (f n)

private theorem polyAdd_zero_right (f : Nat → R) : polyAdd r f (polyZero r) = f := by
  funext n
  exact r_add_zero r (f n)

private theorem polyMul_zero_left (f : Nat → R) : polyMul r (polyZero r) f = polyZero r := by
  funext n
  apply natSum_zero
  intro i _
  exact r_zero_mul r (f (n - i))

private theorem polyMul_zero_right (f : Nat → R) : polyMul r f (polyZero r) = polyZero r := by
  funext n
  apply natSum_zero
  intro i _
  exact r_mul_zero r (f i)

private theorem polyMul_one_left (f : Nat → R) : polyMul r (polyOne r) f = f := by
  funext n
  unfold polyMul
  rw [natSum_single r (n + 1) 0 (Nat.zero_lt_succ n)]
  · simp [polyOne, r.one_mul]
  · intro i _ hne
    cases i with
    | zero => exact absurd rfl hne
    | succ m => exact r_zero_mul r (f (n - (m + 1)))

private theorem polyMul_one_right (f : Nat → R) : polyMul r f (polyOne r) = f := by
  funext n
  unfold polyMul
  rw [natSum_single r (n + 1) n (Nat.lt_succ_self n)]
  · simp [polyOne, r_mul_one]
  · intro i hi hne
    have hpos : n - i ≥ 1 := by omega
    have h0 : polyOne r (n - i) = r.zero := by
      cases h : n - i with
      | zero => exact False.elim (by omega)
      | succ _ => rfl
    rw [h0, r_mul_zero]

private theorem polyMul_negOne_negOne :
    polyMul r (polyNegOne r) (polyNegOne r) = polyOne r := by
  funext n
  cases n with
  | zero =>
    simp [polyMul, natSum, polyNegOne, polyOne, r.zero_add, r_neg_mul, r_mul_neg, r_neg_neg,
          r.one_mul]
  | succ m =>
    unfold polyMul
    apply natSum_zero
    intro i hi
    cases i with
    | zero =>
      simp [polyNegOne, r_mul_zero]
    | succ j =>
      simp [polyNegOne, r_zero_mul]

private theorem polyAdd_var_negVar :
    polyAdd r (polyVar r) (polyNegVar r) = polyZero r := by
  funext n
  cases n with
  | zero => simp [polyAdd, polyVar, polyNegVar, polyZero, r.zero_add]
  | succ m =>
    cases m with
    | zero => simp [polyAdd, polyVar, polyNegVar, polyZero, r_add_right_neg]
    | succ _ => simp [polyAdd, polyVar, polyNegVar, polyZero, r.zero_add]

private theorem part3_k1_atiyah : PagodaNormalEquivAtiyah r 1 := by
  let P0 : Mat2 (Nat → R) := ⟨polyZero r, polyOne r, polyOne r, polyNegVar r⟩
  let P0Inv : Mat2 (Nat → R) := ⟨polyVar r, polyOne r, polyOne r, polyZero r⟩
  let QInf : Mat2 (Nat → R) := ⟨polyOne r, polyZero r, polyVar r, polyNegOne r⟩
  refine ⟨P0, QInf, ?_, ?_, ?_⟩
  · refine ⟨P0Inv, ?_, ?_⟩
    · unfold mat2PolyMul mat2PolyOne P0 P0Inv
      dsimp only
      rw [polyMul_zero_left, polyMul_one_left, polyAdd_zero_left,
          polyMul_zero_left, polyMul_zero_right, polyAdd_zero_left,
          polyMul_one_left, polyMul_one_right, polyAdd_var_negVar,
          polyMul_zero_right, polyAdd_zero_right]
    · unfold mat2PolyMul mat2PolyOne P0 P0Inv
      dsimp only
      rw [polyMul_zero_right, polyMul_one_left, polyAdd_zero_left,
          polyMul_one_right, polyMul_one_left, polyAdd_var_negVar,
          polyMul_zero_right, polyMul_zero_left, polyAdd_zero_left,
          polyMul_zero_left, polyAdd_zero_right]
  · refine ⟨QInf, ?_, ?_⟩
    · unfold mat2PolyMul mat2PolyOne QInf
      dsimp only
      rw [polyMul_one_left, polyMul_zero_left, polyAdd_zero_right,
          polyMul_zero_right, polyMul_zero_left, polyAdd_zero_left,
          polyMul_one_right, polyMul_negOne_negOne,
          polyMul_zero_right, polyAdd_zero_left]
      have hcomm : polyMul r (polyNegOne r) (polyVar r) = polyNegVar r := by
        funext n
        cases n with
        | zero =>
          simp [polyMul, natSum, polyVar, polyNegOne, polyNegVar, r.zero_add, r_mul_zero]
        | succ m =>
          cases m with
          | zero =>
            simp [polyMul, natSum, polyVar, polyNegOne, polyNegVar, r.zero_add, r_mul_zero,
                  r_add_zero, r_mul_one]
          | succ m' =>
            unfold polyMul
            apply natSum_zero
            intro i hi
            cases i with
            | zero =>
              have hv : polyVar r (m' + 2 - 0) = r.zero := by rfl
              rw [hv, r_mul_zero]
            | succ _ =>
              simp [polyNegOne, r_zero_mul]
      rw [hcomm, polyAdd_var_negVar]
    · unfold mat2PolyMul mat2PolyOne QInf
      dsimp only
      rw [polyMul_one_left, polyMul_zero_left, polyAdd_zero_right,
          polyMul_zero_right, polyMul_zero_left, polyAdd_zero_left,
          polyMul_one_right, polyMul_negOne_negOne,
          polyMul_zero_right, polyAdd_zero_left]
      have hcomm : polyMul r (polyNegOne r) (polyVar r) = polyNegVar r := by
        funext n
        cases n with
        | zero =>
          simp [polyMul, natSum, polyVar, polyNegOne, polyNegVar, r.zero_add, r_mul_zero]
        | succ m =>
          cases m with
          | zero =>
            simp [polyMul, natSum, polyVar, polyNegOne, polyNegVar, r.zero_add, r_mul_zero,
                  r_add_zero, r_mul_one]
          | succ m' =>
            unfold polyMul
            apply natSum_zero
            intro i hi
            cases i with
            | zero =>
              have hv : polyVar r (m' + 2 - 0) = r.zero := by rfl
              rw [hv, r_mul_zero]
            | succ _ =>
              simp [polyNegOne, r_zero_mul]
      rw [hcomm, polyAdd_var_negVar]
  · intro m
    dsimp only [P0, QInf]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [↓reduceIte, coeffPos, coeffNeg]
      refine Decidable.byCases (p := m = 1) (fun hm1 => ?_) (fun hm1 => ?_)
      · subst hm1
        simp [polyOne, r.zero_add]
      · have hL1 : (if 0 ≤ m - 2 then polyZero r (m - 2).toNat else r.zero) = r.zero := by
          split <;> rfl
        rw [hL1, r.zero_add]
        refine Decidable.byCases (p := 0 ≤ m - 1) (fun hge => ?_) (fun hge => ?_)
        · have hpos : (m - 1).toNat ≥ 1 := by omega
          have hL2 : polyOne r (m - 1).toNat = r.zero := by
            cases h : (m - 1).toNat with
            | zero => exact False.elim (by omega)
            | succ _ => rfl
          have hnotle : ¬ (m - 1 ≤ 0) := by omega
          simp only [hge, hnotle, ↓reduceIte, hL2]
        · have hle : m - 1 ≤ 0 := by omega
          have hpos : (-(m - 1)).toNat ≥ 1 := by omega
          have hR : polyOne r (-(m - 1)).toNat = r.zero := by
            cases h : (-(m - 1)).toNat with
            | zero => exact False.elim (by omega)
            | succ _ => rfl
          simp only [hge, hle, ↓reduceIte, hR]
    · simp only [↓reduceIte, coeffPos, coeffNeg]
      have hR : (if m - 1 ≤ 0 then polyZero r (-(m - 1)).toNat else r.zero) = r.zero := by
        split <;> rfl
      rw [hR]
      refine Decidable.byCases (p := m = 2) (fun hm2 => ?_) (fun hm2 => ?_)
      · subst hm2
        simp [polyOne, polyNegVar, r_add_right_neg]
      · have hL1 : (if 0 ≤ m - 2 then polyOne r (m - 2).toNat else r.zero) = r.zero := by
          split
          · next h =>
            cases hc : (m - 2).toNat with
            | zero => exact False.elim (by omega)
            | succ _ => rfl
          · rfl
        have hL2 : (if 0 ≤ m - 1 then polyNegVar r (m - 1).toNat else r.zero) = r.zero := by
          split
          · next h =>
            cases hc : (m - 1).toNat with
            | zero => rfl
            | succ k =>
              cases k with
              | zero => exact False.elim (by omega)
              | succ _ => rfl
          · rfl
        rw [hL1, hL2, r.zero_add]
    · simp only [coeffPos, coeffNeg]
      refine Decidable.byCases (p := m = 0) (fun hm0 => ?_) (fun hm0 => ?_)
      · subst hm0
        simp [polyOne, polyVar]
      · have hL : (if 0 ≤ m then polyOne r m.toNat else r.zero) = r.zero := by
          split
          · next h =>
            cases hc : m.toNat with
            | zero => exact False.elim (by omega)
            | succ _ => rfl
          · rfl
        have hR : (if m - 1 ≤ 0 then polyVar r (-(m - 1)).toNat else r.zero) = r.zero := by
          split
          · next h =>
            cases hc : (-(m - 1)).toNat with
            | zero => rfl
            | succ k =>
              cases k with
              | zero => exact False.elim (by omega)
              | succ _ => rfl
          · rfl
        rw [hL, hR]
    · simp only [coeffPos, coeffNeg]
      refine Decidable.byCases (p := m = 1) (fun hm1 => ?_) (fun hm1 => ?_)
      · subst hm1
        simp [polyNegVar, polyNegOne]
      · have hL : (if 0 ≤ m then polyNegVar r m.toNat else r.zero) = r.zero := by
          split
          · next h =>
            cases hc : m.toNat with
            | zero => rfl
            | succ k =>
              cases k with
              | zero => exact False.elim (by omega)
              | succ _ => rfl
          · rfl
        have hR : (if m - 1 ≤ 0 then polyNegOne r (-(m - 1)).toNat else r.zero) = r.zero := by
          split
          · next h =>
            cases hc : (-(m - 1)).toNat with
            | zero => exact False.elim (by omega)
            | succ _ => rfl
          · rfl
        rw [hL, hR]

private theorem part3_k_ge2_not_atiyah (hne : r.one ≠ r.zero) (k : Nat) (hk : k ≥ 2) :
    ¬ PagodaNormalEquivAtiyah r k := by
  rintro ⟨P0, QInf, ⟨P0Inv, hP0Inv, _⟩, _, hEq⟩
  have hk1 : k ≠ 1 := by omega
  have ha11 : P0.a11 = polyZero r := by
    funext n
    have hm := (hEq ((n : Int) + 2)).1
    simp only [hk1, ↓reduceIte, coeffPos, coeffNeg] at hm
    have h1 : 0 ≤ ((n : Int) + 2) - 2 := by omega
    have h2 : ¬ (((n : Int) + 2) - 1 ≤ 0) := by omega
    simp only [h1, ↓reduceIte, h2] at hm
    have hto : (((n : Int) + 2) - 2).toNat = n := by omega
    rw [hto] at hm
    exact hm
  have ha12 : P0.a12 = polyZero r := by
    funext n
    have hm := (hEq ((n : Int) + 2)).2.1
    simp only [hk1, ↓reduceIte, coeffPos, coeffNeg] at hm
    have h1 : 0 ≤ ((n : Int) + 2) - 2 := by omega
    have h2 : ¬ (((n : Int) + 2) - 1 ≤ 0) := by omega
    simp only [h1, ↓reduceIte, h2] at hm
    have hto : (((n : Int) + 2) - 2).toNat = n := by omega
    rw [hto] at hm
    exact hm
  have h11 := congrFun (congrArg Mat2.a11 hP0Inv) 0
  unfold mat2PolyMul mat2PolyOne at h11
  dsimp only at h11
  rw [ha11, ha12, polyMul_zero_left, polyMul_zero_left, polyAdd_zero_left] at h11
  exact hne h11.symm

end NormalBundle

/-! ## Section 5: Part 4 — All-Order Sections, Rigidity, and `R[ε]/(ε^m)` Obstructions -/

section Deformations

variable {R : Type} (r : CommRingData R)

private theorem polyMul_constPoly (a b : R) :
    polyMul r (constPoly r a) (constPoly r b) = constPoly r (r.mul a b) := by
  funext n
  cases n with
  | zero =>
    simp [polyMul, natSum, constPoly, r.zero_add]
  | succ m =>
    unfold polyMul
    apply natSum_zero
    intro i hi
    cases i with
    | zero =>
      simp [constPoly, r_mul_zero]
    | succ j =>
      simp [constPoly, r_zero_mul]

private theorem polyPow_constPoly (c : R) (k : Nat) :
    polyPow r (constPoly r c) k = constPoly r (r.pow c k) := by
  induction k with
  | zero =>
    funext n
    cases n <;> rfl
  | succ m ih =>
    simp only [polyPow, CommRingData.pow]
    rw [ih, polyMul_constPoly]

private theorem section_classification (k : Nat) (sec : PagodaSection r k) :
    sec.u = polyZero r ∧ sec.v = polyZero r ∧
    sec.w = constPoly r (sec.w 0) ∧ sec.wTilde = constPoly r (sec.w 0) ∧
    r.pow (sec.w 0) k = r.zero := by
  have hw0 : sec.w 0 = sec.wTilde 0 := by
    have h := sec.w_match 0
    simp [coeffPos, coeffNeg] at h
    exact h
  have hw : sec.w = constPoly r (sec.w 0) := by
    funext n
    cases n with
    | zero => rfl
    | succ m =>
      have h := sec.w_match ((m : Int) + 1)
      have h1 : 0 ≤ (m : Int) + 1 := by omega
      have h2 : ¬ ((m : Int) + 1 ≤ 0) := by omega
      simp only [coeffPos, coeffNeg, h1, h2, ↓reduceIte] at h
      have hto : ((m : Int) + 1).toNat = m + 1 := by omega
      rw [hto] at h
      exact h
  have hwT : sec.wTilde = constPoly r (sec.w 0) := by
    funext n
    cases n with
    | zero => exact hw0.symm
    | succ m =>
      have h := sec.w_match (-((m : Int) + 1))
      have h1 : ¬ (0 ≤ -((m : Int) + 1)) := by omega
      have h2 : -((m : Int) + 1) ≤ 0 := by omega
      simp only [coeffPos, coeffNeg, h1, h2, ↓reduceIte] at h
      have hto : (- -((m : Int) + 1)).toNat = m + 1 := by omega
      rw [hto] at h
      exact h.symm
  have hpow : polyPow r sec.w k = constPoly r (r.pow (sec.w 0) k) := by
    rw [hw, polyPow_constPoly]; rfl
  have hu : sec.u = polyZero r := by
    funext n
    have h := sec.v_match ((n : Int) + 2)
    rw [hpow] at h
    have h1 : ¬ ((n : Int) + 2 ≤ 0) := by omega
    have h2 : 0 ≤ ((n : Int) + 2) - 2 := by omega
    have h3 : 0 ≤ ((n : Int) + 2) - 1 := by omega
    simp only [coeffPos, coeffNeg, h1, h2, h3, ↓reduceIte] at h
    have hto2 : (((n : Int) + 2) - 2).toNat = n := by omega
    have hto1 : (((n : Int) + 2) - 1).toNat = n + 1 := by omega
    rw [hto2, hto1] at h
    simp only [constPoly, r_add_zero] at h
    exact h.symm
  have hv : sec.v = polyZero r := by
    funext n
    have h := sec.v_match (-(n : Int))
    rw [hpow] at h
    have h1 : -(n : Int) ≤ 0 := by omega
    have h2 : ¬ (0 ≤ -(n : Int) - 2) := by omega
    have h3 : ¬ (0 ≤ -(n : Int) - 1) := by omega
    simp only [coeffPos, coeffNeg, h1, h2, h3, ↓reduceIte, r.zero_add] at h
    have hto : (- -(n : Int)).toNat = n := by omega
    rw [hto] at h
    exact h
  have hwk : r.pow (sec.w 0) k = r.zero := by
    have h := sec.v_match 1
    rw [hpow] at h
    simp only [coeffPos, coeffNeg] at h
    have h1 : ¬ ((1 : Int) ≤ 0) := by omega
    have h2 : ¬ (0 ≤ (1 : Int) - 2) := by omega
    have h3 : 0 ≤ (1 : Int) - 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte, r.zero_add] at h
    have hto : ((1 : Int) - 1).toNat = 0 := by omega
    rw [hto] at h
    exact h.symm
  exact ⟨hu, hv, hw, hwT, hwk⟩

private theorem section_of_nilpotent (k : Nat) (w0 : R) (hw0 : r.pow w0 k = r.zero) :
    ∃ sec : PagodaSection r k, sec.w 0 = w0 := by
  refine ⟨⟨polyZero r, polyZero r, constPoly r w0, constPoly r w0, ?_, ?_⟩, rfl⟩
  · intro m
    simp only [coeffPos, coeffNeg]
    refine Decidable.byCases (p := m = 0) (fun hm0 => ?_) (fun hm0 => ?_)
    · subst hm0; simp [constPoly]
    · have hL : (if 0 ≤ m then constPoly r w0 m.toNat else r.zero) = r.zero := by
        split
        · next h =>
          cases hc : m.toNat with
          | zero => exact False.elim (by omega)
          | succ _ => rfl
        · rfl
      have hR : (if m ≤ 0 then constPoly r w0 (-m).toNat else r.zero) = r.zero := by
        split
        · next h =>
          cases hc : (-m).toNat with
          | zero => exact False.elim (by omega)
          | succ _ => rfl
        · rfl
      rw [hL, hR]
  · intro m
    rw [polyPow_constPoly, hw0]
    have hcz : constPoly r r.zero = polyZero r := by
      funext n; cases n <;> rfl
    rw [hcz]
    simp only [coeffPos, coeffNeg]
    have h1 : (if m ≤ 0 then polyZero r (-m).toNat else r.zero) = r.zero := by
      split <;> rfl
    have h2 : (if 0 ≤ m - 2 then polyZero r (m - 2).toNat else r.zero) = r.zero := by
      split <;> rfl
    have h3 : (if 0 ≤ m - 1 then polyZero r (m - 1).toNat else r.zero) = r.zero := by
      split <;> rfl
    rw [h1, h2, h3, r.zero_add]

private theorem reduced_rigidity (k : Nat) (hk : k ≥ 1) (hred : r.IsReduced)
    (sec : PagodaSection r k) :
    sec.u = polyZero r ∧ sec.v = polyZero r ∧
    sec.w = polyZero r ∧ sec.wTilde = polyZero r := by
  obtain ⟨hu, hv, hw, hwT, hwk⟩ := section_classification r k sec
  have hw0 : sec.w 0 = r.zero := hred (sec.w 0) k hk hwk
  have hcz : constPoly r r.zero = polyZero r := by
    funext n; cases n <;> rfl
  rw [hw0, hcz] at hw hwT
  exact ⟨hu, hv, hw, hwT⟩

/-! ### Truncated Polynomial Ring `R[ε]/(ε^m)` -/

private theorem truncMul_assoc (m : Nat) (f g h : Fin m → R) :
    truncMul r m (truncMul r m f g) h = truncMul r m f (truncMul r m g h) := by
  funext i
  unfold truncMul
  dsimp only
  -- Rewrite LHS as double natSum
  have hL :
      natSum r (i.val + 1) (fun j =>
        if hj : j < m then
          r.mul (natSum r (j + 1) (fun a =>
            if ha : a < m then
              r.mul (f ⟨a, ha⟩) (g ⟨j - a, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩)
            else r.zero))
            (h ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        else r.zero) =
      natSum r (i.val + 1) (fun j =>
        natSum r (j + 1) (fun a =>
          if ha : a < m then
            if hb : j - a < m then
              if hc : i.val - j < m then
                r.mul (r.mul (f ⟨a, ha⟩) (g ⟨j - a, hb⟩)) (h ⟨i.val - j, hc⟩)
              else r.zero
            else r.zero
          else r.zero)) := by
    apply natSum_congr
    intro j hj
    have hjm : j < m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) i.isLt
    simp only [hjm, ↓reduceDIte]
    rw [← natSum_mul_right]
    apply natSum_congr
    intro a ha
    have ham : a < m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ha) hjm
    have hbm : j - a < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjm
    have hcm : i.val - j < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    simp only [ham, hbm, hcm, ↓reduceDIte]
  -- Rewrite RHS as double natSum
  have hR :
      natSum r (i.val + 1) (fun a =>
        if ha : a < m then
          r.mul (f ⟨a, ha⟩)
            (natSum r (i.val - a + 1) (fun b =>
              if hb : b < m then
                r.mul (g ⟨b, hb⟩)
                  (h ⟨i.val - a - b, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)⟩)
              else r.zero))
        else r.zero) =
      natSum r (i.val + 1) (fun a =>
        natSum r (i.val - a + 1) (fun b =>
          if ha : a < m then
            if hb : b < m then
              if hc : i.val - a - b < m then
                r.mul (r.mul (f ⟨a, ha⟩) (g ⟨b, hb⟩)) (h ⟨i.val - a - b, hc⟩)
              else r.zero
            else r.zero
          else r.zero)) := by
    apply natSum_congr
    intro a ha
    have ham : a < m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ha) i.isLt
    simp only [ham, ↓reduceDIte]
    rw [← natSum_mul_left]
    apply natSum_congr
    intro b hb
    have hbm : b < m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hb)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
    have hcm : i.val - a - b < m :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
    simp only [hbm, hcm, ↓reduceDIte]
    rw [r.mul_assoc]
  rw [hL, hR]
  exact natSum_triangle_swap r i.val (fun a b c =>
    if ha : a < m then
      if hb : b < m then
        if hc : c < m then
          r.mul (r.mul (f ⟨a, ha⟩) (g ⟨b, hb⟩)) (h ⟨c, hc⟩)
        else r.zero
      else r.zero
    else r.zero)

private theorem truncMul_comm (m : Nat) (f g : Fin m → R) :
    truncMul r m f g = truncMul r m g f := by
  funext i
  unfold truncMul
  rw [← natSum_reverse r (i.val + 1)]
  apply natSum_congr
  intro j hj
  have hrev : i.val + 1 - 1 - j = i.val - j := by omega
  have hrev2 : i.val - (i.val - j) = j := by omega
  have hjm : j < m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) i.isLt
  have hsubm : i.val - j < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
  simp only [hrev, hrev2, hjm, hsubm, ↓reduceDIte]
  exact r.mul_comm _ _

private theorem truncMul_one_left (m : Nat) (f : Fin m → R) :
    truncMul r m (truncOne r m) f = f := by
  funext i
  unfold truncMul
  rw [natSum_single r (i.val + 1) 0 (Nat.zero_lt_succ i.val)]
  · have h0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp only [h0, ↓reduceDIte, truncOne, ↓reduceIte, Nat.sub_zero, r.one_mul]
  · intro j _ hne
    split
    · next hj =>
      simp only [truncOne, hne, ↓reduceIte, r_zero_mul]
    · rfl

private theorem truncMul_left_distrib (m : Nat) (f g h : Fin m → R) :
    truncMul r m f (truncAdd r m g h) = truncAdd r m (truncMul r m f g) (truncMul r m f h) := by
  funext i
  unfold truncMul truncAdd
  dsimp only
  rw [← natSum_add]
  apply natSum_congr
  intro j hj
  have hjm : j < m := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hj) i.isLt
  simp only [hjm, ↓reduceDIte, r.left_distrib]

private def mkTruncPolyRing (m : Nat) : CommRingData (Fin m → R) where
  zero := truncZero r m
  one := truncOne r m
  add := truncAdd r m
  neg := truncNeg r m
  mul := truncMul r m
  add_assoc := fun a b c => by funext i; exact r.add_assoc (a i) (b i) (c i)
  add_comm := fun a b => by funext i; exact r.add_comm (a i) (b i)
  zero_add := fun a => by funext i; exact r.zero_add (a i)
  add_left_neg := fun a => by funext i; exact r.add_left_neg (a i)
  mul_assoc := truncMul_assoc r m
  mul_comm := truncMul_comm r m
  one_mul := truncMul_one_left r m
  left_distrib := truncMul_left_distrib r m

private theorem truncEps_sq_zero_2 :
    truncMul r 2 (truncEps r 2) (truncEps r 2) = truncZero r 2 := by
  funext i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp [truncMul, natSum, truncEps, truncZero, r.zero_add, r_zero_mul]
  | 1, _ => simp [truncMul, natSum, truncEps, truncZero, r.zero_add, r_zero_mul, r_mul_zero]
  | _ + 2, hv => exact False.elim (by omega)

private theorem trunc_pow_shift_leading (k : Nat) (hk : k ≥ 2)
    (trk : CommRingData (Fin (k + 1) → R)) (htrk : IsTruncPolyRing r (k + 1) trk)
    (f : Fin (k + 1) → R)
    (hf0 : f ⟨0, Nat.zero_lt_succ k⟩ = r.zero)
    (hf1 : f ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
      (Nat.le_trans (Nat.le_succ 1) hk))⟩ = r.one) :
    ∀ j : Nat, (hj : j ≤ k) →
      (∀ i : Fin (k + 1), i.val < j → (trk.pow f j) i = r.zero) ∧
      (trk.pow f j) ⟨j, Nat.lt_succ_of_le hj⟩ = r.one := by
  obtain ⟨_, hone, _, _, hmul⟩ := htrk
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun i hi => False.elim (by omega), ?_⟩
    simp [CommRingData.pow, hone, truncOne]
  | succ d ih =>
    intro hd
    have hdle : d ≤ k := Nat.le_of_succ_le hd
    obtain ⟨ih_lt, ih_eq⟩ := ih hdle
    constructor
    · intro i hi
      simp only [CommRingData.pow, hmul]
      unfold truncMul
      apply natSum_zero
      intro a ha
      have ham : a < k + 1 := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ ha) i.isLt
      simp only [ham, ↓reduceDIte]
      cases a with
      | zero =>
        rw [hf0, r_zero_mul]
      | succ a' =>
        have hlt : i.val - (a' + 1) < d := by omega
        rw [ih_lt ⟨i.val - (a' + 1), Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ hlt,
            r_mul_zero]
    · simp only [CommRingData.pow, hmul]
      unfold truncMul
      rw [natSum_single r (d + 1 + 1) 1 (by omega)]
      · have h1m : 1 < k + 1 := by omega
        simp only [h1m, ↓reduceDIte]
        have hsub : d + 1 - 1 = d := by omega
        have hfin1 : (⟨1, h1m⟩ : Fin (k + 1)) =
            ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
              (Nat.le_trans (Nat.le_succ 1) hk))⟩ := rfl
        have hfind : (⟨d + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_le hd)⟩ :
            Fin (k + 1)) = ⟨d, Nat.lt_succ_of_le hdle⟩ := by
          apply Fin.ext
          exact hsub
        rw [hfin1, hf1, hfind, ih_eq, r.one_mul]
      · intro a ha hne
        have ham : a < k + 1 := by omega
        simp only [ham, ↓reduceDIte]
        cases a with
        | zero =>
          rw [hf0, r_zero_mul]
        | succ a' =>
          have ha2 : a' + 1 ≥ 2 := by omega
          have hlt : d + 1 - (a' + 1) < d := by omega
          rw [ih_lt ⟨d + 1 - (a' + 1),
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_le hd)⟩ hlt,
              r_mul_zero]

private theorem part4c_trunc_separation (hne : r.one ≠ r.zero) :
    (∀ tr2 : CommRingData (Fin 2 → R), IsTruncPolyRing r 2 tr2 →
      ∀ sec : PagodaSection tr2 1, sec.w 0 = tr2.zero) ∧
    (∀ (k : Nat) (hk : k ≥ 2),
      (∀ tr2 : CommRingData (Fin 2 → R), IsTruncPolyRing r 2 tr2 →
        ∃ sec : PagodaSection tr2 k, sec.w 0 = truncEps r 2 ∧ sec.w 0 ≠ tr2.zero) ∧
      (∀ trk : CommRingData (Fin (k + 1) → R), IsTruncPolyRing r (k + 1) trk →
        ¬ ∃ sec : PagodaSection trk k,
          (sec.w 0) ⟨0, Nat.zero_lt_succ k⟩ = r.zero ∧
          (sec.w 0) ⟨1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0)
            (Nat.le_trans (Nat.le_succ 1) hk))⟩ = r.one)) := by
  constructor
  · intro tr2 _ sec
    have hpow := (section_classification tr2 1 sec).2.2.2.2
    rw [r_pow_one] at hpow
    exact hpow
  · intro k hk
    constructor
    · intro tr2 htr2
      obtain ⟨hzero, _, _, _, hmul⟩ := htr2
      have heps_k : tr2.pow (truncEps r 2) k = tr2.zero := by
        cases k with
        | zero => exact False.elim (by omega)
        | succ k1 =>
          cases k1 with
          | zero => exact False.elim (by omega)
          | succ k2 =>
            simp only [CommRingData.pow]
            have hsq : tr2.mul (truncEps r 2) (truncEps r 2) = tr2.zero := by
              rw [hmul, hzero]
              exact truncEps_sq_zero_2 r
            rw [← tr2.mul_assoc, hsq, r_zero_mul]
      obtain ⟨sec, hsec⟩ := section_of_nilpotent tr2 k (truncEps r 2) heps_k
      refine ⟨sec, hsec, ?_⟩
      intro heq
      rw [hsec, hzero] at heq
      have h1 := congrFun heq ⟨1, by decide⟩
      simp [truncEps, truncZero] at h1
      exact hne h1
    · intro trk htrk ⟨sec, hf0, hf1⟩
      have hpow0 := (section_classification trk k sec).2.2.2.2
      have hlead := (trunc_pow_shift_leading r k hk trk htrk (sec.w 0) hf0 hf1 k (Nat.le_refl k)).2
      rw [hpow0, htrk.1] at hlead
      exact hne hlead.symm

end Deformations

end OMA.P_mo_122225

theorem OMA.solution : type_of% @OMA.S_mo_122225.main := by
  refine ⟨OMA.P_mo_122225.part1_line_cohomology,
          OMA.P_mo_122225.part1_adjunction,
          OMA.P_mo_122225.part1_split_cy3,
          OMA.P_mo_122225.part1_examples,
          ?_, ?_, ?_, ?_⟩
  · intro R r k hk
    exact ⟨OMA.P_mo_122225.piPlus0_on_hypersurface r k,
           OMA.P_mo_122225.piPlusInf_on_hypersurface r k,
           OMA.P_mo_122225.piMinus0_on_hypersurface r k,
           OMA.P_mo_122225.piMinusInf_on_hypersurface r k,
           OMA.P_mo_122225.gluing_plus_minus_0 r k,
           OMA.P_mo_122225.gluing_plus_minus_inf r k,
           OMA.P_mo_122225.zero_fiber_charts r k hk,
           OMA.P_mo_122225.preimage_u_unit r k,
           OMA.P_mo_122225.preimage_v_unit r k,
           OMA.P_mo_122225.flop_map_properties r k⟩
  · intro R r
    exact ⟨OMA.P_mo_122225.part3_k1_atiyah r,
           OMA.P_mo_122225.part3_k_ge2_not_atiyah r⟩
  · intro R r k hk
    exact ⟨OMA.P_mo_122225.section_classification r k,
           OMA.P_mo_122225.section_of_nilpotent r k,
           OMA.P_mo_122225.reduced_rigidity r k hk⟩
  · intro R r
    exact ⟨fun m => ⟨OMA.P_mo_122225.mkTruncPolyRing r m, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩,
           OMA.P_mo_122225.part4c_trunc_separation r⟩
