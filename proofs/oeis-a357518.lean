import OMAStatements.S_oeis_a357518


namespace OMA.S_oeis_a357518_Proof

open OMA.S_oeis_a357518
open scoped BigOperators

private def stepZ (n : ℤ) : ℤ := 2 * (n / 3) + (n % 3) / 2

private def tmplZ : Nat → ℤ → Option Bool
  | 0, _ => none
  | k + 1, n =>
    if n % 3 = 0 then some true
    else (tmplZ k (stepZ n)).map (!·)

private lemma qC (n : Nat) :
    stepZ (n : ℤ) = ((2 * (n / 3) + (n % 3) / 2 : Nat) : ℤ) := by
  unfold stepZ
  push_cast
  omega

private lemma qt : ∀ (k n : Nat) (b : Bool), tmplZ k n = some b → word n = b
  | 0, _, _, h => by simp [tmplZ] at h
  | k + 1, n, b, h => by
    rw [tmplZ] at h
    rw [word]
    have hmod : (n : ℤ) % 3 = 0 ↔ n % 3 = 0 := by omega
    by_cases hn : n % 3 = 0
    · have hn' : (n : ℤ) % 3 = 0 := hmod.mpr hn
      rw [if_pos hn'] at h
      rw [dif_pos hn]
      exact Option.some.inj h
    · have hn' : (n : ℤ) % 3 ≠ 0 := mt hmod.mp hn
      rw [if_neg hn', qC] at h
      rw [dif_neg hn]
      cases h' : tmplZ k ((2 * (n / 3) + (n % 3) / 2 : Nat) : ℤ) with
      | none => rw [h'] at h; simp at h
      | some c =>
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [qt k _ c h', h]

private lemma qz : ∀ (k : Nat) (n : ℤ) (b : Bool),
    tmplZ k n = some b → tmplZ (k + 1) n = some b
  | 0, _, _, h => by simp [tmplZ] at h
  | k + 1, n, b, h => by
    unfold tmplZ at h ⊢
    by_cases hn : n % 3 = 0
    · simpa [hn] using h
    · simp only [hn, ↓reduceIte] at h ⊢
      cases h' : tmplZ k (stepZ n) with
      | none => simp [h'] at h
      | some c =>
        simp [h'] at h
        rw [qz k (stepZ n) c h']
        simp [h]

private lemma qq (n m : ℤ) : stepZ (n + 3 * m) = stepZ n + 2 * m := by
  unfold stepZ
  omega

private lemma q9 : ∀ (k : Nat) (n : ℤ),
    tmplZ k (n + (3 : ℤ) ^ k) = tmplZ k n
  | 0, _ => rfl
  | k + 1, n => by
    unfold tmplZ
    have hpow : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
    have hmod : (n + (3 : ℤ) ^ (k + 1)) % 3 = n % 3 := by omega
    rw [hmod]
    by_cases hn : n % 3 = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      rw [hpow, qq]
      have h2 : stepZ n + 2 * (3 : ℤ) ^ k = (stepZ n + (3 : ℤ) ^ k) + (3 : ℤ) ^ k := by ring
      rw [h2, q9 k, q9 k]

private lemma qE (k : Nat) (n q : ℤ) :
    tmplZ k (n + q * (3 : ℤ) ^ k) = tmplZ k n := by
  induction q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h : n + ((i : ℤ) + 1) * (3 : ℤ) ^ k = (n + (i : ℤ) * (3 : ℤ) ^ k) + (3 : ℤ) ^ k := by ring
    rw [h, q9, ih]
  | pred i ih =>
    have h : n + (-(i : ℤ) - 1) * (3 : ℤ) ^ k + (3 : ℤ) ^ k = n + (-(i : ℤ)) * (3 : ℤ) ^ k := by ring
    rw [← q9 k (n + (-(i : ℤ) - 1) * (3 : ℤ) ^ k), h, ih]

private lemma qF (n : ℤ) (hn : n % 3 ≠ 0) : stepZ (-3 - n) = -3 - stepZ n := by
  unfold stepZ
  omega

private lemma qD : ∀ (k : Nat) (n : ℤ), tmplZ k (-3 - n) = tmplZ k n
  | 0, _ => rfl
  | k + 1, n => by
    unfold tmplZ
    have hmod : (-3 - n) % 3 = 0 ↔ n % 3 = 0 := by omega
    by_cases hn : n % 3 = 0
    · simp [hn, hmod.mpr hn]
    · have hn' : (-3 - n) % 3 ≠ 0 := mt hmod.mp hn
      simp only [hn, hn', ↓reduceIte]
      rw [qF n hn, qD k]

private lemma qi (M : Nat) (f : Nat → Nat) :
    ∑ j ∈ Finset.range (3 * M), f j =
      ∑ q ∈ Finset.range M, (f (3 * q) + f (3 * q + 1) + f (3 * q + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : 3 * (M + 1) = 3 * M + 3 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
    omega

private lemma qu (M : Nat) (f : Nat → Nat) :
    ∑ j ∈ Finset.range (2 * M), f j =
      ∑ q ∈ Finset.range M, (f (2 * q) + f (2 * q + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : 2 * (M + 1) = 2 * M + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

private lemma qy : ∀ k : Nat,
    (∑ j ∈ Finset.range (3 ^ k), if tmplZ k j = none then 1 else 0) = 2 ^ k
  | 0 => by simp [tmplZ]
  | k + 1 => by
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    rw [hpow, qi]
    have hterm : ∀ q : Nat,
        (if tmplZ (k + 1) ((3 * q : Nat) : ℤ) = none then 1 else 0) +
        (if tmplZ (k + 1) ((3 * q + 1 : Nat) : ℤ) = none then 1 else 0) +
        (if tmplZ (k + 1) ((3 * q + 2 : Nat) : ℤ) = none then 1 else 0) =
        (if tmplZ k ((2 * q : Nat) : ℤ) = none then 1 else 0) +
        (if tmplZ k ((2 * q + 1 : Nat) : ℤ) = none then 1 else 0) := by
      intro q
      have h0 : tmplZ (k + 1) ((3 * q : Nat) : ℤ) = some true := by
        rw [tmplZ, if_pos (by omega)]
      have h1 : tmplZ (k + 1) ((3 * q + 1 : Nat) : ℤ) =
          (tmplZ k ((2 * q : Nat) : ℤ)).map (!·) := by
        have hm : ((3 * q + 1 : Nat) : ℤ) % 3 ≠ 0 := by omega
        have hs : stepZ ((3 * q + 1 : Nat) : ℤ) = ((2 * q : Nat) : ℤ) := by
          unfold stepZ; omega
        rw [tmplZ, if_neg hm, hs]
      have h2 : tmplZ (k + 1) ((3 * q + 2 : Nat) : ℤ) =
          (tmplZ k ((2 * q + 1 : Nat) : ℤ)).map (!·) := by
        have hm : ((3 * q + 2 : Nat) : ℤ) % 3 ≠ 0 := by omega
        have hs : stepZ ((3 * q + 2 : Nat) : ℤ) = ((2 * q + 1 : Nat) : ℤ) := by
          unfold stepZ; omega
        rw [tmplZ, if_neg hm, hs]
      rw [h0, h1, h2]
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Option.map_eq_none_iff]
    simp_rw [hterm]
    rw [← qu (3 ^ k) (fun j : Nat => if tmplZ k (j : ℤ) = none then 1 else 0),
        two_mul, Finset.sum_range_add]
    have hshift : ∀ j : Nat, tmplZ k ((3 ^ k + j : Nat) : ℤ) = tmplZ k (j : ℤ) := by
      intro j
      have hcast : ((3 ^ k + j : Nat) : ℤ) = (j : ℤ) + (3 : ℤ) ^ k := by push_cast; ring
      rw [hcast, q9]
    simp_rw [hshift]
    rw [qy k]
    ring

private def q0 (k : Nat) : List Bool → ℤ → Bool
  | [], _ => true
  | x :: xs, i => decide (tmplZ k i = some x) && q0 k xs (i + 1)

private def q1 (k : Nat) : Nat → ℤ → Bool
  | 0, _ => false
  | L + 1, i => decide (tmplZ k i = none) || q1 k L (i + 1)

private lemma qd (k : Nat) : ∀ (w : List Bool) (i : Nat),
    q0 k w i = true → occurs w i = true
  | [], _, _ => rfl
  | x :: xs, i, h => by
    simp only [q0, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [occurs, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨qt k i x h.1, ?_⟩
    have hcast : ((i : ℤ) + 1) = ((i + 1 : Nat) : ℤ) := by push_cast; ring
    rw [hcast] at h
    exact qd k xs (i + 1) h.2

private lemma q6 (k : Nat) : ∀ (w : List Bool) (i : Nat),
    occurs w i = true →
      q0 k w i = true ∨ q1 k w.length i = true
  | [], _, _ => Or.inl rfl
  | x :: xs, i, h => by
    simp only [occurs, Bool.and_eq_true, decide_eq_true_eq] at h
    have hcast : ((i : ℤ) + 1) = ((i + 1 : Nat) : ℤ) := by push_cast; ring
    cases hti : tmplZ k i with
    | none =>
      right
      simp [q1, hti]
    | some b =>
      have hbx : b = x := by
        have := qt k i b hti
        rw [h.1] at this
        exact this.symm
      subst hbx
      rcases q6 k xs (i + 1) h.2 with h1 | h2
      · left
        rw [q0]
        simp only [hti, decide_true, Bool.true_and]
        rw [hcast]
        exact h1
      · right
        simp only [List.length_cons, q1, Bool.or_eq_true]
        right
        rw [hcast]
        exact h2

private lemma qn (k : Nat) : ∀ (w : List Bool) (i : ℤ),
    q0 k w i = true → q0 (k + 1) w i = true
  | [], _, _ => rfl
  | x :: xs, i, h => by
    simp only [q0, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨qz k i x h.1, qn k xs (i + 1) h.2⟩

private lemma q8 (k : Nat) : ∀ (w : List Bool) (i : ℤ),
    q0 k w (i + (3 : ℤ) ^ k) = q0 k w i
  | [], _ => rfl
  | x :: xs, i => by
    simp only [q0, q9]
    have h : i + (3 : ℤ) ^ k + 1 = (i + 1) + (3 : ℤ) ^ k := by ring
    rw [h, q8 k xs (i + 1)]

private lemma qb (k : Nat) : ∀ (L : Nat) (i : ℤ),
    q1 k L (i + (3 : ℤ) ^ k) = q1 k L i
  | 0, _ => rfl
  | L + 1, i => by
    simp only [q1, q9]
    have h : i + (3 : ℤ) ^ k + 1 = (i + 1) + (3 : ℤ) ^ k := by ring
    rw [h, qb k L (i + 1)]

private lemma ql (k : Nat) : ∀ (u v : List Bool) (i : ℤ),
    q0 k (u ++ v) i = (q0 k u i && q0 k v (i + u.length))
  | [], v, i => by simp [q0]
  | x :: xs, v, i => by
    simp only [List.cons_append, q0, List.length_cons, Bool.and_assoc]
    rw [ql k xs v (i + 1)]
    have h : i + 1 + (xs.length : ℤ) = i + ((xs.length + 1 : Nat) : ℤ) := by push_cast; ring
    rw [h]

private lemma qk (k : Nat) : ∀ (w : List Bool) (i : ℤ),
    q0 k w.reverse i = q0 k w (-3 - i - (w.length : ℤ) + 1)
  | [], _ => rfl
  | x :: xs, i => by
    rw [List.reverse_cons, ql, qk k xs i]
    simp only [List.length_reverse, q0, Bool.and_true, List.length_cons]
    rw [Bool.and_comm]
    have h1 : tmplZ k (i + (xs.length : ℤ)) = tmplZ k (-3 - i - ((xs.length + 1 : Nat) : ℤ) + 1) := by
      rw [← qD k (i + (xs.length : ℤ))]
      congr 1; push_cast; ring
    have h2 : -3 - i - (xs.length : ℤ) + 1 = -3 - i - ((xs.length + 1 : Nat) : ℤ) + 1 + 1 := by
      push_cast; ring
    rw [h1, h2]

private lemma qg (P : Nat) (f : ℤ → Nat)
    (hf : ∀ n, f (n + (P : ℤ)) = f n) (n q : ℤ) :
    f (n + q * (P : ℤ)) = f n := by
  induction q using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h : n + ((i : ℤ) + 1) * (P : ℤ) = (n + (i : ℤ) * (P : ℤ)) + (P : ℤ) := by ring
    rw [h, hf, ih]
  | pred i ih =>
    have h : n + (-(i : ℤ) - 1) * (P : ℤ) + (P : ℤ) = n + (-(i : ℤ)) * (P : ℤ) := by ring
    rw [← hf (n + (-(i : ℤ) - 1) * (P : ℤ)), h, ih]

private lemma qr (P : Nat) [NeZero P] (f : ℤ → Nat)
    (hf : ∀ n, f (n + (P : ℤ)) = f n) (x y : ℤ) (hxy : (x : ZMod P) = (y : ZMod P)) :
    f x = f y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
  rcases hxy with ⟨q, hq⟩
  have h : y = x + q * (P : ℤ) := by linarith
  rw [h, qg P f hf]

private lemma q5 (P : Nat) [NeZero P] (f : ℤ → Nat)
    (hf : ∀ n, f (n + (P : ℤ)) = f n) (a b : ℤ) (ha : IsUnit (a : ZMod P)) :
    ∑ j ∈ Finset.range P, f (a * (j : ℤ) + b) = ∑ j ∈ Finset.range P, f (j : ℤ) := by
  let g : ZMod P → Nat := fun z => f (z.val : ℤ)
  have hg : ∀ n : ℤ, f n = g (n : ZMod P) := by
    intro n
    apply qr P f hf
    simp
  have hsum : ∀ (c d : ℤ),
      ∑ j ∈ Finset.range P, f (c * (j : ℤ) + d) =
        ∑ z : ZMod P, g ((c : ZMod P) * z + (d : ZMod P)) := by
    intro c d
    let e0 : Fin P ≃ ZMod P :=
      { toFun := fun j => (j.1 : ZMod P)
        invFun := fun z => ⟨z.val, z.val_lt⟩
        left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.2)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    rw [← Fin.sum_univ_eq_sum_range (fun j => f (c * (j : ℤ) + d))]
    refine Fintype.sum_equiv e0 _ _ ?_
    intro j
    rw [hg]
    congr 1
    simp [e0]
  have hsum0 : ∑ j ∈ Finset.range P, f (j : ℤ) = ∑ z : ZMod P, g z := by
    simpa using hsum 1 0
  rw [hsum a b, hsum0]
  rcases ha with ⟨u, hu⟩
  let e : ZMod P ≃ ZMod P := (Units.mulLeft u).trans (Equiv.addRight (b : ZMod P))
  refine Fintype.sum_equiv e _ _ ?_
  intro z
  simp [e, ← hu]

private lemma q3 (P : Nat) (f : ℤ → Nat)
    (hf : ∀ n, f (n + (P : ℤ)) = f n) (a b : ℤ) :
    ∀ q : Nat,
      ∑ j ∈ Finset.range (q * P), f (a * (j : ℤ) + b) =
        q * ∑ j ∈ Finset.range P, f (a * (j : ℤ) + b)
  | 0 => by simp
  | q + 1 => by
    rw [Nat.add_mul, one_mul, Finset.sum_range_add, q3 P f hf a b q]
    have hshift : ∀ j : Nat,
        f (a * ((q * P + j : Nat) : ℤ) + b) = f (a * (j : ℤ) + b) := by
      intro j
      have h : a * ((q * P + j : Nat) : ℤ) + b =
          (a * (j : ℤ) + b) + (a * (q : ℤ)) * (P : ℤ) := by push_cast; ring
      rw [h, qg P f hf]
    simp_rw [hshift]
    ring

private def q2 (k : Nat) (w : List Bool) : Nat :=
  ∑ j ∈ Finset.range (3 ^ k), if q0 k w j then 1 else 0

private def qp (k : Nat) (L : Nat) : Nat :=
  ∑ j ∈ Finset.range (3 ^ k), if q1 k L j then 1 else 0

private lemma qe (k : Nat) : NeZero (3 ^ k) := ⟨by positivity⟩

private lemma qB (k : Nat) (w : List Bool) :
    q2 k w.reverse = q2 k w := by
  have : NeZero (3 ^ k) := qe k
  unfold q2
  simp_rw [qk]
  have hf : ∀ n : ℤ, (if q0 k w (n + ((3 ^ k : Nat) : ℤ)) then 1 else 0) =
      (if q0 k w n then 1 else 0) := by
    intro n
    have h : ((3 ^ k : Nat) : ℤ) = (3 : ℤ) ^ k := by push_cast; rfl
    rw [h, q8]
  have heq : ∀ j : Nat,
      -3 - (j : ℤ) - (w.length : ℤ) + 1 = (-1 : ℤ) * (j : ℤ) + (-2 - (w.length : ℤ)) := by
    intro j; ring
  simp_rw [heq]
  exact q5 (3 ^ k) (fun n => if q0 k w n then 1 else 0) hf
    (-1) (-2 - (w.length : ℤ)) (by simp)

private lemma qx (k : Nat) : ∀ L : Nat, qp k L ≤ L * 2 ^ k
  | 0 => by simp [qp, q1]
  | L + 1 => by
    have : NeZero (3 ^ k) := qe k
    unfold qp
    have hstep : ∀ j : Nat,
        (if q1 k (L + 1) (j : ℤ) then 1 else 0) ≤
          (if tmplZ k (j : ℤ) = none then 1 else 0) +
          (if q1 k L ((j : ℤ) + 1) then 1 else 0) := by
      intro j
      simp only [q1]
      by_cases h1 : tmplZ k (j : ℤ) = none <;>
        by_cases h2 : q1 k L ((j : ℤ) + 1) = true <;>
        simp [h1, h2]
    calc ∑ j ∈ Finset.range (3 ^ k), (if q1 k (L + 1) (j : ℤ) then 1 else 0)
        ≤ ∑ j ∈ Finset.range (3 ^ k),
            ((if tmplZ k (j : ℤ) = none then 1 else 0) +
             (if q1 k L ((j : ℤ) + 1) then 1 else 0)) :=
          Finset.sum_le_sum fun j _ => hstep j
      _ = (∑ j ∈ Finset.range (3 ^ k), if tmplZ k (j : ℤ) = none then 1 else 0) +
          (∑ j ∈ Finset.range (3 ^ k), if q1 k L ((j : ℤ) + 1) then 1 else 0) :=
          Finset.sum_add_distrib
      _ = 2 ^ k + qp k L := by
          rw [qy k]
          congr 1
          have hf : ∀ n : ℤ, (if q1 k L (n + ((3 ^ k : Nat) : ℤ)) then 1 else 0) =
              (if q1 k L n then 1 else 0) := by
            intro n
            have h : ((3 ^ k : Nat) : ℤ) = (3 : ℤ) ^ k := by push_cast; rfl
            rw [h, qb]
          have h1 : ∀ j : Nat, (j : ℤ) + 1 = (1 : ℤ) * (j : ℤ) + 1 := fun j => by ring
          simp_rw [h1]
          exact q5 (3 ^ k)
            (fun n => if q1 k L n then 1 else 0) hf 1 1 (by simp)
      _ ≤ 2 ^ k + L * 2 ^ k := by gcongr; exact qx k L
      _ = (L + 1) * 2 ^ k := by ring

private lemma qj (k : Nat) (w : List Bool) : q2 k w ≤ 3 ^ k := by
  calc q2 k w
      ≤ ∑ _j ∈ Finset.range (3 ^ k), 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    _ = 3 ^ k := by simp

private lemma qA (k : Nat) (w : List Bool) :
    3 * q2 k w ≤ q2 (k + 1) w := by
  have : NeZero (3 ^ k) := qe k
  unfold q2
  have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  rw [hpow]
  have hf : ∀ n : ℤ, (if q0 k w (n + ((3 ^ k : Nat) : ℤ)) then 1 else 0) =
      (if q0 k w n then 1 else 0) := by
    intro n
    have h : ((3 ^ k : Nat) : ℤ) = (3 : ℤ) ^ k := by push_cast; rfl
    rw [h, q8]
  have hblocks := q3 (3 ^ k)
    (fun n => if q0 k w n then 1 else 0) hf 1 0 3
  simp only [one_mul, add_zero] at hblocks
  rw [← hblocks]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : q0 k w (j : ℤ) = true
  · simp [h, qn k w (j : ℤ) h]
  · simp [h]

private lemma qv (w : List Bool) :
    Monotone (fun k : Nat => (q2 k w : ℝ) / (3 : ℝ) ^ k) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h := qA k w
  have hR : (3 : ℝ) * (q2 k w : ℝ) ≤ (q2 (k + 1) w : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (q2 k w : ℝ) * (3 : ℝ) ^ (k + 1)
      = ((3 : ℝ) * (q2 k w : ℝ)) * (3 : ℝ) ^ k := by ring
    _ ≤ (q2 (k + 1) w : ℝ) * (3 : ℝ) ^ k := by gcongr

private lemma qs (k d : Nat) (w : List Bool) :
    q2 (k + d) w ≤ 3 ^ d * (q2 k w + qp k w.length) := by
  have hpow : 3 ^ (k + d) = 3 ^ d * 3 ^ k := by rw [pow_add, mul_comm]
  unfold q2 qp
  rw [hpow]
  have hpoint : ∀ j : Nat,
      (if q0 (k + d) w (j : ℤ) then 1 else 0) ≤
        (if q0 k w (j : ℤ) then 1 else 0) +
        (if q1 k w.length (j : ℤ) then 1 else 0) := by
    intro j
    by_cases h1 : q0 (k + d) w (j : ℤ) = true
    · have hocc := qd (k + d) w j h1
      rcases q6 k w j hocc with ha | hb
      · simp [h1, ha]
      · simp [h1, hb]
    · simp [h1]
  have hf1 : ∀ n : ℤ, (if q0 k w (n + ((3 ^ k : Nat) : ℤ)) then 1 else 0) =
      (if q0 k w n then 1 else 0) := by
    intro n
    have h : ((3 ^ k : Nat) : ℤ) = (3 : ℤ) ^ k := by push_cast; rfl
    rw [h, q8]
  have hf2 : ∀ n : ℤ, (if q1 k w.length (n + ((3 ^ k : Nat) : ℤ)) then 1 else 0) =
      (if q1 k w.length n then 1 else 0) := by
    intro n
    have h : ((3 ^ k : Nat) : ℤ) = (3 : ℤ) ^ k := by push_cast; rfl
    rw [h, qb]
  have hb1 := q3 (3 ^ k)
    (fun n => if q0 k w n then 1 else 0) hf1 1 0 (3 ^ d)
  have hb2 := q3 (3 ^ k)
    (fun n => if q1 k w.length n then 1 else 0) hf2 1 0 (3 ^ d)
  simp only [one_mul, add_zero] at hb1 hb2
  calc ∑ j ∈ Finset.range (3 ^ d * 3 ^ k), (if q0 (k + d) w (j : ℤ) then 1 else 0)
      ≤ ∑ j ∈ Finset.range (3 ^ d * 3 ^ k),
          ((if q0 k w (j : ℤ) then 1 else 0) +
           (if q1 k w.length (j : ℤ) then 1 else 0)) :=
        Finset.sum_le_sum fun j _ => hpoint j
    _ = (∑ j ∈ Finset.range (3 ^ d * 3 ^ k), if q0 k w (j : ℤ) then 1 else 0) +
        (∑ j ∈ Finset.range (3 ^ d * 3 ^ k), if q1 k w.length (j : ℤ) then 1 else 0) :=
        Finset.sum_add_distrib
    _ = 3 ^ d * (∑ j ∈ Finset.range (3 ^ k), if q0 k w (j : ℤ) then 1 else 0) +
        3 ^ d * (∑ j ∈ Finset.range (3 ^ k), if q1 k w.length (j : ℤ) then 1 else 0) := by
        rw [hb1, hb2]
    _ = 3 ^ d * ((∑ j ∈ Finset.range (3 ^ k), if q0 k w (j : ℤ) then 1 else 0) +
                 (∑ j ∈ Finset.range (3 ^ k), if q1 k w.length (j : ℤ) then 1 else 0)) := by
        ring

private noncomputable def μ (w : List Bool) : ℝ :=
  ⨆ k : Nat, (q2 k w : ℝ) / (3 : ℝ) ^ k

private lemma qo (w : List Bool) :
    BddAbove (Set.range fun k : Nat => (q2 k w : ℝ) / (3 : ℝ) ^ k) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast qj k w

private lemma cCount_ratio_le_μ (k : Nat) (w : List Bool) :
    (q2 k w : ℝ) / (3 : ℝ) ^ k ≤ μ w :=
  le_ciSup (qo w) k

private lemma μ_le_cCount_ratio_add (k : Nat) (w : List Bool) :
    μ w ≤ (q2 k w : ℝ) / (3 : ℝ) ^ k + (w.length : ℝ) * ((2 : ℝ) / 3) ^ k := by
  refine ciSup_le fun k' => ?_
  by_cases hle : k' ≤ k
  · calc (q2 k' w : ℝ) / (3 : ℝ) ^ k'
        ≤ (q2 k w : ℝ) / (3 : ℝ) ^ k := qv w hle
      _ ≤ (q2 k w : ℝ) / (3 : ℝ) ^ k + (w.length : ℝ) * ((2 : ℝ) / 3) ^ k := by
          linarith [show (0 : ℝ) ≤ (w.length : ℝ) * ((2 : ℝ) / 3) ^ k by positivity]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
    have h1 : q2 (k + d) w ≤ 3 ^ d * (q2 k w + w.length * 2 ^ k) :=
      (qs k d w).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (qx k w.length) _))
    have h1R : (q2 (k + d) w : ℝ) ≤
        (3 : ℝ) ^ d * ((q2 k w : ℝ) + (w.length : ℝ) * (2 : ℝ) ^ k) := by
      exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    calc (q2 (k + d) w : ℝ)
        ≤ (3 : ℝ) ^ d * ((q2 k w : ℝ) + (w.length : ℝ) * (2 : ℝ) ^ k) := h1R
      _ = ((q2 k w : ℝ) / (3 : ℝ) ^ k + (w.length : ℝ) * ((2 : ℝ) / 3) ^ k) * (3 : ℝ) ^ (k + d) := by
          rw [pow_add, div_pow]
          field_simp

private lemma μ_reverse (w : List Bool) : μ w.reverse = μ w := by
  unfold μ
  simp_rw [qB]

private def qa (m r : Nat) (w : List Bool) (N : Nat) : Nat :=
  ∑ j ∈ Finset.range N, if occurs w (m * j + r) then 1 else 0

private lemma qw (m r k N : Nat) (hm : Nat.Coprime m 3) (w : List Bool) :
    (N / 3 ^ k) * q2 k w ≤ qa m r w N ∧
    qa m r w N ≤ (N / 3 ^ k) * (q2 k w + w.length * 2 ^ k) + 3 ^ k := by
  have : NeZero (3 ^ k) := qe k
  set P := 3 ^ k
  set q := N / P
  set rem := N % P
  have hN : N = q * P + rem := (Nat.div_add_mod N P).symm.trans (by ring)
  have hrem : rem < P := Nat.mod_lt N (by positivity)
  have hu : IsUnit ((m : ℤ) : ZMod P) := by
    have hcop : Nat.Coprime m P := hm.pow_right k
    have h1 : IsUnit ((m : Nat) : ZMod P) := (ZMod.isUnit_iff_coprime m P).mpr hcop
    simpa using h1
  have hf1 : ∀ n : ℤ, (if q0 k w (n + (P : ℤ)) then 1 else 0) =
      (if q0 k w n then 1 else 0) := by
    intro n
    have h : (P : ℤ) = (3 : ℤ) ^ k := by simp [P]
    rw [h, q8]
  have hf2 : ∀ n : ℤ, (if q1 k w.length (n + (P : ℤ)) then 1 else 0) =
      (if q1 k w.length n then 1 else 0) := by
    intro n
    have h : (P : ℤ) = (3 : ℤ) ^ k := by simp [P]
    rw [h, qb]
  have hsum1 : ∑ j ∈ Finset.range (q * P), (if q0 k w ((m * j + r : Nat) : ℤ) then 1 else 0) =
      q * q2 k w := by
    have hcast : ∀ j : Nat, ((m * j + r : Nat) : ℤ) = (m : ℤ) * (j : ℤ) + (r : ℤ) := by
      intro j; push_cast; ring
    simp_rw [hcast]
    rw [q3 P (fun n => if q0 k w n then 1 else 0) hf1 m r q,
        q5 P (fun n => if q0 k w n then 1 else 0) hf1 m r hu]
    rfl
  have hsum2 : ∑ j ∈ Finset.range (q * P), (if q1 k w.length ((m * j + r : Nat) : ℤ) then 1 else 0) =
      q * qp k w.length := by
    have hcast : ∀ j : Nat, ((m * j + r : Nat) : ℤ) = (m : ℤ) * (j : ℤ) + (r : ℤ) := by
      intro j; push_cast; ring
    simp_rw [hcast]
    rw [q3 P (fun n => if q1 k w.length n then 1 else 0) hf2 m r q,
        q5 P (fun n => if q1 k w.length n then 1 else 0) hf2 m r hu]
    rfl
  unfold qa
  rw [hN, Finset.sum_range_add]
  constructor
  · calc q * q2 k w
        = ∑ j ∈ Finset.range (q * P), (if q0 k w ((m * j + r : Nat) : ℤ) then 1 else 0) :=
          hsum1.symm
      _ ≤ ∑ j ∈ Finset.range (q * P), (if occurs w (m * j + r) then 1 else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h : q0 k w ((m * j + r : Nat) : ℤ) = true
          · rw [if_pos h, if_pos (qd k w (m * j + r) h)]
          · rw [if_neg h]; exact Nat.zero_le _
      _ ≤ (∑ j ∈ Finset.range (q * P), if occurs w (m * j + r) then 1 else 0) +
          (∑ j ∈ Finset.range rem, if occurs w (m * (q * P + j) + r) then 1 else 0) :=
          Nat.le_add_right _ _
  · have hhead : ∑ j ∈ Finset.range (q * P), (if occurs w (m * j + r) then 1 else 0) ≤
        q * (q2 k w + w.length * 2 ^ k) := by
      calc ∑ j ∈ Finset.range (q * P), (if occurs w (m * j + r) then 1 else 0)
          ≤ ∑ j ∈ Finset.range (q * P),
              ((if q0 k w ((m * j + r : Nat) : ℤ) then 1 else 0) +
               (if q1 k w.length ((m * j + r : Nat) : ℤ) then 1 else 0)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases h : occurs w (m * j + r) = true
            · rw [if_pos h]
              rcases q6 k w (m * j + r) h with ha | hb
              · rw [if_pos ha]; omega
              · rw [if_pos hb]; omega
            · rw [if_neg h]; exact Nat.zero_le _
        _ = (∑ j ∈ Finset.range (q * P), if q0 k w ((m * j + r : Nat) : ℤ) then 1 else 0) +
            (∑ j ∈ Finset.range (q * P), if q1 k w.length ((m * j + r : Nat) : ℤ) then 1 else 0) :=
            Finset.sum_add_distrib
        _ = q * q2 k w + q * qp k w.length := by rw [hsum1, hsum2]
        _ ≤ q * q2 k w + q * (w.length * 2 ^ k) := by
            gcongr; exact qx k w.length
        _ = q * (q2 k w + w.length * 2 ^ k) := by ring
    have htail : ∑ j ∈ Finset.range rem, (if occurs w (m * (q * P + j) + r) then 1 else 0) ≤ P := by
      calc ∑ j ∈ Finset.range rem, (if occurs w (m * (q * P + j) + r) then 1 else 0)
          ≤ ∑ _j ∈ Finset.range rem, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
        _ = rem := by simp
        _ ≤ P := le_of_lt hrem
    exact Nat.add_le_add hhead htail

private lemma qm (m r : Nat) (hm : Nat.Coprime m 3) (w : List Bool) :
    Filter.Tendsto (fun N : Nat => (qa m r w N : ℝ) / N) Filter.atTop (nhds (μ w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Filter.Tendsto (fun k : Nat => (w.length : ℝ) * ((2 : ℝ) / 3) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 : ℝ) / 3 < 1)).const_mul (w.length : ℝ)
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨k, hk⟩ := hlim (ε / 2) (by linarith)
  have hk_err : (w.length : ℝ) * ((2 : ℝ) / 3) ^ k < ε / 2 := by
    have := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  set P : Nat := 3 ^ k
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (P : ℝ)) / ε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  have hPN : (P : ℝ) / (N : ℝ) < ε / 2 := by
    have hN0' : (2 * (P : ℝ)) / ε < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hN0'
    linarith
  obtain ⟨hlo, hhi⟩ := qw m r k N hm w
  have hloR : ((N / P : Nat) : ℝ) * (q2 k w : ℝ) ≤ (qa m r w N : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (qa m r w N : ℝ) ≤
      ((N / P : Nat) : ℝ) * ((q2 k w : ℝ) + (w.length : ℝ) * (2 : ℝ) ^ k) + (P : ℝ) := by
    exact_mod_cast hhi
  have hqP_le : ((N / P : Nat) : ℝ) * (P : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N P
  have hN_le_qP : (N : ℝ) ≤ ((N / P : Nat) : ℝ) * (P : ℝ) + (P : ℝ) := by
    have h1 : N < (N / P + 1) * P := by
      have := Nat.div_add_mod N P
      have := Nat.mod_lt N (show 0 < P by positivity)
      nlinarith
    have h1R : (N : ℝ) < (((N / P : Nat) : ℝ) + 1) * (P : ℝ) := by exact_mod_cast h1
    linarith
  have hc_le_P : (q2 k w : ℝ) ≤ (P : ℝ) := by exact_mod_cast qj k w
  have hμ_lo : (q2 k w : ℝ) / (P : ℝ) ≤ μ w := by
    simpa [P] using cCount_ratio_le_μ k w
  have hμ_hi : μ w ≤ (q2 k w : ℝ) / (P : ℝ) + (w.length : ℝ) * ((2 : ℝ) / 3) ^ k := by
    simpa [P] using μ_le_cCount_ratio_add k w
  have hpow_div : (w.length : ℝ) * (2 : ℝ) ^ k / (P : ℝ) = (w.length : ℝ) * ((2 : ℝ) / 3) ^ k := by
    simp [P, div_pow]; ring
  have h_lower : (q2 k w : ℝ) / (P : ℝ) - (P : ℝ) / (N : ℝ) ≤ (qa m r w N : ℝ) / (N : ℝ) := by
    have h1 : ((N : ℝ) - (P : ℝ)) * (q2 k w : ℝ) ≤ ((N / P : Nat) : ℝ) * (P : ℝ) * (q2 k w : ℝ) := by
      gcongr; linarith
    have h2 : (q2 k w : ℝ) * (N : ℝ) - (P : ℝ) * (P : ℝ) ≤ ((N : ℝ) - (P : ℝ)) * (q2 k w : ℝ) := by
      nlinarith
    have h3 : ((N / P : Nat) : ℝ) * (P : ℝ) * (q2 k w : ℝ) ≤ (qa m r w N : ℝ) * (P : ℝ) := by
      nlinarith
    have h4 : (q2 k w : ℝ) * (N : ℝ) - (P : ℝ) * (P : ℝ) ≤ (qa m r w N : ℝ) * (P : ℝ) := by
      linarith
    rw [div_sub_div _ _ (ne_of_gt hPpos) (ne_of_gt hNpos), div_le_div_iff₀ (by positivity) hNpos]
    nlinarith
  have h_upper : (qa m r w N : ℝ) / (N : ℝ) ≤
      (q2 k w : ℝ) / (P : ℝ) + (w.length : ℝ) * ((2 : ℝ) / 3) ^ k + (P : ℝ) / (N : ℝ) := by
    rw [div_le_iff₀ hNpos]
    calc (qa m r w N : ℝ)
        ≤ ((N / P : Nat) : ℝ) * ((q2 k w : ℝ) + (w.length : ℝ) * (2 : ℝ) ^ k) + (P : ℝ) := hhiR
      _ = (((N / P : Nat) : ℝ) * (P : ℝ)) * (((q2 k w : ℝ) + (w.length : ℝ) * (2 : ℝ) ^ k) / (P : ℝ)) + (P : ℝ) := by
          field_simp
      _ ≤ (N : ℝ) * (((q2 k w : ℝ) + (w.length : ℝ) * (2 : ℝ) ^ k) / (P : ℝ)) + (P : ℝ) := by
          gcongr
      _ = ((q2 k w : ℝ) / (P : ℝ) + (w.length : ℝ) * ((2 : ℝ) / 3) ^ k + (P : ℝ) / (N : ℝ)) * (N : ℝ) := by
          rw [add_div, hpow_div]; field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma frequency_μ (w : List Bool) : frequency w (μ w) := by
  have h := qm 1 0 (by decide) w
  simpa [frequency, occurrences, qa] using h

private def q4 : Nat → List Bool → Option (List Bool)
  | _, [] => some []
  | r, b :: ws =>
    if r % 3 = 0 then
      if b then q4 (r + 1) ws else none
    else
      (q4 (r + 1) ws).map ((!b) :: ·)

private lemma qf : ∀ (w : List Bool) (r : Nat),
    q4 (r % 3) w = q4 r w
  | [], _ => rfl
  | b :: ws, r => by
    simp only [q4, Nat.mod_mod]
    have h : (r % 3 + 1) % 3 = (r + 1) % 3 := by omega
    by_cases hr : r % 3 = 0
    · rw [if_pos hr, if_pos hr]
      cases b
      · rfl
      · simp only [↓reduceIte]
        rw [← qf ws (r % 3 + 1), h, qf ws (r + 1)]
    · rw [if_neg hr, if_neg hr]
      rw [← qf ws (r % 3 + 1), h, qf ws (r + 1)]

private lemma qh : ∀ (w : List Bool) (n : Nat),
    occurs w n =
      match q4 (n % 3) w with
      | none => false
      | some u => occurs u (2 * (n / 3) + (n % 3) / 2)
  | [], _ => rfl
  | b :: ws, n => by
    simp only [occurs, q4, Nat.mod_mod]
    rw [word]
    by_cases hn : n % 3 = 0
    · rw [dif_pos hn, if_pos hn]
      cases b
      · simp
      · simp only [decide_true, Bool.true_and, ↓reduceIte]
        rw [qh ws (n + 1)]
        have h2 : 2 * ((n + 1) / 3) + ((n + 1) % 3) / 2 = 2 * (n / 3) + (n % 3) / 2 := by omega
        have h1 : (n + 1) % 3 = (n % 3 + 1) % 3 := by omega
        rw [h2, h1, qf]
    · rw [dif_neg hn, if_neg hn]
      rw [qh ws (n + 1)]
      have h2 : 2 * ((n + 1) / 3) + ((n + 1) % 3) / 2 = 2 * (n / 3) + (n % 3) / 2 + 1 := by omega
      have h1 : (n + 1) % 3 = (n % 3 + 1) % 3 := by omega
      rw [h2, h1, qf]
      cases h : q4 (n % 3 + 1) ws with
      | none => simp
      | some u =>
        simp only [Option.map_some, occurs]
        cases word (2 * (n / 3) + (n % 3) / 2) <;> cases b <;> rfl

private noncomputable def q7 : Option (List Bool) → ℝ
  | none => 0
  | some u => μ u

private lemma qc (r : Nat) (hr : r < 3) (w : List Bool) :
    Filter.Tendsto
      (fun M : Nat =>
        ((∑ k ∈ Finset.range M, if occurs w (3 * k + r) then 1 else 0 : Nat) : ℝ) / M)
      Filter.atTop (nhds (q7 (q4 r w))) := by
  have heq : ∀ k : Nat, occurs w (3 * k + r) =
      match q4 r w with
      | none => false
      | some u => occurs u (2 * k + r / 2) := by
    intro k
    rw [qh w (3 * k + r)]
    have h1 : (3 * k + r) % 3 = r := by omega
    have h2 : (3 * k + r) / 3 = k := by omega
    rw [h1, h2]
  simp_rw [heq]
  cases h : q4 r w with
  | none =>
    simp [q7]
  | some u =>
    simp only [q7]
    exact qm 2 (r / 2) (by decide) u

private lemma μ_eq_ternary (w : List Bool) :
    μ w = (q7 (q4 0 w) + q7 (q4 1 w) + q7 (q4 2 w)) / 3 := by
  have hL : Filter.Tendsto (fun M : Nat => (occurrences w (3 * M) : ℝ) / (3 * M : Nat))
      Filter.atTop (nhds (μ w)) :=
    (frequency_μ w).comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have h0 := qc 0 (by omega) w
  have h1 := qc 1 (by omega) w
  have h2 := qc 2 (by omega) w
  have hR : Filter.Tendsto
      (fun M : Nat =>
        (((∑ k ∈ Finset.range M, if occurs w (3 * k + 0) then 1 else 0 : Nat) : ℝ) / M +
         ((∑ k ∈ Finset.range M, if occurs w (3 * k + 1) then 1 else 0 : Nat) : ℝ) / M +
         ((∑ k ∈ Finset.range M, if occurs w (3 * k + 2) then 1 else 0 : Nat) : ℝ) / M) / 3)
      Filter.atTop (nhds ((q7 (q4 0 w) + q7 (q4 1 w) + q7 (q4 2 w)) / 3)) :=
    ((h0.add h1).add h2).div_const 3
  have hEq : (fun M : Nat => (occurrences w (3 * M) : ℝ) / (3 * M : Nat)) =
      (fun M : Nat =>
        (((∑ k ∈ Finset.range M, if occurs w (3 * k + 0) then 1 else 0 : Nat) : ℝ) / M +
         ((∑ k ∈ Finset.range M, if occurs w (3 * k + 1) then 1 else 0 : Nat) : ℝ) / M +
         ((∑ k ∈ Finset.range M, if occurs w (3 * k + 2) then 1 else 0 : Nat) : ℝ) / M) / 3) := by
    ext M
    unfold occurrences
    rw [qi]
    simp only [Finset.sum_add_distrib, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_zero]
    ring
  rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

private lemma μ_nil : μ [] = 1 := by
  have hL := frequency_μ []
  have hR : Filter.Tendsto (fun N : Nat => (occurrences [] N : ℝ) / N) Filter.atTop (nhds 1) := by
    have hev : ∀ᶠ N : Nat in Filter.atTop, (occurrences [] N : ℝ) / N = 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hocc : occurrences [] N = N := by simp [occurrences, occurs]
      rw [hocc]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hL hR

private lemma μ_len1 : μ [true] = 3 / 5 ∧ μ [false] = 2 / 5 := by
  have hT := μ_eq_ternary [true]
  have hF := μ_eq_ternary [false]
  simp [q4, q7, μ_nil] at hT hF
  constructor <;> linarith

private lemma μ_len2 :
    μ [false, false] = 1 / 10 ∧ μ [true, true] = 3 / 10 ∧
    μ [false, true] = 3 / 10 ∧ μ [true, false] = 3 / 10 := by
  have ⟨hT, hF⟩ := μ_len1
  have hFF := μ_eq_ternary [false, false]
  have hTT := μ_eq_ternary [true, true]
  have hFT := μ_eq_ternary [false, true]
  have hTF := μ_eq_ternary [true, false]
  simp [q4, q7] at hFF hTT hFT hTF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma μ_len3 :
    μ [false, false, false] = 0 ∧ μ [false, false, true] = 1 / 10 ∧
    μ [false, true, false] = 1 / 10 ∧ μ [false, true, true] = 1 / 5 ∧
    μ [true, false, false] = 1 / 10 ∧ μ [true, false, true] = 1 / 5 ∧
    μ [true, true, false] = 1 / 5 ∧ μ [true, true, true] = 1 / 10 := by
  have ⟨hFF, hTT, hFT, hTF⟩ := μ_len2
  have h0 := μ_eq_ternary [false, false, false]
  have h1 := μ_eq_ternary [false, false, true]
  have h2 := μ_eq_ternary [false, true, false]
  have h3 := μ_eq_ternary [false, true, true]
  have h4 := μ_eq_ternary [true, false, false]
  have h5 := μ_eq_ternary [true, false, true]
  have h6 := μ_eq_ternary [true, true, false]
  have h7 := μ_eq_ternary [true, true, true]
  simp [q4, q7] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end OMA.S_oeis_a357518_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357518.main := by
  open OMA.S_oeis_a357518_Proof in
  have ⟨hFF, hTT, hFT, hTF⟩ := μ_len2
  have ⟨hFFF, hFFT, hFTF, hFTT, hTFF, hTFT, hTTF, hTTT⟩ := μ_len3
  refine ⟨μ, frequency_μ, μ_reverse, μ_len1.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := μ_eq_ternary [false, false, false, false]
    simp [q4, q7] at h; linarith
  · have h := μ_eq_ternary [false, false, false, true]
    simp [q4, q7] at h; linarith
  · have h := μ_eq_ternary [false, false, true, false]
    simp [q4, q7] at h; linarith
  · have h := μ_eq_ternary [false, false, true, true]
    simp [q4, q7] at h; linarith
  · have h := μ_eq_ternary [false, true, false, false]
    simp [q4, q7] at h; linarith
  · have h := μ_eq_ternary [false, true, false, true]
    simp [q4, q7] at h; linarith
  · have h := μ_eq_ternary [false, true, true, false]
    simp [q4, q7] at h; linarith
  · have h := μ_eq_ternary [false, true, true, true]
    simp [q4, q7] at h; linarith
