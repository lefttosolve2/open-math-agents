import OMAStatements.S_mo_330651

namespace OMA.P_mo_330651

open OMA.S_mo_330651

section RingHelpers

variable {K : Type} (R : CommRingData K)

private theorem r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_mul_one (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (a : K) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h1 : R.add (R.mul a R.zero) R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [r_add_zero]; exact h
  exact (r_add_left_cancel R h1).symm

private theorem r_zero_mul (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h := R.left_distrib a b (R.neg b)
  rw [R.add_neg, r_mul_zero] at h
  have h1 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [R.add_neg]; exact h.symm
  exact r_add_left_cancel R h1

private theorem r_neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_neg (a : K) : R.neg (R.neg a) = a := by
  have h1 : R.add (R.neg a) (R.neg (R.neg a)) = R.add (R.neg a) a := by
    rw [R.add_neg, r_neg_add]
  exact r_add_left_cancel R h1

private theorem r_neg_zero : R.neg R.zero = R.zero := by
  have h1 : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_neg, R.zero_add]
  exact r_add_left_cancel R h1

private theorem r_neg_add_distrib (a b : K) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add a b) (R.neg (R.add a b)) =
      R.add (R.add a b) (R.add (R.neg a) (R.neg b)) := by
    rw [R.add_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b),
        R.add_comm b (R.neg a), R.add_assoc, R.add_neg, r_add_zero, R.add_neg]
  exact r_add_left_cancel R h1

private theorem r_swap4 (a b c d : K) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem r_sub_self (a : K) : rsub R a a = R.zero :=
  R.add_neg a

private theorem r_mul_sub (a b c : K) :
    R.mul a (rsub R b c) = rsub R (R.mul a b) (R.mul a c) := by
  dsimp [rsub]; rw [R.left_distrib, r_mul_neg]

private theorem r_sub_mul (a b c : K) :
    R.mul (rsub R a b) c = rsub R (R.mul a c) (R.mul b c) := by
  dsimp [rsub]; rw [r_right_distrib, r_neg_mul]

private theorem r_nat2 : natK R 2 = R.add R.one R.one := by
  dsimp [natK]; rw [R.zero_add]

private theorem r_two_mul (a : K) : R.mul (natK R 2) a = R.add a a := by
  rw [r_nat2, r_right_distrib, R.one_mul]

private theorem r_nat3 : natK R 3 = R.add (natK R 2) R.one := rfl

private theorem r_nat4 : natK R 4 = R.mul (natK R 2) (natK R 2) := by
  dsimp [natK]
  rw [R.zero_add, R.left_distrib, r_right_distrib, R.one_mul, R.add_assoc]

end RingHelpers

section RsumHelpers

variable {K : Type} (R : CommRingData K)

private theorem rsum_congr {d : Nat} {f g : Fin d → K} (h : ∀ i, f i = g i) :
    rsum R f = rsum R g := by
  induction d with
  | zero => rfl
  | succ m ih =>
    dsimp [rsum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem rsum_zero {d : Nat} (f : Fin d → K) (hf : ∀ i, f i = R.zero) :
    rsum R f = R.zero := by
  induction d with
  | zero => rfl
  | succ m ih =>
    dsimp [rsum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), R.zero_add]

private theorem rsum_add {d : Nat} (f g : Fin d → K) :
    rsum R (fun i => R.add (f i) (g i)) = R.add (rsum R f) (rsum R g) := by
  induction d with
  | zero => dsimp [rsum]; exact (R.zero_add R.zero).symm
  | succ m ih =>
    dsimp [rsum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), r_swap4]

private theorem rsum_neg {d : Nat} (f : Fin d → K) :
    rsum R (fun i => R.neg (f i)) = R.neg (rsum R f) := by
  induction d with
  | zero => dsimp [rsum]; exact (r_neg_zero R).symm
  | succ m ih =>
    dsimp [rsum]
    rw [ih (fun i => f i.castSucc), r_neg_add_distrib]

private theorem rsum_sub {d : Nat} (f g : Fin d → K) :
    rsum R (fun i => rsub R (f i) (g i)) = rsub R (rsum R f) (rsum R g) := by
  dsimp [rsub]
  rw [rsum_add, rsum_neg]

private theorem rsum_mul_left {d : Nat} (c : K) (f : Fin d → K) :
    rsum R (fun i => R.mul c (f i)) = R.mul c (rsum R f) := by
  induction d with
  | zero => dsimp [rsum]; exact (r_mul_zero R c).symm
  | succ m ih =>
    dsimp [rsum]
    rw [ih (fun i => f i.castSucc), R.left_distrib]

private theorem rsum_mul_right {d : Nat} (f : Fin d → K) (c : K) :
    rsum R (fun i => R.mul (f i) c) = R.mul (rsum R f) c := by
  have h1 : rsum R (fun i => R.mul (f i) c) = rsum R (fun i => R.mul c (f i)) :=
    rsum_congr R (fun i => R.mul_comm (f i) c)
  rw [h1, rsum_mul_left, R.mul_comm]

private theorem rsum_const {d : Nat} (c : K) :
    rsum R (fun _ : Fin d => c) = R.mul (natK R d) c := by
  induction d with
  | zero => dsimp [rsum, natK]; exact (r_zero_mul R c).symm
  | succ m ih =>
    dsimp [rsum, natK]
    rw [ih, r_right_distrib, R.one_mul]

private theorem rsum_single {d : Nat} (j : Fin d) (f : Fin d → K)
    (hf : ∀ i : Fin d, i ≠ j → f i = R.zero) :
    rsum R f = f j := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    revert hf
    refine Fin.lastCases ?_ ?_ j
    · intro hf
      dsimp [rsum]
      have h0 : rsum R (fun i : Fin m => f i.castSucc) = R.zero := by
        apply rsum_zero
        intro i
        apply hf
        intro h
        have hv := congrArg Fin.val h
        dsimp [Fin.castSucc, Fin.last] at hv
        omega
      rw [h0, R.zero_add]
    · intro j₀ hf
      dsimp [rsum]
      have hlast : f (Fin.last m) = R.zero := by
        apply hf
        intro h
        have hv := congrArg Fin.val h
        dsimp [Fin.castSucc, Fin.last] at hv
        omega
      rw [hlast, r_add_zero]
      apply ih j₀ (fun i => f i.castSucc)
      intro i hi
      apply hf
      intro h
      exact hi (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h))

private theorem rsum_kdelta_left {d : Nat} (j : Fin d) (f : Fin d → K) :
    rsum R (fun i => R.mul (kdelta R i j) (f i)) = f j := by
  have h := rsum_single R j (fun i => R.mul (kdelta R i j) (f i)) (fun i hij => by
    dsimp [kdelta]
    rw [if_neg hij, r_zero_mul])
  rw [h]
  dsimp [kdelta]
  rw [if_pos rfl, R.one_mul]

private theorem rsum_kdelta_right {d : Nat} (j : Fin d) (f : Fin d → K) :
    rsum R (fun i => R.mul (kdelta R j i) (f i)) = f j := by
  have h := rsum_single R j (fun i => R.mul (kdelta R j i) (f i)) (fun i hij => by
    dsimp [kdelta]
    rw [if_neg hij.symm, r_zero_mul])
  rw [h]
  dsimp [kdelta]
  rw [if_pos rfl, R.one_mul]

private theorem kdelta_symm {d : Nat} (i j : Fin d) : kdelta R i j = kdelta R j i := by
  dsimp [kdelta]
  refine Decidable.byCases (p := i = j) (fun h => ?_) (fun h => ?_)
  · subst h; rw [if_pos rfl]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

end RsumHelpers

section CoreIdentities

variable {K : Type} (R : CommRingData K)

private theorem sigma_symm {d : Nat} (x : Fin d → K) (i j : Fin d) :
    sigma R x i j = sigma R x j i := by
  dsimp [sigma]
  rw [kdelta_symm, R.mul_comm (x i) (x j)]

private theorem sigma_mul_vec {d : Nat} (x v : Fin d → K) (i : Fin d) :
    rsum R (fun j => R.mul (sigma R x i j) (v j)) =
      rsub R (v i) (R.mul (x i) (dot R x v)) := by
  have h1 : rsum R (fun j => R.mul (sigma R x i j) (v j)) =
      rsum R (fun j => rsub R (R.mul (kdelta R i j) (v j))
                              (R.mul (x i) (R.mul (x j) (v j)))) := by
    apply rsum_congr
    intro j
    dsimp [sigma]
    rw [r_sub_mul, R.mul_assoc]
  rw [h1, rsum_sub, rsum_kdelta_right, rsum_mul_left]
  rfl

private theorem sigma_mul_self {d : Nat} (x : Fin d → K) (i : Fin d) :
    rsum R (fun j => R.mul (sigma R x i j) (x j)) =
      R.mul (rsub R R.one (dot R x x)) (x i) := by
  rw [sigma_mul_vec, r_sub_mul, R.one_mul, R.mul_comm (dot R x x) (x i)]

private theorem sigma_col_dot_x {d : Nat} (x : Fin d → K) (j : Fin d) :
    rsum R (fun i => R.mul (sigma R x i j) (x i)) =
      R.mul (rsub R R.one (dot R x x)) (x j) := by
  have h : rsum R (fun i => R.mul (sigma R x i j) (x i)) =
      rsum R (fun i => R.mul (sigma R x j i) (x i)) :=
    rsum_congr R (fun i => by rw [sigma_symm])
  rw [h, sigma_mul_self]

private theorem sigma_trace {d : Nat} (x : Fin d → K) :
    rsum R (fun i => sigma R x i i) = rsub R (natK R d) (dot R x x) := by
  have h1 : rsum R (fun i => sigma R x i i) =
      rsum R (fun i => rsub R R.one (R.mul (x i) (x i))) := by
    apply rsum_congr
    intro i
    dsimp [sigma, kdelta]
    rw [if_pos rfl]
  rw [h1, rsum_sub, rsum_const, r_mul_one]
  rfl

private theorem sigma_frob_sq {d : Nat} (x : Fin d → K) :
    rsum R (fun i => rsum R (fun j => R.mul (sigma R x i j) (sigma R x i j))) =
      R.add (rsub R (natK R d) (R.mul (natK R 2) (dot R x x)))
            (R.mul (dot R x x) (dot R x x)) := by
  let r := dot R x x
  have hinner : ∀ i : Fin d,
      rsum R (fun j => R.mul (sigma R x i j) (sigma R x i j)) =
        R.add (rsub R R.one (R.mul (natK R 2) (R.mul (x i) (x i))))
              (R.mul (R.mul (x i) (x i)) r) := by
    intro i
    have hexp : rsum R (fun j => R.mul (sigma R x i j) (sigma R x i j)) =
        rsum R (fun j => R.add
          (rsub R (R.mul (kdelta R i j) (kdelta R i j))
                  (R.mul (natK R 2) (R.mul (kdelta R i j) (R.mul (x i) (x j)))))
          (R.mul (R.mul (x i) (x i)) (R.mul (x j) (x j)))) := by
      apply rsum_congr
      intro j
      dsimp [sigma, rsub]
      rw [R.left_distrib, r_right_distrib, r_right_distrib,
          r_mul_neg, r_neg_mul, r_neg_mul, r_mul_neg, r_neg_neg,
          r_two_mul, R.mul_comm (R.mul (x i) (x j)) (kdelta R i j),
          r_neg_add_distrib, ← R.add_assoc]
      congr 1
      · exact R.add_assoc _ _ _
      · rw [R.mul_assoc (x i) (x j) (R.mul (x i) (x j)),
            ← R.mul_assoc (x j) (x i) (x j), R.mul_comm (x j) (x i),
            R.mul_assoc (x i) (x j) (x j), ← R.mul_assoc (x i) (x i)]
    rw [hexp, rsum_add, rsum_sub, rsum_mul_left, rsum_mul_left,
        rsum_kdelta_right, rsum_kdelta_right]
    dsimp [kdelta]
    rw [if_pos rfl]
    rfl
  rw [rsum_congr R hinner, rsum_add, rsum_sub, rsum_const, r_mul_one,
      rsum_mul_left, rsum_mul_right]
  rfl

end CoreIdentities

section Part1

theorem part1 (K : Type) (R : CommRingData K) (half : K) (d : Nat) (x : Fin d → K)
    (hhalf : R.mul half (natK R 2) = R.one) :
    let r := dot R x x
    (∀ j : Fin d,
      rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (sigma R x i j)) =
        R.mul (R.mul (natK R 2) (rsub R R.one r)) (x j)) ∧
    (rsum R (fun i => rsum R (fun j => R.mul (sigma R x i j) (sigma R x i j))) =
      R.add (rsub R (natK R d) (R.mul (natK R 2) r)) (R.mul r r)) ∧
    (itoGenNormSq R half x = R.mul (rsub R R.one r) (rsub R (natK R d) r)) ∧
    (R.add (R.mul (R.mul (natK R 2) (rsub R r R.one)) (itoGenNormSq R half x))
           (R.mul (natK R 4) (rsum R (fun j =>
             let c := rsum R (fun i => R.mul (sigma R x i j) (x i))
             R.mul c c))) =
      R.mul (R.mul (natK R 2) (R.mul (rsub R r R.one) (rsub R r R.one)))
            (rsub R (R.mul (natK R 3) r) (natK R d))) ∧
    (r = R.one →
      itoGenNormSq R half x = R.zero ∧
      ∀ j : Fin d, rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (sigma R x i j)) = R.zero) := by
  intro r
  have h1a : ∀ j : Fin d,
      rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (sigma R x i j)) =
        R.mul (R.mul (natK R 2) (rsub R R.one r)) (x j) := by
    intro j
    have hcongr : rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (sigma R x i j)) =
        rsum R (fun i => R.mul (natK R 2) (R.mul (sigma R x i j) (x i))) := by
      apply rsum_congr
      intro i
      rw [R.mul_assoc, R.mul_comm (x i) (sigma R x i j)]
    rw [hcongr, rsum_mul_left, sigma_col_dot_x, ← R.mul_assoc]
  have h1b := sigma_frob_sq R x
  have h1c : itoGenNormSq R half x = R.mul (rsub R R.one r) (rsub R (natK R d) r) := by
    dsimp [itoGenNormSq]
    have hdrift : rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (itoDrift R half x i)) =
        R.neg (R.mul (rsub R (natK R d) R.one) r) := by
      have hcongr : rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (itoDrift R half x i)) =
          rsum R (fun i => R.mul (R.neg (rsub R (natK R d) R.one)) (R.mul (x i) (x i))) := by
        apply rsum_congr
        intro i
        dsimp [itoDrift]
        rw [r_mul_neg, r_neg_mul]
        congr 1
        calc R.mul (R.mul (natK R 2) (x i)) (R.mul (R.mul half (rsub R (natK R d) R.one)) (x i))
            = R.mul (R.mul (R.mul half (natK R 2)) (rsub R (natK R d) R.one)) (R.mul (x i) (x i)) := by
              rw [R.mul_comm (natK R 2) (x i), R.mul_assoc (x i) (natK R 2),
                  ← R.mul_assoc (natK R 2) (R.mul half (rsub R (natK R d) R.one)) (x i),
                  ← R.mul_assoc (natK R 2) half (rsub R (natK R d) R.one),
                  R.mul_comm (natK R 2) half,
                  ← R.mul_assoc (x i) (R.mul (R.mul half (natK R 2)) (rsub R (natK R d) R.one)) (x i),
                  R.mul_comm (x i) (R.mul (R.mul half (natK R 2)) (rsub R (natK R d) R.one)),
                  R.mul_assoc]
          _ = R.mul (rsub R (natK R d) R.one) (R.mul (x i) (x i)) := by rw [hhalf, R.one_mul]
      rw [hcongr, rsum_mul_left, r_neg_mul]; rfl
    rw [hdrift, h1b]
    change R.add (R.neg (R.mul (rsub R (natK R d) R.one) r))
        (R.add (rsub R (natK R d) (R.mul (natK R 2) r)) (R.mul r r)) =
      R.mul (rsub R R.one r) (rsub R (natK R d) r)
    dsimp [rsub]
    simp only [r_right_distrib, R.left_distrib, R.one_mul, r_mul_neg, r_neg_mul,
        r_neg_neg, r_two_mul, r_neg_add_distrib]
    rw [R.mul_comm r (natK R d)]
    -- (-(d*r) + r) + ((d + (-r + -r)) + r*r) = (d + -(d*r)) + (-r + r*r)
    rw [R.add_comm (R.add (R.neg (R.mul (natK R d) r)) r),
        R.add_assoc (R.add (natK R d) (R.add (R.neg r) (R.neg r))) (R.mul r r),
        R.add_comm (R.mul r r) (R.add (R.neg (R.mul (natK R d) r)) r),
        ← R.add_assoc (R.add (natK R d) (R.add (R.neg r) (R.neg r))),
        R.add_comm (R.neg (R.mul (natK R d) r)) r,
        ← R.add_assoc (R.add (natK R d) (R.add (R.neg r) (R.neg r))) r,
        R.add_assoc (natK R d) (R.add (R.neg r) (R.neg r)) r,
        R.add_assoc (R.neg r) (R.neg r) r, r_neg_add, r_add_zero,
        R.add_assoc (R.add (natK R d) (R.neg r)),
        r_swap4]
  have h1d :
      R.add (R.mul (R.mul (natK R 2) (rsub R r R.one)) (itoGenNormSq R half x))
            (R.mul (natK R 4) (rsum R (fun j =>
              let c := rsum R (fun i => R.mul (sigma R x i j) (x i))
              R.mul c c))) =
        R.mul (R.mul (natK R 2) (R.mul (rsub R r R.one) (rsub R r R.one)))
              (rsub R (R.mul (natK R 3) r) (natK R d)) := by
    have hneg_sub : rsub R R.one r = R.neg (rsub R r R.one) := by
      dsimp [rsub]; rw [r_neg_add_distrib, r_neg_neg, R.add_comm]
    have hqsum : rsum R (fun j =>
        let c := rsum R (fun i => R.mul (sigma R x i j) (x i))
        R.mul c c) = R.mul (R.mul (rsub R r R.one) (rsub R r R.one)) r := by
      have hcongr : rsum R (fun j =>
          let c := rsum R (fun i => R.mul (sigma R x i j) (x i))
          R.mul c c) =
          rsum R (fun j => R.mul (R.mul (rsub R r R.one) (rsub R r R.one)) (R.mul (x j) (x j))) := by
        apply rsum_congr
        intro j
        dsimp only
        rw [sigma_col_dot_x, hneg_sub]
        rw [r_neg_mul, r_mul_neg, r_neg_mul, r_neg_neg,
            R.mul_assoc (rsub R r R.one) (x j),
            ← R.mul_assoc (x j) (rsub R r R.one) (x j),
            R.mul_comm (x j) (rsub R r R.one),
            R.mul_assoc (rsub R r R.one) (x j) (x j),
            ← R.mul_assoc (rsub R r R.one) (rsub R r R.one)]
      rw [hcongr, rsum_mul_left]; rfl
    rw [h1c, hqsum, hneg_sub, r_neg_mul, r_mul_neg, r_nat4]
    have hterm1 : R.neg (R.mul (R.mul (natK R 2) (rsub R r R.one))
        (R.mul (rsub R r R.one) (rsub R (natK R d) r))) =
        R.mul (R.mul (natK R 2) (R.mul (rsub R r R.one) (rsub R r R.one)))
              (rsub R r (natK R d)) := by
      have hnegd : R.neg (rsub R (natK R d) r) = rsub R r (natK R d) := by
        dsimp [rsub]; rw [r_neg_add_distrib, r_neg_neg, R.add_comm]
      rw [← r_mul_neg, ← r_mul_neg, hnegd, R.mul_assoc (natK R 2) (rsub R r R.one),
          ← R.mul_assoc (rsub R r R.one) (rsub R r R.one), ← R.mul_assoc (natK R 2)]
    have hterm2 : R.mul (R.mul (natK R 2) (natK R 2))
        (R.mul (R.mul (rsub R r R.one) (rsub R r R.one)) r) =
        R.mul (R.mul (natK R 2) (R.mul (rsub R r R.one) (rsub R r R.one)))
              (R.mul (natK R 2) r) := by
      let A := R.mul (rsub R r R.one) (rsub R r R.one)
      change R.mul (R.mul (natK R 2) (natK R 2)) (R.mul A r) =
        R.mul (R.mul (natK R 2) A) (R.mul (natK R 2) r)
      rw [R.mul_assoc (natK R 2) (natK R 2), ← R.mul_assoc (natK R 2) A r,
          R.mul_comm (natK R 2) A, R.mul_assoc A (natK R 2) r, ← R.mul_assoc (natK R 2) A]
      rw [R.mul_comm (natK R 2) A]
    rw [hterm1, hterm2, ← R.left_distrib]
    congr 1
    dsimp [rsub]
    rw [r_nat3, r_right_distrib, R.one_mul, R.add_comm (R.mul (natK R 2) r) r,
        R.add_assoc, R.add_comm (R.neg (natK R d)) (R.mul (natK R 2) r), ← R.add_assoc]
  refine ⟨h1a, h1b, h1c, h1d, ?_⟩
  intro hr
  constructor
  · rw [h1c, hr, r_sub_self, r_zero_mul]
  · intro j
    rw [h1a j, hr, r_sub_self, r_mul_zero, r_zero_mul]

end Part1

section Part2

theorem part2 (K : Type) (R : CommRingData K) (half : K) (d : Nat) (x : Fin d → K)
    (hhalf : R.mul half (natK R 2) = R.one) :
    let r := dot R x x
    (∀ i : Fin d,
      stratContr R x i = R.mul (rsub R (rsub R (R.mul (natK R 2) r) (natK R d)) R.one) (x i)) ∧
    (∀ i : Fin d, stratDrift R half x i = R.mul (rsub R R.one r) (x i)) ∧
    (dot R x (stratDrift R half x) = R.mul (rsub R R.one r) r) ∧
    (∀ j : Fin d, dot R x (fun i => sigma R x i j) = R.mul (rsub R R.one r) (x j)) ∧
    (r = R.one →
      dot R x (stratDrift R half x) = R.zero ∧
      ∀ j : Fin d, dot R x (fun i => sigma R x i j) = R.zero) := by
  intro r
  have h2a : ∀ i : Fin d,
      stratContr R x i = R.mul (rsub R (rsub R (R.mul (natK R 2) r) (natK R d)) R.one) (x i) := by
    intro i
    dsimp [stratContr]
    have hinner : ∀ j : Fin d,
        rsum R (fun k => R.mul (sigma R x k j) (dsigma R x k i j)) =
          R.neg (R.add (R.mul (sigma R x i j) (x j)) (R.mul (sigma R x j j) (x i))) := by
      intro j
      have hcongr : rsum R (fun k => R.mul (sigma R x k j) (dsigma R x k i j)) =
          rsum R (fun k => R.neg (R.add
            (R.mul (kdelta R i k) (R.mul (sigma R x k j) (x j)))
            (R.mul (kdelta R j k) (R.mul (sigma R x k j) (x i))))) := by
        apply rsum_congr
        intro k
        dsimp [dsigma]
        rw [r_mul_neg, R.left_distrib]
        congr 1
        congr 1
        · rw [← R.mul_assoc, R.mul_comm (sigma R x k j) (kdelta R i k), R.mul_assoc]
        · rw [← R.mul_assoc, R.mul_comm (sigma R x k j) (kdelta R j k), R.mul_assoc]
      rw [hcongr, rsum_neg, rsum_add, rsum_kdelta_right, rsum_kdelta_right]
    rw [rsum_congr R hinner, rsum_neg, rsum_add, sigma_mul_self, rsum_mul_right, sigma_trace]
    rw [← r_right_distrib, ← r_neg_mul]
    congr 1
    dsimp [rsub]
    change R.neg (R.add (R.add R.one (R.neg r)) (R.add (natK R d) (R.neg r))) =
      R.add (R.add (R.mul (natK R 2) r) (R.neg (natK R d))) (R.neg R.one)
    rw [r_neg_add_distrib, r_neg_add_distrib, r_neg_add_distrib, r_neg_neg,
        r_two_mul, R.add_comm (R.neg R.one) r, R.add_comm (R.neg (natK R d)) r,
        r_swap4, R.add_comm (R.neg R.one) (R.neg (natK R d)), ← R.add_assoc]
  have h2b : ∀ i : Fin d, stratDrift R half x i = R.mul (rsub R R.one r) (x i) := by
    intro i
    dsimp [stratDrift, itoDrift]
    rw [h2a i]
    dsimp [rsub]
    rw [← R.mul_assoc half, ← r_neg_mul R (R.mul half _), ← r_neg_mul R (R.mul half _), ← r_right_distrib]
    congr 1
    have hcoeff : R.add (R.neg (R.mul half (R.add (natK R d) (R.neg R.one))))
        (R.neg (R.mul half (R.add (R.add (R.mul (natK R 2) r) (R.neg (natK R d))) (R.neg R.one)))) =
        R.mul half (R.mul (natK R 2) (R.add R.one (R.neg r))) := by
      rw [← r_mul_neg, ← r_mul_neg, ← R.left_distrib]
      congr 1
      rw [r_neg_add_distrib, r_neg_neg, r_neg_add_distrib, r_neg_add_distrib,
          r_neg_neg, r_neg_neg, r_two_mul, r_neg_add_distrib]
      -- (-d + 1) + ((-r + -r + d) + 1) = (1 + -r) + (1 + -r)
      rw [R.add_assoc (R.neg (natK R d)) R.one,
          R.add_comm R.one (R.add (R.add (R.add (R.neg r) (R.neg r)) (natK R d)) R.one),
          ← R.add_assoc (R.neg (natK R d)),
          ← R.add_assoc (R.neg (natK R d)) (R.add (R.add (R.neg r) (R.neg r)) (natK R d)) R.one,
          R.add_comm (R.neg (natK R d)) (R.add (R.add (R.neg r) (R.neg r)) (natK R d)),
          R.add_assoc (R.add (R.neg r) (R.neg r)) (natK R d) (R.neg (natK R d)),
          R.add_neg, r_add_zero, r_two_mul, R.add_assoc, r_swap4,
          R.add_comm (R.neg r) R.one]
    rw [hcoeff, ← R.mul_assoc, hhalf, R.one_mul]
  have h2c1 : dot R x (stratDrift R half x) = R.mul (rsub R R.one r) r := by
    dsimp [dot]
    have hcongr : rsum R (fun i => R.mul (x i) (stratDrift R half x i)) =
        rsum R (fun i => R.mul (rsub R R.one r) (R.mul (x i) (x i))) := by
      apply rsum_congr
      intro i
      rw [h2b i, ← R.mul_assoc, R.mul_comm (x i), R.mul_assoc]
    rw [hcongr, rsum_mul_left]; rfl
  have h2c2 : ∀ j : Fin d, dot R x (fun i => sigma R x i j) = R.mul (rsub R R.one r) (x j) := by
    intro j
    dsimp [dot]
    have hcongr : rsum R (fun i => R.mul (x i) (sigma R x i j)) =
        rsum R (fun i => R.mul (sigma R x i j) (x i)) :=
      rsum_congr R (fun i => R.mul_comm (x i) (sigma R x i j))
    rw [hcongr, sigma_col_dot_x]
  refine ⟨h2a, h2b, h2c1, h2c2, ?_⟩
  intro hr
  constructor
  · rw [h2c1, hr, r_sub_self, r_zero_mul]
  · intro j
    rw [h2c2 j, hr, r_sub_self, r_zero_mul]

end Part2

section Part3

theorem part3 (K : Type) (R : CommRingData K) (d : Nat) (x : Fin d → K) :
    let r := dot R x x
    (∀ i j : Fin d, sigma R x i j = sigma R x j i) ∧
    (∀ i j : Fin d,
      rsum R (fun k => R.mul (sigma R x i k) (sigma R x k j)) =
        R.add (sigma R x i j) (R.mul (rsub R r R.one) (R.mul (x i) (x j)))) ∧
    (∀ i : Fin d, rsum R (fun j => R.mul (sigma R x i j) (x j)) = R.mul (rsub R R.one r) (x i)) ∧
    (∀ v : Fin d → K, dot R x v = R.zero →
      ∀ i : Fin d, rsum R (fun j => R.mul (sigma R x i j) (v j)) = v i) ∧
    (rsum R (fun i => sigma R x i i) = rsub R (natK R d) r) := by
  intro r
  refine ⟨sigma_symm R x, ?_, sigma_mul_self R x, ?_, sigma_trace R x⟩
  · intro i j
    have hcongr : rsum R (fun k => R.mul (sigma R x i k) (sigma R x k j)) =
        rsum R (fun k => R.add
          (rsub R (R.mul (kdelta R i k) (sigma R x k j))
                  (R.mul (x i) (R.mul (kdelta R k j) (x k))))
          (R.mul (R.mul (x i) (x j)) (R.mul (x k) (x k)))) := by
      apply rsum_congr
      intro k
      dsimp [sigma, rsub]
      rw [r_right_distrib, r_neg_mul, R.left_distrib, R.left_distrib, r_mul_neg, r_mul_neg,
          r_neg_add_distrib, r_neg_neg, ← R.add_assoc]
      congr 1
      · congr 1
        rw [R.mul_assoc (x i) (x k) (kdelta R k j), R.mul_comm (x k) (kdelta R k j)]
      · rw [R.mul_assoc (x i) (x k) (R.mul (x k) (x j)),
            ← R.mul_assoc (x k) (x k) (x j), R.mul_comm (R.mul (x k) (x k)) (x j),
            ← R.mul_assoc (x i) (x j)]
    rw [hcongr, rsum_add, rsum_sub, rsum_kdelta_right, rsum_mul_left,
        rsum_kdelta_left, rsum_mul_left]
    change R.add (rsub R (sigma R x i j) (R.mul (x i) (x j))) (R.mul (R.mul (x i) (x j)) r) =
      R.add (sigma R x i j) (R.mul (rsub R r R.one) (R.mul (x i) (x j)))
    dsimp [rsub]
    rw [R.add_assoc, R.add_comm (R.neg (R.mul (x i) (x j))),
        R.mul_comm (R.mul (x i) (x j)) r]
    congr 1
    rw [r_right_distrib, r_neg_mul, R.one_mul]
  · intro v hv i
    rw [sigma_mul_vec, hv, r_mul_zero]
    dsimp [rsub]
    rw [r_neg_zero, r_add_zero]

end Part3

section Part4

theorem part4 (K : Type) (R : CommRingData K) (half : K)
    (hhalf : R.mul half (natK R 2) = R.one)
    (h10 : R.one ≠ R.zero) :
    let e1 : Fin 2 → K := fun i => if i.val = 0 then R.one else R.zero
    let z0 : Fin 2 → K := fun _ => R.zero
    dot R e1 e1 = R.one ∧
    itoGenNormSq R half e1 = R.zero ∧
    (∀ i : Fin 2, stratDrift R half e1 i = R.zero) ∧
    rsum R (fun i => sigma R e1 i i) = R.one ∧
    itoGenNormSq R half z0 = natK R 2 ∧
    itoGenNormSq R half z0 ≠ R.zero := by
  intro e1 z0
  have he1_dot : dot R e1 e1 = R.one := by
    dsimp [dot, rsum, e1]
    rw [R.zero_add, R.one_mul, r_mul_zero, r_add_zero]
  have hp1_e1 := part1 K R half 2 e1 hhalf
  have hp2_e1 := part2 K R half 2 e1 hhalf
  have hp3_e1 := part3 K R 2 e1
  have hgen_e1 : itoGenNormSq R half e1 = R.zero := (hp1_e1.2.2.2.2 he1_dot).1
  have hstrat_e1 : ∀ i : Fin 2, stratDrift R half e1 i = R.zero := by
    intro i
    rw [hp2_e1.2.1 i, he1_dot, r_sub_self, r_zero_mul]
  have htr_e1 : rsum R (fun i => sigma R e1 i i) = R.one := by
    rw [hp3_e1.2.2.2.2, he1_dot]
    dsimp [rsub]
    rw [r_nat2, R.add_assoc, R.add_neg, r_add_zero]
  have hz0_dot : dot R z0 z0 = R.zero := by
    dsimp [dot, rsum, z0]
    rw [r_mul_zero, R.zero_add, R.zero_add]
  have hp1_z0 := part1 K R half 2 z0 hhalf
  have hgen_z0 : itoGenNormSq R half z0 = natK R 2 := by
    rw [hp1_z0.2.2.1, hz0_dot]
    dsimp [rsub]
    rw [r_neg_zero, r_add_zero, r_add_zero, R.one_mul]
  have h2_nz : natK R 2 ≠ R.zero := by
    intro h0
    rw [h0, r_mul_zero] at hhalf
    exact h10 hhalf.symm
  exact ⟨he1_dot, hgen_e1, hstrat_e1, htr_e1, hgen_z0, by rw [hgen_z0]; exact h2_nz⟩

end Part4

end OMA.P_mo_330651

theorem OMA.solution : type_of% @OMA.S_mo_330651.main :=
  ⟨OMA.P_mo_330651.part1,
   OMA.P_mo_330651.part2,
   OMA.P_mo_330651.part3,
   OMA.P_mo_330651.part4⟩
