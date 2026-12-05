import OMAReductions.R_oeis_a272860_R1

/-!
Finite uniqueness below 16384 using certified prime-counting blocks.

The counting envelope is adapted from the merged reduction
oeis-a272860.R1 by ordinarybob, Apache-2.0.
-/

open OMA.S_oeis_a272860
open scoped Nat.Prime

private theorem oma_counting_envelope
    {value width : ℕ}
    (positive : 0 < value)
    (small : value < 2 ^ width) :
    value ≤ width * (π value + 1) := by
  have hlcm :
      Nat.lcmUpto value ≤ (2 ^ width) ^ (π value) := by
    rw [Nat.lcmUpto_eq_prod_pow_log,
      ← Nat.primesLE_card_eq_primeCounting,
      ← Finset.prod_const]
    exact Finset.prod_le_prod' fun prime _ =>
      (Nat.pow_log_le_self prime positive.ne').trans small.le
  apply (Nat.pow_le_pow_iff_right
    (by decide : 1 < 2)).1
  calc
    2 ^ value ≤ (value + 1) * Nat.lcmUpto value :=
      Chebyshev.two_pow_le_mul_lcmUpto value
    _ ≤ 2 ^ width * (2 ^ width) ^ (π value) :=
      Nat.mul_le_mul (by omega) hlcm
    _ = 2 ^ (width * (π value + 1)) := by
      rw [pow_mul, pow_succ']

private def omaDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
   31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103,
   107, 109, 113, 127]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem oma_small_prime_mem
    (q : ℕ) (hq : q.Prime) (hlt : q < 128) :
    q ∈ omaDivisors := by
  have cert :
      ∀ x : Fin 128,
        x.val.Prime → x.val ∈ omaDivisors := by
    decide
  exact cert ⟨q, hlt⟩ hq

private theorem oma_divisor_ge
    {q : ℕ} (hq : q ∈ omaDivisors) :
    2 ≤ q := by
  have h :
      omaDivisors.all (fun x => decide (2 ≤ x)) =
        true := by
    decide
  exact of_decide_eq_true
    ((List.all_eq_true.mp h) q hq)

private def omaFastPrime (r : ℕ) : Bool :=
  decide (2 ≤ r) &&
    omaDivisors.all
      (fun q => decide (r = q ∨ ¬ q ∣ r))

private theorem oma_fastPrime_iff
    {r : ℕ} (hr : r < 16384) :
    omaFastPrime r = true ↔ r.Prime := by
  simp only [omaFastPrime, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨htwo, hall⟩
    by_contra hn
    have hp : r.minFac.Prime :=
      Nat.minFac_prime (by omega : r ≠ 1)
    have hsquare : r.minFac ^ 2 ≤ r :=
      Nat.minFac_sq_le_self (by omega : 0 < r) hn
    have hlt : r.minFac < 128 := by
      by_contra! h
      have hs : (128 : ℕ) ^ 2 ≤ r.minFac ^ 2 := by
        gcongr
      norm_num at hs
      omega
    have hm : r.minFac ∈ omaDivisors :=
      oma_small_prime_mem r.minFac hp hlt
    rcases hall r.minFac hm with he | hd
    · have hproper :
          r.minFac < r :=
        (Nat.not_prime_iff_minFac_lt htwo).mp hn
      omega
    · exact hd (Nat.minFac_dvd r)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro q hq
    by_cases hd : q ∣ r
    · rcases (Nat.dvd_prime hp).mp hd with he | he
      · have hge := oma_divisor_ge hq
        omega
      · exact Or.inl he.symm
    · exact Or.inr hd

private def omaLefts : List (ℕ × ℕ) :=
  [(2, 1), (3, 2), (5, 3), (7, 4),
   (11, 5), (13, 6), (17, 7), (19, 8),
   (23, 9), (29, 10), (31, 11), (37, 12),
   (41, 13), (43, 14), (47, 15), (53, 16),
   (59, 17), (61, 18), (67, 19), (71, 20),
   (73, 21), (79, 22), (83, 23), (89, 24),
   (97, 25), (101, 26), (103, 27), (107, 28)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem oma_left_mem
    (l : ℕ) (hp : l.Prime) (hlt : l < 109) :
    (l, π l) ∈ omaLefts := by
  have cert :
      ∀ x : Fin 109,
        x.val.Prime →
          (x.val, π x.val) ∈ omaLefts := by
    decide
  exact cert ⟨l, hlt⟩ hp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem oma_rank_109 :
    π 109 = 29 := by
  decide

private theorem oma_left_bound
    {total left right : ℕ}
    (htotal : total < 16384)
    (hd : D total left right) :
    left < 109 := by
  obtain ⟨lp, rp, horder, hsum, hprod⟩ := hd
  have hright : right < 2 ^ 14 := by
    norm_num
    omega
  have henvelope :=
    oma_counting_envelope rp.pos hright
  have hmono : π left ≤ π right :=
    Nat.monotone_primeCounting
      (show left ≤ right by omega)
  have hrank : π left ≤ 28 := by
    by_contra! h
    have hm :=
      Nat.mul_le_mul_right (π right)
        (show 29 ≤ π left by omega)
    nlinarith only
      [horder, hsum, hprod, henvelope,
       hmono, hm, h]
  by_contra! h
  have hlarge : π 109 ≤ π left :=
    Nat.monotone_primeCounting h
  rw [oma_rank_109] at hlarge
  omega

private def omaExpected (t : ℕ) : ℕ :=
  if t = 12 ∨ t = 18 ∨ t = 24 then 5
  else if t = 96 ∨ t = 116 ∨ t = 120 then 7
  else if t = 984 ∨ t = 990 ∨ t = 996 then 13
  else if t = 8408 then 19
  else 0

private def omaCheckRow (r j : ℕ) : Bool :=
  omaLefts.all fun x =>
    decide
      (x.1 ≤ r →
       x.1 + r < 16384 →
       x.1 + r = x.2 * j →
       x.1 = omaExpected (x.1 + r))

private def omaBase (b : ℕ) : ℕ :=
  ([0, 54, 97, 135, 172, 207, 242, 278,
    309, 342, 375, 409, 439, 468, 502, 532,
    564, 594, 623, 651, 685, 708, 739, 775,
    801, 834, 857, 889, 916, 941, 973, 1002,
    1028, 1057, 1084, 1113, 1142, 1173,
    1199, 1229, 1254, 1283, 1310, 1336,
    1362, 1389, 1409, 1440, 1469, 1498,
    1526, 1555, 1580, 1605, 1633, 1659,
    1681, 1709, 1739, 1764, 1794, 1820,
    1848, 1877, 1900] : List ℕ).getD b 0

private def omaBlock : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, j, target =>
      decide (j = target)
  | n + 1, r, j, target =>
      if omaFastPrime r = true then
        omaCheckRow r (j + 1) &&
          omaBlock n (r + 1) (j + 1) target
      else
        omaBlock n (r + 1) j target

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem oma_blocks
    (b : ℕ) (hb : b < 64) :
    omaBlock 256 (256 * b)
      (omaBase b) (omaBase (b + 1)) = true := by
  interval_cases b <;> decide

private theorem oma_block_sound
    (n r j target : ℕ)
    (hbound : r + n ≤ 16384)
    (hcount : Nat.count Nat.Prime r = j)
    (hc : omaBlock n r j target = true) :
    Nat.count Nat.Prime (r + n) = target ∧
      ∀ q : ℕ, r ≤ q → q < r + n →
        q.Prime →
          omaCheckRow q (π q) = true := by
  induction n generalizing r j target with
  | zero =>
    constructor
    · have hj : j = target := by
        simpa [omaBlock] using hc
      simpa only [Nat.add_zero, hcount] using hj
    · intro q hlo hhi hq
      omega
  | succ n ih =>
    have hlt : r < 16384 := by omega
    by_cases hp : r.Prime
    · have hb : omaFastPrime r = true :=
        (oma_fastPrime_iff hlt).mpr hp
      have hparts :
          omaCheckRow r (j + 1) = true ∧
            omaBlock n (r + 1) (j + 1)
              target = true := by
        simpa [omaBlock, hb] using hc
      have hnext :
          Nat.count Nat.Prime (r + 1) = j + 1 := by
        rw [Nat.count_succ, hcount, if_pos hp]
      have hs :=
        ih (r + 1) (j + 1) target
          (by omega) hnext hparts.2
      constructor
      · rw [show r + (n + 1) =
            (r + 1) + n by omega]
        exact hs.1
      · intro q hlo hhi hq
        by_cases he : q = r
        · subst q
          change omaCheckRow r
            (Nat.count Nat.Prime (r + 1)) = true
          rw [hnext]
          exact hparts.1
        · exact hs.2 q
            (by omega) (by omega) hq
    · have hb : omaFastPrime r = false := by
        cases he : omaFastPrime r with
        | false => rfl
        | true =>
          exact
            (hp ((oma_fastPrime_iff hlt).mp he)).elim
      have hrest :
          omaBlock n (r + 1) j target = true := by
        simpa [omaBlock, hb] using hc
      have hnext :
          Nat.count Nat.Prime (r + 1) = j := by
        rw [Nat.count_succ, hcount,
          if_neg hp, Nat.add_zero]
      have hs :=
        ih (r + 1) j target
          (by omega) hnext hrest
      constructor
      · rw [show r + (n + 1) =
            (r + 1) + n by omega]
        exact hs.1
      · intro q hlo hhi hq
        have hne : q ≠ r := by
          intro he
          subst q
          exact hp hq
        exact hs.2 q (by omega) (by omega) hq

private theorem oma_base_correct
    (b : ℕ) (hb : b ≤ 64) :
    Nat.count Nat.Prime (256 * b) = omaBase b := by
  induction b with
  | zero => decide
  | succ b ih =>
    have hlt : b < 64 := by omega
    have h :=
      oma_block_sound
        256 (256 * b)
        (omaBase b) (omaBase (b + 1))
        (by omega)
        (ih (by omega))
        (oma_blocks b hlt)
    rw [Nat.mul_succ]
    exact h.1

private theorem oma_row_correct
    (r : ℕ) (hr : r < 16384)
    (hp : r.Prime) :
    omaCheckRow r (π r) = true := by
  let b := r / 256
  have hb : b < 64 := by
    dsimp [b]
    omega
  have hlo : 256 * b ≤ r := by
    dsimp [b]
    omega
  have hhi : r < 256 * b + 256 := by
    dsimp [b]
    omega
  have hs :=
    oma_block_sound
      256 (256 * b)
      (omaBase b) (omaBase (b + 1))
      (by omega)
      (oma_base_correct b (by omega))
      (oma_blocks b hb)
  exact hs.2 r hlo hhi hp

private theorem oma_pair_expected
    {total left right : ℕ}
    (ht : total < 16384)
    (hd : D total left right) :
    left = omaExpected total := by
  have hl := oma_left_bound ht hd
  obtain ⟨lp, rp, horder, hsum, hprod⟩ := hd
  have hr : right < 16384 := by omega
  have hmem :
      (left, π left) ∈ omaLefts :=
    oma_left_mem left lp hl
  have hcheck :=
    oma_row_correct right hr rp
  unfold omaCheckRow at hcheck
  have hentry :=
    (List.all_eq_true.mp hcheck)
      (left, π left) hmem
  have hprop :
      left ≤ right →
      left + right < 16384 →
      left + right = π left * π right →
      left = omaExpected (left + right) :=
    of_decide_eq_true hentry
  have hresult :=
    hprop (by omega) (by omega) (by omega)
  rw [show left + right = total by omega] at hresult
  exact hresult

theorem OMA.solution :
    OMA.R_oeis_a272860_R1.H2 := by
  intro total first second left right ht hfirst hleft
  exact
    (oma_pair_expected ht hfirst).trans
      (oma_pair_expected ht hleft).symm
