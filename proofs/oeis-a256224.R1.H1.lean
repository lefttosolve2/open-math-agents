import OMAReductions.R_oeis_a256224_R1

/-!
# OEIS A256224, step `R1.H1`: every `m` with `1 ≤ m ≤ 100` occurs

`f 0 = [3, 2, 1]` (newest term first) and `f (k + 1) = v :: f k`, where `v` is the least `m` not in
`f k` such that `gcd (y, m)` is a prime power and `gcd (x, m) = 1`, with `x` the newest and `y` the
second newest term.

* `ppB` is a prime power test that the kernel can evaluate: `g ≥ 2` and `g ∣ p ^ g` for the least
  divisor `p ≥ 2` of `g`, found by the fuel-bounded search `sdiv`. `ppB_iff` links it to
  `IsPrimePow`.
* `chk l m` decides the admissibility of `m` after the list `l` (`chk_iff`), and `allFail l v`
  says that no `m < v` is admissible. Together they pin down the `sInf` of a greedy step
  (`f_succ_of`).
* `verify vs l` checks a run of greedy steps with the claimed values `vs` (computed offline) and
  `f_steps` turns it into `f (k + vs.length) = vs.reverse ++ f k`.
* The first 200 steps are checked by `decide +kernel` in 9 chunks (`okN`), giving
  `f 200` explicitly. Every `m` in `[1, 100]` lies in that list (`allMem`), and the list is the
  reversed start of the sequence (`a_of_mem`, via `a_eq` and `rev_getD_le` of the reduction).
-/

namespace P6A256224

open OMA.S_oeis_a256224

/-! ### A prime power test that the kernel can evaluate -/

/-- `sdiv fuel d g` is the first `e ≥ d` with `g % e = 0`, trying at most `fuel` values. -/
def sdiv : ℕ → ℕ → ℕ → ℕ
  | 0, d, _ => d
  | fuel + 1, d, g => bif Nat.beq (g % d) 0 then d else sdiv fuel (d + 1) g

theorem le_sdiv : ∀ (fuel d g : ℕ), d ≤ sdiv fuel d g
  | 0, _, _ => le_rfl
  | fuel + 1, d, g => by
    unfold sdiv
    cases Nat.beq (g % d) 0
    · exact Nat.le_of_succ_le (le_sdiv fuel (d + 1) g)
    · exact le_rfl

theorem sdiv_min : ∀ (fuel d g e : ℕ), d ≤ e → e < sdiv fuel d g → g % e ≠ 0
  | 0, _, _, _, hde, he => absurd he (Nat.not_lt.2 hde)
  | fuel + 1, d, g, e, hde, he => by
    unfold sdiv at he
    cases h : Nat.beq (g % d) 0
    · rw [h, Bool.cond_false] at he
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact Nat.ne_of_beq_eq_false h
      · exact sdiv_min fuel (d + 1) g e hlt he
    · rw [h, Bool.cond_true] at he
      exact absurd he (Nat.not_lt.2 hde)

theorem sdiv_dvd : ∀ (fuel d g : ℕ), d ≤ g → g < d + fuel → g % sdiv fuel d g = 0
  | 0, _, _, h1, h2 => absurd h2 (by omega)
  | fuel + 1, d, g, h1, h2 => by
    unfold sdiv
    cases h : Nat.beq (g % d) 0
    · have hne : g % d ≠ 0 := Nat.ne_of_beq_eq_false h
      have hdg : d ≠ g := by
        rintro rfl
        exact hne (Nat.mod_self d)
      rw [Bool.cond_false]
      exact sdiv_dvd fuel (d + 1) g (by omega) (by omega)
    · rw [Bool.cond_true]
      exact Nat.eq_of_beq_eq_true h

/-- The least divisor `p ≥ 2` of `g`, for `g ≥ 2`. -/
def mf (g : ℕ) : ℕ := sdiv g 2 g

theorem mf_dvd (g : ℕ) (hg : 2 ≤ g) : mf g ∣ g :=
  Nat.dvd_of_mod_eq_zero (sdiv_dvd g 2 g hg (by omega))

theorem mf_prime (g : ℕ) (hg : 2 ≤ g) : (mf g).Prime :=
  Nat.prime_def_lt'.2 ⟨le_sdiv g 2 g, fun m hm2 hmlt hdvd =>
    sdiv_min g 2 g m hm2 hmlt (Nat.mod_eq_zero_of_dvd (hdvd.trans (mf_dvd g hg)))⟩

/-- Prime power test: `g ≥ 2` and `g ∣ p ^ g` for the least divisor `p ≥ 2` of `g`. -/
def ppB (g : ℕ) : Bool := Nat.blt 1 g && Nat.beq (Nat.pow (mf g) g % g) 0

theorem ppB_iff (g : ℕ) : ppB g = true ↔ IsPrimePow g := by
  rw [isPrimePow_nat_iff]
  unfold ppB
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.pow_eq]
  constructor
  · rintro ⟨hg, hmod⟩
    have hp := mf_prime g hg
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (Nat.dvd_of_mod_eq_zero hmod)
    refine ⟨mf g, k, hp, Nat.pos_of_ne_zero ?_, hk.symm⟩
    rintro rfl
    rw [pow_zero] at hk
    omega
  · rintro ⟨q, k, hq, hk, rfl⟩
    have hg : 1 < q ^ k := Nat.one_lt_pow (by omega) hq.one_lt
    refine ⟨hg, ?_⟩
    have hp := mf_prime _ hg
    have hpq : mf (q ^ k) = q :=
      (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow (mf_dvd _ hg))
    rw [hpq]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow q (Nat.lt_pow_self hq.one_lt).le)

/-! ### The greedy step, decided -/

/-- Boolean list membership. -/
def memB (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => Nat.beq x y || memB x l

theorem memB_iff (x : ℕ) : ∀ l : List ℕ, memB x l = true ↔ x ∈ l
  | [] => by simp [memB]
  | y :: l => by simp [memB, memB_iff x l]

/-- `m` is an admissible next term after the list `l` (newest term first). -/
def chk (l : List ℕ) (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd (l.getD 0 0) m) 1 && ppB (Nat.gcd (l.getD 1 0) m) && !memB m l

theorem chk_iff (l : List ℕ) (m : ℕ) : chk l m = true ↔
    (m ∉ l ∧ IsPrimePow (Nat.gcd (l.getD 1 0) m) ∧ Nat.gcd (l.getD 0 0) m = 1) := by
  rw [← ppB_iff, ← memB_iff]
  unfold chk
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  tauto

/-- No `m < v` is admissible after `l`. -/
def allFail (l : List ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => !chk l m && allFail l m

theorem allFail_spec (l : List ℕ) : ∀ v, allFail l v = true → ∀ m < v, chk l m = false
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | v + 1, h, m, hm => by
    unfold allFail at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | rfl
    · exact allFail_spec l v h.2 m hlt
    · exact h.1

theorem f_succ_of (k v : ℕ) (h1 : chk (f k) v = true) (h2 : allFail (f k) v = true) :
    f (k + 1) = v :: f k := by
  rw [OMA.R_oeis_a256224_R1.f_succ]
  congr 1
  have hv := (chk_iff _ _).1 h1
  have hne : ({m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1}).Nonempty := ⟨v, hv⟩
  apply le_antisymm (Nat.sInf_le hv)
  by_contra hlt
  rw [Nat.not_le] at hlt
  have h3 := allFail_spec _ _ h2 _ hlt
  rw [(chk_iff _ _).2 (Nat.sInf_mem hne)] at h3
  exact Bool.noConfusion h3

/-- Check a run of greedy steps with claimed values `vs`, starting after the list `l`. -/
def verify : List ℕ → List ℕ → Bool
  | [], _ => true
  | v :: vs, l => chk l v && allFail l v && verify vs (v :: l)

theorem f_steps : ∀ (vs l : List ℕ) (k : ℕ), f k = l → verify vs l = true →
    f (k + vs.length) = vs.reverse ++ l
  | [], l, k, hk, _ => by simpa using hk
  | v :: vs, l, k, hk, h => by
    unfold verify at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    subst hk
    have := f_steps vs (v :: f k) (k + 1) (f_succ_of k v h1 h2) h3
    rw [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      show k + (vs.length + 1) = k + 1 + vs.length by omega]
    exact this

theorem chunk (k n : ℕ) (C l l' : List ℕ) (hk : f k = l) (hv : verify C l = true)
    (hn : k + C.length = n) (hl : C.reverse ++ l = l') : f n = l' := by
  rw [← hn, ← hl]
  exact f_steps C l k hk hv

/-- Every `m` with `1 ≤ m ≤ n` is in `l`. -/
def allMem (l : List ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => memB (m + 1) l && allMem l m

theorem allMem_spec (l : List ℕ) : ∀ n, allMem l n = true → ∀ m, 1 ≤ m → m ≤ n → m ∈ l
  | 0, _, m, h1, h2 => absurd h2 (by omega)
  | n + 1, h, m, h1, h2 => by
    unfold allMem at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · exact allMem_spec l n h.2 m h1 (by omega)
    · rw [show m = n + 1 by omega]
      exact (memB_iff _ _).1 h.1

theorem a_of_mem (K m : ℕ) (hm : m ∈ f K) : ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hm)
  have hlen : (f K).reverse.length = K + 3 := by
    rw [List.length_reverse, (OMA.R_oeis_a256224_R1.inv K).2.2.2.1]
  refine ⟨i + 1, by omega, ?_⟩
  rcases Nat.lt_or_ge i K with hle | hgt
  · rw [OMA.R_oeis_a256224_R1.a_eq (i + 1) K (by omega), Nat.add_sub_cancel,
      List.getD_eq_getElem _ _ hi, hix]
  · unfold a
    rw [Nat.add_sub_cancel, OMA.R_oeis_a256224_R1.rev_getD_le K (i + 1) i (by omega) (by omega),
      List.getD_eq_getElem _ _ hi, hix]

/-! ### The computed start of the sequence -/
/-- The first three terms, newest first. -/
def S0 : List ℕ := [3, 2, 1]

/-- The greedy values number 1 to 67. -/
def C1 : List ℕ :=
  [4, 9, 8, 15, 14, 5, 6, 25, 16, 35, 12, 7, 10, 21, 22, 27, 11, 18, 55, 26, 33, 13, 24, 65, 28,
    39, 20, 51, 32, 17, 30, 119, 38, 49, 19, 42, 95, 34, 45, 44, 57, 40, 63, 46, 75, 23, 36, 115,
    52, 69, 50, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 48, 91, 74, 105]

/-- `f 67`. -/
def S1 : List ℕ :=
  [105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75,
    46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13,
    33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]

theorem ok1 : verify C1 S0 = true := by decide +kernel

theorem f1 : f 67 = S1 :=
  chunk 0 67 C1 S0 S1 rfl ok1 rfl (by decide +kernel)

/-- The greedy values number 68 to 95. -/
def C2 : List ℕ :=
  [37, 54, 185, 76, 85, 66, 125, 82, 135, 41, 70, 123, 86, 111, 43, 60, 301, 88, 129, 80, 117,
    92, 141, 98, 47, 72, 235, 104]

/-- `f 95`. -/
def S2 : List ℕ :=
  [104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82,
    125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56,
    81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17,
    32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5,
    14, 15, 8, 9, 4, 3, 2, 1]

theorem ok2 : verify C2 S1 = true := by decide +kernel

theorem f2 : f 95 = S2 :=
  chunk 67 95 C2 S1 S2 f1 ok2 rfl (by decide +kernel)

/-- The greedy values number 96 to 117. -/
def C3 : List ℕ :=
  [145, 84, 155, 94, 165, 106, 121, 53, 110, 159, 112, 153, 100, 147, 116, 133, 78, 161, 118,
    175, 59, 90]

/-- `f 117`. -/
def S3 : List ℕ :=
  [90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155,
    84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41,
    135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62,
    87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119,
    30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16,
    25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]

theorem ok3 : verify C3 S2 = true := by decide +kernel

theorem f3 : f 117 = S3 :=
  chunk 95 117 C3 S2 S3 f2 ok3 rfl (by decide +kernel)

/-- The greedy values number 118 to 134. -/
def C4 : List ℕ :=
  [413, 122, 177, 61, 96, 305, 124, 183, 128, 171, 130, 189, 134, 195, 67, 102, 335]

/-- `f 134`. -/
def S4 : List ℕ :=
  [335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175,
    118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145,
    104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82,
    125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56,
    81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17,
    32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5,
    14, 15, 8, 9, 4, 3, 2, 1]

theorem ok4 : verify C4 S3 = true := by decide +kernel

theorem f4 : f 134 = S4 :=
  chunk 117 134 C4 S3 S4 f3 ok4 rfl (by decide +kernel)

/-- The greedy values number 135 to 150. -/
def C5 : List ℕ :=
  [142, 201, 71, 108, 355, 136, 205, 114, 215, 146, 225, 73, 126, 365, 148, 219]

/-- `f 150`. -/
def S5 : List ℕ :=
  [219, 148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67,
    195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161,
    78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235,
    72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66,
    85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69,
    52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20,
    39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8,
    9, 4, 3, 2, 1]

theorem ok5 : verify C5 S4 = true := by decide +kernel

theorem f5 : f 150 = S5 :=
  chunk 134 150 C5 S4 S5 f4 ok5 rfl (by decide +kernel)

/-- The greedy values number 151 to 166. -/
def C6 : List ℕ :=
  [140, 207, 152, 213, 154, 237, 143, 79, 132, 395, 164, 245, 138, 203, 158, 217]

/-- `f 166`. -/
def S6 : List ℕ :=
  [217, 158, 203, 138, 245, 164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219, 148, 365,
    126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189,
    130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116,
    147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141,
    92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54,
    37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23,
    75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24,
    13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]

theorem ok6 : verify C6 S5 = true := by decide +kernel

theorem f6 : f 166 = S6 :=
  chunk 150 166 C6 S5 S6 f5 ok6 rfl (by decide +kernel)

/-- The greedy values number 167 to 180. -/
def C7 : List ℕ :=
  [120, 259, 166, 231, 83, 144, 415, 172, 249, 160, 243, 176, 255, 178]

/-- `f 180`. -/
def S7 : List ℕ :=
  [178, 255, 176, 243, 160, 249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138, 245,
    164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219, 148, 365, 126, 73, 225, 146, 215,
    114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124,
    305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159,
    110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88,
    301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48,
    77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57,
    44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18,
    11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]

theorem ok7 : verify C7 S6 = true := by decide +kernel

theorem f7 : f 180 = S7 :=
  chunk 166 180 C7 S6 S7 f6 ok7 rfl (by decide +kernel)

/-- The greedy values number 181 to 195. -/
def C8 : List ℕ :=
  [187, 89, 170, 267, 182, 261, 169, 150, 221, 184, 247, 162, 209, 188, 253]

/-- `f 195`. -/
def S8 : List ℕ :=
  [253, 188, 209, 162, 247, 184, 221, 150, 169, 261, 182, 267, 170, 89, 187, 178, 255, 176, 243,
    160, 249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138, 245, 164, 395, 132, 79,
    143, 237, 154, 213, 152, 207, 140, 219, 148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355,
    108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177,
    122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106,
    165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86,
    123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58,
    31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19,
    49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7,
    12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]

theorem ok8 : verify C8 S7 = true := by decide +kernel

theorem f8 : f 195 = S8 :=
  chunk 180 195 C8 S7 S8 f7 ok8 rfl (by decide +kernel)

/-- The greedy values number 196 to 200. -/
def C9 : List ℕ :=
  [156, 275, 194, 265, 97]

/-- `f 200`. -/
def S9 : List ℕ :=
  [97, 265, 194, 275, 156, 253, 188, 209, 162, 247, 184, 221, 150, 169, 261, 182, 267, 170, 89,
    187, 178, 255, 176, 243, 160, 249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138,
    245, 164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219, 148, 365, 126, 73, 225, 146,
    215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183,
    124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112,
    159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129,
    88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91,
    48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40,
    57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55,
    18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]

theorem ok9 : verify C9 S8 = true := by decide +kernel

theorem f9 : f 200 = S9 :=
  chunk 195 200 C9 S8 S9 f8 ok9 rfl (by decide +kernel)

theorem allMemS : allMem S9 100 = true := by decide +kernel

end P6A256224

theorem OMA.solution : OMA.R_oeis_a256224_R1.H1 := by
  intro m hm1 hm100
  apply P6A256224.a_of_mem 200 m
  rw [P6A256224.f9]
  exact P6A256224.allMem_spec _ 100 P6A256224.allMemS m hm1 hm100
