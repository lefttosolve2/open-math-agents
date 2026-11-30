import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
# Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H3

Hypothesis H3 of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1`: unitary perfect numbers
`n = 2 ^ a * 5 ^ 2 * (simple odd primes)` such that `47 ∣ n` have `a ≤ 63`.

Credit: @aroth01. The base lemmas (`facts`, `path_bound`, `tail_bound`, `exists_child`, `kernel_balance_one`, ...)
are those of reductions `...R1.H2.R1.H1.R1` and `...R1.H2.R1.H1.R1.H2.R1`.

Setting. `P` is the set of simple odd primes (5 is not one of them). `13 ∣ 1 + 5 ^ 2` is a simple prime that
divides no `p + 1`, and `7` divides only `13 + 1`. Then `47` and `3` (which divides `47 + 1`) are simple primes. Every simple prime `p` has
`p + 1 = 2 ^ i * 5 ^ j * d` with `d` a product of distinct simple primes, each dividing only this `p + 1`. Ledger:
`5 ^ 3` does not divide the product of the `p + 1`. Balance: the product of the `1 + 1 / p` times
`(1 + 1 / 2 ^ a) * (26 / 25)` is `2`.

Proof. A q2 over statements `St P X Y N`: the members of the list `X` are simple primes, those of `Y` are
not, and every simple prime below `N` is in `X`.
* `q117` / `q118`: a simple prime `p` of the window `[N, 2 * N - 1)` outside `X` has all the odd prime factors
  of `p + 1` below `N`, hence in `X` and open (dividing no `x + 1` with `x` in `X`), so `p` is one of the finitely
  many candidates `2 ^ i * 5 ^ j * d - 1`; and it is not `q73` (a candidate is q73 when it is in `X` or `Y` or
  fails a small-factor or Fermat test, which a prime passes).
* `up_kill`: the weight of `X` alone is at least `2`.
* `q116`: the unknown simple primes are at least `N` and lie on disjoint paths (`path_bound`) that start at a
  parent of an open member of `X`, at a prime `q` with `5 ∣ q + 1` (the ledger bounds their number) or at a
  Mersenne prime (`tail_bound`); so their weight is at most
  `((N + 1) / (N - 1)) ^ (q3 + ledger) * (N + 1) / (N - 3)`, which is too small.
* `q2` runs this as a program: it splits on the least live candidate `y` (with `y` the closure moves to `y`,
  without it the q2 stays in the window), and `q114` proves that `q2 ... = true` refutes the state.
The kernel evaluates the q2 (`decide +kernel`). To keep each evaluation small the q2 is cut into 49
pieces (Section 7): a piece stops at the states (`holes`) where other pieces start. The cut was computed by a
script; nothing about it is trusted.
-/

namespace OMA.P_Erdos1052_z5_e2_part3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def q6 (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => q6 N t ++ ((q6 N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `q62 v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def q62 (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (q62 v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (q62 v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && q62 v 8 3 (v - 1) != 1 % v)))

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def q3 (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def q10 (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 13 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def q0 (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `5 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `5 ^ j * d ≤ N`, the only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)`. -/
def q60 (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 3).filter (fun j => (5 ^ j * S) % 5 ^ 3 != 0)).flatMap (fun j =>
    (q6 (N / 5 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def q4 (X : List ℕ) (N : ℕ) : List ℕ := q60 (q3 X) (q0 X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def q73 (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def q57 : List ℕ → Option ℕ
  | [] => none
  | v :: t => match q57 t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not q73, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def q7 (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match q57 l with
    | none => none
    | some v => if q73 X Y v then q7 X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 25 * Pi) (26 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (q0 X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def q9 (S : ℕ) : ℕ :=
  if (5 ^ 1 * S) % 5 ^ 3 == 0 then 0 else if (5 ^ 2 * S) % 5 ^ 3 == 0 then 1 else 2

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def q5 (X : List ℕ) : ℕ := q9 (q0 X)

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def q112 (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 26 * S * (N + 1) ^ (O.length + q9 S + 1))
      (2 * 2 ^ 64 * 25 * Pi * (N - 1) ^ (O.length + q9 S) * (N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := q112 (q3 X) (q0 X) X.prod N

-- Section 2. The setting and the state of the q2.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 26 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  led : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem q8 (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ q6 N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold q6
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', q8 N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (q8 N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem q55 (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → q62 v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold q62
    rw [q55 v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem q115 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, q55 p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [q55 p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem q56 : ∀ l : List ℕ, q57 l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold q57 at h
    split at h <;> exact absurd h (by simp)

theorem q15 : ∀ (l : List ℕ) (y : ℕ), q57 l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [q57] at h
  | v :: t, y, h => by
    unfold q57 at h
    split at h
    · rename_i hn
      have ht := q56 t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := q15 t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem q11 (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, q11 v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem q58 {X Y : List ℕ} {y v : ℕ} (h : q73 X (y :: Y) v = false) : q73 X Y v = false ∧ v ≠ y := by
  unfold q73 at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(q11 v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, q11] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem q12 (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    q7 X Y f l = some (y, r) →
    y ∈ l ∧ q73 X Y y = false ∧ (∀ v ∈ l, q73 X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, q73 X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [q7] at h
  | f + 1, l, y, r, h => by
    unfold q7 at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := q15 l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := q12 X Y f _ y r h
        have hne : ∀ w ∈ l, q73 X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem q13 (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → q7 X Y f l = none →
    ∀ v ∈ l, q73 X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold q7 at h
    split at h
    · rename_i hn
      rw [q56 l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := q15 l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := q13 X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem q61 {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem q63 {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ q3 X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h13, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem q59 (y : ℕ) (X : List ℕ) : q3 (y :: X) = q10 y X (q3 X) := by
  unfold q3 q10
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 13 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 13 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem q54 {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = q0 X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem q16 {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * q0 X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← q54 hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem q14 {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 3 ∣ 5 ^ a * s) : 5 ^ 3 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem q74 {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem q117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ q4 X N ∧ q73 X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ q3 X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine q63 hcX (fun e => C.hc13 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (q3 X).prod := q61
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 5 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ q6 (N / 5 ^ j) (q3 X) := q8 _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 5 ^ 3 ∣ 5 ^ j * q0 X := fun h2 => by
    have h3 : 5 ^ j * q0 X ∣ (p + 1) * q0 X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := q16 hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
    rw [q74 hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold q4 q60
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold q73
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, q115 hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, q11] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, q11] at hc
      exact hY p hc hp

theorem q118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ q4 X N, q73 X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := q117 C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [q54 hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < q0 X := by
    unfold q0
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * q0 X) :=
    calc 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 25 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * q0 X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * q0 X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * q0 X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem q113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 26 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem q53 : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (q0 X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [q0]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := q53 t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold q0 at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem q75 {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 26 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 25 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 26 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 25 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem q116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, q112, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 26 * q0 X * (N + 1) ^ ((q3 X).length + q5 X + 1) <
    2 * 2 ^ 64 * 25 * X.prod * (N - 1) ^ ((q3 X).length + q5 X) * (N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ q3 X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine q63 hcX (fun e => C.hc13 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (q3 X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (q3 X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 3 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * q0 X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := q16 hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ q5 X := by
    unfold q5 q9
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact q14 (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact q14 (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact q14 (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((q3 X).length + q5 X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((q3 X).length + q5 X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, q53 X hXpos] at hsplitP
  have hbal := q113 C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := q75 hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (q0 X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
      ((q0 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((q0 X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((q3 X).length + q5 X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (q0 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (q0 X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((q3 X).length + q5 X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
        ((q0 X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((q0 X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((q3 X).length + q5 X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The q2, run by the kernel.

/-- The q2 with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the q2 goes on in the same window. -/
def q2 (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || q112 O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match q7 X Y (l.length + 1) l with
      | none => q2 holes f X Y (2 * N - 1) O S Pi (q60 O S (2 * N - 1))
      | some (y, r) =>
        q2 holes f (y :: X) Y y (q10 y X O) ((y + 1) * S) (y * Pi)
            (q60 (q10 y X O) ((y + 1) * S) y) &&
          q2 holes f X (y :: Y) N O S Pi r

theorem q114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = q3 X → S = q0 X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ q4 X N, q73 X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ q4 X N) →
      q2 holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [q2] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold q2 at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact q116 C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := q13 X Y _ _ (Nat.lt_succ_self _) hnone
        refine q114 C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (q118 C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := q12 X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold q4 q60 at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold q73 at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(q11 y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := q118 C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : q60 (q10 y X (q3 X)) ((y + 1) * q0 X) y = q4 (y :: X) y := by
            unfold q4
            rw [q59]
            rfl
          exact q114 C holes hh f (y :: X) Y y _ _ _ _ (q59 y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact q114 C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (q58 hd).1) (q58 hd).1 (q58 hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the q2, started at a state with the candidates of its window. -/
theorem q1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : q2 holes f X Y N (q3 X) (q0 X) X.prod (q4 X N) = true) : St P X Y N → False :=
  q114 C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h

-- Section 7. The pieces of the q2 (written by a script; each `c` theorem is one kernel evaluation).

def q17 : List ℕ := [2096893, 1048447, 524287, 131071, 40063, 31231, 8191, 6007, 751, 313, 157, 151, 127,
    79, 61, 31, 19, 3, 47, 7, 13]
def q76 : List ℕ := [4194271, 1048573, 262111, 16381, 15493, 4831, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c43461 : q2 []
    100000 q17 q76 4193785 (q3 q17) (q0 q17) q17.prod (q4 q17 4193785) = true := by
  decide +kernel

theorem d43461 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q17 q76 4193785 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c43461

def q18 : List ℕ := [1048447, 524287, 131071, 40063, 31231, 8191, 6007, 751, 313, 157, 151, 127, 79, 61,
    31, 19, 3, 47, 7, 13]
def q77 : List ℕ := [1048573, 262111, 16381, 15493, 4831, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c43251 : q2 [(q17, q76, 4193785)]
    100000 q18 q77 2096893 (q3 q18) (q0 q18) q18.prod (q4 q18 2096893) = true := by
  decide +kernel

theorem d43251 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q18 q77 2096893 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d43461 C) _ _ _ _ (by norm_num) c43251

def q19 : List ℕ := [16381, 8191, 6007, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47, 7, 13]
def q78 : List ℕ := [131071, 40063, 31231, 15493, 4831, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c42190 : q2 []
    100000 q19 q78 262081 (q3 q19) (q0 q19) q19.prod (q4 q19 262081) = true := by
  decide +kernel

theorem d42190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q19 q78 262081 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c42190

def q20 : List ℕ := [8191, 6007, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47, 7, 13]
def q79 : List ℕ := [4831, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c41966 : q2 [(q19, q78, 262081), (q18, q77, 2096893)]
    100000 q20 q79 8191 (q3 q20) (q0 q20) q20.prod (q4 q20 8191) = true := by
  decide +kernel

theorem d41966 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q20 q79 8191 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d42190 C
    · exact d43251 C) _ _ _ _ (by norm_num) c41966

def q21 : List ℕ := [318007, 262111, 154591, 131071, 8191, 4831, 751, 313, 157, 151, 127, 79, 61, 31, 19,
    3, 47, 7, 13]
def q80 : List ℕ := [190753, 91621, 40063, 31231, 16381, 15493, 9661, 6007, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c38718 : q2 []
    100000 q21 q80 318007 (q3 q21) (q0 q21) q21.prod (q4 q21 318007) = true := by
  decide +kernel

theorem d38718 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q21 q80 318007 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c38718

def q22 : List ℕ := [190753, 154591, 131071, 8191, 4831, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47,
    7, 13]
def q81 : List ℕ := [91621, 40063, 31231, 16381, 15493, 9661, 6007, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c37912 : q2 []
    100000 q22 q81 190753 (q3 q22) (q0 q22) q22.prod (q4 q22 190753) = true := by
  decide +kernel

theorem d37912 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q22 q81 190753 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c37912

def q23 : List ℕ := [131071, 8191, 4831, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47, 7, 13]
def q82 : List ℕ := [91621, 40063, 31231, 16381, 15493, 9661, 6007, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c37910 : q2 [(q22, q81, 190753), (q21, q80, 318007)]
    100000 q23 q82 131071 (q3 q23) (q0 q23) q23.prod (q4 q23 131071) = true := by
  decide +kernel

theorem d37910 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q23 q82 131071 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d37912 C
    · exact d38718 C) _ _ _ _ (by norm_num) c37910

def q24 : List ℕ := [91621, 8191, 4831, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47, 7, 13]
def q83 : List ℕ := [131071, 40063, 31231, 16381, 15493, 9661, 6007, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c37067 : q2 []
    100000 q24 q83 91621 (q3 q24) (q0 q24) q24.prod (q4 q24 91621) = true := by
  decide +kernel

theorem d37067 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q24 q83 91621 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c37067

def q25 : List ℕ := [131071, 91621, 8191, 4831, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47, 7, 13]
def q84 : List ℕ := [40063, 31231, 16381, 15493, 9661, 6007, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c36062 : q2 []
    100000 q25 q84 131071 (q3 q25) (q0 q25) q25.prod (q4 q25 131071) = true := by
  decide +kernel

theorem d36062 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q25 q84 131071 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c36062

def q26 : List ℕ := [40063, 8191, 4831, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47, 7, 13]
def q85 : List ℕ := [262111, 190753, 154591, 131071, 91621, 31231, 16381, 15493, 9661, 6007, 2503, 1951,
    487, 37, 5]

set_option maxHeartbeats 0 in
theorem c35250 : q2 []
    100000 q26 q85 320497 (q3 q26) (q0 q26) q26.prod (q4 q26 320497) = true := by
  decide +kernel

theorem d35250 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q26 q85 320497 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c35250

def q27 : List ℕ := [4831, 751, 313, 157, 151, 127, 79, 61, 31, 19, 3, 47, 7, 13]
def q86 : List ℕ := [6007, 2503, 1951, 487, 37, 5]

set_option maxHeartbeats 0 in
theorem c35225 : q2 [(q26, q85, 320497), (q25, q84, 131071), (q24, q83, 91621),
    (q23, q82, 131071)]
    100000 q27 q86 4831 (q3 q27) (q0 q27) q27.prod (q4 q27 4831) = true := by
  decide +kernel

theorem d35225 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q27 q86 4831 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d35250 C
    · exact d36062 C
    · exact d37067 C
    · exact d37910 C) _ _ _ _ (by norm_num) c35225

def q28 : List ℕ := [127, 79, 61, 31, 19, 3, 47, 7, 13]
def q87 : List ℕ := [37, 5]

set_option maxHeartbeats 0 in
theorem c35208 : q2 [(q27, q86, 4831), (q20, q79, 8191)]
    100000 q28 q87 127 (q3 q28) (q0 q28) q28.prod (q4 q28 127) = true := by
  decide +kernel

theorem d35208 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q28 q87 127 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d35225 C
    · exact d41966 C) _ _ _ _ (by norm_num) c35208

def q29 : List ℕ := [79, 37, 31, 19, 3, 47, 7, 13]
def q88 : List ℕ := [73, 61, 5]

set_option maxHeartbeats 0 in
theorem c34316 : q2 []
    100000 q29 q88 79 (q3 q29) (q0 q29) q29.prod (q4 q29 79) = true := by
  decide +kernel

theorem d34316 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q29 q88 79 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c34316

def q30 : List ℕ := [8191, 6007, 751, 79, 73, 37, 31, 19, 3, 47, 7, 13]
def q89 : List ℕ := [16381, 10111, 9343, 3967, 991, 631, 157, 127, 61, 5]

set_option maxHeartbeats 0 in
theorem c32061 : q2 []
    100000 q30 q89 32761 (q3 q30) (q0 q30) q30.prod (q4 q30 32761) = true := by
  decide +kernel

theorem d32061 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q30 q89 32761 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c32061

def q31 : List ℕ := [79, 73, 37, 31, 19, 3, 47, 7, 13]
def q90 : List ℕ := [631, 157, 127, 61, 5]

set_option maxHeartbeats 0 in
theorem c32006 : q2 [(q30, q89, 32761)]
    100000 q31 q90 625 (q3 q31) (q0 q31) q31.prod (q4 q31 625) = true := by
  decide +kernel

theorem d32006 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q31 q90 625 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d32061 C) _ _ _ _ (by norm_num) c32006

def q32 : List ℕ := [1202743, 524287, 150343, 131071, 18793, 16381, 9397, 8191, 6007, 5113, 2557, 1951,
    1279, 751, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q91 : List ℕ := [4194271, 3995647, 1048573, 249727, 40903, 15607, 739, 487, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c29257 : q2 []
    100000 q32 q91 9621937 (q3 q32) (q0 q32) q32.prod (q4 q32 9621937) = true := by
  decide +kernel

theorem d29257 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q32 q91 9621937 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c29257

def q33 : List ℕ := [524287, 150343, 131071, 18793, 16381, 9397, 8191, 6007, 5113, 2557, 1951, 1279, 751,
    127, 61, 37, 31, 19, 3, 47, 7, 13]
def q92 : List ℕ := [249727, 40903, 15607, 739, 487, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c28417 : q2 [(q32, q91, 9621937)]
    100000 q33 q92 1048573 (q3 q33) (q0 q33) q33.prod (q4 q33 1048573) = true := by
  decide +kernel

theorem d28417 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q33 q92 1048573 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d29257 C) _ _ _ _ (by norm_num) c28417

def q34 : List ℕ := [18793, 15607, 9397, 8191, 6007, 5113, 2557, 1951, 1279, 751, 127, 61, 37, 31, 19, 3,
    47, 7, 13]
def q93 : List ℕ := [40903, 16381, 739, 487, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c27425 : q2 []
    100000 q34 q93 75169 (q3 q34) (q0 q34) q34.prod (q4 q34 75169) = true := by
  decide +kernel

theorem d27425 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q34 q93 75169 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c27425

def q35 : List ℕ := [5113, 2557, 1951, 1279, 751, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q94 : List ℕ := [739, 487, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c27358 : q2 [(q34, q93, 75169), (q33, q92, 1048573)]
    100000 q35 q94 5113 (q3 q35) (q0 q35) q35.prod (q4 q35 5113) = true := by
  decide +kernel

theorem d27358 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q35 q94 5113 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d27425 C
    · exact d28417 C) _ _ _ _ (by norm_num) c27358

def q36 : List ℕ := [127, 61, 37, 31, 19, 3, 47, 7, 13]
def q95 : List ℕ := [487, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c27254 : q2 [(q35, q94, 5113)]
    100000 q36 q95 505 (q3 q36) (q0 q36) q36.prod (q4 q36 505) = true := by
  decide +kernel

theorem d27254 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q36 q95 505 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d27358 C) _ _ _ _ (by norm_num) c27254

def q37 : List ℕ := [15583, 8191, 5113, 2557, 1279, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q96 : List ℕ := [9397, 751, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c25896 : q2 []
    100000 q37 q96 15583 (q3 q37) (q0 q37) q37.prod (q4 q37 15583) = true := by
  decide +kernel

theorem d25896 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q37 q96 15583 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c25896

def q38 : List ℕ := [18793, 9397, 8191, 5113, 2557, 1279, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q97 : List ℕ := [16381, 15583, 751, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c24896 : q2 []
    100000 q38 q97 37585 (q3 q38) (q0 q38) q38.prod (q4 q38 37585) = true := by
  decide +kernel

theorem d24896 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q38 q97 37585 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c24896

def q39 : List ℕ := [2557, 1279, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q98 : List ℕ := [751, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c24412 : q2 [(q38, q97, 37585), (q37, q96, 15583)]
    100000 q39 q98 5113 (q3 q39) (q0 q39) q39.prod (q4 q39 5113) = true := by
  decide +kernel

theorem d24412 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q39 q98 5113 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d24896 C
    · exact d25896 C) _ _ _ _ (by norm_num) c24412

def q40 : List ℕ := [47353, 23677, 15583, 11839, 8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q99 : List ℕ := [16381, 10159, 9739, 9397, 6007, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c22495 : q2 []
    100000 q40 q99 94705 (q3 q40) (q0 q40) q40.prod (q4 q40 94705) = true := by
  decide +kernel

theorem d22495 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q40 q99 94705 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c22495

def q41 : List ℕ := [8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q100 : List ℕ := [9739, 9397, 6007, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c21816 : q2 [(q40, q99, 94705)]
    100000 q41 q100 8191 (q3 q41) (q0 q41) q41.prod (q4 q41 8191) = true := by
  decide +kernel

theorem d21816 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q41 q100 8191 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d22495 C) _ _ _ _ (by norm_num) c21816

def q42 : List ℕ := [131071, 75181, 38953, 37591, 19477, 9739, 8191, 751, 487, 127, 61, 37, 31, 19, 3, 47,
    7, 13]
def q101 : List ℕ := [16381, 9397, 6007, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c20778 : q2 []
    100000 q42 q101 131071 (q3 q42) (q0 q42) q42.prod (q4 q42 131071) = true := by
  decide +kernel

theorem d20778 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q42 q101 131071 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c20778

def q43 : List ℕ := [524287, 327619, 131071, 18793, 16381, 9397, 8191, 751, 487, 127, 61, 37, 31, 19, 3,
    47, 7, 13]
def q102 : List ℕ := [1048573, 240319, 150343, 81919, 38959, 20479, 15583, 9739, 6007, 5119, 2539, 1279,
    739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c18618 : q2 []
    100000 q43 q102 2097145 (q3 q43) (q0 q43) q43.prod (q4 q43 2097145) = true := by
  decide +kernel

theorem d18618 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q43 q102 2097145 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c18618

def q44 : List ℕ := [9397, 8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q103 : List ℕ := [15583, 9739, 6007, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c18547 : q2 [(q43, q102, 2097145)]
    100000 q44 q103 9397 (q3 q44) (q0 q44) q44.prod (q4 q44 9397) = true := by
  decide +kernel

theorem d18547 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q44 q103 9397 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d18618 C) _ _ _ _ (by norm_num) c18547

def q45 : List ℕ := [131071, 20479, 15583, 9397, 8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q104 : List ℕ := [18793, 16381, 9739, 6007, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c17562 : q2 []
    100000 q45 q104 131071 (q3 q45) (q0 q45) q45.prod (q4 q45 131071) = true := by
  decide +kernel

theorem d17562 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q45 q104 131071 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c17562

def q46 : List ℕ := [18793, 15583, 9397, 8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q105 : List ℕ := [163819, 150343, 131071, 81919, 20479, 16381, 9739, 6007, 5119, 2539, 1279, 739, 79,
    73, 5]

set_option maxHeartbeats 0 in
theorem c16754 : q2 []
    100000 q46 q105 150337 (q3 q46) (q0 q46) q46.prod (q4 q46 150337) = true := by
  decide +kernel

theorem d16754 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q46 q105 150337 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c16754

def q47 : List ℕ := [150343, 18793, 15583, 9397, 8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q106 : List ℕ := [311659, 262111, 240319, 163819, 131071, 81919, 20479, 16381, 9739, 6007, 5119, 2539,
    1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c15609 : q2 []
    100000 q47 q106 300685 (q3 q47) (q0 q47) q47.prod (q4 q47 300685) = true := by
  decide +kernel

theorem d15609 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q47 q106 300685 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c15609

def q48 : List ℕ := [131071, 18793, 15583, 9397, 8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q107 : List ℕ := [311659, 262111, 240319, 163819, 150343, 81919, 20479, 16381, 9739, 6007, 5119, 2539,
    1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c14468 : q2 []
    100000 q48 q107 524281 (q3 q48) (q0 q48) q48.prod (q4 q48 524281) = true := by
  decide +kernel

theorem d14468 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q48 q107 524281 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c14468

def q49 : List ℕ := [8191, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q108 : List ℕ := [6007, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c13949 : q2 [(q48, q107, 524281), (q47, q106, 300685), (q46, q105, 150337),
    (q45, q104, 131071), (q44, q103, 9397), (q42, q101, 131071), (q41, q100, 8191)]
    100000 q49 q108 8191 (q3 q49) (q0 q49) q49.prod (q4 q49 8191) = true := by
  decide +kernel

theorem d13949 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q49 q108 8191 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d14468 C
    · exact d15609 C
    · exact d16754 C
    · exact d17562 C
    · exact d18547 C
    · exact d20778 C
    · exact d21816 C) _ _ _ _ (by norm_num) c13949

def q50 : List ℕ := [9397, 6007, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q109 : List ℕ := [9739, 8191, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c12585 : q2 []
    100000 q50 q109 9397 (q3 q50) (q0 q50) q50.prod (q4 q50 9397) = true := by
  decide +kernel

theorem d12585 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q50 q109 9397 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c12585

def q51 : List ℕ := [131071, 81919, 75181, 37591, 8191, 6007, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7,
    13]
def q110 : List ℕ := [38959, 36037, 20479, 16381, 15583, 11839, 10159, 9739, 9397, 5119, 2539, 1279, 739,
    79, 73, 5]

set_option maxHeartbeats 0 in
theorem c10655 : q2 []
    100000 q51 q110 131071 (q3 q51) (q0 q51) q51.prod (q4 q51 131071) = true := by
  decide +kernel

theorem d10655 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q51 q110 131071 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c10655

def q52 : List ℕ := [8191, 6007, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def q111 : List ℕ := [36037, 20479, 16381, 15583, 11839, 10159, 9739, 9397, 5119, 2539, 1279, 739, 79, 73,
    5]

set_option maxHeartbeats 0 in
theorem c10348 : q2 [(q51, q110, 131071)]
    100000 q52 q111 32761 (q3 q52) (q0 q52) q52.prod (q4 q52 32761) = true := by
  decide +kernel

theorem d10348 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q52 q111 32761 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d10655 C) _ _ _ _ (by norm_num) c10348

def q64 : List ℕ := [1048447, 655351, 524287, 131071, 81919, 72073, 36037, 8191, 6007, 751, 487, 127, 61,
    37, 31, 19, 3, 47, 7, 13]
def y8442 : List ℕ := [262111, 40639, 20479, 16381, 15583, 11839, 10159, 9739, 9397, 5119, 2539, 1279, 739,
    79, 73, 5]

set_option maxHeartbeats 0 in
theorem c8442 : q2 []
    100000 q64 y8442 1048447 (q3 q64) (q0 q64) q64.prod (q4 q64 1048447) = true := by
  decide +kernel

theorem d8442 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q64 y8442 1048447 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c8442

def q65 : List ℕ := [131071, 81919, 72073, 36037, 8191, 6007, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y7782 : List ℕ := [40639, 20479, 16381, 15583, 11839, 10159, 9739, 9397, 5119, 2539, 1279, 739, 79, 73,
    5]

set_option maxHeartbeats 0 in
theorem c7782 : q2 [(q64, y8442, 1048447)]
    100000 q65 y7782 131071 (q3 q65) (q0 q65) q65.prod (q4 q65 131071) = true := by
  decide +kernel

theorem d7782 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q65 y7782 131071 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d8442 C) _ _ _ _ (by norm_num) c7782

def q66 : List ℕ := [36037, 8191, 6007, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y7434 : List ℕ := [20479, 16381, 15583, 11839, 10159, 9739, 9397, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c7434 : q2 [(q65, y7782, 131071)]
    100000 q66 y7434 36037 (q3 q66) (q0 q66) q66.prod (q4 q66 36037) = true := by
  decide +kernel

theorem d7434 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q66 y7434 36037 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d7782 C) _ _ _ _ (by norm_num) c7434

def q67 : List ℕ := [524287, 15583, 8191, 6007, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y5353 : List ℕ := [444517, 311659, 262111, 189439, 163819, 131071, 93979, 81919, 40639, 37591, 20479,
    16381, 11839, 10159, 9739, 9397, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c5353 : q2 []
    100000 q67 y5353 524287 (q3 q67) (q0 q67) q67.prod (q4 q67 524287) = true := by
  decide +kernel

theorem d5353 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q67 y5353 524287 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c5353

def q68 : List ℕ := [8191, 6007, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y5265 : List ℕ := [11839, 10159, 9739, 9397, 5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c5265 : q2 [(q67, y5353, 524287), (q66, y7434, 36037), (q52, q111, 32761)]
    100000 q68 y5265 8191 (q3 q68) (q0 q68) q68.prod (q4 q68 8191) = true := by
  decide +kernel

theorem d5265 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q68 y5265 8191 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d5353 C
    · exact d7434 C
    · exact d10348 C) _ _ _ _ (by norm_num) c5265

def q69 : List ℕ := [751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y5255 : List ℕ := [5119, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c5255 : q2 [(q68, y5265, 8191), (q50, q109, 9397), (q49, q108, 8191)]
    100000 q69 y5255 6001 (q3 q69) (q0 q69) q69.prod (q4 q69 6001) = true := by
  decide +kernel

theorem d5255 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q69 y5255 6001 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d5265 C
    · exact d12585 C
    · exact d13949 C) _ _ _ _ (by norm_num) c5255

def q70 : List ℕ := [307945471, 33554167, 4194271, 1048573, 1048447, 524287, 131071, 37591, 8191, 5119,
    751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y2386 : List ℕ := [123019807, 6152191, 4811647, 2620927, 2096893, 262111, 75181, 36037, 16381, 15583,
    9397, 6007, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c2386 : q2 []
    100000 q70 y2386 615890941 (q3 q70) (q0 q70) q70.prod (q4 q70 615890941) = true := by
  decide +kernel

theorem d2386 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q70 y2386 615890941 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c2386

def q71 : List ℕ := [1048447, 524287, 131071, 37591, 8191, 5119, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7,
    13]
def y2364 : List ℕ := [262111, 75181, 36037, 16381, 15583, 9397, 6007, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c2364 : q2 [(q70, y2386, 615890941)]
    100000 q71 y2364 1048447 (q3 q71) (q0 q71) q71.prod (q4 q71 1048447) = true := by
  decide +kernel

theorem d2364 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q71 y2364 1048447 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2386 C) _ _ _ _ (by norm_num) c2364

def q72 : List ℕ := [37591, 8191, 5119, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y1917 : List ℕ := [75181, 36037, 16381, 15583, 9397, 6007, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c1917 : q2 [(q71, y2364, 1048447)]
    100000 q72 y1917 75181 (q3 q72) (q0 q72) q72.prod (q4 q72 75181) = true := by
  decide +kernel

theorem d1917 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P q72 y1917 75181 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2364 C) _ _ _ _ (by norm_num) c1917

def x85 : List ℕ := [524287, 131071, 36037, 8191, 5119, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y85 : List ℕ := [262111, 190753, 72073, 16381, 15583, 9397, 6007, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c85 : q2 []
    100000 x85 y85 524287 (q3 x85) (q0 x85) x85.prod (q4 x85 524287) = true := by
  decide +kernel

theorem d85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85 y85 524287 → False :=
  q1 C _ (fun _ _ _ hmem => absurd hmem List.not_mem_nil) _ _ _ _ (by norm_num) c85

def x77 : List ℕ := [36037, 8191, 5119, 751, 487, 127, 61, 37, 31, 19, 3, 47, 7, 13]
def y77 : List ℕ := [72073, 16381, 15583, 9397, 6007, 2539, 1279, 739, 79, 73, 5]

set_option maxHeartbeats 0 in
theorem c77 : q2 [(x85, y85, 524287)]
    100000 x77 y77 72073 (q3 x77) (q0 x77) x77.prod (q4 x77 72073) = true := by
  decide +kernel

theorem d77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77 y77 72073 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d85 C) _ _ _ _ (by norm_num) c77

def x5 : List ℕ := [31, 19, 3, 47, 7, 13]
def y5 : List ℕ := [5]

set_option maxHeartbeats 0 in
theorem c5 : q2 [(x77, y77, 72073), (q72, y1917, 75181), (q69, y5255, 6001), (q39, q98, 5113),
    (q36, q95, 505), (q31, q90, 625), (q29, q88, 79), (q28, q87, 127)]
    100000 x5 y5 31 (q3 x5) (q0 x5) x5.prod (q4 x5 31) = true := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 31 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d77 C
    · exact d1917 C
    · exact d5255 C
    · exact d24412 C
    · exact d27254 C
    · exact d32006 C
    · exact d34316 C
    · exact d35208 C) _ _ _ _ (by norm_num) c5

def x0 : List ℕ := [3, 47, 7, 13]
def y0 : List ℕ := [5]

set_option maxHeartbeats 0 in
theorem c0 : q2 [(x5, y5, 31)]
    100000 x0 y0 3 (q3 x0) (q0 x0) x0.prod (q4 x0 3) = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 3 → False :=
  q1 C _ (fun X Y N hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5 C) _ _ _ _ (by norm_num) c0

-- Section 8. The step.

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  refine ⟨63, fun n h hS he c47 => ?_⟩
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5P : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 5)
  have h47P : 47 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num,
      Nat.mem_primeFactors.mpr ⟨by norm_num, c47, h.2.ne'⟩⟩, by decide⟩
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P h47P
  generalize padicValNat 2 n = m at E hm
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 5) (e := 2) (by norm_num)) E
  have h13d : 13 ∣ 1 + 5 ^ 2 := by norm_num
  have h13P := S7 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
  have h7P := S1 7 (by norm_num) (by norm_num) (hn5 (by norm_num)) 13 h13P (by norm_num)
  have h3P := S1 3 (by norm_num) (by norm_num) (hn5 (by norm_num)) 47 h47P (by norm_num)
  have hled : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 ^ 3 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := E ▸ (hd.mul_left _)
    have h2 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h5P (h5 ▸ hp)
  have e1 : (1 + 5 ^ 2 : ℕ) = 26 := by norm_num
  have e2 : (5 ^ 2 : ℕ) = 25 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hc13 := S8 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
      led := hled
      hm := hm }
  refine d0 C ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [y0, List.mem_singleton] at hy
    rw [hy]
    exact h5P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z5_e2_part3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Erdos1052_z5_e2_part3.step_proof
