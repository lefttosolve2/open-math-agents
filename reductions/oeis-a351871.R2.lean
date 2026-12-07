import OMAStatements.S_oeis_a351871

/-!
For a finite block of gcds, start two rational coordinates at one and
apply the homogeneous recurrence, omitting the additive gcd at each step.
Both final coordinates are computable solely from that finite word.

A positive orbit is bounded precisely when its gcds are bounded and,
for some fixed length, every block of that length sends both coordinates
to at most one half. The three hypotheses ask what gcd words the two
parity classes can realize.

Credit: @teamwong111.
-/

namespace OMA.R_oeis_a351871_R2

open OMA.S_oeis_a351871

/-- Every length has an insufficiently contracting block on a positive
odd orbit whose gcds are bounded and which encounters adjacent nonunit
gcds arbitrarily late. -/
def H1 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → Odd x → Odd y →
  let g := fun i => (st x y i).1.gcd (st x y i).2
  (∃ G : ℕ, ∀ i, g i ≤ G) →
  (∀ N : ℕ, ∃ n ≥ N, 1 < g n ∧ 1 < g (n + 1)) →
  ∀ L : ℕ, 0 < L → ∃ n : ℕ,
    let v := Nat.rec (motive := fun _ => ℚ × ℚ) (1, 1)
      (fun i w => (w.2, (w.1 + w.2) / (g (n + i) : ℚ))) L
    1 / 2 < max v.1 v.2

/-- The consecutive-pair gcds of each positive orbit with an even
starting entry admit a bound depending on the seed. -/
def H2 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ¬ (Odd x ∧ Odd y) →
  ∃ G : ℕ, ∀ i, (st x y i).1.gcd (st x y i).2 ≤ G

/-- In a mixed-parity-class orbit with bounded gcds, some common
length suffices for contraction at every starting index. -/
def H3 : Prop := ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ¬ (Odd x ∧ Odd y) →
  let g := fun i => (st x y i).1.gcd (st x y i).2
  (∃ G : ℕ, ∀ i, g i ≤ G) → ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ,
    let v := Nat.rec (motive := fun _ => ℚ × ℚ) (1, 1)
      (fun i w => (w.2, (w.1 + w.2) / (g (n + i) : ℚ))) L
    max v.1 v.2 ≤ 1 / 2

/- The predecessor bound and orbit dichotomy below are adapted from the
merged A351871.R1 reduction by @neurofoo (Apache-2.0). -/
theorem predecessor_bound (a b : ℕ) :
    4 * (a + b) ≤ (a.gcd b + (a + b) / a.gcd b) ^ 2 := by
  let g := a.gcd b
  let q := (a + b) / g
  have prod : q * g = a + b :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  change 4 * (a + b) ≤ (g + q) ^ 2
  rw [← prod]
  have amgm (u v : ℕ) : 4 * (u * v) ≤ (v + u) ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  exact amgm q g

private theorem step_bound (x y i : ℕ) :
    4 * ((st x y i).1 + (st x y i).2) ≤ (term x y (i + 2)) ^ 2 := by
  exact predecessor_bound (st x y i).1 (st x y i).2

private theorem uniform_time (m : ℕ) (P : ℕ → ℕ → Prop)
    (h : ∀ i < m, ∃ N, ∀ t ≥ N, P i t) :
    ∃ N, ∀ t ≥ N, ∀ i < m, P i t := by
  induction m with
  | zero => exact ⟨0, by omega⟩
  | succ m ih =>
    obtain ⟨N, prev⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨M, last⟩ := h m (by omega)
    refine ⟨max N M, ?_⟩
    intro t ht i hi
    by_cases e : i = m
    · subst i
      exact last t (by omega)
    · exact prev t (by omega) i (by omega)

private theorem period_of_repeat {x y i j : ℕ} (hij : i < j) (eq : st x y i = st x y j) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n := by
  have same (t : ℕ) : st x y (i + t) = st x y (j + t) := by
    induction t with
    | zero => exact eq
    | succ t ih =>
      change st x y ((i + t) + 1) = st x y ((j + t) + 1)
      simp only [st, ih]
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have shift : i + t + (j - i) = j + t := by omega
  exact shift ▸ congrArg Prod.fst (same t).symm

theorem escape_of_no_repeat (x y : ℕ)
    (inj : ∀ i j : ℕ, st x y i = st x y j → i = j) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ term x y n := by
  intro B
  have avoid (a b : ℕ) : ∃ K : ℕ, ∀ t ≥ K, st x y t ≠ (a, b) := by
    by_cases seen : ∃ j : ℕ, st x y j = (a, b)
    · obtain ⟨j, hj⟩ := seen
      refine ⟨j + 1, ?_⟩
      intro t ht he
      have eq := inj t j (he.trans hj.symm)
      omega
    · exact ⟨0, fun t _ he => seen ⟨t, he⟩⟩
  let m := B ^ 2 + 1
  obtain ⟨K, out⟩ := uniform_time m
    (fun a t => ∀ b < m, st x y t ≠ (a, b))
    (fun a _ => uniform_time m (fun b t => st x y t ≠ (a, b)) (fun b _ => avoid a b))
  refine ⟨K + 2, ?_⟩
  intro n hn
  let t := n - 2
  have after : K ≤ t := by dsimp [t]; omega
  have idx : t + 2 = n := by dsimp [t]; omega
  have bound := step_bound x y t
  rw [idx] at bound
  by_cases low : term x y n < B
  · have sq : (term x y n) ^ 2 ≤ B ^ 2 := by
      simpa only [Nat.pow_two] using Nat.mul_self_le_mul_self (Nat.le_of_lt low)
    have small₁ : (st x y t).1 < m := by dsimp [m]; omega
    have small₂ : (st x y t).2 < m := by dsimp [m]; omega
    exact False.elim (out t after _ small₁ _ small₂ rfl)
  · omega

/-- Every orbit tends to infinity or is eventually periodic. This holds
even when one or both initial terms are zero. -/
theorem orbit_dichotomy (x y : ℕ) :
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ term x y n) ∨
    (∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n) := by
  by_cases repeated : ∃ i j : ℕ, i < j ∧ st x y i = st x y j
  · obtain ⟨i, j, lt, eq⟩ := repeated
    exact Or.inr (period_of_repeat lt eq)
  · have inj (i j : ℕ) (eq : st x y i = st x y j) : i = j := by
      by_cases lt : i < j
      · exact False.elim (repeated ⟨i, j, lt, eq⟩)
      by_cases gt : j < i
      · exact False.elim (repeated ⟨j, i, gt, eq.symm⟩)
      omega
    exact Or.inl (escape_of_no_repeat x y inj)

theorem diverge_of_unbounded (x y : ℕ)
    (hu : ¬ ∃ B : ℕ, ∀ n, term x y n ≤ B) :
    Filter.Tendsto (term x y) Filter.atTop Filter.atTop := by
  rcases orbit_dichotomy x y with h | ⟨N, P, hp, hperiod⟩
  · exact Filter.tendsto_atTop_atTop.mpr h
  · apply False.elim
    apply hu
    refine ⟨(Finset.range (N+P)).sup (term x y), ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N+P
      · exact Finset.le_sup (f := term x y) (Finset.mem_range.mpr hn)
      · have heq := hperiod (n-P) (by omega)
        rw [Nat.sub_add_cancel (by omega : P ≤ n)] at heq
        rw [heq]
        exact ih _ (by omega)

theorem periodic_of_bounded (x y : ℕ) (hb : ∃ B : ℕ, ∀ n, term x y n ≤ B) :
    ∃ N P : ℕ, 0 < P ∧ ∀ n, N ≤ n → term x y (n + P) = term x y n := by
  obtain ⟨B, hB⟩ := hb
  rcases orbit_dichotomy x y with h | h
  · obtain ⟨N, hN⟩ := h (B+1)
    have hlarge := hN N le_rfl
    have hsmall := hB N
    omega
  · exact h

/-- Bounded positive solutions force uniform contraction of homogeneous blocks. -/
theorem half_of_bounded (u d : ℕ → ℚ) (h : ℕ → ℕ → ℚ) (B : ℚ)
    (hu : ∀ n, 1 ≤ u n) (hd : ∀ n, 1 ≤ d n) (hB : ∀ n, u n ≤ B)
    (us : ∀ n, u (n+2) = d n + (u n + u (n+1)) / d n)
    (h0 : ∀ n, h n 0 = 1) (h1 : ∀ n, h n 1 = 1)
    (hs : ∀ n i, h n (i+2) = (h n i + h n (i+1)) / d (n+i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ n, h n L ≤ 1/2 ∧ h n (L+1) ≤ 1/2 := by
  have hB1 : 1 ≤ B := le_trans (hu 0) (hB 0)
  have hB0 : 0 ≤ B := by linarith
  have hd0 (i : ℕ) : 0 < d i := lt_of_lt_of_le zero_lt_one (hd i)
  have hbds (n i : ℕ) : 0 ≤ h n i ∧ h n i ≤ u (n+i) := by
    induction i using Nat.twoStepInduction with
    | zero => simpa only [h0, Nat.add_zero] using And.intro zero_le_one (hu n)
    | one => simpa only [h1] using And.intro zero_le_one (hu (n+1))
    | more i ih ig =>
      rw [hs, ← Nat.add_assoc n i 2, us]
      have hsum := add_le_add ih.2 ig.2
      rw [← Nat.add_assoc] at hsum
      exact ⟨div_nonneg (add_nonneg ih.1 ig.1) (hd0 _).le,
        (div_le_div_of_nonneg_right hsum (hd0 _).le).trans (le_add_of_nonneg_left (hd0 _).le)⟩
  have gain (n k i : ℕ)
      (hl : (k : ℚ)*h n i ≤ B*u (n+i))
      (hr : (k : ℚ)*h n (i+1) ≤ B*u (n+(i+1))) :
      (k+1 : ℕ)*h n (i+2) ≤ B*u (n+(i+2)) := by
    have htop := (hbds n (i+2)).2.trans (hB _)
    have hBd : B ≤ B*d (n+i) := by simpa using mul_le_mul_of_nonneg_left (hd (n+i)) hB0
    rw [← Nat.add_assoc n i 1] at hr
    have hfrac := div_le_div_of_nonneg_right (add_le_add hl hr) (hd0 (n+i)).le
    rw [← mul_add, ← mul_add, mul_div_assoc, mul_div_assoc, ← hs] at hfrac
    rw [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc n i 2, us, mul_add]
    linarith
  have blocks (n k : ℕ) : (k : ℚ)*h n (2*k) ≤ B*u (n+(2*k)) ∧
      (k : ℚ)*h n (2*k+1) ≤ B*u (n+(2*k+1)) := by
    induction k with
    | zero =>
      constructor <;> simp only [Nat.cast_zero, zero_mul] <;>
        exact mul_nonneg hB0 (le_trans zero_le_one (hu _))
    | succ k ih =>
      have hg := gain n k (2*k) ih.1 ih.2
      have hnn := (hbds n (2*k+2)).1
      have weaker : (k : ℚ)*h n (2*k+2) ≤ B*u (n+(2*k+2)) := by
        push_cast at hg
        linarith
      have hi := gain n k (2*k+1) ih.2 weaker
      simpa only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] using And.intro hg hi
  obtain ⟨k,hk⟩ := exists_nat_gt (2*B*B)
  have hkpos : (0 : ℚ) < k := by nlinarith [sq_nonneg B]
  have finish (n i : ℕ) (hi : (k : ℚ)*h n i ≤ B*u (n+i)) : h n i ≤ 1/2 := by
    have hku := hi.trans (mul_le_mul_of_nonneg_left (hB _) hB0)
    apply le_of_not_gt
    intro hbad
    have hm := mul_lt_mul_of_pos_left hbad hkpos
    linarith
  have hkn : 0 < k := by exact_mod_cast hkpos
  exact ⟨2*k, by omega, fun n => ⟨finish n _ (blocks n k).1, finish n _ (blocks n k).2⟩⟩

/-- Uniformly contracting blocks and bounded forcing imply bounded solutions. -/
theorem contractUpper (u d : ℕ → ℚ) (h : ℕ → ℕ → ℚ) (G : ℚ) (L : ℕ) (hL : 0 < L)
    (hd : ∀ n, 1 ≤ d n) (hG : ∀ n, d n ≤ G)
    (hu : ∀ n, u (n+2) = d n + (u n + u (n+1))/d n)
    (h0 : ∀ n, h n 0 = 1) (h1 : ∀ n, h n 1 = 1)
    (hh : ∀ n i, i < L → h n (i+2) = (h n i + h n (i+1))/d (n+i))
    (hhalf : ∀ n, h n L ≤ 1/2 ∧ h n (L+1) ≤ 1/2) :
    ∃ B : ℚ, ∀ n, u n ≤ B := by
  have hG0 : 0 ≤ G := by linarith [hd 0, hG 0]
  have hpref (k : ℕ) : ∃ M : ℚ, ∀ i ≤ k, u i ≤ M := by
    induction k with
    | zero => exact ⟨u 0, fun i hi => by simp [show i = 0 by omega]⟩
    | succ k ih =>
      obtain ⟨M, hm⟩ := ih
      refine ⟨max M (u (k+1)), ?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with hl | rfl
      · exact le_trans (hm i (by omega)) (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨M, hm⟩ := hpref L
  let B := max M (2 * G * (3:ℚ)^(L+1))
  have hMb : M ≤ B := le_max_left _ _
  have hCb : 2 * G * (3:ℚ)^(L+1) ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := le_trans (by positivity) hCb
  have hprop (n : ℕ) (hx : u n ≤ B) (hy : u (n+1) ≤ B) :
      ∀ i ≤ L+1, u (n+i) ≤ B*h n i + G*(3:ℚ)^i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases i with _ | i
      · simp only [Nat.add_zero, h0, mul_one, pow_zero]
        linarith
      rcases i with _ | i
      · change u (n+1) ≤ B*h n 1 + G*(3:ℚ)^1
        simp only [h1, mul_one, pow_one]
        linarith
      have hili : i < L := by omega
      have hxi := ih i (by omega) (by omega)
      have hyi := ih (i+1) (by omega) (by omega)
      have hdi := hd (n+i)
      have hdi0 : 0 ≤ d (n+i) := by linarith
      have hpow : (1:ℚ) ≤ 3^i := one_le_pow₀ (by norm_num)
      have hpowG : G ≤ G*(3:ℚ)^i := by nlinarith [mul_nonneg hG0 (sub_nonneg.mpr hpow)]
      calc
        u (n+(i+1+1)) = d (n+i) + (u (n+i) + u (n+(i+1)))/d (n+i) := by
          rw [← Nat.add_assoc, ← Nat.add_assoc, hu]
        _ ≤ d (n+i) + ((B*h n i + G*(3:ℚ)^i) +
              (B*h n (i+1) + G*(3:ℚ)^(i+1)))/d (n+i) :=
          add_le_add_right (div_le_div_of_nonneg_right (add_le_add hxi hyi) hdi0) _
        _ = B*h n (i+2) + d (n+i) + (G*(3:ℚ)^i + G*(3:ℚ)^(i+1))/d (n+i) := by
          rw [hh n i hili]
          ring
        _ ≤ B*h n (i+2) + d (n+i) + (G*(3:ℚ)^i + G*(3:ℚ)^(i+1)) :=
          add_le_add_right (div_le_self (by positivity) hdi) _
        _ ≤ B*h n (i+2) + G*(3:ℚ)^(i+2) := by
          rw [pow_succ (3:ℚ) (i+1), pow_succ (3:ℚ) i]
          linarith [hG (n+i)]
  have hpair (k : ℕ) : u k ≤ B ∧ u (k+1) ≤ B := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < L
      · exact ⟨(hm k (by omega)).trans hMb, (hm (k+1) (by omega)).trans hMb⟩
      let n := k-L
      have hn : n+L = k := by dsimp [n]; omega
      have hnk : n < k := by omega
      obtain ⟨hx,hy⟩ := ih n hnk
      have hxl := hprop n hx hy L (by omega)
      have hyl := hprop n hx hy (L+1) (by omega)
      have hhalf0 := mul_le_mul_of_nonneg_left (hhalf n).1 hB0
      have hhalf1 := mul_le_mul_of_nonneg_left (hhalf n).2 hB0
      have hpowG : 0 ≤ G*(3:ℚ)^L := by positivity
      have hCb' := hCb
      rw [pow_succ] at hCb'
      rw [hn] at hxl
      rw [← Nat.add_assoc, hn] at hyl
      constructor
      · linarith
      · linarith
  exact ⟨B, fun k => (hpair k).1⟩

theorem unbounded_of_isolated_nonunits (x y : ℕ)
    (h : ∃ N : ℕ, ∀ n ≥ N,
      Nat.gcd (st x y n).1 (st x y n).2 = 1 ∨
      Nat.gcd (st x y (n+1)).1 (st x y (n+1)).2 = 1) :
    ¬ ∃ B : ℕ, ∀ n, term x y n ≤ B := by
  obtain ⟨N, hN⟩ := h
  have unit (n : ℕ) (hn : Nat.gcd (st x y n).1 (st x y n).2 = 1) :
      term x y (n+2) = 1 + (term x y n + term x y (n+1)) := by
    change Nat.gcd (st x y n).1 (st x y n).2 +
      ((st x y n).1 + (st x y n).2) / Nat.gcd (st x y n).1 (st x y n).2 = _
    simp only [hn, Nat.div_one]
    rfl
  have large (k : ℕ) : ∃ n ≥ N, k ≤ term x y (n+1) := by
    induction k with
    | zero => exact ⟨N, le_rfl, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, hn, hk⟩ := ih
      rcases hN n hn with h₁ | h₂
      · refine ⟨n+1, by omega, ?_⟩
        change k+1 ≤ term x y (n+2)
        rw [unit n h₁]
        omega
      · refine ⟨n+2, by omega, ?_⟩
        change k+1 ≤ term x y (n+1+2)
        rw [unit (n+1) h₂]
        omega
  rintro ⟨B, hB⟩
  obtain ⟨n, _, hn⟩ := large (B+1)
  have hu := hB (n+1)
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a351871.main := by
  intro oddWords mixedGcd mixedWords x y hx hy
  let g (n : ℕ) := (st x y n).1.gcd (st x y n).2
  let u (n : ℕ) : ℚ := term x y n
  let d (n : ℕ) : ℚ := g n
  let v (n i : ℕ) : ℚ × ℚ := Nat.rec (motive := fun _ => ℚ × ℚ) (1, 1)
    (fun k w => (w.2, (w.1 + w.2) / d (n + k))) i
  let h (n i : ℕ) := (v n i).1
  have h0 (n : ℕ) : h n 0 = 1 := rfl
  have h1 (n : ℕ) : h n 1 = 1 := rfl
  have hh (n i : ℕ) : h n (i + 2) = (h n i + h n (i+1)) / d (n+i) := rfl
  have pos (n : ℕ) : 0 < (st x y n).1 ∧ 0 < (st x y n).2 := by
    induction n with
    | zero => exact ⟨hx, hy⟩
    | succ n ih =>
      exact ⟨ih.2, Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _⟩
  have hd (n : ℕ) : 1 ≤ d n := by
    change (1 : ℚ) ≤ (↑(Nat.gcd (st x y n).1 (st x y n).2) : ℚ)
    exact_mod_cast Nat.gcd_pos_of_pos_left (st x y n).2 (pos n).1
  have hu1 (n : ℕ) : 1 ≤ u n := by
    change (1 : ℚ) ≤ (↑(st x y n).1 : ℚ)
    exact_mod_cast (pos n).1
  have recU (n : ℕ) : u (n+2) = d n + (u n + u (n+1)) / d n := by
    let a := (st x y n).1
    let b := (st x y n).2
    change ((↑(a.gcd b + (a + b) / a.gcd b)) : ℚ) =
      ↑(a.gcd b) + ((a : ℚ) + (b : ℚ)) / ↑(a.gcd b)
    rw [Nat.cast_add, Nat.cast_div (Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)),
      Nat.cast_add]
    exact_mod_cast Nat.ne_of_gt (Nat.gcd_pos_of_pos_left b (pos n).1)
  constructor
  · rintro ⟨ox, oy⟩
    apply diverge_of_unbounded
    rintro ⟨B, hB⟩
    have db (i : ℕ) : g i ≤ B := (Nat.gcd_le_left _ (pos i).1).trans (hB i)
    have ub (i : ℕ) : u i ≤ (B : ℚ) := Nat.cast_le.mpr (hB i)
    obtain ⟨L, hL, small⟩ := half_of_bounded u d h B hu1 hd ub recU h0 h1 hh
    have adjacent (N : ℕ) : ∃ n ≥ N, 1 < g n ∧ 1 < g (n+1) := by
      by_contra! no_pair
      apply unbounded_of_isolated_nonunits x y _ ⟨B, hB⟩
      refine ⟨N, fun n hn => ?_⟩
      change g n = 1 ∨ g (n+1) = 1
      have p : 0 < g n := Nat.gcd_pos_of_pos_left _ (pos n).1
      have p' : 0 < g (n+1) := Nat.gcd_pos_of_pos_left _ (pos (n+1)).1
      by_cases e : g n = 1
      · exact Or.inl e
      · exact Or.inr (by have := no_pair n hn (by omega); omega)
    obtain ⟨n, large⟩ := oddWords x y hx hy ox oy ⟨B, db⟩ adjacent L hL
    exact (not_lt_of_ge (max_le (small n).1 (small n).2)) large
  · intro parity
    obtain ⟨G, hG⟩ := mixedGcd x y hx hy parity
    obtain ⟨L, hL, blocks⟩ := mixedWords x y hx hy parity ⟨G, hG⟩
    have dG (n : ℕ) : d n ≤ (G : ℚ) := Nat.cast_le.mpr (hG n)
    have half (n : ℕ) : h n L ≤ 1/2 ∧ h n (L+1) ≤ 1/2 := max_le_iff.mp (blocks n)
    obtain ⟨B, hB⟩ := contractUpper u d h G L hL hd dG recU h0 h1 (fun n i _ => hh n i) half
    obtain ⟨K, hK⟩ := exists_nat_ge B
    apply periodic_of_bounded x y
    refine ⟨K, fun n => ?_⟩
    exact Nat.cast_le.mp ((hB n).trans hK)

end OMA.R_oeis_a351871_R2
