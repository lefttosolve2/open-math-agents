import OMAStatements.S_oeis_a380179

/-!
# A347420(n) = 2^n + sum of T(n-1, k) for k in [1, n-1]

The number of restricted growth strings of length n whose first k letters are 0, ..., k-1
is bb (n-k) k, where bb m k = k bb (m-1) k + bb (m-1) (k+1). A finite Dobinski formula gives
bb m k = sum over i of E(m-i) (i+k)^m / i!, where E(t) is the t-th partial sum of the series
of exp(-1). Reindexing the triangle (k, i) to (m, j) = (k+i, i) turns A347420(n) into
sum over m of E(n-m) * sum over j <= m of m^(n-m+j)/j!. The right-hand side reduces to the same
expression: the binomial terms cancel 2^n, and the inner alternating sums are partial sums of
exp(-1).
-/

namespace OMA.P_oeis_a380179
open OMA.S_oeis_a380179

/-- number of ways to extend a restricted growth string with k blocks by m more letters -/
def bb : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, k => k * bb m k + bb m (k + 1)

/-- partial sums of the series of exp(-1) -/
def EE (t : ℕ) : ℚ := ∑ s ∈ Finset.range (t + 1), (-1 : ℚ) ^ s / (Nat.factorial s : ℚ)

private def rgs_ext (m c : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (c + m)).filter fun g =>
    ∀ i : Fin m, g i ≤ max c ((Finset.univ.filter fun j => j < i).sup fun j => g j + 1)

private lemma rgs_ext_le {m c : ℕ} {g : Fin m → ℕ}
    (hg : ∀ i : Fin m, g i ≤ max c ((Finset.univ.filter fun j => j < i).sup fun j => g j + 1))
    (i : Fin m) : g i ≤ c + (i : ℕ) := by
  obtain ⟨t, ht⟩ := i
  induction t using Nat.strong_induction_on with
  | h t ih =>
    refine le_trans (hg ⟨t, ht⟩) (max_le (Nat.le_add_right c t) ?_)
    rw [Finset.sup_le_iff]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjlt : (j : ℕ) < t := hj
    have hle : g j ≤ c + j.1 := by simpa using ih j.1 hjlt j.2
    omega

private lemma rgs_mem_ext {m c : ℕ} {g : Fin m → ℕ} :
    g ∈ rgs_ext m c ↔
      ∀ i : Fin m, g i ≤ max c ((Finset.univ.filter fun j => j < i).sup fun j => g j + 1) := by
  simp only [rgs_ext, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have hle := rgs_ext_le h i
  omega

private lemma rgs_mem {n : ℕ} {f : Fin n → ℕ} :
    f ∈ rgs n ↔ ∀ i : Fin n, f i ≤ (Finset.univ.filter fun j => j < i).sup fun j => f j + 1 := by
  simp only [rgs, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have h0 : ∀ j : Fin n,
      f j ≤ max 0 ((Finset.univ.filter fun l => l < j).sup fun l => f l + 1) := by
    intro j
    simpa using h j
  have hle := rgs_ext_le h0 i
  omega

private lemma rgs_sup_cons {m : ℕ} (a : ℕ) (h : Fin m → ℕ) (r : Fin m) :
    (Finset.univ.filter fun j : Fin (m + 1) => j < r.succ).sup (fun j => Fin.cons a h j + 1) =
      max (a + 1) ((Finset.univ.filter fun s : Fin m => s < r).sup fun s => h s + 1) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases j using Fin.cases with
    | zero =>
      simp
    | succ s =>
      have hs : s < r := Fin.succ_lt_succ_iff.mp hj
      refine le_max_of_le_right ?_
      simpa using Finset.le_sup (f := fun s : Fin m => h s + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  · refine max_le ?_ ?_
    · have hmem : (0 : Fin (m + 1)) ∈ Finset.univ.filter fun j : Fin (m + 1) => j < r.succ := by
        simp [Fin.succ_pos]
      exact Finset.le_sup (f := fun j : Fin (m + 1) => Fin.cons a h j + 1) hmem
    · rw [Finset.sup_le_iff]
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hmem : s.succ ∈ Finset.univ.filter fun j : Fin (m + 1) => j < r.succ := by
        simp [hs]
      exact Finset.le_sup (f := fun j : Fin (m + 1) => Fin.cons a h j + 1) hmem

private lemma rgs_mem_ext_cons {m c : ℕ} (a : ℕ) (h : Fin m → ℕ) :
    Fin.cons a h ∈ rgs_ext (m + 1) c ↔ a ≤ c ∧ h ∈ rgs_ext m (max c (a + 1)) := by
  rw [rgs_mem_ext, rgs_mem_ext, Fin.forall_fin_succ]
  have h0 : (Finset.univ.filter fun j : Fin (m + 1) => j < 0) = ∅ := by
    ext j
    simp
  simp only [h0, Finset.sup_empty, Fin.cons_zero, Fin.cons_succ, max_bot_right,
    rgs_sup_cons, max_assoc]

private lemma rgs_ext_card (m : ℕ) : ∀ c : ℕ, (rgs_ext m c).card = bb m c := by
  induction m with
  | zero =>
    intro c
    rw [bb]
    have h1 : rgs_ext 0 c = {Fin.elim0} := by
      ext g
      simp only [rgs_mem_ext, Finset.mem_singleton]
      refine ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
    rw [h1, Finset.card_singleton]
  | succ m ih =>
    intro c
    rw [bb, ← ih c, ← ih (c + 1)]
    rw [← Finset.card_filter_add_card_filter_not (s := rgs_ext (m + 1) c) (p := fun g => g 0 < c)]
    congr 1
    · have hcard : c * (rgs_ext m c).card = ((Finset.range c) ×ˢ (rgs_ext m c)).card := by
        rw [Finset.card_product, Finset.card_range]
      rw [hcard]
      refine Finset.card_bij (fun g _ => (g 0, Fin.tail g)) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter] at hg
        simp only [Finset.mem_product, Finset.mem_range]
        refine ⟨hg.2, ?_⟩
        have hcons : Fin.cons (g 0) (Fin.tail g) ∈ rgs_ext (m + 1) c := by
          simpa [Fin.cons_self_tail] using hg.1
        have hmem := (rgs_mem_ext_cons (g 0) (Fin.tail g)).mp hcons
        have hmax : max c (g 0 + 1) = c := max_eq_left hg.2
        simpa [hmax] using hmem.2
      · intro g₁ _ g₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rw [← Fin.cons_self_tail g₁, ← Fin.cons_self_tail g₂, heq.1, heq.2]
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Fin.cons_zero]
          refine ⟨?_, hp.1⟩
          rw [rgs_mem_ext_cons]
          have hmax : max c (p.1 + 1) = c := max_eq_left hp.1
          exact ⟨Nat.le_of_lt hp.1, by simpa [hmax] using hp.2⟩
        · simp
    · refine Finset.card_bij (fun g _ => Fin.tail g) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter] at hg
        have hcons : Fin.cons (g 0) (Fin.tail g) ∈ rgs_ext (m + 1) c := by
          simpa [Fin.cons_self_tail] using hg.1
        have hmem := (rgs_mem_ext_cons (g 0) (Fin.tail g)).mp hcons
        have hge : g 0 = c := by omega
        have hmax : max c (g 0 + 1) = c + 1 := by omega
        simpa [hmax] using hmem.2
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Finset.mem_filter] at hg₁ hg₂
        have h1 : g₁ 0 ≤ c := ((rgs_mem_ext_cons (g₁ 0) (Fin.tail g₁)).mp
          (by simpa [Fin.cons_self_tail] using hg₁.1)).1
        have h2 : g₂ 0 ≤ c := ((rgs_mem_ext_cons (g₂ 0) (Fin.tail g₂)).mp
          (by simpa [Fin.cons_self_tail] using hg₂.1)).1
        have h0eq : g₁ 0 = g₂ 0 := by omega
        rw [← Fin.cons_self_tail g₁, ← Fin.cons_self_tail g₂, h0eq, heq]
      · intro h hh
        refine ⟨Fin.cons c h, ?_, ?_⟩
        · simp only [Finset.mem_filter, Fin.cons_zero, lt_irrefl, not_false_eq_true, and_true]
          rw [rgs_mem_ext_cons]
          have hmax : max c (c + 1) = c + 1 := by omega
          exact ⟨le_rfl, by simpa [hmax] using hh⟩
        · simp

private lemma rgs_sup_split {n k : ℕ} (hk : k ≤ n) {f : Fin n → ℕ}
    (hpref : ∀ i : Fin n, (i : ℕ) < k → f i = (i : ℕ)) (r : Fin (n - k)) :
    (Finset.univ.filter fun j : Fin n => j < ⟨k + r.1, by omega⟩).sup (fun j => f j + 1) =
      max k ((Finset.univ.filter fun s : Fin (n - k) => s < r).sup fun s =>
        f ⟨k + s.1, by omega⟩ + 1) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hjlt : j.1 < k + r.1 := hj
    by_cases hjk : j.1 < k
    · rw [hpref j hjk]
      exact le_max_of_le_left (by omega)
    · let s : Fin (n - k) := ⟨j.1 - k, by omega⟩
      have hsr : s < r := by
        change j.1 - k < r.1
        omega
      have hjeq : (⟨k + s.1, by omega⟩ : Fin n) = j := by
        ext
        dsimp [s]
        omega
      refine le_max_of_le_right ?_
      rw [← hjeq]
      exact Finset.le_sup (f := fun s : Fin (n - k) => f ⟨k + s.1, by omega⟩ + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsr⟩)
  · refine max_le ?_ ?_
    · cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
        let j0 : Fin n := ⟨k', by omega⟩
        have hj0lt : j0 < ⟨k' + 1 + r.1, by omega⟩ := by
          change k' < k' + 1 + r.1
          omega
        have hj0val : f j0 + 1 = k' + 1 := by
          rw [hpref j0 (by dsimp [j0]; omega)]
        calc k' + 1 = f j0 + 1 := hj0val.symm
          _ ≤ _ := Finset.le_sup (f := fun j : Fin n => f j + 1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0lt⟩)
    · rw [Finset.sup_le_iff]
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      let j : Fin n := ⟨k + s.1, by omega⟩
      have hjlt : j < ⟨k + r.1, by omega⟩ := by
        change k + s.1 < k + r.1
        have : s.1 < r.1 := hs
        omega
      exact Finset.le_sup (f := fun j : Fin n => f j + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩)

theorem rgs_count (n k : ℕ) (hk : k ≤ n) :
    ((rgs n).filter fun f => ∀ i : Fin n, (i : ℕ) < k → f i = (i : ℕ)).card = bb (n - k) k := by
  rw [← rgs_ext_card (n - k) k]
  refine Finset.card_bij (fun f _ s => f ⟨k + s.1, by omega⟩) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, rgs_mem] at hf
    rw [rgs_mem_ext]
    intro r
    rw [← rgs_sup_split hk hf.2 r]
    exact hf.1 ⟨k + r.1, by omega⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_filter] at hf₁ hf₂
    funext i
    by_cases hik : (i : ℕ) < k
    · rw [hf₁.2 i hik, hf₂.2 i hik]
    · let s : Fin (n - k) := ⟨i.1 - k, by omega⟩
      have hieq : (⟨k + s.1, by omega⟩ : Fin n) = i := by
        ext
        dsimp [s]
        omega
      have h := congrFun heq s
      simpa [hieq] using h
  · intro g hg
    let f : Fin n → ℕ := fun i => if h : (i : ℕ) < k then (i : ℕ) else g ⟨i.1 - k, by omega⟩
    have hfpref : ∀ i : Fin n, (i : ℕ) < k → f i = (i : ℕ) := by
      intro i hik
      simp [f, hik]
    have hfsuf : ∀ s : Fin (n - k), f ⟨k + s.1, by omega⟩ = g s := by
      intro s
      have hnk : ¬ k + s.1 < k := by omega
      simp [f, hnk]
    refine ⟨f, ?_, funext hfsuf⟩
    simp only [Finset.mem_filter, rgs_mem]
    refine ⟨?_, hfpref⟩
    intro i
    by_cases hik : (i : ℕ) < k
    · rw [hfpref i hik]
      cases hval : (i : ℕ) with
      | zero => exact Nat.zero_le _
      | succ m' =>
        let j0 : Fin n := ⟨m', by omega⟩
        have hj0lt : j0 < i := by
          change m' < (i : ℕ)
          omega
        have hj0val : f j0 + 1 = m' + 1 := by
          rw [hfpref j0 (by dsimp [j0]; omega)]
        rw [← hj0val]
        exact Finset.le_sup (f := fun j : Fin n => f j + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0lt⟩)
    · let r : Fin (n - k) := ⟨i.1 - k, by omega⟩
      have hieq : (⟨k + r.1, by omega⟩ : Fin n) = i := by
        ext
        dsimp [r]
        omega
      rw [← hieq, rgs_sup_split hk hfpref r, hfsuf r]
      have hsup : (Finset.univ.filter fun s : Fin (n - k) => s < r).sup
          (fun s => f ⟨k + s.1, by omega⟩ + 1) =
          (Finset.univ.filter fun s : Fin (n - k) => s < r).sup (fun s => g s + 1) := by
        refine Finset.sup_congr rfl fun s _ => ?_
        rw [hfsuf s]
      rw [hsup]
      exact (rgs_mem_ext.mp hg) r

private def dob_D (N m k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (N + 1), (Nat.choose N i : ℚ) * (-1 : ℚ) ^ (N - i) * ((i : ℚ) + k) ^ m

private def dob_P (m k : ℕ) : ℚ :=
  ∑ N ∈ Finset.range (m + 1), dob_D N m k / (Nat.factorial N : ℚ)

private lemma dob_D_zero_zero (k : ℕ) : dob_D 0 0 k = 1 := by
  simp [dob_D]

private lemma dob_D_succ_zero (n k : ℕ) : dob_D (n + 1) 0 k = 0 := by
  have h := add_pow (1 : ℚ) (-1 : ℚ) (n + 1)
  have h0 : ((1 : ℚ) + (-1 : ℚ)) ^ (n + 1) = 0 := by
    rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero n)]
  rw [h0] at h
  rw [dob_D]
  symm
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma dob_D_zero_succ (m k : ℕ) : dob_D 0 (m + 1) k = (k : ℚ) * dob_D 0 m k := by
  simp [dob_D, pow_succ, mul_comm]

private lemma dob_D_succ_succ (n m k : ℕ) :
    dob_D (n + 1) (m + 1) k = (k : ℚ) * dob_D (n + 1) m k + ((n + 1 : ℕ) : ℚ) * dob_D n m (k + 1) := by
  rw [dob_D]
  have hsplit : ∀ i : ℕ,
      (Nat.choose (n + 1) i : ℚ) * (-1 : ℚ) ^ (n + 1 - i) * ((i : ℚ) + k) ^ (m + 1) =
        (k : ℚ) * ((Nat.choose (n + 1) i : ℚ) * (-1 : ℚ) ^ (n + 1 - i) * ((i : ℚ) + k) ^ m) +
        (Nat.choose (n + 1) i : ℚ) * (i : ℚ) * (-1 : ℚ) ^ (n + 1 - i) * ((i : ℚ) + k) ^ m := by
    intro i
    rw [pow_succ]
    ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
  rw [dob_D, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (Nat.choose (n + 1) (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.choose n j : ℚ) := by
    have h1 : Nat.choose n j * j.factorial * (n - j).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hle
    have h2 : Nat.choose (n + 1) (j + 1) * (j + 1).factorial * (n - j).factorial =
        (n + 1).factorial := by
      simpa [Nat.succ_sub_succ_eq_sub] using
        Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right hle 1)
    have hpos : 0 < j.factorial * (n - j).factorial :=
      Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (n - j))
    have hnat : (n + 1) * Nat.choose n j = Nat.choose (n + 1) (j + 1) * (j + 1) := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (n + 1) * Nat.choose n j * (j.factorial * (n - j).factorial)
          = (n + 1) * (Nat.choose n j * j.factorial * (n - j).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := (Nat.factorial_succ n).symm
        _ = Nat.choose (n + 1) (j + 1) * (j + 1).factorial * (n - j).factorial := h2.symm
        _ = Nat.choose (n + 1) (j + 1) * ((j + 1) * j.factorial) * (n - j).factorial := by
              rw [Nat.factorial_succ]
        _ = Nat.choose (n + 1) (j + 1) * (j + 1) * (j.factorial * (n - j).factorial) := by ring
    exact_mod_cast hnat.symm
  have hpow : (((j + 1 : ℕ) : ℚ) + (k : ℚ)) = ((j : ℚ) + ((k + 1 : ℕ) : ℚ)) := by
    push_cast
    ring
  rw [hch, hpow]
  ring

private lemma dob_D_eq_zero_of_lt {m N : ℕ} (h : m < N) : ∀ k : ℕ, dob_D N m k = 0 := by
  induction m generalizing N with
  | zero =>
    intro k
    cases N with
    | zero => omega
    | succ n => exact dob_D_succ_zero n k
  | succ m ih =>
    intro k
    cases N with
    | zero => omega
    | succ n =>
      rw [dob_D_succ_succ, ih (by omega), ih (by omega)]
      ring

private lemma dob_P_zero (k : ℕ) : dob_P 0 k = 1 := by
  simp [dob_P, dob_D_zero_zero]

private lemma dob_P_succ (m k : ℕ) :
    dob_P (m + 1) k = (k : ℚ) * dob_P m k + dob_P m (k + 1) := by
  rw [dob_P, Finset.sum_range_succ']
  have hterm : ∀ n : ℕ,
      dob_D (n + 1) (m + 1) k / (Nat.factorial (n + 1) : ℚ) =
        (k : ℚ) * (dob_D (n + 1) m k / (Nat.factorial (n + 1) : ℚ)) +
        dob_D n m (k + 1) / (Nat.factorial n : ℚ) := by
    intro n
    rw [dob_D_succ_succ, add_div]
    congr 1
    · ring
    · have hfac : (Nat.factorial (n + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (Nat.factorial n : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hfac, mul_div_mul_left _ _ hn]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 : dob_D 0 (m + 1) k / (Nat.factorial 0 : ℚ) =
      (k : ℚ) * (dob_D 0 m k / (Nat.factorial 0 : ℚ)) := by
    rw [dob_D_zero_succ]
    ring
  rw [h0]
  have hcomb :
      (k : ℚ) * ∑ n ∈ Finset.range (m + 1), dob_D (n + 1) m k / (Nat.factorial (n + 1) : ℚ) +
      (k : ℚ) * (dob_D 0 m k / (Nat.factorial 0 : ℚ)) =
      (k : ℚ) * dob_P m k := by
    rw [← mul_add, ← Finset.sum_range_succ' (fun N => dob_D N m k / (Nat.factorial N : ℚ)) (m + 1)]
    rw [Finset.sum_range_succ, dob_D_eq_zero_of_lt (Nat.lt_succ_self m) k, zero_div, add_zero]
    rfl
  have h2 : ∑ n ∈ Finset.range (m + 1), dob_D n m (k + 1) / (Nat.factorial n : ℚ) =
      dob_P m (k + 1) := rfl
  rw [h2]
  linarith

private lemma dob_bb_eq_P (m : ℕ) : ∀ k : ℕ, (bb m k : ℚ) = dob_P m k := by
  induction m with
  | zero =>
    intro k
    simp [bb, dob_P_zero]
  | succ m ih =>
    intro k
    rw [bb]
    push_cast
    rw [ih k, ih (k + 1), dob_P_succ]

private lemma dob_sum_triangle (m : ℕ) (g : ℕ → ℕ → ℚ) :
    ∑ N ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (N + 1), g i (N - i) =
      ∑ i ∈ Finset.range (m + 1), ∑ s ∈ Finset.range (m - i + 1), g i s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun i => g i (m + 1 - i)) (m + 1)]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (fun i => ∑ s ∈ Finset.range (m + 1 - i + 1), g i s) (m + 1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : m + 1 - i = m - i + 1 := by omega
      rw [hsub, ← Finset.sum_range_succ]
    · simp

private lemma dob_P_eq_rhs (m k : ℕ) :
    dob_P m k =
      ∑ i ∈ Finset.range (m + 1), EE (m - i) * ((i : ℚ) + k) ^ m / (Nat.factorial i : ℚ) := by
  rw [dob_P]
  have hinner : ∀ N : ℕ,
      dob_D N m k / (Nat.factorial N : ℚ) =
        ∑ i ∈ Finset.range (N + 1),
          ((-1 : ℚ) ^ (N - i) / (Nat.factorial (N - i) : ℚ)) *
            (((i : ℚ) + k) ^ m / (Nat.factorial i : ℚ)) := by
    intro N
    rw [dob_D, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (Nat.choose N i : ℚ) * (Nat.factorial i : ℚ) * (Nat.factorial (N - i) : ℚ) =
        (Nat.factorial N : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hN : (Nat.factorial N : ℚ) ≠ 0 := by positivity
    have hi0 : (Nat.factorial i : ℚ) ≠ 0 := by positivity
    have hNi0 : (Nat.factorial (N - i) : ℚ) ≠ 0 := by positivity
    field_simp
    rw [← hch]
    ring
  simp_rw [hinner]
  rw [dob_sum_triangle m (fun i s =>
    ((-1 : ℚ) ^ s / (Nat.factorial s : ℚ)) * (((i : ℚ) + k) ^ m / (Nat.factorial i : ℚ)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, EE, mul_div_assoc]

theorem bb_eq (m k : ℕ) :
    (bb m k : ℚ) =
      ∑ i ∈ Finset.range (m + 1), EE (m - i) * ((i : ℚ) + k) ^ m / (Nat.factorial i : ℚ) := by
  rw [dob_bb_eq_P, dob_P_eq_rhs]

/-- the common closed form of both sides -/
def G (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1), EE (n - m) *
    ∑ j ∈ Finset.range (m + 1), (m : ℚ) ^ (n - m + j) / (Nat.factorial j : ℚ)

theorem tri_swap (n : ℕ) (F : ℕ → ℕ → ℚ) :
    ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i =
      ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - i + 1), F k i := by
  have h1 : ∀ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1), F k i =
      ∑ i ∈ Finset.range (n + 1), if k + i ≤ n then F k i else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
  have h2 : ∀ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - i + 1), F k i =
      ∑ k ∈ Finset.range (n + 1), if k + i ≤ n then F k i else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

theorem tri_shift (n : ℕ) (H : ℕ → ℕ → ℚ) :
    ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), H m j =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - j + 1), H (j + k) j := by
  have h1 : ∀ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), H m j =
      ∑ j ∈ Finset.range (n + 1), if j ≤ m then H m j else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.sum_filter]
  have : (Finset.range (n + 1)).filter (fun m => j ≤ m) =
      (Finset.range (n - j + 1)).map (addLeftEmbedding j) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · intro h; exact ⟨m - j, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [this, Finset.sum_map]
  rfl

theorem lhs_eq (hcount : ∀ n k : ℕ, k ≤ n →
      ((rgs n).filter fun f => ∀ i : Fin n, (i : ℕ) < k → f i = (i : ℕ)).card = bb (n - k) k)
    (hbb : ∀ m k : ℕ, (bb m k : ℚ) = ∑ i ∈ Finset.range (m + 1),
      EE (m - i) * ((i : ℚ) + k) ^ m / (Nat.factorial i : ℚ)) (n : ℕ) :
    (A347420 n : ℚ) = G n := by
  unfold A347420 G
  push_cast
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [hcount n k (by rw [Finset.mem_range] at hk; omega), hbb])]
  rw [tri_swap]
  conv_rhs => rw [Finset.sum_congr rfl (fun m _ => Finset.mul_sum _ _ _)]
  rw [tri_shift]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show n - k - j = n - (j + k) by omega, show n - (j + k) + j = n - k by omega]
  push_cast
  ring

theorem sum_alt (n i : ℕ) (hi : i < n + 1) :
    ∑ k ∈ Finset.Ico i (n + 1), (-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ) = EE (n - i) := by
  rw [Finset.sum_Ico_eq_sum_range]
  unfold EE
  rw [show n + 1 - i = n - i + 1 by omega]
  apply Finset.sum_congr rfl
  intro t _
  rw [show i + t - i = t by omega]

theorem rhs_eq (n : ℕ) :
    (2 : ℚ) ^ (n + 1) + ∑ k ∈ Finset.Ico 1 (n + 1), T (n + 1 - 1) k = G (n + 1) := by
  rw [show n + 1 - 1 = n by omega]
  unfold T G
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  -- binomial part
  have hb : ∑ k ∈ Finset.Ico 1 (n + 1), ((Nat.choose (n + 1) k : ℕ) : ℚ) = 2 ^ (n + 1) - 2 := by
    have h := Nat.sum_range_choose (n + 1)
    have hs : Finset.range (n + 1 + 1) = insert 0 (insert (n + 1) (Finset.Ico 1 (n + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h
    simp only [Nat.choose_zero_right, Nat.choose_self] at h
    have h' : ((∑ k ∈ Finset.Ico 1 (n + 1), Nat.choose (n + 1) k : ℕ) : ℚ) = 2 ^ (n + 1) - 2 := by
      have : ∑ k ∈ Finset.Ico 1 (n + 1), Nat.choose (n + 1) k = 2 ^ (n + 1) - 2 := by omega
      rw [this, Nat.cast_sub (by
        have : 2 ≤ 2 ^ (n + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact this)]
      push_cast; ring
    rw [← h']; push_cast; rfl
  rw [hb]
  -- main double sum
  set Y : ℕ → ℚ := fun i => ∑ j ∈ Finset.range (i + 2),
    ((i : ℚ) + 1) ^ (n - i + j) / (Nat.factorial j : ℚ) with hY
  have hterm : ∀ k i j : ℕ, ((i + 1 : ℚ)) ^ (n - i + j) * (-1) ^ (k - i) /
      ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ)) =
      (((i : ℚ) + 1) ^ (n - i + j) / (Nat.factorial j : ℚ)) *
        ((-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ)) := by
    intro k i j
    have h1 : (Nat.factorial j : ℚ) ≠ 0 := by positivity
    have h2 : (Nat.factorial (k - i) : ℚ) ≠ 0 := by positivity
    field_simp
  have hS : ∀ k, ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 2),
      ((i + 1 : ℚ)) ^ (n - i + j) * (-1) ^ (k - i) /
        ((Nat.factorial j : ℚ) * (Nat.factorial (k - i) : ℚ)) =
      ∑ i ∈ Finset.range (k + 1), Y i * ((-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ)) := by
    intro k
    apply Finset.sum_congr rfl
    intro i _
    simp only [hterm, hY, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun k _ => hS k)]
  have hsplit : ∑ k ∈ Finset.Ico 1 (n + 1), ∑ i ∈ Finset.range (k + 1),
      Y i * ((-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ)) =
      ∑ k ∈ Finset.Ico 0 (n + 1), ∑ i ∈ Finset.range (k + 1),
      Y i * ((-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ)) - Y 0 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
    simp
  rw [hsplit]
  have hswap : ∑ k ∈ Finset.Ico 0 (n + 1), ∑ i ∈ Finset.range (k + 1),
      Y i * ((-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ)) =
      ∑ i ∈ Finset.Ico 0 (n + 1), ∑ k ∈ Finset.Ico i (n + 1),
      Y i * ((-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ)) := by
    rw [Finset.sum_Ico_Ico_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.range_eq_Ico]
  rw [hswap]
  have hinner : ∀ i ∈ Finset.Ico 0 (n + 1), ∑ k ∈ Finset.Ico i (n + 1),
      Y i * ((-1 : ℚ) ^ (k - i) / (Nat.factorial (k - i) : ℚ)) = Y i * EE (n - i) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [← Finset.mul_sum, sum_alt n i hi.2]
  rw [Finset.sum_congr rfl hinner]
  have hY0 : Y 0 = 2 := by
    simp only [hY]
    norm_num [Finset.sum_range_succ]
  rw [hY0]
  -- right side
  rw [Finset.sum_range_succ']
  have hz : ∑ j ∈ Finset.range (0 + 1), ((0 : ℕ) : ℚ) ^ (n + 1 - 0 + j) / (Nat.factorial j : ℚ) = 0 := by
    simp
  rw [← Finset.range_eq_Ico]
  have hm : ∀ i ∈ Finset.range (n + 1), EE (n + 1 - (i + 1)) *
      ∑ j ∈ Finset.range (i + 1 + 1), ((i + 1 : ℕ) : ℚ) ^ (n + 1 - (i + 1) + j) /
        (Nat.factorial j : ℚ) = Y i * EE (n - i) := by
    intro i _
    rw [show n + 1 - (i + 1) = n - i by omega, mul_comm]
    simp only [hY]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hm]
  simp

end OMA.P_oeis_a380179

theorem OMA.solution : type_of% @OMA.S_oeis_a380179.main := by
  intro n
  rw [OMA.P_oeis_a380179.lhs_eq OMA.P_oeis_a380179.rgs_count OMA.P_oeis_a380179.bb_eq n]
  cases n with
  | zero => simp [OMA.P_oeis_a380179.G, OMA.P_oeis_a380179.EE]
  | succ n => exact (OMA.P_oeis_a380179.rhs_eq n).symm
