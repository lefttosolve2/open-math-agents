import OMAStatements.S_oeis_a113318

/-!
OEIS A113318 is complete: a verified exhaustive search.

A term has pairwise distinct decimal digits, so it is below `10 ^ 10`. The search walks the
decimal expansion from the least significant digit. At depth `j` it knows `s = m % 10 ^ j`, hence
the low `j` digits of `m` and of `m ^ 4`; it stops as soon as two of these digits already clash.
`explore 10 0 0` visits 16631 nodes and is evaluated by the kernel.
-/

namespace OMA.A113318

/-- The decimal digit of `n` at position `i`. -/
def dg (n i : ℕ) : ℕ := n / 10 ^ i % 10

/-- The property defining A113318. -/
def P (m : ℕ) : Prop :=
  0 < m ∧ (Nat.digits 10 m).Nodup ∧ ∀ d ∈ Nat.digits 10 (m ^ 4), d ∉ Nat.digits 10 m

theorem getElem_digits (n i : ℕ) (hi : i < (Nat.digits 10 n).length) :
    (Nat.digits 10 n)[i] = dg n i := by
  have h := Nat.getD_digits n i (b := 10) (by norm_num)
  rw [List.getD_eq_getElem _ _ hi] at h
  exact h

theorem dg_mem_digits {n i : ℕ} (hi : 10 ^ i ≤ n) : dg n i ∈ Nat.digits 10 n := by
  have hlen : i < (Nat.digits 10 n).length := (Nat.lt_digits_length_iff (by norm_num) n).mpr hi
  rw [← getElem_digits n i hlen]
  exact List.getElem_mem hlen

theorem P_A {m i j : ℕ} (hP : P m) (hij : i < j) (hj : 10 ^ j ≤ m) : dg m i ≠ dg m j := by
  have hlj : j < (Nat.digits 10 m).length := (Nat.lt_digits_length_iff (by norm_num) m).mpr hj
  have hli : i < (Nat.digits 10 m).length := lt_trans hij hlj
  rw [← getElem_digits m i hli, ← getElem_digits m j hlj]
  intro h
  have := (hP.2.1.getElem_inj_iff (hi := hli) (hj := hlj)).mp h
  omega

theorem P_B {m a b : ℕ} (hP : P m) (ha : 10 ^ a ≤ m ^ 4) (hb : 10 ^ b ≤ m) :
    dg (m ^ 4) a ≠ dg m b := by
  intro h
  exact hP.2.2 _ (dg_mem_digits ha) (h ▸ dg_mem_digits hb)

theorem P_lt {m : ℕ} (hP : P m) : m < 10 ^ 10 := by
  have hsub : (Nat.digits 10 m).toFinset ⊆ Finset.range 10 := by
    intro d hd
    rw [List.mem_toFinset] at hd
    exact Finset.mem_range.mpr (Nat.digits_lt_base (by norm_num) hd)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hP.2.1, Finset.card_range] at hcard
  calc m < 10 ^ (Nat.digits 10 m).length := Nat.lt_base_pow_length_digits (by norm_num)
    _ ≤ 10 ^ 10 := Nat.pow_le_pow_right (by norm_num) hcard

theorem dg_mod {m j i : ℕ} (h : i < j) : dg (m % 10 ^ j) i = dg m i := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
  unfold dg
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (Nat.succ_ne_zero k))]

theorem dg_pow_mod {m j i : ℕ} (h : i < j) : dg ((m % 10 ^ j) ^ 4) i = dg (m ^ 4) i := by
  rw [← dg_mod h (m := (m % 10 ^ j) ^ 4), ← Nat.pow_mod, dg_mod h]

/-- The 26 terms. -/
def L : List ℕ :=
  [2, 3, 4, 7, 8, 9, 24, 27, 28, 32, 42, 52, 53, 58, 59, 67, 89, 93, 203, 258, 284, 324, 329,
    832, 843, 2673]

/-- Necessary condition read off the low `j` digits; only clashes involving position `j - 1`. -/
def ok : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, s =>
    (List.range k).all (fun i => dg s k != dg s i) &&
    (List.range (k + 1)).all (fun i => dg (s ^ 4) k != dg s i && dg (s ^ 4) i != dg s k)

/-- Necessary condition for `s` itself, when `s` has exactly `j` digits. -/
def excl (j s : ℕ) : Bool :=
  (List.range (4 * j)).all fun a => (List.range j).all fun b =>
    !(decide (10 ^ a ≤ s ^ 4) && dg (s ^ 4) a == dg s b)

def term (j s : ℕ) : Bool :=
  !(decide (10 ^ (j - 1) ≤ s)) || L.contains s || !(excl j s)

def explore : ℕ → ℕ → ℕ → Bool
  | 0, j, s => !(ok j s) || term j s
  | f + 1, j, s =>
    !(ok j s) || (term j s && (List.range 10).all fun d => explore f (j + 1) (s + d * 10 ^ j))

theorem one_le_of_P {m : ℕ} (hP : P m) : 1 ≤ m := hP.1

theorem le_pow_four {m : ℕ} (_hm : 1 ≤ m) : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m

theorem ok_of_P {m j : ℕ} (hP : P m) (hm : 10 ^ (j - 1) ≤ m) : ok j (m % 10 ^ j) = true := by
  cases j with
  | zero => rfl
  | succ k =>
    have hk : 10 ^ k ≤ m := by simpa using hm
    have h4 : m ≤ m ^ 4 := le_pow_four (one_le_of_P hP)
    unfold ok
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    constructor
    · intro i hi
      rw [List.mem_range] at hi
      rw [dg_mod (Nat.lt_succ_self k), dg_mod (Nat.lt_succ_of_lt hi)]
      simpa using (P_A hP hi hk).symm
    · intro i hi
      rw [List.mem_range] at hi
      have hik : 10 ^ i ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp hi)
      rw [dg_pow_mod (Nat.lt_succ_self k), dg_pow_mod hi, dg_mod (Nat.lt_succ_self k), dg_mod hi]
      have h1 := P_B hP (le_trans hk h4) (le_trans hik hk)
      have h2 := P_B hP (le_trans (le_trans hik hk) h4) hk
      simp [h1, h2]

theorem excl_of_P {j s : ℕ} (hP : P s) (hlo : 10 ^ (j - 1) ≤ s) : excl j s = true := by
  unfold excl
  rw [List.all_eq_true]
  intro a _
  rw [List.all_eq_true]
  intro b hb
  rw [List.mem_range] at hb
  by_cases ha : 10 ^ a ≤ s ^ 4
  · have hb' : 10 ^ b ≤ s :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo
    have := P_B hP ha hb'
    simp [ha, this]
  · simp [ha]

theorem term_sound {j s : ℕ} (ht : term j s = true) (hlo : 10 ^ (j - 1) ≤ s) (hP : P s) :
    s ∈ L := by
  unfold term at ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_iff_mem] at ht
  rcases ht with (h | h) | h
  · exact absurd hlo h
  · exact h
  · rw [excl_of_P hP hlo] at h
    exact absurd h (by decide)

theorem sound : ∀ f j s, explore f j s = true → ∀ m, P m → m % 10 ^ j = s →
    10 ^ (j - 1) ≤ m → m < 10 ^ (j + f) → m ∈ L := by
  intro f
  induction f with
  | zero =>
    intro j s he m hP hs hlo hhi
    have hms : m = s := by rw [← hs]; exact (Nat.mod_eq_of_lt (by simpa using hhi)).symm
    have hok : ok j s = true := hs ▸ ok_of_P hP hlo
    unfold explore at he
    rw [hok] at he
    subst hms
    exact term_sound (by simpa using he) hlo hP
  | succ f ih =>
    intro j s he m hP hs hlo hhi
    have hok : ok j s = true := hs ▸ ok_of_P hP hlo
    unfold explore at he
    rw [hok] at he
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at he
    obtain ⟨hterm, hall⟩ := he
    by_cases hlt : m < 10 ^ j
    · have hms : m = s := by rw [← hs]; exact (Nat.mod_eq_of_lt hlt).symm
      subst hms
      exact term_sound hterm hlo hP
    · have hge : 10 ^ j ≤ m := not_lt.mp hlt
      have hd : m / 10 ^ j % 10 ∈ List.range 10 := List.mem_range.mpr (Nat.mod_lt _ (by norm_num))
      have hchild := hall _ hd
      apply ih (j + 1) _ hchild m hP
      · rw [Nat.mod_pow_succ, hs, Nat.mul_comm]
      · simpa using hge
      · have : j + 1 + f = j + (f + 1) := by omega
        rw [this]; exact hhi

theorem search : explore 10 0 0 = true := by decide +kernel

end OMA.A113318

open OMA.A113318 in
theorem OMA.solution : type_of% @OMA.S_oeis_a113318.main := by
  ext m
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hP : P m := ⟨h1, h2, h3⟩
    have hL : m ∈ L :=
      sound 10 0 0 search m hP (Nat.mod_one m) (by rw [Nat.zero_sub, pow_zero]; exact h1)
        (by simpa using P_lt hP)
    simpa [L] using hL
  · intro hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num
