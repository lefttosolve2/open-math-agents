import OMAReductions.R_oeis_a092842_R1
-- Step oeis-a092842.R1.H1: hypothesis H1 of reduction oeis-a092842.R1
-- Credit: @ehsanmok

namespace A092842H1

open OMA.S_oeis_a092842

def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 119).all (fun d => decide (n < d * d) || n % d != 0)

theorem primeB_iff (n : ℕ) (hn : n < 14641) : primeB n = true ↔ n.Prime := by
  unfold primeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range',
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hpr : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hp2 := hpr.two_le
    have hle : Nat.minFac n ≤ 120 := by
      by_contra hc
      have : 121 * 121 ≤ Nat.minFac n ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨i, hi, hd⟩ : ∃ i, i < 119 ∧ 2 + i = Nat.minFac n := ⟨Nat.minFac n - 2, by omega, by omega⟩
    have := hall (Nat.minFac n) ⟨i, hi, by omega⟩
    rcases this with h | h
    · rw [pow_two] at hsq; omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d ⟨i, hi, rfl⟩
    by_cases h : n % (2 + 1 * i) = 0
    · left
      have hd : (2 + 1 * i) ∣ n := Nat.dvd_of_mod_eq_zero h
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
      · omega
      · rw [h1]
        have := hp.two_le
        nlinarith
    · right; exact h

def srch (l : List ℕ) (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if (!l.contains m && primeB (a * m + 1)) = true then m else srch l a f (m + 1)

def nxt (l : List ℕ) : ℕ := srch l (l.getLastD 1) 200 1

def okStep (l : List ℕ) : Bool :=
  decide (0 < nxt l) && !l.contains (nxt l) && decide (l.getLastD 1 * nxt l + 1 < 14641) &&
    primeB (l.getLastD 1 * nxt l + 1) &&
    (List.range (nxt l)).all (fun m => m == 0 || l.contains m || !primeB (l.getLastD 1 * m + 1))

theorem okStep_sInf (l : List ℕ) (h : okStep l = true) :
    sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (l.getLastD 1 * m + 1).Prime} = nxt l := by
  unfold okStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hpos, hnot⟩, hlt⟩, hpr⟩, hall⟩ := h
  have hv : nxt l ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ (l.getLastD 1 * m + 1).Prime} :=
    ⟨hpos, by simpa using hnot, (primeB_iff _ hlt).1 hpr⟩
  refine le_antisymm (Nat.sInf_le hv) (le_csInf ⟨_, hv⟩ ?_)
  rintro m ⟨hm0, hml, hmp⟩
  by_contra hc
  replace hc := Nat.lt_of_not_le hc
  have hb : l.getLastD 1 * m + 1 < 14641 := by
    have := Nat.mul_le_mul_left (l.getLastD 1) hc.le
    omega
  rcases hall m hc with (h0 | h1) | h2
  · omega
  · exact hml h1
  · rw [(primeB_iff _ hb).2 hmp] at h2
    exact Bool.noConfusion h2

def step (l : List ℕ) : List ℕ := l ++ [nxt l]

def chk : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, l => okStep l && chk n (step l)

set_option maxRecDepth 100000 in
theorem chk_ok : chk 105 [1] = true := by decide +kernel

theorem chk_pre (n : ℕ) : ∀ (k : ℕ) (l : List ℕ), pre k = l → chk n l = true →
    pre (k + n) = step^[n] l := by
  induction n with
  | zero => intro k l h _; simpa using h
  | succ n ih =>
    intro k l h hc
    simp only [chk, Bool.and_eq_true] at hc
    have h1 : pre (k + 1) = step l := by
      show pre k ++ [sInf {m : ℕ | 0 < m ∧ m ∉ pre k ∧ ((pre k).getLastD 1 * m + 1).Prime}] = _
      rw [h, okStep_sInf l hc.1]
      rfl
    rw [show k + (n + 1) = (k + 1) + n by omega, ih (k + 1) (step l) h1 hc.2,
      Function.iterate_succ_apply]

def LIT : List ℕ := [1, 2, 3, 4, 7, 6, 5, 8, 9, 12, 13, 10, 15, 14, 17, 18, 11, 30, 19, 22, 16, 21, 20, 23, 26, 33, 34, 27, 28, 24, 25, 42, 31, 36, 32, 29, 38, 39, 48, 37, 40, 43, 46, 51, 50, 45, 52, 49, 54, 44, 47, 56, 41, 62, 59, 60, 53, 66, 35, 68, 57, 58, 55, 70, 61, 76, 63, 74, 69, 72, 71, 98, 75, 64, 67, 78, 77, 84, 73, 82, 85, 88, 81, 80, 87, 94, 90, 65, 86, 95, 92, 99, 100, 79, 102, 83, 114, 97, 108, 89, 104, 119, 120, 93, 96, 91]

set_option maxRecDepth 100000 in
theorem iter_eq : step^[105] [1] = LIT := by decide +kernel

set_option maxRecDepth 100000 in
theorem lit_mem : ∀ n ≤ 100, 1 ≤ n → n ∈ LIT := by decide +kernel

theorem pre_len (k : ℕ) : (pre k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (pre k ++ [_]).length = _
    simp [ih]

theorem pre_prefix (k n : ℕ) : pre k <+: pre (k + n) := by
  induction n with
  | zero => exact List.prefix_refl _
  | succ n ih =>
    refine ih.trans ?_
    show pre (k + n) <+: pre (k + n) ++ [_]
    exact List.prefix_append _ _

theorem pre105 : pre 105 = LIT := by
  have := chk_pre 105 0 [1] rfl chk_ok
  rw [zero_add] at this
  rw [this, iter_eq]

end A092842H1

open OMA.S_oeis_a092842 A092842H1

theorem OMA.solution : OMA.R_oeis_a092842_R1.H1 := by
  intro n hn h1
  have hmem : n ∈ pre 105 := by rw [pre105]; exact lit_mem n hn h1
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hmem
  rw [pre_len] at hi
  refine ⟨i + 1, by omega, ?_⟩
  unfold b
  rw [Nat.add_sub_cancel]
  have hpre : pre i <+: pre 105 := by
    have := pre_prefix i (105 - i)
    rwa [show i + (105 - i) = 105 by omega] at this
  have hlen : i < (pre i).length := by rw [pre_len]; omega
  rw [List.getD_eq_getElem _ _ hlen, hpre.getElem hlen]
  exact hie
