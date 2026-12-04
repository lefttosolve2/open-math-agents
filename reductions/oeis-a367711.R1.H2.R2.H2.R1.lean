import OMAReductions.R_oeis_a367711_R1_H2_R2

/-!
At each checkpoint, compare unused primes up to the end of the next block with
previously selected values above that end. Conservation of cardinality makes
this single comparison sufficient for every composite position in the block.
The checkpoints advance by approximately s/(2 log₂ s).

Credit: @para1lel. The term-index and freshness lemmas use the arguments by
@ECqwq and @fundedkaizen in the merged A367711 neighbor reduction.
-/
namespace OMA.R_oeis_a367711_R1_H2_R2_H2_R1
open OMA.S_oeis_a367711 Finset

/-- Composite exceptions in the initial segment. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 1024 → ¬(a n).Prime → a n ≤ n →
  (n=9 ∧ a n=9) ∨ (n=10 ∧ a n=8) ∨ (n=59 ∧ a n=49)

/-- Prime holes must pay for the block length and for overshoots in the prefix. -/
def H2 : Prop := ∀ j : ℕ,
  let advance := fun s : ℕ => s + max 1 (s / (2*(s.log2+1)))
  let s := advance^[j] 1024
  let b := advance s
  let S := (Icc 1 s).image a
  b-1 + (S \ Icc 2 b).card ≤ ((Icc 2 b \ S).filter Nat.Prime).card + s

lemma len (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma at_index (k : ℕ) : a (k+1) = (terms k).headD 0 := by
  have ha : a (k+1) = (terms (k+1)).reverse.getD k 0 := by
    unfold a
    rw [if_neg (by omega)]
    rfl
  rw [ha, show terms (k+1) = next (terms k) :: terms k by rfl, List.reverse_cons,
    List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega)]
  cases k with
  | zero => rfl
  | succ k =>
    rw [show terms (k+1) = next (terms k) :: terms k by rfl, List.reverse_cons,
      List.getD_append_right _ _ _ _ (by rw [List.length_reverse, len])]
    simp [len]

lemma mem_le_sum (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y t ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · have := ih hx
      simp only [List.sum_cons]
      omega

lemma guide_ge_two {x : ℕ} (hx : 2 ≤ x) : 2 ≤ sopfr x := by
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hm := (Nat.mem_primeFactorsList (by omega : x ≠ 0)).mpr ⟨hp, Nat.minFac_dvd x⟩
  exact le_trans hp.two_le (mem_le_sum _ _ hm)

lemma next_mem (k : ℕ) (hk : 2 ≤ a (k+1)) :
    0 < a (k+2) ∧ a (k+2) ∉ terms k ∧ 1 < Nat.gcd (a (k+2)) (sopfr (a (k+1))) := by
  rw [at_index k] at hk ⊢
  rw [at_index (k+1)]
  have hg := guide_ge_two hk
  let g := sopfr ((terms k).headD 0)
  let choices := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x g}
  have h : 2 ≤ g := hg
  change sInf choices ∈ choices
  apply Nat.sInf_mem
  refine ⟨g * ((terms k).sum + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
  · intro hm
    have := mem_le_sum _ _ hm
    have hb := Nat.mul_le_mul_right ((terms k).sum + 1) (by omega : 1 ≤ g)
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
    omega

lemma value_ge_two (k : ℕ) : 2 ≤ a (k+1) := by
  induction k with
  | zero => rw [at_index]; decide
  | succ k ih =>
    obtain ⟨hpos, _, hg⟩ := next_mem k ih
    change 2 ≤ a (k+2)
    by_contra! h
    have he : a (k+2) = 1 := by omega
    rw [he, Nat.gcd_one_left] at hg
    omega

lemma mem_terms_iff (x k : ℕ) :
    x ∈ terms k ↔ ∃ n, 1 ≤ n ∧ n ≤ k + 1 ∧ a n = x := by
  induction k with
  | zero =>
    have ha : a 1 = 2 := by simpa [terms] using at_index 0
    change x ∈ [2] ↔ ∃ n, 1 ≤ n ∧ n ≤ 0 + 1 ∧ a n = x
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, by decide, by decide, ha⟩
    · rintro ⟨n, hn₁, hn₂, h⟩
      have hn : n = 1 := by omega
      rw [hn, ha] at h
      exact h.symm
  | succ k ih =>
    have hstep : terms (k + 1) = a (k + 2) :: terms k := by
      rw [at_index (k + 1)]
      rfl
    rw [hstep, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨n, hn₁, hn₂, hn⟩)
      · exact ⟨k + 2, by omega, by omega, h.symm⟩
      · exact ⟨n, hn₁, by omega, hn⟩
    · rintro ⟨n, hn₁, hn₂, hn⟩
      by_cases h : n = k + 2
      · exact Or.inl (h ▸ hn.symm)
      · exact Or.inr ⟨n, hn₁, by omega, hn⟩

lemma value_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    a i ≠ a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  intro h
  exact (next_mem k (value_ge_two k)).2.1
    ((mem_terms_iff _ _).mpr ⟨i, hi, by omega, h⟩)

/-- Positive indices have distinct sequence values. -/
theorem a_injOn_positive : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (value_ne_of_lt hi hij h).elim
  · rfl
  · exact (value_ne_of_lt hj hji h.symm).elim

/-- The conservation identity counts missing composites by counting prime holes and overshoots. -/
theorem balance (S : Finset ℕ) (b : ℕ) :
    (((Icc 2 b \ S).filter (fun v => ¬v.Prime)).card +
      ((Icc 2 b \ S).filter Nat.Prime).card) + S.card = b-1 + (S \ Icc 2 b).card := by
  have hp := (Icc 2 b \ S).card_filter_add_card_filter_not Nat.Prime
  have hlu := card_sdiff_add_card_inter (Icc 2 b) S
  have hru := card_sdiff_add_card_inter S (Icc 2 b)
  rw [inter_comm S] at hru
  rw [Nat.card_Icc] at hlu
  omega

/-- At a checkpoint s a single integer inequality controls every subsequent index up to b. -/
theorem block {a : ℕ → ℕ} {s b : ℕ} (hinj : Set.InjOn a (Set.Ici 1))
    (ha : ∀ n, 1 ≤ n → 2 ≤ a n)
    (h : let S := (Icc 1 s).image a
         b-1 + (S \ Icc 2 b).card ≤ ((Icc 2 b \ S).filter Nat.Prime).card + s)
    {n : ℕ} (hs : s < n) (hn : n ≤ b) (hc : ¬ (a n).Prime) : n < a n := by
  let S := (Icc 1 s).image a
  have hcard : S.card = s := by
    rw [show S = _ from rfl, card_image_of_injOn (hinj.mono (fun i hi => (mem_Icc.mp hi).1)), Nat.card_Icc]
    omega
  change b-1 + (S \ Icc 2 b).card ≤ ((Icc 2 b \ S).filter Nat.Prime).card + s at h
  have eq := balance S b
  rw [hcard] at eq
  have empty : ((Icc 2 b \ S).filter (fun v => ¬v.Prime)) = ∅ := card_eq_zero.mp (by omega)
  by_contra! late
  have unm : a n ∉ S := by
    rintro hm
    obtain ⟨i,hi,hval⟩ := mem_image.mp hm
    obtain ⟨hi,his⟩ := mem_Icc.mp hi
    have e := hinj hi (show n ∈ Set.Ici 1 by change 1 ≤ n; omega) hval
    omega
  have inside : a n ∈ (Icc 2 b \ S).filter (fun v => ¬v.Prime) :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨ha n (by omega),late.trans hn⟩,unm⟩,hc⟩
  simp [empty] at inside


lemma locate_block (f : ℕ → ℕ) (hf : ∀ s, s < f s) {n : ℕ} (hn : 1024 < n) :
    ∃ j : ℕ, f^[j] 1024 < n ∧ n ≤ f (f^[j] 1024) := by
  have grows (j : ℕ) : j ≤ f^[j] 1024 := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hf _))
  let h : ∃ i : ℕ, n ≤ f^[i] 1024 := ⟨n,grows n⟩
  have good := Nat.find_spec h
  have pos : Nat.find h ≠ 0 := by
    intro he
    rw [he] at good
    exact hn.not_ge good
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have bad := Nat.find_min h (show j < Nat.find h by omega)
  rw [hj,Function.iterate_succ_apply'] at good
  exact ⟨j,lt_of_not_ge bad,good⟩

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1_H2_R2.H2 := by
  intro finite counts n hn hc late
  by_cases small : n ≤ 1024
  · exact finite n hn small hc late
  let f := fun s : ℕ => s + max 1 (s / (2*(s.log2+1)))
  have inc (s) : s < f s := by dsimp [f]; omega
  obtain ⟨j,hs,hb⟩ := locate_block f inc (by omega : 1024 < n)
  have lower (k : ℕ) (hk : 1 ≤ k) : 2 ≤ a k := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact value_ge_two t
  exact ((block a_injOn_positive lower (counts j) hs hb hc).not_ge late).elim

end OMA.R_oeis_a367711_R1_H2_R2_H2_R1
