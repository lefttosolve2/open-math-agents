import OMAReductions.R_oeis_a256224_R1

-- Step oeis-a256224.R1.H1: hypothesis H1 of reduction oeis-a256224.R1
-- Credit: @markgoho
-- The first 200 greedy steps are replayed by a Boolean checker (bitmask of used values, bitmask
-- of prime powers below 512) that is proved sound against the sInf definition.

open OMA.S_oeis_a256224 OMA.R_oeis_a256224_R1

namespace OMA.A256224

def ppMask : ℕ := 1703806605896072823853452820875856471690324426199432818136120552345522909359254944148497301797600772225295580730528872090201848101532002436195050842696636

theorem pp_ok : ∀ g < 512, (ppMask.testBit g = true ↔ IsPrimePow g) := by
  decide +kernel

def pred (x y used m : ℕ) : Bool :=
  !used.testBit m && ppMask.testBit (Nat.gcd y m) && (Nat.gcd x m == 1)

def first (x y used : ℕ) : ℕ → ℕ → ℕ
  | m, 0 => m
  | m, fuel + 1 => if pred x y used m then m else first x y used (m + 1) fuel

theorem first_min (x y used : ℕ) : ∀ fuel m j, m ≤ j → j < first x y used m fuel →
    pred x y used j = false := by
  intro fuel
  induction fuel with
  | zero => intro m j h1 h2; simp only [first] at h2; omega
  | succ fuel ih =>
    intro m j h1 h2
    simp only [first] at h2
    by_cases hp : pred x y used m = true
    · rw [if_pos hp] at h2; omega
    · rw [if_neg hp] at h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · simpa using hp
      · exact ih (m + 1) j hlt h2

def chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, used => (List.range 101).all (fun m => m == 0 || used.testBit m)
  | n + 1, x, y, used =>
    (fun v => decide (0 < y) && decide (y < 512) && pred x y used v &&
      chk n v x (used ||| 2 ^ v)) (first x y used 0 512)

theorem pred_iff (k x y used m : ℕ) (hx : x = (f k).getD 0 0) (hy : y = (f k).getD 1 0)
    (hy0 : 0 < y) (hy1 : y < 512) (hused : ∀ m, used.testBit m = true ↔ m ∈ f k) :
    pred x y used m = true ↔ m ∈ {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
      Nat.gcd ((f k).getD 0 0) m = 1} := by
  have hg : Nat.gcd y m < 512 := lt_of_le_of_lt (Nat.gcd_le_left m hy0) hy1
  have hpp := pp_ok _ hg
  have hu := hused m
  subst hx
  subst hy
  simp only [pred, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun hm => ?_, hpp.mp h2, h3⟩
    rw [hu.mpr hm] at h1
    exact Bool.noConfusion h1
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, hpp.mpr h2⟩, h3⟩
    by_contra hc
    exact h1 (hu.mp (by simpa using hc))

theorem sound : ∀ n k x y used, x = (f k).getD 0 0 → y = (f k).getD 1 0 →
    (∀ m, used.testBit m = true ↔ m ∈ f k) → chk n x y used = true →
    ∀ m, 1 ≤ m → m ≤ 100 → m ∈ f (k + n) := by
  intro n
  induction n with
  | zero =>
    intro k x y used _ _ hused h m h1 h100
    simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
    rcases h m (by omega) with h0 | h0
    · omega
    · exact (hused m).mp h0
  | succ n ih =>
    intro k x y used hx hy hused h m h1 h100
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hy0, hy1⟩, hp⟩, hrest⟩ := h
    have hv := (pred_iff k x y used _ hx hy hy0 hy1 hused).mp hp
    have hs : sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} = first x y used 0 512 := by
      apply le_antisymm (Nat.sInf_le hv)
      by_contra hlt
      have hmem := Nat.sInf_mem (⟨_, hv⟩ : Set.Nonempty _)
      have hf := first_min x y used 512 0 _ (Nat.zero_le _) (not_le.mp hlt)
      rw [(pred_iff k x y used _ hx hy hy0 hy1 hused).mpr hmem] at hf
      exact Bool.noConfusion hf
    have hfs : f (k + 1) = first x y used 0 512 :: f k := by rw [f_succ, hs]
    have := ih (k + 1) (first x y used 0 512) x (used ||| 2 ^ first x y used 0 512)
      (by rw [hfs]; rfl) (by rw [hfs, hx]; rfl)
      (by
        intro j
        rw [hfs, Nat.testBit_or, Bool.or_eq_true, hused j, Nat.testBit_two_pow,
          decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl h.symm
        · rintro (h | h)
          · exact Or.inr h.symm
          · exact Or.inl h)
      hrest m h1 h100
    rwa [show k + (n + 1) = k + 1 + n by omega]

theorem used0 : ∀ m, (14 : ℕ).testBit m = true ↔ m ∈ f 0 := by
  intro m
  rw [show f 0 = [3, 2, 1] from rfl]
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> decide
  · have hlt : 14 < 2 ^ m := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp
    omega

theorem run : chk 200 3 2 14 = true := by decide +kernel

end OMA.A256224

theorem OMA.solution : OMA.R_oeis_a256224_R1.H1 := by
  intro m h1 h100
  have hm : m ∈ f (0 + 200) := OMA.A256224.sound 200 0 3 2 14 rfl rfl OMA.A256224.used0
    OMA.A256224.run m h1 h100
  have hlen : (f 200).length = 203 := (inv 200).2.2.2.1
  have hm' : m ∈ (f 200).reverse := List.mem_reverse.mpr hm
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm'
  have hi' : i < 203 := by rw [List.length_reverse, hlen] at hi; exact hi
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq (i + 1) 203 (by omega), Nat.add_sub_cancel, rev_getD_le 200 203 i (by omega) (by omega),
    List.getD_eq_getElem _ _ hi, hget]
