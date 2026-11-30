import OMAReductions.R_oeis_a083125_R1

/-!
Harminc and Soták, *Palindromes in arithmetic progressions*, Fibonacci Quarterly 36 (1998),
Theorem 1, characterize progressions containing arbitrarily large decimal palindromes. The
construction below proves the direction needed here using an idempotent power of ten modulo the
stride. A missing target can have only finitely many visited palindrome partners. Consequently
it suffices for the greedy range to contain two complete progressions, ending in 2 and 5;
their positive strides can be different and need not be bounded.
-/

namespace OMA.R_oeis_a083125_R1_H2_R1

open OMA.S_oeis_a083125

def H1 : Prop := ∀ a : ℕ → ℕ, IsA083125 a → ∃ start stride : ℕ,
  start % 10 = 2 ∧ 0 < stride ∧ 10 ∣ stride ∧ ∀ j : ℕ, ∃ n : ℕ, a n = start + stride * j

def H2 : Prop := ∀ a : ℕ → ℕ, IsA083125 a → ∃ start stride : ℕ,
  start % 10 = 5 ∧ 0 < stride ∧ 10 ∣ stride ∧ ∀ j : ℕ, ∃ n : ℕ, a n = start + stride * j

lemma idempotent_decimal_width (modulus minimum : ℕ) (hm : 0 < modulus) :
    ∃ width : ℕ, minimum ≤ width ∧ 0 < width ∧
      (10 : ZMod modulus) ^ width * 10 ^ width = 10 ^ width := by
  let : NeZero modulus := ⟨hm.ne'⟩
  let base : ZMod modulus := 10
  have collision := not_injective_infinite_finite (fun index : ℕ => base ^ index)
  unfold Function.Injective at collision
  push Not at collision
  obtain ⟨first, second, same, different⟩ := collision
  have ordered : ∃ lo hi : ℕ, lo < hi ∧ base ^ lo = base ^ hi := by
    rcases lt_or_gt_of_ne different with before | after
    · exact ⟨first, second, before, same⟩
    · exact ⟨second, first, after, same.symm⟩
  obtain ⟨lo, hi, before, same⟩ := ordered
  let period := hi - lo
  have hl : lo + period = hi := by dsimp [period]; omega
  have loop : base ^ lo * base ^ period = base ^ lo := by rw [← pow_add, hl, same]
  have periods (count : ℕ) : base ^ lo * (base ^ period) ^ count = base ^ lo := by
    induction count with
    | zero => simp
    | succ count ih => rw [pow_succ, ← mul_assoc, ih, loop]
  let width := period * (lo + minimum + 1)
  have pp : 0 < period := by dsimp [period]; omega
  have big : lo + minimum + 1 ≤ width := Nat.le_mul_of_pos_left _ pp
  have absorb : base ^ lo * base ^ width = base ^ lo := by
    simpa only [width, pow_mul] using periods (lo + minimum + 1)
  refine ⟨width, by omega, by omega, ?_⟩
  change base ^ width * base ^ width = base ^ width
  have split : base ^ (width - lo) * base ^ lo = base ^ width := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : lo ≤ width)]
  calc
    _ = base ^ (width - lo) * (base ^ lo * base ^ width) := by
      rw [← mul_assoc, split]
    _ = base ^ width := by rw [absorb, split]

lemma middle_reflection (pad : List ℕ) (symmetric : pad.reverse = pad) (count : ℕ) :
    ((List.replicate count (1 :: pad)).flatten ++ [1]).reverse =
      (List.replicate count (1 :: pad)).flatten ++ [1] := by
  induction count with
  | zero => simp
  | succ count ih =>
    conv_lhs => rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.reverse_append, ih]
    rw [List.replicate_succ', List.flatten_append]
    simp [List.reverse_cons, symmetric, List.append_assoc]

lemma repeated_value {modulus width : ℕ} (chunk ending : List ℕ) (hlen : chunk.length = width)
    (hone : Nat.ofDigits 10 chunk = 1)
    (idem : (10 : ZMod modulus) ^ width * 10 ^ width = 10 ^ width) (count : ℕ) :
    (10 : ZMod modulus) ^ width * (Nat.ofDigits 10 ((List.replicate count chunk).flatten ++ ending) : ℕ) =
      (10 : ZMod modulus) ^ width * ((count : ZMod modulus) + (Nat.ofDigits 10 ending : ℕ)) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, Nat.ofDigits_append, hone, hlen,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, mul_one,
      ← mul_assoc, idem, ih, Nat.cast_succ]
    ring

lemma reflected_frame (cap middle : List ℕ) (symmetric : middle.reverse = middle) :
    (cap ++ middle ++ cap.reverse).reverse = cap ++ middle ++ cap.reverse := by
  simp only [List.reverse_append, List.reverse_reverse, symmetric, List.append_assoc]

lemma palindrome_in_progression (start modulus bound : ℕ) (hmod : 0 < modulus)
    (lastDigit : ¬ 10 ∣ start) :
    ∃ number : ℕ, bound < number ∧ start ≤ number ∧ number ≡ start [MOD modulus] ∧ IsPalindrome number := by
  let : NeZero modulus := ⟨hmod.ne'⟩
  have positive : 0 < start := by by_contra! hz; exact lastDigit (by simp [Nat.eq_zero_of_le_zero hz])
  let digits := Nat.digits 10 start
  obtain ⟨width, large, widthPos, idem⟩ := idempotent_decimal_width modulus (max bound digits.length) hmod
  have covers : digits.length ≤ width := le_trans (le_max_right ..) large
  let cap := digits ++ List.replicate (width - digits.length) 0
  let pad := List.replicate (width - 1) (0 : ℕ)
  let chunk := 1 :: pad
  let ending := 1 :: cap.reverse
  let count := (-((Nat.ofDigits 10 ending : ℕ) : ZMod modulus)).val
  let tail := (List.replicate count chunk).flatten ++ ending
  let word := cap ++ tail
  have capLen : cap.length = width := by simp [cap]; omega
  have capVal : Nat.ofDigits 10 cap = start := by simp [cap, digits, Nat.ofDigits_digits]
  have chunkLen : chunk.length = width := by simp [chunk, pad]; omega
  have chunkVal : Nat.ofDigits 10 chunk = 1 := by simp [chunk, pad, Nat.ofDigits_cons]
  have tailEq := repeated_value chunk ending chunkLen chunkVal idem count
  have countEq : (count : ZMod modulus) = -((Nat.ofDigits 10 ending : ℕ) : ZMod modulus) := ZMod.natCast_zmod_val _
  rw [countEq, neg_add_cancel, mul_zero] at tailEq
  have sumEq : ((Nat.ofDigits 10 word : ℕ) : ZMod modulus) = (start : ZMod modulus) := by
    change ((Nat.ofDigits 10 (cap ++ tail) : ℕ) : ZMod modulus) = _
    rw [Nat.ofDigits_append, capVal, capLen, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change (start : ZMod modulus) + (10 : ZMod modulus)^width * (Nat.ofDigits 10 tail : ℕ) = _
    rw [show (10 : ZMod modulus)^width * (Nat.ofDigits 10 tail : ℕ) = 0 from tailEq, add_zero]
  have tailPos : 0 < Nat.ofDigits 10 tail := by
    apply Nat.pos_of_ne_zero
    intro hz
    have oneIn : 1 ∈ tail := List.mem_append_right _ (by simp [ending])
    have impossible := Nat.digits_zero_of_eq_zero (by decide : (10 : ℕ) ≠ 0) hz 1 oneIn
    omega
  have grows : bound < Nat.ofDigits 10 word ∧ start ≤ Nat.ofDigits 10 word := by
    change bound < Nat.ofDigits 10 (cap ++ tail) ∧ start ≤ Nat.ofDigits 10 (cap ++ tail)
    rw [Nat.ofDigits_append, capVal, capLen]
    have power : width < 10 ^ width := Nat.lt_pow_self (by decide : 1 < 10)
    have enough : 10 ^ width ≤ 10 ^ width * Nat.ofDigits 10 tail := Nat.le_mul_of_pos_right _ tailPos
    have lower := (le_max_left bound digits.length).trans large
    omega
  have legalCap (digit : ℕ) (inside : digit ∈ cap) : digit < 10 := by
    rcases List.mem_append.mp inside with original | zero
    · exact Nat.digits_lt_base (by decide) original
    · have := List.eq_of_mem_replicate zero; omega
  have legalWord (digit : ℕ) (inside : digit ∈ word) : digit < 10 := by
    rcases List.mem_append.mp inside with initial | rest
    · exact legalCap digit initial
    rcases List.mem_append.mp rest with repeated | last
    · obtain ⟨part, hp, hd⟩ := List.mem_flatten.mp repeated
      have same := List.eq_of_mem_replicate hp
      subst part
      rcases List.mem_cons.mp hd with unit | zero
      · omega
      · have := List.eq_of_mem_replicate zero; omega
    · rcases List.mem_cons.mp last with unit | back
      · omega
      · exact legalCap digit (List.mem_reverse.mp back)
  have capShape : cap = start % 10 :: (Nat.digits 10 (start / 10) ++ List.replicate (width - digits.length) 0) := by
    change Nat.digits 10 start ++ _ = _
    rw [Nat.digits_def' (by decide) positive]; rfl
  have lastOk : ∀ nonempty : word ≠ [], word.getLast nonempty ≠ 0 := by
    intro nonempty
    have endDigit : word.getLast? = some (start % 10) := by
      have suffix : word = (cap ++ (List.replicate count chunk).flatten ++ [1]) ++ cap.reverse := by
        simp [word, tail, ending, List.append_assoc]
      rw [suffix, List.getLast?_append, List.getLast?_reverse, capShape]; rfl
    rw [List.getLast?_eq_some_getLast nonempty] at endDigit
    have := Option.some.inj endDigit
    have nz : start % 10 ≠ 0 := fun z => lastDigit ((Nat.dvd_iff_mod_eq_zero ..).mpr z)
    omega
  have symmetry : word.reverse = word := by
    let middle := (List.replicate count chunk).flatten ++ [1]
    have reflected : middle.reverse = middle := middle_reflection pad (by simp [pad]) count
    have form : word = cap ++ middle ++ cap.reverse := by
      simp [word, tail, ending, middle, List.append_assoc]
    rw [form]; exact reflected_frame cap middle reflected
  refine ⟨Nat.ofDigits 10 word, grows.1, grows.2, (ZMod.natCast_eq_natCast_iff ..).mp sumEq, ?_⟩
  unfold IsPalindrome
  rw [Nat.digits_ofDigits 10 (by decide) word legalWord lastOk, symmetry]

lemma greedy_injective {a : ℕ → ℕ} (rules : IsA083125 a) : Function.Injective a := by
  have fresh {first second : ℕ} (prior : first < second) : a first ≠ a second := by
    cases second with
    | zero => omega
    | succ index => exact (rules.2 index).1.2.1 first (by omega)
  intro first second same
  rcases lt_trichotomy first second with prior | equal | later
  · exact (fresh prior same).elim
  · exact equal
  · exact (fresh later same.symm).elim

lemma reached_of_unbounded_partners {a : ℕ → ℕ} (rules : IsA083125 a) {target : ℕ} (ht : 0 < target)
    (partners : ∀ bound : ℕ, ∃ index : ℕ, bound < a index ∧ IsPalindrome (a index * target)) :
    ∃ index : ℕ, a index = target := by
  by_contra! missing
  let small : Set ℕ := {index | a (index + 1) ≤ target}
  have nextInj : Function.Injective (fun index : ℕ => a (index + 1)) := by
    intro first second same
    have := greedy_injective rules same
    omega
  have finite : small.Finite := (Set.finite_le_nat target).preimage nextInj.injOn
  obtain ⟨bound, upper⟩ := (finite.image a).bddAbove
  obtain ⟨index, above, pal⟩ := partners bound
  have smallest : a (index + 1) ≤ target := (rules.2 index).2 ⟨ht, fun i _ => missing i, pal⟩
  exact (not_lt_of_ge (upper ⟨index, smallest, rfl⟩)) above

lemma coverage_from_progression {a : ℕ → ℕ} (rules : IsA083125 a) {start stride target : ℕ}
    (ht : 0 < target) (hs : 0 < stride) (lastDigit : ¬ 10 ∣ target * start)
    (visits : ∀ j : ℕ, ∃ index : ℕ, a index = start + stride * j) :
    ∃ index : ℕ, a index = target := by
  apply reached_of_unbounded_partners rules ht
  intro bound
  obtain ⟨number, bigger, above, same, pal⟩ :=
    palindrome_in_progression (target * start) (target * stride) (target * bound) (Nat.mul_pos ht hs) lastDigit
  obtain ⟨position, step⟩ := (Nat.modEq_iff_dvd' above).mp same.symm
  obtain ⟨index, term⟩ := visits position
  have value : number = target * a index := by
    rw [term]
    calc
      number = target * start + (number - target * start) := by omega
      _ = target * (start + stride * position) := by rw [step]; ring
  rw [value] at bigger pal
  exact ⟨index, Nat.lt_of_mul_lt_mul_left bigger, by simpa only [mul_comm] using pal⟩

theorem main : H1 → H2 → OMA.R_oeis_a083125_R1.H2 := by
  intro twos fives a rules target positive eligible
  by_cases divides : 5 ∣ target
  · obtain ⟨start, stride, residue, growth, _, visits⟩ := fives a rules
    have targetOdd : Odd target := Nat.odd_iff.mpr (by omega)
    have startOdd : Odd start := Nat.odd_iff.mpr (by omega)
    apply coverage_from_progression rules positive growth _ visits
    intro wrong
    have bad := (by decide : 2 ∣ 10).trans wrong
    have good := Nat.odd_iff.mp (targetOdd.mul startOdd)
    omega
  · obtain ⟨start, stride, residue, growth, _, visits⟩ := twos a rules
    apply coverage_from_progression rules positive growth _ visits
    intro wrong
    have bad := (by decide : 5 ∣ 10).trans wrong
    have prime : Nat.Prime 5 := by decide
    rcases prime.dvd_mul.mp bad with first | second
    · exact divides first
    · omega

end OMA.R_oeis_a083125_R1_H2_R1
