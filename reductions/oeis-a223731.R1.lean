import OMAStatements.S_oeis_a223731

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a223731

private def isExc (m : ℕ) : Bool :=
  m == 0 || m == 1 || m == 2 || m == 5 || m == 10 || m == 13 ||
    m == 25 || m == 37 || m == 58 || m == 85 || m == 130

private def isGoodNat (m : ℕ) : Bool :=
  m % 8 != 0 && m % 8 != 4 && m % 8 != 7 && !isExc m

private lemma mod8_obstruction :
    ∀ x y z : Fin 8,
      ¬(x.1 % 2 = 0 ∧ y.1 % 2 = 0 ∧ z.1 % 2 = 0) →
      let r := (x.1 ^ 2 + y.1 ^ 2 + z.1 ^ 2) % 8
      r ≠ 0 ∧ r ≠ 4 ∧ r ≠ 7 := by
  decide

private lemma not_primSum3_mod8 (m : ℕ) (hm : m % 8 = 0 ∨ m % 8 = 4 ∨ m % 8 = 7) :
    ¬IsPrimSum3 m := by
  rintro ⟨x, y, z, _, _, _, hsum, hgcd⟩
  by_cases hev : x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0
  · obtain ⟨hx, hy, hz⟩ := hev
    have h2 : 2 ∣ Nat.gcd (Nat.gcd x y) z :=
      Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy))
        (Nat.dvd_of_mod_eq_zero hz)
    rw [hgcd] at h2
    omega
  · have hmod := mod8_obstruction ⟨x % 8, Nat.mod_lt _ (by decide)⟩
      ⟨y % 8, Nat.mod_lt _ (by decide)⟩ ⟨z % 8, Nat.mod_lt _ (by decide)⟩ (by
        intro h
        dsimp only at h
        exact hev ⟨by omega, by omega, by omega⟩)
    have hr : ((x % 8) ^ 2 + (y % 8) ^ 2 + (z % 8) ^ 2) % 8 = m % 8 := by
      rw [← hsum]
      simp [Nat.add_mod, Nat.pow_mod]
    dsimp only at hmod
    rw [hr] at hmod
    rcases hm with h | h | h <;> omega

private def hasBoundedRep (m : ℕ) : Bool :=
  (List.range 12).any fun x =>
    0 < x &&
    (List.range 12).any fun y =>
      0 < y &&
      (List.range 12).any fun z =>
        0 < z && (x * x + y * y + z * z == m) && (Nat.gcd (Nat.gcd x y) z == 1)

private lemma no_bounded_rep_list :
    ([0, 1, 2, 5, 10, 13, 25, 37, 58, 85, 130] : List ℕ).all (fun m => !hasBoundedRep m) = true := by
  decide

private lemma not_primSum3_of_isExc (m : ℕ) (hexc : isExc m = true) :
    ¬IsPrimSum3 m := by
  have hmem : m ∈ ([0, 1, 2, 5, 10, 13, 25, 37, 58, 85, 130] : List ℕ) := by
    unfold isExc at hexc
    simp only [Bool.or_eq_true, beq_iff_eq] at hexc
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hexc with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> omega
  have hm130 : m ≤ 130 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> omega
  rintro ⟨x, y, z, hx0, hy0, hz0, hsum, hgcd⟩
  have hx12 : x < 12 := by nlinarith
  have hy12 : y < 12 := by nlinarith
  have hz12 : z < 12 := by nlinarith
  have htrue : hasBoundedRep m = true := by
    unfold hasBoundedRep
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨x, hx12, hx0, y, hy12, hy0, z, hz12, ⟨⟨hz0, by nlinarith⟩, hgcd⟩⟩
  have hall := List.all_eq_true.mp no_bounded_rep_list m hmem
  rw [htrue] at hall
  contradiction

private def smallWit (k : ℕ) : ℕ × ℕ × ℕ :=
  if k < 74 then
    if k < 45 then
      if k < 29 then
        if k < 18 then
          if k < 17 then
            if k = 9 then (1, 2, 2) else (0, 0, 0)
          else
            if k = 17 then (2, 2, 3) else (0, 0, 0)
        else
          if k < 21 then
            if k = 18 then (1, 1, 4) else (0, 0, 0)
          else
            if k < 26 then
              if k = 21 then (1, 2, 4) else (0, 0, 0)
            else
              if k = 26 then (1, 3, 4) else (0, 0, 0)
      else
        if k < 34 then
          if k < 33 then
            if k = 29 then (2, 3, 4) else (0, 0, 0)
          else
            if k = 33 then (1, 4, 4) else (0, 0, 0)
        else
          if k < 41 then
            if k = 34 then (3, 3, 4) else (0, 0, 0)
          else
            if k < 42 then
              if k = 41 then (1, 2, 6) else (0, 0, 0)
            else
              if k = 42 then (1, 4, 5) else (0, 0, 0)
    else
      if k < 61 then
        if k < 50 then
          if k < 49 then
            if k = 45 then (2, 4, 5) else (0, 0, 0)
          else
            if k = 49 then (2, 3, 6) else (0, 0, 0)
        else
          if k < 53 then
            if k = 50 then (3, 4, 5) else (0, 0, 0)
          else
            if k < 57 then
              if k = 53 then (1, 4, 6) else (0, 0, 0)
            else
              if k = 57 then (2, 2, 7) else (0, 0, 0)
      else
        if k < 66 then
          if k < 65 then
            if k = 61 then (3, 4, 6) else (0, 0, 0)
          else
            if k = 65 then (2, 5, 6) else (0, 0, 0)
        else
          if k < 69 then
            if k = 66 then (1, 1, 8) else (0, 0, 0)
          else
            if k < 73 then
              if k = 69 then (1, 2, 8) else (0, 0, 0)
            else
              if k = 73 then (1, 6, 6) else (0, 0, 0)
  else
    if k < 105 then
      if k < 90 then
        if k < 81 then
          if k < 77 then
            if k = 74 then (1, 3, 8) else (0, 0, 0)
          else
            if k = 77 then (2, 3, 8) else (0, 0, 0)
        else
          if k < 82 then
            if k = 81 then (1, 4, 8) else (0, 0, 0)
          else
            if k < 89 then
              if k = 82 then (3, 3, 8) else (0, 0, 0)
            else
              if k = 89 then (2, 2, 9) else (0, 0, 0)
      else
        if k < 97 then
          if k < 93 then
            if k = 90 then (1, 5, 8) else (0, 0, 0)
          else
            if k = 93 then (2, 5, 8) else (0, 0, 0)
        else
          if k < 98 then
            if k = 97 then (5, 6, 6) else (0, 0, 0)
          else
            if k < 101 then
              if k = 98 then (1, 4, 9) else (0, 0, 0)
            else
              if k = 101 then (1, 6, 8) else (0, 0, 0)
    else
      if k < 117 then
        if k < 109 then
          if k < 106 then
            if k = 105 then (1, 2, 10) else (0, 0, 0)
          else
            if k = 106 then (3, 4, 9) else (0, 0, 0)
        else
          if k < 113 then
            if k = 109 then (3, 6, 8) else (0, 0, 0)
          else
            if k < 114 then
              if k = 113 then (2, 3, 10) else (0, 0, 0)
            else
              if k = 114 then (1, 7, 8) else (0, 0, 0)
      else
        if k < 122 then
          if k < 121 then
            if k = 117 then (1, 4, 10) else (0, 0, 0)
          else
            if k = 121 then (2, 6, 9) else (0, 0, 0)
        else
          if k < 125 then
            if k = 122 then (3, 7, 8) else (0, 0, 0)
          else
            if k < 129 then
              if k = 125 then (3, 4, 10) else (0, 0, 0)
            else
              if k = 129 then (1, 8, 8) else (0, 0, 0)

private def validSmallWit (m : ℕ) : Bool :=
  let (x, y, z) := smallWit m
  0 < x && 0 < y && 0 < z && (x ^ 2 + y ^ 2 + z ^ 2 == m) && (Nat.gcd (Nat.gcd x y) z == 1)

private lemma validSmallWit_ok :
    ∀ m : Fin 131,
      (m.1 % 8 == 1 || m.1 % 8 == 2 || m.1 % 8 == 5) = true →
      isExc m.1 = false →
      validSmallWit m.1 = true := by
  decide

private lemma primSum3_small_125 (m : ℕ) (hm : m ≤ 130)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) (hexc : isExc m = false) :
    IsPrimSum3 m := by
  have hmod' : (m % 8 == 1 || m % 8 == 2 || m % 8 == 5) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hmod with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hv := validSmallWit_ok ⟨m, by omega⟩ hmod' hexc
  unfold validSmallWit at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨(smallWit m).1, (smallWit m).2.1, (smallWit m).2.2,
    hv.1.1.1.1, hv.1.1.1.2, hv.1.1.2, hv.1.2, hv.2⟩

private lemma isPrimSum3_iff_isGood
    (h₁ : ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → IsPrimSum3 m)
    (h₂ : ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → IsPrimSum3 m)
    (m : ℕ) :
    IsPrimSum3 m ↔ isGoodNat m = true := by
  constructor
  · intro hp
    unfold isGoodNat
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro h0; exact not_primSum3_mod8 m (Or.inl h0) hp
    · intro h4; exact not_primSum3_mod8 m (Or.inr (Or.inl h4)) hp
    · intro h7; exact not_primSum3_mod8 m (Or.inr (Or.inr h7)) hp
    · cases he : isExc m
      · rfl
      · exact False.elim (not_primSum3_of_isExc m he hp)
  · intro hg
    unfold isGoodNat at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨h0, h4⟩, h7⟩, hexc⟩ := hg
    have hrem : (m % 8 = 3 ∨ m % 8 = 6) ∨ (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) := by omega
    rcases hrem with h36 | h125
    · exact h₁ m h36
    · by_cases hm130 : m ≤ 130
      · exact primSum3_small_125 m hm130 h125 hexc
      · exact h₂ m (by omega) h125

private def initSeq (k : ℕ) : ℕ :=
  if k < 37 then
    if k < 18 then
      if k < 9 then
        if k < 4 then
          if k < 2 then
            if k < 1 then
              if k = 0 then 3 else 0
            else
              if k = 1 then 6 else 0
          else
            if k < 3 then
              if k = 2 then 9 else 0
            else
              if k = 3 then 11 else 0
        else
          if k < 6 then
            if k < 5 then
              if k = 4 then 14 else 0
            else
              if k = 5 then 17 else 0
          else
            if k < 7 then
              if k = 6 then 18 else 0
            else
              if k < 8 then
                if k = 7 then 19 else 0
              else
                if k = 8 then 21 else 0
      else
        if k < 13 then
          if k < 11 then
            if k < 10 then
              if k = 9 then 22 else 0
            else
              if k = 10 then 26 else 0
          else
            if k < 12 then
              if k = 11 then 27 else 0
            else
              if k = 12 then 29 else 0
        else
          if k < 15 then
            if k < 14 then
              if k = 13 then 30 else 0
            else
              if k = 14 then 33 else 0
          else
            if k < 16 then
              if k = 15 then 34 else 0
            else
              if k < 17 then
                if k = 16 then 35 else 0
              else
                if k = 17 then 38 else 0
    else
      if k < 27 then
        if k < 22 then
          if k < 20 then
            if k < 19 then
              if k = 18 then 41 else 0
            else
              if k = 19 then 42 else 0
          else
            if k < 21 then
              if k = 20 then 43 else 0
            else
              if k = 21 then 45 else 0
        else
          if k < 24 then
            if k < 23 then
              if k = 22 then 46 else 0
            else
              if k = 23 then 49 else 0
          else
            if k < 25 then
              if k = 24 then 50 else 0
            else
              if k < 26 then
                if k = 25 then 51 else 0
              else
                if k = 26 then 53 else 0
      else
        if k < 32 then
          if k < 29 then
            if k < 28 then
              if k = 27 then 54 else 0
            else
              if k = 28 then 57 else 0
          else
            if k < 30 then
              if k = 29 then 59 else 0
            else
              if k < 31 then
                if k = 30 then 61 else 0
              else
                if k = 31 then 62 else 0
        else
          if k < 34 then
            if k < 33 then
              if k = 32 then 65 else 0
            else
              if k = 33 then 66 else 0
          else
            if k < 35 then
              if k = 34 then 67 else 0
            else
              if k < 36 then
                if k = 35 then 69 else 0
              else
                if k = 36 then 70 else 0
  else
    if k < 56 then
      if k < 46 then
        if k < 41 then
          if k < 39 then
            if k < 38 then
              if k = 37 then 73 else 0
            else
              if k = 38 then 74 else 0
          else
            if k < 40 then
              if k = 39 then 75 else 0
            else
              if k = 40 then 77 else 0
        else
          if k < 43 then
            if k < 42 then
              if k = 41 then 78 else 0
            else
              if k = 42 then 81 else 0
          else
            if k < 44 then
              if k = 43 then 82 else 0
            else
              if k < 45 then
                if k = 44 then 83 else 0
              else
                if k = 45 then 86 else 0
      else
        if k < 51 then
          if k < 48 then
            if k < 47 then
              if k = 46 then 89 else 0
            else
              if k = 47 then 90 else 0
          else
            if k < 49 then
              if k = 48 then 91 else 0
            else
              if k < 50 then
                if k = 49 then 93 else 0
              else
                if k = 50 then 94 else 0
        else
          if k < 53 then
            if k < 52 then
              if k = 51 then 97 else 0
            else
              if k = 52 then 98 else 0
          else
            if k < 54 then
              if k = 53 then 99 else 0
            else
              if k < 55 then
                if k = 54 then 101 else 0
              else
                if k = 55 then 102 else 0
    else
      if k < 65 then
        if k < 60 then
          if k < 58 then
            if k < 57 then
              if k = 56 then 105 else 0
            else
              if k = 57 then 106 else 0
          else
            if k < 59 then
              if k = 58 then 107 else 0
            else
              if k = 59 then 109 else 0
        else
          if k < 62 then
            if k < 61 then
              if k = 60 then 110 else 0
            else
              if k = 61 then 113 else 0
          else
            if k < 63 then
              if k = 62 then 114 else 0
            else
              if k < 64 then
                if k = 63 then 115 else 0
              else
                if k = 64 then 117 else 0
      else
        if k < 70 then
          if k < 67 then
            if k < 66 then
              if k = 65 then 118 else 0
            else
              if k = 66 then 121 else 0
          else
            if k < 68 then
              if k = 67 then 122 else 0
            else
              if k < 69 then
                if k = 68 then 123 else 0
              else
                if k = 69 then 125 else 0
        else
          if k < 72 then
            if k < 71 then
              if k = 70 then 126 else 0
            else
              if k = 71 then 129 else 0
          else
            if k < 73 then
              if k = 72 then 131 else 0
            else
              if k < 74 then
                if k = 73 then 133 else 0
              else
                if k = 74 then 134 else 0

private def initInv (k : ℕ) : ℕ :=
  if k < 73 then
    if k < 41 then
      if k < 22 then
        if k < 14 then
          if k < 9 then
            if k < 6 then
              if k = 3 then 0 else 0
            else
              if k = 6 then 1 else 0
          else
            if k < 11 then
              if k = 9 then 2 else 0
            else
              if k = 11 then 3 else 0
        else
          if k < 18 then
            if k < 17 then
              if k = 14 then 4 else 0
            else
              if k = 17 then 5 else 0
          else
            if k < 19 then
              if k = 18 then 6 else 0
            else
              if k < 21 then
                if k = 19 then 7 else 0
              else
                if k = 21 then 8 else 0
      else
        if k < 30 then
          if k < 27 then
            if k < 26 then
              if k = 22 then 9 else 0
            else
              if k = 26 then 10 else 0
          else
            if k < 29 then
              if k = 27 then 11 else 0
            else
              if k = 29 then 12 else 0
        else
          if k < 34 then
            if k < 33 then
              if k = 30 then 13 else 0
            else
              if k = 33 then 14 else 0
          else
            if k < 35 then
              if k = 34 then 15 else 0
            else
              if k < 38 then
                if k = 35 then 16 else 0
              else
                if k = 38 then 17 else 0
    else
      if k < 54 then
        if k < 46 then
          if k < 43 then
            if k < 42 then
              if k = 41 then 18 else 0
            else
              if k = 42 then 19 else 0
          else
            if k < 45 then
              if k = 43 then 20 else 0
            else
              if k = 45 then 21 else 0
        else
          if k < 50 then
            if k < 49 then
              if k = 46 then 22 else 0
            else
              if k = 49 then 23 else 0
          else
            if k < 51 then
              if k = 50 then 24 else 0
            else
              if k < 53 then
                if k = 51 then 25 else 0
              else
                if k = 53 then 26 else 0
      else
        if k < 65 then
          if k < 59 then
            if k < 57 then
              if k = 54 then 27 else 0
            else
              if k = 57 then 28 else 0
          else
            if k < 61 then
              if k = 59 then 29 else 0
            else
              if k < 62 then
                if k = 61 then 30 else 0
              else
                if k = 62 then 31 else 0
        else
          if k < 67 then
            if k < 66 then
              if k = 65 then 32 else 0
            else
              if k = 66 then 33 else 0
          else
            if k < 69 then
              if k = 67 then 34 else 0
            else
              if k < 70 then
                if k = 69 then 35 else 0
              else
                if k = 70 then 36 else 0
  else
    if k < 105 then
      if k < 89 then
        if k < 78 then
          if k < 75 then
            if k < 74 then
              if k = 73 then 37 else 0
            else
              if k = 74 then 38 else 0
          else
            if k < 77 then
              if k = 75 then 39 else 0
            else
              if k = 77 then 40 else 0
        else
          if k < 82 then
            if k < 81 then
              if k = 78 then 41 else 0
            else
              if k = 81 then 42 else 0
          else
            if k < 83 then
              if k = 82 then 43 else 0
            else
              if k < 86 then
                if k = 83 then 44 else 0
              else
                if k = 86 then 45 else 0
      else
        if k < 97 then
          if k < 91 then
            if k < 90 then
              if k = 89 then 46 else 0
            else
              if k = 90 then 47 else 0
          else
            if k < 93 then
              if k = 91 then 48 else 0
            else
              if k < 94 then
                if k = 93 then 49 else 0
              else
                if k = 94 then 50 else 0
        else
          if k < 99 then
            if k < 98 then
              if k = 97 then 51 else 0
            else
              if k = 98 then 52 else 0
          else
            if k < 101 then
              if k = 99 then 53 else 0
            else
              if k < 102 then
                if k = 101 then 54 else 0
              else
                if k = 102 then 55 else 0
    else
      if k < 118 then
        if k < 110 then
          if k < 107 then
            if k < 106 then
              if k = 105 then 56 else 0
            else
              if k = 106 then 57 else 0
          else
            if k < 109 then
              if k = 107 then 58 else 0
            else
              if k = 109 then 59 else 0
        else
          if k < 114 then
            if k < 113 then
              if k = 110 then 60 else 0
            else
              if k = 113 then 61 else 0
          else
            if k < 115 then
              if k = 114 then 62 else 0
            else
              if k < 117 then
                if k = 115 then 63 else 0
              else
                if k = 117 then 64 else 0
      else
        if k < 126 then
          if k < 122 then
            if k < 121 then
              if k = 118 then 65 else 0
            else
              if k = 121 then 66 else 0
          else
            if k < 123 then
              if k = 122 then 67 else 0
            else
              if k < 125 then
                if k = 123 then 68 else 0
              else
                if k = 125 then 69 else 0
        else
          if k < 131 then
            if k < 129 then
              if k = 126 then 70 else 0
            else
              if k = 129 then 71 else 0
          else
            if k < 133 then
              if k = 131 then 72 else 0
            else
              if k < 134 then
                if k = 133 then 73 else 0
              else
                if k = 134 then 74 else 0

private def mod5Off : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | _ => 6

private def enumSeq (k : ℕ) : ℕ :=
  if k < 75 then initSeq k
  else 136 + 8 * ((k - 75) / 5) + mod5Off ((k - 75) % 5)

private lemma initSeq_strict_step :
    ∀ k : Fin 74, initSeq k.1 < initSeq (k.1 + 1) := by
  decide

private lemma mod5Off_lt_succ (r : ℕ) (hr : r < 4) : mod5Off r < mod5Off (r + 1) := by
  interval_cases r <;> decide

private lemma mod5Off_bounds (r : ℕ) (hr : r < 5) : 1 ≤ mod5Off r ∧ mod5Off r ≤ 6 := by
  interval_cases r <;> decide

private lemma enumSeq_step_lt (k : ℕ) : enumSeq k < enumSeq (k + 1) := by
  by_cases hk : k < 74
  · unfold enumSeq
    rw [if_pos (by omega), if_pos (by omega)]
    exact initSeq_strict_step ⟨k, hk⟩
  · by_cases hk74 : k = 74
    · subst hk74
      decide
    · unfold enumSeq
      rw [if_neg (by omega), if_neg (by omega)]
      set u := k - 75
      have hu1 : k + 1 - 75 = u + 1 := by omega
      rw [hu1]
      have hur : u % 5 < 5 := Nat.mod_lt _ (by decide)
      by_cases hr4 : u % 5 < 4
      · rw [show (u + 1) / 5 = u / 5 by omega, show (u + 1) % 5 = u % 5 + 1 by omega]
        have := mod5Off_lt_succ (u % 5) hr4
        omega
      · rw [show (u + 1) / 5 = u / 5 + 1 by omega, show (u + 1) % 5 = 0 by omega,
            show u % 5 = 4 by omega]
        change 136 + 8 * (u / 5) + 6 < 136 + 8 * (u / 5 + 1) + 1
        omega

private lemma enumSeq_strictMono : StrictMono enumSeq :=
  strictMono_nat_of_lt_succ enumSeq_step_lt

private lemma initSeq_isGood : ∀ k : Fin 75, isGoodNat (initSeq k.1) = true := by
  decide

private lemma enumSeq_isGood (k : ℕ) : isGoodNat (enumSeq k) = true := by
  by_cases hk : k < 75
  · unfold enumSeq
    rw [if_pos hk]
    exact initSeq_isGood ⟨k, hk⟩
  · unfold enumSeq
    rw [if_neg hk]
    set u := k - 75
    set v := 136 + 8 * (u / 5) + mod5Off (u % 5)
    have hr : u % 5 < 5 := Nat.mod_lt _ (by decide)
    have hb := mod5Off_bounds (u % 5) hr
    have hv137 : 137 ≤ v := by omega
    have hexc : isExc v = false := by
      unfold isExc
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩,
        by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
    have hmod : v % 8 ≠ 0 ∧ v % 8 ≠ 4 ∧ v % 8 ≠ 7 := by
      have hvm : v % 8 = mod5Off (u % 5) % 8 := by omega
      rw [hvm]
      interval_cases (u % 5) <;> decide
    unfold isGoodNat
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
    exact ⟨⟨⟨hmod.1, hmod.2.1⟩, hmod.2.2⟩, hexc⟩

private lemma initInv_spec :
    ∀ m : Fin 136, isGoodNat m.1 = true → initInv m.1 < 75 ∧ initSeq (initInv m.1) = m.1 := by
  decide

private def mod8Idx (r : ℕ) : ℕ :=
  if r = 1 then 0 else if r = 2 then 1 else if r = 3 then 2 else if r = 5 then 3 else 4

private lemma isGood_in_range (m : ℕ) (hg : isGoodNat m = true) :
    ∃ k : ℕ, enumSeq k = m := by
  by_cases hm : m < 136
  · obtain ⟨hk_lt, hk_eq⟩ := initInv_spec ⟨m, hm⟩ hg
    refine ⟨initInv m, ?_⟩
    unfold enumSeq
    rw [if_pos hk_lt]
    exact hk_eq
  · unfold isGoodNat at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨h0, h4⟩, h7⟩, _⟩ := hg
    set q := (m - 136) / 8
    set r := (m - 136) % 8
    have hr_lt : r < 8 := Nat.mod_lt _ (by decide)
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 6 := by omega
    refine ⟨75 + 5 * q + mod8Idx r, ?_⟩
    have hidx_lt : mod8Idx r < 5 := by
      rcases hr_cases with h | h | h | h | h <;> rw [h] <;> decide
    have hoff : mod5Off (mod8Idx r) = r := by
      rcases hr_cases with h | h | h | h | h <;> rw [h] <;> decide
    unfold enumSeq
    rw [if_neg (by omega)]
    rw [show 75 + 5 * q + mod8Idx r - 75 = 5 * q + mod8Idx r by omega,
        show (5 * q + mod8Idx r) / 5 = q by omega,
        show (5 * q + mod8Idx r) % 5 = mod8Idx r by omega, hoff]
    omega

private lemma strictMono_eq_of_same_pred {p : ℕ → Prop} {f : ℕ → ℕ}
    (hf : StrictMono f) (hp : ∀ m, p m ↔ ∃ k, f k = m) :
    ∀ k, Nat.nth p k = f k := by
  have hinf : (Set.ofPred p).Infinite := by
    refine Set.infinite_of_injective_forall_mem hf.injective ?_
    intro k
    exact (hp (f k)).mpr ⟨k, rfl⟩
  have hg_mono : StrictMono (Nat.nth p) := Nat.nth_strictMono hinf
  have hg_mem : ∀ k, p (Nat.nth p k) := Nat.nth_mem_of_infinite hinf
  have hg_surj : ∀ m, p m → ∃ j, Nat.nth p j = m := by
    let _ : DecidablePred p := Classical.decPred p
    intro m hm
    exact ⟨Nat.count p m, Nat.nth_count hm⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨j₁, hj₁⟩ := (hp (Nat.nth p k)).mp (hg_mem k)
    have hkj₁ : k ≤ j₁ := by
      by_contra hlt
      have hlt' : j₁ < k := by omega
      have heq := ih j₁ hlt'
      rw [hj₁] at heq
      exact absurd (hg_mono.injective heq) (by omega)
    have hle₁ : f k ≤ Nat.nth p k := by
      rw [← hj₁]
      exact hf.monotone hkj₁
    obtain ⟨j₂, hj₂⟩ := hg_surj (f k) ((hp (f k)).mpr ⟨k, rfl⟩)
    have hkj₂ : k ≤ j₂ := by
      by_contra hlt
      have hlt' : j₂ < k := by omega
      have heq := ih j₂ hlt'
      rw [hj₂] at heq
      exact absurd (hf.injective heq) (by omega)
    have hle₂ : Nat.nth p k ≤ f k := by
      rw [← hj₂]
      exact hg_mono.monotone hkj₂
    omega

private def seq0 (n : ℕ) : ℤ :=
  if n = 0 then 0 else (enumSeq (n - 1) : ℤ)

private lemma a_eq_seq0
    (h₁ : ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → IsPrimSum3 m)
    (h₂ : ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → IsPrimSum3 m)
    (n : ℕ) :
    (if n = 0 then (0 : ℚ) else (a n : ℚ)) = (seq0 n : ℚ) := by
  have hp : ∀ m, IsPrimSum3 m ↔ ∃ k, enumSeq k = m := by
    intro m
    rw [isPrimSum3_iff_isGood h₁ h₂ m]
    exact ⟨isGood_in_range m, fun ⟨k, hk⟩ => hk ▸ enumSeq_isGood k⟩
  have hnth := strictMono_eq_of_same_pred enumSeq_strictMono hp
  unfold seq0 a
  split_ifs with hn
  · simp
  · push_cast
    exact_mod_cast hnth (n - 1)

private lemma enumSeq_add5 (k : ℕ) (hk : 75 ≤ k) :
    enumSeq (k + 5) = enumSeq k + 8 := by
  unfold enumSeq
  rw [if_neg (by omega), if_neg (by omega)]
  rw [show k + 5 - 75 = (k - 75) + 5 by omega,
      show ((k - 75) + 5) / 5 = (k - 75) / 5 + 1 by omega,
      show ((k - 75) + 5) % 5 = (k - 75) % 5 by omega]
  omega

private lemma seq0_rec_tail (n : ℕ) (hn : 82 ≤ n) :
    -seq0 (n - 6) + seq0 (n - 5) + seq0 (n - 1) - seq0 n = 0 := by
  unfold seq0
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have h1 := enumSeq_add5 (n - 7) (by omega)
  have h2 := enumSeq_add5 (n - 6) (by omega)
  rw [show n - 7 + 5 = n - 2 by omega, show n - 6 - 1 = n - 7 by omega,
      show n - 1 - 1 = n - 2 by omega] at *
  rw [show n - 6 + 5 = n - 1 by omega, show n - 5 - 1 = n - 6 by omega] at *
  omega

private def lhsCoeffInit (n : ℕ) : ℤ :=
  -(if 6 ≤ n then seq0 (n - 6) else 0) +
    (if 5 ≤ n then seq0 (n - 5) else 0) +
    (if 1 ≤ n then seq0 (n - 1) else 0) -
    seq0 n

private def rhsPolyShift (m : ℕ) : ℤ :=
  (((((((((((((((((((((((((((((((((((if m = 77 then (1 : ℤ) else 0) + (if m = 76 then (2 : ℤ) else 0)) - (if m = 75 then (2 : ℤ) else 0)) + (if m = 74 then (1 : ℤ) else 0)) - (if m = 73 then (1 : ℤ) else 0)) - (if m = 72 then (1 : ℤ) else 0)) + (if m = 50 then (2 : ℤ) else 0)) - (if m = 49 then (1 : ℤ) else 0)) + (if m = 47 then (2 : ℤ) else 0)) - (if m = 46 then (2 : ℤ) else 0)) - (if m = 45 then (1 : ℤ) else 0)) + (if m = 34 then (1 : ℤ) else 0)) + (if m = 33 then (2 : ℤ) else 0)) - (if m = 32 then (2 : ℤ) else 0)) + (if m = 31 then (1 : ℤ) else 0)) - (if m = 30 then (1 : ℤ) else 0)) - (if m = 29 then (1 : ℤ) else 0)) + (if m = 22 then (2 : ℤ) else 0)) - (if m = 21 then (1 : ℤ) else 0)) + (if m = 19 then (2 : ℤ) else 0)) - (if m = 18 then (2 : ℤ) else 0)) - (if m = 17 then (1 : ℤ) else 0)) + (if m = 15 then (3 : ℤ) else 0)) - (if m = 14 then (2 : ℤ) else 0)) + (if m = 13 then (1 : ℤ) else 0)) - (if m = 12 then (1 : ℤ) else 0)) - (if m = 10 then (1 : ℤ) else 0)) + (if m = 9 then (2 : ℤ) else 0)) + (if m = 7 then (2 : ℤ) else 0)) + (if m = 6 then (2 : ℤ) else 0)) - (if m = 4 then (3 : ℤ) else 0)) - (if m = 3 then (2 : ℤ) else 0)) - (if m = 2 then (3 : ℤ) else 0)) - (if m = 1 then (3 : ℤ) else 0)) - (if m = 0 then (3 : ℤ) else 0))

private def rhsCoeffInt (n : ℕ) : ℤ :=
  if 1 ≤ n then rhsPolyShift (n - 1) else 0

private lemma lhsCoeffInit_eq_rhs :
    ∀ n : Fin 82, lhsCoeffInit n.1 = rhsCoeffInt n.1 := by
  decide

private lemma rhsPolyShift_zero (m : ℕ) (hm : 78 ≤ m) : rhsPolyShift m = 0 := by
  unfold rhsPolyShift
  simp only [show m ≠ 77 by omega, show m ≠ 76 by omega, show m ≠ 75 by omega,
    show m ≠ 74 by omega, show m ≠ 73 by omega, show m ≠ 72 by omega,
    show m ≠ 50 by omega, show m ≠ 49 by omega, show m ≠ 47 by omega,
    show m ≠ 46 by omega, show m ≠ 45 by omega, show m ≠ 34 by omega,
    show m ≠ 33 by omega, show m ≠ 32 by omega, show m ≠ 31 by omega,
    show m ≠ 30 by omega, show m ≠ 29 by omega, show m ≠ 22 by omega,
    show m ≠ 21 by omega, show m ≠ 19 by omega, show m ≠ 18 by omega,
    show m ≠ 17 by omega, show m ≠ 15 by omega, show m ≠ 14 by omega,
    show m ≠ 13 by omega, show m ≠ 12 by omega, show m ≠ 10 by omega,
    show m ≠ 9 by omega, show m ≠ 7 by omega, show m ≠ 6 by omega,
    show m ≠ 4 by omega, show m ≠ 3 by omega, show m ≠ 2 by omega,
    show m ≠ 1 by omega, show m ≠ 0 by omega, ite_false]
  rfl

open PowerSeries in
private lemma coeff_two_X_pow (k m : ℕ) :
    coeff (R := ℚ) m (2 * X ^ k) = ((if m = k then (2 : ℤ) else 0 : ℤ) : ℚ) := by
  rw [← map_ofNat (C (R := ℚ)) 2, coeff_C_mul_X_pow]
  split_ifs <;> norm_num

open PowerSeries in
private lemma coeff_three_X_pow (k m : ℕ) :
    coeff (R := ℚ) m (3 * X ^ k) = ((if m = k then (3 : ℤ) else 0 : ℤ) : ℚ) := by
  rw [← map_ofNat (C (R := ℚ)) 3, coeff_C_mul_X_pow]
  split_ifs <;> norm_num

open PowerSeries in
private lemma coeff_three_X (m : ℕ) :
    coeff (R := ℚ) m (3 * X) = ((if m = 1 then (3 : ℤ) else 0 : ℤ) : ℚ) := by
  simpa using coeff_three_X_pow 1 m

open PowerSeries in
private lemma coeff_three_const (m : ℕ) :
    coeff (R := ℚ) m 3 = ((if m = 0 then (3 : ℤ) else 0 : ℤ) : ℚ) := by
  simpa using coeff_three_X_pow 0 m

open PowerSeries in
private lemma coeff_X_pow_int (k m : ℕ) :
    coeff (R := ℚ) m (X ^ k) = ((if m = k then (1 : ℤ) else 0 : ℤ) : ℚ) := by
  rw [coeff_X_pow]
  split_ifs <;> norm_num

open PowerSeries in
private lemma coeff_X_mul_right (p : PowerSeries ℚ) (n : ℕ) :
    coeff (R := ℚ) n (X * p) = if 1 ≤ n then coeff (R := ℚ) (n - 1) p else 0 := by
  rw [mul_comm, ← pow_one X, coeff_mul_X_pow']

open PowerSeries in
private lemma coeff_rhs_poly (m : ℕ) :
    coeff (R := ℚ) m
      (X ^ 77 + 2 * X ^ 76 - 2 * X ^ 75 + X ^ 74 - X ^ 73 - X ^ 72 + 2 * X ^ 50 - X ^ 49 +
        2 * X ^ 47 - 2 * X ^ 46 - X ^ 45 + X ^ 34 + 2 * X ^ 33 - 2 * X ^ 32 + X ^ 31 - X ^ 30 -
        X ^ 29 + 2 * X ^ 22 - X ^ 21 + 2 * X ^ 19 - 2 * X ^ 18 - X ^ 17 + 3 * X ^ 15 -
        2 * X ^ 14 + X ^ 13 - X ^ 12 - X ^ 10 + 2 * X ^ 9 + 2 * X ^ 7 + 2 * X ^ 6 - 3 * X ^ 4 -
        2 * X ^ 3 - 3 * X ^ 2 - 3 * X - 3) = (rhsPolyShift m : ℚ) := by
  unfold rhsPolyShift
  simp only [map_add, map_sub, coeff_two_X_pow, coeff_three_X_pow, coeff_three_X,
    coeff_three_const, coeff_X_pow_int]
  push_cast
  rfl

open PowerSeries in
private lemma gf_main
    (h₁ : ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → IsPrimSum3 m)
    (h₂ : ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → IsPrimSum3 m) :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (-X ^ 6 + X ^ 5 + X - 1) =
      X * (X ^ 77 + 2 * X ^ 76 - 2 * X ^ 75 + X ^ 74 - X ^ 73 - X ^ 72 + 2 * X ^ 50 - X ^ 49 +
        2 * X ^ 47 - 2 * X ^ 46 - X ^ 45 + X ^ 34 + 2 * X ^ 33 - 2 * X ^ 32 + X ^ 31 - X ^ 30 -
        X ^ 29 + 2 * X ^ 22 - X ^ 21 + 2 * X ^ 19 - 2 * X ^ 18 - X ^ 17 + 3 * X ^ 15 -
        2 * X ^ 14 + X ^ 13 - X ^ 12 - X ^ 10 + 2 * X ^ 9 + 2 * X ^ 7 + 2 * X ^ 6 - 3 * X ^ 4 -
        2 * X ^ 3 - 3 * X ^ 2 - 3 * X - 3) := by
  have hF_eq :
      (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.mk fun n => (seq0 n : ℚ) := by
    ext n
    simp [a_eq_seq0 h₁ h₂ n]
  rw [hF_eq]
  set F : PowerSeries ℚ := PowerSeries.mk fun n => (seq0 n : ℚ) with hF
  have hlhs :
      F * (-X ^ 6 + X ^ 5 + X - 1) = -(F * X ^ 6) + F * X ^ 5 + F * X ^ 1 - F := by
    ring
  rw [hlhs]
  ext n
  rw [coeff_X_mul_right, coeff_rhs_poly]
  simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', hF, coeff_mk]
  have hlhs_eq :
      -(if 6 ≤ n then (seq0 (n - 6) : ℚ) else 0) +
        (if 5 ≤ n then (seq0 (n - 5) : ℚ) else 0) +
        (if 1 ≤ n then (seq0 (n - 1) : ℚ) else 0) -
        (seq0 n : ℚ) = (lhsCoeffInit n : ℚ) := by
    unfold lhsCoeffInit
    push_cast
    split_ifs <;> ring
  have hrhs_eq :
      (if 1 ≤ n then (rhsPolyShift (n - 1) : ℚ) else 0) = (rhsCoeffInt n : ℚ) := by
    unfold rhsCoeffInt
    split_ifs <;> simp
  rw [hlhs_eq, hrhs_eq]
  by_cases hn : 82 ≤ n
  · have htail : lhsCoeffInit n = 0 := by
      unfold lhsCoeffInit
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      exact seq0_rec_tail n hn
    have hr0 : rhsCoeffInt n = 0 := by
      unfold rhsCoeffInt
      rw [if_pos (by omega)]
      exact rhsPolyShift_zero (n - 1) (by omega)
    rw [htail, hr0]
  · exact_mod_cast lhsCoeffInit_eq_rhs ⟨n, by omega⟩

namespace OMA.R_oeis_a223731_R1

/-- Every positive integer congruent to 3 or 6 modulo 8 is a primitive sum of three nonzero squares. -/
def H1 : Prop :=
  ∀ m : ℕ, (m % 8 = 3 ∨ m % 8 = 6) → OMA.S_oeis_a223731.IsPrimSum3 m

/-- Every integer above 130 congruent to 1, 2, or 5 modulo 8 is a primitive sum of three nonzero squares. -/
def H2 : Prop :=
  ∀ m : ℕ, 130 < m → (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 5) → OMA.S_oeis_a223731.IsPrimSum3 m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223731.main :=
  gf_main

end OMA.R_oeis_a223731_R1
