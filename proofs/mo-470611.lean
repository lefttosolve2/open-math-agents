import OMAStatements.S_mo_470611

/-!
Existence proof for mo-470611.

Witness: m = 89 ^ 33.  Write integers in base 89 with digits 0..44, give the digit d the cost
`dcost d` (the word length of d in Z/44 with respect to the generators 1 and 34; digit 44 is free),
and let A be the set of 33-digit numbers of total cost at most 98.  Then V = A and
U = A + (m + 1) / 2 satisfy U - V = {1, ..., m}, while U + U + V + V misses the residue of
the number all of whose digits are 12, plus one.

* Every four digits that produce the digit 12 (with carries) cost at least 12 in total, up to a
  carry correction, so four elements of A summing to that residue would cost at least 12 * 33 = 396,
  more than 4 * 98.
* Every difference is obtained digit by digit; the two costs are kept balanced by a greedy choice
  whose invariant region is stored in the table `Ftab` (checked by computation).
-/

namespace OMA.Mo470611Proof

def dcost (d : ℕ) : ℕ := d - 11 * ((d - 4) / 10)

def tcost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => dcost (a % 89) + tcost k (a / 89)

def validD : ℕ → ℕ → Prop
  | 0, a => a = 0
  | k + 1, a => a % 89 ≤ 44 ∧ validD k (a / 89)

def Rrep : ℕ → ℕ
  | 0 => 0
  | k + 1 => 12 + 89 * Rrep k

def Ftab : List ℕ :=
    [(143, 1096), (8, 1093), (8, 1090), (8, 1087), (8, 1084), (8, 1081), (8, 1078), (8, 1075), (8,
    1072), (8, 1069), (8, 1066), (6, 1062), (8, 1058), (8, 1055), (7, 1052), (6, 1047), (6, 1042),
    (6, 1037), (6, 1032), (6, 1027), (6, 1022), (6, 1017), (6, 1012), (6, 1007), (6, 1002), (5,
    996), (5, 990), (5, 984), (5, 978), (5, 972), (5, 966), (5, 960), (5, 954), (5, 948), (5, 942),
    (3, 935), (3, 927), (4, 919), (4, 913), (3, 905), (3, 897), (3, 889), (3, 881), (3, 873), (3,
    865), (3, 857), (3, 849), (3, 841), (3, 833), (143, 0)].flatMap fun p => List.replicate p.1 p.2

def optsOf (j : ℕ) : List (ℕ × ℕ) :=
  (([0, 14, 24, 34, 44].map fun a => (a, a + 44 - j)) ++
    ([0, 14, 24, 34, 44].map fun b => (b + j - 44, b))).filter
      fun p => decide (p.1 ≤ 44 ∧ p.2 ≤ 44 ∧ p.1 + 44 = p.2 + j)

/-! ### The digit lemma for sums of four -/

theorem digit_lemma (d1 d2 d3 d4 c c2 : ℕ) (h1 : d1 ≤ 44) (h2 : d2 ≤ 44) (h3 : d3 ≤ 44)
    (h4 : d4 ≤ 44) (hc : c ≤ 1) (h : d1 + d2 + d3 + d4 + c = 12 + 89 * c2) :
    12 + c2 ≤ dcost d1 + dcost d2 + dcost d3 + dcost d4 + c := by
  have e1 : dcost d1 + 11 * ((d1 - 4) / 10) = d1 := by unfold dcost; omega
  have e2 : dcost d2 + 11 * ((d2 - 4) / 10) = d2 := by unfold dcost; omega
  have e3 : dcost d3 + 11 * ((d3 - 4) / 10) = d3 := by unfold dcost; omega
  have e4 : dcost d4 + 11 * ((d4 - 4) / 10) = d4 := by unfold dcost; omega
  omega

/-! ### Sums of four elements -/

theorem validD_bound : ∀ k a : ℕ, validD k a → 2 * a + 1 ≤ 89 ^ k := by
  intro k
  induction k with
  | zero =>
    intro a h
    have h' : a = 0 := h
    subst h'
    show 2 * 0 + 1 ≤ 89 ^ 0
    decide
  | succ k ih =>
    intro a h
    have h' : a % 89 ≤ 44 ∧ validD k (a / 89) := h
    have hb := ih _ h'.2
    rw [pow_succ]
    omega

theorem Rrep_eq : ∀ k : ℕ, 88 * Rrep k + 12 = 12 * 89 ^ k := by
  intro k
  induction k with
  | zero =>
    show 88 * 0 + 12 = 12 * 89 ^ 0
    decide
  | succ k ih =>
    have e : Rrep (k + 1) = 12 + 89 * Rrep k := rfl
    rw [e, pow_succ]
    omega

theorem norep89 : ∀ k a1 a2 a3 a4 c c2 : ℕ, validD k a1 → validD k a2 → validD k a3 → validD k a4 →
    c ≤ 1 → c2 ≤ 1 → a1 + a2 + a3 + a4 + c = Rrep k + 89 ^ k * c2 →
    12 * k + c2 ≤ tcost k a1 + tcost k a2 + tcost k a3 + tcost k a4 + c := by
  intro k
  induction k with
  | zero =>
    intro a1 a2 a3 a4 c c2 h1 h2 h3 h4 hc hc2 h
    have e1 : a1 = 0 := h1
    have e2 : a2 = 0 := h2
    have e3 : a3 = 0 := h3
    have e4 : a4 = 0 := h4
    subst e1 e2 e3 e4
    have eR : Rrep 0 = 0 := rfl
    have e89 : 89 ^ 0 = 1 := rfl
    have ec : tcost 0 0 = 0 := rfl
    rw [eR, e89] at h
    rw [ec]
    omega
  | succ k ih =>
    intro a1 a2 a3 a4 c c2 h1 h2 h3 h4 hc hc2 h
    have g1 : a1 % 89 ≤ 44 ∧ validD k (a1 / 89) := h1
    have g2 : a2 % 89 ≤ 44 ∧ validD k (a2 / 89) := h2
    have g3 : a3 % 89 ≤ 44 ∧ validD k (a3 / 89) := h3
    have g4 : a4 % 89 ≤ 44 ∧ validD k (a4 / 89) := h4
    have eR : Rrep (k + 1) = 12 + 89 * Rrep k := rfl
    rw [eR, pow_succ] at h
    generalize hM : 89 ^ k = M at h ih
    have hc1 : (a1 % 89 + a2 % 89 + a3 % 89 + a4 % 89 + c) / 89 ≤ 1 := by omega
    have hd : a1 % 89 + a2 % 89 + a3 % 89 + a4 % 89 + c
        = 12 + 89 * ((a1 % 89 + a2 % 89 + a3 % 89 + a4 % 89 + c) / 89) := by
      interval_cases c2 <;> omega
    have hb : a1 / 89 + a2 / 89 + a3 / 89 + a4 / 89 + (a1 % 89 + a2 % 89 + a3 % 89 + a4 % 89 + c) / 89
        = Rrep k + M * c2 := by
      interval_cases c2 <;> omega
    have I := ih (a1 / 89) (a2 / 89) (a3 / 89) (a4 / 89) _ c2 g1.2 g2.2 g3.2 g4.2 hc1 hc2 hb
    have D := digit_lemma _ _ _ _ c _ g1.1 g2.1 g3.1 g4.1 hc hd
    have c1 : tcost (k + 1) a1 = dcost (a1 % 89) + tcost k (a1 / 89) := rfl
    have c2' : tcost (k + 1) a2 = dcost (a2 % 89) + tcost k (a2 / 89) := rfl
    have c3 : tcost (k + 1) a3 = dcost (a3 % 89) + tcost k (a3 / 89) := rfl
    have c4 : tcost (k + 1) a4 = dcost (a4 % 89) + tcost k (a4 / 89) := rfl
    omega

/-! ### Differences -/

theorem dcost_le (d : ℕ) (h : d ≤ 44) : dcost d ≤ 13 := by unfold dcost; omega

def zmaxS (xs : ℕ) : ℕ := if xs < 681 then 1096 else Ftab.getD (xs - 681) 0

def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allB n p

theorem allB_spec : ∀ (n : ℕ) (p : ℕ → Bool), allB n p = true → ∀ i, i < n → p i = true := by
  intro n p
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    have h' : (p n && allB n p) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h'.2 i h1
    · rw [h1]; exact h'.1

theorem getD_drop' : ∀ (s : ℕ) (l : List ℕ) (i : ℕ), (l.drop s).getD i 0 = l.getD (i + s) 0 := by
  intro s
  induction s with
  | zero => intro l i; rfl
  | succ s ih =>
    intro l i
    cases l with
    | nil => rfl
    | cons a l => exact ih l i

theorem getD_take' : ∀ (n : ℕ) (l : List ℕ) (i : ℕ), i < n → (l.take n).getD i 0 = l.getD i 0 := by
  intro n
  induction n with
  | zero => intro l i hi; omega
  | succ n ih =>
    intro l i hi
    cases l with
    | nil => rfl
    | cons a l =>
      cases i with
      | zero => rfl
      | succ i => exact ih l i (by omega)

theorem getD_default : ∀ (l : List ℕ) (i : ℕ), l.length ≤ i → l.getD i 0 = 0 := by
  intro l
  induction l with
  | nil => intro i _; rfl
  | cons a l ih =>
    intro i h
    cases i with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

theorem zip_ble : ∀ (L M : List ℕ) (c i : ℕ),
    (List.zipWith (fun z w => Nat.ble (z + c) (w + 30)) L M).getD i false = true →
    L.getD i 0 + c ≤ M.getD i 0 + 30 := by
  intro L
  induction L with
  | nil => intro M c i h; exact absurd h Bool.false_ne_true
  | cons a L ih =>
    intro M c i h
    cases M with
    | nil => exact absurd h Bool.false_ne_true
    | cons b M =>
      cases i with
      | zero => exact Nat.le_of_ble_eq_true h
      | succ i => exact ih M c i h

theorem zip_or : ∀ (L M : List Bool) (i : ℕ),
    (List.zipWith (fun u v => u || v) L M).getD i false = true →
    L.getD i false = true ∨ M.getD i false = true := by
  intro L
  induction L with
  | nil => intro M i h; exact absurd h Bool.false_ne_true
  | cons a L ih =>
    intro M i h
    cases M with
    | nil => exact absurd h Bool.false_ne_true
    | cons b M =>
      cases i with
      | zero => exact (Bool.or_eq_true a b).mp h
      | succ i => exact ih M i h

theorem replicate_false : ∀ (n i : ℕ), (List.replicate n false).getD i false = false := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => exact ih i

def orLists : List (List Bool) → List Bool
  | [] => List.replicate 376 false
  | l :: ls => List.zipWith (fun u v => u || v) l (orLists ls)

theorem orLists_spec : ∀ (ls : List (List Bool)) (i : ℕ), (orLists ls).getD i false = true →
    ∃ l, l ∈ ls ∧ l.getD i false = true := by
  intro ls
  induction ls with
  | nil =>
    intro i h
    have h' : (List.replicate 376 false).getD i false = true := h
    rw [replicate_false] at h'
    exact absurd h' (by decide)
  | cons l ls ih =>
    intro i h
    rcases zip_or l (orLists ls) i h with h1 | h1
    · exact ⟨l, List.mem_cons_self, h1⟩
    · obtain ⟨l', hl', h2⟩ := ih i h1
      exact ⟨l', List.mem_cons_of_mem _ hl', h2⟩

theorem all_getD : ∀ (l : List Bool) (i : ℕ), l.all id = true → i < l.length →
    l.getD i false = true := by
  intro l
  induction l with
  | nil => intro i _ hi; exact absurd hi (Nat.not_lt_zero _)
  | cons a l ih =>
    intro i h hi
    have h' : (a && l.all id) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact h'.1
    | succ i => exact ih i h'.2 (Nat.lt_of_succ_lt_succ hi)

theorem all_le_getD : ∀ (l : List ℕ) (i : ℕ), l.all (fun v => Nat.ble v 1096) = true →
    l.getD i 0 ≤ 1096 := by
  intro l
  induction l with
  | nil => intro i _; exact Nat.zero_le _
  | cons a l ih =>
    intro i h
    have h' : (Nat.ble a 1096 && l.all (fun v => Nat.ble v 1096)) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact Nat.le_of_ble_eq_true h'.1
    | succ i => exact ih i h'.2

def optList (p : ℕ × ℕ) : List Bool :=
  List.zipWith (fun z w => Nat.ble (z + 11 * dcost p.2) (w + 30)) ((Ftab.drop 30).take 376) (Ftab.drop (11 * dcost p.1))

def chk (j : ℕ) : Bool :=
  (orLists ((optsOf j).map optList)).length == 376 && (orLists ((optsOf j).map optList)).all id

def optCheck : Bool := allB 89 fun j => (optsOf j).any (fun p => dcost p.2 == 0)

def leftCheck : Bool := allB 143 fun i => Ftab.getD i 0 == 1096

def rightCheck : Bool := allB 143 fun i => Ftab.getD (406 + i) 0 == 0

theorem mc0 : allB 5 (fun i => chk (i + 0)) = true := by decide +kernel
theorem mc1 : allB 5 (fun i => chk (i + 5)) = true := by decide +kernel
theorem mc2 : allB 5 (fun i => chk (i + 10)) = true := by decide +kernel
theorem mc3 : allB 5 (fun i => chk (i + 15)) = true := by decide +kernel
theorem mc4 : allB 5 (fun i => chk (i + 20)) = true := by decide +kernel
theorem mc5 : allB 5 (fun i => chk (i + 25)) = true := by decide +kernel
theorem mc6 : allB 5 (fun i => chk (i + 30)) = true := by decide +kernel
theorem mc7 : allB 5 (fun i => chk (i + 35)) = true := by decide +kernel
theorem mc8 : allB 5 (fun i => chk (i + 40)) = true := by decide +kernel
theorem mc9 : allB 5 (fun i => chk (i + 45)) = true := by decide +kernel
theorem mc10 : allB 5 (fun i => chk (i + 50)) = true := by decide +kernel
theorem mc11 : allB 5 (fun i => chk (i + 55)) = true := by decide +kernel
theorem mc12 : allB 5 (fun i => chk (i + 60)) = true := by decide +kernel
theorem mc13 : allB 5 (fun i => chk (i + 65)) = true := by decide +kernel
theorem mc14 : allB 5 (fun i => chk (i + 70)) = true := by decide +kernel
theorem mc15 : allB 5 (fun i => chk (i + 75)) = true := by decide +kernel
theorem mc16 : allB 5 (fun i => chk (i + 80)) = true := by decide +kernel
theorem mc17 : allB 4 (fun i => chk (i + 85)) = true := by decide +kernel

theorem chk_all (j : ℕ) (hj : j < 89) : chk j = true := by
  have hq : j / 5 ≤ 17 := by omega
  interval_cases hq' : j / 5
  · have H := allB_spec _ _ mc0 (j - 0) (by omega)
    have e : j - 0 + 0 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc1 (j - 5) (by omega)
    have e : j - 5 + 5 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc2 (j - 10) (by omega)
    have e : j - 10 + 10 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc3 (j - 15) (by omega)
    have e : j - 15 + 15 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc4 (j - 20) (by omega)
    have e : j - 20 + 20 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc5 (j - 25) (by omega)
    have e : j - 25 + 25 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc6 (j - 30) (by omega)
    have e : j - 30 + 30 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc7 (j - 35) (by omega)
    have e : j - 35 + 35 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc8 (j - 40) (by omega)
    have e : j - 40 + 40 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc9 (j - 45) (by omega)
    have e : j - 45 + 45 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc10 (j - 50) (by omega)
    have e : j - 50 + 50 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc11 (j - 55) (by omega)
    have e : j - 55 + 55 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc12 (j - 60) (by omega)
    have e : j - 60 + 60 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc13 (j - 65) (by omega)
    have e : j - 65 + 65 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc14 (j - 70) (by omega)
    have e : j - 70 + 70 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc15 (j - 75) (by omega)
    have e : j - 75 + 75 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc16 (j - 80) (by omega)
    have e : j - 80 + 80 = j := by omega
    rw [e] at H
    exact H
  · have H := allB_spec _ _ mc17 (j - 85) (by omega)
    have e : j - 85 + 85 = j := by omega
    rw [e] at H
    exact H
theorem optCheck_eq : optCheck = true := by decide +kernel
theorem leftCheck_eq : leftCheck = true := by decide +kernel
theorem rightCheck_eq : rightCheck = true := by decide +kernel
theorem Ftab_length : Ftab.length = 549 := by decide +kernel
theorem Ftab_all : Ftab.all (fun v => Nat.ble v 1096) = true := by decide +kernel
theorem zmax_start : 1000 ≤ zmaxS 990 := by decide +kernel

theorem zmaxS_le (xs : ℕ) : zmaxS xs ≤ 1096 := by
  unfold zmaxS
  split
  · exact le_refl _
  · exact all_le_getD Ftab _ Ftab_all

theorem zmaxS_left (xs : ℕ) (h : xs ≤ 823) : zmaxS xs = 1096 := by
  unfold zmaxS
  split
  · rfl
  · have H := allB_spec _ _ leftCheck_eq (xs - 681) (by omega)
    exact beq_iff_eq.mp H

theorem zmaxS_right (xs : ℕ) (h : 1086 < xs) : zmaxS xs = 0 := by
  unfold zmaxS
  rw [if_neg (by omega)]
  by_cases h2 : xs < 1230
  · have H := allB_spec _ _ rightCheck_eq (xs - 1087) (by omega)
    have e : 406 + (xs - 1087) = xs - 681 := by omega
    rw [e] at H
    exact beq_iff_eq.mp H
  · apply getD_default
    rw [Ftab_length]; omega

theorem opts_valid (j : ℕ) (p : ℕ × ℕ) (hp : p ∈ optsOf j) :
    p.1 ≤ 44 ∧ p.2 ≤ 44 ∧ p.1 + 44 = p.2 + j :=
  of_decide_eq_true (List.mem_filter.mp hp).2

theorem step_lemma (xs zs j : ℕ) (h30 : 30 ≤ xs) (hz : zs ≤ zmaxS xs) (hz0 : 1 ≤ zs)
    (hj : j < 89) : ∃ a b : ℕ, a ≤ 44 ∧ b ≤ 44 ∧ a + 44 = b + j ∧
      zs + 11 * dcost b ≤ zmaxS (xs + 11 * dcost a - 30) + 30 := by
  by_cases hbig : 1086 < xs
  · rw [zmaxS_right xs hbig] at hz; omega
  by_cases hsmall : xs ≤ 710
  · obtain ⟨p, hp, hp0⟩ := List.any_eq_true.mp (allB_spec _ _ optCheck_eq j hj)
    obtain ⟨h1, h2, h3⟩ := opts_valid j p hp
    have hf := dcost_le p.1 h1
    have e0 : dcost p.2 = 0 := beq_iff_eq.mp hp0
    have hl := zmaxS_left (xs + 11 * dcost p.1 - 30) (by omega)
    have hle := zmaxS_le xs
    exact ⟨p.1, p.2, h1, h2, h3, by omega⟩
  · have H := chk_all j hj
    unfold chk at H
    rw [Bool.and_eq_true] at H
    have hlen : (orLists ((optsOf j).map optList)).length = 376 := beq_iff_eq.mp H.1
    have hi : xs - 711 < (orLists ((optsOf j).map optList)).length := by omega
    obtain ⟨l, hl, hl1⟩ := orLists_spec _ _ (all_getD _ _ H.2 hi)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    obtain ⟨h1, h2, h3⟩ := opts_valid j p hp
    have hf := dcost_le p.1 h1
    have Z := zip_ble _ _ _ _ hl1
    rw [getD_take' 376 _ _ (by omega), getD_drop', getD_drop'] at Z
    have ez1 : zmaxS xs = Ftab.getD (xs - 711 + 30) 0 := by
      have e : xs - 681 = xs - 711 + 30 := by omega
      unfold zmaxS
      rw [if_neg (by omega), e]
    have ez2 : zmaxS (xs + 11 * dcost p.1 - 30) = Ftab.getD (xs - 711 + 11 * dcost p.1) 0 := by
      have e : xs + 11 * dcost p.1 - 30 - 681 = xs - 711 + 11 * dcost p.1 := by omega
      unfold zmaxS
      rw [if_neg (by omega), e]
    exact ⟨p.1, p.2, h1, h2, h3, by omega⟩

theorem pow89_odd : ∀ k : ℕ, 89 ^ k % 2 = 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem cover89 : ∀ k : ℕ, k ≤ 33 → ∀ y : ℤ, -((89 ^ k : ℕ) : ℤ) < 2 * y → 2 * y < ((89 ^ k : ℕ) : ℤ) →
    ∃ a b : ℕ, validD k a ∧ validD k b ∧ (a : ℤ) - b = y ∧
      11 * tcost k b + 1000 - 30 * k ≤ zmaxS (11 * tcost k a + 990 - 30 * k) := by
  intro k
  induction k with
  | zero =>
    intro _ y h1 h2
    have e89 : 89 ^ 0 = 1 := rfl
    rw [e89] at h1 h2
    refine ⟨0, 0, rfl, rfl, by omega, ?_⟩
    show 11 * 0 + 1000 - 30 * 0 ≤ zmaxS (11 * 0 + 990 - 30 * 0)
    exact zmax_start
  | succ k ih =>
    intro hk y h1 h2
    have hodd := pow89_odd k
    rw [pow_succ] at h1 h2
    generalize hM : 89 ^ k = M at h1 h2 ih hodd
    obtain ⟨a, b, ha, hb, hab, hinv⟩ := ih (by omega) ((y + 44) / 89) (by omega) (by omega)
    obtain ⟨a0, b0, ha0, hb0, hj, hstep⟩ :=
      step_lemma _ _ ((y + 44) % 89).toNat (by omega) hinv (by omega) (by omega)
    have ea1 : (a0 + 89 * a) % 89 = a0 := by omega
    have ea2 : (a0 + 89 * a) / 89 = a := by omega
    have eb1 : (b0 + 89 * b) % 89 = b0 := by omega
    have eb2 : (b0 + 89 * b) / 89 = b := by omega
    have ca : tcost (k + 1) (a0 + 89 * a) = dcost a0 + tcost k a := by
      show dcost ((a0 + 89 * a) % 89) + tcost k ((a0 + 89 * a) / 89) = _
      rw [ea1, ea2]
    have cb : tcost (k + 1) (b0 + 89 * b) = dcost b0 + tcost k b := by
      show dcost ((b0 + 89 * b) % 89) + tcost k ((b0 + 89 * b) / 89) = _
      rw [eb1, eb2]
    refine ⟨a0 + 89 * a, b0 + 89 * b, ?_, ?_, ?_, ?_⟩
    · show (a0 + 89 * a) % 89 ≤ 44 ∧ validD k ((a0 + 89 * a) / 89)
      rw [ea1, ea2]; exact ⟨ha0, ha⟩
    · show (b0 + 89 * b) % 89 ≤ 44 ∧ validD k ((b0 + 89 * b) / 89)
      rw [eb1, eb2]; exact ⟨hb0, hb⟩
    · omega
    · rw [ca, cb]
      have ex : 11 * (dcost a0 + tcost k a) + 990 - 30 * (k + 1)
          = 11 * tcost k a + 990 - 30 * k + 11 * dcost a0 - 30 := by omega
      rw [ex]
      omega

end OMA.Mo470611Proof

open OMA.Mo470611Proof in
theorem OMA.solution : type_of% @OMA.S_mo_470611.main := by
  classical
  have hodd := pow89_odd 33
  have hR := Rrep_eq 33
  refine ⟨89 ^ 33,
    ((Finset.range (89 ^ 33)).filter (fun a => validD 33 a ∧ tcost 33 a ≤ 98)).image
      (fun a : ℕ => (a : ℤ) + (((89 ^ 33 - 1) / 2 + 1 : ℕ) : ℤ)),
    ((Finset.range (89 ^ 33)).filter (fun a => validD 33 a ∧ tcost 33 a ≤ 98)).image
      (fun a : ℕ => (a : ℤ)), Nat.one_le_pow _ _ (by omega), ?_, ?_⟩
  · intro d
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have ha' := validD_bound 33 a (Finset.mem_filter.mp ha).2.1
      have hb' := validD_bound 33 b (Finset.mem_filter.mp hb).2.1
      generalize 89 ^ 33 = M at *
      omega
    · rintro ⟨h1, h2⟩
      obtain ⟨a, b, ha, hb, hab, hinv⟩ :=
        cover89 33 (le_refl _) (d - (((89 ^ 33 - 1) / 2 + 1 : ℕ) : ℤ))
          (by generalize 89 ^ 33 = M at *; omega) (by generalize 89 ^ 33 = M at *; omega)
      have hzle := zmaxS_le (11 * tcost 33 a + 990 - 30 * 33)
      have hxle : 11 * tcost 33 a + 990 - 30 * 33 ≤ 1086 := by
        by_contra hcon
        have hg := zmaxS_right _ (not_le.mp hcon)
        rw [hg] at hinv
        omega
      have ha' := validD_bound 33 a ha
      have hb' := validD_bound 33 b hb
      refine ⟨(a : ℤ) + (((89 ^ 33 - 1) / 2 + 1 : ℕ) : ℤ), Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ha, by omega⟩, rfl⟩, (b : ℤ), Finset.mem_image.mpr ⟨b,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb, by omega⟩, rfl⟩, by omega⟩
  · refine ⟨(Rrep 33 : ℤ) + 1, ?_⟩
    intro u1 hu1 u2 hu2 v1 hv1 v2 hv2 h
    obtain ⟨a1, ha1, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨a2, ha2, rfl⟩ := Finset.mem_image.mp hu2
    obtain ⟨a3, ha3, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨a4, ha4, rfl⟩ := Finset.mem_image.mp hv2
    obtain ⟨-, v1', k1⟩ := Finset.mem_filter.mp ha1
    obtain ⟨-, v2', k2⟩ := Finset.mem_filter.mp ha2
    obtain ⟨-, v3', k3⟩ := Finset.mem_filter.mp ha3
    obtain ⟨-, v4', k4⟩ := Finset.mem_filter.mp ha4
    have b1 := validD_bound 33 a1 v1'
    have b2 := validD_bound 33 a2 v2'
    have b3 := validD_bound 33 a3 v3'
    have b4 := validD_bound 33 a4 v4'
    have key : a1 + a2 + a3 + a4 + 0 = Rrep 33 + 89 ^ 33 * 0 ∨
        a1 + a2 + a3 + a4 + 0 = Rrep 33 + 89 ^ 33 * 1 := by
      omega
    rcases key with key | key
    · have := norep89 33 a1 a2 a3 a4 0 0 v1' v2' v3' v4' (by omega) (by omega) key
      omega
    · have := norep89 33 a1 a2 a3 a4 0 1 v1' v2' v3' v4' (by omega) (by omega) key
      omega
