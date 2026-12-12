import OMAStatements.S_oeis_a185104

namespace OMA.A185104

open OMA.S_oeis_a185104

-- Repeated squaring and its congruence lemma are adapted from `pm` and `pm_spec` in oeis-a069837.R1.H1.
/-- Modular exponentiation by repeated squaring with a bound on the number of steps. -/
private def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    bif e == 0 then acc else pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc)

private lemma pm_spec (m : ℕ) : ∀ f b e acc, e < 2 ^ f → pm m f b e acc ≡ acc * b ^ e [MOD m] := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [pm, Nat.ModEq]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0
      simp [pm, Nat.ModEq]
    · have hlt : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at he
        exact he
      have hrec := ih (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) hlt
      have hstep : pm m (f + 1) b e acc
          = pm m f (b * b % m) (e / 2) (bif e % 2 == 1 then acc * b % m else acc) := by
        have hb : (e == 0) = false := by simpa using h0
        show (bif e == 0 then acc else _) = _
        rw [hb]; rfl
      rw [hstep]
      refine hrec.trans ?_
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one e with h | h
      · simp only [h, pow_zero, mul_one]
        have : ((0 : ℕ) == 1) = false := rfl
        simp only [this, cond_false]
        exact hsq.mul_left _
      · simp only [h, pow_one]
        have : ((1 : ℕ) == 1) = true := rfl
        simp only [this, cond_true]
        calc acc * b % m * (b * b % m) ^ (e / 2)
            ≡ acc * b * (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).mul hsq
          _ = acc * ((b * b) ^ (e / 2) * b) := by ring

private theorem prime_of_lucas (n a : ℕ) (factors : List ℕ)
    (hn : n - 1 < 2 ^ 80) (hf : factors.prod = n - 1)
    (hp : ∀ q ∈ factors, Nat.Prime q)
    (hmain : pm n 80 a (n - 1) 1 = 1)
    (hdiv : factors.all (fun q => pm n 80 a ((n - 1) / q) 1 % n != 1 % n) = true) :
    n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · have h := pm_spec n 80 a (n - 1) 1 hn
    rw [hmain, one_mul] at h
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 n).2 h.symm
  · intro q hq hqd h
    have hqd' : q ∣ factors.prod := hf ▸ hqd
    obtain ⟨d, hd, hqd⟩ := (Prime.dvd_prod_iff hq.prime).1 hqd'
    have hq' : q = d := by
      have hd' : d.Prime := hp d hd
      exact (Nat.prime_dvd_prime_iff_eq hq hd').1 hqd
    subst d
    have hmod := pm_spec n 80 a ((n - 1) / q) 1 ((Nat.div_le_self _ _).trans_lt hn)
    rw [one_mul] at hmod
    have hcast := (ZMod.natCast_eq_natCast_iff (a ^ ((n - 1) / q)) 1 n).1
      (by simpa only [Nat.cast_pow, Nat.cast_one] using h)
    have hne := (List.all_eq_true.mp hdiv) q hd
    exact (by simpa only [bne_iff_ne] using hne : pm n 80 a ((n - 1) / q) 1 % n ≠ 1 % n)
      (hmod.trans hcast)

private lemma prime_4093 : Nat.Prime 4093 := by
  refine prime_of_lucas _ 2 [2, 2, 3, 11, 31]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_8779 : Nat.Prime 8779 := by
  refine prime_of_lucas _ 11 [2, 3, 7, 11, 19]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_21649 : Nat.Prime 21649 := by
  refine prime_of_lucas _ 14 [2, 2, 2, 2, 3, 11, 41]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_52579 : Nat.Prime 52579 := by
  refine prime_of_lucas _ 2 [2, 3, 3, 23, 127]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_333667 : Nat.Prime 333667 := by
  refine prime_of_lucas _ 2 [2, 3, 3, 3, 37, 167]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_513239 : Nat.Prime 513239 := by
  refine prime_of_lucas _ 11 [2, 11, 41, 569]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num

private lemma prime_repunit19 : (repunit 19).Prime := by
  change Nat.Prime 1111111111111111111
  refine prime_of_lucas _ 3 [2, 3, 3, 5, 7, 11, 13, 19, 37, 52579, 333667]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_52579 | exact prime_333667 | norm_num

private lemma prime_repunit23 : (repunit 23).Prime := by
  change Nat.Prime 11111111111111111111111
  refine prime_of_lucas _ 11 [2, 5, 11, 11, 23, 4093, 8779, 21649, 513239]
    (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact prime_4093 | exact prime_8779 | exact prime_21649 | exact prime_513239 | norm_num

-- The digit expansions and the invariance under digit swaps are adapted from `digits_repunit` and
-- `isTerm_repunit` in oeis-a185104.R1.
private lemma digits_repunit (k : ℕ) : Nat.digits 10 (repunit k) = List.replicate k 1 := by
  have h : repunit k = Nat.ofDigits 10 (List.replicate k 1) := by
    induction k with
    | zero => simp [repunit]
    | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ← ih]
      unfold repunit
      have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have h9 : 9 ∣ 10 ^ k - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow 10 1 k
      obtain ⟨c, hc⟩ := h9
      have e1 : 10 ^ (k + 1) - 1 = 9 * (10 * c + 1) := by
        rw [pow_succ]; omega
      rw [hc, e1, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
      ring
  rw [h, Nat.digits_ofDigits _ (by norm_num)]
  · intro l hl
    rw [List.eq_of_mem_replicate hl]; norm_num
  · intro hne
    rw [List.getLast_replicate]; norm_num

private lemma isTerm_repunit {k : ℕ} (hk : 2 ≤ k) (hp : (repunit k).Prime) : IsTerm (repunit k) := by
  refine ⟨hp, by rw [digits_repunit]; simpa using hk, ?_⟩
  intro i j
  have : swapDigits (repunit k) i j = repunit k := by
    unfold swapDigits
    conv_rhs => rw [← Nat.ofDigits_digits 10 (repunit k)]
    congr 1
    apply List.ext_get
    · simp
    · intro m h1 h2
      have hmem : ∀ x ∈ Nat.digits 10 (repunit k), x = 1 := by
        rw [digits_repunit]; intro x hx; exact List.eq_of_mem_replicate hx
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _)]
  rw [this]; exact hp

private def decimal : List ℕ := [1, 3, 7, 9]

private def swList (l : List ℕ) (i j : Fin l.length) : List ℕ :=
  List.ofFn fun k => l.get (Equiv.swap i j k)

private lemma swList_length (l : List ℕ) (i j : Fin l.length) :
    (swList l i j).length = l.length :=
  List.length_ofFn

private lemma swList_get (l : List ℕ) (i j k : Fin l.length) :
    (swList l i j)[k.val]'(by rw [swList_length]; exact k.isLt) =
      l.get (Equiv.swap i j k) := by
  simp [swList]

private lemma length_ge_four {n : ℕ} (hn : 3911 < n) :
    4 ≤ (Nat.digits 10 n).length := by
  by_contra! h
  have := (Nat.digits_length_le_iff (b := 10) (k := 3) (by decide) n).mp (by omega)
  omega

private lemma ofDigits_ge_thousand (l : List ℕ) (hlen : 4 ≤ l.length) (hne : l ≠ [])
    (hlast : l.getLast hne ≠ 0) : 1000 ≤ Nat.ofDigits 10 l := by
  have h := Nat.pow_length_le_mul_ofDigits (b := 8) hne hlast
  have hh := Nat.pow_le_pow_right (n := 10) (by decide) hlen
  change 10 ^ l.length ≤ 10 * Nat.ofDigits 10 l at h
  norm_num at hh
  omega

private lemma prime_mod_ne_zero {n p : ℕ} (hn : n.Prime) (hp : 1 < p) (hlt : p < n) :
    n % p ≠ 0 := by
  intro h
  rcases hn.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

-- Swapping a digit into the units place forces it to be coprime to ten.
private lemma admissible_digits {n : ℕ} (hlo : 3911 < n) (hn : IsTerm n) :
    ∀ d ∈ Nat.digits 10 n, d ∈ decimal := by
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
  let l := Nat.digits 10 n
  have hlen : 4 ≤ l.length := length_ge_four hlo
  let z : Fin l.length := ⟨0, by omega⟩
  let k : Fin l.length := ⟨l.length - 1, by omega⟩
  have hz : l.get z ≠ 0 := by
    have h := Nat.getD_digits n z.val (b := 10) (by decide)
    rw [List.getD_eq_getElem _ _ z.isLt, ← List.get_eq_getElem] at h
    change l.get z = n / 10 ^ z.val % 10 at h
    simp only [z, pow_zero, Nat.div_one] at h
    exact h ▸ prime_mod_ne_zero hn.1 (by decide) (by omega)
  have hk : l.get k ≠ 0 := by
    have h := Nat.getLast_digit_ne_zero 10 (m := n) (by omega)
    rw [List.getLast_eq_getElem] at h
    simpa only [List.get_eq_getElem, k, l] using h
  have hkz : k ≠ z := by
    intro h
    have hh := congrArg Fin.val h
    change l.length - 1 = 0 at hh
    omega
  have hswapLast : l.get (Equiv.swap i z k) ≠ 0 := by
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left]
      exact hz
    · rwa [Equiv.swap_apply_of_ne_of_ne hki hkz]
  let s := swList l i z
  have hslen : s.length = l.length := swList_length _ _ _
  have hsne : s ≠ [] := by intro h; simp [h] at hslen; omega
  have hlarge : 1000 ≤ swapDigits n i z := by
    change 1000 ≤ Nat.ofDigits 10 s
    apply ofDigits_ge_thousand s (by omega) hsne
    rw [List.getLast_eq_getElem]
    exact (show s[s.length - 1] = l.get (Equiv.swap i z k) by
      simpa only [s, swList_length, k] using swList_get l i z k) ▸ hswapLast
  have hmod : swapDigits n i z % 10 = l.get i := by
    change Nat.ofDigits 10 s % 10 = l.get i
    rw [Nat.ofDigits_mod_eq_head!, List.head!_eq_getElem!, getElem!_pos s 0 (by omega)]
    have h := swList_get l i z z
    rw [Equiv.swap_apply_right] at h
    change s[0]'(by omega) = l.get i at h
    rw [h]
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide) (l.get_mem i))
  have h2 := prime_mod_ne_zero (hn.2.2 i z) (p := 2) (by decide) (by omega)
  have h5 := prime_mod_ne_zero (hn.2.2 i z) (p := 5) (by decide) (by omega)
  have hd10 := Nat.digits_lt_base (b := 10) (by decide) (l.get_mem i)
  change l.get i ∈ decimal
  simp only [decimal, List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma swaps_ge_thousand {n : ℕ} (hlo : 3911 < n)
    (hadm : ∀ d ∈ Nat.digits 10 n, d ∈ decimal)
    (i j : Fin (Nat.digits 10 n).length) : 1000 ≤ swapDigits n i j := by
  let l := Nat.digits 10 n
  let s := swList l i j
  have hl : 4 ≤ l.length := length_ge_four hlo
  have hslen : s.length = l.length := swList_length _ _ _
  have hsne : s ≠ [] := by intro h; simp [h] at hslen; omega
  change 1000 ≤ Nat.ofDigits 10 s
  apply ofDigits_ge_thousand s (by omega) hsne
  have hs : s.getLast hsne ∈ s := List.getLast_mem _
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hs
  have hd := hadm _ (l.get_mem (Equiv.swap i j k))
  rw [hk] at hd
  simp only [decimal, List.mem_cons, List.not_mem_nil, or_false] at hd
  omega

private lemma ofDigits_set_add (l : List ℕ) (i : ℕ) (hi : i < l.length) (a : ℕ) :
    Nat.ofDigits 10 (l.set i a) + 10 ^ i * l[i] =
      Nat.ofDigits 10 l + 10 ^ i * a := by
  induction l generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [List.set, Nat.ofDigits_cons, add_comm, add_left_comm]
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.set_cons_succ, List.getElem_cons_succ, Nat.ofDigits_cons, pow_succ]
      have h := congrArg (fun x : ℕ => d + 10 * x) (ih i hi)
      linear_combination h

private lemma swList_eq_set (l : List ℕ) (i j : Fin l.length) :
    swList l i j = (l.set i (l.get j)).set j (l.get i) := by
  apply List.ext_getElem (by simp [swList])
  intro k hk₁ hk₂
  have hk : k < l.length := by simpa [swList] using hk₁
  rw [swList_get l i j ⟨k, hk⟩]
  by_cases hki : k = i.val
  · subst k
    rw [Equiv.swap_apply_left]
    by_cases h : i.val = j.val
    · have hh : i = j := Fin.ext h
      subst j
      simp
    · simp [Ne.symm h]
  · by_cases hkj : k = j.val
    · subst k
      rw [Equiv.swap_apply_right]
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne
        (fun h => hki (congrArg Fin.val h)) (fun h => hkj (congrArg Fin.val h))]
      simp [Ne.symm hki, Ne.symm hkj]

private lemma swap_balance (n : ℕ) (i j : Fin (Nat.digits 10 n).length) :
    swapDigits n i j + 10 ^ i.val * (Nat.digits 10 n).get i
      + 10 ^ j.val * (Nat.digits 10 n).get j =
    n + 10 ^ i.val * (Nat.digits 10 n).get j + 10 ^ j.val * (Nat.digits 10 n).get i := by
  let l := Nat.digits 10 n
  change Nat.ofDigits 10 (swList l i j) + 10 ^ i.val * l.get i + 10 ^ j.val * l.get j =
    n + 10 ^ i.val * l.get j + 10 ^ j.val * l.get i
  rw [swList_eq_set]
  have hdigits : Nat.ofDigits 10 l = n := Nat.ofDigits_digits _ _
  by_cases h : i = j
  · subst j
    simp [List.get_eq_getElem, List.set_getElem_self, hdigits]
  · have h' : i.val ≠ j.val := fun he => h (Fin.ext he)
    have ha := ofDigits_set_add l i i.isLt (l.get j)
    have hb := ofDigits_set_add (l.set i (l.get j)) j (by rw [List.length_set]; exact j.isLt) (l.get i)
    simp only [List.getElem_set_ne h', ← List.get_eq_getElem] at ha hb
    omega

private def places (w : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | d :: ds => (w, d) :: places (w * 10) ds

private lemma places_index (l : List ℕ) (w : ℕ) (t : ℕ × ℕ) (ht : t ∈ places w l) :
    ∃ i : Fin l.length, t = (w * 10 ^ i.val, l.get i) := by
  induction l generalizing w with
  | nil => simp [places] at ht
  | cons d ds ih =>
    simp only [places, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨⟨0, by simp⟩, by simp⟩
    · obtain ⟨i, hi⟩ := ih (w * 10) ht
      refine ⟨i.succ, ?_⟩
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hi

private def badResidue (p w v d a : ℕ) : ℕ :=
  ((d % p + p - a % p) * (w % p + p - v % p)) % p

private lemma cast_mod_sub (p a b : ℕ) (hp : 0 < p) :
    ((a % p + p - b % p : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hsub := (Nat.mod_lt b hp).le.trans (Nat.le_add_left p (a % p))
  rw [Nat.cast_sub hsub, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod, ZMod.natCast_mod]

private lemma badResidue_cast (p w v d a : ℕ) (hp : 0 < p) :
    ((badResidue p w v d a : ℕ) : ZMod p) =
      ((d : ZMod p) - a) * ((w : ZMod p) - v) := by
  rw [badResidue, ZMod.natCast_mod, Nat.cast_mul, cast_mod_sub _ _ _ hp, cast_mod_sub _ _ _ hp]

private lemma avoid_residue {n p : ℕ} (hlo : 3911 < n) (hn : IsTerm n)
    (hadm : ∀ d ∈ Nat.digits 10 n, d ∈ decimal) (hp : 1 < p) (hsmall : p < 1000)
    {t u : ℕ × ℕ} (ht : t ∈ places 1 (Nat.digits 10 n))
    (hu : u ∈ places 1 (Nat.digits 10 n)) :
    n % p ≠ badResidue p t.1 u.1 t.2 u.2 := by
  intro he
  obtain ⟨i, rfl⟩ := places_index _ _ _ ht
  obtain ⟨j, rfl⟩ := places_index _ _ _ hu
  simp only [one_mul] at he
  have hncast := congrArg (fun q : ℕ => (q : ZMod p)) he
  rw [ZMod.natCast_mod, badResidue_cast _ _ _ _ _ (by omega)] at hncast
  have hbalance := congrArg (fun q : ℕ => (q : ZMod p)) (swap_balance n i j)
  simp only [Nat.cast_add, Nat.cast_mul] at hbalance
  have hz : ((swapDigits n i j : ℕ) : ZMod p) = 0 := by
    linear_combination hbalance + hncast
  have hdvd := (ZMod.natCast_eq_zero_iff _ p).mp hz
  have hs := swaps_ge_thousand hlo hadm i j
  exact prime_mod_ne_zero (hn.2.2 i j) hp (by omega) (Nat.mod_eq_zero_of_dvd hdvd)

-- For each modulus, the corresponding bits record residues ruled out by swaps.
private def slots : List (ℕ × ℕ) :=
  [(7, 0), (13, 7), (17, 20), (19, 37), (11, 56), (23, 67), (29, 90), (31, 119)]

private def fullSlot (s : ℕ × ℕ) : ℕ := ((1 <<< s.1) - 1) <<< s.2

private def fullSlots : List ℕ := slots.map fullSlot

private def exhausted (m : ℕ) : Bool := fullSlots.any fun f => m &&& f == f

private def initialMask : ℕ := slots.foldr (fun s m => (1 <<< s.2) ||| m) 0

private def swapMask (t u : ℕ × ℕ) : ℕ :=
  slots.foldr (fun (p,b) m => (1 <<< (b + badResidue p t.1 u.1 t.2 u.2)) ||| m) 0

private def addSwaps (t : ℕ × ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | u :: us, m => addSwaps t us (m ||| swapMask t u)

private structure Obstruction where
  value : ℕ
  first : ℕ
  second : ℕ
  divisor : ℕ

-- The remaining numbers are excluded by a proper divisor after the indicated swap.
private def obstructions : List Obstruction :=
  [⟨7333, 0, 3, 47⟩,
   ⟨11111, 0, 0, 41⟩,
   ⟨73313, 1, 4, 43⟩,
   ⟨79913, 0, 1, 67⟩,
   ⟨91717, 0, 0, 41⟩,
   ⟨97171, 0, 4, 41⟩,
   ⟨133333, 2, 5, 131⟩,
   ⟨313333, 2, 4, 131⟩,
   ⟨331333, 2, 3, 131⟩,
   ⟨333133, 0, 0, 131⟩,
   ⟨333313, 1, 2, 131⟩,
   ⟨333331, 0, 2, 131⟩,
   ⟨777779, 0, 5, 43⟩,
   ⟨777797, 1, 5, 43⟩,
   ⟨777977, 2, 5, 43⟩,
   ⟨779777, 3, 5, 43⟩,
   ⟨797777, 4, 5, 43⟩,
   ⟨977777, 0, 0, 43⟩,
   ⟨1111111, 0, 0, 239⟩,
   ⟨1117771, 0, 1, 53⟩,
   ⟨77133377, 2, 5, 61⟩,
   ⟨11111111111, 0, 0, 21649⟩,
   ⟨1111111111111, 0, 0, 53⟩,
   ⟨11111111111111111, 0, 0, 2071723⟩]

private def leafOK (n m : ℕ) : Bool :=
  decide (n ≤ 3911) || n == repunit 19 || n == repunit 23 || n % 3 == 0 ||
    (slots.any fun (p,b) => m.testBit (b + n % p)) ||
    (obstructions.any fun o => n == o.value)

private def search : ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, x, _, m => leafOK x m
  | fuel + 1, w, x, ts, m =>
    leafOK x m && decimal.all fun d =>
      let t := (w,d)
      let next := addSwaps t ts m
      exhausted next || search fuel (w * 10) (x + w * d) (t :: ts) next

private def searchAlong (fuel : ℕ) : List ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool
  | [], w, x, ts, m => search fuel w x ts m
  | d :: ds, w, x, ts, m =>
    let t := (w,d)
    let next := addSwaps t ts m
    leafOK x m && (exhausted next || searchAlong fuel ds (w * 10) (x + w * d) (t :: ts) next)

private lemma search_of_paths (fuel k w x : ℕ) (ts : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ ds : List ℕ, ds.length = k → (∀ d ∈ ds, d ∈ decimal) →
      searchAlong fuel ds w x ts m = true) :
    search (k + fuel) w x ts m = true := by
  induction k generalizing w x ts m with
  | zero => simpa [searchAlong] using h [] rfl (by simp)
  | succ k ih =>
    have hleaf := h (List.replicate (k + 1) 1) (by simp) (by
      intro d hd
      rw [List.eq_of_mem_replicate hd]
      simp [decimal])
    rw [List.replicate_succ, searchAlong] at hleaf
    rw [Bool.and_eq_true] at hleaf
    have hx := hleaf.1
    rw [show k + 1 + fuel = (k + fuel) + 1 by omega, search]
    rw [Bool.and_eq_true]
    refine ⟨hx, List.all_eq_true.mpr ?_⟩
    intro d hd
    dsimp only
    cases hc : exhausted (addSwaps (w,d) ts m)
    · rw [Bool.false_or]
      apply ih
      intro ds hlen hds
      have hh := h (d :: ds) (by simp [hlen]) (by simpa [hd] using hds)
      simpa only [searchAlong, hx, hc, Bool.true_and, Bool.false_or] using hh
    · rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem search_verified : search 23 1 0 [] initialMask = true := by
  apply search_of_paths 20 3
  intro ds hlen hall
  rcases ds with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> simp at hlen
  have ha := hall a (by simp)
  have hb := hall b (by simp)
  have hc := hall c (by simp)
  simp only [decimal, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;> decide +kernel

private lemma slot_bounds {s : ℕ × ℕ} (hs : s ∈ slots) : 1 < s.1 ∧ s.1 < 1000 := by
  have h : slots.all (fun t => decide (1 < t.1 ∧ t.1 < 1000)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

private lemma slot_bit_ne {s t : ℕ × ℕ} (hs : s ∈ slots) (ht : t ∈ slots) (hne : s ≠ t)
    {a b : ℕ} (ha : a < s.1) (hb : b < t.1) : s.2 + a ≠ t.2 + b := by
  have h : slots.all (fun s => slots.all (fun t =>
      decide (s = t ∨ s.2 + s.1 ≤ t.2 ∨ t.2 + t.1 ≤ s.2))) = true := by decide
  have hsep := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h s hs) t ht)
  rcases hsep with he | he | he
  · exact (hne he).elim
  · omega
  · omega

private lemma foldr_or_bit {α : Type} (xs : List α) (f : α → ℕ) (i : ℕ)
    (h : ∀ x ∈ xs, (f x).testBit i = false) :
    (xs.foldr (fun x m => f x ||| m) 0).testBit i = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons, Nat.testBit_or, h x (by simp), Bool.false_or]
    exact ih (fun y hy => h y (by simp [hy]))

private def MaskOK (n m : ℕ) : Prop :=
  ∀ s ∈ slots, m.testBit (s.2 + n % s.1) = false

private lemma initialMask_ok {n : ℕ} (hlo : 3911 < n) (hn : n.Prime) :
    MaskOK n initialMask := by
  intro s hs
  apply foldr_or_bit
  intro t ht
  rw [Nat.one_shiftLeft]
  apply Nat.testBit_two_pow_of_ne
  have hp := slot_bounds hs
  by_cases he : t = s
  · subst t
    have hne := prime_mod_ne_zero hn hp.1 (by omega)
    omega
  · have h := slot_bit_ne ht hs he (a := 0) (b := n % s.1)
      (by have := (slot_bounds ht).1; omega) (Nat.mod_lt _ (by omega))
    simpa only [Nat.add_zero] using h

private lemma swapMask_ok {n : ℕ} {t u : ℕ × ℕ}
    (h : ∀ s ∈ slots, n % s.1 ≠ badResidue s.1 t.1 u.1 t.2 u.2) :
    MaskOK n (swapMask t u) := by
  intro s hs
  unfold swapMask
  dsimp only
  apply foldr_or_bit slots (fun a : ℕ × ℕ =>
    1 <<< (a.2 + badResidue a.1 t.1 u.1 t.2 u.2))
  intro a ha
  rw [Nat.one_shiftLeft]
  apply Nat.testBit_two_pow_of_ne
  by_cases he : a = s
  · subst a
    exact fun e => h s hs ((Nat.add_left_cancel e).symm)
  · have hp := (slot_bounds ha).1
    have hs' := (slot_bounds hs).1
    exact slot_bit_ne ha hs he (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

private def PairsOK (n : ℕ) (places : List (ℕ × ℕ)) : Prop :=
  ∀ t ∈ places, ∀ u ∈ places, ∀ s ∈ slots,
    n % s.1 ≠ badResidue s.1 t.1 u.1 t.2 u.2

private lemma addSwaps_ok {n m : ℕ} {t : ℕ × ℕ} {ts full : List (ℕ × ℕ)}
    (hfull : PairsOK n full) (ht : t ∈ full) (hchosen : ∀ u ∈ ts, u ∈ full)
    (hm : MaskOK n m) : MaskOK n (addSwaps t ts m) := by
  induction ts generalizing m with
  | nil => exact hm
  | cons u us ih =>
    apply ih (fun v hv => hchosen v (by simp [hv]))
    have hedge := swapMask_ok (hfull t ht u (hchosen u (by simp)))
    intro s hs
    simp only [Nat.testBit_or, hm s hs, hedge s hs, Bool.false_or]

private lemma exhausted_false {n m : ℕ} (hm : MaskOK n m) :
    exhausted m = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨f, hf, he⟩ := List.any_eq_true.mp h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
  have hp := (slot_bounds hs).1
  have hb : (fullSlot s).testBit (s.2 + n % s.1) = true := by
    simp only [fullSlot, Nat.one_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp [Nat.mod_lt n (by omega : 0 < s.1)]
  have hm' := congrArg (fun v : ℕ => v.testBit (s.2 + n % s.1)) (beq_iff_eq.mp he)
  simp [Nat.testBit_and, hm s hs, hb] at hm'

-- Every initial segment of the digits of a term passes the sieve, independently of its suffix.
private lemma search_sound {n : ℕ} {full : List (ℕ × ℕ)} (hfull : PairsOK n full)
    (ds : List ℕ) (fuel w x : ℕ) (ts : List (ℕ × ℕ)) (m : ℕ)
    (hlen : ds.length ≤ fuel) (hd : ∀ d ∈ ds, d ∈ decimal)
    (hn : n = x + w * Nat.ofDigits 10 ds)
    (hplaces : ∀ t ∈ places w ds, t ∈ full) (hchosen : ∀ t ∈ ts, t ∈ full)
    (hm : MaskOK n m) (hsearch : search fuel w x ts m = true) :
    ∃ mask, MaskOK n mask ∧ leafOK n mask = true := by
  induction ds generalizing fuel w x ts m with
  | nil =>
    have he : n = x := by simpa using hn
    have hc : leafOK x m = true := by
      cases fuel with
      | zero => exact hsearch
      | succ k =>
        simp only [search, Bool.and_eq_true] at hsearch
        exact hsearch.1
    exact ⟨m, hm, by simpa only [he] using hc⟩
  | cons d ds ih =>
    cases fuel with
    | zero => simp at hlen
    | succ k =>
      let t := (w,d)
      have ht : t ∈ full := hplaces _ (by simp [places, t])
      have hm' := addSwaps_ok hfull ht hchosen hm
      simp only [search, Bool.and_eq_true] at hsearch
      have hstep := List.all_eq_true.mp hsearch.2 d (hd d (by simp))
      change (exhausted (addSwaps t ts m) ||
        search k (w * 10) (x + w * d) (t :: ts) (addSwaps t ts m)) = true at hstep
      rw [exhausted_false hm', Bool.false_or] at hstep
      refine ih k (w * 10) (x + w * d) (t :: ts) (addSwaps t ts m)
        (by simpa using hlen) (fun a ha => hd a (by simp [ha])) ?_
        (fun u hu => hplaces u (by simp [places, hu])) ?_ hm' hstep
      · rw [hn, Nat.ofDigits_cons]
        ring
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ht
        · exact hchosen u hu

private def digitAt (n i : ℕ) : ℕ := n / 10 ^ i % 10

private def swapValue (n i j : ℕ) : ℕ :=
  n + 10 ^ i * digitAt n j + 10 ^ j * digitAt n i
    - (10 ^ i * digitAt n i + 10 ^ j * digitAt n j)

private lemma digitAt_eq (n : ℕ) (i : Fin (Nat.digits 10 n).length) :
    digitAt n i.val = (Nat.digits 10 n).get i := by
  unfold digitAt
  rw [← Nat.getD_digits n i.val (by decide), List.getD_eq_getElem _ _ i.isLt]
  rfl

private lemma swapValue_eq (n : ℕ) (i j : Fin (Nat.digits 10 n).length) :
    swapValue n i.val j.val = swapDigits n i j := by
  unfold swapValue
  rw [digitAt_eq n i, digitAt_eq n j]
  have := swap_balance n i j
  omega

private def Obstruction.valid (o : Obstruction) : Bool :=
  decide (10 ^ o.first ≤ o.value) && decide (10 ^ o.second ≤ o.value) &&
    decide (1 < o.divisor) && decide (o.divisor < swapValue o.value o.first o.second) &&
    swapValue o.value o.first o.second % o.divisor == 0

private lemma obstruction_false {o : Obstruction} (ho : o ∈ obstructions) :
    ¬ IsTerm o.value := by
  intro hn
  have hc : obstructions.all Obstruction.valid = true := by decide +kernel
  have h := List.all_eq_true.mp hc o ho
  simp only [Obstruction.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi, hj⟩, hp⟩, hlt⟩, hmod⟩ := h
  let i : Fin (Nat.digits 10 o.value).length :=
    ⟨o.first, (Nat.lt_digits_length_iff (by decide) _).2 hi⟩
  let j : Fin (Nat.digits 10 o.value).length :=
    ⟨o.second, (Nat.lt_digits_length_iff (by decide) _).2 hj⟩
  have he : swapValue o.value o.first o.second = swapDigits o.value i j :=
    swapValue_eq o.value i j
  rw [he] at hlt hmod
  exact prime_mod_ne_zero (hn.2.2 i j) hp hlt hmod

private lemma leaf_sound {n m : ℕ} (hlo : 3911 < n) (hn : IsTerm n)
    (hm : MaskOK n m) (h : leafOK n m = true) :
    n = repunit 19 ∨ n = repunit 23 := by
  have hdiv := prime_mod_ne_zero hn.1 (p := 3) (by decide) (by omega)
  have hbits : (slots.any fun (p,b) => m.testBit (b + n % p)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨⟨p,b⟩, hs, he⟩ := List.any_eq_true.mp h
    have hh := hm (p,b) hs
    simp [hh] at he
  have hob : (obstructions.any fun o => n == o.value) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨o, ho, he⟩ := List.any_eq_true.mp h
    exact obstruction_false ho ((beq_iff_eq.mp he) ▸ hn)
  simpa [leafOK, not_le_of_gt hlo, hdiv, hbits, hob] using h

private theorem only_repunits {n : ℕ} (hlo : 3911 < n) (hhi : n ≤ repunit 23)
    (hn : IsTerm n) : n = repunit 19 ∨ n = repunit 23 := by
  have hadm := admissible_digits hlo hn
  have hlen : (Nat.digits 10 n).length ≤ 23 :=
    (Nat.digits_length_le_iff (by decide) n).mpr
      (hhi.trans_lt (by decide : repunit 23 < 10 ^ 23))
  have hfull : PairsOK n (places 1 (Nat.digits 10 n)) := by
    intro t ht u hu s hs
    obtain ⟨hp, hsmall⟩ := slot_bounds hs
    exact avoid_residue hlo hn hadm hp hsmall ht hu
  obtain ⟨m, hm, hcheck⟩ := search_sound hfull (Nat.digits 10 n) 23 1 0 [] initialMask
    hlen hadm (by simp [Nat.ofDigits_digits]) (fun _ h => h) (by simp) (initialMask_ok hlo hn.1) search_verified
  exact leaf_sound hlo hn hm hcheck

end OMA.A185104

open OMA.S_oeis_a185104 OMA.A185104

theorem OMA.solution : type_of% @OMA.S_oeis_a185104.main := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlo, hhi, hn⟩
    exact only_repunits hlo hhi hn
  · rintro (rfl | rfl)
    · exact ⟨by decide, by decide, isTerm_repunit (by decide) prime_repunit19⟩
    · exact ⟨by decide, le_rfl, isTerm_repunit (by decide) prime_repunit23⟩
