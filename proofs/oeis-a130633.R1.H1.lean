import OMAReductions.R_oeis_a130633_R1

-- Credit: @AlanCostanza
-- The positive Pell descent adapts the method of Air-crypto's sibling reduction.
-- AI assistance: ChatGPT assisted with the modular sieve and Lean formalization.

namespace A130633Even

def digitAt (x j : ℕ) : ℕ := x / 10 ^ j % 10

def digitSum (w x : ℕ) : ℕ :=
  ((List.range w).map (digitAt x)).sum

def screen (z w n : ℕ) : Prop :=
  let f := Nat.fastFib n
  let a := f % 10 ^ z
  let b := f % (10 ^ w - 1)
  let s := digitSum w b
  (s = 3 ∨ s = 6 ∨ s = 8 ∨ s = 9) ∧
    digitSum z a < s ∧
    (∀ j : Fin z, digitAt a j.val ≤ digitAt b j.val)

instance (z w n : ℕ) : Decidable (screen z w n) := by
  unfold screen
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem periods :
    (Nat.fastFib 600 % 999900 = 0 ∧ Nat.fastFib 601 % 999900 = 1) ∧
    (Nat.fastFib 3000 % 9999000 = 0 ∧ Nat.fastFib 3001 % 9999000 = 1) ∧
    (Nat.fastFib 27000 % 99999000 = 0 ∧ Nat.fastFib 27001 % 99999000 = 1) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem stageOne : ∀ i : Fin 3, ∀ j : Fin 100,
    let n := 200 * i.val + 2 * j.val
    screen 2 4 n → n = 12 ∨ n = 150 ∨ n = 312 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem stageTwo : ∀ k : Fin 5,
    (¬ screen 3 4 (600 * k.val + 12)) ∧
    (¬ screen 3 4 (600 * k.val + 312)) ∧
    (screen 3 4 (600 * k.val + 150) → k.val = 0 ∨ k.val = 1) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem stageThree : ∀ k : Fin 9,
    (¬ screen 3 5 (3000 * k.val + 150)) ∧
    (¬ screen 3 5 (3000 * k.val + 750)) := by
  decide +kernel

end A130633Even

namespace A130633PositivePell

def lucas (n : ℕ) : ℤ := 2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n

private theorem advance (n : ℕ) :
    2 * (Nat.fib (n + 2) : ℤ) = 3 * Nat.fib n + lucas n ∧
    2 * lucas (n + 2) = 5 * Nat.fib n + 3 * lucas n := by
  have hf : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two (n := n + 1)]
  unfold lucas
  rw [hf, Nat.fib_add_two (n := n)]
  push_cast
  constructor <;> ring

theorem positivePellFib (x : ℕ) (y : ℤ) (hy : 0 ≤ y)
    (he : y ^ 2 - 5 * (x : ℤ) ^ 2 = 4) :
    ∃ k : ℕ, x = Nat.fib (2 * k) ∧ y = lucas (2 * k) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
      by_cases hx : x = 0
      · subst x
        have hsq : y ^ 2 = 4 := by simpa using he
        have hfactor : (y - 2) * (y + 2) = 0 := by nlinarith only [hsq]
        have hy₂ : y = 2 := by
          rcases mul_eq_zero.mp hfactor with h | h <;> omega
        exact ⟨0, by decide, hy₂.trans (by decide)⟩
      · have hx₁ : 1 ≤ (x : ℤ) := by omega
        have hlo : 2 * (x : ℤ) ≤ y := by
          by_contra! h
          have hbad : 0 < (2 * (x : ℤ) - y) * (2 * (x : ℤ) + y) :=
            mul_pos (by omega) (by omega)
          nlinarith only [he, hbad, sq_nonneg (x : ℤ)]
        have hhi : y ≤ 3 * (x : ℤ) := by
          by_contra! h
          have hbad : 0 < (y - 3 * (x : ℤ)) * (y + 3 * (x : ℤ)) :=
            mul_pos (by omega) (by omega)
          have hxprod : 0 ≤ ((x : ℤ) - 1) * ((x : ℤ) + 1) :=
            mul_nonneg (by omega) (by omega)
          nlinarith only [he, hbad, hxprod]
        have hmod := congrArg (fun a : ℤ => (a : ZMod 2)) he
        push_cast at hmod
        have parityCheck : ∀ a b : ZMod 2, b ^ 2 - 5 * a ^ 2 = 4 → a = b := by
          decide
        have hxy := parityCheck (x : ZMod 2) (y : ZMod 2) hmod
        have hpar : (x : ℤ) % 2 = y % 2 := by
          apply Int.modEq_iff_dvd.mpr
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd (y - (x : ℤ)) 2).mp
          push_cast
          rw [hxy, sub_self]
        let u := (3 * (x : ℤ) - y) / 2
        let v := (3 * y - 5 * (x : ℤ)) / 2
        have hu : 2 * u = 3 * (x : ℤ) - y := by dsimp [u]; omega
        have hv : 2 * v = 3 * y - 5 * (x : ℤ) := by dsimp [v]; omega
        have hu₀ : 0 ≤ u := by omega
        have hv₀ : 0 ≤ v := by omega
        have hsmaller : u < (x : ℤ) := by omega
        have hsmallPell : v ^ 2 - 5 * u ^ 2 = 4 := by
          have hu₂ := congrArg (fun a : ℤ => a ^ 2) hu
          have hv₂ := congrArg (fun a : ℤ => a ^ 2) hv
          have hscaled : 4 * (v ^ 2 - 5 * u ^ 2 - 4) = 0 := by
            linear_combination hv₂ - 5 * hu₂ + 4 * he
          linarith only [hscaled]
        have hcast : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu₀
        have hrec : v ^ 2 - 5 * (u.toNat : ℤ) ^ 2 = 4 := by
          simpa only [hcast] using hsmallPell
        obtain ⟨k, huf, hvl⟩ := ih u.toNat (by omega) v hv₀ hrec
        have huf' : u = (Nat.fib (2 * k) : ℤ) := by
          rw [← huf, hcast]
        obtain ⟨hf, hl⟩ := advance (2 * k)
        refine ⟨k + 1, ?_, ?_⟩
        · rw [show 2 * (k + 1) = 2 * k + 2 by omega]
          omega
        · rw [show 2 * (k + 1) = 2 * k + 2 by omega]
          omega

end A130633PositivePell

namespace A130633EvenDigits
def sparseSum : List ℕ → ℕ
  | [] => 0
  | k :: es => 10 ^ k + sparseSum es

theorem sparseSum_eq_map (es : List ℕ) :
    sparseSum es = (es.map (fun k => (10 : ℕ) ^ k)).sum := by
  induction es with
  | nil => rfl
  | cons k es ih => simp [sparseSum, ih]

-- Count terms at the units place and lower the positive exponents.
def peel : List ℕ → ℕ × List ℕ
  | [] => (0, [])
  | 0 :: es => ((peel es).1 + 1, (peel es).2)
  | (k + 1) :: es => ((peel es).1, k :: (peel es).2)

theorem peelLength (es : List ℕ) :
    (peel es).1 + (peel es).2.length = es.length := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      cases k <;> simp only [peel, List.length_cons] <;> omega

theorem peelMember (es : List ℕ) {j : ℕ} (hj : j ∈ (peel es).2) :
    j + 1 ∈ es := by
  induction es with
  | nil => simpa [peel] using hj
  | cons k es ih =>
      cases k with
      | zero =>
          exact List.mem_cons_of_mem _ (ih hj)
      | succ k =>
          change j ∈ k :: (peel es).2 at hj
          rcases List.mem_cons.mp hj with hk | hk
          · subst j
            simp
          · exact List.mem_cons_of_mem _ (ih hk)

theorem peelValue (es : List ℕ) :
    sparseSum es = (peel es).1 + 10 * sparseSum (peel es).2 := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      cases k <;> simp only [sparseSum, peel, pow_zero, pow_succ'] <;> omega

theorem peelDivMod (es : List ℕ) (hl : es.length ≤ 9) :
    sparseSum es % 10 = (peel es).1 ∧
    sparseSum es / 10 = sparseSum (peel es).2 := by
  have hlen := peelLength es
  have hval := peelValue es
  omega

def digitWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, x => x % 10 + digitWidth w (x / 10)

theorem digitWidthBound (w : ℕ) (es : List ℕ) (hl : es.length ≤ 9) :
    digitWidth w (sparseSum es) ≤ es.length ∧
    (digitWidth w (sparseSum es) = es.length → sparseSum es < 10 ^ w) := by
  induction w generalizing es with
  | zero =>
      cases es <;> simp [digitWidth, sparseSum]
  | succ w ih =>
      have hlen := peelLength es
      have hval := peelValue es
      have hd := peelDivMod es hl
      have hi := ih (peel es).2 (by omega)
      change (sparseSum es % 10 + digitWidth w (sparseSum es / 10) ≤ es.length) ∧
        (sparseSum es % 10 + digitWidth w (sparseSum es / 10) = es.length →
          sparseSum es < 10 ^ (w + 1))
      rw [hd.1, hd.2]
      refine ⟨by omega, ?_⟩
      intro he
      have hb := hi.2 (by omega)
      rw [pow_succ]
      omega

theorem digitWidthExact (w : ℕ) (es : List ℕ) (hl : es.length ≤ 9)
    (hb : ∀ k ∈ es, k < w) : digitWidth w (sparseSum es) = es.length := by
  induction w generalizing es with
  | zero =>
      cases es with
      | nil => rfl
      | cons k es => exact (Nat.not_lt_zero k (hb k (by simp))).elim
  | succ w ih =>
      have hlen := peelLength es
      have hd := peelDivMod es hl
      have hi := ih (peel es).2 (by omega) (by
        intro j hj
        have hj' := hb (j + 1) (peelMember es hj)
        omega)
      change sparseSum es % 10 + digitWidth w (sparseSum es / 10) = es.length
      rw [hd.1, hd.2, hi]
      exact hlen

theorem sparseFoldMod (w m : ℕ) (hw : Nat.ModEq m (10 ^ w) 1)
    (es : List ℕ) :
    Nat.ModEq m (sparseSum es) (sparseSum (es.map (fun k => k % w))) := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      have hp : Nat.ModEq m (10 ^ k) (10 ^ (k % w)) := by
        have he : (10 : ℕ) ^ k = 10 ^ (k % w) * (10 ^ w) ^ (k / w) := by
          rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        rw [he]
        have hr : Nat.ModEq m (10 ^ (k % w)) (10 ^ (k % w)) := Nat.ModEq.refl _
        simpa only [one_pow, mul_one] using hr.mul (Nat.ModEq.pow (k / w) hw)
      exact hp.add ih


def digitAt (x j : ℕ) : ℕ := x / 10 ^ j % 10

def digitSum (w x : ℕ) : ℕ :=
  ((List.range w).map (digitAt x)).sum

def countExponent (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: es => (if k = j then 1 else 0) + countExponent j es

theorem peelZeroCount (es : List ℕ) :
    (peel es).1 = countExponent 0 es := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      cases k <;> simp [peel, countExponent, ih, Nat.add_comm]

theorem peelNextCount (es : List ℕ) (j : ℕ) :
    countExponent j (peel es).2 = countExponent (j + 1) es := by
  induction es with
  | nil => rfl
  | cons k es ih =>
      cases k with
      | zero => simp [peel, countExponent, ih]
      | succ k =>
          have htest : k.succ = j + 1 ↔ k = j := by omega
          simp [peel, countExponent, ih, htest]

theorem digitCounts (es : List ℕ) (hl : es.length ≤ 9) (j : ℕ) :
    digitAt (sparseSum es) j = countExponent j es := by
  induction j generalizing es with
  | zero =>
      simpa only [digitAt, pow_zero, Nat.div_one, peelZeroCount] using
        (peelDivMod es hl).1
  | succ j ih =>
      have hlen := peelLength es
      have hd := peelDivMod es hl
      have ht : (peel es).2.length ≤ 9 := by omega
      change sparseSum es / 10 ^ (j + 1) % 10 = countExponent (j + 1) es
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hd.2]
      exact (ih (peel es).2 ht).trans (peelNextCount es j)

theorem countFoldGE (es : List ℕ) {w j : ℕ} (hj : j < w) :
    countExponent j es ≤ countExponent j (es.map (fun k => k % w)) := by
  induction es with
  | nil => exact le_rfl
  | cons k es ih =>
      by_cases hk : k = j
      · subst k
        simp [countExponent, Nat.mod_eq_of_lt hj, ih]
      · by_cases hkj : k % w = j <;>
          simp [countExponent, hk, hkj] <;> omega

theorem digitAt_mod_pow (x : ℕ) {j z : ℕ} (hj : j < z) :
    digitAt (x % 10 ^ z) j = digitAt x j := by
  have hd : (10 : ℕ) ^ (j + 1) ∣ 10 ^ z :=
    Nat.pow_dvd_pow 10 (by omega)
  have hmod := Nat.mod_mod_of_dvd x hd
  rw [pow_succ] at hmod
  simpa only [digitAt, Nat.mod_mul_right_div_self] using
    congrArg (fun u : ℕ => u / 10 ^ j) hmod

theorem digitSum_eq_width (w x : ℕ) : digitSum w x = digitWidth w x := by
  unfold digitSum
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
      have hm :
          (List.range w).map (digitAt (x / 10)) =
          (List.range w).map (digitAt x ∘ Nat.succ) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply, digitAt, Nat.succ_eq_add_one,
          Nat.div_div_eq_div_mul, pow_succ']
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
          ← hm, ih]
      simp [digitAt, digitWidth]

theorem digitWidth_mod_pow (z x : ℕ) :
    digitWidth z (x % 10 ^ z) = digitWidth z x := by
  rw [← digitSum_eq_width, ← digitSum_eq_width]
  unfold digitSum
  apply congrArg (fun ds : List ℕ => ds.sum)
  apply List.map_congr_left
  intro j hj
  exact digitAt_mod_pow x (List.mem_range.mp hj)

theorem foldedValue (w : ℕ) (hw : 0 < w) (es : List ℕ) (hl : es.length ≤ 9)
    (hm : Nat.ModEq (10 ^ w - 1) (10 ^ w) 1)
    (hfull : 9 < digitWidth w (10 ^ w - 1)) :
    sparseSum es % (10 ^ w - 1) = sparseSum (es.map (fun k => k % w)) ∧
    digitWidth w (sparseSum (es.map (fun k => k % w))) = es.length := by
  let folded := es.map (fun k => k % w)
  have hlen : folded.length = es.length := List.length_map ..
  have hfLen : folded.length ≤ 9 := by omega
  have hb : ∀ k ∈ folded, k < w := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk
    exact Nat.mod_lt j hw
  have hd := digitWidthExact w folded hfLen hb
  have hlt := (digitWidthBound w folded hfLen).2 hd
  rw [hlen] at hd
  have hlt' : sparseSum folded < 10 ^ w - 1 := by
    by_contra! hc
    have he : sparseSum folded = 10 ^ w - 1 := by omega
    rw [he] at hd
    omega
  have hmod := sparseFoldMod w (10 ^ w - 1) hm es
  change sparseSum es % (10 ^ w - 1) = sparseSum folded % (10 ^ w - 1) at hmod
  rw [Nat.mod_eq_of_lt hlt'] at hmod
  exact ⟨hmod, hd⟩

theorem suffixAndFold (z w : ℕ) (hzw : z ≤ w) (hw : 0 < w)
    (es : List ℕ) (hl : es.length ≤ 9) (hbig : 10 ^ z ≤ sparseSum es)
    (hm : Nat.ModEq (10 ^ w - 1) (10 ^ w) 1)
    (hfull : 9 < digitWidth w (10 ^ w - 1)) :
    digitSum w (sparseSum es % (10 ^ w - 1)) = es.length ∧
    digitSum z (sparseSum es % 10 ^ z) < es.length ∧
    (∀ j : Fin z, digitAt (sparseSum es % 10 ^ z) j.val ≤
      digitAt (sparseSum es % (10 ^ w - 1)) j.val) := by
  have hf := foldedValue w hw es hl hm hfull
  have hlow := digitWidthBound z es hl
  refine ⟨?_, ?_, ?_⟩
  · rw [digitSum_eq_width, hf.1]
    exact hf.2
  · rw [digitSum_eq_width, digitWidth_mod_pow]
    exact lt_of_le_of_ne hlow.1 (fun he => (Nat.not_lt_of_ge hbig) (hlow.2 he))
  · intro j
    have hfoldLen : (es.map (fun k => k % w)).length ≤ 9 := by
      simpa only [List.length_map] using hl
    rw [digitAt_mod_pow _ j.isLt, hf.1]
    calc
      digitAt (sparseSum es) j.val = countExponent j.val es :=
        digitCounts es hl j.val
      _ ≤ countExponent j.val (es.map (fun k => k % w)) :=
        countFoldGE es (lt_of_lt_of_le j.isLt hzw)
      _ = digitAt (sparseSum (es.map (fun k => k % w))) j.val :=
        (digitCounts (es.map (fun k => k % w)) hfoldLen j.val).symm

end A130633EvenDigits

namespace A130633Even

theorem fibModShift {m p : ℕ}
    (h0 : Nat.fib p % m = 0)
    (h1 : Nat.fib (p + 1) % m = 1 % m)
    (n : ℕ) : Nat.fib (p + n) % m = Nat.fib n % m := by
  have aux (k : ℕ) :
      Nat.fib (p + k) % m = Nat.fib k % m ∧
      Nat.fib (p + k + 1) % m = Nat.fib (k + 1) % m := by
    induction k with
    | zero =>
        simpa using And.intro h0 h1
    | succ k ih =>
        change Nat.fib (p + (k + 1)) % m = Nat.fib (k + 1) % m ∧
          Nat.fib (p + (k + 1) + 1) % m = Nat.fib (k + 1 + 1) % m
        constructor
        · simpa only [Nat.add_assoc] using ih.2
        · rw [show p + (k + 1) + 1 = (p + k) + 2 by omega,
              show k + 1 + 1 = k + 2 by omega,
              Nat.fib_add_two (n := p + k), Nat.fib_add_two (n := k)]
          simpa only [← Nat.add_mod] using
            (congrArg₂ (fun a b : ℕ => (a + b) % m) ih.1 ih.2)
  exact (aux n).1

theorem fibModReduce {m p : ℕ} (hp : 0 < p)
    (h0 : Nat.fib p % m = 0)
    (h1 : Nat.fib (p + 1) % m = 1 % m)
    (n : ℕ) : Nat.fib n % m = Nat.fib (n % p) % m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < p
      · rw [Nat.mod_eq_of_lt hn]
      · have he : p + (n - p) = n := by omega
        have hr : (n - p) % p = n % p := by
          calc
            (n - p) % p = (p + (n - p)) % p := by
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
            _ = n % p := by rw [he]
        calc
          Nat.fib n % m = Nat.fib (p + (n - p)) % m := by rw [he]
          _ = Nat.fib (n - p) % m := fibModShift h0 h1 (n - p)
          _ = Nat.fib ((n - p) % p) % m := ih (n - p) (by omega)
          _ = Nat.fib (n % p) % m := by rw [hr]


private theorem reduceMod {a b m d : ℕ} (hd : d ∣ m)
    (h : a % m = b % m) : a % d = b % d := by
  simpa only [Nat.mod_mod_of_dvd _ hd] using congrArg (fun x : ℕ => x % d) h

private theorem screenReduce {z w p : ℕ} (hp : 0 < p)
    (hm : 1 < 10 ^ z * (10 ^ w - 1))
    (h0 : Nat.fastFib p % (10 ^ z * (10 ^ w - 1)) = 0)
    (h1 : Nat.fastFib (p + 1) % (10 ^ z * (10 ^ w - 1)) = 1)
    (n : ℕ) (h : screen z w n) : screen z w (n % p) := by
  let m := 10 ^ z * (10 ^ w - 1)
  have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt hm
  have hshift : Nat.fib n % m = Nat.fib (n % p) % m :=
    fibModReduce hp
      (by simpa only [Nat.fib_eq_fastFib] using h0)
      (by simpa only [Nat.fib_eq_fastFib, hm1] using h1) n
  have ha : Nat.fib n % 10 ^ z = Nat.fib (n % p) % 10 ^ z :=
    reduceMod ⟨10 ^ w - 1, rfl⟩ hshift
  have hb : Nat.fib n % (10 ^ w - 1) = Nat.fib (n % p) % (10 ^ w - 1) :=
    reduceMod ⟨10 ^ z, Nat.mul_comm _ _⟩ hshift
  simpa only [screen, ← Nat.fib_eq_fastFib, ha, hb] using h

private theorem screenFromSparse (z w n : ℕ) (hzw : z ≤ w) (hw : 0 < w)
    (es : List ℕ) (hlen : es.length ≤ 9)
    (hbig : 10 ^ z ≤ A130633EvenDigits.sparseSum es)
    (hfold : Nat.ModEq (10 ^ w - 1) (10 ^ w) 1)
    (hfull : 9 < A130633EvenDigits.digitWidth w (10 ^ w - 1))
    (hallowed : es.length = 3 ∨ es.length = 6 ∨ es.length = 8 ∨ es.length = 9)
    (hfn : A130633EvenDigits.sparseSum es = Nat.fib n) :
    screen z w n := by
  obtain ⟨hsum, htail, hcols⟩ :=
    A130633EvenDigits.suffixAndFold z w hzw hw es hlen hbig hfold hfull
  have hfast : Nat.fastFib n = A130633EvenDigits.sparseSum es := by
    rw [← Nat.fib_eq_fastFib, hfn]
  have hsum' :
      digitSum w (A130633EvenDigits.sparseSum es % (10 ^ w - 1)) = es.length :=
    hsum
  have htail' :
      digitSum z (A130633EvenDigits.sparseSum es % 10 ^ z) < es.length :=
    htail
  have hcols' : ∀ j : Fin z,
      digitAt (A130633EvenDigits.sparseSum es % 10 ^ z) j.val ≤
        digitAt (A130633EvenDigits.sparseSum es % (10 ^ w - 1)) j.val :=
    hcols
  simpa only [screen, hfast, hsum'] using
    (And.intro hallowed (And.intro htail' hcols'))

theorem noScreens (n : ℕ) (heven : n % 2 = 0)
    (h24 : screen 2 4 n) (h34 : screen 3 4 n) (h35 : screen 3 5 n) : False := by
  let r := n % 600
  have hr : r < 600 := Nat.mod_lt n (by decide)
  have hrEven : r % 2 = 0 := by
    change (n % 600) % 2 = 0
    rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 600), heven]
  have hrScreen : screen 2 4 r :=
    screenReduce (z := 2) (w := 4) (p := 600)
      (by decide) (by decide) periods.1.1 periods.1.2 n h24
  let i : Fin 3 := ⟨r / 200, by omega⟩
  let j : Fin 100 := ⟨r % 200 / 2, by omega⟩
  have hij : 200 * i.val + 2 * j.val = r := by
    change 200 * (r / 200) + 2 * ((r % 200) / 2) = r
    omega
  have htable := stageOne i j
  dsimp only at htable
  rw [hij] at htable
  have hrClass := htable hrScreen

  let t := n % 3000
  have ht : t < 3000 := Nat.mod_lt n (by decide)
  have ht600 : t % 600 = r := Nat.mod_mod_of_dvd n (by decide : 600 ∣ 3000)
  have htScreen : screen 3 4 t :=
    screenReduce (z := 3) (w := 4) (p := 3000)
      (by decide) (by decide) periods.2.1.1 periods.2.1.2 n h34
  let k : Fin 5 := ⟨t / 600, by omega⟩
  have htForm : 600 * k.val + r = t := by
    change 600 * (t / 600) + r = t
    omega
  have htClass : t = 150 ∨ t = 750 := by
    rcases hrClass with hr12 | hr150 | hr312
    · have h : screen 3 4 (600 * k.val + 12) := by
        rw [← hr12, htForm]
        exact htScreen
      exact ((stageTwo k).1 h).elim
    · have h : screen 3 4 (600 * k.val + 150) := by
        rw [← hr150, htForm]
        exact htScreen
      rcases (stageTwo k).2.2 h with hk | hk
      · left
        omega
      · right
        omega
    · have h : screen 3 4 (600 * k.val + 312) := by
        rw [← hr312, htForm]
        exact htScreen
      exact ((stageTwo k).2.1 h).elim

  let u := n % 27000
  have hu : u < 27000 := Nat.mod_lt n (by decide)
  have hu3000 : u % 3000 = t := Nat.mod_mod_of_dvd n (by decide : 3000 ∣ 27000)
  have huScreen : screen 3 5 u :=
    screenReduce (z := 3) (w := 5) (p := 27000)
      (by decide) (by decide) periods.2.2.1 periods.2.2.2 n h35
  let l : Fin 9 := ⟨u / 3000, by omega⟩
  have huForm : 3000 * l.val + t = u := by
    change 3000 * (u / 3000) + t = u
    omega
  rcases htClass with ht150 | ht750
  · apply (stageThree l).1
    rw [← ht150, huForm]
    exact huScreen
  · apply (stageThree l).2
    rw [← ht750, huForm]
    exact huScreen

end A130633Even

theorem OMA.solution : OMA.R_oeis_a130633_R1.H1 := by
  change ∀ es : List ℕ, es.length ∈ ([3, 6, 8, 9] : List ℕ) →
    let x := (es.map (fun k => (10 : ℕ) ^ k)).sum
    10 ^ 20 ≤ x → (0 ∉ es → 61 ∣ x) →
      (∃ i ∈ es, ∃ j ∈ es, i ≠ j) →
      ∀ y : ℤ, y ^ 2 ≠ 5 * (x : ℤ) ^ 2 + 4
  intro es hmem
  dsimp only
  simp only [← A130633EvenDigits.sparseSum_eq_map]
  intro hbig _ _ y he
  have hallowed : es.length = 3 ∨ es.length = 6 ∨ es.length = 8 ∨ es.length = 9 := by
    simpa using hmem
  have hlen : es.length ≤ 9 := by omega
  have hpell : |y| ^ 2 - 5 * (A130633EvenDigits.sparseSum es : ℤ) ^ 2 = 4 := by
    rw [sq_abs]
    linarith only [he]
  obtain ⟨k, hfn, _⟩ :=
    A130633PositivePell.positivePellFib _ |y| (abs_nonneg y) hpell
  have h2 : (10 : ℕ) ^ 2 ≤ A130633EvenDigits.sparseSum es :=
    le_trans (by decide : (10 : ℕ) ^ 2 ≤ 10 ^ 20) hbig
  have h3 : (10 : ℕ) ^ 3 ≤ A130633EvenDigits.sparseSum es :=
    le_trans (by decide : (10 : ℕ) ^ 3 ≤ 10 ^ 20) hbig
  exact A130633Even.noScreens (2 * k) (by omega)
    (A130633Even.screenFromSparse 2 4 _ (by decide) (by decide)
      es hlen h2 (by decide) (by decide) hallowed hfn)
    (A130633Even.screenFromSparse 3 4 _ (by decide) (by decide)
      es hlen h3 (by decide) (by decide) hallowed hfn)
    (A130633Even.screenFromSparse 3 5 _ (by decide) (by decide)
      es hlen h3 (by decide) (by decide) hallowed hfn)
