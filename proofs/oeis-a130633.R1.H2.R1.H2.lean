import OMAReductions.R_oeis_a130633_R1_H2_R1

-- Credit: @AlanCostanza
-- Uses the negative Pell characterization from Air-crypto's reduction.
-- AI assistance: ChatGPT assisted with the modular sieve and Lean formalization.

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

namespace A130633Odd

def digitAt (x j : ℕ) : ℕ := x / 10 ^ j % 10

def digitSum (w x : ℕ) : ℕ :=
  ((List.range w).map (digitAt x)).sum

def screen (z w tailPeriod foldPeriod n : ℕ) : Prop :=
  let a := Nat.fastFib (n % tailPeriod) % 10 ^ z
  let b := Nat.fastFib (n % foldPeriod) % (10 ^ w - 1)
  let s := digitSum w b
  a % 4 ≠ 0 ∧ (s = 7 ∨ s = 8) ∧ digitSum z a < s ∧
    (∀ j : Fin z, digitAt a j.val ≤ digitAt b j.val)

instance (z w tailPeriod foldPeriod n : ℕ) :
    Decidable (screen z w tailPeriod foldPeriod n) := by
  unfold screen
  infer_instance

abbrev periodWitness (m p : ℕ) : Prop :=
  Nat.fastFib p % m = 0 ∧ Nat.fastFib (p + 1) % m = 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem periods :
    periodWitness 100 300 ∧
    periodWitness 1000 1500 ∧
    periodWitness 10000 15000 ∧
    periodWitness 9999 600 ∧
    periodWitness 99999 1080 ∧
    periodWitness 20000 30000 := by
  decide +kernel

def classes600 : List ℕ := [13, 15, 107, 493, 585, 587]

def classes3000 : List ℕ :=
  [585, 615, 1093, 1187, 1215, 1785, 1813, 1907, 2385, 2415]

def classes15000 : List ℕ := [4907, 5415, 9585, 10093]

def classes135000 : List ℕ := [5415, 24585, 110415, 129585]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem stageOne : ∀ i : Fin 3, ∀ j : Fin 100,
    let n := 200 * i.val + 2 * j.val + 1
    screen 2 4 300 600 n → n ∈ classes600 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem stageTwo : ∀ i : Fin classes600.length, ∀ k : Fin 5,
    let n := 600 * k.val + classes600.get i
    screen 3 4 1500 600 n → n ∈ classes3000 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem stageThree : ∀ i : Fin classes3000.length, ∀ k : Fin 5,
    let n := 3000 * k.val + classes3000.get i
    screen 4 4 15000 600 n → n ∈ classes15000 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem stageFour : ∀ i : Fin classes15000.length, ∀ k : Fin 9,
    let n := 15000 * k.val + classes15000.get i
    screen 4 5 15000 1080 n → n ∈ classes135000 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem finalResidues : ∀ i : Fin classes135000.length, ∀ k : Fin 2,
    let n := 135000 * k.val + classes135000.get i
    Nat.fastFib (n % 30000) % 20000 = 10210 ∧
    Nat.fastFib (n % 1080) % 99999 = 610 := by
  decide +kernel

end A130633Odd

namespace A130633Odd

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



private theorem fibResidue {m p : ℕ} (hm : 1 < m) (hp : 0 < p)
    (h : periodWitness m p) (n : ℕ) :
    Nat.fastFib (n % p) % m = Nat.fib n % m := by
  have hz : Nat.fib p % m = 0 := by
    simpa only [Nat.fib_eq_fastFib] using h.1
  have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt hm
  have ho : Nat.fib (p + 1) % m = 1 % m := by
    simpa only [Nat.fib_eq_fastFib, hm1] using h.2
  rw [← Nat.fib_eq_fastFib]
  exact (fibModReduce hp hz ho n).symm

private theorem screenReduce {z w p q P n : ℕ} (hp : p ∣ P) (hq : q ∣ P)
    (h : screen z w p q n) : screen z w p q (n % P) := by
  simpa only [screen, Nat.mod_mod_of_dvd n hp, Nat.mod_mod_of_dvd n hq] using h

private theorem liftClass {p q r : ℕ} (rows : List ℕ)
    (hp : 0 < p) (hr : r < p * q) (hm : r % p ∈ rows) :
    ∃ i : Fin rows.length, ∃ k : Fin q, p * k.val + rows.get i = r := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  have hk : r / p < q := (Nat.div_lt_iff_lt_mul hp).2 (by
    simpa only [Nat.mul_comm p q] using hr)
  refine ⟨i, ⟨r / p, hk⟩, ?_⟩
  change p * (r / p) + rows.get i = r
  rw [hi]
  exact Nat.div_add_mod r p

private theorem liftScreen {rows next : List ℕ} {p q P z w a b n : ℕ}
    (hnum : p * q = P ∧ 0 < p ∧ 0 < P ∧ p ∣ P ∧ a ∣ P ∧ b ∣ P)
    (hprev : n % p ∈ rows) (hs : screen z w a b n)
    (table : ∀ i : Fin rows.length, ∀ k : Fin q,
      let r := p * k.val + rows.get i
      screen z w a b r → r ∈ next) :
    n % P ∈ next := by
  rcases hnum with ⟨hPQ, hp, hP, hd, ha, hb⟩
  have hr : n % P < p * q := by
    rw [hPQ]
    exact Nat.mod_lt n hP
  have hm : (n % P) % p ∈ rows := by
    rw [Nat.mod_mod_of_dvd n hd]
    exact hprev
  obtain ⟨i, k, hform⟩ := liftClass rows hp hr hm
  have ht := table i k
  dsimp only at ht
  rw [hform] at ht
  exact ht (screenReduce ha hb hs)

private theorem terminalResidues (n : ℕ) (hodd : n % 2 = 1)
    (h24 : screen 2 4 300 600 n)
    (h34 : screen 3 4 1500 600 n)
    (h44 : screen 4 4 15000 600 n)
    (h45 : screen 4 5 15000 1080 n) :
    Nat.fib n % 20000 = 10210 ∧ Nat.fib n % 99999 = 610 := by
  let r := n % 600
  have hr : r < 600 := Nat.mod_lt n (by decide)
  have hrOdd : r % 2 = 1 := by
    change (n % 600) % 2 = 1
    rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 600), hodd]
  let i : Fin 3 := ⟨r / 200, by omega⟩
  let j : Fin 100 := ⟨r % 200 / 2, by omega⟩
  have hform : 200 * i.val + 2 * j.val + 1 = r := by
    change 200 * (r / 200) + 2 * (r % 200 / 2) + 1 = r
    omega
  have h1 : n % 600 ∈ classes600 := by
    have ht := stageOne i j
    dsimp only at ht
    rw [hform] at ht
    exact ht (screenReduce (P := 600) (by decide) (by decide) h24)
  have h2 : n % 3000 ∈ classes3000 :=
    liftScreen (q := 5) (by decide) h1 h34 stageTwo
  have h3 : n % 15000 ∈ classes15000 :=
    liftScreen (q := 5) (by decide) h2 h44 stageThree
  have h4 : n % 135000 ∈ classes135000 :=
    liftScreen (q := 9) (by decide) h3 h45 stageFour

  let v := n % 270000
  have hv : v < 135000 * 2 := Nat.mod_lt n (by decide)
  have hm : v % 135000 ∈ classes135000 := by
    change (n % 270000) % 135000 ∈ classes135000
    rw [Nat.mod_mod_of_dvd n (by decide : 135000 ∣ 270000)]
    exact h4
  obtain ⟨iv, kv, hfv⟩ := liftClass classes135000 (by decide) hv hm
  have ht := finalResidues iv kv
  dsimp only at ht
  rw [hfv] at ht
  have ha : Nat.fastFib (n % 30000) % 20000 = 10210 := by
    simpa only [v, Nat.mod_mod_of_dvd n (by decide : 30000 ∣ 270000)] using ht.1
  have hb : Nat.fastFib (n % 1080) % 99999 = 610 := by
    simpa only [v, Nat.mod_mod_of_dvd n (by decide : 1080 ∣ 270000)] using ht.2
  exact ⟨
    (fibResidue (by decide) (by decide) periods.2.2.2.2.2 n).symm.trans ha,
    (fibResidue (by decide) (by decide) periods.2.2.2.2.1 n).symm.trans hb⟩

private theorem screenFromSparse (z w p q n : ℕ) (es : List ℕ)
    (hlen : es.length ≤ 9)
    (hbig : 10 ^ 20 ≤ A130633EvenDigits.sparseSum es)
    (hallowed : es.length = 7 ∨ es.length = 8)
    (hfour : ¬ 4 ∣ A130633EvenDigits.sparseSum es)
    (hfn : A130633EvenDigits.sparseSum es = Nat.fib n)
    (hnum : z ≤ w ∧ 0 < w ∧ 0 < p ∧ 0 < q ∧
      1 < 10 ^ z ∧ 1 < 10 ^ w - 1 ∧ 4 ∣ 10 ^ z ∧
      (10 : ℕ) ^ z ≤ 10 ^ 20 ∧
      Nat.ModEq (10 ^ w - 1) (10 ^ w) 1 ∧
      9 < A130633EvenDigits.digitWidth w (10 ^ w - 1))
    (hpa : periodWitness (10 ^ z) p)
    (hpb : periodWitness (10 ^ w - 1) q) :
    screen z w p q n := by
  rcases hnum with ⟨hzw, hw, hp, hq, hmA, hmB, hd, hlow, hfold, hfull⟩
  obtain ⟨hsum, htail, hcols⟩ :=
    A130633EvenDigits.suffixAndFold z w hzw hw es hlen
      (le_trans hlow hbig) hfold hfull
  let x := A130633EvenDigits.sparseSum es
  have ha : Nat.fastFib (n % p) % 10 ^ z = x % 10 ^ z := by
    rw [fibResidue hmA hp hpa n, ← hfn]
  have hb : Nat.fastFib (n % q) % (10 ^ w - 1) = x % (10 ^ w - 1) := by
    rw [fibResidue hmB hq hpb n, ← hfn]
  have hmod4 : (x % 10 ^ z) % 4 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd x hd]
    exact fun hz => hfour (Nat.dvd_of_mod_eq_zero hz)
  have hsum' : digitSum w (x % (10 ^ w - 1)) = es.length := hsum
  have htail' : digitSum z (x % 10 ^ z) < es.length := htail
  have hcols' : ∀ j : Fin z,
      digitAt (x % 10 ^ z) j.val ≤ digitAt (x % (10 ^ w - 1)) j.val := hcols
  simpa only [screen, ha, hb, hsum'] using
    (And.intro hmod4 (And.intro hallowed (And.intro htail' hcols')))

theorem noSparseOddFib (n : ℕ) (hodd : n % 2 = 1) (es : List ℕ)
    (hlen : es.length ≤ 9)
    (hallowed : es.length = 7 ∨ es.length = 8)
    (hbig : 10 ^ 20 ≤ A130633EvenDigits.sparseSum es)
    (hfour : ¬ 4 ∣ A130633EvenDigits.sparseSum es)
    (hfn : A130633EvenDigits.sparseSum es = Nat.fib n) : False := by
  have ⟨h20000, h99999⟩ :=
    terminalResidues n hodd
      (screenFromSparse 2 4 300 600 n es hlen hbig hallowed hfour hfn
        (by decide) periods.1 periods.2.2.2.1)
      (screenFromSparse 3 4 1500 600 n es hlen hbig hallowed hfour hfn
        (by decide) periods.2.1 periods.2.2.2.1)
      (screenFromSparse 4 4 15000 600 n es hlen hbig hallowed hfour hfn
        (by decide) periods.2.2.1 periods.2.2.2.1)
      (screenFromSparse 4 5 15000 1080 n es hlen hbig hallowed hfour hfn
        (by decide) periods.2.2.1 periods.2.2.2.2.1)
  let x := A130633EvenDigits.sparseSum es
  have hx20000 : x % 20000 = 10210 := by
    change A130633EvenDigits.sparseSum es % 20000 = 10210
    rw [hfn]
    exact h20000
  have hx99999 : x % 99999 = 610 := by
    change A130633EvenDigits.sparseSum es % 99999 = 610
    rw [hfn]
    exact h99999
  have h5 : (10 : ℕ) ^ 5 ≤ A130633EvenDigits.sparseSum es :=
    le_trans (by decide : (10 : ℕ) ^ 5 ≤ 10 ^ 20) hbig
  have hdigits := A130633EvenDigits.suffixAndFold 5 5
    (by decide) (by decide) es hlen h5 (by decide) (by decide)
  have hcol := hdigits.2.2 ⟨4, by decide⟩
  change (x % 100000) / 10000 % 10 ≤ (x % 99999) / 10000 % 10 at hcol
  rw [hx99999] at hcol
  have hzero : (610 : ℕ) / 10000 % 10 = 0 := by decide
  rw [hzero] at hcol
  have hbound : x % 100000 < 100000 := Nat.mod_lt x (by decide)
  have hsmall : x % 100000 < 10000 := by omega
  have hmod : (x % 100000) % 20000 = 10210 := by
    rw [Nat.mod_mod_of_dvd x (by decide : 20000 ∣ 100000), hx20000]
  rw [Nat.mod_eq_of_lt (show x % 100000 < 20000 by omega)] at hmod
  omega

end A130633Odd

theorem OMA.solution : OMA.R_oeis_a130633_R1_H2_R1.H2 := by
  change ∀ es : List ℕ, es.length ∈ ([7, 8] : List ℕ) →
    let x := (es.map (fun k => (10 : ℕ) ^ k)).sum
    10 ^ 20 ≤ x → ¬ 4 ∣ x → (0 ∉ es → 61 ∣ x) →
      (∃ i ∈ es, ∃ j ∈ es, i ≠ j) →
      ∀ y : ℤ, y ^ 2 ≠ 5 * (x : ℤ) ^ 2 - 4
  intro es hmem
  dsimp only
  simp only [← A130633EvenDigits.sparseSum_eq_map]
  intro hbig hfour _ _ y he
  have hallowed : es.length = 7 ∨ es.length = 8 := by
    simpa using hmem
  have hlen : es.length ≤ 9 := by omega
  have hxpos : 0 < A130633EvenDigits.sparseSum es :=
    lt_of_lt_of_le (by decide : 0 < (10 : ℕ) ^ 20) hbig
  have hpell : |y| ^ 2 - 5 * (A130633EvenDigits.sparseSum es : ℤ) ^ 2 = -4 := by
    rw [sq_abs]
    linarith only [he]
  obtain ⟨n, hn, hfn, _⟩ :=
    OMA.R_oeis_a130633_R1_H2_R1.negative_pell_fib
      _ hxpos |y| (abs_nonneg y) hpell
  exact A130633Odd.noSparseOddFib n (Nat.odd_iff.mp hn) es
    hlen hallowed hbig hfour hfn
