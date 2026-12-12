import OMAStatements.S_oeis_a092434
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_oeis_a092434_Proof

open OMA.S_oeis_a092434

/-! ### Part 1: Basic properties of `entry` and binary `q3` -/

private lemma q1 {w₁ w₂ : ℕ → ℕ} :
    ∀ {r i : ℕ}, (∀ j, i ≤ j → j ≤ i + r → w₁ j = w₂ j) →
      entry w₁ r i = entry w₂ r i
  | 0, i, h => h i le_rfl (by omega)
  | r + 1, i, h => by
    simp only [entry]
    rw [q1 (r := r) (i := i) (fun j h1 h2 => h j h1 (by omega)),
        q1 (r := r) (i := i + 1) (fun j h1 h2 => h j (by omega) (by omega))]

private lemma q2 (u : ℕ → ℕ) :
    ∀ (r i : ℕ), entry (fun j => 2 * u j) r i = 2 * entry u r i
  | 0, _ => rfl
  | r + 1, i => by
    simp only [entry, q2 u r i, q2 u r (i + 1)]
    unfold Nat.dist
    omega

private def q3 (b : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => b i
  | r + 1, i => xor (q3 b r i) (q3 b r (i + 1))

private def q4 {n : ℕ} (b : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then b ⟨i, h⟩ else false

private lemma q5 (a b : ℕ) :
    (Nat.dist a b % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
  have h : Nat.dist a b % 2 = (a % 2 + b % 2) % 2 := by
    unfold Nat.dist
    omega
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [ha, hb]

private lemma q6 (w : ℕ → ℕ) :
    ∀ (r i : ℕ), (entry w r i % 2 == 1) = q3 (fun j => w j % 2 == 1) r i
  | 0, _ => rfl
  | r + 1, i => by
    simp only [entry, q3, q5, q6 w r i, q6 w r (i + 1)]

private lemma q7 (b : ℕ → Bool) :
    ∀ (r i : ℕ), entry (fun j => (b j).toNat) r i = (q3 b r i).toNat
  | 0, _ => rfl
  | r + 1, i => by
    simp only [entry, q3, q7 b r i, q7 b r (i + 1)]
    cases q3 b r i <;> cases q3 b r (i + 1) <;> rfl

/-! ### Part 2: Symmetric `xor`-triangles and diagonal parameterization of fixed binary words -/

private lemma q8 (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private lemma q9 (a b : Bool) : xor a b = b ↔ a = false := by
  cases a <;> cases b <;> simp

private lemma q10 {b : ℕ → Bool} {n : ℕ}
    (hb : ∀ r < n, q3 b r 0 = b r) :
    ∀ i r, r + i < n → q3 b r i = q3 b i r
  | 0, r, hr => by
    simpa [q3] using hb r (by omega)
  | i + 1, r, hri => by
    have h1 : q3 b (r + 1) i = xor (q3 b r i) (q3 b r (i + 1)) := rfl
    have h2 : q3 b r (i + 1) = xor (q3 b r i) (q3 b (r + 1) i) := by
      rw [h1, q8]
    rw [h2, q10 hb i r (by omega), q10 hb i (r + 1) (by omega)]
    rfl

private lemma q11 {b : ℕ → Bool} {n : ℕ}
    (hb : ∀ r < n, q3 b r 0 = b r) {j : ℕ} (hj : 2 * j + 1 < n) :
    q3 b j j = false := by
  have h1 : q3 b (j + 1) j = q3 b j (j + 1) :=
    q10 hb j (j + 1) (by omega)
  have h2 : xor (q3 b j j) (q3 b j (j + 1)) = q3 b j (j + 1) := h1
  exact (q9 _ _).mp h2

private def tri (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) : ℕ → ℕ → Bool
  | r, 0 =>
    if 2 * r + 1 < n then false
    else if h : r < (n + 1) / 2 then v ⟨r, h⟩ else false
  | r, 1 =>
    if h : r < (n + 1) / 2 then v ⟨r, h⟩ else false
  | r, d + 2 => xor (tri n v r (d + 1)) (tri n v (r + 1) d)

private def q12 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) (r i : ℕ) : Bool :=
  if r ≤ i then tri n v r (i - r) else tri n v i (r - i)

private lemma q13 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool)
    (r i : ℕ) (h : r + i + 1 < n) :
    q12 n v (r + 1) i = xor (q12 n v r i) (q12 n v r (i + 1)) := by
  unfold q12
  by_cases hri : r < i
  · have h1 : r + 1 ≤ i := by omega
    have h2 : r ≤ i := by omega
    have h3 : r ≤ i + 1 := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    set d := i - (r + 1)
    have hd1 : i - r = d + 1 := by omega
    have hd2 : i + 1 - r = d + 2 := by omega
    rw [hd1, hd2, tri, q8]
  · by_cases heq : r = i
    · subst heq
      have h1 : ¬ (r + 1 ≤ r) := by omega
      have h2 : r ≤ r := le_rfl
      have h3 : r ≤ r + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel_left]
      have h0 : tri n v r 0 = false := by
        simp [tri, show 2 * r + 1 < n by omega]
      rw [h0, Bool.false_xor]
    · have hir : i < r := by omega
      have h1 : ¬ (r + 1 ≤ i) := by omega
      have h2 : ¬ (r ≤ i) := by omega
      simp only [h1, h2, ↓reduceIte]
      set d := r - (i + 1)
      have hd1 : r - i = d + 1 := by omega
      have hd2 : r + 1 - i = d + 2 := by omega
      rw [hd1, hd2, tri]
      by_cases h3 : r ≤ i + 1
      · have hri1 : r = i + 1 := by omega
        have hd0 : d = 0 := by omega
        simp [hd0, hri1]
      · simp [h3]

private def q14 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) : Fin n → Bool :=
  fun i => tri n v 0 i.val

private def q15 (n : ℕ) (b : Fin n → Bool) : Fin ((n + 1) / 2) → Bool :=
  fun j =>
    if 2 * j.val + 1 < n then q3 (q4 b) j.val (j.val + 1)
    else q3 (q4 b) j.val j.val

private lemma q16 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) :
    ∀ r i, r + i < n → q3 (q4 (q14 n v)) r i = q12 n v r i
  | 0, i, hi => by
    have hi' : i < n := by omega
    simp [q3, q4, q14, q12, hi']
  | r + 1, i, hri => by
    simp only [q3]
    rw [q16 n v r i (by omega),
        q16 n v r (i + 1) (by omega),
        ← q13 n v r i (by omega)]

private lemma q17 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) (i : Fin n) :
    q3 (q4 (q14 n v)) i.val 0 = q14 n v i := by
  rw [q16 n v i.val 0 (by omega)]
  unfold q12 q14
  by_cases h : i.val ≤ 0
  · have hi0 : i.val = 0 := by omega
    simp [hi0]
  · simp [h]

private lemma q18 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) :
    q15 n (q14 n v) = v := by
  funext j
  unfold q15
  split_ifs with h
  · rw [q16 n v j.val (j.val + 1) (by omega)]
    simp [q12, tri, j.isLt]
  · rw [q16 n v j.val j.val (by omega)]
    simp [q12, tri, h, j.isLt]

private lemma q19 {n : ℕ} {b : Fin n → Bool}
    (hb : ∀ i : Fin n, q3 (q4 b) i.val 0 = b i) :
    ∀ d r, 2 * r + d < n →
      tri n (q15 n b) r d = q3 (q4 b) r (r + d)
  | 0, r, hr => by
    have hb' : ∀ k < n, q3 (q4 b) k 0 = q4 b k := by
      intro k hk
      simpa [q4, hk] using hb ⟨k, hk⟩
    simp only [tri, Nat.add_zero]
    split_ifs with h1 h2
    · exact (q11 hb' h1).symm
    · simp [q15, h1]
    · omega
  | 1, r, hr => by
    have hr' : r < (n + 1) / 2 := by omega
    simp [tri, q15, hr', hr]
  | d + 2, r, hr => by
    simp only [tri]
    rw [q19 hb (d + 1) r (by omega),
        q19 hb d (r + 1) (by omega)]
    have hstep : q3 (q4 b) (r + 1) (r + 1 + d) =
        xor (q3 (q4 b) r (r + 1 + d))
            (q3 (q4 b) r (r + 1 + d + 1)) := rfl
    have heq1 : r + (d + 1) = r + 1 + d := by omega
    have heq2 : r + (d + 2) = r + 1 + d + 1 := by omega
    rw [heq1, heq2, hstep, q8]

private lemma q20 {n : ℕ} {b : Fin n → Bool}
    (hb : ∀ i : Fin n, q3 (q4 b) i.val 0 = b i) :
    q14 n (q15 n b) = b := by
  funext i
  unfold q14
  rw [q19 hb i.val 0 (by omega)]
  simp [q3, q4, i.isLt]

/-! ### Part 3: Position of the first `true` bit -/

private def q21 (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let r := q21 b k
    if r < k then r else if b k then k else k + 1

private lemma q22 (b : ℕ → Bool) : ∀ n, q21 b n ≤ n
  | 0 => le_rfl
  | k + 1 => by
    dsimp [q21]
    have := q22 b k
    split_ifs <;> omega

private lemma q23 (b : ℕ → Bool) :
    ∀ n, q21 b n < n → b (q21 b n) = true
  | 0, h => by omega
  | k + 1, h => by
    dsimp [q21] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact q23 b k h1
    · exact h2
    · omega

private lemma q24 (b : ℕ → Bool) :
    ∀ n {i : ℕ}, i < q21 b n → b i = false
  | 0, _, h => by simp [q21] at h
  | k + 1, i, h => by
    dsimp [q21] at h
    have hle := q22 b k
    split_ifs at h with h1 h2
    · exact q24 b k h
    · exact q24 b k (by omega)
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | rfl
      · exact q24 b k (by omega)
      · cases hbi : b i
        · rfl
        · exact False.elim (h2 hbi)

private def q25 {n : ℕ} (b : Fin n → Bool) : ℕ :=
  q21 (q4 b) n

private lemma q26 {n : ℕ} (b : Fin n → Bool) : q25 b ≤ n :=
  q22 (q4 b) n

private lemma q27 {n : ℕ} (b : Fin n → Bool) (h : q25 b < n) :
    b ⟨q25 b, h⟩ = true := by
  have h1 := q23 (q4 b) n h
  change q4 b (q25 b) = true at h1
  simp only [q4, h, ↓reduceDIte] at h1
  exact h1

private lemma q28 {n : ℕ} (b : Fin n → Bool) {i : Fin n} (hi : i.val < q25 b) :
    b i = false := by
  have := q24 (q4 b) n hi
  simpa [q4, i.isLt] using this

private lemma q29 {n : ℕ} (b : Fin n → Bool) (h : ∀ i : Fin n, b i = false) :
    q25 b = n := by
  by_contra hne
  have hlt : q25 b < n := lt_of_le_of_ne (q26 b) hne
  have ht := q27 b hlt
  have hf := h ⟨q25 b, hlt⟩
  rw [ht] at hf
  cases hf

private lemma q30 {n : ℕ} (b : Fin n → Bool) {k : ℕ} (hk : k < n)
    (ht : b ⟨k, hk⟩ = true) (hf : ∀ i : Fin n, i.val < k → b i = false) :
    q25 b = k := by
  rcases Nat.lt_trichotomy (q25 b) k with h1 | h2 | h3
  · have hlt : q25 b < n := lt_trans h1 hk
    have htrue := q27 b hlt
    have hfalse := hf ⟨q25 b, hlt⟩ h1
    rw [htrue] at hfalse
    cases hfalse
  · exact h2
  · have hfalse := q28 b (i := ⟨k, hk⟩) h3
    rw [ht] at hfalse
    cases hfalse

private def q31 (n k : ℕ) : ℕ :=
  if k < (n + 1) / 2 then
    if 2 * k + 1 < n then 2 * k + 1 else 2 * k
  else n

private def q32 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) : ℕ :=
  q31 n (q25 v)

private lemma q33 (n k : ℕ) : q31 n k ≤ n := by
  unfold q31
  split_ifs <;> omega

private lemma q34 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) :
    q32 n v ≤ n :=
  q33 n (q25 v)

private lemma q35 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) (j₀ : ℕ)
    (hv : ∀ j : Fin ((n + 1) / 2), j.val < j₀ → v j = false) :
    ∀ d r, 2 * r + d < q31 n j₀ → tri n v r d = false
  | 0, r, hr => by
    unfold q31 at hr
    simp only [tri]
    split_ifs with h1 h2
    · rfl
    · apply hv ⟨r, h2⟩
      dsimp only
      split_ifs at hr <;> omega
    · rfl
  | 1, r, hr => by
    unfold q31 at hr
    simp only [tri]
    split_ifs with h1
    · apply hv ⟨r, h1⟩
      dsimp only
      split_ifs at hr <;> omega
    · rfl
  | d + 2, r, hr => by
    simp only [tri]
    rw [q35 n v j₀ hv (d + 1) r (by omega),
        q35 n v j₀ hv d (r + 1) (by omega)]
    rfl

private lemma q36 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool)
    (j₀ : Fin ((n + 1) / 2))
    (hv : ∀ j : Fin ((n + 1) / 2), j.val < j₀.val → v j = false) :
    ∀ d r, 2 * r + d = q31 n j₀.val → tri n v r d = v j₀
  | 0, r, hr => by
    unfold q31 at hr
    simp only [j₀.isLt, ↓reduceIte] at hr
    split_ifs at hr with hodd
    · omega
    · have hrj : r = j₀.val := by omega
      subst hrj
      simp [tri, hodd, j₀.isLt]
  | 1, r, hr => by
    unfold q31 at hr
    simp only [j₀.isLt, ↓reduceIte] at hr
    split_ifs at hr with hodd
    · have hrj : r = j₀.val := by omega
      subst hrj
      simp [tri, j₀.isLt]
    · omega
  | d + 2, r, hr => by
    simp only [tri]
    rw [q35 n v j₀.val hv (d + 1) r (by omega),
        q36 n v j₀ hv d (r + 1) (by omega)]
    exact Bool.false_xor _

private lemma q37 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool) :
    q25 (q14 n v) = q32 n v := by
  unfold q32
  by_cases h : q25 v < (n + 1) / 2
  · let j₀ : Fin ((n + 1) / 2) := ⟨q25 v, h⟩
    have hv : ∀ j : Fin ((n + 1) / 2), j.val < j₀.val → v j = false :=
      fun j hj => q28 v hj
    have hklt : q31 n j₀.val < n := by
      unfold q31
      simp only [j₀, h, ↓reduceIte]
      split_ifs <;> omega
    apply q30 (q14 n v) hklt
    · unfold q14
      rw [q36 n v j₀ hv (q31 n j₀.val) 0 (by omega)]
      exact q27 v h
    · intro i hi
      unfold q14
      exact q35 n v j₀.val hv i.val 0 (by omega)
  · have hEq : q25 v = (n + 1) / 2 := by
      have := q26 v
      omega
    have hv : ∀ j : Fin ((n + 1) / 2), j.val < q25 v → v j = false :=
      fun j hj => q28 v hj
    have hdiag : q31 n (q25 v) = n := by
      unfold q31
      simp [h]
    rw [hdiag]
    apply q29
    intro i
    unfold q14
    exact q35 n v (q25 v) hv i.val 0 (by rw [hdiag]; omega)

/-! ### Part 4: Ternary triangle barrier — no `2` may appear after the first `1` -/

private lemma q38 {w : ℕ → ℕ} {k : ℕ}
    (hw : ∀ i < k, w i = 0 ∨ w i = 2) :
    ∀ r i, i + r < k → entry w r i = 0 ∨ entry w r i = 2
  | 0, i, hi => hw i (by omega)
  | r + 1, i, hri => by
    simp only [entry]
    have h1 := q38 hw r i (by omega)
    have h2 := q38 hw r (i + 1) (by omega)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h1, h2, Nat.dist]

private lemma q39 {w : ℕ → ℕ} {k : ℕ}
    (hw : ∀ i < k, w i = 0 ∨ w i = 2) (hwk : w k = 1) :
    ∀ r, r ≤ k → entry w r (k - r) = 1
  | 0, _ => by simpa [entry] using hwk
  | r + 1, hr => by
    simp only [entry]
    have hidx : k - (r + 1) + 1 = k - r := by omega
    rw [hidx, q39 hw hwk r (by omega)]
    have hev := q38 hw r (k - (r + 1)) (by omega)
    rcases hev with hev | hev <;> simp [hev, Nat.dist]

private lemma q40 {w : ℕ → ℕ} {k j : ℕ}
    (hw : ∀ i < k, w i = 0 ∨ w i = 2) (hwk : w k = 1)
    (hmid : ∀ i, k ≤ i → i < j → w i ≤ 1) :
    ∀ r i, k ≤ i + r → i + r < j → entry w r i ≤ 1
  | 0, i, h1, h2 => hmid i (by omega) (by omega)
  | r + 1, i, h1, h2 => by
    by_cases hEq : i + (r + 1) = k
    · have hi : i = k - (r + 1) := by omega
      rw [hi, q39 hw hwk (r + 1) (by omega)]
    · simp only [entry]
      have ha := q40 hw hwk hmid r i (by omega) (by omega)
      have hb := q40 hw hwk hmid r (i + 1) (by omega) (by omega)
      unfold Nat.dist
      omega

private lemma q41 {w : ℕ → ℕ} {s : ℕ}
    (hs : ∀ r, r ≤ s → entry w r (s - r) = 0) :
    ∀ d, d ≤ s → ∀ r i, i + r = s - d → entry w r i = 0
  | 0, _, r, i, hri => by
    have hi : i = s - r := by omega
    rw [hi]
    exact hs r (by omega)
  | d + 1, hd, r, i, hri => by
    have h1 := q41 hs d (by omega) r (i + 1) (by omega)
    have h2 := q41 hs d (by omega) (r + 1) i (by omega)
    simp only [entry, h1] at h2
    unfold Nat.dist at h2
    omega

private lemma q42 {w : ℕ → ℕ} {j : ℕ}
    (hwj : w j ≤ 2) (hleft : ∀ r, r < j → entry w r (j - 1 - r) ≤ 1) :
    ∀ r, r ≤ j → entry w r (j - r) ≤ 2
  | 0, _ => by simpa [entry] using hwj
  | r + 1, hr => by
    simp only [entry]
    have hidx1 : j - (r + 1) = j - 1 - r := by omega
    have hidx2 : j - (r + 1) + 1 = j - r := by omega
    rw [hidx2, hidx1]
    have ha := hleft r (by omega)
    have hb := q42 hwj hleft r (by omega)
    unfold Nat.dist
    omega

private lemma q43 {w : ℕ → ℕ} {j r₀ : ℕ}
    (hleft : ∀ r, r < j → entry w r (j - 1 - r) ≤ 1)
    (hle2 : ∀ r, r ≤ j → entry w r (j - r) ≤ 2)
    (hr0 : r₀ < j) (hone : entry w r₀ (j - 1 - r₀) = 1) :
    ∀ r, r₀ + 1 ≤ r → r ≤ j → entry w r (j - r) ≤ 1
  | 0, h1, _ => by omega
  | r + 1, h1, h2 => by
    simp only [entry]
    have hidx1 : j - (r + 1) = j - 1 - r := by omega
    have hidx2 : j - (r + 1) + 1 = j - r := by omega
    rw [hidx2, hidx1]
    by_cases heq : r = r₀
    · subst heq
      rw [hone]
      have hb := hle2 r (by omega)
      unfold Nat.dist
      omega
    · have ha := hleft r (by omega)
      have hb := q43 hleft hle2 hr0 hone r (by omega) (by omega)
      unfold Nat.dist
      omega

private lemma q44 {n k : ℕ} {w : Fin n → Fin 3}
    (hfix : ∀ i : Fin n, entry (extend w) i.val 0 = (w i).val)
    (hk : k < n)
    (hpre : ∀ i < k, extend w i = 0 ∨ extend w i = 2)
    (hwk : extend w k = 1) :
    ∀ j, j < n → k ≤ j → extend w j ≤ 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjn hkj
    by_cases hEq : j = k
    · subst hEq; omega
    · have hkj' : k < j := by omega
      have hmid : ∀ i, k ≤ i → i < j → extend w i ≤ 1 :=
        fun i h1 h2 => ih i h2 (by omega) h1
      by_contra hgt
      have hwj_lt : extend w j < 3 := by
        simp [extend, hjn]
      have hwj2 : extend w j = 2 := by omega
      have hleft : ∀ r, r < j → entry (extend w) r (j - 1 - r) ≤ 1 := fun r hr =>
        q40 hpre hwk hmid r (j - 1 - r) (by omega) (by omega)
      have hex : ∃ r, r < j ∧ entry (extend w) r (j - 1 - r) = 1 := by
        by_contra hall
        have hall0 : ∀ r, r ≤ j - 1 → entry (extend w) r (j - 1 - r) = 0 := by
          intro r hr
          have hle := hleft r (by omega)
          have hne : entry (extend w) r (j - 1 - r) ≠ 1 := fun h1 => hall ⟨r, by omega, h1⟩
          omega
        have hk0 := q41 hall0 (j - 1 - k) (by omega) 0 k (by omega)
        simp only [entry] at hk0
        omega
      rcases hex with ⟨r₀, hr0, hone⟩
      have hle2 := q42 (by omega : extend w j ≤ 2) hleft
      have hcr := q43 hleft hle2 hr0 hone j (by omega) le_rfl
      simp only [Nat.sub_self] at hcr
      have hfixj : entry (extend w) j 0 = extend w j := by
        simpa [extend, hjn] using hfix ⟨j, hjn⟩
      omega

/-! ### Part 5: Bijection with the diagonal parameter space `q45 n` -/

private abbrev q45 (n : ℕ) :=
  Σ v : Fin ((n + 1) / 2) → Bool, Fin ((q32 n v + 1) / 2) → Bool

private def q46 (n : ℕ) (w : Fin n → Fin 3) : q45 n :=
  let m : Fin n → Bool := fun i => (w i).val % 2 == 1
  let v := q15 n m
  let k := q32 n v
  let p : Fin k → Bool :=
    fun i => (w ⟨i.val, lt_of_lt_of_le i.isLt (q34 n v)⟩).val == 2
  ⟨v, q15 k p⟩

private def q47 (n : ℕ) (x : q45 n) : Fin n → Fin 3 :=
  let m := q14 n x.1
  let k := q32 n x.1
  let p := q14 k x.2
  fun i =>
    if h : i.val < k then
      if p ⟨i.val, h⟩ then ⟨2, by omega⟩ else ⟨0, by omega⟩
    else
      if m i then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma q48 (n : ℕ) (x : q45 n) (i : Fin n) (h : i.val < q32 n x.1) :
    (q47 n x i).val = 2 * (q14 (q32 n x.1) x.2 ⟨i.val, h⟩).toNat := by
  unfold q47
  simp only [h, ↓reduceDIte]
  cases q14 (q32 n x.1) x.2 ⟨i.val, h⟩ <;> rfl

private lemma q49 (n : ℕ) (x : q45 n) (i : Fin n) (h : ¬ i.val < q32 n x.1) :
    (q47 n x i).val = (q14 n x.1 i).toNat := by
  unfold q47
  simp only [h, ↓reduceDIte]
  cases q14 n x.1 i <;> rfl

private lemma q50 (n : ℕ) (x : q45 n) :
    (fun i : Fin n => ((q47 n x i).val % 2 == 1)) = q14 n x.1 := by
  funext i
  by_cases h1 : i.val < q32 n x.1
  · rw [q48 n x i h1]
    have hfalse : q14 n x.1 i = false := by
      apply q28 (q14 n x.1)
      rw [q37]
      exact h1
    rw [hfalse]
    cases q14 (q32 n x.1) x.2 ⟨i.val, h1⟩ <;> rfl
  · rw [q49 n x i h1]
    cases q14 n x.1 i <;> rfl

private lemma q51 (n : ℕ) (x : q45 n) :
    ∀ i : Fin n, entry (extend (q47 n x)) i.val 0 = (q47 n x i).val := by
  let m := q14 n x.1
  let k := q32 n x.1
  let p := q14 k x.2
  let w := q47 n x
  have hkm : q25 m = k := q37 n x.1
  have hpar_all : (fun j => extend w j % 2 == 1) = q4 m := by
    funext j
    by_cases hj : j < n
    · have hpi := congrFun (q50 n x) ⟨j, hj⟩
      simpa [extend, q4, hj, w, m] using hpi
    · simp [extend, q4, hj]
  intro i
  by_cases hi : i.val < k
  · have hcongr : entry (extend w) i.val 0 =
        entry (fun j => 2 * (q4 p j).toNat) i.val 0 := by
      apply q1
      intro j _ hj2
      have hjk : j < k := by omega
      have hjn : j < n := lt_of_lt_of_le hjk (q34 n x.1)
      simp only [extend, q4, hjn, hjk, ↓reduceDIte]
      exact q48 n x ⟨j, hjn⟩ hjk
    rw [hcongr, q2, q7]
    have hpfix : q3 (q4 p) i.val 0 = p ⟨i.val, hi⟩ :=
      q17 k x.2 ⟨i.val, hi⟩
    rw [hpfix, q48 n x i hi]
  · have hkn : k < n := by omega
    have hpre : ∀ j < k, extend w j = 0 ∨ extend w j = 2 := by
      intro j hj
      have hjn : j < n := lt_of_lt_of_le hj (q34 n x.1)
      simp only [extend, hjn, ↓reduceDIte]
      rw [q48 n x ⟨j, hjn⟩ hj]
      cases p ⟨j, hj⟩ <;> simp
    have hmk : m ⟨k, hkn⟩ = true := by
      have := q27 m (by omega)
      simpa [hkm] using this
    have hwk : extend w k = 1 := by
      simp only [extend, hkn, ↓reduceDIte]
      rw [q49 n x ⟨k, hkn⟩ (by dsimp only; omega)]
      change (m ⟨k, hkn⟩).toNat = 1
      rw [hmk]
      rfl
    have hmid : ∀ j, k ≤ j → j < n → extend w j ≤ 1 := by
      intro j h1 h2
      simp only [extend, h2, ↓reduceDIte]
      rw [q49 n x ⟨j, h2⟩ (by dsimp only; omega)]
      cases q14 n x.1 ⟨j, h2⟩ <;> simp
    have hle1 : entry (extend w) i.val 0 ≤ 1 :=
      q40 hpre hwk hmid i.val 0 (by omega) (by omega)
    have hmod : (entry (extend w) i.val 0 % 2 == 1) = m i := by
      rw [q6, hpar_all]
      exact q17 n x.1 i
    rw [q49 n x i hi]
    change entry (extend w) i.val 0 = (m i).toNat
    cases hmi : m i <;> rw [hmi] at hmod
    · simp only [beq_eq_false_iff_ne, ne_eq] at hmod
      simp only [Bool.toNat_false]
      omega
    · simp only [beq_iff_eq] at hmod
      simp only [Bool.toNat_true]
      omega

private lemma q52 (n : ℕ) (v : Fin ((n + 1) / 2) → Bool)
    (u : Fin ((q32 n v + 1) / 2) → Bool)
    (v' : Fin ((n + 1) / 2) → Bool) (hv : v' = v) :
    (⟨v', q15 (q32 n v')
      (fun i => (q47 n ⟨v, u⟩ ⟨i.val, lt_of_lt_of_le i.isLt (q34 n v')⟩).val == 2)⟩ : q45 n) =
    ⟨v, u⟩ := by
  subst hv
  congr 1
  have hp : (fun i : Fin (q32 n v') =>
      (q47 n ⟨v', u⟩ ⟨i.val, lt_of_lt_of_le i.isLt (q34 n v')⟩).val == 2) =
      q14 (q32 n v') u := by
    funext i
    rw [q48 n ⟨v', u⟩ ⟨i.val, lt_of_lt_of_le i.isLt (q34 n v')⟩ i.isLt]
    cases q14 (q32 n v') u i <;> rfl
  rw [hp, q18]

private lemma q53 (n : ℕ) (x : q45 n) :
    q46 n (q47 n x) = x := by
  rcases x with ⟨v, u⟩
  exact q52 n v u _ (by rw [q50 n ⟨v, u⟩, q18])

private lemma q54 {n : ℕ} {w : Fin n → Fin 3}
    (hfix : ∀ i : Fin n, entry (extend w) i.val 0 = (w i).val) :
    q47 n (q46 n w) = w := by
  let m : Fin n → Bool := fun i => (w i).val % 2 == 1
  have hm_all : (fun j => extend w j % 2 == 1) = q4 m := by
    funext j
    by_cases hj : j < n
    · simp [extend, q4, hj, m]
    · simp [extend, q4, hj]
  have hm_fix : ∀ i : Fin n, q3 (q4 m) i.val 0 = m i := by
    intro i
    rw [← hm_all, ← q6, hfix i]
  let v := q15 n m
  have hwm : q14 n v = m := q20 hm_fix
  let k := q32 n v
  have hkm : k = q25 m := by
    show q32 n v = q25 m
    rw [← q37 n v, hwm]
  let p : Fin k → Bool :=
    fun i => (w ⟨i.val, lt_of_lt_of_le i.isLt (q34 n v)⟩).val == 2
  have hpre_even : ∀ j < k, extend w j = 0 ∨ extend w j = 2 := by
    intro j hj
    have hjn : j < n := lt_of_lt_of_le hj (q34 n v)
    have hmj : m ⟨j, hjn⟩ = false := q28 m (by rw [← hkm]; exact hj)
    have hlt3 : (w ⟨j, hjn⟩).val < 3 := (w ⟨j, hjn⟩).isLt
    simp only [extend, hjn, ↓reduceDIte]
    simp only [m, beq_eq_false_iff_ne, ne_eq] at hmj
    omega
  have hp_fix : ∀ i : Fin k, q3 (q4 p) i.val 0 = p i := by
    intro i
    have hin : i.val < n := lt_of_lt_of_le i.isLt (q34 n v)
    have hcongr : entry (extend w) i.val 0 =
        entry (fun j => 2 * (q4 p j).toNat) i.val 0 := by
      apply q1
      intro j _ hj2
      have hjk : j < k := by omega
      have hjn : j < n := lt_of_lt_of_le hjk (q34 n v)
      have hev := hpre_even j hjk
      simp only [extend, q4, hjn, hjk, ↓reduceDIte, p] at hev ⊢
      rcases hev with h0 | h0 <;> simp [h0]
    rw [q2, q7] at hcongr
    have hfixi := hfix ⟨i.val, hin⟩
    have hevi := hpre_even i.val i.isLt
    simp only [extend, hin, ↓reduceDIte] at hevi
    rw [hfixi] at hcongr
    rcases hevi with h0 | h2
    · rw [h0] at hcongr
      have hpi : p i = false := by simp [p, h0]
      rw [hpi]
      cases hb : q3 (q4 p) i.val 0
      · rfl
      · rw [hb] at hcongr
        simp at hcongr
    · rw [h2] at hcongr
      have hpi : p i = true := by simp [p, h2]
      rw [hpi]
      cases hb : q3 (q4 p) i.val 0
      · rw [hb] at hcongr
        simp at hcongr
      · rfl
  have hwp : q14 k (q15 k p) = p := q20 hp_fix
  have htail_le1 : ∀ i : Fin n, k ≤ i.val → (w i).val ≤ 1 := by
    intro i hi
    have hkn : k < n := by omega
    have hmk : m ⟨k, hkn⟩ = true := by
      have := q27 m (by rw [← hkm]; exact hkn)
      simpa [← hkm] using this
    have hwk : extend w k = 1 := by
      have hlt3 : (w ⟨k, hkn⟩).val < 3 := (w ⟨k, hkn⟩).isLt
      simp only [extend, hkn, ↓reduceDIte]
      simp only [m, beq_iff_eq] at hmk
      omega
    have := q44 hfix hkn hpre_even hwk i.val i.isLt hi
    simpa [extend, i.isLt] using this
  funext i
  apply Fin.ext
  by_cases hi : i.val < k
  · rw [q48 n (q46 n w) i hi]
    change 2 * (q14 k (q15 k p) ⟨i.val, hi⟩).toNat = (w i).val
    rw [hwp]
    have hev := hpre_even i.val hi
    simp only [extend, i.isLt, ↓reduceDIte] at hev
    rcases hev with h0 | h2
    · have hpi : p ⟨i.val, hi⟩ = false := by simp [p, h0]
      rw [hpi, h0]
      rfl
    · have hpi : p ⟨i.val, hi⟩ = true := by simp [p, h2]
      rw [hpi, h2]
      rfl
  · rw [q49 n (q46 n w) i hi]
    change (q14 n v i).toNat = (w i).val
    rw [hwm]
    have hle := htail_le1 i (by omega)
    cases hmi : m i
    · simp only [m, beq_eq_false_iff_ne, ne_eq] at hmi
      simp only [Bool.toNat_false]
      omega
    · simp only [m, beq_iff_eq] at hmi
      simp only [Bool.toNat_true]
      omega

private lemma q55 (n : ℕ) :
    fixedCount n = Fintype.card (q45 n) := by
  unfold fixedCount
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun w _ => q46 n w) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rw [← q54 h1, ← q54 h2, heq]
  · intro x _
    exact ⟨q47 n x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q51 n x⟩,
      q53 n x⟩

/-! ### Part 6: Exact enumeration of `q45 n` -/

private def q56 {M : ℕ} (b : Bool) (t : Fin M → Bool) : Fin (M + 1) → Bool :=
  Fin.cases b t

private def q57 (M : ℕ) : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) where
  toFun p := q56 p.1 p.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv p := by
    rcases p with ⟨b, t⟩
    apply Prod.ext
    · rfl
    · funext i
      rfl
  right_inv v := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl

private lemma q58 {M : ℕ} (t : Fin M → Bool) :
    q25 (q56 true t) = 0 := by
  apply q30 (q56 true t) (Nat.zero_lt_succ M)
  · rfl
  · intro i hi
    omega

private lemma q59 {M : ℕ} (t : Fin M → Bool) :
    q25 (q56 false t) = q25 t + 1 := by
  by_cases h : q25 t < M
  · apply q30 (q56 false t) (Nat.succ_lt_succ h)
    · exact q27 t h
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro _
        rfl
      · intro j hj
        exact q28 t (Nat.lt_of_succ_lt_succ hj)
  · have hEq : q25 t = M := by
      have := q26 t
      omega
    rw [hEq]
    apply q29
    intro i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      exact q28 t (by rw [hEq]; exact j.isLt)

private lemma q60 :
    ∀ (M : ℕ) (f : ℕ → ℕ),
      ∑ v : Fin M → Bool, f (q25 v) =
        f M + ∑ j : Fin M, 2 ^ (M - 1 - j.val) * f j.val
  | 0, f => by
    have h0 : ∀ v : Fin 0 → Bool, q25 v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (q26 v)
    simp [h0]
  | M + 1, f => by
    rw [← Equiv.sum_comp (q57 M)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, q57, Equiv.coe_fn_mk,
      q58, q59]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul]
    rw [q60 M (fun k => f (k + 1))]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero,
      Nat.sub_add_eq]
    have hsub : ∀ j : Fin M, M - 1 - j.val = M - j.val - 1 := fun j => by omega
    simp_rw [hsub]
    omega

private lemma q61 (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (q45 n) = (n + 2) * 2 ^ ((n - 1) / 2) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum := q60 ((n + 1) / 2) (fun k => 2 ^ ((q31 n k + 1) / 2))
  change ∑ v : Fin ((n + 1) / 2) → Bool, 2 ^ ((q31 n (q25 v) + 1) / 2) = _
  rw [hsum]
  rcases Nat.even_or_odd n with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq1 : 1 ≤ q := by omega
    have hM : (n + 1) / 2 = q := by omega
    have hhalf : (n - 1) / 2 = q - 1 := by omega
    rw [hM, hhalf]
    have hlast : q31 n q = n := by
      unfold q31
      simp [hM]
    rw [hlast, hM]
    have hterm : ∀ j : Fin q,
        2 ^ (q - 1 - j.val) * 2 ^ ((q31 n j.val + 1) / 2) = 2 ^ q := by
      intro j
      have hidx : q31 n j.val = 2 * j.val + 1 := by
        unfold q31
        have h1 : j.val < (n + 1) / 2 := by omega
        have h2 : 2 * j.val + 1 < n := by omega
        simp [h1, h2]
      rw [hidx]
      have hdiv : (2 * j.val + 1 + 1) / 2 = j.val + 1 := by omega
      rw [hdiv, ← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow]
    have hn2 : n + 2 = 2 * (q + 1) := by omega
    rw [hn2]
    calc 2 * 2 ^ (q - 1) + q * (2 * 2 ^ (q - 1))
        = (2 + q * 2) * 2 ^ (q - 1) := by simp only [add_mul, mul_assoc]
      _ = 2 * (q + 1) * 2 ^ (q - 1) := by congr 1; omega
  · have hM : (n + 1) / 2 = q + 1 := by omega
    have hhalf : (n - 1) / 2 = q := by omega
    rw [hM, hhalf]
    have hlast : q31 n (q + 1) = n := by
      unfold q31
      simp [hM]
    rw [hlast, hM, Fin.sum_univ_castSucc]
    have hterm : ∀ j : Fin q,
        2 ^ (q + 1 - 1 - j.castSucc.val) *
          2 ^ ((q31 n j.castSucc.val + 1) / 2) = 2 ^ (q + 1) := by
      intro j
      have hidx : q31 n j.castSucc.val = 2 * j.val + 1 := by
        unfold q31
        have h1 : j.val < (n + 1) / 2 := by omega
        have h2 : 2 * j.val + 1 < n := by omega
        simp [h1, h2]
      rw [hidx]
      have hdiv : (2 * j.val + 1 + 1) / 2 = j.val + 1 := by omega
      rw [hdiv, ← pow_add]
      congr 1
      simp only [Fin.val_castSucc]
      omega
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hfinlast : q31 n (Fin.last q).val = 2 * q := by
      unfold q31
      simp only [Fin.val_last, hM, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
      have hnot : ¬ (2 * q + 1 < n) := by omega
      simp [hnot]
    rw [hfinlast]
    have hdivlast : (2 * q + 1) / 2 = q := by omega
    have hsublast : q + 1 - 1 - (Fin.last q).val = 0 := by simp
    rw [hdivlast, hsublast, pow_zero, one_mul]
    have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ']
    rw [hpow]
    have hn2 : n + 2 = 2 * q + 3 := by omega
    rw [hn2]
    calc 2 * 2 ^ q + (q * (2 * 2 ^ q) + 2 ^ q)
        = (2 + (q * 2 + 1)) * 2 ^ q := by simp only [add_mul, mul_assoc, one_mul]
      _ = (2 * q + 3) * 2 ^ q := by congr 1; omega

end OMA.S_oeis_a092434_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a092434.main := by
  intro n hn
  rw [OMA.S_oeis_a092434_Proof.q55 n,
      OMA.S_oeis_a092434_Proof.q61 n hn]
