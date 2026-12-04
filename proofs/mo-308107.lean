import OMAStatements.S_mo_308107

/-!
Stirling permutation descent polynomials, the corresponding diagonal polynomial for
`Nat.stirlingSecond (n + k) n`, its generating function, and its evaluation at `-1`
in terms of Dirichlet eta values at nonpositive integers.

The proof decomposes into four parts:
1. Inserting the maximum pair `(k, k)` into a Stirling permutation of order `k` yields the
   second-order Eulerian recurrence for `descentPolynomial k`.
2. Expanding `diagonalPolynomial k` at natural numbers `n` expresses it as a linear
   combination of binomial coefficients `C(n + 2k - d, 2k)` matching the Stirling
   recurrence `S(n + k, n)`.
3. Summing the negative binomial series `∑ C(r + 2k, 2k) t^r = (1 - t)^(-2k - 1)` yields
   the rational generating function `descentPolynomial(k)(t) / (1 - t)^(2k + 1)` for `|t| < 1`.
4. Comparing the generating function with the power series `∑ n^j t^n` as `t → -1⁺` and
   relating the limit to `(1 - 2^(j + 1)) * B'_{j + 1} / (j + 1)` via the Bernoulli
   exponential generating function proves the Dirichlet eta formula at `t = -1`.
-/

namespace MO308107Proof

open OMA.S_mo_308107
open scoped BigOperators

/-! ### Section 1: Stirling Permutations and the Second-Order Eulerian Recurrence -/

lemma descentPolynomial_one : descentPolynomial 1 = Polynomial.X := by
  classical
  unfold descentPolynomial
  have hfilter : (Finset.univ.filter (IsStirlingPermutation (k := 1))) = {fun _ => 0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      funext i
      exact Subsingleton.elim _ _
    · intro hw
      subst hw
      refine ⟨fun x => ?_, fun i j l hij hjl _ => ?_⟩
      · have hx : x = (0 : Fin 1) := Subsingleton.elim _ _
        rw [hx]
        decide
      · exfalso
        have hij' : i.val < j.val := hij
        have hjl' : j.val < l.val := hjl
        have hi := i.isLt
        have hl := l.isLt
        omega
  rw [hfilter, Finset.sum_singleton]
  have hdesc : descents (fun _ : Fin (2 * 1) => (0 : Fin 1)) = 1 := by
    unfold descents
    simp
  rw [hdesc, pow_one]

/-- Map an index in `Fin (2 * k)` past the two-element slot `(p, p + 1)` in `Fin (2 * (k + 1))`. -/
def shiftIdx {k : ℕ} (p : Fin (2 * k + 1)) (j : Fin (2 * k)) : Fin (2 * (k + 1)) :=
  if _ : j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩

lemma shiftIdx_lt_p {k : ℕ} (p : Fin (2 * k + 1)) (j : Fin (2 * k)) (h : j.val < p.val) :
    (shiftIdx p j).val = j.val := by
  simp [shiftIdx, h]

lemma shiftIdx_ge_p {k : ℕ} (p : Fin (2 * k + 1)) (j : Fin (2 * k)) (h : p.val ≤ j.val) :
    (shiftIdx p j).val = j.val + 2 := by
  simp [shiftIdx, Nat.not_lt.mpr h]

lemma strictMono_shiftIdx {k : ℕ} (p : Fin (2 * k + 1)) : StrictMono (shiftIdx p) := by
  intro j₁ j₂ hj
  change (shiftIdx p j₁).val < (shiftIdx p j₂).val
  have hj' : j₁.val < j₂.val := hj
  by_cases h1 : j₁.val < p.val <;> by_cases h2 : j₂.val < p.val
  · rw [shiftIdx_lt_p p j₁ h1, shiftIdx_lt_p p j₂ h2]; exact hj'
  · rw [shiftIdx_lt_p p j₁ h1, shiftIdx_ge_p p j₂ (Nat.not_lt.mp h2)]; omega
  · exfalso; omega
  · rw [shiftIdx_ge_p p j₁ (Nat.not_lt.mp h1), shiftIdx_ge_p p j₂ (Nat.not_lt.mp h2)]; omega

lemma shiftIdx_ne_p {k : ℕ} (p : Fin (2 * k + 1)) (j : Fin (2 * k)) :
    (shiftIdx p j).val ≠ p.val := by
  by_cases h : j.val < p.val
  · rw [shiftIdx_lt_p p j h]; omega
  · rw [shiftIdx_ge_p p j (Nat.not_lt.mp h)]; omega

lemma shiftIdx_ne_p_add_one {k : ℕ} (p : Fin (2 * k + 1)) (j : Fin (2 * k)) :
    (shiftIdx p j).val ≠ p.val + 1 := by
  by_cases h : j.val < p.val
  · rw [shiftIdx_lt_p p j h]; omega
  · rw [shiftIdx_ge_p p j (Nat.not_lt.mp h)]; omega

lemma exists_shiftIdx_of_ne {k : ℕ} (p : Fin (2 * k + 1)) (i : Fin (2 * (k + 1)))
    (hp0 : i.val ≠ p.val) (hp1 : i.val ≠ p.val + 1) :
    ∃ j : Fin (2 * k), shiftIdx p j = i := by
  by_cases h : i.val < p.val
  · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
    rw [shiftIdx_lt_p p _ h]
  · have hge : p.val + 2 ≤ i.val := by omega
    refine ⟨⟨i.val - 2, by omega⟩, Fin.ext ?_⟩
    rw [shiftIdx_ge_p p _ (by dsimp; omega)]
    dsimp; omega

/-- Insert the pair `(Fin.last k, Fin.last k)` at position `p` into `w'`. -/
def insertPair {k : ℕ} (w' : Fin (2 * k) → Fin k) (p : Fin (2 * k + 1)) :
    Fin (2 * (k + 1)) → Fin (k + 1) :=
  fun i =>
    if _ : i.val < p.val then (w' ⟨i.val, by omega⟩).castSucc
    else if _ : i.val < p.val + 2 then Fin.last k
    else (w' ⟨i.val - 2, by have := i.isLt; omega⟩).castSucc

lemma insertPair_shiftIdx {k : ℕ} (w' : Fin (2 * k) → Fin k) (p : Fin (2 * k + 1))
    (j : Fin (2 * k)) :
    insertPair w' p (shiftIdx p j) = (w' j).castSucc := by
  by_cases h : j.val < p.val
  · have hlt : (shiftIdx p j).val < p.val := by rw [shiftIdx_lt_p p j h]; exact h
    unfold insertPair
    rw [dif_pos hlt]
    congr 1
    apply congrArg w'
    exact Fin.ext (shiftIdx_lt_p p j h)
  · have hge : p.val ≤ j.val := Nat.not_lt.mp h
    have hn1 : ¬ (shiftIdx p j).val < p.val := by rw [shiftIdx_ge_p p j hge]; omega
    have hn2 : ¬ (shiftIdx p j).val < p.val + 2 := by rw [shiftIdx_ge_p p j hge]; omega
    unfold insertPair
    rw [dif_neg hn1, dif_neg hn2]
    congr 1
    apply congrArg w'
    refine Fin.ext ?_
    change (shiftIdx p j).val - 2 = j.val
    rw [shiftIdx_ge_p p j hge]
    omega

lemma insertPair_eq_last_iff {k : ℕ} (w' : Fin (2 * k) → Fin k) (p : Fin (2 * k + 1))
    (i : Fin (2 * (k + 1))) :
    insertPair w' p i = Fin.last k ↔ i.val = p.val ∨ i.val = p.val + 1 := by
  unfold insertPair
  split_ifs with h1 h2
  · have hne : (w' ⟨i.val, by omega⟩).castSucc ≠ Fin.last k := Fin.castSucc_ne_last _
    simp [hne]; omega
  · simp; omega
  · have hne : (w' ⟨i.val - 2, by have := i.isLt; omega⟩).castSucc ≠ Fin.last k :=
      Fin.castSucc_ne_last _
    simp [hne]; omega

lemma insertPair_isStirling {k : ℕ} {w' : Fin (2 * k) → Fin k} (hw' : IsStirlingPermutation w')
    (p : Fin (2 * k + 1)) :
    IsStirlingPermutation (insertPair w' p) := by
  refine ⟨fun x => ?_, fun i j l hij hjl hil => ?_⟩
  · refine Fin.lastCases ?_ (fun y => ?_) x
    · have hset : (Finset.univ.filter fun i => insertPair w' p i = Fin.last k) =
          {⟨p.val, by omega⟩, ⟨p.val + 1, by omega⟩} := by
        ext i
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, insertPair_eq_last_iff]
        simp [Fin.ext_iff]
      rw [hset, Finset.card_pair]
      simp [Fin.ext_iff]
    · conv_rhs => rw [← hw'.1 y]
      symm
      refine Finset.card_bij (fun j _ => shiftIdx p j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [insertPair_shiftIdx, hj]
      · intro j₁ _ j₂ _ h
        exact (strictMono_shiftIdx p).injective h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hne : insertPair w' p i ≠ Fin.last k := by
          rw [hi]
          exact Fin.castSucc_ne_last y
        rw [ne_eq, insertPair_eq_last_iff, not_or] at hne
        obtain ⟨j, rfl⟩ := exists_shiftIdx_of_ne p i hne.1 hne.2
        refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [insertPair_shiftIdx] at hi
        exact Fin.castSucc_injective k hi
  · by_cases hi_last : insertPair w' p i = Fin.last k
    · have hl_last : insertPair w' p l = Fin.last k := by rw [← hil, hi_last]
      rw [insertPair_eq_last_iff] at hi_last hl_last
      exfalso
      have hij' : i.val < j.val := hij
      have hjl' : j.val < l.val := hjl
      omega
    · have hl_last : insertPair w' p l ≠ Fin.last k := by rw [← hil]; exact hi_last
      rw [insertPair_eq_last_iff] at hi_last
      rw [ne_eq, insertPair_eq_last_iff] at hl_last
      rw [not_or] at hi_last hl_last
      obtain ⟨i', rfl⟩ := exists_shiftIdx_of_ne p i hi_last.1 hi_last.2
      obtain ⟨l', rfl⟩ := exists_shiftIdx_of_ne p l hl_last.1 hl_last.2
      rw [insertPair_shiftIdx, insertPair_shiftIdx] at hil
      have hw'_il : w' i' = w' l' := Fin.castSucc_injective k hil
      by_cases hj_last : insertPair w' p j = Fin.last k
      · rw [insertPair_shiftIdx, hj_last]
        exact Fin.castSucc_lt_last _
      · rw [insertPair_eq_last_iff] at hj_last
        rw [not_or] at hj_last
        obtain ⟨j', rfl⟩ := exists_shiftIdx_of_ne p j hj_last.1 hj_last.2
        rw [insertPair_shiftIdx, insertPair_shiftIdx]
        have hi'j' : i' < j' := (strictMono_shiftIdx p).lt_iff_lt.mp hij
        have hj'l' : j' < l' := (strictMono_shiftIdx p).lt_iff_lt.mp hjl
        exact Fin.castSucc_lt_castSucc_iff.mpr (hw'.2 i' j' l' hi'j' hj'l' hw'_il)

lemma insertPair_injective {k : ℕ} {w₁ w₂ : Fin (2 * k) → Fin k} {p₁ p₂ : Fin (2 * k + 1)}
    (h : insertPair w₁ p₁ = insertPair w₂ p₂) : w₁ = w₂ ∧ p₁ = p₂ := by
  have hp : p₁ = p₂ := by
    have h1 : insertPair w₁ p₁ ⟨p₁.val, by omega⟩ = Fin.last k :=
      (insertPair_eq_last_iff w₁ p₁ _).mpr (Or.inl rfl)
    have h2 : insertPair w₂ p₂ ⟨p₁.val, by omega⟩ = Fin.last k := by rw [← h]; exact h1
    rw [insertPair_eq_last_iff] at h2
    have h1' : insertPair w₁ p₁ ⟨p₁.val + 1, by omega⟩ = Fin.last k :=
      (insertPair_eq_last_iff w₁ p₁ _).mpr (Or.inr rfl)
    have h2' : insertPair w₂ p₂ ⟨p₁.val + 1, by omega⟩ = Fin.last k := by rw [← h]; exact h1'
    rw [insertPair_eq_last_iff] at h2'
    dsimp at h2 h2'
    ext; omega
  subst hp
  refine ⟨funext fun j => ?_, rfl⟩
  have hj := congrArg (fun f => f (shiftIdx p₁ j)) h
  rw [insertPair_shiftIdx, insertPair_shiftIdx] at hj
  exact Fin.castSucc_injective k hj

lemma exists_insertPair_of_isStirling {k : ℕ} {w : Fin (2 * (k + 1)) → Fin (k + 1)}
    (hw : IsStirlingPermutation w) :
    ∃ (w' : Fin (2 * k) → Fin k) (p : Fin (2 * k + 1)),
      IsStirlingPermutation w' ∧ insertPair w' p = w := by
  have hcard : (Finset.univ.filter fun i => w i = Fin.last k).card = 2 := hw.1 (Fin.last k)
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have ha : w a = Fin.last k := by
    have hmem : a ∈ ({a, b} : Finset (Fin (2 * (k + 1)))) := Finset.mem_insert_self a {b}
    rw [← hset, Finset.mem_filter] at hmem
    exact hmem.2
  have hb : w b = Fin.last k := by
    have hmem : b ∈ ({a, b} : Finset (Fin (2 * (k + 1)))) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [← hset, Finset.mem_filter] at hmem
    exact hmem.2
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hconsec : b.val = a.val + 1 := by
      by_contra hne
      have hlt2 : a.val + 1 < b.val := by omega
      let j : Fin (2 * (k + 1)) := ⟨a.val + 1, by omega⟩
      have hbw := hw.2 a j b (show a < j by change a.val < a.val + 1; omega)
        (show j < b by change a.val + 1 < b.val; omega) (ha.trans hb.symm)
      rw [ha] at hbw
      exact absurd hbw (not_lt.mpr (Fin.le_last _))
    let p : Fin (2 * k + 1) := ⟨a.val, by have := b.isLt; omega⟩
    have hne_last : ∀ j : Fin (2 * k), w (shiftIdx p j) ≠ Fin.last k := by
      intro j hj
      have hmem : shiftIdx p j ∈ Finset.univ.filter fun i => w i = Fin.last k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hma | hmb
      · exact shiftIdx_ne_p p j (congrArg Fin.val hma)
      · exact shiftIdx_ne_p_add_one p j ((congrArg Fin.val hmb).trans hconsec)
    let w' : Fin (2 * k) → Fin k := fun j =>
      ⟨(w (shiftIdx p j)).val, Fin.val_lt_last (hne_last j)⟩
    have hcast : ∀ j : Fin (2 * k), (w' j).castSucc = w (shiftIdx p j) := fun j =>
      Fin.ext rfl
    have heq : insertPair w' p = w := by
      ext i
      by_cases hp0 : i.val = p.val
      · have hi : i = a := Fin.ext hp0
        rw [hi, (insertPair_eq_last_iff w' p a).mpr (Or.inl (by rw [← hi]; exact hp0)), ha]
      · by_cases hp1 : i.val = p.val + 1
        · have hi : i = b := Fin.ext (hp1.trans hconsec.symm)
          rw [hi, (insertPair_eq_last_iff w' p b).mpr (Or.inr (by rw [← hi]; exact hp1)), hb]
        · obtain ⟨j, rfl⟩ := exists_shiftIdx_of_ne p i hp0 hp1
          rw [insertPair_shiftIdx, hcast]
    refine ⟨w', p, ⟨fun y => ?_, fun i' j' l' hi'j' hj'l' hi'l' => ?_⟩, heq⟩
    · trans (Finset.univ.filter fun i => w i = y.castSucc).card
      · refine Finset.card_bij (fun j _ => shiftIdx p j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [← hcast j, hj]
        · intro j₁ _ j₂ _ h
          exact (strictMono_shiftIdx p).injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : w i ≠ Fin.last k := by rw [hi]; exact Fin.castSucc_ne_last y
          have hnp0 : i.val ≠ p.val := fun h => hne (by rw [show i = a from Fin.ext h, ha])
          have hnp1 : i.val ≠ p.val + 1 := fun h =>
            hne (by rw [show i = b from Fin.ext (h.trans hconsec.symm), hb])
          obtain ⟨j, rfl⟩ := exists_shiftIdx_of_ne p i hnp0 hnp1
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← Fin.castSucc_inj, hcast j]
          exact hi
      · exact hw.1 y.castSucc
    · have h1 := hw.2 (shiftIdx p i') (shiftIdx p j') (shiftIdx p l')
        ((strictMono_shiftIdx p).lt_iff_lt.mpr hi'j')
        ((strictMono_shiftIdx p).lt_iff_lt.mpr hj'l')
        (by rw [← hcast i', ← hcast l', hi'l'])
      rw [← hcast i', ← hcast j'] at h1
      exact Fin.castSucc_lt_castSucc_iff.mp h1
  · have hconsec : a.val = b.val + 1 := by
      by_contra hne
      have hlt2 : b.val + 1 < a.val := by omega
      let j : Fin (2 * (k + 1)) := ⟨b.val + 1, by omega⟩
      have hbw := hw.2 b j a (show b < j by change b.val < b.val + 1; omega)
        (show j < a by change b.val + 1 < a.val; omega) (hb.trans ha.symm)
      rw [hb] at hbw
      exact absurd hbw (not_lt.mpr (Fin.le_last _))
    let p : Fin (2 * k + 1) := ⟨b.val, by have := a.isLt; omega⟩
    have hne_last : ∀ j : Fin (2 * k), w (shiftIdx p j) ≠ Fin.last k := by
      intro j hj
      have hmem : shiftIdx p j ∈ Finset.univ.filter fun i => w i = Fin.last k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hma | hmb
      · exact shiftIdx_ne_p_add_one p j ((congrArg Fin.val hma).trans hconsec)
      · exact shiftIdx_ne_p p j (congrArg Fin.val hmb)
    let w' : Fin (2 * k) → Fin k := fun j =>
      ⟨(w (shiftIdx p j)).val, Fin.val_lt_last (hne_last j)⟩
    have hcast : ∀ j : Fin (2 * k), (w' j).castSucc = w (shiftIdx p j) := fun j =>
      Fin.ext rfl
    have heq : insertPair w' p = w := by
      ext i
      by_cases hp0 : i.val = p.val
      · have hi : i = b := Fin.ext hp0
        rw [hi, (insertPair_eq_last_iff w' p b).mpr (Or.inl (by rw [← hi]; exact hp0)), hb]
      · by_cases hp1 : i.val = p.val + 1
        · have hi : i = a := Fin.ext (hp1.trans hconsec.symm)
          rw [hi, (insertPair_eq_last_iff w' p a).mpr (Or.inr (by rw [← hi]; exact hp1)), ha]
        · obtain ⟨j, rfl⟩ := exists_shiftIdx_of_ne p i hp0 hp1
          rw [insertPair_shiftIdx, hcast]
    refine ⟨w', p, ⟨fun y => ?_, fun i' j' l' hi'j' hj'l' hi'l' => ?_⟩, heq⟩
    · trans (Finset.univ.filter fun i => w i = y.castSucc).card
      · refine Finset.card_bij (fun j _ => shiftIdx p j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [← hcast j, hj]
        · intro j₁ _ j₂ _ h
          exact (strictMono_shiftIdx p).injective h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hne : w i ≠ Fin.last k := by rw [hi]; exact Fin.castSucc_ne_last y
          have hnp0 : i.val ≠ p.val := fun h => hne (by rw [show i = b from Fin.ext h, hb])
          have hnp1 : i.val ≠ p.val + 1 := fun h =>
            hne (by rw [show i = a from Fin.ext (h.trans hconsec.symm), ha])
          obtain ⟨j, rfl⟩ := exists_shiftIdx_of_ne p i hnp0 hnp1
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← Fin.castSucc_inj, hcast j]
          exact hi
      · exact hw.1 y.castSucc
    · have h1 := hw.2 (shiftIdx p i') (shiftIdx p j') (shiftIdx p l')
        ((strictMono_shiftIdx p).lt_iff_lt.mpr hi'j')
        ((strictMono_shiftIdx p).lt_iff_lt.mpr hj'l')
        (by rw [← hcast i', ← hcast l', hi'l'])
      rw [← hcast i', ← hcast j'] at h1
      exact Fin.castSucc_lt_castSucc_iff.mp h1

/-- Adjacent descent indices in `w : Fin (2 * k) → Fin k`. -/
def adjDescSet {k : ℕ} (w : Fin (2 * k) → Fin k) : Finset (Fin (2 * k)) :=
  by classical exact Finset.univ.filter fun i => ∃ h : i.val + 1 < 2 * k, w ⟨i.val + 1, h⟩ < w i

lemma mem_adjDescSet {k : ℕ} (w : Fin (2 * k) → Fin k) (i : Fin (2 * k)) :
    i ∈ adjDescSet w ↔ ∃ h : i.val + 1 < 2 * k, w ⟨i.val + 1, h⟩ < w i := by
  classical simp [adjDescSet]

lemma descents_eq_one_add_card {k : ℕ} (hk : 0 < k) (w : Fin (2 * k) → Fin k) :
    descents w = 1 + (adjDescSet w).card := by
  unfold descents
  rw [if_neg hk.ne']
  congr 1
  refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    rw [mem_adjDescSet]
    have hlt : ij.1.val + 1 < 2 * k := by rw [← hij.1]; exact ij.2.isLt
    refine ⟨hlt, ?_⟩
    have heq : (⟨ij.1.val + 1, hlt⟩ : Fin (2 * k)) = ij.2 := Fin.ext hij.1.symm
    rw [heq]
    exact hij.2
  · intro ij₁ hij₁ ij₂ hij₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij₁ hij₂
    ext
    · exact congrArg Fin.val h
    · rw [hij₁.1, hij₂.1, congrArg Fin.val h]
  · intro i hi
    rw [mem_adjDescSet] at hi
    obtain ⟨hlt, hdesc⟩ := hi
    refine ⟨(i, ⟨i.val + 1, hlt⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hdesc

/-- Insertion positions `p : Fin (2 * k + 1)` that preserve the descent count of `w'`. -/
def presSlots {k : ℕ} (w' : Fin (2 * k) → Fin k) : Finset (Fin (2 * k + 1)) :=
  by classical
  exact Finset.univ.filter fun p =>
    p.val = 2 * k ∨ ∃ (_ : 0 < p.val) (h2 : p.val < 2 * k), w' ⟨p.val, h2⟩ < w' ⟨p.val - 1, by omega⟩

lemma mem_presSlots {k : ℕ} (w' : Fin (2 * k) → Fin k) (p : Fin (2 * k + 1)) :
    p ∈ presSlots w' ↔
      p.val = 2 * k ∨
        ∃ (_ : 0 < p.val) (h2 : p.val < 2 * k), w' ⟨p.val, h2⟩ < w' ⟨p.val - 1, by omega⟩ := by
  classical simp [presSlots]

lemma card_presSlots {k : ℕ} (hk : 0 < k) (w' : Fin (2 * k) → Fin k) :
    (presSlots w').card = descents w' := by
  conv_rhs => rw [descents_eq_one_add_card hk w', add_comm]
  have hsplit : presSlots w' =
      insert (Fin.last (2 * k))
        ((adjDescSet w').image fun i => ⟨i.val + 1, by omega⟩) := by
    ext p
    rw [mem_presSlots, Finset.mem_insert, Finset.mem_image, Fin.ext_iff]
    simp only [Fin.val_last, mem_adjDescSet]
    constructor
    · rintro (hp | ⟨h1, h2, hlt⟩)
      · exact Or.inl hp
      · refine Or.inr ⟨⟨p.val - 1, by omega⟩, ⟨by dsimp; omega, ?_⟩, Fin.ext (by dsimp; omega)⟩
        have heq : (⟨(⟨p.val - 1, by omega⟩ : Fin (2 * k)).val + 1, by dsimp; omega⟩ : Fin (2 * k)) =
            ⟨p.val, h2⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact hlt
    · rintro (hp | ⟨i, ⟨hi, hlt⟩, rfl⟩)
      · exact Or.inl hp
      · refine Or.inr ⟨by dsimp; omega, hi, ?_⟩
        have heq : (⟨(⟨i.val + 1, by omega⟩ : Fin (2 * k + 1)).val - 1, by have := i.isLt; omega⟩ :
            Fin (2 * k)) = i := rfl
        rw [heq]
        exact hlt
  have hnotin : Fin.last (2 * k) ∉ (adjDescSet w').image fun i => (⟨i.val + 1, by omega⟩ : Fin (2 * k + 1)) := by
    simp only [Finset.mem_image, Fin.ext_iff, Fin.val_last]
    rintro ⟨i, hi_mem, hi⟩
    have := ((mem_adjDescSet w' i).mp hi_mem).1
    omega
  rw [hsplit, Finset.card_insert_of_notMem hnotin, Finset.card_image_of_injective]
  intro i₁ i₂ h
  ext
  have := congrArg Fin.val h
  dsimp at this
  omega

lemma descents_insertPair {k : ℕ} (hk : 0 < k) (w' : Fin (2 * k) → Fin k) (p : Fin (2 * k + 1)) :
    descents (insertPair w' p) = if p ∈ presSlots w' then descents w' else descents w' + 1 := by
  rw [descents_eq_one_add_card (Nat.succ_pos k), descents_eq_one_add_card hk]
  have h2k : 0 < 2 * k := by omega
  have hp_bound : p.val < 2 * k + 1 := p.isLt
  have hsplit_main : ∀ i : Fin (2 * (k + 1)), i ∈ adjDescSet (insertPair w' p) ↔
      (i.val = p.val + 1 ∧ p.val < 2 * k) ∨
      (∃ j ∈ adjDescSet w', (j.val + 1 ≠ p.val) ∧
        i = if j.val + 1 < p.val then ⟨j.val, by have := j.isLt; omega⟩ else
          ⟨j.val + 2, by have := j.isLt; omega⟩) := by
    intro i
    rw [mem_adjDescSet]
    constructor
    · rintro ⟨hi_lt, hdesc⟩
      by_cases hi_p1 : i.val = p.val + 1
      · refine Or.inl ⟨hi_p1, ?_⟩
        omega
      · have hi_ne_p : i.val ≠ p.val := by
          intro hp
          have h1 : insertPair w' p i = Fin.last k := (insertPair_eq_last_iff w' p i).mpr (Or.inl hp)
          have h2 : insertPair w' p ⟨i.val + 1, hi_lt⟩ = Fin.last k :=
            (insertPair_eq_last_iff w' p _).mpr (Or.inr (by dsimp; omega))
          rw [h1, h2] at hdesc
          exact lt_irrefl _ hdesc
        obtain ⟨j, hj_eq⟩ := exists_shiftIdx_of_ne p i hi_ne_p hi_p1
        have hj_bound : j.val < 2 * k := j.isLt
        have hj_lt : j.val + 1 < 2 * k := by
          by_cases hjp : j.val < p.val
          · have hsi := shiftIdx_lt_p p j hjp
            rw [hj_eq] at hsi
            by_cases hjp1 : j.val + 1 = p.val
            · exfalso
              have h1 : insertPair w' p ⟨i.val + 1, hi_lt⟩ = Fin.last k :=
                (insertPair_eq_last_iff w' p _).mpr (Or.inl (by dsimp; omega))
              rw [h1] at hdesc
              exact absurd hdesc (not_lt.mpr (Fin.le_last _))
            · omega
          · have hsi := shiftIdx_ge_p p j (Nat.not_lt.mp hjp)
            rw [hj_eq] at hsi; omega
        have hj_ne : j.val + 1 ≠ p.val := by
          intro hjp1
          have h1 : insertPair w' p ⟨i.val + 1, hi_lt⟩ = Fin.last k := by
            rw [insertPair_eq_last_iff]
            left
            have hsi := shiftIdx_lt_p p j (by omega)
            rw [hj_eq] at hsi
            dsimp; omega
          rw [h1] at hdesc
          exact absurd hdesc (not_lt.mpr (Fin.le_last _))
        have hsucc : (⟨i.val + 1, hi_lt⟩ : Fin (2 * (k + 1))) = shiftIdx p ⟨j.val + 1, hj_lt⟩ := by
          ext
          by_cases hjp : j.val < p.val
          · have h1 := shiftIdx_lt_p p j hjp
            rw [hj_eq] at h1
            rw [shiftIdx_lt_p p _ (by dsimp; omega)]
            dsimp; omega
          · have h1 := shiftIdx_ge_p p j (Nat.not_lt.mp hjp)
            rw [hj_eq] at h1
            rw [shiftIdx_ge_p p _ (by dsimp; omega)]
            dsimp; omega
        rw [hsucc, ← hj_eq, insertPair_shiftIdx, insertPair_shiftIdx,
          Fin.castSucc_lt_castSucc_iff] at hdesc
        refine Or.inr ⟨j, (mem_adjDescSet w' j).mpr ⟨hj_lt, hdesc⟩, hj_ne, ?_⟩
        rw [← hj_eq]
        ext
        split_ifs with hlt
        · rw [shiftIdx_lt_p p j (by omega)]
        · rw [shiftIdx_ge_p p j (by omega)]
    · rintro (⟨hi_p1, hp_lt⟩ | ⟨j, hj, hj_ne, rfl⟩)
      · have hi_lt : i.val + 1 < 2 * (k + 1) := by omega
        refine ⟨hi_lt, ?_⟩
        have hi_eq : insertPair w' p i = Fin.last k :=
          (insertPair_eq_last_iff w' p i).mpr (Or.inr hi_p1)
        have hi1_ne0 : (⟨i.val + 1, hi_lt⟩ : Fin (2 * (k + 1))).val ≠ p.val := by dsimp; omega
        have hi1_ne1 : (⟨i.val + 1, hi_lt⟩ : Fin (2 * (k + 1))).val ≠ p.val + 1 := by dsimp; omega
        obtain ⟨j, hj_eq⟩ := exists_shiftIdx_of_ne p ⟨i.val + 1, hi_lt⟩ hi1_ne0 hi1_ne1
        rw [hi_eq, ← hj_eq, insertPair_shiftIdx]
        exact Fin.castSucc_lt_last _
      · rw [mem_adjDescSet] at hj
        obtain ⟨hj_lt, hj_desc⟩ := hj
        split_ifs with hlt
        · refine ⟨by dsimp; omega, ?_⟩
          have ha : (⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * (k + 1))) = shiftIdx p j :=
            Fin.ext (shiftIdx_lt_p p j (by omega)).symm
          have hb : (⟨(⟨j.val, by have := j.isLt; omega⟩ : Fin (2 * (k + 1))).val + 1, by dsimp; omega⟩ :
                Fin (2 * (k + 1))) =
              shiftIdx p ⟨j.val + 1, hj_lt⟩ := by
            apply Fin.ext
            have h1 := shiftIdx_lt_p p ⟨j.val + 1, hj_lt⟩ hlt
            dsimp at h1 ⊢
            exact h1.symm
          rw [hb, ha, insertPair_shiftIdx, insertPair_shiftIdx]
          exact Fin.castSucc_lt_castSucc_iff.mpr hj_desc
        · have hge : p.val ≤ j.val := by omega
          refine ⟨by dsimp; omega, ?_⟩
          have ha : (⟨j.val + 2, by have := j.isLt; omega⟩ : Fin (2 * (k + 1))) = shiftIdx p j :=
            Fin.ext (shiftIdx_ge_p p j hge).symm
          have hb : (⟨(⟨j.val + 2, by have := j.isLt; omega⟩ : Fin (2 * (k + 1))).val + 1, by dsimp; omega⟩ :
                Fin (2 * (k + 1))) =
              shiftIdx p ⟨j.val + 1, hj_lt⟩ := by
            apply Fin.ext
            have h1 := shiftIdx_ge_p p ⟨j.val + 1, hj_lt⟩ (by dsimp; omega)
            dsimp at h1 ⊢
            exact h1.symm
          rw [hb, ha, insertPair_shiftIdx, insertPair_shiftIdx]
          exact Fin.castSucc_lt_castSucc_iff.mpr hj_desc
  let f : Fin (2 * k) → Fin (2 * (k + 1)) := fun j =>
    if j.val + 1 < p.val then ⟨j.val, by have := j.isLt; omega⟩ else
      ⟨j.val + 2, by have := j.isLt; omega⟩
  have hf_inj : ∀ j₁ j₂ : Fin (2 * k), f j₁ = f j₂ → j₁ = j₂ := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    simp only [f] at hv
    split_ifs at hv <;> simp only [] at hv <;> ext <;> omega
  have hf_ne : ∀ j : Fin (2 * k), j.val + 1 ≠ p.val → (f j).val ≠ p.val + 1 := by
    intro j hj
    by_cases h : j.val + 1 < p.val <;> simp [f, h] <;> omega
  by_cases hp_eq : p.val = 2 * k
  · have hp_mem : p ∈ presSlots w' := (mem_presSlots w' p).mpr (Or.inl hp_eq)
    rw [if_pos hp_mem]
    congr 1
    symm
    refine Finset.card_bij (fun j _ => f j) ?_ (fun j₁ _ j₂ _ h => hf_inj j₁ j₂ h) ?_
    · intro j hj
      rw [hsplit_main]
      have hj_lt := ((mem_adjDescSet w' j).mp hj).1
      refine Or.inr ⟨j, hj, by omega, rfl⟩
    · intro i hi
      rw [hsplit_main] at hi
      rcases hi with ⟨_, hlt⟩ | ⟨j, hj, _, rfl⟩
      · omega
      · exact ⟨j, hj, rfl⟩
  · have hp_lt : p.val < 2 * k := by omega
    by_cases hp_mem : p ∈ presSlots w'
    · rw [if_pos hp_mem]
      rw [mem_presSlots] at hp_mem
      rcases hp_mem with hp_2k | ⟨hp0, _, hp_desc⟩
      · exact absurd hp_2k hp_eq
      · let j₀ : Fin (2 * k) := ⟨p.val - 1, by omega⟩
        have hj₀_mem : j₀ ∈ adjDescSet w' := by
          rw [mem_adjDescSet]
          refine ⟨by dsimp [j₀]; omega, ?_⟩
          have heq : (⟨j₀.val + 1, by dsimp [j₀]; omega⟩ : Fin (2 * k)) = ⟨p.val, hp_lt⟩ :=
            Fin.ext (by dsimp [j₀]; omega)
          rw [heq]
          exact hp_desc
        have heq_set : adjDescSet (insertPair w' p) =
            insert ⟨p.val + 1, by omega⟩ (((adjDescSet w').erase j₀).image f) := by
          ext i
          rw [hsplit_main, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (⟨hi1, _⟩ | ⟨j, hj, hj_ne, rfl⟩)
            · exact Or.inl (Fin.ext hi1)
            · refine Or.inr ⟨j, Finset.mem_erase.mpr ⟨?_, hj⟩, rfl⟩
              intro heq
              apply hj_ne
              have := congrArg Fin.val heq
              dsimp [j₀] at this
              omega
          · rintro (rfl | ⟨j, hj_mem, rfl⟩)
            · exact Or.inl ⟨rfl, hp_lt⟩
            · rw [Finset.mem_erase] at hj_mem
              refine Or.inr ⟨j, hj_mem.2, ?_, rfl⟩
              intro hjp
              apply hj_mem.1
              ext; dsimp [j₀]; omega
        have hnotin : (⟨p.val + 1, by omega⟩ : Fin (2 * (k + 1))) ∉
            ((adjDescSet w').erase j₀).image f := by
          simp only [Finset.mem_image, Finset.mem_erase]
          rintro ⟨j, ⟨hjne, _⟩, hj⟩
          have hj_ne : j.val + 1 ≠ p.val := by
            intro hjp
            apply hjne
            ext; dsimp [j₀]; omega
          exact hf_ne j hj_ne (congrArg Fin.val hj)
        rw [heq_set, Finset.card_insert_of_notMem hnotin,
          Finset.card_image_of_injective _ (fun j₁ j₂ h => hf_inj j₁ j₂ h),
          Finset.card_erase_of_mem hj₀_mem]
        have hpos : 0 < (adjDescSet w').card := Finset.card_pos.mpr ⟨j₀, hj₀_mem⟩
        omega
    · rw [if_neg hp_mem]
      have hno_pred : ∀ j ∈ adjDescSet w', j.val + 1 ≠ p.val := by
        intro j hj hjp1
        apply hp_mem
        rw [mem_presSlots]
        right
        rw [mem_adjDescSet] at hj
        obtain ⟨hj_lt, hj_desc⟩ := hj
        refine ⟨by omega, hp_lt, ?_⟩
        have h1 : (⟨p.val, hp_lt⟩ : Fin (2 * k)) = ⟨j.val + 1, hj_lt⟩ := Fin.ext hjp1.symm
        have h2 : (⟨p.val - 1, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by dsimp; omega)
        rw [h1, h2]
        exact hj_desc
      have heq_set : adjDescSet (insertPair w' p) =
          insert ⟨p.val + 1, by omega⟩ ((adjDescSet w').image f) := by
        ext i
        rw [hsplit_main, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (⟨hi1, _⟩ | ⟨j, hj, _, rfl⟩)
          · exact Or.inl (Fin.ext hi1)
          · exact Or.inr ⟨j, hj, rfl⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact Or.inl ⟨rfl, hp_lt⟩
          · exact Or.inr ⟨j, hj, hno_pred j hj, rfl⟩
      have hnotin : (⟨p.val + 1, by omega⟩ : Fin (2 * (k + 1))) ∉ (adjDescSet w').image f := by
        simp only [Finset.mem_image]
        rintro ⟨j, hj_mem, hj⟩
        exact hf_ne j (hno_pred j hj_mem) (congrArg Fin.val hj)
      rw [heq_set, Finset.card_insert_of_notMem hnotin,
        Finset.card_image_of_injective _ (fun j₁ j₂ h => hf_inj j₁ j₂ h)]
      omega

lemma descentPolynomial_succ {k : ℕ} (hk : 0 < k) :
    descentPolynomial (k + 1) =
      ∑ w' ∈ (by classical exact Finset.univ.filter (IsStirlingPermutation (k := k))),
        (Polynomial.C (descents w' : ℝ) * Polynomial.X ^ descents w' +
          Polynomial.C ((2 * k + 1 - descents w' : ℕ) : ℝ) * Polynomial.X ^ (descents w' + 1)) := by
  classical
  unfold descentPolynomial
  have hsum : (∑ w ∈ Finset.univ.filter (IsStirlingPermutation (k := k + 1)),
        (Polynomial.X : Polynomial ℝ) ^ descents w) =
      ∑ x ∈ (Finset.univ.filter (IsStirlingPermutation (k := k))) ×ˢ
          (Finset.univ : Finset (Fin (2 * k + 1))),
        (Polynomial.X : Polynomial ℝ) ^ descents (insertPair x.1 x.2) := by
    symm
    refine Finset.sum_bij (fun x _ => insertPair x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨w', p⟩ hx
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hx ⊢
      exact insertPair_isStirling hx p
    · rintro ⟨w₁, p₁⟩ _ ⟨w₂, p₂⟩ _ h
      obtain ⟨hw, hp⟩ := insertPair_injective h
      exact Prod.ext hw hp
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨w', p, hw', rfl⟩ := exists_insertPair_of_isStirling hw
      exact ⟨(w', p), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩,
        Finset.mem_univ _⟩, rfl⟩
    · intro x _
      rfl
  convert hsum using 1
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp_rw [descents_insertPair hk w']
  rw [← Finset.sum_add_sum_compl (presSlots w')]
  have h1 : ∑ p ∈ presSlots w',
        (Polynomial.X : Polynomial ℝ) ^ (if p ∈ presSlots w' then descents w' else descents w' + 1) =
      Polynomial.C (descents w' : ℝ) * Polynomial.X ^ descents w' := by
    have hcon : ∀ p ∈ presSlots w',
        (Polynomial.X : Polynomial ℝ) ^ (if p ∈ presSlots w' then descents w' else descents w' + 1) =
          Polynomial.X ^ descents w' := fun p hp => by rw [if_pos hp]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, card_presSlots hk w']
    simp
  have h2 : ∑ p ∈ (presSlots w')ᶜ,
        (Polynomial.X : Polynomial ℝ) ^ (if p ∈ presSlots w' then descents w' else descents w' + 1) =
      Polynomial.C ((2 * k + 1 - descents w' : ℕ) : ℝ) * Polynomial.X ^ (descents w' + 1) := by
    have hcon : ∀ p ∈ (presSlots w')ᶜ,
        (Polynomial.X : Polynomial ℝ) ^ (if p ∈ presSlots w' then descents w' else descents w' + 1) =
          Polynomial.X ^ (descents w' + 1) := by
      intro p hp
      rw [Finset.mem_compl] at hp
      rw [if_neg hp]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul,
      Finset.card_compl, Fintype.card_fin, card_presSlots hk w']
    simp
  rw [h1, h2]

lemma descents_pos {k : ℕ} (hk : 0 < k) (w : Fin (2 * k) → Fin k) : 0 < descents w := by
  rw [descents_eq_one_add_card hk]
  omega

lemma descentPolynomial_coeff_zero {k : ℕ} (hk : 0 < k) :
    (descentPolynomial k).coeff 0 = 0 := by
  classical
  unfold descentPolynomial
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [Polynomial.coeff_X_pow, if_neg (Ne.symm (descents_pos hk w).ne')]

lemma descentPolynomial_coeff_succ {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (descentPolynomial (k + 1)).coeff (m + 1) =
      ((m + 1 : ℕ) : ℝ) * (descentPolynomial k).coeff (m + 1) +
        ((2 * k + 1 - m : ℕ) : ℝ) * (descentPolynomial k).coeff m := by
  classical
  rw [descentPolynomial_succ hk, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_add_distrib]
  congr 1
  · unfold descentPolynomial
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    split_ifs with h
    · rw [h]
    · rfl
  · unfold descentPolynomial
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.mul_sum]
    have hiff : ∀ w' : Fin (2 * k) → Fin k, (m + 1 = descents w' + 1 ↔ m = descents w') :=
      fun _ => Nat.succ_inj
    simp_rw [hiff]
    refine Finset.sum_congr rfl fun w' _ => ?_
    split_ifs with h
    · rw [h]
    · rfl

lemma descentPolynomial_coeff_eq_zero_of_gt :
    ∀ {k : ℕ}, 0 < k → ∀ {d : ℕ}, k < d → (descentPolynomial k).coeff d = 0
  | 0, hk, _, _ => absurd hk (lt_irrefl 0)
  | 1, _, d, hd => by
    rw [descentPolynomial_one, Polynomial.coeff_X]
    rw [if_neg (by omega)]
  | k + 2, _, 0, hd => absurd hd (Nat.not_lt_zero _)
  | k + 2, _, m + 1, hd => by
    rw [descentPolynomial_coeff_succ (Nat.succ_pos k) m]
    have h1 : (descentPolynomial (k + 1)).coeff (m + 1) = 0 :=
      descentPolynomial_coeff_eq_zero_of_gt (Nat.succ_pos k) (by omega)
    have h2 : (descentPolynomial (k + 1)).coeff m = 0 :=
      descentPolynomial_coeff_eq_zero_of_gt (Nat.succ_pos k) (by omega)
    rw [h1, h2, mul_zero, mul_zero, add_zero]

lemma descentPolynomial_natDegree_le {k : ℕ} (hk : 0 < k) :
    (descentPolynomial k).natDegree ≤ k :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn =>
    descentPolynomial_coeff_eq_zero_of_gt hk hn

/-! ### Section 2: Diagonal Polynomial Equals Stirling Numbers of the Second Kind -/

lemma prod_range_eq_factorial_mul_choose_nat (a : ℕ) :
    ∀ m : ℕ, ∏ r ∈ Finset.range m, (a + r + 1) = m.factorial * (a + m).choose m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_range_succ, prod_range_eq_factorial_mul_choose_nat a m, Nat.factorial_succ]
    have hmul : (m + 1) * (a + (m + 1)).choose (m + 1) = (a + m + 1) * (a + m).choose m := by
      have h := Nat.add_one_mul_choose_eq (a + m) m
      simpa [Nat.add_assoc, Nat.mul_comm] using h.symm
    calc
      m.factorial * (a + m).choose m * (a + m + 1)
          = m.factorial * ((a + m + 1) * (a + m).choose m) := by ring
      _ = m.factorial * ((m + 1) * (a + (m + 1)).choose (m + 1)) := by rw [← hmul]
      _ = (m + 1) * m.factorial * (a + (m + 1)).choose (m + 1) := by ring

lemma prod_range_eq_factorial_mul_choose (m n d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    (∏ r ∈ Finset.range m, ((n : ℝ) + (r : ℝ) + 1 - (d : ℝ))) =
      (m.factorial : ℝ) * ((n + m - d).choose m : ℝ) := by
  by_cases hnd : n < d
  · have hzero : ∃ r ∈ Finset.range m, (n : ℝ) + (r : ℝ) + 1 - (d : ℝ) = 0 := by
      refine ⟨d - 1 - n, Finset.mem_range.mpr (by omega), ?_⟩
      have hcast : ((d - 1 - n : ℕ) : ℝ) = (d : ℝ) - 1 - (n : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hd, Nat.cast_one]
      rw [hcast]
      ring
    obtain ⟨r₀, hr₀, hval⟩ := hzero
    rw [Finset.prod_eq_zero hr₀ hval]
    have hlt : n + m - d < m := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  · have hdn : d ≤ n := Nat.le_of_not_lt hnd
    have hprod_nat := prod_range_eq_factorial_mul_choose_nat (n - d) m
    have hprod_real : (∏ r ∈ Finset.range m, (((n - d : ℕ) : ℝ) + (r : ℝ) + 1)) =
        (m.factorial : ℝ) * (((n - d) + m).choose m : ℝ) := by
      exact_mod_cast hprod_nat
    have hsub1 : ∀ r ∈ Finset.range m,
        (n : ℝ) + (r : ℝ) + 1 - (d : ℝ) = ((n - d : ℕ) : ℝ) + (r : ℝ) + 1 := by
      intro r _
      rw [Nat.cast_sub hdn]
      ring
    have hidx : (n - d) + m = n + m - d := by omega
    rw [Finset.prod_congr rfl hsub1, hprod_real, hidx]

lemma diagonalPolynomial_eval_nat {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (diagonalPolynomial k).eval (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 k, (descentPolynomial k).coeff d * ((n + 2 * k - d).choose (2 * k) : ℝ) := by
  unfold diagonalPolynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
  rw [descentPolynomial_coeff_zero hk, zero_div, zero_mul, zero_add]
  have hIcc : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext d; simp [Finset.mem_Ico, Finset.mem_Icc]
  rw [hIcc]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  have hassoc : ∀ x ∈ Finset.range (2 * k),
      (n : ℝ) + ((x : ℝ) + 1 - (d : ℝ)) = (n : ℝ) + (x : ℝ) + 1 - (d : ℝ) := fun _ _ => by ring
  rw [Finset.prod_congr rfl hassoc, prod_range_eq_factorial_mul_choose (2 * k) n d hd.1 (by omega)]
  have hfact : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

lemma choose_absorption_real (M m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (M.choose (m + 1) : ℝ) = ((M : ℝ) - (m : ℝ)) * (M.choose m : ℝ) := by
  by_cases hMm : M < m
  · rw [Nat.choose_eq_zero_of_lt hMm, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · have hmM : m ≤ M := Nat.le_of_not_lt hMm
    have hnat : (m + 1) * M.choose (m + 1) = (M - m) * M.choose m := by
      have h := Nat.choose_succ_right_eq M m
      linarith
    have hreal : ((m + 1 : ℕ) : ℝ) * (M.choose (m + 1) : ℝ) =
        ((M - m : ℕ) : ℝ) * (M.choose m : ℝ) := by
      exact_mod_cast hnat
    rw [hreal, Nat.cast_sub hmM]

lemma diagonalPolynomial_eval_succ_sub {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (diagonalPolynomial (k + 1)).eval ((n + 1 : ℕ) : ℝ) - (diagonalPolynomial (k + 1)).eval (n : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (diagonalPolynomial k).eval ((n + 1 : ℕ) : ℝ) := by
  rw [diagonalPolynomial_eval_nat (Nat.succ_pos k) (n + 1),
    diagonalPolynomial_eval_nat (Nat.succ_pos k) n,
    diagonalPolynomial_eval_nat hk (n + 1)]
  rw [← Finset.sum_sub_distrib]
  have hdiff : ∀ d ∈ Finset.Icc 1 (k + 1),
      (descentPolynomial (k + 1)).coeff d *
          (((n + 1 + 2 * (k + 1) - d).choose (2 * (k + 1)) : ℝ) -
            ((n + 2 * (k + 1) - d).choose (2 * (k + 1)) : ℝ)) =
        (descentPolynomial (k + 1)).coeff d *
          ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    congr 1
    have h1 : n + 1 + 2 * (k + 1) - d = (n + 2 * k + 2 - d) + 1 := by omega
    have h2 : n + 2 * (k + 1) - d = n + 2 * k + 2 - d := by omega
    have h3 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h1, h2, h3, Nat.choose_succ_succ]
    push_cast
    ring
  have hsub_eq : ∑ d ∈ Finset.Icc 1 (k + 1),
        ((descentPolynomial (k + 1)).coeff d * ((n + 1 + 2 * (k + 1) - d).choose (2 * (k + 1)) : ℝ) -
          (descentPolynomial (k + 1)).coeff d * ((n + 2 * (k + 1) - d).choose (2 * (k + 1)) : ℝ)) =
      ∑ d ∈ Finset.Icc 1 (k + 1),
        (descentPolynomial (k + 1)).coeff d * ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← mul_sub, hdiff d hd]
  rw [hsub_eq]
  have hsplit : ∀ d ∈ Finset.Icc 1 (k + 1),
      (descentPolynomial (k + 1)).coeff d * ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) =
        (d : ℝ) * (descentPolynomial k).coeff d * ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) +
        ((2 * k + 1 - (d - 1) : ℕ) : ℝ) * (descentPolynomial k).coeff (d - 1) *
          ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [descentPolynomial_coeff_succ hk m]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hsum1 : ∑ d ∈ Finset.Icc 1 (k + 1),
        (d : ℝ) * (descentPolynomial k).coeff d * ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) =
      ∑ d ∈ Finset.Icc 1 k,
        (d : ℝ) * (descentPolynomial k).coeff d * ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) := by
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hnotin : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotin,
      descentPolynomial_coeff_eq_zero_of_gt hk (Nat.lt_succ_self k)]
    ring
  have hsum2 : ∑ d ∈ Finset.Icc 1 (k + 1),
        ((2 * k + 1 - (d - 1) : ℕ) : ℝ) * (descentPolynomial k).coeff (d - 1) *
          ((n + 2 * k + 2 - d).choose (2 * k + 1) : ℝ) =
      ∑ d ∈ Finset.Icc 1 k,
        ((2 * k + 1 - d : ℕ) : ℝ) * (descentPolynomial k).coeff d *
          ((n + 2 * k + 1 - d).choose (2 * k + 1) : ℝ) := by
    have hIcc : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext x; simp [Finset.mem_Icc]; omega
    have hnotin1 : 1 ∉ Finset.Icc 2 (k + 1) := by simp
    rw [hIcc, Finset.sum_insert hnotin1]
    simp only [Nat.sub_self, descentPolynomial_coeff_zero hk, mul_zero, zero_mul, zero_add]
    refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_Icc] at hd ⊢; omega
    · intro d₁ hd₁ d₂ hd₂ h
      simp only [Finset.mem_Icc] at hd₁ hd₂; omega
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      exact ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel d 1⟩
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      have heq : n + 2 * k + 2 - d = n + 2 * k + 1 - (d - 1) := by omega
      rw [heq]
  rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  set M := n + 2 * k + 1 - d
  have hM_succ : n + 2 * k + 2 - d = M + 1 := by omega
  have hM_2k : n + 1 + 2 * k - d = M := by omega
  have hM_cast : (M : ℝ) = (n : ℝ) + (2 * k : ℝ) + 1 - (d : ℝ) := by
    dsimp [M]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hM_succ, hM_2k, Nat.choose_succ_succ M (2 * k)]
  have h2k1_sub : ((2 * k + 1 - d : ℕ) : ℝ) = (2 * k + 1 : ℝ) - (d : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have habs := choose_absorption_real M (2 * k)
  push_cast at habs ⊢
  rw [h2k1_sub]
  have hid : (d : ℝ) * (descentPolynomial k).coeff d *
        ((M.choose (2 * k) : ℝ) + (M.choose (2 * k + 1) : ℝ)) +
      ((2 * (k : ℝ) + 1 - (d : ℝ)) * (descentPolynomial k).coeff d * (M.choose (2 * k + 1) : ℝ)) =
      (descentPolynomial k).coeff d *
        (((2 * (k : ℝ) + 1) * (M.choose (2 * k + 1) : ℝ)) + (d : ℝ) * (M.choose (2 * k) : ℝ)) := by
    ring
  rw [hid, habs, hM_cast]
  ring

lemma diagonalPolynomial_eval_eq_stirling :
    ∀ {k : ℕ}, 0 < k → ∀ n : ℕ,
      (diagonalPolynomial k).eval (n : ℝ) = (Nat.stirlingSecond (n + k) n : ℝ)
  | 0, hk, _ => absurd hk (lt_irrefl 0)
  | 1, _, n => by
    rw [diagonalPolynomial_eval_nat (Nat.zero_lt_one) n, Finset.Icc_self, Finset.sum_singleton]
    have hcoeff : (descentPolynomial 1).coeff 1 = 1 := by
      rw [descentPolynomial_one, Polynomial.coeff_X_one]
    rw [hcoeff, one_mul]
    have hst : Nat.stirlingSecond (n + 1) n = (n + 1).choose 2 := by
      induction n with
      | zero => simp [Nat.stirlingSecond_succ_zero]
      | succ n ih =>
        rw [Nat.add_right_comm, Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_self, ih]
        rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
        simp
    have h1 : n + 2 * 1 - 1 = n + 1 := by omega
    rw [h1, hst]
  | k + 2, _, n => by
    induction n with
    | zero =>
      have h0 : Nat.stirlingSecond (0 + (k + 2)) 0 = 0 := by
        rw [Nat.zero_add]
        exact Nat.stirlingSecond_succ_zero (k + 1)
      rw [diagonalPolynomial_eval_nat (Nat.succ_pos (k + 1)) 0, h0, Nat.cast_zero]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      have hlt : 0 + 2 * (k + 2) - d < 2 * (k + 2) := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    | succ n ih =>
      have hdiff := diagonalPolynomial_eval_succ_sub (Nat.succ_pos k) n
      have hk1 := diagonalPolynomial_eval_eq_stirling (Nat.succ_pos k) (n + 1)
      rw [hk1] at hdiff
      have hstep : (diagonalPolynomial (k + 2)).eval ((n + 1 : ℕ) : ℝ) =
          (diagonalPolynomial (k + 2)).eval (n : ℝ) +
            ((n + 1 : ℕ) : ℝ) * (Nat.stirlingSecond (n + 1 + (k + 1)) (n + 1) : ℝ) := by
        linarith
      rw [hstep, ih]
      have hst : Nat.stirlingSecond (n + 1 + (k + 2)) (n + 1) =
          Nat.stirlingSecond (n + (k + 2)) n +
            (n + 1) * Nat.stirlingSecond (n + 1 + (k + 1)) (n + 1) := by
        have h := Nat.stirlingSecond_succ_succ (n + (k + 2)) n
        have h1 : n + (k + 2) + 1 = n + 1 + (k + 2) := by omega
        have h2 : n + (k + 2) = n + 1 + (k + 1) := by omega
        rw [h1, h2] at h
        rw [h]
        ring
      rw [hst]
      push_cast
      ring

/-! ### Section 3: Generating Function on `|t| < 1` -/

lemma choose_le_pow_real (a b : ℕ) : (a.choose b : ℝ) ≤ (a : ℝ) ^ b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    cases a with
    | zero => simp
    | succ a =>
      have hnat : (b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b := by
        have h := Nat.add_one_mul_choose_eq a b
        linarith
      have hreal : ((b + 1 : ℕ) : ℝ) * ((a + 1).choose (b + 1) : ℝ) =
          ((a + 1 : ℕ) : ℝ) * (a.choose b : ℝ) := by
        exact_mod_cast hnat
      have h1 : ((a + 1).choose (b + 1) : ℝ) ≤ ((a + 1 : ℕ) : ℝ) * (a.choose b : ℝ) := by
        have hb1 : (1 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith [show (0 : ℝ) ≤ ((a + 1).choose (b + 1) : ℝ) from Nat.cast_nonneg _]
      have ha : (a : ℝ) ^ b ≤ ((a + 1 : ℕ) : ℝ) ^ b := by
        gcongr
        omega
      calc
        ((a + 1).choose (b + 1) : ℝ)
            ≤ ((a + 1 : ℕ) : ℝ) * (a.choose b : ℝ) := h1
        _ ≤ ((a + 1 : ℕ) : ℝ) * (a : ℝ) ^ b := by gcongr; exact ih a
        _ ≤ ((a + 1 : ℕ) : ℝ) * ((a + 1 : ℕ) : ℝ) ^ b := by gcongr
        _ = ((a + 1 : ℕ) : ℝ) ^ (b + 1) := by ring

lemma summable_choose_mul_pow (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    Summable fun r : ℕ => ((r + m).choose m : ℝ) * t ^ r := by
  have hsum_maj : Summable fun r : ℕ => (((r + m : ℕ) : ℝ) ^ m) * |t| ^ r := by
    have hbase : Summable fun a : ℕ => (a : ℝ) ^ m * |t| ^ a :=
      summable_pow_mul_geometric_of_norm_lt_one m (by simpa using ht)
    have hshift : Summable fun r : ℕ => ((r + m : ℕ) : ℝ) ^ m * |t| ^ (r + m) :=
      (summable_nat_add_iff m).mpr hbase
    by_cases ht0 : t = 0
    · subst ht0
      simp only [abs_zero]
      refine (summable_nat_add_iff 1).mp ?_
      simp
    · have hinv : |t| ^ m ≠ 0 := pow_ne_zero m (abs_ne_zero.mpr ht0)
      have hmul := hshift.mul_right ((|t| ^ m)⁻¹)
      refine hmul.congr fun r => ?_
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hinv, mul_one]
  refine Summable.of_norm_bounded hsum_maj fun r => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  gcongr
  exact choose_le_pow_real (r + m) m

lemma hasSum_choose_mul_pow : ∀ (m : ℕ) {t : ℝ}, |t| < 1 →
    HasSum (fun r : ℕ => ((r + m).choose m : ℝ) * t ^ r) (1 / (1 - t) ^ (m + 1))
  | 0, t, ht => by
    simpa [one_div] using hasSum_geometric_of_abs_lt_one ht
  | m + 1, t, ht => by
    have hsumm : Summable fun r : ℕ => ((r + (m + 1)).choose (m + 1) : ℝ) * t ^ r :=
      summable_choose_mul_pow (m + 1) ht
    set S := ∑' r : ℕ, ((r + (m + 1)).choose (m + 1) : ℝ) * t ^ r
    have hS : HasSum (fun r : ℕ => ((r + (m + 1)).choose (m + 1) : ℝ) * t ^ r) S := hsumm.hasSum
    have hshift : HasSum (fun r : ℕ => ((r + 1 + (m + 1)).choose (m + 1) : ℝ) * t ^ (r + 1))
        (S - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr hS
    have hshift_t : HasSum (fun r : ℕ => ((r + (m + 1)).choose (m + 1) : ℝ) * t ^ (r + 1))
        (t * S) := by
      have h := hS.mul_left t
      refine h.congr_fun fun r => ?_
      ring
    have hcomb : HasSum
        (fun r : ℕ => ((r + 1 + (m + 1)).choose (m + 1) : ℝ) * t ^ (r + 1) -
          ((r + (m + 1)).choose (m + 1) : ℝ) * t ^ (r + 1))
        (S - 1 - t * S) := hshift.sub hshift_t
    have hcomb_eq : (fun r : ℕ => ((r + 1 + (m + 1)).choose (m + 1) : ℝ) * t ^ (r + 1) -
          ((r + (m + 1)).choose (m + 1) : ℝ) * t ^ (r + 1)) =
        fun r : ℕ => ((r + 1 + m).choose m : ℝ) * t ^ (r + 1) := by
      ext r
      have hc : (r + 1 + (m + 1)).choose (m + 1) =
          (r + (m + 1)).choose (m + 1) + (r + 1 + m).choose m := by
        rw [show r + 1 + (m + 1) = (r + (m + 1)) + 1 by ring,
          show r + 1 + m = r + (m + 1) by ring, Nat.choose_succ_succ]
        ring
      rw [hc]
      push_cast
      ring
    rw [hcomb_eq] at hcomb
    have hIH := hasSum_choose_mul_pow m ht
    have hIH_shift : HasSum (fun r : ℕ => ((r + 1 + m).choose m : ℝ) * t ^ (r + 1))
        (1 / (1 - t) ^ (m + 1) - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr hIH
    have heq : S - 1 - t * S = 1 / (1 - t) ^ (m + 1) - 1 := hcomb.unique hIH_shift
    have hne : 1 - t ≠ 0 := by
      intro h
      have ht1 : t = 1 := by linarith
      rw [ht1, abs_one] at ht
      exact lt_irrefl _ ht
    have hS_eq : S = 1 / (1 - t) ^ (m + 2) := by
      have h1 : (1 - t) * S = 1 / (1 - t) ^ (m + 1) := by linarith
      have hpow : (1 - t) ^ (m + 2) = (1 - t) ^ (m + 1) * (1 - t) := by ring
      calc
        S = ((1 - t) * S) / (1 - t) := by field_simp
        _ = (1 / (1 - t) ^ (m + 1)) / (1 - t) := by rw [h1]
        _ = 1 / (1 - t) ^ (m + 2) := by rw [hpow]; field_simp
    rwa [← hS_eq]

lemma hasSum_choose_sub_mul_pow {k d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => ((n + 2 * k - d).choose (2 * k) : ℝ) * t ^ n)
      (t ^ d / (1 - t) ^ (2 * k + 1)) := by
  have hbase := (hasSum_choose_mul_pow (2 * k) ht).mul_left (t ^ d)
  have hzero : ∑ i ∈ Finset.range d, ((i + 2 * k - d).choose (2 * k) : ℝ) * t ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hlt : i + 2 * k - d < 2 * k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  have hshift : HasSum (fun n : ℕ => ((n + 2 * k - d).choose (2 * k) : ℝ) * t ^ n)
      (t ^ d * (1 / (1 - t) ^ (2 * k + 1))) := by
    rw [← hasSum_nat_add_iff' d, hzero, sub_zero]
    refine hbase.congr_fun fun r => ?_
    rw [show r + d + 2 * k - d = r + 2 * k by omega, pow_add]
    ring
  simpa [div_eq_mul_inv] using hshift

lemma hasSum_stirling_diagonal {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n)
      ((descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1)) := by
  have hterm : (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n) =
      fun n : ℕ => ∑ d ∈ Finset.Icc 1 k,
        (descentPolynomial k).coeff d * (((n + 2 * k - d).choose (2 * k) : ℝ) * t ^ n) := by
    ext n
    rw [← diagonalPolynomial_eval_eq_stirling hk n, diagonalPolynomial_eval_nat hk n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hterm]
  have hsum : HasSum (fun n : ℕ => ∑ d ∈ Finset.Icc 1 k,
        (descentPolynomial k).coeff d * (((n + 2 * k - d).choose (2 * k) : ℝ) * t ^ n))
      (∑ d ∈ Finset.Icc 1 k,
        (descentPolynomial k).coeff d * (t ^ d / (1 - t) ^ (2 * k + 1))) := by
    refine hasSum_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    exact (hasSum_choose_sub_mul_pow hd.1 hd.2 ht).mul_left _
  have heval : ∑ d ∈ Finset.Icc 1 k,
        (descentPolynomial k).coeff d * (t ^ d / (1 - t) ^ (2 * k + 1)) =
      (descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (descentPolynomial_natDegree_le hk))]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
    rw [descentPolynomial_coeff_zero hk, pow_zero, zero_mul, zero_add]
    have hIcc : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
      ext d; simp [Finset.mem_Ico, Finset.mem_Icc]
    rw [hIcc, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rwa [heval] at hsum

/-! ### Section 4: Evaluation at `t = -1` and Dirichlet Eta Values -/

/-- Closed form value of `∑' n, n^j * t^n` for `t ≠ 1`. -/
noncomputable def powSeriesVal : ℕ → ℝ → ℝ
  | 0, t => 1 / (1 - t)
  | j + 1, t => (t / (1 - t)) * ∑ m ∈ Finset.range (j + 1),
      ((j + 1).choose m : ℝ) * if _ : m ≤ j then powSeriesVal m t else 0

lemma powSeriesVal_zero (t : ℝ) : powSeriesVal 0 t = 1 / (1 - t) := by
  simp [powSeriesVal]

lemma powSeriesVal_succ (j : ℕ) (t : ℝ) :
    powSeriesVal (j + 1) t =
      (t / (1 - t)) * ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * powSeriesVal m t := by
  conv_lhs => unfold powSeriesVal
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [dif_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]

lemma continuousAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) t) : ContinuousAt (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 : ContinuousAt (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : ContinuousAt (fun x => ∑ i ∈ s, f i x) t :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun x =>
      (Finset.sum_insert (f := fun i => f i x) ha).symm)

lemma continuousAt_powSeriesVal : ∀ (j : ℕ) {t : ℝ}, t ≠ 1 → ContinuousAt (powSeriesVal j) t
  | 0, t, ht => by
    rw [show powSeriesVal 0 = fun x : ℝ => 1 / (1 - x) from funext powSeriesVal_zero]
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr ht.symm)
  | j + 1, t, ht => by
    rw [show powSeriesVal (j + 1) = fun x : ℝ =>
        (x / (1 - x)) * ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * powSeriesVal m x
      from funext (powSeriesVal_succ j)]
    have hfrac : ContinuousAt (fun x : ℝ => x / (1 - x)) t :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr ht.symm)
    have hsum : ContinuousAt
        (fun x : ℝ => ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * powSeriesVal m x) t := by
      refine continuousAt_sum _ _ _ fun m hm => ?_
      have hm_lt : m < j + 1 := Finset.mem_range.mp hm
      exact continuousAt_const.mul (continuousAt_powSeriesVal m ht)
    exact hfrac.mul hsum
termination_by j => j

lemma hasSum_pow_mul_pow : ∀ (j : ℕ) {t : ℝ}, |t| < 1 →
    HasSum (fun n : ℕ => (n : ℝ) ^ j * t ^ n) (powSeriesVal j t)
  | 0, t, ht => by
    simpa [powSeriesVal_zero, one_div] using hasSum_geometric_of_abs_lt_one ht
  | j + 1, t, ht => by
    have hsumm : Summable fun n : ℕ => (n : ℝ) ^ (j + 1) * t ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one (j + 1) (by simpa using ht)
    set S := ∑' n : ℕ, (n : ℝ) ^ (j + 1) * t ^ n
    have hS : HasSum (fun n : ℕ => (n : ℝ) ^ (j + 1) * t ^ n) S := hsumm.hasSum
    have hshift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (j + 1) * t ^ (n + 1)) S := by
      have h0 : ∑ i ∈ Finset.range 1, (i : ℝ) ^ (j + 1) * t ^ i = 0 := by simp
      have h := (hasSum_nat_add_iff' 1).mpr hS
      rw [h0, sub_zero] at h
      exact h
    have hbin : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (j + 1) * t ^ (n + 1)) =
        fun n : ℕ => t * ((n : ℝ) ^ (j + 1) * t ^ n) +
          ∑ m ∈ Finset.range (j + 1), t * (((j + 1).choose m : ℝ) * ((n : ℝ) ^ m * t ^ n)) := by
      ext n
      push_cast
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one]
      simp only [one_pow, mul_one]
      rw [add_mul, Finset.sum_mul]
      have h1 : (n : ℝ) ^ (j + 1) * t ^ (n + 1) = t * ((n : ℝ) ^ (j + 1) * t ^ n) := by ring
      have h2 : ∑ m ∈ Finset.range (j + 1),
            (n : ℝ) ^ m * ((j + 1).choose m : ℝ) * t ^ (n + 1) =
          ∑ m ∈ Finset.range (j + 1), t * (((j + 1).choose m : ℝ) * ((n : ℝ) ^ m * t ^ n)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pow_succ]
        ring
      rw [h1, h2, add_comm]
    have hterm1 : HasSum (fun n : ℕ => t * ((n : ℝ) ^ (j + 1) * t ^ n)) (t * S) := hS.mul_left t
    have hterm2 : HasSum
        (fun n : ℕ => ∑ m ∈ Finset.range (j + 1),
          t * (((j + 1).choose m : ℝ) * ((n : ℝ) ^ m * t ^ n)))
        (∑ m ∈ Finset.range (j + 1), t * (((j + 1).choose m : ℝ) * powSeriesVal m t)) := by
      refine hasSum_sum fun m hm => ?_
      have hm_lt : m < j + 1 := Finset.mem_range.mp hm
      exact ((hasSum_pow_mul_pow m ht).mul_left _).mul_left _
    have hrhs := hterm1.add hterm2
    rw [← hbin] at hrhs
    have heq : S = t * S + ∑ m ∈ Finset.range (j + 1),
        t * (((j + 1).choose m : ℝ) * powSeriesVal m t) := hshift.unique hrhs
    have hne : 1 - t ≠ 0 := by
      intro h
      have ht1 : t = 1 := by linarith
      rw [ht1, abs_one] at ht
      exact lt_irrefl _ ht
    have hS_val : S = powSeriesVal (j + 1) t := by
      rw [powSeriesVal_succ]
      have h1 : (1 - t) * S = t * ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * powSeriesVal m t := by
        rw [Finset.mul_sum]
        linarith
      calc
        S = ((1 - t) * S) / (1 - t) := by field_simp
        _ = (t * ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * powSeriesVal m t) / (1 - t) := by
          rw [h1]
        _ = t / (1 - t) * ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * powSeriesVal m t := by
          ring
    rwa [← hS_val]
termination_by j => j

/-- Rational sequence matching `-etaValue j` for `j ≥ 1`, with `etaSeq 0 = 1 / 2`. -/
def etaSeq : ℕ → ℚ
  | 0 => 1 / 2
  | j + 1 => (1 - (2 : ℚ) ^ (j + 2)) * bernoulli' (j + 2) / (j + 2)

lemma etaSeq_cast_eq_neg_etaValue {j : ℕ} (hj : 0 < j) :
    ((etaSeq j : ℚ) : ℝ) = -etaValue j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold etaValue
  simp only [etaSeq]
  rw [riemannZeta_neg_nat_eq_bernoulli' (m + 1)]
  have hcast : ((1 - (2 : ℂ) ^ (m + 1 + 1)) * (-↑(bernoulli' (m + 1 + 1)) / (↑(m + 1) + 1))) =
      ((-(((1 - (2 : ℚ) ^ (m + 2)) * bernoulli' (m + 2) / (m + 2) : ℚ) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcast, Complex.neg_re, Complex.ofReal_re]
  ring

lemma rescale_two_exp :
    PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ * PowerSeries.exp ℚ := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mul, PowerSeries.coeff_exp,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (PowerSeries.exp ℚ) *
          PowerSeries.coeff (n - m) (PowerSeries.exp ℚ) =
        ((n.choose m : ℚ) / (n.factorial : ℚ)) := by
    intro m hm
    rw [Finset.mem_range] at hm
    rw [PowerSeries.coeff_exp, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ hm)
    have hfac_q : ((n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ)) = (n.factorial : ℚ) := by
      exact_mod_cast hfac
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnm_ne : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum_choose : (∑ m ∈ Finset.range (n + 1), (n.choose m : ℚ)) = (2 : ℚ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum_choose]
  simp [Algebra.algebraMap_self, div_eq_mul_inv, mul_comm]

lemma bernoulli_sub_rescale_mul_exp_add_one :
    (bernoulliPowerSeries ℚ - PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) *
        (PowerSeries.exp ℚ + 1) =
      PowerSeries.X := by
  set B1 := bernoulliPowerSeries ℚ
  set E := PowerSeries.exp ℚ
  have h1 : B1 * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2_raw := congrArg (PowerSeries.rescale (2 : ℚ)) h1
  rw [map_mul, map_sub, map_one, rescale_two_exp, PowerSeries.rescale_X] at h2_raw
  have hprod : ((B1 - PowerSeries.rescale (2 : ℚ) B1) * (E + 1)) * (E - 1) =
      PowerSeries.X * (E - 1) := by
    calc
      ((B1 - PowerSeries.rescale (2 : ℚ) B1) * (E + 1)) * (E - 1)
          = B1 * (E - 1) * (E + 1) - PowerSeries.rescale (2 : ℚ) B1 * (E * E - 1) := by ring
      _ = PowerSeries.X * (E + 1) - PowerSeries.C (2 : ℚ) * PowerSeries.X := by rw [h1, h2_raw]
      _ = PowerSeries.X * (E - 1) := by
        rw [show PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) from map_ofNat (PowerSeries.C (R := ℚ)) 2]
        ring
  have hne : E - 1 ≠ 0 := by
    intro h
    have hcoeff := congrArg (PowerSeries.coeff 1) h
    simp [E, PowerSeries.coeff_exp] at hcoeff
  exact mul_right_cancel₀ hne hprod

lemma etaSeq_recurrence (j : ℕ) :
    etaSeq (j + 1) = -(1 / 2 : ℚ) * ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℚ) * etaSeq m := by
  let W : PowerSeries ℚ := PowerSeries.mk fun r => etaSeq r / (r.factorial : ℚ)
  have hW_eq : bernoulliPowerSeries ℚ - PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) =
      PowerSeries.X * W := by
    ext n
    cases n with
    | zero =>
      simp only [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_X, PowerSeries.coeff_rescale]
      simp
    | succ r =>
      rw [map_sub, PowerSeries.coeff_rescale, mul_comm PowerSeries.X W,
        show PowerSeries.X = (PowerSeries.X : PowerSeries ℚ) ^ 1 from (pow_one _).symm,
        PowerSeries.coeff_mul_X_pow W 1 r, PowerSeries.coeff_mk]
      simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply]
      cases r with
      | zero =>
        simp [etaSeq, bernoulli_one]
        ring
      | succ m =>
        rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
        simp only [etaSeq]
        have hfac : ((m + 2).factorial : ℚ) = ((m + 2 : ℕ) : ℚ) * ((m + 1).factorial : ℚ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        rw [hfac]
        have hm1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
        push_cast
        ring
  have hmul : PowerSeries.X * (W * (PowerSeries.exp ℚ + 1)) = PowerSeries.X * 1 := by
    rw [← mul_assoc, ← hW_eq, bernoulli_sub_rescale_mul_exp_add_one, mul_one]
  have hW_prod : W * (PowerSeries.exp ℚ + 1) = 1 :=
    mul_left_cancel₀ PowerSeries.X_ne_zero hmul
  have hcoeff := congrArg (PowerSeries.coeff (j + 1)) hW_prod
  rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hcoeff
  have hlast : PowerSeries.coeff (j + 1) W * PowerSeries.coeff (j + 1 - (j + 1)) (PowerSeries.exp ℚ + 1) =
      2 * (etaSeq (j + 1) / ((j + 1).factorial : ℚ)) := by
    rw [Nat.sub_self, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_exp,
      PowerSeries.coeff_one, if_pos rfl]
    simp [Algebra.algebraMap_self]
    ring
  have hrest : ∀ m ∈ Finset.range (j + 1),
      PowerSeries.coeff m W * PowerSeries.coeff (j + 1 - m) (PowerSeries.exp ℚ + 1) =
        ((j + 1).choose m : ℚ) * etaSeq m / ((j + 1).factorial : ℚ) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hne0 : j + 1 - m ≠ 0 := by omega
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_exp, PowerSeries.coeff_one, if_neg hne0, add_zero]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hm)
    have hfac_q : (((j + 1).choose m : ℚ) * (m.factorial : ℚ) * ((j + 1 - m).factorial : ℚ)) =
        ((j + 1).factorial : ℚ) := by
      exact_mod_cast hfac
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hjm_ne : ((j + 1 - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_ne : ((j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    rw [← hfac_q]
    ring
  rw [hlast, Finset.sum_congr rfl hrest, ← Finset.sum_div] at hcoeff
  have hj_ne : ((j + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h := congrArg (· * ((j + 1).factorial : ℚ)) hcoeff
  field_simp at h
  linarith

lemma powSeriesVal_neg_one (j : ℕ) : powSeriesVal j (-1) = ((etaSeq j : ℚ) : ℝ) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [powSeriesVal_zero]
      simp [etaSeq]
      norm_num
    | succ j =>
      rw [powSeriesVal_succ]
      have hsum : ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * powSeriesVal m (-1) =
          ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * ((etaSeq m : ℚ) : ℝ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [ih m (Finset.mem_range.mp hm)]
      rw [hsum]
      have hrec : ((etaSeq (j + 1) : ℚ) : ℝ) =
          (-(1 / 2 : ℝ)) * ∑ m ∈ Finset.range (j + 1), ((j + 1).choose m : ℝ) * ((etaSeq m : ℚ) : ℝ) := by
        have h := congrArg (Rat.cast (K := ℝ)) (etaSeq_recurrence j)
        push_cast at h
        exact h
      rw [hrec]
      ring

lemma diagonalPolynomial_natDegree_le (k : ℕ) : (diagonalPolynomial k).natDegree ≤ 2 * k := by
  unfold diagonalPolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hdeg : ∀ r ∈ Finset.range (2 * k),
      (Polynomial.X + Polynomial.C ((r : ℝ) + 1 - (d : ℝ))).natDegree ≤ 1 := by
    intro r _
    calc
      (Polynomial.X + Polynomial.C ((r : ℝ) + 1 - (d : ℝ))).natDegree
          ≤ Polynomial.X.natDegree ⊔ (Polynomial.C ((r : ℝ) + 1 - (d : ℝ))).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ ≤ 1 := by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega
  exact (Finset.sum_le_sum hdeg).trans (by simp)

lemma diagonalPolynomial_coeff_zero {k : ℕ} (hk : 0 < k) :
    (diagonalPolynomial k).coeff 0 = 0 := by
  have h := diagonalPolynomial_eval_eq_stirling hk 0
  have hst0 : Nat.stirlingSecond (0 + k) 0 = 0 := by
    rw [Nat.zero_add, show k = (k - 1).succ by omega]
    exact Nat.stirlingSecond_succ_zero (k - 1)
  rw [hst0, Nat.cast_zero] at h
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h

lemma descentPolynomial_eval_neg_one {k : ℕ} (hk : 0 < k) :
    (descentPolynomial k).eval (-1) =
      -(2 : ℝ) ^ (2 * k + 1) *
        (∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * etaValue j) := by
  have hid : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      (descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1) =
        ∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * powSeriesVal j t := by
    intro t ht
    have htabs : |t| < 1 := abs_lt.mpr ht
    have h1 := hasSum_stirling_diagonal hk htabs
    have h2 : HasSum (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n)
        (∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * powSeriesVal j t) := by
      have hterm : (fun n : ℕ => (Nat.stirlingSecond (n + k) n : ℝ) * t ^ n) =
          fun n : ℕ => ∑ j ∈ Finset.range (2 * k + 1),
            (diagonalPolynomial k).coeff j * ((n : ℝ) ^ j * t ^ n) := by
        ext n
        rw [← diagonalPolynomial_eval_eq_stirling hk n,
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (diagonalPolynomial_natDegree_le k)),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hterm]
      refine hasSum_sum fun j _ => (hasSum_pow_mul_pow j htabs).mul_left _
    exact h1.unique h2
  let f1 : ℝ → ℝ := fun t => (descentPolynomial k).eval t / (1 - t) ^ (2 * k + 1)
  let f2 : ℝ → ℝ := fun t =>
    ∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * powSeriesVal j t
  have hf1_cont : ContinuousAt f1 (-1) :=
    (descentPolynomial k).continuous.continuousAt.div
      ((continuousAt_const.sub continuousAt_id).pow (2 * k + 1))
      (by norm_num)
  have hf2_cont : ContinuousAt f2 (-1) := by
    refine continuousAt_sum _ _ _ fun j _ => ?_
    exact continuousAt_const.mul (continuousAt_powSeriesVal j (by norm_num))
  have hmem_cl : (-1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num)]
    simp
  have : (nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
  have ht1 : Filter.Tendsto f1 (nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 1)) (nhds (f1 (-1))) :=
    hf1_cont.continuousWithinAt.tendsto
  have ht2 : Filter.Tendsto f2 (nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 1)) (nhds (f2 (-1))) :=
    hf2_cont.continuousWithinAt.tendsto
  have ht1' : Filter.Tendsto f2 (nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 1)) (nhds (f1 (-1))) :=
    ht1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => hid t ht)
  have hlim : f1 (-1) = f2 (-1) := tendsto_nhds_unique ht1' ht2
  have hf2_val : f2 (-1) =
      -(∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * etaValue j) := by
    dsimp [f2]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
    simp only [diagonalPolynomial_coeff_zero hk, zero_mul, zero_add]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [powSeriesVal_neg_one j, etaSeq_cast_eq_neg_etaValue hj.1]
    ring
  rw [hf2_val] at hlim
  have hpow : (1 - (-1 : ℝ)) ^ (2 * k + 1) = (2 : ℝ) ^ (2 * k + 1) := by norm_num
  dsimp [f1] at hlim
  rw [hpow] at hlim
  have h2ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
  calc
    (descentPolynomial k).eval (-1)
        = ((descentPolynomial k).eval (-1) / (2 : ℝ) ^ (2 * k + 1)) * (2 : ℝ) ^ (2 * k + 1) := by
          field_simp
    _ = (-(∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * etaValue j)) *
          (2 : ℝ) ^ (2 * k + 1) := by rw [hlim]
    _ = -(2 : ℝ) ^ (2 * k + 1) *
          (∑ j ∈ Finset.range (2 * k + 1), (diagonalPolynomial k).coeff j * etaValue j) := by ring

end MO308107Proof

open OMA.S_mo_308107 MO308107Proof

theorem OMA.solution : type_of% @OMA.S_mo_308107.main := by
  intro k hk
  exact ⟨diagonalPolynomial_eval_eq_stirling hk,
    fun t ht => hasSum_stirling_diagonal hk ht,
    descentPolynomial_eval_neg_one hk⟩
