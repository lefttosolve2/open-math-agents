import OMAReductions.R_arxiv_1809_08324_R2

-- Credit: @para1lel

namespace OMA.R_arxiv_1809_08324_R2_H2_R1

/-!
If either side has at most `k` vertices, choose one outgoing arc per vertex.
Iteration of the two-step successor on that side repeats a vertex within `k`
steps, giving the desired alternating closed walk. Otherwise thin every row
on each side to the minimum outdegree on that side. Duplicating each vertex
once for every vertex on the opposite side makes both parts the same size.
This preserves each normalized outdegree, and a closed walk in the enlarged
graph projects to a closed walk of the same length. The remaining equal-size,
uniform-outdegree cases split by the parity of `k`.
-/

private theorem orbitRepeat {V : Type} [Fintype V] [Nonempty V] (f : V → V) {k : ℕ}
    (small : Fintype.card V ≤ k) :
    ∃ i j : ℕ, i < j ∧ j ≤ k ∧ ∃ x, f^[i] x = f^[j] x := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k + 1) => f^[i.val] x) (by simpa using Nat.lt_succ_of_le small)
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact ⟨i, j, hij, by omega, x, he⟩
  · exact (hne (Fin.ext hij)).elim
  · exact ⟨j, i, hij, by omega, x, he.symm⟩

private theorem shortOfSmall {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (r : A → B → Prop) (s : B → A → Prop) {k : ℕ}
    (existsR : ∀ a, ∃ b, r a b) (existsS : ∀ b, ∃ a, s b a)
    (small : Fintype.card A ≤ k ∨ Fintype.card B ≤ k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
      ∀ i < j, r (a i) (b i) ∧ s (b i) (a (i + 1)) := by
  classical
  choose R hR using existsR
  choose S hS using existsS
  rcases small with smallA | smallB
  · let f := S ∘ R
    obtain ⟨i, j, hij, hj, x, he⟩ := orbitRepeat f smallA
    let a (n : ℕ) := f^[n + i] x
    let b (n : ℕ) := R (a n)
    have step (n : ℕ) : a (n + 1) = S (b n) := by
      unfold a b
      rw [show n + 1 + i = (n + i).succ by omega, Function.iterate_succ_apply']
      rfl
    refine ⟨j - i, by omega, by omega, a, b, ?_, ?_⟩
    · simpa [a, Nat.sub_add_cancel hij.le] using he.symm
    · intro n _
      exact ⟨hR _, step n ▸ hS _⟩
  · let f := R ∘ S
    obtain ⟨i, j, hij, hj, x, he⟩ := orbitRepeat f smallB
    let c (n : ℕ) := f^[n + i] x
    let a (n : ℕ) := S (c n)
    let b (n : ℕ) := c (n + 1)
    have step (n : ℕ) : b n = R (a n) := by
      unfold b a c
      rw [show n + 1 + i = (n + i).succ by omega, Function.iterate_succ_apply']
      rfl
    refine ⟨j - i, by omega, by omega, a, b, ?_, ?_⟩
    · exact congrArg S (by simpa [c, Nat.sub_add_cancel hij.le] using he.symm)
    · intro n _
      exact ⟨(step n).symm ▸ hR _, hS _⟩

private theorem uniformRows {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (r : A → B → Prop) [∀ a, DecidablePred (r a)] :
    ∃ d : ℕ, (∃ a, (Finset.univ.filter (r a)).card = d) ∧
      ∃ rows : A → Finset B, (∀ a, (rows a).card = d) ∧ ∀ a b, b ∈ rows a → r a b := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨a, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset A)
    (fun a => (Finset.univ.filter (r a)).card) ⟨a₀, Finset.mem_univ a₀⟩
  let d := (Finset.univ.filter (r a)).card
  have chooseRows (a' : A) : ∃ row ⊆ Finset.univ.filter (r a'), row.card = d :=
    Finset.exists_subset_card_eq (hmin a' (Finset.mem_univ a'))
  choose rows incl size using chooseRows
  exact ⟨d, ⟨a, rfl⟩, rows, size, fun a b hb => (Finset.mem_filter.mp (incl a hb)).2⟩

/-- Balanced parts and uniform outdegrees when the cycle-length parameter is even. -/
def H1 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → Even k → ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B],
    k < Fintype.card A → Fintype.card A = Fintype.card B →
    ∀ (R : A → Finset B) (S : B → Finset A) (p q : ℕ), 0 < p → 0 < q →
      (∀ a, (R a).card = p) → (∀ b, (S b).card = q) →
      Fintype.card A < k * q + p →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, b i ∈ R (a i) ∧ a (i + 1) ∈ S (b i)

/-- Balanced parts and uniform outdegrees when the cycle-length parameter is odd. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → Odd k → ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B],
    k < Fintype.card A → Fintype.card A = Fintype.card B →
    ∀ (R : A → Finset B) (S : B → Finset A) (p q : ℕ), 0 < p → 0 < q →
      (∀ a, (R a).card = p) → (∀ b, (S b).card = q) →
      Fintype.card A < k * q + p →
      ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ (a : ℕ → A) (b : ℕ → B), a j = a 0 ∧
        ∀ i < j, b i ∈ R (a i) ∧ a (i + 1) ∈ S (b i)

theorem main : H1 → H2 → OMA.R_arxiv_1809_08324_R2.H2 := by
  intro evenCase oddCase k hk α β hα hβ hsum A B _ _ _ _ r s _ _ lowerR lowerS
  classical
  have sizeA : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have sizeB : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have positiveR (a : A) : 0 < (Finset.univ.filter (r a)).card := by
    exact_mod_cast (mul_pos hβ sizeB).trans_le (lowerR a)
  have positiveS (b : B) : 0 < (Finset.univ.filter (s b)).card := by
    exact_mod_cast (mul_pos hα sizeA).trans_le (lowerS b)
  by_cases small : Fintype.card A ≤ k ∨ Fintype.card B ≤ k
  · apply shortOfSmall r s _ _ small
    · intro a
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (positiveR a)
      exact ⟨b, (Finset.mem_filter.mp hb).2⟩
    · intro b
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (positiveS b)
      exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  push Not at small
  obtain ⟨p, ⟨a₀, pa⟩, R, degreeR, subR⟩ := uniformRows r
  obtain ⟨q, ⟨b₀, qb⟩, S, degreeS, subS⟩ := uniformRows s
  have hp : 0 < p := pa ▸ positiveR a₀
  have hq : 0 < q := qb ▸ positiveS b₀
  have hβ' : β * (Fintype.card B : ℝ) ≤ (p : ℝ) := by simpa [pa] using lowerR a₀
  have hα' : α * (Fintype.card A : ℝ) ≤ (q : ℝ) := by simpa [qb] using lowerS b₀
  have hscale := mul_lt_mul_of_pos_right hsum (mul_pos sizeA sizeB)
  have hR := mul_le_mul_of_nonneg_right hβ' sizeA.le
  have hS := mul_le_mul_of_nonneg_right hα' (show 0 ≤ (k : ℝ) * (Fintype.card B : ℝ) by positivity)
  have hbound : Fintype.card A * Fintype.card B < k * q * Fintype.card B + p * Fintype.card A := by
    have hreal : (Fintype.card A : ℝ) * Fintype.card B <
        (k : ℝ) * q * Fintype.card B + (p : ℝ) * Fintype.card A := by
      nlinarith only [hscale, hR, hS]
    exact_mod_cast hreal
  let R' (x : A × B) : Finset (B × A) := R x.1 ×ˢ Finset.univ
  let S' (y : B × A) : Finset (A × B) := S y.1 ×ˢ Finset.univ
  have degreeR' (x) : (R' x).card = p * Fintype.card A := by
    simp [R', Finset.card_product, degreeR]
  have degreeS' (y) : (S' y).card = q * Fintype.card B := by
    simp [S', Finset.card_product, degreeS]
  have larger : k < Fintype.card (A × B) := by
    rw [Fintype.card_prod]
    exact small.1.trans_le (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have balance : Fintype.card (A × B) = Fintype.card (B × A) :=
    Fintype.card_congr (Equiv.prodComm A B)
  have dense : Fintype.card (A × B) < k * (q * Fintype.card B) + p * Fintype.card A := by
    simpa only [Fintype.card_prod, Nat.mul_assoc] using hbound
  have hp' := Nat.mul_pos hp (Fintype.card_pos (α := A))
  have hq' := Nat.mul_pos hq (Fintype.card_pos (α := B))
  have packed : ∃ j, 1 ≤ j ∧ j ≤ k ∧
      ∃ (a : ℕ → A × B) (b : ℕ → B × A), a j = a 0 ∧
        ∀ i < j, b i ∈ R' (a i) ∧ a (i + 1) ∈ S' (b i) := by
    rcases Nat.even_or_odd k with h | h
    · exact evenCase k hk h (A × B) (B × A) larger balance R' S' _ _ hp' hq' degreeR' degreeS' dense
    · exact oddCase k hk h (A × B) (B × A) larger balance R' S' _ _ hp' hq' degreeR' degreeS' dense
  obtain ⟨j, hj, hjk, a, b, he, hwalk⟩ := packed
  refine ⟨j, hj, hjk, Prod.fst ∘ a, Prod.fst ∘ b, congrArg Prod.fst he, ?_⟩
  intro i hi
  exact ⟨subR _ _ (Finset.mem_product.mp (hwalk i hi).1).1,
    subS _ _ (Finset.mem_product.mp (hwalk i hi).2).1⟩

end OMA.R_arxiv_1809_08324_R2_H2_R1
