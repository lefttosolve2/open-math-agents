import OMAStatements.S_arxiv_2611_17465

/-!
# Dimension Bounds for Higher Bruhat Orders (Poliakova, Theorems 14 and 15)

This file proves Poliakova's order-dimension bounds for the higher Bruhat orders
`B(n, k)` under both the inclusion order and the single-step flip order:

1. **Inclusion order (`2 <= k`, `k + 1 <= n`)**:
   - Lower bound: a modular level set of `(k + 1)`-subsets with fixed coordinate sum
     mod `n` forms a standard example of size at least `choose n (k + 1) / n`.
   - Upper bound: any left/right `k`-cover `(L, R)` yields an order-embedding of the
     inclusion order into `|L| + |R|` binary-weighted chains, giving
     `orderDimension inclusion <= turanLR n k`.
   - Turan-type bound: double counting over permutations of `Fin n` establishes
     `(1 + (k + 1) / 2) * turanLR n k <= 2 * choose n k`.

2. **Flip order (`3 <= k`, `2 * k + 2 <= n`)**:
   - Acyclicity of packet orders (Ziegler's Theorem 4.1) and order-reversal symmetry
     for consistent families.
   - Local 2k-cycle obstruction for the gap pair `(x_{AB}, y_{AB})` restricted to
     `A union B` (card `2 * k + 2`).
   - Global extension of `(x_{AB}, y_{AB})` via greedy left and right trails
     `tauLeft`, `tauRight` and a global orientation `W` verifying cross comparisons
     whenever `not coordLE A C` or `not coordLE D B`.
   - Pigeonhole on `delta(A, B) = sum B - sum A` over `(blockL n (n / 2))` and
     `(blockR n (n / 2))` produces a standard example of size at least
     `choose (n / 2) (k + 1) * choose ((n + 1) / 2) (k + 1) / ((k + 1) * (n - (2 * k + 2)) + 1)`.
-/

namespace OMA.P_arxiv_2611_17465

open OMA.S_arxiv_2611_17465

/-! ### General order dimension helpers -/

lemma orderDimension_set_nonempty_of_po {P : Type} [Fintype P] (r : P → P → Prop)
    (hrefl : ∀ x, r x x) (htrans : ∀ x y z, r x y → r y z → r x z)
    (hanti : ∀ x y, r x y → r y x → x = y) :
    {d : ℕ | ∃ code : P → Fin d → ℕ, Function.Injective code ∧
      ∀ x y, r x y ↔ ∀ i, code x i ≤ code y i}.Nonempty := by
  classical
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let code : P → Fin (Fintype.card P) → ℕ := fun x i => if r x (e.symm i) then 0 else 1
  have hiff : ∀ x y, r x y ↔ ∀ i, code x i ≤ code y i := by
    intro x y
    constructor
    · intro hxy i
      dsimp only [code]
      by_cases hx : r x (e.symm i)
      · simp [hx]
      · by_cases hy : r y (e.symm i)
        · exact absurd (htrans x y (e.symm i) hxy hy) hx
        · simp [hx, hy]
    · intro h
      have hy := h (e y)
      dsimp only [code] at hy
      simp only [Equiv.symm_apply_apply, hrefl y, ↓reduceIte] at hy
      by_contra hn
      simp [hn] at hy
  refine ⟨Fintype.card P, code, ?_, hiff⟩
  intro x y hxy
  have h1 : r x y := (hiff x y).mpr (fun i => by rw [hxy])
  have h2 : r y x := (hiff y x).mpr (fun i => by rw [hxy])
  exact hanti x y h1 h2

lemma standard_example_le_orderDimension {P α : Type} [Fintype P] [DecidableEq α]
    (r : P → P → Prop)
    (hne : {d : ℕ | ∃ code : P → Fin d → ℕ, Function.Injective code ∧
      ∀ x y, r x y ↔ ∀ i, code x i ≤ code y i}.Nonempty)
    (S : Finset α) (x y : α → P)
    (hdiag : ∀ a ∈ S, ¬ r (x a) (y a))
    (hoff : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r (x a) (y b)) :
    S.card ≤ orderDimension r := by
  apply le_csInf hne
  rintro d ⟨code, _, hcode⟩
  by_cases hd : d = 0
  · subst hd
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have hn := hdiag a ha
      rw [hcode] at hn
      exact hn (fun i => Fin.elim0 i)
    simp [hS]
  · have hex : ∀ a ∈ S, ∃ i : Fin d, code (y a) i < code (x a) i := by
      intro a ha
      have hn := hdiag a ha
      rw [hcode] at hn
      push Not at hn
      exact hn
    classical
    choose f hf using hex
    let g : α → Fin d := fun a => if h : a ∈ S then f a h else ⟨0, Nat.pos_of_ne_zero hd⟩
    have hinj : Set.InjOn g S := by
      intro a ha b hb hab
      have ha' : a ∈ S := ha
      have hb' : b ∈ S := hb
      dsimp only [g] at hab
      rw [dif_pos ha', dif_pos hb'] at hab
      by_contra hne_ab
      have h1 : code (x a) (f a ha') ≤ code (y b) (f a ha') := (hcode _ _).mp (hoff a ha' b hb' hne_ab) _
      have h2 : code (x b) (f a ha') ≤ code (y a) (f a ha') := (hcode _ _).mp (hoff b hb' a ha' (Ne.symm hne_ab)) _
      have h3 : code (y a) (f a ha') < code (x a) (f a ha') := hf a ha'
      have h4 : code (y b) (f b hb') < code (x b) (f b hb') := hf b hb'
      rw [← hab] at h4
      omega
    calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := by simp

/-! ### Part 1a: Modular level set lower bound for inclusion order -/

def elemSum {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  ∑ a ∈ A, a.val

lemma elemSum_erase {n : ℕ} {M : Finset (Fin n)} {i : Fin n} (hi : i ∈ M) :
    elemSum (M.erase i) + i.val = elemSum M := by
  unfold elemSum
  exact Finset.sum_erase_add M (fun a : Fin n => a.val) hi

lemma sub_div_of_le_mod {S a n : ℕ} (hn : 0 < n) (h : a ≤ S % n) :
    (S - a) / n = S / n ∧ (S - a) % n = S % n - a := by
  have h1 := Nat.div_add_mod S n
  have h2 := Nat.mod_lt S hn
  have h3 : S - a = n * (S / n) + (S % n - a) := by omega
  have h4 : S % n - a < n := by omega
  have hdiv : (S - a) / n = S / n := by
    rw [h3, Nat.mul_add_div hn, Nat.div_eq_of_lt h4, add_zero]
  have hmod : (S - a) % n = S % n - a := by
    rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt h4]
  exact ⟨hdiv, hmod⟩

lemma sub_div_of_mod_lt {S a n : ℕ} (hn : 0 < n) (han : a < n) (haS : a ≤ S) (h : S % n < a) :
    1 ≤ S / n ∧ (S - a) / n = S / n - 1 ∧ (S - a) % n = n + S % n - a := by
  have h1 := Nat.div_add_mod S n
  have h2 := Nat.mod_lt S hn
  have hpos : 1 ≤ S / n := Nat.pos_of_ne_zero fun hz => by
    rw [hz, mul_zero, zero_add] at h1
    omega
  have h3 : S - a = n * (S / n - 1) + (n + S % n - a) := by
    have hmul : n * (S / n) = n * (S / n - 1) + n := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, mul_add, mul_one]
    omega
  have h4 : n + S % n - a < n := by omega
  have hdiv : (S - a) / n = S / n - 1 := by
    rw [h3, Nat.mul_add_div hn, Nat.div_eq_of_lt h4, add_zero]
  have hmod : (S - a) % n = n + S % n - a := by
    rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt h4]
  exact ⟨hpos, hdiv, hmod⟩

lemma mod_eq_iff_add_sub_mod_eq_zero {a c n : ℕ} (hc : c < n) :
    a % n = c ↔ (a + n - c) % n = 0 := by
  have hn : 0 < n := by omega
  have h1 := Nat.div_add_mod a n
  have h2 := Nat.mod_lt a hn
  constructor
  · intro heq
    have : a + n - c = n * (a / n + 1) := by
      rw [mul_add, mul_one]; omega
    rw [this, Nat.mul_mod_right]
  · intro h0
    have hdiv : n ∣ (a + n - c) := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨q, hq⟩ := hdiv
    -- a + n - c = n * q, a = n * (a / n) + a % n
    -- So (a % n + n - c) = n * (q - a / n) or similar
    by_cases hle : c ≤ a % n
    · have h3 : a + n - c = n * (a / n + 1) + (a % n - c) := by
        rw [mul_add, mul_one]; omega
      have h4 : a % n - c < n := by omega
      rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt h4] at h0
      omega
    · have h3 : a + n - c = n * (a / n) + (n + a % n - c) := by omega
      have h4 : n + a % n - c < n := by omega
      rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt h4] at h0
      omega

lemma modular_consistent {n k : ℕ} (hn : 0 < n) (c : ℕ) (hc : c < n)
    (E : Finset (Finset (Fin n)))
    (hE : ∀ A ∈ E, A.card = k + 1 ∧ elemSum A % n = c) :
    IsConsistent n k ((((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter
      fun A => elemSum A % n ≠ c ∧ ((elemSum A + n - c) / n) % 2 = 0) ∪ E) := by
  set base := ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter
    fun A => elemSum A % n ≠ c ∧ ((elemSum A + n - c) / n) % 2 = 0
  set X := base ∪ E
  constructor
  · intro A hA
    rcases Finset.mem_union.mp hA with hb | he
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
    · exact (hE A he).1
  · intro M hM
    have hmem : ∀ A, A.card = k + 1 →
        (A ∈ X ↔ (elemSum A % n ≠ c ∧ ((elemSum A + n - c) / n) % 2 = 0) ∨ A ∈ E) := by
      intro A hAc
      simp only [X, base, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, hAc]
    set S := elemSum M + n - c
    have hv : ∀ i ∈ M, elemSum (M.erase i) + n - c = S - i.val := by
      intro i hi
      have h1 := elemSum_erase hi
      omega
    have hleS : ∀ i ∈ M, i.val ≤ S := by
      intro i hi
      have h1 := elemSum_erase hi
      omega
    have hmod : ∀ i ∈ M, (elemSum (M.erase i) % n = c ↔ (S - i.val) % n = 0) := by
      intro i hi
      rw [mod_eq_iff_add_sub_mod_eq_zero hc, hv i hi]
    by_cases hpar : (S / n) % 2 = 0
    · right
      intro i hi j hj hij hXj
      have hci : (M.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hM]; omega
      have hcj : (M.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hM]; omega
      rw [hmem _ hci]
      rw [hmem _ hcj] at hXj
      have hij' : i.val < j.val := hij
      have hltj : j.val ≤ S % n := by
        by_contra hgt
        push Not at hgt
        obtain ⟨hpos, hdiv, hmodj⟩ := sub_div_of_mod_lt hn j.isLt (hleS j hj) hgt
        rcases hXj with ⟨_, hq⟩ | he
        · rw [hv j hj, hdiv] at hq
          omega
        · have h0 := (hmod j hj).mp (hE _ he).2
          rw [hmodj] at h0
          have := j.isLt
          omega
      obtain ⟨hdivi, hmodi⟩ := sub_div_of_le_mod hn (le_trans (le_of_lt hij') hltj)
      left
      refine ⟨fun heq => ?_, ?_⟩
      · have h0 := (hmod i hi).mp heq
        rw [hmodi] at h0
        omega
      · rw [hv i hi, hdivi]
        exact hpar
    · left
      intro i hi j hj hij hXi
      have hci : (M.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hM]; omega
      have hcj : (M.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hM]; omega
      rw [hmem _ hcj]
      rw [hmem _ hci] at hXi
      have hij' : i.val < j.val := hij
      have hgei : S % n ≤ i.val := by
        by_contra hlt
        push Not at hlt
        obtain ⟨hdiv, hmodi⟩ := sub_div_of_le_mod hn (le_of_lt hlt)
        rcases hXi with ⟨_, hq⟩ | he
        · rw [hv i hi, hdiv] at hq
          exact hpar hq
        · have h0 := (hmod i hi).mp (hE _ he).2
          rw [hmodi] at h0
          omega
      obtain ⟨hpos, hdivj, hmodj⟩ := sub_div_of_mod_lt hn j.isLt (hleS j hj) (lt_of_le_of_lt hgei hij')
      left
      refine ⟨fun heq => ?_, ?_⟩
      · have h0 := (hmod j hj).mp heq
        rw [hmodj] at h0
        have := j.isLt
        omega
      · rw [hv j hj, hdivj]
        omega

lemma inclusion_lower_bound (n k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    Nat.choose n (k + 1) ≤ n * orderDimension (@inclusion n k) := by
  classical
  have hn : 0 < n := by omega
  let U := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
  have hUcard : U.card = Nat.choose n (k + 1) := by simp [U]
  have hsum : ∑ c ∈ Finset.range n, (U.filter fun A => elemSum A % n = c).card = U.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext A
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hA, _⟩ => hA, fun hA => ⟨elemSum A % n, Nat.mod_lt _ hn, hA, rfl⟩⟩
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro A h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex : ∃ c ∈ Finset.range n, U.card ≤ n * (U.filter fun A => elemSum A % n = c).card := by
    by_contra h
    push Not at h
    have hlt : ∑ c ∈ Finset.range n, n * (U.filter fun A => elemSum A % n = c).card <
        ∑ _c ∈ Finset.range n, U.card := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      intro c hc
      exact h c hc
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc_mem, hc_bound⟩ := hex
  have hc : c < n := Finset.mem_range.mp hc_mem
  set S := U.filter fun A => elemSum A % n = c
  set base := U.filter fun A => elemSum A % n ≠ c ∧ ((elemSum A + n - c) / n) % 2 = 0
  have hdisj : Disjoint base S := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2
  have hcons : ∀ E ⊆ S, IsConsistent n k (base ∪ E) := by
    intro E hES
    apply modular_consistent hn c hc E
    intro A hAE
    have hAS := hES hAE
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAS).1).2,
      (Finset.mem_filter.mp hAS).2⟩
  let x : Finset (Fin n) → Consistent n k := fun A =>
    if h : A ∈ S then ⟨base ∪ {A}, hcons {A} (Finset.singleton_subset_iff.mpr h)⟩
    else ⟨base ∪ ∅, hcons ∅ (Finset.empty_subset S)⟩
  let y : Finset (Fin n) → Consistent n k := fun A =>
    ⟨base ∪ (S.erase A), hcons (S.erase A) (Finset.erase_subset A S)⟩
  have hne : {d : ℕ | ∃ code : Consistent n k → Fin d → ℕ, Function.Injective code ∧
      ∀ u v, inclusion u v ↔ ∀ i, code u i ≤ code v i}.Nonempty :=
    orderDimension_set_nonempty_of_po (@inclusion n k)
      (fun _ => Finset.Subset.refl _)
      (fun _ _ _ h1 h2 => Finset.Subset.trans h1 h2)
      (fun _ _ h1 h2 => Subtype.ext (Finset.Subset.antisymm h1 h2))
  have hdim : S.card ≤ orderDimension (@inclusion n k) := by
    apply standard_example_le_orderDimension (@inclusion n k) hne S x y
    · intro A hA hsub
      simp only [x, y, hA, ↓reduceDIte, inclusion] at hsub
      have hA_in : A ∈ base ∪ {A} := Finset.mem_union_right _ (Finset.mem_singleton_self A)
      have hA_in2 := hsub hA_in
      rcases Finset.mem_union.mp hA_in2 with hb | he
      · exact Finset.disjoint_left.mp hdisj hb hA
      · exact (Finset.mem_erase.mp he).1 rfl
    · intro A hA B _ hAB
      simp only [x, y, hA, ↓reduceDIte, inclusion]
      intro Z hZ
      rcases Finset.mem_union.mp hZ with hb | hs
      · exact Finset.mem_union_left _ hb
      · rw [Finset.mem_singleton.mp hs]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hAB, hA⟩)
  calc Nat.choose n (k + 1) = U.card := hUcard.symm
    _ ≤ n * S.card := hc_bound
    _ ≤ n * orderDimension (@inclusion n k) := Nat.mul_le_mul_left n hdim

/-! ### Part 1b: Long left and right coordinates (`orderDimension ≤ turanLR`) -/

def leftCoord {n k : ℕ} (Q : Finset (Fin n)) (X : Consistent n k) : ℕ :=
  ∑ x : Fin n, if x ∉ Q ∧ (∃ y ∈ Q, x < y) ∧ insert x Q ∈ X.val then 2 ^ x.val else 0

def rightCoord {n k : ℕ} (Q : Finset (Fin n)) (X : Consistent n k) : ℕ :=
  ∑ x : Fin n, if x ∉ Q ∧ (∃ y ∈ Q, y < x) ∧ insert x Q ∈ X.val then 2 ^ (n - 1 - x.val) else 0

lemma sum_two_pow_lt (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

lemma binary_lex_higher_bit {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (x : Fin n) (hPx : P x) (hQx : ¬ Q x)
    (hle : ∑ i : Fin n, (if P i then 2 ^ i.val else 0) ≤
           ∑ i : Fin n, (if Q i then 2 ^ i.val else 0)) :
    ∃ b : Fin n, x < b ∧ Q b ∧ ¬ P b := by
  by_contra h
  push Not at h
  have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin n => x < i), (if Q i then 2 ^ i.val else 0) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => x < i), (if P i then 2 ^ i.val else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    have hxi : x < i := (Finset.mem_filter.mp hi).2
    split_ifs with hQi hPi
    · exact le_rfl
    · exact absurd (h i hxi hQi) hPi
    · exact Nat.zero_le _
    · exact le_rfl
  have hlt_part : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < x),
      (if Q i then 2 ^ i.val else 0) < 2 ^ x.val := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < x), (if Q i then 2 ^ i.val else 0)
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < x), 2 ^ i.val := by
          apply Finset.sum_le_sum; intro i _; split_ifs <;> simp
      _ = ∑ m ∈ (Finset.univ.filter (fun i : Fin n => i < x)).image Fin.val, 2 ^ m := by
          rw [Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
      _ ≤ ∑ m ∈ Finset.range x.val, 2 ^ m := by
          apply Finset.sum_le_sum_of_subset
          intro m hm
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ < 2 ^ x.val := sum_two_pow_lt x.val
  have hsplit : ∀ (R : Fin n → Prop) [DecidablePred R],
      ∑ i : Fin n, (if R i then 2 ^ i.val else 0) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < x), (if R i then 2 ^ i.val else 0)) +
      (if R x then 2 ^ x.val else 0) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => x < i), (if R i then 2 ^ i.val else 0)) := by
    intro R _
    have h1 : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter (fun i => i < x) ∪ {x}) ∪ Finset.univ.filter (fun i => x < i) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy i x with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr heq)
      · exact Or.inr hgt
    have hd1 : Disjoint (Finset.univ.filter (fun i => i < x) ∪ {x})
        (Finset.univ.filter (fun i => x < i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi2
      rcases Finset.mem_union.mp hi1 with hlt | heq
      · exact lt_asymm (Finset.mem_filter.mp hlt).2 hi2.2
      · rw [Finset.mem_singleton.mp heq] at hi2
        exact lt_irrefl x hi2.2
    have hd2 : Disjoint (Finset.univ.filter (fun i => i < x)) ({x} : Finset (Fin n)) := by
      rw [Finset.disjoint_singleton_right]
      simp
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  rw [hsplit P, hsplit Q] at hle
  simp only [hPx, hQx, ↓reduceIte] at hle
  omega

lemma binary_lex_lower_bit {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (x : Fin n) (hPx : P x) (hQx : ¬ Q x)
    (hle : ∑ i : Fin n, (if P i then 2 ^ (n - 1 - i.val) else 0) ≤
           ∑ i : Fin n, (if Q i then 2 ^ (n - 1 - i.val) else 0)) :
    ∃ b : Fin n, b < x ∧ Q b ∧ ¬ P b := by
  let rev : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
      invFun := fun i => ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i => by ext; dsimp; omega
      right_inv := fun i => by ext; dsimp; omega }
  have hle' : ∑ i : Fin n, (if P (rev i) then 2 ^ i.val else 0) ≤
      ∑ i : Fin n, (if Q (rev i) then 2 ^ i.val else 0) := by
    have h1 := Equiv.sum_comp rev (fun i : Fin n => if P i then 2 ^ (n - 1 - i.val) else 0)
    have h2 := Equiv.sum_comp rev (fun i : Fin n => if Q i then 2 ^ (n - 1 - i.val) else 0)
    have hrew : ∀ (R : Fin n → Prop) [DecidablePred R],
        (∑ i : Fin n, if R (rev i) then 2 ^ (n - 1 - (rev i).val) else 0) =
        ∑ i : Fin n, if R (rev i) then 2 ^ i.val else 0 := by
      intro R _
      apply Finset.sum_congr rfl
      intro i _
      have hi : n - 1 - (rev i).val = i.val := by dsimp [rev]; omega
      rw [hi]
    rw [← hrew P, ← hrew Q, h1, h2]
    exact hle
  have hrev_x : rev (rev x) = x := rev.left_inv x
  obtain ⟨b', hlt', hQb', hPb'⟩ := binary_lex_higher_bit (fun i => P (rev i)) (fun i => Q (rev i))
    (rev x) (by rw [hrev_x]; exact hPx) (by rw [hrev_x]; exact hQx) hle'
  refine ⟨rev b', ?_, hQb', hPb'⟩
  show (rev b').val < x.val
  have : (rev x).val < b'.val := hlt'
  dsimp [rev] at this ⊢
  omega

def span {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  if h : A.Nonempty then (A.max' h).val - (A.min' h).val else 0

lemma safe_left_coord {n k : ℕ} {X Y : Consistent n k} {A : Finset (Fin n)}
    (hAX : A ∈ X.val) (hAY : A ∉ Y.val)
    (hmin : ∀ B ∈ X.val, B ∉ Y.val → span A ≤ span B)
    {x : Fin n} (hxA : x ∈ A) (hxy : ∃ y ∈ A, x < y) :
    leftCoord (A.erase x) Y < leftCoord (A.erase x) X := by
  by_contra hle
  push Not at hle
  have hQ_ins : insert x (A.erase x) = A := Finset.insert_erase hxA
  obtain ⟨y, hyA, hxy'⟩ := hxy
  have hyQ : y ∈ A.erase x := Finset.mem_erase.mpr ⟨ne_of_gt hxy', hyA⟩
  obtain ⟨b, hxb, ⟨hbQ, ⟨z, hzQ, hbz⟩, hbY⟩, hbX⟩ :=
    binary_lex_higher_bit
      (fun i => i ∉ A.erase x ∧ (∃ w ∈ A.erase x, i < w) ∧ insert i (A.erase x) ∈ X.val)
      (fun i => i ∉ A.erase x ∧ (∃ w ∈ A.erase x, i < w) ∧ insert i (A.erase x) ∈ Y.val)
      x
      ⟨Finset.notMem_erase x A, ⟨y, hyQ, hxy'⟩, by rwa [hQ_ins]⟩
      (fun h => by have h3 := h.2.2; rw [hQ_ins] at h3; exact hAY h3)
      hle
  have hbA : b ∉ A := fun h => hbQ (Finset.mem_erase.mpr ⟨ne_of_gt hxb, h⟩)
  have hbX' : insert b (A.erase x) ∉ X.val := fun h => hbX ⟨hbQ, ⟨z, hzQ, hbz⟩, h⟩
  set M := insert b A
  have hAc : A.card = k + 1 := X.2.1 A hAX
  have hMc : M.card = k + 2 := by rw [Finset.card_insert_of_notMem hbA, hAc]
  have hMb : M.erase b = A := Finset.erase_insert hbA
  have hMx : M.erase x = insert b (A.erase x) := by
    rw [Finset.erase_insert_of_ne (ne_of_gt hxb)]
  have hAne : A.Nonempty := ⟨x, hxA⟩
  set amax := A.max' hAne
  have hamaxA : amax ∈ A := Finset.max'_mem A hAne
  have hamaxM : amax ∈ M := Finset.mem_insert_of_mem hamaxA
  have hba : b < amax := lt_of_lt_of_le hbz (Finset.le_max' A z (Finset.mem_of_mem_erase hzQ))
  have hXbranch : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase i ∈ X.val → M.erase j ∈ X.val := by
    rcases X.2.2 M hMc with h1 | h2
    · exact h1
    · exfalso
      exact hbX' (hMx ▸ h2 x (Finset.mem_insert_of_mem hxA) b (Finset.mem_insert_self b A) hxb (hMb ▸ hAX))
  have hYbranch : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase j ∈ Y.val → M.erase i ∈ Y.val := by
    rcases Y.2.2 M hMc with h1 | h2
    · exfalso
      exact hAY (hMb ▸ h1 x (Finset.mem_insert_of_mem hxA) b (Finset.mem_insert_self b A) hxb (hMx ▸ hbY))
    · exact h2
  have hA'X : M.erase amax ∈ X.val :=
    hXbranch b (Finset.mem_insert_self b A) amax hamaxM hba (hMb ▸ hAX)
  have hA'Y : M.erase amax ∉ Y.val := fun h =>
    hAY (hMb ▸ hYbranch b (Finset.mem_insert_self b A) amax hamaxM hba h)
  have hspan_le := hmin (M.erase amax) hA'X hA'Y
  have hA'ne : (M.erase amax).Nonempty := ⟨b, Finset.mem_erase.mpr ⟨ne_of_lt hba, Finset.mem_insert_self b A⟩⟩
  have hmax_lt : ((M.erase amax).max' hA'ne) < amax := by
    have hm := Finset.max'_mem (M.erase amax) hA'ne
    rcases Finset.mem_erase.mp hm with ⟨hne, hmemM⟩
    rcases Finset.mem_insert.mp hmemM with heq | hmemA
    · rw [heq]; exact hba
    · exact lt_of_le_of_ne (Finset.le_max' A _ hmemA) hne
  have hmin_ge : A.min' hAne ≤ (M.erase amax).min' hA'ne := by
    have hm := Finset.min'_mem (M.erase amax) hA'ne
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hm) with heq | hmemA
    · rw [heq]; exact le_of_lt (lt_of_le_of_lt (Finset.min'_le A x hxA) hxb)
    · exact Finset.min'_le A _ hmemA
  rw [span, dif_pos hAne, span, dif_pos hA'ne] at hspan_le
  have h1 : ((M.erase amax).max' hA'ne).val < (A.max' hAne).val := hmax_lt
  have h2 : (A.min' hAne).val ≤ ((M.erase amax).min' hA'ne).val := hmin_ge
  have h3 : (A.min' hAne).val ≤ (A.max' hAne).val := Finset.min'_le A amax hamaxA
  have h4 : ((M.erase amax).min' hA'ne).val ≤ ((M.erase amax).max' hA'ne).val :=
    Finset.min'_le _ _ (Finset.max'_mem _ hA'ne)
  exact absurd hspan_le (by omega)

lemma safe_right_coord {n k : ℕ} {X Y : Consistent n k} {A : Finset (Fin n)}
    (hAX : A ∈ X.val) (hAY : A ∉ Y.val)
    (hmin : ∀ B ∈ X.val, B ∉ Y.val → span A ≤ span B)
    {x : Fin n} (hxA : x ∈ A) (hxy : ∃ y ∈ A, y < x) :
    rightCoord (A.erase x) Y < rightCoord (A.erase x) X := by
  by_contra hle
  push Not at hle
  have hQ_ins : insert x (A.erase x) = A := Finset.insert_erase hxA
  obtain ⟨y, hyA, hxy'⟩ := hxy
  have hyQ : y ∈ A.erase x := Finset.mem_erase.mpr ⟨ne_of_lt hxy', hyA⟩
  obtain ⟨b, hbx, ⟨hbQ, ⟨z, hzQ, hzb⟩, hbY⟩, hbX⟩ :=
    binary_lex_lower_bit
      (fun i => i ∉ A.erase x ∧ (∃ w ∈ A.erase x, w < i) ∧ insert i (A.erase x) ∈ X.val)
      (fun i => i ∉ A.erase x ∧ (∃ w ∈ A.erase x, w < i) ∧ insert i (A.erase x) ∈ Y.val)
      x
      ⟨Finset.notMem_erase x A, ⟨y, hyQ, hxy'⟩, by rwa [hQ_ins]⟩
      (fun h => by have h3 := h.2.2; rw [hQ_ins] at h3; exact hAY h3)
      hle
  have hbA : b ∉ A := fun h => hbQ (Finset.mem_erase.mpr ⟨ne_of_lt hbx, h⟩)
  have hbX' : insert b (A.erase x) ∉ X.val := fun h => hbX ⟨hbQ, ⟨z, hzQ, hzb⟩, h⟩
  set M := insert b A
  have hAc : A.card = k + 1 := X.2.1 A hAX
  have hMc : M.card = k + 2 := by rw [Finset.card_insert_of_notMem hbA, hAc]
  have hMb : M.erase b = A := Finset.erase_insert hbA
  have hMx : M.erase x = insert b (A.erase x) := by
    rw [Finset.erase_insert_of_ne (ne_of_lt hbx)]
  have hAne : A.Nonempty := ⟨x, hxA⟩
  set amin := A.min' hAne
  have haminA : amin ∈ A := Finset.min'_mem A hAne
  have haminM : amin ∈ M := Finset.mem_insert_of_mem haminA
  have hab : amin < b := lt_of_le_of_lt (Finset.min'_le A z (Finset.mem_of_mem_erase hzQ)) hzb
  have hXbranch : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase j ∈ X.val → M.erase i ∈ X.val := by
    rcases X.2.2 M hMc with h1 | h2
    · exfalso
      exact hbX' (hMx ▸ h1 b (Finset.mem_insert_self b A) x (Finset.mem_insert_of_mem hxA) hbx (hMb ▸ hAX))
    · exact h2
  have hYbranch : ∀ i ∈ M, ∀ j ∈ M, i < j → M.erase i ∈ Y.val → M.erase j ∈ Y.val := by
    rcases Y.2.2 M hMc with h1 | h2
    · exact h1
    · exfalso
      exact hAY (hMb ▸ h2 b (Finset.mem_insert_self b A) x (Finset.mem_insert_of_mem hxA) hbx (hMx ▸ hbY))
  have hA'X : M.erase amin ∈ X.val :=
    hXbranch amin haminM b (Finset.mem_insert_self b A) hab (hMb ▸ hAX)
  have hA'Y : M.erase amin ∉ Y.val := fun h =>
    hAY (hMb ▸ hYbranch amin haminM b (Finset.mem_insert_self b A) hab h)
  have hspan_le := hmin (M.erase amin) hA'X hA'Y
  have hA'ne : (M.erase amin).Nonempty := ⟨b, Finset.mem_erase.mpr ⟨ne_of_gt hab, Finset.mem_insert_self b A⟩⟩
  have hmin_gt : amin < (M.erase amin).min' hA'ne := by
    have hm := Finset.min'_mem (M.erase amin) hA'ne
    rcases Finset.mem_erase.mp hm with ⟨hne, hmemM⟩
    rcases Finset.mem_insert.mp hmemM with heq | hmemA
    · rw [heq]; exact hab
    · exact lt_of_le_of_ne (Finset.min'_le A _ hmemA) (Ne.symm hne)
  have hmax_le : (M.erase amin).max' hA'ne ≤ A.max' hAne := by
    have hm := Finset.max'_mem (M.erase amin) hA'ne
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hm) with heq | hmemA
    · rw [heq]; exact le_of_lt (lt_of_lt_of_le hbx (Finset.le_max' A x hxA))
    · exact Finset.le_max' A _ hmemA
  rw [span, dif_pos hAne, span, dif_pos hA'ne] at hspan_le
  have h1 : (A.min' hAne).val < ((M.erase amin).min' hA'ne).val := hmin_gt
  have h2 : ((M.erase amin).max' hA'ne).val ≤ (A.max' hAne).val := hmax_le
  have h3 : (A.min' hAne).val ≤ (A.max' hAne).val := Finset.min'_le A _ (Finset.max'_mem A hAne)
  have h4 : ((M.erase amin).min' hA'ne).val ≤ ((M.erase amin).max' hA'ne).val :=
    Finset.min'_le _ _ (Finset.max'_mem _ hA'ne)
  exact absurd hspan_le (by omega)

lemma orderDimension_le_turanLR_of_cover {n k : ℕ} (L R : Finset (Finset (Fin n)))
    (hcov : CoversLR n k L R) :
    orderDimension (@inclusion n k) ≤ L.card + R.card := by
  apply Nat.sInf_le
  classical
  let eL : L ≃ Fin L.card := Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let eR : R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let code : Consistent n k → Fin (L.card + R.card) → ℕ := fun X i =>
    if h : i.val < L.card then leftCoord (eL.symm ⟨i.val, h⟩).val X
    else rightCoord (eR.symm ⟨i.val - L.card, by omega⟩).val X
  have hiff : ∀ X Y : Consistent n k, inclusion X Y ↔ ∀ i, code X i ≤ code Y i := by
    intro X Y
    constructor
    · intro hXY i
      dsimp only [code]
      split_ifs with h
      · apply Finset.sum_le_sum
        intro x _
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, h1.2.1, hXY h1.2.2⟩ h2
        · exact Nat.zero_le _
        · exact le_rfl
      · apply Finset.sum_le_sum
        intro x _
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd ⟨h1.1, h1.2.1, hXY h1.2.2⟩ h2
        · exact Nat.zero_le _
        · exact le_rfl
    · intro hle
      by_contra hnot
      have hne : (X.val \ Y.val).Nonempty := by
        rw [Finset.sdiff_nonempty]
        exact hnot
      obtain ⟨A, hA_diff, hAmin⟩ := Finset.exists_min_image (X.val \ Y.val) span hne
      have hAX : A ∈ X.val := (Finset.mem_sdiff.mp hA_diff).1
      have hAY : A ∉ Y.val := (Finset.mem_sdiff.mp hA_diff).2
      have hmin : ∀ B ∈ X.val, B ∉ Y.val → span A ≤ span B := fun B hBX hBY =>
        hAmin B (Finset.mem_sdiff.mpr ⟨hBX, hBY⟩)
      obtain ⟨x, hxA, hL | hR⟩ := hcov.2.2 A (X.2.1 A hAX)
      · obtain ⟨hQL, hxy⟩ := hL
        have hlt := safe_left_coord hAX hAY hmin hxA hxy
        let j := eL ⟨A.erase x, hQL⟩
        have hle_j := hle ⟨j.val, by omega⟩
        dsimp only [code] at hle_j
        rw [dif_pos j.isLt, dif_pos j.isLt] at hle_j
        have hsym : eL.symm ⟨j.val, j.isLt⟩ = ⟨A.erase x, hQL⟩ := by
          simp only [Fin.eta, j, Equiv.symm_apply_apply]
        rw [hsym] at hle_j
        exact not_lt_of_ge hle_j hlt
      · obtain ⟨hQR, hxy⟩ := hR
        have hlt := safe_right_coord hAX hAY hmin hxA hxy
        let j := eR ⟨A.erase x, hQR⟩
        have hle_j := hle ⟨L.card + j.val, by omega⟩
        dsimp only [code] at hle_j
        rw [dif_neg (by omega : ¬ (L.card + j.val < L.card)),
            dif_neg (by omega : ¬ (L.card + j.val < L.card))] at hle_j
        have hsym : eR.symm ⟨L.card + j.val - L.card, by omega⟩ = ⟨A.erase x, hQR⟩ := by
          have : (⟨L.card + j.val - L.card, by omega⟩ : Fin R.card) = j := by ext; simp
          rw [this]
          exact Equiv.symm_apply_apply eR ⟨A.erase x, hQR⟩
        rw [hsym] at hle_j
        exact not_lt_of_ge hle_j hlt
  refine ⟨code, ?_, hiff⟩
  intro X Y hXY
  have h1 : inclusion X Y := (hiff X Y).mpr (fun i => by rw [hXY])
  have h2 : inclusion Y X := (hiff Y X).mpr (fun i => by rw [hXY])
  exact Subtype.ext (Finset.Subset.antisymm h1 h2)

/-! ### Part 1c: GKPW construction and Turan bound -/

def firstJ {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).take j).toFinset

def lastJ {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  ((S.sort (· ≤ ·)).drop (S.card - j)).toFinset

lemma firstJ_card {n : ℕ} {j : ℕ} {S : Finset (Fin n)} (hj : j ≤ S.card) :
    (firstJ j S).card = j := by
  unfold firstJ
  have hnd : ((S.sort (· ≤ ·)).take j).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact min_eq_left hj

lemma lastJ_card {n : ℕ} {j : ℕ} {S : Finset (Fin n)} (hj : j ≤ S.card) :
    (lastJ j S).card = j := by
  unfold lastJ
  have hnd : ((S.sort (· ≤ ·)).drop (S.card - j)).Nodup := (S.sort_nodup (· ≤ ·)).drop
  rw [List.toFinset_card_of_nodup hnd, List.length_drop, Finset.length_sort]
  omega

lemma firstJ_subset {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : firstJ j S ⊆ S := by
  intro x hx
  unfold firstJ at hx
  rw [List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hx)

lemma lastJ_subset {n : ℕ} (j : ℕ) (S : Finset (Fin n)) : lastJ j S ⊆ S := by
  intro x hx
  unfold lastJ at hx
  rw [List.mem_toFinset] at hx
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_drop hx)

lemma firstJ_lt_lastJ {n : ℕ} {j₁ j₂ : ℕ} {S : Finset (Fin n)} (hsum : j₁ + j₂ ≤ S.card)
    {x y : Fin n} (hx : x ∈ firstJ j₁ S) (hy : y ∈ lastJ j₂ S) : x < y := by
  unfold firstJ at hx
  unfold lastJ at hy
  rw [List.mem_toFinset] at hx hy
  set l := S.sort (· ≤ ·)
  have hlen : l.length = S.card := Finset.length_sort _
  have hle : l.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : l.Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  rw [List.mem_iff_getElem] at hx hy
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  rw [List.getElem_take] at hxa
  rw [List.getElem_drop] at hyb
  have ha' : a < j₁ := by simp only [List.length_take, hlen] at ha; omega
  have hab : a < S.card - j₂ + b := by omega
  have hb' : S.card - j₂ + b < l.length := by simp only [List.length_drop, hlen] at hb; omega
  have h1 := List.pairwise_iff_getElem.mp hle a (S.card - j₂ + b) (by omega) hb' hab
  have h2 := List.pairwise_iff_getElem.mp hnd a (S.card - j₂ + b) (by omega) hb' hab
  rw [← hxa, ← hyb]
  exact lt_of_le_of_ne h1 h2

lemma sort_erase_eq {n : ℕ} (A : Finset (Fin n)) (x : Fin n) :
    (A.erase x).sort (· ≤ ·) = (A.sort (· ≤ ·)).erase x := by
  have hnd1 : ((A.erase x).sort (· ≤ ·)).Nodup := (A.erase x).sort_nodup (· ≤ ·)
  have hnd2 : ((A.sort (· ≤ ·)).erase x).Nodup := (A.sort_nodup (· ≤ ·)).erase _
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    ((A.erase x).pairwise_sort (· ≤ ·))
    ((A.pairwise_sort (· ≤ ·)).sublist List.erase_sublist)
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro y
  rw [Finset.mem_sort, Finset.mem_erase, List.Nodup.mem_erase_iff (A.sort_nodup (· ≤ ·)),
      Finset.mem_sort]

lemma firstJ_erase_of_mem_firstJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)} (hm : m ≤ A.card)
    {x : Fin n} (hx : x ∈ firstJ m A) :
    firstJ (m - 1) (A.erase x) = (firstJ m A).erase x := by
  set l := A.sort (· ≤ ·)
  have hlen : l.length = A.card := Finset.length_sort _
  have hnd : l.Nodup := A.sort_nodup (· ≤ ·)
  have hx' : x ∈ l.take m := List.mem_toFinset.mp hx
  have hsplit : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
  have herase : l.erase x = (l.take m).erase x ++ l.drop m := by
    conv_lhs => rw [hsplit]
    rw [List.erase_append_left _ hx']
  have hltake : ((l.take m).erase x).length = m - 1 := by
    rw [List.length_erase_of_mem hx', List.length_take, hlen, min_eq_left hm]
  unfold firstJ
  rw [sort_erase_eq, herase, List.take_append_of_le_length (by omega),
      show m - 1 = ((l.take m).erase x).length from hltake.symm, List.take_length]
  ext y
  simp only [List.mem_toFinset, Finset.mem_erase]
  exact List.Nodup.mem_erase_iff (hnd.take)

lemma lastJ_erase_of_mem_firstJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)}
    (h2m : 2 * m ≤ A.card) {x : Fin n} (hx : x ∈ firstJ m A) :
    lastJ m (A.erase x) = lastJ m A := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hz : m = 0 := by omega
    subst hz
    simp [firstJ] at hx
  set l := A.sort (· ≤ ·)
  have hlen : l.length = A.card := Finset.length_sort _
  have hxA : x ∈ A := firstJ_subset m A hx
  have hx' : x ∈ l.take m := List.mem_toFinset.mp hx
  have hsplit : l = l.take m ++ l.drop m := (List.take_append_drop m l).symm
  have herase : l.erase x = (l.take m).erase x ++ l.drop m := by
    conv_lhs => rw [hsplit]
    rw [List.erase_append_left _ hx']
  have hltake : ((l.take m).erase x).length = m - 1 := by
    rw [List.length_erase_of_mem hx', List.length_take, hlen, min_eq_left (by omega)]
  have hcard : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hxA
  unfold lastJ
  rw [sort_erase_eq, herase, hcard, List.drop_append, hltake,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
  congr 2
  omega

lemma lastJ_erase_of_mem_lastJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)} (hm : m ≤ A.card)
    {x : Fin n} (hx : x ∈ lastJ m A) :
    lastJ (m - 1) (A.erase x) = (lastJ m A).erase x := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hz : m = 0 := by omega
    subst hz
    unfold lastJ at hx
    rw [Nat.sub_zero, List.drop_eq_nil_of_le (by rw [Finset.length_sort])] at hx
    simp at hx
  set l := A.sort (· ≤ ·)
  have hlen : l.length = A.card := Finset.length_sort _
  have hnd : l.Nodup := A.sort_nodup (· ≤ ·)
  have hxA : x ∈ A := lastJ_subset m A hx
  have hx' : x ∈ l.drop (A.card - m) := List.mem_toFinset.mp hx
  have hsplit : l = l.take (A.card - m) ++ l.drop (A.card - m) := (List.take_append_drop _ l).symm
  have hnot : x ∉ l.take (A.card - m) := by
    intro hmem
    have hnd' := hnd
    rw [hsplit, List.nodup_append] at hnd'
    exact hnd'.2.2 x hmem x hx' rfl
  have herase : l.erase x = l.take (A.card - m) ++ (l.drop (A.card - m)).erase x := by
    conv_lhs => rw [hsplit]
    rw [List.erase_append_right _ hnot]
  have hltake : (l.take (A.card - m)).length = A.card - m := by
    rw [List.length_take, hlen, min_eq_left (Nat.sub_le _ _)]
  have hcard : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hxA
  unfold lastJ
  rw [sort_erase_eq, herase, hcard]
  have heq : A.card - 1 - (m - 1) = (l.take (A.card - m)).length := by omega
  rw [heq, List.drop_left]
  ext y
  simp only [List.mem_toFinset, Finset.mem_erase]
  exact List.Nodup.mem_erase_iff (hnd.drop)

lemma firstJ_erase_of_mem_lastJ {n : ℕ} {m : ℕ} {A : Finset (Fin n)}
    (h2m : 2 * m ≤ A.card) {x : Fin n} (hx : x ∈ lastJ m A) :
    firstJ m (A.erase x) = firstJ m A := by
  set l := A.sort (· ≤ ·)
  have hlen : l.length = A.card := Finset.length_sort _
  have hnd : l.Nodup := A.sort_nodup (· ≤ ·)
  have hx' : x ∈ l.drop (A.card - m) := List.mem_toFinset.mp hx
  have hsplit : l = l.take (A.card - m) ++ l.drop (A.card - m) := (List.take_append_drop _ l).symm
  have hnot : x ∉ l.take (A.card - m) := by
    intro hmem
    have hnd' := hnd
    rw [hsplit, List.nodup_append] at hnd'
    exact hnd'.2.2 x hmem x hx' rfl
  have herase : l.erase x = l.take (A.card - m) ++ (l.drop (A.card - m)).erase x := by
    conv_lhs => rw [hsplit]
    rw [List.erase_append_right _ hnot]
  have hltake : (l.take (A.card - m)).length = A.card - m := by
    rw [List.length_take, hlen, min_eq_left (Nat.sub_le _ _)]
  unfold firstJ
  rw [sort_erase_eq, herase, List.take_append_of_le_length (by omega), List.take_take,
      min_eq_left (by omega)]

lemma perm_min_count {V : Type*} [Fintype V] [DecidableEq V]
    (rk : V ≃ Fin (Fintype.card V)) (S : Finset V) {v₀ : V} (hv₀ : v₀ ∈ S) :
    S.card * (Finset.univ.filter fun σ : Equiv.Perm V =>
      ∀ w ∈ S, w ≠ v₀ → rk (σ v₀) < rk (σ w)).card =
      Fintype.card (Equiv.Perm V) := by
  classical
  have hpart : ∑ v ∈ S, (Finset.univ.filter fun σ : Equiv.Perm V =>
      ∀ w ∈ S, w ≠ v → rk (σ v) < rk (σ w)).card = Fintype.card (Equiv.Perm V) := by
    rw [← Finset.card_biUnion]
    · trans (Finset.univ : Finset (Equiv.Perm V)).card
      · congr 1
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S (fun w => rk (σ w)) ⟨v₀, hv₀⟩
        refine ⟨v, hvS, fun w hwS hne => lt_of_le_of_ne (hvmin w hwS) ?_⟩
        intro heq
        exact hne (σ.injective (rk.injective heq.symm))
      · rfl
    · intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro σ hu hv
      have h1 := (Finset.mem_filter.mp hu).2 v (by assumption) (Ne.symm huv)
      have h2 := (Finset.mem_filter.mp hv).2 u (by assumption) huv
      exact lt_asymm h1 h2
  have heq_card : ∀ v ∈ S,
      (Finset.univ.filter fun σ : Equiv.Perm V =>
        ∀ w ∈ S, w ≠ v → rk (σ v) < rk (σ w)).card =
      (Finset.univ.filter fun σ : Equiv.Perm V =>
        ∀ w ∈ S, w ≠ v₀ → rk (σ v₀) < rk (σ w)).card := by
    intro v hv
    let τ : Equiv.Perm V := Equiv.swap v v₀
    apply Finset.card_bij (fun σ _ => σ * τ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro w hwS hwne
      have hτv₀ : τ v₀ = v := Equiv.swap_apply_right v v₀
      change rk (σ (τ v₀)) < rk (σ (τ w))
      rw [hτv₀]
      have hτw_mem : τ w ∈ S := by
        by_cases h1 : w = v
        · subst h1; simpa [τ] using hv₀
        · rw [Equiv.swap_apply_of_ne_of_ne h1 hwne]; exact hwS
      have hτw_ne : τ w ≠ v := by
        intro h
        exact hwne (by rw [← hτv₀] at h; exact τ.injective h)
      exact hσ (τ w) hτw_mem hτw_ne
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * τ, ?_, by simp [mul_assoc, τ]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro w hwS hwne
      have hτv : τ v = v₀ := Equiv.swap_apply_left v v₀
      change rk (σ (τ v)) < rk (σ (τ w))
      rw [hτv]
      have hτw_mem : τ w ∈ S := by
        by_cases h1 : w = v₀
        · subst h1; simpa [τ] using hv
        · rw [Equiv.swap_apply_of_ne_of_ne hwne h1]; exact hwS
      have hτw_ne : τ w ≠ v₀ := by
        intro h
        exact hwne (by rw [← hτv] at h; exact τ.injective h)
      exact hσ (τ w) hτw_mem hτw_ne
  rw [← hpart]
  rw [Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul]

lemma turanLR_upper_bound (n k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ∃ L R : Finset (Finset (Fin n)), CoversLR n k L R ∧
      (1 + (k + 1) / 2) * (L.card + R.card) ≤ 2 * Nat.choose n k := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨∅, (Finset.univ : Finset (Fin n)).powersetCard 2, ?_, ?_⟩
    · refine ⟨by simp, fun A hA => (Finset.mem_powersetCard.mp hA).2, fun A hAc => ?_⟩
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      set xmax := A.max' hAne
      set xmin := A.min' hAne
      have hlt : xmin < xmax := by
        by_contra hle
        have heq : xmin = xmax := le_antisymm (Finset.min'_le A xmax (Finset.max'_mem A hAne)) (le_of_not_gt hle)
        have hsub : A ⊆ {xmax} := fun z hz => Finset.mem_singleton.mpr
          (le_antisymm (Finset.le_max' A z hz) (heq ▸ Finset.min'_le A z hz))
        have := Finset.card_le_card hsub
        simp [hAc] at this
      refine ⟨xmax, Finset.max'_mem A hAne, Or.inr ⟨?_, xmin, Finset.min'_mem A hAne, hlt⟩⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem (Finset.max'_mem A hAne), hAc]⟩
    · simp
  · have hk3 : 3 ≤ k := by omega
    set m := (k + 1) / 2
    have hm2 : 2 ≤ m := by omega
    have h2m : 2 * m ≤ k + 1 := by omega
    have hm1 : 1 ≤ m - 1 := by omega
    classical
    let V := {Z : Finset (Fin n) // Z.card = m - 1}
    let rk : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let K := (Finset.univ : Finset (Fin n)).powersetCard k
    let isL (σ : Equiv.Perm V) (Q : Finset (Fin n)) : Prop :=
      ∀ Z ∈ (lastJ m Q).powersetCard (m - 1),
        (hL : (firstJ (m - 1) Q).card = m - 1) →
        (hZ : Z.card = m - 1) →
        rk (σ ⟨firstJ (m - 1) Q, hL⟩) < rk (σ ⟨Z, hZ⟩)
    let isR (σ : Equiv.Perm V) (Q : Finset (Fin n)) : Prop :=
      ∀ Z ∈ (firstJ m Q).powersetCard (m - 1),
        (hR : (lastJ (m - 1) Q).card = m - 1) →
        (hZ : Z.card = m - 1) →
        rk (σ ⟨lastJ (m - 1) Q, hR⟩) < rk (σ ⟨Z, hZ⟩)
    let Lf (σ : Equiv.Perm V) : Finset (Finset (Fin n)) := K.filter (isL σ)
    let Rf (σ : Equiv.Perm V) : Finset (Finset (Fin n)) := K.filter (isR σ)
    have hcov : ∀ σ : Equiv.Perm V, CoversLR n k (Lf σ) (Rf σ) := by
      intro σ
      refine ⟨fun Q hQ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2,
              fun Q hQ => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2, ?_⟩
      intro A hAc
      have hLm_c : (firstJ m A).card = m := firstJ_card (by omega)
      have hRm_c : (lastJ m A).card = m := lastJ_card (by omega)
      have hdisj : Disjoint (firstJ m A) (lastJ m A) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        exact lt_irrefl a (firstJ_lt_lastJ (by omega) ha hb)
      let Cand : Finset V :=
        ((firstJ m A).powersetCard (m - 1) ∪ (lastJ m A).powersetCard (m - 1)).attach.image
          fun Z => ⟨Z.val, by
            rcases Finset.mem_union.mp Z.property with h1 | h2
            · exact (Finset.mem_powersetCard.mp h1).2
            · exact (Finset.mem_powersetCard.mp h2).2⟩
      have hCand_ne : Cand.Nonempty := by
        have h1 : ((firstJ m A).powersetCard (m - 1)).Nonempty := by
          rw [← Finset.card_pos, Finset.card_powersetCard, hLm_c]
          exact Nat.choose_pos (by omega)
        obtain ⟨Z, hZ⟩ := h1
        exact ⟨⟨Z, (Finset.mem_powersetCard.mp hZ).2⟩,
          Finset.mem_image.mpr ⟨⟨Z, Finset.mem_union_left _ hZ⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨Zmin, hZmin_in, hZmin_le⟩ := Finset.exists_min_image Cand (fun v => rk (σ v)) hCand_ne
      obtain ⟨⟨Z0, hZ0_u⟩, _, hZ0_eq⟩ := Finset.mem_image.mp hZmin_in
      rcases Finset.mem_union.mp hZ0_u with hZ0L | hZ0R
      · have ⟨hZ0sub, hZ0c⟩ := Finset.mem_powersetCard.mp hZ0L
        have hdiff_card : (firstJ m A \ Z0).card = 1 := by
          rw [Finset.card_sdiff_of_subset hZ0sub, hLm_c, hZ0c]; omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hx_mem : x ∈ firstJ m A \ Z0 := by rw [hx_eq]; simp
        have hxL : x ∈ firstJ m A := (Finset.mem_sdiff.mp hx_mem).1
        have hxA : x ∈ A := firstJ_subset m A hxL
        have hZ0_erase : (firstJ m A).erase x = Z0 := by
          ext u
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hux, huL⟩
            by_contra huZ0
            have : u ∈ firstJ m A \ Z0 := Finset.mem_sdiff.mpr ⟨huL, huZ0⟩
            rw [hx_eq, Finset.mem_singleton] at this
            exact hux this
          · intro huZ0
            refine ⟨fun h => ?_, hZ0sub huZ0⟩
            subst h
            exact (Finset.mem_sdiff.mp hx_mem).2 huZ0
        have hQ_c : (A.erase x).card = k := by rw [Finset.card_erase_of_mem hxA, hAc]; omega
        have hQ_L : firstJ (m - 1) (A.erase x) = Z0 := by
          rw [firstJ_erase_of_mem_firstJ (by omega) hxL, hZ0_erase]
        have hQ_R : lastJ m (A.erase x) = lastJ m A := lastJ_erase_of_mem_firstJ (by omega) hxL
        have hy_ex : ∃ y ∈ A, x < y := by
          obtain ⟨y, hyR⟩ := Finset.card_pos.mp (by omega : 0 < (lastJ m A).card)
          exact ⟨y, lastJ_subset m A hyR, firstJ_lt_lastJ (by omega) hxL hyR⟩
        refine ⟨x, hxA, Or.inl ⟨?_, hy_ex⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ_c⟩, ?_⟩
        intro Z hZR hL' hZ'
        rw [hQ_R] at hZR
        have hZ_in : (⟨Z, hZ'⟩ : V) ∈ Cand :=
          Finset.mem_image.mpr ⟨⟨Z, Finset.mem_union_right _ hZR⟩, Finset.mem_attach _ _, rfl⟩
        have hle := hZmin_le ⟨Z, hZ'⟩ hZ_in
        have hne : Z0 ≠ Z := by
          intro heq
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Z0.card)
          have hu1 : u ∈ firstJ m A := hZ0sub hu
          have hu2 : u ∈ lastJ m A := (Finset.mem_powersetCard.mp hZR).1 (heq ▸ hu)
          exact Finset.disjoint_left.mp hdisj hu1 hu2
        have heqv : (⟨firstJ (m - 1) (A.erase x), hL'⟩ : V) = Zmin := by
          rw [← hZ0_eq]; exact Subtype.ext hQ_L
        rw [heqv]
        refine lt_of_le_of_ne hle (fun heq => hne ?_)
        have := rk.injective heq
        have := σ.injective this
        rw [← hZ0_eq] at this
        exact congrArg Subtype.val this
      · have ⟨hZ0sub, hZ0c⟩ := Finset.mem_powersetCard.mp hZ0R
        have hdiff_card : (lastJ m A \ Z0).card = 1 := by
          rw [Finset.card_sdiff_of_subset hZ0sub, hRm_c, hZ0c]; omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hx_mem : x ∈ lastJ m A \ Z0 := by rw [hx_eq]; simp
        have hxR : x ∈ lastJ m A := (Finset.mem_sdiff.mp hx_mem).1
        have hxA : x ∈ A := lastJ_subset m A hxR
        have hZ0_erase : (lastJ m A).erase x = Z0 := by
          ext u
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hux, huR⟩
            by_contra huZ0
            have : u ∈ lastJ m A \ Z0 := Finset.mem_sdiff.mpr ⟨huR, huZ0⟩
            rw [hx_eq, Finset.mem_singleton] at this
            exact hux this
          · intro huZ0
            refine ⟨fun h => ?_, hZ0sub huZ0⟩
            subst h
            exact (Finset.mem_sdiff.mp hx_mem).2 huZ0
        have hQ_c : (A.erase x).card = k := by rw [Finset.card_erase_of_mem hxA, hAc]; omega
        have hQ_R : lastJ (m - 1) (A.erase x) = Z0 := by
          rw [lastJ_erase_of_mem_lastJ (by omega) hxR, hZ0_erase]
        have hQ_L : firstJ m (A.erase x) = firstJ m A := firstJ_erase_of_mem_lastJ (by omega) hxR
        have hy_ex : ∃ y ∈ A, y < x := by
          obtain ⟨y, hyL⟩ := Finset.card_pos.mp (by omega : 0 < (firstJ m A).card)
          exact ⟨y, firstJ_subset m A hyL, firstJ_lt_lastJ (by omega) hyL hxR⟩
        refine ⟨x, hxA, Or.inr ⟨?_, hy_ex⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ_c⟩, ?_⟩
        intro Z hZL hR' hZ'
        rw [hQ_L] at hZL
        have hZ_in : (⟨Z, hZ'⟩ : V) ∈ Cand :=
          Finset.mem_image.mpr ⟨⟨Z, Finset.mem_union_left _ hZL⟩, Finset.mem_attach _ _, rfl⟩
        have hle := hZmin_le ⟨Z, hZ'⟩ hZ_in
        have hne : Z0 ≠ Z := by
          intro heq
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < Z0.card)
          have hu1 : u ∈ lastJ m A := hZ0sub hu
          have hu2 : u ∈ firstJ m A := (Finset.mem_powersetCard.mp hZL).1 (heq ▸ hu)
          exact Finset.disjoint_left.mp hdisj hu2 hu1
        have heqv : (⟨lastJ (m - 1) (A.erase x), hR'⟩ : V) = Zmin := by
          rw [← hZ0_eq]; exact Subtype.ext hQ_R
        rw [heqv]
        refine lt_of_le_of_ne hle (fun heq => hne ?_)
        have := rk.injective heq
        have := σ.injective this
        rw [← hZ0_eq] at this
        exact congrArg Subtype.val this
    have hcountL : ∀ Q ∈ K,
        (m + 1) * (Finset.univ.filter fun σ : Equiv.Perm V => Q ∈ Lf σ).card =
          Fintype.card (Equiv.Perm V) := by
      intro Q hQK
      have hQc : Q.card = k := (Finset.mem_powersetCard.mp hQK).2
      have hL_c : (firstJ (m - 1) Q).card = m - 1 := firstJ_card (by omega)
      have hR_c : (lastJ m Q).card = m := lastJ_card (by omega)
      let v₀ : V := ⟨firstJ (m - 1) Q, hL_c⟩
      let Ssub : Finset V := ((lastJ m Q).powersetCard (m - 1)).attach.image
        fun Z => ⟨Z.val, (Finset.mem_powersetCard.mp Z.property).2⟩
      let S : Finset V := insert v₀ Ssub
      have hv₀_not : v₀ ∉ Ssub := by
        intro hmem
        obtain ⟨⟨Z, hZ⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hZeq : Z = firstJ (m - 1) Q := congrArg Subtype.val heq
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (firstJ (m - 1) Q).card)
        have huR : u ∈ lastJ m Q := (Finset.mem_powersetCard.mp hZ).1 (hZeq ▸ hu)
        exact lt_irrefl u (firstJ_lt_lastJ (by omega) hu huR)
      have hSsub_card : Ssub.card = m := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_powersetCard, hR_c]
          conv_rhs => rw [← Nat.choose_one_right m]
          rw [← Nat.choose_symm (by omega : 1 ≤ m)]
        · intro a b hab
          exact Subtype.ext (congrArg (Subtype.val : V → Finset (Fin n)) hab)
      have hScard : S.card = m + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not, hSsub_card]
      have hfilt : (Finset.univ.filter fun σ : Equiv.Perm V => Q ∈ Lf σ) =
          (Finset.univ.filter fun σ : Equiv.Perm V => ∀ w ∈ S, w ≠ v₀ → rk (σ v₀) < rk (σ w)) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Lf, hQK, isL]
        constructor
        · intro h w hw hne
          rcases Finset.mem_insert.mp hw with rfl | hsub
          · exact absurd rfl hne
          · obtain ⟨⟨Z, hZ⟩, _, rfl⟩ := Finset.mem_image.mp hsub
            exact h Z hZ hL_c (Finset.mem_powersetCard.mp hZ).2
        · intro h Z hZ _ hZc
          have hmem : (⟨Z, hZc⟩ : V) ∈ S :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩)
          have hne : (⟨Z, hZc⟩ : V) ≠ v₀ := fun heq => hv₀_not (heq ▸ Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩)
          exact h ⟨Z, hZc⟩ hmem hne
      rw [hfilt, ← hScard]
      exact perm_min_count rk S (Finset.mem_insert_self v₀ Ssub)
    have hcountR : ∀ Q ∈ K,
        (m + 1) * (Finset.univ.filter fun σ : Equiv.Perm V => Q ∈ Rf σ).card =
          Fintype.card (Equiv.Perm V) := by
      intro Q hQK
      have hQc : Q.card = k := (Finset.mem_powersetCard.mp hQK).2
      have hR_c : (lastJ (m - 1) Q).card = m - 1 := lastJ_card (by omega)
      have hL_c : (firstJ m Q).card = m := firstJ_card (by omega)
      let v₀ : V := ⟨lastJ (m - 1) Q, hR_c⟩
      let Ssub : Finset V := ((firstJ m Q).powersetCard (m - 1)).attach.image
        fun Z => ⟨Z.val, (Finset.mem_powersetCard.mp Z.property).2⟩
      let S : Finset V := insert v₀ Ssub
      have hv₀_not : v₀ ∉ Ssub := by
        intro hmem
        obtain ⟨⟨Z, hZ⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hZeq : Z = lastJ (m - 1) Q := congrArg Subtype.val heq
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (lastJ (m - 1) Q).card)
        have huL : u ∈ firstJ m Q := (Finset.mem_powersetCard.mp hZ).1 (hZeq ▸ hu)
        exact lt_irrefl u (firstJ_lt_lastJ (by omega) huL hu)
      have hSsub_card : Ssub.card = m := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_powersetCard, hL_c]
          conv_rhs => rw [← Nat.choose_one_right m]
          rw [← Nat.choose_symm (by omega : 1 ≤ m)]
        · intro a b hab
          exact Subtype.ext (congrArg (Subtype.val : V → Finset (Fin n)) hab)
      have hScard : S.card = m + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not, hSsub_card]
      have hfilt : (Finset.univ.filter fun σ : Equiv.Perm V => Q ∈ Rf σ) =
          (Finset.univ.filter fun σ : Equiv.Perm V => ∀ w ∈ S, w ≠ v₀ → rk (σ v₀) < rk (σ w)) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Rf, hQK, isR]
        constructor
        · intro h w hw hne
          rcases Finset.mem_insert.mp hw with rfl | hsub
          · exact absurd rfl hne
          · obtain ⟨⟨Z, hZ⟩, _, rfl⟩ := Finset.mem_image.mp hsub
            exact h Z hZ hR_c (Finset.mem_powersetCard.mp hZ).2
        · intro h Z hZ _ hZc
          have hmem : (⟨Z, hZc⟩ : V) ∈ S :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩)
          have hne : (⟨Z, hZc⟩ : V) ≠ v₀ := fun heq => hv₀_not (heq ▸ Finset.mem_image.mpr ⟨⟨Z, hZ⟩, Finset.mem_attach _ _, rfl⟩)
          exact h ⟨Z, hZc⟩ hmem hne
      rw [hfilt, ← hScard]
      exact perm_min_count rk S (Finset.mem_insert_self v₀ Ssub)
    have hsum_eq : (m + 1) * ∑ σ : Equiv.Perm V, ((Lf σ).card + (Rf σ).card) =
        2 * Nat.choose n k * Fintype.card (Equiv.Perm V) := by
      have hswapL : ∑ σ : Equiv.Perm V, (Lf σ).card =
          ∑ Q ∈ K, (Finset.univ.filter fun σ : Equiv.Perm V => Q ∈ Lf σ).card := by
        have h1 : ∀ σ : Equiv.Perm V, (Lf σ).card = ∑ Q ∈ K, if Q ∈ Lf σ then 1 else 0 := by
          intro σ
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext Q
          simp [Lf]
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Q _
        rw [Finset.card_filter]
      have hswapR : ∑ σ : Equiv.Perm V, (Rf σ).card =
          ∑ Q ∈ K, (Finset.univ.filter fun σ : Equiv.Perm V => Q ∈ Rf σ).card := by
        have h1 : ∀ σ : Equiv.Perm V, (Rf σ).card = ∑ Q ∈ K, if Q ∈ Rf σ then 1 else 0 := by
          intro σ
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          ext Q
          simp [Rf]
        simp_rw [h1]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Q _
        rw [Finset.card_filter]
      rw [Finset.sum_add_distrib, mul_add, hswapL, hswapR, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_congr rfl hcountL, Finset.sum_congr rfl hcountR]
      simp only [Finset.sum_const, smul_eq_mul, K, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      ring
    have hex : ∃ σ : Equiv.Perm V, (m + 1) * ((Lf σ).card + (Rf σ).card) ≤ 2 * Nat.choose n k := by
      by_contra h
      push Not at h
      have hgt : ∑ _σ : Equiv.Perm V, (2 * Nat.choose n k) <
          ∑ σ : Equiv.Perm V, (m + 1) * ((Lf σ).card + (Rf σ).card) := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro σ _
        exact h σ
      have hgt2 : 2 * Nat.choose n k * Fintype.card (Equiv.Perm V) <
          (m + 1) * ∑ σ : Equiv.Perm V, ((Lf σ).card + (Rf σ).card) := by
        rw [Finset.mul_sum]
        calc 2 * Nat.choose n k * Fintype.card (Equiv.Perm V)
            = ∑ _σ : Equiv.Perm V, (2 * Nat.choose n k) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
          _ < ∑ σ : Equiv.Perm V, (m + 1) * ((Lf σ).card + (Rf σ).card) := hgt
      rw [hsum_eq] at hgt2
      exact lt_irrefl _ hgt2
    obtain ⟨σ, hσ⟩ := hex
    refine ⟨Lf σ, Rf σ, hcov σ, ?_⟩
    have : 1 + (k + 1) / 2 = m + 1 := by omega
    rw [this]
    exact hσ

lemma part1 (n k : ℕ) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    let d := orderDimension (@inclusion n k)
    let t := turanLR n k
    Nat.choose n (k + 1) ≤ n * d ∧
      d ≤ t ∧ (1 + (k + 1) / 2) * t ≤ 2 * Nat.choose n k := by
  obtain ⟨L₀, R₀, hcov₀, hbound₀⟩ := turanLR_upper_bound n k hk hkn
  have hne : {d : ℕ | ∃ L R : Finset (Finset (Fin n)), CoversLR n k L R ∧ L.card + R.card = d}.Nonempty :=
    ⟨L₀.card + R₀.card, L₀, R₀, hcov₀, rfl⟩
  refine ⟨inclusion_lower_bound n k hk hkn, ?_, ?_⟩
  · apply le_csInf hne
    rintro d ⟨L, R, hcov, rfl⟩
    exact orderDimension_le_turanLR_of_cover L R hcov
  · have hle : turanLR n k ≤ L₀.card + R₀.card := Nat.sInf_le ⟨L₀, R₀, hcov₀, rfl⟩
    exact le_trans (Nat.mul_le_mul_left _ hle) hbound₀

end OMA.P_arxiv_2611_17465

namespace OMA.P2a

open OMA.S_arxiv_2611_17465

/-! ### Section 1: Ziegler's Theorem 4.1 (Acyclicity of packet orders) -/

def PacketEdge {n : ℕ} (k : ℕ) (W : Finset (Finset (Fin n))) (A B : Finset (Fin n)) : Prop :=
  ∃ H : Finset (Fin n), H.card = k + 2 ∧
    ∃ i ∈ H, ∃ j ∈ H, i < j ∧
      ((H ∈ W ∧ A = H.erase j ∧ B = H.erase i) ∨
       (H ∉ W ∧ A = H.erase i ∧ B = H.erase j))

lemma packetEdge_ne {n k : ℕ} {W : Finset (Finset (Fin n))} {A B : Finset (Fin n)}
    (h : PacketEdge k W A B) : A ≠ B := by
  obtain ⟨H, _, i, hi, j, hj, hij, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ := h
  · intro heq
    have : i ∈ H.erase j := Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩
    rw [heq] at this
    exact Finset.notMem_erase i H this
  · intro heq
    have : j ∈ H.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
    rw [heq] at this
    exact Finset.notMem_erase j H this

lemma consistent_triple {n : ℕ} {W : Finset (Finset (Fin n))} (hW : IsConsistent n 1 W)
    {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    ((({y, z} : Finset (Fin n)) ∈ W → ({x, z} : Finset (Fin n)) ∈ W) ∧
     (({x, z} : Finset (Fin n)) ∈ W → ({x, y} : Finset (Fin n)) ∈ W)) ∨
    ((({x, y} : Finset (Fin n)) ∈ W → ({x, z} : Finset (Fin n)) ∈ W) ∧
     (({x, z} : Finset (Fin n)) ∈ W → ({y, z} : Finset (Fin n)) ∈ W)) := by
  have hxz : x < z := lt_trans hxy hyz
  set K : Finset (Fin n) := {x, y, z}
  have hKc : K.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [ne_of_lt hxy, ne_of_lt hxz]),
        Finset.card_pair (ne_of_lt hyz)]
  have hKx : K.erase x = {y, z} := by
    ext u; simp only [K, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have hxy' : x ≠ y := ne_of_lt hxy
    have hxz' : x ≠ z := ne_of_lt hxz
    grind
  have hKy : K.erase y = {x, z} := by
    ext u; simp only [K, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have hxy' : x ≠ y := ne_of_lt hxy
    have hyz' : y ≠ z := ne_of_lt hyz
    grind
  have hKz : K.erase z = {x, y} := by
    ext u; simp only [K, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    have hxz' : x ≠ z := ne_of_lt hxz
    have hyz' : y ≠ z := ne_of_lt hyz
    grind
  rcases hW.2 K hKc with hL | hR
  · left
    exact ⟨fun h => hKy ▸ hL x (by simp [K]) y (by simp [K]) hxy (hKx ▸ h),
           fun h => hKz ▸ hL y (by simp [K]) z (by simp [K]) hyz (hKy ▸ h)⟩
  · right
    exact ⟨fun h => hKy ▸ hR y (by simp [K]) z (by simp [K]) hyz (hKz ▸ h),
           fun h => hKx ▸ hR x (by simp [K]) y (by simp [K]) hxy (hKy ▸ h)⟩

lemma packetEdge_zero_trans {n : ℕ} {W : Finset (Finset (Fin n))}
    (hW : IsConsistent n 1 W) {A B C : Finset (Fin n)}
    (hAB : PacketEdge 0 W A B) (hBC : PacketEdge 0 W B C) :
    PacketEdge 0 W A C := by
  have h1 : ∀ {X Y : Finset (Fin n)}, PacketEdge 0 W X Y →
      ∃ a b : Fin n, X = {a} ∧ Y = {b} ∧ a ≠ b ∧
        ((a < b ∧ ({a, b} : Finset (Fin n)) ∈ W) ∨ (b < a ∧ ({b, a} : Finset (Fin n)) ∉ W)) := by
    intro X Y ⟨H, hHc, i, hi, j, hj, hij, hdir⟩
    have hH : H = {i, j} := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi
        · rw [Finset.mem_singleton.mp hx']; exact hj
      · rw [Finset.card_pair (ne_of_lt hij), hHc]
    subst hH
    have hej : ({i, j} : Finset (Fin n)).erase j = {i} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ ne_of_lt hij, Or.inl h⟩⟩
    have hei : ({i, j} : Finset (Fin n)).erase i = {j} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ ne_of_gt hij, Or.inr h⟩⟩
    rcases hdir with ⟨hmem, rfl, rfl⟩ | ⟨hnmem, rfl, rfl⟩
    · exact ⟨i, j, hej, hei, ne_of_lt hij, Or.inl ⟨hij, hmem⟩⟩
    · exact ⟨j, i, hei, hej, ne_of_gt hij, Or.inr ⟨hij, hnmem⟩⟩
  obtain ⟨a, b, rfl, rfl, hab, hrel1⟩ := h1 hAB
  obtain ⟨b', c, hbb', rfl, hbc, hrel2⟩ := h1 hBC
  have hb_eq : b = b' := Finset.singleton_injective hbb'
  subst hb_eq
  have hbuild : ∀ x y : Fin n,
      ((x < y ∧ ({x, y} : Finset (Fin n)) ∈ W) ∨ (y < x ∧ ({y, x} : Finset (Fin n)) ∉ W)) →
      PacketEdge 0 W {x} {y} := by
    intro x y hxy
    rcases hxy with ⟨hlt, hmem⟩ | ⟨hlt, hnmem⟩
    · refine ⟨{x, y}, Finset.card_pair (ne_of_lt hlt), x, by simp, y, by simp, hlt, Or.inl ⟨hmem, ?_, ?_⟩⟩
      · ext z; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h => ⟨h ▸ ne_of_lt hlt, Or.inl h⟩, fun ⟨h1, h2⟩ => h2.resolve_right h1⟩
      · ext z; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h => ⟨h ▸ ne_of_gt hlt, Or.inr h⟩, fun ⟨h1, h2⟩ => h2.resolve_left h1⟩
    · refine ⟨{y, x}, Finset.card_pair (ne_of_lt hlt), y, by simp, x, by simp, hlt, Or.inr ⟨hnmem, ?_, ?_⟩⟩
      · ext z; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h => ⟨h ▸ ne_of_gt hlt, Or.inr h⟩, fun ⟨h1, h2⟩ => h2.resolve_left h1⟩
      · ext z; simp only [Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h => ⟨h ▸ ne_of_lt hlt, Or.inl h⟩, fun ⟨h1, h2⟩ => h2.resolve_right h1⟩
  have hac : a ≠ c := by
    intro h; subst h
    rcases hrel1 with ⟨h1, hm1⟩ | ⟨h1, hm1⟩ <;> rcases hrel2 with ⟨h2, hm2⟩ | ⟨h2, hm2⟩
    · exact lt_asymm h1 h2
    · exact hm2 hm1
    · exact hm1 hm2
    · exact lt_asymm h1 h2
  apply hbuild a c
  rcases hrel1 with ⟨hab_lt, hm1⟩ | ⟨hba_lt, hm1⟩ <;> rcases hrel2 with ⟨hbc_lt, hm2⟩ | ⟨hcb_lt, hm2⟩
  · have ht := consistent_triple hW hab_lt hbc_lt
    exact Or.inl ⟨lt_trans hab_lt hbc_lt, by tauto⟩
  · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
    · have ht := consistent_triple hW hac_lt hcb_lt
      exact Or.inl ⟨hac_lt, by tauto⟩
    · have ht := consistent_triple hW hca_lt hab_lt
      exact Or.inr ⟨hca_lt, by tauto⟩
  · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
    · have ht := consistent_triple hW hba_lt hac_lt
      exact Or.inl ⟨hac_lt, by tauto⟩
    · have ht := consistent_triple hW hbc_lt hca_lt
      exact Or.inr ⟨hca_lt, by tauto⟩
  · have ht := consistent_triple hW hcb_lt hba_lt
    exact Or.inr ⟨lt_trans hcb_lt hba_lt, by tauto⟩

lemma fin_castSucc_restrict {n : ℕ} (S : Finset (Fin (n + 1))) (hnot : Fin.last n ∉ S) :
    ∃ S' : Finset (Fin n), S = S'.map Fin.castSuccEmb := by
  let S' : Finset (Fin n) := Finset.univ.filter (fun i => i.castSucc ∈ S)
  refine ⟨S', ?_⟩
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S']
  constructor
  · intro hx
    have hne : x ≠ Fin.last n := fun h => hnot (h ▸ hx)
    refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
    simpa [Fin.castSucc_castPred] using hx
  · rintro ⟨i, hi, rfl⟩
    exact hi

lemma packetEdge_acyclic : ∀ (n k : ℕ) (W : Finset (Finset (Fin n))),
    IsConsistent n (k + 1) W → ∀ A : Finset (Fin n), ¬ Relation.TransGen (PacketEdge k W) A A := by
  intro n
  induction n with
  | zero =>
    intro k W _ A hcyc
    cases hcyc with
    | single h =>
      obtain ⟨H, hHc, i, _, _, _, _, _⟩ := h
      exact Fin.elim0 i
    | tail _ h =>
      obtain ⟨H, hHc, i, _, _, _, _, _⟩ := h
      exact Fin.elim0 i
  | succ n ih =>
    intro k W hW A hcyc
    cases k with
    | zero =>
      have htrans : ∀ {X Y}, Relation.TransGen (PacketEdge 0 W) X Y → PacketEdge 0 W X Y := by
        intro X Y h
        induction h with
        | single h1 => exact h1
        | tail _ h2 ih1 => exact packetEdge_zero_trans hW ih1 h2
      exact packetEdge_ne (htrans hcyc) rfl
    | succ k' =>
      set top : Fin (n + 1) := Fin.last n
      let tier : Finset (Fin (n + 1)) → ℕ := fun S =>
        if top ∈ S then 1 else if insert top S ∈ W then 0 else 2
      have htier_mono : ∀ {X Y}, PacketEdge (k' + 1) W X Y → tier X ≤ tier Y := by
        intro X Y ⟨H, hHc, i, hi, j, hj, hij, hdir⟩
        by_cases htop : top ∈ H
        · -- top ∈ H
          by_cases hjtop : j = top
          · subst hjtop
            have htop_not : top ∉ H.erase top := Finset.notMem_erase top H
            have htop_in : top ∈ H.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, htop⟩
            have hins : insert top (H.erase top) = H := Finset.insert_erase htop
            rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
            · simp [tier, htop_not, htop_in, hins, hHW]
            · simp [tier, htop_not, htop_in, hins, hHW]
          · have hitop : i ≠ top := ne_of_lt (lt_of_lt_of_le hij (Fin.le_last j))
            have htop_i : top ∈ H.erase i := Finset.mem_erase.mpr ⟨Ne.symm hitop, htop⟩
            have htop_j : top ∈ H.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjtop, htop⟩
            rcases hdir with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp [tier, htop_i, htop_j]
        · -- top ∉ H
          have htop_i : top ∉ H.erase i := fun h => htop (Finset.mem_of_mem_erase h)
          have htop_j : top ∉ H.erase j := fun h => htop (Finset.mem_of_mem_erase h)
          set K := insert top H
          have hKc : K.card = (k' + 1) + 1 + 2 := by rw [Finset.card_insert_of_notMem htop, hHc]
          have hKcons := hW.2 K hKc
          have hKtop : K.erase top = H := Finset.erase_insert htop
          have hitop : i < top := lt_of_le_of_ne (Fin.le_last i) (fun h => htop (h ▸ hi))
          have hjtop : j < top := lt_of_le_of_ne (Fin.le_last j) (fun h => htop (h ▸ hj))
          have hKi : K.erase i = insert top (H.erase i) :=
            Finset.erase_insert_of_ne (ne_of_gt hitop)
          have hKj : K.erase j = insert top (H.erase j) :=
            Finset.erase_insert_of_ne (ne_of_gt hjtop)
          rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
          · -- H ∈ W, X = H.erase j, Y = H.erase i
            simp only [tier, htop_j, htop_i, ↓reduceIte]
            by_cases hiW : insert top (H.erase i) ∈ W
            · have hjW : insert top (H.erase j) ∈ W := by
                rcases hKcons with hL | hR
                · exact hKj ▸ hL i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij (hKi ▸ hiW)
                · exact hKj ▸ hR j (Finset.mem_insert_of_mem hj) top (Finset.mem_insert_self top H) hjtop (hKtop ▸ hHW)
              simp [hiW, hjW]
            · split_ifs <;> omega
          · -- H ∉ W, X = H.erase i, Y = H.erase j
            simp only [tier, htop_i, htop_j, ↓reduceIte]
            by_cases hjW : insert top (H.erase j) ∈ W
            · have hiW : insert top (H.erase i) ∈ W := by
                rcases hKcons with hL | hR
                · exfalso
                  exact hHW (hKtop ▸ hL j (Finset.mem_insert_of_mem hj) top (Finset.mem_insert_self top H) hjtop (hKj ▸ hjW))
                · exact hKi ▸ hR i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij (hKj ▸ hjW)
              simp [hiW, hjW]
            · split_ifs <;> omega
      have htier_trans : ∀ {X Y}, Relation.TransGen (PacketEdge (k' + 1) W) X Y → tier X ≤ tier Y := by
        intro X Y h
        induction h with
        | single h1 => exact htier_mono h1
        | tail _ h2 ih1 => exact le_trans ih1 (htier_mono h2)
      -- Every node reachable on a cycle from A has the same tier as A!
      have hsame_tier : ∀ {X Y}, Relation.ReflTransGen (PacketEdge (k' + 1) W) A X →
          PacketEdge (k' + 1) W X Y →
          Relation.ReflTransGen (PacketEdge (k' + 1) W) Y A →
          tier X = tier A ∧ tier Y = tier A := by
        intro X Y hAX hXY hYA
        have h1 : tier A ≤ tier X := by
          rcases Relation.ReflTransGen.cases_head hAX with rfl | ⟨Z, hAZ, hZX⟩
          · exact le_rfl
          · exact htier_trans (Relation.TransGen.head' hAZ hZX)
        have h2 : tier X ≤ tier Y := htier_mono hXY
        have h3 : tier Y ≤ tier A := by
          rcases Relation.ReflTransGen.cases_head hYA with rfl | ⟨Z, hYZ, hZA⟩
          · exact le_rfl
          · exact htier_trans (Relation.TransGen.head' hYZ hZA)
        omega
      -- Helper to lift a cycle where every edge satisfies P
      by_cases htopA : top ∈ A
      · -- Case 1: tier A = 1, so every node on the cycle contains top!
        -- Define W₁ on Fin n: S ∈ W₁ ↔ insert top (S.map castSuccEmb) ∈ W
        let W₁ : Finset (Finset (Fin n)) :=
          ((Finset.univ : Finset (Fin n)).powersetCard (k' + 2)).filter
            (fun S => insert top (S.map Fin.castSuccEmb) ∈ W)
        have hW₁ : IsConsistent n (k' + 1) W₁ := by
          constructor
          · intro S hS; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          · intro M hMc
            set M' : Finset (Fin (n + 1)) := insert top (M.map Fin.castSuccEmb)
            have htop_notM : top ∉ M.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, not_exists, not_and]
              intro x _ hx; exact Fin.castSucc_ne_last x hx
            have hM'c : M'.card = (k' + 1) + 1 + 2 := by
              rw [Finset.card_insert_of_notMem htop_notM, Finset.card_map, hMc]
            have hMerase : ∀ x ∈ M,
                M'.erase x.castSucc = insert top ((M.erase x).map Fin.castSuccEmb) := by
              intro x hx
              rw [Finset.erase_insert_of_ne (Fin.castSucc_ne_last x).symm]
              congr 1
              ext y
              simp only [Finset.mem_erase, Finset.mem_map]
              constructor
              · rintro ⟨hne, z, hz, rfl⟩
                exact ⟨z, ⟨fun h => hne (congrArg Fin.castSucc h), hz⟩, rfl⟩
              · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
                exact ⟨fun h => hne (Fin.castSucc_inj.mp h), z, hz, rfl⟩
            have hmemW₁ : ∀ x ∈ M, (M.erase x ∈ W₁ ↔ M'.erase x.castSucc ∈ W) := by
              intro x hx
              have hc : (M.erase x).card = k' + 2 := by rw [Finset.card_erase_of_mem hx, hMc]; omega
              simp only [W₁, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and, hc, hMerase x hx]
            rcases hW.2 M' hM'c with hL | hR
            · left
              intro i hi j hj hij hiW
              rw [hmemW₁ j hj]
              rw [hmemW₁ i hi] at hiW
              exact hL i.castSucc (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))
                j.castSucc (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hj))
                (Fin.castSucc_lt_castSucc_iff.mpr hij) hiW
            · right
              intro i hi j hj hij hjW
              rw [hmemW₁ i hi]
              rw [hmemW₁ j hj] at hjW
              exact hR i.castSucc (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi))
                j.castSucc (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hj))
                (Fin.castSucc_lt_castSucc_iff.mpr hij) hjW
        -- Project sets containing top to Finset (Fin n)
        let proj (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
          Finset.univ.filter (fun i => i.castSucc ∈ S)
        have hproj_eq : ∀ S : Finset (Fin (n + 1)), top ∈ S →
            S = insert top ((proj S).map Fin.castSuccEmb) := by
          intro S hS
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, proj]
          constructor
          · intro hx
            by_cases hxt : x = top
            · exact Or.inl hxt
            · exact Or.inr ⟨x.castPred hxt, by simpa [Fin.castSucc_castPred] using hx, Fin.castSucc_castPred x hxt⟩
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hS
            · exact hi
        have hedge_proj : ∀ {X Y}, top ∈ X → top ∈ Y → PacketEdge (k' + 1) W X Y →
            PacketEdge k' W₁ (proj X) (proj Y) := by
          intro X Y hX hY ⟨H, hHc, i, hi, j, hj, hij, hdir⟩
          have htopH : top ∈ H := by
            rcases hdir with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact Finset.mem_of_mem_erase hX
          have hi_ne : i ≠ top := by
            rcases hdir with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩
            · exact fun h => Finset.notMem_erase top H (h ▸ hY)
            · exact fun h => Finset.notMem_erase top H (h ▸ hX)
          have hj_ne : j ≠ top := by
            rcases hdir with ⟨_, rfl, _⟩ | ⟨_, _, rfl⟩
            · exact fun h => Finset.notMem_erase top H (h ▸ hX)
            · exact fun h => Finset.notMem_erase top H (h ▸ hY)
          set H' := proj H
          have hH_eq : H = insert top (H'.map Fin.castSuccEmb) := hproj_eq H htopH
          have hH'c : H'.card = k' + 2 := by
            have htop_not : top ∉ H'.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, not_exists, not_and]
              intro x _ hx; exact Fin.castSucc_ne_last x hx
            have := congrArg Finset.card hH_eq
            rw [hHc, Finset.card_insert_of_notMem htop_not, Finset.card_map] at this
            omega
          let i' := i.castPred hi_ne
          let j' := j.castPred hj_ne
          have hi'H : i' ∈ H' := by simp [H', proj, i', Fin.castSucc_castPred, hi]
          have hj'H : j' ∈ H' := by simp [H', proj, j', Fin.castSucc_castPred, hj]
          have hij' : i' < j' := by
            have : i'.castSucc < j'.castSucc := by simpa [i', j', Fin.castSucc_castPred] using hij
            exact Fin.castSucc_lt_castSucc_iff.mp this
          have hproj_er : ∀ x (hx : x ≠ top), proj (H.erase x) = H'.erase (x.castPred hx) := by
            intro x hx
            ext u
            simp only [proj, H', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨hne, huH⟩
              exact ⟨fun h => hne (by rw [h, Fin.castSucc_castPred]), huH⟩
            · rintro ⟨hne, huH⟩
              exact ⟨fun h => hne (Fin.castSucc_inj.mp (by rw [Fin.castSucc_castPred]; exact h)), huH⟩
          have hH'W₁ : H' ∈ W₁ ↔ H ∈ W := by
            simp only [W₁, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, hH'c, ← hH_eq]
          refine ⟨H', hH'c, i', hi'H, j', hj'H, hij', ?_⟩
          rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
          · exact Or.inl ⟨hH'W₁.mpr hHW, hproj_er j hj_ne, hproj_er i hi_ne⟩
          · exact Or.inr ⟨mt hH'W₁.mp hHW, hproj_er i hi_ne, hproj_er j hj_ne⟩
        -- Build cycle in PacketEdge k' W₁ from hcyc
        have hlift : ∀ {X}, Relation.TransGen (PacketEdge (k' + 1) W) A X →
            Relation.ReflTransGen (PacketEdge (k' + 1) W) X A →
            Relation.TransGen (PacketEdge k' W₁) (proj A) (proj X) := by
          intro X hAX hXA
          induction hAX with
          | @single Y h1 =>
            have ht := hsame_tier Relation.ReflTransGen.refl h1 hXA
            have htopY : top ∈ Y := by
              by_contra hnot
              have : tier A = 1 := by simp [tier, htopA]
              have : tier Y ≠ 1 := by simp only [tier, hnot, ↓reduceIte]; split_ifs <;> omega
              omega
            exact Relation.TransGen.single (hedge_proj htopA htopY h1)
          | @tail Y Z hAY hYZ ih1 =>
            have hYA : Relation.ReflTransGen (PacketEdge (k' + 1) W) Y A :=
              Relation.ReflTransGen.head hYZ hXA
            have ht := hsame_tier (Relation.TransGen.to_reflTransGen hAY) hYZ hXA
            have htopY : top ∈ Y := by
              by_contra hnot
              have hA1 : tier A = 1 := by simp [tier, htopA]
              have hY1 : tier Y ≠ 1 := by simp only [tier, hnot, ↓reduceIte]; split_ifs <;> omega
              omega
            have htopZ : top ∈ Z := by
              by_contra hnot
              have hA1 : tier A = 1 := by simp [tier, htopA]
              have hZ1 : tier Z ≠ 1 := by simp only [tier, hnot, ↓reduceIte]; split_ifs <;> omega
              omega
            exact Relation.TransGen.tail (ih1 hYA) (hedge_proj htopY htopZ hYZ)
        exact ih k' W₁ hW₁ (proj A) (hlift hcyc Relation.ReflTransGen.refl)
      · -- Case 2: top ∉ A, so tier A ∈ {0, 2}, hence every node on the cycle avoids top!
        let W₀ : Finset (Finset (Fin n)) :=
          ((Finset.univ : Finset (Fin n)).powersetCard (k' + 3)).filter
            (fun S => S.map Fin.castSuccEmb ∈ W)
        have hW₀ : IsConsistent n (k' + 2) W₀ := by
          constructor
          · intro S hS; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
          · intro M hMc
            set M' := M.map Fin.castSuccEmb
            have hM'c : M'.card = (k' + 1) + 1 + 2 := by rw [Finset.card_map, hMc]
            have hMerase : ∀ x ∈ M, M'.erase x.castSucc = (M.erase x).map Fin.castSuccEmb := by
              intro x _
              ext y; simp only [M', Finset.mem_erase, Finset.mem_map]
              constructor
              · rintro ⟨hne, z, hz, rfl⟩
                exact ⟨z, ⟨fun h => hne (congrArg Fin.castSucc h), hz⟩, rfl⟩
              · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
                exact ⟨fun h => hne (Fin.castSucc_inj.mp h), z, hz, rfl⟩
            have hmemW₀ : ∀ x ∈ M, (M.erase x ∈ W₀ ↔ M'.erase x.castSucc ∈ W) := by
              intro x hx
              have hc : (M.erase x).card = k' + 3 := by rw [Finset.card_erase_of_mem hx, hMc]; omega
              simp only [W₀, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
                true_and, hc, hMerase x hx]
            rcases hW.2 M' hM'c with hL | hR
            · left
              intro i hi j hj hij hiW
              rw [hmemW₀ j hj]; rw [hmemW₀ i hi] at hiW
              exact hL i.castSucc (Finset.mem_map_of_mem _ hi) j.castSucc
                (Finset.mem_map_of_mem _ hj) (Fin.castSucc_lt_castSucc_iff.mpr hij) hiW
            · right
              intro i hi j hj hij hjW
              rw [hmemW₀ i hi]; rw [hmemW₀ j hj] at hjW
              exact hR i.castSucc (Finset.mem_map_of_mem _ hi) j.castSucc
                (Finset.mem_map_of_mem _ hj) (Fin.castSucc_lt_castSucc_iff.mpr hij) hjW
        let proj (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
          Finset.univ.filter (fun i => i.castSucc ∈ S)
        have hproj_eq : ∀ S : Finset (Fin (n + 1)), top ∉ S →
            S = (proj S).map Fin.castSuccEmb := by
          intro S hS
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, proj]
          constructor
          · intro hx
            have hne : x ≠ top := fun h => hS (h ▸ hx)
            exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred] using hx, Fin.castSucc_castPred x hne⟩
          · rintro ⟨i, hi, rfl⟩; exact hi
        have hedge_proj : ∀ {X Y}, top ∉ X → top ∉ Y → PacketEdge (k' + 1) W X Y →
            PacketEdge (k' + 1) W₀ (proj X) (proj Y) := by
          intro X Y hX hY ⟨H, hHc, i, hi, j, hj, hij, hdir⟩
          have htopH : top ∉ H := by
            intro htop
            have : top ∈ H.erase i ∨ top ∈ H.erase j := by
              by_cases hjtop : j = top
              · left; exact Finset.mem_erase.mpr ⟨ne_of_gt (hjtop ▸ hij), htop⟩
              · right; exact Finset.mem_erase.mpr ⟨Ne.symm hjtop, htop⟩
            rcases hdir with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> tauto
          have hi_ne : i ≠ top := fun h => htopH (h ▸ hi)
          have hj_ne : j ≠ top := fun h => htopH (h ▸ hj)
          set H' := proj H
          have hH_eq : H = H'.map Fin.castSuccEmb := hproj_eq H htopH
          have hH'c : H'.card = (k' + 1) + 2 := by
            have := congrArg Finset.card hH_eq
            rw [hHc, Finset.card_map] at this; exact this.symm
          let i' := i.castPred hi_ne
          let j' := j.castPred hj_ne
          have hi'H : i' ∈ H' := by simp [H', proj, i', Fin.castSucc_castPred, hi]
          have hj'H : j' ∈ H' := by simp [H', proj, j', Fin.castSucc_castPred, hj]
          have hij' : i' < j' := Fin.castSucc_lt_castSucc_iff.mp (by simpa [i', j', Fin.castSucc_castPred] using hij)
          have hproj_er : ∀ x (hx : x ≠ top), proj (H.erase x) = H'.erase (x.castPred hx) := by
            intro x hx
            ext u; simp only [proj, H', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨hne, huH⟩; exact ⟨fun h => hne (by rw [h, Fin.castSucc_castPred]), huH⟩
            · rintro ⟨hne, huH⟩
              exact ⟨fun h => hne (Fin.castSucc_inj.mp (by rw [Fin.castSucc_castPred]; exact h)), huH⟩
          have hH'W₀ : H' ∈ W₀ ↔ H ∈ W := by
            simp only [W₀, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, hH'c, ← hH_eq]
          refine ⟨H', hH'c, i', hi'H, j', hj'H, hij', ?_⟩
          rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
          · exact Or.inl ⟨hH'W₀.mpr hHW, hproj_er j hj_ne, hproj_er i hi_ne⟩
          · exact Or.inr ⟨mt hH'W₀.mp hHW, hproj_er i hi_ne, hproj_er j hj_ne⟩
        have htierA_ne : tier A ≠ 1 := by simp only [tier, htopA, ↓reduceIte]; split_ifs <;> omega
        have hlift : ∀ {X}, Relation.TransGen (PacketEdge (k' + 1) W) A X →
            Relation.ReflTransGen (PacketEdge (k' + 1) W) X A →
            Relation.TransGen (PacketEdge (k' + 1) W₀) (proj A) (proj X) := by
          intro X hAX hXA
          induction hAX with
          | @single Y h1 =>
            have ht := hsame_tier Relation.ReflTransGen.refl h1 hXA
            have htopY : top ∉ Y := fun h => htierA_ne (by rw [← ht.2]; simp [tier, h])
            exact Relation.TransGen.single (hedge_proj htopA htopY h1)
          | @tail Y Z hAY hYZ ih1 =>
            have hYA : Relation.ReflTransGen (PacketEdge (k' + 1) W) Y A :=
              Relation.ReflTransGen.head hYZ hXA
            have ht := hsame_tier (Relation.TransGen.to_reflTransGen hAY) hYZ hXA
            have htopY : top ∉ Y := fun h => htierA_ne (by rw [← ht.1]; simp [tier, h])
            have htopZ : top ∉ Z := fun h => htierA_ne (by rw [← ht.2]; simp [tier, h])
            exact Relation.TransGen.tail (ih1 hYA) (hedge_proj htopY htopZ hYZ)
        exact ih (k' + 1) W₀ hW₀ (proj A) (hlift hcyc Relation.ReflTransGen.refl)

lemma exists_minimal_of_acyclic {α : Type*} [DecidableEq α] (r : α → α → Prop)
    (hacyc : ∀ x, ¬ Relation.TransGen r x x) (D : Finset α) (hne : D.Nonempty) :
    ∃ x ∈ D, ∀ y ∈ D, ¬ r y x := by
  by_contra h
  push Not at h
  have hex : ∀ x : D, ∃ y : D, r y.val x.val := by
    intro ⟨x, hx⟩
    obtain ⟨y, hy, hryx⟩ := h x hx
    exact ⟨⟨y, hy⟩, hryx⟩
  choose f hf using hex
  obtain ⟨x₀, hx₀⟩ := hne
  let seq : ℕ → D := fun m => f^[m] ⟨x₀, hx₀⟩
  have hstep : ∀ m, r (seq (m + 1)).val (seq m).val := fun m => by
    have heq : seq (m + 1) = f (seq m) := Function.iterate_succ_apply' f m ⟨x₀, hx₀⟩
    rw [heq]
    exact hf (seq m)
  have hpath : ∀ a b, a < b → Relation.TransGen r (seq b).val (seq a).val := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    clear hab
    induction d with
    | zero => exact Relation.TransGen.single (hstep a)
    | succ d ih =>
      have : a + (d + 1) + 1 = (a + d + 1) + 1 := by omega
      rw [this]
      exact Relation.TransGen.head (hstep (a + d + 1)) ih
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hp := hpath a b hlt
    rw [hab_eq] at hp
    exact hacyc (seq b).val hp
  · have hp := hpath b a hgt
    rw [hab_eq] at hp
    exact hacyc (seq b).val hp

lemma isConsistent_of_downSet {n k : ℕ} {W X : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ X, A.card = k + 1)
    (hdown : ∀ A B, PacketEdge k W A B → B ∈ X → A ∈ X) :
    IsConsistent n k X := by
  refine ⟨hcard, fun M hMc => ?_⟩
  by_cases hMW : M ∈ W
  · left
    intro i hi j hj hij hMi
    exact hdown (M.erase j) (M.erase i) ⟨M, hMc, i, hi, j, hj, hij, Or.inl ⟨hMW, rfl, rfl⟩⟩ hMi
  · right
    intro i hi j hj hij hMj
    exact hdown (M.erase i) (M.erase j) ⟨M, hMc, i, hi, j, hj, hij, Or.inr ⟨hMW, rfl, rfl⟩⟩ hMj

lemma flipOrder_of_downSet {n k : ℕ} {W : Finset (Finset (Fin n))}
    (hW : IsConsistent n (k + 1) W) {X Y : Consistent n k}
    (hsub : X.val ⊆ Y.val)
    (hdownX : ∀ A B, PacketEdge k W A B → B ∈ X.val → A ∈ X.val)
    (hdownY : ∀ A B, PacketEdge k W A B → B ∈ Y.val → A ∈ Y.val) :
    flipOrder X Y := by
  suffices h : ∀ d : ℕ, ∀ X : Consistent n k,
      X.val ⊆ Y.val → (Y.val \ X.val).card = d →
      (∀ A B, PacketEdge k W A B → B ∈ X.val → A ∈ X.val) → flipOrder X Y by
    exact h (Y.val \ X.val).card X hsub rfl hdownX
  intro d
  induction d with
  | zero =>
    intro X hsub hcard _
    have hdiff : Y.val \ X.val = ∅ := Finset.card_eq_zero.mp hcard
    have heq : X = Y := Subtype.ext (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hdiff))
    subst heq
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro X hsub hcard hdownX
    have hne : (Y.val \ X.val).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨T, hTdiff, hTmin⟩ :=
      exists_minimal_of_acyclic (PacketEdge k W) (packetEdge_acyclic n k W hW) (Y.val \ X.val) hne
    have hTY : T ∈ Y.val := (Finset.mem_sdiff.mp hTdiff).1
    have hTX : T ∉ X.val := (Finset.mem_sdiff.mp hTdiff).2
    have hdownX' : ∀ A B, PacketEdge k W A B → B ∈ insert T X.val → A ∈ insert T X.val := by
      intro A B hAB hB
      rcases Finset.mem_insert.mp hB with rfl | hBX
      · have hAY : A ∈ Y.val := hdownY A B hAB hTY
        by_cases hAX : A ∈ X.val
        · exact Finset.mem_insert_of_mem hAX
        · exact absurd hAB (hTmin A (Finset.mem_sdiff.mpr ⟨hAY, hAX⟩))
      · exact Finset.mem_insert_of_mem (hdownX A B hAB hBX)
    have hcardX' : ∀ A ∈ insert T X.val, A.card = k + 1 := by
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hAX
      · exact Y.2.1 A hTY
      · exact X.2.1 A hAX
    let X' : Consistent n k := ⟨insert T X.val, isConsistent_of_downSet hcardX' hdownX'⟩
    have hflip : elementaryFlip X X' := ⟨T, hTX, rfl⟩
    have hsub' : X'.val ⊆ Y.val := Finset.insert_subset hTY hsub
    have hcard' : (Y.val \ X'.val).card = d := by
      have : Y.val \ insert T X.val = (Y.val \ X.val).erase T := by
        ext A; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [show X'.val = insert T X.val from rfl, this, Finset.card_erase_of_mem hTdiff, hcard]
      omega
    exact Relation.ReflTransGen.head hflip (ih X' hsub' hcard' hdownX')

/-! ### Section 2: Order-reversal symmetry -/

def revFin (n : ℕ) : Fin n ≃ Fin n where
  toFun := fun i => ⟨n - 1 - i.val, by omega⟩
  invFun := fun i => ⟨n - 1 - i.val, by omega⟩
  left_inv := fun i => by ext; dsimp; omega
  right_inv := fun i => by ext; dsimp; omega

lemma revFin_lt_iff {n : ℕ} (i j : Fin n) : revFin n i < revFin n j ↔ j < i := by
  change (n - 1 - i.val) < (n - 1 - j.val) ↔ j.val < i.val
  omega

lemma revFin_le_iff {n : ℕ} (i j : Fin n) : revFin n i ≤ revFin n j ↔ j ≤ i := by
  change (n - 1 - i.val) ≤ (n - 1 - j.val) ↔ j.val ≤ i.val
  omega

def revSet {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) :=
  A.map (revFin n).toEmbedding

@[simp] lemma revFin_involutive {n : ℕ} (i : Fin n) : revFin n (revFin n i) = i := by
  ext; dsimp [revFin]; omega

lemma revSet_involutive {n : ℕ} (A : Finset (Fin n)) : revSet (revSet A) = A := by
  ext x
  simp only [revSet, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [revFin_involutive]; exact hz
  · intro hx
    exact ⟨revFin n x, ⟨x, hx, rfl⟩, revFin_involutive x⟩

lemma revSet_card {n : ℕ} (A : Finset (Fin n)) : (revSet A).card = A.card :=
  Finset.card_map _

lemma revSet_erase {n : ℕ} (A : Finset (Fin n)) (x : Fin n) :
    revSet (A.erase x) = (revSet A).erase (revFin n x) := by
  ext y
  simp only [revSet, Finset.mem_map, Finset.mem_erase, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨z, ⟨hzx, hzA⟩, rfl⟩
    exact ⟨fun h => hzx ((revFin n).injective h), z, hzA, rfl⟩
  · rintro ⟨hne, z, hzA, rfl⟩
    exact ⟨z, ⟨fun h => hne (congrArg (revFin n) h), hzA⟩, rfl⟩

lemma revSet_insert {n : ℕ} (A : Finset (Fin n)) (x : Fin n) :
    revSet (insert x A) = insert (revFin n x) (revSet A) := by
  simp [revSet]

def revFam {n : ℕ} (X : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  X.image revSet

lemma mem_revFam_iff {n : ℕ} {X : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ revFam X ↔ revSet A ∈ X := by
  simp only [revFam, Finset.mem_image]
  constructor
  · rintro ⟨B, hBX, rfl⟩
    rwa [revSet_involutive]
  · intro h
    exact ⟨revSet A, h, revSet_involutive A⟩

lemma isConsistent_revFam {n k : ℕ} {X : Finset (Finset (Fin n))} (hX : IsConsistent n k X) :
    IsConsistent n k (revFam X) := by
  constructor
  · intro A hA
    rw [mem_revFam_iff] at hA
    rw [← revSet_card]
    exact hX.1 (revSet A) hA
  · intro M hMc
    have hMc' : (revSet M).card = k + 2 := by rw [revSet_card, hMc]
    rcases hX.2 (revSet M) hMc' with hL | hR
    · right
      intro i hi j hj hij hMj
      rw [mem_revFam_iff, revSet_erase] at hMj ⊢
      exact hL (revFin n j) (Finset.mem_map_of_mem _ hj) (revFin n i)
        (Finset.mem_map_of_mem _ hi) ((revFin_lt_iff j i).mpr hij) hMj
    · left
      intro i hi j hj hij hMi
      rw [mem_revFam_iff, revSet_erase] at hMi ⊢
      exact hR (revFin n j) (Finset.mem_map_of_mem _ hj) (revFin n i)
        (Finset.mem_map_of_mem _ hi) ((revFin_lt_iff j i).mpr hij) hMi

def revConsistent {n k : ℕ} (X : Consistent n k) : Consistent n k :=
  ⟨revFam X.val, isConsistent_revFam X.2⟩

lemma flipOrder_revConsistent {n k : ℕ} {X Y : Consistent n k} (h : flipOrder X Y) :
    flipOrder (revConsistent X) (revConsistent Y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail B C _ hBC ih =>
    obtain ⟨T, hTB, hCeq⟩ := hBC
    refine Relation.ReflTransGen.tail ih ⟨revSet T, ?_, ?_⟩
    · simp only [revConsistent, mem_revFam_iff, revSet_involutive]; exact hTB
    · change revFam C.val = insert (revSet T) (revFam B.val)
      rw [hCeq, revFam, revFam, Finset.image_insert]

/-! ### Section 3: Coordinatewise order and trails -/

def coordLE {n : ℕ} (F G : Finset (Fin n)) : Prop :=
  F.card = G.card ∧ ∀ t : Fin n, (G.filter (· ≤ t)).card ≤ (F.filter (· ≤ t)).card

lemma coordLE_refl {n : ℕ} (F : Finset (Fin n)) : coordLE F F :=
  ⟨rfl, fun _ => le_rfl⟩

lemma coordLE_trans {n : ℕ} {F G H : Finset (Fin n)} (h1 : coordLE F G) (h2 : coordLE G H) :
    coordLE F H :=
  ⟨h1.1.trans h2.1, fun t => le_trans (h2.2 t) (h1.2 t)⟩

lemma coordLE_antisymm {n : ℕ} {F G : Finset (Fin n)} (h1 : coordLE F G) (h2 : coordLE G F) :
    F = G := by
  ext x
  have heq : ∀ t : Fin n, (F.filter (· ≤ t)).card = (G.filter (· ≤ t)).card :=
    fun t => le_antisymm (h2.2 t) (h1.2 t)
  by_cases hx0 : x.val = 0
  · have hfilt : ∀ S : Finset (Fin n), S.filter (· ≤ x) = if x ∈ S then {x} else ∅ := by
      intro S
      ext y; simp only [Finset.mem_filter]
      have hy : y ≤ x ↔ y = x := ⟨fun h => Fin.ext (by have : y.val ≤ x.val := h; omega), fun h => h ▸ le_rfl⟩
      split_ifs with hxS
      · simp only [Finset.mem_singleton, hy]; exact ⟨And.right, fun h => ⟨h ▸ hxS, h⟩⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]; intro hyS hle; exact hxS (hy.mp hle ▸ hyS)
    have hc := heq x
    rw [hfilt F, hfilt G] at hc
    by_cases hF : x ∈ F <;> by_cases hG : x ∈ G
    · exact iff_of_true hF hG
    · simp [hF, hG] at hc
    · simp [hF, hG] at hc
    · exact iff_of_false hF hG
  · let prev : Fin n := ⟨x.val - 1, by omega⟩
    have hsplit : ∀ S : Finset (Fin n),
        (S.filter (· ≤ x)).card = (S.filter (· ≤ prev)).card + if x ∈ S then 1 else 0 := by
      intro S
      have h1 : S.filter (· ≤ x) = S.filter (· ≤ prev) ∪ (if x ∈ S then {x} else ∅) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_union]
        have hlt : y ≤ x ↔ y ≤ prev ∨ y = x := by
          change y.val ≤ x.val ↔ y.val ≤ x.val - 1 ∨ y = x
          constructor
          · intro h; by_cases h' : y.val = x.val
            · exact Or.inr (Fin.ext h')
            · exact Or.inl (by omega)
          · rintro (h | rfl) <;> omega
        split_ifs with hxS
        · simp only [Finset.mem_singleton]; constructor
          · rintro ⟨hyS, hyx⟩; rcases hlt.mp hyx with h | rfl; exact Or.inl ⟨hyS, h⟩; exact Or.inr rfl
          · rintro (⟨hyS, h⟩ | rfl); exact ⟨hyS, hlt.mpr (Or.inl h)⟩; exact ⟨hxS, le_rfl⟩
        · simp only [Finset.notMem_empty, or_false]; constructor
          · rintro ⟨hyS, hyx⟩; rcases hlt.mp hyx with h | rfl; exact ⟨hyS, h⟩; exact absurd hyS hxS
          · rintro ⟨hyS, h⟩; exact ⟨hyS, hlt.mpr (Or.inl h)⟩
      have hd : Disjoint (S.filter (· ≤ prev)) (if x ∈ S then {x} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
          rintro ⟨_, hle⟩
          have : x.val ≤ x.val - 1 := hle
          omega
        · exact Finset.disjoint_empty_right _
      rw [h1, Finset.card_union_of_disjoint hd]
      split_ifs <;> simp
    have hcx := heq x
    have hcp := heq prev
    rw [hsplit F, hsplit G, hcp] at hcx
    by_cases hF : x ∈ F <;> by_cases hG : x ∈ G
    · exact iff_of_true hF hG
    · simp [hF, hG] at hcx
    · simp [hF, hG] at hcx
    · exact iff_of_false hF hG

lemma coordLE_erase_iff {n : ℕ} {T : Finset (Fin n)} {u v : Fin n} (hu : u ∈ T) (hv : v ∈ T) :
    coordLE (T.erase v) (T.erase u) ↔ u ≤ v := by
  have hc : (T.erase v).card = (T.erase u).card := by
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu]
  have hfilt : ∀ w ∈ T, ∀ t : Fin n,
      ((T.erase w).filter (· ≤ t)).card = (T.filter (· ≤ t)).card - if w ≤ t then 1 else 0 := by
    intro w hw t
    have : (T.erase w).filter (· ≤ t) = (T.filter (· ≤ t)).erase w := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [this]
    split_ifs with hwt
    · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hw, hwt⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [hwt]), Nat.sub_zero]
  constructor
  · rintro ⟨_, hle⟩
    by_contra hgt
    push Not at hgt
    have h := hle v
    rw [hfilt u hu v, hfilt v hv v] at h
    have huv : ¬ (u ≤ v) := not_le_of_gt hgt
    have hvmem : 1 ≤ (T.filter (· ≤ v)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, le_rfl⟩⟩
    simp only [huv, le_rfl, ↓reduceIte] at h
    omega
  · intro huv
    refine ⟨hc, fun t => ?_⟩
    rw [hfilt u hu t, hfilt v hv t]
    by_cases h1 : u ≤ t <;> by_cases h2 : v ≤ t
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]; omega
    · exact absurd (le_trans huv h2) h1
    · simp [h1, h2]

lemma coordLE_revSet_iff {n : ℕ} {F G : Finset (Fin n)} :
    coordLE (revSet G) (revSet F) ↔ coordLE F G := by
  have hcard : (revSet G).card = (revSet F).card ↔ F.card = G.card := by
    rw [revSet_card, revSet_card, eq_comm]
  have hfilt_rev : ∀ (S : Finset (Fin n)) (t : Fin n),
      ((revSet S).filter (· ≤ t)).card + (S.filter (· < revFin n t)).card = S.card := by
    intro S t
    have h1 : ((revSet S).filter (· ≤ t)).card = (S.filter (fun x => revFin n t ≤ x)).card := by
      apply Finset.card_bij (fun y _ => revFin n y)
      · intro y hy
        rw [Finset.mem_filter, revSet, Finset.mem_map] at hy
        obtain ⟨⟨z, hz, rfl⟩, hyt⟩ := hy
        rw [Finset.mem_filter, Equiv.coe_toEmbedding, revFin_involutive]
        refine ⟨hz, ?_⟩
        exact (revFin_le_iff z (revFin n t)).mp (by simpa [Equiv.coe_toEmbedding] using hyt)
      · intro y₁ _ y₂ _ h; exact (revFin n).injective h
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨revFin n x, ?_, revFin_involutive x⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_map_of_mem _ hx.1, ?_⟩
        have h := (revFin_le_iff x (revFin n t)).mpr hx.2
        rwa [revFin_involutive] at h
    rw [h1]
    have hpart : S.filter (fun x => revFin n t ≤ x) ∪ S.filter (· < revFin n t) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => (le_or_gt (revFin n t) x).imp (And.intro hx) (And.intro hx)⟩
    have hdisj : Disjoint (S.filter (fun x => revFin n t ≤ x)) (S.filter (· < revFin n t)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  constructor
  · rintro ⟨hc, hle⟩
    rw [hcard] at hc
    refine ⟨hc, fun t => ?_⟩
    by_cases htlast : t.val + 1 = n
    · have hall : ∀ S : Finset (Fin n), S.filter (· ≤ t) = S := fun S => by
        ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; show x.val ≤ t.val; omega
      rw [hall G, hall F, hc]
    · let t' : Fin n := ⟨t.val + 1, by omega⟩
      have hlt_eq : ∀ S : Finset (Fin n), S.filter (· ≤ t) = S.filter (· < t') := fun S => by
        ext x; simp only [Finset.mem_filter]
        exact and_congr_right fun _ => by change x.val ≤ t.val ↔ x.val < t.val + 1; omega
      have h1 := hfilt_rev F (revFin n t')
      have h2 := hfilt_rev G (revFin n t')
      rw [revFin_involutive] at h1 h2
      have h3 := hle (revFin n t')
      rw [hlt_eq G, hlt_eq F]
      omega
  · rintro ⟨hc, hle⟩
    refine ⟨hcard.mpr hc, fun t => ?_⟩
    have h1 := hfilt_rev F t
    have h2 := hfilt_rev G t
    by_cases h0 : (revFin n t).val = 0
    · have hempty : ∀ S : Finset (Fin n), S.filter (· < revFin n t) = ∅ := fun S => by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; show ¬ (x.val < (revFin n t).val); omega
      rw [hempty F, Finset.card_empty, add_zero] at h1
      rw [hempty G, Finset.card_empty, add_zero] at h2
      omega
    · let u : Fin n := ⟨(revFin n t).val - 1, by omega⟩
      have hlt_eq : ∀ S : Finset (Fin n), S.filter (· < revFin n t) = S.filter (· ≤ u) := fun S => by
        ext x; simp only [Finset.mem_filter]
        exact and_congr_right fun _ => by change x.val < (revFin n t).val ↔ x.val ≤ (revFin n t).val - 1; omega
      have h3 := hle u
      rw [hlt_eq F] at h1
      rw [hlt_eq G] at h2
      omega

lemma coordLE_sum_le {n : ℕ} {F G : Finset (Fin n)} (h : coordLE F G) :
    (∑ a ∈ F, a.val) ≤ ∑ b ∈ G, b.val := by
  have hsum : ∀ S : Finset (Fin n),
      (∑ x ∈ S, x.val) + ∑ t : Fin n, (S.filter (· ≤ t)).card = n * S.card := by
    intro S
    have h1 : ∑ t : Fin n, (S.filter (· ≤ t)).card = ∑ x ∈ S, (n - x.val) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.card_filter]
      have : (Finset.univ.filter (fun t : Fin n => x ≤ t)).card = n - x.val := by
        have hbij : (Finset.univ.filter (fun t : Fin n => x ≤ t)).card =
            (Finset.Ico x.val n).card := by
          apply Finset.card_bij (fun t _ => t.val)
          · intro t ht; rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩
          · intro a _ b _ hab; exact Fin.ext hab
          · intro m hm; rw [Finset.mem_Ico] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      exact this
    rw [h1, ← Finset.sum_add_distrib]
    calc ∑ x ∈ S, (x.val + (n - x.val)) = ∑ _x ∈ S, n :=
          Finset.sum_congr rfl (fun x _ => Nat.add_sub_of_le (le_of_lt x.isLt))
      _ = n * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hF := hsum F
  have hG := hsum G
  have hle : ∑ t : Fin n, (G.filter (· ≤ t)).card ≤ ∑ t : Fin n, (F.filter (· ≤ t)).card :=
    Finset.sum_le_sum (fun t _ => h.2 t)
  rw [h.1] at hF
  omega

lemma coordLE_sum_lt {n : ℕ} {F G : Finset (Fin n)} (h : coordLE F G) (hne : F ≠ G) :
    (∑ a ∈ F, a.val) < ∑ b ∈ G, b.val := by
  have hsum : ∀ S : Finset (Fin n),
      (∑ x ∈ S, x.val) + ∑ t : Fin n, (S.filter (· ≤ t)).card = n * S.card := by
    intro S
    have h1 : ∑ t : Fin n, (S.filter (· ≤ t)).card = ∑ x ∈ S, (n - x.val) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter (fun t : Fin n => x ≤ t)).card =
          (Finset.Ico x.val n).card := by
        apply Finset.card_bij (fun t _ => t.val)
        · intro t ht; rw [Finset.mem_Ico]; exact ⟨(Finset.mem_filter.mp ht).2, t.isLt⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm; rw [Finset.mem_Ico] at hm
          exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    rw [h1, ← Finset.sum_add_distrib]
    calc ∑ x ∈ S, (x.val + (n - x.val)) = ∑ _x ∈ S, n :=
          Finset.sum_congr rfl (fun x _ => Nat.add_sub_of_le (le_of_lt x.isLt))
      _ = n * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hstrict : ∃ t : Fin n, (G.filter (· ≤ t)).card < (F.filter (· ≤ t)).card := by
    by_contra hall
    push Not at hall
    exact hne (coordLE_antisymm h ⟨h.1.symm, hall⟩)
  obtain ⟨t₀, ht₀⟩ := hstrict
  have hlt : ∑ t : Fin n, (G.filter (· ≤ t)).card < ∑ t : Fin n, (F.filter (· ≤ t)).card :=
    Finset.sum_lt_sum (fun t _ => h.2 t) ⟨t₀, Finset.mem_univ t₀, ht₀⟩
  have hF := hsum F
  have hG := hsum G
  rw [h.1] at hF
  omega

/-! ### Section 4: Left and right trails (`tauLeft`, `tauRight`) -/

def tauLeftList {n : ℕ} (A : Finset (Fin n)) : List (Fin n) → Option (Finset (Fin n))
  | [] => some ∅
  | p :: ps =>
    if h : (A.filter (· ≤ p)).Nonempty then
      (tauLeftList (A.erase ((A.filter (· ≤ p)).max' h)) ps).map
        (insert ((A.filter (· ≤ p)).max' h))
    else none

def tauLeft {n : ℕ} (A P : Finset (Fin n)) : Option (Finset (Fin n)) :=
  tauLeftList A (P.sort (· ≥ ·))

def tauRight {n : ℕ} (B Q : Finset (Fin n)) : Option (Finset (Fin n)) :=
  (tauLeft (revSet B) (revSet Q)).map revSet

lemma tauLeftList_isSome_iff {n : ℕ} :
    ∀ (ps : List (Fin n)) (A : Finset (Fin n)), ps.Pairwise (· > ·) →
      ((tauLeftList A ps).isSome ↔ ∀ t : Fin n, (ps.toFinset.filter (· ≤ t)).card ≤ (A.filter (· ≤ t)).card) := by
  intro ps
  induction ps with
  | nil =>
    intro A _
    simp [tauLeftList]
  | cons p ps ih =>
    intro A hpair
    have hgt : ∀ q ∈ ps, q < p := (List.pairwise_cons.mp hpair).1
    have hpair' : ps.Pairwise (· > ·) := (List.pairwise_cons.mp hpair).2
    have hp_not : p ∉ ps := fun h => lt_irrefl p (hgt p h)
    have hps_eq : (p :: ps).toFinset = insert p ps.toFinset := by simp
    unfold tauLeftList
    split_ifs with hne
    · set a := (A.filter (· ≤ p)).max' hne
      have ha_mem : a ∈ A.filter (· ≤ p) := Finset.max'_mem _ hne
      have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
      have hap : a ≤ p := (Finset.mem_filter.mp ha_mem).2
      have ha_max : ∀ x ∈ A, x ≤ p → x ≤ a := fun x hx hxp =>
        Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
      rw [Option.isSome_map, ih (A.erase a) hpair']
      constructor
      · intro h t
        rw [hps_eq]
        by_cases hpt : p ≤ t
        · have hat : a ≤ t := le_trans hap hpt
          have h1 : ((insert p ps.toFinset).filter (· ≤ t)).card = (ps.toFinset.filter (· ≤ t)).card + 1 := by
            rw [Finset.filter_insert, if_pos hpt, Finset.card_insert_of_notMem]
            simp [hp_not]
          have h2 : ((A.erase a).filter (· ≤ t)).card + 1 = (A.filter (· ≤ t)).card := by
            have : (A.erase a).filter (· ≤ t) = (A.filter (· ≤ t)).erase a := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [this]
            exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨haA, hat⟩)
          have ht := h t
          omega
        · have h1 : (insert p ps.toFinset).filter (· ≤ t) = ps.toFinset.filter (· ≤ t) := by
            rw [Finset.filter_insert, if_neg hpt]
          rw [h1]
          exact le_trans (h t) (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset a A)))
      · intro h t
        rw [hps_eq] at h
        by_cases hat : a ≤ t
        · have h2 : ((A.erase a).filter (· ≤ t)).card + 1 = (A.filter (· ≤ t)).card := by
            have : (A.erase a).filter (· ≤ t) = (A.filter (· ≤ t)).erase a := by
              ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
            rw [this]
            exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨haA, hat⟩)
          by_cases hpt : p ≤ t
          · have ht := h t
            rw [Finset.filter_insert, if_pos hpt, Finset.card_insert_of_notMem (by simp [hp_not])] at ht
            omega
          · -- a ≤ t < p: A.filter (· ≤ t) = A.filter (· ≤ p)!
            have hAeq : A.filter (· ≤ t) = A.filter (· ≤ p) := by
              ext x; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hx, hxt⟩ => ⟨hx, le_of_lt (lt_of_le_of_lt hxt (lt_of_not_ge hpt))⟩,
                     fun ⟨hx, hxp⟩ => ⟨hx, le_trans (ha_max x hx hxp) hat⟩⟩
            have hp_le := h p
            rw [Finset.filter_insert, if_pos le_rfl, Finset.card_insert_of_notMem (by simp [hp_not])] at hp_le
            have hsub : ps.toFinset.filter (· ≤ t) ⊆ ps.toFinset.filter (· ≤ p) := fun x hx => by
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, le_of_lt (hgt x (List.mem_toFinset.mp hx.1))⟩
            have hcard_le := Finset.card_le_card hsub
            rw [hAeq] at h2
            omega
        · -- t < a: a ∉ A.filter (· ≤ t)
          have hAeq : (A.erase a).filter (· ≤ t) = A.filter (· ≤ t) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hx⟩, hxt⟩ => ⟨hx, hxt⟩,
                   fun ⟨hx, hxt⟩ => ⟨⟨fun heq => hat (heq ▸ hxt), hx⟩, hxt⟩⟩
          rw [hAeq]
          have hsub : ps.toFinset.filter (· ≤ t) ⊆ (insert p ps.toFinset).filter (· ≤ t) :=
            Finset.filter_subset_filter _ (Finset.subset_insert p _)
          exact le_trans (Finset.card_le_card hsub) (h t)
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro h
      have hp := h p
      rw [hps_eq, Finset.filter_insert, if_pos le_rfl] at hp
      have hpos : 0 < (A.filter (· ≤ p)).card := lt_of_lt_of_le (Finset.card_pos.mpr ⟨p, Finset.mem_insert_self _ _⟩) hp
      exact hne (Finset.card_pos.mp hpos)

lemma tauLeft_isSome_iff {n : ℕ} (A P : Finset (Fin n)) :
    (tauLeft A P).isSome ↔ ∀ t : Fin n, (P.filter (· ≤ t)).card ≤ (A.filter (· ≤ t)).card := by
  unfold tauLeft
  have hpair : (P.sort (· ≥ ·)).Pairwise (· > ·) := by
    have hle := P.pairwise_sort (· ≥ ·)
    have hnd := P.sort_nodup (· ≥ ·)
    exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))
  rw [tauLeftList_isSome_iff _ A hpair]
  have hset : (P.sort (· ≥ ·)).toFinset = P := by
    ext x; simp
  rw [hset]

lemma tauLeftList_spec {n : ℕ} :
    ∀ (ps : List (Fin n)) (A T : Finset (Fin n)), ps.Pairwise (· > ·) →
      tauLeftList A ps = some T →
      T ⊆ A ∧ coordLE T ps.toFinset ∧ ∀ S : Finset (Fin n), S ⊆ A → coordLE S ps.toFinset → coordLE S T := by
  intro ps
  induction ps with
  | nil =>
    intro A T _ h
    simp only [tauLeftList, Option.some.injEq] at h
    subst h
    refine ⟨Finset.empty_subset A, coordLE_refl ∅, fun S _ hS => ?_⟩
    simpa using hS
  | cons p ps ih =>
    intro A T hpair h
    have hgt : ∀ q ∈ ps, q < p := (List.pairwise_cons.mp hpair).1
    have hpair' : ps.Pairwise (· > ·) := (List.pairwise_cons.mp hpair).2
    have hp_not : p ∉ ps := fun h1 => lt_irrefl p (hgt p h1)
    unfold tauLeftList at h
    split_ifs at h with hne
    · set a := (A.filter (· ≤ p)).max' hne
      have ha_mem : a ∈ A.filter (· ≤ p) := Finset.max'_mem _ hne
      have haA : a ∈ A := (Finset.mem_filter.mp ha_mem).1
      have hap : a ≤ p := (Finset.mem_filter.mp ha_mem).2
      have ha_max : ∀ x ∈ A, x ≤ p → x ≤ a := fun x hx hxp =>
        Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
      rw [Option.map_eq_some_iff] at h
      obtain ⟨T', hT'eq, rfl⟩ := h
      obtain ⟨hT'sub, hT'le, hT'max⟩ := ih (A.erase a) T' hpair' hT'eq
      have ha_notT' : a ∉ T' := fun h1 => Finset.notMem_erase a A (hT'sub h1)
      have hps_eq : (p :: ps).toFinset = insert p ps.toFinset := by simp
      have hTsub : insert a T' ⊆ A := Finset.insert_subset haA (Finset.Subset.trans hT'sub (Finset.erase_subset a A))
      have hTcard : (insert a T').card = (p :: ps).toFinset.card := by
        rw [hps_eq, Finset.card_insert_of_notMem ha_notT', Finset.card_insert_of_notMem (by simp [hp_not]), hT'le.1]
      have hTle : coordLE (insert a T') (p :: ps).toFinset := by
        refine ⟨hTcard, fun t => ?_⟩
        rw [hps_eq, Finset.filter_insert, Finset.filter_insert]
        split_ifs with hpt hat
        · rw [Finset.card_insert_of_notMem (by simp [hp_not]), Finset.card_insert_of_notMem (by simp [ha_notT'])]
          exact Nat.add_le_add_right (hT'le.2 t) 1
        · exact absurd (le_trans hap hpt) hat
        · rw [Finset.card_insert_of_notMem (by simp [ha_notT'])]
          exact le_trans (hT'le.2 t) (Nat.le_succ _)
        · exact hT'le.2 t
      refine ⟨hTsub, hTle, fun S hSA hSle => ?_⟩
      have hSne : S.Nonempty := by
        rw [← Finset.card_pos, hSle.1, hps_eq, Finset.card_insert_of_notMem (by simp [hp_not])]
        omega
      set s := S.max' hSne
      have hsS : s ∈ S := Finset.max'_mem S hSne
      have hsp : s ≤ p := by
        have h1 := hSle.2 p
        have h2 : (p :: ps).toFinset.filter (· ≤ p) = (p :: ps).toFinset := by
          ext x; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, and_iff_left_iff_imp]
          rintro (rfl | hq); exact le_rfl; exact le_of_lt (hgt x hq)
        rw [h2, ← hSle.1] at h1
        have h3 : S.filter (· ≤ p) = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) h1
        have hs_in : s ∈ S.filter (· ≤ p) := by rw [h3]; exact hsS
        exact (Finset.mem_filter.mp hs_in).2
      have hsa : s ≤ a := ha_max s (hSA hsS) hsp
      have hS'_sub : S.erase s ⊆ A.erase a := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxs, hxS⟩
        refine Finset.mem_erase.mpr ⟨fun hxa => ?_, hSA hxS⟩
        have hxs_le : x ≤ s := Finset.le_max' S x hxS
        exact hxs (le_antisymm hxs_le (hxa ▸ hsa))
      have hS'_le : coordLE (S.erase s) ps.toFinset := by
        refine ⟨by rw [Finset.card_erase_of_mem hsS, hSle.1, hps_eq,
            Finset.card_insert_of_notMem (by simp [hp_not])]; omega, fun t => ?_⟩
        by_cases hst : s ≤ t
        · have h1 : (S.erase s).filter (· ≤ t) = S.erase s := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase, and_iff_left_iff_imp]
            rintro ⟨_, hxS⟩; exact le_trans (Finset.le_max' S x hxS) hst
          rw [h1, Finset.card_erase_of_mem hsS, hSle.1, hps_eq,
              Finset.card_insert_of_notMem (by simp [hp_not]), Nat.add_sub_cancel]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        · have hpt : ¬ (p ≤ t) := fun h => hst (le_trans hsp h)
          have h1 : (S.erase s).filter (· ≤ t) = S.filter (· ≤ t) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hxS⟩, hxt⟩ => ⟨hxS, hxt⟩,
                   fun ⟨hxS, hxt⟩ => ⟨⟨fun h => hst (h ▸ hxt), hxS⟩, hxt⟩⟩
          have h2 := hSle.2 t
          rw [hps_eq, Finset.filter_insert, if_neg hpt] at h2
          rw [h1]; exact h2
      have hS'T' : coordLE (S.erase s) T' := hT'max (S.erase s) hS'_sub hS'_le
      refine ⟨hSle.1.trans hTcard.symm, fun t => ?_⟩
      have hSins : S = insert s (S.erase s) := (Finset.insert_erase hsS).symm
      conv_rhs => rw [hSins]
      rw [Finset.filter_insert, Finset.filter_insert]
      split_ifs with hat hst
      · rw [Finset.card_insert_of_notMem (by simp [ha_notT']),
            Finset.card_insert_of_notMem (by simp)]
        exact Nat.add_le_add_right (hS'T'.2 t) 1
      · exact absurd (le_trans hsa hat) hst
      · rw [Finset.card_insert_of_notMem (by simp)]
        exact le_trans (hS'T'.2 t) (Nat.le_succ _)
      · exact hS'T'.2 t

lemma tauLeft_spec {n : ℕ} {A P T : Finset (Fin n)} (h : tauLeft A P = some T) :
    T ⊆ A ∧ coordLE T P ∧ ∀ S : Finset (Fin n), S ⊆ A → coordLE S P → coordLE S T := by
  unfold tauLeft at h
  have hpair : (P.sort (· ≥ ·)).Pairwise (· > ·) :=
    ((P.pairwise_sort (· ≥ ·)).and (P.sort_nodup (· ≥ ·))).imp (fun h1 => lt_of_le_of_ne h1.1 (Ne.symm h1.2))
  have hset : (P.sort (· ≥ ·)).toFinset = P := by ext x; simp
  simpa [hset] using tauLeftList_spec (P.sort (· ≥ ·)) A T hpair h

lemma tauLeft_of_subset {n : ℕ} {A P : Finset (Fin n)} (hsub : P ⊆ A) :
    tauLeft A P = some P := by
  have his : (tauLeft A P).isSome := (tauLeft_isSome_iff A P).mpr (fun t =>
    Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp his
  obtain ⟨_, hTle, hTmax⟩ := tauLeft_spec hT
  have hPT : coordLE P T := hTmax P hsub (coordLE_refl P)
  rw [hT, coordLE_antisymm hPT hTle]

lemma tauLeftList_insert_bump {n : ℕ} :
    ∀ (ps : List (Fin n)) (A' : Finset (Fin n)) (a : Fin n) (T' : Finset (Fin n)),
      a ∉ A' → tauLeftList A' ps = some T' →
      ∃ u ∈ insert a T', tauLeftList (insert a A') ps = some ((insert a T').erase u) := by
  intro ps
  induction ps with
  | nil =>
    intro A' a T' _ h
    simp only [tauLeftList, Option.some.injEq] at h
    subst h
    refine ⟨a, Finset.mem_singleton_self a, ?_⟩
    simp [tauLeftList]
  | cons q qs ih =>
    intro A' a T' haA' h
    unfold tauLeftList at h
    split_ifs at h with hne
    · set b := (A'.filter (· ≤ q)).max' hne
      have hb_mem : b ∈ A'.filter (· ≤ q) := Finset.max'_mem _ hne
      have hbA' : b ∈ A' := (Finset.mem_filter.mp hb_mem).1
      have hbq : b ≤ q := (Finset.mem_filter.mp hb_mem).2
      have hab_ne : a ≠ b := fun heq => haA' (heq ▸ hbA')
      rw [Option.map_eq_some_iff] at h
      obtain ⟨T'', hT''eq, rfl⟩ := h
      have hsub : ∀ (ls : List (Fin n)) (B U : Finset (Fin n)), tauLeftList B ls = some U → U ⊆ B := by
        intro ls; induction ls with
        | nil => intro B U hU; simp only [tauLeftList, Option.some.injEq] at hU; subst hU; exact Finset.empty_subset B
        | cons r rs ihr =>
          intro B U hU; unfold tauLeftList at hU; split_ifs at hU with hr
          rw [Option.map_eq_some_iff] at hU; obtain ⟨U', hU', rfl⟩ := hU
          exact Finset.insert_subset (Finset.mem_filter.mp (Finset.max'_mem _ hr)).1
            (Finset.Subset.trans (ihr _ _ hU') (Finset.erase_subset _ _))
      have hb_notT'' : b ∉ T'' := fun h1 => Finset.notMem_erase b A' (hsub qs (A'.erase b) T'' hT''eq h1)
      have ha_notT'' : a ∉ T'' := fun h1 => haA' (Finset.erase_subset b A' (hsub qs (A'.erase b) T'' hT''eq h1))
      have hne2 : ((insert a A').filter (· ≤ q)).Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hbA', hbq⟩⟩
      unfold tauLeftList
      rw [dif_pos hne2]
      by_cases hpick : a ≤ q ∧ b < a
      · -- max' of (insert a A').filter (· ≤ q) is a!
        have hmax_a : ((insert a A').filter (· ≤ q)).max' hne2 = a := by
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx
            rw [Finset.mem_filter, Finset.mem_insert] at hx
            rcases hx.1 with rfl | hxA'
            · exact le_rfl
            · exact le_trans (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hxA', hx.2⟩)) (le_of_lt hpick.2)
          · exact Finset.le_max' _ a (Finset.mem_filter.mpr ⟨Finset.mem_insert_self a A', hpick.1⟩)
        rw [hmax_a, Finset.erase_insert haA']
        have hA'eq : A' = insert b (A'.erase b) := (Finset.insert_erase hbA').symm
        rw [hA'eq]
        obtain ⟨u, hu_in, hu_eq⟩ := ih (A'.erase b) b T'' (Finset.notMem_erase b A') hT''eq
        have hua : u ≠ a := by
          intro h; subst h
          rcases Finset.mem_insert.mp hu_in with h1 | h2
          · exact hab_ne h1
          · exact ha_notT'' h2
        refine ⟨u, Finset.mem_insert_of_mem hu_in, ?_⟩
        rw [hu_eq, Option.map_some]
        congr 1
        rw [Finset.erase_insert_of_ne hua.symm]
      · -- max' of (insert a A').filter (· ≤ q) is b!
        have hmax_b : ((insert a A').filter (· ≤ q)).max' hne2 = b := by
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx
            rw [Finset.mem_filter, Finset.mem_insert] at hx
            rcases hx.1 with rfl | hxA'
            · by_contra hgt
              exact hpick ⟨hx.2, lt_of_not_ge hgt⟩
            · exact Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hxA', hx.2⟩)
          · exact Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hbA', hbq⟩)
        rw [hmax_b, Finset.erase_insert_of_ne hab_ne]
        obtain ⟨u, hu_in, hu_eq⟩ := ih (A'.erase b) a T'' (fun h => haA' (Finset.mem_of_mem_erase h)) hT''eq
        have hub : u ≠ b := by
          intro h; subst h
          rcases Finset.mem_insert.mp hu_in with h1 | h2
          · exact hab_ne h1.symm
          · exact hb_notT'' h2
        refine ⟨u, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hu_in with heq | huT''
          · rw [heq]; exact Finset.mem_insert_self a _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huT'')
        · rw [hu_eq, Option.map_some]
          congr 1
          rw [Finset.insert_comm a b T'', Finset.erase_insert_of_ne hub.symm]

lemma tauLeftList_erase_subset {n : ℕ} :
    ∀ (ps : List (Fin n)) (A T : Finset (Fin n)), ps.Pairwise (· > ·) →
      tauLeftList A ps = some T → ∀ x ∈ ps,
      ∃ u ∈ T, tauLeftList A (ps.erase x) = some (T.erase u) := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ x hx; simp at hx
  | cons p ps ih =>
    intro A T hpair h x hx
    have hgt : ∀ q ∈ ps, q < p := (List.pairwise_cons.mp hpair).1
    have hpair' : ps.Pairwise (· > ·) := (List.pairwise_cons.mp hpair).2
    unfold tauLeftList at h
    split_ifs at h with hne
    · set a := (A.filter (· ≤ p)).max' hne
      have haA : a ∈ A := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
      rw [Option.map_eq_some_iff] at h
      obtain ⟨T', hT'eq, rfl⟩ := h
      by_cases hxp : x = p
      · subst hxp
        rw [List.erase_cons_head]
        have hAeq : A = insert a (A.erase a) := (Finset.insert_erase haA).symm
        rw [hAeq]
        exact tauLeftList_insert_bump ps (A.erase a) a T' (Finset.notMem_erase a A) hT'eq
      · have hxps : x ∈ ps := (List.mem_cons.mp hx).resolve_left hxp
        rw [List.erase_cons_tail (by simp [Ne.symm hxp])]
        unfold tauLeftList
        rw [dif_pos hne]
        obtain ⟨u, huT', hu_eq⟩ := ih (A.erase a) T' hpair' hT'eq x hxps
        have hua : u ≠ a := by
          obtain ⟨hT'sub, _, _⟩ := tauLeftList_spec ps (A.erase a) T' hpair' hT'eq
          exact fun heq => Finset.notMem_erase a A (hT'sub (heq ▸ huT'))
        refine ⟨u, Finset.mem_insert_of_mem huT', ?_⟩
        rw [hu_eq, Option.map_some]
        congr 1
        rw [Finset.erase_insert_of_ne hua.symm]

lemma sort_desc_erase_eq {n : ℕ} (H : Finset (Fin n)) (x : Fin n) :
    (H.erase x).sort (· ≥ ·) = (H.sort (· ≥ ·)).erase x := by
  have hnd1 : ((H.erase x).sort (· ≥ ·)).Nodup := (H.erase x).sort_nodup (· ≥ ·)
  have hnd2 : ((H.sort (· ≥ ·)).erase x).Nodup := (H.sort_nodup (· ≥ ·)).erase _
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    ((H.erase x).pairwise_sort (· ≥ ·))
    ((H.pairwise_sort (· ≥ ·)).sublist List.erase_sublist)
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro y
  rw [Finset.mem_sort, Finset.mem_erase, List.Nodup.mem_erase_iff (H.sort_nodup (· ≥ ·)),
      Finset.mem_sort]

lemma tauLeft_erase_of_isSome {n : ℕ} {A H T : Finset (Fin n)} (h : tauLeft A H = some T) :
    (∀ x ∈ H, ∃ u ∈ T, tauLeft A (H.erase x) = some (T.erase u)) ∧
    (∀ x ∈ H, ∀ y ∈ H, x < y → ∀ u ∈ T, ∀ v ∈ T,
      tauLeft A (H.erase x) = some (T.erase u) →
      tauLeft A (H.erase y) = some (T.erase v) → u ≤ v) := by
  have hpair : (H.sort (· ≥ ·)).Pairwise (· > ·) :=
    ((H.pairwise_sort (· ≥ ·)).and (H.sort_nodup (· ≥ ·))).imp (fun h1 => lt_of_le_of_ne h1.1 (Ne.symm h1.2))
  constructor
  · intro x hx
    unfold tauLeft at h ⊢
    rw [sort_desc_erase_eq]
    exact tauLeftList_erase_subset (H.sort (· ≥ ·)) A T hpair h x ((Finset.mem_sort (· ≥ ·)).mpr hx)
  · intro x hx y hy hxy u hu v hv hxu hyv
    obtain ⟨hTvsub, hTvle, _⟩ := tauLeft_spec hyv
    obtain ⟨_, _, hTumax⟩ := tauLeft_spec hxu
    have hHer : coordLE (H.erase y) (H.erase x) := (coordLE_erase_iff hx hy).mpr (le_of_lt hxy)
    have hle : coordLE (T.erase v) (T.erase u) :=
      hTumax (T.erase v) hTvsub (coordLE_trans hTvle hHer)
    exact (coordLE_erase_iff hu hv).mp hle

lemma tauLeftList_append {n : ℕ} :
    ∀ (ps qs : List (Fin n)) (A : Finset (Fin n)),
      (tauLeftList A (ps ++ qs)).isSome →
      ∃ U : Finset (Fin n), tauLeftList A ps = some U ∧
        tauLeftList A (ps ++ qs) = (tauLeftList (A \ U) qs).map (U ∪ ·) := by
  intro ps
  induction ps with
  | nil =>
    intro qs A _
    refine ⟨∅, rfl, ?_⟩
    simp
  | cons p ps ih =>
    intro qs A his
    rw [List.cons_append] at his ⊢
    unfold tauLeftList at his
    split_ifs at his with hne
    · set a := (A.filter (· ≤ p)).max' hne
      rw [Option.isSome_map] at his
      obtain ⟨U', hU'eq, hrest⟩ := ih qs (A.erase a) his
      refine ⟨insert a U', ?_, ?_⟩
      · unfold tauLeftList; rw [dif_pos hne, hU'eq]; rfl
      · conv_lhs => unfold tauLeftList
        rw [dif_pos hne, hrest]
        have hsdiff : A \ insert a U' = A.erase a \ U' := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsdiff, Option.map_map]
        congr 1; funext S; simp only [Function.comp_apply, Finset.insert_union]; rfl
    · simp at his

lemma tauLeft_repair_of_none {n : ℕ} {A H : Finset (Fin n)} (hnone : tauLeft A H = none) :
    (∀ x ∈ H, ∀ y ∈ H, x < y → (tauLeft A (H.erase y)).isSome → (tauLeft A (H.erase x)).isSome) ∧
    (∀ x ∈ H, ∀ y ∈ H, ∀ T₁ T₂ : Finset (Fin n),
      tauLeft A (H.erase x) = some T₁ → tauLeft A (H.erase y) = some T₂ → T₁ = T₂) := by
  constructor
  · intro x hx y hy hxy hySome
    rw [tauLeft_isSome_iff] at hySome ⊢
    intro t
    have hcoord : coordLE (H.erase y) (H.erase x) := (coordLE_erase_iff hx hy).mpr (le_of_lt hxy)
    exact le_trans (hcoord.2 t) (hySome t)
  · intro x hx y hy T₁ T₂ hT₁ hT₂
    -- Find minimal d where (A.filter (· ≤ d)).card < (H.filter (· ≤ d)).card
    have hex_bad : (Finset.univ.filter (fun t : Fin n => (A.filter (· ≤ t)).card < (H.filter (· ≤ t)).card)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have his : (tauLeft A H).isSome := (tauLeft_isSome_iff A H).mpr (fun t => by
        by_contra hlt
        push Not at hlt
        have : t ∈ Finset.univ.filter (fun t : Fin n => (A.filter (· ≤ t)).card < (H.filter (· ≤ t)).card) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩
        rw [hempty] at this; simp at this)
      rw [hnone] at his; simp at his
    set bad := Finset.univ.filter (fun t : Fin n => (A.filter (· ≤ t)).card < (H.filter (· ≤ t)).card)
    set d := bad.min' hex_bad
    have hd_bad : (A.filter (· ≤ d)).card < (H.filter (· ≤ d)).card :=
      (Finset.mem_filter.mp (Finset.min'_mem bad hex_bad)).2
    have hle_d : ∀ z ∈ H, (tauLeft A (H.erase z)).isSome → z ≤ d := by
      intro z hz hzSome
      rw [tauLeft_isSome_iff] at hzSome
      by_contra hgt
      push Not at hgt
      have h1 := hzSome d
      have heq : (H.erase z).filter (· ≤ d) = H.filter (· ≤ d) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, huH⟩, hud⟩ => ⟨huH, hud⟩, fun ⟨huH, hud⟩ => ⟨⟨fun h => not_lt_of_ge hud (h ▸ hgt), huH⟩, hud⟩⟩
      rw [heq] at h1
      omega
    have hxd : x ≤ d := hle_d x hx (by simp [hT₁])
    have hyd : y ≤ d := hle_d y hy (by simp [hT₂])
    -- Split (H.erase z).sort (· ≥ ·) into (> d) ++ (≤ d)
    have hgt_list : ∀ z ∈ H, z ≤ d →
        (H.erase z).sort (· ≥ ·) =
          (H.filter (· > d)).sort (· ≥ ·) ++ ((H.erase z).filter (· ≤ d)).sort (· ≥ ·) := by
      intro z hz hzd
      set l1 := (H.filter (· > d)).sort (· ≥ ·)
      set l2 := ((H.erase z).filter (· ≤ d)).sort (· ≥ ·)
      have hdisj : Disjoint (H.filter (· > d)) ((H.erase z).filter (· ≤ d)) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hnd : (l1 ++ l2).Nodup := by
        rw [List.nodup_append]
        refine ⟨(H.filter (· > d)).sort_nodup _, ((H.erase z).filter (· ≤ d)).sort_nodup _, fun a ha b hb => ?_⟩
        rw [Finset.mem_sort] at ha hb
        intro heq; subst heq
        exact Finset.disjoint_left.mp hdisj ha hb
      have hsorted : (l1 ++ l2).Pairwise (· ≥ ·) := by
        rw [List.pairwise_append]
        refine ⟨(H.filter (· > d)).pairwise_sort _, ((H.erase z).filter (· ≤ d)).pairwise_sort _, fun a ha b hb => ?_⟩
        rw [Finset.mem_sort] at ha hb
        exact le_of_lt (lt_of_le_of_lt (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2)
      apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
        ((H.erase z).pairwise_sort (· ≥ ·)) hsorted
      rw [List.perm_ext_iff_of_nodup ((H.erase z).sort_nodup _) hnd]
      intro u
      simp only [l1, l2, List.mem_append, Finset.mem_sort, Finset.mem_erase, Finset.mem_filter]
      constructor
      · rintro ⟨huz, huH⟩
        by_cases hud : u ≤ d
        · exact Or.inr ⟨⟨huz, huH⟩, hud⟩
        · exact Or.inl ⟨huH, lt_of_not_ge hud⟩
      · rintro (⟨huH, hud⟩ | ⟨⟨huz, huH⟩, _⟩)
        · exact ⟨fun h => not_lt_of_ge hzd (h ▸ hud), huH⟩
        · exact ⟨huz, huH⟩
    -- Apply tauLeftList_append to both x and y!
    have hT₁' : tauLeftList A ((H.filter (· > d)).sort (· ≥ ·) ++ ((H.erase x).filter (· ≤ d)).sort (· ≥ ·)) = some T₁ := by
      rw [← hgt_list x hx hxd]; exact hT₁
    have hT₂' : tauLeftList A ((H.filter (· > d)).sort (· ≥ ·) ++ ((H.erase y).filter (· ≤ d)).sort (· ≥ ·)) = some T₂ := by
      rw [← hgt_list y hy hyd]; exact hT₂
    obtain ⟨U₁, hU₁, hrest₁⟩ := tauLeftList_append _ _ A (by rw [hT₁']; rfl)
    obtain ⟨U₂, hU₂, hrest₂⟩ := tauLeftList_append _ _ A (by rw [hT₂']; rfl)
    have hUeq : U₁ = U₂ := Option.some.inj (hU₁.symm.trans hU₂)
    subst hUeq
    rw [hT₁'] at hrest₁
    rw [hT₂'] at hrest₂
    obtain ⟨V₁, hV₁, hT₁eq⟩ := Option.map_eq_some_iff.mp hrest₁.symm
    obtain ⟨V₂, hV₂, hT₂eq⟩ := Option.map_eq_some_iff.mp hrest₂.symm
    -- Show V₁ = A.filter (· ≤ d) = V₂!
    have hV_eq : ∀ (z : Fin n) (hz : z ∈ H) (hzd : z ≤ d) (V : Finset (Fin n)),
        tauLeftList (A \ U₁) (((H.erase z).filter (· ≤ d)).sort (· ≥ ·)) = some V →
        V = A.filter (· ≤ d) := by
      intro z hz hzd V hV
      have hpair : (((H.erase z).filter (· ≤ d)).sort (· ≥ ·)).Pairwise (· > ·) :=
        ((((H.erase z).filter (· ≤ d)).pairwise_sort (· ≥ ·)).and
          (((H.erase z).filter (· ≤ d)).sort_nodup (· ≥ ·))).imp (fun h1 => lt_of_le_of_ne h1.1 (Ne.symm h1.2))
      obtain ⟨hVsub, hVle, _⟩ := tauLeftList_spec _ (A \ U₁) V hpair hV
      have hset : (((H.erase z).filter (· ≤ d)).sort (· ≥ ·)).toFinset = (H.erase z).filter (· ≤ d) := by
        ext u; simp
      rw [hset] at hVle
      -- Every element of V is ≤ d (since V ≼ (H.erase z).filter (· ≤ d))
      have hV_le_d : V ⊆ A.filter (· ≤ d) := by
        have hV_all_le : V.filter (· ≤ d) = V := by
          apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ V)
          have h1 := hVle.2 d
          have h2 : ((H.erase z).filter (· ≤ d)).filter (· ≤ d) = (H.erase z).filter (· ≤ d) := by
            ext u; simp only [Finset.mem_filter]; tauto
          rw [h2, ← hVle.1] at h1
          exact h1
        intro u hu
        have hu' : u ∈ V.filter (· ≤ d) := by rw [hV_all_le]; exact hu
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hVsub hu)).1, (Finset.mem_filter.mp hu').2⟩
      -- Card of (H.erase z).filter (· ≤ d) is ≥ (A.filter (· ≤ d)).card!
      have hcard_ge : (A.filter (· ≤ d)).card ≤ V.card := by
        rw [hVle.1]
        have her : (H.erase z).filter (· ≤ d) = (H.filter (· ≤ d)).erase z := by
          ext u; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [her, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hz, hzd⟩)]
        omega
      exact Finset.eq_of_subset_of_card_le hV_le_d hcard_ge
    rw [← hT₁eq, ← hT₂eq, hV_eq x hx hxd V₁ hV₁, hV_eq y hy hyd V₂ hV₂]

end OMA.P2a


/-! ### Section 5: Mirror lemmas for `tauRight` -/

namespace OMA.P2b

open OMA.S_arxiv_2611_17465 OMA.P2a

lemma revSet_subset_iff {n : ℕ} {S T : Finset (Fin n)} : revSet S ⊆ revSet T ↔ S ⊆ T := by
  constructor
  · intro h x hx
    have h1 : revFin n x ∈ revSet T := h (Finset.mem_map_of_mem _ hx)
    rw [revSet, Finset.mem_map] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    have : y = x := (revFin n).injective hyx
    exact this ▸ hy
  · intro h x hx
    rw [revSet, Finset.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, h hy, rfl⟩

lemma mem_revSet_iff {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ revSet S ↔ revFin n x ∈ S := by
  simp only [revSet, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩; rw [revFin_involutive]; exact hy
  · intro h; exact ⟨revFin n x, h, revFin_involutive x⟩

lemma tauRight_isSome_iff {n : ℕ} (B Q : Finset (Fin n)) :
    (tauRight B Q).isSome ↔ (tauLeft (revSet B) (revSet Q)).isSome := by
  simp [tauRight]

lemma tauRight_eq_some_iff {n : ℕ} {B Q T : Finset (Fin n)} :
    tauRight B Q = some T ↔ tauLeft (revSet B) (revSet Q) = some (revSet T) := by
  unfold tauRight
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩; rwa [revSet_involutive]
  · intro h; exact ⟨revSet T, h, revSet_involutive T⟩

lemma tauRight_eq_none_iff {n : ℕ} {B Q : Finset (Fin n)} :
    tauRight B Q = none ↔ tauLeft (revSet B) (revSet Q) = none := by
  simp [tauRight]

lemma tauRight_spec {n : ℕ} {B Q T : Finset (Fin n)} (h : tauRight B Q = some T) :
    T ⊆ B ∧ coordLE Q T := by
  rw [tauRight_eq_some_iff] at h
  obtain ⟨hsub, hle, _⟩ := tauLeft_spec h
  exact ⟨revSet_subset_iff.mp hsub, coordLE_revSet_iff.mp hle⟩

lemma tauRight_of_subset {n : ℕ} {B Q : Finset (Fin n)} (hsub : Q ⊆ B) :
    tauRight B Q = some Q := by
  rw [tauRight_eq_some_iff]
  exact tauLeft_of_subset (revSet_subset_iff.mpr hsub)

lemma tauRight_erase_of_isSome {n : ℕ} {B H T : Finset (Fin n)} (h : tauRight B H = some T) :
    (∀ x ∈ H, ∃ u ∈ T, tauRight B (H.erase x) = some (T.erase u)) ∧
    (∀ x ∈ H, ∀ y ∈ H, x < y → ∀ u ∈ T, ∀ v ∈ T,
      tauRight B (H.erase x) = some (T.erase u) →
      tauRight B (H.erase y) = some (T.erase v) → u ≤ v) := by
  rw [tauRight_eq_some_iff] at h
  obtain ⟨hex, hmono⟩ := tauLeft_erase_of_isSome h
  constructor
  · intro x hx
    obtain ⟨u', hu'T, hu'eq⟩ := hex (revFin n x) (Finset.mem_map_of_mem _ hx)
    refine ⟨revFin n u', mem_revSet_iff.mp hu'T, ?_⟩
    rw [tauRight_eq_some_iff, revSet_erase, revSet_erase, revFin_involutive]
    exact hu'eq
  · intro x hx y hy hxy u hu v hv hxu hyv
    rw [tauRight_eq_some_iff, revSet_erase, revSet_erase] at hxu hyv
    have hle := hmono (revFin n y) (Finset.mem_map_of_mem _ hy) (revFin n x)
      (Finset.mem_map_of_mem _ hx) ((revFin_lt_iff y x).mpr hxy)
      (revFin n v) (Finset.mem_map_of_mem _ hv) (revFin n u) (Finset.mem_map_of_mem _ hu) hyv hxu
    exact (revFin_le_iff v u).mp hle

lemma tauRight_repair_of_none {n : ℕ} {B H : Finset (Fin n)} (hnone : tauRight B H = none) :
    (∀ x ∈ H, ∀ y ∈ H, x < y → (tauRight B (H.erase x)).isSome → (tauRight B (H.erase y)).isSome) ∧
    (∀ x ∈ H, ∀ y ∈ H, ∀ T₁ T₂ : Finset (Fin n),
      tauRight B (H.erase x) = some T₁ → tauRight B (H.erase y) = some T₂ → T₁ = T₂) := by
  rw [tauRight_eq_none_iff] at hnone
  obtain ⟨hdown, huniq⟩ := tauLeft_repair_of_none hnone
  constructor
  · intro x hx y hy hxy hxSome
    rw [tauRight_isSome_iff, revSet_erase] at hxSome ⊢
    exact hdown (revFin n y) (Finset.mem_map_of_mem _ hy) (revFin n x)
      (Finset.mem_map_of_mem _ hx) ((revFin_lt_iff y x).mpr hxy) hxSome
  · intro x hx y hy T₁ T₂ hT₁ hT₂
    rw [tauRight_eq_some_iff, revSet_erase] at hT₁ hT₂
    have heq := huniq (revFin n x) (Finset.mem_map_of_mem _ hx) (revFin n y)
      (Finset.mem_map_of_mem _ hy) (revSet T₁) (revSet T₂) hT₁ hT₂
    have := congrArg revSet heq
    rwa [revSet_involutive, revSet_involutive] at this

/-! ### Section 6: Local Gap (`X_{AB}`, `Y_{AB}`) -/

structure LocalPair (n k : ℕ) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  hk : 3 ≤ k
  hAc : A.card = k + 1
  hBc : B.card = k + 1
  hlt : ∀ a ∈ A, ∀ b ∈ B, a < b

namespace LocalPair

variable {n k : ℕ} (P : LocalPair n k)

lemma disj : Disjoint P.A P.B := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  exact lt_irrefl x (P.hlt x hxA x hxB)

lemma Ane : P.A.Nonempty := Finset.card_pos.mp (by have := P.hk; rw [P.hAc]; omega)
lemma Bne : P.B.Nonempty := Finset.card_pos.mp (by have := P.hk; rw [P.hBc]; omega)

def a₁ : Fin n := P.A.min' P.Ane
lemma a₁_mem : P.a₁ ∈ P.A := Finset.min'_mem _ _
def a₂ : Fin n := (P.A.erase P.a₁).min' (Finset.card_pos.mp (by
  rw [Finset.card_erase_of_mem P.a₁_mem, P.hAc]; have := P.hk; omega))
def bmax : Fin n := P.B.max' P.Bne
lemma bmax_mem : P.bmax ∈ P.B := Finset.max'_mem _ _
def bk : Fin n := (P.B.erase P.bmax).max' (Finset.card_pos.mp (by
  rw [Finset.card_erase_of_mem P.bmax_mem, P.hBc]; have := P.hk; omega))

lemma a₂_mem_erase : P.a₂ ∈ P.A.erase P.a₁ := Finset.min'_mem _ _
lemma a₂_mem : P.a₂ ∈ P.A := Finset.mem_of_mem_erase P.a₂_mem_erase
lemma a₁_lt_a₂ : P.a₁ < P.a₂ :=
  lt_of_le_of_ne (Finset.min'_le P.A P.a₂ P.a₂_mem) (Finset.mem_erase.mp P.a₂_mem_erase).1.symm
lemma a₁_le {x : Fin n} (hx : x ∈ P.A) : P.a₁ ≤ x := Finset.min'_le P.A x hx
lemma a₂_le {x : Fin n} (hx : x ∈ P.A) (hne : x ≠ P.a₁) : P.a₂ ≤ x :=
  Finset.min'_le _ x (Finset.mem_erase.mpr ⟨hne, hx⟩)

lemma bk_mem_erase : P.bk ∈ P.B.erase P.bmax := Finset.max'_mem _ _
lemma bk_mem : P.bk ∈ P.B := Finset.mem_of_mem_erase P.bk_mem_erase
lemma bk_lt_bmax : P.bk < P.bmax :=
  lt_of_le_of_ne (Finset.le_max' P.B P.bk P.bk_mem) (Finset.mem_erase.mp P.bk_mem_erase).1
lemma le_bmax {x : Fin n} (hx : x ∈ P.B) : x ≤ P.bmax := Finset.le_max' P.B x hx
lemma le_bk {x : Fin n} (hx : x ∈ P.B) (hne : x ≠ P.bmax) : x ≤ P.bk :=
  Finset.le_max' _ x (Finset.mem_erase.mpr ⟨hne, hx⟩)

lemma a_lt_b {a b : Fin n} (ha : a ∈ P.A) (hb : b ∈ P.B) : a < b := P.hlt a ha b hb
lemma not_mem_B_of_mem_A {x : Fin n} (hx : x ∈ P.A) : x ∉ P.B :=
  Finset.disjoint_left.mp P.disj hx
lemma not_mem_A_of_mem_B {x : Fin n} (hx : x ∈ P.B) : x ∉ P.A :=
  Finset.disjoint_right.mp P.disj hx

lemma subset_union_card_split {S : Finset (Fin n)} (hS : S ⊆ P.A ∪ P.B) :
    (S ∩ P.A).card + (S ∩ P.B).card = S.card := by
  have hu : (S ∩ P.A) ∪ (S ∩ P.B) = S := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS]
  have hd : Disjoint (S ∩ P.A) (S ∩ P.B) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right P.disj
  rw [← Finset.card_union_of_disjoint hd, hu]

def isALeaning (F : Finset (Fin n)) : Prop :=
  (F ∩ P.A).Nonempty ∧ (F ∩ P.B).Nonempty ∧
  P.bk ∉ F ∧ P.bmax ∉ F ∧ ((P.a₁ ∈ F ∧ P.a₂ ∈ F) ∨ (F ∩ P.B).card = 1)

def isBLeaning (F : Finset (Fin n)) : Prop :=
  (F ∩ P.A).Nonempty ∧ (F ∩ P.B).Nonempty ∧
  P.a₁ ∉ F ∧ P.a₂ ∉ F ∧ ((P.bk ∈ F ∧ P.bmax ∈ F) ∨ (F ∩ P.A).card = 1)

def inYLocal (F : Finset (Fin n)) : Prop :=
  ¬ P.isALeaning F ∧ ¬ P.isBLeaning F

def isLocalPos (J : Finset (Fin n)) : Prop :=
  (2 ≤ (J ∩ P.A).card ∧ (J ∩ P.A).card ≤ k ∧ ¬ (P.a₁ ∈ J ∧ P.a₂ ∈ J) ∧
    ((J ∩ P.A).card = 2 ∨ (P.bk ∈ J ∧ P.bmax ∈ J))) ∨
  ((J ∩ P.A).card = k + 1 ∧ P.bk ∉ J ∧ P.bmax ∉ J)

lemma subset_A_of_card {M : Finset (Fin n)} (h : (M ∩ P.A).card = k + 1) : P.A ⊆ M := by
  have heq : M ∩ P.A = P.A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, P.hAc])
  rw [← heq]
  exact Finset.inter_subset_left

def revPair : LocalPair n k where
  A := revSet P.B
  B := revSet P.A
  hk := P.hk
  hAc := by rw [revSet_card, P.hBc]
  hBc := by rw [revSet_card, P.hAc]
  hlt := fun a ha b hb => by
    rw [mem_revSet_iff] at ha hb
    have hlt := P.hlt (revFin n b) hb (revFin n a) ha
    exact (revFin_lt_iff (revFin n a) (revFin n b)).mpr hlt |> fun h => by
      simpa [revFin_involutive] using h

lemma revPair_a₁ : P.revPair.a₁ = revFin n P.bmax := by
  apply le_antisymm
  · exact P.revPair.a₁_le (Finset.mem_map_of_mem _ P.bmax_mem)
  · have hmem : revFin n P.revPair.a₁ ∈ P.B := mem_revSet_iff.mp P.revPair.a₁_mem
    have hle := P.le_bmax hmem
    have := (revFin_le_iff P.bmax (revFin n P.revPair.a₁)).mpr hle
    rwa [revFin_involutive] at this

lemma revPair_a₂ : P.revPair.a₂ = revFin n P.bk := by
  apply le_antisymm
  · apply P.revPair.a₂_le (Finset.mem_map_of_mem _ P.bk_mem)
    rw [P.revPair_a₁]
    exact fun h => ne_of_lt P.bk_lt_bmax ((revFin n).injective h)
  · have hmem : revFin n P.revPair.a₂ ∈ P.B := mem_revSet_iff.mp P.revPair.a₂_mem
    have hne : revFin n P.revPair.a₂ ≠ P.bmax := by
      intro h
      have h1 : P.revPair.a₂ = P.revPair.a₁ := by
        rw [P.revPair_a₁, ← h, revFin_involutive]
      exact ne_of_gt P.revPair.a₁_lt_a₂ h1
    have hle := P.le_bk hmem hne
    have := (revFin_le_iff P.bk (revFin n P.revPair.a₂)).mpr hle
    rwa [revFin_involutive] at this

lemma revPair_bmax : P.revPair.bmax = revFin n P.a₁ := by
  apply le_antisymm
  · have hmem : revFin n P.revPair.bmax ∈ P.A := mem_revSet_iff.mp P.revPair.bmax_mem
    have hle := P.a₁_le hmem
    have := (revFin_le_iff (revFin n P.revPair.bmax) P.a₁).mpr hle
    rwa [revFin_involutive] at this
  · exact P.revPair.le_bmax (Finset.mem_map_of_mem _ P.a₁_mem)

lemma revPair_bk : P.revPair.bk = revFin n P.a₂ := by
  apply le_antisymm
  · have hmem : revFin n P.revPair.bk ∈ P.A := mem_revSet_iff.mp P.revPair.bk_mem
    have hne : revFin n P.revPair.bk ≠ P.a₁ := by
      intro h
      have h1 : P.revPair.bk = P.revPair.bmax := by
        rw [P.revPair_bmax, ← h, revFin_involutive]
      exact ne_of_lt P.revPair.bk_lt_bmax h1
    have hle := P.a₂_le hmem hne
    have := (revFin_le_iff (revFin n P.revPair.bk) P.a₂).mpr hle
    rwa [revFin_involutive] at this
  · apply P.revPair.le_bk (Finset.mem_map_of_mem _ P.a₂_mem)
    rw [P.revPair_bmax]
    exact fun h => ne_of_gt P.a₁_lt_a₂ ((revFin n).injective h)

lemma revSet_inter {S T : Finset (Fin n)} : revSet (S ∩ T) = revSet S ∩ revSet T := by
  ext x; simp only [Finset.mem_inter, mem_revSet_iff]

lemma revPair_isALeaning_iff (F : Finset (Fin n)) :
    P.revPair.isALeaning (revSet F) ↔ P.isBLeaning F := by
  unfold isALeaning isBLeaning
  change (revSet F ∩ revSet P.B).Nonempty ∧ (revSet F ∩ revSet P.A).Nonempty ∧
    P.revPair.bk ∉ revSet F ∧ P.revPair.bmax ∉ revSet F ∧
    ((P.revPair.a₁ ∈ revSet F ∧ P.revPair.a₂ ∈ revSet F) ∨ (revSet F ∩ revSet P.A).card = 1) ↔ _
  rw [← revSet_inter, ← revSet_inter, P.revPair_a₁, P.revPair_a₂, P.revPair_bk, P.revPair_bmax,
      mem_revSet_iff, mem_revSet_iff, mem_revSet_iff, mem_revSet_iff,
      revFin_involutive, revFin_involutive, revFin_involutive, revFin_involutive,
      revSet_card]
  have hne_iff : ∀ S : Finset (Fin n), (revSet S).Nonempty ↔ S.Nonempty := fun S => by
    rw [← Finset.card_pos, ← Finset.card_pos, revSet_card]
  rw [hne_iff, hne_iff]
  tauto

lemma revPair_isBLeaning_iff (F : Finset (Fin n)) :
    P.revPair.isBLeaning (revSet F) ↔ P.isALeaning F := by
  unfold isALeaning isBLeaning
  change (revSet F ∩ revSet P.B).Nonempty ∧ (revSet F ∩ revSet P.A).Nonempty ∧
    P.revPair.a₁ ∉ revSet F ∧ P.revPair.a₂ ∉ revSet F ∧
    ((P.revPair.bk ∈ revSet F ∧ P.revPair.bmax ∈ revSet F) ∨ (revSet F ∩ revSet P.B).card = 1) ↔ _
  rw [← revSet_inter, ← revSet_inter, P.revPair_a₁, P.revPair_a₂, P.revPair_bk, P.revPair_bmax,
      mem_revSet_iff, mem_revSet_iff, mem_revSet_iff, mem_revSet_iff,
      revFin_involutive, revFin_involutive, revFin_involutive, revFin_involutive,
      revSet_card]
  have hne_iff : ∀ S : Finset (Fin n), (revSet S).Nonempty ↔ S.Nonempty := fun S => by
    rw [← Finset.card_pos, ← Finset.card_pos, revSet_card]
  rw [hne_iff, hne_iff]
  tauto

lemma revPair_inYLocal_iff (F : Finset (Fin n)) :
    P.revPair.inYLocal (revSet F) ↔ P.inYLocal F := by
  unfold inYLocal
  rw [P.revPair_isALeaning_iff, P.revPair_isBLeaning_iff, and_comm]

lemma aLeaning_ext_step {M : Finset (Fin n)} (hMsub : M ⊆ P.A ∪ P.B) (hMc : M.card = k + 2)
    {i j : Fin n} (hi : i ∈ M) (hj : j ∈ M) (hij : i < j)
    (hAi : M.erase i = P.A ∨ P.isALeaning (M.erase i)) :
    M.erase j = P.A ∨ P.isALeaning (M.erase j) := by
  by_cases hAj : M.erase j = P.A
  · exact Or.inl hAj
  · right
    -- First show M.erase i ≠ P.A (since if M.erase i = P.A, then i ∈ B and j > i ∈ B, wait: M ∩ A = A has card k+1, so M has only ONE element in B, which is i, impossible since j > i implies j ∈ B too!)
    have hALi : P.isALeaning (M.erase i) := by
      rcases hAi with hEq | hL
      · exfalso
        have hiA : i ∉ P.A := by rw [← hEq]; exact Finset.notMem_erase i M
        have hiB : i ∈ P.B := (Finset.mem_union.mp (hMsub hi)).resolve_left hiA
        have hjB : j ∈ P.B := by
          rcases Finset.mem_union.mp (hMsub hj) with hjA | hjB
          · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
          · exact hjB
        have hjA : j ∈ P.A := by rw [← hEq]; exact Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
        exact P.not_mem_B_of_mem_A hjA hjB
      · exact hL
    obtain ⟨hIA, hIB, hbk, hbmax, hcond⟩ := hALi
    have hMj_sub : M.erase j ⊆ P.A ∪ P.B := Finset.Subset.trans (Finset.erase_subset j M) hMsub
    have hMj_c : (M.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hMc]; omega
    -- Show bk ∉ M.erase j and bmax ∉ M.erase j
    have hbk_j : P.bk ∉ M.erase j := by
      intro hmem
      have hbkM : P.bk ∈ M := Finset.mem_of_mem_erase hmem
      have hbk_eq_i : P.bk = i := by
        by_contra hne; exact hbk (Finset.mem_erase.mpr ⟨hne, hbkM⟩)
      have hjB : j ∈ P.B := by
        rcases Finset.mem_union.mp (hMsub hj) with hjA | hjB
        · exact absurd (P.hlt j hjA i (hbk_eq_i ▸ P.bk_mem)) (not_lt_of_gt hij)
        · exact hjB
      have hj_bmax : j = P.bmax := by
        by_contra hne
        have := P.le_bk hjB hne
        rw [hbk_eq_i] at this
        exact not_le_of_gt hij this
      exact hbmax (Finset.mem_erase.mpr ⟨by rw [← hj_bmax]; exact ne_of_gt hij, hj_bmax ▸ hj⟩)
    have hbmax_j : P.bmax ∉ M.erase j := by
      intro hmem
      have hbmM : P.bmax ∈ M := Finset.mem_of_mem_erase hmem
      have hbm_eq_i : P.bmax = i := by
        by_contra hne; exact hbmax (Finset.mem_erase.mpr ⟨hne, hbmM⟩)
      have hjB : j ∈ P.B := by
        rcases Finset.mem_union.mp (hMsub hj) with hjA | hjB
        · exact absurd (P.hlt j hjA i (hbm_eq_i ▸ P.bmax_mem)) (not_lt_of_gt hij)
        · exact hjB
      exact not_le_of_gt (hbm_eq_i ▸ hij) (P.le_bmax hjB)
    -- Show (M.erase j ∩ A).Nonempty and (M.erase j ∩ B).Nonempty
    have hMA_le : (M.erase i ∩ P.A).card ≤ (M.erase j ∩ P.A).card := by
      by_cases hiA : i ∈ P.A
      · by_cases hjA : j ∈ P.A
        · have h1 : (M.erase i ∩ P.A).card = (M ∩ P.A).card - 1 := by
            rw [show M.erase i ∩ P.A = (M ∩ P.A).erase i by ext x; simp,
                Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi, hiA⟩)]
          have h2 : (M.erase j ∩ P.A).card = (M ∩ P.A).card - 1 := by
            rw [show M.erase j ∩ P.A = (M ∩ P.A).erase j by ext x; simp,
                Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hj, hjA⟩)]
          omega
        · have h1 : M.erase i ∩ P.A ⊆ M.erase j ∩ P.A := by
            intro x hx; rw [Finset.mem_inter, Finset.mem_erase] at hx ⊢
            exact ⟨⟨fun h => hjA (h ▸ hx.2), hx.1.2⟩, hx.2⟩
          exact Finset.card_le_card h1
      · have hiB : i ∈ P.B := (Finset.mem_union.mp (hMsub hi)).resolve_left hiA
        have hjB : j ∈ P.B := by
          rcases Finset.mem_union.mp (hMsub hj) with hjA | hjB
          · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
          · exact hjB
        have hjA : j ∉ P.A := P.not_mem_A_of_mem_B hjB
        have : M.erase i ∩ P.A = M.erase j ∩ P.A := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hxM⟩, hxA⟩ => ⟨⟨fun h => hjA (h ▸ hxA), hxM⟩, hxA⟩,
                 fun ⟨⟨_, hxM⟩, hxA⟩ => ⟨⟨fun h => hiA (h ▸ hxA), hxM⟩, hxA⟩⟩
        rw [this]
    have hMB_ge : (M.erase j ∩ P.B).card ≤ (M.erase i ∩ P.B).card := by
      have h1 := P.subset_union_card_split (Finset.Subset.trans (Finset.erase_subset i M) hMsub)
      have h2 := P.subset_union_card_split hMj_sub
      have hci : (M.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hMc]; omega
      omega
    have hIA_j : (M.erase j ∩ P.A).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hIA) hMA_le)
    have hIB_j : (M.erase j ∩ P.B).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsubA : M.erase j ⊆ P.A := fun x hx =>
        (Finset.mem_union.mp (hMj_sub hx)).resolve_right (fun hxB => by
          have : x ∈ M.erase j ∩ P.B := Finset.mem_inter.mpr ⟨hx, hxB⟩
          rw [hempty] at this; simp at this)
      have heqA : M.erase j = P.A := Finset.eq_of_subset_of_card_le hsubA (by rw [hMj_c, P.hAc])
      exact hAj heqA
    refine ⟨hIA_j, hIB_j, hbk_j, hbmax_j, ?_⟩
    rcases hcond with ⟨ha1, ha2⟩ | hB1
    · left
      have ha1M : P.a₁ ∈ M := Finset.mem_of_mem_erase ha1
      have ha2M : P.a₂ ∈ M := Finset.mem_of_mem_erase ha2
      have hne1 : P.a₁ ≠ j := by
        intro h; subst h
        have hiA : i ∈ P.A := by
          rcases Finset.mem_union.mp (hMsub hi) with hiA | hiB
          · exact hiA
          · exact absurd (P.hlt P.a₁ P.a₁_mem i hiB) (not_lt_of_gt hij)
        exact not_le_of_gt hij (P.a₁_le hiA)
      have hne2 : P.a₂ ≠ j := by
        intro h; subst h
        have hiA : i ∈ P.A := by
          rcases Finset.mem_union.mp (hMsub hi) with hiA | hiB
          · exact hiA
          · exact absurd (P.hlt P.a₂ P.a₂_mem i hiB) (not_lt_of_gt hij)
        have hi_eq : i = P.a₁ := by
          by_contra hne
          exact not_le_of_gt hij (P.a₂_le hiA hne)
        exact Finset.notMem_erase i M (hi_eq ▸ ha1)
      exact ⟨Finset.mem_erase.mpr ⟨hne1, ha1M⟩, Finset.mem_erase.mpr ⟨hne2, ha2M⟩⟩
    · right
      have hpos : 1 ≤ (M.erase j ∩ P.B).card := Finset.card_pos.mpr hIB_j
      omega

lemma not_both_leaning {M : Finset (Fin n)} (hMsub : M ⊆ P.A ∪ P.B) (hMc : M.card = k + 2)
    {i j : Fin n}
    (hAL : P.isALeaning (M.erase i)) (hBL : P.isBLeaning (M.erase j)) : False := by
  have h1 : (M ∩ P.B).card ≤ 2 := by
    have hnot_a12 : ¬ (P.a₁ ∈ M.erase i ∧ P.a₂ ∈ M.erase i) := by
      rintro ⟨ha1, ha2⟩
      have ha1M : P.a₁ ∈ M := Finset.mem_of_mem_erase ha1
      have ha2M : P.a₂ ∈ M := Finset.mem_of_mem_erase ha2
      have h1 : P.a₁ = j := by by_contra hne; exact hBL.2.2.1 (Finset.mem_erase.mpr ⟨hne, ha1M⟩)
      have h2 : P.a₂ = j := by by_contra hne; exact hBL.2.2.2.1 (Finset.mem_erase.mpr ⟨hne, ha2M⟩)
      exact ne_of_lt P.a₁_lt_a₂ (h1.trans h2.symm)
    have hB1 : (M.erase i ∩ P.B).card = 1 := hAL.2.2.2.2.resolve_left hnot_a12
    have : M.erase i ∩ P.B = (M ∩ P.B).erase i := by ext x; simp
    rw [this] at hB1
    have hle := Finset.card_erase_le (s := M ∩ P.B) (a := i)
    by_cases hiB : i ∈ M ∩ P.B
    · have := Finset.card_erase_add_one hiB; omega
    · rw [Finset.erase_eq_of_notMem hiB] at hB1; omega
  have h2 : (M ∩ P.A).card ≤ 2 := by
    have hnot_bk : ¬ (P.bk ∈ M.erase j ∧ P.bmax ∈ M.erase j) := by
      rintro ⟨hbk, hbm⟩
      have hbkM : P.bk ∈ M := Finset.mem_of_mem_erase hbk
      have hbmM : P.bmax ∈ M := Finset.mem_of_mem_erase hbm
      have h1 : P.bk = i := by by_contra hne; exact hAL.2.2.1 (Finset.mem_erase.mpr ⟨hne, hbkM⟩)
      have h2 : P.bmax = i := by by_contra hne; exact hAL.2.2.2.1 (Finset.mem_erase.mpr ⟨hne, hbmM⟩)
      exact ne_of_lt P.bk_lt_bmax (h1.trans h2.symm)
    have hA1 : (M.erase j ∩ P.A).card = 1 := hBL.2.2.2.2.resolve_left hnot_bk
    have : M.erase j ∩ P.A = (M ∩ P.A).erase j := by ext x; simp
    rw [this] at hA1
    by_cases hjA : j ∈ M ∩ P.A
    · have := Finset.card_erase_add_one hjA; omega
    · rw [Finset.erase_eq_of_notMem hjA] at hA1; omega
  have hsplit := P.subset_union_card_split hMsub
  have := P.hk
  omega

lemma local_Y_packet_dir {M : Finset (Fin n)} (hMsub : M ⊆ P.A ∪ P.B) (hMc : M.card = k + 2) :
    (P.isLocalPos M → ∀ i ∈ M, ∀ j ∈ M, i < j → P.inYLocal (M.erase i) → P.inYLocal (M.erase j)) ∧
    (¬ P.isLocalPos M → ∀ i ∈ M, ∀ j ∈ M, i < j → P.inYLocal (M.erase j) → P.inYLocal (M.erase i)) := by
  have hsplit := P.subset_union_card_split hMsub
  have hMA_le : (M ∩ P.A).card ≤ k + 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq P.hAc)
  have hMB_le : (M ∩ P.B).card ≤ k + 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq P.hBc)
  have hk3 := P.hk
  -- Case split on whether M has A-leaning facets or B-leaning facets
  constructor
  · -- isLocalPos M → beginning segment of P(M) (i < j → inY (M.erase i) → inY (M.erase j))
    intro hpos i hi j hj hij hYi
    rcases hpos with ⟨h2, hle, hnot12, h2orB⟩ | ⟨hAfull, hnbk, hnbm⟩
    · -- Case 1: 2 ≤ |M ∩ A| ≤ k, ¬(a₁ ∈ M ∧ a₂ ∈ M), (|M ∩ A| = 2 ∨ (bk, bmax ∈ M))
      -- Every facet of M is NOT A-leaning!
      -- Wait: if M.erase j is A-leaning, then ¬(a₁, a₂ ∈ M) forces |M.erase j ∩ B| = 1,
      -- so |M ∩ B| ≤ 2, hence |M ∩ A| ≥ k ≥ 3, contradicting |M ∩ A| = 2;
      -- and if bk, bmax ∈ M, then erasing j leaves at least one of bk, bmax in M.erase j, contradiction!
      refine ⟨fun hALj => ?_, fun hBLj => ?_⟩
      · have hnot12' : ¬ (P.a₁ ∈ M.erase j ∧ P.a₂ ∈ M.erase j) :=
          fun h => hnot12 ⟨Finset.mem_of_mem_erase h.1, Finset.mem_of_mem_erase h.2⟩
        rcases h2orB with hA2 | ⟨hbkM, hbmM⟩
        · have hB1 := hALj.2.2.2.2.resolve_left hnot12'
          have : (M.erase j ∩ P.B).card + 1 ≥ (M ∩ P.B).card := by
            have : M.erase j ∩ P.B = (M ∩ P.B).erase j := by ext x; simp
            rw [this]
            by_cases hjB : j ∈ M ∩ P.B
            · have := Finset.card_erase_add_one hjB; omega
            · rw [Finset.erase_eq_of_notMem hjB]; omega
          omega
        · have h1 : P.bk = j := by by_contra hne; exact hALj.2.2.1 (Finset.mem_erase.mpr ⟨hne, hbkM⟩)
          have h2 : P.bmax = j := by by_contra hne; exact hALj.2.2.2.1 (Finset.mem_erase.mpr ⟨hne, hbmM⟩)
          exact ne_of_lt P.bk_lt_bmax (h1.trans h2.symm)
      · -- M.erase j is B-leaning; by revPair symmetry of aLeaning_ext_step, M.erase i is B-leaning or = B!
        have hRev := P.revPair.aLeaning_ext_step
          (M := revSet M) (by
            intro x hx
            change x ∈ revSet P.B ∪ revSet P.A
            rw [Finset.mem_union, mem_revSet_iff, mem_revSet_iff]
            exact (Finset.mem_union.mp (hMsub (mem_revSet_iff.mp hx))).symm)
          (by rw [revSet_card, hMc])
          (i := revFin n j) (Finset.mem_map_of_mem _ hj)
          (j := revFin n i) (Finset.mem_map_of_mem _ hi)
          ((revFin_lt_iff j i).mpr hij)
          (Or.inr (by rw [← revSet_erase, P.revPair_isALeaning_iff]; exact hBLj))
        rw [← revSet_erase, P.revPair_isALeaning_iff] at hRev
        rcases hRev with hEqB | hBLi
        · -- revSet (M.erase i) = revSet P.B means M.erase i = P.B, so |M ∩ B| ≥ k + 1, so |M ∩ A| = 1, contradicting 2 ≤ |M ∩ A|!
          have hBsub : P.B ⊆ M := by
            have : M.erase i = P.B := by
              have := congrArg revSet hEqB; simpa [revPair, revSet_involutive] using this
            rw [← this]; exact Finset.erase_subset i M
          have : (M ∩ P.B).card = k + 1 := by
            rw [Finset.inter_eq_right.mpr hBsub, P.hBc]
          omega
        · exact hYi.2 hBLi
    · -- Case 2: |M ∩ A| = k + 1 (so M = insert b A with b ∈ B \ {bk, bmax}).
      -- Then M.erase j: since i < j and i, j ∈ M, the ONLY element of M in B is b = max M.
      -- So i ∈ A (i < j ≤ b)! Thus M.erase i has i ∈ A removed and b ∈ B kept, so M.erase i is A-leaning!
      -- Contradicts hYi : inYLocal (M.erase i)!
      exfalso
      have hAsub : P.A ⊆ M := P.subset_A_of_card hAfull
      have hMB1 : (M ∩ P.B).card = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hMB1
      have hb_in : b ∈ M ∩ P.B := by rw [hb_eq]; simp
      have hbM : b ∈ M := (Finset.mem_inter.mp hb_in).1
      have hbB : b ∈ P.B := (Finset.mem_inter.mp hb_in).2
      have hiA : i ∈ P.A := by
        rcases Finset.mem_union.mp (hMsub hi) with hiA | hiB
        · exact hiA
        · have hib : i = b := Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hi, hiB⟩)
          rcases Finset.mem_union.mp (hMsub hj) with hjA | hjB
          · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
          · have hjb : j = b := Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hj, hjB⟩)
            exact absurd (hib.trans hjb.symm) (ne_of_lt hij)
      have hib_ne : i ≠ b := fun h => P.not_mem_B_of_mem_A hiA (h ▸ hbB)
      have hALi : P.isALeaning (M.erase i) := by
        refine ⟨?_, ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hib_ne.symm, hbM⟩, hbB⟩⟩,
          fun h => hnbk (Finset.mem_of_mem_erase h), fun h => hnbm (Finset.mem_of_mem_erase h), Or.inr ?_⟩
        · have : (M.erase i ∩ P.A).card = k := by
            rw [show M.erase i ∩ P.A = (M ∩ P.A).erase i by ext x; simp,
                Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi, hiA⟩), hAfull]; omega
          exact Finset.card_pos.mp (by omega)
        · have : M.erase i ∩ P.B = M ∩ P.B := by
            ext x; simp only [Finset.mem_inter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hxM⟩, hxB⟩ => ⟨hxM, hxB⟩,
                   fun ⟨hxM, hxB⟩ => ⟨⟨fun h => P.not_mem_B_of_mem_A hiA (h ▸ hxB), hxM⟩, hxB⟩⟩
          rw [this, hMB1]
      exact hYi.1 hALi
  · -- ¬ isLocalPos M → ending segment of P(M) (i < j → inY (M.erase j) → inY (M.erase i))
    intro hnpos i hi j hj hij hYj
    refine ⟨fun hALi => ?_, fun hBLi => ?_⟩
    · -- M.erase i is A-leaning. By aLeaning_ext_step, M.erase j = A or is A-leaning!
      rcases P.aLeaning_ext_step hMsub hMc hi hj hij (Or.inr hALi) with hEqA | hALj
      · -- M.erase j = A, so |M ∩ A| = k + 1! And j ∈ B!
        -- Wait: M.erase i is A-leaning, so bk, bmax ∉ M.erase i. Since i < j and M.erase j = A, i ∈ A!
        -- So j ∉ M.erase i is false: j ∈ M.erase i! Thus j ≠ bk and j ≠ bmax!
        -- So bk, bmax ∉ M! That satisfies Case 2 of isLocalPos M, contradicting hnpos!
        have hAsub : P.A ⊆ M := hEqA ▸ Finset.erase_subset j M
        have hAfull : (M ∩ P.A).card = k + 1 := by rw [Finset.inter_eq_right.mpr hAsub, P.hAc]
        have hjA : j ∉ P.A := by rw [← hEqA]; exact Finset.notMem_erase j M
        have hjB : j ∈ P.B := (Finset.mem_union.mp (hMsub hj)).resolve_left hjA
        have hj_in_ei : j ∈ M.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
        have hnbk : P.bk ∉ M := by
          intro hbkM
          have hbk_eq_j : P.bk = j := by
            by_contra hne
            have hbkA : P.bk ∈ P.A := by rw [← hEqA]; exact Finset.mem_erase.mpr ⟨hne, hbkM⟩
            exact P.not_mem_A_of_mem_B P.bk_mem hbkA
          exact hALi.2.2.1 (hbk_eq_j ▸ hj_in_ei)
        have hnbm : P.bmax ∉ M := by
          intro hbmM
          have hbm_eq_j : P.bmax = j := by
            by_contra hne
            have hbmA : P.bmax ∈ P.A := by rw [← hEqA]; exact Finset.mem_erase.mpr ⟨hne, hbmM⟩
            exact P.not_mem_A_of_mem_B P.bmax_mem hbmA
          exact hALi.2.2.2.1 (hbm_eq_j ▸ hj_in_ei)
        exact hnpos (Or.inr ⟨hAfull, hnbk, hnbm⟩)
      · exact hYj.1 hALj
    · -- M.erase i is B-leaning, and ¬ isLocalPos M!
      -- Show M.erase j MUST be B-leaning (or contradiction with ¬ isLocalPos M)!
      -- Wait: since M.erase i is B-leaning, a₁ ∉ M.erase i ∧ a₂ ∉ M.erase i,
      -- so M cannot contain both a₁ and a₂ (¬(a₁ ∈ M ∧ a₂ ∈ M))!
      have hnot12 : ¬ (P.a₁ ∈ M ∧ P.a₂ ∈ M) := by
        rintro ⟨ha1, ha2⟩
        have h1 : P.a₁ = i := by by_contra hne; exact hBLi.2.2.1 (Finset.mem_erase.mpr ⟨hne, ha1⟩)
        have h2 : P.a₂ = i := by by_contra hne; exact hBLi.2.2.2.1 (Finset.mem_erase.mpr ⟨hne, ha2⟩)
        exact ne_of_lt P.a₁_lt_a₂ (h1.trans h2.symm)
      -- Also (M.erase i ∩ A).Nonempty ⇒ 1 ≤ |M ∩ A|.
      -- And (M.erase i ∩ B).Nonempty; if |M ∩ A| = k + 1 then A ⊆ M so a₁, a₂ ∈ M, contradicting hnot12!
      have hMA_lt : (M ∩ P.A).card ≤ k := by
        by_contra hge
        have hfull : (M ∩ P.A).card = k + 1 := by omega
        have hAsub : P.A ⊆ M := P.subset_A_of_card hfull
        exact hnot12 ⟨hAsub P.a₁_mem, hAsub P.a₂_mem⟩
      -- If |M ∩ A| = 1, then |M ∩ B| = k + 1, so M = {a} ∪ B; since i < j, i = a (the min of M!),
      -- so M.erase i = B, contradicting (M.erase i ∩ A).Nonempty!
      have hMA_ge2 : 2 ≤ (M ∩ P.A).card := by
        by_contra hlt2
        have hMA1 : (M ∩ P.A).card = 1 := by
          have : 1 ≤ (M.erase i ∩ P.A).card := Finset.card_pos.mpr hBLi.1
          have : (M.erase i ∩ P.A).card ≤ (M ∩ P.A).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset i M))
          omega
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hMA1
        have ha_in : a ∈ M ∩ P.A := by rw [ha_eq]; simp
        have haA : a ∈ P.A := (Finset.mem_inter.mp ha_in).2
        have hia : i = a := by
          rcases Finset.mem_union.mp (hMsub hi) with hiA | hiB
          · exact Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hi, hiA⟩)
          · exfalso
            have ha_in_ei : a ∈ M.erase i := Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A haA (h ▸ hiB), (Finset.mem_inter.mp ha_in).1⟩
            have hjB : j ∈ P.B := by
              rcases Finset.mem_union.mp (hMsub hj) with hjA | hjB
              · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
              · exact hjB
            have ha_in_ej : a ∈ M.erase j := Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A haA (h ▸ hjB), (Finset.mem_inter.mp ha_in).1⟩
            have hBLj : P.isBLeaning (M.erase j) := by
              refine ⟨⟨a, Finset.mem_inter.mpr ⟨ha_in_ej, haA⟩⟩, ?_, ?_, ?_, Or.inr ?_⟩
              · have : (M.erase j ∩ P.B).card = k := by
                  rw [show M.erase j ∩ P.B = (M ∩ P.B).erase j by ext x; simp,
                      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hj, hjB⟩)]; omega
                exact Finset.card_pos.mp (by omega)
              · intro ha1; have : P.a₁ = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase ha1, P.a₁_mem⟩)
                exact hBLi.2.2.1 (this ▸ ha_in_ei)
              · intro ha2; have : P.a₂ = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase ha2, P.a₂_mem⟩)
                exact hBLi.2.2.2.1 (this ▸ ha_in_ei)
              · have : M.erase j ∩ P.A = {a} := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨_, hxM⟩, hxA⟩; exact Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hxM, hxA⟩)
                  · rintro rfl; exact ⟨⟨fun h => P.not_mem_B_of_mem_A haA (h ▸ hjB), (Finset.mem_inter.mp ha_in).1⟩, haA⟩
                rw [this, Finset.card_singleton]
            exact hYj.2 hBLj
        obtain ⟨u, hu⟩ := hBLi.1
        have hua : u = a := Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩)
        have hu_ei : u ∈ M.erase i := (Finset.mem_inter.mp hu).1
        rw [hia, hua] at hu_ei
        exact Finset.notMem_erase a M hu_ei
      apply hnpos
      left
      refine ⟨hMA_ge2, hMA_lt, hnot12, ?_⟩
      rcases hBLi.2.2.2.2 with ⟨hbk, hbm⟩ | hA1
      · exact Or.inr ⟨Finset.mem_of_mem_erase hbk, Finset.mem_of_mem_erase hbm⟩
      · left
        have : M.erase i ∩ P.A = (M ∩ P.A).erase i := by ext x; simp
        rw [this] at hA1
        by_cases hiA : i ∈ M ∩ P.A
        · have := Finset.card_erase_add_one hiA; omega
        · rw [Finset.erase_eq_of_notMem hiA] at hA1; omega

/-- Step 3 (local case): `isLocalPos` is consistent on every `(k+3)`-subset `T ⊆ A ∪ B`. -/
lemma local_pos_consistent {T : Finset (Fin n)} (hTsub : T ⊆ P.A ∪ P.B) (hTc : T.card = k + 3) :
    (∀ i ∈ T, ∀ j ∈ T, i < j → P.isLocalPos (T.erase i) → P.isLocalPos (T.erase j)) ∨
    (∀ i ∈ T, ∀ j ∈ T, i < j → P.isLocalPos (T.erase j) → P.isLocalPos (T.erase i)) := by
  have hsplit := P.subset_union_card_split hTsub
  have hTA_le : (T ∩ P.A).card ≤ k + 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq P.hAc)
  have hTB_le : (T ∩ P.B).card ≤ k + 1 :=
    le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq P.hBc)
  have hk3 := P.hk
  have hTA_ge : 2 ≤ (T ∩ P.A).card := by omega
  have hcard_er : ∀ x ∈ T,
      ((T.erase x ∩ P.A).card = if x ∈ P.A then (T ∩ P.A).card - 1 else (T ∩ P.A).card) := by
    intro x hx
    have : T.erase x ∩ P.A = (T ∩ P.A).erase x := by ext u; simp
    rw [this]
    split_ifs with hxA
    · exact Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx, hxA⟩)
    · exact congrArg Finset.card (Finset.erase_eq_of_notMem (by simp [hxA]))
  -- Case split on c = (T ∩ P.A).card: c = 2, 3 ≤ c ≤ k, or c = k + 1
  by_cases hc2 : (T ∩ P.A).card = 2
  · -- c = 2: deleting B-points gives |J ∩ A| = 2 (constant pos), deleting A-points gives |J ∩ A| = 1 (neg).
    -- Since A < B, A-points are smaller, B-points are larger → deleting smaller gives neg, larger gives pos → left branch!
    left
    intro i hi j hj hij hpi
    have hiB : i ∈ P.B := by
      rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB
      · exfalso
        have h1 := hcard_er i hi; rw [if_pos hiA, hc2] at h1
        rcases hpi with ⟨h2, _, _, _⟩ | ⟨hfull, _, _⟩ <;> omega
      · exact hiB
    have hjB : j ∈ P.B := by
      rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
      · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
      · exact hjB
    have hiA : i ∉ P.A := P.not_mem_A_of_mem_B hiB
    have hjA : j ∉ P.A := P.not_mem_A_of_mem_B hjB
    have hc_i := hcard_er i hi; rw [if_neg hiA, hc2] at hc_i
    have hc_j := hcard_er j hj; rw [if_neg hjA, hc2] at hc_j
    rcases hpi with ⟨_, _, hnot12, _⟩ | ⟨hfull, _, _⟩
    · left
      refine ⟨by omega, by omega, ?_, Or.inl hc_j⟩
      rintro ⟨ha1, ha2⟩
      exact hnot12 ⟨Finset.mem_erase.mpr ⟨fun h => hiA (h ▸ P.a₁_mem), Finset.mem_of_mem_erase ha1⟩,
                    Finset.mem_erase.mpr ⟨fun h => hiA (h ▸ P.a₂_mem), Finset.mem_of_mem_erase ha2⟩⟩
    · omega
  · by_cases hck1 : (T ∩ P.A).card = k + 1
    · -- c = k + 1: T ∩ A = A and |T ∩ B| = 2!
      have hAsub : P.A ⊆ T := P.subset_A_of_card hck1
      by_cases hTB_top : P.bk ∈ T ∧ P.bmax ∈ T
      · -- Exceptional case: T ∩ B = {bk, bmax}.
        -- Deleting bk or bmax gives |J ∩ A| = k+1 with bmax or bk still in J → neg.
        -- Deleting a ∈ A: positive iff a ∈ {a₁, a₂}!
        -- Since a₁ < a₂ < rest of A < bk < bmax: ONLY a₁ and a₂ are positive → RIGHT branch!
        right
        intro i hi j hj hij hpj
        have hjA : j ∈ P.A := by
          rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
          · exact hjA
          · exfalso
            have hcj := hcard_er j hj; rw [if_neg (P.not_mem_A_of_mem_B hjB), hck1] at hcj
            rcases hpj with ⟨_, hle, _, _⟩ | ⟨_, hnbk, hnbm⟩
            · omega
            · have h1 : P.bk = j := by by_contra hne; exact hnbk (Finset.mem_erase.mpr ⟨hne, hTB_top.1⟩)
              have h2 : P.bmax = j := by by_contra hne; exact hnbm (Finset.mem_erase.mpr ⟨hne, hTB_top.2⟩)
              exact ne_of_lt P.bk_lt_bmax (h1.trans h2.symm)
        have hiA : i ∈ P.A := by
          rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB
          · exact hiA
          · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
        have hcj := hcard_er j hj; rw [if_pos hjA, hck1] at hcj
        have hci := hcard_er i hi; rw [if_pos hiA, hck1] at hci
        rcases hpj with ⟨_, _, hnot12, _⟩ | ⟨hfull, _, _⟩
        · -- j ∈ {a₁, a₂} since a₁, a₂ ∈ T and ¬(a₁ ∈ T.erase j ∧ a₂ ∈ T.erase j)
          have hj12 : j = P.a₁ ∨ j = P.a₂ := by
            by_contra h
            push Not at h
            exact hnot12 ⟨Finset.mem_erase.mpr ⟨h.1.symm, hAsub P.a₁_mem⟩,
                          Finset.mem_erase.mpr ⟨h.2.symm, hAsub P.a₂_mem⟩⟩
          have hi_eq_a1 : i = P.a₁ := by
            rcases hj12 with rfl | rfl
            · exact absurd (P.a₁_le hiA) (not_le_of_gt hij)
            · by_contra hne
              exact absurd (P.a₂_le hiA hne) (not_le_of_gt hij)
          left
          refine ⟨by omega, by omega, fun h => Finset.notMem_erase i T (hi_eq_a1 ▸ h.1), Or.inr ?_⟩
          exact ⟨Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A hiA (h ▸ P.bk_mem), hTB_top.1⟩,
                 Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A hiA (h ▸ P.bmax_mem), hTB_top.2⟩⟩
        · omega
      · -- Not both bk, bmax in T: deleting any A-point leaves both a₁, a₂? Wait:
        -- deleting a₁ or a₂ leaves |J ∩ A| = k ≥ 3 and NOT both bk, bmax in T, so ALL A-deletions are NEG!
        -- Deleting a B-point b ∈ T ∩ B: positive iff the OTHER B-point b' is NOT in {bk, bmax}, i.e., iff b' < bk.
        -- Let T ∩ B = {u, v} with u < v. Deleting v leaves u; deleting u leaves v.
        -- Since u < v, if v < bk then u < bk too! So deleting v is pos whenever deleting u is pos!
        -- Thus LEFT branch (`i < j → pos(T.erase i) → pos(T.erase j)`)!!
        left
        intro i hi j hj hij hpi
        have hiB : i ∈ P.B := by
          rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB
          · exfalso
            have hci := hcard_er i hi; rw [if_pos hiA, hck1] at hci
            rcases hpi with ⟨_, _, _, h2 | ⟨hbk, hbm⟩⟩ | ⟨hfull, _, _⟩
            · omega
            · exact hTB_top ⟨Finset.mem_of_mem_erase hbk, Finset.mem_of_mem_erase hbm⟩
            · omega
          · exact hiB
        have hjB : j ∈ P.B := by
          rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
          · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
          · exact hjB
        have hci := hcard_er i hi; rw [if_neg (P.not_mem_A_of_mem_B hiB), hck1] at hci
        have hcj := hcard_er j hj; rw [if_neg (P.not_mem_A_of_mem_B hjB), hck1] at hcj
        rcases hpi with ⟨_, hle, _, _⟩ | ⟨_, hnbk, hnbm⟩
        · omega
        · -- j ∈ T.erase i (since i < j), so j ≠ bk and j ≠ bmax!
          -- Hence i < j < bk < bmax, so i ≠ bk and i ≠ bmax too!
          -- And every element of T ∩ B is either i or j (since |T ∩ B| = 2)!
          have hj_in_ei : j ∈ T.erase i := Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩
          have hj_ne_bk : j ≠ P.bk := fun h => hnbk (h ▸ hj_in_ei)
          have hj_ne_bm : j ≠ P.bmax := fun h => hnbm (h ▸ hj_in_ei)
          have hj_lt_bk : j < P.bk := lt_of_le_of_ne (P.le_bk hjB hj_ne_bm) hj_ne_bk
          have hi_lt_bk : i < P.bk := lt_trans hij hj_lt_bk
          have hTB_eq : T ∩ P.B = {i, j} := by
            apply Eq.symm
            apply Finset.eq_of_subset_of_card_le
            · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨hi, hiB⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hj, hjB⟩
            · rw [Finset.card_pair (ne_of_lt hij)]; omega
          right
          refine ⟨hcj, fun hbk => ?_, fun hbm => ?_⟩
          · have h1 : P.bk ∈ ({i, j} : Finset (Fin n)) := hTB_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hbk, P.bk_mem⟩
            rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact ne_of_lt hi_lt_bk h2.symm
            · exact hj_ne_bk (Finset.mem_singleton.mp h2).symm
          · have h1 : P.bmax ∈ ({i, j} : Finset (Fin n)) := hTB_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hbm, P.bmax_mem⟩
            rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact ne_of_lt (lt_trans hi_lt_bk P.bk_lt_bmax) h2.symm
            · exact hj_ne_bm (Finset.mem_singleton.mp h2).symm
    · -- 3 ≤ (T ∩ A).card ≤ k!
      -- Show RIGHT branch (`i < j → pos(T.erase j) → pos(T.erase i)`) ALWAYS holds!!
      -- Check:
      -- If j ∈ B: deleting j can only keep bk, bmax (if j ∉ {bk, bmax}); if j ∈ B and pos(T.erase j),
      -- then |T.erase j ∩ A| = c ≥ 3, so ¬(a₁, a₂ ∈ T) AND bk, bmax ∈ T.erase j (so bk, bmax ∈ T and j < bk)!
      -- Then i < j < bk < bmax, so bk, bmax ∈ T.erase i AND ¬(a₁, a₂ ∈ T.erase i) AND 2 ≤ |T.erase i ∩ A| ≤ k → pos(T.erase i)!
      -- If j ∈ A: then i < j implies i ∈ A too!
      -- Deleting j gives |T.erase j ∩ A| = c - 1 = |T.erase i ∩ A| (≥ 2, ≤ k - 1).
      -- Condition (|J ∩ A| = 2 ∨ (bk, bmax ∈ J)) is IDENTICAL for i and j (both in A)!
      -- Only ¬(a₁ ∈ J ∧ a₂ ∈ J) can differ: if a₁, a₂ ∈ T, then ¬(a₁, a₂ ∈ T.erase j) forces j ∈ {a₁, a₂},
      -- and i < j in A forces i = a₁, so a₁ ∉ T.erase i too!!
      -- WAIT A SECOND!! THAT'S ONE SINGLE 15-LINE PROOF FOR ALL 3 ≤ c ≤ k!!
      right
      intro i hi j hj hij hpj
      have h3c : 3 ≤ (T ∩ P.A).card ∧ (T ∩ P.A).card ≤ k := by omega
      have hj_case : (j ∈ P.B ∧ P.bk ∈ T ∧ P.bmax ∈ T ∧ j < P.bk ∧ ¬ (P.a₁ ∈ T ∧ P.a₂ ∈ T)) ∨
          (j ∈ P.A ∧ ((T ∩ P.A).card - 1 = 2 ∨ (P.bk ∈ T ∧ P.bmax ∈ T)) ∧ ¬ (P.a₁ ∈ T.erase j ∧ P.a₂ ∈ T.erase j)) := by
        rcases Finset.mem_union.mp (hTsub hj) with hjA | hjB
        · right
          have hcj := hcard_er j hj; rw [if_pos hjA] at hcj
          rcases hpj with ⟨_, _, hnot12, h2 | ⟨hbk, hbm⟩⟩ | ⟨hfull, _, _⟩
          · exact ⟨hjA, Or.inl (hcj ▸ h2), hnot12⟩
          · exact ⟨hjA, Or.inr ⟨Finset.mem_of_mem_erase hbk, Finset.mem_of_mem_erase hbm⟩, hnot12⟩
          · omega
        · left
          have hcj := hcard_er j hj; rw [if_neg (P.not_mem_A_of_mem_B hjB)] at hcj
          rcases hpj with ⟨_, _, hnot12, h2 | ⟨hbk, hbm⟩⟩ | ⟨hfull, _, _⟩
          · omega
          · have hbkT : P.bk ∈ T := Finset.mem_of_mem_erase hbk
            have hbmT : P.bmax ∈ T := Finset.mem_of_mem_erase hbm
            have hj_ne_bk : j ≠ P.bk := (Finset.mem_erase.mp hbk).1.symm
            have hj_ne_bm : j ≠ P.bmax := (Finset.mem_erase.mp hbm).1.symm
            have hj_lt_bk : j < P.bk := lt_of_le_of_ne (P.le_bk hjB hj_ne_bm) hj_ne_bk
            have hnot12T : ¬ (P.a₁ ∈ T ∧ P.a₂ ∈ T) := fun ⟨ha1, ha2⟩ =>
              hnot12 ⟨Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A P.a₁_mem (h ▸ hjB), ha1⟩,
                      Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A P.a₂_mem (h ▸ hjB), ha2⟩⟩
            exact ⟨hjB, hbkT, hbmT, hj_lt_bk, hnot12T⟩
          · omega
      left
      rcases hj_case with ⟨_, hbkT, hbmT, hj_lt_bk, hnot12T⟩ | ⟨hjA, h2orB, hnot12j⟩
      · have hi_lt_bk : i < P.bk := lt_trans hij hj_lt_bk
        have hi_lt_bm : i < P.bmax := lt_trans hi_lt_bk P.bk_lt_bmax
        have hci := hcard_er i hi
        refine ⟨by split_ifs at hci <;> omega, by split_ifs at hci <;> omega,
          fun h => hnot12T ⟨Finset.mem_of_mem_erase h.1, Finset.mem_of_mem_erase h.2⟩,
          Or.inr ⟨Finset.mem_erase.mpr ⟨ne_of_gt hi_lt_bk, hbkT⟩,
                  Finset.mem_erase.mpr ⟨ne_of_gt hi_lt_bm, hbmT⟩⟩⟩
      · have hiA : i ∈ P.A := by
          rcases Finset.mem_union.mp (hTsub hi) with hiA | hiB
          · exact hiA
          · exact absurd (P.hlt j hjA i hiB) (not_lt_of_gt hij)
        have hci := hcard_er i hi; rw [if_pos hiA] at hci
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rintro ⟨ha1, ha2⟩
          have ha1T : P.a₁ ∈ T := Finset.mem_of_mem_erase ha1
          have ha2T : P.a₂ ∈ T := Finset.mem_of_mem_erase ha2
          have hj_ne1 : P.a₁ ≠ j := ne_of_lt (lt_of_le_of_lt (P.a₁_le hiA) hij)
          have hj_ne2 : P.a₂ ≠ j := by
            have hi_ne1 : i ≠ P.a₁ := (Finset.mem_erase.mp ha1).1.symm
            exact ne_of_lt (lt_of_le_of_lt (P.a₂_le hiA hi_ne1) hij)
          exact hnot12j ⟨Finset.mem_erase.mpr ⟨hj_ne1, ha1T⟩, Finset.mem_erase.mpr ⟨hj_ne2, ha2T⟩⟩
        · rcases h2orB with h2 | ⟨hbkT, hbmT⟩
          · exact Or.inl (hci.trans h2)
          · exact Or.inr ⟨Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A hiA (h ▸ P.bk_mem), hbkT⟩,
                          Finset.mem_erase.mpr ⟨fun h => P.not_mem_B_of_mem_A hiA (h ▸ P.bmax_mem), hbmT⟩⟩

end LocalPair

end OMA.P2b


/-! ### Section 7: Local 2k-cycle flip obstruction (`lem:local-gap`) -/

namespace OMA.P2b

open OMA.S_arxiv_2611_17465 OMA.P2a

namespace LocalPair

variable {n k : ℕ} (P : LocalPair n k)

/-- Along a flip path `X = U₀ → U₁ → ... → Uᵣ = Y`, every `T ∈ Y \ X` has a step index
where it is added, and we can extract the consistent family right after it is added. -/
lemma flipOrder_subset {X Y : Consistent n k} (h : flipOrder X Y) : X.val ⊆ Y.val := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih =>
    obtain ⟨T, _, hC⟩ := hstep
    rw [hC]
    exact Finset.Subset.trans ih (Finset.subset_insert T _)

lemma flipOrder_chain {X Y : Consistent n k} (h : flipOrder X Y) :
    ∃ (len : ℕ) (U : Fin (len + 1) → Consistent n k),
      U 0 = X ∧ U (Fin.last len) = Y ∧
      ∀ (i : Fin len), elementaryFlip (U i.castSucc) (U i.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => X, rfl, rfl, fun i => Fin.elim0 i⟩
  | @tail B C _ hBC ih =>
    obtain ⟨len, U, h0, hlast, hstep⟩ := ih
    refine ⟨len + 1, Fin.snoc U C, ?_, ?_, ?_⟩
    · have h0' : (0 : Fin (len + 2)) = (0 : Fin (len + 1)).castSucc := rfl
      rw [h0', Fin.snoc_castSucc, h0]
    · simp [Fin.snoc_last]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast]
        exact hBC
      · intro j
        have h1 : (j.castSucc).succ = (j.succ).castSucc := Fin.succ_castSucc j
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep j

lemma flipOrder_chain_mono {len : ℕ} {U : Fin (len + 1) → Consistent n k}
    (hstep : ∀ i : Fin len, elementaryFlip (U i.castSucc) (U i.succ))
    {a b : Fin (len + 1)} (hab : a ≤ b) : (U a).val ⊆ (U b).val := by
  have hdiff : ∀ d : ℕ, ∀ (a b : Fin (len + 1)), b.val = a.val + d → (U a).val ⊆ (U b).val := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have : a = b := Fin.ext (by omega)
      subst this; exact Finset.Subset.refl _
    | succ d ih =>
      intro a b h
      have hlt : a.val + d < len := by omega
      let mid : Fin (len + 1) := ⟨a.val + d, by omega⟩
      have h1 : (U a).val ⊆ (U mid).val := ih a mid rfl
      obtain ⟨T, _, hEq⟩ := hstep ⟨a.val + d, hlt⟩
      have h2 : (U mid).val ⊆ (U b).val := by
        have hm : (⟨a.val + d, hlt⟩ : Fin len).castSucc = mid := by ext; rfl
        have hb : (⟨a.val + d, hlt⟩ : Fin len).succ = b := by ext; simp [Fin.succ]; omega
        rw [hm, hb] at hEq
        rw [hEq]
        exact Finset.subset_insert T _
      exact Finset.Subset.trans h1 h2
  exact hdiff (b.val - a.val) a b (by omega)

/-- Given a flip chain from `X` to `Y`, every `T ∈ Y \ X` has a unique birth time `t < len`
such that `T ∉ U t` and `T ∈ U (t + 1)`. -/
lemma flip_birth_time {len : ℕ} {U : Fin (len + 1) → Consistent n k}
    {T : Finset (Fin n)} (hT0 : T ∉ (U 0).val) (hTlast : T ∈ (U (Fin.last len)).val) :
    ∃ t : Fin len, T ∉ (U t.castSucc).val ∧ T ∈ (U t.succ).val := by
  have hex : (Finset.univ.filter (fun j : Fin (len + 1) => T ∈ (U j).val)).Nonempty :=
    ⟨Fin.last len, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTlast⟩⟩
  set j₀ := (Finset.univ.filter (fun j : Fin (len + 1) => T ∈ (U j).val)).min' hex
  have hj₀_in : T ∈ (U j₀).val := (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
  have hj₀_pos : 0 < j₀.val := by
    by_contra h0
    have hz : j₀ = 0 := Fin.ext (by change j₀.val = 0; omega)
    exact hT0 (hz ▸ hj₀_in)
  let t : Fin len := ⟨j₀.val - 1, by omega⟩
  have ht_succ : t.succ = j₀ := by ext; simp [t]; omega
  have ht_lt : t.castSucc < j₀ := by change j₀.val - 1 < j₀.val; omega
  have ht_not : T ∉ (U t.castSucc).val := fun hmem =>
    not_le_of_gt ht_lt (Finset.min'_le _ t.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
  exact ⟨t, ht_not, ht_succ ▸ hj₀_in⟩

/-- Packet forcing: if `M` has `a < b < c` in `M`, `M.erase a ∈ U`, `M.erase b ∉ U`, `M.erase c ∈ U`,
that contradicts consistency of `U`. -/
lemma consistent_not_in_out_in {U : Consistent n k} {M : Finset (Fin n)} (hMc : M.card = k + 2)
    {a b c : Fin n} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hab : a < b) (hbc : b < c)
    (hUa : M.erase a ∈ U.val) (hUb : M.erase b ∉ U.val) (hUc : M.erase c ∈ U.val) : False := by
  rcases U.2.2 M hMc with hL | hR
  · exact hUb (hL a ha b hb hab hUa)
  · exact hUb (hR b hb c hc hbc hUc)

/-- Dual packet forcing: `M.erase a ∉ U`, `M.erase b ∈ U`, `M.erase c ∉ U` contradicts consistency of `U`. -/
lemma consistent_not_out_in_out {U : Consistent n k} {M : Finset (Fin n)} (hMc : M.card = k + 2)
    {a b c : Fin n} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hab : a < b) (hbc : b < c)
    (hUa : M.erase a ∉ U.val) (hUb : M.erase b ∈ U.val) (hUc : M.erase c ∉ U.val) : False := by
  rcases U.2.2 M hMc with hL | hR
  · exact hUc (hL b hb c hc hbc hUb)
  · exact hUa (hR a ha b hb hab hUb)

/-- The cyclic list `a₂, ..., a_{k+1}, b_k, ..., b₁` of length `2k`. -/
def cycleList : List (Fin n) :=
  (P.A.erase P.a₁).sort (· ≤ ·) ++ (P.B.erase P.bmax).sort (· ≥ ·)

lemma cycleList_length : P.cycleList.length = 2 * k := by
  unfold cycleList
  rw [List.length_append, Finset.length_sort, Finset.length_sort,
      Finset.card_erase_of_mem P.a₁_mem, Finset.card_erase_of_mem P.bmax_mem, P.hAc, P.hBc]
  omega

lemma cycleList_nodup : P.cycleList.Nodup := by
  unfold cycleList
  rw [List.nodup_append]
  refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun x hx y hy => ?_⟩
  rw [Finset.mem_sort] at hx hy
  intro h; subst h
  exact P.not_mem_B_of_mem_A (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy)

lemma cycleList_get_lt_k {r : ℕ} (hr : r < k) :
    P.cycleList[r]'(by rw [P.cycleList_length]; omega) ∈ P.A.erase P.a₁ := by
  unfold cycleList
  have hlen1 : ((P.A.erase P.a₁).sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.a₁_mem, P.hAc]; omega
  rw [List.getElem_append_left (by omega)]
  exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)

lemma cycleList_get_ge_k {r : ℕ} (hr1 : k ≤ r) (hr2 : r < 2 * k) :
    P.cycleList[r]'(by rw [P.cycleList_length]; omega) ∈ P.B.erase P.bmax := by
  unfold cycleList
  have hlen1 : ((P.A.erase P.a₁).sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.a₁_mem, P.hAc]; omega
  rw [List.getElem_append_right (by omega)]
  exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)

lemma cycleList_get_zero :
    P.cycleList[0]'(by rw [P.cycleList_length]; have := P.hk; omega) = P.a₂ := by
  unfold cycleList
  have hlen1 : ((P.A.erase P.a₁).sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.a₁_mem, P.hAc]; omega
  rw [List.getElem_append_left (by have := P.hk; omega)]
  set l := (P.A.erase P.a₁).sort (· ≤ ·)
  have hl : l.length = k := hlen1
  have h0mem : l[0]'(by have := P.hk; omega) ∈ P.A.erase P.a₁ := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  apply le_antisymm
  · have ha2mem : P.a₂ ∈ l := (Finset.mem_sort (· ≤ ·)).mpr P.a₂_mem_erase
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ha2mem
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · rw [hget]
    · rw [← hget]
      exact List.pairwise_iff_getElem.mp ((P.A.erase P.a₁).pairwise_sort (· ≤ ·)) 0 idx (by have := P.hk; omega) hidx hpos
  · exact Finset.min'_le _ _ h0mem

lemma cycleList_get_k :
    P.cycleList[k]'(by rw [P.cycleList_length]; have := P.hk; omega) = P.bk := by
  unfold cycleList
  have hlen1 : ((P.A.erase P.a₁).sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.a₁_mem, P.hAc]; omega
  have hlen2 : ((P.B.erase P.bmax).sort (· ≥ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.bmax_mem, P.hBc]; omega
  rw [List.getElem_append_right (by omega)]
  simp only [hlen1, Nat.sub_self]
  set l := (P.B.erase P.bmax).sort (· ≥ ·)
  have hl : l.length = k := hlen2
  have h0mem : l[0]'(by have := P.hk; omega) ∈ P.B.erase P.bmax := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
  apply le_antisymm
  · exact Finset.le_max' _ _ h0mem
  · have hbkmem : P.bk ∈ l := (Finset.mem_sort (· ≥ ·)).mpr P.bk_mem_erase
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hbkmem
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · rw [hget]
    · rw [← hget]
      exact List.pairwise_iff_getElem.mp ((P.B.erase P.bmax).pairwise_sort (· ≥ ·)) 0 idx (by rw [hl]; have := P.hk; omega) hidx hpos

lemma cycleList_get_k_sub_one_gt_zero :
    P.a₂ < P.cycleList[k - 1]'(by rw [P.cycleList_length]; have := P.hk; omega) := by
  rw [← P.cycleList_get_zero]
  unfold cycleList
  have hlen1 : ((P.A.erase P.a₁).sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.a₁_mem, P.hAc]; omega
  have hk3 := P.hk
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
  have hle := List.pairwise_iff_getElem.mp ((P.A.erase P.a₁).pairwise_sort (· ≤ ·)) 0 (k - 1) (by omega) (by omega) (by omega)
  have hne := List.pairwise_iff_getElem.mp ((P.A.erase P.a₁).sort_nodup (· ≤ ·)) 0 (k - 1) (by omega) (by omega) (by omega)
  exact lt_of_le_of_ne hle hne

lemma cycleList_get_last_lt_k :
    P.cycleList[2 * k - 1]'(by rw [P.cycleList_length]; have := P.hk; omega) < P.bk := by
  rw [← P.cycleList_get_k]
  unfold cycleList
  have hlen1 : ((P.A.erase P.a₁).sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.a₁_mem, P.hAc]; omega
  have hlen2 : ((P.B.erase P.bmax).sort (· ≥ ·)).length = k := by
    rw [Finset.length_sort, Finset.card_erase_of_mem P.bmax_mem, P.hBc]; omega
  have hk3 := P.hk
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
  simp only [hlen1, Nat.sub_self, show 2 * k - 1 - k = k - 1 by omega]
  have hle := List.pairwise_iff_getElem.mp ((P.B.erase P.bmax).pairwise_sort (· ≥ ·))
    0 (k - 1) (by omega) (by omega) (by omega)
  have hne := List.pairwise_iff_getElem.mp ((P.B.erase P.bmax).sort_nodup (· ≥ ·))
    0 (k - 1) (by omega) (by omega) (by omega)
  exact lt_of_le_of_ne hle (Ne.symm hne)

lemma eq_of_add_mod_eq {r j₁ j₂ m : ℕ} (hj₁ : j₁ < m) (hj₂ : j₂ < m)
    (h : (r + j₁) % m = (r + j₂) % m) : j₁ = j₂ := by
  have h1 := Nat.div_add_mod (r + j₁) m
  have h2 := Nat.div_add_mod (r + j₂) m
  by_cases hlt : (r + j₁) / m < (r + j₂) / m
  · have hm : m * ((r + j₁) / m + 1) ≤ m * ((r + j₂) / m) := Nat.mul_le_mul_left m hlt
    rw [mul_add, mul_one] at hm; omega
  · by_cases hgt : (r + j₂) / m < (r + j₁) / m
    · have hm : m * ((r + j₂) / m + 1) ≤ m * ((r + j₁) / m) := Nat.mul_le_mul_left m hgt
      rw [mul_add, mul_one] at hm; omega
    · have heq : (r + j₁) / m = (r + j₂) / m := by omega
      rw [heq] at h1; omega

def cycleElem (r : ℕ) : Fin n :=
  P.cycleList[r % (2 * k)]'(by rw [P.cycleList_length]; exact Nat.mod_lt _ (by have := P.hk; omega))

lemma cycleElem_inj {a b : ℕ} (ha : a < 2 * k) (hb : b < 2 * k) (h : P.cycleElem a = P.cycleElem b) :
    a = b := by
  unfold cycleElem at h
  simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact (List.Nodup.getElem_inj_iff P.cycleList_nodup).mp h

lemma cycleElem_mem_union (r : ℕ) : P.cycleElem r ∈ P.A ∪ P.B := by
  unfold cycleElem
  have hlt := Nat.mod_lt r (by have := P.hk; omega : 0 < 2 * k)
  by_cases h : r % (2 * k) < k
  · exact Finset.mem_union_left _ (Finset.mem_of_mem_erase (P.cycleList_get_lt_k h))
  · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase (P.cycleList_get_ge_k (by omega) hlt))

lemma cycleElem_ne_a₁ (r : ℕ) : P.cycleElem r ≠ P.a₁ := by
  unfold cycleElem
  have hlt := Nat.mod_lt r (by have := P.hk; omega : 0 < 2 * k)
  by_cases h : r % (2 * k) < k
  · exact (Finset.mem_erase.mp (P.cycleList_get_lt_k h)).1
  · exact fun heq => P.not_mem_A_of_mem_B (Finset.mem_of_mem_erase (P.cycleList_get_ge_k (by omega) hlt)) (heq ▸ P.a₁_mem)

lemma cycleElem_ne_bmax (r : ℕ) : P.cycleElem r ≠ P.bmax := by
  unfold cycleElem
  have hlt := Nat.mod_lt r (by have := P.hk; omega : 0 < 2 * k)
  by_cases h : r % (2 * k) < k
  · exact fun heq => P.not_mem_B_of_mem_A (Finset.mem_of_mem_erase (P.cycleList_get_lt_k h)) (heq ▸ P.bmax_mem)
  · exact (Finset.mem_erase.mp (P.cycleList_get_ge_k (by omega) hlt)).1

def cycleSet (r : ℕ) : Finset (Fin n) :=
  insert P.a₁ (insert P.bmax ((Finset.range (k - 1)).image (fun j => P.cycleElem (r + j))))

def cycleParent (r : ℕ) : Finset (Fin n) :=
  insert P.a₁ (insert P.bmax ((Finset.range k).image (fun j => P.cycleElem (r + j))))

lemma cycleSet_props (r : ℕ) :
    P.cycleSet r ⊆ P.A ∪ P.B ∧ (P.cycleSet r).card = k + 1 ∧
    (P.cycleSet r ∩ P.A).Nonempty ∧ (P.cycleSet r ∩ P.B).Nonempty ∧
    P.inYLocal (P.cycleSet r) := by
  have hk3 := P.hk
  have hsub : P.cycleSet r ⊆ P.A ∪ P.B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_union_left _ P.a₁_mem
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact Finset.mem_union_right _ P.bmax_mem
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
        exact P.cycleElem_mem_union _
  have hinj : Set.InjOn (fun j => P.cycleElem (r + j)) (Finset.range (k - 1)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hmod := P.cycleElem_inj (Nat.mod_lt (r + j₁) (by omega)) (Nat.mod_lt (r + j₂) (by omega))
      (by simpa [cycleElem] using heq)
    exact eq_of_add_mod_eq (by omega) (by omega) hmod
  have hnot1 : P.a₁ ∉ insert P.bmax ((Finset.range (k - 1)).image (fun j => P.cycleElem (r + j))) := by
    rw [Finset.mem_insert, Finset.mem_image]
    push Not
    refine ⟨ne_of_lt (P.hlt P.a₁ P.a₁_mem P.bmax P.bmax_mem), fun j _ => P.cycleElem_ne_a₁ (r + j)⟩
  have hnot2 : P.bmax ∉ (Finset.range (k - 1)).image (fun j => P.cycleElem (r + j)) := by
    rw [Finset.mem_image]; push Not; intro j _; exact P.cycleElem_ne_bmax (r + j)
  have hcard : (P.cycleSet r).card = k + 1 := by
    unfold cycleSet
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_image_of_injOn hinj, Finset.card_range]
    omega
  have ha1_in : P.a₁ ∈ P.cycleSet r := Finset.mem_insert_self _ _
  have hbm_in : P.bmax ∈ P.cycleSet r := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨hsub, hcard, ⟨P.a₁, Finset.mem_inter.mpr ⟨ha1_in, P.a₁_mem⟩⟩,
          ⟨P.bmax, Finset.mem_inter.mpr ⟨hbm_in, P.bmax_mem⟩⟩,
          ⟨fun hAL => hAL.2.2.2.1 hbm_in, fun hBL => hBL.2.2.1 ha1_in⟩⟩

lemma cycleParent_props (r : ℕ) :
    P.cycleParent r ⊆ P.A ∪ P.B ∧ (P.cycleParent r).card = k + 2 ∧
    (P.cycleParent r).erase (P.cycleElem (r + (k - 1))) = P.cycleSet r ∧
    (P.cycleParent r).erase (P.cycleElem r) = P.cycleSet (r + 1) := by
  have hk3 := P.hk
  have hsub : P.cycleParent r ⊆ P.A ∪ P.B := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact Finset.mem_union_left _ P.a₁_mem
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact Finset.mem_union_right _ P.bmax_mem
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx2
        exact P.cycleElem_mem_union _
  have hinj : Set.InjOn (fun j => P.cycleElem (r + j)) (Finset.range k) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hmod := P.cycleElem_inj (Nat.mod_lt (r + j₁) (by omega)) (Nat.mod_lt (r + j₂) (by omega))
      (by simpa [cycleElem] using heq)
    exact eq_of_add_mod_eq (by omega) (by omega) hmod
  have hnot1 : P.a₁ ∉ insert P.bmax ((Finset.range k).image (fun j => P.cycleElem (r + j))) := by
    rw [Finset.mem_insert, Finset.mem_image]; push Not
    exact ⟨ne_of_lt (P.hlt P.a₁ P.a₁_mem P.bmax P.bmax_mem), fun j _ => P.cycleElem_ne_a₁ (r + j)⟩
  have hnot2 : P.bmax ∉ (Finset.range k).image (fun j => P.cycleElem (r + j)) := by
    rw [Finset.mem_image]; push Not; intro j _; exact P.cycleElem_ne_bmax (r + j)
  have hcard : (P.cycleParent r).card = k + 2 := by
    unfold cycleParent
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_image_of_injOn hinj, Finset.card_range]
  have her1 : (P.cycleParent r).erase (P.cycleElem (r + (k - 1))) = P.cycleSet r := by
    unfold cycleParent cycleSet
    rw [Finset.erase_insert_of_ne (P.cycleElem_ne_a₁ _).symm,
        Finset.erase_insert_of_ne (P.cycleElem_ne_bmax _).symm]
    congr 2
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hne, j, hj, rfl⟩
      refine ⟨j, ?_, rfl⟩
      have hne' : j ≠ k - 1 := fun h => hne (h ▸ rfl)
      omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨fun h => ?_, j, by omega, rfl⟩
      have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h
      omega
  have her2 : (P.cycleParent r).erase (P.cycleElem r) = P.cycleSet (r + 1) := by
    unfold cycleParent cycleSet
    rw [Finset.erase_insert_of_ne (P.cycleElem_ne_a₁ _).symm,
        Finset.erase_insert_of_ne (P.cycleElem_ne_bmax _).symm]
    congr 2
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hne, j, hj, rfl⟩
      have hjpos : 0 < j := by
        by_contra h0
        have hz : j = 0 := by omega
        exact hne (congrArg (fun m => P.cycleElem (r + m)) hz)
      refine ⟨j - 1, by omega, ?_⟩
      congr 1; omega
    · rintro ⟨j, hj, rfl⟩
      refine ⟨fun h => ?_, j + 1, by omega, by congr 1; omega⟩
      have h' : P.cycleElem (r + (j + 1)) = P.cycleElem (r + 0) := by
        simpa [add_assoc, add_comm, add_left_comm] using h
      have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h'
      omega
  exact ⟨hsub, hcard, her1, her2⟩

/-- Main local obstruction: if `X` and `Y` restrict to `{A, B}` and `Y_local` on `A ∪ B`,
then `¬ flipOrder X Y`. -/
lemma no_flip_of_local_restriction {X Y : Consistent n k}
    (hAX : P.A ∈ X.val) (hBX : P.B ∈ X.val)
    (hX_nomix : ∀ F ⊆ P.A ∪ P.B, F.card = k + 1 → (F ∩ P.A).Nonempty → (F ∩ P.B).Nonempty → F ∉ X.val)
    (hY_loc : ∀ F ⊆ P.A ∪ P.B, F.card = k + 1 → (F ∈ Y.val ↔ P.inYLocal F)) :
    ¬ flipOrder X Y := by
  intro hflip
  obtain ⟨len, U, hU0, hUlast, hstep⟩ := flipOrder_chain hflip
  have hk3 := P.hk
  have hbirth : ∀ r : ℕ, ∃ t : Fin len,
      P.cycleSet r ∉ (U t.castSucc).val ∧ P.cycleSet r ∈ (U t.succ).val := by
    intro r
    obtain ⟨hsub, hcard, hIA, hIB, hY⟩ := P.cycleSet_props r
    apply flip_birth_time
    · rw [hU0]; exact hX_nomix _ hsub hcard hIA hIB
    · rw [hUlast]; exact (hY_loc _ hsub hcard).mpr hY
  choose bt hbt_not hbt_in using hbirth
  have hbt_mod : ∀ r : ℕ, bt (r + 2 * k) = bt r := by
    intro r
    have hset : P.cycleSet (r + 2 * k) = P.cycleSet r := by
      unfold cycleSet cycleElem
      congr 2; ext x; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, by congr 1; rw [show r + 2 * k + j = (r + j) + 2 * k by omega, Nat.add_mod_right]⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, by congr 1; rw [show r + 2 * k + j = (r + j) + 2 * k by omega, Nat.add_mod_right]⟩
    have h1 := hbt_not (r + 2 * k)
    have h2 := hbt_in (r + 2 * k)
    rw [hset] at h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hbt_not r (flipOrder_chain_mono hstep (show (bt (r + 2 * k)).succ ≤ (bt r).castSucc from hlt) h2)
    · exact h1 (flipOrder_chain_mono hstep (show (bt r).succ ≤ (bt (r + 2 * k)).castSucc from hgt) (hbt_in r))
  -- Prove bt r < bt (r + 1) for all r < 2 * k!
  have hstep_lt : ∀ r : ℕ, r < 2 * k → bt r < bt (r + 1) := by
    intro r hr
    by_contra hge
    push Not at hge
    have hne_set : P.cycleSet r ≠ P.cycleSet (r + 1) := by
      obtain ⟨_, _, her1, her2⟩ := P.cycleParent_props r
      intro heq
      rw [← her1, ← her2] at heq
      have hmem : P.cycleElem r ∈ (P.cycleParent r).erase (P.cycleElem (r + (k - 1))) := by
        refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩))⟩
        have h1 := P.cycleElem_inj (Nat.mod_lt r (by omega)) (Nat.mod_lt (r + (k - 1)) (by omega))
          (by simpa [cycleElem] using h)
        have h2 := eq_of_add_mod_eq (r := r) (j₁ := 0) (j₂ := k - 1) (m := 2 * k) (by omega) (by omega) (by simpa using h1)
        omega
      rw [heq] at hmem
      exact Finset.notMem_erase _ _ hmem
    have hstrict : bt (r + 1) < bt r := by
      refine lt_of_le_of_ne hge (fun heq => hne_set ?_)
      obtain ⟨T, _, hEq⟩ := hstep (bt r)
      have h1 : P.cycleSet r ∈ insert T (U (bt r).castSucc).val := hEq ▸ hbt_in r
      have h2 : P.cycleSet (r + 1) ∈ insert T (U (bt r).castSucc).val := hEq ▸ (heq ▸ hbt_in (r + 1))
      have hr1 : P.cycleSet r = T := (Finset.mem_insert.mp h1).resolve_right (hbt_not r)
      have hr2 : P.cycleSet (r + 1) = T := (Finset.mem_insert.mp h2).resolve_right (heq ▸ hbt_not (r + 1))
      exact hr1.trans hr2.symm
    set V : Consistent n k := U (bt (r + 1)).succ
    have hCr1_in : P.cycleSet (r + 1) ∈ V.val := hbt_in (r + 1)
    have hCr_not : P.cycleSet r ∉ V.val := fun hmem =>
      hbt_not r (flipOrder_chain_mono hstep (show (bt (r + 1)).succ ≤ (bt r).castSucc from hstrict) hmem)
    have hXV : X.val ⊆ V.val := hU0 ▸ flipOrder_chain_mono hstep (Fin.zero_le _)
    have hVY : V.val ⊆ Y.val := hUlast ▸ flipOrder_chain_mono hstep (Fin.le_last _)
    obtain ⟨hMsub, hMc, her1, her2⟩ := P.cycleParent_props r
    set M := P.cycleParent r
    have hmem_e1 : P.cycleElem (r + (k - 1)) ∈ M :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩))
    have hmem_e0 : P.cycleElem r ∈ M :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩))
    have hmem_a1 : P.a₁ ∈ M := Finset.mem_insert_self _ _
    have hmem_bm : P.bmax ∈ M := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    -- Case split on the 4 ranges of r!
    by_cases hr0 : r = 0
    · -- r = 0: M = A ∪ {bmax}, a₂ = e0 < e(k-1) < bmax, M.erase bmax = A ∈ X ⊆ V!
      subst hr0
      have hMbmax : M.erase P.bmax = P.A := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxb, hxM⟩
          rcases Finset.mem_insert.mp hxM with rfl | hx1
          · exact P.a₁_mem
          · rcases Finset.mem_insert.mp hx1 with rfl | hx2
            · exact absurd rfl hxb
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
              rw [Finset.mem_range] at hj
              have hmemA : P.cycleElem (0 + j) ∈ P.A.erase P.a₁ := by
                unfold cycleElem; simp only [zero_add, Nat.mod_eq_of_lt (by omega : j < 2 * k)]
                exact P.cycleList_get_lt_k hj
              exact Finset.mem_of_mem_erase hmemA
        · rw [Finset.card_erase_of_mem hmem_bm, hMc, P.hAc]; omega
      have hlt1 : P.cycleElem 0 < P.cycleElem (0 + (k - 1)) := by
        unfold cycleElem
        simp only [zero_add, Nat.zero_mod, Nat.mod_eq_of_lt (by omega : k - 1 < 2 * k)]
        rw [P.cycleList_get_zero]
        exact P.cycleList_get_k_sub_one_gt_zero
      have hlt2 : P.cycleElem (0 + (k - 1)) < P.bmax := by
        have hmemA : P.cycleElem (0 + (k - 1)) ∈ P.A := by
          unfold cycleElem; simp only [zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < 2 * k)]
          exact Finset.mem_of_mem_erase (P.cycleList_get_lt_k (by omega))
        exact P.hlt _ hmemA P.bmax P.bmax_mem
      exact consistent_not_in_out_in hMc hmem_e0 hmem_e1 hmem_bm hlt1 hlt2
        (her2.symm ▸ hCr1_in) (her1.symm ▸ hCr_not) (hMbmax.symm ▸ hXV hAX)
    · by_cases hr1 : r < k
      · -- 1 ≤ r ≤ k - 1: a₁ < cycleElem r < cycleElem (r + k - 1), and M.erase a₁ is B-leaning (∉ Y ⊇ V)!
        have he0A : P.cycleElem r ∈ P.A.erase P.a₁ := by
          unfold cycleElem; simp only [Nat.mod_eq_of_lt (by omega : r < 2 * k)]
          exact P.cycleList_get_lt_k hr1
        have he1B : P.cycleElem (r + (k - 1)) ∈ P.B.erase P.bmax := by
          unfold cycleElem; simp only [Nat.mod_eq_of_lt (by omega : r + (k - 1) < 2 * k)]
          exact P.cycleList_get_ge_k (by omega) (by omega)
        have hlt1 : P.a₁ < P.cycleElem r :=
          lt_of_le_of_ne (P.a₁_le (Finset.mem_of_mem_erase he0A)) (Finset.mem_erase.mp he0A).1.symm
        have hlt2 : P.cycleElem r < P.cycleElem (r + (k - 1)) :=
          P.hlt _ (Finset.mem_of_mem_erase he0A) _ (Finset.mem_of_mem_erase he1B)
        have hMa1_notV : M.erase P.a₁ ∉ V.val := by
          intro hmem
          have hY := (hY_loc _ (Finset.Subset.trans (Finset.erase_subset _ _) hMsub)
            (by rw [Finset.card_erase_of_mem hmem_a1, hMc]; omega)).mp (hVY hmem)
          apply hY.2
          have hbk_in : P.bk ∈ M.erase P.a₁ := by
            refine Finset.mem_erase.mpr ⟨ne_of_gt (P.hlt P.a₁ P.a₁_mem P.bk P.bk_mem),
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k - r, Finset.mem_range.mpr (by omega), ?_⟩))⟩
            unfold cycleElem
            have : (r + (k - r)) % (2 * k) = k := by
              rw [show r + (k - r) = k by omega, Nat.mod_eq_of_lt (by omega)]
            simp only [this, P.cycleList_get_k]
          have ha2_not : P.a₂ ∉ M.erase P.a₁ := by
            intro ha2m
            have ha2M := Finset.mem_of_mem_erase ha2m
            rcases Finset.mem_insert.mp ha2M with h1 | h1
            · exact ne_of_gt P.a₁_lt_a₂ h1
            · rcases Finset.mem_insert.mp h1 with h2 | h2
              · exact P.not_mem_B_of_mem_A P.a₂_mem (h2 ▸ P.bmax_mem)
              · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
                rw [Finset.mem_range] at hj
                have h0 : P.cycleElem (r + j) = P.cycleElem 0 := by
                  rw [heq]; unfold cycleElem; simp only [Nat.zero_mod, P.cycleList_get_zero]
                have := P.cycleElem_inj (Nat.mod_lt (r + j) (by omega)) (by omega : 0 < 2 * k) (by simpa [cycleElem] using h0)
                rw [Nat.mod_eq_of_lt (by omega : r + j < 2 * k)] at this
                omega
          exact ⟨⟨P.cycleElem r, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt hlt1, hmem_e0⟩, Finset.mem_of_mem_erase he0A⟩⟩,
                 ⟨P.bmax, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt (P.hlt P.a₁ P.a₁_mem P.bmax P.bmax_mem), hmem_bm⟩, P.bmax_mem⟩⟩,
                 Finset.notMem_erase _ _, ha2_not, Or.inl ⟨hbk_in, Finset.mem_erase.mpr ⟨ne_of_gt (P.hlt P.a₁ P.a₁_mem P.bmax P.bmax_mem), hmem_bm⟩⟩⟩
        exact consistent_not_out_in_out hMc hmem_a1 hmem_e0 hmem_e1 hlt1 hlt2
          hMa1_notV (her2.symm ▸ hCr1_in) (her1.symm ▸ hCr_not)
      · by_cases hrk : r = k
        · -- r = k: M = {a₁} ∪ B, a₁ < e(2k-1) < bk = e(k), M.erase a₁ = B ∈ X ⊆ V!
          subst r
          have hMa1 : M.erase P.a₁ = P.B := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              rcases Finset.mem_erase.mp hx with ⟨hxa, hxM⟩
              rcases Finset.mem_insert.mp hxM with rfl | hx1
              · exact absurd rfl hxa
              · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                · exact P.bmax_mem
                · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx2
                  rw [Finset.mem_range] at hj
                  have hmemB : P.cycleElem (k + j) ∈ P.B.erase P.bmax := by
                    unfold cycleElem; simp only [Nat.mod_eq_of_lt (by omega : k + j < 2 * k)]
                    exact P.cycleList_get_ge_k (by omega) (by omega)
                  exact Finset.mem_of_mem_erase hmemB
            · rw [Finset.card_erase_of_mem hmem_a1, hMc, P.hBc]; omega
          have hlt2 : P.cycleElem (k + (k - 1)) < P.cycleElem k := by
            unfold cycleElem
            simp only [show k + (k - 1) = 2 * k - 1 by omega,
              Nat.mod_eq_of_lt (by omega : 2 * k - 1 < 2 * k),
              Nat.mod_eq_of_lt (by omega : k < 2 * k), P.cycleList_get_k]
            exact P.cycleList_get_last_lt_k
          have hlt1 : P.a₁ < P.cycleElem (k + (k - 1)) := by
            have hmemB : P.cycleElem (k + (k - 1)) ∈ P.B := by
              unfold cycleElem; simp only [show k + (k - 1) = 2 * k - 1 by omega,
                Nat.mod_eq_of_lt (by omega : 2 * k - 1 < 2 * k)]
              exact Finset.mem_of_mem_erase (P.cycleList_get_ge_k (by omega) (by omega))
            exact P.hlt P.a₁ P.a₁_mem _ hmemB
          exact consistent_not_in_out_in hMc hmem_a1 hmem_e1 hmem_e0 hlt1 hlt2
            (hMa1.symm ▸ hXV hBX) (her1.symm ▸ hCr_not) (her2.symm ▸ hCr1_in)
        · -- k + 1 ≤ r ≤ 2k - 1: cycleElem (r + k - 1) < cycleElem r < bmax, and M.erase bmax is A-leaning (∉ Y ⊇ V)!
          have he0B : P.cycleElem r ∈ P.B.erase P.bmax := by
            unfold cycleElem; simp only [Nat.mod_eq_of_lt (by omega : r < 2 * k)]
            exact P.cycleList_get_ge_k (by omega) hr
          have he1A : P.cycleElem (r + (k - 1)) ∈ P.A.erase P.a₁ := by
            unfold cycleElem
            have hmod : (r + (k - 1)) % (2 * k) = r + k - 1 - 2 * k := by
              rw [show r + (k - 1) = (r + k - 1 - 2 * k) + 2 * k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
            have hlt_k : (r + (k - 1)) % (2 * k) < k := by omega
            exact P.cycleList_get_lt_k hlt_k
          have hlt1 : P.cycleElem (r + (k - 1)) < P.cycleElem r :=
            P.hlt _ (Finset.mem_of_mem_erase he1A) _ (Finset.mem_of_mem_erase he0B)
          have hlt2 : P.cycleElem r < P.bmax :=
            lt_of_le_of_ne (P.le_bmax (Finset.mem_of_mem_erase he0B)) (Finset.mem_erase.mp he0B).1
          have hMbm_notV : M.erase P.bmax ∉ V.val := by
            intro hmem
            have hY := (hY_loc _ (Finset.Subset.trans (Finset.erase_subset _ _) hMsub)
              (by rw [Finset.card_erase_of_mem hmem_bm, hMc]; omega)).mp (hVY hmem)
            apply hY.1
            have ha2_in : P.a₂ ∈ M.erase P.bmax := by
              refine Finset.mem_erase.mpr ⟨ne_of_lt (P.hlt P.a₂ P.a₂_mem P.bmax P.bmax_mem),
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨2 * k - r, Finset.mem_range.mpr (by omega), ?_⟩))⟩
              unfold cycleElem
              have : (r + (2 * k - r)) % (2 * k) = 0 := by
                rw [show r + (2 * k - r) = 2 * k by omega, Nat.mod_self]
              simp only [this, P.cycleList_get_zero]
            have hbk_not : P.bk ∉ M.erase P.bmax := by
              intro hbkm
              have hbkM := Finset.mem_of_mem_erase hbkm
              rcases Finset.mem_insert.mp hbkM with h1 | h1
              · exact P.not_mem_B_of_mem_A P.a₁_mem (h1 ▸ P.bk_mem)
              · rcases Finset.mem_insert.mp h1 with h2 | h2
                · exact ne_of_lt P.bk_lt_bmax h2
                · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
                  rw [Finset.mem_range] at hj
                  have h0 : P.cycleElem (r + j) = P.cycleElem k := by
                    rw [heq]; unfold cycleElem; simp only [Nat.mod_eq_of_lt (by omega : k < 2 * k), P.cycleList_get_k]
                  have := P.cycleElem_inj (Nat.mod_lt (r + j) (by omega)) (by omega : k < 2 * k) (by simpa [cycleElem] using h0)
                  by_cases hlt2k : r + j < 2 * k
                  · rw [Nat.mod_eq_of_lt hlt2k] at this; omega
                  · rw [show r + j = (r + j - 2 * k) + 2 * k by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega)] at this
                    omega
            exact ⟨⟨P.a₁, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt (P.hlt P.a₁ P.a₁_mem P.bmax P.bmax_mem), hmem_a1⟩, P.a₁_mem⟩⟩,
                   ⟨P.cycleElem r, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_lt hlt2, hmem_e0⟩, Finset.mem_of_mem_erase he0B⟩⟩,
                   hbk_not, Finset.notMem_erase _ _, Or.inl ⟨Finset.mem_erase.mpr ⟨ne_of_lt (P.hlt P.a₁ P.a₁_mem P.bmax P.bmax_mem), hmem_a1⟩, ha2_in⟩⟩
          exact consistent_not_out_in_out hMc hmem_e1 hmem_e0 hmem_bm hlt1 hlt2
            (her1.symm ▸ hCr_not) (her2.symm ▸ hCr1_in) hMbm_notV
  -- Chain bt 0 < bt 1 < ... < bt (2 * k) = bt 0!
  have hchain : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * k → bt 0 < bt m := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact hstep_lt 0 (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hstep_lt m (by omega))
  have hloop := hchain (2 * k) (by omega) le_rfl
  have h0eq : bt (2 * k) = bt 0 := by simpa using hbt_mod 0
  rw [h0eq] at hloop
  exact lt_irrefl _ hloop

end LocalPair

end OMA.P2b


/-! ### Section 8: Globalization (`xFam`, `yFam`, `zFam`, `W_pure`, `WFam`) and Cross Comparisons -/

namespace OMA.P2b

open OMA.S_arxiv_2611_17465 OMA.P2a

def blockL (n l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < l)

def blockR (n l : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => l ≤ x.val)

lemma blockL_card {n l : ℕ} (hl : l ≤ n) : (blockL n l).card = l := by
  have hbij : (blockL n l).card = (Finset.range l).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma blockR_card {n l : ℕ} : (blockR n l).card = n - l := by
  have hbij : (blockR n l).card = (Finset.Ico l n).card := by
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.isLt⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

lemma blockL_lt_blockR {n l : ℕ} {a b : Fin n} (ha : a ∈ blockL n l) (hb : b ∈ blockR n l) : a < b := by
  have h1 : a.val < l := (Finset.mem_filter.mp ha).2
  have h2 : l ≤ b.val := (Finset.mem_filter.mp hb).2
  change a.val < b.val; omega

lemma block_split_card {n l : ℕ} (S : Finset (Fin n)) :
    (S ∩ blockL n l).card + (S ∩ blockR n l).card = S.card := by
  have hu : (S ∩ blockL n l) ∪ (S ∩ blockR n l) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, blockL, blockR, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases h : x.val < l; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, by omega⟩
  have hd : Disjoint (S ∩ blockL n l) (S ∩ blockR n l) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have a := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have b := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
    omega
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma revSet_blockL {n l : ℕ} (hl : l ≤ n) : revSet (blockL n l) = blockR n (n - l) := by
  ext x
  simp only [mem_revSet_iff, blockL, blockR, Finset.mem_filter, Finset.mem_univ, true_and]
  change n - 1 - x.val < l ↔ n - l ≤ x.val
  have := x.isLt
  omega

lemma revSet_blockR {n l : ℕ} (hl : l ≤ n) : revSet (blockR n l) = blockL n (n - l) := by
  ext x
  simp only [mem_revSet_iff, blockL, blockR, Finset.mem_filter, Finset.mem_univ, true_and]
  change l ≤ n - 1 - x.val ↔ x.val < n - l
  have := x.isLt
  omega

def mkGlobalPair {n k l : ℕ} (hk : 3 ≤ k) {A B : Finset (Fin n)}
    (hA : A ∈ (blockL n l).powersetCard (k + 1)) (hB : B ∈ (blockR n l).powersetCard (k + 1)) :
    LocalPair n k where
  A := A
  B := B
  hk := hk
  hAc := (Finset.mem_powersetCard.mp hA).2
  hBc := (Finset.mem_powersetCard.mp hB).2
  hlt := fun _ ha _ hb =>
    blockL_lt_blockR ((Finset.mem_powersetCard.mp hA).1 ha) ((Finset.mem_powersetCard.mp hB).1 hb)

open scoped Classical in
noncomputable def xFam {n : ℕ} (k l : ℕ) (A B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((blockL n l).powersetCard (k + 1)).filter (fun F => coordLE F A) ∪
  ((blockR n l).powersetCard (k + 1)).filter (fun F => coordLE B F)

open scoped Classical in
noncomputable def zFam {n : ℕ} (k l : ℕ) (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  ((blockL n l).powersetCard (k + 1)).filter (fun F => ¬ coordLE A F) ∪
  (blockR n l).powersetCard (k + 1)

def WPure (n k l : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (k + 2)).filter (fun H => 2 ≤ (H ∩ blockL n l).card)

lemma WPure_consistent (n k l : ℕ) : IsConsistent n (k + 1) (WPure n k l) := by
  refine ⟨fun H hH => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2, fun K hKc => ?_⟩
  left
  intro i hi j hj hij hiW
  have hci : (K.erase i).card = k + 2 := by rw [Finset.card_erase_of_mem hi, hKc]; omega
  have hcj : (K.erase j).card = k + 2 := by rw [Finset.card_erase_of_mem hj, hKc]; omega
  simp only [WPure, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hci, hcj] at hiW ⊢
  have hle : (K.erase i ∩ blockL n l).card ≤ (K.erase j ∩ blockL n l).card := by
    have her : ∀ x ∈ K, (K.erase x ∩ blockL n l).card =
        if x ∈ blockL n l then (K ∩ blockL n l).card - 1 else (K ∩ blockL n l).card := by
      intro x hx
      have : K.erase x ∩ blockL n l = (K ∩ blockL n l).erase x := by ext u; simp
      rw [this]
      split_ifs with hxL
      · exact Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx, hxL⟩)
      · exact congrArg Finset.card (Finset.erase_eq_of_notMem (by simp [hxL]))
    rw [her i hi, her j hj]
    by_cases hiL : i ∈ blockL n l <;> by_cases hjL : j ∈ blockL n l
    · simp [hiL, hjL]
    · simp only [hiL, hjL, ↓reduceIte]; omega
    · exfalso
      have hiR : i ∈ blockR n l := by
        simp only [blockL, blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hiL ⊢; omega
      exact not_lt_of_gt hij (blockL_lt_blockR hjL hiR)
    · simp [hiL, hjL]
  omega

lemma pure_downSet_WPure {n k l : ℕ} (hk : 1 ≤ k) {U : Finset (Finset (Fin n))}
    (hpure : ∀ F ∈ U, F.card = k + 1 ∧ (F ⊆ blockL n l ∨ F ⊆ blockR n l))
    (hLdown : ∀ F G : Finset (Fin n), F ⊆ blockL n l → G ⊆ blockL n l → coordLE F G → G ∈ U → F ∈ U)
    (hRup : ∀ F G : Finset (Fin n), F ⊆ blockR n l → G ⊆ blockR n l → coordLE F G → F ∈ U → G ∈ U) :
    ∀ A B, PacketEdge k (WPure n k l) A B → B ∈ U → A ∈ U := by
  intro A B ⟨H, hHc, i, hi, j, hj, hij, hdir⟩ hBU
  have hsplit := block_split_card (l := l) H
  have hBP := hpure B hBU
  have hWP : H ∈ WPure n k l ↔ 2 ≤ (H ∩ blockL n l).card := by
    simp [WPure, hHc]
  rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
  · -- H ∈ WPure (2 ≤ |H ∩ L|), A = H.erase j, B = H.erase i
    rw [hWP] at hHW
    rcases hBP.2 with hBL | hBR
    · -- H.erase i ⊆ L: since i < j, if j ∈ L then H ⊆ L and H.erase j ≼ H.erase i!
      -- If j ∈ R: impossible since j ∈ H.erase i ⊆ L!
      have hjL : j ∈ blockL n l := hBL (Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩)
      have hiL : i ∈ blockL n l := by
        simp only [blockL, Finset.mem_filter, Finset.mem_univ, true_and] at hjL ⊢
        have : i.val < j.val := hij; omega
      have hHL : H ⊆ blockL n l := fun x hx => by
        by_cases hxi : x = i
        · exact hxi ▸ hiL
        · exact hBL (Finset.mem_erase.mpr ⟨hxi, hx⟩)
      exact hLdown _ _ (Finset.Subset.trans (Finset.erase_subset _ _) hHL) hBL
        ((coordLE_erase_iff hi hj).mpr (le_of_lt hij)) hBU
    · -- H.erase i ⊆ R: then |H ∩ L| ≤ 1 (only i could be in L!), contradicting 2 ≤ |H ∩ L|!
      exfalso
      have hsub : H ∩ blockL n l ⊆ {i} := fun x hx => by
        rw [Finset.mem_singleton]
        by_contra hxi
        have hxR : x ∈ blockR n l := hBR (Finset.mem_erase.mpr ⟨hxi, (Finset.mem_inter.mp hx).1⟩)
        exact lt_irrefl x (blockL_lt_blockR (Finset.mem_inter.mp hx).2 hxR)
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  · -- H ∉ WPure (|H ∩ L| ≤ 1), A = H.erase i, B = H.erase j
    rw [hWP] at hHW
    rcases hBP.2 with hBL | hBR
    · -- H.erase j ⊆ L ⇒ |H ∩ L| ≥ k + 1 ≥ 2, contradicting ¬(2 ≤ |H ∩ L|)!
      exfalso
      have : H.erase j ⊆ H ∩ blockL n l := fun x hx =>
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, hBL hx⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem hj, hHc] at this
      omega
    · -- H.erase j ⊆ R: since i < j, i ∈ H.erase j ⊆ R, so j ∈ R too, hence H ⊆ R!
      have hiR : i ∈ blockR n l := hBR (Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩)
      have hjR : j ∈ blockR n l := by
        simp only [blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hiR ⊢
        have : i.val < j.val := hij; omega
      have hHR : H ⊆ blockR n l := fun x hx => by
        by_cases hxj : x = j
        · exact hxj ▸ hjR
        · exact hBR (Finset.mem_erase.mpr ⟨hxj, hx⟩)
      exact hRup _ _ hBR (Finset.Subset.trans (Finset.erase_subset _ _) hHR)
        ((coordLE_erase_iff hi hj).mpr (le_of_lt hij)) hBU

lemma xFam_downSet_WPure {n k l : ℕ} (hk : 1 ≤ k) (A B : Finset (Fin n)) :
    ∀ U V, PacketEdge k (WPure n k l) U V → V ∈ xFam k l A B → U ∈ xFam k l A B := by
  classical
  apply pure_downSet_WPure hk
  · intro F hF
    rcases Finset.mem_union.mp hF with hL | hR
    · have hp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1
      exact ⟨hp.2, Or.inl hp.1⟩
    · have hp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1
      exact ⟨hp.2, Or.inr hp.1⟩
  · intro F G hFL hGL hFG hG
    rcases Finset.mem_union.mp hG with hG1 | hG2
    · have h1 := Finset.mem_filter.mp hG1
      have h2 := Finset.mem_powersetCard.mp h1.1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hFL, hFG.1.trans h2.2⟩, coordLE_trans hFG h1.2⟩)
    · exfalso
      have h2 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hG2).1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [h2.2]; omega : 0 < G.card)
      exact lt_irrefl u (blockL_lt_blockR (hGL hu) (h2.1 hu))
  · intro F G hFR hGR hFG hF
    rcases Finset.mem_union.mp hF with hF1 | hF2
    · exfalso
      have h2 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF1).1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [h2.2]; omega : 0 < F.card)
      exact lt_irrefl u (blockL_lt_blockR (h2.1 hu) (hFR hu))
    · have h1 := Finset.mem_filter.mp hF2
      have h2 := Finset.mem_powersetCard.mp h1.1
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hGR, hFG.1.symm.trans h2.2⟩, coordLE_trans h1.2 hFG⟩)

lemma zFam_downSet_WPure {n k l : ℕ} (hk : 1 ≤ k) (A : Finset (Fin n)) :
    ∀ U V, PacketEdge k (WPure n k l) U V → V ∈ zFam k l A → U ∈ zFam k l A := by
  classical
  apply pure_downSet_WPure hk
  · intro F hF
    rcases Finset.mem_union.mp hF with hL | hR
    · have hp := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1
      exact ⟨hp.2, Or.inl hp.1⟩
    · have hp := Finset.mem_powersetCard.mp hR
      exact ⟨hp.2, Or.inr hp.1⟩
  · intro F G hFL hGL hFG hG
    rcases Finset.mem_union.mp hG with hG1 | hG2
    · have h1 := Finset.mem_filter.mp hG1
      have h2 := Finset.mem_powersetCard.mp h1.1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hFL, hFG.1.trans h2.2⟩, fun hAF => h1.2 (coordLE_trans hAF hFG)⟩)
    · exfalso
      have h2 := Finset.mem_powersetCard.mp hG2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [h2.2]; omega : 0 < G.card)
      exact lt_irrefl u (blockL_lt_blockR (hGL hu) (h2.1 hu))
  · intro F G hFR hGR hFG hF
    rcases Finset.mem_union.mp hF with hF1 | hF2
    · exfalso
      have h2 := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF1).1
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [h2.2]; omega : 0 < F.card)
      exact lt_irrefl u (blockL_lt_blockR (h2.1 hu) (hFR hu))
    · have h2 := Finset.mem_powersetCard.mp hF2
      exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hGR, hFG.1.symm.trans h2.2⟩)

lemma xFam_consistent {n k l : ℕ} (hk : 1 ≤ k) (A B : Finset (Fin n)) :
    IsConsistent n k (xFam k l A B) := by
  classical
  apply isConsistent_of_downSet (W := WPure n k l)
  · intro F hF
    rcases Finset.mem_union.mp hF with hL | hR
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).2
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
  · exact xFam_downSet_WPure hk A B

lemma zFam_consistent {n k l : ℕ} (hk : 1 ≤ k) (A : Finset (Fin n)) :
    IsConsistent n k (zFam k l A) := by
  classical
  apply isConsistent_of_downSet (W := WPure n k l)
  · intro F hF
    rcases Finset.mem_union.mp hF with hL | hR
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).2
    · exact (Finset.mem_powersetCard.mp hR).2
  · exact zFam_downSet_WPure hk A

lemma flipOrder_x_z {n k l : ℕ} (hk : 1 ≤ k) {A C D : Finset (Fin n)} (hnot : ¬ coordLE A C) :
    flipOrder ⟨xFam k l C D, xFam_consistent hk C D⟩ ⟨zFam k l A, zFam_consistent hk A⟩ := by
  classical
  apply flipOrder_of_downSet (WPure_consistent n k l)
  · intro F hF
    rcases Finset.mem_union.mp hF with hL | hR
    · have h1 := Finset.mem_filter.mp hL
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.1, fun hAF => hnot (coordLE_trans hAF h1.2)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hR).1
  · exact xFam_downSet_WPure hk C D
  · exact zFam_downSet_WPure hk A

/-- Global `y_{AB}` family (defined via trails into `P.A` and `P.B`). -/
noncomputable def yFam {n k : ℕ} (l : ℕ) (P : LocalPair n k) : Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter fun F =>
    ∀ T₁ T₂, tauLeft P.A (F ∩ blockL n l) = some T₁ →
      tauRight P.B (F ∩ blockR n l) = some T₂ → P.inYLocal (T₁ ∪ T₂)

/-- Global orientation `W` from Step 1 of Lemma `lem:cross`. -/
noncomputable def WFam {n k : ℕ} (l : ℕ) (P : LocalPair n k) : Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard (k + 2)).filter fun H =>
    match tauLeft P.A (H ∩ blockL n l), tauRight P.B (H ∩ blockR n l) with
    | some T₁, some T₂ => P.isLocalPos (T₁ ∪ T₂)
    | none, _ => 2 ≤ (H ∩ blockL n l).card
    | some _, none => False

lemma inter_block_erase {n l : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    (S.erase x ∩ blockL n l = if x ∈ blockL n l then (S ∩ blockL n l).erase x else S ∩ blockL n l) ∧
    (S.erase x ∩ blockR n l = if x ∈ blockR n l then (S ∩ blockR n l).erase x else S ∩ blockR n l) := by
  constructor
  · split_ifs with h
    · ext u; simp
    · ext u; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, huS⟩, huL⟩ => ⟨huS, huL⟩, fun ⟨huS, huL⟩ => ⟨⟨fun heq => h (heq ▸ huL), huS⟩, huL⟩⟩
  · split_ifs with h
    · ext u; simp
    · ext u; simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, huS⟩, huR⟩ => ⟨huS, huR⟩, fun ⟨huS, huR⟩ => ⟨⟨fun heq => h (heq ▸ huR), huS⟩, huR⟩⟩

lemma trail_union_erase_L {n k l : ℕ} {P : LocalPair n k} {S T₁ T₂ : Finset (Fin n)}
    (h1 : tauLeft P.A (S ∩ blockL n l) = some T₁)
    (h2 : tauRight P.B (S ∩ blockR n l) = some T₂) :
    T₁ ∪ T₂ ⊆ P.A ∪ P.B ∧ (T₁ ∪ T₂).card = S.card ∧
    (∀ x ∈ S, ∃ u ∈ T₁ ∪ T₂,
      ∃ U₁ U₂, tauLeft P.A (S.erase x ∩ blockL n l) = some U₁ ∧
        tauRight P.B (S.erase x ∩ blockR n l) = some U₂ ∧ U₁ ∪ U₂ = (T₁ ∪ T₂).erase u) ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → ∀ u ∈ T₁ ∪ T₂, ∀ v ∈ T₁ ∪ T₂,
      ∀ U₁ U₂ V₁ V₂,
      tauLeft P.A (S.erase x ∩ blockL n l) = some U₁ →
      tauRight P.B (S.erase x ∩ blockR n l) = some U₂ → U₁ ∪ U₂ = (T₁ ∪ T₂).erase u →
      tauLeft P.A (S.erase y ∩ blockL n l) = some V₁ →
      tauRight P.B (S.erase y ∩ blockR n l) = some V₂ → V₁ ∪ V₂ = (T₁ ∪ T₂).erase v →
      u ≤ v) := by
  obtain ⟨hT₁sub, hT₁le, _⟩ := tauLeft_spec h1
  obtain ⟨hT₂sub, hT₂le⟩ := tauRight_spec h2
  have hdisj : Disjoint T₁ T₂ := Disjoint.mono hT₁sub hT₂sub P.disj
  have hsub : T₁ ∪ T₂ ⊆ P.A ∪ P.B := Finset.union_subset_union hT₁sub hT₂sub
  have hcard : (T₁ ∪ T₂).card = S.card := by
    rw [Finset.card_union_of_disjoint hdisj, hT₁le.1, hT₂le.1.symm, block_split_card]
  obtain ⟨hexL, hmonoL⟩ := tauLeft_erase_of_isSome h1
  obtain ⟨hexR, hmonoR⟩ := tauRight_erase_of_isSome h2
  have hsplit_er : ∀ x ∈ S, (∃ u ∈ T₁, x ∈ blockL n l ∧
        tauLeft P.A (S.erase x ∩ blockL n l) = some (T₁.erase u) ∧
        tauRight P.B (S.erase x ∩ blockR n l) = some T₂ ∧
        T₁.erase u ∪ T₂ = (T₁ ∪ T₂).erase u) ∨
      (∃ u ∈ T₂, x ∈ blockR n l ∧
        tauLeft P.A (S.erase x ∩ blockL n l) = some T₁ ∧
        tauRight P.B (S.erase x ∩ blockR n l) = some (T₂.erase u) ∧
        T₁ ∪ T₂.erase u = (T₁ ∪ T₂).erase u) := by
    intro x hx
    by_cases hxL : x ∈ blockL n l
    · left
      have hxR : x ∉ blockR n l := fun h => lt_irrefl x (blockL_lt_blockR hxL h)
      obtain ⟨u, huT₁, hueq⟩ := hexL x (Finset.mem_inter.mpr ⟨hx, hxL⟩)
      have huT₂ : u ∉ T₂ := Finset.disjoint_left.mp hdisj huT₁
      refine ⟨u, huT₁, hxL, ?_, ?_, ?_⟩
      · rw [(inter_block_erase S x).1, if_pos hxL]; exact hueq
      · rw [(inter_block_erase S x).2, if_neg hxR]; exact h2
      · ext z; simp only [Finset.mem_union, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, Or.inl h2⟩) (fun h2 => ⟨fun h => huT₂ (h ▸ h2), Or.inr h2⟩),
               fun ⟨h1, h2⟩ => h2.elim (fun h => Or.inl ⟨h1, h⟩) Or.inr⟩
    · right
      have hxR : x ∈ blockR n l := by
        simp only [blockL, blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hxL ⊢; omega
      obtain ⟨u, huT₂, hueq⟩ := hexR x (Finset.mem_inter.mpr ⟨hx, hxR⟩)
      have huT₁ : u ∉ T₁ := Finset.disjoint_right.mp hdisj huT₂
      refine ⟨u, huT₂, hxR, ?_, ?_, ?_⟩
      · rw [(inter_block_erase S x).1, if_neg hxL]; exact h1
      · rw [(inter_block_erase S x).2, if_pos hxR]; exact hueq
      · ext z; simp only [Finset.mem_union, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun h2 => ⟨fun h => huT₁ (h ▸ h2), Or.inl h2⟩) (fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩),
               fun ⟨h1, h2⟩ => h2.elim Or.inl (fun h => Or.inr ⟨h1, h⟩)⟩
  refine ⟨hsub, hcard, ?_, ?_⟩
  · intro x hx
    rcases hsplit_er x hx with ⟨u, hu, _, hL, hR, hU⟩ | ⟨u, hu, _, hL, hR, hU⟩
    · exact ⟨u, Finset.mem_union_left _ hu, T₁.erase u, T₂, hL, hR, hU⟩
    · exact ⟨u, Finset.mem_union_right _ hu, T₁, T₂.erase u, hL, hR, hU⟩
  · intro x hx y hy hxy u hu v hv U₁ U₂ V₁ V₂ hLx hRx hUx hLy hRy hVy
    have her_inj : ∀ {a b : Fin n}, a ∈ T₁ ∪ T₂ → b ∈ T₁ ∪ T₂ →
        (T₁ ∪ T₂).erase a = (T₁ ∪ T₂).erase b → a = b := by
      intro a b ha hb heq
      by_contra hne
      have : a ∈ (T₁ ∪ T₂).erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
      rw [← heq] at this
      exact Finset.notMem_erase a _ this
    rcases hsplit_er x hx with ⟨u', hu', hxL, hLx', hRx', hUx'⟩ | ⟨u', hu', hxR, hLx', hRx', hUx'⟩
    · have hu_eq : u = u' := by
        have h1' : U₁ = T₁.erase u' := Option.some.inj (hLx.symm.trans hLx')
        have h2' : U₂ = T₂ := Option.some.inj (hRx.symm.trans hRx')
        subst h1' h2'
        exact her_inj hu (Finset.mem_union_left _ hu') (hUx.symm.trans hUx')
      subst hu_eq
      rcases hsplit_er y hy with ⟨v', hv', hyL, hLy', hRy', hVy'⟩ | ⟨v', hv', hyR, hLy', hRy', hVy'⟩
      · have hv_eq : v = v' := by
          have h1' : V₁ = T₁.erase v' := Option.some.inj (hLy.symm.trans hLy')
          have h2' : V₂ = T₂ := Option.some.inj (hRy.symm.trans hRy')
          subst h1' h2'
          exact her_inj hv (Finset.mem_union_left _ hv') (hVy.symm.trans hVy')
        subst hv_eq
        rw [(inter_block_erase S x).1, if_pos hxL] at hLx'
        rw [(inter_block_erase S y).1, if_pos hyL] at hLy'
        exact hmonoL x (Finset.mem_inter.mpr ⟨hx, hxL⟩) y (Finset.mem_inter.mpr ⟨hy, hyL⟩) hxy u hu' v hv' hLx' hLy'
      · have hv_eq : v = v' := by
          have h1' : V₁ = T₁ := Option.some.inj (hLy.symm.trans hLy')
          have h2' : V₂ = T₂.erase v' := Option.some.inj (hRy.symm.trans hRy')
          subst h1' h2'
          exact her_inj hv (Finset.mem_union_right _ hv') (hVy.symm.trans hVy')
        subst hv_eq
        exact le_of_lt (P.hlt u (hT₁sub hu') v (hT₂sub hv'))
    · have hu_eq : u = u' := by
        have h1' : U₁ = T₁ := Option.some.inj (hLx.symm.trans hLx')
        have h2' : U₂ = T₂.erase u' := Option.some.inj (hRx.symm.trans hRx')
        subst h1' h2'
        exact her_inj hu (Finset.mem_union_right _ hu') (hUx.symm.trans hUx')
      subst hu_eq
      rcases hsplit_er y hy with ⟨_, _, hyL, _, _, _⟩ | ⟨v', hv', hyR, hLy', hRy', hVy'⟩
      · exact absurd (blockL_lt_blockR hyL hxR) (not_lt_of_gt hxy)
      · have hv_eq : v = v' := by
          have h1' : V₁ = T₁ := Option.some.inj (hLy.symm.trans hLy')
          have h2' : V₂ = T₂.erase v' := Option.some.inj (hRy.symm.trans hRy')
          subst h1' h2'
          exact her_inj hv (Finset.mem_union_right _ hv') (hVy.symm.trans hVy')
        subst hv_eq
        rw [(inter_block_erase S x).2, if_pos hxR] at hRx'
        rw [(inter_block_erase S y).2, if_pos hyR] at hRy'
        exact hmonoR x (Finset.mem_inter.mpr ⟨hx, hxR⟩) y (Finset.mem_inter.mpr ⟨hy, hyR⟩) hxy u hu' v hv' hRx' hRy'

/-- Step 2 (for `yFam`): `yFam l P` is a `PacketEdge k (WFam l P)`-down-set. -/
lemma yFam_downSet_WFam {n k l : ℕ} (P : LocalPair n k) :
    ∀ U V, PacketEdge k (WFam l P) U V → V ∈ yFam l P → U ∈ yFam l P := by
  classical
  intro U V ⟨H, hHc, i, hi, j, hj, hij, hdir⟩ hVy
  have hci : (H.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi, hHc]; omega
  have hcj : (H.erase j).card = k + 1 := by rw [Finset.card_erase_of_mem hj, hHc]; omega
  have hWmem : H ∈ WFam l P ↔
      match tauLeft P.A (H ∩ blockL n l), tauRight P.B (H ∩ blockR n l) with
      | some T₁, some T₂ => P.isLocalPos (T₁ ∪ T₂)
      | none, _ => 2 ≤ (H ∩ blockL n l).card
      | some _, none => False := by
    simp [WFam, hHc]
  have hymem : ∀ S : Finset (Fin n), S.card = k + 1 →
      (S ∈ yFam l P ↔ ∀ T₁ T₂, tauLeft P.A (S ∩ blockL n l) = some T₁ →
        tauRight P.B (S ∩ blockR n l) = some T₂ → P.inYLocal (T₁ ∪ T₂)) := by
    intro S hSc; simp [yFam, hSc]
  cases hL : tauLeft P.A (H ∩ blockL n l) with
  | some T₁ =>
    cases hR : tauRight P.B (H ∩ blockR n l) with
    | some T₂ =>
      -- Both defined! Transfer via trail_union_erase_L + P.local_Y_packet_dir!
      obtain ⟨hTsub, hTcard, hex, hmono⟩ := trail_union_erase_L hL hR
      obtain ⟨u, hu, U₁, U₂, hLi, hRi, hUi⟩ := hex i hi
      obtain ⟨v, hv, V₁, V₂, hLj, hRj, hVj⟩ := hex j hj
      have huv : u ≤ v := hmono i hi j hj hij u hu v hv U₁ U₂ V₁ V₂ hLi hRi hUi hLj hRj hVj
      have hdir_loc := P.local_Y_packet_dir hTsub (hTcard.trans hHc)
      rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
      · rw [hWmem, hL, hR] at hHW
        rw [hymem _ hcj]; rw [hymem _ hci] at hVy
        intro A₁ A₂ hA₁ hA₂
        have he1 : A₁ = V₁ := Option.some.inj (hA₁.symm.trans hLj)
        have he2 : A₂ = V₂ := Option.some.inj (hA₂.symm.trans hRj)
        subst he1 he2; rw [hVj]
        have hYi : P.inYLocal ((T₁ ∪ T₂).erase u) := hUi ▸ hVy U₁ U₂ hLi hRi
        rcases eq_or_lt_of_le huv with rfl | hlt
        · exact hYi
        · exact hdir_loc.1 hHW u hu v hv hlt hYi
      · rw [hWmem, hL, hR] at hHW
        rw [hymem _ hci]; rw [hymem _ hcj] at hVy
        intro A₁ A₂ hA₁ hA₂
        have he1 : A₁ = U₁ := Option.some.inj (hA₁.symm.trans hLi)
        have he2 : A₂ = U₂ := Option.some.inj (hA₂.symm.trans hRi)
        subst he1 he2; rw [hUi]
        have hYj : P.inYLocal ((T₁ ∪ T₂).erase v) := hVj ▸ hVy V₁ V₂ hLj hRj
        rcases eq_or_lt_of_le huv with rfl | hlt
        · exact hYj
        · exact hdir_loc.2 hHW u hu v hv hlt hYj
    | none =>
      -- tauLeft = some T₁, tauRight = none ⇒ H ∉ WFam!
      rcases hdir with ⟨hHW, _, _⟩ | ⟨_, rfl, rfl⟩
      · rw [hWmem, hL, hR] at hHW; exact False.elim hHW
      · -- A = H.erase i, B = H.erase j, i < j!
        rw [hymem _ hci]; rw [hymem _ hcj] at hVy
        intro A₁ A₂ hA₁ hA₂
        -- Since tauRight B (H.erase i ∩ R) = some A₂ while tauRight B (H ∩ R) = none:
        -- i MUST be in R! (Otherwise H.erase i ∩ R = H ∩ R ⇒ none!)
        have hiR : i ∈ blockR n l := by
          by_contra hnot
          rw [(inter_block_erase H i).2, if_neg hnot, hR] at hA₂; simp at hA₂
        have hjR : j ∈ blockR n l := by
          simp only [blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hiR ⊢
          have : i.val < j.val := hij; omega
        have hiL : i ∉ blockL n l := fun h => lt_irrefl i (blockL_lt_blockR h hiR)
        have hjL : j ∉ blockL n l := fun h => lt_irrefl j (blockL_lt_blockR h hjR)
        rw [(inter_block_erase H i).2, if_pos hiR] at hA₂
        rw [(inter_block_erase H i).1, if_neg hiL] at hA₁
        obtain ⟨hup, huniq⟩ := tauRight_repair_of_none hR
        have hjSome : (tauRight P.B ((H ∩ blockR n l).erase j)).isSome :=
          hup i (Finset.mem_inter.mpr ⟨hi, hiR⟩) j (Finset.mem_inter.mpr ⟨hj, hjR⟩) hij (by rw [hA₂]; rfl)
        obtain ⟨B₂, hB₂⟩ := Option.isSome_iff_exists.mp hjSome
        have hEq2 : A₂ = B₂ := huniq i (Finset.mem_inter.mpr ⟨hi, hiR⟩) j (Finset.mem_inter.mpr ⟨hj, hjR⟩) A₂ B₂ hA₂ hB₂
        have hEq1 : A₁ = T₁ := Option.some.inj (hA₁.symm.trans hL)
        subst hEq1 hEq2
        exact hVy A₁ A₂ (by rw [(inter_block_erase H j).1, if_neg hjL]; exact hL)
          (by rw [(inter_block_erase H j).2, if_pos hjR]; exact hB₂)
  | none =>
    -- tauLeft = none!
    rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
    · -- H ∈ WFam (2 ≤ |H ∩ L|), A = H.erase j, B = H.erase i, i < j!
      rw [hymem _ hcj]; rw [hymem _ hci] at hVy
      intro A₁ A₂ hA₁ hA₂
      have hjL : j ∈ blockL n l := by
        by_contra hnot
        rw [(inter_block_erase H j).1, if_neg hnot, hL] at hA₁; simp at hA₁
      have hiL : i ∈ blockL n l := by
        simp only [blockL, Finset.mem_filter, Finset.mem_univ, true_and] at hjL ⊢
        have : i.val < j.val := hij; omega
      have hiR : i ∉ blockR n l := fun h => lt_irrefl i (blockL_lt_blockR hiL h)
      have hjR : j ∉ blockR n l := fun h => lt_irrefl j (blockL_lt_blockR hjL h)
      rw [(inter_block_erase H j).1, if_pos hjL] at hA₁
      rw [(inter_block_erase H j).2, if_neg hjR] at hA₂
      obtain ⟨hdown, huniq⟩ := tauLeft_repair_of_none hL
      have hiSome : (tauLeft P.A ((H ∩ blockL n l).erase i)).isSome :=
        hdown i (Finset.mem_inter.mpr ⟨hi, hiL⟩) j (Finset.mem_inter.mpr ⟨hj, hjL⟩) hij (by rw [hA₁]; rfl)
      obtain ⟨B₁, hB₁⟩ := Option.isSome_iff_exists.mp hiSome
      have hEq1 : A₁ = B₁ := huniq j (Finset.mem_inter.mpr ⟨hj, hjL⟩) i (Finset.mem_inter.mpr ⟨hi, hiL⟩) A₁ B₁ hA₁ hB₁
      subst hEq1
      exact hVy A₁ A₂ (by rw [(inter_block_erase H i).1, if_pos hiL]; exact hB₁)
        (by rw [(inter_block_erase H i).2, if_neg hiR]; exact hA₂)
    · -- H ∉ WFam (|H ∩ L| ≤ 1), A = H.erase i, B = H.erase j
      -- Show EVERY facet H.erase i belongs to yFam!
      rw [hWmem, hL] at hHW
      rw [hymem _ hci]
      intro A₁ A₂ hA₁ hA₂
      have hiL : i ∈ blockL n l := by
        by_contra hnot
        rw [(inter_block_erase H i).1, if_neg hnot, hL] at hA₁; simp at hA₁
      -- Since |H ∩ L| ≤ 1 and i ∈ H ∩ L, (H.erase i) ∩ L = ∅, so A₁ = ∅!
      have hHL1 : (H ∩ blockL n l).card = 1 := by
        have hpos : 1 ≤ (H ∩ blockL n l).card := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, hiL⟩⟩
        omega
      have herL : H.erase i ∩ blockL n l = ∅ := by
        rw [← Finset.card_eq_zero, (inter_block_erase H i).1, if_pos hiL,
            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi, hiL⟩), hHL1]
      rw [herL] at hA₁
      have hA₁e : A₁ = ∅ := Option.some.inj (hA₁.symm.trans (tauLeft_of_subset (Finset.empty_subset P.A)))
      subst hA₁e
      rw [Finset.empty_union]
      obtain ⟨hA₂sub, _⟩ := tauRight_spec hA₂
      have hdisj : Disjoint A₂ P.A := Disjoint.mono_left hA₂sub P.disj.symm
      exact ⟨fun hAL => by
        obtain ⟨u, hu⟩ := hAL.1
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2,
        fun hBL => by
        obtain ⟨u, hu⟩ := hBL.1
        exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2⟩

lemma yFam_consistent {n k l : ℕ} (P : LocalPair n k) : IsConsistent n k (yFam l P) := by
  classical
  apply isConsistent_of_downSet (W := WFam l P)
  · intro F hF; exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hF).1).2
  · exact yFam_downSet_WFam P

/-- Step 2 (for `zFam`): `zFam k l P.A` is a `PacketEdge k (WFam l P)`-down-set! -/
lemma zFam_downSet_WFam {n k l : ℕ} (P : LocalPair n k) :
    ∀ U V, PacketEdge k (WFam l P) U V → V ∈ zFam k l P.A → U ∈ zFam k l P.A := by
  classical
  intro U V ⟨H, hHc, i, hi, j, hj, hij, hdir⟩ hVz
  have hk3 := P.hk
  have hsplit := block_split_card (l := l) H
  have hWmem : H ∈ WFam l P ↔
      match tauLeft P.A (H ∩ blockL n l), tauRight P.B (H ∩ blockR n l) with
      | some T₁, some T₂ => P.isLocalPos (T₁ ∪ T₂)
      | none, _ => 2 ≤ (H ∩ blockL n l).card
      | some _, none => False := by
    simp [WFam, hHc]
  have hW_of_L : (H ∩ blockL n l).card = k + 2 → H ∈ WFam l P := by
    intro hHL
    rw [hWmem]
    have hnone : tauLeft P.A (H ∩ blockL n l) = none := by
      by_contra hne
      obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨hTsub, hTle, _⟩ := tauLeft_spec hT
      have := Finset.card_le_card hTsub
      rw [hTle.1, hHL, P.hAc] at this; omega
    rw [hnone]; omega
  have hW_not_of_R : (H ∩ blockR n l).card = k + 2 → H ∉ WFam l P := by
    intro hHR
    rw [hWmem]
    have hHL0 : H ∩ blockL n l = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hHL0, tauLeft_of_subset (Finset.empty_subset P.A)]
    have hnone : tauRight P.B (H ∩ blockR n l) = none := by
      by_contra hne
      obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨hTsub, hTle⟩ := tauRight_spec hT
      have := Finset.card_le_card hTsub
      rw [← hTle.1, hHR, P.hBc] at this; omega
    rw [hnone]; exact id
  have hW_not_of_L1 : (H ∩ blockL n l).card = 1 → H ∉ WFam l P := by
    intro hHL1
    rw [hWmem]
    cases hL : tauLeft P.A (H ∩ blockL n l) with
    | none => omega
    | some T₁ =>
      cases hR : tauRight P.B (H ∩ blockR n l) with
      | none => exact id
      | some T₂ =>
        obtain ⟨hT₁sub, hT₁le, _⟩ := tauLeft_spec hL
        obtain ⟨hT₂sub, _⟩ := tauRight_spec hR
        have hdisj : Disjoint T₂ P.A := Disjoint.mono_left hT₂sub P.disj.symm
        have hinter : (T₁ ∪ T₂) ∩ P.A = T₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxA⟩ => hx.resolve_right (fun hx₂ => Finset.disjoint_left.mp hdisj hx₂ hxA),
                 fun hx₁ => ⟨Or.inl hx₁, hT₁sub hx₁⟩⟩
        have hcard1 : ((T₁ ∪ T₂) ∩ P.A).card = 1 := by rw [hinter, hT₁le.1, hHL1]
        rintro (⟨h2, _, _, _⟩ | ⟨hfull, _, _⟩) <;> omega
  rcases Finset.mem_union.mp hVz with hVL | hVR
  · -- V ∈ L.powersetCard (k + 1) ∧ ¬ coordLE P.A V!
    have hV1 := Finset.mem_filter.mp hVL
    have hV2 := Finset.mem_powersetCard.mp hV1.1
    rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
    · -- H ∈ WFam, U = H.erase j, V = H.erase i, i < j!
      have hjL : j ∈ blockL n l := hV2.1 (Finset.mem_erase.mpr ⟨ne_of_gt hij, hj⟩)
      have hiL : i ∈ blockL n l := by
        simp only [blockL, Finset.mem_filter, Finset.mem_univ, true_and] at hjL ⊢
        have : i.val < j.val := hij; omega
      have hHL : H ⊆ blockL n l := fun x hx => by
        by_cases hxi : x = i; exact hxi ▸ hiL; exact hV2.1 (Finset.mem_erase.mpr ⟨hxi, hx⟩)
      have hle : coordLE (H.erase j) (H.erase i) := (coordLE_erase_iff hi hj).mpr (le_of_lt hij)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans (Finset.erase_subset _ _) hHL, hle.1.trans hV2.2⟩,
         fun hAU => hV1.2 (coordLE_trans hAU hle)⟩)
    · -- H ∉ WFam, U = H.erase i, V = H.erase j (⊆ L)!
      -- Then H ∩ L has ≥ k + 1 elements!
      -- If |H ∩ L| = k + 2 then H ∈ WFam (contradiction)!
      -- If |H ∩ L| = k + 1 then H ∩ L = H.erase j = V, and ¬ coordLE P.A V ⇒ tauLeft P.A (H ∩ L) = none!
      -- Since |H ∩ L| = k + 1 ≥ 2, H ∈ WFam (contradiction)!
      exfalso
      have hsubL : H.erase j ⊆ H ∩ blockL n l := fun x hx =>
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, hV2.1 hx⟩
      have hcard_ge : k + 1 ≤ (H ∩ blockL n l).card := by
        have := Finset.card_le_card hsubL; rwa [hV2.2] at this
      by_cases hjL : j ∈ blockL n l
      · have hHL : H ∩ blockL n l = H := by
          ext x; simp only [Finset.mem_inter, and_iff_left_iff_imp]; intro hx
          by_cases hxj : x = j; exact hxj ▸ hjL; exact hV2.1 (Finset.mem_erase.mpr ⟨hxj, hx⟩)
        exact hHW (hW_of_L (by rw [hHL, hHc]))
      · have hHL_eq : H ∩ blockL n l = H.erase j := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hxH, hxL⟩ => ⟨fun h => hjL (h ▸ hxL), hxH⟩, fun ⟨hxj, hxH⟩ => ⟨hxH, hV2.1 (Finset.mem_erase.mpr ⟨hxj, hxH⟩)⟩⟩
        have hnone : tauLeft P.A (H ∩ blockL n l) = none := by
          by_contra hne
          obtain ⟨T, hT⟩ := Option.ne_none_iff_exists'.mp hne
          obtain ⟨hTsub, hTle, _⟩ := tauLeft_spec hT
          have hTeq : T = P.A := Finset.eq_of_subset_of_card_le hTsub (by rw [hTle.1, hHL_eq, hV2.2, P.hAc])
          rw [hTeq, hHL_eq] at hTle
          exact hV1.2 hTle
        exact hHW (hWmem.mpr (by rw [hnone]; omega))
  · -- V ∈ R.powersetCard (k + 1)!
    have hV2 := Finset.mem_powersetCard.mp hVR
    rcases hdir with ⟨hHW, rfl, rfl⟩ | ⟨hHW, rfl, rfl⟩
    · -- H ∈ WFam, U = H.erase j, V = H.erase i (⊆ R)!
      -- Then |H ∩ R| ≥ k + 1, so |H ∩ L| ≤ 1!
      -- If |H ∩ L| = 0 then H ∉ WFam (contradiction)!
      -- If |H ∩ L| = 1 then H ∉ WFam (contradiction)!
      exfalso
      have hsubR : H.erase i ⊆ H ∩ blockR n l := fun x hx =>
        Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, hV2.1 hx⟩
      have hR_ge : k + 1 ≤ (H ∩ blockR n l).card := by
        have := Finset.card_le_card hsubR; rwa [hV2.2] at this
      by_cases hL0 : (H ∩ blockL n l).card = 0
      · exact hW_not_of_R (by omega) hHW
      · exact hW_not_of_L1 (by omega) hHW
    · -- H ∉ WFam, U = H.erase i, V = H.erase j (⊆ R), i < j!
      -- Since i ∈ H.erase j ⊆ R and i < j, j ∈ R too, so H ⊆ R, hence H.erase i ∈ R.powersetCard (k + 1)!
      have hiR : i ∈ blockR n l := hV2.1 (Finset.mem_erase.mpr ⟨ne_of_lt hij, hi⟩)
      have hjR : j ∈ blockR n l := by
        simp only [blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hiR ⊢
        have : i.val < j.val := hij; omega
      have hHR : H ⊆ blockR n l := fun x hx => by
        by_cases hxj : x = j; exact hxj ▸ hjR; exact hV2.1 (Finset.mem_erase.mpr ⟨hxj, hx⟩)
      exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
        ⟨Finset.Subset.trans (Finset.erase_subset _ _) hHR, by rw [Finset.card_erase_of_mem hi, hHc]; omega⟩)

/-- Step 3 of `lem:cross`: `WFam l P` is a consistent `(k + 2)`-family! -/
lemma WFam_consistent {n k l : ℕ} (P : LocalPair n k) :
    IsConsistent n (k + 1) (WFam l P) := by
  classical
  refine ⟨fun H hH => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hH).1).2, fun K hKc => ?_⟩
  have hk3 := P.hk
  have hWmem : ∀ H : Finset (Fin n), H.card = k + 2 →
      (H ∈ WFam l P ↔
        match tauLeft P.A (H ∩ blockL n l), tauRight P.B (H ∩ blockR n l) with
        | some T₁, some T₂ => P.isLocalPos (T₁ ∪ T₂)
        | none, _ => 2 ≤ (H ∩ blockL n l).card
        | some _, none => False) := fun H hHc => by simp [WFam, hHc]
  have hW_not_of_L1 : ∀ H : Finset (Fin n), H.card = k + 2 → (H ∩ blockL n l).card ≤ 1 → H ∉ WFam l P := by
    intro H hHc hle
    rw [hWmem H hHc]
    cases hL : tauLeft P.A (H ∩ blockL n l) with
    | none => omega
    | some T₁ =>
      cases hR : tauRight P.B (H ∩ blockR n l) with
      | none => exact id
      | some T₂ =>
        obtain ⟨hT₁sub, hT₁le, _⟩ := tauLeft_spec hL
        obtain ⟨hT₂sub, _⟩ := tauRight_spec hR
        have hdisj : Disjoint T₂ P.A := Disjoint.mono_left hT₂sub P.disj.symm
        have hinter : (T₁ ∪ T₂) ∩ P.A = T₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxA⟩ => hx.resolve_right (fun hx₂ => Finset.disjoint_left.mp hdisj hx₂ hxA),
                 fun hx₁ => ⟨Or.inl hx₁, hT₁sub hx₁⟩⟩
        have hc : ((T₁ ∪ T₂) ∩ P.A).card ≤ 1 := by rw [hinter, hT₁le.1]; exact hle
        rintro (⟨h2, _, _, _⟩ | ⟨hfull, _, _⟩) <;> omega
  cases hL : tauLeft P.A (K ∩ blockL n l) with
  | some T₁ =>
    cases hR : tauRight P.B (K ∩ blockR n l) with
    | some T₂ =>
      -- Case 1: Both trails defined on K!
      obtain ⟨hTsub, hTcard, hex, hmono⟩ := trail_union_erase_L hL hR
      rcases P.local_pos_consistent hTsub (hTcard.trans hKc) with hPosL | hPosR
      · left
        intro i hi j hj hij hiW
        have hci : (K.erase i).card = k + 2 := by rw [Finset.card_erase_of_mem hi, hKc]; omega
        have hcj : (K.erase j).card = k + 2 := by rw [Finset.card_erase_of_mem hj, hKc]; omega
        obtain ⟨u, hu, U₁, U₂, hLi, hRi, hUi⟩ := hex i hi
        obtain ⟨v, hv, V₁, V₂, hLj, hRj, hVj⟩ := hex j hj
        have huv := hmono i hi j hj hij u hu v hv U₁ U₂ V₁ V₂ hLi hRi hUi hLj hRj hVj
        rw [hWmem _ hci, hLi, hRi] at hiW; dsimp only at hiW; rw [hUi] at hiW
        rw [hWmem _ hcj, hLj, hRj]; dsimp only; rw [hVj]
        rcases eq_or_lt_of_le huv with rfl | hlt
        · exact hiW
        · exact hPosL u hu v hv hlt hiW
      · right
        intro i hi j hj hij hjW
        have hci : (K.erase i).card = k + 2 := by rw [Finset.card_erase_of_mem hi, hKc]; omega
        have hcj : (K.erase j).card = k + 2 := by rw [Finset.card_erase_of_mem hj, hKc]; omega
        obtain ⟨u, hu, U₁, U₂, hLi, hRi, hUi⟩ := hex i hi
        obtain ⟨v, hv, V₁, V₂, hLj, hRj, hVj⟩ := hex j hj
        have huv := hmono i hi j hj hij u hu v hv U₁ U₂ V₁ V₂ hLi hRi hUi hLj hRj hVj
        rw [hWmem _ hcj, hLj, hRj] at hjW; dsimp only at hjW; rw [hVj] at hjW
        rw [hWmem _ hci, hLi, hRi]; dsimp only; rw [hUi]
        rcases eq_or_lt_of_le huv with rfl | hlt
        · exact hjW
        · exact hPosR u hu v hv hlt hjW
    | none =>
      -- Case 2: tauLeft defined, tauRight undefined on K!
      -- Show LEFT branch (`i < j → K.erase i ∈ W → K.erase j ∈ W`) ALWAYS holds!
      left
      intro i hi j hj hij hiW
      have hci : (K.erase i).card = k + 2 := by rw [Finset.card_erase_of_mem hi, hKc]; omega
      have hcj : (K.erase j).card = k + 2 := by rw [Finset.card_erase_of_mem hj, hKc]; omega
      -- Since K.erase i ∈ W, tauRight on K.erase i MUST be some T₂' (and tauLeft is some)!
      -- Wait: if i ∈ L, then K.erase i ∩ R = K ∩ R ⇒ tauRight = none, and tauLeft on K.erase i is some (subset of K ∩ L), so K.erase i ∉ W!
      have hiR : i ∈ blockR n l := by
        by_contra hnot
        have hiL : i ∈ blockL n l := by
          simp only [blockL, blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢; omega
        obtain ⟨u, _, hLi⟩ := (tauLeft_erase_of_isSome hL).1 i (Finset.mem_inter.mpr ⟨hi, hiL⟩)
        rw [hWmem _ hci, (inter_block_erase K i).1, if_pos hiL, hLi,
            (inter_block_erase K i).2, if_neg hnot, hR] at hiW
        exact hiW
      have hjR : j ∈ blockR n l := by
        simp only [blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hiR ⊢
        have : i.val < j.val := hij; omega
      have hiL : i ∉ blockL n l := fun h => lt_irrefl i (blockL_lt_blockR h hiR)
      have hjL : j ∉ blockL n l := fun h => lt_irrefl j (blockL_lt_blockR h hjR)
      rw [hWmem _ hci, (inter_block_erase K i).1, if_neg hiL, hL,
          (inter_block_erase K i).2, if_pos hiR] at hiW
      cases hRi : tauRight P.B ((K ∩ blockR n l).erase i) with
      | none => rw [hRi] at hiW; exact False.elim hiW
      | some T₂ =>
        rw [hRi] at hiW
        obtain ⟨hup, huniq⟩ := tauRight_repair_of_none hR
        have hjSome : (tauRight P.B ((K ∩ blockR n l).erase j)).isSome :=
          hup i (Finset.mem_inter.mpr ⟨hi, hiR⟩) j (Finset.mem_inter.mpr ⟨hj, hjR⟩) hij (by rw [hRi]; rfl)
        obtain ⟨T₂', hRj⟩ := Option.isSome_iff_exists.mp hjSome
        have hEq : T₂ = T₂' := huniq i (Finset.mem_inter.mpr ⟨hi, hiR⟩) j (Finset.mem_inter.mpr ⟨hj, hjR⟩) T₂ T₂' hRi hRj
        rw [hWmem _ hcj, (inter_block_erase K j).1, if_neg hjL, hL,
            (inter_block_erase K j).2, if_pos hjR, hRj, ← hEq]
        exact hiW
  | none =>
    -- Case 3: tauLeft undefined on K!
    -- Show LEFT branch (`i < j → K.erase i ∈ W → K.erase j ∈ W`) ALWAYS holds!
    left
    intro i hi j hj hij hiW
    have hci : (K.erase i).card = k + 2 := by rw [Finset.card_erase_of_mem hi, hKc]; omega
    have hcj : (K.erase j).card = k + 2 := by rw [Finset.card_erase_of_mem hj, hKc]; omega
    by_cases hs3 : 3 ≤ (K ∩ blockL n l).card
    · -- s ≥ 3: every non-repairing facet has ≥ 2 in L (hence ∈ W)!
      -- So if K.erase j is non-repairing, done!
      -- If K.erase j IS repairing (some T₁'), then j ∈ L, so i < j implies i ∈ L, so K.erase i is ALSO repairing with SAME T₁' and same R-part, so K.erase j ∈ W ↔ K.erase i ∈ W!
      rw [hWmem _ hcj]
      cases hLj : tauLeft P.A (K.erase j ∩ blockL n l) with
      | none =>
        have : (K.erase j ∩ blockL n l).card ≥ (K ∩ blockL n l).card - 1 := by
          rw [(inter_block_erase K j).1]
          split_ifs with hjL
          · rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hj, hjL⟩)]
          · omega
        omega
      | some T₁' =>
        have hjL : j ∈ blockL n l := by
          by_contra hnot
          rw [(inter_block_erase K j).1, if_neg hnot, hL] at hLj; simp at hLj
        have hiL : i ∈ blockL n l := by
          simp only [blockL, Finset.mem_filter, Finset.mem_univ, true_and] at hjL ⊢
          have : i.val < j.val := hij; omega
        have hiR : i ∉ blockR n l := fun h => lt_irrefl i (blockL_lt_blockR hiL h)
        have hjR : j ∉ blockR n l := fun h => lt_irrefl j (blockL_lt_blockR hjL h)
        rw [(inter_block_erase K j).1, if_pos hjL] at hLj
        obtain ⟨hdown, huniq⟩ := tauLeft_repair_of_none hL
        have hiSome : (tauLeft P.A ((K ∩ blockL n l).erase i)).isSome :=
          hdown i (Finset.mem_inter.mpr ⟨hi, hiL⟩) j (Finset.mem_inter.mpr ⟨hj, hjL⟩) hij (by rw [hLj]; rfl)
        obtain ⟨T₁, hLi⟩ := Option.isSome_iff_exists.mp hiSome
        have hEq : T₁ = T₁' := huniq i (Finset.mem_inter.mpr ⟨hi, hiL⟩) j (Finset.mem_inter.mpr ⟨hj, hjL⟩) T₁ T₁' hLi hLj
        rw [hWmem _ hci, (inter_block_erase K i).1, if_pos hiL, hLi,
            (inter_block_erase K i).2, if_neg hiR] at hiW
        rw [(inter_block_erase K j).2, if_neg hjR, ← hEq]
        cases hRK : tauRight P.B (K ∩ blockR n l) with
        | none => rw [hRK] at hiW; exact False.elim hiW
        | some T₂ => rw [hRK] at hiW; exact hiW
    · -- s ≤ 2!
      by_cases hs2 : (K ∩ blockL n l).card = 2
      · -- s = 2: deleting L gives 1 in L (∉ W); deleting R gives none & 2 in L (∈ W).
        -- Since K.erase i ∈ W, i MUST be in R, so j > i ⇒ j ∈ R ⇒ K.erase j ∈ W!
        have hiR : i ∈ blockR n l := by
          by_contra hnot
          have hiL : i ∈ blockL n l := by
            simp only [blockL, blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hnot ⊢; omega
          have hcard1 : (K.erase i ∩ blockL n l).card ≤ 1 := by
            rw [(inter_block_erase K i).1, if_pos hiL, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi, hiL⟩), hs2]
          exact hW_not_of_L1 (K.erase i) hci hcard1 hiW
        have hjR : j ∈ blockR n l := by
          simp only [blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hiR ⊢
          have : i.val < j.val := hij; omega
        have hjL : j ∉ blockL n l := fun h => lt_irrefl j (blockL_lt_blockR h hjR)
        rw [hWmem _ hcj, (inter_block_erase K j).1, if_neg hjL, hL, hs2]
      · -- s ≤ 1: EVERY facet has ≤ 1 in L, so K.erase i ∉ W (contradiction)!
        exfalso
        have hle1 : (K.erase i ∩ blockL n l).card ≤ 1 :=
          le_trans (Finset.card_le_card (Finset.inter_subset_inter_right (Finset.erase_subset i K))) (by omega)
        exact hW_not_of_L1 (K.erase i) hci hle1 hiW

/-- Left cross comparison: `¬ coordLE A C → flipOrder x_{CD} y_{AB}`. -/
lemma cross_left {n k l : ℕ} (hk : 3 ≤ k) {A B C D : Finset (Fin n)}
    (hA : A ∈ (blockL n l).powersetCard (k + 1)) (hB : B ∈ (blockR n l).powersetCard (k + 1))
    (hnot : ¬ coordLE A C) :
    flipOrder ⟨xFam k l C D, xFam_consistent (by omega) C D⟩
      ⟨yFam l (mkGlobalPair hk hA hB), yFam_consistent (mkGlobalPair hk hA hB)⟩ := by
  classical
  set P := mkGlobalPair hk hA hB
  have hxz := flipOrder_x_z (n := n) (k := k) (l := l) (by omega) (D := D) hnot
  have hzy : flipOrder ⟨zFam k l A, zFam_consistent (by omega) A⟩ ⟨yFam l P, yFam_consistent P⟩ := by
    apply flipOrder_of_downSet (WFam_consistent (l := l) P)
    · -- zFam k l A ⊆ yFam l P: every pure set belongs to yFam l P!
      intro F hF
      have hFc : F.card = k + 1 := by
        rcases Finset.mem_union.mp hF with hL | hR
        · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).2
        · exact (Finset.mem_powersetCard.mp hR).2
      simp only [yFam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hFc]
      intro T₁ T₂ h1 h2
      obtain ⟨hT₁sub, hT₁le, _⟩ := tauLeft_spec h1
      obtain ⟨hT₂sub, hT₂le⟩ := tauRight_spec h2
      rcases Finset.mem_union.mp hF with hL | hR
      · have hFL : F ⊆ blockL n l := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).1
        have hFR0 : F ∩ blockR n l = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hxF hxR; exact lt_irrefl x (blockL_lt_blockR (hFL hxF) hxR)
        have hT₂0 : T₂ = ∅ := Finset.card_eq_zero.mp (by rw [← hT₂le.1, hFR0, Finset.card_empty])
        subst hT₂0; rw [Finset.union_empty]
        have hdisj : Disjoint T₁ P.B := Disjoint.mono_left hT₁sub P.disj
        exact ⟨fun hAL => by obtain ⟨u, hu⟩ := hAL.2.1; exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2,
               fun hBL => by obtain ⟨u, hu⟩ := hBL.2.1; exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2⟩
      · have hFR : F ⊆ blockR n l := (Finset.mem_powersetCard.mp hR).1
        have hFL0 : F ∩ blockL n l = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hxF hxL; exact lt_irrefl x (blockL_lt_blockR hxL (hFR hxF))
        have hT₁0 : T₁ = ∅ := Finset.card_eq_zero.mp (by rw [hT₁le.1, hFL0, Finset.card_empty])
        subst hT₁0; rw [Finset.empty_union]
        have hdisj : Disjoint T₂ P.A := Disjoint.mono_left hT₂sub P.disj.symm
        exact ⟨fun hAL => by obtain ⟨u, hu⟩ := hAL.1; exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2,
               fun hBL => by obtain ⟨u, hu⟩ := hBL.1; exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hu).1 (Finset.mem_inter.mp hu).2⟩
    · exact zFam_downSet_WFam P
    · exact yFam_downSet_WFam P
  exact Relation.ReflTransGen.trans hxz hzy

/-- Right cross comparison via order-reversal symmetry: `¬ coordLE D B → flipOrder x_{CD} y_{AB}`. -/
lemma cross_right {n k l : ℕ} (hk : 3 ≤ k) (hl : l ≤ n) {A B C D : Finset (Fin n)}
    (hA : A ∈ (blockL n l).powersetCard (k + 1)) (hB : B ∈ (blockR n l).powersetCard (k + 1))
    (hnot : ¬ coordLE D B) :
    flipOrder ⟨xFam k l C D, xFam_consistent (by omega) C D⟩
      ⟨yFam l (mkGlobalPair hk hA hB), yFam_consistent (mkGlobalPair hk hA hB)⟩ := by
  classical
  have hB' : revSet B ∈ (blockL n (n - l)).powersetCard (k + 1) := by
    rw [Finset.mem_powersetCard, ← revSet_blockR hl, revSet_subset_iff, revSet_card]
    exact Finset.mem_powersetCard.mp hB
  have hA' : revSet A ∈ (blockR n (n - l)).powersetCard (k + 1) := by
    rw [Finset.mem_powersetCard, ← revSet_blockL hl, revSet_subset_iff, revSet_card]
    exact Finset.mem_powersetCard.mp hA
  have hnot' : ¬ coordLE (revSet B) (revSet D) := fun h => hnot (coordLE_revSet_iff.mp h)
  have hflip := cross_left hk hB' hA' (D := revSet C) hnot'
  have hrev := flipOrder_revConsistent hflip
  -- Show revConsistent of xFam (n - l) (revSet D) (revSet C) equals xFam l C D,
  -- and revConsistent of yFam (n - l) (mkGlobalPair hk hB' hA') equals yFam l (mkGlobalPair hk hA hB)!
  have hx_eq : revConsistent ⟨xFam k (n - l) (revSet D) (revSet C), xFam_consistent (by omega) _ _⟩ =
      ⟨xFam k l C D, xFam_consistent (by omega) C D⟩ := by
    apply Subtype.ext
    change revFam (xFam k (n - l) (revSet D) (revSet C)) = xFam k l C D
    ext F
    simp only [mem_revFam_iff, xFam, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
      ← revSet_blockR hl, ← revSet_blockL hl, revSet_subset_iff, revSet_card, coordLE_revSet_iff]
    tauto
  have hy_eq : revConsistent ⟨yFam (n - l) (mkGlobalPair hk hB' hA'), yFam_consistent _⟩ =
      ⟨yFam l (mkGlobalPair hk hA hB), yFam_consistent _⟩ := by
    apply Subtype.ext
    change revFam (yFam (n - l) (mkGlobalPair hk hB' hA')) = yFam l (mkGlobalPair hk hA hB)
    ext F
    simp only [mem_revFam_iff, yFam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, revSet_card]
    apply and_congr_right
    intro _
    have hP_rev : mkGlobalPair hk hB' hA' = (mkGlobalPair hk hA hB).revPair := rfl
    rw [hP_rev]
    have hinterL : revSet F ∩ blockL n (n - l) = revSet (F ∩ blockR n l) := by
      rw [← revSet_blockR hl]; ext x; simp [mem_revSet_iff]
    have hinterR : revSet F ∩ blockR n (n - l) = revSet (F ∩ blockL n l) := by
      rw [← revSet_blockL hl]; ext x; simp [mem_revSet_iff]
    rw [hinterL, hinterR]
    change (∀ T₁ T₂, tauLeft (revSet B) (revSet (F ∩ blockR n l)) = some T₁ →
        tauRight (revSet A) (revSet (F ∩ blockL n l)) = some T₂ →
        (mkGlobalPair hk hA hB).revPair.inYLocal (T₁ ∪ T₂)) ↔ _
    constructor
    · intro h T₁ T₂ h1 h2
      have h1' : tauLeft (revSet B) (revSet (F ∩ blockR n l)) = some (revSet T₂) :=
        tauRight_eq_some_iff.mp h2
      have h2' : tauRight (revSet A) (revSet (F ∩ blockL n l)) = some (revSet T₁) := by
        rw [tauRight_eq_some_iff, revSet_involutive, revSet_involutive, revSet_involutive]; exact h1
      have hY := h (revSet T₂) (revSet T₁) h1' h2'
      have hunion : revSet T₂ ∪ revSet T₁ = revSet (T₁ ∪ T₂) := by
        ext x; simp only [Finset.mem_union, mem_revSet_iff]; tauto
      rw [hunion, LocalPair.revPair_inYLocal_iff] at hY
      exact hY
    · intro h T₁ T₂ h1 h2
      have h2' : tauLeft A (F ∩ blockL n l) = some (revSet T₂) := by
        rw [tauRight_eq_some_iff, revSet_involutive, revSet_involutive] at h2; exact h2
      have h1' : tauRight B (F ∩ blockR n l) = some (revSet T₁) := by
        rw [tauRight_eq_some_iff, revSet_involutive]; exact h1
      have hY := h (revSet T₂) (revSet T₁) h2' h1'
      have hunion : T₁ ∪ T₂ = revSet (revSet T₂ ∪ revSet T₁) := by
        ext x; simp only [Finset.mem_union, mem_revSet_iff, revFin_involutive]; tauto
      rw [hunion, LocalPair.revPair_inYLocal_iff]
      exact hY
  rw [hx_eq, hy_eq] at hrev
  exact hrev

/-- Diagonal obstruction: `¬ flipOrder x_{AB} y_{AB}`. -/
lemma diag_no_flip {n k l : ℕ} (hk : 3 ≤ k) {A B : Finset (Fin n)}
    (hA : A ∈ (blockL n l).powersetCard (k + 1)) (hB : B ∈ (blockR n l).powersetCard (k + 1)) :
    ¬ flipOrder ⟨xFam k l A B, xFam_consistent (by omega) A B⟩
      ⟨yFam l (mkGlobalPair hk hA hB), yFam_consistent (mkGlobalPair hk hA hB)⟩ := by
  classical
  set P := mkGlobalPair hk hA hB
  apply P.no_flip_of_local_restriction
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, coordLE_refl A⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, coordLE_refl B⟩)
  · intro F _ _ hIA hIB hFX
    rcases Finset.mem_union.mp hFX with hFL | hFR
    · have hsubL := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hFL).1).1
      obtain ⟨b, hb⟩ := hIB
      have hbL : b ∈ blockL n l := hsubL (Finset.mem_inter.mp hb).1
      have hbR : b ∈ blockR n l := (Finset.mem_powersetCard.mp hB).1 (Finset.mem_inter.mp hb).2
      exact lt_irrefl b (blockL_lt_blockR hbL hbR)
    · have hsubR := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hFR).1).1
      obtain ⟨a, ha⟩ := hIA
      have haR : a ∈ blockR n l := hsubR (Finset.mem_inter.mp ha).1
      have haL : a ∈ blockL n l := (Finset.mem_powersetCard.mp hA).1 (Finset.mem_inter.mp ha).2
      exact lt_irrefl a (blockL_lt_blockR haL haR)
  · intro F hFsub hFc
    simp only [yFam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, hFc]
    have hFL_eq : F ∩ blockL n l = F ∩ P.A := by
      ext x; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hxF, hxL⟩
        refine ⟨hxF, (Finset.mem_union.mp (hFsub hxF)).resolve_right fun hxB =>
          lt_irrefl x (blockL_lt_blockR hxL ((Finset.mem_powersetCard.mp hB).1 hxB))⟩
      · rintro ⟨hxF, hxA⟩
        exact ⟨hxF, (Finset.mem_powersetCard.mp hA).1 hxA⟩
    have hFR_eq : F ∩ blockR n l = F ∩ P.B := by
      ext x; simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hxF, hxR⟩
        refine ⟨hxF, (Finset.mem_union.mp (hFsub hxF)).resolve_left fun hxA =>
          lt_irrefl x (blockL_lt_blockR ((Finset.mem_powersetCard.mp hA).1 hxA) hxR)⟩
      · rintro ⟨hxF, hxB⟩
        exact ⟨hxF, (Finset.mem_powersetCard.mp hB).1 hxB⟩
    have h1 : tauLeft P.A (F ∩ blockL n l) = some (F ∩ P.A) := by
      rw [hFL_eq]; exact tauLeft_of_subset Finset.inter_subset_right
    have h2 : tauRight P.B (F ∩ blockR n l) = some (F ∩ P.B) := by
      rw [hFR_eq]; exact tauRight_of_subset Finset.inter_subset_right
    have hunion : (F ∩ P.A) ∪ (F ∩ P.B) = F := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hFsub]
    constructor
    · intro h
      have := h (F ∩ P.A) (F ∩ P.B) h1 h2
      rwa [hunion] at this
    · intro hY T₁ T₂ hT₁ hT₂
      have e1 : T₁ = F ∩ P.A := Option.some.inj (hT₁.symm.trans h1)
      have e2 : T₂ = F ∩ P.B := Option.some.inj (hT₂.symm.trans h2)
      rw [e1, e2, hunion]
      exact hY

/-! ### Section 9: Part 2 Assembly (Delta antichain & Pigeonhole) -/

lemma sum_bounds_subset_Ico {n a b s : ℕ} (hab : a + s ≤ b) (hb : b ≤ n)
    {S : Finset (Fin n)} (hSc : S.card = s)
    (hS : ∀ x ∈ S, a ≤ x.val ∧ x.val < b) :
    (∑ i ∈ Finset.range s, (a + i)) ≤ (∑ x ∈ S, x.val) ∧
    (∑ x ∈ S, x.val) ≤ ∑ i ∈ Finset.range s, (b - s + i) := by
  let lo : Finset (Fin n) := (Finset.univ : Finset (Fin s)).image (fun i => ⟨a + i.val, by omega⟩)
  let hi : Finset (Fin n) := (Finset.univ : Finset (Fin s)).image (fun i => ⟨b - s + i.val, by omega⟩)
  have hlo_card : lo.card = s := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij; ext; have := congrArg Fin.val hij; dsimp at this; omega
  have hhi_card : hi.card = s := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij; ext; have := congrArg Fin.val hij; dsimp at this; omega
  have hlo_sum : (∑ x ∈ lo, x.val) = ∑ i ∈ Finset.range s, (a + i) := by
    rw [Finset.sum_image (fun i _ j _ hij => by ext; have := congrArg Fin.val hij; dsimp at this; omega)]
    rw [Fin.sum_univ_eq_sum_range (fun i => a + i) s]
  have hhi_sum : (∑ x ∈ hi, x.val) = ∑ i ∈ Finset.range s, (b - s + i) := by
    rw [Finset.sum_image (fun i _ j _ hij => by ext; have := congrArg Fin.val hij; dsimp at this; omega)]
    rw [Fin.sum_univ_eq_sum_range (fun i => b - s + i) s]
  have hlo_le : coordLE lo S := by
    refine ⟨hlo_card.trans hSc.symm, fun t => ?_⟩
    by_cases hta : t.val < a
    · have h0 : S.filter (· ≤ t) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hxt; have := (hS x hx).1; have : x.val ≤ t.val := hxt; omega
      rw [h0, Finset.card_empty]; exact Nat.zero_le _
    · by_cases hts : a + s ≤ t.val + 1
      · have hall : lo.filter (· ≤ t) = lo := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          change a + i.val ≤ t.val; omega
        rw [hall, hlo_card, ← hSc]
        exact Finset.card_le_card (Finset.filter_subset _ S)
      · have hsub1 : (S.filter (· ≤ t)).card ≤ t.val + 1 - a := by
          have hinj : (S.filter (· ≤ t)).card ≤ (Finset.Ico a (t.val + 1)).card := by
            have : (S.filter (· ≤ t)).image Fin.val ⊆ Finset.Ico a (t.val + 1) := by
              intro m hm
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
              rw [Finset.mem_filter] at hx
              rw [Finset.mem_Ico]
              exact ⟨(hS x hx.1).1, by have : x.val ≤ t.val := hx.2; omega⟩
            calc (S.filter (· ≤ t)).card = ((S.filter (· ≤ t)).image Fin.val).card :=
                  (Finset.card_image_of_injective _ Fin.val_injective).symm
              _ ≤ (Finset.Ico a (t.val + 1)).card := Finset.card_le_card this
          rwa [Nat.card_Ico] at hinj
        have hsub2 : t.val + 1 - a ≤ (lo.filter (· ≤ t)).card := by
          let f : Fin (t.val + 1 - a) → Fin n := fun i => ⟨a + i.val, by omega⟩
          have hf_inj : Function.Injective f := fun i j hij => by
            ext; have := congrArg Fin.val hij; dsimp [f] at this; omega
          have hsub_img : (Finset.univ : Finset (Fin (t.val + 1 - a))).image f ⊆ lo.filter (· ≤ t) := by
            intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
            change a + i.val ≤ t.val; omega
          calc t.val + 1 - a = (Finset.univ : Finset (Fin (t.val + 1 - a))).card := by simp
            _ = ((Finset.univ : Finset (Fin (t.val + 1 - a))).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ (lo.filter (· ≤ t)).card := Finset.card_le_card hsub_img
        omega
  have hhi_le : coordLE S hi := by
    refine ⟨hSc.trans hhi_card.symm, fun t => ?_⟩
    by_cases ht1 : t.val < b - s
    · have h0 : hi.filter (· ≤ t) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hxt; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        have : b - s + i.val ≤ t.val := hxt; omega
      rw [h0, Finset.card_empty]; exact Nat.zero_le _
    · by_cases ht2 : b ≤ t.val + 1
      · have hall : S.filter (· ≤ t) = S := by
          ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hx
          change x.val ≤ t.val; have := (hS x hx).2; omega
        rw [hall, hSc, ← hhi_card]
        exact Finset.card_le_card (Finset.filter_subset _ hi)
      · -- Count complement > t! Both S and hi have card s; S.filter (> t) ⊆ Ico (t+1) b has card ≤ b - (t+1),
        -- while hi.filter (> t) has card = b - (t+1)!
        have hcomp : ∀ U : Finset (Fin n), (U.filter (· ≤ t)).card + (U.filter (t < ·)).card = U.card := by
          intro U
          have hu : U.filter (· ≤ t) ∪ U.filter (t < ·) = U := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun hx => (le_or_gt x t).imp (And.intro hx) (And.intro hx)⟩
          have hd : Disjoint (U.filter (· ≤ t)) (U.filter (t < ·)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hSgt : (S.filter (t < ·)).card ≤ b - (t.val + 1) := by
          have : (S.filter (t < ·)).image Fin.val ⊆ Finset.Ico (t.val + 1) b := by
            intro m hm; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
            rw [Finset.mem_filter] at hx; rw [Finset.mem_Ico]
            exact ⟨by have : t.val < x.val := hx.2; omega, (hS x hx.1).2⟩
          calc (S.filter (t < ·)).card = ((S.filter (t < ·)).image Fin.val).card :=
                (Finset.card_image_of_injective _ Fin.val_injective).symm
            _ ≤ (Finset.Ico (t.val + 1) b).card := Finset.card_le_card this
            _ = b - (t.val + 1) := Nat.card_Ico _ _
        have hhigt : b - (t.val + 1) ≤ (hi.filter (t < ·)).card := by
          let f : Fin (b - (t.val + 1)) → Fin n := fun i => ⟨t.val + 1 + i.val, by omega⟩
          have hf_inj : Function.Injective f := fun i j hij => by
            ext; have := congrArg Fin.val hij; dsimp [f] at this; omega
          have hsub_img : (Finset.univ : Finset (Fin (b - (t.val + 1)))).image f ⊆ hi.filter (t < ·) := by
            intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨t.val + 1 + i.val - (b - s), by omega⟩, Finset.mem_univ _, by ext; dsimp [f]; omega⟩, ?_⟩
            change t.val < t.val + 1 + i.val; omega
          calc b - (t.val + 1) = (Finset.univ : Finset (Fin (b - (t.val + 1)))).card := by simp
            _ = ((Finset.univ : Finset (Fin (b - (t.val + 1)))).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ (hi.filter (t < ·)).card := Finset.card_le_card hsub_img
        have h1 := hcomp S
        have h2 := hcomp hi
        omega
  exact ⟨hlo_sum ▸ coordLE_sum_le hlo_le, hhi_sum ▸ coordLE_sum_le hhi_le⟩

/-- Part 2 standard example via pigeonhole on `delta(A, B) = ∑ B - ∑ A`. -/
lemma part2_standard_example {n k : ℕ} (hk : 3 ≤ k) (hn : 2 * k + 2 ≤ n) :
    ∃ (S : Finset (Finset (Fin n) × Finset (Fin n)))
      (x y : Finset (Fin n) × Finset (Fin n) → Consistent n k),
      Nat.choose (n / 2) (k + 1) * Nat.choose ((n + 1) / 2) (k + 1) ≤
        ((k + 1) * (n - (2 * k + 2)) + 1) * S.card ∧
      (∀ a ∈ S, ¬ flipOrder (x a) (y a)) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → flipOrder (x a) (y b)) := by
  classical
  set l := n / 2
  set m := (n + 1) / 2
  have hlm : l + m = n := by omega
  have hl_le : l ≤ n := by omega
  have hm_eq : n - l = m := by omega
  have hkl : k + 1 ≤ l := by omega
  have hkm : k + 1 ≤ m := by omega
  let Idx : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (blockL n l).powersetCard (k + 1) ×ˢ (blockR n l).powersetCard (k + 1)
  have hIdx_card : Idx.card = Nat.choose l (k + 1) * Nat.choose m (k + 1) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      blockL_card hl_le, blockR_card, hm_eq]
  let delta : Finset (Fin n) × Finset (Fin n) → ℕ :=
    fun p => (∑ b ∈ p.2, b.val) - (∑ a ∈ p.1, a.val)
  let R : Finset ℕ := Finset.Icc ((k + 1) * (k + 1)) ((k + 1) * (n - (k + 1)))
  have hR_le : (k + 1) * (k + 1) ≤ (k + 1) * (n - (k + 1)) :=
    Nat.mul_le_mul_left (k + 1) (by omega)
  have hR_card : R.card = (k + 1) * (n - (2 * k + 2)) + 1 := by
    rw [Nat.card_Icc]
    have hmul : (k + 1) * (n - (k + 1)) = (k + 1) * (k + 1) + (k + 1) * (n - (2 * k + 2)) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    omega
  have hdelta_mem : ∀ p ∈ Idx,
      (∑ a ∈ p.1, a.val) ≤ (∑ b ∈ p.2, b.val) ∧ delta p ∈ R := by
    intro p hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    obtain ⟨hAsub, hAc⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hBsub, hBc⟩ := Finset.mem_powersetCard.mp hB
    have hAb := sum_bounds_subset_Ico (a := 0) (b := l) (s := k + 1) (by omega) hl_le hAc (fun x hx => by
      have hxL := hAsub hx
      simp only [blockL, Finset.mem_filter, Finset.mem_univ, true_and] at hxL
      exact ⟨Nat.zero_le _, hxL⟩)
    have hBb := sum_bounds_subset_Ico (a := l) (b := n) (s := k + 1) (by omega) (le_refl n) hBc (fun x hx => by
      have hxR := hBsub hx
      simp only [blockR, Finset.mem_filter, Finset.mem_univ, true_and] at hxR
      exact ⟨hxR, x.isLt⟩)
    set S0 := ∑ i ∈ Finset.range (k + 1), i
    have hsum_add : ∀ c : ℕ, (∑ i ∈ Finset.range (k + 1), (c + i)) = (k + 1) * c + S0 := by
      intro c
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum_add 0, hsum_add (l - (k + 1)), mul_zero, zero_add] at hAb
    rw [hsum_add l, hsum_add (n - (k + 1))] at hBb
    have hmul_l : (k + 1) * (l - (k + 1)) + (k + 1) * (k + 1) = (k + 1) * l := by
      rw [← Nat.mul_add]; congr 1; omega
    dsimp only [delta, R]
    refine ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hR_ne : R.Nonempty := ⟨(k + 1) * (k + 1), Finset.mem_Icc.mpr ⟨le_refl _, hR_le⟩⟩
  obtain ⟨v, hvR, hvmax⟩ := Finset.exists_max_image R (fun w => (Idx.filter (fun p => delta p = w)).card) hR_ne
  let S := Idx.filter (fun p => delta p = v)
  have hS_bound : Idx.card ≤ R.card * S.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := delta) (t := R) (fun p hp => (hdelta_mem p hp).2)]
    calc ∑ w ∈ R, (Idx.filter (fun p => delta p = w)).card
        ≤ ∑ _w ∈ R, S.card := Finset.sum_le_sum (fun w hw => hvmax w hw)
      _ = R.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
  let x : Finset (Fin n) × Finset (Fin n) → Consistent n k :=
    fun p => ⟨xFam k l p.1 p.2, xFam_consistent (by omega) p.1 p.2⟩
  let y : Finset (Fin n) × Finset (Fin n) → Consistent n k :=
    fun p =>
      if hp : p.1 ∈ (blockL n l).powersetCard (k + 1) ∧ p.2 ∈ (blockR n l).powersetCard (k + 1) then
        ⟨yFam l (mkGlobalPair hk hp.1 hp.2), yFam_consistent (mkGlobalPair hk hp.1 hp.2)⟩
      else
        ⟨∅, ⟨fun _ h => absurd h (Finset.notMem_empty _),
             fun _ _ => Or.inl (fun _ _ _ _ _ h => absurd h (Finset.notMem_empty _))⟩⟩
  refine ⟨S, x, y, ?_, ?_, ?_⟩
  · rw [← hIdx_card, ← hR_card]; exact hS_bound
  · intro p hp
    have hpI : p ∈ Idx := (Finset.mem_filter.mp hp).1
    have hpAB := Finset.mem_product.mp hpI
    dsimp only [x, y]
    rw [dif_pos hpAB]
    exact diag_no_flip hk hpAB.1 hpAB.2
  · intro a ha b hb hne
    have haI := (Finset.mem_filter.mp ha).1
    have hbI := (Finset.mem_filter.mp hb).1
    have haV : delta a = v := (Finset.mem_filter.mp ha).2
    have hbV : delta b = v := (Finset.mem_filter.mp hb).2
    have haAB := Finset.mem_product.mp haI
    have hbAB := Finset.mem_product.mp hbI
    have ha_le := (hdelta_mem a haI).1
    have hb_le := (hdelta_mem b hbI).1
    have hor : ¬ coordLE b.1 a.1 ∨ ¬ coordLE a.2 b.2 := by
      by_contra hboth
      push Not at hboth
      obtain ⟨h1, h2⟩ := hboth
      have hs1 := coordLE_sum_le h1
      have hs2 := coordLE_sum_le h2
      by_cases heq1 : b.1 = a.1
      · have hne2 : a.2 ≠ b.2 := fun heq2 => hne (Prod.ext heq1.symm heq2)
        have hlt2 := coordLE_sum_lt h2 hne2
        dsimp only [delta] at haV hbV
        omega
      · have hlt1 := coordLE_sum_lt h1 heq1
        dsimp only [delta] at haV hbV
        omega
    dsimp only [x, y]
    rw [dif_pos hbAB]
    rcases hor with hnotL | hnotR
    · exact cross_left hk hbAB.1 hbAB.2 hnotL
    · exact cross_right hk hl_le hbAB.1 hbAB.2 hnotR

end OMA.P2b


namespace OMA.P_arxiv_2611_17465

open OMA.S_arxiv_2611_17465

lemma flipOrder_subset {n k : ℕ} {X Y : Consistent n k} (h : flipOrder X Y) : X.val ⊆ Y.val := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih =>
    obtain ⟨T, _, hB⟩ := hstep
    exact ih.trans (hB ▸ Finset.subset_insert T _)

lemma part2 (n k : ℕ) (hk : 3 ≤ k) (hn : 2 * k + 2 ≤ n) :
    let l := n / 2
    let m := (n + 1) / 2
    let d := orderDimension (@flipOrder n k)
    Nat.choose l (k + 1) * Nat.choose m (k + 1) ≤
      ((k + 1) * (n - (2 * k + 2)) + 1) * d := by
  classical
  have hne := orderDimension_set_nonempty_of_po (@flipOrder n k)
    (fun _ => Relation.ReflTransGen.refl)
    (fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2)
    (fun X Y h1 h2 => Subtype.ext (Finset.Subset.antisymm (flipOrder_subset h1) (flipOrder_subset h2)))
  obtain ⟨S, x, y, hbound, hdiag, hoff⟩ := OMA.P2b.part2_standard_example (n := n) (k := k) hk hn
  have hS_le : S.card ≤ orderDimension (@flipOrder n k) :=
    standard_example_le_orderDimension (@flipOrder n k) hne S x y hdiag hoff
  exact le_trans hbound (Nat.mul_le_mul_left _ hS_le)

end OMA.P_arxiv_2611_17465

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_17465.main :=
  ⟨OMA.P_arxiv_2611_17465.part1, OMA.P_arxiv_2611_17465.part2⟩
