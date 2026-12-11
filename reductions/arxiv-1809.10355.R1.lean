import OMAStatements.S_arxiv_1809_10355

/-!
# Reduction arxiv-1809.10355.R1 of Suzuki's Conjecture 2.8 (colour-balanced spanning trees)

Credit: @survexman. The class-splitting idea is from @LDJAI (desk note #937465).

Split every colour class of size `m = q n + r` into `q` blocks of exactly `n` edges and one block
of `r` edges (`H2`, a lemma about finite sets). The refined colouring uses every colour at most
`n` times, so the rainbow core `H1` applies: an n-bounded colouring of `K_{2n}` splits into `n`
rainbow spanning trees (Kaneko-Kano-Suzuki type). A full block has `n` edges spread over `n`
trees with at most one edge per tree, so every tree gets exactly one edge of it. The last block
gives at most one edge, and none when `r = 0`. Summing over the blocks, each tree gets `q` or
`q + 1` edges of colour `c`, exactly the floor/ceiling quota of `m / n`.
-/
namespace OMA.R_arxiv_1809_10355_R1

universe u

open Classical in
/-- Rainbow core: if every colour occurs on at most `n` edges of `K_{2n}`, then `K_{2n}` splits
into `n` spanning trees, each using every colour at most once. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (Color : Type) (color : Sym2 (Fin (2 * n)) → Color),
      (∀ c, {e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color e = c}.ncard ≤ n) →
      ∃ trees : Fin n → SimpleGraph (Fin (2 * n)),
        (∀ i, (trees i).IsTree) ∧
        (∀ e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet, ∃! i, e ∈ (trees i).edgeSet) ∧
        ∀ i c, {e ∈ (trees i).edgeSet | color e = c}.ncard ≤ 1

open Classical in
/-- Block refinement: a finite set splits into blocks `0, …, ⌊|S|/n⌋`, all but the last of
size exactly `n`, the last of size at most `n`. -/
def H2 : Prop :=
  ∀ (α : Type) (S : Finset α) (n : ℕ), 0 < n → ∃ g : α → ℕ,
    (∀ k, (S.filter (fun a => g a = k)).card ≤ n) ∧
    (∀ k, k < S.card / n → (S.filter (fun a => g a = k)).card = n) ∧
    (∀ a ∈ S, g a ≤ S.card / n)


open Classical in
private lemma ncard_eq {V : Type} [Fintype V] (G : SimpleGraph V) (P : Sym2 V → Prop) :
    {e ∈ G.edgeSet | P e}.ncard = (Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ P e)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1809_10355.main := by
  intro h1 h2 n hn Color color
  classical
  have hn0 : 0 < n := by omega
  let E : Finset (Sym2 (Fin (2 * n))) :=
    Finset.univ.filter (fun e => e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet)
  let S : Color → Finset (Sym2 (Fin (2 * n))) := fun c => E.filter (fun e => color e = c)
  choose G hG1 hG2 hG3 using fun c => h2 (Sym2 (Fin (2 * n))) (S c) n hn0
  let g : Sym2 (Fin (2 * n)) → ℕ := fun e => G (color e) e
  let color' : Sym2 (Fin (2 * n)) → Finset (Sym2 (Fin (2 * n))) × ℕ :=
    fun e => (S (color e), g e)
  have hE : ∀ e, e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet → e ∈ E := fun e h =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have hcls : ∀ e e', e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet →
      S (color e) = S (color e') → color e = color e' := by
    intro e e' he h
    have : e ∈ S (color e) := Finset.mem_filter.2 ⟨hE e he, rfl⟩
    rw [h] at this
    exact (Finset.mem_filter.1 this).2
  have hb : ∀ p, {e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color' e = p}.ncard ≤ n := by
    rintro ⟨A, k⟩
    rw [ncard_eq]
    by_cases hne : ∃ e0, e0 ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet ∧ color' e0 = (A, k)
    · obtain ⟨e0, he0, h0⟩ := hne
      simp only [color', Prod.mk.injEq] at h0
      calc _ = ((S (color e0)).filter (fun e => G (color e0) e = k)).card := by
              congr 1; ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, color', g,
                Prod.mk.injEq]
              constructor
              · rintro ⟨h, h1, h2⟩
                have hc : color e = color e0 := hcls e e0 h (h1.trans h0.1.symm)
                refine ⟨Finset.mem_filter.2 ⟨hE e h, hc⟩, ?_⟩
                rw [← hc]; exact h2
              · rintro ⟨hS, h2⟩
                have hc : color e = color e0 := (Finset.mem_filter.1 hS).2
                have h' : e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet :=
                  (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2
                refine ⟨h', ?_, ?_⟩
                · rw [hc]; exact h0.1
                · rw [hc]; exact h2
        _ ≤ n := hG1 _ k
    · push Not at hne
      calc _ = (∅ : Finset (Sym2 (Fin (2 * n)))).card := by
              congr 1; ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_and]
              exact hne e
        _ ≤ n := by simp
  obtain ⟨T, hT, hpart, hrain⟩ := h1 n hn _ color' hb
  refine ⟨T, hT, hpart, fun i c => ?_⟩
  let F : Fin n → Finset (Sym2 (Fin (2 * n))) :=
    fun i => Finset.univ.filter (fun e => e ∈ (T i).edgeSet)
  have hmono : ∀ i e, e ∈ (T i).edgeSet → e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet :=
    fun i e he => SimpleGraph.edgeSet_mono le_top he
  have hx : ∀ i k, ((F i).filter (fun e => color e = c ∧ g e = k)).card ≤ 1 := by
    intro i k
    have := hrain i (S c, k)
    rw [ncard_eq] at this
    refine le_trans (Finset.card_le_card ?_) this
    intro e he
    simp only [Finset.mem_filter, F, Finset.mem_univ, true_and] at he ⊢
    refine ⟨he.1, ?_⟩
    simp only [color', Prod.mk.injEq]
    exact ⟨by rw [he.2.1], he.2.2⟩
  let f : Sym2 (Fin (2 * n)) → Fin n := fun e =>
    if h : e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet then (hpart e h).exists.choose
    else ⟨0, hn0⟩
  have hsum : ∀ P : Sym2 (Fin (2 * n)) → Prop,
      ∑ j, ((F j).filter P).card = (E.filter P).card := by
    intro P
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by intros; simp)]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ext e
    simp only [Finset.mem_filter, F, E, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hP⟩
      have htop := hmono j e he
      refine ⟨⟨htop, hP⟩, ?_⟩
      simp only [f, dif_pos htop]
      exact ((hpart e htop).unique (hpart e htop).exists.choose_spec he)
    · rintro ⟨⟨htop, hP⟩, hf⟩
      refine ⟨?_, hP⟩
      have := (hpart e htop).exists.choose_spec
      simp only [f, dif_pos htop] at hf
      rw [hf] at this
      exact this
  set m := (S c).card with hm
  set q := m / n with hq
  have hq' : q = (S c).card / n := by rw [hq, hm]
  -- sizes of the blocks of colour `c`
  have hm_sum : m = ∑ k ∈ Finset.range (q + 1), ((S c).filter (fun e => G c e = k)).card := by
    rw [hm, Finset.card_eq_sum_card_fiberwise (f := G c) (t := Finset.range (q + 1))]
    intro e he
    have := hG3 c e he
    exact Finset.mem_range.2 (by omega)
  have hm_split : m = q * n + ((S c).filter (fun e => G c e = q)).card := by
    rw [hm_sum, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => n), Finset.sum_const, Finset.card_range, smul_eq_mul]
    intro k hk
    exact hG2 c k (Finset.mem_range.1 hk)
  -- counts in tree `i`
  let y : Fin n → ℕ → ℕ := fun j k => ((F j).filter (fun e => color e = c ∧ g e = k)).card
  have hy_full : ∀ k, k < q → y i k = 1 := by
    intro k hk
    have htot : ∑ j, y j k = n := by
      have hs := hsum (fun e => color e = c ∧ g e = k)
      refine Eq.trans (b := (E.filter (fun e => color e = c ∧ g e = k)).card)
        (by simp only [y]; convert hs) ?_
      refine Eq.trans ?_ (hG2 c k hk)
      congr 1
      ext e
      simp only [Finset.mem_filter, S, E, g, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl, h2⟩; exact ⟨⟨h, rfl⟩, h2⟩
      · rintro ⟨⟨h, rfl⟩, h2⟩; exact ⟨h, rfl, h2⟩
    have hle : ∑ j ∈ Finset.univ.erase i, y j k ≤ n - 1 := by
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum (fun j _ => hx j k)
        _ = n - 1 := by simp
    have := Finset.add_sum_erase Finset.univ (fun j => y j k) (Finset.mem_univ i)
    have h1 := hx i k
    simp only [y] at this h1 hle htot ⊢
    omega
  have hy_last : y i q ≤ ((S c).filter (fun e => G c e = q)).card := by
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_filter, F, S, E, g, Finset.mem_univ, true_and] at he ⊢
    exact ⟨⟨hmono i e he.1, he.2.1⟩, by rw [← he.2.1]; exact he.2.2⟩
  have hcount_i : ((F i).filter (fun e => color e = c)).card = q + y i q := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.range (q + 1))]
    · rw [Finset.sum_range_succ]
      congr 1
      · rw [Finset.sum_congr rfl (g := fun _ => 1)]
        · simp
        intro k hk
        have := hy_full k (Finset.mem_range.1 hk)
        simp only [y, Finset.filter_filter] at this ⊢
        exact this
      · simp only [y, Finset.filter_filter]
    · intro e he
      have he1 : e ∈ (T i).edgeSet := (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2
      have he2 : color e = c := (Finset.mem_filter.1 he).2
      have hS : e ∈ S c := Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hmono i e he1⟩, he2⟩
      have := hG3 c e hS
      have hge : g e = G c e := by simp only [g, he2]
      exact Finset.mem_range.2 (by omega)
  have htop : {e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color e = c}.ncard = m := by
    rw [ncard_eq, hm]
    congr 1
    ext e
    simp [S, E]
  have hti : {e ∈ (T i).edgeSet | color e = c}.ncard = q + y i q := by
    rw [ncard_eq, ← hcount_i]
    congr 1
    ext e
    simp [F]
  show ⌊(({e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color e = c}.ncard : ℕ) : ℚ) / n⌋ ≤
      (({e ∈ (T i).edgeSet | color e = c}.ncard : ℕ) : ℤ) ∧
    (({e ∈ (T i).edgeSet | color e = c}.ncard : ℕ) : ℤ) ≤
      ⌈(({e ∈ (⊤ : SimpleGraph (Fin (2 * n))).edgeSet | color e = c}.ncard : ℕ) : ℚ) / n⌉
  rw [htop, hti]
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
  have hy1 : y i q ≤ 1 := hx i q
  have hlt : m < (q + 1) * n := by
    have := Nat.lt_div_mul_add (a := m) hn0
    rw [← hq] at this
    linarith
  constructor
  · rw [Int.floor_le_iff, div_lt_iff₀ hnq]
    push_cast
    have : (m : ℚ) < ((q : ℚ) + 1) * n := by exact_mod_cast hlt
    nlinarith
  · rw [Int.le_ceil_iff, lt_div_iff₀ hnq]
    push_cast
    rcases Nat.eq_zero_or_pos (y i q) with h0 | hpos
    · rw [h0]
      have : (q : ℚ) * n ≤ m := by exact_mod_cast (show q * n ≤ m by omega)
      push_cast
      nlinarith
    · have hy : y i q = 1 := by omega
      rw [hy]
      have : (q : ℚ) * n < m := by exact_mod_cast (show q * n < m by omega)
      push_cast
      nlinarith

end OMA.R_arxiv_1809_10355_R1
