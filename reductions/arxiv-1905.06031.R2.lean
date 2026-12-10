import OMAStatements.S_arxiv_1905_06031
import Mathlib

/-!
Reduction of the strong chromatic index conjecture for `K_k`-minor-free multigraphs
(`arxiv-1905.06031`) via unconditional discharge of `Δ ≤ 1` and `n ≤ 2`, greedy strong-conflict
core peeling, and splitting `k = 4` (`K_4`-minor-free) from `k ≥ 5`.

We prove unconditionally:
1. Setting `c₀ = 3 * (k - 2) * Δ / 2` satisfies `2 * c₀ ≤ 3 * (k - 2) * Δ`.
2. For `Δ = 0` or `n ≤ 1`, `MEdge m` is empty (`c = 0`); for `Δ = 1`, no two distinct edges
   conflict (`c = 1 ≤ 3(k-2)/2`); for `n = 2`, `|MEdge m| ≤ Δ ≤ c₀` (`c = Δ`).
3. For `Δ ≥ 2` and `n ≥ 3`, greedy peeling of edges with `< c₀` conflicting edges reduces
   strong `c₀`-edge-coloring to coloring a nonempty `c₀`-conflict-core `S ⊆ MEdge m` with
   `c₀ + 1 ≤ S.card` (automatically discharging every multigraph with `≤ c₀` edges).

The remaining frontier splits into `k = 4` (`H1`, `K_4`-minor-free multigraphs, `3Δ` colors)
and `k ≥ 5` (`H2`, `3(k-2)Δ/2` colors).
-/

namespace OMA.R_arxiv_1905_06031_R2

open OMA.S_arxiv_1905_06031
open scoped Classical

private lemma conflict_symm {n : ℕ} {m : Fin n → Fin n → ℕ} (hsym : ∀ a b, m a b = m b a)
    {e e' : MEdge m} (h : Conflict m e e') : Conflict m e' e := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine ⟨y, hy, x, hx, ?_⟩
  rcases hxy with rfl | hpos
  · exact Or.inl rfl
  · exact Or.inr (by rwa [hsym])

private lemma peel_conflict_core {n : ℕ} {m : Fin n → Fin n → ℕ} (hsym : ∀ a b, m a b = m b a)
    (c : ℕ) (hcpos : 0 < c)
    (hcore : ∀ S : Finset (MEdge m), c + 1 ≤ S.card →
      (∀ e ∈ S, c ≤ (S.filter (fun e' => e' ≠ e ∧ Conflict m e e')).card) →
      ∃ f : MEdge m → Fin c, ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e') :
    ∀ k : ℕ, ∀ S : Finset (MEdge m), S.card = k →
      ∃ f : MEdge m → Fin c, ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e' := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hScard
    by_cases hSempty : S = ∅
    · subst hSempty
      exact ⟨fun _ => ⟨0, hcpos⟩, fun _ he => absurd he (Finset.notMem_empty _)⟩
    · by_cases hpeel : ∃ e ∈ S, (S.filter (fun e' => e' ≠ e ∧ Conflict m e e')).card < c
      · obtain ⟨e, heS, hlt⟩ := hpeel
        have hlt_card : (S.erase e).card < k := by
          have := Finset.card_erase_add_one heS
          omega
        obtain ⟨f, hf⟩ := ih _ hlt_card (S.erase e) rfl
        let nbrs := S.filter (fun e' => e' ≠ e ∧ Conflict m e e')
        let used : Finset (Fin c) := nbrs.image f
        have hused : used.card < Fintype.card (Fin c) := by
          calc
            used.card ≤ nbrs.card := Finset.card_image_le
            _ < c := hlt
            _ = Fintype.card (Fin c) := (Fintype.card_fin c).symm
        have hex : ∃ col : Fin c, col ∉ used := by
          by_contra hall
          push Not at hall
          have hle := Finset.card_le_card
            (show (Finset.univ : Finset (Fin c)) ⊆ used from fun x _ => hall x)
          rw [Finset.card_univ] at hle
          omega
        obtain ⟨col, hcol⟩ := hex
        refine ⟨fun x => if x = e then col else f x, ?_⟩
        intro a ha b hb hne hconf
        by_cases hae : a = e
        · subst hae
          have hbe : b ≠ a := hne.symm
          simp only [ite_true, if_neg hbe]
          intro hEq
          have hmem : b ∈ nbrs := Finset.mem_filter.mpr ⟨hb, hbe, hconf⟩
          exact hcol (Finset.mem_image.mpr ⟨b, hmem, hEq.symm⟩)
        · by_cases hbe : b = e
          · subst hbe
            simp only [if_neg hae, ite_true]
            intro hEq
            have hmem : a ∈ nbrs :=
              Finset.mem_filter.mpr ⟨ha, hae, conflict_symm hsym hconf⟩
            exact hcol (Finset.mem_image.mpr ⟨a, hmem, hEq⟩)
          · simp only [if_neg hae, if_neg hbe]
            exact hf a (Finset.mem_erase.mpr ⟨hae, ha⟩) b (Finset.mem_erase.mpr ⟨hbe, hb⟩) hne hconf
      · push Not at hpeel
        obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
        have hScard_ge : c + 1 ≤ S.card := by
          have hsub : S.filter (fun e' => e' ≠ e₀ ∧ Conflict m e₀ e') ⊆ S.erase e₀ := by
            intro e' he'
            simp only [Finset.mem_filter, Finset.mem_erase] at he' ⊢
            exact ⟨he'.2.1, he'.1⟩
          have h1 := (hpeel e₀ he₀).trans (Finset.card_le_card hsub)
          have h2 := Finset.card_erase_add_one he₀
          omega
        exact hcore S hScard_ge hpeel

private lemma edge_fintype {n : ℕ} (m : Fin n → Fin n → ℕ) : Finite (MEdge m) := by
  let M : ℕ := ∑ a : Fin n, ∑ b : Fin n, m a b
  have hle : ∀ e : MEdge m, e.1.2 < M + 1 := by
    intro e
    have h1 : m e.1.1.1 e.1.1.2 ≤ ∑ b : Fin n, m e.1.1.1 b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.1.1.2)
    have h2 : ∑ b : Fin n, m e.1.1.1 b ≤ M :=
      Finset.single_le_sum (f := fun a => ∑ b : Fin n, m a b)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.1.1.1)
    have := e.2.2
    omega
  refine Finite.of_injective
    (fun e : MEdge m => (e.1.1, (⟨e.1.2, hle e⟩ : Fin (M + 1)))) ?_
  intro e₁ e₂ hEq
  apply Subtype.ext
  have h1 := congrArg Prod.fst hEq
  have h2 := congrArg (fun p => p.2.val) hEq
  exact Prod.ext h1 h2

/-- The `k = 4` (`K_4`-minor-free) conflict-core case: every `K_4`-minor-free multigraph on
`n ≥ 3` vertices of maximum degree `≤ Δ` (`Δ ≥ 2`) admits a strong `(3Δ)`-edge-coloring on
every `(3Δ)`-conflict-core `S`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m 4 →
    ∀ Δ : ℕ, 2 ≤ Δ → (∀ v, ∑ w, m v w ≤ Δ) →
    ∀ (S : Finset (MEdge m)), 3 * Δ + 1 ≤ S.card →
      (∀ e ∈ S, 3 * Δ ≤ (S.filter (fun e' => e' ≠ e ∧ Conflict m e e')).card) →
      ∃ f : MEdge m → Fin (3 * Δ), ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

/-- The `k ≥ 5` conflict-core case: every `K_k`-minor-free multigraph on `n ≥ 3` vertices of
maximum degree `≤ Δ` (`Δ ≥ 2`) admits a strong `(3(k-2)Δ/2)`-edge-coloring on every
`(3(k-2)Δ/2)`-conflict-core `S`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ (n : ℕ), 3 ≤ n → ∀ (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ Δ : ℕ, 2 ≤ Δ → (∀ v, ∑ w, m v w ≤ Δ) →
    ∀ (S : Finset (MEdge m)), 3 * (k - 2) * Δ / 2 + 1 ≤ S.card →
      (∀ e ∈ S, 3 * (k - 2) * Δ / 2 ≤ (S.filter (fun e' => e' ≠ e ∧ Conflict m e e')).card) →
      ∃ f : MEdge m → Fin (3 * (k - 2) * Δ / 2),
        ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1905_06031.main := by
  intro h1 h2 k hk n m hsym hdiag hminor Δ hΔ
  have : Finite (MEdge m) := edge_fintype m
  let _ : Fintype (MEdge m) := Fintype.ofFinite (MEdge m)
  by_cases hΔ0 : Δ = 0
  · refine ⟨0, by omega, fun e => False.elim ?_, fun e => False.elim ?_⟩
    · have hsum := hΔ e.1.1.1
      have hsingle : m e.1.1.1 e.1.1.2 ≤ ∑ w, m e.1.1.1 w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.1.1.2)
      have := e.2.2
      omega
    · have hsum := hΔ e.1.1.1
      have hsingle : m e.1.1.1 e.1.1.2 ≤ ∑ w, m e.1.1.1 w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.1.1.2)
      have := e.2.2
      omega
  · by_cases hΔ1 : Δ = 1
    · refine ⟨1, by rw [hΔ1]; omega, fun _ => 0, ?_⟩
      intro e e' hne ⟨x, hx, y, hy, hxy⟩
      have hle1 : ∀ v w, m v w ≤ 1 := fun v w =>
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)).trans
          (by rw [← hΔ1]; exact hΔ v)
      have huniq : ∀ v w₁ w₂, 0 < m v w₁ → 0 < m v w₂ → w₁ = w₂ := by
        intro v w₁ w₂ hw₁ hw₂
        by_contra hne_w
        have h2 : m v w₁ + m v w₂ ≤ ∑ w, m v w := by
          have hsub : ({w₁, w₂} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset (f := fun w => m v w) hsub
          simpa [Finset.sum_pair hne_w] using this
        have := hΔ v
        omega
      have he_pos : 0 < m e.1.1.1 e.1.1.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) e.2.2
      have he'_pos : 0 < m e'.1.1.1 e'.1.1.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) e'.2.2
      have hpair_eq : e.1.1 = e'.1.1 := by
        have hmem_other : ∀ (z : Fin n) (ed : MEdge m), z ∈ ({ed.1.1.1, ed.1.1.2} : Set (Fin n)) →
            ∃ w, w ∈ ({ed.1.1.1, ed.1.1.2} : Set (Fin n)) ∧ w ≠ z ∧ 0 < m z w := by
          intro z ed hz
          rcases hz with rfl | rfl
          · exact ⟨ed.1.1.2, Or.inr rfl, ne_of_gt ed.2.1, Nat.lt_of_le_of_lt (Nat.zero_le _) ed.2.2⟩
          · exact ⟨ed.1.1.1, Or.inl rfl, ne_of_lt ed.2.1, by
              rw [hsym]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) ed.2.2⟩
        obtain ⟨x', hx', hxx', hmx⟩ := hmem_other x e hx
        obtain ⟨y', hy', hyy', hmy⟩ := hmem_other y e' hy
        have hset_eq : ({e.1.1.1, e.1.1.2} : Set (Fin n)) = {e'.1.1.1, e'.1.1.2} := by
          rcases hxy with rfl | hmxy
          · have hxy' : x' = y' := huniq x x' y' hmx hmy
            have he1 : ({e.1.1.1, e.1.1.2} : Set (Fin n)) = {x, x'} := by
              rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
              · exact absurd rfl hxx'
              · rfl
              · exact Set.pair_comm _ _
              · exact absurd rfl hxx'
            have he2 : ({e'.1.1.1, e'.1.1.2} : Set (Fin n)) = {x, y'} := by
              rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
              · exact absurd rfl hyy'
              · rfl
              · exact Set.pair_comm _ _
              · exact absurd rfl hyy'
            rw [he1, he2, hxy']
          · have hx'y : x' = y := huniq x x' y hmx hmxy
            have hy'x : y' = x := huniq y y' x hmy (by rwa [hsym])
            have he1 : ({e.1.1.1, e.1.1.2} : Set (Fin n)) = {x, y} := by
              rw [← hx'y]
              rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
              · exact absurd rfl hxx'
              · rfl
              · exact Set.pair_comm _ _
              · exact absurd rfl hxx'
            have he2 : ({e'.1.1.1, e'.1.1.2} : Set (Fin n)) = {x, y} := by
              rw [← hy'x]
              rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
              · exact absurd rfl hyy'
              · exact Set.pair_comm _ _
              · rfl
              · exact absurd rfl hyy'
            rw [he1, he2]
        have h1mem : e.1.1.1 ∈ ({e'.1.1.1, e'.1.1.2} : Set (Fin n)) := by
          rw [← hset_eq]; exact Or.inl rfl
        have h2mem : e.1.1.2 ∈ ({e'.1.1.1, e'.1.1.2} : Set (Fin n)) := by
          rw [← hset_eq]; exact Or.inr rfl
        have he_lt := e.2.1
        have he'_lt := e'.2.1
        rcases h1mem with h1a | h1b <;> rcases h2mem with h2a | h2b
        · exact absurd (h1a.trans h2a.symm) (ne_of_lt he_lt)
        · exact Prod.ext h1a h2b
        · exfalso; rw [h1b, h2a] at he_lt; exact lt_asymm he_lt he'_lt
        · exact absurd (h1b.trans h2b.symm) (ne_of_lt he_lt)
      have hidx : e.1.2 = e'.1.2 := by
        have h1 := e.2.2
        have h2 := e'.2.2
        have hm1 := hle1 e.1.1.1 e.1.1.2
        have hm2 := hle1 e'.1.1.1 e'.1.1.2
        omega
      exact absurd (Subtype.ext (Prod.ext hpair_eq hidx)) hne
    · have hΔ2 : 2 ≤ Δ := by omega
      let c0 : ℕ := 3 * (k - 2) * Δ / 2
      have hc0_bound : 2 * c0 ≤ 3 * (k - 2) * Δ := Nat.mul_div_le _ 2
      have hc0_pos : 0 < c0 := by
        have : 12 ≤ 3 * (k - 2) * Δ := by
          have h1 : 2 ≤ k - 2 := by omega
          nlinarith
        dsimp [c0]
        omega
      by_cases hn2 : n ≤ 2
      · refine ⟨c0, hc0_bound, ?_⟩
        have hΔ_le_c0 : Δ ≤ c0 := by
          have : 6 * Δ ≤ 3 * (k - 2) * Δ := by
            have h1 : 2 ≤ k - 2 := by omega
            nlinarith
          dsimp [c0]
          omega
        refine ⟨fun e => ⟨e.1.2, by
          have h1 : m e.1.1.1 e.1.1.2 ≤ ∑ w, m e.1.1.1 w :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.1.1.2)
          have h2 := hΔ e.1.1.1
          have h3 := e.2.2
          omega⟩, ?_⟩
        intro e e' hne _ hEq
        have hidx : e.1.2 = e'.1.2 := congrArg Fin.val hEq
        have hpair : e.1.1 = e'.1.1 := by
          have he1 := e.2.1
          have he2 := e'.2.1
          have hlt1 := e.1.1.2.isLt
          have hlt2 := e'.1.1.2.isLt
          have hv1 : e.1.1.1.val = 0 ∧ e.1.1.2.val = 1 := by omega
          have hv2 : e'.1.1.1.val = 0 ∧ e'.1.1.2.val = 1 := by omega
          exact Prod.ext (Fin.ext (hv1.1.trans hv2.1.symm)) (Fin.ext (hv1.2.trans hv2.2.symm))
        exact hne (Subtype.ext (Prod.ext hpair hidx))
      · have hn3 : 3 ≤ n := by omega
        refine ⟨c0, hc0_bound, ?_⟩
        have hcore : ∀ S : Finset (MEdge m), c0 + 1 ≤ S.card →
            (∀ e ∈ S, c0 ≤ (S.filter (fun e' => e' ≠ e ∧ Conflict m e e')).card) →
            ∃ f : MEdge m → Fin c0, ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e' := by
          rcases eq_or_lt_of_le hk with rfl | hk5
          · intro S hSc hmin
            have hc0_eq : c0 = 3 * Δ := by dsimp [c0]; omega
            obtain ⟨f, hf⟩ := h1 n hn3 m hsym hdiag hminor Δ hΔ2 hΔ S (by omega)
              (fun e he => by simpa [hc0_eq] using hmin e he)
            refine ⟨fun e => ⟨(f e).val, by omega⟩, fun a ha b hb hne hconf hEq => ?_⟩
            exact hf a ha b hb hne hconf (Fin.ext (congrArg (Fin.val : Fin c0 → ℕ) hEq))
          · exact h2 k hk5 n hn3 m hsym hdiag hminor Δ hΔ2 hΔ
        obtain ⟨f, hf⟩ := peel_conflict_core hsym c0 hc0_pos hcore
          (Finset.univ : Finset (MEdge m)).card Finset.univ rfl
        exact ⟨f, fun e e' hne hconf => hf e (Finset.mem_univ _) e' (Finset.mem_univ _) hne hconf⟩

end OMA.R_arxiv_1905_06031_R2
