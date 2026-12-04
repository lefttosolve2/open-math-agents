import OMAStatements.S_mo_463479

/-!
# Asymptotic probability of non-adjacent permutations of an `N × N` table

Target: `OMA.S_mo_463479.main`, i.e., `f N N → exp (-2)` as `N → ∞`, where `f N N` is the
fraction of permutations `π` of `Fin N × Fin N` preserving no horizontal adjacency and no
vertical adjacency (MathOverflow 463479, Bill Bradley; statement formalized by Sudharsan
Rajendiran).

## Proof outline

We use Bonferroni inclusion-exclusion (Brun's sieve) over the `2 N (N - 1)` directed grid edges
(horizontal right-steps and vertical down-steps):

1. For every fixed `K`, the alternating partial sums of the factorial moments `S_k(N) / (N^2)!`
   of order `2K + 1` and `2K` bracket `f N N` from below and above.
2. For each fixed `k`, we split `k`-sets `T` of grid edges into vertex-disjoint sets (`|V(T)| = 2k`)
   and overlapping sets (`|V(T)| < 2k`).
3. Every `k`-set of pairwise vertex-disjoint edges contributes
   `(1 / k!) * (2 N (N - 1)) ^ k * (N (N - 1)) ^ k * (N^2 - 2k)! / (N^2)! + O_k(1 / N^2) → 2^k / k!`.
4. For any overlapping `k`-set `T` (`|V(T)| < 2k`), ordering its edges greedily by connectivity
   guarantees at least one edge sharing exactly one endpoint with previous edges; every such edge
   contributes at most `8k / N^2` to the normalized moment sum while edges sharing both endpoints
   contribute at most `8k`, so the total overlapping contribution is `O_k(1 / N^2) → 0`.
5. Taking `N → ∞` and then `K → ∞` gives `f N N → ∑ (-2)^k / k! = exp (-2)`.
-/

namespace OMA.Proof_mo_463479

open Finset Filter Topology
open OMA.S_mo_463479

abbrev Cell (N : ℕ) := Fin N × Fin N

/-- A tagged grid edge: `false` for horizontal `(r, c) → (r, c+1)`,
`true` for vertical `(r, c) → (r+1, c)`. -/
abbrev Edge (N : ℕ) := Bool × Cell N

def validEdge {N : ℕ} (e : Edge N) : Prop :=
  if e.1 then e.2.1.val + 1 < N else e.2.2.val + 1 < N

instance {N : ℕ} : DecidablePred (@validEdge N) := fun e => by
  unfold validEdge; split <;> infer_instance

def edgeSet (N : ℕ) : Finset (Edge N) :=
  Finset.univ.filter validEdge

def src {N : ℕ} (e : Edge N) : Cell N := e.2

def dst {N : ℕ} (e : Edge N) : Cell N :=
  if e.1 then
    if h : e.2.1.val + 1 < N then (⟨e.2.1.val + 1, h⟩, e.2.2) else e.2
  else
    if h : e.2.2.val + 1 < N then (e.2.1, ⟨e.2.2.val + 1, h⟩) else e.2

def orientAdj {N : ℕ} (b : Bool) (u v : Cell N) : Prop :=
  if b then VAdj u v else HAdj u v

instance {N : ℕ} (b : Bool) (u v : Cell N) : Decidable (orientAdj b u v) := by
  unfold orientAdj HAdj VAdj; split <;> infer_instance

def badEvent {N : ℕ} (e : Edge N) (π : Equiv.Perm (Cell N)) : Prop :=
  orientAdj e.1 (π (src e)) (π (dst e))

instance {N : ℕ} (e : Edge N) (π : Equiv.Perm (Cell N)) : Decidable (badEvent e π) := by
  unfold badEvent; infer_instance

/-! ### Section 1: Elementary grid edge properties -/

lemma mem_edgeSet_iff {N : ℕ} {e : Edge N} :
    e ∈ edgeSet N ↔ validEdge e := by
  simp [edgeSet]

lemma orientAdj_src_dst {N : ℕ} {e : Edge N} (he : e ∈ edgeSet N) :
    orientAdj e.1 (src e) (dst e) := by
  rw [mem_edgeSet_iff] at he
  rcases e with ⟨b, r, c⟩
  cases b
  · simp only [validEdge, Bool.false_eq_true, ↓reduceIte] at he
    simp [orientAdj, HAdj, src, dst, he]
  · simp only [validEdge, ↓reduceIte] at he
    simp [orientAdj, VAdj, src, dst, he]

lemma orientAdj_sum_eq {N : ℕ} {b : Bool} {u v : Cell N} (h : orientAdj b u v) :
    v.1.val + v.2.val = u.1.val + u.2.val + 1 := by
  cases b
  · simp only [orientAdj, Bool.false_eq_true, ↓reduceIte, HAdj] at h
    omega
  · simp only [orientAdj, ↓reduceIte, VAdj] at h
    omega

lemma src_ne_dst {N : ℕ} {e : Edge N} (he : e ∈ edgeSet N) : src e ≠ dst e := by
  intro h
  have hs := orientAdj_sum_eq (orientAdj_src_dst he)
  rw [h] at hs
  omega

lemma orientAdj_unique_dst {N : ℕ} {b : Bool} {u v₁ v₂ : Cell N}
    (h₁ : orientAdj b u v₁) (h₂ : orientAdj b u v₂) : v₁ = v₂ := by
  cases b
  · simp only [orientAdj, Bool.false_eq_true, ↓reduceIte, HAdj] at h₁ h₂
    ext
    · rw [h₁.1, h₂.1]
    · omega
  · simp only [orientAdj, ↓reduceIte, VAdj] at h₁ h₂
    ext
    · omega
    · rw [h₁.2, h₂.2]

lemma orientAdj_unique_src {N : ℕ} {b : Bool} {u₁ u₂ v : Cell N}
    (h₁ : orientAdj b u₁ v) (h₂ : orientAdj b u₂ v) : u₁ = u₂ := by
  cases b
  · simp only [orientAdj, Bool.false_eq_true, ↓reduceIte, HAdj] at h₁ h₂
    ext
    · rw [← h₁.1, ← h₂.1]
    · omega
  · simp only [orientAdj, ↓reduceIte, VAdj] at h₁ h₂
    ext
    · omega
    · rw [← h₁.2, ← h₂.2]

lemma edge_unique_of_endpoints {N : ℕ} {e₁ e₂ : Edge N}
    (h₁ : e₁ ∈ edgeSet N) (h₂ : e₂ ∈ edgeSet N)
    (hset : ({src e₁, dst e₁} : Finset (Cell N)) = {src e₂, dst e₂}) :
    e₁ = e₂ := by
  have ha₁ := orientAdj_src_dst h₁
  have ha₂ := orientAdj_src_dst h₂
  have hs₁ := orientAdj_sum_eq ha₁
  have hs₂ := orientAdj_sum_eq ha₂
  have hmem1 : src e₁ ∈ ({src e₂, dst e₂} : Finset (Cell N)) := by
    rw [← hset]; simp
  have hmem2 : dst e₁ ∈ ({src e₂, dst e₂} : Finset (Cell N)) := by
    rw [← hset]; simp
  simp only [mem_insert, mem_singleton] at hmem1 hmem2
  have hsrc : src e₁ = src e₂ := by
    rcases hmem1 with h | h
    · exact h
    · rcases hmem2 with h' | h'
      · rw [h, h'] at hs₁; omega
      · rw [h, h'] at hs₁; omega
  have hdst : dst e₁ = dst e₂ := by
    rcases hmem2 with h | h
    · rw [hsrc, h] at hs₁; omega
    · exact h
  rcases e₁ with ⟨b₁, x₁⟩
  rcases e₂ with ⟨b₂, x₂⟩
  simp only [src] at hsrc
  subst hsrc
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · simp only [orientAdj, Bool.false_eq_true, ↓reduceIte, HAdj, VAdj, src] at ha₁ ha₂
      rw [← hdst] at ha₂
      have h1 := congrArg Fin.val ha₁.1
      omega
    · simp only [orientAdj, Bool.false_eq_true, ↓reduceIte, HAdj, VAdj, src] at ha₁ ha₂
      rw [← hdst] at ha₂
      have h1 := congrArg Fin.val ha₂.1
      omega
    · rfl
  subst hb
  rfl

lemma nonAdj_iff_forall_not_badEvent {N : ℕ} (π : Equiv.Perm (Cell N)) :
    NonAdj π ↔ ∀ e ∈ edgeSet N, ¬ badEvent e π := by
  constructor
  · intro h e he hbad
    apply h
    refine ⟨src e, dst e, ?_⟩
    have ha := orientAdj_src_dst he
    unfold badEvent at hbad
    cases hb : e.1
    · rw [hb] at ha hbad
      simp only [orientAdj, Bool.false_eq_true, ↓reduceIte] at ha hbad
      exact Or.inl ⟨ha, hbad⟩
    · rw [hb] at ha hbad
      simp only [orientAdj, ↓reduceIte] at ha hbad
      exact Or.inr ⟨ha, hbad⟩
  · intro h ⟨x, y, hxy⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx : x.2.val + 1 < N := by have := y.2.isLt; have := h1.2; omega
      have he : (false, x) ∈ edgeSet N := by simp [edgeSet, validEdge, hx]
      have hy : dst (false, x) = y := by
        simp only [dst, Bool.false_eq_true, ↓reduceIte, dif_pos hx]
        exact Prod.ext h1.1.symm (Fin.ext h1.2.symm)
      exact h (false, x) he (by simpa [badEvent, orientAdj, src, hy] using h2)
    · have hx : x.1.val + 1 < N := by have := y.1.isLt; have := h1.1; omega
      have he : (true, x) ∈ edgeSet N := by simp [edgeSet, validEdge, hx]
      have hy : dst (true, x) = y := by
        simp only [dst, ↓reduceIte, dif_pos hx]
        exact Prod.ext (Fin.ext h1.1.symm) h1.2.symm
      exact h (true, x) he (by simpa [badEvent, orientAdj, src, hy] using h2)

lemma edgeSet_orient_card (N : ℕ) (b : Bool) :
    ((edgeSet N).filter (fun e => e.1 = b)).card = N * (N - 1) := by
  cases b
  · have hbij : ((edgeSet N).filter (fun e => e.1 = false)).card =
        (Finset.univ.filter (fun x : Cell N => x.2.val + 1 < N)).card := by
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        simp only [mem_filter, mem_edgeSet_iff, validEdge] at he
        rcases he with ⟨h1, h2⟩
        rw [h2] at h1
        simpa using h1
      · intro e₁ he₁ e₂ he₂ h
        simp only [mem_filter] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) h
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        exact ⟨(false, x), by simp [edgeSet, validEdge, hx], rfl⟩
    rw [hbij]
    have hprod : (Finset.univ.filter (fun x : Cell N => x.2.val + 1 < N)) =
        (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ.filter (fun c : Fin N => c.val + 1 < N)) := by
      ext x; simp
    rw [hprod, card_product, card_fin]
    congr 1
    have hlt : (Finset.univ.filter (fun c : Fin N => c.val + 1 < N)).card =
        (Finset.range (N - 1)).card := by
      refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc; simp at hc ⊢; omega
      · intro c₁ _ c₂ _ h; exact Fin.ext h
      · intro m hm
        simp only [mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
    rw [hlt, card_range]
  · have hbij : ((edgeSet N).filter (fun e => e.1 = true)).card =
        (Finset.univ.filter (fun x : Cell N => x.1.val + 1 < N)).card := by
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        simp only [mem_filter, mem_edgeSet_iff, validEdge] at he
        rcases he with ⟨h1, h2⟩
        rw [h2] at h1
        simpa using h1
      · intro e₁ he₁ e₂ he₂ h
        simp only [mem_filter] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) h
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        exact ⟨(true, x), by simp [edgeSet, validEdge, hx], rfl⟩
    rw [hbij]
    have hprod : (Finset.univ.filter (fun x : Cell N => x.1.val + 1 < N)) =
        (Finset.univ.filter (fun r : Fin N => r.val + 1 < N)) ×ˢ (Finset.univ : Finset (Fin N)) := by
      ext x; simp
    rw [hprod, card_product, card_fin, mul_comm]
    congr 1
    have hlt : (Finset.univ.filter (fun r : Fin N => r.val + 1 < N)).card =
        (Finset.range (N - 1)).card := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; simp at hr ⊢; omega
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro m hm
        simp only [mem_range] at hm
        exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
    rw [hlt, card_range]

lemma edgeSet_card (N : ℕ) : (edgeSet N).card = 2 * (N * (N - 1)) := by
  have hdisj : Disjoint ((edgeSet N).filter (fun e => e.1 = false))
      ((edgeSet N).filter (fun e => e.1 = true)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.false_ne_true h2.2
  have hunion : (edgeSet N) = ((edgeSet N).filter (fun e => e.1 = false)) ∪
      ((edgeSet N).filter (fun e => e.1 = true)) := by
    ext e
    simp only [mem_union, mem_filter]
    cases e.1 <;> simp
  rw [hunion, card_union_of_disjoint hdisj, edgeSet_orient_card N false, edgeSet_orient_card N true]
  ring

lemma incident_orient_edges_card_le {N : ℕ} (b : Bool) (x : Cell N) :
    ((edgeSet N).filter (fun e => e.1 = b ∧ (x = src e ∨ x = dst e))).card ≤ 2 := by
  have h1 : ((edgeSet N).filter (fun e => e.1 = b ∧ x = src e)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [mem_filter] at he₁ he₂
    rcases e₁ with ⟨b₁, x₁⟩
    rcases e₂ with ⟨b₂, x₂⟩
    simp only [src] at he₁ he₂
    have hb : b₁ = b₂ := he₁.2.1.trans he₂.2.1.symm
    have hx : x₁ = x₂ := he₁.2.2.symm.trans he₂.2.2
    rw [hb, hx]
  have h2 : ((edgeSet N).filter (fun e => e.1 = b ∧ x = dst e)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    simp only [mem_filter] at he₁ he₂
    have hb : e₁.1 = e₂.1 := he₁.2.1.trans he₂.2.1.symm
    have ha₁ := orientAdj_src_dst he₁.1
    have ha₂ := orientAdj_src_dst he₂.1
    rw [he₁.2.1, ← he₁.2.2] at ha₁
    rw [he₂.2.1, ← he₂.2.2] at ha₂
    have hsrc : src e₁ = src e₂ := orientAdj_unique_src ha₁ ha₂
    rcases e₁ with ⟨b₁, x₁⟩
    rcases e₂ with ⟨b₂, x₂⟩
    simp only [src] at hsrc
    simp only at hb
    rw [hb, hsrc]
  have hsub : (edgeSet N).filter (fun e => e.1 = b ∧ (x = src e ∨ x = dst e)) ⊆
      (edgeSet N).filter (fun e => e.1 = b ∧ x = src e) ∪
      (edgeSet N).filter (fun e => e.1 = b ∧ x = dst e) := by
    intro e he
    simp only [mem_filter, mem_union] at he ⊢
    rcases he.2.2 with hs | hd
    · exact Or.inl ⟨he.1, he.2.1, hs⟩
    · exact Or.inr ⟨he.1, he.2.1, hd⟩
  calc
    ((edgeSet N).filter (fun e => e.1 = b ∧ (x = src e ∨ x = dst e))).card
        ≤ (((edgeSet N).filter (fun e => e.1 = b ∧ x = src e)) ∪
           ((edgeSet N).filter (fun e => e.1 = b ∧ x = dst e))).card := card_le_card hsub
    _ ≤ ((edgeSet N).filter (fun e => e.1 = b ∧ x = src e)).card +
        ((edgeSet N).filter (fun e => e.1 = b ∧ x = dst e)).card := card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add h1 h2
    _ = 2 := rfl

lemma incident_edges_card_le {N : ℕ} (x : Cell N) :
    ((edgeSet N).filter (fun e => x = src e ∨ x = dst e)).card ≤ 4 := by
  have hsub : (edgeSet N).filter (fun e => x = src e ∨ x = dst e) ⊆
      (edgeSet N).filter (fun e => e.1 = false ∧ (x = src e ∨ x = dst e)) ∪
      (edgeSet N).filter (fun e => e.1 = true ∧ (x = src e ∨ x = dst e)) := by
    intro e he
    simp only [mem_filter, mem_union] at he ⊢
    cases hb : e.1
    · exact Or.inl ⟨he.1, rfl, he.2⟩
    · exact Or.inr ⟨he.1, rfl, he.2⟩
  calc
    ((edgeSet N).filter (fun e => x = src e ∨ x = dst e)).card
        ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add (incident_orient_edges_card_le false x)
        (incident_orient_edges_card_le true x)
    _ = 4 := rfl

/-! ### Section 2: Bonferroni inclusion-exclusion inequalities -/

lemma alternating_choose_sum (m r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) =
      if m = 0 then 1 else (-1 : ℝ) ^ r * ((m - 1).choose r : ℝ) := by
  cases m with
  | zero =>
    simp only [↓reduceIte]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_zero_succ]
      simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
      push_cast
      ring

lemma alternating_choose_le_ind (m K : ℕ) :
    ∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k * (m.choose k : ℝ) ≤
      (if m = 0 then (1 : ℝ) else 0) := by
  rw [alternating_choose_sum]
  split_ifs with hm
  · exact le_rfl
  · have hodd : (-1 : ℝ) ^ (2 * K + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hodd]
    have hnn : (0 : ℝ) ≤ ((m - 1).choose (2 * K + 1) : ℝ) := Nat.cast_nonneg _
    linarith

lemma ind_le_alternating_choose (m K : ℕ) :
    (if m = 0 then (1 : ℝ) else 0) ≤
      ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) := by
  rw [alternating_choose_sum]
  split_ifs with hm
  · exact le_rfl
  · have heven : (-1 : ℝ) ^ (2 * K) = 1 := by
      rw [pow_mul]; norm_num
    rw [heven, one_mul]
    exact Nat.cast_nonneg _

def momentSum (N k : ℕ) : ℕ :=
  ∑ T ∈ (edgeSet N).powersetCard k,
    (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card

lemma momentSum_eq_sum_choose (N k : ℕ) :
    (momentSum N k : ℝ) =
      ∑ π : Equiv.Perm (Cell N),
        (((edgeSet N).filter (fun e => badEvent e π)).card.choose k : ℝ) := by
  unfold momentSum
  push_cast
  have h1 : ∀ T ∈ (edgeSet N).powersetCard k,
      ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card : ℝ) =
      ∑ π : Equiv.Perm (Cell N), if ∀ e ∈ T, badEvent e π then (1 : ℝ) else 0 := by
    intro T _
    simp [Finset.sum_boole]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  have hsub : ∀ T ∈ (edgeSet N).powersetCard k,
      (∀ e ∈ T, badEvent e π) ↔ T ∈ ((edgeSet N).filter (fun e => badEvent e π)).powersetCard k := by
    intro T hT
    rw [mem_powersetCard] at hT ⊢
    constructor
    · intro h
      refine ⟨fun e he => mem_filter.mpr ⟨hT.1 he, h e he⟩, hT.2⟩
    · intro h e he
      exact (mem_filter.mp (h.1 he)).2
  have hsum : (∑ T ∈ (edgeSet N).powersetCard k, if ∀ e ∈ T, badEvent e π then (1 : ℝ) else 0) =
      (((edgeSet N).powersetCard k).filter (fun T => ∀ e ∈ T, badEvent e π)).card := by
    simp [Finset.sum_boole]
  rw [hsum]
  have heq : ((edgeSet N).powersetCard k).filter (fun T => ∀ e ∈ T, badEvent e π) =
      ((edgeSet N).filter (fun e => badEvent e π)).powersetCard k := by
    ext T
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun e he => mem_filter.mpr ⟨h1 he, h3 e he⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun e he => (mem_filter.mp (h1 he)).1, h2⟩, fun e he => (mem_filter.mp (h1 he)).2⟩
  rw [heq, card_powersetCard]

open Classical in
lemma nonAdj_card_eq_sum_ind (N : ℕ) :
    (((Finset.univ : Finset (Equiv.Perm (Cell N))).filter NonAdj).card : ℝ) =
      ∑ π : Equiv.Perm (Cell N),
        if ((edgeSet N).filter (fun e => badEvent e π)).card = 0 then (1 : ℝ) else 0 := by
  have h1 : (((Finset.univ : Finset (Equiv.Perm (Cell N))).filter NonAdj).card : ℝ) =
      ∑ π : Equiv.Perm (Cell N), if NonAdj π then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [h1]
  apply Finset.sum_congr rfl
  intro π _
  have hiff : NonAdj π ↔ ((edgeSet N).filter (fun e => badEvent e π)).card = 0 := by
    rw [nonAdj_iff_forall_not_badEvent, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [hiff]

lemma bonferroni_lower (N K : ℕ) :
    ∑ k ∈ Finset.range (2 * K + 2),
      (-1 : ℝ) ^ k * (momentSum N k : ℝ) / ((N * N).factorial : ℝ) ≤ f N N := by
  unfold f
  have hpos : (0 : ℝ) < ((N * N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  rw [nonAdj_card_eq_sum_ind]
  have hswap : ∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k * (momentSum N k : ℝ) =
      ∑ π : Equiv.Perm (Cell N),
        ∑ k ∈ Finset.range (2 * K + 2),
          (-1 : ℝ) ^ k * (((edgeSet N).filter (fun e => badEvent e π)).card.choose k : ℝ) := by
    simp_rw [momentSum_eq_sum_choose, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  exact Finset.sum_le_sum fun π _ => alternating_choose_le_ind _ K

lemma bonferroni_upper (N K : ℕ) :
    f N N ≤ ∑ k ∈ Finset.range (2 * K + 1),
      (-1 : ℝ) ^ k * (momentSum N k : ℝ) / ((N * N).factorial : ℝ) := by
  unfold f
  have hpos : (0 : ℝ) < ((N * N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hpos.le
  rw [nonAdj_card_eq_sum_ind]
  have hswap : ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * (momentSum N k : ℝ) =
      ∑ π : Equiv.Perm (Cell N),
        ∑ k ∈ Finset.range (2 * K + 1),
          (-1 : ℝ) ^ k * (((edgeSet N).filter (fun e => badEvent e π)).card.choose k : ℝ) := by
    simp_rw [momentSum_eq_sum_choose, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  exact Finset.sum_le_sum fun π _ => ind_le_alternating_choose _ K

/-! ### Section 3: Permutation restriction fiber cardinality -/

lemma card_perm_restrict_eq {α : Type*} [Fintype α] [DecidableEq α]
    (V : Finset α) (P : (V → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun π : Equiv.Perm α => P (fun x : V => π x.1))).card =
      (Finset.univ.filter (fun φ : V → α => Function.Injective φ ∧ P φ)).card *
        (Fintype.card α - V.card).factorial := by
  classical
  let A := Finset.univ.filter (fun π : Equiv.Perm α => P (fun x : V => π x.1))
  let B := Finset.univ.filter (fun φ : V → α => Function.Injective φ ∧ P φ)
  have hmaps : ∀ π ∈ A, (fun x : V => π x.1) ∈ B := by
    intro π hπ
    simp only [A, B, mem_filter, mem_univ, true_and] at hπ ⊢
    exact ⟨fun x y h => Subtype.ext (π.injective h), hπ⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [← Finset.sum_const_nat (m := (Fintype.card α - V.card).factorial)]
  intro φ hφ
  simp only [mem_filter, mem_univ, true_and] at hφ
  rcases hφ with ⟨hinj, hPφ⟩
  -- Build equivalence between the fiber and `{x // x ∉ V} ≃ {y // y ∉ image}`
  let img : Finset α := Finset.univ.image φ
  have himg_card : img.card = V.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  let fiber := A.filter (fun π => (fun x : V => π x.1) = φ)
  have hfiber_mem : ∀ π : Equiv.Perm α, π ∈ fiber ↔ ∀ x : V, π x.1 = φ x := by
    intro π
    simp only [fiber, A, mem_filter, mem_univ, true_and]
    constructor
    · intro h x; exact congrFun h.2 x
    · intro h
      have heq : (fun x : V => π x.1) = φ := funext h
      exact ⟨heq ▸ hPφ, heq⟩
  have hcard_eq : fiber.card = Fintype.card ({x : α // x ∉ V} ≃ {y : α // y ∉ img}) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨π, hπ⟩ =>
          { toFun := fun ⟨x, hx⟩ =>
              ⟨π x, by
                intro hmem
                simp only [img, mem_image, mem_univ, true_and] at hmem
                rcases hmem with ⟨v, hv⟩
                have hπv : π v.1 = φ v := (hfiber_mem π).mp hπ v
                have hx' : x = v.1 := π.injective (hv.symm.trans hπv.symm)
                exact hx (hx' ▸ v.2)⟩
            invFun := fun ⟨y, hy⟩ =>
              ⟨π.symm y, by
                intro hmem
                have hπv : π (π.symm y) = φ ⟨π.symm y, hmem⟩ :=
                  (hfiber_mem π).mp hπ ⟨π.symm y, hmem⟩
                rw [Equiv.apply_symm_apply] at hπv
                exact hy (mem_image.mpr ⟨⟨π.symm y, hmem⟩, mem_univ _, hπv.symm⟩)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y) }
        invFun := fun g =>
          let e : Equiv.Perm α :=
            { toFun := fun x => if hx : x ∈ V then φ ⟨x, hx⟩ else (g ⟨x, hx⟩).1
              invFun := fun y =>
                if hy : y ∈ img then (Classical.choose (mem_image.mp hy)).1
                else (g.symm ⟨y, hy⟩).1
              left_inv := fun x => by
                by_cases hx : x ∈ V
                · simp only [dif_pos hx]
                  have hymem : φ ⟨x, hx⟩ ∈ img := mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, rfl⟩
                  simp only [dif_pos hymem]
                  have hc := (Classical.choose_spec (mem_image.mp hymem)).2
                  exact congrArg Subtype.val (hinj hc)
                · simp only [dif_neg hx]
                  have hy : (g ⟨x, hx⟩).1 ∉ img := (g ⟨x, hx⟩).2
                  simp only [dif_neg hy, Subtype.coe_eta, Equiv.symm_apply_apply]
              right_inv := fun y => by
                by_cases hy : y ∈ img
                · simp only [dif_pos hy]
                  have hv_mem : (Classical.choose (mem_image.mp hy)).1 ∈ V :=
                    (Classical.choose (mem_image.mp hy)).2
                  rw [dif_pos hv_mem]
                  exact (Classical.choose_spec (mem_image.mp hy)).2
                · simp only [dif_neg hy]
                  have hx : (g.symm ⟨y, hy⟩).1 ∉ V := (g.symm ⟨y, hy⟩).2
                  simp only [dif_neg hx, Subtype.coe_eta, Equiv.apply_symm_apply] }
          ⟨e, (hfiber_mem e).mpr (fun ⟨x, hx⟩ => by simp [e, hx])⟩
        left_inv := fun ⟨π, hπ⟩ => by
          apply Subtype.ext
          ext x
          by_cases hx : x ∈ V
          · simp only [Equiv.coe_fn_mk, dif_pos hx]
            exact ((hfiber_mem π).mp hπ ⟨x, hx⟩).symm
          · simp [hx]
        right_inv := fun g => by
          ext ⟨x, hx⟩
          simp [hx] }
  rw [hcard_eq]
  have hc1 : Fintype.card {x : α // x ∉ V} = Fintype.card α - V.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hc2 : Fintype.card {y : α // y ∉ img} = Fintype.card α - V.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, himg_card]
  have heq1 : {x : α // x ∉ V} ≃ Fin (Fintype.card α - V.card) := Fintype.equivFinOfCardEq hc1
  have heq2 : {y : α // y ∉ img} ≃ Fin (Fintype.card α - V.card) := Fintype.equivFinOfCardEq hc2
  rw [Fintype.card_congr (Equiv.equivCongr heq1 heq2), Fintype.card_perm, Fintype.card_fin]

/-! ### Section 4: Splitting `momentSum` into vertex-disjoint and overlapping sets -/

def verts {N : ℕ} (T : Finset (Edge N)) : Finset (Cell N) :=
  T.biUnion (fun e => {src e, dst e})

lemma verts_card_le {N : ℕ} (T : Finset (Edge N)) : (verts T).card ≤ 2 * T.card := by
  unfold verts
  calc
    (T.biUnion (fun e => ({src e, dst e} : Finset (Cell N)))).card
        ≤ ∑ e ∈ T, ({src e, dst e} : Finset (Cell N)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ T, 2 := Finset.sum_le_sum fun e _ => Finset.card_le_two
    _ = 2 * T.card := by simp [mul_comm]

def goodSets (N k : ℕ) : Finset (Finset (Edge N)) :=
  ((edgeSet N).powersetCard k).filter (fun T => (verts T).card = 2 * k)

def badSets (N k : ℕ) : Finset (Finset (Edge N)) :=
  ((edgeSet N).powersetCard k).filter (fun T => (verts T).card < 2 * k)

def goodSum (N k : ℕ) : ℕ :=
  ∑ T ∈ goodSets N k,
    (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card

def badSum (N k : ℕ) : ℕ :=
  ∑ T ∈ badSets N k,
    (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card

lemma momentSum_eq_good_add_bad (N k : ℕ) :
    momentSum N k = goodSum N k + badSum N k := by
  unfold momentSum goodSum badSum goodSets badSets
  have hdisj : Disjoint (((edgeSet N).powersetCard k).filter (fun T => (verts T).card = 2 * k))
      (((edgeSet N).powersetCard k).filter (fun T => (verts T).card < 2 * k)) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    simp only [mem_filter] at h1 h2
    omega
  have hunion : (edgeSet N).powersetCard k =
      (((edgeSet N).powersetCard k).filter (fun T => (verts T).card = 2 * k)) ∪
      (((edgeSet N).powersetCard k).filter (fun T => (verts T).card < 2 * k)) := by
    ext T
    simp only [mem_union, mem_filter]
    constructor
    · intro hT
      have hle : (verts T).card ≤ 2 * k := by
        have := verts_card_le T
        rw [(mem_powersetCard.mp hT).2] at this
        exact this
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr ⟨hT, hlt⟩
      · exact Or.inl ⟨hT, heq⟩
    · rintro (⟨hT, _⟩ | ⟨hT, _⟩) <;> exact hT
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj]

/-! ### Section 5: Main term `goodSum N k / (N^2)! → 2^k / k!` -/

def IsDisjointTuple {N k : ℕ} (L : Fin k → Edge N) : Prop :=
  (∀ i, L i ∈ edgeSet N) ∧
  ∀ i j : Fin k, i ≠ j → Disjoint ({src (L i), dst (L i)} : Finset (Cell N)) {src (L j), dst (L j)}

instance {N k : ℕ} : DecidablePred (@IsDisjointTuple N k) := fun L => by
  unfold IsDisjointTuple; infer_instance

def goodTuples (N k : ℕ) : Finset (Fin k → Edge N) :=
  Finset.univ.filter IsDisjointTuple

lemma isDisjointTuple_injective {N k : ℕ} {L : Fin k → Edge N} (hL : IsDisjointTuple L) :
    Function.Injective L := by
  intro i j hij
  by_contra hne
  have hd := hL.2 i j hne
  have hmem : src (L i) ∈ ({src (L i), dst (L i)} : Finset (Cell N)) := by simp
  have hmem' : src (L i) ∈ ({src (L j), dst (L j)} : Finset (Cell N)) := by rw [hij]; simp
  exact Finset.disjoint_left.mp hd hmem hmem'

lemma verts_card_eq_two_mul_iff {N k : ℕ} {T : Finset (Edge N)}
    (hTsub : T ⊆ edgeSet N) (hTcard : T.card = k) :
    (verts T).card = 2 * k ↔
      ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ →
        Disjoint ({src e₁, dst e₁} : Finset (Cell N)) {src e₂, dst e₂} := by
  have hpair : ∀ e ∈ T, ({src e, dst e} : Finset (Cell N)).card = 2 := fun e he =>
    Finset.card_pair (src_ne_dst (hTsub he))
  constructor
  · intro hcard e₁ he₁ e₂ he₂ hne
    by_contra hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hv₁, hv₂⟩ := hnd
    have hlt : (({src e₁, dst e₁} : Finset (Cell N)) ∪ {src e₂, dst e₂}).card < 4 := by
      have h1 := Finset.card_union_add_card_inter ({src e₁, dst e₁} : Finset (Cell N))
        {src e₂, dst e₂}
      have hpos : 1 ≤ (({src e₁, dst e₁} : Finset (Cell N)) ∩ {src e₂, dst e₂}).card :=
        Finset.card_pos.mpr ⟨v, mem_inter.mpr ⟨hv₁, hv₂⟩⟩
      rw [hpair e₁ he₁, hpair e₂ he₂] at h1
      omega
    let T' := (T.erase e₁).erase e₂
    have hsplit : T = insert e₁ (insert e₂ T') := by
      ext e
      simp only [T', mem_insert, mem_erase]
      by_cases h1 : e = e₁
      · subst h1; simp [he₁]
      · by_cases h2 : e = e₂
        · subst h2; simp [he₂]
        · simp [h1, h2]
    have hT'card : T'.card + 2 = k := by
      have he₂' : e₂ ∈ T.erase e₁ := mem_erase.mpr ⟨hne.symm, he₂⟩
      have h1 : (T.erase e₁).card + 1 = T.card := Finset.card_erase_add_one he₁
      have h2 : T'.card + 1 = (T.erase e₁).card := Finset.card_erase_add_one he₂'
      omega
    have hvsplit : verts T = ({src e₁, dst e₁} ∪ {src e₂, dst e₂}) ∪ verts T' := by
      unfold verts
      rw [hsplit, biUnion_insert, biUnion_insert, Finset.union_assoc]
    have hle : (verts T).card < 2 * k := by
      rw [hvsplit]
      calc
        ((({src e₁, dst e₁} ∪ {src e₂, dst e₂}) : Finset (Cell N)) ∪ verts T').card
            ≤ ({src e₁, dst e₁} ∪ {src e₂, dst e₂} : Finset (Cell N)).card + (verts T').card :=
              Finset.card_union_le _ _
        _ < 4 + 2 * T'.card := by
          have := verts_card_le T'
          omega
        _ = 2 * k := by omega
    omega
  · intro hdisj
    unfold verts
    rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hdisj e₁ he₁ e₂ he₂ hne)]
    rw [Finset.sum_congr rfl (fun e he => hpair e he)]
    simp [hTcard, mul_comm]

lemma card_goodTuples_eq (N k : ℕ) :
    (goodTuples N k).card = k.factorial * (goodSets N k).card := by
  classical
  have hmaps : ∀ L ∈ goodTuples N k, (Finset.univ.image L) ∈ goodSets N k := by
    intro L hL
    simp only [goodTuples, goodSets, mem_filter, mem_univ, true_and, mem_powersetCard] at hL ⊢
    have hinj := isDisjointTuple_injective hL
    have hsub : Finset.univ.image L ⊆ edgeSet N := by
      intro e he
      rcases mem_image.mp he with ⟨i, _, rfl⟩
      exact hL.1 i
    have hcard : (Finset.univ.image L).card = k := by
      rw [Finset.card_image_of_injective _ hinj, card_fin]
    refine ⟨⟨hsub, hcard⟩, (verts_card_eq_two_mul_iff hsub hcard).mpr ?_⟩
    intro e₁ he₁ e₂ he₂ hne
    rcases mem_image.mp he₁ with ⟨i, _, rfl⟩
    rcases mem_image.mp he₂ with ⟨j, _, rfl⟩
    exact hL.2 i j (fun hij => hne (congrArg L hij))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [mul_comm, ← Finset.sum_const_nat (m := k.factorial)]
  intro T hT
  simp only [goodSets, mem_filter, mem_powersetCard] at hT
  rcases hT with ⟨⟨hTsub, hTcard⟩, hTverts⟩
  have hTdisj := (verts_card_eq_two_mul_iff hTsub hTcard).mp hTverts
  -- Fix one bijection `e0 : Fin k ≃ T`
  let e0 : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  let fiber := (goodTuples N k).filter (fun L => Finset.univ.image L = T)
  have hcard_eq : fiber.card = Fintype.card (Equiv.Perm (Fin k)) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨L, hL⟩ =>
          have hL' := mem_filter.mp hL
          have hLgood : IsDisjointTuple L := (mem_filter.mp hL'.1).2
          have hLimg : Finset.univ.image L = T := hL'.2
          have hinj : Function.Injective L := isDisjointTuple_injective hLgood
          let toT : Fin k → T := fun i => ⟨L i, hLimg ▸ mem_image_of_mem L (mem_univ i)⟩
          have hbij : Function.Bijective toT := by
            refine (Fintype.bijective_iff_injective_and_card toT).mpr ⟨?_, ?_⟩
            · intro i j hij; exact hinj (congrArg Subtype.val hij)
            · rw [Fintype.card_fin, Fintype.card_coe, hTcard]
          (Equiv.ofBijective toT hbij).trans e0.symm
        invFun := fun σ =>
          let L : Fin k → Edge N := fun i => (e0 (σ i)).1
          have hLgood : IsDisjointTuple L := by
            refine ⟨fun i => hTsub (e0 (σ i)).2, fun i j hij => ?_⟩
            apply hTdisj _ (e0 (σ i)).2 _ (e0 (σ j)).2
            intro heq
            exact hij (σ.injective (e0.injective (Subtype.ext heq)))
          have hLimg : Finset.univ.image L = T := by
            ext x
            simp only [mem_image, mem_univ, true_and, L]
            constructor
            · rintro ⟨i, rfl⟩; exact (e0 (σ i)).2
            · intro hx
              exact ⟨σ.symm (e0.symm ⟨x, hx⟩), by simp⟩
          ⟨L, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hLgood⟩, hLimg⟩⟩
        left_inv := fun ⟨L, hL⟩ => by
          apply Subtype.ext; funext i; simp [Equiv.ofBijective]
        right_inv := fun σ => by
          ext i; simp }
  rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]

lemma card_goodTuples_bounds (N k : ℕ) :
    (2 * (N * (N - 1)) - 8 * k) ^ k ≤ (goodTuples N k).card ∧
    (goodTuples N k).card ≤ (2 * (N * (N - 1))) ^ k := by
  induction k with
  | zero =>
    have h1 : (goodTuples N 0).card = 1 := by
      have heq : goodTuples N 0 = Finset.univ := by
        ext L; simp [goodTuples, IsDisjointTuple]
      rw [heq]; simp
    simp [h1]
  | succ k ih =>
    -- Project `L : Fin (k+1) → Edge N` to `Fin.init L : Fin k → Edge N`
    let proj : (Fin (k + 1) → Edge N) → (Fin k → Edge N) := fun L i => L i.castSucc
    have hmaps : ∀ L ∈ goodTuples N (k + 1), proj L ∈ goodTuples N k := by
      intro L hL
      simp only [goodTuples, mem_filter, mem_univ, true_and, IsDisjointTuple] at hL ⊢
      exact ⟨fun i => hL.1 i.castSucc, fun i j hij =>
        hL.2 i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective k h))⟩
    have hfiber : ∀ L₀ ∈ goodTuples N k,
        let used : Finset (Cell N) := Finset.univ.biUnion (fun i : Fin k => {src (L₀ i), dst (L₀ i)})
        ((goodTuples N (k + 1)).filter (fun L => proj L = L₀)).card =
          ((edgeSet N).filter (fun e => src e ∉ used ∧ dst e ∉ used)).card := by
      intro L₀ hL₀ used
      simp only [goodTuples, mem_filter, mem_univ, true_and] at hL₀
      refine Finset.card_bij (fun L _ => L (Fin.last k)) ?_ ?_ ?_
      · intro L hL
        simp only [mem_filter, goodTuples, mem_univ, true_and] at hL
        rcases hL with ⟨hLg, hLp⟩
        refine mem_filter.mpr ⟨hLg.1 (Fin.last k), ?_, ?_⟩
        · intro hs
          simp only [used, mem_biUnion, mem_univ, true_and] at hs
          rcases hs with ⟨i, hi⟩
          have hd := hLg.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i).ne
          have hli : L i.castSucc = L₀ i := congrFun hLp i
          rw [hli] at hd
          exact Finset.disjoint_left.mp hd hi (by simp)
        · intro hd'
          simp only [used, mem_biUnion, mem_univ, true_and] at hd'
          rcases hd' with ⟨i, hi⟩
          have hd := hLg.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i).ne
          have hli : L i.castSucc = L₀ i := congrFun hLp i
          rw [hli] at hd
          exact Finset.disjoint_left.mp hd hi (by simp)
      · intro L₁ hL₁ L₂ hL₂ hlast
        simp only [mem_filter] at hL₁ hL₂
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact hlast
        · intro j
          exact (congrFun hL₁.2 j).trans (congrFun hL₂.2 j).symm
      · intro e he
        simp only [mem_filter] at he
        refine ⟨Fin.snoc L₀ e, ?_, by simp⟩
        simp only [mem_filter, goodTuples, mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, by funext i; simp [proj]⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using he.1
          · intro j; simpa using hL₀.1 j
        · intro i j
          refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
          · intro hij; exact (hij rfl).elim
          · intro j' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [mem_insert, mem_singleton] at hv1
            rcases hv1 with rfl | rfl
            · exact he.2.1 (mem_biUnion.mpr ⟨j', mem_univ _, hv2⟩)
            · exact he.2.2 (mem_biUnion.mpr ⟨j', mem_univ _, hv2⟩)
          · intro i' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]
            intro v hv1 hv2
            simp only [mem_insert, mem_singleton] at hv1
            rcases hv1 with rfl | rfl
            · exact he.2.1 (mem_biUnion.mpr ⟨i', mem_univ _, hv2⟩)
            · exact he.2.2 (mem_biUnion.mpr ⟨i', mem_univ _, hv2⟩)
          · intro j' i' hij
            simp only [Fin.snoc_castSucc]
            exact hL₀.2 i' j' (fun h => hij (congrArg Fin.castSucc h))
    have hused_le : ∀ L₀ : Fin k → Edge N,
        (Finset.univ.biUnion (fun i : Fin k => ({src (L₀ i), dst (L₀ i)} : Finset (Cell N)))).card ≤ 2 * k := by
      intro L₀
      calc
        (Finset.univ.biUnion (fun i : Fin k => ({src (L₀ i), dst (L₀ i)} : Finset (Cell N)))).card
            ≤ ∑ i : Fin k, ({src (L₀ i), dst (L₀ i)} : Finset (Cell N)).card := card_biUnion_le
        _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * k := by simp [mul_comm]
    have hbad_edges_le : ∀ U : Finset (Cell N),
        ((edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U)).card ≤ 4 * U.card := by
      intro U
      have hsub : (edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U) ⊆
          U.biUnion (fun x => (edgeSet N).filter (fun e => x = src e ∨ x = dst e)) := by
        intro e he
        simp only [mem_filter, mem_biUnion] at he ⊢
        rcases he.2 with hs | hd
        · exact ⟨src e, hs, he.1, Or.inl rfl⟩
        · exact ⟨dst e, hd, he.1, Or.inr rfl⟩
      calc
        ((edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U)).card
            ≤ (U.biUnion (fun x => (edgeSet N).filter (fun e => x = src e ∨ x = dst e))).card :=
              card_le_card hsub
        _ ≤ ∑ x ∈ U, ((edgeSet N).filter (fun e => x = src e ∨ x = dst e)).card := card_biUnion_le
        _ ≤ ∑ _x ∈ U, 4 := Finset.sum_le_sum fun x _ => incident_edges_card_le x
        _ = 4 * U.card := by simp [mul_comm]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    constructor
    · have hlo : ∀ L₀ ∈ goodTuples N k,
          2 * (N * (N - 1)) - 8 * (k + 1) ≤
            ((goodTuples N (k + 1)).filter (fun L => proj L = L₀)).card := by
        intro L₀ hL₀
        rw [hfiber L₀ hL₀]
        let U := Finset.univ.biUnion (fun i : Fin k => ({src (L₀ i), dst (L₀ i)} : Finset (Cell N)))
        have hcomp : ((edgeSet N).filter (fun e => src e ∉ U ∧ dst e ∉ U)).card +
            ((edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U)).card = (edgeSet N).card := by
          have hnot : (edgeSet N).filter (fun e => src e ∉ U ∧ dst e ∉ U) =
              (edgeSet N).filter (fun e => ¬ (src e ∈ U ∨ dst e ∈ U)) := by
            ext e; simp [not_or]
          rw [hnot, add_comm]
          exact Finset.card_filter_add_card_filter_not _
        have hbad := hbad_edges_le U
        have hU : U.card ≤ 2 * k := hused_le L₀
        rw [edgeSet_card] at hcomp
        change 2 * (N * (N - 1)) - 8 * (k + 1) ≤
          ((edgeSet N).filter (fun e => src e ∉ U ∧ dst e ∉ U)).card
        omega
      calc
        (2 * (N * (N - 1)) - 8 * (k + 1)) ^ (k + 1)
            = (2 * (N * (N - 1)) - 8 * (k + 1)) ^ k * (2 * (N * (N - 1)) - 8 * (k + 1)) := pow_succ _ _
        _ ≤ (2 * (N * (N - 1)) - 8 * k) ^ k * (2 * (N * (N - 1)) - 8 * (k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
        _ ≤ (goodTuples N k).card * (2 * (N * (N - 1)) - 8 * (k + 1)) :=
            Nat.mul_le_mul_right _ ih.1
        _ = ∑ _L₀ ∈ goodTuples N k, (2 * (N * (N - 1)) - 8 * (k + 1)) := by simp
        _ ≤ ∑ L₀ ∈ goodTuples N k, ((goodTuples N (k + 1)).filter (fun L => proj L = L₀)).card :=
            Finset.sum_le_sum hlo
    · have hhi : ∀ L₀ ∈ goodTuples N k,
          ((goodTuples N (k + 1)).filter (fun L => proj L = L₀)).card ≤ 2 * (N * (N - 1)) := by
        intro L₀ hL₀
        rw [hfiber L₀ hL₀]
        exact (Finset.card_filter_le _ _).trans_eq (edgeSet_card N)
      calc
        ∑ L₀ ∈ goodTuples N k, ((goodTuples N (k + 1)).filter (fun L => proj L = L₀)).card
            ≤ ∑ _L₀ ∈ goodTuples N k, 2 * (N * (N - 1)) := Finset.sum_le_sum hhi
        _ = (goodTuples N k).card * (2 * (N * (N - 1))) := by simp
        _ ≤ (2 * (N * (N - 1))) ^ k * (2 * (N * (N - 1))) := Nat.mul_le_mul_right _ ih.2
        _ = (2 * (N * (N - 1))) ^ (k + 1) := (pow_succ _ _).symm

/-- For fixed orientations `b : Fin k → Bool`, count pairwise vertex-disjoint `k`-tuples of edges
matching those orientations. -/
def goodOrientTuples (N k : ℕ) (b : Fin k → Bool) : Finset (Fin k → Edge N) :=
  (goodTuples N k).filter (fun M => ∀ i, (M i).1 = b i)

lemma card_goodOrientTuples_bounds (N k : ℕ) (b : Fin k → Bool) :
    (N * (N - 1) - 4 * k) ^ k ≤ (goodOrientTuples N k b).card ∧
    (goodOrientTuples N k b).card ≤ (N * (N - 1)) ^ k := by
  induction k with
  | zero =>
    have h1 : (goodOrientTuples N 0 b).card = 1 := by
      have heq : goodOrientTuples N 0 b = Finset.univ := by
        ext M; simp [goodOrientTuples, goodTuples, IsDisjointTuple]
      rw [heq]; simp
    simp [h1]
  | succ k ih =>
    let b0 : Fin k → Bool := fun i => b i.castSucc
    let proj : (Fin (k + 1) → Edge N) → (Fin k → Edge N) := fun M i => M i.castSucc
    have hmaps : ∀ M ∈ goodOrientTuples N (k + 1) b, proj M ∈ goodOrientTuples N k b0 := by
      intro M hM
      simp only [goodOrientTuples, goodTuples, mem_filter, mem_univ, true_and, IsDisjointTuple] at hM ⊢
      exact ⟨⟨fun i => hM.1.1 i.castSucc, fun i j hij =>
        hM.1.2 i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective k h))⟩,
        fun i => hM.2 i.castSucc⟩
    have hfiber : ∀ M₀ ∈ goodOrientTuples N k b0,
        let used : Finset (Cell N) := Finset.univ.biUnion (fun i : Fin k => {src (M₀ i), dst (M₀ i)})
        ((goodOrientTuples N (k + 1) b).filter (fun M => proj M = M₀)).card =
          ((edgeSet N).filter (fun e => e.1 = b (Fin.last k) ∧ src e ∉ used ∧ dst e ∉ used)).card := by
      intro M₀ hM₀ used
      simp only [goodOrientTuples, goodTuples, mem_filter, mem_univ, true_and] at hM₀
      refine Finset.card_bij (fun M _ => M (Fin.last k)) ?_ ?_ ?_
      · intro M hM
        simp only [mem_filter, goodOrientTuples, goodTuples, mem_univ, true_and] at hM
        rcases hM with ⟨⟨hMg, hMb⟩, hMp⟩
        refine mem_filter.mpr ⟨hMg.1 (Fin.last k), hMb (Fin.last k), ?_, ?_⟩
        · intro hs
          rcases mem_biUnion.mp hs with ⟨i, _, hi⟩
          have hd := hMg.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i).ne
          have hmi : M i.castSucc = M₀ i := congrFun hMp i
          rw [hmi] at hd
          exact Finset.disjoint_left.mp hd hi (by simp)
        · intro hs
          rcases mem_biUnion.mp hs with ⟨i, _, hi⟩
          have hd := hMg.2 i.castSucc (Fin.last k) (Fin.castSucc_lt_last i).ne
          have hmi : M i.castSucc = M₀ i := congrFun hMp i
          rw [hmi] at hd
          exact Finset.disjoint_left.mp hd hi (by simp)
      · intro M₁ hM₁ M₂ hM₂ hlast
        simp only [mem_filter] at hM₁ hM₂
        funext i
        refine Fin.lastCases hlast (fun j => (congrFun hM₁.2 j).trans (congrFun hM₂.2 j).symm) i
      · intro e he
        simp only [mem_filter] at he
        refine ⟨Fin.snoc M₀ e, ?_, by simp⟩
        simp only [mem_filter, goodOrientTuples, goodTuples, mem_univ, true_and]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by funext i; simp [proj]⟩
        · intro i
          refine Fin.lastCases (by simpa using he.1) (fun j => by simpa using hM₀.1.1 j) i
        · intro i j
          refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
          · intro hij; exact (hij rfl).elim
          · intro j' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [mem_insert, mem_singleton] at hv1
            rcases hv1 with rfl | rfl
            · exact he.2.2.1 (mem_biUnion.mpr ⟨j', mem_univ _, hv2⟩)
            · exact he.2.2.2 (mem_biUnion.mpr ⟨j', mem_univ _, hv2⟩)
          · intro i' _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]
            intro v hv1 hv2
            simp only [mem_insert, mem_singleton] at hv1
            rcases hv1 with rfl | rfl
            · exact he.2.2.1 (mem_biUnion.mpr ⟨i', mem_univ _, hv2⟩)
            · exact he.2.2.2 (mem_biUnion.mpr ⟨i', mem_univ _, hv2⟩)
          · intro j' i' hij
            simp only [Fin.snoc_castSucc]
            exact hM₀.1.2 i' j' (fun h => hij (congrArg Fin.castSucc h))
        · intro i
          refine Fin.lastCases (by simpa using he.2.1) (fun j => by simpa using hM₀.2 j) i
    have hused_le : ∀ M₀ : Fin k → Edge N,
        (Finset.univ.biUnion (fun i : Fin k => ({src (M₀ i), dst (M₀ i)} : Finset (Cell N)))).card ≤ 2 * k := by
      intro M₀
      calc
        _ ≤ ∑ i : Fin k, ({src (M₀ i), dst (M₀ i)} : Finset (Cell N)).card := card_biUnion_le
        _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
        _ = 2 * k := by simp [mul_comm]
    have hbad_edges_le : ∀ (bk : Bool) (U : Finset (Cell N)),
        ((edgeSet N).filter (fun e => e.1 = bk ∧ (src e ∈ U ∨ dst e ∈ U))).card ≤ 2 * U.card := by
      intro bk U
      have hsub : (edgeSet N).filter (fun e => e.1 = bk ∧ (src e ∈ U ∨ dst e ∈ U)) ⊆
          U.biUnion (fun x => (edgeSet N).filter (fun e => e.1 = bk ∧ (x = src e ∨ x = dst e))) := by
        intro e he
        simp only [mem_filter, mem_biUnion] at he ⊢
        rcases he.2.2 with hs | hd
        · exact ⟨src e, hs, he.1, he.2.1, Or.inl rfl⟩
        · exact ⟨dst e, hd, he.1, he.2.1, Or.inr rfl⟩
      calc
        _ ≤ (U.biUnion (fun x => (edgeSet N).filter (fun e => e.1 = bk ∧ (x = src e ∨ x = dst e)))).card :=
              card_le_card hsub
        _ ≤ ∑ x ∈ U, ((edgeSet N).filter (fun e => e.1 = bk ∧ (x = src e ∨ x = dst e))).card := card_biUnion_le
        _ ≤ ∑ _x ∈ U, 2 := Finset.sum_le_sum fun x _ => incident_orient_edges_card_le bk x
        _ = 2 * U.card := by simp [mul_comm]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    constructor
    · have hlo : ∀ M₀ ∈ goodOrientTuples N k b0,
          N * (N - 1) - 4 * (k + 1) ≤
            ((goodOrientTuples N (k + 1) b).filter (fun M => proj M = M₀)).card := by
        intro M₀ hM₀
        rw [hfiber M₀ hM₀]
        let U := Finset.univ.biUnion (fun i : Fin k => ({src (M₀ i), dst (M₀ i)} : Finset (Cell N)))
        let Eb := (edgeSet N).filter (fun e => e.1 = b (Fin.last k))
        have hf1 : (edgeSet N).filter (fun e => e.1 = b (Fin.last k) ∧ src e ∉ U ∧ dst e ∉ U) =
            Eb.filter (fun e => ¬ (src e ∈ U ∨ dst e ∈ U)) := by
          ext e; simp [Eb, not_or, and_assoc]
        have hf2 : (edgeSet N).filter (fun e => e.1 = b (Fin.last k) ∧ (src e ∈ U ∨ dst e ∈ U)) =
            Eb.filter (fun e => src e ∈ U ∨ dst e ∈ U) := by
          ext e; simp [Eb, and_assoc]
        have hcomp := Finset.card_filter_add_card_filter_not (s := Eb)
          (p := fun e => src e ∈ U ∨ dst e ∈ U)
        rw [← hf1, ← hf2] at hcomp
        have hEb : Eb.card = N * (N - 1) := edgeSet_orient_card N _
        have hbad := hbad_edges_le (b (Fin.last k)) U
        have hU : U.card ≤ 2 * k := hused_le M₀
        change N * (N - 1) - 4 * (k + 1) ≤
          ((edgeSet N).filter (fun e => e.1 = b (Fin.last k) ∧ src e ∉ U ∧ dst e ∉ U)).card
        omega
      calc
        (N * (N - 1) - 4 * (k + 1)) ^ (k + 1)
            = (N * (N - 1) - 4 * (k + 1)) ^ k * (N * (N - 1) - 4 * (k + 1)) := pow_succ _ _
        _ ≤ (N * (N - 1) - 4 * k) ^ k * (N * (N - 1) - 4 * (k + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
        _ ≤ (goodOrientTuples N k b0).card * (N * (N - 1) - 4 * (k + 1)) :=
            Nat.mul_le_mul_right _ (ih b0).1
        _ = ∑ _M₀ ∈ goodOrientTuples N k b0, (N * (N - 1) - 4 * (k + 1)) := by simp
        _ ≤ _ := Finset.sum_le_sum hlo
    · have hhi : ∀ M₀ ∈ goodOrientTuples N k b0,
          ((goodOrientTuples N (k + 1) b).filter (fun M => proj M = M₀)).card ≤ N * (N - 1) := by
        intro M₀ hM₀
        rw [hfiber M₀ hM₀]
        have hsub : (edgeSet N).filter (fun e => e.1 = b (Fin.last k) ∧ src e ∉
            Finset.univ.biUnion (fun i : Fin k => ({src (M₀ i), dst (M₀ i)} : Finset (Cell N))) ∧
            dst e ∉ Finset.univ.biUnion (fun i : Fin k => ({src (M₀ i), dst (M₀ i)} : Finset (Cell N)))) ⊆
            (edgeSet N).filter (fun e => e.1 = b (Fin.last k)) := by
          intro e he; simp only [mem_filter] at he ⊢; exact ⟨he.1, he.2.1⟩
        exact (card_le_card hsub).trans_eq (edgeSet_orient_card N _)
      calc
        _ ≤ ∑ _M₀ ∈ goodOrientTuples N k b0, N * (N - 1) := Finset.sum_le_sum hhi
        _ = (goodOrientTuples N k b0).card * (N * (N - 1)) := by simp
        _ ≤ (N * (N - 1)) ^ k * (N * (N - 1)) := Nat.mul_le_mul_right _ (ih b0).2
        _ = (N * (N - 1)) ^ (k + 1) := (pow_succ _ _).symm

lemma card_perm_goodSet_bounds {N k : ℕ} {T : Finset (Edge N)} (hT : T ∈ goodSets N k) :
    (N * (N - 1) - 4 * k) ^ k * (N * N - 2 * k).factorial ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card ∧
    (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card ≤
      (N * (N - 1)) ^ k * (N * N - 2 * k).factorial := by
  classical
  simp only [goodSets, mem_filter, mem_powersetCard] at hT
  rcases hT with ⟨⟨hTsub, hTcard⟩, hTverts⟩
  have hTdisj := (verts_card_eq_two_mul_iff hTsub hTcard).mp hTverts
  let V := verts T
  let P : (V → Cell N) → Prop := fun φ =>
    ∀ e (he : e ∈ T),
      orientAdj e.1
        (φ ⟨src e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
        (φ ⟨dst e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
  have heq_filter :
      Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π) =
      Finset.univ.filter (fun π : Equiv.Perm (Cell N) => P (fun x : V => π x.1)) := by
    ext π; simp [P, badEvent]
  rw [heq_filter, card_perm_restrict_eq V P]
  have hcardV : Fintype.card (Cell N) - V.card = N * N - 2 * k := by
    simp [Cell, V, hTverts]
  rw [hcardV]
  -- Enumerate `T` by a disjoint tuple `L : Fin k → Edge N`
  let e0 : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  let L : Fin k → Edge N := fun i => (e0 i).1
  let b : Fin k → Bool := fun i => (L i).1
  -- Show the injective valid maps `φ : V → Cell N` are in bijection with `goodOrientTuples N k b`
  have hbij : (Finset.univ.filter (fun φ : V → Cell N => Function.Injective φ ∧ P φ)).card =
      (goodOrientTuples N k b).card := by
    refine Finset.card_bij
      (fun φ _ i => (b i, φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩))
      ?_ ?_ ?_
    · intro φ hφ
      simp only [mem_filter, mem_univ, true_and] at hφ
      rcases hφ with ⟨hinj, hPφ⟩
      simp only [goodOrientTuples, goodTuples, mem_filter, mem_univ, true_and, IsDisjointTuple]
      have hvalid : ∀ i : Fin k,
          (b i, φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩) ∈ edgeSet N ∧
          dst (b i, φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩) =
            φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ := by
        intro i
        have hadj := hPφ (L i) (e0 i).2
        change orientAdj (b i)
          (φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩)
          (φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩) at hadj
        cases hb : b i
        · rw [hb] at hadj
          simp only [orientAdj, Bool.false_eq_true, ↓reduceIte, HAdj] at hadj
          have hlt : (φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩).2.val + 1 < N := by
            have := (φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩).2.isLt; omega
          refine ⟨by simp [edgeSet, validEdge, hlt], ?_⟩
          simp only [dst, Bool.false_eq_true, ↓reduceIte, dif_pos hlt]
          exact Prod.ext hadj.1.symm (Fin.ext hadj.2.symm)
        · rw [hb] at hadj
          simp only [orientAdj, ↓reduceIte, VAdj] at hadj
          have hlt : (φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩).1.val + 1 < N := by
            have := (φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩).1.isLt; omega
          refine ⟨by simp [edgeSet, validEdge, hlt], ?_⟩
          simp only [dst, ↓reduceIte, dif_pos hlt]
          exact Prod.ext (Fin.ext hadj.1.symm) hadj.2.symm
      refine ⟨⟨fun i => (hvalid i).1, fun i j hij => ?_⟩, fun _ => trivial⟩
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hdi := (hvalid i).2
      have hdj := (hvalid j).2
      have hsi : src (b i, φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩) =
          φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ := rfl
      have hsj : src (b j, φ ⟨src (L j), mem_biUnion.mpr ⟨L j, (e0 j).2, by simp⟩⟩) =
          φ ⟨src (L j), mem_biUnion.mpr ⟨L j, (e0 j).2, by simp⟩⟩ := rfl
      rw [hsi, hdi] at hv1
      rw [hsj, hdj] at hv2
      simp only [mem_insert, mem_singleton] at hv1 hv2
      have hdisj := hTdisj (L i) (e0 i).2 (L j) (e0 j).2
        (fun h => hij (e0.injective (Subtype.ext h)))
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have heq : src (L i) = src (L j) := congrArg Subtype.val (hinj h)
        exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (by rw [heq]; exact mem_insert_self _ _)
      · have heq : src (L i) = dst (L j) := congrArg Subtype.val (hinj h)
        exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (by rw [heq]; simp)
      · have heq : dst (L i) = src (L j) := congrArg Subtype.val (hinj h)
        exact Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _))
          (by rw [heq]; exact mem_insert_self _ _)
      · have heq : dst (L i) = dst (L j) := congrArg Subtype.val (hinj h)
        exact Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _))
          (by rw [heq]; exact mem_insert_of_mem (mem_singleton_self _))
    · intro φ₁ hφ₁ φ₂ hφ₂ hEq
      simp only [mem_filter, mem_univ, true_and] at hφ₁ hφ₂
      funext ⟨x, hx⟩
      rcases mem_biUnion.mp hx with ⟨e, heT, hxe⟩
      let i := e0.symm ⟨e, heT⟩
      have hLi : L i = e := by simp [L, i]
      have hsrcEq : φ₁ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ =
          φ₂ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ :=
        congrArg Prod.snd (congrFun hEq i)
      simp only [mem_insert, mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · simpa [hLi] using hsrcEq
      · have ha1 := hφ₁.2 e heT
        have ha2 := hφ₂.2 e heT
        have hsrcEq' : φ₁ ⟨src e, mem_biUnion.mpr ⟨e, heT, by simp⟩⟩ =
            φ₂ ⟨src e, mem_biUnion.mpr ⟨e, heT, by simp⟩⟩ := by
          simpa [hLi] using hsrcEq
        rw [hsrcEq'] at ha1
        exact orientAdj_unique_dst ha1 ha2
    · intro M hM
      simp only [goodOrientTuples, goodTuples, mem_filter, mem_univ, true_and, IsDisjointTuple] at hM
      -- Build `φ : V → Cell N` directly from `M`
      have huniq : ∀ x : V, ∃! i : Fin k, x.1 ∈ ({src (L i), dst (L i)} : Finset (Cell N)) := by
        intro ⟨x, hx⟩
        rcases mem_biUnion.mp hx with ⟨e, heT, hxe⟩
        refine ⟨e0.symm ⟨e, heT⟩, by simpa [L] using hxe, ?_⟩
        intro j hj
        by_contra hne
        have hd := hTdisj (L j) (e0 j).2 e heT (fun h => hne (by
          apply e0.injective; exact Subtype.ext (by simpa [L] using h)))
        exact Finset.disjoint_left.mp hd hj hxe
      let idxOf : V → Fin k := fun x => Classical.choose (huniq x)
      have hidx_mem : ∀ x : V, x.1 ∈ ({src (L (idxOf x)), dst (L (idxOf x))} : Finset (Cell N)) :=
        fun x => (Classical.choose_spec (huniq x)).1
      have hidx_eq : ∀ (i : Fin k) (x : V), x.1 ∈ ({src (L i), dst (L i)} : Finset (Cell N)) →
          idxOf x = i := fun i x hx => ((Classical.choose_spec (huniq x)).2 i hx).symm
      let φ : V → Cell N := fun x =>
        if x.1 = src (L (idxOf x)) then src (M (idxOf x)) else dst (M (idxOf x))
      have hφ_src : ∀ i : Fin k,
          φ ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ = src (M i) := by
        intro i
        have hi := hidx_eq i ⟨src (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ (by simp)
        simp [φ, hi]
      have hφ_dst : ∀ i : Fin k,
          φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ = dst (M i) := by
        intro i
        have hi := hidx_eq i ⟨dst (L i), mem_biUnion.mpr ⟨L i, (e0 i).2, by simp⟩⟩ (by simp)
        have hne : dst (L i) ≠ src (L i) := (src_ne_dst (hTsub (e0 i).2)).symm
        simp [φ, hi, hne]
      refine ⟨φ, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · intro x y hxy
        by_cases hij : idxOf x = idxOf y
        · simp only [φ, hij] at hxy
          have hneM : src (M (idxOf y)) ≠ dst (M (idxOf y)) := src_ne_dst (hM.1.1 (idxOf y))
          have hmx := hidx_mem x
          have hmy := hidx_mem y
          rw [hij] at hmx
          simp only [mem_insert, mem_singleton] at hmx hmy
          apply Subtype.ext
          split_ifs at hxy with hx1 hy1 hy2
          · exact hx1.trans hy1.symm
          · exact (hneM hxy).elim
          · exact (hneM hxy.symm).elim
          · rcases hmx with h1 | h1
            · exact (hx1 h1).elim
            · rcases hmy with h2 | h2
              · exact (hy2 h2).elim
              · exact h1.trans h2.symm
        · have hdM := hM.1.2 (idxOf x) (idxOf y) hij
          have hxM : φ x ∈ ({src (M (idxOf x)), dst (M (idxOf x))} : Finset (Cell N)) := by
            dsimp only [φ]; split_ifs <;> simp
          have hyM : φ y ∈ ({src (M (idxOf y)), dst (M (idxOf y))} : Finset (Cell N)) := by
            dsimp only [φ]; split_ifs <;> simp
          rw [hxy] at hxM
          exact (Finset.disjoint_left.mp hdM hxM hyM).elim
      · intro e heT
        let i := e0.symm ⟨e, heT⟩
        have hLi : L i = e := by simp [L, i]
        have hs : φ ⟨src e, mem_biUnion.mpr ⟨e, heT, by simp⟩⟩ = src (M i) := by
          simpa [hLi] using hφ_src i
        have hd : φ ⟨dst e, mem_biUnion.mpr ⟨e, heT, by simp⟩⟩ = dst (M i) := by
          simpa [hLi] using hφ_dst i
        rw [hs, hd]
        have hMi := orientAdj_src_dst (hM.1.1 i)
        rwa [hM.2 i, show b i = e.1 by simp [b, hLi]] at hMi
      · funext i
        exact Prod.ext (hM.2 i).symm (hφ_src i)
  rw [hbij]
  have hbo := card_goodOrientTuples_bounds N k b
  exact ⟨Nat.mul_le_mul_right _ hbo.1, Nat.mul_le_mul_right _ hbo.2⟩

lemma descFactorial_bounds (M v : ℕ) (hv : v ≤ M) :
    (M - v) ^ v * (M - v).factorial ≤ M.factorial ∧
    M.factorial ≤ M ^ v * (M - v).factorial := by
  induction v generalizing M with
  | zero => simp
  | succ v ih =>
    cases M with
    | zero => omega
    | succ M =>
      have hih := ih M (by omega)
      simp only [Nat.succ_sub_succ_eq_sub] at hih ⊢
      rw [Nat.factorial_succ]
      constructor
      · calc
          (M - v) ^ (v + 1) * (M - v).factorial
              = (M - v) * ((M - v) ^ v * (M - v).factorial) := by rw [pow_succ]; ring
          _ ≤ (M + 1) * M.factorial := Nat.mul_le_mul (by omega) hih.1
      · calc
          (M + 1) * M.factorial
              ≤ (M + 1) * (M ^ v * (M - v).factorial) := Nat.mul_le_mul_left _ hih.2
          _ ≤ (M + 1) * ((M + 1) ^ v * (M - v).factorial) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) v))
          _ = (M + 1) ^ (v + 1) * (M - v).factorial := by rw [pow_succ]; ring

lemma tendsto_goodSum (k : ℕ) :
    Tendsto (fun N : ℕ => (goodSum N k : ℝ) / ((N * N).factorial : ℝ))
      atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
  have hlo_lim : Tendsto (fun N : ℕ =>
      ((2 * (N * (N - 1)) - 8 * k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) *
      (((N * (N - 1) - 4 * k : ℕ) : ℝ) ^ k / ((N * N : ℕ) : ℝ) ^ (2 * k)))
      atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
    have h1 : Tendsto (fun N : ℕ =>
        ((2 * (N * (N - 1)) - 8 * k : ℕ) : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 2) := by
      have hpoly : ∀ᶠ N : ℕ in atTop,
          ((2 * (N * (N - 1)) - 8 * k : ℕ) : ℝ) / ((N : ℝ) ^ 2) =
            2 - 2 / (N : ℝ) - (8 * k : ℝ) / ((N : ℝ) ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop (4 * k + 2)] with N hN
        have hN1 : 4 * k + 1 ≤ N - 1 := by omega
        have hN2 : 2 ≤ N := by omega
        have hsub : 8 * k ≤ 2 * (N * (N - 1)) := by nlinarith
        have h1N : 1 ≤ N := by omega
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hsub]
        push_cast
        rw [Nat.cast_sub h1N]
        push_cast
        field_simp [hNne]
      refine Tendsto.congr' (EventuallyEq.symm hpoly) ?_
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hterm1 : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul 2
      have hterm2 : Tendsto (fun N : ℕ => (8 * k : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
          simpa [inv_pow] using hinv.pow 2
        simpa [div_eq_mul_inv] using hsq.const_mul (8 * k : ℝ)
      simpa using ((tendsto_const_nhds (x := (2 : ℝ))).sub hterm1).sub hterm2
    have h2 : Tendsto (fun N : ℕ =>
        ((N * (N - 1) - 4 * k : ℕ) : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 1) := by
      have hpoly : ∀ᶠ N : ℕ in atTop,
          ((N * (N - 1) - 4 * k : ℕ) : ℝ) / ((N : ℝ) ^ 2) =
            1 - 1 / (N : ℝ) - (4 * k : ℝ) / ((N : ℝ) ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop (4 * k + 2)] with N hN
        have hN1 : 4 * k + 1 ≤ N - 1 := by omega
        have hN2 : 2 ≤ N := by omega
        have hsub : 4 * k ≤ N * (N - 1) := by nlinarith
        have h1N : 1 ≤ N := by omega
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hsub]
        push_cast
        rw [Nat.cast_sub h1N]
        push_cast
        field_simp [hNne]
      refine Tendsto.congr' (EventuallyEq.symm hpoly) ?_
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hterm1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
        simpa [one_div] using hinv
      have hterm2 : Tendsto (fun N : ℕ => (4 * k : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
          simpa [inv_pow] using hinv.pow 2
        simpa [div_eq_mul_inv] using hsq.const_mul (4 * k : ℝ)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hterm1).sub hterm2
    have hprod := ((h1.pow k).mul (h2.pow k)).div_const (k.factorial : ℝ)
    simp only [one_pow, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    rw [div_pow, div_pow, show (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 by ring,
      show ((N : ℝ) ^ 2) ^ (2 * k) = ((N : ℝ) ^ 2) ^ k * ((N : ℝ) ^ 2) ^ k by
        rw [← pow_add, two_mul]]
    field_simp [hNne, hkf]
  have hhi_lim : Tendsto (fun N : ℕ =>
      ((2 * (N * (N - 1)) : ℕ) : ℝ) ^ k / (k.factorial : ℝ) *
      (((N * (N - 1) : ℕ) : ℝ) ^ k / ((N * N - 2 * k : ℕ) : ℝ) ^ (2 * k)))
      atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
    have hden : Tendsto (fun N : ℕ =>
        ((N * N - 2 * k : ℕ) : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 1) := by
      have hpoly : ∀ᶠ N : ℕ in atTop,
          ((N * N - 2 * k : ℕ) : ℝ) / ((N : ℝ) ^ 2) =
            1 - (2 * k : ℝ) / ((N : ℝ) ^ 2) := by
        filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with N hN
        have hsub : 2 * k ≤ N * N := by nlinarith
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hsub]
        push_cast
        field_simp [hNne]
      refine Tendsto.congr' (EventuallyEq.symm hpoly) ?_
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hsq : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow] using hinv.pow 2
      have hterm : Tendsto (fun N : ℕ => (2 * k : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hsq.const_mul (2 * k : ℝ)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hterm
    have hnum : Tendsto (fun N : ℕ =>
        ((N * (N - 1) : ℕ) : ℝ) / ((N : ℝ) ^ 2)) atTop (𝓝 1) := by
      have hpoly : ∀ᶠ N : ℕ in atTop,
          ((N * (N - 1) : ℕ) : ℝ) / ((N : ℝ) ^ 2) = 1 - 1 / (N : ℝ) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        have h1N : 1 ≤ N := by omega
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        rw [Nat.cast_sub h1N]
        push_cast
        field_simp [hNne]
      refine Tendsto.congr' (EventuallyEq.symm hpoly) ?_
      have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hq := (((hnum.const_mul 2).pow k).mul (hnum.pow k)).div (hden.pow (2 * k))
      (by norm_num)
    have hq' := hq.div_const (k.factorial : ℝ)
    simp only [mul_one, one_pow, div_one] at hq'
    refine hq'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlt2k : 2 * k < N * N := by nlinarith
    have hsub : 0 < N * N - 2 * k := by omega
    have hdne : ((N * N - 2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsub.ne'
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp only [Pi.div_apply]
    push_cast
    rw [mul_pow, mul_pow, div_pow, div_pow,
      show ((N : ℝ) ^ 2) ^ (2 * k) = ((N : ℝ) ^ 2) ^ k * ((N : ℝ) ^ 2) ^ k by
        rw [← pow_add, two_mul]]
    field_simp [hNne, hdne, hkf]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (4 * k + 2)] with N hN
    have hv : 2 * k ≤ N * N := by nlinarith
    have hfac := (descFactorial_bounds (N * N) (2 * k) hv).2
    have hgood_lo : (goodSets N k).card * ((N * (N - 1) - 4 * k) ^ k * (N * N - 2 * k).factorial) ≤
        goodSum N k := by
      calc
        (goodSets N k).card * ((N * (N - 1) - 4 * k) ^ k * (N * N - 2 * k).factorial)
            = ∑ _T ∈ goodSets N k, (N * (N - 1) - 4 * k) ^ k * (N * N - 2 * k).factorial := by simp
        _ ≤ goodSum N k := Finset.sum_le_sum fun T hT => (card_perm_goodSet_bounds hT).1
    have hgt := card_goodTuples_bounds N k
    rw [card_goodTuples_eq] at hgt
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hNN_pos : (0 : ℝ) < ((N * N : ℕ) : ℝ) ^ (2 * k) := by
      have : 0 < N * N := by nlinarith
      positivity
    have hfac_pos : (0 : ℝ) < ((N * N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hsub_pos : (0 : ℝ) < ((N * N - 2 * k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul_nat : (2 * (N * (N - 1)) - 8 * k) ^ k * (N * (N - 1) - 4 * k) ^ k * (N * N).factorial ≤
        k.factorial * goodSum N k * (N * N) ^ (2 * k) := by
      calc
        (2 * (N * (N - 1)) - 8 * k) ^ k * (N * (N - 1) - 4 * k) ^ k * (N * N).factorial
            ≤ (2 * (N * (N - 1)) - 8 * k) ^ k * (N * (N - 1) - 4 * k) ^ k *
                ((N * N) ^ (2 * k) * (N * N - 2 * k).factorial) := Nat.mul_le_mul_left _ hfac
        _ = (2 * (N * (N - 1)) - 8 * k) ^ k *
              ((N * (N - 1) - 4 * k) ^ k * (N * N - 2 * k).factorial) * (N * N) ^ (2 * k) := by ring
        _ ≤ (k.factorial * (goodSets N k).card) *
              ((N * (N - 1) - 4 * k) ^ k * (N * N - 2 * k).factorial) * (N * N) ^ (2 * k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgt.1)
        _ = k.factorial * ((goodSets N k).card *
              ((N * (N - 1) - 4 * k) ^ k * (N * N - 2 * k).factorial)) * (N * N) ^ (2 * k) := by ring
        _ ≤ k.factorial * goodSum N k * (N * N) ^ (2 * k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgood_lo)
    have hmul_real : ((2 * (N * (N - 1)) - 8 * k : ℕ) : ℝ) ^ k *
        ((N * (N - 1) - 4 * k : ℕ) : ℝ) ^ k * ((N * N).factorial : ℝ) ≤
        (k.factorial : ℝ) * (goodSum N k : ℝ) * ((N * N : ℕ) : ℝ) ^ (2 * k) := by
      exact_mod_cast hmul_nat
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hkf_pos hNN_pos) hfac_pos]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop (4 * k + 2)] with N hN
    have hv : 2 * k ≤ N * N := by nlinarith
    have hfac := (descFactorial_bounds (N * N) (2 * k) hv).1
    have hgood_hi : goodSum N k ≤
        (goodSets N k).card * ((N * (N - 1)) ^ k * (N * N - 2 * k).factorial) := by
      calc
        goodSum N k ≤ ∑ _T ∈ goodSets N k, (N * (N - 1)) ^ k * (N * N - 2 * k).factorial :=
          Finset.sum_le_sum fun T hT => (card_perm_goodSet_bounds hT).2
        _ = _ := by simp
    have hgt := card_goodTuples_bounds N k
    rw [card_goodTuples_eq] at hgt
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hlt2k : 2 * k < N * N := by nlinarith
    have hsub_pos : 0 < N * N - 2 * k := by omega
    have hd_pos : (0 : ℝ) < ((N * N - 2 * k : ℕ) : ℝ) ^ (2 * k) := by positivity
    have hfac_pos : (0 : ℝ) < ((N * N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul_nat : k.factorial * goodSum N k * (N * N - 2 * k) ^ (2 * k) ≤
        (2 * (N * (N - 1))) ^ k * (N * (N - 1)) ^ k * (N * N).factorial := by
      calc
        k.factorial * goodSum N k * (N * N - 2 * k) ^ (2 * k)
            ≤ k.factorial * ((goodSets N k).card * ((N * (N - 1)) ^ k * (N * N - 2 * k).factorial)) *
                (N * N - 2 * k) ^ (2 * k) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgood_hi)
        _ = (k.factorial * (goodSets N k).card) * (N * (N - 1)) ^ k *
              ((N * N - 2 * k) ^ (2 * k) * (N * N - 2 * k).factorial) := by ring
        _ ≤ (2 * (N * (N - 1))) ^ k * (N * (N - 1)) ^ k * (N * N).factorial :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hgt.2) hfac
    have hmul_real : (k.factorial : ℝ) * (goodSum N k : ℝ) * ((N * N - 2 * k : ℕ) : ℝ) ^ (2 * k) ≤
        ((2 * (N * (N - 1)) : ℕ) : ℝ) ^ k * ((N * (N - 1) : ℕ) : ℝ) ^ k * ((N * N).factorial : ℝ) := by
      exact_mod_cast hmul_nat
    rw [div_mul_div_comm, div_le_div_iff₀ hfac_pos (mul_pos hkf_pos hd_pos)]
    linarith

/-! ### Section 6: Overlapping error term `badSum N k / (N^2)! → 0` -/

/-- Vertices of the first `i` edges of a tuple `L : Fin k → Edge N`. -/
def vertsBefore {N k : ℕ} (L : Fin k → Edge N) (i : Fin k) : Finset (Cell N) :=
  (Finset.univ.filter (fun j : Fin k => j < i)).biUnion (fun j => {src (L j), dst (L j)})

/-- Vertices of a list of edges. -/
def vertsList {N : ℕ} (xs : List (Edge N)) : Finset (Cell N) :=
  xs.toFinset.biUnion (fun e => {src e, dst e})

lemma exists_greedy_list {N : ℕ} (pref : List (Edge N)) (rem : Finset (Edge N))
    (hdisj : ∀ e ∈ rem, e ∉ pref) :
    ∃ rest : List (Edge N),
      rest.Nodup ∧ rest.toFinset = rem ∧
      ∀ (a b : ℕ) (ha : a < rest.length) (hb : b < rest.length), a < b →
        let V := vertsList (pref ++ rest.take a)
        src (rest[a]'ha) ∉ V → dst (rest[a]'ha) ∉ V →
        src (rest[b]'hb) ∉ V ∧ dst (rest[b]'hb) ∉ V := by
  classical
  induction hcard : rem.card generalizing pref rem with
  | zero =>
    have hrem : rem = ∅ := Finset.card_eq_zero.mp hcard
    subst hrem
    exact ⟨[], List.nodup_nil, by simp, fun a _ ha => by simp at ha⟩
  | succ m ih =>
    by_cases htouch : ∃ e ∈ rem, src e ∈ vertsList pref ∨ dst e ∈ vertsList pref
    · obtain ⟨e, he, hte⟩ := htouch
      have hcard' : (rem.erase e).card = m := by
        have := Finset.card_erase_of_mem he; omega
      have hdisj' : ∀ x ∈ rem.erase e, x ∉ pref ++ [e] := by
        intro x hx
        rw [mem_erase] at hx
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hdisj x hx.2, hx.1⟩
      obtain ⟨rest, hnod, hset, hgreedy⟩ := ih (pref ++ [e]) (rem.erase e) hdisj' hcard'
      refine ⟨e :: rest, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hnod⟩
        intro hmem
        have : e ∈ rem.erase e := hset ▸ List.mem_toFinset.mpr hmem
        exact (mem_erase.mp this).1 rfl
      · ext x
        simp only [List.toFinset_cons, mem_insert, hset, mem_erase]
        by_cases hxe : x = e
        · subst hxe; simp [he]
        · simp [hxe]
      · intro a b ha hb hab V hs hd
        cases a with
        | zero =>
          have hV : V = vertsList pref := by simp [V]
          rw [hV] at hs hd
          simp only [List.getElem_cons_zero] at hs hd
          rcases hte with h1 | h1
          · exact (hs h1).elim
          · exact (hd h1).elim
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            have ha' : a' < rest.length := by simpa using ha
            have hb' : b' < rest.length := by simpa using hb
            have hV : V = vertsList ((pref ++ [e]) ++ rest.take a') := by
              simp [V, List.take_succ_cons, List.append_assoc]
            rw [hV] at hs hd ⊢
            exact hgreedy a' b' ha' hb' (by omega) hs hd
    · push Not at htouch
      have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      have hcard' : (rem.erase e).card = m := by
        have := Finset.card_erase_of_mem he; omega
      have hdisj' : ∀ x ∈ rem.erase e, x ∉ pref ++ [e] := by
        intro x hx
        rw [mem_erase] at hx
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hdisj x hx.2, hx.1⟩
      obtain ⟨rest, hnod, hset, hgreedy⟩ := ih (pref ++ [e]) (rem.erase e) hdisj' hcard'
      refine ⟨e :: rest, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, hnod⟩
        intro hmem
        have : e ∈ rem.erase e := hset ▸ List.mem_toFinset.mpr hmem
        exact (mem_erase.mp this).1 rfl
      · ext x
        simp only [List.toFinset_cons, mem_insert, hset, mem_erase]
        by_cases hxe : x = e
        · subst hxe; simp [he]
        · simp [hxe]
      · intro a b ha hb hab V hs hd
        cases a with
        | zero =>
          cases b with
          | zero => omega
          | succ b' =>
            have hV : V = vertsList pref := by simp [V]
            rw [hV]
            simp only [List.getElem_cons_succ]
            have hb' : b' < rest.length := by simpa using hb
            have hmem : rest[b']'hb' ∈ rem := by
              have : rest[b']'hb' ∈ rem.erase e := hset ▸ List.mem_toFinset.mpr (List.getElem_mem hb')
              exact (mem_erase.mp this).2
            exact htouch _ hmem
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
            have ha' : a' < rest.length := by simpa using ha
            have hb' : b' < rest.length := by simpa using hb
            have hV : V = vertsList ((pref ++ [e]) ++ rest.take a') := by
              simp [V, List.take_succ_cons, List.append_assoc]
            rw [hV] at hs hd ⊢
            exact hgreedy a' b' ha' hb' (by omega) hs hd

def edgeType {N k : ℕ} (L : Fin k → Edge N) (i : Fin k) : Fin 3 :=
  let V := vertsBefore L i
  if src (L i) ∉ V ∧ dst (L i) ∉ V then 0
  else if src (L i) ∈ V ∧ dst (L i) ∈ V then 2
  else 1

lemma verts_card_eq_type_count {N k : ℕ} (L : Fin k → Edge N) (hL : ∀ i, L i ∈ edgeSet N) :
    (verts (Finset.univ.image L)).card =
      2 * (Finset.univ.filter (fun i : Fin k => edgeType L i = 0)).card +
      (Finset.univ.filter (fun i : Fin k => edgeType L i = 1)).card := by
  -- Prove by induction on `m ≤ k` for prefixes
  suffices h : ∀ (m : ℕ) (hm : m ≤ k),
      ((Finset.univ.filter (fun j : Fin k => j.val < m)).biUnion (fun j => ({src (L j), dst (L j)} : Finset (Cell N)))).card =
        2 * (Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 0)).card +
        (Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 1)).card by
    have hfull := h k le_rfl
    have h1 : (Finset.univ.filter (fun j : Fin k => j.val < k)) = Finset.univ := by
      ext j; simp
    have h2 : (Finset.univ.filter (fun j : Fin k => j.val < k ∧ edgeType L j = 0)) =
        Finset.univ.filter (fun j : Fin k => edgeType L j = 0) := by
      ext j; simp
    have h3 : (Finset.univ.filter (fun j : Fin k => j.val < k ∧ edgeType L j = 1)) =
        Finset.univ.filter (fun j : Fin k => edgeType L j = 1) := by
      ext j; simp
    rw [h1, h2, h3] at hfull
    have hbi : verts (Finset.univ.image L) =
        Finset.univ.biUnion (fun j : Fin k => ({src (L j), dst (L j)} : Finset (Cell N))) := by
      ext x; simp [verts]
    rw [hbi, hfull]
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    let idx : Fin k := ⟨m, hm⟩
    have hsplit : Finset.univ.filter (fun j : Fin k => j.val < m + 1) =
        insert idx (Finset.univ.filter (fun j : Fin k => j.val < m)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx]
      omega
    have hVeq : (Finset.univ.filter (fun j : Fin k => j.val < m)).biUnion
        (fun j => ({src (L j), dst (L j)} : Finset (Cell N))) = vertsBefore L idx := by
      ext x; simp [vertsBefore, Fin.lt_def, idx]
    rw [hsplit, biUnion_insert, hVeq]
    have hih := ih (by omega)
    rw [hVeq] at hih
    have hnot_idx : idx ∉ Finset.univ.filter (fun j : Fin k => j.val < m) := by
      simp [idx]
    have h0split : (Finset.univ.filter (fun j : Fin k => j.val < m + 1 ∧ edgeType L j = 0)).card =
        (Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 0)).card +
        if edgeType L idx = 0 then 1 else 0 := by
      have : Finset.univ.filter (fun j : Fin k => j.val < m + 1 ∧ edgeType L j = 0) =
          if edgeType L idx = 0 then
            insert idx (Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 0))
          else
            Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 0) := by
        split_ifs with h0
        · ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
            · exact Or.inr ⟨hlt, h2⟩
            · exact Or.inl heq
          · rintro (heq | ⟨hlt, h2⟩)
            · have hjeq : j = idx := Fin.ext heq
              exact ⟨by omega, by rw [hjeq]; exact congrArg Fin.val h0⟩
            · exact ⟨by omega, h2⟩
        · ext j; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
            · exact ⟨hlt, h2⟩
            · have hjeq : j = idx := Fin.ext heq
              exact (h0 (by rwa [← hjeq])).elim
          · rintro ⟨hlt, h2⟩; exact ⟨by omega, h2⟩
      rw [this]
      split_ifs with h0
      · rw [card_insert_of_notMem (by simp [idx])]
      · omega
    have h1split : (Finset.univ.filter (fun j : Fin k => j.val < m + 1 ∧ edgeType L j = 1)).card =
        (Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 1)).card +
        if edgeType L idx = 1 then 1 else 0 := by
      have : Finset.univ.filter (fun j : Fin k => j.val < m + 1 ∧ edgeType L j = 1) =
          if edgeType L idx = 1 then
            insert idx (Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 1))
          else
            Finset.univ.filter (fun j : Fin k => j.val < m ∧ edgeType L j = 1) := by
        split_ifs with h1
        · ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, idx]
          constructor
          · rintro ⟨h1', h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1' with hlt | heq
            · exact Or.inr ⟨hlt, h2⟩
            · exact Or.inl heq
          · rintro (heq | ⟨hlt, h2⟩)
            · have hjeq : j = idx := Fin.ext heq
              exact ⟨by omega, by rw [hjeq]; exact congrArg Fin.val h1⟩
            · exact ⟨by omega, h2⟩
        · ext j; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h1', h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp h1' with hlt | heq
            · exact ⟨hlt, h2⟩
            · have hjeq : j = idx := Fin.ext heq
              exact (h1 (by rwa [← hjeq])).elim
          · rintro ⟨hlt, h2⟩; exact ⟨by omega, h2⟩
      rw [this]
      split_ifs with h1
      · rw [card_insert_of_notMem (by simp [idx])]
      · omega
    rw [h0split, h1split]
    have hne : src (L idx) ≠ dst (L idx) := src_ne_dst (hL idx)
    by_cases hs : src (L idx) ∈ vertsBefore L idx <;> by_cases hd : dst (L idx) ∈ vertsBefore L idx
    · have ht : edgeType L idx = 2 := by simp [edgeType, hs, hd]
      have hun : ({src (L idx), dst (L idx)} : Finset (Cell N)) ∪ vertsBefore L idx = vertsBefore L idx := by
        ext x; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | rfl) | h)
          · exact hs
          · exact hd
          · exact h
        · exact Or.inr
      rw [hun, ht, hih]; simp
    · have ht : edgeType L idx = 1 := by simp [edgeType, hs, hd]
      have hun : ({src (L idx), dst (L idx)} : Finset (Cell N)) ∪ vertsBefore L idx =
          insert (dst (L idx)) (vertsBefore L idx) := by
        ext x; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | rfl) | h)
          · exact Or.inr hs
          · exact Or.inl rfl
          · exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr h
      rw [hun, card_insert_of_notMem hd, ht, hih]; simp; omega
    · have ht : edgeType L idx = 1 := by simp [edgeType, hs, hd]
      have hun : ({src (L idx), dst (L idx)} : Finset (Cell N)) ∪ vertsBefore L idx =
          insert (src (L idx)) (vertsBefore L idx) := by
        ext x; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | rfl) | h)
          · exact Or.inl rfl
          · exact Or.inr hd
          · exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h
      rw [hun, card_insert_of_notMem hs, ht, hih]; simp; omega
    · have ht : edgeType L idx = 0 := by simp [edgeType, hs, hd]
      have hun : ({src (L idx), dst (L idx)} : Finset (Cell N)) ∪ vertsBefore L idx =
          insert (src (L idx)) (insert (dst (L idx)) (vertsBefore L idx)) := by
        ext x; simp
      rw [hun, card_insert_of_notMem (by simp [hne, hs]), card_insert_of_notMem hd, ht, hih]
      simp; omega

lemma exists_type1_of_greedy_bad {N k : ℕ} {T : Finset (Edge N)}
    (hT : T ∈ badSets N k) :
    ∃ L : Fin k → Edge N,
      Function.Injective L ∧
      Finset.univ.image L = T ∧
      (∀ i, L i ∈ edgeSet N) ∧
      ∃ j : Fin k, edgeType L j = 1 := by
  simp only [badSets, mem_filter, mem_powersetCard] at hT
  rcases hT with ⟨⟨hTsub, hTcard⟩, hTlt⟩
  obtain ⟨rest, hnod, hset, hgreedy⟩ := exists_greedy_list [] T (fun _ _ => by simp)
  have hlen : rest.length = k := by
    rw [← List.toFinset_card_of_nodup hnod, hset, hTcard]
  let L : Fin k → Edge N := fun i => rest[i.val]'(by omega)
  have hinj : Function.Injective L := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp hij)
  have himg : Finset.univ.image L = T := by
    rw [← hset]
    ext e
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset, L]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _
    · intro he
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      exact ⟨⟨idx, by omega⟩, rfl⟩
  have hLsub : ∀ i, L i ∈ edgeSet N := fun i => hTsub (himg ▸ mem_image_of_mem L (mem_univ i))
  have hVmatch : ∀ i : Fin k, vertsBefore L i = vertsList (rest.take i.val) := by
    intro i
    ext x
    simp only [vertsBefore, vertsList, mem_biUnion, mem_filter, mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨j, hj, hx⟩
      refine ⟨L j, ?_, hx⟩
      have hj' : j.val < (rest.take i.val).length := by
        rw [List.length_take]; exact Nat.lt_min.mpr ⟨hj, by omega⟩
      have hget : (rest.take i.val)[j.val]'hj' = L j := by
        simp [L, List.getElem_take]
      rw [← hget]
      exact List.getElem_mem hj'
    · rintro ⟨e, he, hx⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hjlt : j < i.val := by
        rw [List.length_take] at hj; exact (Nat.lt_min.mp hj).1
      refine ⟨⟨j, by omega⟩, hjlt, ?_⟩
      simpa [L, List.getElem_take] using hx
  refine ⟨L, hinj, himg, hLsub, ?_⟩
  by_contra! hno1
  -- No index has type 1. Since `|verts T| < 2k`, some index has type 2.
  have hcard := verts_card_eq_type_count L hLsub
  rw [himg] at hcard
  have h1zero : (Finset.univ.filter (fun i : Fin k => edgeType L i = 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ => hno1 i
  rw [h1zero, add_zero] at hcard
  have hex2 : ∃ j : Fin k, edgeType L j = 2 := by
    by_contra! hno2
    have hall0 : Finset.univ.filter (fun i : Fin k => edgeType L i = 0) = Finset.univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      have h1 := hno1 i
      have h2 := hno2 i
      match ht : edgeType L i with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ => exact (h1 ht).elim
      | ⟨2, _⟩ => exact (h2 ht).elim
    rw [hall0, card_fin] at hcard
    omega
  -- Pick the LEAST index `j` with `edgeType L j = 2`
  let S2 := Finset.univ.filter (fun j : Fin k => edgeType L j = 2)
  have hS2 : S2.Nonempty := by
    obtain ⟨j, hj⟩ := hex2; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  let j := S2.min' hS2
  have hj2 : edgeType L j = 2 := (mem_filter.mp (Finset.min'_mem S2 hS2)).2
  have hprev0 : ∀ i : Fin k, i < j → edgeType L i = 0 := by
    intro i hij
    have hi1 := hno1 i
    have hi2 : edgeType L i ≠ 2 := by
      intro h2
      have hle : j ≤ i := Finset.min'_le S2 i (mem_filter.mpr ⟨mem_univ _, h2⟩)
      exact not_le_of_gt hij hle
    match ht : edgeType L i with
    | ⟨0, _⟩ => exact Fin.ext rfl
    | ⟨1, _⟩ => exact (hi1 ht).elim
    | ⟨2, _⟩ => exact (hi2 ht).elim
  have hboth : src (L j) ∈ vertsBefore L j ∧ dst (L j) ∈ vertsBefore L j := by
    dsimp only [edgeType] at hj2
    split_ifs at hj2 with h1 h2
    · exact absurd hj2 (by decide)
    · exact h2
    · exact absurd hj2 (by decide)
  rcases mem_biUnion.mp hboth.1 with ⟨i₁, hi₁, hsrc₁⟩
  rcases mem_biUnion.mp hboth.2 with ⟨i₂, hi₂, hdst₂⟩
  simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · -- `i₁ < i₂ < j`: `L i₂` has type 0, so disjoint from `vertsBefore L i₂`, contradicting greedy with `L j`
    have h0 := hprev0 i₂ hi₂
    have hdisj2 : src (L i₂) ∉ vertsBefore L i₂ ∧ dst (L i₂) ∉ vertsBefore L i₂ := by
      dsimp only [edgeType] at h0
      split_ifs at h0 with h1 h2
      · exact h1
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    rw [hVmatch i₂] at hdisj2
    have hg := hgreedy i₂.val j.val (by omega) (by omega) hi₂
      (by simpa [L] using hdisj2.1) (by simpa [L] using hdisj2.2)
    have hsV : src (L j) ∈ vertsBefore L i₂ :=
      mem_biUnion.mpr ⟨i₁, mem_filter.mpr ⟨mem_univ _, hlt⟩, hsrc₁⟩
    rw [hVmatch i₂] at hsV
    exact hg.1 (by simpa [L] using hsV)
  · -- `i₁ = i₂`: both endpoints of `L j` lie in `{src (L i₁), dst (L i₁)}`, forcing `L j = L i₁`
    have hsub : ({src (L j), dst (L j)} : Finset (Cell N)) ⊆ {src (L i₁), dst (L i₁)} := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hsrc₁
      · exact hdst₂
    have heq : ({src (L j), dst (L j)} : Finset (Cell N)) = {src (L i₁), dst (L i₁)} :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair (src_ne_dst (hLsub j)), Finset.card_pair (src_ne_dst (hLsub i₁))])
    have hLeq := edge_unique_of_endpoints (hLsub j) (hLsub i₁) heq
    exact hi₁.ne (hinj hLeq).symm
  · -- `i₂ < i₁ < j`: symmetric contradiction at `i₁`
    have h0 := hprev0 i₁ hi₁
    have hdisj1 : src (L i₁) ∉ vertsBefore L i₁ ∧ dst (L i₁) ∉ vertsBefore L i₁ := by
      dsimp only [edgeType] at h0
      split_ifs at h0 with h1 h2
      · exact h1
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
    rw [hVmatch i₁] at hdisj1
    have hg := hgreedy i₁.val j.val (by omega) (by omega) hi₁
      (by simpa [L] using hdisj1.1) (by simpa [L] using hdisj1.2)
    have hdV : dst (L j) ∈ vertsBefore L i₁ :=
      mem_biUnion.mpr ⟨i₂, mem_filter.mpr ⟨mem_univ _, hgt⟩, hdst₂⟩
    rw [hVmatch i₁] at hdV
    exact hg.2 (by simpa [L] using hdV)

/-- A valid pair `(L, Φ)` of edge tuple `L` with type sequence `τ` and consistent image edges `Φ`. -/
def IsValidTypedPair {N k : ℕ} (τ : Fin k → Fin 3)
    (L : Fin k → Edge N) (Φ : Fin k → Edge N) : Prop :=
  (∀ i, L i ∈ edgeSet N) ∧
  (∀ i, edgeType L i = τ i) ∧
  (∀ i, Φ i ∈ edgeSet N) ∧
  (∀ i, (Φ i).1 = (L i).1) ∧
  (∀ i j, src (L i) = src (L j) → src (Φ i) = src (Φ j)) ∧
  (∀ i j, src (L i) = dst (L j) → src (Φ i) = dst (Φ j)) ∧
  (∀ i j, dst (L i) = dst (L j) → dst (Φ i) = dst (Φ j))

instance {N k : ℕ} (τ : Fin k → Fin 3) :
    DecidablePred (fun p : (Fin k → Edge N) × (Fin k → Edge N) => IsValidTypedPair τ p.1 p.2) :=
  fun p => by unfold IsValidTypedPair; infer_instance

def validTypedPairs (N k : ℕ) (τ : Fin k → Fin 3) :
    Finset ((Fin k → Edge N) × (Fin k → Edge N)) :=
  Finset.univ.filter (fun p => IsValidTypedPair τ p.1 p.2)

lemma card_validTypedPairs_le (N k : ℕ) (τ : Fin k → Fin 3) :
    (validTypedPairs N k τ).card ≤
      (2 * N ^ 4) ^ (Finset.univ.filter (fun i : Fin k => τ i = 0)).card *
      (8 * k) ^ (Finset.univ.filter (fun i : Fin k => τ i ≠ 0)).card := by
  -- Prove for prefix length `m` by induction on `k`, keeping the bound factor `8 * B` with `k ≤ B`
  suffices hgen : ∀ (m B : ℕ) (hm : m ≤ B) (τ : Fin m → Fin 3),
      (validTypedPairs N m τ).card ≤
        (2 * N ^ 4) ^ (Finset.univ.filter (fun i : Fin m => τ i = 0)).card *
        (8 * B) ^ (Finset.univ.filter (fun i : Fin m => τ i ≠ 0)).card by
    exact hgen k k le_rfl τ
  intro m B hm τ
  induction m with
  | zero =>
    have h1 : (validTypedPairs N 0 τ).card ≤ 1 := by
      have : (Finset.univ : Finset ((Fin 0 → Edge N) × (Fin 0 → Edge N))).card = 1 := by simp
      exact (Finset.card_filter_le _ _).trans_eq this
    simpa using h1
  | succ m ih =>
    let τ0 : Fin m → Fin 3 := fun i => τ i.castSucc
    let proj : ((Fin (m + 1) → Edge N) × (Fin (m + 1) → Edge N)) →
        ((Fin m → Edge N) × (Fin m → Edge N)) :=
      fun p => (fun i => p.1 i.castSucc, fun i => p.2 i.castSucc)
    have hverts_cast : ∀ (L : Fin (m + 1) → Edge N) (i : Fin m),
        vertsBefore (fun j : Fin m => L j.castSucc) i = vertsBefore L i.castSucc := by
      intro L i
      ext x
      simp only [vertsBefore, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hx⟩
        exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, hx⟩
      · rintro ⟨j, hj, hx⟩
        have hjlt : j.val < m := lt_trans hj i.isLt
        exact ⟨⟨j.val, hjlt⟩, hj, by simpa using hx⟩
    have htype_cast : ∀ (L : Fin (m + 1) → Edge N) (i : Fin m),
        edgeType (fun j : Fin m => L j.castSucc) i = edgeType L i.castSucc := by
      intro L i
      simp [edgeType, hverts_cast]
    have hmaps : ∀ p ∈ validTypedPairs N (m + 1) τ, proj p ∈ validTypedPairs N m τ0 := by
      intro p hp
      unfold validTypedPairs at hp ⊢
      rw [Finset.mem_filter] at hp ⊢
      rcases hp.2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨mem_univ _, fun i => h1 i.castSucc, fun i => by rw [htype_cast]; exact h2 i.castSucc,
        fun i => h3 i.castSucc, fun i => h4 i.castSucc,
        fun i j h => h5 i.castSucc j.castSucc h,
        fun i j h => h6 i.castSucc j.castSucc h,
        fun i j h => h7 i.castSucc j.castSucc h⟩
    -- Split the count of `τ = 0` and `τ ≠ 0`
    have hc0 : (Finset.univ.filter (fun i : Fin (m + 1) => τ i = 0)).card =
        (Finset.univ.filter (fun i : Fin m => τ0 i = 0)).card +
        if τ (Fin.last m) = 0 then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, τ0]
    have hc1 : (Finset.univ.filter (fun i : Fin (m + 1) => τ i ≠ 0)).card =
        (Finset.univ.filter (fun i : Fin m => τ0 i ≠ 0)).card +
        if τ (Fin.last m) ≠ 0 then 1 else 0 := by
      simp only [Finset.card_filter, Fin.sum_univ_castSucc, τ0]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    by_cases hlast0 : τ (Fin.last m) = 0
    · -- Case `τ (last m) = 0`: fiber size ≤ `2 * N^4`
      have hfib : ∀ p₀ ∈ validTypedPairs N m τ0,
          ((validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀)).card ≤ 2 * N ^ 4 := by
        intro p₀ _
        have hinj : ∀ p₁ ∈ (validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀),
            ∀ p₂ ∈ (validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀),
            (p₁.1 (Fin.last m), p₁.2 (Fin.last m)) = (p₂.1 (Fin.last m), p₂.2 (Fin.last m)) →
            p₁ = p₂ := by
          intro p₁ h1 p₂ h2 hlast
          have hp1 := (mem_filter.mp h1).2
          have hp2 := (mem_filter.mp h2).2
          apply Prod.ext <;> funext i
          · exact Fin.lastCases (congrArg Prod.fst hlast)
              (fun j => (congrFun (congrArg Prod.fst hp1) j).trans
                (congrFun (congrArg Prod.fst hp2) j).symm) i
          · exact Fin.lastCases (congrArg Prod.snd hlast)
              (fun j => (congrFun (congrArg Prod.snd hp1) j).trans
                (congrFun (congrArg Prod.snd hp2) j).symm) i
        let Tgt := (edgeSet N ×ˢ edgeSet N).filter (fun q => q.2.1 = q.1.1)
        have hto : ∀ p ∈ (validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀),
            (p.1 (Fin.last m), p.2 (Fin.last m)) ∈ Tgt := by
          intro p hp
          have hv := (mem_filter.mp (mem_filter.mp hp).1).2
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hv.1 (Fin.last m), hv.2.2.1 (Fin.last m)⟩,
            hv.2.2.2.1 (Fin.last m)⟩
        have hle : ((validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀)).card ≤ Tgt.card :=
          Finset.card_le_card_of_injOn
            (fun p : (Fin (m + 1) → Edge N) × (Fin (m + 1) → Edge N) =>
              (p.1 (Fin.last m), p.2 (Fin.last m)))
            (fun p hp => hto p (Finset.mem_coe.mp hp))
            (fun p₁ h1 p₂ h2 h => hinj p₁ (Finset.mem_coe.mp h1) p₂ (Finset.mem_coe.mp h2) h)
        have hTgt : Tgt.card ≤ 2 * N ^ 4 := by
          have hcardTgt : Tgt.card = ∑ e ∈ edgeSet N, ((edgeSet N).filter (fun f => f.1 = e.1)).card := by
            have hmaps' : ∀ q ∈ Tgt, q.1 ∈ edgeSet N := fun q hq =>
              (mem_product.mp (mem_filter.mp hq).1).1
            rw [Finset.card_eq_sum_card_fiberwise hmaps']
            apply Finset.sum_congr rfl
            intro e he
            refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
            · intro q hq
              simp only [mem_filter, Tgt, mem_product] at hq
              exact mem_filter.mpr ⟨hq.1.1.2, hq.2 ▸ hq.1.2⟩
            · intro q₁ h1 q₂ h2 h
              simp only [mem_filter] at h1 h2
              exact Prod.ext (h1.2.trans h2.2.symm) h
            · intro f hf
              simp only [mem_filter] at hf
              exact ⟨(e, f), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨he, hf.1⟩, hf.2⟩, rfl⟩, rfl⟩
          rw [hcardTgt]
          calc
            ∑ e ∈ edgeSet N, ((edgeSet N).filter (fun f => f.1 = e.1)).card
                = ∑ _e ∈ edgeSet N, N * (N - 1) := Finset.sum_congr rfl fun e _ => edgeSet_orient_card N e.1
            _ = (edgeSet N).card * (N * (N - 1)) := by simp
            _ = 2 * (N * (N - 1)) * (N * (N - 1)) := by rw [edgeSet_card]
            _ ≤ 2 * (N * N) * (N * N) := by
              have h1 : N * (N - 1) ≤ N * N := Nat.mul_le_mul_left N (Nat.sub_le N 1)
              exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h1
            _ = 2 * N ^ 4 := by ring
        exact hle.trans hTgt
      calc
        ∑ p₀ ∈ validTypedPairs N m τ0,
            ((validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀)).card
            ≤ ∑ _p₀ ∈ validTypedPairs N m τ0, 2 * N ^ 4 := Finset.sum_le_sum hfib
        _ = (validTypedPairs N m τ0).card * (2 * N ^ 4) := by simp
        _ ≤ ((2 * N ^ 4) ^ (Finset.univ.filter (fun i : Fin m => τ0 i = 0)).card *
              (8 * B) ^ (Finset.univ.filter (fun i : Fin m => τ0 i ≠ 0)).card) * (2 * N ^ 4) :=
            Nat.mul_le_mul_right _ (ih (by omega) τ0)
        _ = (2 * N ^ 4) ^ (Finset.univ.filter (fun i : Fin (m + 1) => τ i = 0)).card *
              (8 * B) ^ (Finset.univ.filter (fun i : Fin (m + 1) => τ i ≠ 0)).card := by
            rw [hc0, hc1, if_pos hlast0, if_neg (not_not.mpr hlast0), pow_succ]; ring
    · -- Case `τ (last m) ≠ 0`: at least one endpoint of `L (last m)` is in `vertsBefore`,
      -- giving `≤ 8 * m ≤ 8 * B` choices for `L (last m)`, and then `Φ (last m)` is UNIQUELY determined!
      have hfib : ∀ p₀ ∈ validTypedPairs N m τ0,
          ((validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀)).card ≤ 8 * B := by
        intro p₀ _
        let U : Finset (Cell N) :=
          Finset.univ.biUnion (fun j : Fin m => ({src (p₀.1 j), dst (p₀.1 j)} : Finset (Cell N)))
        have hVlast : ∀ p ∈ (validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀),
            vertsBefore p.1 (Fin.last m) = U := by
          intro p hp
          have hproj := congrArg Prod.fst (mem_filter.mp hp).2
          ext x
          simp only [vertsBefore, U, mem_biUnion, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, hx⟩
            have hjlt : j.val < m := hj
            refine ⟨⟨j.val, hjlt⟩, ?_⟩
            have hjeq : p.1 j = p₀.1 ⟨j.val, hjlt⟩ := by
              have hjc : j = (⟨j.val, hjlt⟩ : Fin m).castSucc := Fin.ext rfl
              conv_lhs => rw [hjc]
              exact congrFun hproj ⟨j.val, hjlt⟩
            rwa [← hjeq]
          · rintro ⟨j, hx⟩
            refine ⟨j.castSucc, Fin.castSucc_lt_last j, ?_⟩
            have hjeq : p.1 j.castSucc = p₀.1 j := congrFun hproj j
            rwa [hjeq]
        have hto : ∀ p ∈ (validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀),
            p.1 (Fin.last m) ∈ (edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U) := by
          intro p hp
          have hv := (mem_filter.mp (mem_filter.mp hp).1).2
          have ht : edgeType p.1 (Fin.last m) ≠ 0 := by
            rw [hv.2.1 (Fin.last m)]; exact hlast0
          have htouch : src (p.1 (Fin.last m)) ∈ vertsBefore p.1 (Fin.last m) ∨
              dst (p.1 (Fin.last m)) ∈ vertsBefore p.1 (Fin.last m) := by
            by_contra hno
            push Not at hno
            exact ht (by simp [edgeType, hno.1, hno.2])
          rw [hVlast p hp] at htouch
          exact mem_filter.mpr ⟨hv.1 (Fin.last m), htouch⟩
        -- Crucially: once `L (last m)` is fixed, `Φ (last m)` is UNIQUELY determined!
        have hinj : ∀ p₁ ∈ (validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀),
            ∀ p₂ ∈ (validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀),
            p₁.1 (Fin.last m) = p₂.1 (Fin.last m) → p₁ = p₂ := by
          intro p₁ h1 p₂ h2 hLeq
          have hp1 := (mem_filter.mp h1).2
          have hp2 := (mem_filter.mp h2).2
          have hv1 := (mem_filter.mp (mem_filter.mp h1).1).2
          have hv2 := (mem_filter.mp (mem_filter.mp h2).1).2
          have hLfull : p₁.1 = p₂.1 := by
            funext i
            exact Fin.lastCases hLeq
              (fun j => (congrFun (congrArg Prod.fst hp1) j).trans
                (congrFun (congrArg Prod.fst hp2) j).symm) i
          have htouch := (mem_filter.mp (hto p₁ h1)).2
          have hΦlast : p₁.2 (Fin.last m) = p₂.2 (Fin.last m) := by
            have hb12 : (p₁.2 (Fin.last m)).1 = (p₂.2 (Fin.last m)).1 := by
              rw [hv1.2.2.2.1 (Fin.last m), hv2.2.2.2.1 (Fin.last m), hLeq]
            have hsrc_eq_of_eq : src (p₁.2 (Fin.last m)) = src (p₂.2 (Fin.last m)) →
                p₁.2 (Fin.last m) = p₂.2 (Fin.last m) := by
              intro hs
              cases he1 : p₁.2 (Fin.last m) with
              | mk b1 x1 =>
                cases he2 : p₂.2 (Fin.last m) with
                | mk b2 x2 =>
                  rw [he1, he2] at hb12 hs
                  simp only [src] at hs
                  exact Prod.ext hb12 hs
            rcases htouch with hs | hd
            · rcases mem_biUnion.mp hs with ⟨j, _, hj⟩
              have hj1 : p₁.1 j.castSucc = p₀.1 j := congrFun (congrArg Prod.fst hp1) j
              have hj2 : p₂.1 j.castSucc = p₀.1 j := congrFun (congrArg Prod.fst hp2) j
              have hΦj : p₁.2 j.castSucc = p₂.2 j.castSucc :=
                (congrFun (congrArg Prod.snd hp1) j).trans
                  (congrFun (congrArg Prod.snd hp2) j).symm
              simp only [mem_insert, mem_singleton] at hj
              apply hsrc_eq_of_eq
              rcases hj with hjs | hjd
              · have hs1 := hv1.2.2.2.2.1 (Fin.last m) j.castSucc (by rw [hj1]; exact hjs)
                have hs2 := hv2.2.2.2.2.1 (Fin.last m) j.castSucc (by rw [← hLeq, hj2]; exact hjs)
                rw [hs1, hs2, hΦj]
              · have hs1 := hv1.2.2.2.2.2.1 (Fin.last m) j.castSucc (by rw [hj1]; exact hjd)
                have hs2 := hv2.2.2.2.2.2.1 (Fin.last m) j.castSucc (by rw [← hLeq, hj2]; exact hjd)
                rw [hs1, hs2, hΦj]
            · rcases mem_biUnion.mp hd with ⟨j, _, hj⟩
              have hj1 : p₁.1 j.castSucc = p₀.1 j := congrFun (congrArg Prod.fst hp1) j
              have hj2 : p₂.1 j.castSucc = p₀.1 j := congrFun (congrArg Prod.fst hp2) j
              have hΦj : p₁.2 j.castSucc = p₂.2 j.castSucc :=
                (congrFun (congrArg Prod.snd hp1) j).trans
                  (congrFun (congrArg Prod.snd hp2) j).symm
              simp only [mem_insert, mem_singleton] at hj
              have hdstEq : dst (p₁.2 (Fin.last m)) = dst (p₂.2 (Fin.last m)) := by
                rcases hj with hjs | hjd
                · have hs1 := hv1.2.2.2.2.2.1 j.castSucc (Fin.last m) (by rw [hj1]; exact hjs.symm)
                  have hs2 := hv2.2.2.2.2.2.1 j.castSucc (Fin.last m) (by rw [← hLeq, hj2]; exact hjs.symm)
                  rw [← hs1, ← hs2, hΦj]
                · have hd1 := hv1.2.2.2.2.2.2 (Fin.last m) j.castSucc (by rw [hj1]; exact hjd)
                  have hd2 := hv2.2.2.2.2.2.2 (Fin.last m) j.castSucc (by rw [← hLeq, hj2]; exact hjd)
                  rw [hd1, hd2, hΦj]
              have ha1 := orientAdj_src_dst (hv1.2.2.1 (Fin.last m))
              have ha2 := orientAdj_src_dst (hv2.2.2.1 (Fin.last m))
              rw [hb12, hdstEq] at ha1
              exact hsrc_eq_of_eq (orientAdj_unique_src ha1 ha2)
          apply Prod.ext hLfull
          funext i
          exact Fin.lastCases hΦlast
            (fun j => (congrFun (congrArg Prod.snd hp1) j).trans
              (congrFun (congrArg Prod.snd hp2) j).symm) i
        have hle : ((validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀)).card ≤
            ((edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U)).card :=
          Finset.card_le_card_of_injOn
            (fun p : (Fin (m + 1) → Edge N) × (Fin (m + 1) → Edge N) => p.1 (Fin.last m))
            (fun p hp => hto p (Finset.mem_coe.mp hp))
            (fun p₁ h1 p₂ h2 h => hinj p₁ (Finset.mem_coe.mp h1) p₂ (Finset.mem_coe.mp h2) h)
        have hUcard : U.card ≤ 2 * m := by
          calc
            U.card ≤ ∑ j : Fin m, ({src (p₀.1 j), dst (p₀.1 j)} : Finset (Cell N)).card :=
              card_biUnion_le
            _ ≤ ∑ _j : Fin m, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
            _ = 2 * m := by simp [mul_comm]
        have hbad_le : ((edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U)).card ≤ 4 * U.card := by
          have hsub : (edgeSet N).filter (fun e => src e ∈ U ∨ dst e ∈ U) ⊆
              U.biUnion (fun x => (edgeSet N).filter (fun e => x = src e ∨ x = dst e)) := by
            intro e he
            simp only [mem_filter, mem_biUnion] at he ⊢
            rcases he.2 with hs | hd
            · exact ⟨src e, hs, he.1, Or.inl rfl⟩
            · exact ⟨dst e, hd, he.1, Or.inr rfl⟩
          calc
            _ ≤ (U.biUnion (fun x => (edgeSet N).filter (fun e => x = src e ∨ x = dst e))).card :=
              card_le_card hsub
            _ ≤ ∑ x ∈ U, ((edgeSet N).filter (fun e => x = src e ∨ x = dst e)).card := card_biUnion_le
            _ ≤ ∑ _x ∈ U, 4 := Finset.sum_le_sum fun x _ => incident_edges_card_le x
            _ = 4 * U.card := by simp [mul_comm]
        exact hle.trans (hbad_le.trans (by omega))
      calc
        ∑ p₀ ∈ validTypedPairs N m τ0,
            ((validTypedPairs N (m + 1) τ).filter (fun p => proj p = p₀)).card
            ≤ ∑ _p₀ ∈ validTypedPairs N m τ0, 8 * B := Finset.sum_le_sum hfib
        _ = (validTypedPairs N m τ0).card * (8 * B) := by simp
        _ ≤ ((2 * N ^ 4) ^ (Finset.univ.filter (fun i : Fin m => τ0 i = 0)).card *
              (8 * B) ^ (Finset.univ.filter (fun i : Fin m => τ0 i ≠ 0)).card) * (8 * B) :=
            Nat.mul_le_mul_right _ (ih (by omega) τ0)
        _ = (2 * N ^ 4) ^ (Finset.univ.filter (fun i : Fin (m + 1) => τ i = 0)).card *
              (8 * B) ^ (Finset.univ.filter (fun i : Fin (m + 1) => τ i ≠ 0)).card := by
            rw [hc0, hc1, if_neg hlast0, if_pos hlast0, add_zero, pow_succ]; ring

lemma badSum_le_div_sq (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 * k + 2 ≤ N →
      (badSum N k : ℝ) / ((N * N).factorial : ℝ) ≤ C / ((N : ℝ) ^ 2) := by
  classical
  let C : ℝ := (3 : ℝ) ^ k * ((2 : ℝ) ^ k * (8 * k : ℝ) ^ k * (2 : ℝ) ^ (2 * k))
  refine ⟨C, by positivity, fun N hN => ?_⟩
  -- For each `T ∈ badSets N k`, choose a greedy enumeration `L_T` with a type-1 edge
  let badTypes : Finset (Fin k → Fin 3) :=
    Finset.univ.filter (fun τ => ∃ j : Fin k, τ j = 1)
  have hT_choose : ∀ T : Finset (Edge N), T ∈ badSets N k →
      ∃ L : Fin k → Edge N, Function.Injective L ∧ Finset.univ.image L = T ∧
        (∀ i, L i ∈ edgeSet N) ∧ (edgeType L) ∈ badTypes := by
    intro T hT
    obtain ⟨L, h1, h2, h3, j, hj⟩ := exists_type1_of_greedy_bad hT
    exact ⟨L, h1, h2, h3, mem_filter.mpr ⟨mem_univ _, j, hj⟩⟩
  let τOf (T : Finset (Edge N)) : Fin k → Fin 3 :=
    if hT : T ∈ badSets N k then edgeType (Classical.choose (hT_choose T hT)) else fun _ => 0
  have hτ_mem : ∀ T ∈ badSets N k, τOf T ∈ badTypes := fun T hT => by
    simp only [τOf, dif_pos hT]
    exact (Classical.choose_spec (hT_choose T hT)).2.2.2
  -- Group `badSum N k` by `τ ∈ badTypes`
  have hgroup : (badSum N k : ℝ) =
      ∑ τ ∈ badTypes,
        ∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
          ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card : ℝ) := by
    unfold badSum
    push_cast
    rw [Finset.sum_fiberwise_of_maps_to hτ_mem]
  rw [hgroup, Finset.sum_div]
  have hterm : ∀ τ ∈ badTypes,
      (∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
        ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card : ℝ)) /
        ((N * N).factorial : ℝ) ≤
        ((2 : ℝ) ^ k * (8 * k : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) / ((N : ℝ) ^ 2) := by
    intro τ hτ
    let t0 := (Finset.univ.filter (fun i : Fin k => τ i = 0)).card
    let t1 := (Finset.univ.filter (fun i : Fin k => τ i = 1)).card
    let tne0 := (Finset.univ.filter (fun i : Fin k => τ i ≠ 0)).card
    let v := 2 * t0 + t1
    have ht1_pos : 1 ≤ t1 := by
      rcases (mem_filter.mp hτ).2 with ⟨j, hj⟩
      exact Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    have hv_le : v ≤ 2 * k := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => τ i = 0))
          (Finset.univ.filter (fun i : Fin k => τ i = 1)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [mem_filter] at h1 h2; rw [h1.2] at h2; exact absurd h2.2 (by decide)
      have hsum : t0 + t1 ≤ k := by
        calc
          t0 + t1 = ((Finset.univ.filter (fun i : Fin k => τ i = 0)) ∪
            (Finset.univ.filter (fun i : Fin k => τ i = 1))).card := (card_union_of_disjoint hdisj).symm
          _ ≤ (Finset.univ : Finset (Fin k)).card := card_le_card (subset_univ _)
          _ = k := card_fin k
      omega
    have ht0_le : t0 ≤ k := (Finset.card_filter_le _ _).trans_eq (card_fin k)
    have htne0_le : tne0 ≤ k := (Finset.card_filter_le _ _).trans_eq (card_fin k)
    -- For every `T` in this fiber, `|verts T| = v`, and `(T, φ)` injects into `validTypedPairs N k τ`
    have hsum_le :
        (∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
          (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card) ≤
        (validTypedPairs N k τ).card * (N * N - v).factorial := by
      let S_τ := (badSets N k).filter (fun T => τOf T = τ)
      -- Rewrite each summand using `card_perm_restrict_eq`
      have hterm_eq : ∀ T ∈ S_τ,
          (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card =
            (Finset.univ.filter (fun φ : verts T → Cell N => Function.Injective φ ∧
              ∀ e (he : e ∈ T), orientAdj e.1
                (φ ⟨src e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
                (φ ⟨dst e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩))).card *
              (N * N - v).factorial := by
        intro T hT
        have hTbad := (mem_filter.mp hT).1
        have hTτ := (mem_filter.mp hT).2
        let L := Classical.choose (hT_choose T hTbad)
        have hLspec := Classical.choose_spec (hT_choose T hTbad)
        have hLτ : edgeType L = τ := by simpa [τOf, dif_pos hTbad] using hTτ
        have hVcard : (verts T).card = v := by
          have := verts_card_eq_type_count L hLspec.2.2.1
          rw [hLspec.2.1, hLτ] at this
          exact this
        let P : (verts T → Cell N) → Prop := fun φ =>
          ∀ e (he : e ∈ T), orientAdj e.1
            (φ ⟨src e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
            (φ ⟨dst e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
        have hf : Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π) =
            Finset.univ.filter (fun π : Equiv.Perm (Cell N) => P (fun x : verts T => π x.1)) := by
          ext π; simp [P, badEvent]
        rw [hf, card_perm_restrict_eq (verts T) P]
        have hcardV : Fintype.card (Cell N) - (verts T).card = N * N - v := by simp [Cell, hVcard]
        rw [hcardV]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
      apply Nat.mul_le_mul_right
      -- Now inject the disjoint union over `T ∈ S_τ` of valid injective `φ : verts T → Cell N`
      -- into `validTypedPairs N k τ`
      let sigS := S_τ.sigma (fun T => Finset.univ.filter (fun φ : verts T → Cell N =>
        Function.Injective φ ∧
        ∀ e (he : e ∈ T), orientAdj e.1
          (φ ⟨src e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩)
          (φ ⟨dst e, mem_biUnion.mpr ⟨e, he, by simp⟩⟩)))
      rw [← Finset.card_sigma]
      let c0 : Cell N := (⟨0, by omega⟩, ⟨0, by omega⟩)
      let toPair : (Σ T : Finset (Edge N), verts T → Cell N) →
          (Fin k → Edge N) × (Fin k → Edge N) := fun ⟨T, φ⟩ =>
        if hT : T ∈ badSets N k then
          let L := Classical.choose (hT_choose T hT)
          have himg : Finset.univ.image L = T := (Classical.choose_spec (hT_choose T hT)).2.1
          (L, fun i =>
            ((L i).1, φ ⟨src (L i), mem_biUnion.mpr ⟨L i, himg ▸ mem_image_of_mem L (mem_univ i), by simp⟩⟩))
        else (fun _ => (false, c0), fun _ => (false, c0))
      refine Finset.card_le_card_of_injOn toPair ?_ ?_
      · intro ⟨T, φ⟩ hmem
        have hmem' : (⟨T, φ⟩ : Σ T : Finset (Edge N), verts T → Cell N) ∈ sigS := Finset.mem_coe.mp hmem
        simp only [sigS, mem_sigma, S_τ, mem_filter, mem_univ, true_and] at hmem'
        rcases hmem' with ⟨⟨hTbad, hTτ⟩, hinjφ, hPφ⟩
        rw [Finset.mem_coe]
        unfold validTypedPairs
        rw [Finset.mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simp only [toPair, dif_pos hTbad, IsValidTypedPair]
        let L := Classical.choose (hT_choose T hTbad)
        have hLspec := Classical.choose_spec (hT_choose T hTbad)
        have hLτ : edgeType L = τ := by simpa [τOf, dif_pos hTbad] using hTτ
        have hmemT : ∀ i : Fin k, L i ∈ T := fun i => hLspec.2.1 ▸ mem_image_of_mem L (mem_univ i)
        have hvalidΦ : ∀ i : Fin k,
            ((L i).1, φ ⟨src (L i), mem_biUnion.mpr ⟨L i, hmemT i, by simp⟩⟩) ∈ edgeSet N ∧
            dst ((L i).1, φ ⟨src (L i), mem_biUnion.mpr ⟨L i, hmemT i, by simp⟩⟩) =
              φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, hmemT i, by simp⟩⟩ := by
          intro i
          have hadj := hPφ (L i) (hmemT i)
          cases hb : (L i).1
          · rw [hb] at hadj
            simp only [orientAdj, Bool.false_eq_true, ↓reduceIte, HAdj] at hadj
            have hlt : (φ ⟨src (L i), mem_biUnion.mpr ⟨L i, hmemT i, by simp⟩⟩).2.val + 1 < N := by
              have := (φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, hmemT i, by simp⟩⟩).2.isLt; omega
            refine ⟨by simp [edgeSet, validEdge, hlt], ?_⟩
            simp only [dst, Bool.false_eq_true, ↓reduceIte, dif_pos hlt]
            exact Prod.ext hadj.1.symm (Fin.ext hadj.2.symm)
          · rw [hb] at hadj
            simp only [orientAdj, ↓reduceIte, VAdj] at hadj
            have hlt : (φ ⟨src (L i), mem_biUnion.mpr ⟨L i, hmemT i, by simp⟩⟩).1.val + 1 < N := by
              have := (φ ⟨dst (L i), mem_biUnion.mpr ⟨L i, hmemT i, by simp⟩⟩).1.isLt; omega
            refine ⟨by simp [edgeSet, validEdge, hlt], ?_⟩
            simp only [dst, ↓reduceIte, dif_pos hlt]
            exact Prod.ext (Fin.ext hadj.1.symm) hadj.2.symm
        refine ⟨hLspec.2.2.1, fun i => congrFun hLτ i, fun i => (hvalidΦ i).1, fun _ => trivial,
          ?_, ?_, ?_⟩
        · intro i j h
          change φ ⟨src (L i), _⟩ = φ ⟨src (L j), _⟩
          congr 1; exact Subtype.ext h
        · intro i j h
          change φ ⟨src (L i), _⟩ = dst ((L j).1, φ ⟨src (L j), _⟩)
          rw [(hvalidΦ j).2]
          congr 1; exact Subtype.ext h
        · intro i j h
          rw [(hvalidΦ i).2, (hvalidΦ j).2]
          congr 1; exact Subtype.ext h
      · intro ⟨T₁, φ₁⟩ h1 ⟨T₂, φ₂⟩ h2 hEq
        have h1' : (⟨T₁, φ₁⟩ : Σ T : Finset (Edge N), verts T → Cell N) ∈ sigS := Finset.mem_coe.mp h1
        have h2' : (⟨T₂, φ₂⟩ : Σ T : Finset (Edge N), verts T → Cell N) ∈ sigS := Finset.mem_coe.mp h2
        simp only [sigS, mem_sigma, S_τ, mem_filter, mem_univ, true_and] at h1' h2'
        rcases h1' with ⟨⟨hT1, _⟩, _, hP1⟩
        rcases h2' with ⟨⟨hT2, _⟩, _, hP2⟩
        simp only [toPair, dif_pos hT1, dif_pos hT2, Prod.mk.injEq] at hEq
        let L₁ := Classical.choose (hT_choose T₁ hT1)
        let L₂ := Classical.choose (hT_choose T₂ hT2)
        have hL1spec := Classical.choose_spec (hT_choose T₁ hT1)
        have hL2spec := Classical.choose_spec (hT_choose T₂ hT2)
        have hTeq : T₁ = T₂ := by
          rw [← hL1spec.2.1, ← hL2spec.2.1, hEq.1]
        subst hTeq
        have hφeq : φ₁ = φ₂ := by
          funext ⟨x, hx⟩
          rcases mem_biUnion.mp hx with ⟨e, heT, hxe⟩
          rw [← hL1spec.2.1] at heT
          rcases mem_image.mp heT with ⟨i, _, rfl⟩
          have hsrc : φ₁ ⟨src (L₁ i), mem_biUnion.mpr ⟨L₁ i, hL1spec.2.1 ▸ mem_image_of_mem L₁ (mem_univ i), by simp⟩⟩ =
              φ₂ ⟨src (L₁ i), mem_biUnion.mpr ⟨L₁ i, hL1spec.2.1 ▸ mem_image_of_mem L₁ (mem_univ i), by simp⟩⟩ :=
            congrArg Prod.snd (congrFun hEq.2 i)
          simp only [mem_insert, mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · exact hsrc
          · have ha1 := hP1 (L₁ i) (hL1spec.2.1 ▸ mem_image_of_mem L₁ (mem_univ i))
            have ha2 := hP2 (L₁ i) (hL1spec.2.1 ▸ mem_image_of_mem L₁ (mem_univ i))
            rw [hsrc] at ha1
            exact orientAdj_unique_dst ha1 ha2
        subst hφeq
        rfl
    -- Now convert `hsum_le` to a real bound using `card_validTypedPairs_le` and `descFactorial_bounds`
    have hvp := card_validTypedPairs_le N k τ
    have hvN : v ≤ N * N := by nlinarith
    have hfac := (descFactorial_bounds (N * N) v hvN).1
    have hhalf : N * N ≤ 2 * (N * N - v) := by
      have : 2 * v ≤ N * N := by nlinarith
      omega
    have hfac2 : (N * N) ^ v * (N * N - v).factorial ≤ 2 ^ v * (N * N).factorial := by
      calc
        (N * N) ^ v * (N * N - v).factorial
            ≤ (2 * (N * N - v)) ^ v * (N * N - v).factorial :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hhalf v)
        _ = 2 ^ v * ((N * N - v) ^ v * (N * N - v).factorial) := by rw [mul_pow]; ring
        _ ≤ 2 ^ v * (N * N).factorial := Nat.mul_le_mul_left _ hfac
    have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : 0 < N := by omega
      positivity
    have hfac_pos : (0 : ℝ) < ((N * N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnat_bound :
        (∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
          (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card) *
          (N * N) ≤
        (2 ^ k * (8 * k) ^ k * 2 ^ (2 * k)) * (N * N).factorial := by
      -- Multiply by `(N*N)^v` first and cancel `(N*N)^(2*t0 + t1 - 1)`!
      have hpow_split : (N * N) ^ (2 * t0) * (N * N) ≤ (N * N) ^ v := by
        have h1 : 2 * t0 + 1 ≤ v := by omega
        calc
          (N * N) ^ (2 * t0) * (N * N) = (N * N) ^ (2 * t0 + 1) := (pow_succ _ _).symm
          _ ≤ (N * N) ^ v := Nat.pow_le_pow_right (by nlinarith) h1
      have hmul :
          (∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
            (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card) *
            ((N * N) ^ (2 * t0) * (N * N)) ≤
          ((2 ^ k * (8 * k) ^ k * 2 ^ (2 * k)) * (N * N).factorial) * (N * N) ^ (2 * t0) := by
        have hvp' : (validTypedPairs N k τ).card ≤ 2 ^ t0 * (N * N) ^ (2 * t0) * (8 * k) ^ tne0 := by
          have : (2 * N ^ 4) ^ t0 = 2 ^ t0 * (N * N) ^ (2 * t0) := by
            rw [mul_pow, pow_mul]; congr 1; ring
          rw [this] at hvp
          exact hvp
        have h2le : 2 ^ t0 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) ht0_le
        have h8le : (8 * k) ^ tne0 ≤ (8 * k) ^ k := by
          rcases eq_or_ne k 0 with rfl | hk
          · have : tne0 = 0 := by omega
            simp [this]
          · exact Nat.pow_le_pow_right (by omega) htne0_le
        have h2vle : 2 ^ v ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) hv_le
        calc
          _ ≤ ((validTypedPairs N k τ).card * (N * N - v).factorial) * (N * N) ^ v :=
            Nat.mul_le_mul hsum_le hpow_split
          _ = (validTypedPairs N k τ).card * ((N * N) ^ v * (N * N - v).factorial) := by ring
          _ ≤ (2 ^ t0 * (N * N) ^ (2 * t0) * (8 * k) ^ tne0) * (2 ^ v * (N * N).factorial) :=
            Nat.mul_le_mul hvp' hfac2
          _ = (2 ^ t0 * (8 * k) ^ tne0 * 2 ^ v) * (N * N).factorial * (N * N) ^ (2 * t0) := by ring
          _ ≤ (2 ^ k * (8 * k) ^ k * 2 ^ (2 * k)) * (N * N).factorial * (N * N) ^ (2 * t0) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul h2le h8le) h2vle))
      have hpos_pow : 0 < (N * N) ^ (2 * t0) := by
        have : 0 < N * N := by nlinarith
        positivity
      exact Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc, mul_comm (N * N) ((N * N) ^ (2 * t0))] using hmul) hpos_pow
    have hreal_bound :
        (∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
          ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card : ℝ)) *
          (N : ℝ) ^ 2 ≤
        ((2 : ℝ) ^ k * (8 * k : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * ((N * N).factorial : ℝ) := by
      have hcast : ((∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
            (Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card) *
            (N * N) : ℝ) ≤
          (((2 ^ k * (8 * k) ^ k * 2 ^ (2 * k)) * (N * N).factorial : ℕ) : ℝ) := by
        exact_mod_cast hnat_bound
      push_cast at hcast
      simpa only [sq] using hcast
    rw [div_le_div_iff₀ hfac_pos hN2pos]
    exact hreal_bound
  calc
    ∑ τ ∈ badTypes,
        (∑ T ∈ (badSets N k).filter (fun T => τOf T = τ),
          ((Finset.univ.filter (fun π : Equiv.Perm (Cell N) => ∀ e ∈ T, badEvent e π)).card : ℝ)) /
          ((N * N).factorial : ℝ)
        ≤ ∑ _τ ∈ badTypes,
            ((2 : ℝ) ^ k * (8 * k : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) / ((N : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
    _ = (badTypes.card : ℝ) * (((2 : ℝ) ^ k * (8 * k : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) / ((N : ℝ) ^ 2)) := by
          simp
    _ ≤ (3 : ℝ) ^ k * (((2 : ℝ) ^ k * (8 * k : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) / ((N : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hbc : badTypes.card ≤ 3 ^ k := by
            calc
              badTypes.card ≤ (Finset.univ : Finset (Fin k → Fin 3)).card := card_le_card (subset_univ _)
              _ = 3 ^ k := by simp
          exact_mod_cast hbc
    _ = C / ((N : ℝ) ^ 2) := by dsimp only [C]; ring

lemma tendsto_badSum (k : ℕ) :
    Tendsto (fun N : ℕ => (badSum N k : ℝ) / ((N * N).factorial : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := badSum_le_div_sq k
  have hzero : Tendsto (fun N : ℕ => C / ((N : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using hinv.pow 2
    simpa [div_eq_mul_inv] using hsq.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · exact Eventually.of_forall fun N => by positivity
  · filter_upwards [Filter.eventually_ge_atTop (2 * k + 2)] with N hN
    exact hC N hN

lemma tendsto_momentSum (k : ℕ) :
    Tendsto (fun N : ℕ => (momentSum N k : ℝ) / ((N * N).factorial : ℝ))
      atTop (𝓝 ((2 : ℝ) ^ k / (k.factorial : ℝ))) := by
  have hadd := (tendsto_goodSum k).add (tendsto_badSum k)
  rw [add_zero] at hadd
  refine hadd.congr fun N => ?_
  rw [momentSum_eq_good_add_bad]
  push_cast
  rw [add_div]

/-! ### Section 7: Final limit `f N N → exp (-2)` -/

theorem main_proof : Tendsto (fun N : ℕ => f N N) atTop (𝓝 (Real.exp (-2))) := by
  have hexp : Tendsto (fun r : ℕ => ∑ k ∈ Finset.range r, (-2 : ℝ) ^ k / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp (-2))) := by
    have hsum := (NormedSpace.expSeries_div_hasSum_exp (-2 : ℝ)).tendsto_sum_nat
    simpa only [Real.exp_eq_exp_ℝ] using hsum
  rw [Metric.tendsto_atTop] at hexp ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := hexp (ε / 2) (by linarith)
  let K := R
  have hlo_err : |∑ k ∈ Finset.range (2 * K + 2), (-2 : ℝ) ^ k / (k.factorial : ℝ) - Real.exp (-2)| < ε / 2 := by
    simpa [Real.dist_eq] using hR (2 * K + 2) (by omega)
  have hhi_err : |∑ k ∈ Finset.range (2 * K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ) - Real.exp (-2)| < ε / 2 := by
    simpa [Real.dist_eq] using hR (2 * K + 1) (by omega)
  have hlo_tend : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (2 * K + 2), (-1 : ℝ) ^ k * (momentSum N k : ℝ) / ((N * N).factorial : ℝ))
      atTop (𝓝 (∑ k ∈ Finset.range (2 * K + 2), (-2 : ℝ) ^ k / (k.factorial : ℝ))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have h := (tendsto_momentSum k).const_mul ((-1 : ℝ) ^ k)
    have hmul : (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)) = (-2 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [mul_div_assoc', ← mul_pow]; norm_num
    rw [hmul] at h
    exact h.congr fun N => by ring
  have hhi_tend : Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ k * (momentSum N k : ℝ) / ((N * N).factorial : ℝ))
      atTop (𝓝 (∑ k ∈ Finset.range (2 * K + 1), (-2 : ℝ) ^ k / (k.factorial : ℝ))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    have h := (tendsto_momentSum k).const_mul ((-1 : ℝ) ^ k)
    have hmul : (-1 : ℝ) ^ k * ((2 : ℝ) ^ k / (k.factorial : ℝ)) = (-2 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [mul_div_assoc', ← mul_pow]; norm_num
    rw [hmul] at h
    exact h.congr fun N => by ring
  rw [Metric.tendsto_atTop] at hlo_tend hhi_tend
  obtain ⟨N₁, hN₁⟩ := hlo_tend (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hhi_tend (ε / 2) (by linarith)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq] at h1 h2 ⊢
  have hlo := bonferroni_lower N K
  have hhi := bonferroni_upper N K
  rw [abs_lt] at h1 h2 hlo_err hhi_err ⊢
  constructor <;> linarith

end OMA.Proof_mo_463479

theorem OMA.solution : type_of% @OMA.S_mo_463479.main :=
  OMA.Proof_mo_463479.main_proof
