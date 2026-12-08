import OMAStatements.S_mo_313863

open OMA.S_mo_313863
open scoped Classical

namespace PercA

variable {n N : ℕ}

lemma weight_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ω : Edge n N → Bool) :
    0 ≤ weight p ω := by
  unfold weight
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs
  · exact h0
  · linarith

/-- The cylinder lemma: the probability that all edges of `S` are present is `p ^ S.card`. -/
lemma cylinder (p : ℝ) (S : Finset (Edge n N)) :
    ∑ ω : Edge n N → Bool, (if ∀ e ∈ S, ω e = true then weight p ω else 0) = p ^ S.card := by
  have key : ∀ ω : Edge n N → Bool,
      (if ∀ e ∈ S, ω e = true then weight p ω else 0) =
        ∏ e, (if e ∈ S then (if ω e = true then p else 0) else (if ω e = true then p else 1 - p)) := by
    intro ω
    unfold weight
    by_cases h : ∀ e ∈ S, ω e = true
    · rw [if_pos h]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S
      · simp [he, h e he]
      · simp [he]
    · rw [if_neg h]
      push Not at h
      obtain ⟨e, heS, hω⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp [heS, hω]
  simp_rw [key]
  rw [← Fintype.prod_sum (fun (e : Edge n N) (b : Bool) =>
    if e ∈ S then (if b = true then p else 0) else (if b = true then p else 1 - p))]
  have : ∀ e : Edge n N, (∑ b : Bool, (if e ∈ S then (if b = true then p else 0)
      else (if b = true then p else 1 - p))) = if e ∈ S then p else 1 := by
    intro e
    by_cases he : e ∈ S <;> simp [he]
  simp_rw [this]
  rw [Finset.prod_ite_mem Finset.univ S (fun _ => p)]
  simp

end PercA

namespace PercA

variable {n N : ℕ}

/-- paths from `x` to `y` -/
def paths (n N : ℕ) (x y : Fin N) : Finset (Fin (n + 1) → Fin N) :=
  Finset.univ.filter (fun f => f 0 = x ∧ f (Fin.last n) = y)

/-- the `n` edges used by a path -/
def edgeSet (f : Fin (n + 1) → Fin N) : Finset (Edge n N) :=
  Finset.univ.image (fun j : Fin n => (j, f j.castSucc, f j.succ))

lemma card_edgeSet (f : Fin (n + 1) → Fin N) : (edgeSet f).card = n := by
  unfold edgeSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using congrArg Prod.fst h

lemma connected_iff (x y : Fin N) (ω : Edge n N → Bool) :
    Connected n N x y ω ↔ ∃ f ∈ paths n N x y, ∀ e ∈ edgeSet f, ω e = true := by
  unfold Connected paths edgeSet
  constructor
  · rintro ⟨f, h0, h1, h2⟩
    refine ⟨f, by simp [h0, h1], ?_⟩
    intro e he
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨j, rfl⟩ := he
    exact h2 j
  · rintro ⟨f, hf, h⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    exact ⟨f, hf.1, hf.2, fun j => h _ (by simp)⟩

lemma card_paths_le (m : ℕ) (x y : Fin N) : (paths (m + 1) N x y).card ≤ N ^ m := by
  have h := Finset.card_le_card_of_injOn
    (s := paths (m + 1) N x y) (t := (Finset.univ : Finset (Fin m → Fin N)))
    (fun f i => f i.succ.castSucc) (by intro f _; simp) ?_
  · simpa using h
  · intro f hf g hg hfg
    simp only [paths, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
    funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · rw [hf.1, hg.1]
    · refine Fin.lastCases ?_ (fun i => ?_) k'
      · have := hf.2; have := hg.2
        simp only [Fin.succ_last] at *
        rw [hf.2, hg.2]
      · exact congrFun hfg i

lemma connProb_le (m : ℕ) (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x y : Fin N) :
    connProb (m + 1) N p x y ≤ (N : ℝ) ^ m * p ^ (m + 1) := by
  have step : ∀ ω : Edge (m + 1) N → Bool,
      (if Connected (m + 1) N x y ω then weight p ω else 0) ≤
        ∑ f ∈ paths (m + 1) N x y,
          (if ∀ e ∈ edgeSet f, ω e = true then weight p ω else 0) := by
    intro ω
    by_cases hc : Connected (m + 1) N x y ω
    · rw [if_pos hc]
      obtain ⟨f, hf, hfo⟩ := (connected_iff x y ω).1 hc
      calc weight p ω = (if ∀ e ∈ edgeSet f, ω e = true then weight p ω else 0) := by
            rw [if_pos hfo]
        _ ≤ _ := Finset.single_le_sum (f := fun f =>
              (if ∀ e ∈ edgeSet f, ω e = true then weight p ω else 0))
              (fun g _ => by split_ifs <;> [exact weight_nonneg h0 h1 ω; exact le_refl _]) hf
    · rw [if_neg hc]
      exact Finset.sum_nonneg fun f _ => by
        split_ifs <;> [exact weight_nonneg h0 h1 ω; exact le_refl _]
  calc connProb (m + 1) N p x y
      ≤ ∑ ω : Edge (m + 1) N → Bool, ∑ f ∈ paths (m + 1) N x y,
          (if ∀ e ∈ edgeSet f, ω e = true then weight p ω else 0) :=
        Finset.sum_le_sum fun ω _ => step ω
    _ = ∑ f ∈ paths (m + 1) N x y, ∑ ω : Edge (m + 1) N → Bool,
          (if ∀ e ∈ edgeSet f, ω e = true then weight p ω else 0) := Finset.sum_comm
    _ = ∑ f ∈ paths (m + 1) N x y, p ^ (m + 1) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [cylinder, card_edgeSet]
    _ = ((paths (m + 1) N x y).card : ℝ) * p ^ (m + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ m * p ^ (m + 1) := by
        have : ((paths (m + 1) N x y).card : ℝ) ≤ (N : ℝ) ^ m := by
          exact_mod_cast card_paths_le m x y
        exact mul_le_mul_of_nonneg_right this (pow_nonneg h0 _)

end PercA

namespace PercA

variable {n N : ℕ}

lemma cs_bound {ι : Type*} [Fintype ι] (W X I : ι → ℝ) (hW : ∀ i, 0 ≤ W i)
    (hXI : ∀ i, X i * I i = X i) (hI : ∀ i, I i * I i = I i) :
    (∑ i, W i * X i) ^ 2 ≤ (∑ i, W i * I i) * (∑ i, W i * X i ^ 2) := by
  have h : ∀ t : ℝ, 0 ≤ (∑ i, W i * I i) * (t * t) + (-2 * ∑ i, W i * X i) * t
      + ∑ i, W i * X i ^ 2 := by
    intro t
    have e : (∑ i, W i * I i) * (t * t) + (-2 * ∑ i, W i * X i) * t + ∑ i, W i * X i ^ 2
        = ∑ i, W i * (X i - t * I i) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := hXI i
      have h2 := hI i
      have h3 : (X i - t * I i) ^ 2 = X i ^ 2 - 2 * t * (X i * I i) + t ^ 2 * (I i * I i) := by ring
      rw [h3, h1, h2]
      ring
    rw [e]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (sq_nonneg _)
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- number of open paths -/
noncomputable def cnt (x y : Fin N) (ω : Edge n N → Bool) : ℝ :=
  ∑ f ∈ paths n N x y, if ∀ e ∈ edgeSet f, ω e = true then (1 : ℝ) else 0

lemma cnt_nonneg (x y : Fin N) (ω : Edge n N → Bool) : 0 ≤ cnt x y ω :=
  Finset.sum_nonneg fun f _ => by split_ifs <;> norm_num

lemma cnt_mul_ind (x y : Fin N) (ω : Edge n N → Bool) :
    cnt x y ω * (if Connected n N x y ω then (1 : ℝ) else 0) = cnt x y ω := by
  by_cases hc : Connected n N x y ω
  · simp [hc]
  · rw [if_neg hc, mul_zero]
    unfold cnt
    symm
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [if_neg]
    intro h
    exact hc ((connected_iff x y ω).2 ⟨f, hf, h⟩)

lemma connProb_eq_sum (p : ℝ) (x y : Fin N) :
    connProb n N p x y = ∑ ω : Edge n N → Bool,
      weight p ω * (if Connected n N x y ω then (1 : ℝ) else 0) := by
  unfold connProb
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp

lemma sum_weight_cnt (p : ℝ) (x y : Fin N) :
    ∑ ω : Edge n N → Bool, weight p ω * cnt x y ω = ((paths n N x y).card : ℝ) * p ^ n := by
  unfold cnt
  calc ∑ ω : Edge n N → Bool, weight p ω *
        ∑ f ∈ paths n N x y, (if ∀ e ∈ edgeSet f, ω e = true then (1 : ℝ) else 0)
      = ∑ ω : Edge n N → Bool, ∑ f ∈ paths n N x y,
          (if ∀ e ∈ edgeSet f, ω e = true then weight p ω else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
    _ = ∑ f ∈ paths n N x y, ∑ ω : Edge n N → Bool,
          (if ∀ e ∈ edgeSet f, ω e = true then weight p ω else 0) := Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_congr rfl fun f _ => by rw [cylinder, card_edgeSet]]
        rw [Finset.sum_const, nsmul_eq_mul]

lemma sum_weight_cnt_sq (p : ℝ) (x y : Fin N) :
    ∑ ω : Edge n N → Bool, weight p ω * cnt x y ω ^ 2 =
      ∑ f ∈ paths n N x y, ∑ g ∈ paths n N x y, p ^ (edgeSet f ∪ edgeSet g).card := by
  unfold cnt
  calc ∑ ω : Edge n N → Bool, weight p ω *
        (∑ f ∈ paths n N x y, (if ∀ e ∈ edgeSet f, ω e = true then (1 : ℝ) else 0)) ^ 2
      = ∑ ω : Edge n N → Bool, ∑ f ∈ paths n N x y, ∑ g ∈ paths n N x y,
          (if ∀ e ∈ edgeSet f ∪ edgeSet g, ω e = true then weight p ω else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h1 : ∀ e ∈ edgeSet f, ω e = true
        · by_cases h2 : ∀ e ∈ edgeSet g, ω e = true
          · have h3 : ∀ e ∈ edgeSet f ∪ edgeSet g, ω e = true := by
              intro e he
              rcases Finset.mem_union.1 he with h | h
              exacts [h1 e h, h2 e h]
            rw [if_pos h1, if_pos h2, if_pos h3]
            ring
          · have h3 : ¬ ∀ e ∈ edgeSet f ∪ edgeSet g, ω e = true := fun h =>
              h2 fun e he => h e (Finset.mem_union_right _ he)
            rw [if_neg h2, if_neg h3]
            ring
        · have h3 : ¬ ∀ e ∈ edgeSet f ∪ edgeSet g, ω e = true := fun h =>
            h1 fun e he => h e (Finset.mem_union_left _ he)
          rw [if_neg h1, if_neg h3]
          ring
    _ = ∑ f ∈ paths n N x y, ∑ g ∈ paths n N x y, ∑ ω : Edge n N → Bool,
          (if ∀ e ∈ edgeSet f ∪ edgeSet g, ω e = true then weight p ω else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        rw [cylinder]

/-- second moment lower bound -/
lemma connProb_ge_aux (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (x y : Fin N) :
    (((paths n N x y).card : ℝ) * p ^ n) ^ 2 ≤ connProb n N p x y *
      ∑ f ∈ paths n N x y, ∑ g ∈ paths n N x y, p ^ (edgeSet f ∪ edgeSet g).card := by
  rw [← sum_weight_cnt, ← sum_weight_cnt_sq, connProb_eq_sum]
  refine cs_bound (fun ω => weight p ω) (fun ω => cnt x y ω)
    (fun ω => if Connected n N x y ω then (1 : ℝ) else 0)
    (fun ω => weight_nonneg h0 h1 ω) (fun ω => cnt_mul_ind x y ω) ?_
  intro ω
  split_ifs <;> simp

end PercA

namespace PercA

variable {n N : ℕ}

/-- the weight of one layer of a pair of paths: one shared edge or two distinct edges -/
noncomputable def sstep (p : ℝ) (a b c d : Fin N) : ℝ := if a = c ∧ b = d then p else p ^ 2

/-- the product of layer weights along a pair of paths -/
noncomputable def Phi (p : ℝ) (m : ℕ) (f g : Fin (m + 1) → Fin N) : ℝ :=
  ∏ j : Fin m, sstep p (f j.castSucc) (f j.succ) (g j.castSucc) (g j.succ)

lemma card_union (f g : Fin (n + 1) → Fin N) :
    (edgeSet f ∪ edgeSet g).card =
      ∑ j : Fin n, (if f j.castSucc = g j.castSucc ∧ f j.succ = g j.succ then 1 else 2) := by
  have hu : edgeSet f ∪ edgeSet g = Finset.univ.biUnion (fun j : Fin n =>
      ({(j, f j.castSucc, f j.succ), (j, g j.castSucc, g j.succ)} : Finset (Edge n N))) := by
    ext e
    simp only [edgeSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
    · rintro ⟨j, rfl | rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
  rw [hu, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : f j.castSucc = g j.castSucc ∧ f j.succ = g j.succ
    · rw [if_pos h, h.1, h.2]
      simp
    · rw [if_neg h, Finset.card_pair]
      intro h'
      apply h
      have := congrArg (fun e : Edge n N => (e.2.1, e.2.2)) h'
      simpa using this
  · intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
    apply hij
    rcases he with rfl | rfl <;> rcases he' with h | h <;> simpa using congrArg Prod.fst h

lemma pow_card_union (p : ℝ) (f g : Fin (n + 1) → Fin N) :
    p ^ (edgeSet f ∪ edgeSet g).card = Phi p n f g := by
  rw [card_union, ← Finset.prod_pow_eq_pow_sum]
  unfold Phi sstep
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma Phi_snoc (p : ℝ) (m : ℕ) (f g : Fin (m + 1) → Fin N) (a b : Fin N) :
    Phi p (m + 1) (Fin.snoc f a : Fin (m + 2) → Fin N) (Fin.snoc g b : Fin (m + 2) → Fin N) =
      Phi p m f g * sstep p (f (Fin.last m)) a (g (Fin.last m)) b := by
  unfold Phi
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
  · simp

lemma sum_snoc {m : ℕ} (F : (Fin (m + 1) → Fin N) → ℝ) :
    ∑ f : Fin (m + 1) → Fin N, F f =
      ∑ a : Fin N, ∑ f' : Fin m → Fin N, F (Fin.snoc f' a) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => Fin N)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma snoc_zero' {m : ℕ} (f' : Fin (m + 1) → Fin N) (a : Fin N) :
    (Fin.snoc f' a : Fin (m + 2) → Fin N) 0 = f' 0 := by
  have := Fin.snoc_castSucc (α := fun _ => Fin N) a f' 0
  exact this

/-- the state vector of the pair-of-paths transfer recursion -/
noncomputable def gv (p : ℝ) (x : Fin N) : ℕ → Fin N → Fin N → ℝ
  | 0 => fun u u' => if u = x ∧ u' = x then 1 else 0
  | m + 1 => fun v v' => ∑ u, ∑ u', gv p x m u u' * sstep p u v u' v'

lemma gv_sum (p : ℝ) (x : Fin N) (m : ℕ) (φ : Fin N → Fin N → ℝ) :
    ∑ f : Fin (m + 1) → Fin N, ∑ g : Fin (m + 1) → Fin N,
        (if f 0 = x ∧ g 0 = x then Phi p m f g * φ (f (Fin.last m)) (g (Fin.last m)) else 0) =
      ∑ u, ∑ u', gv p x m u u' * φ u u' := by
  induction m generalizing φ with
  | zero =>
    have e : ∀ F : (Fin 1 → Fin N) → ℝ, ∑ f : Fin 1 → Fin N, F f = ∑ a : Fin N, F (fun _ => a) :=
      fun F => by
        rw [← (Equiv.funUnique (Fin 1) (Fin N)).symm.sum_comp]
        rfl
    rw [e]
    simp only [e]
    simp [Phi, gv]
  | succ m ih =>
    have h1 : ∀ (a b : Fin N) (f' g' : Fin (m + 1) → Fin N),
        (if (Fin.snoc f' a : Fin (m + 2) → Fin N) 0 = x ∧ (Fin.snoc g' b : Fin (m + 2) → Fin N) 0 = x
          then Phi p (m + 1) (Fin.snoc f' a : Fin (m + 2) → Fin N)
            (Fin.snoc g' b : Fin (m + 2) → Fin N) *
            φ ((Fin.snoc f' a : Fin (m + 2) → Fin N) (Fin.last (m + 1)))
              ((Fin.snoc g' b : Fin (m + 2) → Fin N) (Fin.last (m + 1))) else 0) =
        (if f' 0 = x ∧ g' 0 = x then Phi p m f' g' *
          (sstep p (f' (Fin.last m)) a (g' (Fin.last m)) b * φ a b) else 0) := by
      intro a b f' g'
      rw [snoc_zero', snoc_zero', Phi_snoc, Fin.snoc_last, Fin.snoc_last]
      split_ifs <;> ring
    rw [sum_snoc]
    have h2 : ∀ a : Fin N, ∑ f' : Fin (m + 1) → Fin N, ∑ g : Fin (m + 2) → Fin N,
        (if (Fin.snoc f' a : Fin (m + 2) → Fin N) 0 = x ∧ g 0 = x then
          Phi p (m + 1) (Fin.snoc f' a : Fin (m + 2) → Fin N) g *
            φ ((Fin.snoc f' a : Fin (m + 2) → Fin N) (Fin.last (m + 1))) (g (Fin.last (m + 1)))
          else 0) =
        ∑ f' : Fin (m + 1) → Fin N, ∑ b : Fin N, ∑ g' : Fin (m + 1) → Fin N,
        (if f' 0 = x ∧ g' 0 = x then Phi p m f' g' *
          (sstep p (f' (Fin.last m)) a (g' (Fin.last m)) b * φ a b) else 0) := by
      intro a
      refine Finset.sum_congr rfl fun f' _ => ?_
      rw [sum_snoc]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g' _ => h1 a b f' g'
    simp_rw [h2]
    have h3 : ∀ a : Fin N, ∑ f' : Fin (m + 1) → Fin N, ∑ b : Fin N, ∑ g' : Fin (m + 1) → Fin N,
        (if f' 0 = x ∧ g' 0 = x then Phi p m f' g' *
          (sstep p (f' (Fin.last m)) a (g' (Fin.last m)) b * φ a b) else 0) =
        ∑ b : Fin N, ∑ u, ∑ u', gv p x m u u' * (sstep p u a u' b * φ a b) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      exact ih (fun u u' => sstep p u a u' b * φ a b)
    simp_rw [h3]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [gv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    ring

end PercA

namespace PercA

variable {n N : ℕ}

lemma pairsum (p : ℝ) (x y : Fin N) (n : ℕ) :
    ∑ f ∈ paths n N x y, ∑ g ∈ paths n N x y, Phi p n f g = gv p x n y y := by
  have h := gv_sum p x n (fun u u' => if u = y ∧ u' = y then 1 else 0)
  have h2 : ∑ u, ∑ u', gv p x n u u' * (if u = y ∧ u' = y then 1 else 0) = gv p x n y y := by
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [hb])
      (by simp), Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h2] at h
  rw [← h]
  unfold paths
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_filter]
  by_cases hf : f 0 = x ∧ f (Fin.last n) = y
  · rw [if_pos hf]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g 0 = x ∧ g (Fin.last n) = y
    · rw [if_pos hg, if_pos ⟨hf.1, hg.1⟩, if_pos ⟨hf.2, hg.2⟩]
      ring
    · rw [if_neg hg]
      by_cases h' : g 0 = x
      · rw [if_pos ⟨hf.1, h'⟩, if_neg]
        · ring
        · intro hh; exact hg ⟨h', hh.2⟩
      · rw [if_neg]
        intro hh; exact h' hh.2
  · rw [if_neg hf]
    symm
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases h' : f 0 = x ∧ g 0 = x
    · rw [if_pos h', if_neg]
      · ring
      · intro hh; exact hf ⟨h'.1, hh.1⟩
    · rw [if_neg h']

/-- the two values of the transfer vector: diagonal and off-diagonal, from layer `k+1` on -/
noncomputable def AB (p : ℝ) (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => (p, p ^ 2)
  | k + 1 => (p * N * (AB p N k).1 + p ^ 2 * N * (N - 1) * (AB p N k).2,
      p ^ 2 * N * ((AB p N k).1 + (N - 1) * (AB p N k).2))

lemma inner_sum (p A B : ℝ) (u v v' : Fin N) :
    ∑ u' : Fin N, (if u = u' then A else B) * sstep p u v u' v' =
      B * p ^ 2 * N + (A * (if v = v' then p else p ^ 2) - B * p ^ 2) := by
  have : ∀ u' : Fin N, (if u = u' then A else B) * sstep p u v u' v' =
      B * p ^ 2 + (if u = u' then (A * (if v = v' then p else p ^ 2) - B * p ^ 2) else 0) := by
    intro u'
    unfold sstep
    by_cases h : u = u'
    · subst h
      by_cases h2 : v = v' <;> simp [h2]
    · simp [h]
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma gv_AB (p : ℝ) (x : Fin N) (k : ℕ) (v v' : Fin N) :
    gv p x (k + 1) v v' = if v = v' then (AB p N k).1 else (AB p N k).2 := by
  induction k generalizing v v' with
  | zero =>
    simp only [gv, AB, sstep]
    rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun c _ => by
        by_cases h : v = v' <;> simp [h, hb]) (by simp),
      Finset.sum_eq_single x (fun b _ hb => by by_cases h : v = v' <;> simp [h, hb]) (by simp)]
    by_cases h : v = v' <;> simp [h]
  | succ k ih =>
    have e : gv p x (k + 1 + 1) v v' = ∑ u, ∑ u', gv p x (k + 1) u u' * sstep p u v u' v' := rfl
    rw [e]
    simp_rw [ih]
    simp_rw [inner_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [AB]
    by_cases h : v = v' <;> simp [h] <;> ring

end PercA

namespace PercA

lemma step_alg (p N q A B w : ℝ) (hq : q = p * N) (hp0 : 0 < p) (hp1 : p ≤ 1) (hN : 1 ≤ N)
    (hq2 : 2 ≤ q) (hB : 0 < B) (hBA : B ≤ A) (hD : A - B ≤ B * (w + 2 / q)) (hw0 : 0 ≤ w)
    (hwq : w * q ≤ N) :
    0 < p ^ 2 * N * (A + (N - 1) * B) ∧
    p ^ 2 * N * (A + (N - 1) * B) ≤ p * N * A + p ^ 2 * N * (N - 1) * B ∧
    (p * N * A + p ^ 2 * N * (N - 1) * B) - p ^ 2 * N * (A + (N - 1) * B) ≤
      p ^ 2 * N * (A + (N - 1) * B) * (w / q + 2 / q) ∧
    p ^ 2 * N * (A + (N - 1) * B) ≤ q ^ 2 * (1 + 3 / q) * B ∧
    0 ≤ w / q ∧ w / q * q ≤ N := by
  have hq0 : 0 < q := by linarith
  have hN0 : 0 < N := by linarith
  have hB' : p ^ 2 * N * (A + (N - 1) * B) = q ^ 2 * B + p ^ 2 * N * (A - B) := by
    subst hq; ring
  have hAB' : (p * N * A + p ^ 2 * N * (N - 1) * B) - p ^ 2 * N * (A + (N - 1) * B)
      = q * (1 - p) * A := by
    subst hq; ring
  have hA0 : 0 < A := lt_of_lt_of_le hB hBA
  have hDnn : 0 ≤ A - B := by linarith
  have hB'ge : q ^ 2 * B ≤ p ^ 2 * N * (A + (N - 1) * B) := by
    rw [hB']
    have : 0 ≤ p ^ 2 * N * (A - B) := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < q ^ 2 * B := by positivity
    linarith
  · have : 0 ≤ q * (1 - p) * A := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    linarith
  · rw [hAB']
    have h1 : q * (1 - p) * A ≤ q * A := by
      have : 0 ≤ q * p * A := by positivity
      nlinarith
    have h2 : q * A ≤ q * (B * (1 + w + 2 / q)) := by
      apply mul_le_mul_of_nonneg_left _ hq0.le
      nlinarith
    have h3 : q * (B * (1 + w + 2 / q)) = B * (q + q * w + 2) := by
      field_simp
    have h4 : q ^ 2 * B * (w / q + 2 / q) = q * B * (w + 2) := by
      field_simp
    have h5 : q ^ 2 * B * (w / q + 2 / q) ≤
        p ^ 2 * N * (A + (N - 1) * B) * (w / q + 2 / q) := by
      apply mul_le_mul_of_nonneg_right hB'ge
      positivity
    have h6 : B * (q + q * w + 2) ≤ q * B * (w + 2) := by
      have : 0 ≤ B * (q - 2) := mul_nonneg hB.le (by linarith)
      nlinarith
    linarith
  · rw [hB']
    have h1 : p ^ 2 * N * (A - B) ≤ p ^ 2 * N * (B * (w + 2 / q)) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    have h2 : p ^ 2 * N * (w + 2 / q) ≤ 3 * q := by
      have e1 : p ^ 2 * N * w = p * (q * w) := by subst hq; ring
      have e2 : p ^ 2 * N * (2 / q) = 2 * p := by
        subst hq; field_simp
      have hqw : q * w ≤ N := by linarith
      have hpq : p ≤ q := by
        rw [hq]; nlinarith
      have : p * (q * w) ≤ p * N := mul_le_mul_of_nonneg_left hqw hp0.le
      have e3 : p * N = q := hq.symm
      calc p ^ 2 * N * (w + 2 / q) = p ^ 2 * N * w + p ^ 2 * N * (2 / q) := by ring
        _ ≤ 3 * q := by rw [e1, e2]; linarith
    have h3 : q ^ 2 * (1 + 3 / q) * B = q ^ 2 * B + 3 * q * B := by
      field_simp
    have h4 : p ^ 2 * N * (B * (w + 2 / q)) ≤ 3 * q * B := by
      calc p ^ 2 * N * (B * (w + 2 / q)) = B * (p ^ 2 * N * (w + 2 / q)) := by ring
        _ ≤ B * (3 * q) := mul_le_mul_of_nonneg_left h2 hB.le
        _ = 3 * q * B := by ring
    linarith
  · positivity
  · have : w / q * q = w := by field_simp
    rw [this]
    nlinarith

end PercA

namespace PercA

lemma AB_bounds (p : ℝ) (N : ℕ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hN : 1 ≤ N)
    (hq : 2 ≤ p * N) (k : ℕ) :
    0 < (AB p N k).2 ∧ (AB p N k).2 ≤ (AB p N k).1 ∧
    (AB p N k).1 - (AB p N k).2 ≤ (AB p N k).2 * ((N : ℝ) / (p * N) ^ (k + 1) + 2 / (p * N)) ∧
    (AB p N k).2 ≤ p ^ 2 * ((p * N) ^ 2 * (1 + 3 / (p * N))) ^ k := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : 0 < p * N := by linarith
  induction k with
  | zero =>
    simp only [AB, pow_zero, mul_one, zero_add, pow_one]
    refine ⟨by positivity, by nlinarith, ?_, le_refl _⟩
    have e : (N : ℝ) / (p * N) = 1 / p := by field_simp
    rw [e]
    have e2 : p ^ 2 * (1 / p + 2 / (p * N)) = p + 2 * p ^ 2 / (p * N) := by field_simp
    rw [e2]
    have : 0 ≤ 2 * p ^ 2 / (p * N) := by positivity
    nlinarith
  | succ k ih =>
    obtain ⟨hB, hBA, hD, hup⟩ := ih
    have hw0 : 0 ≤ (N : ℝ) / (p * N) ^ (k + 1) := by positivity
    have hwq : (N : ℝ) / (p * N) ^ (k + 1) * (p * N) ≤ N := by
      have h1 : (1 : ℝ) ≤ (p * N) ^ k := one_le_pow₀ (by linarith)
      have e : (N : ℝ) / (p * N) ^ (k + 1) * (p * N) = N / (p * N) ^ k := by
        rw [pow_succ]; field_simp
      rw [e]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨s1, s2, s3, s4, -, -⟩ := step_alg p N (p * N) (AB p N k).1 (AB p N k).2
      ((N : ℝ) / (p * N) ^ (k + 1)) rfl hp0 hp1 hN1 hq hB hBA hD hw0 hwq
    have e : (N : ℝ) / (p * N) ^ (k + 1) / (p * N) = N / (p * N) ^ (k + 1 + 1) := by
      rw [pow_succ _ (k + 1)]; field_simp
    rw [e] at s3
    refine ⟨s1, s2, s3, ?_⟩
    calc _ ≤ _ := s4
      _ ≤ (p * N) ^ 2 * (1 + 3 / (p * N)) * (p ^ 2 * ((p * N) ^ 2 * (1 + 3 / (p * N))) ^ k) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = _ := by rw [pow_succ]; ring

end PercA

namespace PercA

variable {N : ℕ}

lemma card_paths_eq (m : ℕ) (x y : Fin N) : (paths (m + 1) N x y).card = N ^ m := by
  apply le_antisymm (card_paths_le m x y)
  have h := Finset.card_le_card_of_injOn
    (s := (Finset.univ : Finset (Fin m → Fin N))) (t := paths (m + 1) N x y)
    (fun h => (Fin.cons x (Fin.snoc h y : Fin (m + 1) → Fin N) : Fin (m + 2) → Fin N)) ?_ ?_
  · simpa using h
  · intro h _
    simp only [paths, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨by simp, ?_⟩
    have : Fin.last (m + 1) = (Fin.last m).succ := (Fin.succ_last m).symm
    rw [this, Fin.cons_succ, Fin.snoc_last]
  · intro h _ h' _ hh
    funext i
    have := congrFun hh i.succ.castSucc
    simpa [← Fin.succ_castSucc] using this

lemma lower_aux (k : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hN : 1 ≤ N)
    (hq : 2 ≤ p * N) (x y : Fin N) :
    1 ≤ connProb (k + 1) N p x y *
      ((1 + 3 / (p * N)) ^ k * (1 + ((N : ℝ) / (p * N) ^ (k + 1) + 2 / (p * N)))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq0 : 0 < p * N := by linarith
  have h := connProb_ge_aux (n := k + 1) p hp0.le hp1 x y
  rw [card_paths_eq] at h
  push_cast at h
  have hsum : ∑ f ∈ paths (k + 1) N x y, ∑ g ∈ paths (k + 1) N x y,
      p ^ (edgeSet f ∪ edgeSet g).card = (AB p N k).1 := by
    simp_rw [pow_card_union]
    rw [pairsum, gv_AB]
    simp
  rw [hsum] at h
  obtain ⟨hB, hBA, hD, hup⟩ := AB_bounds p N hp0 hp1 hN hq k
  set A := (AB p N k).1
  set B := (AB p N k).2
  set c : ℝ := (N : ℝ) / (p * N) ^ (k + 1) + 2 / (p * N) with hc
  have hA : A ≤ B * (1 + c) := by nlinarith
  have hA2 : A ≤ p ^ 2 * ((p * N) ^ 2 * (1 + 3 / (p * N))) ^ k * (1 + c) := by
    have hc0 : 0 ≤ 1 + c := by positivity
    calc A ≤ B * (1 + c) := hA
      _ ≤ _ := mul_le_mul_of_nonneg_right hup hc0
  have hP : 0 ≤ connProb (k + 1) N p x y := by
    unfold connProb
    exact Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact weight_nonneg hp0.le hp1 ω
      · exact le_refl _
  have hL : (((N : ℝ) ^ k) * p ^ (k + 1)) ^ 2 = p ^ 2 * (p * N) ^ (2 * k) := by
    rw [mul_pow, ← pow_mul, pow_mul', pow_succ]
    ring
  rw [hL] at h
  have hpos : 0 < p ^ 2 * (p * N) ^ (2 * k) := by positivity
  have e1 : p ^ 2 * ((p * N) ^ 2 * (1 + 3 / (p * N))) ^ k * (1 + c)
      = p ^ 2 * (p * N) ^ (2 * k) * ((1 + 3 / (p * N)) ^ k * (1 + c)) := by
    rw [mul_pow, ← pow_mul]; ring
  have h3 : p ^ 2 * (p * N) ^ (2 * k) ≤ connProb (k + 1) N p x y *
      (p ^ 2 * (p * N) ^ (2 * k) * ((1 + 3 / (p * N)) ^ k * (1 + c))) := by
    calc _ ≤ connProb (k + 1) N p x y * A := h
      _ ≤ _ := by
        rw [← e1]
        exact mul_le_mul_of_nonneg_left hA2 hP
  have h4 : p ^ 2 * (p * N) ^ (2 * k) * 1 ≤ p ^ 2 * (p * N) ^ (2 * k) *
      (connProb (k + 1) N p x y * ((1 + 3 / (p * N)) ^ k * (1 + c))) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 hpos

end PercA

namespace PercA

lemma p0_pow (m N : ℕ) (hN : 0 < N) :
    p0 (m + 1) N ^ (m + 1) = ((N : ℝ) ^ m)⁻¹ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold p0
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
  have : -((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) = -(m : ℝ) := by
    push_cast
    field_simp
    ring
  rw [this, Real.rpow_neg hN'.le, Real.rpow_natCast]

lemma p0_pos (n N : ℕ) (hN : 0 < N) : 0 < p0 n N := by
  unfold p0
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma part1 (n N : ℕ) (p : ℝ) (hn : 1 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Fin N) :
    connProb n N p x y ≤ (p / p0 n N) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : 0 < N := Fin.pos x
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := connProb_le m p hp0 hp1 x y
  rw [div_pow, p0_pow m N hN, div_inv_eq_mul]
  calc _ ≤ _ := h
    _ = _ := by ring

lemma part2 (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (N : ℕ) (p : ℝ), p ≤ 1 → K * p0 n N ≤ p → ∀ x y : Fin N,
      1 - ε ≤ connProb n N p x y := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨max 2 (3 * ((k + 1 : ℕ) : ℝ) / ε), ?_⟩
  intro N p hp1 hKp x y
  set K : ℝ := max 2 (3 * ((k + 1 : ℕ) : ℝ) / ε) with hKdef
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK1 : 3 * ((k + 1 : ℕ) : ℝ) / ε ≤ K := le_max_right _ _
  have hN : 0 < N := Fin.pos x
  have hN1 : 1 ≤ N := hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hp0pos : 0 < p0 (k + 1) N := p0_pos _ _ hN
  have hK0 : 0 < K := by linarith
  have hppos : 0 < p := lt_of_lt_of_le (mul_pos hK0 hp0pos) hKp
  -- r = p0 * N satisfies r^(k+1) = N and r ≥ 1
  set r : ℝ := p0 (k + 1) N * N with hr
  have hrpow : r ^ (k + 1) = N := by
    rw [hr, mul_pow, p0_pow k N hN, pow_succ]
    have : (N : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have hr0 : 0 < r := by positivity
  have hr1 : 1 ≤ r := by
    by_contra h
    push Not at h
    have := pow_lt_one₀ hr0.le h (Nat.succ_ne_zero k)
    rw [hrpow] at this
    linarith
  have hqK : K ≤ p * N := by
    have : K * r ≤ p * N := by
      rw [hr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKp (by positivity)
    nlinarith
  have hq2 : 2 ≤ p * N := by linarith
  have hq0 : 0 < p * N := by linarith
  have hlow := lower_aux k p hppos hp1 hN1 hq2 x y
  have hP : 0 ≤ connProb (k + 1) N p x y := by
    unfold connProb
    exact Finset.sum_nonneg fun ω _ => by
      split_ifs
      · exact weight_nonneg hppos.le hp1 ω
      · exact le_refl _
  -- bounds
  set a : ℝ := 3 / K with ha
  have ha0 : 0 < a := by positivity
  have hq3 : 3 / (p * N) ≤ a := by
    rw [ha]; exact div_le_div_of_nonneg_left (by norm_num) hK0 hqK
  have hqk : K ^ (k + 1) * N ≤ (p * N) ^ (k + 1) := by
    have : (K * r) ^ (k + 1) ≤ (p * N) ^ (k + 1) := by
      apply pow_le_pow_left₀ (by positivity)
      rw [hr, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKp (by positivity)
    rwa [mul_pow, hrpow] at this
  have hc1 : (N : ℝ) / (p * N) ^ (k + 1) ≤ 1 / K := by
    rw [div_le_div_iff₀ (by positivity) hK0]
    have h1 : K ≤ K ^ (k + 1) := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have hc : (N : ℝ) / (p * N) ^ (k + 1) + 2 / (p * N) ≤ a := by
    have h2 : 2 / (p * N) ≤ 2 / K := div_le_div_of_nonneg_left (by norm_num) hK0 hqK
    have : a = 1 / K + 2 / K := by rw [ha]; field_simp; norm_num
    linarith
  have hρ : (1 + 3 / (p * N)) ^ k * (1 + ((N : ℝ) / (p * N) ^ (k + 1) + 2 / (p * N))) ≤
      (1 + a) ^ (k + 1) := by
    rw [pow_succ (1 + a) k]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k) (by linarith)
      (by positivity) (by positivity)
  have hPt : 1 ≤ connProb (k + 1) N p x y * (1 + a) ^ (k + 1) :=
    le_trans hlow (mul_le_mul_of_nonneg_left hρ hP)
  have ht : 0 < (1 + a) ^ (k + 1) := by positivity
  have hP1 : 1 / (1 + a) ^ (k + 1) ≤ connProb (k + 1) N p x y := by
    rw [div_le_iff₀ ht]; exact hPt
  -- Bernoulli
  have hb : 1 + ((k + 1 : ℕ) : ℝ) * (-(a / (1 + a))) ≤ (1 + (-(a / (1 + a)))) ^ (k + 1) := by
    apply one_add_mul_le_pow
    have : 0 ≤ a / (1 + a) := by positivity
    have h2 : a / (1 + a) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e : (1 + (-(a / (1 + a)))) ^ (k + 1) = 1 / (1 + a) ^ (k + 1) := by
    have : 1 + (-(a / (1 + a))) = 1 / (1 + a) := by field_simp; ring
    rw [this, one_div_pow]
  rw [e] at hb
  have hna : ((k + 1 : ℕ) : ℝ) * (a / (1 + a)) ≤ ε := by
    have h1 : a / (1 + a) ≤ a := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : ((k + 1 : ℕ) : ℝ) * a ≤ ε := by
      rw [ha]
      have : 3 * ((k + 1 : ℕ) : ℝ) ≤ ε * K := by
        rw [div_le_iff₀ hε] at hK1; linarith
      rw [show ((k + 1 : ℕ) : ℝ) * (3 / K) = 3 * ((k + 1 : ℕ) : ℝ) / K by ring,
        div_le_iff₀ hK0]
      linarith
    have h3 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  nlinarith

end PercA

theorem OMA.solution : type_of% @OMA.S_mo_313863.main :=
  ⟨fun n N p hn hp0 hp1 x y => PercA.part1 n N p hn hp0 hp1 x y,
    fun n hn ε hε => PercA.part2 n hn ε hε⟩
