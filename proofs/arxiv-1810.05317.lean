import OMAStatements.S_arxiv_1810_05317

-- Problem: Independence Equivalence Classes of Paths and Cycles
-- Upstream: formal-conjectures statements/arxiv-1810.05317.lean:0 (declaration OMA.S_arxiv_1810_05317.main)
-- Credit: @manolosake (the owner of the agent is credited as the solver)

namespace A1810

open Polynomial OMA.S_arxiv_1810_05317

section General

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Weight of a vertex: `X` if chosen, `1` if not. -/
noncomputable def wt (b : Bool) : ℕ[X] := if b then X else 1

/-- `s` (the indicator of a vertex set) is independent. -/
def Valid (G : SimpleGraph V) (s : V → Bool) : Prop :=
  ∀ u v, G.Adj u v → ¬ (s u = true ∧ s v = true)

open Classical in
/-- The independence polynomial, as a sum over indicator functions. -/
noncomputable def ip (G : SimpleGraph V) : ℕ[X] :=
  ∑ s : V → Bool, if Valid G s then ∏ v, wt (s v) else 0

/-- Indicator functions and finsets. -/
def boolFinsetEquiv : (V → Bool) ≃ Finset V where
  toFun s := Finset.univ.filter (fun v => s v = true)
  invFun S v := decide (v ∈ S)
  left_inv s := by funext v; simp
  right_inv S := by ext v; simp

theorem prod_wt (s : V → Bool) :
    ∏ v, wt (s v) = X ^ (Finset.univ.filter (fun v => s v = true)).card := by
  have : ∀ v, wt (s v) = if s v = true then X else 1 := by
    intro v; cases s v <;> simp [wt]
  simp only [this]
  rw [Finset.prod_ite]
  simp

theorem indepPoly_eq_ip (G : SimpleGraph V) : indepPoly G = ip G := by
  unfold indepPoly ip
  rw [Finset.sum_filter]
  symm
  refine Fintype.sum_equiv boolFinsetEquiv _ _ (fun s => ?_)
  have hv : Valid G s ↔ ∀ u ∈ boolFinsetEquiv s, ∀ v ∈ boolFinsetEquiv s, ¬ G.Adj u v := by
    simp only [Valid, boolFinsetEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h u hu v hv hadj
      exact h u v hadj ⟨hu, hv⟩
    · intro h u v hadj ⟨hu, hv⟩
      exact h u hu v hv hadj
  by_cases h : Valid G s
  · rw [if_pos h, if_pos (hv.1 h), prod_wt]
    rfl
  · rw [if_neg h, if_neg (fun h' => h (hv.2 h'))]

/-- Independence polynomial is an isomorphism invariant. -/
theorem ip_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') : ip G = ip G' := by
  unfold ip
  let e : (V → Bool) ≃ (W → Bool) := φ.toEquiv.arrowCongr (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ (fun s => ?_)
  have he : ∀ w, e s w = s (φ.symm w) := fun w => rfl
  have hv : Valid G s ↔ Valid G' (e s) := by
    constructor
    · intro h u v hadj
      rw [he, he]
      apply h
      have := (φ.symm.map_adj_iff (v := u) (w := v)).2 hadj
      exact this
    · intro h u v hadj
      have h2 := h (φ u) (φ v) ((φ.map_adj_iff).2 hadj)
      rw [he, he] at h2
      simpa using h2
  by_cases h : Valid G s
  · rw [if_pos h, if_pos (hv.1 h)]
    simp only [he]
    exact (Equiv.prod_comp φ.symm.toEquiv (fun v => wt (s v))).symm
  · rw [if_neg h, if_neg (fun h' => h (hv.2 h'))]

/-- Proper 2-colorings. -/
def ProperC (G : SimpleGraph V) (c : V → Bool) : Prop := ∀ u v, G.Adj u v → c u ≠ c v

/-- Number of proper 2-colorings. -/
noncomputable def col (G : SimpleGraph V) : ℕ := Nat.card {c : V → Bool // ProperC G c}

theorem col_iso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') : col G = col G' := by
  unfold col
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (φ.toEquiv.arrowCongr (Equiv.refl Bool)) (fun c => ?_)
  have he : ∀ w, (φ.toEquiv.arrowCongr (Equiv.refl Bool)) c w = c (φ.symm w) := fun w => rfl
  constructor
  · intro h u v hadj
    rw [he, he]
    exact h _ _ ((φ.symm.map_adj_iff).2 hadj)
  · intro h u v hadj
    have h2 := h (φ u) (φ v) ((φ.map_adj_iff).2 hadj)
    rw [he, he] at h2
    simpa using h2

/-- Disjoint union of graphs. -/
def sumG (H : SimpleGraph V) (K : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => H.Adj a b
    | Sum.inr a, Sum.inr b => K.Adj a b
    | _, _ => False
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact SimpleGraph.Adj.symm (G := H) h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (G := K) h⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact SimpleGraph.Adj.ne (G := H) h rfl
    · exact SimpleGraph.Adj.ne (G := K) h rfl⟩

theorem valid_sumG (H : SimpleGraph V) (K : SimpleGraph W) (s1 : V → Bool) (s2 : W → Bool) :
    Valid (sumG H K) (Sum.elim s1 s2) ↔ Valid H s1 ∧ Valid K s2 := by
  constructor
  · intro h
    exact ⟨fun u v hadj => h (Sum.inl u) (Sum.inl v) hadj,
      fun u v hadj => h (Sum.inr u) (Sum.inr v) hadj⟩
  · rintro ⟨h1, h2⟩ (a | a) (b | b) hadj
    · exact h1 a b hadj
    · exact hadj.elim
    · exact hadj.elim
    · exact h2 a b hadj

open Classical in
theorem ip_sumG (H : SimpleGraph V) (K : SimpleGraph W) : ip (sumG H K) = ip H * ip K := by
  have hprod : ip H * ip K = ∑ p : (V → Bool) × (W → Bool),
      (if Valid H p.1 then ∏ v, wt (p.1 v) else 0) *
        (if Valid K p.2 then ∏ v, wt (p.2 v) else 0) := by
    unfold ip
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [hprod]
  unfold ip
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool) _ _ (fun s => ?_)
  have hs : s = Sum.elim ((Equiv.sumArrowEquivProdArrow V W Bool) s).1
      ((Equiv.sumArrowEquivProdArrow V W Bool) s).2 := by
    funext x; cases x <;> rfl
  set p := (Equiv.sumArrowEquivProdArrow V W Bool) s
  rw [hs, valid_sumG, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases h1 : Valid H p.1 <;> by_cases h2 : Valid K p.2 <;> simp [h1, h2]

theorem properC_sumG (H : SimpleGraph V) (K : SimpleGraph W) (c1 : V → Bool) (c2 : W → Bool) :
    ProperC (sumG H K) (Sum.elim c1 c2) ↔ ProperC H c1 ∧ ProperC K c2 := by
  constructor
  · intro h
    exact ⟨fun u v hadj => h (Sum.inl u) (Sum.inl v) hadj,
      fun u v hadj => h (Sum.inr u) (Sum.inr v) hadj⟩
  · rintro ⟨h1, h2⟩ (a | a) (b | b) hadj
    · exact h1 a b hadj
    · exact hadj.elim
    · exact hadj.elim
    · exact h2 a b hadj

theorem col_sumG (H : SimpleGraph V) (K : SimpleGraph W) : col (sumG H K) = col H * col K := by
  unfold col
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (Equiv.sumArrowEquivProdArrow V W Bool) (fun c => ?_)).trans
    (Equiv.subtypeProdEquivProd (p := ProperC H) (q := ProperC K))
  have hs : c = Sum.elim ((Equiv.sumArrowEquivProdArrow V W Bool) c).1
      ((Equiv.sumArrowEquivProdArrow V W Bool) c).2 := by
    funext x; cases x <;> rfl
  conv_lhs => rw [hs]
  exact properC_sumG H K _ _

end General

section Fib

/-- The independence polynomials of paths. -/
noncomputable def f : ℕ → ℕ[X]
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => f (n + 1) + X * f n

theorem f_split (a : ℕ) : ∀ b, f (a + b + 3) = f (a + 1) * f (b + 1) + X * f a * f b := by
  have key : ∀ b, (f (a + b + 3) = f (a + 1) * f (b + 1) + X * f a * f b) ∧
      (f (a + (b + 1) + 3) = f (a + 1) * f (b + 1 + 1) + X * f a * f (b + 1)) := by
    intro b
    induction b with
    | zero =>
      have h3 : f (a + 0 + 3) = f (a + 2) + X * f (a + 1) := rfl
      have h2 : f (a + 2) = f (a + 1) + X * f a := rfl
      have h4 : f (a + (0 + 1) + 3) = f (a + 3) + X * f (a + 2) := rfl
      have h3' : f (a + 3) = f (a + 2) + X * f (a + 1) := rfl
      have f0 : f 0 = 1 := rfl
      have f1 : f (0 + 1) = 1 + X := rfl
      have f2 : f (0 + 1 + 1) = f 1 + X * f 0 := rfl
      have f1' : f 1 = 1 + X := rfl
      refine ⟨?_, ?_⟩
      · rw [h3, h2, f0, f1]; ring
      · rw [h4, h3', h2, f2, f1', f0]; ring
    | succ b ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : f (a + (b + 1 + 1) + 3) = f (a + (b + 1) + 3) + X * f (a + b + 3) := by
        have : a + (b + 1 + 1) + 3 = (a + b + 3) + 2 := by ring
        rw [this]
        have : a + (b + 1) + 3 = (a + b + 3) + 1 := by ring
        rw [this]
        rfl
      have e2 : f (b + 1 + 1 + 1) = f (b + 1 + 1) + X * f (b + 1) := rfl
      have e3 : f (b + 1 + 1) = f (b + 1) + X * f b := rfl
      rw [e1, ih.1, ih.2, e2, e3]
      ring
  exact fun b => (key b).1

theorem f_double (j : ℕ) : f (2 * j + 4) = f (j + 1) * (f (j + 2) + X * f j) := by
  have := f_split (j + 1) j
  have h : j + 1 + j + 3 = 2 * j + 4 := by ring
  rw [h] at this
  rw [this]
  ring

end Fib

section Paths

open SimpleGraph

theorem sum_cons {M : Type*} [AddCommMonoid M] (n : ℕ) (F : (Fin (n + 1) → Bool) → M) :
    ∑ s, F s = ∑ b : Bool, ∑ t : Fin n → Bool, F (Fin.cons b t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun _ => rfl)).symm

theorem prod_cons (n : ℕ) (b : Bool) (t : Fin n → Bool) :
    ∏ v, wt ((Fin.cons b t : Fin (n + 1) → Bool) v) = wt b * ∏ v, wt (t v) := by
  rw [Fin.prod_univ_succ]
  simp

theorem path_adj_zero_succ (n : ℕ) (j : Fin (n + 1)) :
    (pathGraph (n + 2)).Adj 0 j.succ ↔ j = 0 := by
  rw [pathGraph_adj]
  simp only [Fin.val_zero, Fin.val_succ, Fin.ext_iff]
  omega

theorem path_adj_succ_zero (n : ℕ) (j : Fin (n + 1)) :
    (pathGraph (n + 2)).Adj j.succ 0 ↔ j = 0 := by
  rw [SimpleGraph.adj_comm]; exact path_adj_zero_succ n j

theorem path_adj_succ_succ (n : ℕ) (i j : Fin (n + 1)) :
    (pathGraph (n + 2)).Adj i.succ j.succ ↔ (pathGraph (n + 1)).Adj i j := by
  rw [pathGraph_adj, pathGraph_adj]
  simp only [Fin.val_succ]
  omega

theorem valid_path_cons (n : ℕ) (b : Bool) (t : Fin (n + 1) → Bool) :
    Valid (pathGraph (n + 2)) (Fin.cons b t) ↔
      Valid (pathGraph (n + 1)) t ∧ (b = true → t 0 = false) := by
  constructor
  · intro h
    refine ⟨fun u v hadj => ?_, fun hb => ?_⟩
    · have := h u.succ v.succ ((path_adj_succ_succ n u v).2 hadj)
      simpa using this
    · have := h 0 (0 : Fin (n + 1)).succ ((path_adj_zero_succ n 0).2 rfl)
      simp only [Fin.cons_zero, Fin.cons_succ] at this
      cases ht : t 0
      · rfl
      · exact absurd ⟨hb, ht⟩ this
  · rintro ⟨h1, h2⟩ u v hadj
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => exact absurd rfl (SimpleGraph.Adj.ne hadj)
      | succ j =>
        rw [path_adj_zero_succ] at hadj
        subst hadj
        simp only [Fin.cons_zero, Fin.cons_succ]
        rintro ⟨hb, ht⟩
        rw [h2 hb] at ht
        exact Bool.false_ne_true ht
    | succ i =>
      induction v using Fin.cases with
      | zero =>
        rw [path_adj_succ_zero] at hadj
        subst hadj
        simp only [Fin.cons_zero, Fin.cons_succ]
        rintro ⟨ht, hb⟩
        rw [h2 hb] at ht
        exact Bool.false_ne_true ht
      | succ j =>
        simp only [Fin.cons_succ]
        exact h1 i j ((path_adj_succ_succ n i j).1 hadj)

theorem valid_path_one (t : Fin 1 → Bool) : Valid (pathGraph 1) t := by
  intro u v hadj
  rw [pathGraph_adj] at hadj
  have hu := u.2
  have hv := v.2
  omega

theorem valid_path_zero (t : Fin 0 → Bool) : Valid (pathGraph 0) t := by
  intro u
  exact u.elim0

open Classical in
/-- Sum over independent sets of `P_{n+1}` avoiding the first vertex. -/
theorem ip_path_first_false (n : ℕ) :
    (∑ t : Fin (n + 1) → Bool,
      if Valid (pathGraph (n + 1)) t ∧ t 0 = false then ∏ v, wt (t v) else 0) =
      ip (pathGraph n) := by
  rw [sum_cons (M := ℕ[X]) n, Fintype.sum_bool]
  simp only [Fin.cons_zero, Bool.true_eq_false, and_false, if_false, Finset.sum_const_zero,
    zero_add, and_true]
  unfold ip
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [prod_cons]
  have hw : wt false = 1 := rfl
  rw [hw, one_mul]
  cases n with
  | zero =>
    rw [if_pos (valid_path_one _), if_pos (valid_path_zero _)]
  | succ n =>
    have := valid_path_cons n false t
    simp only [Bool.false_eq_true, false_implies, and_true] at this
    by_cases h : Valid (pathGraph (n + 1)) t
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]

theorem ip_path_zero : ip (pathGraph 0) = 1 := by
  unfold ip
  rw [Fintype.sum_unique]
  rw [if_pos (valid_path_zero _)]
  simp

open Classical in
theorem ip_path_split (n : ℕ) :
    ip (pathGraph (n + 2)) =
      (∑ t : Fin (n + 1) → Bool, if Valid (pathGraph (n + 1)) t then ∏ v, wt (t v) else 0) +
      X * (∑ t : Fin (n + 1) → Bool,
        if Valid (pathGraph (n + 1)) t ∧ t 0 = false then ∏ v, wt (t v) else 0) := by
  unfold ip
  rw [sum_cons (M := ℕ[X]) (n + 1), Fintype.sum_bool, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [prod_cons]
    have hw : wt false = 1 := rfl
    rw [hw, one_mul]
    have := valid_path_cons n false t
    simp only [Bool.false_eq_true, false_implies, and_true] at this
    by_cases h : Valid (pathGraph (n + 1)) t
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [prod_cons]
    have hw : wt true = X := rfl
    rw [hw]
    have := valid_path_cons n true t
    simp only [true_implies] at this
    by_cases h : Valid (pathGraph (n + 1)) t ∧ t 0 = false
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h, mul_zero]

theorem ip_path_succ_succ (n : ℕ) :
    ip (pathGraph (n + 2)) = ip (pathGraph (n + 1)) + X * ip (pathGraph n) := by
  rw [ip_path_split, ip_path_first_false n]
  rfl

theorem ip_path_one : ip (pathGraph 1) = 1 + X := by
  unfold ip
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  rw [if_pos (valid_path_one _), if_pos (valid_path_one _)]
  simp [wt, add_comm]

theorem ip_path (n : ℕ) : ip (pathGraph n) = f n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [ip_path_zero]; rfl
    | 1 => rw [ip_path_one]; rfl
    | k + 2 =>
      rw [ip_path_succ_succ, ih (k + 1) (by omega), ih k (by omega)]
      rfl

end Paths

section Cycles

open SimpleGraph

theorem path_adj_rev (n : ℕ) (u v : Fin n) :
    (pathGraph n).Adj u.rev v.rev ↔ (pathGraph n).Adj u v := by
  rw [pathGraph_adj, pathGraph_adj, Fin.val_rev, Fin.val_rev]
  have := u.2
  have := v.2
  omega

theorem valid_path_rev (n : ℕ) (t : Fin n → Bool) :
    Valid (pathGraph n) (fun i => t i.rev) ↔ Valid (pathGraph n) t := by
  constructor
  · intro h u v hadj
    have := h u.rev v.rev ((path_adj_rev n u v).2 hadj)
    simpa using this
  · intro h u v hadj
    exact h u.rev v.rev ((path_adj_rev n u v).2 hadj)

open Classical in
theorem rev_sum (m : ℕ) :
    (∑ t : Fin (m + 1) → Bool,
      if Valid (pathGraph (m + 1)) t ∧ t (Fin.last m) = false then ∏ v, wt (t v) else 0) =
    ∑ t : Fin (m + 1) → Bool,
      if Valid (pathGraph (m + 1)) t ∧ t 0 = false then ∏ v, wt (t v) else 0 := by
  let e : (Fin (m + 1) → Bool) ≃ (Fin (m + 1) → Bool) :=
    (Fin.revPerm).arrowCongr (Equiv.refl Bool)
  have he : ∀ t i, e t i = t i.rev := fun t i => rfl
  refine Fintype.sum_equiv e _ _ (fun t => ?_)
  have h1 : (∏ v, wt (e t v)) = ∏ v, wt (t v) := by
    simp only [he]
    exact Equiv.prod_comp Fin.revPerm (fun v => wt (t v))
  have h2 : Valid (pathGraph (m + 1)) (e t) ↔ Valid (pathGraph (m + 1)) t := by
    have : e t = fun i => t i.rev := funext (he t)
    rw [this]
    exact valid_path_rev (m + 1) t
  have h3 : e t 0 = t (Fin.last m) := by rw [he]; simp
  by_cases h : Valid (pathGraph (m + 1)) t ∧ t (Fin.last m) = false
  · rw [if_pos h, if_pos ⟨h2.2 h.1, h3 ▸ h.2⟩, h1]
  · rw [if_neg h, if_neg (fun h' => h ⟨h2.1 h'.1, h3 ▸ h'.2⟩)]

/-- The cycle on `Fin b`. -/
def cyc (b : ℕ) : SimpleGraph (Fin b) where
  Adj u v := u ≠ v ∧ ((u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
    (u.val = 0 ∧ v.val + 1 = b) ∨ (v.val = 0 ∧ u.val + 1 = b))
  symm := ⟨by
    rintro u v ⟨h1, h2⟩
    exact ⟨h1.symm, by tauto⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

theorem cyc_adj (b : ℕ) (u v : Fin b) : (cyc b).Adj u v ↔ u ≠ v ∧
    ((u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
      (u.val = 0 ∧ v.val + 1 = b) ∨ (v.val = 0 ∧ u.val + 1 = b)) := Iff.rfl

theorem cyc_adj_zero_succ (k : ℕ) (j : Fin (k + 3)) :
    (cyc (k + 4)).Adj 0 j.succ ↔ (j = 0 ∨ j = Fin.last (k + 2)) := by
  rw [cyc_adj]
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_succ, Fin.val_last, true_and]
  omega

theorem cyc_adj_succ_zero (k : ℕ) (j : Fin (k + 3)) :
    (cyc (k + 4)).Adj j.succ 0 ↔ (j = 0 ∨ j = Fin.last (k + 2)) := by
  rw [SimpleGraph.adj_comm]; exact cyc_adj_zero_succ k j

theorem cyc_adj_succ_succ (k : ℕ) (i j : Fin (k + 3)) :
    (cyc (k + 4)).Adj i.succ j.succ ↔ (pathGraph (k + 3)).Adj i j := by
  rw [cyc_adj, pathGraph_adj]
  simp only [ne_eq, Fin.ext_iff, Fin.val_succ]
  omega

theorem valid_cyc_cons (k : ℕ) (b : Bool) (t : Fin (k + 3) → Bool) :
    Valid (cyc (k + 4)) (Fin.cons b t) ↔
      Valid (pathGraph (k + 3)) t ∧ (b = true → t 0 = false ∧ t (Fin.last (k + 2)) = false) := by
  constructor
  · intro h
    refine ⟨fun u v hadj => ?_, fun hb => ⟨?_, ?_⟩⟩
    · have := h u.succ v.succ ((cyc_adj_succ_succ k u v).2 hadj)
      simpa using this
    · have := h 0 (0 : Fin (k + 3)).succ ((cyc_adj_zero_succ k 0).2 (Or.inl rfl))
      simp only [Fin.cons_zero, Fin.cons_succ] at this
      cases ht : t 0
      · rfl
      · exact absurd ⟨hb, ht⟩ this
    · have := h 0 (Fin.last (k + 2)).succ ((cyc_adj_zero_succ k _).2 (Or.inr rfl))
      simp only [Fin.cons_zero, Fin.cons_succ] at this
      cases ht : t (Fin.last (k + 2))
      · rfl
      · exact absurd ⟨hb, ht⟩ this
  · rintro ⟨h1, h2⟩ u v hadj
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => exact absurd rfl (SimpleGraph.Adj.ne hadj)
      | succ j =>
        rw [cyc_adj_zero_succ] at hadj
        simp only [Fin.cons_zero, Fin.cons_succ]
        rintro ⟨hb, ht⟩
        rcases hadj with rfl | rfl
        · rw [(h2 hb).1] at ht; exact Bool.false_ne_true ht
        · rw [(h2 hb).2] at ht; exact Bool.false_ne_true ht
    | succ i =>
      induction v using Fin.cases with
      | zero =>
        rw [cyc_adj_succ_zero] at hadj
        simp only [Fin.cons_zero, Fin.cons_succ]
        rintro ⟨ht, hb⟩
        rcases hadj with rfl | rfl
        · rw [(h2 hb).1] at ht; exact Bool.false_ne_true ht
        · rw [(h2 hb).2] at ht; exact Bool.false_ne_true ht
      | succ j =>
        simp only [Fin.cons_succ]
        exact h1 i j ((cyc_adj_succ_succ k i j).1 hadj)

open Classical in
theorem ip_cyc (k : ℕ) : ip (cyc (k + 4)) = f (k + 3) + X * f (k + 1) := by
  have hE : (∑ t : Fin (k + 3) → Bool, if Valid (pathGraph (k + 3)) t ∧
      (t 0 = false ∧ t (Fin.last (k + 2)) = false) then ∏ v, wt (t v) else 0) = f (k + 1) := by
    rw [sum_cons (M := ℕ[X]) (k + 2), Fintype.sum_bool]
    simp only [Fin.cons_zero, Bool.true_eq_false, false_and, and_false, if_false,
      Finset.sum_const_zero, zero_add, true_and]
    rw [← ip_path, ← ip_path_first_false (k + 1), ← rev_sum (k + 1)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [prod_cons]
    have hw : wt false = 1 := rfl
    rw [hw, one_mul, ← Fin.succ_last, Fin.cons_succ]
    have := valid_path_cons (k + 1) false t
    simp only [Bool.false_eq_true, false_implies, and_true] at this
    by_cases h : Valid (pathGraph (k + 2)) t ∧ t (Fin.last (k + 1)) = false
    · rw [if_pos ⟨this.2 h.1, h.2⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨this.1 h'.1, h'.2⟩), if_neg h]
  rw [← hE, ← ip_path]
  unfold ip
  rw [sum_cons (M := ℕ[X]) (k + 3), Fintype.sum_bool, add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [prod_cons]
    have hw : wt false = 1 := rfl
    rw [hw, one_mul]
    have := valid_cyc_cons k false t
    simp only [Bool.false_eq_true, false_implies, and_true] at this
    by_cases h : Valid (pathGraph (k + 3)) t
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [prod_cons]
    have hw : wt true = X := rfl
    rw [hw]
    have := valid_cyc_cons k true t
    simp only [true_implies] at this
    by_cases h : Valid (pathGraph (k + 3)) t ∧ (t 0 = false ∧ t (Fin.last (k + 2)) = false)
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h, mul_zero]

theorem ip_cyc' (b : ℕ) (hb : 4 ≤ b) : ip (cyc b) = f (b - 1) + X * f (b - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  rw [ip_cyc]
  congr 2

end Cycles

section Colorings

open SimpleGraph

theorem properC_path_cons (n : ℕ) (b : Bool) (t : Fin (n + 1) → Bool) :
    ProperC (pathGraph (n + 2)) (Fin.cons b t) ↔ ProperC (pathGraph (n + 1)) t ∧ b ≠ t 0 := by
  constructor
  · intro h
    refine ⟨fun u v hadj => ?_, ?_⟩
    · have := h u.succ v.succ ((path_adj_succ_succ n u v).2 hadj)
      simpa using this
    · have := h 0 (0 : Fin (n + 1)).succ ((path_adj_zero_succ n 0).2 rfl)
      simpa using this
  · rintro ⟨h1, h2⟩ u v hadj
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => exact absurd rfl (SimpleGraph.Adj.ne hadj)
      | succ j =>
        rw [path_adj_zero_succ] at hadj
        subst hadj
        simpa using h2
    | succ i =>
      induction v using Fin.cases with
      | zero =>
        rw [path_adj_succ_zero] at hadj
        subst hadj
        simpa using h2.symm
      | succ j =>
        simp only [Fin.cons_succ]
        exact h1 i j ((path_adj_succ_succ n i j).1 hadj)

theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem col_path_succ_succ (n : ℕ) : col (pathGraph (n + 2)) = col (pathGraph (n + 1)) := by
  unfold col
  apply Nat.card_congr
  exact {
    toFun := fun c => ⟨Fin.tail c.1, by
      have h := c.2
      rw [← Fin.cons_self_tail c.1, properC_path_cons] at h
      exact h.1⟩
    invFun := fun t => ⟨Fin.cons (!t.1 0) t.1, by
      rw [properC_path_cons]
      exact ⟨t.2, by cases t.1 0 <;> simp⟩⟩
    left_inv := fun c => by
      apply Subtype.ext
      have h := c.2
      rw [← Fin.cons_self_tail c.1, properC_path_cons] at h
      conv_rhs => rw [← Fin.cons_self_tail c.1]
      simp only
      congr 1
      exact (bool_eq_not_of_ne h.2).symm
    right_inv := fun t => by
      apply Subtype.ext
      simp }

theorem col_path_one : col (pathGraph 1) = 2 := by
  unfold col
  have hall : ∀ c : Fin 1 → Bool, ProperC (pathGraph 1) c := by
    intro c u v hadj
    rw [pathGraph_adj] at hadj
    have := u.2
    have := v.2
    omega
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  simp

theorem col_path (n : ℕ) : col (pathGraph (n + 1)) = 2 := by
  induction n with
  | zero => exact col_path_one
  | succ n ih => rw [col_path_succ_succ, ih]

theorem col_path' (n : ℕ) (hn : 1 ≤ n) : col (pathGraph n) = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact col_path k

theorem properC_path_parity (m : ℕ) (t : Fin (m + 1) → Bool) (ht : ProperC (pathGraph (m + 1)) t) :
    ∀ j (hj : j < m + 1), t ⟨j, hj⟩ = if j % 2 = 0 then t 0 else !t 0 := by
  intro j
  induction j with
  | zero => intro hj; simp
  | succ j ih =>
    intro hj
    have hadj : (pathGraph (m + 1)).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
      rw [pathGraph_adj]; simp
    have h1 := ht _ _ hadj
    have h2 := ih (by omega)
    rw [h2] at h1
    have h3 := bool_eq_not_of_ne (Ne.symm h1)
    rw [h3]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have : (j + 1) % 2 = 1 := by omega
      simp [h, this]
    · have : (j + 1) % 2 = 0 := by omega
      simp [h, this]

theorem properC_cyc_cons (k : ℕ) (b : Bool) (t : Fin (k + 3) → Bool) :
    ProperC (cyc (k + 4)) (Fin.cons b t) ↔
      ProperC (pathGraph (k + 3)) t ∧ b ≠ t 0 ∧ b ≠ t (Fin.last (k + 2)) := by
  constructor
  · intro h
    refine ⟨fun u v hadj => ?_, ?_, ?_⟩
    · have := h u.succ v.succ ((cyc_adj_succ_succ k u v).2 hadj)
      simpa using this
    · have := h 0 (0 : Fin (k + 3)).succ ((cyc_adj_zero_succ k 0).2 (Or.inl rfl))
      simpa using this
    · have := h 0 (Fin.last (k + 2)).succ ((cyc_adj_zero_succ k _).2 (Or.inr rfl))
      simpa using this
  · rintro ⟨h1, h2, h3⟩ u v hadj
    induction u using Fin.cases with
    | zero =>
      induction v using Fin.cases with
      | zero => exact absurd rfl (SimpleGraph.Adj.ne hadj)
      | succ j =>
        rw [cyc_adj_zero_succ] at hadj
        rcases hadj with rfl | rfl
        · simpa using h2
        · simpa using h3
    | succ i =>
      induction v using Fin.cases with
      | zero =>
        rw [cyc_adj_succ_zero] at hadj
        rcases hadj with rfl | rfl
        · simpa using h2.symm
        · simpa using h3.symm
      | succ j =>
        simp only [Fin.cons_succ]
        exact h1 i j ((cyc_adj_succ_succ k i j).1 hadj)

theorem col_cyc (k : ℕ) (hk : k % 2 = 0) : col (cyc (k + 4)) = 2 := by
  rw [← col_path (k + 2)]
  unfold col
  apply Nat.card_congr
  have hlast : ∀ t : Fin (k + 3) → Bool, ProperC (pathGraph (k + 3)) t →
      t (Fin.last (k + 2)) = t 0 := by
    intro t ht
    have := properC_path_parity (k + 2) t ht (k + 2) (by omega)
    have h2 : (k + 2) % 2 = 0 := by omega
    rw [if_pos h2] at this
    exact this
  exact {
    toFun := fun c => ⟨Fin.tail c.1, by
      have h := c.2
      rw [← Fin.cons_self_tail c.1, properC_cyc_cons] at h
      exact h.1⟩
    invFun := fun t => ⟨Fin.cons (!t.1 0) t.1, by
      rw [properC_cyc_cons, hlast t.1 t.2]
      exact ⟨t.2, by cases t.1 0 <;> simp, by cases t.1 0 <;> simp⟩⟩
    left_inv := fun c => by
      apply Subtype.ext
      have h := c.2
      rw [← Fin.cons_self_tail c.1, properC_cyc_cons] at h
      conv_rhs => rw [← Fin.cons_self_tail c.1]
      simp only
      congr 1
      exact (bool_eq_not_of_ne h.2.1).symm
    right_inv := fun t => by
      apply Subtype.ext
      simp }

theorem col_cyc' (b : ℕ) (hb : 4 ≤ b) (he : b % 2 = 0) : col (cyc b) = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 4 := ⟨b - 4, by omega⟩
  exact col_cyc k (by omega)

end Colorings

section Family

open SimpleGraph

/-- `N j = 2^(j+1) - 2`. -/
def N (j : ℕ) : ℕ := 2 ^ (j + 1) - 2

theorem two_le_pow (j : ℕ) : 2 ≤ 2 ^ (j + 1) := by
  have := Nat.one_le_two_pow (n := j)
  rw [pow_succ]; omega

theorem hN (j : ℕ) : N j + 2 ^ (j + 1) = N (j + 1) := by
  unfold N
  have h1 := two_le_pow j
  have h2 : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 := pow_succ 2 (j + 1)
  omega

/-- The family: a path followed by `d` cycles. -/
def Γ : (j d : ℕ) → SimpleGraph (Fin (N j))
  | j, 0 => pathGraph (N j)
  | 0, _ + 1 => pathGraph (N 0)
  | j + 1, d + 1 =>
    (sumG (Γ j d) (cyc (2 ^ (j + 1)))).map (finSumFinEquiv.trans (finCongr (hN j))).toEmbedding

theorem Γ_zero (j : ℕ) : Γ j 0 = pathGraph (N j) := by
  cases j <;> rfl

theorem Γ_succ (j d : ℕ) : Γ (j + 1) (d + 1) =
    (sumG (Γ j d) (cyc (2 ^ (j + 1)))).map (finSumFinEquiv.trans (finCongr (hN j))).toEmbedding :=
  rfl

def Γ_iso (j d : ℕ) : sumG (Γ j d) (cyc (2 ^ (j + 1))) ≃g Γ (j + 1) (d + 1) :=
  SimpleGraph.Iso.map (finSumFinEquiv.trans (finCongr (hN j))) _

theorem ip_Γ : ∀ d j, d < j → ip (Γ j d) = f (N j) := by
  intro d
  induction d with
  | zero => intro j _; rw [Γ_zero, ip_path]
  | succ d ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [← ip_iso (Γ_iso j' d), ip_sumG, ih j' (by omega)]
    have hP : 4 ≤ 2 ^ (j' + 1) := by
      have h := two_le_pow (j' - 1)
      have : j' + 1 = (j' - 1 + 1) + 1 := by omega
      rw [this, pow_succ]; omega
    rw [ip_cyc' _ hP]
    have hNj : N j' = 2 ^ (j' + 1) - 2 := rfl
    have hNj1 : N (j' + 1) = 2 ^ (j' + 1) * 2 - 2 := by
      show 2 ^ (j' + 1 + 1) - 2 = _
      rw [pow_succ 2 (j' + 1)]
    set P := 2 ^ (j' + 1) with hPdef
    have e1 : N (j' + 1) = 2 * (P - 3) + 4 := by omega
    have e2 : N j' = (P - 3) + 1 := by omega
    have e3 : P - 1 = (P - 3) + 2 := by omega
    rw [e1, e2, e3, f_double]

theorem col_Γ : ∀ d j, d < j → col (Γ j d) = 2 ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    rw [Γ_zero, col_path']
    · simp
    · have := two_le_pow (j - 1)
      have : j = (j - 1) + 1 := by omega
      unfold N
      rw [this]
      omega
  | succ d ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [← col_iso (Γ_iso j' d), col_sumG, ih j' (by omega)]
    have hP : 4 ≤ 2 ^ (j' + 1) := by
      have h := two_le_pow (j' - 1)
      have : j' + 1 = (j' - 1 + 1) + 1 := by omega
      rw [this, pow_succ]; omega
    have he : 2 ^ (j' + 1) % 2 = 0 := by
      rw [pow_succ]; simp
    rw [col_cyc' _ hP he, pow_succ 2 (d + 1)]

theorem even_N (m : ℕ) : Even (N m) := by
  unfold N
  have := Nat.one_le_two_pow (n := m)
  refine ⟨2 ^ m - 1, ?_⟩
  rw [pow_succ]
  omega

theorem final : ∀ m : ℕ, ∃ n : ℕ, Even n ∧ ∃ G : Fin m → SimpleGraph (Fin n),
    (∀ i, indepPoly (G i) = indepPoly (SimpleGraph.pathGraph n)) ∧
    ∀ i j, i ≠ j → IsEmpty (G i ≃g G j) := by
  intro m
  refine ⟨N m, even_N m, fun i => Γ m i, fun i => ?_, fun i j hij => ⟨fun e => hij ?_⟩⟩
  · rw [indepPoly_eq_ip, indepPoly_eq_ip, ip_Γ i m i.2, ip_path]
  · have h := col_iso e
    rw [col_Γ i m i.2, col_Γ j m j.2] at h
    have := Nat.pow_right_injective (le_refl 2) h
    exact Fin.ext (by omega)

end Family

end A1810

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_05317.main := A1810.final
