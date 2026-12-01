import OMAStatements.S_mo_167928

open Polynomial SimpleGraph Complex Metric Filter Topology
open scoped NNReal

namespace MO167928

/-! ### Part 1: Chromatic polynomial of generalized theta graphs joined with cliques -/

noncomputable def polyAB : ℕ → Polynomial ℂ × Polynomial ℂ
  | 0 => (X - 1, X - 2)
  | t + 1 => ((X - 1) * (polyAB t).2, (polyAB t).1 + (X - 2) * (polyAB t).2)

noncomputable abbrev polyA (t : ℕ) : Polynomial ℂ := (polyAB t).1
noncomputable abbrev polyB (t : ℕ) : Polynomial ℂ := (polyAB t).2

lemma polyAB_closed (t : ℕ) :
    X * polyA t = (X - 1) ^ (t + 2) + (-1) ^ (t + 2) * (X - 1) ∧
    X * polyB t = (X - 1) ^ (t + 2) - (-1) ^ (t + 2) := by
  induction t with
  | zero => constructor <;> simp [polyA, polyB, polyAB] <;> ring
  | succ t ih =>
    rcases ih with ⟨hA, hB⟩
    constructor
    · calc X * polyA (t + 1) = (X - 1) * (X * polyB t) := by simp [polyA, polyB, polyAB]; ring
        _ = (X - 1) * ((X - 1) ^ (t + 2) - (-1) ^ (t + 2)) := by rw [hB]
        _ = (X - 1) ^ (t + 3) + (-1) ^ (t + 3) * (X - 1) := by ring
    · calc X * polyB (t + 1) = X * polyA t + (X - 2) * (X * polyB t) := by simp [polyA, polyB, polyAB]; ring
        _ = ((X - 1) ^ (t + 2) + (-1) ^ (t + 2) * (X - 1)) +
              (X - 2) * ((X - 1) ^ (t + 2) - (-1) ^ (t + 2)) := by rw [hA, hB]
        _ = (X - 1) ^ (t + 3) - (-1) ^ (t + 3) := by ring

lemma polyA_eval_one_sub (t : ℕ) (u : ℂ) :
    (1 - u) * (polyA t).eval (1 - u) = (-1 : ℂ) ^ (t + 2) * (u ^ (t + 2) - u) := by
  have h := congrArg (Polynomial.eval (1 - u)) (polyAB_closed t).1
  simp only [eval_mul, eval_X, eval_add, eval_pow, eval_sub, eval_one, eval_neg] at h
  have h1 : (1 - u) - 1 = -u := by ring
  rw [h1] at h
  calc (1 - u) * (polyA t).eval (1 - u) = (-u) ^ (t + 2) + (-1) ^ (t + 2) * (-u) := h
    _ = (-1 * u) ^ (t + 2) + (-1) ^ (t + 2) * (-u) := by ring
    _ = (-1) ^ (t + 2) * u ^ (t + 2) + (-1) ^ (t + 2) * (-u) := by rw [mul_pow]
    _ = (-1) ^ (t + 2) * (u ^ (t + 2) - u) := by ring

lemma polyB_eval_one_sub (t : ℕ) (u : ℂ) :
    (1 - u) * (polyB t).eval (1 - u) = (-1 : ℂ) ^ (t + 2) * (u ^ (t + 2) - 1) := by
  have h := congrArg (Polynomial.eval (1 - u)) (polyAB_closed t).2
  simp only [eval_mul, eval_X, eval_sub, eval_pow, eval_one, eval_neg] at h
  have h1 : (1 - u) - 1 = -u := by ring
  rw [h1] at h
  calc (1 - u) * (polyB t).eval (1 - u) = (-u) ^ (t + 2) - (-1) ^ (t + 2) := h
    _ = (-1 * u) ^ (t + 2) - (-1) ^ (t + 2) := by ring
    _ = (-1) ^ (t + 2) * u ^ (t + 2) - (-1) ^ (t + 2) := by rw [mul_pow]
    _ = (-1) ^ (t + 2) * (u ^ (t + 2) - 1) := by ring

abbrev PathColoring (t q : ℕ) (c₀ c₁ : Fin q) : Type :=
  { f : Fin (t + 1) → Fin q //
    f 0 ≠ c₀ ∧
    f (Fin.last t) ≠ c₁ ∧
    ∀ j : Fin t, f j.castSucc ≠ f j.succ }

lemma card_pathColoring (t q : ℕ) (c₀ c₁ : Fin q) :
    (Nat.card (PathColoring t q c₀ c₁) : ℂ) =
      if c₀ = c₁ then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ) := by
  classical
  induction t generalizing c₁ with
  | zero =>
    let e : PathColoring 0 q c₀ c₁ ≃ { c : Fin q // c ≠ c₀ ∧ c ≠ c₁ } :=
      { toFun := fun f => ⟨f.1 0, f.2.1, f.2.2.1⟩
        invFun := fun c => ⟨fun _ => c.1, c.2.1, c.2.2, fun j => Fin.elim0 j⟩
        left_inv := fun f => Subtype.ext (funext fun i => by fin_cases i; rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun c : Fin q => c ≠ c₀ ∧ c ≠ c₁) =
        (Finset.univ.erase c₀).erase c₁ := by
      ext c; simp [and_comm]
    rw [hfilt]
    split_ifs with h
    · subst h
      rw [Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ c₀),
        Finset.card_univ, Fintype.card_fin]
      have hq : 1 ≤ q := by have := c₀.isLt; omega
      simp [polyA, polyAB, Nat.cast_sub hq]
    · have hmem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ c₀),
        Finset.card_univ, Fintype.card_fin]
      have hq : 2 ≤ q := by
        have hne : c₀.val ≠ c₁.val := fun hv => h (Fin.ext hv)
        have := c₀.isLt; have := c₁.isLt; omega
      have : q - 1 - 1 = q - 2 := by omega
      rw [this]
      simp [polyB, polyAB, Nat.cast_sub hq]
  | succ t ih =>
    let e : PathColoring (t + 1) q c₀ c₁ ≃
        Σ c : { c : Fin q // c ≠ c₁ }, PathColoring t q c₀ c.1 :=
      { toFun := fun f =>
          ⟨⟨f.1 (Fin.last (t + 1)), f.2.2.1⟩,
           ⟨fun j => f.1 j.castSucc, f.2.1, f.2.2.2 (Fin.last t),
            fun j => f.2.2.2 j.castSucc⟩⟩
        invFun := fun ⟨⟨c, hc⟩, g⟩ =>
          ⟨Fin.snoc g.1 c,
           by
             have h0 : (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc := Fin.ext rfl
             rw [h0, Fin.snoc_castSucc]; exact g.2.1,
           by rw [Fin.snoc_last]; exact hc,
           fun j => by
             refine Fin.lastCases ?_ ?_ j
             · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact g.2.2.1
             · intro k
               rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact g.2.2.2 k⟩
        left_inv := fun f => by
          apply Subtype.ext; funext i
          refine Fin.lastCases ?_ ?_ i
          · dsimp only; exact Fin.snoc_last _ _
          · intro j; dsimp only; exact Fin.snoc_castSucc _ _ j
        right_inv := fun ⟨⟨c, hc⟩, g⟩ => by
          dsimp only
          have hlast : Fin.snoc (α := fun _ => Fin q) g.1 c (Fin.last (t + 1)) = c := by simp
          refine Sigma.ext (Subtype.ext hlast) ?_
          exact (Subtype.heq_iff_coe_eq fun f => by simp [hlast]).mpr
            (funext fun j => by simp) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
    push_cast
    simp_rw [ih]
    have hsum : (∑ c : { c : Fin q // c ≠ c₁ },
        if c₀ = c.1 then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ)) =
        ∑ c ∈ Finset.univ.erase c₁,
          if c₀ = c then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ) := by
      exact (Finset.sum_subtype (Finset.univ.erase c₁) (fun x => by simp)
        (fun c => if c₀ = c then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ))).symm
    rw [hsum]
    split_ifs with h
    · subst h
      have hcongr : ∑ c ∈ Finset.univ.erase c₀,
          (if c₀ = c then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ)) =
          ∑ _c ∈ Finset.univ.erase c₀, (polyB t).eval (q : ℂ) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hc).1)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
      have hq : 1 ≤ q := by have := c₀.isLt; omega
      simp [polyA, polyAB, Nat.cast_sub hq]
    · have hc₀_mem : c₀ ∈ Finset.univ.erase c₁ :=
        Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hc₀_mem, if_pos rfl]
      have hcongr : ∑ c ∈ (Finset.univ.erase c₁).erase c₀,
          (if c₀ = c then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ)) =
          ∑ _c ∈ (Finset.univ.erase c₁).erase c₀, (polyB t).eval (q : ℂ) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hc).1)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hc₀_mem, Finset.card_erase_of_mem (Finset.mem_univ c₁),
        Finset.card_univ, Fintype.card_fin]
      have hq : 2 ≤ q := by
        have hne : c₀.val ≠ c₁.val := fun hv => h (Fin.ext hv)
        have := c₀.isLt; have := c₁.isLt; omega
      have : q - 1 - 1 = q - 2 := by omega
      rw [this]
      simp [polyB, polyAB, Nat.cast_sub hq]

def thetaGraph (t p : ℕ) : SimpleGraph (Bool ⊕ (Fin p × Fin (t + 1))) where
  Adj u v := match u, v with
    | Sum.inl false, Sum.inr (_, j) => j.val = 0
    | Sum.inr (_, j), Sum.inl false => j.val = 0
    | Sum.inl true, Sum.inr (_, j) => j.val = t
    | Sum.inr (_, j), Sum.inl true => j.val = t
    | Sum.inr (i₁, j₁), Sum.inr (i₂, j₂) =>
        i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | _, _ => False
  symm := ⟨by
    rintro (b₁ | ⟨i₁, j₁⟩) (b₂ | ⟨i₂, j₂⟩) h
    · cases b₁ <;> cases b₂ <;> exact h
    · cases b₁ <;> exact h
    · cases b₂ <;> exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (b | ⟨i, j⟩) h
    · cases b <;> exact h
    · omega⟩

lemma card_thetaGraph_coloring (t p q : ℕ) :
    ((X * polyA t ^ p + X * (X - 1) * polyB t ^ p).eval (q : ℂ)) =
      (Nat.card ((thetaGraph t p).Coloring (Fin q)) : ℂ) := by
  classical
  by_cases hq0 : q = 0
  · subst hq0
    have : IsEmpty ((thetaGraph t p).Coloring (Fin 0)) :=
      ⟨fun χ => Fin.elim0 (χ (Sum.inl false))⟩
    simp
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    let e : (thetaGraph t p).Coloring (Fin q) ≃
        Σ ab : Fin q × Fin q, (Fin p → PathColoring t q ab.1 ab.2) :=
      { toFun := fun χ =>
          ⟨(χ (Sum.inl false), χ (Sum.inl true)), fun i =>
            ⟨fun j => χ (Sum.inr (i, j)),
             fun h => χ.map_rel' (show (thetaGraph t p).Adj (Sum.inr (i, 0)) (Sum.inl false) from rfl) h,
             fun h => χ.map_rel' (show (thetaGraph t p).Adj (Sum.inr (i, Fin.last t)) (Sum.inl true) from rfl) h,
             fun j h => χ.map_rel' (show (thetaGraph t p).Adj (Sum.inr (i, j.castSucc)) (Sum.inr (i, j.succ)) from ⟨rfl, Or.inl rfl⟩) h⟩⟩
        invFun := fun ⟨(c₀, c₁), g⟩ =>
          ⟨fun v => match v with
            | Sum.inl false => c₀
            | Sum.inl true => c₁
            | Sum.inr (i, j) => (g i).1 j,
           by
             rintro (b₁ | ⟨i₁, j₁⟩) (b₂ | ⟨i₂, j₂⟩) h
             · cases b₁ <;> cases b₂ <;> exact False.elim h
             · cases b₁
               · have hj : j₂ = 0 := Fin.ext h
                 subst hj; exact (g i₂).2.1.symm
               · have hj : j₂ = Fin.last t := Fin.ext h
                 subst hj; exact (g i₂).2.2.1.symm
             · cases b₂
               · have hj : j₁ = 0 := Fin.ext h
                 subst hj; exact (g i₁).2.1
               · have hj : j₁ = Fin.last t := Fin.ext h
                 subst hj; exact (g i₁).2.2.1
             · rcases h with ⟨rfl, h1 | h2⟩
               · let k : Fin t := ⟨j₁.val, by omega⟩
                 have hj1 : j₁ = k.castSucc := Fin.ext rfl
                 have hj2 : j₂ = k.succ := Fin.ext h1.symm
                 rw [hj1, hj2]; exact (g i₁).2.2.2 k
               · let k : Fin t := ⟨j₂.val, by omega⟩
                 have hj2 : j₂ = k.castSucc := Fin.ext rfl
                 have hj1 : j₁ = k.succ := Fin.ext h2.symm
                 rw [hj1, hj2]; exact ((g i₁).2.2.2 k).symm⟩
        left_inv := fun χ => by
          ext v; rcases v with (b | ⟨i, j⟩)
          · cases b <;> rfl
          · rfl
        right_inv := fun ⟨(c₀, c₁), g⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    push_cast
    simp_rw [card_pathColoring]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ c₀ : Fin q,
        (∑ c₁ : Fin q, (if c₀ = c₁ then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ)) ^ p) =
          (polyA t).eval (q : ℂ) ^ p + ((q : ℂ) - 1) * (polyB t).eval (q : ℂ) ^ p := by
      intro c₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), if_pos rfl]
      have hcongr : ∑ c₁ ∈ Finset.univ.erase c₀,
          (if c₀ = c₁ then (polyA t).eval (q : ℂ) else (polyB t).eval (q : ℂ)) ^ p =
          ∑ _c₁ ∈ Finset.univ.erase c₀, (polyB t).eval (q : ℂ) ^ p := by
        refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hc₁).1)]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hq1, Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    ring

def joinK1 {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj u v := match u, v with
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · trivial
    · trivial
    · exact G.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact G.loopless.irrefl a h⟩

lemma card_joinK1_coloring {V : Type*} (G : SimpleGraph V) (P : Polynomial ℂ)
    (hP : ∀ q : ℕ, P.eval (q : ℂ) = (Nat.card (G.Coloring (Fin q)) : ℂ)) :
    ∀ q : ℕ, (X * P.comp (X - 1)).eval (q : ℂ) =
      (Nat.card ((joinK1 G).Coloring (Fin q)) : ℂ) := by
  intro q
  cases q with
  | zero =>
    have : IsEmpty ((joinK1 G).Coloring (Fin 0)) := ⟨fun χ => Fin.elim0 (χ none)⟩
    simp
  | succ r =>
    let emb (c : Fin (r + 1)) : Fin r ≃ { x : Fin (r + 1) // x ≠ c } :=
      Equiv.ofBijective (fun y => ⟨c.succAbove y, Fin.succAbove_ne c y⟩)
        ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => let ⟨y, hy⟩ := Fin.exists_succAbove_eq hx; ⟨y, Subtype.ext hy⟩⟩
    let e : (joinK1 G).Coloring (Fin (r + 1)) ≃ Fin (r + 1) × G.Coloring (Fin r) :=
      { toFun := fun χ =>
          ⟨χ none,
           ⟨fun v => (emb (χ none)).symm
              ⟨χ (some v), fun h => χ.map_rel' (show (joinK1 G).Adj (some v) none from trivial) h⟩,
            by
              intro u v huv hEq
              have hval := congrArg (fun y => ((emb (χ none)) y).1) hEq
              simp only [Equiv.apply_symm_apply] at hval
              exact χ.map_rel' (show (joinK1 G).Adj (some u) (some v) from huv) hval⟩⟩
        invFun := fun ⟨c, ψ⟩ =>
          ⟨fun o => match o with
            | none => c
            | some v => c.succAbove (ψ v),
           by
             rintro (_ | u) (_ | v) h
             · exact False.elim h
             · exact (Fin.succAbove_ne c (ψ v)).symm
             · exact Fin.succAbove_ne c (ψ u)
             · intro hEq
               exact ψ.map_rel' h (Fin.succAbove_right_injective hEq)⟩
        left_inv := fun χ => by
          refine DFunLike.ext _ _ fun o => ?_
          cases o with
          | none => rfl
          | some v =>
            exact congrArg Subtype.val ((emb (χ none)).apply_symm_apply _)
        right_inv := fun ⟨c, ψ⟩ => by
          refine Prod.ext rfl (DFunLike.ext _ _ fun v => ?_)
          exact (emb c).symm_apply_apply (ψ v) }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
    push_cast
    rw [← hP r]
    simp only [eval_mul, eval_X, eval_comp, eval_sub, eval_one]
    ring_nf

lemma exists_joinClique {V : Type} [Fintype V] (G : SimpleGraph V) (P : Polynomial ℂ)
    (hP : ∀ q : ℕ, P.eval (q : ℂ) = (Nat.card (G.Coloring (Fin q)) : ℂ)) (m : ℕ) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      OMA.S_mo_167928.IsChromaticPoly H
        ((∏ j ∈ Finset.range m, (X - C (j : ℂ))) * P.comp (X - C (m : ℂ))) := by
  induction m with
  | zero =>
    let e := Fintype.equivFin V
    refine ⟨Fintype.card V, G.comap e.symm, fun q => ?_⟩
    have hcomp : P.comp (X - C ((0 : ℕ) : ℂ)) = P := by simp
    rw [Finset.prod_range_zero, one_mul, hcomp, hP q]
    congr 1
    let ce : (G.comap e.symm).Coloring (Fin q) ≃ G.Coloring (Fin q) :=
      { toFun := fun χ => ⟨fun v => χ (e v), fun {u v} h => χ.map_rel' (by simpa using h)⟩
        invFun := fun χ => ⟨fun i => χ (e.symm i), fun {i j} h => χ.map_rel' h⟩
        left_inv := fun χ => by ext i; simp
        right_inv := fun χ => by ext v; simp }
    exact (Nat.card_congr ce).symm
  | succ m ih =>
    rcases ih with ⟨n, H, hH⟩
    let Q := (∏ j ∈ Finset.range m, (X - C (j : ℂ))) * P.comp (X - C (m : ℂ))
    have hJK := card_joinK1_coloring H Q hH
    let e := Fintype.equivFin (Option (Fin n))
    refine ⟨Fintype.card (Option (Fin n)), (joinK1 H).comap e.symm, fun q => ?_⟩
    have hpoly : (∏ j ∈ Finset.range (m + 1), (X - C (j : ℂ))) * P.comp (X - C ((m + 1 : ℕ) : ℂ)) =
        X * Q.comp (X - 1) := by
      rw [Finset.prod_range_succ']
      simp only [Q, mul_comp, prod_comp, sub_comp, X_comp, C_comp, comp_assoc, Nat.cast_zero,
        map_zero, sub_zero, Nat.cast_add, Nat.cast_one, map_add, map_one]
      have h1 : ∀ j : ℕ, X - (C (j : ℂ) + 1) = X - 1 - C (j : ℂ) := fun j => by ring
      simp_rw [h1]
      ring
    rw [hpoly, hJK q]
    congr 1
    let ce : ((joinK1 H).comap e.symm).Coloring (Fin q) ≃ (joinK1 H).Coloring (Fin q) :=
      { toFun := fun χ => ⟨fun v => χ (e v), fun {u v} h => χ.map_rel' (by simpa using h)⟩
        invFun := fun χ => ⟨fun i => χ (e.symm i), fun {i j} h => χ.map_rel' h⟩
        left_inv := fun χ => by ext i; simp
        right_inv := fun χ => by ext v; simp }
    exact (Nat.card_congr ce).symm

/-! ### Part 2: Elementary analytic lemmas & Banach fixed-point root finding -/

lemma shrink_away_from_real (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₀' : ℂ, ∃ ε' : ℝ, 0 < ε' ∧
      (∀ z ∈ Metric.closedBall z₀' ε', ‖z - z₀‖ < ε) ∧
      (∀ z ∈ Metric.closedBall z₀' ε', z.im ≠ 0) := by
  let sgn : ℝ := if 0 ≤ z₀.im then 1 else -1
  refine ⟨z₀ + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I, ε / 4, by positivity, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hdiff : ‖z₀ + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I - z₀‖ = ε / 2 := by
      simp [hsgn, abs_of_pos hε]
    calc ‖z - z₀‖ = ‖(z - (z₀ + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I)) +
            (z₀ + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I - z₀)‖ := by ring_nf
      _ ≤ ‖z - (z₀ + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I)‖ +
            ‖z₀ + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I - z₀‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 2 := by linarith
      _ < ε := by linarith
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have him : |(z - (z₀ + ((sgn * (ε / 2) : ℝ) : ℂ) * Complex.I)).im| ≤ ε / 4 :=
      (Complex.abs_im_le_norm _).trans hz
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
      add_zero] at him
    dsimp [sgn] at him
    split_ifs at him with h0
    · intro hzim; rw [hzim] at him; rw [abs_le] at him; linarith
    · intro hzim; rw [hzim] at him; rw [abs_le] at him; linarith

lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
      (Complex.exp ((x : ℂ) * Complex.I) * Complex.I) x := fun x => by
    have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * Complex.I) (1 * Complex.I) x := h1.mul_const _
    simpa [one_mul] using h2.cexp
  have hnorm : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I) * Complex.I‖ ≤ 1 := fun x => by
    simp [Complex.norm_exp_ofReal_mul_I]
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hderiv x).hasDerivWithinAt) (fun x _ => hnorm x) (Set.mem_univ b) (Set.mem_univ a))

lemma norm_exp_sub_one_le_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1‖ ≤ Real.exp 1 * ‖w‖ := by
  have hconv := convex_closedBall (0 : ℂ) 1
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hw' : w ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using hw
  have hle : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Complex.exp z‖ ≤ Real.exp 1 := fun z hz => by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans (by simpa using hz))
  simpa using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) hle h0 hw'

lemma slitPlane_of_norm_sub_one_le {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    z ∈ Complex.slitPlane ∧ z ≠ 0 ∧ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧
      ‖Complex.log z‖ ≤ Real.log 2 + Real.pi := by
  have hre : 1 / 2 ≤ z.re := by
    have h1 : |(z - 1).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hz
    rw [sub_re, one_re, abs_le] at h1
    linarith
  have hslit : z ∈ Complex.slitPlane := Or.inl (by linarith)
  have hne : z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hlo : 1 / 2 ≤ ‖z‖ := by linarith [Complex.re_le_norm z]
  have hhi : ‖z‖ ≤ 2 := by
    calc ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
      _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 := by rw [norm_one]; linarith
      _ ≤ 2 := by norm_num
  have hlog_abs : |Real.log ‖z‖| ≤ Real.log 2 := by
    rw [abs_le]
    constructor
    · calc -Real.log 2 = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
        _ ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) hlo
    · exact Real.log_le_log (by linarith) hhi
  have hlog_norm : ‖Complex.log z‖ ≤ Real.log 2 + Real.pi := by
    calc ‖Complex.log z‖ = ‖((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I‖ := by
            rw [Complex.re_add_im]
      _ ≤ ‖((Complex.log z).re : ℂ)‖ + ‖((Complex.log z).im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.log ‖z‖| + |Complex.arg z| := by
            simp [Complex.log_re, Complex.log_im]
      _ ≤ Real.log 2 + Real.pi := add_le_add hlog_abs (Complex.abs_arg_le_pi z)
  exact ⟨hslit, hne, hlo, hhi, hlog_norm⟩

noncomputable def fRat (s : ℕ) (u : ℂ) : ℂ := (u ^ s - u) / (u ^ s - 1)

noncomputable def fRatDeriv (s : ℕ) (u : ℂ) : ℂ :=
  (((s : ℂ) - 1) * u ^ s - (s : ℂ) * u ^ (s - 1) + 1) / (u ^ s - 1) ^ 2

lemma hasDerivAt_fRat {s : ℕ} (hs : 1 ≤ s) {u : ℂ} (hu : u ^ s - 1 ≠ 0) :
    HasDerivAt (fRat s) (fRatDeriv s u) u := by
  have hp : HasDerivAt (fun z : ℂ => z ^ s) ((s : ℂ) * u ^ (s - 1)) u := hasDerivAt_pow s u
  have hnum : HasDerivAt (fun z : ℂ => z ^ s - z) ((s : ℂ) * u ^ (s - 1) - 1) u :=
    hp.sub (hasDerivAt_id u)
  have hden : HasDerivAt (fun z : ℂ => z ^ s - 1) ((s : ℂ) * u ^ (s - 1)) u :=
    hp.sub_const 1
  refine (hnum.div hden hu).congr_deriv ?_
  unfold fRatDeriv
  have hus : u ^ s = u ^ (s - 1) * u := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
  rw [hus]
  ring

lemma fRat_denom_and_deriv_ne_zero {s : ℕ} (hs : 3 ≤ s) {u : ℂ} (hu : 4 ≤ ‖u‖) :
    u ^ s - 1 ≠ 0 ∧ fRatDeriv s u ≠ 0 := by
  have hu_pow3 : (4 : ℝ) ^ 3 ≤ ‖u‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
  have hu_pows : ‖u‖ ^ 3 ≤ ‖u‖ ^ s := pow_le_pow_right₀ (by linarith) hs
  have hden_norm : 63 ≤ ‖u ^ s - 1‖ := by
    have h1 : ‖u ^ s‖ - ‖(1 : ℂ)‖ ≤ ‖u ^ s - 1‖ := norm_sub_norm_le _ _
    simp only [norm_pow, norm_one] at h1
    linarith
  have hden : u ^ s - 1 ≠ 0 := fun h => by rw [h, norm_zero] at hden_norm; linarith
  have hnum_norm : 1 ≤ ‖((s : ℂ) - 1) * u ^ s - (s : ℂ) * u ^ (s - 1) + 1‖ := by
    have h1 : ‖((s : ℂ) - 1) * u ^ s - (s : ℂ) * u ^ (s - 1)‖ - ‖(1 : ℂ)‖ ≤
        ‖((s : ℂ) - 1) * u ^ s - (s : ℂ) * u ^ (s - 1) + 1‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (((s : ℂ) - 1) * u ^ s - (s : ℂ) * u ^ (s - 1)) (-1)
    have h2 : ‖((s : ℂ) - 1) * u ^ s‖ - ‖(s : ℂ) * u ^ (s - 1)‖ ≤
        ‖((s : ℂ) - 1) * u ^ s - (s : ℂ) * u ^ (s - 1)‖ := norm_sub_norm_le _ _
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
    have hnorm_s1 : ‖(s : ℂ) - 1‖ = (s : ℝ) - 1 := by
      have : (s : ℂ) - 1 = (((s : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have hnorm_s : ‖(s : ℂ)‖ = (s : ℝ) := by simp
    have hus : ‖u‖ ^ s = ‖u‖ ^ (s - 1) * ‖u‖ := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ s), pow_succ]
    have hpow2 : (4 : ℝ) ^ 2 ≤ ‖u‖ ^ (s - 1) := by
      calc (4 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
        _ ≤ ‖u‖ ^ (s - 1) := pow_le_pow_right₀ (by linarith) (by omega)
    simp only [norm_mul, norm_pow, norm_one, hnorm_s1, hnorm_s] at h1 h2
    rw [hus] at h2
    have hlin : ((s : ℝ) - 1) * ‖u‖ - s ≥ 5 := by nlinarith
    have hprod : ‖u‖ ^ (s - 1) * (((s : ℝ) - 1) * ‖u‖ - s) ≥ 16 * 5 := by nlinarith
    linarith
  have hnum : ((s : ℂ) - 1) * u ^ s - (s : ℂ) * u ^ (s - 1) + 1 ≠ 0 := fun h => by
    rw [h, norm_zero] at hnum_norm; linarith
  exact ⟨hden, div_ne_zero hnum (pow_ne_zero 2 hden)⟩

lemma norm_polyB_ge_two {t : ℕ} (ht : 1 ≤ t) {u : ℂ} (hu : 4 ≤ ‖u‖) :
    2 ≤ ‖(polyB t).eval (1 - u)‖ := by
  have hB := polyB_eval_one_sub t u
  have hnorm := congrArg norm hB
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
  have h1u_pos : 0 < ‖1 - u‖ := by
    have : ‖u‖ - ‖(1 : ℂ)‖ ≤ ‖u - 1‖ := norm_sub_norm_le u 1
    rw [norm_sub_rev] at this
    simp only [norm_one] at this
    linarith
  have h1u_le : ‖1 - u‖ ≤ ‖u‖ + 1 := by
    calc ‖1 - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le 1 u
      _ = ‖u‖ + 1 := by simp [add_comm]
  have h3 : ‖u‖ ^ 3 ≤ ‖u‖ ^ (t + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hus : ‖u‖ ^ 3 - 1 ≤ ‖u ^ (t + 2) - 1‖ := by
    have h1 : ‖u ^ (t + 2)‖ - ‖(1 : ℂ)‖ ≤ ‖u ^ (t + 2) - 1‖ := norm_sub_norm_le _ _
    simp only [norm_pow, norm_one] at h1
    linarith
  have hsq : 16 ≤ ‖u‖ ^ 2 := by nlinarith
  have hcube : 16 * ‖u‖ ≤ ‖u‖ ^ 3 := by nlinarith
  have h2le : 2 * ‖1 - u‖ ≤ ‖u ^ (t + 2) - 1‖ := by linarith
  nlinarith

lemma cos_int_mul_pi (k : ℤ) :
    Real.cos ((k : ℝ) * Real.pi) = if Even k then 1 else -1 := by
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [if_pos ⟨j, rfl⟩]
    have h : (((j + j : ℤ) : ℝ) * Real.pi) = 0 + (j : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  · rw [if_neg (by rintro ⟨m, hm⟩; omega)]
    have h : (((2 * j + 1 : ℤ) : ℝ) * Real.pi) = Real.pi + (j : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [h, Real.cos_add_int_mul_two_pi, Real.cos_pi]

lemma exists_unit_fRat_on_circle {u₀ : ℂ} (hr₀ : 5 ≤ ‖u₀‖) {s : ℕ} (hs : 3 ≤ s)
    {δ₀ : ℝ} (hδ₀ : Real.pi * ‖u₀‖ / ((s : ℝ) - 1) < δ₀) :
    ∃ (θ₁ : ℝ), let u₁ := (‖u₀‖ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
      ‖u₁ - u₀‖ < δ₀ ∧ ‖fRat s u₁‖ = 1 := by
  set r₀ : ℝ := ‖u₀‖
  have hr₀_pos : 0 < r₀ := by linarith
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  set θ₀ : ℝ := Complex.arg u₀
  have hu₀_eq : (r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) = u₀ :=
    Complex.norm_mul_exp_arg_mul_I u₀
  let ψ : ℝ → ℝ := fun θ =>
    r₀ ^ 2 - 1 - 2 * (r₀ ^ (s + 1) * Real.cos (((s : ℝ) - 1) * θ) - r₀ ^ s * Real.cos ((s : ℝ) * θ))
  have hψ_cont : Continuous ψ := by
    unfold ψ; fun_prop
  set k : ℤ := ⌊((s : ℝ) - 1) * θ₀ / Real.pi⌋
  let α : ℝ := (k : ℝ) * Real.pi / ((s : ℝ) - 1)
  let β : ℝ := ((k + 1 : ℤ) : ℝ) * Real.pi / ((s : ℝ) - 1)
  have hαβ : α ≤ β := by
    unfold α β
    gcongr
    linarith
  have hθ₀_ge : α ≤ θ₀ := by
    unfold α
    rw [div_le_iff₀ hs1_pos]
    have hfl : (k : ℝ) ≤ ((s : ℝ) - 1) * θ₀ / Real.pi := Int.floor_le _
    have := (le_div_iff₀ Real.pi_pos).mp hfl
    linarith
  have hθ₀_le : θ₀ ≤ β := by
    unfold β
    rw [le_div_iff₀ hs1_pos]
    have hfl : ((s : ℝ) - 1) * θ₀ / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ Real.pi_pos).mp hfl
    push_cast; linarith
  have hψ_neg : ∀ θ : ℝ, Real.cos (((s : ℝ) - 1) * θ) = 1 → ψ θ ≤ 0 := by
    intro θ hcos
    unfold ψ
    rw [hcos, mul_one]
    have hc : Real.cos ((s : ℝ) * θ) ≤ 1 := Real.cos_le_one _
    have hpow : r₀ ^ 2 ≤ r₀ ^ s := pow_le_pow_right₀ (by linarith) (by omega)
    have hpow_pos : 0 < r₀ ^ s := pow_pos hr₀_pos s
    have : r₀ ^ (s + 1) = r₀ ^ s * r₀ := pow_succ r₀ s
    nlinarith
  have hψ_pos : ∀ θ : ℝ, Real.cos (((s : ℝ) - 1) * θ) = -1 → 0 ≤ ψ θ := by
    intro θ hcos
    unfold ψ
    rw [hcos]
    have hc : -1 ≤ Real.cos ((s : ℝ) * θ) := Real.neg_one_le_cos _
    have hpow_pos : 0 < r₀ ^ s := pow_pos hr₀_pos s
    have : r₀ ^ (s + 1) = r₀ ^ s * r₀ := pow_succ r₀ s
    nlinarith
  have hcos_α : Real.cos (((s : ℝ) - 1) * α) = if Even k then 1 else -1 := by
    unfold α
    rw [mul_div_cancel₀ _ (ne_of_gt hs1_pos), cos_int_mul_pi]
  have hcos_β : Real.cos (((s : ℝ) - 1) * β) = if Even (k + 1) then 1 else -1 := by
    unfold β
    rw [mul_div_cancel₀ _ (ne_of_gt hs1_pos), cos_int_mul_pi]
  have hθ₁_ex : ∃ θ₁ ∈ Set.Icc α β, ψ θ₁ = 0 := by
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rcases hk with ⟨m, hm⟩; rintro ⟨n, hn⟩; omega
      have hα_le : ψ α ≤ 0 := hψ_neg α (by rw [hcos_α, if_pos hk])
      have hβ_ge : 0 ≤ ψ β := hψ_pos β (by rw [hcos_β, if_neg hk1])
      exact intermediate_value_Icc hαβ hψ_cont.continuousOn ⟨hα_le, hβ_ge⟩
    · have hk1 : Even (k + 1) := by
        rcases Int.even_or_odd k with h | ⟨m, hm⟩
        · exact False.elim (hk h)
        · exact ⟨m + 1, by omega⟩
      have hα_ge : 0 ≤ ψ α := hψ_pos α (by rw [hcos_α, if_neg hk])
      have hβ_le : ψ β ≤ 0 := hψ_neg β (by rw [hcos_β, if_pos hk1])
      exact intermediate_value_Icc' hαβ hψ_cont.continuousOn ⟨hβ_le, hα_ge⟩
  rcases hθ₁_ex with ⟨θ₁, ⟨hα_le, hβ_ge⟩, hψ0⟩
  refine ⟨θ₁, ?_, ?_⟩
  · have hdist_θ : |θ₁ - θ₀| ≤ Real.pi / ((s : ℝ) - 1) := by
      have hba : β - α = Real.pi / ((s : ℝ) - 1) := by
        unfold α β; push_cast; ring
      rw [abs_le]
      constructor <;> linarith
    set u₁ : ℂ := (r₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
    calc ‖u₁ - u₀‖ = ‖(r₀ : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) -
            Complex.exp ((θ₀ : ℂ) * Complex.I))‖ := by
          congr 1; simp only [u₁, ← hu₀_eq]; ring
      _ = r₀ * ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₀ : ℂ) * Complex.I)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      _ ≤ r₀ * |θ₁ - θ₀| := mul_le_mul_of_nonneg_left (norm_exp_I_sub_le θ₁ θ₀) hr₀_pos.le
      _ ≤ r₀ * (Real.pi / ((s : ℝ) - 1)) := mul_le_mul_of_nonneg_left hdist_θ hr₀_pos.le
      _ = Real.pi * r₀ / ((s : ℝ) - 1) := by ring
      _ < δ₀ := hδ₀
  · set u₁ : ℂ := (r₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
    have hu₁_norm : ‖u₁‖ = r₀ := by
      simp [u₁, abs_of_pos hr₀_pos, Complex.norm_exp_ofReal_mul_I]
    have hden_ne : u₁ ^ s - 1 ≠ 0 := (fRat_denom_and_deriv_ne_zero hs (by linarith)).1
    have hu₁_pow : u₁ ^ s = ((r₀ ^ s : ℝ) : ℂ) * Complex.exp ((((s : ℝ) * θ₁ : ℝ) : ℂ) * Complex.I) := by
      simp only [u₁, mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    have hns1 : ‖u₁ ^ s - u₁‖ ^ 2 =
        r₀ ^ (2 * s) + r₀ ^ 2 - 2 * r₀ ^ (s + 1) * Real.cos (((s : ℝ) - 1) * θ₁) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [hu₁_pow]
      simp only [sub_re, sub_im, u₁, mul_re, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      have hcs1 := Real.cos_sq_add_sin_sq ((s : ℝ) * θ₁)
      have hcs2 := Real.cos_sq_add_sin_sq θ₁
      have hsub := Real.cos_sub ((s : ℝ) * θ₁) θ₁
      have hangle : (s : ℝ) * θ₁ - θ₁ = ((s : ℝ) - 1) * θ₁ := by ring
      rw [hangle] at hsub
      have hpow2s : r₀ ^ (2 * s) = (r₀ ^ s) ^ 2 := by rw [pow_mul']
      have hpows1 : r₀ ^ (s + 1) = r₀ ^ s * r₀ := pow_succ r₀ s
      rw [hpow2s, hpows1, hsub]
      nlinarith
    have hns2 : ‖u₁ ^ s - 1‖ ^ 2 = r₀ ^ (2 * s) + 1 - 2 * r₀ ^ s * Real.cos ((s : ℝ) * θ₁) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [hu₁_pow]
      simp only [sub_re, sub_im, one_re, one_im, sub_zero, mul_re, mul_im, ofReal_re, ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      have hcs1 := Real.cos_sq_add_sin_sq ((s : ℝ) * θ₁)
      have hpow2s : r₀ ^ (2 * s) = (r₀ ^ s) ^ 2 := by rw [pow_mul']
      rw [hpow2s]
      nlinarith
    have hsq_eq : ‖u₁ ^ s - u₁‖ ^ 2 = ‖u₁ ^ s - 1‖ ^ 2 := by
      unfold ψ at hψ0; linarith
    have hnorm_eq : ‖u₁ ^ s - u₁‖ = ‖u₁ ^ s - 1‖ := by
      nlinarith [norm_nonneg (u₁ ^ s - u₁), norm_nonneg (u₁ ^ s - 1)]
    unfold fRat
    rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden_ne)]

/-! ### Helper lemmas for the contraction argument -/

lemma exists_zeta_root {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (θ₁ : ℝ) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1)
    {p : ℕ} (hp1 : 1 ≤ p) :
    ∃ ζ : ℂ,
      ζ ^ p = (r₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) ∧
      ‖ζ‖ ≤ r₀ ∧
      ‖w₀ - ζ‖ ≤ (r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1) + Real.pi / (p : ℝ) := by
  have hr₀_pos : 0 < r₀ := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  set φ : ℝ := Complex.arg w₀
  have hw₀_eq : Complex.exp ((φ : ℂ) * Complex.I) = w₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I w₀
    rw [hw₀, Complex.ofReal_one, one_mul] at h
    exact h
  let kp : ℤ := round (((p : ℝ) * φ - θ₁) / (2 * Real.pi))
  let αp : ℝ := (θ₁ + 2 * Real.pi * (kp : ℝ)) / (p : ℝ)
  let ζ : ℂ := ((r₀ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.exp ((αp : ℂ) * Complex.I)
  refine ⟨ζ, ?_, ?_, ?_⟩
  · simp only [ζ, mul_pow, ← Complex.exp_nat_mul]
    have hrpow : ((r₀ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) ^ p = (r₀ : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr₀_pos.le,
        one_div_mul_cancel (ne_of_gt hp_pos), Real.rpow_one]
    have hexp : Complex.exp ((p : ℂ) * ((αp : ℂ) * Complex.I)) =
        Complex.exp ((θ₁ : ℂ) * Complex.I) := by
      have harg : (p : ℂ) * ((αp : ℂ) * Complex.I) =
          (θ₁ : ℂ) * Complex.I + (kp : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [αp]
        push_cast
        field_simp [hp_ne]
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hrpow, hexp]
  · have hζ_norm : ‖ζ‖ = r₀ ^ ((1 : ℝ) / (p : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hr₀_pos _), Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [hζ_norm]
    calc r₀ ^ ((1 : ℝ) / (p : ℝ)) ≤ r₀ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr₀ (div_le_one_of_le₀ (by exact_mod_cast hp1) hp_pos.le)
      _ = r₀ := Real.rpow_one r₀
  · have hround : |(((p : ℝ) * φ - θ₁) / (2 * Real.pi)) - (kp : ℝ)| ≤ 1 / 2 :=
      abs_sub_round _
    have hα_dist : |φ - αp| ≤ Real.pi / (p : ℝ) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 : |(p : ℝ) * φ - (θ₁ + 2 * Real.pi * (kp : ℝ))| ≤ Real.pi := by
        have hmul : |2 * Real.pi| * |(((p : ℝ) * φ - θ₁) / (2 * Real.pi)) - (kp : ℝ)| ≤
            (2 * Real.pi) * (1 / 2) := by
          rw [abs_of_pos h2pi]
          exact mul_le_mul_of_nonneg_left hround h2pi.le
        rw [← abs_mul] at hmul
        have heq : 2 * Real.pi * (((p : ℝ) * φ - θ₁) / (2 * Real.pi) - (kp : ℝ)) =
            (p : ℝ) * φ - (θ₁ + 2 * Real.pi * (kp : ℝ)) := by
          rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt h2pi)]; ring
        rw [heq] at hmul
        linarith
      have h2 : φ - αp = ((p : ℝ) * φ - (θ₁ + 2 * Real.pi * (kp : ℝ))) / (p : ℝ) := by
        unfold αp; rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hp_pos)]
      rw [h2, abs_div, abs_of_pos hp_pos]
      exact div_le_div_of_nonneg_right h1 hp_pos.le
    have hrpow_ge : 1 ≤ r₀ ^ ((1 : ℝ) / (p : ℝ)) :=
      Real.one_le_rpow hr₀ (by positivity)
    calc ‖w₀ - ζ‖
        = ‖(Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((αp : ℂ) * Complex.I)) +
            (1 - ((r₀ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ)) * Complex.exp ((αp : ℂ) * Complex.I)‖ := by
          rw [← hw₀_eq]; simp only [ζ]; ring_nf
      _ ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((αp : ℂ) * Complex.I)‖ +
            ‖(1 - ((r₀ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ)) * Complex.exp ((αp : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ |φ - αp| + (r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1) := by
          have hterm2 : ‖(1 - ((r₀ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ)) *
              Complex.exp ((αp : ℂ) * Complex.I)‖ = r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1 := by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
            have : (1 : ℂ) - ((r₀ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) =
                ((1 - r₀ ^ ((1 : ℝ) / (p : ℝ)) : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
            ring
          rw [hterm2]
          linarith [norm_exp_I_sub_le φ αp]
      _ ≤ (r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1) + Real.pi / (p : ℝ) := by linarith

lemma hasDerivAt_T_contraction
    {s p : ℕ} (hs3 : 3 ≤ s) (hp1 : 1 ≤ p)
    {c u₁ ζ u : ℂ} {D_poly B_poly : Polynomial ℂ} {r₀ c₀ M_D M_B : ℝ}
    (hr₀_pos : 0 < r₀) (hc₀_pos : 0 < c₀) (hM_D_nn : 0 ≤ M_D) (hM_B_nn : 0 ≤ M_B)
    (hu₁_ne : u₁ ≠ 0) (hf'_u₁_ne : fRatDeriv s u₁ ≠ 0) (hζ_le : ‖ζ‖ ≤ r₀)
    (hu_norm : 4 ≤ ‖u‖) (hu_ratio : ‖u / u₁ - 1‖ ≤ 1 / 2)
    (hu_f' : ‖fRatDeriv s u - fRatDeriv s u₁‖ ≤ ‖fRatDeriv s u₁‖ / 4)
    (hD_ge : c₀ ≤ ‖D_poly.eval u‖) (hB_ge : 2 ≤ ‖B_poly.eval u‖)
    (hD'_le : ‖D_poly.derivative.eval u‖ ≤ M_D) (hB'_le : ‖B_poly.derivative.eval u‖ ≤ M_B)
    (hp_corr : ‖c‖ / (c₀ * 2 ^ p) ≤ 1 / 2)
    (hp_L' : 4 * r₀ * (1 / (4 * (p : ℝ)) + 2 * (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2)) ≤
      ‖fRatDeriv s u₁‖ / 4) :
    ∃ T' : ℂ,
      HasDerivAt
        (fun z => z - (fRat s z - ζ * Complex.exp ((Complex.log (z / u₁) +
          Complex.log (1 - c / (D_poly.eval z * (B_poly.eval z) ^ p))) / (p : ℂ))) / fRatDeriv s u₁)
        T' u ∧
      ‖T'‖ ≤ 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hf'_u₁_pos : 0 < ‖fRatDeriv s u₁‖ := norm_pos_iff.mpr hf'_u₁_ne
  let corr : ℂ → ℂ := fun z => c / (D_poly.eval z * (B_poly.eval z) ^ p)
  let L : ℂ → ℂ := fun z => (Complex.log (z / u₁) + Complex.log (1 - corr z)) / (p : ℂ)
  let Φ : ℂ → ℂ := fun z => ζ * Complex.exp (L z)
  have hD_ne : D_poly.eval u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hB_ne : B_poly.eval u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hg_ne : D_poly.eval u * (B_poly.eval u) ^ p ≠ 0 := mul_ne_zero hD_ne (pow_ne_zero p hB_ne)
  have hcorr_le : ‖corr u‖ ≤ ‖c‖ / (c₀ * 2 ^ p) := by
    unfold corr
    rw [norm_div, norm_mul, norm_pow]
    have hBp : (2 : ℝ) ^ p ≤ ‖B_poly.eval u‖ ^ p := pow_le_pow_left₀ (by norm_num) hB_ge p
    exact div_le_div_of_nonneg_left (norm_nonneg c) (by positivity)
      (mul_le_mul hD_ge hBp (by positivity) (by linarith))
  have hcorr_half : ‖(1 - corr u) - 1‖ ≤ 1 / 2 := by
    simpa [sub_sub_cancel_left, norm_neg] using hcorr_le.trans hp_corr
  have hD_hd : HasDerivAt (fun z => D_poly.eval z) (D_poly.derivative.eval u) u := D_poly.hasDerivAt u
  have hB_hd : HasDerivAt (fun z => B_poly.eval z) (B_poly.derivative.eval u) u := B_poly.hasDerivAt u
  have hBp_hd : HasDerivAt (fun z => (B_poly.eval z) ^ p)
      ((p : ℂ) * (B_poly.eval u) ^ (p - 1) * B_poly.derivative.eval u) u :=
    (hB_hd.pow p).congr_deriv (by ring)
  have hg_hd : HasDerivAt (fun z => D_poly.eval z * (B_poly.eval z) ^ p)
      (D_poly.derivative.eval u * (B_poly.eval u) ^ p +
       D_poly.eval u * ((p : ℂ) * (B_poly.eval u) ^ (p - 1) * B_poly.derivative.eval u)) u :=
    hD_hd.mul hBp_hd
  let corr' : ℂ := -corr u * (D_poly.derivative.eval u / D_poly.eval u +
      (p : ℂ) * (B_poly.derivative.eval u / B_poly.eval u))
  have hcorr_hd : HasDerivAt corr corr' u := by
    refine ((hasDerivAt_const u c).div hg_hd hg_ne).congr_deriv ?_
    simp only [corr', corr]
    have hBp : (B_poly.eval u) ^ p = (B_poly.eval u) ^ (p - 1) * B_poly.eval u := by
      conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ]
    rw [hBp]
    field_simp [hD_ne, hB_ne, pow_ne_zero (p - 1) hB_ne]
    ring
  have hratio_slit := slitPlane_of_norm_sub_one_le hu_ratio
  have h1corr_slit := slitPlane_of_norm_sub_one_le hcorr_half
  have hlog1_hd : HasDerivAt (fun z => Complex.log (z / u₁)) (u⁻¹) u := by
    have h1 : HasDerivAt (fun z => z / u₁) (1 / u₁) u := (hasDerivAt_id u).div_const u₁
    refine ((Complex.hasDerivAt_log hratio_slit.1).comp u h1).congr_deriv ?_
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    field_simp [hu_ne, hu₁_ne]
  have hlog2_hd : HasDerivAt (fun z => Complex.log (1 - corr z)) (-corr' / (1 - corr u)) u := by
    have h1 : HasDerivAt (fun z => 1 - corr z) (-corr') u :=
      ((hasDerivAt_const u (1 : ℂ)).sub hcorr_hd).congr_deriv (zero_sub _)
    refine ((Complex.hasDerivAt_log h1corr_slit.1).comp u h1).congr_deriv ?_
    ring
  let L' : ℂ := (u⁻¹ + (-corr' / (1 - corr u))) / (p : ℂ)
  have hL_hd : HasDerivAt L L' u := (hlog1_hd.add hlog2_hd).div_const (p : ℂ)
  have hΦ_hd : HasDerivAt Φ (Φ u * L') u := by
    refine (hL_hd.cexp.const_mul ζ).congr_deriv ?_
    simp only [Φ]; ring
  have hf_hd : HasDerivAt (fRat s) (fRatDeriv s u) u :=
    hasDerivAt_fRat (by omega) (fRat_denom_and_deriv_ne_zero hs3 hu_norm).1
  let T' : ℂ := 1 - (fRatDeriv s u - Φ u * L') / fRatDeriv s u₁
  have hT_hd : HasDerivAt (fun z => z - (fRat s z - Φ z) / fRatDeriv s u₁) T' u :=
    (hasDerivAt_id u).sub ((hf_hd.sub hΦ_hd).div_const (fRatDeriv s u₁))
  refine ⟨T', hT_hd, ?_⟩
  have hΦ_norm : ‖Φ u‖ ≤ 4 * r₀ := by
    have hL_re : (L u).re ≤ 2 * Real.log 2 := by
      have hre : (L u).re = (Real.log ‖u / u₁‖ + Real.log ‖1 - corr u‖) / (p : ℝ) := by
        unfold L
        have hdiv : ∀ z : ℂ, (z / (p : ℂ)).re = z.re / (p : ℝ) := fun z => by
          rw [show (p : ℂ) = ((p : ℝ) : ℂ) from by norm_cast, Complex.div_ofReal_re]
        rw [hdiv, add_re, Complex.log_re, Complex.log_re]
      rw [hre]
      have hl1 : Real.log ‖u / u₁‖ ≤ Real.log 2 :=
        Real.log_le_log (by linarith [hratio_slit.2.2.1]) hratio_slit.2.2.2.1
      have hl2 : Real.log ‖1 - corr u‖ ≤ Real.log 2 :=
        Real.log_le_log (by linarith [h1corr_slit.2.2.1]) h1corr_slit.2.2.2.1
      have hsum_le : Real.log ‖u / u₁‖ + Real.log ‖1 - corr u‖ ≤ 2 * Real.log 2 := by linarith
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      calc (Real.log ‖u / u₁‖ + Real.log ‖1 - corr u‖) / (p : ℝ)
          ≤ (2 * Real.log 2) / (p : ℝ) := div_le_div_of_nonneg_right hsum_le hp_pos.le
        _ ≤ (2 * Real.log 2) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one (by exact_mod_cast hp1)
        _ = 2 * Real.log 2 := div_one _
    have hexp_le : ‖Complex.exp (L u)‖ ≤ 4 := by
      rw [Complex.norm_exp]
      calc Real.exp (L u).re ≤ Real.exp (2 * Real.log 2) := Real.exp_le_exp.mpr hL_re
        _ = Real.exp (Real.log (2 ^ 2)) := by rw [Real.log_pow]; ring_nf
        _ = 4 := by rw [Real.exp_log (by norm_num)]; norm_num
    calc ‖Φ u‖ = ‖ζ‖ * ‖Complex.exp (L u)‖ := norm_mul _ _
      _ ≤ r₀ * 4 := mul_le_mul hζ_le hexp_le (norm_nonneg _) hr₀_pos.le
      _ = 4 * r₀ := by ring
  have hcorr'_norm : ‖corr'‖ ≤ (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + (p : ℝ) * (M_B / 2)) := by
    unfold corr'
    rw [norm_mul, norm_neg]
    have h1 : ‖D_poly.derivative.eval u / D_poly.eval u +
        (p : ℂ) * (B_poly.derivative.eval u / B_poly.eval u)‖ ≤
        M_D / c₀ + (p : ℝ) * (M_B / 2) := by
      calc ‖D_poly.derivative.eval u / D_poly.eval u +
            (p : ℂ) * (B_poly.derivative.eval u / B_poly.eval u)‖
          ≤ ‖D_poly.derivative.eval u / D_poly.eval u‖ +
            ‖(p : ℂ) * (B_poly.derivative.eval u / B_poly.eval u)‖ := norm_add_le _ _
        _ = ‖D_poly.derivative.eval u‖ / ‖D_poly.eval u‖ +
            (p : ℝ) * (‖B_poly.derivative.eval u‖ / ‖B_poly.eval u‖) := by simp
        _ ≤ M_D / c₀ + (p : ℝ) * (M_B / 2) := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hp_pos.le)
              · exact div_le_div₀ hM_D_nn hD'_le hc₀_pos hD_ge
              · exact div_le_div₀ hM_B_nn hB'_le (by norm_num) hB_ge
    exact mul_le_mul hcorr_le h1 (norm_nonneg _) (by positivity)
  have hL'_norm : ‖L'‖ ≤ 1 / (4 * (p : ℝ)) + 2 * (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2) := by
    unfold L'
    rw [norm_div, Complex.norm_natCast]
    have hinv : ‖u⁻¹‖ ≤ 1 / 4 := by
      rw [norm_inv, one_div]
      exact inv_anti₀ (by norm_num) hu_norm
    have hterm2 : ‖-corr' / (1 - corr u)‖ ≤ 2 * ‖corr'‖ := by
      rw [norm_div, norm_neg, div_le_iff₀ (by linarith [h1corr_slit.2.2.1])]
      have := h1corr_slit.2.2.1
      nlinarith [norm_nonneg corr']
    have hnum : ‖u⁻¹ + (-corr' / (1 - corr u))‖ ≤ 1 / 4 + 2 * ‖corr'‖ :=
      (norm_add_le _ _).trans (add_le_add hinv hterm2)
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have hdiv_step : (M_D / c₀ + (p : ℝ) * (M_B / 2)) / (p : ℝ) ≤ M_D / c₀ + M_B / 2 := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hp_pos)]
      have : M_D / c₀ / (p : ℝ) ≤ M_D / c₀ / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hp_ge1
      linarith
    have hcorr'_div : ‖corr'‖ / (p : ℝ) ≤ (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2) := by
      calc ‖corr'‖ / (p : ℝ)
          ≤ ((‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + (p : ℝ) * (M_B / 2))) / (p : ℝ) :=
            div_le_div_of_nonneg_right hcorr'_norm hp_pos.le
        _ = (‖c‖ / (c₀ * 2 ^ p)) * ((M_D / c₀ + (p : ℝ) * (M_B / 2)) / (p : ℝ)) := by
            rw [mul_div_assoc]
        _ ≤ (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2) :=
            mul_le_mul_of_nonneg_left hdiv_step (by positivity)
    calc ‖u⁻¹ + (-corr' / (1 - corr u))‖ / (p : ℝ)
        ≤ (1 / 4 + 2 * ‖corr'‖) / (p : ℝ) := div_le_div_of_nonneg_right hnum hp_pos.le
      _ = 1 / (4 * (p : ℝ)) + 2 * (‖corr'‖ / (p : ℝ)) := by ring
      _ ≤ 1 / (4 * (p : ℝ)) + 2 * (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2) := by
          linarith
  have hΦ'_norm : ‖Φ u * L'‖ ≤ ‖fRatDeriv s u₁‖ / 4 := by
    calc ‖Φ u * L'‖ = ‖Φ u‖ * ‖L'‖ := norm_mul _ _
      _ ≤ (4 * r₀) * (1 / (4 * (p : ℝ)) + 2 * (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2)) :=
          mul_le_mul hΦ_norm hL'_norm (norm_nonneg _) (by positivity)
      _ ≤ ‖fRatDeriv s u₁‖ / 4 := hp_L'
  have hT'_eq : T' = ((fRatDeriv s u₁ - fRatDeriv s u) + Φ u * L') / fRatDeriv s u₁ := by
    simp only [T']; field_simp [hf'_u₁_ne]; ring
  rw [hT'_eq, norm_div, div_le_iff₀ hf'_u₁_pos]
  calc ‖(fRatDeriv s u₁ - fRatDeriv s u) + Φ u * L'‖
      ≤ ‖fRatDeriv s u₁ - fRatDeriv s u‖ + ‖Φ u * L'‖ := norm_add_le _ _
    _ = ‖fRatDeriv s u - fRatDeriv s u₁‖ + ‖Φ u * L'‖ := by rw [norm_sub_rev]
    _ ≤ ‖fRatDeriv s u₁‖ / 4 + ‖fRatDeriv s u₁‖ / 4 := add_le_add hu_f' hΦ'_norm
    _ = 1 / 2 * ‖fRatDeriv s u₁‖ := by ring

lemma banach_fixed_point_on_closedBall {u₁ : ℂ} {δ : ℝ} (hδ : 0 < δ) {T : ℂ → ℂ}
    (hT_lip : ∀ x ∈ Metric.closedBall u₁ δ, ∀ y ∈ Metric.closedBall u₁ δ,
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖)
    (hT_u₁ : ‖T u₁ - u₁‖ ≤ δ / 2) :
    ∃ u ∈ Metric.closedBall u₁ δ, T u = u := by
  let K : Set ℂ := Metric.closedBall u₁ δ
  have hT_maps : ∀ u ∈ K, T u ∈ K := by
    intro u hu
    have hu' : ‖u - u₁‖ ≤ δ := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖T u - u₁‖ = ‖(T u - T u₁) + (T u₁ - u₁)‖ := by ring_nf
      _ ≤ ‖T u - T u₁‖ + ‖T u₁ - u₁‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖u - u₁‖ + δ / 2 :=
          add_le_add (hT_lip u hu u₁ (Metric.mem_closedBall_self hδ.le)) hT_u₁
      _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := by linarith
      _ = δ := by ring
  let TK : K → K := fun x => ⟨T x.1, hT_maps x.1 x.2⟩
  have : CompleteSpace K := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty K := ⟨⟨u₁, Metric.mem_closedBall_self hδ.le⟩⟩
  have hC : ContractingWith (1 / 2 : ℝ≥0) TK := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simpa [TK, Subtype.dist_eq, dist_eq_norm] using hT_lip x.1 x.2 y.1 y.2
  let u_fix : K := ContractingWith.fixedPoint TK hC
  exact ⟨u_fix.1, u_fix.2, congrArg Subtype.val hC.fixedPoint_isFixedPt⟩

/-! ### Main density theorem -/

lemma main_proof : ∀ c z₀ : ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (P : Polynomial ℂ),
      OMA.S_mo_167928.IsChromaticPoly G P ∧ ∃ w : ℂ, ‖w - z₀‖ < ε ∧ P.eval w = c := by
  intro c z₀ ε hε
  -- Step 1: Shrink ball away from ℝ
  rcases shrink_away_from_real z₀ hε with ⟨z₀', ε', hε', hball_sub, hball_im⟩
  -- Step 2: Choose m : ℕ so r₀ := ‖(m + 1 : ℂ) - z₀'‖ ≥ 5
  let m : ℕ := Nat.ceil (‖z₀'‖ + 5)
  let u₀ : ℂ := ((m + 1 : ℕ) : ℂ) - z₀'
  set r₀ : ℝ := ‖u₀‖
  have hr₀ : 5 ≤ r₀ := by
    have h1 : ‖((m + 1 : ℕ) : ℂ)‖ - ‖z₀'‖ ≤ ‖u₀‖ := norm_sub_norm_le _ _
    have hm : ‖z₀'‖ + 5 ≤ (m : ℝ) := Nat.le_ceil _
    have h2 : ‖((m + 1 : ℕ) : ℂ)‖ = (m : ℝ) + 1 := by
      rw [Complex.norm_natCast]; push_cast; ring
    linarith
  have hr₀_pos : 0 < r₀ := by linarith
  -- Step 3: Choose t ≥ 1 (s = t + 2 ≥ 3) and find u₁ with ‖u₁‖ = r₀, ‖u₁ - u₀‖ < ε'/2, ‖f(u₁)‖ = 1
  let t : ℕ := Nat.ceil (2 * Real.pi * r₀ / ε') + 1
  have ht1 : 1 ≤ t := Nat.le_add_left 1 _
  set s : ℕ := t + 2
  have hs3 : 3 ≤ s := by omega
  have hpi_lt : Real.pi * r₀ / ((s : ℝ) - 1) < ε' / 2 := by
    have ht_ge : 2 * Real.pi * r₀ / ε' ≤ (Nat.ceil (2 * Real.pi * r₀ / ε') : ℝ) := Nat.le_ceil _
    have hs1 : (s : ℝ) - 1 = (Nat.ceil (2 * Real.pi * r₀ / ε') : ℝ) + 2 := by
      simp only [s, t]; push_cast; ring
    have hpos : (0 : ℝ) < (s : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * Real.pi * r₀ / ε'))]
    rw [div_lt_iff₀ hpos]
    have h1 : 2 * Real.pi * r₀ ≤ (Nat.ceil (2 * Real.pi * r₀ / ε') : ℝ) * ε' :=
      (div_le_iff₀ hε').mp ht_ge
    nlinarith
  rcases exists_unit_fRat_on_circle hr₀ hs3 hpi_lt with ⟨θ₁, hu₁_close, hf_u₁_norm⟩
  set u₁ : ℂ := (r₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
  have hu₁_norm : ‖u₁‖ = r₀ := by
    simp [u₁, abs_of_pos hr₀_pos, Complex.norm_exp_ofReal_mul_I]
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hf'_u₁_ne : fRatDeriv s u₁ ≠ 0 := (fRat_denom_and_deriv_ne_zero hs3 (by linarith)).2
  have hf'_u₁_pos : 0 < ‖fRatDeriv s u₁‖ := norm_pos_iff.mpr hf'_u₁_ne
  -- Step 4: Choose δ > 0 so f' varies by ≤ ‖f'(u₁)‖ / 4 on closedBall u₁ δ
  have hf'_cont : ContinuousAt (fRatDeriv s) u₁ := by
    unfold fRatDeriv
    refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 (fRat_denom_and_deriv_ne_zero hs3 (by linarith)).1)
    · fun_prop
    · fun_prop
  rcases Metric.continuousAt_iff.mp hf'_cont (‖fRatDeriv s u₁‖ / 4) (by positivity) with
    ⟨δ₁, hδ₁_pos, hδ₁⟩
  let δ : ℝ := min (min (ε' / 2) 1) (δ₁ / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_eps : δ ≤ ε' / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_δ₁ : δ < δ₁ := (min_le_right _ _).trans_lt (by linarith)
  let K : Set ℂ := Metric.closedBall u₁ δ
  -- Properties on K
  have hK_im : ∀ u ∈ K, (((m + 1 : ℕ) : ℂ) - u).im ≠ 0 := by
    intro u hu
    have hu_in : ((m + 1 : ℕ) : ℂ) - u ∈ Metric.closedBall z₀' ε' := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      have heq : ((m + 1 : ℕ) : ℂ) - u - z₀' = -(u - u₀) := by simp only [u₀]; ring
      rw [heq, norm_neg]
      calc ‖u - u₀‖ = ‖(u - u₁) + (u₁ - u₀)‖ := by ring_nf
        _ ≤ ‖u - u₁‖ + ‖u₁ - u₀‖ := norm_add_le _ _
        _ ≤ δ + ε' / 2 := by linarith
        _ ≤ ε' := by linarith
    exact hball_im _ hu_in
  have hK_ball : ∀ u ∈ K, ‖(((m + 1 : ℕ) : ℂ) - u) - z₀‖ < ε := by
    intro u hu
    have hu_in : ((m + 1 : ℕ) : ℂ) - u ∈ Metric.closedBall z₀' ε' := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      have heq : ((m + 1 : ℕ) : ℂ) - u - z₀' = -(u - u₀) := by simp only [u₀]; ring
      rw [heq, norm_neg]
      calc ‖u - u₀‖ = ‖(u - u₁) + (u₁ - u₀)‖ := by ring_nf
        _ ≤ ‖u - u₁‖ + ‖u₁ - u₀‖ := norm_add_le _ _
        _ ≤ δ + ε' / 2 := by linarith
        _ ≤ ε' := by linarith
    exact hball_sub _ hu_in
  have hK_norm : ∀ u ∈ K, 4 ≤ ‖u‖ := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h1 : ‖u₁‖ - ‖u - u₁‖ ≤ ‖u‖ := by
      have := norm_sub_norm_le u₁ (u₁ - u)
      rw [sub_sub_cancel, norm_sub_rev] at this
      exact this
    linarith
  have hK_ratio : ∀ u ∈ K, ‖u / u₁ - 1‖ ≤ 1 / 2 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h1 : u / u₁ - 1 = (u - u₁) / u₁ := by field_simp [hu₁_ne]
    rw [h1, norm_div, hu₁_norm]
    rw [div_le_iff₀ hr₀_pos]
    linarith
  have hK_f' : ∀ u ∈ K, ‖fRatDeriv s u - fRatDeriv s u₁‖ ≤ ‖fRatDeriv s u₁‖ / 4 := by
    intro u hu
    rw [Metric.mem_closedBall] at hu
    exact le_of_lt (by simpa [dist_eq_norm] using hδ₁ (hu.trans_lt hδ_lt_δ₁))
  -- Step 5: Polynomials D_poly and B_poly and compact bounds on K
  let Qm : Polynomial ℂ := ∏ j ∈ Finset.range m, (X - C (j : ℂ))
  let D_poly : Polynomial ℂ := (Qm.comp (C ((m + 1 : ℕ) : ℂ) - X)) * (1 - X) * (-X)
  let B_poly : Polynomial ℂ := (polyB t).comp (1 - X)
  have hD_eval : ∀ u : ℂ, D_poly.eval u =
      Qm.eval (((m + 1 : ℕ) : ℂ) - u) * (1 - u) * (-u) := by
    intro u; simp [D_poly]
  have hB_eval : ∀ u : ℂ, B_poly.eval u = (polyB t).eval (1 - u) := by
    intro u; simp [B_poly]
  have hK_D_ne : ∀ u ∈ K, D_poly.eval u ≠ 0 := by
    intro u hu
    rw [hD_eval]
    have him := hK_im u hu
    have hQm_ne : Qm.eval (((m + 1 : ℕ) : ℂ) - u) ≠ 0 := by
      simp only [Qm, eval_prod, eval_sub, eval_X, eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      have := congrArg Complex.im h0
      simp at this
      exact him (by simpa using this)
    have h1u_ne : (1 : ℂ) - u ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp at this
      exact him (by simpa using this)
    have hu_ne : -u ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0
      simp at this
      exact him (by simpa using this)
    exact mul_ne_zero (mul_ne_zero hQm_ne h1u_ne) hu_ne
  have hK_compact : IsCompact K := isCompact_closedBall u₁ δ
  have hK_nonempty : K.Nonempty := ⟨u₁, Metric.mem_closedBall_self hδ_pos.le⟩
  rcases hK_compact.exists_isMinOn hK_nonempty
      (D_poly.continuous.norm.continuousOn) with ⟨u_min, hu_min_mem, hu_min⟩
  set c₀ : ℝ := ‖D_poly.eval u_min‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr (hK_D_ne u_min hu_min_mem)
  have hK_D_ge : ∀ u ∈ K, c₀ ≤ ‖D_poly.eval u‖ := fun u hu => hu_min hu
  rcases hK_compact.exists_isMaxOn hK_nonempty
      (D_poly.derivative.continuous.norm.continuousOn) with ⟨u_maxD, _, hu_maxD⟩
  set M_D : ℝ := ‖D_poly.derivative.eval u_maxD‖
  have hM_D_nn : 0 ≤ M_D := norm_nonneg _
  have hK_D'_le : ∀ u ∈ K, ‖D_poly.derivative.eval u‖ ≤ M_D := fun u hu => hu_maxD hu
  rcases hK_compact.exists_isMaxOn hK_nonempty
      (B_poly.derivative.continuous.norm.continuousOn) with ⟨u_maxB, _, hu_maxB⟩
  set M_B : ℝ := ‖B_poly.derivative.eval u_maxB‖
  have hM_B_nn : 0 ≤ M_B := norm_nonneg _
  have hK_B'_le : ∀ u ∈ K, ‖B_poly.derivative.eval u‖ ≤ M_B := fun u hu => hu_maxB hu
  -- Step 6: Choose p : ℕ large enough using Tendsto atTop
  have htend_inv : Tendsto (fun p : ℕ => (1 : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htend_pow : Tendsto (fun p : ℕ => ((1 / 2 : ℝ) ^ p)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htend_corr : Tendsto (fun p : ℕ => ‖c‖ / (c₀ * 2 ^ p)) atTop (𝓝 0) := by
    have hEq : (fun p : ℕ => ‖c‖ / (c₀ * 2 ^ p)) = fun p : ℕ => (‖c‖ / c₀) * (1 / 2 : ℝ) ^ p := by
      ext p; rw [one_div, inv_pow]; ring
    rw [hEq]
    simpa using htend_pow.const_mul (‖c‖ / c₀)
  have htend_L' : Tendsto (fun p : ℕ =>
      4 * r₀ * (1 / (4 * (p : ℝ)) + 2 * (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun p : ℕ => 1 / (4 * (p : ℝ))) atTop (𝓝 0) := by
      have hEq : (fun p : ℕ => 1 / (4 * (p : ℝ))) = fun p : ℕ => (1 / 4 : ℝ) * (1 / (p : ℝ)) := by
        ext p; ring
      rw [hEq]; simpa using htend_inv.const_mul (1 / 4 : ℝ)
    have h2 : Tendsto (fun p : ℕ => 2 * (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2))
        atTop (𝓝 0) := by
      simpa using (htend_corr.const_mul 2).mul_const (M_D / c₀ + M_B / 2)
    simpa using (h1.add h2).const_mul (4 * r₀)
  have htend_rpow : Tendsto (fun p : ℕ => r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => r₀ ^ x) 0 :=
      (Real.continuousAt_const_rpow (ne_of_gt hr₀_pos))
    have hlim : Tendsto (fun p : ℕ => r₀ ^ ((1 : ℝ) / (p : ℝ))) atTop (𝓝 (r₀ ^ (0 : ℝ))) :=
      hcont.tendsto.comp htend_inv
    simpa [Real.rpow_zero] using hlim.sub_const 1
  have htend_init : Tendsto (fun p : ℕ =>
      (r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1) + Real.pi / (p : ℝ) +
      r₀ * (Real.exp 1 * ((Real.log 2 + Real.pi) / (p : ℝ)))) atTop (𝓝 0) := by
    have hpi : Tendsto (fun p : ℕ => Real.pi / (p : ℝ)) atTop (𝓝 0) := by
      have hEq : (fun p : ℕ => Real.pi / (p : ℝ)) = fun p : ℕ => Real.pi * (1 / (p : ℝ)) := by
        ext p; ring
      rw [hEq]; simpa using htend_inv.const_mul Real.pi
    have hlog : Tendsto (fun p : ℕ => (Real.log 2 + Real.pi) / (p : ℝ)) atTop (𝓝 0) := by
      have hEq : (fun p : ℕ => (Real.log 2 + Real.pi) / (p : ℝ)) =
          fun p : ℕ => (Real.log 2 + Real.pi) * (1 / (p : ℝ)) := by ext p; ring
      rw [hEq]; simpa using htend_inv.const_mul (Real.log 2 + Real.pi)
    simpa using (htend_rpow.add hpi).add ((hlog.const_mul (Real.exp 1)).const_mul r₀)
  have hev0 : ∀ᶠ p : ℕ in atTop, 1 ≤ p := eventually_ge_atTop 1
  have hev1 : ∀ᶠ p : ℕ in atTop, ‖c‖ / (c₀ * 2 ^ p) ≤ 1 / 2 :=
    (htend_corr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => le_of_lt h
  have hev2 : ∀ᶠ p : ℕ in atTop,
      4 * r₀ * (1 / (4 * (p : ℝ)) + 2 * (‖c‖ / (c₀ * 2 ^ p)) * (M_D / c₀ + M_B / 2)) ≤
        ‖fRatDeriv s u₁‖ / 4 :=
    (htend_L'.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ‖fRatDeriv s u₁‖ / 4))).mono
      fun _ h => le_of_lt h
  have hev3 : ∀ᶠ p : ℕ in atTop,
      (r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1) + Real.pi / (p : ℝ) +
      r₀ * (Real.exp 1 * ((Real.log 2 + Real.pi) / (p : ℝ))) ≤
        (δ / 2) * ‖fRatDeriv s u₁‖ :=
    (htend_init.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (δ / 2) * ‖fRatDeriv s u₁‖))).mono
      fun _ h => le_of_lt h
  have hev4 : ∀ᶠ p : ℕ in atTop, (Real.log 2 + Real.pi) / (p : ℝ) ≤ 1 := by
    have hlog : Tendsto (fun p : ℕ => (Real.log 2 + Real.pi) / (p : ℝ)) atTop (𝓝 0) := by
      have hEq : (fun p : ℕ => (Real.log 2 + Real.pi) / (p : ℝ)) =
          fun p : ℕ => (Real.log 2 + Real.pi) * (1 / (p : ℝ)) := by ext p; ring
      rw [hEq]; simpa using htend_inv.const_mul (Real.log 2 + Real.pi)
    exact (hlog.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => le_of_lt h
  rcases (hev0.and (hev1.and (hev2.and (hev3.and hev4)))).exists with
    ⟨p, hp1, hp_corr, hp_L', hp_init, hp_log1⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  -- Step 7: Pick ζ with ζ ^ p = u₁ and ζ close to fRat s u₁
  rcases exists_zeta_root (by linarith : 1 ≤ r₀) θ₁ hf_u₁_norm hp1 with
    ⟨ζ, hζ_pow, hζ_le_r₀, hζ_close⟩
  -- Step 8: Define corr, L, Φ, T and prove contraction on K
  let corr : ℂ → ℂ := fun u => c / (D_poly.eval u * (B_poly.eval u) ^ p)
  let L : ℂ → ℂ := fun u => (Complex.log (u / u₁) + Complex.log (1 - corr u)) / (p : ℂ)
  let Φ : ℂ → ℂ := fun u => ζ * Complex.exp (L u)
  let T : ℂ → ℂ := fun u => u - (fRat s u - Φ u) / fRatDeriv s u₁
  have hK_B_ge : ∀ u ∈ K, 2 ≤ ‖B_poly.eval u‖ := fun u hu => by
    rw [hB_eval]; exact norm_polyB_ge_two ht1 (hK_norm u hu)
  have hK_corr_le : ∀ u ∈ K, ‖corr u‖ ≤ ‖c‖ / (c₀ * 2 ^ p) := by
    intro u hu
    unfold corr
    rw [norm_div, norm_mul, norm_pow]
    have hD_ge := hK_D_ge u hu
    have hB_ge : (2 : ℝ) ^ p ≤ ‖B_poly.eval u‖ ^ p := pow_le_pow_left₀ (by norm_num) (hK_B_ge u hu) p
    exact div_le_div_of_nonneg_left (norm_nonneg c) (by positivity)
      (mul_le_mul hD_ge hB_ge (by positivity) (by linarith))
  have hK_corr_half : ∀ u ∈ K, ‖(1 - corr u) - 1‖ ≤ 1 / 2 := fun u hu => by
    simpa [sub_sub_cancel_left, norm_neg] using (hK_corr_le u hu).trans hp_corr
  have hK_T_deriv : ∀ u ∈ K, ∃ T' : ℂ, HasDerivAt T T' u ∧ ‖T'‖ ≤ 1 / 2 := fun u hu =>
    hasDerivAt_T_contraction hs3 hp1 hr₀_pos hc₀_pos hM_D_nn hM_B_nn hu₁_ne hf'_u₁_ne hζ_le_r₀
      (hK_norm u hu) (hK_ratio u hu) (hK_f' u hu) (hK_D_ge u hu) (hK_B_ge u hu)
      (hK_D'_le u hu) (hK_B'_le u hu) hp_corr hp_L'
  -- Step 9: Lipschitz bound on K and initial displacement bound ‖T u₁ - u₁‖ ≤ δ / 2
  have hT_lip : ∀ x ∈ K, ∀ y ∈ K, ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    classical
    have hex : ∀ z : ℂ, ∃ d : ℂ, (z ∈ K → HasDerivAt T d z ∧ ‖d‖ ≤ 1 / 2) := fun z =>
      if hz : z ∈ K then let ⟨d, hd⟩ := hK_T_deriv z hz; ⟨d, fun _ => hd⟩
      else ⟨0, fun h => absurd h hz⟩
    choose f' hf' using hex
    intro x hx y hy
    have hconv : Convex ℝ K := convex_closedBall u₁ δ
    exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hf' z hz).1.hasDerivWithinAt) (fun z hz => (hf' z hz).2) hy hx
  have hT_u₁ : ‖T u₁ - u₁‖ ≤ δ / 2 := by
    have hu₁_K : u₁ ∈ K := Metric.mem_closedBall_self hδ_pos.le
    have heq : T u₁ - u₁ = -((fRat s u₁ - Φ u₁) / fRatDeriv s u₁) := by simp [T]
    rw [heq, norm_neg, norm_div, div_le_iff₀ hf'_u₁_pos]
    have hL_u₁ : L u₁ = Complex.log (1 - corr u₁) / (p : ℂ) := by
      simp [L, div_self hu₁_ne]
    have hL_u₁_norm : ‖L u₁‖ ≤ (Real.log 2 + Real.pi) / (p : ℝ) := by
      rw [hL_u₁, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (slitPlane_of_norm_sub_one_le (hK_corr_half u₁ hu₁_K)).2.2.2.2 hp_pos.le
    have hexp_diff : ‖1 - Complex.exp (L u₁)‖ ≤ Real.exp 1 * ((Real.log 2 + Real.pi) / (p : ℝ)) := by
      rw [norm_sub_rev]
      exact (norm_exp_sub_one_le_of_norm_le_one (hL_u₁_norm.trans hp_log1)).trans
        (mul_le_mul_of_nonneg_left hL_u₁_norm (Real.exp_pos 1).le)
    calc ‖fRat s u₁ - Φ u₁‖
        = ‖(fRat s u₁ - ζ) + ζ * (1 - Complex.exp (L u₁))‖ := by simp only [Φ]; ring_nf
      _ ≤ ‖fRat s u₁ - ζ‖ + ‖ζ * (1 - Complex.exp (L u₁))‖ := norm_add_le _ _
      _ = ‖fRat s u₁ - ζ‖ + ‖ζ‖ * ‖1 - Complex.exp (L u₁)‖ := by rw [norm_mul]
      _ ≤ ((r₀ ^ ((1 : ℝ) / (p : ℝ)) - 1) + Real.pi / (p : ℝ)) +
            r₀ * (Real.exp 1 * ((Real.log 2 + Real.pi) / (p : ℝ))) :=
          add_le_add hζ_close (mul_le_mul hζ_le_r₀ hexp_diff (norm_nonneg _) hr₀_pos.le)
      _ ≤ (δ / 2) * ‖fRatDeriv s u₁‖ := hp_init
  -- Step 10: Apply Banach Fixed Point Theorem on K
  rcases banach_fixed_point_on_closedBall hδ_pos hT_lip hT_u₁ with ⟨u, hu_K, hfix_eq⟩
  -- Step 11: Deduce fRat s u = Φ u, raise to p-th power, and conclude P.eval (m + 1 - u) = c
  have hf_eq_Φ : fRat s u = Φ u := by
    have h0 : (fRat s u - Φ u) / fRatDeriv s u₁ = 0 := by
      have : u - (fRat s u - Φ u) / fRatDeriv s u₁ = u := hfix_eq
      linear_combination -this
    rw [div_eq_zero_iff] at h0
    exact sub_eq_zero.mp (h0.resolve_right hf'_u₁_ne)
  have hfp_eq : (fRat s u) ^ p = u * (1 - corr u) := by
    rw [hf_eq_Φ]
    simp only [Φ, L, mul_pow, ← Complex.exp_nat_mul]
    rw [hζ_pow, show (r₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) = u₁ from rfl,
      mul_div_cancel₀ _ hp_ne, Complex.exp_add]
    have h1 := slitPlane_of_norm_sub_one_le (hK_ratio u hu_K)
    have h2 := slitPlane_of_norm_sub_one_le (hK_corr_half u hu_K)
    rw [Complex.exp_log h1.2.1, Complex.exp_log h2.2.1]
    field_simp [hu₁_ne]
  -- Step 12: Connect to the chromatic polynomial of thetaGraph t p + K_m
  let P_theta : Polynomial ℂ := X * polyA t ^ p + X * (X - 1) * polyB t ^ p
  rcases exists_joinClique (thetaGraph t p) P_theta (card_thetaGraph_coloring t p) m with
    ⟨n, G, hG⟩
  refine ⟨n, G, Qm * P_theta.comp (X - C (m : ℂ)), hG, ((m + 1 : ℕ) : ℂ) - u, hK_ball u hu_K, ?_⟩
  set w : ℂ := ((m + 1 : ℕ) : ℂ) - u
  have hw_sub : w - (m : ℂ) = 1 - u := by simp only [w]; push_cast; ring
  have hw_sub1 : (1 - u) - 1 = -u := by ring
  have h1u_ne : (1 : ℂ) - u ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
    exact hK_im u hu_K (by simpa [w] using this)
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith [hK_norm u hu_K])
  have hB_ne : (polyB t).eval (1 - u) ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [norm_polyB_ge_two ht1 (hK_norm u hu_K)])
  have hQm_ne : Qm.eval w ≠ 0 := by
    have hD_ne := hK_D_ne u hu_K
    rw [hD_eval] at hD_ne
    exact fun h0 => hD_ne (by rw [show ((m + 1 : ℕ) : ℂ) - u = w from rfl, h0]; simp)
  have hf_ratio : fRat s u = (polyA t).eval (1 - u) / (polyB t).eval (1 - u) := by
    have hA := polyA_eval_one_sub t u
    have hB := polyB_eval_one_sub t u
    have hden_ne : u ^ s - 1 ≠ 0 := (fRat_denom_and_deriv_ne_zero hs3 (hK_norm u hu_K)).1
    have hsign_ne : ((-1 : ℂ) ^ s) ≠ 0 := pow_ne_zero s (by norm_num)
    unfold fRat
    rw [div_eq_div_iff hden_ne hB_ne]
    apply mul_left_cancel₀ h1u_ne
    apply mul_left_cancel₀ hsign_ne
    calc (-1 : ℂ) ^ s * ((1 - u) * ((u ^ s - u) * (polyB t).eval (1 - u)))
        = ((-1 : ℂ) ^ s * (u ^ s - u)) * ((1 - u) * (polyB t).eval (1 - u)) := by ring
      _ = ((1 - u) * (polyA t).eval (1 - u)) * ((-1 : ℂ) ^ s * (u ^ s - 1)) := by
          rw [← hA, hB]
      _ = (-1 : ℂ) ^ s * ((1 - u) * ((polyA t).eval (1 - u) * (u ^ s - 1))) := by ring
  rw [hf_ratio, div_pow] at hfp_eq
  simp only [corr, hD_eval, hB_eval] at hfp_eq
  rw [show ((m + 1 : ℕ) : ℂ) - u = w from rfl] at hfp_eq
  have hkey : Qm.eval w * ((1 - u) * (polyA t).eval (1 - u) ^ p +
      (1 - u) * (-u) * (polyB t).eval (1 - u) ^ p) = c := by
    have hBp_ne : (polyB t).eval (1 - u) ^ p ≠ 0 := pow_ne_zero p hB_ne
    have hmul := congrArg (· * (Qm.eval w * (1 - u) * (polyB t).eval (1 - u) ^ p)) hfp_eq
    have hlhs : ((polyA t).eval (1 - u) ^ p / (polyB t).eval (1 - u) ^ p) *
        (Qm.eval w * (1 - u) * (polyB t).eval (1 - u) ^ p) =
        Qm.eval w * (1 - u) * (polyA t).eval (1 - u) ^ p := by
      field_simp [hBp_ne]
    have hrhs : u * (1 - c / (Qm.eval w * (1 - u) * (-u) * (polyB t).eval (1 - u) ^ p)) *
        (Qm.eval w * (1 - u) * (polyB t).eval (1 - u) ^ p) =
        Qm.eval w * (1 - u) * u * (polyB t).eval (1 - u) ^ p + c := by
      have hneg_u_ne : -u ≠ 0 := neg_ne_zero.mpr hu_ne
      field_simp [hQm_ne, h1u_ne, hneg_u_ne, hBp_ne]
      ring
    rw [hlhs, hrhs] at hmul
    linear_combination hmul
  simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_C, hw_sub, P_theta, eval_add, eval_pow,
    eval_one, hw_sub1]
  exact hkey

end MO167928

theorem OMA.solution : type_of% @OMA.S_mo_167928.main :=
  MO167928.main_proof
