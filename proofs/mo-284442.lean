import OMAStatements.S_mo_284442
import Mathlib

-- Credit: @Oceanswave
/-! We refute the finite-union cone intersection property in hyperbolic groups using the product
`G = FreeGroup (Fin 2) × ℤˣ` with symmetric generating set
`S = {(a±1, 1), (b±1, 1), (b±1, -1)}`. Because the word distance satisfies
`norm (g.1⁻¹ * h.1) ≤ dist g h ≤ norm (g.1⁻¹ * h.1) + 2` and the free group tree metric is
0-hyperbolic, `cayleyGraph S` is 4-hyperbolic. Yet `cone (b, 1) ∩ cone (b, -1)` contains
`(b * a^k * b, 1)` for every `k : ℕ`, and each such element has no proper prefix lying in the
intersection, forcing any covering `roots : Finset G` to be infinite. -/

namespace OMA.S_mo_284442_Proof

open OMA.S_mo_284442

private def lcp {β : Type} [DecidableEq β] : List β → List β → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then lcp as bs + 1 else 0

private lemma lcp_comm {β : Type} [DecidableEq β] :
    ∀ (L₁ L₂ : List β), lcp L₁ L₂ = lcp L₂ L₁
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [lcp]
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm, lcp_comm as bs]
    · rw [if_neg h, if_neg (Ne.symm h)]

private lemma min_lcp_le {β : Type} [DecidableEq β] :
    ∀ (L₁ L₂ L₃ : List β), min (lcp L₁ L₂) (lcp L₂ L₃) ≤ lcp L₁ L₃
  | [], _, _ => by simp [lcp]
  | _, [], _ => by simp [lcp]
  | _, L₂, [] => by cases L₂ <;> simp [lcp]
  | a :: as, b :: bs, c :: cs => by
    simp only [lcp]
    by_cases h1 : a = b
    · by_cases h2 : b = c
      · rw [if_pos h1, if_pos h2, if_pos (h1.trans h2)]
        have := min_lcp_le as bs cs
        omega
      · rw [if_pos h1, if_neg h2]
        simp
    · rw [if_neg h1]
      simp

private lemma lcp_eq_length_imp_prefix {β : Type} [DecidableEq β] :
    ∀ (L₁ L₂ : List β), lcp L₁ L₂ = L₁.length → L₁ <+: L₂
  | [], _ => fun _ => List.nil_prefix
  | _ :: _, [] => fun h => by simp [lcp] at h
  | a :: as, b :: bs => fun h => by
    simp only [lcp, List.length_cons] at h
    split_ifs at h with hab
    · subst hab
      obtain ⟨t, ht⟩ := lcp_eq_length_imp_prefix as bs (by omega)
      exact ⟨t, by simp [ht]⟩

private lemma reduce_tail_of_reduce_cons {α : Type} [DecidableEq α]
    (a : α × Bool) (tl : List (α × Bool)) (h : FreeGroup.reduce (a :: tl) = a :: tl) :
    FreeGroup.reduce tl = tl := by
  have hred : FreeGroup.IsReduced (a :: tl) := FreeGroup.isReduced_iff_reduce_eq.mpr h
  exact FreeGroup.isReduced_iff_reduce_eq.mp (List.isChain_cons.mp hred).2

private lemma reduce_invRev_append_length {α : Type} [DecidableEq α] :
    ∀ (L₁ L₂ : List (α × Bool)),
      FreeGroup.reduce L₁ = L₁ → FreeGroup.reduce L₂ = L₂ →
      (FreeGroup.reduce (FreeGroup.invRev L₁ ++ L₂)).length + 2 * lcp L₁ L₂ =
        L₁.length + L₂.length
  | [], L₂ => fun _ h2 => by simp [lcp, h2]
  | _ :: _, [] => fun h1 _ => by simp [lcp, FreeGroup.reduce_invRev, h1]
  | (x, b) :: t₁, (y, c) :: t₂ => fun h1 h2 => by
    by_cases hxy : (x, b) = (y, c)
    · cases hxy
      have ht1 := reduce_tail_of_reduce_cons (x, b) t₁ h1
      have ht2 := reduce_tail_of_reduce_cons (x, b) t₂ h2
      have hmk : FreeGroup.mk (FreeGroup.invRev ((x, b) :: t₁) ++ ((x, b) :: t₂)) =
          FreeGroup.mk (FreeGroup.invRev t₁ ++ t₂) := by
        have h1' : FreeGroup.mk ((x, b) :: t₁) = FreeGroup.mk [(x, b)] * FreeGroup.mk t₁ := by
          rw [FreeGroup.mul_mk]; rfl
        have h2' : FreeGroup.mk ((x, b) :: t₂) = FreeGroup.mk [(x, b)] * FreeGroup.mk t₂ := by
          rw [FreeGroup.mul_mk]; rfl
        rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
          h1', h2']
        group
      have hred_eq : FreeGroup.reduce (FreeGroup.invRev ((x, b) :: t₁) ++ ((x, b) :: t₂)) =
          FreeGroup.reduce (FreeGroup.invRev t₁ ++ t₂) := by
        rw [← FreeGroup.toWord_mk, ← FreeGroup.toWord_mk, hmk]
      have ih := reduce_invRev_append_length t₁ t₂ ht1 ht2
      simp only [hred_eq, lcp, ↓reduceIte, List.length_cons]
      omega
    · have hlcp : lcp ((x, b) :: t₁) ((y, c) :: t₂) = 0 := by simp [lcp, hxy]
      have hred1 : FreeGroup.IsReduced (FreeGroup.invRev ((x, b) :: t₁)) :=
        FreeGroup.isReduced_iff_reduce_eq.mpr (by rw [FreeGroup.reduce_invRev, h1])
      have hred2 : FreeGroup.IsReduced ((y, c) :: t₂) :=
        FreeGroup.isReduced_iff_reduce_eq.mpr h2
      have hred_app : FreeGroup.IsReduced (FreeGroup.invRev ((x, b) :: t₁) ++ ((y, c) :: t₂)) := by
        refine List.IsChain.append hred1 hred2 ?_
        intro u hu v hv
        have hu' : u = (x, !b) := by
          rw [FreeGroup.invRev_cons] at hu
          have hlast : (FreeGroup.invRev t₁ ++ FreeGroup.invRev [(x, b)]).getLast? =
              some (x, !b) := by
            change (FreeGroup.invRev t₁ ++ [(x, !b)]).getLast? = some (x, !b)
            simp
          rw [hlast] at hu
          exact (Option.mem_some_iff.mp hu).symm
        have hv' : v = (y, c) := (Option.mem_some_iff.mp hv).symm
        subst hu'; subst hv'
        intro hxe
        cases b <;> cases c <;> simp_all
      rw [FreeGroup.isReduced_iff_reduce_eq.mp hred_app, hlcp]
      simp

private lemma norm_inv_mul_add_two_mul_lcp {α : Type} [DecidableEq α] (u v : FreeGroup α) :
    FreeGroup.norm (u⁻¹ * v) + 2 * lcp u.toWord v.toWord =
      FreeGroup.norm u + FreeGroup.norm v := by
  have h := reduce_invRev_append_length u.toWord v.toWord
    (FreeGroup.reduce_toWord u) (FreeGroup.reduce_toWord v)
  simpa only [FreeGroup.norm, FreeGroup.toWord_mul, FreeGroup.toWord_inv] using h

private lemma freeGroup_four_point {α : Type} [DecidableEq α] (a b c d : FreeGroup α) :
    FreeGroup.norm (a⁻¹ * b) + FreeGroup.norm (c⁻¹ * d) ≤
      max (FreeGroup.norm (a⁻¹ * c) + FreeGroup.norm (b⁻¹ * d))
          (FreeGroup.norm (a⁻¹ * d) + FreeGroup.norm (b⁻¹ * c)) := by
  let x := a⁻¹ * b
  let y := a⁻¹ * c
  let z := a⁻¹ * d
  have hcd : c⁻¹ * d = y⁻¹ * z := by dsimp only [y, z]; group
  have hbd : b⁻¹ * d = x⁻¹ * z := by dsimp only [x, z]; group
  have hbc : b⁻¹ * c = x⁻¹ * y := by dsimp only [x, y]; group
  change FreeGroup.norm x + FreeGroup.norm (c⁻¹ * d) ≤
    max (FreeGroup.norm y + FreeGroup.norm (b⁻¹ * d))
        (FreeGroup.norm z + FreeGroup.norm (b⁻¹ * c))
  rw [hcd, hbd, hbc]
  have hyz := norm_inv_mul_add_two_mul_lcp y z
  have hxz := norm_inv_mul_add_two_mul_lcp x z
  have hxy := norm_inv_mul_add_two_mul_lcp x y
  have hmin := min_lcp_le y.toWord x.toWord z.toWord
  rw [lcp_comm y.toWord x.toWord] at hmin
  omega

private abbrev F2 := FreeGroup (Fin 2)
private abbrev G := F2 × ℤˣ

private def ga : F2 := FreeGroup.of (0 : Fin 2)
private def gb : F2 := FreeGroup.of (1 : Fin 2)

private def genSet : Finset G :=
  {(ga, 1), (ga⁻¹, 1), (gb, 1), (gb⁻¹, 1), (gb, -1), (gb⁻¹, -1)}

private lemma genSet_symm : ∀ s ∈ genSet, s⁻¹ ∈ genSet := by
  intro s hs
  simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma genSet_closure : Subgroup.closure (genSet : Set G) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨w, ε⟩ _
  have ha1 : (ga, (1 : ℤˣ)) ∈ Subgroup.closure (genSet : Set G) :=
    Subgroup.subset_closure (by simp [genSet])
  have hb1 : (gb, (1 : ℤˣ)) ∈ Subgroup.closure (genSet : Set G) :=
    Subgroup.subset_closure (by simp [genSet])
  have hbm : (gb, (-1 : ℤˣ)) ∈ Subgroup.closure (genSet : Set G) :=
    Subgroup.subset_closure (by simp [genSet])
  have hε : ((1 : F2), ε) ∈ Subgroup.closure (genSet : Set G) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact Subgroup.one_mem _
    · have heq : ((1 : F2), (-1 : ℤˣ)) = (gb, (1 : ℤˣ))⁻¹ * (gb, (-1 : ℤˣ)) := by simp
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hb1) hbm
  have hlist : ∀ L : List (Fin 2 × Bool),
      (FreeGroup.mk L, (1 : ℤˣ)) ∈ Subgroup.closure (genSet : Set G) := by
    intro L
    induction L with
    | nil =>
      change (1 : G) ∈ Subgroup.closure (genSet : Set G)
      exact Subgroup.one_mem _
    | cons hd tl ih =>
      have hmul : (FreeGroup.mk (hd :: tl), (1 : ℤˣ)) =
          (FreeGroup.mk [hd], (1 : ℤˣ)) * (FreeGroup.mk tl, (1 : ℤˣ)) := by
        apply Prod.ext
        · change FreeGroup.mk (hd :: tl) = FreeGroup.mk [hd] * FreeGroup.mk tl
          rw [FreeGroup.mul_mk]; rfl
        · simp
      rw [hmul]
      refine Subgroup.mul_mem _ ?_ ih
      rcases hd with ⟨i, b⟩
      fin_cases i
      · cases b with
        | false =>
          have : (FreeGroup.mk [(0, false)], (1 : ℤˣ)) = (ga, (1 : ℤˣ))⁻¹ := by
            apply Prod.ext
            · simp [ga, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
            · simp
          change (FreeGroup.mk [(0, false)], (1 : ℤˣ)) ∈ _
          rw [this]; exact Subgroup.inv_mem _ ha1
        | true => exact ha1
      · cases b with
        | false =>
          have : (FreeGroup.mk [(1, false)], (1 : ℤˣ)) = (gb, (1 : ℤˣ))⁻¹ := by
            apply Prod.ext
            · simp [gb, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
            · simp
          change (FreeGroup.mk [(1, false)], (1 : ℤˣ)) ∈ _
          rw [this]; exact Subgroup.inv_mem _ hb1
        | true => exact hb1
  have hw : (w, (1 : ℤˣ)) ∈ Subgroup.closure (genSet : Set G) := by
    rw [← FreeGroup.mk_toWord (x := w)]
    exact hlist w.toWord
  have hprod : (w, ε) = (w, (1 : ℤˣ)) * ((1 : F2), ε) := by simp
  rw [hprod]
  exact Subgroup.mul_mem _ hw hε

private def hasB (w : F2) : Prop :=
  (1, true) ∈ w.toWord ∨ (1, false) ∈ w.toWord

private instance (w : F2) : Decidable (hasB w) :=
  inferInstanceAs (Decidable ((1, true) ∈ w.toWord ∨ (1, false) ∈ w.toWord))

private def D (w : F2) (ε : ℤˣ) : ℕ :=
  if ε = 1 ∨ hasB w then FreeGroup.norm w else FreeGroup.norm w + 2

private def leftMulHom (g : G) : cayleyGraph genSet →g cayleyGraph genSet where
  toFun x := g * x
  map_rel' {u v} h := by
    refine ⟨fun heq => h.1 (mul_left_cancel heq), ?_⟩
    have h1 : (g * u)⁻¹ * (g * v) = u⁻¹ * v := by group
    have h2 : (g * v)⁻¹ * (g * u) = v⁻¹ * u := by group
    rw [h1, h2]
    exact h.2

private lemma cayley_dist_mul_left (g u v : G) :
    (cayleyGraph genSet).dist (g * u) (g * v) = (cayleyGraph genSet).dist u v := by
  by_cases hr : (cayleyGraph genSet).Reachable u v
  · have hr' : (cayleyGraph genSet).Reachable (g * u) (g * v) := by
      rcases hr with ⟨p⟩
      exact ⟨p.map (leftMulHom g)⟩
    apply Nat.le_antisymm
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      have := (cayleyGraph genSet).dist_le (p.map (leftMulHom g))
      rwa [SimpleGraph.Walk.length_map, hp] at this
    · obtain ⟨p, hp⟩ := hr'.exists_walk_length_eq_dist
      let q : (cayleyGraph genSet).Walk u v :=
        (p.map (leftMulHom g⁻¹)).copy (inv_mul_cancel_left g u) (inv_mul_cancel_left g v)
      have hle := (cayleyGraph genSet).dist_le q
      have hq : q.length = p.length :=
        (SimpleGraph.Walk.length_copy _ _ _).trans (SimpleGraph.Walk.length_map _ _)
      rw [hq, hp] at hle
      exact hle
  · have hr' : ¬ (cayleyGraph genSet).Reachable (g * u) (g * v) := by
      rintro ⟨p⟩
      exact hr ⟨(p.map (leftMulHom g⁻¹)).copy (inv_mul_cancel_left g u) (inv_mul_cancel_left g v)⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
      SimpleGraph.dist_eq_zero_of_not_reachable hr']

private lemma cayley_dist_eq_one (u v : G) :
    (cayleyGraph genSet).dist u v = (cayleyGraph genSet).dist 1 (u⁻¹ * v) := by
  have := cayley_dist_mul_left u⁻¹ u v
  rw [inv_mul_cancel] at this
  exact this.symm

private lemma adj_one_of_mem_genSet {s : G} (hs : s ∈ genSet) :
    (cayleyGraph genSet).Adj 1 s := by
  have hne : s ≠ 1 := by
    simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · intro h; exact FreeGroup.of_ne_one 0 (congrArg Prod.fst h)
    · intro h; exact FreeGroup.of_ne_one 0 (inv_eq_one.mp (congrArg Prod.fst h))
    · intro h; exact FreeGroup.of_ne_one 1 (congrArg Prod.fst h)
    · intro h; exact FreeGroup.of_ne_one 1 (inv_eq_one.mp (congrArg Prod.fst h))
    · intro h; exact FreeGroup.of_ne_one 1 (congrArg Prod.fst h)
    · intro h; exact FreeGroup.of_ne_one 1 (inv_eq_one.mp (congrArg Prod.fst h))
  exact ⟨hne.symm, Or.inl (by simpa using hs)⟩

private lemma walk_step_cons {L : List (Fin 2 × Bool)} {i : Fin 2} {s : Bool}
    {ε₁ ε₂ : ℤˣ} (hstep : (FreeGroup.mk [(i, s)], ε₁) ∈ genSet)
    (q : (cayleyGraph genSet).Walk 1 (FreeGroup.mk L, ε₂)) :
    ∃ p : (cayleyGraph genSet).Walk 1 (FreeGroup.mk ((i, s) :: L), ε₁ * ε₂),
      p.length = q.length + 1 := by
  let step : G := (FreeGroup.mk [(i, s)], ε₁)
  have hmul : step * (FreeGroup.mk L, ε₂) = (FreeGroup.mk ((i, s) :: L), ε₁ * ε₂) := by
    apply Prod.ext
    · change FreeGroup.mk [(i, s)] * FreeGroup.mk L = FreeGroup.mk ((i, s) :: L)
      rw [FreeGroup.mul_mk]; rfl
    · rfl
  let q' : (cayleyGraph genSet).Walk step (FreeGroup.mk ((i, s) :: L), ε₁ * ε₂) :=
    (q.map (leftMulHom step)).copy (mul_one step) hmul
  refine ⟨SimpleGraph.Walk.cons (adj_one_of_mem_genSet hstep) q', ?_⟩
  rw [SimpleGraph.Walk.length_cons]
  exact congrArg (· + 1) ((SimpleGraph.Walk.length_copy _ _ _).trans (SimpleGraph.Walk.length_map _ _))

private lemma walk_mk_one : ∀ L : List (Fin 2 × Bool),
    ∃ p : (cayleyGraph genSet).Walk 1 (FreeGroup.mk L, (1 : ℤˣ)), p.length ≤ L.length
  | [] => ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | (i, s) :: tl => by
    obtain ⟨q, hq⟩ := walk_mk_one tl
    have hstep : (FreeGroup.mk [(i, s)], (1 : ℤˣ)) ∈ genSet := by
      fin_cases i <;> cases s <;>
        simp [genSet, ga, gb, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    obtain ⟨p, hp⟩ := walk_step_cons hstep q
    refine ⟨p.copy rfl (by simp), ?_⟩
    simp only [SimpleGraph.Walk.length_copy, hp, List.length_cons]
    omega

private lemma walk_mk_neg_of_hasB : ∀ L : List (Fin 2 × Bool),
    ((1, true) ∈ L ∨ (1, false) ∈ L) →
    ∃ p : (cayleyGraph genSet).Walk 1 (FreeGroup.mk L, (-1 : ℤˣ)), p.length ≤ L.length
  | [], h => by simp at h
  | (i, s) :: tl, h => by
    by_cases hi : i = 1
    · subst hi
      obtain ⟨q, hq⟩ := walk_mk_one tl
      have hstep : (FreeGroup.mk [(1, s)], (-1 : ℤˣ)) ∈ genSet := by
        cases s <;> simp [genSet, gb, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      obtain ⟨p, hp⟩ := walk_step_cons hstep q
      refine ⟨p.copy rfl (by simp), ?_⟩
      simp only [SimpleGraph.Walk.length_copy, hp, List.length_cons]
      omega
    · have htl : (1, true) ∈ tl ∨ (1, false) ∈ tl := by
        rcases h with h1 | h2
        · rcases List.mem_cons.mp h1 with heq | hmem
          · exact absurd (congrArg Prod.fst heq).symm hi
          · exact Or.inl hmem
        · rcases List.mem_cons.mp h2 with heq | hmem
          · exact absurd (congrArg Prod.fst heq).symm hi
          · exact Or.inr hmem
      obtain ⟨q, hq⟩ := walk_mk_neg_of_hasB tl htl
      have hstep : (FreeGroup.mk [(i, s)], (1 : ℤˣ)) ∈ genSet := by
        fin_cases i <;> cases s <;>
          simp [genSet, ga, gb, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      obtain ⟨p, hp⟩ := walk_step_cons hstep q
      refine ⟨p.copy rfl (by simp), ?_⟩
      simp only [SimpleGraph.Walk.length_copy, hp, List.length_cons]
      omega

private lemma dist_le_D (w : F2) (ε : ℤˣ) :
    (cayleyGraph genSet).Reachable 1 (w, ε) ∧ (cayleyGraph genSet).dist 1 (w, ε) ≤ D w ε := by
  by_cases hε : ε = 1
  · subst hε
    obtain ⟨p, hp⟩ := walk_mk_one w.toWord
    let p' : (cayleyGraph genSet).Walk 1 (w, (1 : ℤˣ)) :=
      p.copy rfl (Prod.ext FreeGroup.mk_toWord rfl)
    refine ⟨⟨p'⟩, ?_⟩
    have hle := (cayleyGraph genSet).dist_le p'
    simp only [p', SimpleGraph.Walk.length_copy, D, true_or, ↓reduceIte, FreeGroup.norm] at hle ⊢
    omega
  · have hneg : ε = -1 := (Int.units_eq_one_or ε).resolve_left hε
    subst hneg
    by_cases hb : hasB w
    · obtain ⟨p, hp⟩ := walk_mk_neg_of_hasB w.toWord hb
      let p' : (cayleyGraph genSet).Walk 1 (w, (-1 : ℤˣ)) :=
        p.copy rfl (Prod.ext FreeGroup.mk_toWord rfl)
      refine ⟨⟨p'⟩, ?_⟩
      have hle := (cayleyGraph genSet).dist_le p'
      simp only [p', SimpleGraph.Walk.length_copy, D, hb, or_true, ↓reduceIte,
        FreeGroup.norm] at hle ⊢
      omega
    · obtain ⟨p, hp⟩ := walk_mk_one w.toWord
      let p' : (cayleyGraph genSet).Walk 1 (w, (1 : ℤˣ)) :=
        p.copy rfl (Prod.ext FreeGroup.mk_toWord rfl)
      have hadj1 : (cayleyGraph genSet).Adj (w, (1 : ℤˣ)) (w * gb, (1 : ℤˣ)) := by
        have h2 : (cayleyGraph genSet).Adj ((w, (1 : ℤˣ)) * 1) ((w, (1 : ℤˣ)) * (gb, 1)) :=
          (leftMulHom (w, (1 : ℤˣ))).map_rel (adj_one_of_mem_genSet (s := (gb, 1)) (by simp [genSet]))
        simpa using h2
      have hadj2 : (cayleyGraph genSet).Adj (w * gb, (1 : ℤˣ)) (w, (-1 : ℤˣ)) := by
        have h2 : (cayleyGraph genSet).Adj ((w * gb, (1 : ℤˣ)) * 1) ((w * gb, (1 : ℤˣ)) * (gb⁻¹, -1)) :=
          (leftMulHom (w * gb, (1 : ℤˣ))).map_rel (adj_one_of_mem_genSet (s := (gb⁻¹, -1)) (by simp [genSet]))
        simpa using h2
      let q : (cayleyGraph genSet).Walk 1 (w, (-1 : ℤˣ)) :=
        p'.append (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil))
      refine ⟨⟨q⟩, ?_⟩
      have hle := (cayleyGraph genSet).dist_le q
      simp only [q, p', SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      have hD : D w (-1) = FreeGroup.norm w + 2 := by simp [D, hb]
      rw [hD, FreeGroup.norm]
      omega

private def cntA (w : F2) : ℤ :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) w)

private def cntB (w : F2) : ℤ :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun i : Fin 2 => if i = 1 then Multiplicative.ofAdd (1 : ℤ) else 1) w)

private lemma cntA_mul (u v : F2) : cntA (u * v) = cntA u + cntA v := by simp [cntA, map_mul]
private lemma cntB_mul (u v : F2) : cntB (u * v) = cntB u + cntB v := by simp [cntB, map_mul]

private lemma adj_mem_genSet {u v : G} (h : (cayleyGraph genSet).Adj u v) :
    u⁻¹ * v ∈ genSet := by
  rcases h.2 with h1 | h2
  · exact h1
  · simpa [mul_inv_rev] using genSet_symm (v⁻¹ * u) h2

private lemma walk_norm_le {u v : G} (p : (cayleyGraph genSet).Walk u v) :
    FreeGroup.norm (u.1⁻¹ * v.1) ≤ p.length := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rename_i x y z
    have hmem : x⁻¹ * y ∈ genSet := adj_mem_genSet hadj
    have hstep : FreeGroup.norm (x.1⁻¹ * y.1) = 1 := by
      simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h <;>
        have hf := congrArg Prod.fst h <;>
        simp [ga, gb] at hf <;>
        simp [hf]
    have hmul : x.1⁻¹ * z.1 = (x.1⁻¹ * y.1) * (y.1⁻¹ * z.1) := by group
    rw [hmul]
    have htri := FreeGroup.norm_mul_le (x.1⁻¹ * y.1) (y.1⁻¹ * z.1)
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma walk_parity {u v : G} (p : (cayleyGraph genSet).Walk u v) :
    ∃ la lb : ℕ, la + lb = p.length ∧
      (cntA (u.1⁻¹ * v.1)).natAbs ≤ la ∧
      cntB (u.1⁻¹ * v.1) % 2 = (lb : ℤ) % 2 ∧
      (u.2 ≠ v.2 → 1 ≤ lb) := by
  induction p with
  | nil => exact ⟨0, 0, rfl, by simp [cntA], by simp [cntB], fun h => absurd rfl h⟩
  | cons hadj q ih =>
    rename_i x y z
    obtain ⟨la, lb, hsum, hA, hB, h2⟩ := ih
    have hmem : x⁻¹ * y ∈ genSet := adj_mem_genSet hadj
    have hmul : x.1⁻¹ * z.1 = (x.1⁻¹ * y.1) * (y.1⁻¹ * z.1) := by group
    rw [hmul, cntA_mul, cntB_mul]
    simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · have hf : x.1⁻¹ * y.1 = ga := congrArg Prod.fst h
      have hxy2 : x.2 = y.2 := inv_mul_eq_one.mp (congrArg Prod.snd h)
      have hcA : cntA (x.1⁻¹ * y.1) = 1 := by rw [hf]; simp [cntA, ga]
      have hcB : cntB (x.1⁻¹ * y.1) = 0 := by rw [hf]; simp [cntB, ga]
      exact ⟨la + 1, lb, by simp [SimpleGraph.Walk.length_cons]; omega,
        by rw [hcA]; omega, by rw [hcB]; simpa using hB, fun hne => h2 (hxy2 ▸ hne)⟩
    · have hf : x.1⁻¹ * y.1 = ga⁻¹ := congrArg Prod.fst h
      have hxy2 : x.2 = y.2 := inv_mul_eq_one.mp (congrArg Prod.snd h)
      have hcA : cntA (x.1⁻¹ * y.1) = -1 := by rw [hf]; simp [cntA, ga]
      have hcB : cntB (x.1⁻¹ * y.1) = 0 := by rw [hf]; simp [cntB, ga]
      exact ⟨la + 1, lb, by simp [SimpleGraph.Walk.length_cons]; omega,
        by rw [hcA]; omega, by rw [hcB]; simpa using hB, fun hne => h2 (hxy2 ▸ hne)⟩
    · have hf : x.1⁻¹ * y.1 = gb := congrArg Prod.fst h
      have hcA : cntA (x.1⁻¹ * y.1) = 0 := by rw [hf]; simp [cntA, gb]
      have hcB : cntB (x.1⁻¹ * y.1) = 1 := by rw [hf]; simp [cntB, gb]
      exact ⟨la, lb + 1, by simp [SimpleGraph.Walk.length_cons]; omega,
        by rw [hcA, zero_add]; exact hA, by rw [hcB, Nat.cast_add, Nat.cast_one]; omega,
        fun _ => by omega⟩
    · have hf : x.1⁻¹ * y.1 = gb⁻¹ := congrArg Prod.fst h
      have hcA : cntA (x.1⁻¹ * y.1) = 0 := by rw [hf]; simp [cntA, gb]
      have hcB : cntB (x.1⁻¹ * y.1) = -1 := by rw [hf]; simp [cntB, gb]
      exact ⟨la, lb + 1, by simp [SimpleGraph.Walk.length_cons]; omega,
        by rw [hcA, zero_add]; exact hA, by rw [hcB, Nat.cast_add, Nat.cast_one]; omega,
        fun _ => by omega⟩
    · have hf : x.1⁻¹ * y.1 = gb := congrArg Prod.fst h
      have hcA : cntA (x.1⁻¹ * y.1) = 0 := by rw [hf]; simp [cntA, gb]
      have hcB : cntB (x.1⁻¹ * y.1) = 1 := by rw [hf]; simp [cntB, gb]
      exact ⟨la, lb + 1, by simp [SimpleGraph.Walk.length_cons]; omega,
        by rw [hcA, zero_add]; exact hA, by rw [hcB, Nat.cast_add, Nat.cast_one]; omega,
        fun _ => by omega⟩
    · have hf : x.1⁻¹ * y.1 = gb⁻¹ := congrArg Prod.fst h
      have hcA : cntA (x.1⁻¹ * y.1) = 0 := by rw [hf]; simp [cntA, gb]
      have hcB : cntB (x.1⁻¹ * y.1) = -1 := by rw [hf]; simp [cntB, gb]
      exact ⟨la, lb + 1, by simp [SimpleGraph.Walk.length_cons]; omega,
        by rw [hcA, zero_add]; exact hA, by rw [hcB, Nat.cast_add, Nat.cast_one]; omega,
        fun _ => by omega⟩

private lemma noB_word_replicate :
    ∀ L : List (Fin 2 × Bool), FreeGroup.IsReduced L →
      ((1, true) ∉ L ∧ (1, false) ∉ L) →
      ∃ b : Bool, L = List.replicate L.length (0, b)
  | [], _, _ => ⟨true, rfl⟩
  | (i, b) :: tl, hred, hno => by
    have hi : i = 0 := by
      fin_cases i
      · rfl
      · cases b with
        | false => exact absurd List.mem_cons_self hno.2
        | true => exact absurd List.mem_cons_self hno.1
    subst hi
    have htl_no : (1, true) ∉ tl ∧ (1, false) ∉ tl :=
      ⟨fun h => hno.1 (List.mem_cons_of_mem _ h), fun h => hno.2 (List.mem_cons_of_mem _ h)⟩
    obtain ⟨c, hc⟩ := noB_word_replicate tl (List.isChain_cons.mp hred).2 htl_no
    cases tl with
    | nil => exact ⟨b, rfl⟩
    | cons hd tl' =>
      have hhd_eq : hd = (0, c) := by
        rw [List.length_cons, List.replicate_succ] at hc
        exact (List.cons.inj hc).1
      subst hhd_eq
      have hbc : b = c := (List.isChain_cons.mp hred).1 (0, c) rfl rfl
      subst hbc
      refine ⟨b, ?_⟩
      rw [List.length_cons, List.replicate_succ]
      exact congrArg ((0, b) :: ·) hc

private lemma counts_replicate_zero (b : Bool) (n : ℕ) :
    cntA (FreeGroup.mk (List.replicate n ((0 : Fin 2), b))) = (if b then (n : ℤ) else -(n : ℤ)) ∧
      cntB (FreeGroup.mk (List.replicate n ((0 : Fin 2), b))) = 0 := by
  induction n with
  | zero => simp [cntA, cntB]
  | succ n ih =>
    have hm : FreeGroup.mk (List.replicate (n + 1) ((0 : Fin 2), b)) =
        FreeGroup.mk [((0 : Fin 2), b)] * FreeGroup.mk (List.replicate n ((0 : Fin 2), b)) := by
      rw [List.replicate_succ, FreeGroup.mul_mk]; rfl
    rw [hm, cntA_mul, cntB_mul, ih.1, ih.2]
    cases b with
    | false =>
      have h1 : FreeGroup.mk [((0 : Fin 2), false)] = ga⁻¹ := by
        simp [ga, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [h1]
      have hA : cntA ga⁻¹ = -1 := by
        have hm1 := cntA_mul ga ga⁻¹
        rw [mul_inv_cancel] at hm1
        have h0 : cntA 1 = 0 := by simp [cntA]
        have hga : cntA ga = 1 := by simp [cntA, ga]
        linarith
      have hB : cntB ga⁻¹ = 0 := by simp [cntB, ga]
      rw [hA, hB]
      exact ⟨by simp [add_comm], by simp⟩
    | true =>
      have h1 : FreeGroup.mk [((0 : Fin 2), true)] = ga := rfl
      rw [h1]
      have hA : cntA ga = 1 := by simp [cntA, ga]
      have hB : cntB ga = 0 := by simp [cntB, ga]
      rw [hA, hB]
      exact ⟨by simp [add_comm], by simp⟩

private lemma noB_counts (w : F2) (hb : ¬ hasB w) :
    (cntA w).natAbs = FreeGroup.norm w ∧ cntB w = 0 := by
  have hno : (1, true) ∉ w.toWord ∧ (1, false) ∉ w.toWord := by unfold hasB at hb; tauto
  obtain ⟨b, hrep⟩ := noB_word_replicate w.toWord FreeGroup.isReduced_toWord hno
  have hw : w = FreeGroup.mk (List.replicate (FreeGroup.norm w) ((0 : Fin 2), b)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    exact congrArg FreeGroup.mk hrep
  obtain ⟨hA, hB⟩ := counts_replicate_zero b (FreeGroup.norm w)
  have hA' : cntA w = if b then (FreeGroup.norm w : ℤ) else -(FreeGroup.norm w : ℤ) := by
    conv_lhs => rw [hw]
    exact hA
  have hB' : cntB w = 0 := by
    conv_lhs => rw [hw]
    exact hB
  rw [hA', hB']
  cases b <;> simp

private lemma dist_eq_D (g : G) :
    (cayleyGraph genSet).dist 1 g = D g.1 g.2 := by
  rcases g with ⟨w, ε⟩
  obtain ⟨hreach, hle⟩ := dist_le_D w ε
  apply Nat.le_antisymm hle
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  unfold D
  split_ifs with h
  · simpa using walk_norm_le p
  · push Not at h
    rcases h with ⟨hε, hnoB⟩
    obtain ⟨la, lb, hsum, hA, hB, h2⟩ := walk_parity p
    simp only [Prod.fst_one, Prod.snd_one, inv_one, one_mul] at hA hB h2
    obtain ⟨hcntA, hcntB⟩ := noB_counts w hnoB
    have hlb1 : 1 ≤ lb := h2 (Ne.symm hε)
    rw [hcntA] at hA
    rw [hcntB] at hB
    omega

private lemma hyperbolic_genSet : FourPointHyperbolic (cayleyGraph genSet) := by
  refine ⟨4, fun x y z w => ?_⟩
  have hbounds : ∀ u v : G,
      FreeGroup.norm (u.1⁻¹ * v.1) ≤ (cayleyGraph genSet).dist u v ∧
      (cayleyGraph genSet).dist u v ≤ FreeGroup.norm (u.1⁻¹ * v.1) + 2 := by
    intro u v
    rw [cayley_dist_eq_one, dist_eq_D]
    unfold D
    simp only [Prod.fst_mul, Prod.fst_inv]
    split_ifs <;> omega
  have h1 := hbounds x y
  have h2 := hbounds z w
  have h3 := hbounds x z
  have h4 := hbounds y w
  have h5 := hbounds x w
  have h6 := hbounds y z
  have hfp := freeGroup_four_point x.1 y.1 z.1 w.1
  omega

private lemma toWord_ba_pow_b (k : ℕ) :
    (gb * ga ^ k * gb).toWord = (1, true) :: List.replicate k (0, true) ++ [(1, true)] := by
  let L : List (Fin 2 × Bool) := (1, true) :: List.replicate k (0, true) ++ [(1, true)]
  have hred : FreeGroup.IsReduced L := by
    have hrep : FreeGroup.IsReduced (List.replicate k ((0 : Fin 2), true)) :=
      FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_replicate k ((0 : Fin 2), true))
    have htail : FreeGroup.IsReduced (List.replicate k ((0 : Fin 2), true) ++ [((1 : Fin 2), true)]) := by
      unfold FreeGroup.IsReduced at hrep ⊢
      refine List.IsChain.append hrep (List.isChain_singleton _) ?_
      intro u hu v hv
      have hu' : u = ((0 : Fin 2), true) :=
        List.eq_of_mem_replicate (List.mem_of_getLast? (Option.mem_def.mp hu))
      have hv' : v = ((1 : Fin 2), true) := (Option.mem_some_iff.mp hv).symm
      subst hu'; subst hv'; simp
    dsimp only [L]
    unfold FreeGroup.IsReduced at htail ⊢
    cases k with
    | zero =>
      simp only [List.replicate_zero]
      exact List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton _⟩
    | succ k =>
      simp only [List.replicate_succ, List.cons_append] at htail ⊢
      exact List.isChain_cons_cons.mpr ⟨by simp, htail⟩
  have hmk : FreeGroup.mk L = gb * ga ^ k * gb := by
    have h1 : FreeGroup.mk (List.replicate k ((0 : Fin 2), true)) = ga ^ k := by
      rw [← FreeGroup.toWord_of_pow (0 : Fin 2) k, FreeGroup.mk_toWord]; rfl
    change FreeGroup.mk (((1, true) :: List.replicate k (0, true)) ++ [(1, true)]) =
      gb * ga ^ k * gb
    rw [← FreeGroup.mul_mk]
    have h2 : FreeGroup.mk (((1 : Fin 2), true) :: List.replicate k ((0 : Fin 2), true)) = gb * ga ^ k := by
      rw [← h1]
      change FreeGroup.mk (((1 : Fin 2), true) :: List.replicate k ((0 : Fin 2), true)) =
        FreeGroup.mk [((1 : Fin 2), true)] * FreeGroup.mk (List.replicate k ((0 : Fin 2), true))
      rw [FreeGroup.mul_mk]; rfl
    rw [h2]; rfl
  rw [← hmk, FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp hred

private lemma toWord_a_pow_b (k : ℕ) :
    (ga ^ k * gb).toWord = List.replicate k (0, true) ++ [(1, true)] := by
  let L : List (Fin 2 × Bool) := List.replicate k (0, true) ++ [(1, true)]
  have hred : FreeGroup.IsReduced L := by
    have hrep : FreeGroup.IsReduced (List.replicate k ((0 : Fin 2), true)) :=
      FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_replicate k ((0 : Fin 2), true))
    unfold FreeGroup.IsReduced at hrep ⊢
    refine List.IsChain.append hrep (List.isChain_singleton _) ?_
    intro u hu v hv
    have hu' : u = ((0 : Fin 2), true) :=
      List.eq_of_mem_replicate (List.mem_of_getLast? (Option.mem_def.mp hu))
    have hv' : v = ((1 : Fin 2), true) := (Option.mem_some_iff.mp hv).symm
    subst hu'; subst hv'; simp
  have hmk : FreeGroup.mk L = ga ^ k * gb := by
    have h1 : FreeGroup.mk (List.replicate k ((0 : Fin 2), true)) = ga ^ k := by
      rw [← FreeGroup.toWord_of_pow (0 : Fin 2) k, FreeGroup.mk_toWord]; rfl
    rw [← FreeGroup.mul_mk, h1]; rfl
  rw [← hmk, FreeGroup.toWord_mk]
  exact FreeGroup.isReduced_iff_reduce_eq.mp hred

private lemma prefix_of_ba_pow_b (k : ℕ) (L : List (Fin 2 × Bool))
    (hpref : L <+: (1, true) :: List.replicate k (0, true) ++ [(1, true)]) :
    L = [] ∨
    (∃ j ≤ k, L = (1, true) :: List.replicate j (0, true)) ∨
    L = (1, true) :: List.replicate k (0, true) ++ [(1, true)] := by
  rcases hpref with ⟨t, ht⟩
  have hlen : L.length ≤ k + 2 := by
    have := congrArg List.length ht; simp at this; omega
  have htake : L = (((1 : Fin 2), true) :: List.replicate k ((0 : Fin 2), true) ++ [((1 : Fin 2), true)]).take L.length := by
    rw [← ht, List.take_left]
  cases hn : L.length with
  | zero => exact Or.inl (List.eq_nil_of_length_eq_zero hn)
  | succ m =>
    by_cases hm : m ≤ k
    · right; left
      refine ⟨m, hm, ?_⟩
      rw [htake, hn]
      have hmlen : m ≤ (List.replicate k ((0 : Fin 2), true)).length := by simp [hm]
      rw [List.cons_append, List.take_succ_cons, List.take_append_of_le_length hmlen,
        List.take_replicate, Nat.min_eq_left hm]
    · right; right
      have hm_eq : m = k + 1 := by omega
      rw [htake, hn, hm_eq]
      have hlen_full :
          k + 1 + 1 = (((1 : Fin 2), true) :: List.replicate k ((0 : Fin 2), true) ++
            [((1 : Fin 2), true)]).length := by
        simp
      rw [hlen_full, List.take_length]

private lemma refutation :
    ¬ ∀ (H : Type) [Group H] (S : Finset H),
      (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set H) = ⊤ →
      FourPointHyperbolic (cayleyGraph S) →
      ∀ x y : H, ∃ roots : Finset H,
        cone (cayleyGraph S) x ∩ cone (cayleyGraph S) y =
          ⋃ z ∈ roots, cone (cayleyGraph S) z := by
  intro hall
  obtain ⟨roots, hEq⟩ :=
    hall G genSet genSet_symm genSet_closure hyperbolic_genSet (gb, 1) (gb, -1)
  have hdist_b1 : (cayleyGraph genSet).dist 1 (gb, (1 : ℤˣ)) = 1 := by
    rw [dist_eq_D]; simp [D, gb]
  have hdist_bm : (cayleyGraph genSet).dist 1 (gb, (-1 : ℤˣ)) = 1 := by
    rw [dist_eq_D]; simp [D, hasB, gb]
  have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hmem_root : ∀ k : ℕ, (gb * ga ^ k * gb) ∈ roots.image Prod.fst := by
    intro k
    let zk : G := (gb * ga ^ k * gb, 1)
    have hnorm_zk : FreeGroup.norm (gb * ga ^ k * gb) = k + 2 := by
      simp [FreeGroup.norm, toWord_ba_pow_b]
    have hnorm_akb : FreeGroup.norm (ga ^ k * gb) = k + 1 := by
      simp [FreeGroup.norm, toWord_a_pow_b]
    have hhasB_akb : hasB (ga ^ k * gb) := by
      left; rw [toWord_a_pow_b]; simp
    have hdzk : (cayleyGraph genSet).dist 1 zk = k + 2 := by
      rw [dist_eq_D]; simp [D, zk, hnorm_zk]
    have hzk_in : zk ∈ cone (cayleyGraph genSet) (gb, 1) ∩ cone (cayleyGraph genSet) (gb, -1) := by
      constructor
      · show (cayleyGraph genSet).dist 1 (gb, 1) + (cayleyGraph genSet).dist (gb, 1) zk =
          (cayleyGraph genSet).dist 1 zk
        rw [hdist_b1, hdzk, cayley_dist_eq_one]
        have hmul : (gb, (1 : ℤˣ))⁻¹ * zk = (ga ^ k * gb, (1 : ℤˣ)) := by
          apply Prod.ext
          · change gb⁻¹ * (gb * ga ^ k * gb) = ga ^ k * gb; group
          · simp [zk]
        rw [hmul, dist_eq_D]; simp [D, hnorm_akb]; omega
      · show (cayleyGraph genSet).dist 1 (gb, -1) + (cayleyGraph genSet).dist (gb, -1) zk =
          (cayleyGraph genSet).dist 1 zk
        rw [hdist_bm, hdzk, cayley_dist_eq_one]
        have hmul : (gb, (-1 : ℤˣ))⁻¹ * zk = (ga ^ k * gb, (-1 : ℤˣ)) := by
          apply Prod.ext
          · change gb⁻¹ * (gb * ga ^ k * gb) = ga ^ k * gb; group
          · simp [zk]
        rw [hmul, dist_eq_D]; simp [D, hhasB_akb, hnorm_akb]; omega
    rw [hEq] at hzk_in
    simp only [Set.mem_iUnion] at hzk_in
    obtain ⟨r, hr_mem, hzk_cone⟩ := hzk_in
    have hr_self : r ∈ cone (cayleyGraph genSet) r := by
      show (cayleyGraph genSet).dist 1 r + (cayleyGraph genSet).dist r r =
        (cayleyGraph genSet).dist 1 r
      simp
    have hr_in : r ∈ cone (cayleyGraph genSet) (gb, 1) ∩ cone (cayleyGraph genSet) (gb, -1) := by
      rw [hEq]; exact Set.mem_iUnion₂.mpr ⟨r, hr_mem, hr_self⟩
    have hr_cone1 : (cayleyGraph genSet).dist 1 (gb, 1) + (cayleyGraph genSet).dist (gb, 1) r =
        (cayleyGraph genSet).dist 1 r := hr_in.1
    have hr_conem : (cayleyGraph genSet).dist 1 (gb, -1) + (cayleyGraph genSet).dist (gb, -1) r =
        (cayleyGraph genSet).dist 1 r := hr_in.2
    have hzk_eq : (cayleyGraph genSet).dist 1 r + (cayleyGraph genSet).dist r zk =
        (cayleyGraph genSet).dist 1 zk := hzk_cone
    have hle1 : FreeGroup.norm r.1 ≤ (cayleyGraph genSet).dist 1 r := by
      rw [dist_eq_D]; unfold D; split_ifs <;> omega
    have hle2 : FreeGroup.norm (r.1⁻¹ * (gb * ga ^ k * gb)) ≤ (cayleyGraph genSet).dist r zk := by
      rw [cayley_dist_eq_one, dist_eq_D]
      unfold D
      change FreeGroup.norm (r.1⁻¹ * (gb * ga ^ k * gb)) ≤
        if (r⁻¹ * zk).2 = 1 ∨ hasB (r.1⁻¹ * (gb * ga ^ k * gb)) then
          FreeGroup.norm (r.1⁻¹ * (gb * ga ^ k * gb))
        else FreeGroup.norm (r.1⁻¹ * (gb * ga ^ k * gb)) + 2
      split_ifs <;> omega
    have htri : k + 2 ≤ FreeGroup.norm r.1 + FreeGroup.norm (r.1⁻¹ * (gb * ga ^ k * gb)) := by
      have hmul : gb * ga ^ k * gb = r.1 * (r.1⁻¹ * (gb * ga ^ k * gb)) := by group
      calc k + 2 = FreeGroup.norm (gb * ga ^ k * gb) := hnorm_zk.symm
        _ = FreeGroup.norm (r.1 * (r.1⁻¹ * (gb * ga ^ k * gb))) := congrArg FreeGroup.norm hmul
        _ ≤ FreeGroup.norm r.1 + FreeGroup.norm (r.1⁻¹ * (gb * ga ^ k * gb)) :=
              FreeGroup.norm_mul_le r.1 (r.1⁻¹ * (gb * ga ^ k * gb))
    have hdist_r : (cayleyGraph genSet).dist 1 r = FreeGroup.norm r.1 := by omega
    have hnorm_sum : FreeGroup.norm r.1 + FreeGroup.norm (r.1⁻¹ * (gb * ga ^ k * gb)) = k + 2 := by
      omega
    have hlcp_eq := norm_inv_mul_add_two_mul_lcp r.1 (gb * ga ^ k * gb)
    have hlcp_len : lcp r.1.toWord (gb * ga ^ k * gb).toWord = r.1.toWord.length := by
      simp only [FreeGroup.norm] at hnorm_sum hnorm_zk hlcp_eq
      omega
    have hpref : r.1.toWord <+: (1, true) :: List.replicate k (0, true) ++ [(1, true)] := by
      rw [← toWord_ba_pow_b k]
      exact lcp_eq_length_imp_prefix r.1.toWord (gb * ga ^ k * gb).toWord hlcp_len
    rcases prefix_of_ba_pow_b k r.1.toWord hpref with hnil | ⟨j, _, hj⟩ | hfull
    · have hnorm0 : FreeGroup.norm r.1 = 0 := by simp [FreeGroup.norm, hnil]
      rw [hdist_b1, hdist_r, hnorm0] at hr_cone1
      omega
    · have hr1_eq : r.1 = gb * ga ^ j := by
        apply FreeGroup.toWord_injective
        rw [hj]
        have hmk : FreeGroup.mk ((1, true) :: List.replicate j (0, true)) = gb * ga ^ j := by
          have h1 : FreeGroup.mk (List.replicate j (0, true)) = ga ^ j := by
            rw [← FreeGroup.toWord_of_pow (0 : Fin 2) j, FreeGroup.mk_toWord]; rfl
          rw [← h1]
          change FreeGroup.mk ((1, true) :: List.replicate j (0, true)) =
            FreeGroup.mk [(1, true)] * FreeGroup.mk (List.replicate j (0, true))
          rw [FreeGroup.mul_mk]; rfl
        rw [← hmk, FreeGroup.toWord_mk]
        have hred : FreeGroup.IsReduced (((1 : Fin 2), true) :: List.replicate j ((0 : Fin 2), true)) := by
          unfold FreeGroup.IsReduced
          cases j with
          | zero => exact List.isChain_singleton _
          | succ j =>
            have hrep : FreeGroup.IsReduced (List.replicate (j + 1) ((0 : Fin 2), true)) :=
              FreeGroup.isReduced_iff_reduce_eq.mpr (FreeGroup.reduce_replicate (j + 1) ((0 : Fin 2), true))
            unfold FreeGroup.IsReduced at hrep
            simp only [List.replicate_succ] at hrep ⊢
            exact List.isChain_cons_cons.mpr ⟨by simp, hrep⟩
        exact (FreeGroup.isReduced_iff_reduce_eq.mp hred).symm
      have hnorm_r1 : FreeGroup.norm r.1 = j + 1 := by simp [FreeGroup.norm, hj]
      have hnoB_aj : ¬ hasB (ga ^ j) := by
        unfold hasB
        rw [show (ga ^ j).toWord = List.replicate j (0, true) from FreeGroup.toWord_of_pow 0 j]
        simp
      have hnorm_aj : FreeGroup.norm (ga ^ j) = j := FreeGroup.norm_of_pow 0 j
      rcases Int.units_eq_one_or r.2 with hr2 | hr2
      · rw [hdist_bm, hdist_r, hnorm_r1, cayley_dist_eq_one] at hr_conem
        have hmul : (gb, (-1 : ℤˣ))⁻¹ * r = (ga ^ j, (-1 : ℤˣ)) := by
          apply Prod.ext
          · change gb⁻¹ * r.1 = ga ^ j; rw [hr1_eq]; group
          · simp [hr2]
        rw [hmul, dist_eq_D] at hr_conem
        simp [D, hnoB_aj, hne1, hnorm_aj] at hr_conem
        omega
      · rw [hdist_b1, hdist_r, hnorm_r1, cayley_dist_eq_one] at hr_cone1
        have hmul : (gb, (1 : ℤˣ))⁻¹ * r = (ga ^ j, (-1 : ℤˣ)) := by
          apply Prod.ext
          · change gb⁻¹ * r.1 = ga ^ j; rw [hr1_eq]; group
          · simp [hr2]
        rw [hmul, dist_eq_D] at hr_cone1
        simp [D, hnoB_aj, hne1, hnorm_aj] at hr_cone1
        omega
    · have hr1_eq : r.1 = gb * ga ^ k * gb := by
        apply FreeGroup.toWord_injective
        rw [hfull, toWord_ba_pow_b k]
      rw [Finset.mem_image]
      exact ⟨r, hr_mem, hr1_eq⟩
  have hinj : Function.Injective (fun k : ℕ => gb * ga ^ k * gb) := by
    intro k₁ k₂ heq
    have h1 : FreeGroup.norm (gb * ga ^ k₁ * gb) = k₁ + 2 := by
      simp [FreeGroup.norm, toWord_ba_pow_b]
    have h2 : FreeGroup.norm (gb * ga ^ k₂ * gb) = k₂ + 2 := by
      simp [FreeGroup.norm, toWord_ba_pow_b]
    dsimp only at heq
    rw [heq] at h1
    omega
  have hinf : (Set.range (fun k : ℕ => gb * ga ^ k * gb)).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun k : ℕ => gb * ga ^ k * gb) ⊆
      ((roots.image Prod.fst : Finset F2) : Set F2) := by
    rintro _ ⟨k, rfl⟩
    exact hmem_root k
  exact hinf ((roots.image Prod.fst).finite_toSet.subset hsub)

end OMA.S_mo_284442_Proof

theorem OMA.solution : type_of% @OMA.S_mo_284442.main :=
  OMA.S_mo_284442_Proof.refutation
