import FormalConjectures.ErdosProblems.«597»

/-!
A ZFC counterexample to Erdős Problem 597 (Howe, Huffman, Kohlmeyer, Kruer 2026):
the tree `List ω₁` is `K₄`-free and `K_{ℵ₀,ℵ₀}`-free of cardinality `ℵ₁`, yet fails
`ω₁² → (ω₁·ω, G)²` against the nested-interval graph on `ω₁ ×ₗ ω₁`.
-/

section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal

private abbrev W := (ω₁ : Ordinal.{0}).ToType

private def G : SimpleGraph (List W) where
  Adj x y := (∃ i, x = i :: y) ∨ ∃ i, y = i :: x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> simpa using congrArg List.length h⟩

private def ins (x y : W ×ₗ W) : Prop :=
  (ofLex x).1 < (ofLex y).1 ∧ (ofLex y).1 < (ofLex y).2 ∧ (ofLex y).2 < (ofLex x).2

private def host : SimpleGraph (W ×ₗ W) where
  Adj x y := ins x y ∨ ins y x
  symm.symm _ _ := Or.symm
  loopless.irrefl _ h := h.elim (fun p => lt_irrefl _ p.1) (fun p => lt_irrefl _ p.1)

private theorem ic (a : W) : (Iic a).Countable := by
  have h : (Iio a).Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
    Cardinal.lt_aleph_one_iff.mp <| by simpa [W] using Cardinal.mk_Iio_lt a (by simp [W])
  simpa only [Iio_insert] using h.insert a

private theorem uncW : ¬ (univ : Set W).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, mk_univ, mk_toType, card_omega]
  exact not_le.mpr aleph0_lt_aleph_one

theorem OMA.disproof : ¬ (type_of% @Erdos597.erdos_597) := by
  classical
  intro universal
  have ucn {x y z w : List W} (hne : x ≠ y) (hxz : G.Adj x z)
      (hyz : G.Adj y z) (hxw : G.Adj x w) (hyw : G.Adj y w) : z = w := by
    have lg {a b c : List W} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
        a.length < b.length ∨ a.length < c.length := by
      rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hac with ⟨_, h⟩ | ⟨_, rfl⟩ <;> simp_all
    by_contra hzw
    have := lg hxz hxw hzw; have := lg hyz hyw hzw
    have := lg hxz.symm hyz.symm hne; have := lg hxw.symm hyw.symm hne; omega
  have hcard : #(List W) ≤ ℵ_ 1 := (mk_list_le_max W).trans <| by
    rw [mk_toType, card_omega, max_eq_right (aleph0_le_aleph 1)]
  have hcf : G.CliqueFree 4 := by
    rw [SimpleGraph.cliqueFree_iff, isEmpty_iff]
    intro f
    have adj (i j : Fin 4) (h : i ≠ j) := f.toHom.map_adj h
    exact (by decide : (2 : Fin 4) ≠ 3) (f.toEmbedding.injective (ucn
      (fun e => (by decide : (0 : Fin 4) ≠ 1) (f.toEmbedding.injective e))
      (adj 0 2 (by decide)) (adj 1 2 (by decide)) (adj 0 3 (by decide)) (adj 1 3 (by decide))))
  have hrect : ¬ ∃ A B : Set (List W), Disjoint A B ∧ A.Infinite ∧ B.Infinite ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    rintro ⟨A, B, _, ha, hb, hc⟩
    obtain ⟨x, hx⟩ := ha.nonempty; obtain ⟨y, hy, hyx⟩ := ha.exists_notMem_finset {x}
    obtain ⟨z, hz⟩ := hb.nonempty; obtain ⟨w, hw, hwz⟩ := hb.exists_notMem_finset {z}
    exact hwz (Finset.mem_singleton.mpr (ucn (by simpa using hyx)
      (hc y hy w hw) (hc x hx w hw) (hc y hy z hz) (hc x hx z hz)))
  have ht : typeLT (W ×ₗ W) = typeLT ((ω₁ ^ (2 : ℕ) : Ordinal.{0}).ToType) := by
    change type (Prod.Lex (α := W) (β := W) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]; simp [pow_two]
  obtain ⟨e₀⟩ := Ordinal.type_eq.mp ht
  let blue := host.comap e₀.symm
  rcases universal (List W) G hcard hcf hrect blueᶜ blue isCompl_compl.symm with ⟨s, hs, htype⟩ | ⟨f, hf, hmap⟩
  · have same : typeLT (ℕ ×ₗ W) = typeLT s := by
      rw [htype]
      exact (type_prod_lex (α := W) (β := ℕ) (· < ·) (· < ·)).trans
        (congrArg₂ _ (type_toType _) type_nat_lt)
    obtain ⟨e⟩ := Ordinal.type_eq.mp same
    let p (n : ℕ) (x : W) := e (toLex (n, x))
    let f (n : ℕ) (x : W) : W ×ₗ W := e₀.symm (p n x).1
    have inj (n : ℕ) : Function.Injective (f n) := fun _ _ h =>
      congrArg (fun q : ℕ ×ₗ W => (ofLex q).2) (e.injective (Subtype.ext (e₀.symm.injective h)))
    have ord {i j : ℕ} (lt : i < j) (x y : W) : f i x < f j y :=
      e₀.symm.map_rel_iff.mpr (e.map_rel_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl lt)))
    let R (n : ℕ) (a : W) := {b : W | toLex (a, b) ∈ range (f n)}
    have erow (n : ℕ) : ∃ a : W, ¬ (R n a).Countable := by
      by_contra! all
      obtain ⟨x₀⟩ : Nonempty W := nonempty_toType_iff.mpr (omega_pos 1).ne'
      have cnt : (range (f n)).Countable :=
        ((ic (ofLex (f (n + 1) x₀)).1).biUnion fun a _ => (all a).image fun b => toLex (a, b)).mono <| by
          rintro _ ⟨x, rfl⟩
          exact mem_iUnion₂.mpr ⟨_, Prod.Lex.monotone_fst _ _ (ord (Nat.lt_succ_self n) x x₀).le, _, ⟨x, rfl⟩, rfl⟩
      exact uncW (countable_of_injective_of_countable_image (inj n).injOn (by simpa using cnt))
    obtain ⟨a, ha⟩ := erow 0; obtain ⟨r, hr⟩ := erow 1
    have har : a < r := by
      by_contra bad
      obtain ⟨b, y, hy⟩ : (R 1 r).Nonempty := nonempty_iff_ne_empty.mpr fun h => hr (h ▸ countable_empty)
      exact ha <| (ic b).mono fun c ⟨x, hx⟩ => by
        have bf := ord (by decide : 0 < 1) x y; rw [hx, hy] at bf
        exact (Prod.Lex.toLex_lt_toLex.mp bf).elim (fun h => (bad h).elim) fun h => h.2.le
    have unb {X : Set W} (hX : ¬ X.Countable) (u : W) : ∃ b ∈ X, u < b := by
      by_contra! h; exact hX ((ic u).mono h)
    obtain ⟨v, ⟨y, hy⟩, hrv⟩ := unb hr r
    obtain ⟨b, ⟨x, hx⟩, hvb⟩ := unb ha v
    have edge : host.Adj (f 0 x) (f 1 y) := by rw [hx, hy]; exact Or.inl ⟨har, hrv, hvb⟩
    have hne : (p 0 x).1 ≠ (p 1 y).1 := fun h => edge.ne (congrArg e₀.symm h)
    exact ((blue.compl_adj _ _).mp (hs (p 0 x).2 (p 1 y).2 hne)).2 edge
  · let g := e₀.symm ∘ f
    let row (t : List W) := (ofLex (g t)).1
    let t := Function.argmin row
    let b := (ofLex (g t)).2
    have hc : (toLex '' ((Iic b) ×ˢ (Iic b))).Countable := ((ic b).prod (ic b)).image toLex
    refine uncW ((hc.preimage ((e₀.symm.injective.comp hf).comp
      (fun _ _ eq => (List.cons.inj eq).1 : Function.Injective (· :: t)))).mono fun a _ => ?_)
    rcases hmap t (a :: t) (Or.inr ⟨a, rfl⟩) with h | h
    · exact ⟨ofLex (g (a :: t)), ⟨(h.2.1.trans h.2.2).le, h.2.2.le⟩, rfl⟩
    · exact (Function.not_lt_argmin row (a :: t) h.1).elim

end
