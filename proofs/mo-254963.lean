import OMAStatements.S_mo_254963
import Mathlib

/-!
A bounded-degree triangle-free graph provides a base layer. To add an earlier
layer, take many disjoint copies of the later graph and attach copies of the
base graph for every possible choice of their forward neighbors. Each new
copy uses distinct later copies for all its neighbor choices. In any coloring,
some later copies have identical colorings, so one new copy must avoid an
entire common palette. Iterating gives an arbitrarily large constant multiple
of d / log d while the forward degrees stay below the decay bound.
-/

open SimpleGraph

namespace GraphGadget

variable {α β : Type} [Fintype α] [Fintype β]

abbrev OldCount (α β : Type) [Fintype α] [Fintype β] (q m : ℕ) :=
  m ^ Fintype.card β * Fintype.card (α × Fin q) + 1

abbrev Old (α β : Type) [Fintype α] [Fintype β] (q m : ℕ) :=
  Fin (OldCount α β q m) × β

abbrev Code (α β : Type) [Fintype α] [Fintype β] (q m : ℕ) :=
  ((α × Fin q) ↪ Fin (OldCount α β q m)) × (Fin q → β)

abbrev New (α β : Type) [Fintype α] [Fintype β] (q m : ℕ) :=
  Code α β q m × α

private def Cross {q m : ℕ} (x : New α β q m) (y : Old α β q m) : Prop :=
  ∃ j : Fin q, x.1.1 (x.2, j) = y.1 ∧ x.1.2 j = y.2

def combine (G : SimpleGraph α) (H : SimpleGraph β) (q m : ℕ) :
    SimpleGraph (New α β q m ⊕ Old α β q m) where
  Adj
    | .inl x, .inl y => x.1 = y.1 ∧ G.Adj x.2 y.2
    | .inr x, .inr y => x.1 = y.1 ∧ H.Adj x.2 y.2
    | .inl x, .inr y => Cross x y
    | .inr x, .inl y => Cross y x
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.loopless.irrefl _ h.2
    · exact H.loopless.irrefl _ h.2⟩

private theorem noTriangle {γ : Type} {G : SimpleGraph γ} (h : G.CliqueFree 3)
    {a b c : γ} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply h {a, b, c}
  have hab' := hab.ne
  have hac' := hac.ne
  have hbc' := hbc.ne
  refine ⟨?_, by simp [hab', hac', hbc']⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)

private theorem crossOld {H : SimpleGraph β} {q m : ℕ}
    {x : New α β q m} {y z : Old α β q m}
    (hxy : Cross x y) (hxz : Cross x z) (hyz : y.1 = z.1 ∧ H.Adj y.2 z.2) : False := by
  obtain ⟨j, hj, hj'⟩ := hxy
  obtain ⟨k, hk, hk'⟩ := hxz
  have h : (x.2, j) = (x.2, k) := x.1.1.injective (hj.trans (hyz.1.trans hk.symm))
  have hjk : j = k := congrArg Prod.snd h
  rw [hjk] at hj'
  exact hyz.2.ne (hj'.symm.trans hk')

private theorem crossNew {G : SimpleGraph α} {q m : ℕ}
    {x y : New α β q m} {z : Old α β q m}
    (hxy : x.1 = y.1 ∧ G.Adj x.2 y.2) (hxz : Cross x z) (hyz : Cross y z) : False := by
  obtain ⟨j, hj, _⟩ := hxz
  obtain ⟨k, hk, _⟩ := hyz
  rw [← hxy.1] at hk
  have h := x.1.1.injective (hj.trans hk.symm)
  exact hxy.2.ne (congrArg Prod.fst h)

theorem combine_triangleFree {G : SimpleGraph α} {H : SimpleGraph β}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) (q m : ℕ) :
    (combine G H q m).CliqueFree 3 := by
  rw [cliqueFree_iff]
  refine ⟨fun f => ?_⟩
  have h01 : (combine G H q m).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
  have h02 : (combine G H q m).Adj (f 0) (f 2) := f.toHom.map_adj (by decide)
  have h12 : (combine G H q m).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
  cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;>
    rw [h₀, h₁] at h01 <;> rw [h₀, h₂] at h02 <;> rw [h₁, h₂] at h12
  · exact noTriangle hG h01.2 h02.2 h12.2
  · exact crossNew (G := G) h01 h02 h12
  · exact crossNew (G := G) h02 h01 h12
  · exact crossOld (H := H) h01 h02 h12
  · exact crossNew (G := G) h12 h01 h02
  · exact crossOld (H := H) h01 h12 h02
  · exact crossOld (H := H) h02 h12 h01
  · exact noTriangle hH h01.2 h02.2 h12.2

theorem combine_coloring {G : SimpleGraph α} {H : SimpleGraph β} {q m l : ℕ}
    (hH : ∀ a ≤ m, H.Colorable a → q ≤ a) (hl : l ≤ m)
    (C : (combine G H q m).Coloring (Fin l)) :
    ∃ a, G.Colorable a ∧ a + q ≤ l := by
  classical
  let f : Fin (OldCount α β q m) → (β → Fin l) := fun i v => C (.inr (i, v))
  obtain ⟨p, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f)
    (n := Fintype.card (α × Fin q)) (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, OldCount]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _)))
  let F := (Finset.univ.filter (fun i => f i = p) : Finset (Fin (OldCount α β q m)))
  have hF : Fintype.card (α × Fin q) ≤ Fintype.card F := by
    rw [Fintype.card_coe]
    exact hp.le
  let e : (α × Fin q) ↪ F := (Function.Embedding.nonempty_of_card_le hF).some
  let pick : (α × Fin q) ↪ Fin (OldCount α β q m) := e.trans (Function.Embedding.subtype _)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hp)
  have hpi : f i = p := (Finset.mem_filter.mp hi).2
  have hpvalid {v w : β} (h : H.Adj v w) : p v ≠ p w := by
    rw [← hpi]
    exact C.valid (show (combine G H q m).Adj (.inr (i, v)) (.inr (i, w)) from ⟨rfl, h⟩)
  let colors := Finset.univ.image p
  have hcs : Fintype.card colors ≤ l := by
    rw [Fintype.card_coe]
    simpa using Finset.card_le_univ colors
  have hcolors : q ≤ Fintype.card colors :=
    hH _ (hcs.trans hl) ((show H.Coloring colors from
      .mk (fun v => ⟨p v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
        (fun h he => hpvalid h (congrArg Subtype.val he))).colorable)
  let j : Fin q ↪ colors :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcolors)).some
  have hchoose (k : Fin q) : ∃ v, p v = (j k).val := by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (j k).property
    exact ⟨v, hv⟩
  choose reps hreps using hchoose
  let blocked := Finset.univ.image (fun k => (j k).val)
  have hblocked : blocked.card = q := by
    unfold blocked
    have hinj : Function.Injective (fun k => (j k).val) := Subtype.val_injective.comp j.injective
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let code : Code α β q m := (pick, reps)
  have hfree (v : α) : C (.inl (code, v)) ∉ blocked := by
    intro hv
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hv
    have heq : f (pick (v, k)) = p := (Finset.mem_filter.mp (e (v,k)).property).2
    apply C.valid (show (combine G H q m).Adj
      (.inl (code, v)) (.inr (pick (v, k), reps k)) from ⟨k, rfl, rfl⟩)
    exact hk.symm.trans ((hreps k).symm.trans (congrFun heq (reps k)).symm)
  let c : G.Coloring (blockedᶜ : Finset (Fin l)) :=
    .mk (fun v => ⟨C (.inl (code, v)), by simpa using hfree v⟩) fun {v w} h he =>
      C.valid (show (combine G H q m).Adj (.inl (code, v)) (.inl (code, w)) from ⟨rfl, h⟩)
        (congrArg Subtype.val he)
  refine ⟨_, c.colorable, ?_⟩
  rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hblocked]
  have hqm : q ≤ l := by
    rw [← hblocked]
    simpa using Finset.card_le_card (Finset.subset_univ blocked)
  omega

end GraphGadget

namespace GraphGadget

def LevelBounds {γ : Type} (G : SimpleGraph γ) (b : γ → ℕ) (d M : ℕ) : Prop :=
  ∀ x j, b x ≤ j → {y | G.Adj x y ∧ b y = j}.ncard ≤ if b x = j then d else M

private def levels {α β : Type} [Fintype α] [Fintype β] {q m : ℕ}
    (b : β → ℕ) : New α β q m ⊕ Old α β q m → ℕ :=
  Sum.elim (fun _ => 0) (fun y => b y.2 + 1)

private theorem combine_bounds {α β : Type} [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} {b : β → ℕ} {d q m : ℕ}
    (hG : ∀ x, (G.neighborSet x).ncard ≤ d) (hH : LevelBounds H b d m) (hq : q ≤ m) :
    LevelBounds (combine G H q m) (levels b) d m := by
  intro x j hxj
  rcases x with x | x
  · cases j with
    | zero =>
      have e : {y | (combine G H q m).Adj (.inl x) y ∧ levels b y = 0} =
          (fun y => Sum.inl (x.1, y)) '' G.neighborSet x.2 := by
        ext y
        rcases y with y | y
        · constructor
          · rintro ⟨⟨h₁, h₂⟩, _⟩
            exact ⟨y.2, h₂, congrArg Sum.inl (Prod.ext h₁ rfl)⟩
          · rintro ⟨v, hv, he⟩
            have hy := Sum.inl.inj he
            subst y
            exact ⟨⟨rfl, hv⟩, rfl⟩
        · simp [levels]
      have hinj : Function.Injective (fun y => (Sum.inl (x.1, y) : New α β q m ⊕ Old α β q m)) := by
        intro y z hyz
        simpa using hyz
      rw [e, Set.ncard_image_of_injective _ hinj]
      exact hG x.2
    | succ j =>
      let f : Fin q → New α β q m ⊕ Old α β q m :=
        fun k => .inr (x.1.1 (x.2, k), x.1.2 k)
      have hsub : {y | (combine G H q m).Adj (.inl x) y ∧ levels b y = j + 1} ⊆
          f '' Set.univ := by
        rintro (y | y) ⟨h, hb⟩
        · simp [levels] at hb
        · obtain ⟨k, hk, hk'⟩ := h
          exact ⟨k, trivial, by simp [f, hk, hk']⟩
      simp only [levels, Sum.elim_inl, Nat.zero_ne_add_one, if_false]
      calc _ ≤ (f '' Set.univ).ncard := Set.ncard_le_ncard hsub
        _ ≤ (Set.univ : Set (Fin q)).ncard := Set.ncard_image_le
        _ = q := by simp
        _ ≤ m := hq
  · cases j with
    | zero => simp [levels] at hxj
    | succ j =>
      have e : {y | (combine G H q m).Adj (.inr x) y ∧ levels b y = j + 1} =
          (fun y => Sum.inr (x.1, y)) '' {y | H.Adj x.2 y ∧ b y = j} := by
        ext y
        rcases y with y | y
        · simp [levels]
        · constructor
          · rintro ⟨⟨h₁, h₂⟩, h₃⟩
            exact ⟨y.2, ⟨h₂, Nat.add_right_cancel h₃⟩, congrArg Sum.inr (Prod.ext h₁ rfl)⟩
          · rintro ⟨v, ⟨hv, hb⟩, he⟩
            have hy := Sum.inr.inj he
            subst y
            exact ⟨⟨rfl, hv⟩, congrArg (· + 1) hb⟩
      have hinj : Function.Injective (fun y => (Sum.inr (x.1, y) : New α β q m ⊕ Old α β q m)) := by
        intro y z hyz
        simpa using hyz
      rw [e, Set.ncard_image_of_injective _ hinj]
      simpa [levels] using hH x.2 j (by simpa [levels] using hxj)

theorem manyLayers {α : Type} [Fintype α] (G : SimpleGraph α) (d r m : ℕ)
    (hG : G.CliqueFree 3) (hdeg : ∀ x, (G.neighborSet x).ncard ≤ d)
    (hGchrom : ∀ l, G.Colorable l → r ≤ l) (k : ℕ) :
    ∃ (γ : Type) (_ : Fintype γ) (H : SimpleGraph γ) (b : γ → ℕ),
      (∀ x, b x ≤ k) ∧ H.CliqueFree 3 ∧ LevelBounds H b d m ∧
      ∀ l ≤ m, H.Colorable l → min (k * r) m + r ≤ l := by
  classical
  induction k with
  | zero =>
    refine ⟨α, inferInstance, G, fun _ => 0, fun _ => le_rfl, hG, ?_, ?_⟩
    · intro x j _
      cases j with
      | zero => simpa [SimpleGraph.neighborSet] using hdeg x
      | succ j => simp
    · intro l _ hl
      simpa using hGchrom l hl
  | succ k ih =>
    obtain ⟨γ, I, H, b, hb, hh, hd, hχ⟩ := ih
    let q := min ((k + 1) * r) m
    have hq : q ≤ m := min_le_right _ _
    have hH (l : ℕ) (hl : l ≤ m) (hcl : H.Colorable l) : q ≤ l := by
      have he := hχ l hl hcl
      unfold q
      have hkr : (k + 1) * r = k * r + r := by ring
      rw [hkr]
      rcases le_total (k * r) m with h | h
      · rw [min_eq_left h] at he
        exact (min_le_left _ _).trans he
      · rw [min_eq_right h] at he
        exact (min_le_right _ _).trans (by omega)
    refine ⟨_, inferInstance, combine G H q m, levels b, ?_,
      combine_triangleFree hG hh q m, combine_bounds hdeg hd hq, ?_⟩
    · rintro (x | x)
      · simp [levels]
      · simpa [levels] using Nat.succ_le_succ (hb x.2)
    · intro l hl ⟨C⟩
      obtain ⟨a, ha, hbnd⟩ := combine_coloring hH hl C
      have hra := hGchrom a ha
      change q + r ≤ l
      omega

end GraphGadget


-- The finite graph counting lemmas are adapted from @senamakel’s Erdős 626 lower-bound proof.

open SimpleGraph Finset

namespace BoundedDegreeBase



variable {n R : ℕ}

def key (u v : Fin n) : Fin n × Fin n := (min u v, max u v)

lemma key_comm (u v : Fin n) : key u v = key v u := by simp [key, min_comm, max_comm]

lemma key_eq {a b c d : Fin n} (h : key a b = key c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [min_eq_left hab, min_eq_left hcd] at h1; rw [max_eq_right hab, max_eq_right hcd] at h2
    exact Or.inl ⟨h1, h2⟩
  · rw [min_eq_left hab, min_eq_right hcd] at h1; rw [max_eq_right hab, max_eq_left hcd] at h2
    exact Or.inr ⟨h1, h2⟩
  · rw [min_eq_right hab, min_eq_left hcd] at h1; rw [max_eq_left hab, max_eq_right hcd] at h2
    exact Or.inr ⟨h2, h1⟩
  · rw [min_eq_right hab, min_eq_right hcd] at h1; rw [max_eq_left hab, max_eq_left hcd] at h2
    exact Or.inl ⟨h2, h1⟩

lemma key_of_lt {a b : Fin n} (h : a < b) : key a b = (a, b) := by
  simp [key, min_eq_left h.le, max_eq_right h.le]

/-- The graph whose edge `{u, v}` is present when `g` takes the value `0` at `key u v`. -/
def Gr (g : Fin n × Fin n → Fin R) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (g (key u v)).val = 0

lemma Gr_adj {g : Fin n × Fin n → Fin R} {u v : Fin n} :
    (Gr g).Adj u v ↔ u ≠ v ∧ (g (key u v)).val = 0 := by
  simp only [Gr, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, by rw [key_comm]; exact h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, Or.inl h'⟩

/-- Number of maps `g` with prescribed values (in `A`) on a set `E` of keys. -/
lemma card_constrained (E : Finset (Fin n × Fin n)) (A : Finset (Fin R)) :
    (univ.filter (fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ A)).card * R ^ E.card =
      A.card ^ E.card * R ^ (n * n) := by
  classical
  have hE : E.card ≤ n * n := by
    have := Finset.card_le_univ E; simpa using this
  have hset : univ.filter (fun g : Fin n × Fin n → Fin R => ∀ p ∈ E, g p ∈ A) =
      Fintype.piFinset (fun p => if p ∈ E then A else univ) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h p; split_ifs with hp
      · exact h p hp
      · exact mem_univ _
    · intro h p hp; have := h p; rwa [if_pos hp] at this
  rw [hset, Fintype.card_piFinset]
  have : ∀ p : Fin n × Fin n, ((if p ∈ E then A else univ) : Finset (Fin R)).card =
      if p ∈ E then A.card else R := by
    intro p; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)))
    (fun p => p ∈ E)
  have h2 : (univ.filter (fun p : Fin n × Fin n => p ∈ E)) = E := by ext; simp
  rw [h2] at h1 ⊢
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  rw [mul_assoc, ← pow_add]
  congr 2
  omega


lemma succ_succ_ne {j : ℕ} (k k' : Fin (j + 3)) (h1 : k = k' + 1) (h2 : k + 1 = k') : False := by
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  rw [Fin.val_add_one] at e1 e2
  have hk := k.isLt; have hk' := k'.isLt
  split_ifs at e1 e2 with c1 c2 c2 <;>
    simp only [Fin.ext_iff, Fin.val_last] at c1 c2 <;> omega

open scoped Classical in
/-- Cycle tuples of length `j + 3` in `Gr g`. -/
noncomputable def T (g : Fin n × Fin n → Fin R) (j : ℕ) : Finset (Fin (j + 3) → Fin n) :=
  univ.filter (fun x => Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1)))

lemma keys_inj {j : ℕ} {x : Fin (j + 3) → Fin n} (hx : Function.Injective x) :
    Function.Injective (fun k => key (x k) (x (k + 1))) := by
  intro k k' h
  rcases key_eq h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact hx h1
  · exact (succ_succ_ne k k' (hx h1) (hx h2)).elim

lemma sum_card_T (j : ℕ) :
    (∑ g : Fin n × Fin n → Fin R, (T g j).card) * R ^ (j + 3) ≤ n ^ (j + 3) * R ^ (n * n) := by
  classical
  have hswap : ∑ g : Fin n × Fin n → Fin R, (T g j).card =
      ∑ x : Fin (j + 3) → Fin n, (univ.filter (fun g : Fin n × Fin n → Fin R =>
        Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1)))).card := by
    simp only [T, Finset.card_filter]
    convert Finset.sum_comm
  rw [hswap, Finset.sum_mul]
  have hb : ∀ x : Fin (j + 3) → Fin n, (univ.filter (fun g : Fin n × Fin n → Fin R =>
        Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1)))).card * R ^ (j + 3) ≤
      R ^ (n * n) := by
    intro x
    by_cases hx : Function.Injective x
    · set E := univ.image (fun k => key (x k) (x (k + 1))) with hEdef
      have hEc : E.card = j + 3 := by
        rw [card_image_of_injective _ (keys_inj hx)]; simp
      have hsub : univ.filter (fun g : Fin n × Fin n → Fin R =>
          Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))) ⊆
          univ.filter (fun g : Fin n × Fin n → Fin R =>
            ∀ p ∈ E, g p ∈ univ.filter (fun r : Fin R => r.val = 0)) := by
        intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg ⊢
        intro p hp
        obtain ⟨k, -, rfl⟩ := mem_image.1 hp
        exact (Gr_adj.1 (hg.2 k)).2
      have hc := card_constrained (R := R) E (univ.filter (fun r : Fin R => r.val = 0))
      have hA : (univ.filter (fun r : Fin R => r.val = 0)).card ≤ 1 := by
        apply Finset.card_le_one.2
        intro a ha b hb
        simp only [mem_filter] at ha hb
        exact Fin.ext (ha.2.trans hb.2.symm)
      rw [hEc] at hc
      calc _ ≤ (univ.filter (fun g : Fin n × Fin n → Fin R =>
            ∀ p ∈ E, g p ∈ univ.filter (fun r : Fin R => r.val = 0))).card * R ^ (j + 3) :=
            Nat.mul_le_mul_right _ (card_le_card hsub)
        _ = _ := hc
        _ ≤ 1 ^ (j + 3) * R ^ (n * n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA _)
        _ = R ^ (n * n) := by simp
    · have : univ.filter (fun g : Fin n × Fin n → Fin R =>
          Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1))) = ∅ := by
        ext g; simp [hx]
      rw [this]; simp
  calc ∑ x : Fin (j + 3) → Fin n, (univ.filter (fun g : Fin n × Fin n → Fin R =>
        Function.Injective x ∧ ∀ k, (Gr g).Adj (x k) (x (k + 1)))).card * R ^ (j + 3)
        ≤ ∑ _x : Fin (j + 3) → Fin n, R ^ (n * n) :=
        Finset.sum_le_sum fun x _ => hb x
    _ = n ^ (j + 3) * R ^ (n * n) := by simp



open scoped Classical in
/-- Vertices that begin a directed traversal of a triangle. -/
noncomputable def D (g : Fin n × Fin n → Fin R) : Finset (Fin n) :=
  (T g 0).image (fun x => x 0)

open scoped Classical in
noncomputable def incident (g : Fin n × Fin n → Fin R) (u : Fin n) : Finset (Fin n) :=
  univ.filter fun v => (Gr g).Adj u v

lemma sum_incident (hR : 0 < R) :
    (∑ g : Fin n × Fin n → Fin R, ∑ u : Fin n, (incident g u).card) * R ≤
      n * n * R ^ (n * n) := by
  classical
  have hsingle (u v : Fin n) :
      (univ.filter (fun g : Fin n × Fin n → Fin R => (Gr g).Adj u v)).card * R ≤
        R ^ (n * n) := by
    let A : Finset (Fin R) := {⟨0, hR⟩}
    have hsub : univ.filter (fun g : Fin n × Fin n → Fin R => (Gr g).Adj u v) ⊆
        univ.filter (fun g : Fin n × Fin n → Fin R => ∀ p ∈ ({key u v} : Finset (Fin n × Fin n)), g p ∈ A) := by
      intro g hg
      simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hg ⊢
      exact mem_singleton.mpr (Fin.ext (Gr_adj.mp hg).2)
    exact (Nat.mul_le_mul_right R (card_le_card hsub)).trans_eq
      (by simpa [A] using card_constrained (R := R) {key u v} A)
  have hswap : ∑ g : Fin n × Fin n → Fin R, ∑ u : Fin n, (incident g u).card =
      ∑ u : Fin n, ∑ v : Fin n,
        (univ.filter (fun g : Fin n × Fin n → Fin R => (Gr g).Adj u v)).card := by
    simp only [incident, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [hswap, Finset.sum_mul]
  calc ∑ u : Fin n, (∑ v : Fin n, (univ.filter
         (fun g : Fin n × Fin n → Fin R => (Gr g).Adj u v)).card) * R
      ≤ ∑ _u : Fin n, ∑ _v : Fin n, R ^ (n * n) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ => hsingle u v
    _ = _ := by simp [mul_assoc]


 /-- Ordered pairs `a < b` of a set. -/
def I (S : Finset (Fin n)) : Finset (Fin n × Fin n) := (S ×ˢ S).filter (fun p => p.1 < p.2)

lemma two_mul_card_I (S : Finset (Fin n)) : 2 * (I S).card = S.card * S.card - S.card := by
  classical
  rw [← Finset.offDiag_card]
  have hsplit : S.offDiag = I S ∪ (S ×ˢ S).filter (fun p => p.2 < p.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, I, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
      · exact ⟨ha, hb, h.ne⟩
      · exact ⟨ha, hb, h.ne'⟩
  have hdisj : Disjoint (I S) ((S ×ˢ S).filter (fun p => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [I, mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hswap : ((S ×ˢ S).filter (fun p => p.2 < p.1)).card = (I S).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · rintro ⟨a, b⟩ h; simp only [I, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · rintro ⟨a, b⟩ h
      refine ⟨(b, a), ?_, rfl⟩
      simp only [I, mem_filter, mem_product] at h ⊢; exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  rw [hsplit, card_union_of_disjoint hdisj, hswap]; ring

lemma nonzero_of_indep {g : Fin n × Fin n → Fin R} {S : Finset (Fin n)}
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ (Gr g).Adj u v) :
    ∀ p ∈ I S, g p ∈ univ.filter (fun r : Fin R => r.val ≠ 0) := by
  rintro ⟨a, b⟩ hp
  simp only [I, mem_filter, mem_product] at hp
  have := hS a hp.1.1 b hp.1.2
  rw [Gr_adj, key_of_lt hp.2] at this
  simp only [mem_filter, mem_univ, true_and]
  exact fun h => this ⟨hp.2.ne, h⟩

lemma card_nonzero (hR : 0 < R) : (univ.filter (fun r : Fin R => r.val ≠ 0)).card = R - 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin R)))
    (fun r : Fin R => r.val = 0)
  have h2 : (univ.filter (fun r : Fin R => r.val = 0)) = {⟨0, hR⟩} := by
    ext r; simp [Fin.ext_iff]
  rw [h2, card_singleton, card_univ, Fintype.card_fin] at h1
  simp only [ne_eq]
  omega


lemma exists_good (hn : 0 < n) (hR : 0 < R) (t : ℕ)
    (hcyc : 4 * n ^ 3 ≤ n * R ^ 3)
    (hind : 4 * n.choose t * (R - 1) ^ ((t * t - t) / 2) < R ^ ((t * t - t) / 2)) :
    ∃ g : Fin n × Fin n → Fin R, n > 2 * (D g).card ∧
      (∑ u : Fin n, (incident g u).card) * R < 4 * n * n ∧
      ∀ S : Finset (Fin n), S.card = t → ¬ ∀ p ∈ I S, g p ∈ univ.filter (fun r : Fin R => r.val ≠ 0) := by
  classical
  set N := n * n
  set e := (t * t - t) / 2 with he
  have hsumD : 4 * ∑ g : Fin n × Fin n → Fin R, (D g).card ≤ n * R ^ N := by
    apply Nat.le_of_mul_le_mul_right (c := R ^ 3) _ (pow_pos hR _)
    calc (4 * ∑ g : Fin n × Fin n → Fin R, (D g).card) * R ^ 3
        = 4 * ((∑ g : Fin n × Fin n → Fin R, (D g).card) * R ^ 3) := by ring
      _ ≤ 4 * ((∑ g : Fin n × Fin n → Fin R, (T g 0).card) * R ^ 3) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun _ _ => card_image_le))
      _ ≤ 4 * (n ^ 3 * R ^ N) := Nat.mul_le_mul_left _ (sum_card_T 0)
      _ = (4 * n ^ 3) * R ^ N := by ring
      _ ≤ (n * R ^ 3) * R ^ N := Nat.mul_le_mul_right _ hcyc
      _ = n * R ^ N * R ^ 3 := by ring

  set bad1 := univ.filter (fun g : Fin n × Fin n → Fin R => n ≤ 2 * (D g).card)
  have hb1 : 2 * bad1.card ≤ R ^ N := by
    have h1 : n * bad1.card ≤ ∑ g ∈ bad1, 2 * (D g).card := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun g hg => (mem_filter.1 hg).2
    have h2 : ∑ g ∈ bad1, 2 * (D g).card ≤ ∑ g : Fin n × Fin n → Fin R, 2 * (D g).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h2' : ∑ g : Fin n × Fin n → Fin R, 2 * (D g).card =
        2 * ∑ g : Fin n × Fin n → Fin R, (D g).card := by rw [Finset.mul_sum]
    have h3 : n * (2 * bad1.card) ≤ n * R ^ N := by
      have : n * (2 * bad1.card) = 2 * (n * bad1.card) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h3 hn
  set bad2 := univ.filter (fun g : Fin n × Fin n → Fin R => ∃ S ∈ powersetCard t (univ : Finset (Fin n)),
    ∀ p ∈ I S, g p ∈ univ.filter (fun r : Fin R => r.val ≠ 0))
  have hb2 : 4 * bad2.card < R ^ N := by
    have hsub : bad2 ⊆ (powersetCard t (univ : Finset (Fin n))).biUnion (fun S =>
        univ.filter (fun g : Fin n × Fin n → Fin R =>
          ∀ p ∈ I S, g p ∈ univ.filter (fun r : Fin R => r.val ≠ 0))) := by
      intro g hg
      obtain ⟨S, hS, hp⟩ := (mem_filter.1 hg).2
      exact mem_biUnion.2 ⟨S, hS, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    have heach : ∀ S ∈ powersetCard t (univ : Finset (Fin n)),
        (univ.filter (fun g : Fin n × Fin n → Fin R =>
          ∀ p ∈ I S, g p ∈ univ.filter (fun r : Fin R => r.val ≠ 0))).card * R ^ e =
        (R - 1) ^ e * R ^ N := by
      intro S hS
      have hSc : S.card = t := (mem_powersetCard.1 hS).2
      have hIc : (I S).card = e := by
        have := two_mul_card_I S; rw [hSc] at this; rw [he]; omega
      have := card_constrained (R := R) (I S) (univ.filter (fun r : Fin R => r.val ≠ 0))
      rwa [card_nonzero hR, hIc] at this
    have h1 : bad2.card * R ^ e ≤ n.choose t * ((R - 1) ^ e * R ^ N) := by
      calc bad2.card * R ^ e ≤ (∑ S ∈ powersetCard t (univ : Finset (Fin n)),
            (univ.filter (fun g : Fin n × Fin n → Fin R =>
              ∀ p ∈ I S, g p ∈ univ.filter (fun r : Fin R => r.val ≠ 0))).card) * R ^ e :=
            Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
        _ = ∑ S ∈ powersetCard t (univ : Finset (Fin n)), (R - 1) ^ e * R ^ N := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl heach
        _ = n.choose t * ((R - 1) ^ e * R ^ N) := by simp
    have hpos : 0 < R ^ e := pow_pos hR _
    have h2 : 4 * bad2.card * R ^ e < R ^ N * R ^ e := by
      calc 4 * bad2.card * R ^ e = 4 * (bad2.card * R ^ e) := by ring
        _ ≤ 4 * (n.choose t * ((R - 1) ^ e * R ^ N)) := Nat.mul_le_mul_left _ h1
        _ = (4 * n.choose t * (R - 1) ^ e) * R ^ N := by ring
        _ < R ^ e * R ^ N := Nat.mul_lt_mul_of_pos_right hind (pow_pos hR _)
        _ = R ^ N * R ^ e := by ring
    exact Nat.lt_of_mul_lt_mul_right h2

  set bad3 := univ.filter (fun g : Fin n × Fin n → Fin R =>
    4 * n * n ≤ (∑ u : Fin n, (incident g u).card) * R)
  have hb3 : 4 * bad3.card ≤ R ^ N := by
    have h1 : ∑ g ∈ bad3, 4 * n * n ≤
        ∑ g ∈ bad3, (∑ u : Fin n, (incident g u).card) * R :=
      Finset.sum_le_sum fun _ hg => (mem_filter.1 hg).2
    have h2 : ∑ g ∈ bad3, (∑ u : Fin n, (incident g u).card) * R ≤
        ∑ g : Fin n × Fin n → Fin R, (∑ u : Fin n, (incident g u).card) * R :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3 := sum_incident (n := n) hR
    rw [Finset.sum_mul] at h3
    simp only [sum_const, smul_eq_mul] at h1
    apply Nat.le_of_mul_le_mul_right (c := n * n) _ (Nat.mul_pos hn hn)
    calc (4 * bad3.card) * (n * n) = bad3.card * (4 * n * n) := by ring
      _ ≤ _ := h1.trans (h2.trans h3)
      _ = R ^ N * (n * n) := by ring
  have hlt : (bad1 ∪ bad2 ∪ bad3).card < (univ : Finset (Fin n × Fin n → Fin R)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_prod]
    simp only [Fintype.card_fin]
    change _ < R ^ N
    have := card_union_le bad1 bad2
    have := card_union_le (bad1 ∪ bad2) bad3
    omega
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨g, ?_, ?_, ?_⟩
  · by_contra h
    exact hg (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by omega⟩)))
  · by_contra h
    exact hg (mem_union_right _ (mem_filter.2 ⟨mem_univ _, by omega⟩))
  · intro S hS hp
    exact hg (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, S, mem_powersetCard.2
      ⟨subset_univ _, hS⟩, hp⟩)))

lemma numB (n R t : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) (ht3 : 3 ≤ t)
    (ht : 2 * (R : ℝ) * (Real.log n + 1) ≤ (t : ℝ) - 1) :
    4 * n.choose t * (R - 1) ^ ((t * t - t) / 2) < R ^ ((t * t - t) / 2) := by
  set e := (t * t - t) / 2 with he
  have he2 : 2 * e = t * t - t := by
    rw [he]; apply Nat.two_mul_div_two_of_even
    have := Nat.even_mul_pred_self t
    rwa [Nat.mul_sub_one] at this
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRpos : (0 : ℝ) < R := by linarith
  have hxR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have heR : 2 * (e : ℝ) = t * t - t := by
    have : t ≤ t * t := Nat.le_mul_self t
    have h := congrArg (fun k : ℕ => (k : ℝ)) he2
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    rw [h, Nat.cast_sub this]; push_cast; ring
  set L := Real.log n
  have hL0 : 0 ≤ L := Real.log_nonneg hxR
  have heR2 : (t : ℝ) * (L + 1) ≤ e / R := by
    rw [le_div_iff₀ hRpos]; nlinarith
  have hcast : ((R - 1 : ℕ) : ℝ) = R - 1 := by rw [Nat.cast_sub hR]; simp
  suffices h : 4 * (n.choose t : ℝ) * ((R : ℝ) - 1) ^ e < (R : ℝ) ^ e by
    rw [← hcast] at h; exact_mod_cast h
  have hch : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
  have hxt : (n : ℝ) ^ t = Real.exp (t * L) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hb0 : 0 ≤ 1 - 1 / (R : ℝ) := by
    rw [sub_nonneg, div_le_one hRpos]; exact hRR
  have hb1 : 1 - 1 / (R : ℝ) ≤ Real.exp (-(1 / (R : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (R : ℝ))); linarith
  have hpow : (1 - 1 / (R : ℝ)) ^ e ≤ Real.exp (-(e / (R : ℝ))) := by
    calc (1 - 1 / (R : ℝ)) ^ e ≤ Real.exp (-(1 / (R : ℝ))) ^ e := pow_le_pow_left₀ hb0 hb1 e
      _ = Real.exp (-(e / (R : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hfac : (R : ℝ) - 1 = R * (1 - 1 / R) := by field_simp
  have h3 : Real.exp (t * L) * Real.exp (-(e / (R : ℝ))) ≤ Real.exp (-3) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have h4 : 4 * Real.exp (-3) < 1 := by
    have := Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg]
    have hp : 0 < Real.exp 3 := Real.exp_pos 3
    rw [mul_inv_lt_iff₀ hp]; linarith
  have hRe : 0 < (R : ℝ) ^ e := pow_pos hRpos e
  rw [hfac, mul_pow]
  calc 4 * (n.choose t : ℝ) * ((R : ℝ) ^ e * (1 - 1 / (R : ℝ)) ^ e)
      ≤ 4 * Real.exp (t * L) * ((R : ℝ) ^ e * Real.exp (-(e / (R : ℝ)))) := by
        rw [← hxt]; gcongr
    _ = (R : ℝ) ^ e * (4 * (Real.exp (t * L) * Real.exp (-(e / (R : ℝ))))) := by ring
    _ ≤ (R : ℝ) ^ e * (4 * Real.exp (-3)) := by gcongr
    _ < (R : ℝ) ^ e * 1 := mul_lt_mul_of_pos_left h4 hRe
    _ = (R : ℝ) ^ e := mul_one _



end BoundedDegreeBase

namespace BoundedDegreeBase

theorem base (s : ℕ) (hs : 4 ≤ s) (hlog : 1 ≤ Real.log s) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      (∀ v, (G.neighborSet v).ncard ≤ 16 * s) ∧
      ∀ l, G.Colorable l → (16 * (s : ℝ)) ≤ 704 * l * Real.log (16 * s) := by
  classical
  let n := s ^ 4
  let R := s ^ 3
  let t := ⌈2 * (R : ℝ) * (Real.log n + 1)⌉₊ + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hnRs : n = R * s := by dsimp [n, R]; ring
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hlogn : Real.log n = 4 * Real.log s := by
    dsimp [n]
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have htlo : 2 * (R : ℝ) * (Real.log n + 1) ≤ (t : ℝ) - 1 := by
    dsimp [t]
    push_cast
    simpa using Nat.le_ceil (2 * (R : ℝ) * (Real.log n + 1))
  have ht3 : 3 ≤ t := by
    have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
    rw [hlogn] at htlo
    have ht : (3 : ℝ) ≤ t := by nlinarith [mul_nonneg (sub_nonneg.mpr hRR) (sub_nonneg.mpr hlog)]
    exact_mod_cast ht
  have hcyc : 4 * n ^ 3 ≤ n * R ^ 3 := by
    calc 4 * n ^ 3 ≤ s * n ^ 3 := Nat.mul_le_mul_right _ hs
      _ = n * R ^ 3 := by dsimp [n, R]; ring
  obtain ⟨g, hD, hedges, hind⟩ :=
    exists_good hn hR t hcyc (numB n R t hn hR ht3 htlo)
  have hsum : (∑ u : Fin n, (incident g u).card) < 4 * n * s := by
    apply Nat.lt_of_mul_lt_mul_right (a := R)
    calc (∑ u : Fin n, (incident g u).card) * R < 4 * n * n := hedges
      _ = (4 * n * s) * R := by nth_rw 2 [hnRs]; ring
  let heavy := univ.filter (fun u => 16 * s < (incident g u).card)
  have hheavy : 4 * heavy.card < n := by
    have hsmall : ∑ _u ∈ heavy, 16 * s ≤ ∑ u ∈ heavy, (incident g u).card :=
      sum_le_sum fun u hu => (mem_filter.mp hu).2.le
    have hdom : ∑ u ∈ heavy, (incident g u).card ≤ ∑ u : Fin n, (incident g u).card :=
      sum_le_sum_of_subset (subset_univ _)
    simp only [sum_const, smul_eq_mul] at hsmall
    apply Nat.lt_of_mul_lt_mul_right (a := 4 * s)
    calc 4 * heavy.card * (4 * s) = heavy.card * (16 * s) := by ring
      _ ≤ _ := hsmall.trans hdom
      _ < _ := hsum
      _ = n * (4 * s) := by ring
  let bad := D g ∪ heavy
  have hbad : 4 * bad.card < 3 * n := by
    have hle : bad.card ≤ (D g).card + heavy.card := card_union_le _ _
    omega
  let G : SimpleGraph (Fin n) :=
    fromRel fun u v => (Gr g).Adj u v ∧ u ∉ bad ∧ v ∉ bad
  have hG {u v} : G.Adj u v ↔ (Gr g).Adj u v ∧ u ∉ bad ∧ v ∉ bad := by
    simp only [G, fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · intro h
      exact ⟨h.1.ne, Or.inl h⟩
  refine ⟨n, G, ?_, ?_, ?_⟩
  · rw [cliqueFree_iff]
    refine ⟨fun f => ?_⟩
    have hf (k : Fin (0 + 3)) : G.Adj (f k) (f (k + 1)) := by
      apply f.toHom.map_adj
      fin_cases k <;> decide
    have hfT : (fun k => f k) ∈ T g 0 :=
      mem_filter.mpr ⟨mem_univ _, f.injective, fun k => (hG.mp (hf k)).1⟩
    exact (hG.mp (hf 0)).2.1 (mem_union_left heavy (mem_image_of_mem _ hfT))
  · intro u
    by_cases hu : u ∈ heavy
    · have he : G.neighborSet u = ∅ := by
        ext v
        simp only [mem_neighborSet, hG, Set.mem_empty_iff_false, iff_false]
        exact fun h => h.2.1 (mem_union_right _ hu)
      simp [he]
    · have hsub : G.neighborSet u ⊆ (incident g u : Set (Fin n)) :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, (hG.mp hv).1⟩
      have hinc : (incident g u).card ≤ 16 * s := by
        simpa [heavy, not_lt] using hu
      calc (G.neighborSet u).ncard ≤ (incident g u : Set (Fin n)).ncard :=
        Set.ncard_le_ncard hsub
        _ = (incident g u).card := by simp
        _ ≤ _ := hinc
  · intro l ⟨C⟩
    let K := (univ : Finset (Fin n)) \ bad
    have hKc : K.card = n - bad.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hclass (i : Fin l) : (K.filter (fun v => C v = i)).card ≤ t - 1 := by
      by_contra hcon
      obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq
        (show t ≤ (K.filter (fun v => C v = i)).card by omega)
      apply hind S hSc
      apply nonzero_of_indep
      intro u hu v hv hadj
      have hu' := hS hu
      have hv' := hS hv
      simp only [K, mem_filter, mem_sdiff, mem_univ, true_and] at hu' hv'
      exact C.valid (hG.mpr ⟨hadj, hu'.1, hv'.1⟩) (hu'.2.trans hv'.2.symm)
    have hKle : K.card ≤ l * (t - 1) := by
      rw [card_eq_sum_card_fiberwise (f := fun v => C v) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
      calc ∑ i : Fin l, (K.filter (fun v => C v = i)).card ≤ ∑ _i : Fin l, (t - 1) :=
        sum_le_sum fun i _ => hclass i
        _ = _ := by simp
    have hlt : n < 4 * (l * (t - 1)) := by omega
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hltR : (n : ℝ) < 4 * ((l : ℝ) * ((t : ℝ) - 1)) := by
      rw [← hcast]
      exact_mod_cast hlt
    have hlogs : Real.log s ≤ Real.log (16 * s) :=
      Real.log_le_log hsR (by linarith)
    have hthi : (t : ℝ) - 1 < 2 * (R : ℝ) * (Real.log n + 1) + 1 := by
      dsimp [t]
      push_cast
      simpa using Nat.ceil_lt_add_one (show 0 ≤ 2 * (R : ℝ) * (Real.log n + 1) by
        rw [hlogn]
        positivity)
    have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have htd : (t : ℝ) - 1 ≤ 11 * (R : ℝ) * Real.log (16 * s) := by
      rw [hlogn] at hthi
      nlinarith [mul_nonneg (sub_nonneg.mpr hRR) (sub_nonneg.mpr hlog),
        mul_nonneg (Nat.cast_nonneg (R : ℕ)) (sub_nonneg.mpr hlogs)]
    have hb : (n : ℝ) < 4 * (l : ℝ) * (11 * (R : ℝ) * Real.log (16 * s)) := by
      calc (n : ℝ) < 4 * ((l : ℝ) * ((t : ℝ) - 1)) := hltR
        _ ≤ _ := by rw [mul_assoc]; gcongr
    rw [hnRs, Nat.cast_mul] at hb
    have he : (R : ℝ) * s < (R : ℝ) * (44 * (l : ℝ) * Real.log (16 * s)) :=
      hb.trans_eq (by ring)
    have hfinal := lt_of_mul_lt_mul_left he (Nat.cast_nonneg (R : ℕ))
    linarith

end BoundedDegreeBase

open OMA.S_mo_254963

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254963.main) := by
  classical
  rintro ⟨C, hC, d₀, hd₀, hbound⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (704 * C)
  obtain ⟨s, hs⟩ := exists_nat_gt (max 4 (max d₀ (Real.exp (max 1 (C * 2 ^ k))))
    : ℝ)
  have hs₄ : (4 : ℝ) ≤ s := (le_max_left _ _).trans hs.le
  have hspos : (0 : ℝ) < s := by linarith
  let d : ℕ := 16 * s
  have hd : (d : ℝ) = 16 * s := by simp [d]
  have hdpos : (0 : ℝ) < d := by rw [hd]; positivity
  have hds : (s : ℝ) ≤ d := by rw [hd]; linarith
  have hd₀' : d₀ ≤ (d : ℝ) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans hs.le)).trans hds
  have hlog : max 1 (C * (2 : ℝ) ^ k) ≤ Real.log s := by
    have he : Real.exp (max 1 (C * 2 ^ k)) ≤ s :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hs.le)
    simpa using Real.log_le_log (Real.exp_pos _) he
  have hls : 1 ≤ Real.log s := (le_max_left _ _).trans hlog
  have hlogd := Real.log_le_log hspos hds
  have hlogpos : 0 < Real.log (d : ℝ) := by linarith
  obtain ⟨n, G, hG, hdeg, hchrom⟩ := BoundedDegreeBase.base s (by exact_mod_cast hs₄) hls
  let r := ⌈(d : ℝ) / (704 * Real.log d)⌉₊
  let M := ⌊C * (d : ℝ) / Real.log d⌋₊
  have hGchrom (l : ℕ) (hl : G.Colorable l) : r ≤ l := by
    apply Nat.ceil_le.mpr
    have hh := hchrom l hl
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hd]
    nlinarith only [hh]
  have hM : (M : ℝ) ≤ C * d / Real.log d := Nat.floor_le (by positivity)
  have hr : (d : ℝ) / (704 * Real.log d) ≤ r := Nat.le_ceil _
  have hrpos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hMr : M ≤ k * r := by
    have h1 : C * (d : ℝ) / Real.log d ≤
        (k : ℝ) * ((d : ℝ) / (704 * Real.log d)) := by
      have hc : C ≤ (k : ℝ) / (704 : ℝ) := by linarith
      calc C * (d : ℝ) / Real.log d = C * (d / Real.log d) := by ring
        _ ≤ ((k : ℝ) / 704) * (d / Real.log d) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    exact_mod_cast hM.trans (h1.trans h2)
  have hforward : (M : ℝ) ≤ d / (2 : ℝ) ^ k := by
    apply hM.trans
    have he : C * (2 : ℝ) ^ k ≤ Real.log d := (le_max_right _ _).trans (hlog.trans hlogd)
    apply (div_le_div_iff₀ hlogpos (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨γ, I, H, b, hb, ht, hlevel, hcl⟩ :=
    GraphGadget.manyLayers G d r M hG hdeg hGchrom k
  let e := Fintype.equivFin γ
  let J := H.comap e.symm
  let block (v : Fin (Fintype.card γ)) : Fin (k + 1) := ⟨b (e.symm v), Nat.lt_succ_of_le (hb _)⟩
  have hJ : J.CliqueFree 3 := ht.comap (SimpleGraph.Iso.comap e.symm H).toCopy.isContained
  have hDd : DecayingDegrees J block d := by
    intro v j hvj
    have hbj : b (e.symm v) ≤ j.val := hvj
    have he : {w | J.Adj v w ∧ block w = j} =
        e '' {w | H.Adj (e.symm v) w ∧ b w = j.val} := by
      ext w
      rw [Equiv.image_eq_preimage_symm]
      simp [J, block, Fin.ext_iff]
    rw [he, Set.ncard_image_of_injective _ e.injective]
    have hdeg' := hlevel (e.symm v) j.val hbj
    by_cases hj : b (e.symm v) = j.val
    · simp only [hj, if_true] at hdeg'
      simp only [block, hj, Nat.sub_self, pow_zero, div_one]
      exact_mod_cast hdeg'
    · simp only [hj, if_false] at hdeg'
      have hr' : (({w | H.Adj (e.symm v) w ∧ b w = j.val}.ncard : ℕ) : ℝ) ≤ M := by
        exact_mod_cast hdeg'
      apply hr'.trans
      apply hforward.trans
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      apply pow_le_pow_right₀ (by norm_num)
      have := j.isLt
      change j.val - b (e.symm v) ≤ k
      omega
  obtain ⟨l, hl, hlM⟩ := hbound d hd₀' (Fintype.card γ) (k + 1) J block hJ hDd
  have hl' : H.Colorable l := (SimpleGraph.colorable_congr (SimpleGraph.Iso.comap e.symm H)).mp hl
  have hlM' : l ≤ M := Nat.le_floor hlM
  have hcontra := hcl l hlM' hl'
  rw [min_eq_right hMr] at hcontra
  omega
