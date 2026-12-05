import OMAStatements.S_mo_404764
import Mathlib

/-!
M to S: every M-derivation of g gives a chain of edges from `one` to `pack g`; such a chain
gives S [pack g] (seed, edge, cut), and unpack with cut gives S g.
S to M: each S rule is admissible in M; `unpack` is proved by induction on the list, and each
edge a to b is turned into an M-derivation of [neg a, b].
-/

open OMA.S_mo_404764 in
theorem OMA.solution : type_of% @OMA.S_mo_404764.main := by
  have liftL : ∀ c x y, Relation.ReflTransGen Edge x y →
      Relation.ReflTransGen Edge (F.ten x c) (F.ten y c) :=
    fun c _ _ h => h.lift (fun z => F.ten z c) (fun _ _ h => Edge.tl h)
  have liftR : ∀ c x y, Relation.ReflTransGen Edge x y →
      Relation.ReflTransGen Edge (F.ten c x) (F.ten c y) :=
    fun c _ _ h => h.lift (fun z => F.ten c z) (fun _ _ h => Edge.tr h)
  have liftWL : ∀ c x y, Relation.ReflTransGen Edge x y →
      Relation.ReflTransGen Edge (F.conj x c) (F.conj y c) :=
    fun c _ _ h => h.lift (fun z => F.conj z c) (fun _ _ h => Edge.wl h)
  have liftWR : ∀ c x y, Relation.ReflTransGen Edge x y →
      Relation.ReflTransGen Edge (F.conj c x) (F.conj c y) :=
    fun c _ _ h => h.lift (fun z => F.conj c z) (fun _ _ h => Edge.wr h)
  have A : ∀ g, M g → Relation.ReflTransGen Edge F.one (pack g) := by
    intro g h
    induction h with
    | id => exact Relation.ReflTransGen.single Edge.id
    | cut _ _ ih1 ih2 =>
      exact ((Relation.ReflTransGen.single Edge.forkT).trans
        ((liftL _ _ _ ih1).trans (liftR _ _ _ ih2))).tail Edge.cut
    | ex hp _ ih => exact ih.tail (Edge.ex hp)
    | unit => exact Relation.ReflTransGen.single Edge.unit
    | bottom _ ih => exact ih.tail Edge.bottom
    | truth => exact Relation.ReflTransGen.single Edge.truth
    | tensor _ _ ih1 ih2 =>
      exact ((Relation.ReflTransGen.single Edge.forkT).trans
        ((liftL _ _ _ ih1).trans (liftR _ _ _ ih2))).tail Edge.tensor
    | parr _ ih => exact ih.tail Edge.parr
    | left _ ih => exact ih.tail Edge.left
    | right _ ih => exact ih.tail Edge.right
    | both _ _ ih1 ih2 =>
      exact ((Relation.ReflTransGen.single Edge.forkW).trans
        ((liftWL _ _ _ ih1).trans (liftWR _ _ _ ih2))).tail Edge.both
  have B : ∀ b, Relation.ReflTransGen Edge F.one b → S [b] := by
    intro b h
    induction h with
    | refl => exact S.seed
    | tail _ hbc ih => exact S.cut (g := []) (d := [_]) ih (S.edge hbc)
  have C : ∀ g, S [pack g] → S g := fun g h => S.cut (a := pack g) (g := []) (d := g) h S.unpack
  have U : ∀ g, M (neg (pack g) :: g) := by
    intro g
    induction g with
    | nil => exact M.unit
    | cons a g ih =>
      have h1 := M.tensor (M.id (a := a)) ih
      exact h1
  have toEnd : ∀ x l, M (x :: l) → M (l ++ [x]) :=
    fun x l h => M.ex (List.perm_append_singleton x l).symm h
  have fromEnd : ∀ x l, M (l ++ [x]) → M (x :: l) :=
    fun x l h => M.ex (List.perm_append_singleton x l) h
  have PI : ∀ g d, M (g ++ d) → M (pack g :: d) := by
    intro g
    induction g with
    | nil =>
      intro d h
      exact M.bottom h
    | cons a g ih =>
      intro d h
      have h1 : M (g ++ (d ++ [a])) := by
        rw [← List.append_assoc]
        exact toEnd a (g ++ d) h
      have h2 := ih _ h1
      exact M.parr (fromEnd a (pack g :: d) h2)
  have H : ∀ c d, M (c :: d) → M [c, pack d] := by
    intro c d h
    exact M.ex (List.Perm.swap c (pack d) []) (PI d [c] (toEnd c d h))
  have close0 : ∀ g, M g → M [F.bot, pack g] := fun g h =>
    M.bottom (PI g [] (by rw [List.append_nil]; exact h))
  have hp4 : ∀ (x y : F) g d, List.Perm ((g ++ [x]) ++ (d ++ [y])) (x :: y :: (g ++ d)) :=
    fun x y g d => ((List.perm_append_singleton x g).append (List.perm_append_singleton y d)).trans
      (List.Perm.cons x List.perm_middle)
  have E : ∀ a b, Edge a b → M [neg a, b] := by
    intro a b h
    induction h with
    | @id x => exact close0 _ M.id
    | unit => exact close0 _ M.unit
    | truth => exact close0 _ M.truth
    | @bottom g =>
      exact H _ _ (M.ex (List.Perm.swap (neg (pack g)) F.bot g) (M.bottom (U g)))
    | @ex g d hp => exact H _ _ (M.ex (List.Perm.cons _ hp) (U g))
    | @parr a b g =>
      have h1 : M (a :: b :: (g ++ [neg (pack (a :: b :: g))])) :=
        toEnd (neg (pack (a :: b :: g))) (a :: b :: g) (U _)
      exact H _ _ (fromEnd _ (F.par a b :: g) (M.parr h1))
    | @left a b g =>
      have h1 : M (a :: (g ++ [neg (pack (a :: g))])) :=
        toEnd (neg (pack (a :: g))) (a :: g) (U _)
      exact H _ _ (fromEnd _ (F.plus a b :: g) (M.left h1))
    | @right a b g =>
      have h1 : M (b :: (g ++ [neg (pack (b :: g))])) :=
        toEnd (neg (pack (b :: g))) (b :: g) (U _)
      exact H _ _ (fromEnd _ (F.plus a b :: g) (M.right h1))
    | @both a b g =>
      have h1 : M (a :: (g ++ [F.plus (neg (pack (a :: g))) (neg (pack (b :: g)))])) :=
        toEnd _ (a :: g) (M.left (U (a :: g)))
      have h2 : M (b :: (g ++ [F.plus (neg (pack (a :: g))) (neg (pack (b :: g)))])) :=
        toEnd _ (b :: g) (M.right (U (b :: g)))
      exact H _ _ (fromEnd _ (F.conj a b :: g) (M.both h1 h2))
    | @tensor a b g d =>
      have h1 : M (a :: (g ++ [neg (pack (a :: g))])) :=
        toEnd (neg (pack (a :: g))) (a :: g) (U _)
      have h2 : M (b :: (d ++ [neg (pack (b :: d))])) :=
        toEnd (neg (pack (b :: d))) (b :: d) (U _)
      have h3 := M.tensor h1 h2
      have h4 : M (neg (pack (a :: g)) :: neg (pack (b :: d)) :: F.ten a b :: (g ++ d)) :=
        M.ex (((hp4 _ _ g d).cons _).trans
          (List.perm_middle (l₁ := [neg (pack (a :: g)), neg (pack (b :: d))])).symm) h3
      exact H _ _ (M.parr h4)
    | @cut a g d =>
      have h1 : M (a :: (g ++ [neg (pack (a :: g))])) :=
        toEnd (neg (pack (a :: g))) (a :: g) (U _)
      have h2 : M (neg a :: (d ++ [neg (pack (neg a :: d))])) :=
        toEnd (neg (pack (neg a :: d))) (neg a :: d) (U _)
      have h4 : M (neg (pack (a :: g)) :: neg (pack (neg a :: d)) :: (g ++ d)) :=
        M.ex (hp4 _ _ g d) (M.cut h1 h2)
      exact H _ _ (M.parr h4)
    | forkT => exact M.bottom (M.tensor M.unit M.unit)
    | forkW => exact M.bottom (M.both M.unit M.unit)
    | @tl a b c _ ih =>
      have h1 : M [b, neg a] := M.ex (List.Perm.swap b (neg a) []) ih
      have h2 : M [c, neg c] := M.ex (List.Perm.swap c (neg c) []) M.id
      have h4 : M [neg a, neg c, F.ten b c] := toEnd _ _ (M.tensor h1 h2)
      exact M.parr h4
    | @tr a b c _ ih =>
      have h1 : M [b, neg a] := M.ex (List.Perm.swap b (neg a) []) ih
      have h2 : M [c, neg c] := M.ex (List.Perm.swap c (neg c) []) M.id
      have h4 : M [neg c, neg a, F.ten c b] := toEnd _ _ (M.tensor h2 h1)
      exact M.parr h4
    | @wl a b c _ ih =>
      have h0 : M [F.plus (neg a) (neg c), b] := M.left ih
      have h1 : M [b, F.plus (neg a) (neg c)] := M.ex (List.Perm.swap b _ []) h0
      have h2 : M [F.plus (neg a) (neg c), c] := M.right (M.id (a := c))
      have h3 : M [c, F.plus (neg a) (neg c)] := M.ex (List.Perm.swap c _ []) h2
      have h5 : M [F.conj b c, F.plus (neg a) (neg c)] := M.both h1 h3
      exact M.ex (List.Perm.swap _ (F.conj b c) []) h5
    | @wr a b c _ ih =>
      have h0 : M [F.plus (neg c) (neg a), b] := M.right ih
      have h1 : M [b, F.plus (neg c) (neg a)] := M.ex (List.Perm.swap b _ []) h0
      have h2 : M [F.plus (neg c) (neg a), c] := M.left (M.id (a := c))
      have h3 : M [c, F.plus (neg c) (neg a)] := M.ex (List.Perm.swap c _ []) h2
      have h5 : M [F.conj c b, F.plus (neg c) (neg a)] := M.both h3 h1
      exact M.ex (List.Perm.swap _ (F.conj c b) []) h5
  intro g
  constructor
  · intro h
    exact C g (B _ (A g h))
  · intro h
    induction h with
    | id => exact M.id
    | seed => exact M.unit
    | edge he => exact E _ _ he
    | unpack => exact U _
    | cut _ _ ih1 ih2 => exact M.cut ih1 ih2
    | ex hp _ ih => exact M.ex hp ih
