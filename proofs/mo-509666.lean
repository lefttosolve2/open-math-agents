import OMAStatements.S_mo_509666
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.DFinsupp.Notation
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Zorn
import Mathlib.Tactic.Abel

/-!
# Do K-well generated categories exist for any regular K?

We answer Mikhail Bondarko's question affirmatively for every infinite regular cardinal `K` in ZFC.

1. For any complete Boolean algebra `B`, we build the category `BoolSheaf B` of characteristic-2
   sheaves on the Boolean locale `B` (orthogonal-gluing modules over `B`), prove semisimplicity via
   Zorn's lemma (every complete subsheaf splits and every morphism has a generalized inverse), and
   construct all `u`-small coproducts via partitioned `DFinsupp` families.
2. We equip the `ℤ`-graded category `Gr B` with its shift functors, preadditive and additive
   structures, small coproducts, and exact-triangle triangulated structure (including the octahedral
   condition `IsTriangulated`). When `B` has a `u`-small dense family of nonzero elements each of
   cellularity `< K`, the single-degree principal objects form a shift-closed `K`-small perfect
   generating set (`IsWellGenerated (Gr B) K`); conversely, if some nonzero `a₀ : B` has beneath
   every nonzero sub-element a nonzero element partitioning into `K'` nonzero pieces, then `Gr B`
   is not `K'`-well generated.
3. For any infinite regular `K : Cardinal.{u}`, we form the cylinder space `Space K` over all
   infinite initial segments of `K.ord` (each of cardinality `< K`) and take `B = RegOpen K`, its
   complete Boolean algebra of regular open sets. Its clopen point and cylinder basis is `u`-small,
   dense, and satisfies the `< K`-chain condition (uniformly for `K = ℵ₀`, successor cardinals, and
   weakly inaccessible cardinals), while for every regular `K' < K` the summand indexed by the
   initial segment of cardinality `K'` splits every cylinder into `K'` disjoint cylinders.
-/

namespace MO509666

universe u

section BoolSheafSection

private abbrev mkChar2Group {α : Type u} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hza : ∀ a, add z a = a) (haz : ∀ a, add a z = a)
    (hself : ∀ a, add a a = z) (hcomm : ∀ a b, add a b = add b a) : AddCommGroup α where
  add := add
  zero := z
  neg a := a
  sub := add
  nsmul n a := Nat.rec z (fun _ r => add r a) n
  zsmul n a := match n with
    | Int.ofNat k => Nat.rec z (fun _ r => add r a) k
    | Int.negSucc k => Nat.rec z (fun _ r => add r a) (k + 1)
  add_assoc := hassoc
  zero_add := hza
  add_zero := haz
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel := hself
  sub_eq_add_neg _ _ := rfl
  add_comm := hcomm

structure BoolSheaf (B : Type u) [CompleteBooleanAlgebra B] : Type (u + 1) where
  Carrier : Type u
  addGrp : AddCommGroup Carrier
  two_zero : ∀ x : Carrier, @HAdd.hAdd _ _ _ (@instHAdd _ addGrp.toAdd) x x = addGrp.zero
  smul : B → Carrier → Carrier
  top_smul : ∀ x, smul ⊤ x = x
  bot_smul : ∀ x, smul ⊥ x = addGrp.zero
  mul_smul : ∀ a b x, smul (a ⊓ b) x = smul a (smul b x)
  smul_zero : ∀ a, smul a addGrp.zero = addGrp.zero
  smul_add : ∀ a x y,
    smul a (@HAdd.hAdd _ _ _ (@instHAdd _ addGrp.toAdd) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ addGrp.toAdd) (smul a x) (smul a y)
  sup_disj_smul : ∀ a b x, Disjoint a b →
    smul (a ⊔ b) x = @HAdd.hAdd _ _ _ (@instHAdd _ addGrp.toAdd) (smul a x) (smul b x)
  glue : ∀ {J : Type u} (b : J → B), Pairwise (Function.onFun Disjoint b) →
    (J → Carrier) → Carrier
  smul_glue : ∀ {J : Type u} (b : J → B) (hb : Pairwise (Function.onFun Disjoint b))
    (x : J → Carrier) (j : J), smul (b j) (glue b hb x) = smul (b j) (x j)
  iSup_smul_glue : ∀ {J : Type u} (b : J → B) (hb : Pairwise (Function.onFun Disjoint b))
    (x : J → Carrier), smul (⨆ j, b j) (glue b hb x) = glue b hb x
  glue_unique : ∀ {J : Type u} (b : J → B), Pairwise (Function.onFun Disjoint b) →
    ∀ y z : Carrier, (∀ j, smul (b j) y = smul (b j) z) →
      smul (⨆ j, b j) y = y → smul (⨆ j, b j) z = z → y = z

namespace BoolSheaf

variable {B : Type u} [CompleteBooleanAlgebra B]

local instance instCarrierAddCommGroup (M : BoolSheaf B) : AddCommGroup M.Carrier := M.addGrp

lemma add_self_eq_zero (M : BoolSheaf B) (x : M.Carrier) : x + x = 0 := M.two_zero x

lemma neg_eq_self (M : BoolSheaf B) (x : M.Carrier) : -x = x :=
  neg_eq_of_add_eq_zero_right (M.add_self_eq_zero x)

lemma sub_eq_add (M : BoolSheaf B) (x y : M.Carrier) : x - y = x + y := by
  rw [sub_eq_add_neg, M.neg_eq_self]

lemma smul_zero' (M : BoolSheaf B) (a : B) : M.smul a 0 = 0 := M.smul_zero a

lemma bot_smul' (M : BoolSheaf B) (x : M.Carrier) : M.smul ⊥ x = 0 := M.bot_smul x

lemma smul_add' (M : BoolSheaf B) (a : B) (x y : M.Carrier) :
    M.smul a (x + y) = M.smul a x + M.smul a y := M.smul_add a x y

lemma sup_disj_smul' (M : BoolSheaf B) (a b : B) (x : M.Carrier) (h : Disjoint a b) :
    M.smul (a ⊔ b) x = M.smul a x + M.smul b x := M.sup_disj_smul a b x h

lemma smul_comm (M : BoolSheaf B) (a b : B) (x : M.Carrier) :
    M.smul a (M.smul b x) = M.smul b (M.smul a x) := by
  rw [← M.mul_smul, inf_comm, M.mul_smul]

lemma smul_idem (M : BoolSheaf B) (a : B) (x : M.Carrier) :
    M.smul a (M.smul a x) = M.smul a x := by
  rw [← M.mul_smul, inf_idem]

lemma smul_le_cancel (M : BoolSheaf B) {a b : B} (hab : a ≤ b) (x : M.Carrier) :
    M.smul a (M.smul b x) = M.smul a x := by
  rw [← M.mul_smul, inf_eq_left.mpr hab]

lemma sdiff_add_inf_smul (M : BoolSheaf B) (a b : B) (x : M.Carrier) :
    M.smul (a \ b) x + M.smul (a ⊓ b) x = M.smul a x := by
  have hsup : a \ b ⊔ a ⊓ b = a := by
    rw [sdiff_eq, ← inf_sup_left, compl_sup_eq_top, inf_top_eq]
  rw [← M.sup_disj_smul' _ _ _ (disjoint_sdiff_self_left.mono_right inf_le_right), hsup]

lemma symmDiff_smul (M : BoolSheaf B) (a b : B) (x : M.Carrier) :
    M.smul (symmDiff a b) x = M.smul a x + M.smul b x := by
  have hd : Disjoint (a \ b) (b \ a) := disjoint_sdiff_sdiff
  change M.smul (a \ b ⊔ b \ a) x = M.smul a x + M.smul b x
  rw [M.sup_disj_smul' _ _ _ hd, ← M.sdiff_add_inf_smul a b x, ← M.sdiff_add_inf_smul b a x,
    inf_comm b a]
  calc
    M.smul (a \ b) x + M.smul (b \ a) x
        = M.smul (a \ b) x + M.smul (b \ a) x + (M.smul (a ⊓ b) x + M.smul (a ⊓ b) x) := by
          rw [M.add_self_eq_zero, add_zero]
    _ = M.smul (a \ b) x + M.smul (a ⊓ b) x + (M.smul (b \ a) x + M.smul (a ⊓ b) x) := by
          abel

lemma compl_smul (M : BoolSheaf B) (a : B) (x : M.Carrier) :
    M.smul aᶜ x = x + M.smul a x := by
  have h : M.smul a x + M.smul aᶜ x = x := by
    rw [← M.sup_disj_smul' _ _ _ disjoint_compl_right, sup_compl_eq_top, M.top_smul]
  calc
    M.smul aᶜ x = M.smul a x + (M.smul a x + M.smul aᶜ x) := by
      rw [← add_assoc, M.add_self_eq_zero, zero_add]
    _ = x + M.smul a x := by rw [h, add_comm]

lemma glue_unique_top (M : BoolSheaf B) {J : Type u} (b : J → B)
    (hb : Pairwise (Function.onFun Disjoint b)) (htop : ⨆ j, b j = ⊤)
    {y z : M.Carrier} (h : ∀ j, M.smul (b j) y = M.smul (b j) z) : y = z :=
  M.glue_unique b hb y z h (by rw [htop, M.top_smul]) (by rw [htop, M.top_smul])

lemma smul_eq_zero_of_iSup (M : BoolSheaf B) {J : Type u} (b : J → B)
    (hb : Pairwise (Function.onFun Disjoint b)) {y : M.Carrier}
    (h : ∀ j, M.smul (b j) y = 0) : M.smul (⨆ j, b j) y = 0 := by
  refine M.glue_unique b hb (M.smul (⨆ j, b j) y) 0 (fun j => ?_)
    (M.smul_idem _ _) (M.smul_zero' _)
  rw [M.smul_le_cancel (le_iSup b j), h j, M.smul_zero']

lemma max_disj_of_downward {P : B → Prop} (hdown : ∀ {a b}, a ≤ b → P b → P a) :
    ∃ D : Set B, Pairwise (Function.onFun Disjoint (Subtype.val : D → B)) ∧
      (∀ d ∈ D, P d ∧ d ≠ ⊥) ∧ ⨆ d : D, d.1 = sSup { x : B | P x } := by
  let S : Set (Set B) :=
    { D | D.PairwiseDisjoint id ∧ ∀ d ∈ D, P d ∧ d ≠ ⊥ }
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx y hy hxy
      rcases Set.mem_sUnion.mp hx with ⟨sx, hsx, hxs⟩
      rcases Set.mem_sUnion.mp hy with ⟨sy, hsy, hys⟩
      rcases hch.total hsx hsy with hsub | hsub
      · exact (hc hsy).1 (hsub hxs) hys hxy
      · exact (hc hsx).1 hxs (hsub hys) hxy
    · intro d hd
      rcases Set.mem_sUnion.mp hd with ⟨s, hs, hds⟩
      exact (hc hs).2 d hds
  rcases zorn_subset S hchain with ⟨D, hDS, hmax⟩
  have hpw : Pairwise (Function.onFun Disjoint (Subtype.val : D → B)) := fun x y hxy =>
    hDS.1 x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
  refine ⟨D, hpw, hDS.2, le_antisymm ?_ ?_⟩
  · exact iSup_le fun d => le_sSup (hDS.2 d.1 d.2).1
  · refine sSup_le fun x hx => ?_
    let u : B := ⨆ d : D, d.1
    change x ≤ u
    by_contra hnot
    have hne : x \ u ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot
    have hdisj_all : ∀ d ∈ D, Disjoint (x \ u) d := fun d hd =>
      disjoint_sdiff_self_left.mono_right (le_iSup (fun e : D => e.1) ⟨d, hd⟩)
    have hmem : insert (x \ u) D ∈ S := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with rfl | haD
        · rcases Set.mem_insert_iff.mp hb with rfl | hbD
          · exact absurd rfl hab
          · exact hdisj_all b hbD
        · rcases Set.mem_insert_iff.mp hb with rfl | hbD
          · exact (hdisj_all a haD).symm
          · exact hDS.1 haD hbD hab
      · intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | haD
        · exact ⟨hdown sdiff_le hx, hne⟩
        · exact hDS.2 a haD
    have hsub : insert (x \ u) D ⊆ D := hmax hmem (Set.subset_insert _ _)
    have hin : x \ u ∈ D := hsub (Set.mem_insert _ _)
    exact hne (by simpa only [inf_idem] using (hdisj_all _ hin).eq_bot)

def ann (M : BoolSheaf B) (m : M.Carrier) : B :=
  sSup { b : B | M.smul b m = 0 }

def supp (M : BoolSheaf B) (m : M.Carrier) : B :=
  (M.ann m)ᶜ

lemma ann_smul (M : BoolSheaf B) (m : M.Carrier) : M.smul (M.ann m) m = 0 := by
  rcases max_disj_of_downward (P := fun b : B => M.smul b m = 0)
    (fun hab hb => by rw [← M.smul_le_cancel hab, hb, M.smul_zero']) with ⟨D, hpw, hP, hsup⟩
  change M.smul (sSup { b : B | M.smul b m = 0 }) m = 0
  rw [← hsup]
  exact M.smul_eq_zero_of_iSup _ hpw fun d => (hP d.1 d.2).1

lemma le_ann_iff (M : BoolSheaf B) (b : B) (m : M.Carrier) :
    b ≤ M.ann m ↔ M.smul b m = 0 :=
  ⟨fun h => by rw [← M.smul_le_cancel h, M.ann_smul, M.smul_zero'], fun h => le_sSup h⟩

lemma supp_ne_bot_of_ne_zero (M : BoolSheaf B) {m : M.Carrier} (hm : m ≠ 0) :
    M.supp m ≠ ⊥ := by
  intro h
  have htop : M.ann m = ⊤ := compl_eq_bot.mp h
  have h0 := M.ann_smul m
  rw [htop, M.top_smul] at h0
  exact hm h0

lemma smul_ne_zero_of_le_supp (M : BoolSheaf B) {b : B} {m : M.Carrier}
    (hb : b ≠ ⊥) (hle : b ≤ M.supp m) : M.smul b m ≠ 0 := by
  intro h0
  have h1 : b ≤ M.ann m := (M.le_ann_iff b m).mpr h0
  exact hb (le_bot_iff.mp ((le_inf h1 hle).trans inf_compl_eq_bot.le))

structure Hom (M N : BoolSheaf B) : Type u where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ a x, toFun (M.smul a x) = N.smul a (toFun x)

namespace Hom

lemma ext {M N : BoolSheaf B} {f g : Hom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext x; exact h x

lemma map_zero {M N : BoolSheaf B} (f : Hom M N) : f.toFun 0 = 0 := by
  have h := f.map_smul ⊥ 0
  rw [M.bot_smul', N.bot_smul'] at h
  exact h

lemma map_glue {M N : BoolSheaf B} (f : Hom M N) {J : Type u} (b : J → B)
    (hb : Pairwise (Function.onFun Disjoint b)) (x : J → M.Carrier) :
    f.toFun (M.glue b hb x) = N.glue b hb (fun j => f.toFun (x j)) := by
  refine N.glue_unique b hb _ _ (fun j => ?_) ?_ (N.iSup_smul_glue b hb _)
  · rw [← f.map_smul, M.smul_glue, f.map_smul, N.smul_glue]
  · rw [← f.map_smul, M.iSup_smul_glue]

def id (M : BoolSheaf B) : Hom M M where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def comp {L M N : BoolSheaf B} (f : Hom L M) (g : Hom M N) : Hom L N where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]

def zero (M N : BoolSheaf B) : Hom M N where
  toFun _ := 0
  map_add _ _ := (add_zero 0).symm
  map_smul a _ := (N.smul_zero' a).symm

def add {M N : BoolSheaf B} (f g : Hom M N) : Hom M N where
  toFun x := f.toFun x + g.toFun x
  map_add x y := by rw [f.map_add, g.map_add]; abel
  map_smul a x := by rw [f.map_smul, g.map_smul, N.smul_add']

local instance instHomAddCommGroup (M N : BoolSheaf B) : AddCommGroup (Hom M N) :=
  mkChar2Group (zero M N) add
    (fun f g h => ext fun x => add_assoc (f.toFun x) (g.toFun x) (h.toFun x))
    (fun f => ext fun x => zero_add (f.toFun x))
    (fun f => ext fun x => add_zero (f.toFun x))
    (fun f => ext fun x => N.add_self_eq_zero (f.toFun x))
    (fun f g => ext fun x => add_comm (f.toFun x) (g.toFun x))

lemma map_finset_sum {M N : BoolSheaf B} (f : Hom M N) {ι : Type u} (s : Finset ι)
    (g : ι → M.Carrier) : f.toFun (∑ i ∈ s, g i) = ∑ i ∈ s, f.toFun (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, f.map_add, ih]

end Hom

lemma smul_finset_sum (M : BoolSheaf B) (a : B) {ι : Type u} (s : Finset ι)
    (g : ι → M.Carrier) : M.smul a (∑ i ∈ s, g i) = ∑ i ∈ s, M.smul a (g i) :=
  Hom.map_finset_sum ⟨M.smul a, M.smul_add' a, fun b x => M.smul_comm a b x⟩ s g

def zeroSheaf (B : Type u) [CompleteBooleanAlgebra B] : BoolSheaf B where
  Carrier := PUnit.{u + 1}
  addGrp := mkChar2Group PUnit.unit (fun _ _ => PUnit.unit)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  two_zero _ := rfl
  smul _ _ := PUnit.unit
  top_smul _ := rfl
  bot_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  sup_disj_smul _ _ _ _ := rfl
  glue _ _ _ := PUnit.unit
  smul_glue _ _ _ _ := rfl
  iSup_smul_glue _ _ _ := rfl
  glue_unique _ _ _ _ _ _ _ := rfl

def prodSheaf (M N : BoolSheaf B) : BoolSheaf B where
  Carrier := M.Carrier × N.Carrier
  addGrp := @Prod.instAddCommGroup _ _ M.addGrp N.addGrp
  two_zero x := Prod.ext (M.add_self_eq_zero x.1) (N.add_self_eq_zero x.2)
  smul a x := (M.smul a x.1, N.smul a x.2)
  top_smul x := Prod.ext (M.top_smul x.1) (N.top_smul x.2)
  bot_smul x := Prod.ext (M.bot_smul' x.1) (N.bot_smul' x.2)
  mul_smul a b x := Prod.ext (M.mul_smul a b x.1) (N.mul_smul a b x.2)
  smul_zero a := Prod.ext (M.smul_zero' a) (N.smul_zero' a)
  smul_add a x y := Prod.ext (M.smul_add' a x.1 y.1) (N.smul_add' a x.2 y.2)
  sup_disj_smul a b x h := Prod.ext (M.sup_disj_smul' a b x.1 h) (N.sup_disj_smul' a b x.2 h)
  glue b hb x := (M.glue b hb (fun j => (x j).1), N.glue b hb (fun j => (x j).2))
  smul_glue b hb _ j := Prod.ext (M.smul_glue b hb _ j) (N.smul_glue b hb _ j)
  iSup_smul_glue b hb _ := Prod.ext (M.iSup_smul_glue b hb _) (N.iSup_smul_glue b hb _)
  glue_unique b hb y z h hy hz := Prod.ext
    (M.glue_unique b hb y.1 z.1 (fun j => congrArg Prod.fst (h j))
      (congrArg Prod.fst hy) (congrArg Prod.fst hz))
    (N.glue_unique b hb y.2 z.2 (fun j => congrArg Prod.snd (h j))
      (congrArg Prod.snd hy) (congrArg Prod.snd hz))

private abbrev prinAddGrp (a : B) : AddCommGroup { x : B // x ≤ a } :=
  mkChar2Group ⟨⊥, bot_le⟩
    (fun x y => ⟨symmDiff x.1 y.1, symmDiff_le_sup.trans (sup_le x.2 y.2)⟩)
    (fun x y z => Subtype.ext (symmDiff_assoc x.1 y.1 z.1))
    (fun x => Subtype.ext (bot_symmDiff x.1))
    (fun x => Subtype.ext (symmDiff_bot x.1))
    (fun x => Subtype.ext (symmDiff_self x.1))
    (fun x y => Subtype.ext (symmDiff_comm x.1 y.1))

lemma inf_symmDiff_left (c x y : B) :
    c ⊓ symmDiff x y = symmDiff (c ⊓ x) (c ⊓ y) := by
  change c ⊓ (x \ y ⊔ y \ x) = (c ⊓ x) \ (c ⊓ y) ⊔ (c ⊓ y) \ (c ⊓ x)
  have h1 : ∀ u v : B, c ⊓ (u \ v) = (c ⊓ u) \ (c ⊓ v) := fun u v => by
    simp only [sdiff_eq, compl_inf, inf_sup_left]
    rw [show c ⊓ u ⊓ cᶜ = (c ⊓ cᶜ) ⊓ u by ac_rfl, inf_compl_eq_bot, bot_inf_eq, bot_sup_eq,
      inf_assoc]
  rw [inf_sup_left, h1 x y, h1 y x]

def prinSheaf (B : Type u) [CompleteBooleanAlgebra B] (a : B) : BoolSheaf B where
  Carrier := { x : B // x ≤ a }
  addGrp := prinAddGrp a
  two_zero x := Subtype.ext (symmDiff_self x.1)
  smul c x := ⟨c ⊓ x.1, inf_le_of_right_le x.2⟩
  top_smul x := Subtype.ext (top_inf_eq x.1)
  bot_smul x := Subtype.ext (bot_inf_eq x.1)
  mul_smul c d x := Subtype.ext (inf_assoc c d x.1)
  smul_zero c := Subtype.ext (inf_bot_eq c)
  smul_add c x y := Subtype.ext (inf_symmDiff_left c x.1 y.1)
  sup_disj_smul c d x h := Subtype.ext <| by
    change (c ⊔ d) ⊓ x.1 = symmDiff (c ⊓ x.1) (d ⊓ x.1)
    rw [inf_sup_right, (h.mono inf_le_left inf_le_left).symmDiff_eq_sup]
  glue b _ x := ⟨⨆ j, b j ⊓ (x j).1, iSup_le fun j => inf_le_of_right_le (x j).2⟩
  smul_glue b hb x j := Subtype.ext <| by
    dsimp only
    rw [inf_iSup_eq]
    refine le_antisymm (iSup_le fun k => ?_) ?_
    · by_cases hjk : j = k
      · subst hjk; rw [← inf_assoc, inf_idem]
      · rw [← inf_assoc, (hb hjk).eq_bot, bot_inf_eq]; exact bot_le
    · refine le_trans ?_ (le_iSup (fun k => b j ⊓ (b k ⊓ (x k).1)) j)
      rw [← inf_assoc, inf_idem]
  iSup_smul_glue b _ x := Subtype.ext <|
    inf_eq_right.mpr (iSup_mono fun j => (inf_le_left : b j ⊓ (x j).1 ≤ b j))
  glue_unique b _ y z h hy hz := Subtype.ext <| by
    have hy' : (⨆ j, b j) ⊓ y.1 = y.1 := congrArg Subtype.val hy
    have hz' : (⨆ j, b j) ⊓ z.1 = z.1 := congrArg Subtype.val hz
    rw [← hy', ← hz', iSup_inf_eq, iSup_inf_eq]
    exact iSup_congr fun j => congrArg Subtype.val (h j)

def prinLift {M : BoolSheaf B} (a : B) (m : M.Carrier) (_hm : M.smul a m = m) :
    Hom (prinSheaf B a) M where
  toFun x := M.smul x.1 m
  map_add x y := M.symmDiff_smul x.1 y.1 m
  map_smul c x := M.mul_smul c x.1 m

lemma prinLift_top {M : BoolSheaf B} (a : B) (m : M.Carrier) (hm : M.smul a m = m) :
    (prinLift a m hm).toFun ⟨a, le_rfl⟩ = m := hm

lemma hom_from_prin_eq {M : BoolSheaf B} {a : B} (f : Hom (prinSheaf B a) M) :
    M.smul a (f.toFun ⟨a, le_rfl⟩) = f.toFun ⟨a, le_rfl⟩ ∧
      ∀ x : (prinSheaf B a).Carrier, f.toFun x = M.smul x.1 (f.toFun ⟨a, le_rfl⟩) := by
  refine ⟨?_, fun x => ?_⟩
  · exact (f.map_smul a ⟨a, le_rfl⟩).symm.trans (congrArg f.toFun (Subtype.ext (inf_idem a)))
  · exact (congrArg f.toFun (Subtype.ext (inf_eq_left.mpr x.2).symm)).trans
      (f.map_smul x.1 ⟨a, le_rfl⟩)

structure Subsheaf (M : BoolSheaf B) : Type u where
  carrier : Set M.Carrier
  zero_mem : (0 : M.Carrier) ∈ carrier
  add_mem : ∀ {x y}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  smul_mem : ∀ (a : B) {x}, x ∈ carrier → M.smul a x ∈ carrier
  glue_mem : ∀ {J : Type u} (b : J → B) (hb : Pairwise (Function.onFun Disjoint b))
    (x : J → M.Carrier), (∀ j, x j ∈ carrier) → M.glue b hb x ∈ carrier

def kerSub {M N : BoolSheaf B} (f : Hom M N) : Subsheaf M where
  carrier := { x | f.toFun x = 0 }
  zero_mem := f.map_zero
  add_mem hx hy := by change f.toFun _ = 0; rw [f.map_add, hx, hy, add_zero]
  smul_mem a {_} hx := by change f.toFun _ = 0; rw [f.map_smul, hx, N.smul_zero']
  glue_mem b hb x hx := by
    change f.toFun _ = 0
    rw [f.map_glue]
    refine N.glue_unique b hb _ 0 (fun j => ?_) (N.iSup_smul_glue b hb _) (N.smul_zero' _)
    rw [N.smul_glue, hx j, N.smul_zero']

def imSub {M N : BoolSheaf B} (f : Hom M N) : Subsheaf N where
  carrier := Set.range f.toFun
  zero_mem := ⟨0, f.map_zero⟩
  add_mem := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, f.map_add x y⟩
  smul_mem := by rintro a _ ⟨x, rfl⟩; exact ⟨M.smul a x, f.map_smul a x⟩
  glue_mem b hb y hy :=
    ⟨M.glue b hb (fun j => (hy j).choose),
      (f.map_glue b hb _).trans (by congr 1; funext j; exact (hy j).choose_spec)⟩

def subToSheaf {M : BoolSheaf B} (S : Subsheaf M) : BoolSheaf B where
  Carrier := S.carrier
  addGrp := mkChar2Group ⟨0, S.zero_mem⟩ (fun x y => ⟨x.1 + y.1, S.add_mem x.2 y.2⟩)
    (fun x y z => Subtype.ext (add_assoc x.1 y.1 z.1))
    (fun x => Subtype.ext (zero_add x.1))
    (fun x => Subtype.ext (add_zero x.1))
    (fun x => Subtype.ext (M.add_self_eq_zero x.1))
    (fun x y => Subtype.ext (add_comm x.1 y.1))
  two_zero x := Subtype.ext (M.add_self_eq_zero x.1)
  smul a x := ⟨M.smul a x.1, S.smul_mem a x.2⟩
  top_smul x := Subtype.ext (M.top_smul x.1)
  bot_smul x := Subtype.ext (M.bot_smul' x.1)
  mul_smul a b x := Subtype.ext (M.mul_smul a b x.1)
  smul_zero a := Subtype.ext (M.smul_zero' a)
  smul_add a x y := Subtype.ext (M.smul_add' a x.1 y.1)
  sup_disj_smul a b x h := Subtype.ext (M.sup_disj_smul' a b x.1 h)
  glue b hb x := ⟨M.glue b hb (fun j => (x j).1), S.glue_mem b hb _ fun j => (x j).2⟩
  smul_glue b hb _ j := Subtype.ext (M.smul_glue b hb _ j)
  iSup_smul_glue b hb _ := Subtype.ext (M.iSup_smul_glue b hb _)
  glue_unique b hb y z h hy hz := Subtype.ext <|
    M.glue_unique b hb y.1 z.1 (fun j => congrArg Subtype.val (h j))
      (congrArg Subtype.val hy) (congrArg Subtype.val hz)

lemma iSup_smul_mem {M : BoolSheaf B} (S : Subsheaf M) (m : M.Carrier) :
    M.smul (sSup { b : B | M.smul b m ∈ S.carrier }) m ∈ S.carrier := by
  rcases max_disj_of_downward (P := fun b : B => M.smul b m ∈ S.carrier)
    (fun hab hb => by rw [← M.smul_le_cancel hab]; exact S.smul_mem _ hb)
    with ⟨D, hpw, hP, hsup⟩
  rw [← hsup]
  have hmem : M.glue (Subtype.val : D → B) hpw (fun d => M.smul d.1 m) ∈ S.carrier :=
    S.glue_mem _ hpw _ fun d => (hP d.1 d.2).1
  have heq : M.glue (Subtype.val : D → B) hpw (fun d => M.smul d.1 m) =
      M.smul (⨆ d : D, d.1) m := by
    refine M.glue_unique (Subtype.val : D → B) hpw _ _ (fun d => ?_)
      (M.iSup_smul_glue _ hpw _) (M.smul_idem _ _)
    rw [M.smul_glue, M.smul_idem, M.smul_le_cancel (le_iSup (fun e : D => e.1) d)]
  rwa [← heq]

private structure PartRet {M : BoolSheaf B} (S : Subsheaf M) : Type u where
  P : Subsheaf M
  sub : S.carrier ⊆ P.carrier
  f : M.Carrier → M.Carrier
  f_zero_out : ∀ x, x ∉ P.carrier → f x = 0
  f_mem : ∀ x ∈ P.carrier, f x ∈ S.carrier
  f_id : ∀ x ∈ S.carrier, f x = x
  f_add : ∀ x ∈ P.carrier, ∀ y ∈ P.carrier, f (x + y) = f x + f y
  f_smul : ∀ (a : B), ∀ x ∈ P.carrier, f (M.smul a x) = M.smul a (f x)

local instance instLEPartRet {M : BoolSheaf B} (S : Subsheaf M) : LE (PartRet S) where
  le r₁ r₂ := r₁.P.carrier ⊆ r₂.P.carrier ∧ ∀ x ∈ r₁.P.carrier, r₂.f x = r₁.f x

local instance instPreorderPartRet {M : BoolSheaf B} (S : Subsheaf M) :
    Preorder (PartRet S) where
  le_refl _ := ⟨Set.Subset.rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨h₁.1.trans h₂.1, fun x hx => (h₂.2 x (h₁.1 hx)).trans (h₁.2 x hx)⟩

lemma isPartition_inter {D₁ D₂ : Set B}
    (h₁ : Pairwise (Function.onFun Disjoint (Subtype.val : D₁ → B)))
    (h₂ : Pairwise (Function.onFun Disjoint (Subtype.val : D₂ → B)))
    (ht₁ : ⨆ d : D₁, d.1 = ⊤) (ht₂ : ⨆ d : D₂, d.1 = ⊤) :
    let D : Set B := { c | c ≠ ⊥ ∧ ∃ (a : D₁) (b : D₂), c = a.1 ⊓ b.1 }
    Pairwise (Function.onFun Disjoint (Subtype.val : D → B)) ∧ ⨆ c : D, c.1 = ⊤ := by
  intro D
  refine ⟨?_, ?_⟩
  · rintro ⟨c₁, hne₁, a₁, b₁, rfl⟩ ⟨c₂, hne₂, a₂, b₂, rfl⟩ hne
    have hab : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
      by_cases ha : a₁ = a₂
      · right; intro hb; subst ha; subst hb; exact hne rfl
      · exact Or.inl ha
    rcases hab with ha | hb
    · exact (h₁ ha).mono inf_le_left inf_le_left
    · exact (h₂ hb).mono inf_le_right inf_le_right
  · refine top_unique ?_
    have htop : ⨆ a : D₁, ⨆ b : D₂, a.1 ⊓ b.1 = ⊤ := by
      calc
        (⨆ a : D₁, ⨆ b : D₂, a.1 ⊓ b.1) = ⨆ a : D₁, a.1 ⊓ ⨆ b : D₂, b.1 :=
          iSup_congr fun a => (inf_iSup_eq a.1 _).symm
        _ = (⨆ a : D₁, a.1) ⊓ ⊤ := by simp_rw [ht₂]; rw [iSup_inf_eq]
        _ = ⊤ := by rw [ht₁, top_inf_eq]
    rw [← htop]
    refine iSup_le fun a => iSup_le fun b => ?_
    by_cases h : a.1 ⊓ b.1 = ⊥
    · rw [h]; exact bot_le
    · exact le_iSup (fun c : D => c.1) ⟨a.1 ⊓ b.1, h, a, b, rfl⟩

lemma isPartition_glue {J : Type u} (b : J → B) (hb : Pairwise (Function.onFun Disjoint b))
    (D : J → Set B)
    (hD : ∀ j, Pairwise (Function.onFun Disjoint (Subtype.val : D j → B)))
    (ht : ∀ j, ⨆ d : D j, d.1 = ⊤) :
    let E : Set B :=
      { c | c ≠ ⊥ ∧ ((∃ (j : J) (d : D j), c = b j ⊓ d.1) ∨ c = (⨆ j, b j)ᶜ) }
    Pairwise (Function.onFun Disjoint (Subtype.val : E → B)) ∧ ⨆ c : E, c.1 = ⊤ := by
  intro E
  refine ⟨?_, ?_⟩
  · rintro ⟨c₁, _, h₁⟩ ⟨c₂, _, h₂⟩ hne
    change Disjoint c₁ c₂
    rcases h₁ with ⟨j₁, d₁, rfl⟩ | rfl <;> rcases h₂ with ⟨j₂, d₂, rfl⟩ | rfl
    · by_cases hj : j₁ = j₂
      · subst hj
        have hd : d₁ ≠ d₂ := fun he => hne (Subtype.ext (congrArg (fun z : D j₁ => b j₁ ⊓ z.1) he))
        exact (hD j₁ hd).mono inf_le_right inf_le_right
      · exact (hb hj).mono inf_le_left inf_le_left
    · exact disjoint_compl_right.mono_left (inf_le_left.trans (le_iSup b j₁))
    · exact disjoint_compl_left.mono_right (inf_le_left.trans (le_iSup b j₂))
    · exact absurd (Subtype.ext rfl) hne
  · refine top_unique ?_
    rw [← sup_compl_eq_top (x := ⨆ j, b j)]
    refine sup_le (iSup_le fun j => ?_) ?_
    · have hj : b j = ⨆ d : D j, b j ⊓ d.1 := by
        rw [← inf_iSup_eq, ht j, inf_top_eq]
      rw [hj]
      refine iSup_le fun d => ?_
      by_cases h : b j ⊓ d.1 = ⊥
      · rw [h]; exact bot_le
      · exact le_iSup (fun c : E => c.1) ⟨b j ⊓ d.1, h, Or.inl ⟨j, d, rfl⟩⟩
    · by_cases h : (⨆ j, b j)ᶜ = ⊥
      · rw [h]; exact bot_le
      · exact le_iSup (fun c : E => c.1) ⟨(⨆ j, b j)ᶜ, h, Or.inr rfl⟩

lemma exists_retraction {M : BoolSheaf B} (S : Subsheaf M) :
    ∃ r : Hom M M, (∀ x, r.toFun x ∈ S.carrier) ∧ ∀ x ∈ S.carrier, r.toFun x = x := by
  classical
  have base : PartRet S :=
    { P := S
      sub := Set.Subset.rfl
      f := fun x => if x ∈ S.carrier then x else 0
      f_zero_out := fun x hx => if_neg hx
      f_mem := fun x hx => by rw [if_pos hx]; exact hx
      f_id := fun x hx => if_pos hx
      f_add := fun x hx y hy => by rw [if_pos (S.add_mem hx hy), if_pos hx, if_pos hy]
      f_smul := fun a x hx => by rw [if_pos (S.smul_mem a hx), if_pos hx] }
  have hchain : ∀ c : Set (PartRet S), IsChain (· ≤ ·) c → ∃ ub, ∀ r ∈ c, r ≤ ub := by
    intro c hch
    by_cases hne : c.Nonempty
    · let Praw : Set M.Carrier := { x | ∃ r ∈ c, x ∈ r.P.carrier }
      have hraw_zero : (0 : M.Carrier) ∈ Praw := by
        rcases hne with ⟨r₀, hr₀⟩; exact ⟨r₀, hr₀, r₀.P.zero_mem⟩
      have hraw_smul : ∀ (a : B) {x}, x ∈ Praw → M.smul a x ∈ Praw := by
        rintro a x ⟨r, hr, hx⟩; exact ⟨r, hr, r.P.smul_mem a hx⟩
      have hraw_add : ∀ {x y}, x ∈ Praw → y ∈ Praw → x + y ∈ Praw := by
        rintro x y ⟨rx, hrx, hx⟩ ⟨ry, hry, hy⟩
        rcases hch.total hrx hry with hle | hle
        · exact ⟨ry, hry, ry.P.add_mem (hle.1 hx) hy⟩
        · exact ⟨rx, hrx, rx.P.add_mem hx (hle.1 hy)⟩
      let fraw : M.Carrier → M.Carrier := fun x =>
        if h : x ∈ Praw then h.choose.f x else 0
      have hfraw_eq : ∀ {r}, r ∈ c → ∀ {x}, x ∈ r.P.carrier → fraw x = r.f x := by
        intro r hr x hx
        have h : x ∈ Praw := ⟨r, hr, hx⟩
        change (if h' : x ∈ Praw then h'.choose.f x else 0) = r.f x
        rw [dif_pos h]
        rcases hch.total hr h.choose_spec.1 with hle | hle
        · exact hle.2 x hx
        · exact (hle.2 x h.choose_spec.2).symm
      have hfraw_mem : ∀ {x}, x ∈ Praw → fraw x ∈ S.carrier := by
        rintro x ⟨r, hr, hx⟩; rw [hfraw_eq hr hx]; exact r.f_mem x hx
      have hfraw_smul : ∀ (a : B) {x}, x ∈ Praw → fraw (M.smul a x) = M.smul a (fraw x) := by
        rintro a x ⟨r, hr, hx⟩
        rw [hfraw_eq hr (r.P.smul_mem a hx), hfraw_eq hr hx, r.f_smul a x hx]
      have hfraw_add : ∀ {x y}, x ∈ Praw → y ∈ Praw → fraw (x + y) = fraw x + fraw y := by
        rintro x y ⟨rx, hrx, hx⟩ ⟨ry, hry, hy⟩
        rcases hch.total hrx hry with hle | hle
        · rw [hfraw_eq hry (ry.P.add_mem (hle.1 hx) hy), hfraw_eq hry (hle.1 hx),
            hfraw_eq hry hy, ry.f_add x (hle.1 hx) y hy]
        · rw [hfraw_eq hrx (rx.P.add_mem hx (hle.1 hy)), hfraw_eq hrx hx,
            hfraw_eq hrx (hle.1 hy), rx.f_add x hx y (hle.1 hy)]
      let IsCov (x : M.Carrier) (D : Set B) : Prop :=
        Pairwise (Function.onFun Disjoint (Subtype.val : D → B)) ∧
          (⨆ d : D, d.1 = ⊤) ∧ ∀ d : D, M.smul d.1 x ∈ Praw
      have htop_part : Pairwise (Function.onFun Disjoint (Subtype.val : ({⊤} : Set B) → B)) ∧
          ⨆ d : ({⊤} : Set B), d.1 = ⊤ :=
        ⟨fun a b hab => absurd (Subtype.ext (a.2.trans b.2.symm)) hab,
          top_unique (le_iSup (fun d : ({⊤} : Set B) => d.1) ⟨⊤, rfl⟩)⟩
      have hraw_cov : ∀ {x}, x ∈ Praw → IsCov x {⊤} := fun hx =>
        ⟨htop_part.1, htop_part.2, fun d => hraw_smul d.1 hx⟩
      let Ptop : Subsheaf M :=
        { carrier := { x | ∃ D, IsCov x D }
          zero_mem := ⟨{⊤}, hraw_cov hraw_zero⟩
          add_mem := by
            rintro x y ⟨D₁, hp₁, ht₁, hm₁⟩ ⟨D₂, hp₂, ht₂, hm₂⟩
            rcases isPartition_inter hp₁ hp₂ ht₁ ht₂ with ⟨hp, ht⟩
            refine ⟨_, hp, ht, ?_⟩
            rintro ⟨d, _, a, b, hd⟩
            dsimp only
            rw [hd, M.smul_add', inf_comm a.1 b.1, M.mul_smul b.1 a.1 x, inf_comm b.1 a.1,
              M.mul_smul a.1 b.1 y]
            exact hraw_add (hraw_smul b.1 (hm₁ a)) (hraw_smul a.1 (hm₂ b))
          smul_mem := by
            rintro a x ⟨D, hp, ht, hm⟩
            refine ⟨D, hp, ht, fun d => ?_⟩
            rw [M.smul_comm]; exact hraw_smul a (hm d)
          glue_mem := by
            intro J b hb x hx
            choose D hp ht hm using hx
            rcases isPartition_glue b hb D hp ht with ⟨hpE, htE⟩
            refine ⟨_, hpE, htE, ?_⟩
            rintro ⟨e, _, he⟩
            dsimp only
            rcases he with ⟨j, d, heq⟩ | heq
            · rw [heq, inf_comm (b j) d.1, M.mul_smul d.1 (b j), M.smul_glue, ← M.mul_smul,
                inf_comm d.1 (b j), M.mul_smul]
              exact hraw_smul (b j) (hm j d)
            · rw [heq]
              have h0 : M.smul (⨆ j, b j)ᶜ (M.glue b hb x) = 0 := by
                rw [← M.iSup_smul_glue b hb x, ← M.mul_smul, compl_inf_self, M.bot_smul']
              rw [h0]; exact hraw_zero }
      let evalCov : ∀ (x : M.Carrier) (D : Set B), IsCov x D → M.Carrier := fun x D hD =>
        M.glue (Subtype.val : D → B) hD.1 fun d => fraw (M.smul d.1 x)
      have heval_smul : ∀ (x : M.Carrier) (D : Set B) (hD : IsCov x D) (d : D),
          M.smul d.1 (evalCov x D hD) = fraw (M.smul d.1 x) := by
        intro x D hD d
        change M.smul d.1 (M.glue _ _ _) = _
        rw [M.smul_glue, ← hfraw_smul d.1 (hD.2.2 d), M.smul_idem]
      have heval_indep : ∀ (x : M.Carrier) {D₁ D₂ : Set B} (h₁ : IsCov x D₁) (h₂ : IsCov x D₂),
          evalCov x D₁ h₁ = evalCov x D₂ h₂ := by
        intro x D₁ D₂ h₁ h₂
        rcases isPartition_inter h₁.1 h₂.1 h₁.2.1 h₂.2.1 with ⟨hp, ht⟩
        refine M.glue_unique_top _ hp ht ?_
        rintro ⟨d, _, a, b, rfl⟩
        dsimp only
        rw [inf_comm a.1 b.1, M.mul_smul b.1 a.1, heval_smul x D₁ h₁ a, ← hfraw_smul b.1 (h₁.2.2 a),
          ← M.mul_smul b.1 a.1, inf_comm b.1 a.1, M.mul_smul a.1 b.1 (evalCov x D₂ h₂),
          heval_smul x D₂ h₂ b, ← hfraw_smul a.1 (h₂.2.2 b), ← M.mul_smul a.1 b.1]
      let ftop : M.Carrier → M.Carrier := fun x =>
        if h : x ∈ Ptop.carrier then evalCov x h.choose h.choose_spec else 0
      have hftop_cov : ∀ {x D} (hD : IsCov x D), ftop x = evalCov x D hD := by
        intro x D hD
        have h : x ∈ Ptop.carrier := ⟨D, hD⟩
        change (if h' : x ∈ Ptop.carrier then evalCov x h'.choose h'.choose_spec else 0) = _
        rw [dif_pos h]
        exact heval_indep x h.choose_spec hD
      have hftop_raw : ∀ {x}, x ∈ Praw → ftop x = fraw x := by
        intro x hx
        rw [hftop_cov (hraw_cov hx)]
        refine M.glue_unique_top _ htop_part.1 htop_part.2 fun d => ?_
        have hd : d.1 = ⊤ := d.2
        rw [heval_smul x {⊤} (hraw_cov hx) d, hd, M.top_smul, M.top_smul]
      rcases hne with ⟨r₀, hr₀⟩
      refine ⟨
        { P := Ptop
          sub := fun x hx => ⟨{⊤}, hraw_cov ⟨r₀, hr₀, r₀.sub hx⟩⟩
          f := ftop
          f_zero_out := fun x hx => dif_neg hx
          f_mem := fun x hx => by
            change (if h' : x ∈ Ptop.carrier then evalCov x h'.choose h'.choose_spec else 0) ∈ _
            rw [dif_pos hx]
            exact S.glue_mem _ hx.choose_spec.1 _ fun d => hfraw_mem (hx.choose_spec.2.2 d)
          f_id := fun x hx => by
            rw [hftop_raw ⟨r₀, hr₀, r₀.sub hx⟩, hfraw_eq hr₀ (r₀.sub hx), r₀.f_id x hx]
          f_add := by
            rintro x ⟨D₁, h₁⟩ y ⟨D₂, h₂⟩
            rcases isPartition_inter h₁.1 h₂.1 h₁.2.1 h₂.2.1 with ⟨hp, ht⟩
            have hxy : x + y ∈ Ptop.carrier := Ptop.add_mem ⟨D₁, h₁⟩ ⟨D₂, h₂⟩
            rw [hftop_cov hxy.choose_spec, hftop_cov h₁, hftop_cov h₂]
            refine M.glue_unique_top _ hp ht ?_
            rintro ⟨d, hdnz, a, b, hd⟩
            dsimp only
            have hda : M.smul (a.1 ⊓ b.1) x ∈ Praw := by
              rw [inf_comm, M.mul_smul]; exact hraw_smul b.1 (h₁.2.2 a)
            have hdb : M.smul (a.1 ⊓ b.1) y ∈ Praw := by
              rw [M.mul_smul]; exact hraw_smul a.1 (h₂.2.2 b)
            have hcov_xy : IsCov (x + y) _ := ⟨hp, ht, by
              rintro ⟨e, _, a', b', he'⟩
              dsimp only; rw [he', M.smul_add']
              exact hraw_add (by rw [inf_comm, M.mul_smul]; exact hraw_smul b'.1 (h₁.2.2 a'))
                (by rw [M.mul_smul]; exact hraw_smul a'.1 (h₂.2.2 b'))⟩
            have hdnz' : a.1 ⊓ b.1 ≠ ⊥ := hd ▸ hdnz
            simp only [hd]
            rw [heval_indep (x + y) hxy.choose_spec hcov_xy,
              heval_smul (x + y) _ hcov_xy ⟨a.1 ⊓ b.1, hdnz', a, b, rfl⟩,
              M.smul_add', hfraw_add hda hdb, M.smul_add',
              inf_comm a.1 b.1, M.mul_smul b.1 a.1 (evalCov x D₁ h₁), heval_smul x D₁ h₁ a,
              ← hfraw_smul b.1 (h₁.2.2 a), ← M.mul_smul b.1 a.1, inf_comm b.1 a.1,
              M.mul_smul a.1 b.1 (evalCov y D₂ h₂), heval_smul y D₂ h₂ b,
              ← hfraw_smul a.1 (h₂.2.2 b), ← M.mul_smul a.1 b.1]
          f_smul := by
            rintro a x ⟨D, hD⟩
            have hax : IsCov (M.smul a x) D :=
              ⟨hD.1, hD.2.1, fun d => by rw [M.smul_comm]; exact hraw_smul a (hD.2.2 d)⟩
            rw [hftop_cov hax, hftop_cov hD]
            refine M.glue_unique_top _ hD.1 hD.2.1 fun d => ?_
            rw [heval_smul (M.smul a x) D hax d, M.smul_comm d.1 a, hfraw_smul a (hD.2.2 d),
              M.smul_comm d.1 a, heval_smul x D hD d] },
        fun r hr => ⟨fun x hx => ⟨{⊤}, hraw_cov ⟨r, hr, hx⟩⟩,
          fun x hx => (hftop_raw ⟨r, hr, hx⟩).trans (hfraw_eq hr hx)⟩⟩
    · exact ⟨base, fun r hr => absurd ⟨r, hr⟩ hne⟩
  rcases zorn_le hchain with ⟨rm, hmax⟩
  have hall : ∀ m : M.Carrier, m ∈ rm.P.carrier := by
    intro m
    by_contra hm
    let a : B := sSup { b : B | M.smul b m ∈ rm.P.carrier }
    have ham : M.smul a m ∈ rm.P.carrier := iSup_smul_mem rm.P m
    let y₀ : M.Carrier := rm.f (M.smul a m)
    have hy₀ : y₀ ∈ S.carrier := rm.f_mem _ ham
    let Qset : Set M.Carrier := { z | ∃ p ∈ rm.P.carrier, ∃ c : B, z = p + M.smul c m }
    let hQ : Subsheaf M :=
      { carrier := Qset
        zero_mem := ⟨0, rm.P.zero_mem, ⊥, by rw [M.bot_smul', add_zero]⟩
        add_mem := by
          rintro _ _ ⟨p₁, hp₁, c₁, rfl⟩ ⟨p₂, hp₂, c₂, rfl⟩
          refine ⟨p₁ + p₂, rm.P.add_mem hp₁ hp₂, symmDiff c₁ c₂, ?_⟩
          rw [M.symmDiff_smul]; abel
        smul_mem := by
          rintro d _ ⟨p, hp, c, rfl⟩
          exact ⟨M.smul d p, rm.P.smul_mem d hp, d ⊓ c, by rw [M.smul_add', M.mul_smul]⟩
        glue_mem := by
          intro J b hb z hz
          choose p hp c hc using hz
          refine ⟨M.glue b hb p, rm.P.glue_mem b hb p hp, ⨆ j, b j ⊓ c j, ?_⟩
          refine M.glue_unique b hb _ _ (fun j => ?_) (M.iSup_smul_glue b hb z) ?_
          · rw [M.smul_glue, hc j, M.smul_add', M.smul_add', M.smul_glue, ← M.mul_smul,
              ← M.mul_smul]
            congr 2
            symm
            rw [inf_iSup_eq]
            refine le_antisymm (iSup_le fun k => ?_) ?_
            · by_cases hjk : j = k
              · subst hjk; rw [← inf_assoc, inf_idem]
              · rw [← inf_assoc, (hb hjk).eq_bot, bot_inf_eq]; exact bot_le
            · refine le_trans ?_ (le_iSup (fun k => b j ⊓ (b k ⊓ c k)) j)
              rw [← inf_assoc, inf_idem]
          · rw [M.smul_add', M.iSup_smul_glue, ← M.mul_smul,
              inf_eq_right.mpr (iSup_mono fun j => (inf_le_left : b j ⊓ c j ≤ b j))] }
    have hwd : ∀ {p₁ p₂ c₁ c₂}, p₁ ∈ rm.P.carrier → p₂ ∈ rm.P.carrier →
        p₁ + M.smul c₁ m = p₂ + M.smul c₂ m →
        rm.f p₁ + M.smul c₁ y₀ = rm.f p₂ + M.smul c₂ y₀ := by
      intro p₁ p₂ c₁ c₂ hp₁ hp₂ heq
      have hdiff : M.smul (symmDiff c₁ c₂) m = p₁ + p₂ := by
        rw [M.symmDiff_smul]
        calc
          M.smul c₁ m + M.smul c₂ m
              = p₁ + (p₁ + M.smul c₁ m) + M.smul c₂ m := by
                rw [← add_assoc, M.add_self_eq_zero, zero_add]
          _ = p₁ + p₂ + (M.smul c₂ m + M.smul c₂ m) := by rw [heq]; abel
          _ = p₁ + p₂ := by rw [M.add_self_eq_zero, add_zero]
      have hle : symmDiff c₁ c₂ ≤ a :=
        le_sSup (show M.smul (symmDiff c₁ c₂) m ∈ rm.P.carrier by
          rw [hdiff]; exact rm.P.add_mem hp₁ hp₂)
      have hfy : M.smul (symmDiff c₁ c₂) y₀ = rm.f p₁ + rm.f p₂ := by
        change M.smul (symmDiff c₁ c₂) (rm.f (M.smul a m)) = _
        rw [← rm.f_smul _ _ ham, M.smul_le_cancel hle, hdiff, rm.f_add p₁ hp₁ p₂ hp₂]
      rw [M.symmDiff_smul] at hfy
      calc
        rm.f p₁ + M.smul c₁ y₀
            = rm.f p₁ + (M.smul c₁ y₀ + M.smul c₂ y₀) + M.smul c₂ y₀ := by
              rw [add_assoc, add_assoc, M.add_self_eq_zero, add_zero]
        _ = (rm.f p₁ + rm.f p₁) + rm.f p₂ + M.smul c₂ y₀ := by rw [hfy]; abel
        _ = rm.f p₂ + M.smul c₂ y₀ := by rw [M.add_self_eq_zero, zero_add]
    let gfn : M.Carrier → M.Carrier := fun z =>
      if h : z ∈ Qset then rm.f h.choose + M.smul h.choose_spec.2.choose y₀ else 0
    have hgfn : ∀ {p c}, p ∈ rm.P.carrier → gfn (p + M.smul c m) = rm.f p + M.smul c y₀ := by
      intro p c hp
      have h : p + M.smul c m ∈ Qset := ⟨p, hp, c, rfl⟩
      change (if h' : _ ∈ Qset then _ else 0) = _
      rw [dif_pos h]
      exact hwd h.choose_spec.1 hp h.choose_spec.2.choose_spec.symm
    have hPsubQ : rm.P.carrier ⊆ Qset := fun p hp =>
      ⟨p, hp, ⊥, by rw [M.bot_smul', add_zero]⟩
    let rn : PartRet S :=
      { P := hQ
        sub := rm.sub.trans hPsubQ
        f := gfn
        f_zero_out := fun z hz => dif_neg hz
        f_mem := by
          rintro _ ⟨p, hp, c, rfl⟩
          rw [hgfn hp]
          exact S.add_mem (rm.f_mem p hp) (S.smul_mem c hy₀)
        f_id := fun x hx => by
          have := hgfn (c := ⊥) (rm.sub hx)
          rw [M.bot_smul', add_zero, M.bot_smul', add_zero, rm.f_id x hx] at this
          exact this
        f_add := by
          rintro _ ⟨p₁, hp₁, c₁, rfl⟩ _ ⟨p₂, hp₂, c₂, rfl⟩
          have heq : p₁ + M.smul c₁ m + (p₂ + M.smul c₂ m) =
              (p₁ + p₂) + M.smul (symmDiff c₁ c₂) m := by rw [M.symmDiff_smul]; abel
          rw [heq, hgfn (rm.P.add_mem hp₁ hp₂), hgfn hp₁, hgfn hp₂,
            rm.f_add p₁ hp₁ p₂ hp₂, M.symmDiff_smul]
          abel
        f_smul := by
          rintro d _ ⟨p, hp, c, rfl⟩
          have heq : M.smul d (p + M.smul c m) = M.smul d p + M.smul (d ⊓ c) m := by
            rw [M.smul_add', M.mul_smul]
          rw [heq, hgfn (rm.P.smul_mem d hp), hgfn hp, rm.f_smul d p hp, M.smul_add',
            M.mul_smul] }
    have hle : rm ≤ rn := ⟨hPsubQ, fun p hp => by
      have := hgfn (c := ⊥) hp
      rw [M.bot_smul', add_zero, M.bot_smul', add_zero] at this
      exact this⟩
    have hmQ : m ∈ rn.P.carrier := ⟨0, rm.P.zero_mem, ⊤, by rw [M.top_smul, zero_add]⟩
    exact hm ((hmax hle).1 hmQ)
  exact ⟨⟨rm.f, fun x y => rm.f_add x (hall x) y (hall y),
    fun a x => rm.f_smul a x (hall x)⟩, fun x => rm.f_mem x (hall x), rm.f_id⟩

noncomputable def genInv {M N : BoolSheaf B} (f : Hom M N) : Hom N M := by
  classical
  let rk := (exists_retraction (kerSub f)).choose
  let hrk_mem := (exists_retraction (kerSub f)).choose_spec.1
  let hrk_id := (exists_retraction (kerSub f)).choose_spec.2
  let ri := (exists_retraction (imSub f)).choose
  let hri_mem := (exists_retraction (imSub f)).choose_spec.1
  let liftIm : ∀ y, y ∈ (imSub f).carrier → M.Carrier := fun _ hy =>
    hy.choose + rk.toFun hy.choose
  have hlift_eq : ∀ x, liftIm (f.toFun x) ⟨x, rfl⟩ = x + rk.toFun x := by
    intro x
    have hx : (⟨x, rfl⟩ : ∃ z, f.toFun z = f.toFun x).choose + x ∈ (kerSub f).carrier := by
      change f.toFun _ = 0
      rw [f.map_add, (⟨x, rfl⟩ : ∃ z, f.toFun z = f.toFun x).choose_spec, N.add_self_eq_zero]
    have hr := hrk_id _ hx
    rw [rk.map_add] at hr
    let w := (⟨x, rfl⟩ : ∃ z, f.toFun z = f.toFun x).choose
    change w + rk.toFun w = x + rk.toFun x
    calc
      w + rk.toFun w = w + x + (rk.toFun w + rk.toFun x) + (x + rk.toFun x) := by
        have : ∀ a b c d : M.Carrier, a + c = a + b + (c + d) + (b + d) := fun a b c d => by
          calc
            a + c = a + c + (b + b) + (d + d) := by
              rw [M.add_self_eq_zero, M.add_self_eq_zero, add_zero, add_zero]
            _ = a + b + (c + d) + (b + d) := by abel
        exact this w x (rk.toFun w) (rk.toFun x)
      _ = x + rk.toFun x := by
        have hsum : w + x + (rk.toFun w + rk.toFun x) = 0 := by
          rw [← hr, M.add_self_eq_zero]
        rw [hsum, zero_add]
  refine
    { toFun := fun y => liftIm (ri.toFun y) (hri_mem y)
      map_add := fun y₁ y₂ => ?_
      map_smul := fun a y => ?_ }
  · rcases hri_mem y₁ with ⟨x₁, hx₁⟩
    rcases hri_mem y₂ with ⟨x₂, hx₂⟩
    have h12 : ri.toFun (y₁ + y₂) = f.toFun (x₁ + x₂) := by
      rw [ri.map_add, ← hx₁, ← hx₂, f.map_add]
    have hlift_any : ∀ (z : N.Carrier) (hz : z ∈ (imSub f).carrier) (x : M.Carrier),
        z = f.toFun x → liftIm z hz = x + rk.toFun x := by
      rintro _ _ x rfl; exact hlift_eq x
    have e1 := hlift_any _ (hri_mem y₁) x₁ hx₁.symm
    have e2 := hlift_any _ (hri_mem y₂) x₂ hx₂.symm
    have e12 := hlift_any _ (hri_mem (y₁ + y₂)) (x₁ + x₂) h12
    rw [e1, e2, e12, rk.map_add]; abel
  · rcases hri_mem y with ⟨x, hx⟩
    have ha : ri.toFun (N.smul a y) = f.toFun (M.smul a x) := by
      rw [ri.map_smul, ← hx, f.map_smul]
    have hlift_any : ∀ (z : N.Carrier) (hz : z ∈ (imSub f).carrier) (w : M.Carrier),
        z = f.toFun w → liftIm z hz = w + rk.toFun w := by
      rintro _ _ w rfl; exact hlift_eq w
    have e1 := hlift_any _ (hri_mem y) x hx.symm
    have ea := hlift_any _ (hri_mem (N.smul a y)) (M.smul a x) ha
    rw [e1, ea, rk.map_smul, M.smul_add']

lemma apply_genInv_apply {M N : BoolSheaf B} (f : Hom M N) (x : M.Carrier) :
    f.toFun ((genInv f).toFun (f.toFun x)) = f.toFun x := by
  classical
  let rk := (exists_retraction (kerSub f)).choose
  let hrk_mem := (exists_retraction (kerSub f)).choose_spec.1
  let ri := (exists_retraction (imSub f)).choose
  let hri_mem := (exists_retraction (imSub f)).choose_spec.1
  let hri_id := (exists_retraction (imSub f)).choose_spec.2
  have hmem : ri.toFun (f.toFun x) ∈ (imSub f).carrier := hri_mem (f.toFun x)
  change f.toFun (hmem.choose + rk.toFun hmem.choose) = f.toFun x
  have hfk : f.toFun (rk.toFun hmem.choose) = 0 := hrk_mem hmem.choose
  rw [f.map_add, hfk, add_zero, hmem.choose_spec, hri_id (f.toFun x) ⟨x, rfl⟩]

lemma genInv_apply_mem_ker {M N : BoolSheaf B} (f : Hom M N) (x : M.Carrier) :
    f.toFun ((genInv f).toFun (f.toFun x) + x) = 0 := by
  rw [f.map_add, apply_genInv_apply, N.add_self_eq_zero]

/-! ### Small coproducts in `BoolSheaf B` -/

section Coprod

variable {I : Type u} (F : I → BoolSheaf B)

private noncomputable def dsmul (a : B) (d : Π₀ i : I, (F i).Carrier) :
    Π₀ i : I, (F i).Carrier := by
  classical
  exact d.mapRange (fun i x => (F i).smul a x) (fun i => (F i).smul_zero' a)

private lemma dsmul_apply (a : B) (d : Π₀ i : I, (F i).Carrier) (i : I) :
    dsmul F a d i = (F i).smul a (d i) := by
  classical
  exact DFinsupp.mapRange_apply _ _ d i

private lemma dsmul_bot (d : Π₀ i : I, (F i).Carrier) : dsmul F ⊥ d = 0 := by
  ext i; rw [dsmul_apply, (F i).bot_smul', DFinsupp.zero_apply]

private lemma dsmul_top (d : Π₀ i : I, (F i).Carrier) : dsmul F ⊤ d = d := by
  ext i; rw [dsmul_apply, (F i).top_smul]

private lemma dsmul_zero (a : B) : dsmul F a 0 = 0 := by
  ext i; rw [dsmul_apply]; exact (F i).smul_zero' a

private lemma dsmul_mul (a b : B) (d : Π₀ i : I, (F i).Carrier) :
    dsmul F (a ⊓ b) d = dsmul F a (dsmul F b d) := by
  ext i; simp only [dsmul_apply, (F i).mul_smul]

private lemma dsmul_add (a : B) (d₁ d₂ : Π₀ i : I, (F i).Carrier) :
    dsmul F a (d₁ + d₂) = dsmul F a d₁ + dsmul F a d₂ := by
  ext i; simp only [dsmul_apply, DFinsupp.add_apply, (F i).smul_add']

private lemma dsmul_sup_disj (a b : B) (d : Π₀ i : I, (F i).Carrier) (h : Disjoint a b) :
    dsmul F (a ⊔ b) d = dsmul F a d + dsmul F b d := by
  ext i; simp only [dsmul_apply, DFinsupp.add_apply, (F i).sup_disj_smul' a b _ h]

private lemma dsmul_single (a : B) (i : I) (x : (F i).Carrier) :
    dsmul F a (by classical exact DFinsupp.single i x) =
      (by classical exact DFinsupp.single i ((F i).smul a x)) := by
  classical
  ext j
  rw [dsmul_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [DFinsupp.single_eq_of_ne h, (F j).smul_zero']

structure LocElem : Type u where
  dom : Set B
  hdisj : Pairwise (Function.onFun Disjoint (Subtype.val : dom → B))
  hsup : ⨆ a : dom, a.1 = ⊤
  val : dom → Π₀ i : I, (F i).Carrier

private def locRel (p q : LocElem F) : Prop :=
  ∀ (a : p.dom) (b : q.dom), dsmul F (a.1 ⊓ b.1) (p.val a) = dsmul F (a.1 ⊓ b.1) (q.val b)

private def locSetoid : Setoid (LocElem F) where
  r := locRel F
  iseqv :=
    { refl := fun p a b => by
        by_cases h : a = b
        · subst h; rfl
        · rw [(p.hdisj h).eq_bot, dsmul_bot, dsmul_bot]
      symm := fun h a b => by rw [inf_comm]; exact (h b a).symm
      trans := fun {p q r} h₁ h₂ a c => by
        ext i
        refine (F i).glue_unique_top (Subtype.val : q.dom → B) q.hdisj q.hsup fun b => ?_
        have e1 := congrArg (fun d : Π₀ j, (F j).Carrier => d i) (h₁ a b)
        have e2 := congrArg (fun d : Π₀ j, (F j).Carrier => d i) (h₂ b c)
        simp only [dsmul_apply] at e1 e2 ⊢
        rw [← (F i).mul_smul, ← (F i).mul_smul,
          show b.1 ⊓ (a.1 ⊓ c.1) = c.1 ⊓ (a.1 ⊓ b.1) by ac_rfl,
          (F i).mul_smul c.1, e1, ← (F i).mul_smul,
          show c.1 ⊓ (a.1 ⊓ b.1) = a.1 ⊓ (b.1 ⊓ c.1) by ac_rfl,
          (F i).mul_smul a.1, e2, ← (F i).mul_smul] }

private def locConst (d : Π₀ i : I, (F i).Carrier) : LocElem F where
  dom := {⊤}
  hdisj a b hab := absurd (Subtype.ext (a.2.trans b.2.symm)) hab
  hsup := top_unique (le_iSup (fun a : ({⊤} : Set B) => a.1) ⟨⊤, rfl⟩)
  val _ := d

private noncomputable def locAdd (p q : LocElem F) : LocElem F := by
  classical
  have hp := isPartition_inter p.hdisj q.hdisj p.hsup q.hsup
  refine ⟨_, hp.1, hp.2, fun c => ?_⟩
  exact p.val c.2.2.choose + q.val c.2.2.choose_spec.choose

private lemma locAdd_spec (p q : LocElem F) (c : (locAdd F p q).dom)
    (a : p.dom) (b : q.dom) (hc : c.1 = a.1 ⊓ b.1) :
    dsmul F c.1 ((locAdd F p q).val c) = dsmul F c.1 (p.val a + q.val b) := by
  classical
  let a' := c.2.2.choose
  let b' := c.2.2.choose_spec.choose
  have hc' : c.1 = a'.1 ⊓ b'.1 := c.2.2.choose_spec.choose_spec
  have ha : a' = a := by
    by_contra h
    have : c.1 ≤ a'.1 ⊓ a.1 := le_inf (hc'.trans_le inf_le_left) (hc.trans_le inf_le_left)
    exact c.2.1 (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
  have hb : b' = b := by
    by_contra h
    have : c.1 ≤ b'.1 ⊓ b.1 := le_inf (hc'.trans_le inf_le_right) (hc.trans_le inf_le_right)
    exact c.2.1 (le_bot_iff.mp (this.trans (q.hdisj h).le_bot))
  change dsmul F c.1 (p.val a' + q.val b') = _
  rw [ha, hb]

private noncomputable def locSmul (e : B) (p : LocElem F) : LocElem F where
  dom := p.dom
  hdisj := p.hdisj
  hsup := p.hsup
  val a := dsmul F e (p.val a)

private noncomputable def locGlue {J : Type u} (b : J → B)
    (hb : Pairwise (Function.onFun Disjoint b)) (ps : J → LocElem F) : LocElem F := by
  classical
  have hp := isPartition_glue b hb (fun j => (ps j).dom) (fun j => (ps j).hdisj)
    (fun j => (ps j).hsup)
  refine ⟨_, hp.1, hp.2, fun c => ?_⟩
  exact if h : ∃ (j : J) (a : (ps j).dom), c.1 = b j ⊓ a.1
    then (ps h.choose).val h.choose_spec.choose else 0

private lemma locGlue_inl {J : Type u} (b : J → B)
    (hb : Pairwise (Function.onFun Disjoint b)) (ps : J → LocElem F)
    (c : (locGlue F b hb ps).dom) (j : J) (a : (ps j).dom) (hc : c.1 = b j ⊓ a.1) :
    (locGlue F b hb ps).val c = (ps j).val a := by
  classical
  have h : ∃ (j' : J) (a' : (ps j').dom), c.1 = b j' ⊓ a'.1 := ⟨j, a, hc⟩
  change (if h' : ∃ (j' : J) (a' : (ps j').dom), c.1 = b j' ⊓ a'.1
    then (ps h'.choose).val h'.choose_spec.choose else 0) = _
  rw [dif_pos h]
  let j' := h.choose
  let a' := h.choose_spec.choose
  have hc' : c.1 = b j' ⊓ a'.1 := h.choose_spec.choose_spec
  have hj : j' = j := by
    by_contra hne
    have : c.1 ≤ b j' ⊓ b j := le_inf (hc'.trans_le inf_le_left) (hc.trans_le inf_le_left)
    exact c.2.1 (le_bot_iff.mp (this.trans (hb hne).le_bot))
  subst hj
  have ha : a' = a := by
    by_contra hne
    have : c.1 ≤ a'.1 ⊓ a.1 := le_inf (hc'.trans_le inf_le_right) (hc.trans_le inf_le_right)
    exact c.2.1 (le_bot_iff.mp (this.trans ((ps j').hdisj hne).le_bot))
  exact congrArg (ps j').val ha

private lemma locGlue_inr {J : Type u} (b : J → B)
    (hb : Pairwise (Function.onFun Disjoint b)) (ps : J → LocElem F)
    (c : (locGlue F b hb ps).dom) (hc : c.1 = (⨆ j, b j)ᶜ) :
    (locGlue F b hb ps).val c = 0 := by
  classical
  have hnot : ¬ ∃ (j' : J) (a' : (ps j').dom), c.1 = b j' ⊓ a'.1 := by
    rintro ⟨j', a', hc'⟩
    have h1 : c.1 ≤ ⨆ j, b j := hc'.trans_le (inf_le_left.trans (le_iSup b j'))
    have h2 : c.1 ≤ (⨆ j, b j)ᶜ := hc.le
    exact c.2.1 (le_bot_iff.mp ((le_inf h1 h2).trans inf_compl_eq_bot.le))
  exact dif_neg hnot

private lemma locRel_of_pointwise {p q : LocElem F}
    (h : ∀ (a : p.dom) (b : q.dom), a.1 ⊓ b.1 ≠ ⊥ →
      dsmul F (a.1 ⊓ b.1) (p.val a) = dsmul F (a.1 ⊓ b.1) (q.val b)) :
    locRel F p q := fun a b => by
  by_cases hab : a.1 ⊓ b.1 = ⊥
  · rw [hab, dsmul_bot, dsmul_bot]
  · exact h a b hab

private noncomputable abbrev coprodAddGrp : AddCommGroup (Quotient (locSetoid F)) := by
  have add_wd : ∀ (p₁ p₂ q₁ q₂ : LocElem F),
      @Setoid.r _ (locSetoid F) p₁ q₁ → @Setoid.r _ (locSetoid F) p₂ q₂ →
      Quotient.mk (locSetoid F) (locAdd F p₁ p₂) =
        Quotient.mk (locSetoid F) (locAdd F q₁ q₂) := by
    intro p₁ p₂ q₁ q₂ h₁ h₂
    refine Quotient.sound (locRel_of_pointwise F fun c₁ c₂ _ => ?_)
    rcases c₁.2.2 with ⟨a₁, a₂, hc₁⟩
    rcases c₂.2.2 with ⟨b₁, b₂, hc₂⟩
    have e1 := congrArg (dsmul F c₂.1) (locAdd_spec F p₁ p₂ c₁ a₁ a₂ hc₁)
    have e2 := congrArg (dsmul F c₁.1) (locAdd_spec F q₁ q₂ c₂ b₁ b₂ hc₂)
    simp only [← dsmul_mul, dsmul_add, inf_comm c₂.1 c₁.1] at e1 e2
    rw [e1, e2]
    have r1 := congrArg (dsmul F (a₂.1 ⊓ b₂.1)) (h₁ a₁ b₁)
    have r2 := congrArg (dsmul F (a₁.1 ⊓ b₁.1)) (h₂ a₂ b₂)
    simp only [← dsmul_mul] at r1 r2
    have k1 : c₁.1 ⊓ c₂.1 = a₂.1 ⊓ b₂.1 ⊓ (a₁.1 ⊓ b₁.1) := by rw [hc₁, hc₂]; ac_rfl
    have k2 : c₁.1 ⊓ c₂.1 = a₁.1 ⊓ b₁.1 ⊓ (a₂.1 ⊓ b₂.1) := by rw [hc₁, hc₂]; ac_rfl
    exact congrArg₂ (· + ·) (by rw [k1, r1]) (by rw [k2, r2])
  let addQ := Quotient.lift₂ (fun p q => Quotient.mk (locSetoid F) (locAdd F p q)) add_wd
  refine mkChar2Group (Quotient.mk (locSetoid F) (locConst F 0)) addQ ?_ ?_ ?_ ?_ ?_
  · refine Quotient.ind fun p => Quotient.ind fun q => Quotient.ind fun r => Quotient.sound ?_
    refine locRel_of_pointwise F fun c₁ c₂ _ => ?_
    rcases c₁.2.2 with ⟨ab, a₃, hc₁⟩
    rcases ab.2.2 with ⟨a₁, a₂, hab⟩
    rcases c₂.2.2 with ⟨b₁, bc, hc₂⟩
    rcases bc.2.2 with ⟨b₂, b₃, hbc⟩
    have e1 : dsmul F (c₁.1 ⊓ c₂.1) ((locAdd F (locAdd F p q) r).val c₁) =
        dsmul F (c₁.1 ⊓ c₂.1) (p.val a₁ + q.val a₂ + r.val a₃) := by
      have t1 := congrArg (dsmul F c₂.1) (locAdd_spec F _ r c₁ ab a₃ hc₁)
      have t2 := congrArg (dsmul F (a₃.1 ⊓ c₂.1)) (locAdd_spec F p q ab a₁ a₂ hab)
      simp only [← dsmul_mul, dsmul_add, inf_comm c₂.1 c₁.1] at t1 t2
      have k : a₃.1 ⊓ c₂.1 ⊓ ab.1 = c₁.1 ⊓ c₂.1 := by rw [hc₁]; ac_rfl
      have t2' : dsmul F (c₁.1 ⊓ c₂.1) ((locAdd F p q).val ab) =
          dsmul F (c₁.1 ⊓ c₂.1) (p.val a₁) + dsmul F (c₁.1 ⊓ c₂.1) (q.val a₂) := by
        rw [← k]; exact t2
      rw [t1, t2', ← dsmul_add, ← dsmul_add]
    have e2 : dsmul F (c₁.1 ⊓ c₂.1) ((locAdd F p (locAdd F q r)).val c₂) =
        dsmul F (c₁.1 ⊓ c₂.1) (p.val b₁ + (q.val b₂ + r.val b₃)) := by
      have t1 := congrArg (dsmul F c₁.1) (locAdd_spec F p _ c₂ b₁ bc hc₂)
      have t2 := congrArg (dsmul F (c₁.1 ⊓ b₁.1)) (locAdd_spec F q r bc b₂ b₃ hbc)
      simp only [← dsmul_mul, dsmul_add] at t1 t2
      have k : c₁.1 ⊓ b₁.1 ⊓ bc.1 = c₁.1 ⊓ c₂.1 := by rw [hc₂]; ac_rfl
      have t2' : dsmul F (c₁.1 ⊓ c₂.1) ((locAdd F q r).val bc) =
          dsmul F (c₁.1 ⊓ c₂.1) (q.val b₂) + dsmul F (c₁.1 ⊓ c₂.1) (r.val b₃) := by
        rw [← k]; exact t2
      rw [t1, t2', ← dsmul_add, ← dsmul_add]
    have ha1 : a₁ = b₁ := by
      by_contra h
      have : c₁.1 ⊓ c₂.1 ≤ a₁.1 ⊓ b₁.1 := le_inf
        (inf_le_left.trans (hc₁.le.trans (inf_le_left.trans (hab.le.trans inf_le_left))))
        (inf_le_right.trans (hc₂.le.trans inf_le_left))
      exact ‹c₁.1 ⊓ c₂.1 ≠ ⊥› (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
    have ha2 : a₂ = b₂ := by
      by_contra h
      have : c₁.1 ⊓ c₂.1 ≤ a₂.1 ⊓ b₂.1 := le_inf
        (inf_le_left.trans (hc₁.le.trans (inf_le_left.trans (hab.le.trans inf_le_right))))
        (inf_le_right.trans (hc₂.le.trans (inf_le_right.trans (hbc.le.trans inf_le_left))))
      exact ‹c₁.1 ⊓ c₂.1 ≠ ⊥› (le_bot_iff.mp (this.trans (q.hdisj h).le_bot))
    have ha3 : a₃ = b₃ := by
      by_contra h
      have : c₁.1 ⊓ c₂.1 ≤ a₃.1 ⊓ b₃.1 := le_inf
        (inf_le_left.trans (hc₁.le.trans inf_le_right))
        (inf_le_right.trans (hc₂.le.trans (inf_le_right.trans (hbc.le.trans inf_le_right))))
      exact ‹c₁.1 ⊓ c₂.1 ≠ ⊥› (le_bot_iff.mp (this.trans (r.hdisj h).le_bot))
    simp only [e1, e2, ha1, ha2, ha3, dsmul_add, add_assoc]
  · refine Quotient.ind fun p => Quotient.sound (locRel_of_pointwise F fun c b hne => ?_)
    rcases c.2.2 with ⟨z, a, hc⟩
    have ha : a = b := by
      by_contra h
      have : c.1 ⊓ b.1 ≤ a.1 ⊓ b.1 :=
        le_inf (inf_le_left.trans (hc.le.trans inf_le_right)) inf_le_right
      exact hne (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
    have e := congrArg (dsmul F b.1) (locAdd_spec F _ p c z a hc)
    rw [← dsmul_mul, ← dsmul_mul, inf_comm b.1 c.1] at e
    change dsmul F (c.1 ⊓ b.1) _ = _
    rw [e, show (locConst F 0).val z = 0 from rfl, zero_add, ha]
  · refine Quotient.ind fun p => Quotient.sound (locRel_of_pointwise F fun c b hne => ?_)
    rcases c.2.2 with ⟨a, z, hc⟩
    have ha : a = b := by
      by_contra h
      have : c.1 ⊓ b.1 ≤ a.1 ⊓ b.1 :=
        le_inf (inf_le_left.trans (hc.le.trans inf_le_left)) inf_le_right
      exact hne (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
    have e := congrArg (dsmul F b.1) (locAdd_spec F p _ c a z hc)
    rw [← dsmul_mul, ← dsmul_mul, inf_comm b.1 c.1] at e
    rw [e, show (locConst F 0).val z = 0 from rfl, add_zero, ha]
  · refine Quotient.ind fun p => Quotient.sound (locRel_of_pointwise F fun c x _ => ?_)
    rcases c.2.2 with ⟨a₁, a₂, hc⟩
    have ha : a₁ = a₂ := by
      by_contra h; exact c.2.1 (hc.trans (p.hdisj h).eq_bot)
    have h0 : p.val a₁ + p.val a₁ = 0 := by
      ext i; exact (F i).add_self_eq_zero (p.val a₁ i)
    have e := locAdd_spec F p p c a₁ a₂ hc
    rw [← ha, h0, dsmul_zero] at e
    have ec := congrArg (dsmul F x.1) e
    rw [← dsmul_mul, inf_comm x.1 c.1, dsmul_zero] at ec
    exact ec.trans (dsmul_zero F _).symm
  · refine Quotient.ind fun p => Quotient.ind fun q => Quotient.sound ?_
    refine locRel_of_pointwise F fun c₁ c₂ hne => ?_
    rcases c₁.2.2 with ⟨a₁, a₂, hc₁⟩
    rcases c₂.2.2 with ⟨b₂, b₁, hc₂⟩
    have h1 : a₁ = b₁ := by
      by_contra h
      have : c₁.1 ⊓ c₂.1 ≤ a₁.1 ⊓ b₁.1 := le_inf
        (inf_le_left.trans (hc₁.le.trans inf_le_left))
        (inf_le_right.trans (hc₂.le.trans inf_le_right))
      exact hne (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
    have h2 : a₂ = b₂ := by
      by_contra h
      have : c₁.1 ⊓ c₂.1 ≤ a₂.1 ⊓ b₂.1 := le_inf
        (inf_le_left.trans (hc₁.le.trans inf_le_right))
        (inf_le_right.trans (hc₂.le.trans inf_le_left))
      exact hne (le_bot_iff.mp (this.trans (q.hdisj h).le_bot))
    have e1 := congrArg (dsmul F c₂.1) (locAdd_spec F p q c₁ a₁ a₂ hc₁)
    have e2 := congrArg (dsmul F c₁.1) (locAdd_spec F q p c₂ b₂ b₁ hc₂)
    simp only [← dsmul_mul, inf_comm c₂.1 c₁.1] at e1 e2
    rw [e1, e2, h1, h2, add_comm]

noncomputable def coprodSheaf : BoolSheaf B := by
  classical
  letI : AddCommGroup (Quotient (locSetoid F)) := coprodAddGrp F
  have smul_wd : ∀ (e : B) (p q : LocElem F), @Setoid.r _ (locSetoid F) p q →
      Quotient.mk (locSetoid F) (locSmul F e p) = Quotient.mk (locSetoid F) (locSmul F e q) := by
    intro e p q h
    refine Quotient.sound fun a b => ?_
    change dsmul F (a.1 ⊓ b.1) (dsmul F e (p.val a)) = dsmul F (a.1 ⊓ b.1) (dsmul F e (q.val b))
    rw [← dsmul_mul, inf_comm _ e, dsmul_mul, h a b, ← dsmul_mul, inf_comm e, dsmul_mul]
  let smulQ : B → Quotient (locSetoid F) → Quotient (locSetoid F) := fun e =>
    Quotient.lift (fun p => Quotient.mk (locSetoid F) (locSmul F e p)) (smul_wd e)
  let glueQ : ∀ {J : Type u} (b : J → B), Pairwise (Function.onFun Disjoint b) →
      (J → Quotient (locSetoid F)) → Quotient (locSetoid F) := fun b hb xs =>
    Quotient.mk (locSetoid F) (locGlue F b hb fun j => (xs j).out)
  refine
    { Carrier := Quotient (locSetoid F)
      addGrp := coprodAddGrp F
      two_zero := fun x => neg_add_cancel x
      smul := smulQ
      top_smul := Quotient.ind fun p => Quotient.sound fun a b => by
        change dsmul F _ (dsmul F ⊤ _) = _
        rw [dsmul_top]
        exact (@Setoid.refl _ (locSetoid F) p) a b
      bot_smul := Quotient.ind fun p => Quotient.sound fun a _ => by
        change dsmul F _ (dsmul F ⊥ _) = dsmul F _ 0
        rw [dsmul_bot, dsmul_zero]
      mul_smul := fun e₁ e₂ => Quotient.ind fun p => Quotient.sound fun a b => by
        change dsmul F (a.1 ⊓ b.1) (dsmul F (e₁ ⊓ e₂) (p.val a)) =
          dsmul F (a.1 ⊓ b.1) (dsmul F e₁ (dsmul F e₂ (p.val b)))
        by_cases hab : a = b
        · cases hab; rw [dsmul_mul F e₁ e₂]
        · rw [(p.hdisj hab).eq_bot, dsmul_bot, dsmul_bot]
      smul_zero := fun e => Quotient.sound fun _ _ => by
        change dsmul F _ (dsmul F e 0) = dsmul F _ 0
        rw [dsmul_zero, dsmul_zero]
      smul_add := fun e => Quotient.ind fun p => Quotient.ind fun q => Quotient.sound <|
        locRel_of_pointwise F fun c₁ c₂ hne => by
          rcases c₁.2.2 with ⟨a₁, a₂, hc₁⟩
          rcases c₂.2.2 with ⟨b₁, b₂, hc₂⟩
          have e1 := congrArg (dsmul F (c₂.1 ⊓ e)) (locAdd_spec F p q c₁ a₁ a₂ hc₁)
          have e2 := congrArg (dsmul F c₁.1)
            (locAdd_spec F (locSmul F e p) (locSmul F e q) c₂ b₁ b₂ hc₂)
          have ha1 : a₁ = b₁ := by
            by_contra h
            have : c₁.1 ⊓ c₂.1 ≤ a₁.1 ⊓ b₁.1 := le_inf
              (inf_le_left.trans (hc₁.le.trans inf_le_left))
              (inf_le_right.trans (hc₂.le.trans inf_le_left))
            exact hne (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
          have ha2 : a₂ = b₂ := by
            by_contra h
            have : c₁.1 ⊓ c₂.1 ≤ a₂.1 ⊓ b₂.1 := le_inf
              (inf_le_left.trans (hc₁.le.trans inf_le_right))
              (inf_le_right.trans (hc₂.le.trans inf_le_right))
            exact hne (le_bot_iff.mp (this.trans (q.hdisj h).le_bot))
          change dsmul F (c₁.1 ⊓ c₂.1) (dsmul F e ((locAdd F p q).val c₁)) =
            dsmul F (c₁.1 ⊓ c₂.1) ((locAdd F (locSmul F e p) (locSmul F e q)).val c₂)
          have e1' : dsmul F (c₂.1 ⊓ e ⊓ c₁.1) ((locAdd F p q).val c₁) =
              dsmul F (c₂.1 ⊓ e ⊓ c₁.1) (p.val a₁ + q.val a₂) := by
            rw [dsmul_mul, e1, ← dsmul_mul]
          have e2' : dsmul F (c₁.1 ⊓ c₂.1)
              ((locAdd F (locSmul F e p) (locSmul F e q)).val c₂) =
              dsmul F (c₁.1 ⊓ c₂.1) (dsmul F e (p.val b₁) + dsmul F e (q.val b₂)) := by
            rw [dsmul_mul, e2, ← dsmul_mul]; rfl
          change dsmul F (c₁.1 ⊓ c₂.1) (dsmul F e ((locAdd F p q).val c₁)) =
            dsmul F (c₁.1 ⊓ c₂.1) ((locAdd F (locSmul F e p) (locSmul F e q)).val c₂)
          rw [← dsmul_mul, show c₁.1 ⊓ c₂.1 ⊓ e = c₂.1 ⊓ e ⊓ c₁.1 by ac_rfl, e1', e2', ha1, ha2,
            dsmul_add, dsmul_add, ← dsmul_mul, ← dsmul_mul,
            show c₂.1 ⊓ e ⊓ c₁.1 = c₁.1 ⊓ c₂.1 ⊓ e by ac_rfl]
      sup_disj_smul := fun e₁ e₂ => Quotient.ind fun p => fun hd => Quotient.sound <|
        locRel_of_pointwise F fun a c hne => by
          rcases c.2.2 with ⟨b₁, b₂, hc⟩
          have h1 : a = b₁ := by
            by_contra h
            have : a.1 ⊓ c.1 ≤ a.1 ⊓ b₁.1 :=
              le_inf inf_le_left (inf_le_right.trans (hc.le.trans inf_le_left))
            exact hne (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
          have h2 : a = b₂ := by
            by_contra h
            have : a.1 ⊓ c.1 ≤ a.1 ⊓ b₂.1 :=
              le_inf inf_le_left (inf_le_right.trans (hc.le.trans inf_le_right))
            exact hne (le_bot_iff.mp (this.trans (p.hdisj h).le_bot))
          have ec := congrArg (dsmul F a.1)
            (locAdd_spec F (locSmul F e₁ p) (locSmul F e₂ p) c b₁ b₂ hc)
          rw [← dsmul_mul, ← dsmul_mul] at ec
          have hval : (locSmul F e₁ p).val b₁ + (locSmul F e₂ p).val b₂ =
              dsmul F e₁ (p.val a) + dsmul F e₂ (p.val a) := by
            change dsmul F e₁ (p.val b₁) + dsmul F e₂ (p.val b₂) = _; rw [← h1, ← h2]
          exact (congrArg (dsmul F (a.1 ⊓ c.1))
            (dsmul_sup_disj F e₁ e₂ (p.val a) hd)).trans (by rw [← hval]; exact ec.symm)
      glue := glueQ
      smul_glue := fun b hb xs j => by
        have hout : Quotient.mk (locSetoid F) (xs j).out = xs j := Quotient.out_eq (xs j)
        conv_rhs => rw [← hout]
        refine Quotient.sound (locRel_of_pointwise F fun c a hne => ?_)
        rcases c.2.2 with ⟨k, ak, hc⟩ | hc
        · by_cases hjk : j = k
          · cases hjk
            have hinl := locGlue_inl F b hb (fun k => (xs k).out) c j ak hc
            have ha : ak = a := by
              by_contra h
              have : c.1 ⊓ a.1 ≤ ak.1 ⊓ a.1 :=
                le_inf (inf_le_left.trans (hc.le.trans inf_le_right)) inf_le_right
              exact hne (le_bot_iff.mp (this.trans (((xs j).out).hdisj h).le_bot))
            rw [← ha]
            exact congrArg (fun v => dsmul F (c.1 ⊓ ak.1) (dsmul F (b j) v)) hinl
          · change dsmul F (c.1 ⊓ a.1) (dsmul F (b j) _) = dsmul F (c.1 ⊓ a.1) (dsmul F (b j) _)
            have h0 : c.1 ⊓ a.1 ⊓ b j = ⊥ := le_bot_iff.mp <|
              (le_inf (inf_le_right) (inf_le_left.trans (inf_le_left.trans (hc.le.trans
                inf_le_left)))).trans (hb hjk).le_bot
            rw [← dsmul_mul, ← dsmul_mul, h0, dsmul_bot, dsmul_bot]
        · change dsmul F (c.1 ⊓ a.1) (dsmul F (b j) _) = dsmul F (c.1 ⊓ a.1) (dsmul F (b j) _)
          have h0 : c.1 ⊓ a.1 ⊓ b j = ⊥ := le_bot_iff.mp <|
            (le_inf (inf_le_right.trans (le_iSup b j))
              (inf_le_left.trans (inf_le_left.trans hc.le))).trans inf_compl_eq_bot.le
          rw [← dsmul_mul, ← dsmul_mul, h0, dsmul_bot, dsmul_bot]
      iSup_smul_glue := fun b hb xs => Quotient.sound (locRel_of_pointwise F fun c₁ c₂ hne => by
        have hc : c₁ = c₂ := by
          by_contra h; exact hne (((locGlue F b hb _).hdisj h).eq_bot)
        subst hc
        rw [inf_idem]
        change dsmul F c₁.1 (dsmul F (⨆ j, b j) _) = _
        rcases c₁.2.2 with ⟨j, a, hca⟩ | hca
        · rw [← dsmul_mul,
            inf_eq_left.mpr (hca.le.trans (inf_le_left.trans (le_iSup b j)))]
        · have hinr := locGlue_inr F b hb (fun k => (xs k).out) c₁ hca
          have h0 : dsmul F c₁.1 (dsmul F (⨆ j, b j) 0) = dsmul F c₁.1 0 := by
            rw [dsmul_zero]
          exact (congrArg (fun v => dsmul F c₁.1 (dsmul F (⨆ j, b j) v)) hinr).trans
            (h0.trans (congrArg (dsmul F c₁.1) hinr.symm)))
      glue_unique := fun {J} b hb => Quotient.ind fun p => Quotient.ind fun q => fun h hp hq => by
        have hp' : locRel F (locSmul F (⨆ j, b j) p) p := Quotient.exact hp
        have hq' : locRel F (locSmul F (⨆ j, b j) q) q := Quotient.exact hq
        refine Quotient.sound fun a c => ?_
        ext i
        have hpart : Pairwise (Function.onFun Disjoint
            (fun o : Option J => Option.elim o (⨆ j, b j)ᶜ b)) ∧
            ⨆ o : Option J, Option.elim o (⨆ j, b j)ᶜ b = ⊤ := by
          refine ⟨?_, ?_⟩
          · rintro (_ | j₁) (_ | j₂) hne
            · exact absurd rfl hne
            · exact disjoint_compl_left.mono_right (le_iSup b j₂)
            · exact disjoint_compl_right.mono_left (le_iSup b j₁)
            · exact hb fun e => hne (congrArg some e)
          · refine top_unique ?_
            rw [← sup_compl_eq_top (x := ⨆ j, b j)]
            exact sup_le (iSup_le fun j => le_iSup
              (fun o : Option J => Option.elim o (⨆ k, b k)ᶜ b) (some j))
              (le_iSup (fun o : Option J => Option.elim o (⨆ k, b k)ᶜ b) none)
        refine (F i).glue_unique_top _ hpart.1 hpart.2 ?_
        rintro (_ | j)
        · have ep := congrArg (fun d : Π₀ k, (F k).Carrier =>
            (F i).smul ((⨆ k, b k)ᶜ ⊓ c.1) (d i)) (hp' a a)
          have eq := congrArg (fun d : Π₀ k, (F k).Carrier =>
            (F i).smul ((⨆ k, b k)ᶜ ⊓ a.1) (d i)) (hq' c c)
          change (F i).smul (⨆ k, b k)ᶜ _ = (F i).smul (⨆ k, b k)ᶜ _
          simp only [locSmul, dsmul_apply, inf_idem, ← (F i).mul_smul] at ep eq ⊢
          have z1 : (⨆ k, b k)ᶜ ⊓ c.1 ⊓ (a.1 ⊓ ⨆ k, b k) = ⊥ := by
            rw [show (⨆ k, b k)ᶜ ⊓ c.1 ⊓ (a.1 ⊓ ⨆ k, b k) =
              ((⨆ k, b k)ᶜ ⊓ ⨆ k, b k) ⊓ (a.1 ⊓ c.1) by ac_rfl, compl_inf_self, bot_inf_eq]
          have z2 : (⨆ k, b k)ᶜ ⊓ a.1 ⊓ (c.1 ⊓ ⨆ k, b k) = ⊥ := by
            rw [show (⨆ k, b k)ᶜ ⊓ a.1 ⊓ (c.1 ⊓ ⨆ k, b k) =
              ((⨆ k, b k)ᶜ ⊓ ⨆ k, b k) ⊓ (a.1 ⊓ c.1) by ac_rfl, compl_inf_self, bot_inf_eq]
          rw [z1, (F i).bot_smul'] at ep
          rw [z2, (F i).bot_smul'] at eq
          have k1 : (⨆ k, b k)ᶜ ⊓ (a.1 ⊓ c.1) = (⨆ k, b k)ᶜ ⊓ c.1 ⊓ a.1 := by ac_rfl
          have k2 : (⨆ k, b k)ᶜ ⊓ (a.1 ⊓ c.1) = (⨆ k, b k)ᶜ ⊓ a.1 ⊓ c.1 := by ac_rfl
          have k12 : (⨆ k, b k)ᶜ ⊓ c.1 ⊓ a.1 = (⨆ k, b k)ᶜ ⊓ a.1 ⊓ c.1 := by ac_rfl
          rw [k1]; exact ep.symm.trans (by rw [k12]; exact eq)
        · have hj : locRel F (locSmul F (b j) p) (locSmul F (b j) q) := Quotient.exact (h j)
          have ej := congrArg (fun d : Π₀ k, (F k).Carrier => d i) (hj a c)
          change (F i).smul (b j) _ = (F i).smul (b j) _
          simp only [locSmul, dsmul_apply, ← (F i).mul_smul] at ej ⊢
          rw [show b j ⊓ (a.1 ⊓ c.1) = a.1 ⊓ c.1 ⊓ b j by ac_rfl]; exact ej }

noncomputable def coprodInj (i : I) : Hom (F i) (coprodSheaf F) where
  toFun x := by classical exact Quotient.mk (locSetoid F) (locConst F (DFinsupp.single i x))
  map_add x y := by
    classical
    refine Quotient.sound fun a c => ?_
    rcases c.2.2 with ⟨z₁, z₂, hc⟩
    have ha : a.1 = ⊤ := a.2
    have e := locAdd_spec F _ _ c z₁ z₂ hc
    rw [ha, top_inf_eq, e]
    change dsmul F c.1 (DFinsupp.single i (x + y)) =
      dsmul F c.1 (DFinsupp.single i x + DFinsupp.single i y)
    rw [DFinsupp.single_add]
  map_smul a x := by
    classical
    refine Quotient.sound fun u v => ?_
    exact congrArg (dsmul F (u.1 ⊓ v.1)) (dsmul_single F a i x).symm

private noncomputable def evalDFin {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N)
    (d : Π₀ i : I, (F i).Carrier) : N.Carrier := by
  classical
  exact ∑ i ∈ d.support, (fs i).toFun (d i)

private lemma evalDFin_eq_sum {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N)
    (d : Π₀ i : I, (F i).Carrier) (s : Finset I)
    (hs : ∀ i, d i ≠ 0 → i ∈ s) :
    evalDFin F fs d = ∑ i ∈ s, (fs i).toFun (d i) := by
  classical
  change ∑ i ∈ d.support, (fs i).toFun (d i) = _
  refine Finset.sum_subset (fun i hi => hs i (DFinsupp.mem_support_toFun d i |>.mp hi)) ?_
  intro i _ hi
  have h0 : d i = 0 := by
    by_contra h; exact hi ((DFinsupp.mem_support_toFun d i).mpr h)
  rw [h0, (fs i).map_zero]

private lemma evalDFin_add {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N)
    (d₁ d₂ : Π₀ i : I, (F i).Carrier) :
    evalDFin F fs (d₁ + d₂) = evalDFin F fs d₁ + evalDFin F fs d₂ := by
  classical
  let s := d₁.support ∪ d₂.support
  rw [evalDFin_eq_sum F fs (d₁ + d₂) s (fun i h => by
      simp only [DFinsupp.add_apply] at h
      by_cases h1 : d₁ i = 0
      · rw [h1, zero_add] at h
        exact Finset.mem_union_right _ ((DFinsupp.mem_support_toFun d₂ i).mpr h)
      · exact Finset.mem_union_left _ ((DFinsupp.mem_support_toFun d₁ i).mpr h1)),
    evalDFin_eq_sum F fs d₁ s (fun i h =>
      Finset.mem_union_left _ ((DFinsupp.mem_support_toFun d₁ i).mpr h)),
    evalDFin_eq_sum F fs d₂ s (fun i h =>
      Finset.mem_union_right _ ((DFinsupp.mem_support_toFun d₂ i).mpr h)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (fs i).map_add (d₁ i) (d₂ i)

private lemma evalDFin_smul {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N)
    (a : B) (d : Π₀ i : I, (F i).Carrier) :
    evalDFin F fs (dsmul F a d) = N.smul a (evalDFin F fs d) := by
  classical
  rw [evalDFin_eq_sum F fs (dsmul F a d) d.support (fun i h => by
      rw [dsmul_apply] at h
      refine (DFinsupp.mem_support_toFun d i).mpr fun h0 => h ?_
      rw [h0, (F i).smul_zero']),
    evalDFin_eq_sum F fs d d.support (fun i h => (DFinsupp.mem_support_toFun d i).mpr h),
    N.smul_finset_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dsmul_apply, (fs i).map_smul]

private lemma evalDFin_single {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N)
    (i : I) (x : (F i).Carrier) :
    evalDFin F fs (by classical exact DFinsupp.single i x) = (fs i).toFun x := by
  classical
  rw [evalDFin_eq_sum F fs (DFinsupp.single i x) {i} (fun j h => by
    by_cases hji : j = i
    · exact Finset.mem_singleton.mpr hji
    · exact absurd (DFinsupp.single_eq_of_ne hji) h)]
  simp

noncomputable def coprodDesc {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N) :
    Hom (coprodSheaf F) N := by
  let evalLoc : LocElem F → N.Carrier := fun p =>
    N.glue (Subtype.val : p.dom → B) p.hdisj fun a => evalDFin F fs (p.val a)
  have hwd : ∀ p q : LocElem F, @Setoid.r _ (locSetoid F) p q → evalLoc p = evalLoc q := by
    intro p q h
    rcases isPartition_inter p.hdisj q.hdisj p.hsup q.hsup with ⟨hp, ht⟩
    refine N.glue_unique_top _ hp ht ?_
    rintro ⟨c, _, a, b, rfl⟩
    dsimp only [evalLoc]
    rw [inf_comm a.1 b.1, N.mul_smul b.1 a.1, N.smul_glue, ← N.mul_smul, inf_comm b.1 a.1,
      ← evalDFin_smul F fs, h a b, evalDFin_smul F fs, N.mul_smul a.1 b.1,
      ← N.smul_glue (Subtype.val : q.dom → B) q.hdisj (fun b' => evalDFin F fs (q.val b')) b,
      ← N.mul_smul]
  refine
    { toFun := Quotient.lift evalLoc hwd
      map_add := Quotient.ind fun p => Quotient.ind fun q => ?_
      map_smul := fun e => Quotient.ind fun p => ?_ }
  · change evalLoc (locAdd F p q) = evalLoc p + evalLoc q
    refine N.glue_unique_top _ (locAdd F p q).hdisj (locAdd F p q).hsup fun c => ?_
    rcases c.2.2 with ⟨a, b, hc⟩
    dsimp only [evalLoc]
    rw [N.smul_glue, ← evalDFin_smul F fs, locAdd_spec F p q c a b hc, evalDFin_smul,
      evalDFin_add, N.smul_add', N.smul_add', hc]
    have t1 : N.smul (a.1 ⊓ b.1) (evalDFin F fs (p.val a)) =
        N.smul (a.1 ⊓ b.1) (N.glue (Subtype.val : p.dom → B) p.hdisj
          fun a' => evalDFin F fs (p.val a')) := by
      rw [inf_comm a.1 b.1, N.mul_smul, N.mul_smul, N.smul_glue]
    have t2 : N.smul (a.1 ⊓ b.1) (evalDFin F fs (q.val b)) =
        N.smul (a.1 ⊓ b.1) (N.glue (Subtype.val : q.dom → B) q.hdisj
          fun b' => evalDFin F fs (q.val b')) := by
      rw [N.mul_smul, N.mul_smul, N.smul_glue]
    rw [t1, t2]
  · change evalLoc (locSmul F e p) = N.smul e (evalLoc p)
    refine N.glue_unique_top _ p.hdisj p.hsup fun a => ?_
    dsimp only [evalLoc, locSmul]
    rw [N.smul_glue, evalDFin_smul, N.smul_comm a.1 e,
      N.smul_comm a.1 e (N.glue _ p.hdisj _), N.smul_glue]

lemma coprodInj_desc {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N) (i : I) :
    Hom.comp (coprodInj F i) (coprodDesc F fs) = fs i := by
  classical
  refine Hom.ext fun x => ?_
  change N.glue (Subtype.val : ({⊤} : Set B) → B) _ _ = (fs i).toFun x
  have h1 := N.smul_glue (Subtype.val : ({⊤} : Set B) → B)
    (locConst F (DFinsupp.single i x)).hdisj
    (fun a => evalDFin F fs ((locConst F (DFinsupp.single i x)).val a)) ⟨⊤, rfl⟩
  exact (N.top_smul _).symm.trans (h1.trans ((N.top_smul _).trans (evalDFin_single F fs i x)))

lemma loc_eq_glue (p : LocElem F) :
    (Quotient.mk (locSetoid F) p : (coprodSheaf F).Carrier) =
      (coprodSheaf F).glue (Subtype.val : p.dom → B) p.hdisj (fun a => by
        classical
        exact ∑ i ∈ (p.val a).support, (coprodInj F i).toFun (p.val a i)) := by
  classical
  refine (coprodSheaf F).glue_unique_top (Subtype.val : p.dom → B) p.hdisj p.hsup fun a => ?_
  rw [(coprodSheaf F).smul_glue]
  have hsum : ∀ (s : Finset I) (d : Π₀ i : I, (F i).Carrier),
      (∑ i ∈ s, (coprodInj F i).toFun (d i)) =
        (Quotient.mk (locSetoid F) (locConst F (∑ i ∈ s, DFinsupp.single i (d i))) :
          (coprodSheaf F).Carrier) := by
    intro s d
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
      refine Quotient.sound fun c z => ?_
      rcases c.2.2 with ⟨z₁, z₂, hc⟩
      have hz : z.1 = ⊤ := z.2
      rw [hz, inf_top_eq, locAdd_spec F _ _ c z₁ z₂ hc]; rfl
  have hd : (∑ i ∈ (p.val a).support, DFinsupp.single i (p.val a i)) = p.val a := by
    ext j
    rw [DFinsupp.finsetSum_apply]
    by_cases hj : j ∈ (p.val a).support
    · rw [Finset.sum_eq_single j
        (fun k _ hkj => DFinsupp.single_eq_of_ne (Ne.symm hkj))
        (fun h => absurd hj h), DFinsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun k hk =>
        DFinsupp.single_eq_of_ne (fun hjk : j = k => hj (hjk ▸ hk))]
      symm; by_contra h; exact hj ((DFinsupp.mem_support_toFun (p.val a) j).mpr h)
  rw [hsum, hd]
  refine Quotient.sound (locRel_of_pointwise F fun a' z hne => ?_)
  have hz : z.1 = ⊤ := z.2
  rw [hz, inf_top_eq] at hne ⊢
  change dsmul F a'.1 (dsmul F a.1 (p.val a')) = dsmul F a'.1 (dsmul F a.1 (p.val a))
  by_cases ha : a' = a
  · rw [ha]
  · rw [← dsmul_mul, ← dsmul_mul, (p.hdisj ha).eq_bot, dsmul_bot, dsmul_bot]

lemma coprodDesc_unique {N : BoolSheaf B} (fs : ∀ i, Hom (F i) N)
    (g : Hom (coprodSheaf F) N) (hg : ∀ i, Hom.comp (coprodInj F i) g = fs i) :
    g = coprodDesc F fs := by
  classical
  refine Hom.ext (Quotient.ind fun p => ?_)
  refine (congrArg g.toFun (loc_eq_glue F p)).trans ?_
  refine (g.map_glue (Subtype.val : p.dom → B) p.hdisj _).trans ?_
  change _ = N.glue (Subtype.val : p.dom → B) p.hdisj fun a => evalDFin F fs (p.val a)
  congr 1; funext a
  rw [Hom.map_finset_sum]
  change _ = ∑ i ∈ (p.val a).support, (fs i).toFun (p.val a i)
  exact Finset.sum_congr rfl fun i _ => congrArg (fun h : Hom (F i) N => h.toFun (p.val a i)) (hg i)

lemma coprod_small_factor (e : B) (x : (coprodSheaf F).Carrier)
    (hx : (coprodSheaf F).smul e x = x) :
    ∃ (A : Type u) (b : A → B) (_ : Pairwise (Function.onFun Disjoint b))
      (_ : ∀ a, b a ≠ ⊥) (_ : ∀ a, b a ≤ e) (S : A → Finset I),
      let J : Set I := { i | ∃ a : A, i ∈ S a }
      ∃ y : (coprodSheaf (fun j : J => F j.1)).Carrier,
        (coprodSheaf (fun j : J => F j.1)).smul e y = y ∧
        (coprodDesc (fun j : J => F j.1) (fun j => coprodInj F j.1)).toFun y = x := by
  classical
  rcases Quotient.exists_rep x with ⟨p, rfl⟩
  let Aset : Set p.dom := { a | e ⊓ a.1 ≠ ⊥ }
  have hdisjA : Pairwise (Function.onFun Disjoint (fun a : Aset => e ⊓ a.1.1)) :=
    fun a₁ a₂ hne => (p.hdisj (Subtype.coe_ne_coe.mpr hne)).mono inf_le_right inf_le_right
  refine ⟨Aset, fun a => e ⊓ a.1.1, hdisjA, fun a => a.2, fun _ => inf_le_left,
    fun a => (p.val a.1).support, ?_⟩
  intro J
  let embJ : ∀ (a : p.dom) (ha : e ⊓ a.1 ≠ ⊥),
      { i : I // i ∈ (p.val a).support } ↪ J := fun a ha =>
    ⟨fun i => ⟨i.1, ⟨⟨a, ha⟩, i.2⟩⟩, fun _ _ h => Subtype.ext (congrArg (fun z : J => z.1) h)⟩
  let mkSJ : ∀ a : p.dom, e ⊓ a.1 ≠ ⊥ → Finset J := fun a ha =>
    (p.val a).support.attach.map (embJ a ha)
  let restrictA : ∀ a : p.dom, e ⊓ a.1 ≠ ⊥ → Π₀ j : J, (F j.1).Carrier := fun a ha =>
    DFinsupp.mk (mkSJ a ha) fun j => (F j.1).smul e (p.val a j.1)
  let q : LocElem (fun j : J => F j.1) :=
    { dom := p.dom
      hdisj := p.hdisj
      hsup := p.hsup
      val := fun a => if ha : e ⊓ a.1 ≠ ⊥ then restrictA a ha else 0 }
  refine ⟨Quotient.mk (locSetoid _) q, ?_, ?_⟩
  · refine Quotient.sound fun a₁ a₂ => ?_
    by_cases h12 : a₁ = a₂
    · subst h12
      rw [inf_idem]
      change dsmul _ a₁.1 (dsmul _ e (q.val a₁)) = dsmul _ a₁.1 (q.val a₁)
      ext j
      simp only [dsmul_apply, q]
      by_cases ha : e ⊓ a₁.1 ≠ ⊥
      · simp only [dif_pos ha, restrictA, DFinsupp.mk_apply]
        split_ifs
        · rw [(F j.1).smul_idem]
        · rw [(F j.1).smul_zero']
      · simp only [dif_neg ha, DFinsupp.zero_apply, (F j.1).smul_zero']
    · rw [(p.hdisj h12).eq_bot, dsmul_bot, dsmul_bot]
  · rw [← hx]
    change (coprodDesc (fun j : J => F j.1) (fun j => coprodInj F j.1)).toFun
        (Quotient.mk (locSetoid _) q) =
      Quotient.mk (locSetoid F) (locSmul F e p)
    refine (coprodSheaf F).glue_unique_top (Subtype.val : p.dom → B) p.hdisj p.hsup fun a => ?_
    change (coprodSheaf F).smul a.1 ((coprodSheaf F).glue _ q.hdisj _) = _
    rw [(coprodSheaf F).smul_glue]
    by_cases ha : e ⊓ a.1 ≠ ⊥
    · have hval : q.val a = restrictA a ha := dif_pos ha
      rw [hval]
      let sJ : Finset J := mkSJ a ha
      rw [evalDFin_eq_sum (fun j : J => F j.1) (fun j => coprodInj F j.1)
        (restrictA a ha) sJ fun j hj => by
        by_contra hnot
        have h0 : restrictA a ha j = 0 := dif_neg hnot
        exact hj h0]
      have hsum_eq : (∑ j ∈ sJ, (coprodInj F j.1).toFun (restrictA a ha j)) =
          ∑ i ∈ (p.val a).support, (coprodInj F i).toFun ((F i).smul e (p.val a i)) := by
        change (∑ j ∈ (p.val a).support.attach.map (embJ a ha),
            (coprodInj F j.1).toFun (restrictA a ha j)) = _
        rw [Finset.sum_map, ← Finset.sum_attach (s := (p.val a).support)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmem : embJ a ha i ∈ mkSJ a ha :=
          Finset.mem_map.mpr ⟨i, Finset.mem_attach _ i, rfl⟩
        have hri : restrictA a ha (embJ a ha i) = (F i.1).smul e (p.val a i.1) := dif_pos hmem
        exact congrArg (coprodInj F i.1).toFun hri
      rw [hsum_eq]
      have hloc := loc_eq_glue F (locSmul F e p)
      have hsm := congrArg ((coprodSheaf F).smul a.1) hloc
      refine Eq.trans ?_ hsm.symm
      refine (congrArg ((coprodSheaf F).smul a.1) ?_).trans
        (((coprodSheaf F).smul_glue (Subtype.val : (locSmul F e p).dom → B)
          (locSmul F e p).hdisj _ a).symm)
      refine (Finset.sum_subset (fun i hi => by
        have hne := (DFinsupp.mem_support_toFun (dsmul F e (p.val a)) i).mp hi
        rw [dsmul_apply] at hne
        refine (DFinsupp.mem_support_toFun (p.val a) i).mpr fun h0 => hne ?_
        rw [h0, (F i).smul_zero']) fun i _ hi => ?_).symm
      have h0 : dsmul F e (p.val a) i = 0 := by
        by_contra h; exact hi ((DFinsupp.mem_support_toFun _ i).mpr h)
      rw [dsmul_apply] at h0
      rw [h0, (coprodInj F i).map_zero]
    · have hval : q.val a = 0 := dif_neg ha
      have ha' : e ⊓ a.1 = ⊥ := not_not.mp ha
      rw [hval, evalDFin_eq_sum (fun j : J => F j.1) (fun j => coprodInj F j.1) 0 ∅
        (fun _ h => absurd rfl h), Finset.sum_empty, (coprodSheaf F).smul_zero']
      symm
      refine Quotient.sound fun a' z => ?_
      have hz : z.1 = ⊤ := z.2
      change dsmul F (a'.1 ⊓ z.1) (dsmul F a.1 (dsmul F e (p.val a'))) =
        dsmul F (a'.1 ⊓ z.1) 0
      rw [hz, inf_top_eq]
      rw [dsmul_zero]
      by_cases h' : a' = a
      · rw [h', ← dsmul_mul, ← dsmul_mul, inf_idem, inf_comm a.1 e, ha', dsmul_bot]
      · rw [← dsmul_mul, (p.hdisj h').eq_bot, dsmul_bot]

lemma coprod_surj_lift {G : I → BoolSheaf B} (f : ∀ i, Hom (F i) (G i))
    (hsurj : ∀ i, Function.Surjective (f i).toFun) (e : B)
    (y : (coprodSheaf G).Carrier) (hy : (coprodSheaf G).smul e y = y) :
    ∃ x : (coprodSheaf F).Carrier,
      (coprodSheaf F).smul e x = x ∧
      (coprodDesc F (fun i => Hom.comp (f i) (coprodInj G i))).toFun x = y := by
  classical
  rcases Quotient.exists_rep y with ⟨q, rfl⟩
  let liftD : (Π₀ i : I, (G i).Carrier) → (Π₀ i : I, (F i).Carrier) := fun d =>
    DFinsupp.mk d.support fun i => (F i).smul e (hsurj i (d i)).choose
  let p : LocElem F :=
    { dom := q.dom
      hdisj := q.hdisj
      hsup := q.hsup
      val := fun a => liftD (q.val a) }
  refine ⟨Quotient.mk (locSetoid F) p, ?_, ?_⟩
  · refine Quotient.sound fun a₁ a₂ => ?_
    by_cases h12 : a₁ = a₂
    · subst h12
      rw [inf_idem]
      ext i
      change (F i).smul a₁.1 ((F i).smul e (p.val a₁ i)) = (F i).smul a₁.1 (p.val a₁ i)
      simp only [p, liftD, DFinsupp.mk_apply]
      split_ifs
      · rw [(F i).smul_idem]
      · rw [(F i).smul_zero']
    · rw [(q.hdisj h12).eq_bot, dsmul_bot, dsmul_bot]
  · rw [← hy]
    refine (coprodSheaf G).glue_unique_top (Subtype.val : q.dom → B) q.hdisj q.hsup fun a => ?_
    change (coprodSheaf G).smul a.1 ((coprodSheaf G).glue _ q.hdisj _) = _
    rw [(coprodSheaf G).smul_glue,
      evalDFin_eq_sum F _ (liftD (q.val a)) (q.val a).support fun i hi => by
        by_contra hnot
        simp only [liftD, DFinsupp.mk_apply, hnot, dite_false] at hi
        exact hi rfl]
    have hsum : (∑ i ∈ (q.val a).support,
        (Hom.comp (f i) (coprodInj G i)).toFun (liftD (q.val a) i)) =
        ∑ i ∈ (q.val a).support, (coprodInj G i).toFun ((G i).smul e (q.val a i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      change (coprodInj G i).toFun ((f i).toFun (liftD (q.val a) i)) = _
      simp only [liftD, DFinsupp.mk_apply, hi, dite_true, (f i).map_smul,
        (hsurj i (q.val a i)).choose_spec]
    rw [hsum]
    have hsm := congrArg ((coprodSheaf G).smul a.1) (loc_eq_glue G (locSmul G e q))
    refine Eq.trans ?_ hsm.symm
    refine (congrArg ((coprodSheaf G).smul a.1) ?_).trans
      (((coprodSheaf G).smul_glue (Subtype.val : (locSmul G e q).dom → B)
        (locSmul G e q).hdisj _ a).symm)
    refine (Finset.sum_subset (fun i hi => by
      have hne := (DFinsupp.mem_support_toFun (dsmul G e (q.val a)) i).mp hi
      rw [dsmul_apply] at hne
      refine (DFinsupp.mem_support_toFun (q.val a) i).mpr fun h0 => hne ?_
      rw [h0, (G i).smul_zero']) (fun i _ hi => by
      have h0 : dsmul G e (q.val a) i = 0 := by
        by_contra h; exact hi ((DFinsupp.mem_support_toFun _ i).mpr h)
      rw [dsmul_apply] at h0
      rw [h0, (coprodInj G i).map_zero])).symm

end Coprod

end BoolSheaf

end BoolSheafSection

-- Sections 3 & 4: Triangulated category Gr B, regular-open algebra RegOpen K, and OMA.solution.

section GradedTriangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

variable (B : Type u) [CompleteBooleanAlgebra B]

def Gr : Type (u + 1) := ℤ → BoolSheaf B

namespace Gr

variable {B}

local instance instGrCarrierGrp (M : BoolSheaf B) : AddCommGroup M.Carrier := M.addGrp

local instance instLargeCategory : LargeCategory.{u} (Gr B) where
  Hom X Y := ∀ n : ℤ, BoolSheaf.Hom (X n) (Y n)
  id X n := BoolSheaf.Hom.id (X n)
  comp f g n := BoolSheaf.Hom.comp (f n) (g n)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma hom_ext {X Y : Gr B} {f g : X ⟶ Y} (h : ∀ n x, (f n).toFun x = (g n).toFun x) : f = g := by
  funext n; exact BoolSheaf.Hom.ext (h n)

private abbrev homAddGrp (X Y : Gr B) : AddCommGroup (X ⟶ Y) :=
  mkChar2Group (fun n => BoolSheaf.Hom.zero (X n) (Y n))
    (fun f g n => BoolSheaf.Hom.add (f n) (g n))
    (fun f g h => hom_ext fun n x =>
      @add_assoc _ (Y n).addGrp.toAddSemigroup ((f n).toFun x) ((g n).toFun x) ((h n).toFun x))
    (fun f => hom_ext fun n x =>
      @zero_add _ (Y n).addGrp.toAddZeroClass ((f n).toFun x))
    (fun f => hom_ext fun n x =>
      @add_zero _ (Y n).addGrp.toAddZeroClass ((f n).toFun x))
    (fun f => hom_ext fun n x => (Y n).add_self_eq_zero ((f n).toFun x))
    (fun f g => hom_ext fun n x =>
      @add_comm _ (Y n).addGrp.toAddCommMagma ((f n).toFun x) ((g n).toFun x))

local instance instPreadditive : Preadditive (Gr B) where
  homGroup X Y := homAddGrp X Y
  add_comp _ _ _ f f' g := hom_ext fun n x => (g n).map_add ((f n).toFun x) ((f' n).toFun x)
  comp_add _ _ _ _ _ _ := rfl

lemma neg_hom {X Y : Gr B} (f : X ⟶ Y) : -f = f := rfl

lemma zero_hom_apply {X Y : Gr B} (n : ℤ) (x : (X n).Carrier) :
    ((0 : X ⟶ Y) n).toFun x = 0 := rfl

lemma add_hom_apply {X Y : Gr B} (f g : X ⟶ Y) (n : ℤ) (x : (X n).Carrier) :
    ((f + g) n).toFun x =
      @HAdd.hAdd _ _ _ (@instHAdd _ (Y n).addGrp.toAdd) ((f n).toFun x) ((g n).toFun x) := rfl

def zeroObj (B : Type u) [CompleteBooleanAlgebra B] : Gr B := fun _ => BoolSheaf.zeroSheaf B

lemma isZero_zeroObj : IsZero (zeroObj B) where
  unique_to _ := ⟨⟨0⟩, fun f => hom_ext fun n _ => (f n).map_zero⟩
  unique_from _ := ⟨⟨0⟩, fun _ => hom_ext fun _ _ => rfl⟩

local instance instHasZeroObject : HasZeroObject (Gr B) :=
  ⟨⟨zeroObj B, isZero_zeroObj⟩⟩

lemma isZero_of_all_zero {X : Gr B} (h : ∀ n (x : (X n).Carrier), x = 0) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact hom_ext fun n x => h n x

private def castSheafHom {M N : BoolSheaf B} (h : M = N) : BoolSheaf.Hom M N :=
  h ▸ BoolSheaf.Hom.id M

private def castSheafIso {M N : BoolSheaf B} (h : M = N) :
    { hom : BoolSheaf.Hom M N // ∃ inv : BoolSheaf.Hom N M,
      BoolSheaf.Hom.comp hom inv = BoolSheaf.Hom.id M ∧
      BoolSheaf.Hom.comp inv hom = BoolSheaf.Hom.id N } := by
  subst h; exact ⟨BoolSheaf.Hom.id M, BoolSheaf.Hom.id M, rfl, rfl⟩

private lemma castSheafHom_comp {L M N : BoolSheaf B} (h₁ : L = M) (h₂ : M = N) :
    BoolSheaf.Hom.comp (castSheafHom h₁) (castSheafHom h₂) = castSheafHom (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

private lemma castSheafHom_nat {M₁ M₂ N₁ N₂ : BoolSheaf B}
    (hM : M₁ = M₂) (hN : N₁ = N₂) (f : BoolSheaf.Hom M₁ N₁) (g : BoolSheaf.Hom M₂ N₂)
    (hfg : BoolSheaf.Hom.comp f (castSheafHom hN) = BoolSheaf.Hom.comp (castSheafHom hM) g) :
    BoolSheaf.Hom.comp f (castSheafHom hN) = BoolSheaf.Hom.comp (castSheafHom hM) g := hfg

private lemma eqToHom_app {X Y : Gr B} (h : X = Y) (n : ℤ) :
    (eqToHom h : X ⟶ Y) n = castSheafHom (congrFun h n) := by
  subst h; rfl

def grShiftFun (k : ℤ) : Gr B ⥤ Gr B where
  obj X n := X (n + k)
  map f n := f (n + k)
  map_id _ := rfl
  map_comp _ _ := rfl

private def grShiftIso {X Y : Gr B} (h : ∀ n, X n = Y n) : X ≅ Y where
  hom n := castSheafHom (h n)
  inv n := castSheafHom (h n).symm
  hom_inv_id := by funext n; exact castSheafHom_comp (h n) (h n).symm
  inv_hom_id := by funext n; exact castSheafHom_comp (h n).symm (h n)

private lemma castSheafHom_fun_nat (X Y : Gr B) (f : X ⟶ Y) {a b : ℤ} (h : a = b) :
    BoolSheaf.Hom.comp (f a) (castSheafHom (congrArg Y h)) =
      BoolSheaf.Hom.comp (castSheafHom (congrArg X h)) (f b) := by
  subst h; rfl

local instance instHasShift : HasShift (Gr B) ℤ :=
  hasShiftMk (Gr B) ℤ
    { F := grShiftFun
      zero := NatIso.ofComponents (fun X => grShiftIso fun n => congrArg X (add_zero n))
        (fun f => by funext n; exact castSheafHom_fun_nat _ _ f (add_zero n))
      add := fun a b => NatIso.ofComponents
        (fun X => grShiftIso fun n => congrArg X (by omega))
        (fun f => by funext n; exact castSheafHom_fun_nat _ _ f (by omega))
      assoc_hom_app := fun m₁ m₂ m₃ X => by
        funext n
        refine (castSheafHom_comp _ _).trans (Eq.symm ?_)
        refine (congrArg (fun u => BoolSheaf.Hom.comp u _) (eqToHom_app _ n)).trans ?_
        exact (congrArg (BoolSheaf.Hom.comp _) (castSheafHom_comp _ _)).trans
          (castSheafHom_comp _ _)
      zero_add_hom_app := fun m X => by
        funext n
        exact ((congrArg (fun u => BoolSheaf.Hom.comp u _) (eqToHom_app _ n)).trans
          (castSheafHom_comp _ _)).symm
      add_zero_hom_app := fun m X => by
        funext n
        exact ((congrArg (fun u => BoolSheaf.Hom.comp u _) (eqToHom_app _ n)).trans
          (castSheafHom_comp _ _)).symm }

local instance instShiftAdditive (k : ℤ) : (shiftFunctor (Gr B) k).Additive where
  map_add := rfl

def ExactPair {L M N : BoolSheaf B} (f : BoolSheaf.Hom L M) (g : BoolSheaf.Hom M N) : Prop :=
  ∀ y : M.Carrier, g.toFun y = 0 ↔ ∃ x : L.Carrier, f.toFun x = y

lemma exactPair_comp_zero {L M N : BoolSheaf B} {f : BoolSheaf.Hom L M}
    {g : BoolSheaf.Hom M N} (h : ExactPair f g) (x : L.Carrier) :
    g.toFun (f.toFun x) = 0 :=
  (h (f.toFun x)).mpr ⟨x, rfl⟩

lemma exactPair_of_iso {L₁ M₁ N₁ L₂ M₂ N₂ : BoolSheaf B}
    {f₁ : BoolSheaf.Hom L₁ M₁} {g₁ : BoolSheaf.Hom M₁ N₁}
    {f₂ : BoolSheaf.Hom L₂ M₂} {g₂ : BoolSheaf.Hom M₂ N₂}
    (eL : BoolSheaf.Hom L₂ L₁) (iL : BoolSheaf.Hom L₁ L₂)
    (eM : BoolSheaf.Hom M₂ M₁) (iM : BoolSheaf.Hom M₁ M₂)
    (eN : BoolSheaf.Hom N₂ N₁) (iN : BoolSheaf.Hom N₁ N₂)
    (hL : ∀ x, eL.toFun (iL.toFun x) = x)
    (hM₁ : ∀ y, iM.toFun (eM.toFun y) = y)
    (hN₁ : ∀ z, iN.toFun (eN.toFun z) = z)
    (hf : ∀ x, eM.toFun (f₂.toFun x) = f₁.toFun (eL.toFun x))
    (hg : ∀ y, eN.toFun (g₂.toFun y) = g₁.toFun (eM.toFun y))
    (hex : ExactPair f₁ g₁) : ExactPair f₂ g₂ := by
  intro y
  constructor
  · intro hy
    have h1 : g₁.toFun (eM.toFun y) = 0 := by
      rw [← hg y, hy]; exact eN.map_zero
    rcases (hex (eM.toFun y)).mp h1 with ⟨x, hx⟩
    refine ⟨iL.toFun x, ?_⟩
    have := congrArg iM.toFun (hf (iL.toFun x))
    rw [hM₁, hL, hx, hM₁] at this
    exact this
  · rintro ⟨x, rfl⟩
    have h1 : eN.toFun (g₂.toFun (f₂.toFun x)) = 0 := by
      rw [hg, hf]; exact exactPair_comp_zero hex (eL.toFun x)
    have := congrArg iN.toFun h1
    rw [hN₁] at this
    exact this.trans iN.map_zero

def IsDistTri (T : Triangle (Gr B)) : Prop :=
  ∀ n : ℤ,
    ExactPair (T.mor₁ n) (T.mor₂ n) ∧
    ExactPair (T.mor₂ n) (T.mor₃ n) ∧
    ExactPair (T.mor₃ n) (T.mor₁ (n + 1))

lemma isDistTri_of_iso {T₁ T₂ : Triangle (Gr B)} (h₁ : IsDistTri T₁) (e : T₂ ≅ T₁) :
    IsDistTri T₂ := by
  have c1 : ∀ n x, (e.hom.hom₂ n).toFun ((T₂.mor₁ n).toFun x) =
      (T₁.mor₁ n).toFun ((e.hom.hom₁ n).toFun x) := fun n x =>
    congrArg (fun f : T₂.obj₁ ⟶ T₁.obj₂ => (f n).toFun x) e.hom.comm₁
  have c2 : ∀ n y, (e.hom.hom₃ n).toFun ((T₂.mor₂ n).toFun y) =
      (T₁.mor₂ n).toFun ((e.hom.hom₂ n).toFun y) := fun n y =>
    congrArg (fun f : T₂.obj₂ ⟶ T₁.obj₃ => (f n).toFun y) e.hom.comm₂
  have c3 : ∀ n z, (e.hom.hom₁ (n + 1)).toFun ((T₂.mor₃ n).toFun z) =
      (T₁.mor₃ n).toFun ((e.hom.hom₃ n).toFun z) := fun n z =>
    congrArg (fun f : T₂.obj₃ ⟶ T₁.obj₁⟦(1 : ℤ)⟧ => (f n).toFun z) e.hom.comm₃
  have inv1 : ∀ n x, (e.hom.hom₁ n).toFun ((e.inv.hom₁ n).toFun x) = x := fun n x =>
    congrArg (fun f : T₁.obj₁ ⟶ T₁.obj₁ => (f n).toFun x)
      (congrArg TriangleMorphism.hom₁ e.inv_hom_id)
  have hom1 : ∀ n x, (e.inv.hom₁ n).toFun ((e.hom.hom₁ n).toFun x) = x := fun n x =>
    congrArg (fun f : T₂.obj₁ ⟶ T₂.obj₁ => (f n).toFun x)
      (congrArg TriangleMorphism.hom₁ e.hom_inv_id)
  have inv2 : ∀ n x, (e.hom.hom₂ n).toFun ((e.inv.hom₂ n).toFun x) = x := fun n x =>
    congrArg (fun f : T₁.obj₂ ⟶ T₁.obj₂ => (f n).toFun x)
      (congrArg TriangleMorphism.hom₂ e.inv_hom_id)
  have hom2 : ∀ n x, (e.inv.hom₂ n).toFun ((e.hom.hom₂ n).toFun x) = x := fun n x =>
    congrArg (fun f : T₂.obj₂ ⟶ T₂.obj₂ => (f n).toFun x)
      (congrArg TriangleMorphism.hom₂ e.hom_inv_id)
  have inv3 : ∀ n x, (e.hom.hom₃ n).toFun ((e.inv.hom₃ n).toFun x) = x := fun n x =>
    congrArg (fun f : T₁.obj₃ ⟶ T₁.obj₃ => (f n).toFun x)
      (congrArg TriangleMorphism.hom₃ e.inv_hom_id)
  have hom3 : ∀ n x, (e.inv.hom₃ n).toFun ((e.hom.hom₃ n).toFun x) = x := fun n x =>
    congrArg (fun f : T₂.obj₃ ⟶ T₂.obj₃ => (f n).toFun x)
      (congrArg TriangleMorphism.hom₃ e.hom_inv_id)
  intro n
  exact
    ⟨exactPair_of_iso _ _ _ _ _ _ (inv1 n) (hom2 n) (hom3 n) (c1 n) (c2 n) (h₁ n).1,
     exactPair_of_iso _ _ _ _ _ _ (inv2 n) (hom3 n) (hom1 (n + 1)) (c2 n) (c3 n) (h₁ n).2.1,
     exactPair_of_iso _ _ _ _ _ _ (inv3 n) (hom1 (n + 1)) (hom2 (n + 1))
       (c3 n) (c1 (n + 1)) (h₁ n).2.2⟩

lemma isDistTri_contractible (X : Gr B) : IsDistTri (contractibleTriangle X) := by
  intro n
  let Z0 : Gr B := (contractibleTriangle X).obj₃
  have hZ0 : IsZero Z0 := Limits.isZero_zero (Gr B)
  have hsub : Subsingleton ((Z0 n).Carrier) := ⟨fun a b => by
    have h0 : 𝟙 Z0 = 0 := hZ0.eq_of_src _ _
    have ha := congrArg (fun f : Z0 ⟶ Z0 => (f n).toFun a) h0
    have hb := congrArg (fun f : Z0 ⟶ Z0 => (f n).toFun b) h0
    exact ha.trans hb.symm⟩
  refine ⟨fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => hsub.elim _ _⟩,
    fun z => ⟨fun _ => ⟨0, hsub.elim _ _⟩, fun _ => rfl⟩,
    fun x => ⟨fun hx => ⟨0, ((contractibleTriangle X).mor₃ n).map_zero.trans hx.symm⟩, ?_⟩⟩
  rintro ⟨z, rfl⟩
  rw [show z = 0 from hsub.elim z 0]
  exact ((contractibleTriangle X).mor₃ n).map_zero

lemma exists_cocone {X Y : Gr B} (f : X ⟶ Y) :
    ∃ (Z : Gr B) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), IsDistTri (Triangle.mk f g h) := by
  classical
  have hret : ∀ n, ∃ r : BoolSheaf.Hom (Y n) (Y n),
      (∀ y, r.toFun y ∈ (BoolSheaf.imSub (f n)).carrier) ∧
      ∀ y ∈ (BoolSheaf.imSub (f n)).carrier, r.toFun y = y :=
    fun n => BoolSheaf.exists_retraction (BoolSheaf.imSub (f n))
  choose r hr_mem hr_id using hret
  let proj : ∀ n, BoolSheaf.Hom (Y n) (Y n) := fun n =>
    BoolSheaf.Hom.add (BoolSheaf.Hom.id (Y n)) (r n)
  let Z : Gr B := fun n => BoolSheaf.prodSheaf
    (BoolSheaf.subToSheaf (BoolSheaf.imSub (proj n)))
    (BoolSheaf.subToSheaf (BoolSheaf.kerSub (f (n + 1))))
  let g : Y ⟶ Z := fun n =>
    { toFun := fun y => (⟨(proj n).toFun y, ⟨y, rfl⟩⟩, ⟨0, (f (n + 1)).map_zero⟩)
      map_add := fun y₁ y₂ => Prod.ext (Subtype.ext ((proj n).map_add y₁ y₂))
        (Subtype.ext (add_zero (0 : (X (n + 1)).Carrier)).symm)
      map_smul := fun a y => Prod.ext (Subtype.ext ((proj n).map_smul a y))
        (Subtype.ext ((X (n + 1)).smul_zero' a).symm) }
  let h : Z ⟶ X⟦(1 : ℤ)⟧ := fun n =>
    { toFun := fun z => z.2.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  refine ⟨Z, g, h, fun n => ⟨?_, ?_, ?_⟩⟩
  · intro (y : (Y n).Carrier)
    constructor
    · intro hy
      have hp : y + (r n).toFun y = 0 := congrArg (fun z : (Z n).Carrier => z.1.1) hy
      have heq : y = (r n).toFun y := by
        calc
          y = y + ((r n).toFun y + (r n).toFun y) := by
            rw [(Y n).add_self_eq_zero, add_zero]
          _ = (y + (r n).toFun y) + (r n).toFun y := (add_assoc _ _ _).symm
          _ = (r n).toFun y := by rw [hp, zero_add]
      rw [heq]; exact hr_mem n y
    · rintro ⟨x, rfl⟩
      refine Prod.ext (Subtype.ext ?_) rfl
      change (f n).toFun x + (r n).toFun ((f n).toFun x) = 0
      rw [hr_id n _ ⟨x, rfl⟩, (Y n).add_self_eq_zero]
  · rintro ⟨⟨w, y, rfl⟩, ⟨k, hk⟩⟩
    constructor
    · intro hk0
      exact ⟨y, Prod.ext rfl (Subtype.ext hk0.symm)⟩
    · rintro ⟨y', hy'⟩
      exact (congrArg (fun z : (Z n).Carrier => z.2.1) hy').symm
  · intro x
    exact ⟨fun hx => ⟨(⟨0, (BoolSheaf.imSub (proj n)).zero_mem⟩, ⟨x, hx⟩), rfl⟩,
      by rintro ⟨⟨_, ⟨_, hx⟩⟩, rfl⟩; exact hx⟩

lemma isDistTri_rotate (T : Triangle (Gr B)) : IsDistTri T ↔ IsDistTri T.rotate := by
  refine ⟨fun h n => ⟨(h n).2.1, (h n).2.2, (h (n + 1)).1⟩, fun h n => ⟨?_, (h n).1, (h n).2.1⟩⟩
  have hp2 : ExactPair (T.mor₁ (n - 1 + 1)) (T.mor₂ (n - 1 + 1)) := (h (n - 1)).2.2
  have hgen : ∀ (k m : ℤ), k = m → ExactPair (T.mor₁ k) (T.mor₂ k) →
      ExactPair (T.mor₁ m) (T.mor₂ m) := by rintro _ _ rfl h'; exact h'
  exact hgen (n - 1 + 1) n (sub_add_cancel n 1) hp2

lemma complete_morphism (T₁ T₂ : Triangle (Gr B)) (h₁ : IsDistTri T₁) (h₂ : IsDistTri T₂)
    (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂) (hcomm : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    ∃ c : T₁.obj₃ ⟶ T₂.obj₃,
      T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T₂.mor₃ := by
  let c : T₁.obj₃ ⟶ T₂.obj₃ := fun n =>
    let q := BoolSheaf.genInv (T₁.mor₂ n)
    let s : BoolSheaf.Hom (T₂.obj₁ (n + 1)) (T₂.obj₃ n) := BoolSheaf.genInv (T₂.mor₃ n)
    BoolSheaf.Hom.add
      (BoolSheaf.Hom.comp q (BoolSheaf.Hom.comp (b n) (T₂.mor₂ n)))
      (BoolSheaf.Hom.comp (T₁.mor₃ n) (BoolSheaf.Hom.comp (a (n + 1)) s))
  have hc : ∀ n x, (b n).toFun ((T₁.mor₁ n).toFun x) = (T₂.mor₁ n).toFun ((a n).toFun x) :=
    fun n x => congrArg (fun f : T₁.obj₁ ⟶ T₂.obj₂ => (f n).toFun x) hcomm
  refine ⟨c, hom_ext fun n y => ?_, hom_ext fun n z => ?_⟩
  · let q := BoolSheaf.genInv (T₁.mor₂ n)
    let s : BoolSheaf.Hom (T₂.obj₁ (n + 1)) (T₂.obj₃ n) := BoolSheaf.genInv (T₂.mor₃ n)
    change (T₂.mor₂ n).toFun ((b n).toFun (q.toFun ((T₁.mor₂ n).toFun y))) +
        s.toFun ((a (n + 1)).toFun ((T₁.mor₃ n).toFun ((T₁.mor₂ n).toFun y))) =
      (T₂.mor₂ n).toFun ((b n).toFun y)
    have hz : ((T₁.mor₃ n).toFun ((T₁.mor₂ n).toFun y) : (T₁.obj₁ (n + 1)).Carrier) = 0 :=
      exactPair_comp_zero (h₁ n).2.1 y
    have ha0 : s.toFun ((a (n + 1)).toFun ((T₁.mor₃ n).toFun ((T₁.mor₂ n).toFun y))) = 0 :=
      (congrArg (fun t => s.toFun ((a (n + 1)).toFun t)) hz).trans
        ((congrArg s.toFun (a (n + 1)).map_zero).trans s.map_zero)
    rw [ha0, add_zero]
    have hker : (T₁.mor₂ n).toFun (q.toFun ((T₁.mor₂ n).toFun y) + y) = 0 :=
      BoolSheaf.genInv_apply_mem_ker (T₁.mor₂ n) y
    rcases ((h₁ n).1 _).mp hker with ⟨x, hx⟩
    have hdiff : (T₂.mor₂ n).toFun ((b n).toFun (q.toFun ((T₁.mor₂ n).toFun y))) +
        (T₂.mor₂ n).toFun ((b n).toFun y) = 0 := by
      rw [← (T₂.mor₂ n).map_add, ← (b n).map_add, ← hx, hc n x]
      exact exactPair_comp_zero (h₂ n).1 ((a n).toFun x)
    calc
      (T₂.mor₂ n).toFun ((b n).toFun (q.toFun ((T₁.mor₂ n).toFun y)))
          = (T₂.mor₂ n).toFun ((b n).toFun (q.toFun ((T₁.mor₂ n).toFun y))) +
              (T₂.mor₂ n).toFun ((b n).toFun y) + (T₂.mor₂ n).toFun ((b n).toFun y) := by
            rw [add_assoc, (T₂.obj₃ n).add_self_eq_zero, add_zero]
      _ = (T₂.mor₂ n).toFun ((b n).toFun y) := by rw [hdiff, zero_add]
  · let q := BoolSheaf.genInv (T₁.mor₂ n)
    let s : BoolSheaf.Hom (T₂.obj₁ (n + 1)) (T₂.obj₃ n) := BoolSheaf.genInv (T₂.mor₃ n)
    change (a (n + 1)).toFun ((T₁.mor₃ n).toFun z) =
      (T₂.mor₃ n).toFun ((T₂.mor₂ n).toFun ((b n).toFun (q.toFun z)) +
        s.toFun ((a (n + 1)).toFun ((T₁.mor₃ n).toFun z)))
    have hz2 : (T₂.mor₃ n).toFun ((T₂.mor₂ n).toFun ((b n).toFun (q.toFun z))) = 0 :=
      exactPair_comp_zero (h₂ n).2.1 _
    have hz1 : (T₁.mor₁ (n + 1)).toFun ((T₁.mor₃ n).toFun z) = 0 :=
      exactPair_comp_zero (h₁ n).2.2 z
    rw [(T₂.mor₃ n).map_add, hz2, zero_add]
    have hker : (T₂.mor₁ (n + 1)).toFun ((a (n + 1)).toFun ((T₁.mor₃ n).toFun z)) = 0 :=
      (hc (n + 1) _).symm.trans ((congrArg (b (n + 1)).toFun hz1).trans (b (n + 1)).map_zero)
    rcases ((h₂ n).2.2 _).mp hker with ⟨z', hz'⟩
    exact ((congrArg (fun t => (T₂.mor₃ n).toFun (s.toFun t)) hz'.symm).trans
      ((BoolSheaf.apply_genInv_apply (T₂.mor₃ n) z').trans hz')).symm

local instance instPretriangulated : Pretriangulated (Gr B) where
  distinguishedTriangles := { T | IsDistTri T }
  isomorphic_distinguished _ h₁ _ e := isDistTri_of_iso h₁ e
  contractible_distinguished := isDistTri_contractible
  distinguished_cocone_triangle := exists_cocone
  rotate_distinguished_triangle := isDistTri_rotate
  complete_distinguished_triangle_morphism := complete_morphism

private lemma eq_of_add_eq_zero {M : BoolSheaf B} {x y : M.Carrier}
    (h : x + y = 0) : x = y := by
  let _ : AddCommGroup M.Carrier := M.addGrp
  calc
    x = x + (y + y) := by rw [M.add_self_eq_zero, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

local instance instIsTriangulated : IsTriangulated (Gr B) where
  octahedron_axiom := by
    intro X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃ comm v₁₂ w₁₂ h₁₂ v₂₃ w₂₃ h₂₃ v₁₃ w₁₃ h₁₃
    let w₁₂' : ∀ n, BoolSheaf.Hom (Z₁₂ n) (X₁ (n + 1)) := fun n => w₁₂ n
    let w₂₃' : ∀ n, BoolSheaf.Hom (Z₂₃ n) (X₂ (n + 1)) := fun n => w₂₃ n
    let w₁₃' : ∀ n, BoolSheaf.Hom (Z₁₃ n) (X₁ (n + 1)) := fun n => w₁₃ n
    have e12 : ∀ n, ExactPair (u₁₂ n) (v₁₂ n) ∧ ExactPair (v₁₂ n) (w₁₂' n) ∧
        ExactPair (w₁₂' n) (u₁₂ (n + 1)) := h₁₂
    have e23 : ∀ n, ExactPair (u₂₃ n) (v₂₃ n) ∧ ExactPair (v₂₃ n) (w₂₃' n) ∧
        ExactPair (w₂₃' n) (u₂₃ (n + 1)) := h₂₃
    have e13 : ∀ n, ExactPair (u₁₃ n) (v₁₃ n) ∧ ExactPair (v₁₃ n) (w₁₃' n) ∧
        ExactPair (w₁₃' n) (u₁₃ (n + 1)) := h₁₃
    have hu : ∀ n x, (u₂₃ n).toFun ((u₁₂ n).toFun x) = (u₁₃ n).toFun x := fun n x =>
      congrArg (fun f : X₁ ⟶ X₃ => (f n).toFun x) comm
    let q₁₂ : ∀ n, BoolSheaf.Hom (Z₁₂ n) (X₂ n) := fun n => BoolSheaf.genInv (v₁₂ n)
    let q₁₃ : ∀ n, BoolSheaf.Hom (Z₁₃ n) (X₃ n) := fun n => BoolSheaf.genInv (v₁₃ n)
    let s₁₃ : ∀ n, BoolSheaf.Hom (X₁ (n + 1)) (Z₁₃ n) := fun n => BoolSheaf.genInv (w₁₃' n)
    let s₂₃ : ∀ n, BoolSheaf.Hom (X₂ (n + 1)) (Z₂₃ n) := fun n => BoolSheaf.genInv (w₂₃' n)
    let m₁ : Z₁₂ ⟶ Z₁₃ := fun n =>
      BoolSheaf.Hom.add
        (BoolSheaf.Hom.comp (q₁₂ n) (BoolSheaf.Hom.comp (u₂₃ n) (v₁₃ n)))
        (BoolSheaf.Hom.comp (w₁₂' n) (s₁₃ n))
    let m₃ : Z₁₃ ⟶ Z₂₃ := fun n =>
      BoolSheaf.Hom.add
        (BoolSheaf.Hom.comp
          (BoolSheaf.Hom.add (BoolSheaf.Hom.id (Z₁₃ n))
            (BoolSheaf.Hom.comp (w₁₃' n) (s₁₃ n)))
          (BoolSheaf.Hom.comp (q₁₃ n) (v₂₃ n)))
        (BoolSheaf.Hom.comp (w₁₃' n) (BoolSheaf.Hom.comp (u₁₂ (n + 1)) (s₂₃ n)))
    have hc₁ : ∀ n x₂, (m₁ n).toFun ((v₁₂ n).toFun x₂) = (v₁₃ n).toFun ((u₂₃ n).toFun x₂) := by
      intro n x₂
      change (v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun ((v₁₂ n).toFun x₂))) +
          (s₁₃ n).toFun ((w₁₂' n).toFun ((v₁₂ n).toFun x₂)) = _
      rw [exactPair_comp_zero (e12 n).2.1, (s₁₃ n).map_zero, add_zero]
      rcases ((e12 n).1 _).mp (BoolSheaf.genInv_apply_mem_ker (v₁₂ n) x₂) with ⟨x₁, hx₁⟩
      refine eq_of_add_eq_zero ?_
      rw [← (v₁₃ n).map_add, ← (u₂₃ n).map_add, ← hx₁, hu n x₁]
      exact exactPair_comp_zero (e13 n).1 x₁
    have hc₂ : ∀ n z, (w₁₃' n).toFun ((m₁ n).toFun z) = (w₁₂' n).toFun z := by
      intro n z
      change (w₁₃' n).toFun ((v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z)) +
        (s₁₃ n).toFun ((w₁₂' n).toFun z)) = (w₁₂' n).toFun z
      have hvw0 : (w₁₃' n).toFun ((v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z))) = 0 :=
        exactPair_comp_zero (e13 n).2.1 _
      rw [(w₁₃' n).map_add, hvw0, zero_add]
      have hk : (u₁₃ (n + 1)).toFun ((w₁₂' n).toFun z) = 0 :=
        (hu (n + 1) _).symm.trans
          ((congrArg (u₂₃ (n + 1)).toFun (exactPair_comp_zero (e12 n).2.2 z)).trans
            (u₂₃ (n + 1)).map_zero)
      rcases ((e13 n).2.2 _).mp hk with ⟨z', hz'⟩
      exact (congrArg (fun t => (w₁₃' n).toFun ((s₁₃ n).toFun t)) hz'.symm).trans
        ((BoolSheaf.apply_genInv_apply (w₁₃' n) z').trans hz')
    have hc₃ : ∀ n x₃, (m₃ n).toFun ((v₁₃ n).toFun x₃) = (v₂₃ n).toFun x₃ := by
      intro n x₃
      change (v₂₃ n).toFun ((q₁₃ n).toFun
          ((v₁₃ n).toFun x₃ + (s₁₃ n).toFun ((w₁₃' n).toFun ((v₁₃ n).toFun x₃)))) +
          (s₂₃ n).toFun ((u₁₂ (n + 1)).toFun ((w₁₃' n).toFun ((v₁₃ n).toFun x₃))) = _
      rw [exactPair_comp_zero (e13 n).2.1, (s₁₃ n).map_zero, add_zero, (u₁₂ (n + 1)).map_zero,
        (s₂₃ n).map_zero, add_zero]
      rcases ((e13 n).1 _).mp (BoolSheaf.genInv_apply_mem_ker (v₁₃ n) x₃) with ⟨x₁, hx₁⟩
      refine eq_of_add_eq_zero ?_
      rw [← (v₂₃ n).map_add, ← hx₁, ← hu n x₁]
      exact exactPair_comp_zero (e23 n).1 _
    have hc₄ : ∀ n z, (w₂₃' n).toFun ((m₃ n).toFun z) =
        (u₁₂ (n + 1)).toFun ((w₁₃' n).toFun z) := by
      intro n z
      change (w₂₃' n).toFun ((v₂₃ n).toFun _ +
          (s₂₃ n).toFun ((u₁₂ (n + 1)).toFun ((w₁₃' n).toFun z))) = _
      rw [(w₂₃' n).map_add, exactPair_comp_zero (e23 n).2.1, zero_add]
      have hk : (u₂₃ (n + 1)).toFun ((u₁₂ (n + 1)).toFun ((w₁₃' n).toFun z)) = 0 := by
        rw [hu (n + 1)]; exact exactPair_comp_zero (e13 n).2.2 z
      rcases ((e23 n).2.2 _).mp hk with ⟨z₂, hz₂⟩
      rw [← hz₂, BoolSheaf.apply_genInv_apply]
    refine ⟨⟨m₁, m₃, hom_ext hc₁, hom_ext hc₂, hom_ext hc₃, hom_ext fun n z => (hc₄ n z).symm,
      fun n => ⟨?_, ?_, ?_⟩⟩⟩
    · intro (z' : (Z₁₃ n).Carrier)
      constructor
      · intro (hz' : (m₃ n).toFun z' = 0)
        have hw : (u₁₂ (n + 1)).toFun ((w₁₃' n).toFun z') = 0 :=
          (hc₄ n z').symm.trans ((congrArg (w₂₃' n).toFun hz').trans (w₂₃' n).map_zero)
        rcases ((e12 n).2.2 _).mp hw with ⟨za, hza⟩
        let z'' : (Z₁₃ n).Carrier := z' + (m₁ n).toFun za
        have hw'' : (w₁₃' n).toFun z'' = 0 := by
          rw [(w₁₃' n).map_add, hc₂ n za, hza, (X₁ (n + 1)).add_self_eq_zero]
        rcases ((e13 n).2.1 _).mp hw'' with ⟨x₃, hx₃⟩
        have hm₁_zero : ∀ z : (Z₁₂ n).Carrier, (m₃ n).toFun ((m₁ n).toFun z) = 0 := by
          intro z
          have hsub : (m₁ n).toFun z + (s₁₃ n).toFun ((w₁₃' n).toFun ((m₁ n).toFun z)) =
              (v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z)) := by
            rw [hc₂ n z]
            change (v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z)) +
              (s₁₃ n).toFun ((w₁₂' n).toFun z) + (s₁₃ n).toFun ((w₁₂' n).toFun z) = _
            rw [add_assoc, (Z₁₃ n).add_self_eq_zero, add_zero]
          change (v₂₃ n).toFun ((q₁₃ n).toFun
              ((m₁ n).toFun z + (s₁₃ n).toFun ((w₁₃' n).toFun ((m₁ n).toFun z)))) +
            (s₂₃ n).toFun ((u₁₂ (n + 1)).toFun ((w₁₃' n).toFun ((m₁ n).toFun z))) = 0
          rw [hsub, hc₂ n z, exactPair_comp_zero (e12 n).2.2, (s₂₃ n).map_zero, add_zero]
          have h1 := hc₃ n ((u₂₃ n).toFun ((q₁₂ n).toFun z))
          change (v₂₃ n).toFun ((q₁₃ n).toFun ((v₁₃ n).toFun _ +
            (s₁₃ n).toFun ((w₁₃' n).toFun ((v₁₃ n).toFun _)))) +
            (s₂₃ n).toFun ((u₁₂ (n + 1)).toFun ((w₁₃' n).toFun ((v₁₃ n).toFun _))) = _ at h1
          rw [exactPair_comp_zero (e13 n).2.1, (s₁₃ n).map_zero, add_zero, (u₁₂ (n + 1)).map_zero,
            (s₂₃ n).map_zero, add_zero] at h1
          rw [h1]; exact exactPair_comp_zero (e23 n).1 _
        have hv₂₃ : (v₂₃ n).toFun x₃ = 0 := by
          rw [← hc₃ n x₃, hx₃, (m₃ n).map_add, hz', hm₁_zero za, zero_add]
        rcases ((e23 n).1 _).mp hv₂₃ with ⟨x₂, rfl⟩
        refine ⟨za + (v₁₂ n).toFun x₂, ?_⟩
        change (m₁ n).toFun (za + (v₁₂ n).toFun x₂) = z'
        rw [(m₁ n).map_add, hc₁ n x₂, hx₃]
        change (m₁ n).toFun za + (z' + (m₁ n).toFun za) = z'
        rw [add_comm z', ← add_assoc, (Z₁₃ n).add_self_eq_zero, zero_add]
      · rintro ⟨z : (Z₁₂ n).Carrier, rfl⟩
        have hsub : (m₁ n).toFun z + (s₁₃ n).toFun ((w₁₃' n).toFun ((m₁ n).toFun z)) =
            (v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z)) := by
          rw [hc₂ n z]
          change (v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z)) +
            (s₁₃ n).toFun ((w₁₂' n).toFun z) + (s₁₃ n).toFun ((w₁₂' n).toFun z) = _
          rw [add_assoc, (Z₁₃ n).add_self_eq_zero, add_zero]
        change (v₂₃ n).toFun ((q₁₃ n).toFun
            ((m₁ n).toFun z + (s₁₃ n).toFun ((w₁₃' n).toFun ((m₁ n).toFun z)))) +
          (s₂₃ n).toFun ((u₁₂ (n + 1)).toFun ((w₁₃' n).toFun ((m₁ n).toFun z))) = 0
        rw [hsub, hc₂ n z, exactPair_comp_zero (e12 n).2.2, (s₂₃ n).map_zero, add_zero]
        rcases ((e13 n).1 _).mp (BoolSheaf.genInv_apply_mem_ker (v₁₃ n)
          ((u₂₃ n).toFun ((q₁₂ n).toFun z))) with ⟨x₁, hx₁⟩
        have : (v₂₃ n).toFun ((q₁₃ n).toFun
            ((v₁₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z)))) =
            (v₂₃ n).toFun ((u₂₃ n).toFun ((q₁₂ n).toFun z)) := by
          refine eq_of_add_eq_zero ?_
          rw [← (v₂₃ n).map_add, ← hx₁, ← hu n x₁]
          exact exactPair_comp_zero (e23 n).1 _
        rw [this]; exact exactPair_comp_zero (e23 n).1 _
    · intro (z₂ : (Z₂₃ n).Carrier)
      constructor
      · intro hδ
        change (v₁₂ (n + 1)).toFun ((w₂₃' n).toFun z₂) = 0 at hδ
        rcases ((e12 (n + 1)).1 _).mp hδ with ⟨x₁, hx₁⟩
        have hk : (u₁₃ (n + 1)).toFun x₁ = 0 := by
          rw [← hu (n + 1), hx₁]; exact exactPair_comp_zero (e23 n).2.2 z₂
        rcases ((e13 n).2.2 _).mp hk with ⟨za, hza⟩
        have hw : (w₂₃' n).toFun (z₂ + (m₃ n).toFun za) = 0 := by
          rw [(w₂₃' n).map_add, hc₄ n za, hza, hx₁, (X₂ (n + 1)).add_self_eq_zero]
        rcases ((e23 n).2.1 _).mp hw with ⟨x₃, hx₃⟩
        refine ⟨za + (v₁₃ n).toFun x₃, ?_⟩
        change (m₃ n).toFun (za + (v₁₃ n).toFun x₃) = z₂
        rw [(m₃ n).map_add, hc₃ n x₃, hx₃, add_comm z₂, ← add_assoc,
          (Z₂₃ n).add_self_eq_zero, zero_add]
      · rintro ⟨z' : (Z₁₃ n).Carrier, rfl⟩
        change (v₁₂ (n + 1)).toFun ((w₂₃' n).toFun ((m₃ n).toFun z')) = _
        rw [hc₄ n z']; exact exactPair_comp_zero (e12 (n + 1)).1 _
    · intro (z₁ : (Z₁₂ (n + 1)).Carrier)
      constructor
      · intro (hm : (m₁ (n + 1)).toFun z₁ = 0)
        have hw : (w₁₂' (n + 1)).toFun z₁ = 0 :=
          (hc₂ (n + 1) z₁).symm.trans
            ((congrArg (w₁₃' (n + 1)).toFun hm).trans (w₁₃' (n + 1)).map_zero)
        rcases ((e12 (n + 1)).2.1 _).mp hw with ⟨x₂, rfl⟩
        have hv : (v₁₃ (n + 1)).toFun ((u₂₃ (n + 1)).toFun x₂) = 0 := by
          rw [← hc₁ (n + 1) x₂]; exact hm
        rcases ((e13 (n + 1)).1 _).mp hv with ⟨x₁, hx₁⟩
        let y₂ : (X₂ (n + 1)).Carrier := x₂ + (u₁₂ (n + 1)).toFun x₁
        have hu₂ : (u₂₃ (n + 1)).toFun y₂ = 0 := by
          rw [(u₂₃ (n + 1)).map_add, hu (n + 1) x₁, hx₁, (X₃ (n + 1)).add_self_eq_zero]
        rcases ((e23 n).2.2 _).mp hu₂ with ⟨z₂, hz₂⟩
        refine ⟨z₂, ?_⟩
        change (v₁₂ (n + 1)).toFun ((w₂₃' n).toFun z₂) = (v₁₂ (n + 1)).toFun x₂
        rw [hz₂, (v₁₂ (n + 1)).map_add, exactPair_comp_zero (e12 (n + 1)).1, add_zero]
      · rintro ⟨z₂ : (Z₂₃ n).Carrier, rfl⟩
        change (m₁ (n + 1)).toFun ((v₁₂ (n + 1)).toFun ((w₂₃' n).toFun z₂)) = 0
        exact (hc₁ (n + 1) _).trans
          ((congrArg (v₁₃ (n + 1)).toFun (exactPair_comp_zero (e23 n).2.2 z₂)).trans
            (v₁₃ (n + 1)).map_zero)

noncomputable def grCoprod {I : Type u} (X : I → Gr B) : Gr B :=
  fun n => BoolSheaf.coprodSheaf fun i => X i n

noncomputable def grCofan {I : Type u} (X : I → Gr B) : Cofan X :=
  Cofan.mk (grCoprod X) fun i n => BoolSheaf.coprodInj (fun j => X j n) i

noncomputable def grCofanIsColimit {I : Type u} (X : I → Gr B) : IsColimit (grCofan X) :=
  Cofan.IsColimit.mk (grCofan X)
    (fun s n => BoolSheaf.coprodDesc (fun i => X i n) fun i => s.inj i n)
    (fun s i => by funext n; exact BoolSheaf.coprodInj_desc (fun j => X j n) _ i)
    (fun s m hm => by
      funext n
      exact BoolSheaf.coprodDesc_unique (fun i => X i n) _ (m n)
        fun i => congrFun (hm i) n)

local instance instHasCoproducts : HasCoproducts.{u} (Gr B) :=
  fun _ => ⟨fun F =>
    let X : _ → Gr B := fun i => F.obj ⟨i⟩
    HasColimit.mk
      { cocone :=
          { pt := grCoprod X
            ι := Discrete.natTrans fun i => (grCofan X).inj i.as }
        isColimit :=
          { desc := fun s n =>
              BoolSheaf.coprodDesc (fun i => X i n) fun i => s.ι.app ⟨i⟩ n
            fac := fun s i => by
              funext n; exact BoolSheaf.coprodInj_desc (fun j => X j n) _ i.as
            uniq := fun s m hm => by
              funext n
              exact BoolSheaf.coprodDesc_unique (fun i => X i n) _ (m n)
                fun i => congrFun (hm ⟨i⟩) n } }⟩

noncomputable def coprodIsoGrCoprod {I : Type u} (X : I → Gr B) : ∐ X ≅ grCoprod X :=
  IsColimit.coconePointUniqueUpToIso (coproductIsCoproduct X) (grCofanIsColimit X)

lemma iota_coprodIso_hom {I : Type u} (X : I → Gr B) (i : I) :
    Sigma.ι X i ≫ (coprodIsoGrCoprod X).hom = (grCofan X).inj i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct X) (grCofanIsColimit X) ⟨i⟩

def singleObj (B : Type u) [CompleteBooleanAlgebra B] (a : B) (k : ℤ) : Gr B :=
  fun n => if n = k then BoolSheaf.prinSheaf B a else BoolSheaf.zeroSheaf B

noncomputable def singleObjShiftIso (a : B) (k m : ℤ) :
    singleObj B a (k - m) ≅ (singleObj B a k)⟦m⟧ :=
  grShiftIso fun n => by
    change (if n = k - m then _ else _) = (if n + m = k then _ else _)
    by_cases h : n = k - m
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

private lemma singleObj_eq (a : B) (k : ℤ) :
    singleObj B a k k = BoolSheaf.prinSheaf B a := if_pos rfl

def singleToPrin {X : Gr B} {a : B} {k : ℤ} (f : singleObj B a k ⟶ X) :
    BoolSheaf.Hom (BoolSheaf.prinSheaf B a) (X k) :=
  BoolSheaf.Hom.comp (castSheafHom (singleObj_eq a k).symm) (f k)

def prinToSingle {X : Gr B} {a : B} {k : ℤ}
    (g : BoolSheaf.Hom (BoolSheaf.prinSheaf B a) (X k)) : singleObj B a k ⟶ X := fun n =>
  if h : n = k then
    BoolSheaf.Hom.comp (castSheafHom (if_pos h)) (h ▸ g)
  else BoolSheaf.Hom.zero _ (X n)

lemma singleToPrin_prinToSingle {X : Gr B} {a : B} {k : ℤ}
    (g : BoolSheaf.Hom (BoolSheaf.prinSheaf B a) (X k)) :
    singleToPrin (prinToSingle g) = g := by
  refine BoolSheaf.Hom.ext fun x => ?_
  have hcomp : BoolSheaf.Hom.comp (castSheafHom (singleObj_eq a k).symm)
      (castSheafHom (if_pos (rfl : k = k))) = BoolSheaf.Hom.id _ := castSheafHom_comp _ _
  have h1 : (prinToSingle g k) = BoolSheaf.Hom.comp (castSheafHom (if_pos (rfl : k = k))) g :=
    dif_pos rfl
  change (prinToSingle g k).toFun ((castSheafHom (singleObj_eq a k).symm).toFun x) = g.toFun x
  rw [h1]
  exact congrArg (fun u => g.toFun (u.toFun x)) hcomp

def singleLift {X : Gr B} (a : B) (k : ℤ) (x : (X k).Carrier) (hx : (X k).smul a x = x) :
    singleObj B a k ⟶ X :=
  prinToSingle (BoolSheaf.prinLift a x hx)

def singleEval {X : Gr B} {a : B} {k : ℤ} (f : singleObj B a k ⟶ X) : (X k).Carrier :=
  (singleToPrin f).toFun ⟨a, le_rfl⟩

lemma singleEval_smul {X : Gr B} {a : B} {k : ℤ} (f : singleObj B a k ⟶ X) :
    (X k).smul a (singleEval f) = singleEval f :=
  (BoolSheaf.hom_from_prin_eq (singleToPrin f)).1

lemma hom_from_single_ext {X : Gr B} {a : B} {k : ℤ} {f g : singleObj B a k ⟶ X}
    (h : singleEval f = singleEval g) : f = g := by
  funext n
  by_cases hnk : n = k
  · subst hnk
    have htp : singleToPrin f = singleToPrin g := BoolSheaf.Hom.ext fun z => by
      rw [(BoolSheaf.hom_from_prin_eq (singleToPrin f)).2 z,
          (BoolSheaf.hom_from_prin_eq (singleToPrin g)).2 z]
      exact congrArg ((X n).smul z.1) h
    have h1 := congrArg (BoolSheaf.Hom.comp (castSheafHom (singleObj_eq a n))) htp
    have hcancel : ∀ u : BoolSheaf.Hom (singleObj B a n n) (X n),
        BoolSheaf.Hom.comp (castSheafHom (singleObj_eq a n))
          (BoolSheaf.Hom.comp (castSheafHom (singleObj_eq a n).symm) u) = u := fun u => by
      change BoolSheaf.Hom.comp (BoolSheaf.Hom.comp _ _) u = u
      rw [castSheafHom_comp]; rfl
    exact (hcancel (f n)).symm.trans (h1.trans (hcancel (g n)))
  · refine BoolSheaf.Hom.ext fun x => ?_
    have eqS : singleObj B a k n = BoolSheaf.zeroSheaf B := if_neg hnk
    have hx0 : x = 0 := by
      have : ∀ (M : BoolSheaf B), M = BoolSheaf.zeroSheaf B → ∀ z : M.Carrier, z = 0 := by
        rintro _ rfl ⟨⟩; rfl
      exact this _ eqS x
    rw [hx0, (f n).map_zero, (g n).map_zero]

lemma singleEval_singleLift {X : Gr B} (a : B) (k : ℤ) (x : (X k).Carrier)
    (hx : (X k).smul a x = x) : singleEval (singleLift a k x hx) = x := by
  unfold singleEval singleLift
  rw [singleToPrin_prinToSingle]
  exact hx

lemma singleEval_comp {X Y : Gr B} {a : B} {k : ℤ} (f : singleObj B a k ⟶ X) (g : X ⟶ Y) :
    singleEval (f ≫ g) = (g k).toFun (singleEval f) := rfl

lemma isWellGenerated_of_dense_cc {K : Cardinal.{u}} (hK : K.IsRegular)
    (Idx : Type u) (b : Idx → B)
    (hne : ∀ s, b s ≠ ⊥)
    (hdense : ∀ u : B, u ≠ ⊥ → ∃ s, b s ≤ u)
    (hcc : ∀ (s : Idx) {A : Type u} (d : A → B), Pairwise (Function.onFun Disjoint d) →
      (∀ a, d a ≠ ⊥) → (∀ a, d a ≤ b s) → Cardinal.mk A < K) :
    OMA.S_mo_509666.IsWellGenerated (Gr B) K := by
  let S : Set (Gr B) := Set.range fun p : Idx × ℤ => singleObj B (b p.1) p.2
  refine ⟨S, small_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨s, k⟩, rfl⟩ m
    exact ⟨singleObj B (b s) (k - m), ⟨⟨s, k - m⟩, rfl⟩, ⟨singleObjShiftIso (b s) k m⟩⟩
  · intro X hzero
    refine isZero_of_all_zero fun k x => ?_
    by_contra hx
    rcases hdense ((X k).supp x) ((X k).supp_ne_bot_of_ne_zero hx) with ⟨s, hs⟩
    have hsm : (X k).smul (b s) x ≠ (X k).addGrp.zero :=
      (X k).smul_ne_zero_of_le_supp (hne s) hs
    let f : singleObj B (b s) k ⟶ X :=
      singleLift (b s) k ((X k).smul (b s) x) ((X k).smul_idem (b s) x)
    have hf0 : f = 0 := hzero _ ⟨⟨s, k⟩, rfl⟩ f
    have hev := congrArg singleEval hf0
    rw [singleEval_singleLift] at hev
    exact hsm hev
  · intro I X Y f hsurj
    have hpt : ∀ (i : I) (k : ℤ), Function.Surjective (f i k).toFun := by
      intro i k y
      let P : B → Prop := fun c => ∃ x : (X i k).Carrier, (f i k).toFun x = (Y i k).smul c y
      rcases BoolSheaf.max_disj_of_downward (P := P) (fun {c₁ c₂} hle ⟨x, hx⟩ =>
        ⟨(X i k).smul c₁ x, by rw [(f i k).map_smul, hx, (Y i k).smul_le_cancel hle]⟩)
        with ⟨D, hpw, hP, hDsup⟩
      let u : B := ⨆ d : D, d.1
      have huc : (Y i k).smul uᶜ y = 0 := by
        by_contra hnz
        rcases hdense ((Y i k).supp ((Y i k).smul uᶜ y))
          ((Y i k).supp_ne_bot_of_ne_zero hnz) with ⟨s, hs⟩
        have hbs_le : b s ≤ uᶜ := by
          by_contra hnot
          have : b s \ uᶜ ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot
          have hle_u : b s ⊓ u ≠ ⊥ := by simpa only [sdiff_eq, compl_compl] using this
          have h0 : (Y i k).smul (b s ⊓ u) ((Y i k).smul uᶜ y) = 0 := by
            rw [← (Y i k).mul_smul,
              show b s ⊓ u ⊓ uᶜ = b s ⊓ (u ⊓ uᶜ) by ac_rfl,
              inf_compl_eq_bot, inf_bot_eq, (Y i k).bot_smul']
          have hle_ann : b s ⊓ u ≤ (Y i k).ann ((Y i k).smul uᶜ y) :=
            ((Y i k).le_ann_iff _ _).mpr h0
          have hle_supp : b s ⊓ u ≤ (Y i k).supp ((Y i k).smul uᶜ y) := inf_le_left.trans hs
          exact hle_u (le_bot_iff.mp ((le_inf hle_ann hle_supp).trans inf_compl_eq_bot.le))
        let gy : singleObj B (b s) k ⟶ Y i :=
          singleLift (b s) k ((Y i k).smul (b s) y) ((Y i k).smul_idem (b s) y)
        rcases hsurj _ ⟨⟨s, k⟩, rfl⟩ i gy with ⟨gx, hgx⟩
        have hPb : P (b s) := ⟨singleEval gx, by
          have := congrArg singleEval hgx
          rwa [singleEval_comp, singleEval_singleLift] at this⟩
        have hle_u : b s ≤ u := by change b s ≤ ⨆ d : D, d.1; rw [hDsup]; exact le_sSup hPb
        exact hne s (le_bot_iff.mp ((le_inf hle_u hbs_le).trans inf_compl_eq_bot.le))
      have huy : (Y i k).smul u y = y := by
        have h1 : (Y i k).smul u y + (Y i k).smul uᶜ y = y := by
          rw [← (Y i k).sup_disj_smul' _ _ _ disjoint_compl_right, sup_compl_eq_top,
            (Y i k).top_smul]
        rwa [huc, add_zero] at h1
      choose xd hxd using fun d : D => (hP d.1 d.2).1
      refine ⟨(X i k).glue (Subtype.val : D → B) hpw xd, ?_⟩
      rw [(f i k).map_glue]
      refine (Y i k).glue_unique (Subtype.val : D → B) hpw _ y (fun d => ?_)
        ((Y i k).iSup_smul_glue _ hpw _) huy
      rw [(Y i k).smul_glue, hxd d, (Y i k).smul_idem]
    rintro _ ⟨⟨s, k⟩, rfl⟩ g
    let eX := coprodIsoGrCoprod X
    let eY := coprodIsoGrCoprod Y
    let y : (grCoprod Y k).Carrier := singleEval (g ≫ eY.hom)
    have hy : (grCoprod Y k).smul (b s) y = y := singleEval_smul (g ≫ eY.hom)
    rcases BoolSheaf.coprod_surj_lift (fun i => X i k) (fun i => f i k)
      (fun i => hpt i k) (b s) y hy with ⟨x, hx, hmap⟩
    let gx : singleObj B (b s) k ⟶ ∐ X := singleLift (b s) k x hx ≫ eX.inv
    refine ⟨gx, ?_⟩
    have hcomm : eX.inv ≫ Limits.Sigma.map f ≫ eY.hom =
        (fun n => BoolSheaf.coprodDesc (fun i => X i n)
          fun i => BoolSheaf.Hom.comp (f i n) (BoolSheaf.coprodInj (fun j => Y j n) i)) := by
      refine eX.inv_comp_eq.mpr (Limits.Sigma.hom_ext _ _ fun i => ?_)
      let rhs : grCoprod X ⟶ grCoprod Y :=
        fun n => BoolSheaf.coprodDesc (fun i => X i n)
          fun i => BoolSheaf.Hom.comp (f i n) (BoolSheaf.coprodInj (fun j => Y j n) i)
      have hι : Sigma.ι X i ≫ Limits.Sigma.map f = f i ≫ Sigma.ι Y i := by simp
      have hlhs : Sigma.ι X i ≫ Limits.Sigma.map f ≫ eY.hom =
          f i ≫ (grCofan Y).inj i :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ eY.hom) hι).trans
            ((Category.assoc _ _ _).trans (congrArg (f i ≫ ·) (iota_coprodIso_hom Y i))))
      have hrhs : Sigma.ι X i ≫ eX.hom ≫ rhs = f i ≫ (grCofan Y).inj i := by
        refine (Category.assoc (Sigma.ι X i) eX.hom rhs).symm.trans
          ((congrArg (· ≫ rhs) (iota_coprodIso_hom X i)).trans ?_)
        funext n
        exact BoolSheaf.coprodInj_desc (fun j => X j n) _ i
      exact hlhs.trans hrhs.symm
    have hgoal : (gx ≫ Limits.Sigma.map f) ≫ eY.hom = g ≫ eY.hom := by
      refine hom_from_single_ext ?_
      change singleEval ((gx ≫ Limits.Sigma.map f) ≫ eY.hom) = y
      have hassoc : (gx ≫ Limits.Sigma.map f) ≫ eY.hom =
          singleLift (b s) k x hx ≫ (eX.inv ≫ Limits.Sigma.map f ≫ eY.hom) := by
        simp only [gx, Category.assoc]
      refine (congrArg singleEval hassoc).trans ((singleEval_comp _ _).trans ?_)
      exact (congrArg ((eX.inv ≫ Limits.Sigma.map f ≫ eY.hom) k).toFun
        (singleEval_singleLift (b s) k x hx)).trans
        ((congrArg (fun u : grCoprod X ⟶ grCoprod Y => (u k).toFun x) hcomm).trans hmap)
    exact (cancel_mono eY.hom).mp hgoal
  · rintro _ ⟨⟨s, k⟩, rfl⟩ I X g
    let eX := coprodIsoGrCoprod X
    let x : (grCoprod X k).Carrier := singleEval (g ≫ eX.hom)
    have hx : (grCoprod X k).smul (b s) x = x := singleEval_smul (g ≫ eX.hom)
    rcases BoolSheaf.coprod_small_factor (fun i => X i k) (b s) x hx with
      ⟨A, d, hd, hdne, hdle, Sfin, y, hy, hfac⟩
    let J : Set I := { i | ∃ a : A, i ∈ Sfin a }
    have hA_lt : Cardinal.mk A < K := hcc s d hd hdne hdle
    have hJ_lt : Cardinal.mk J < K := by
      have hsurjJ : Cardinal.mk J ≤ Cardinal.mk (Σ a : A, { i : I // i ∈ Sfin a }) := by
        classical
        by_cases hJne : Nonempty (Σ a : A, { i : I // i ∈ Sfin a })
        · refine Cardinal.mk_le_of_injective (f := fun j : J =>
            ⟨j.2.choose, ⟨j.1, j.2.choose_spec⟩⟩) fun j₁ j₂ h => ?_
          exact Subtype.ext (congrArg (fun p : Σ a : A, { i : I // i ∈ Sfin a } => p.2.1) h)
        · have hempty : IsEmpty J := ⟨fun j => hJne ⟨j.2.choose, ⟨j.1, j.2.choose_spec⟩⟩⟩
          rw [@Cardinal.mk_eq_zero J hempty]; exact zero_le
      have hsum_le : Cardinal.mk (Σ a : A, { i : I // i ∈ Sfin a }) < K := by
        by_cases hK0 : K = Cardinal.aleph0
        · rw [hK0] at hA_lt ⊢
          have : Finite A := Cardinal.lt_aleph0_iff_finite.mp hA_lt
          exact Cardinal.lt_aleph0_of_finite _
        · have hKgt : Cardinal.aleph0 < K := lt_of_le_of_ne hK.aleph0_le (Ne.symm hK0)
          calc
            Cardinal.mk (Σ a : A, { i : I // i ∈ Sfin a })
                = Cardinal.sum fun a : A => Cardinal.mk { i : I // i ∈ Sfin a } :=
                  Cardinal.mk_sigma _
            _ ≤ Cardinal.sum fun _ : A => Cardinal.aleph0 :=
                Cardinal.sum_le_sum _ _ fun a =>
                  (Cardinal.lt_aleph0_of_finite { i : I // i ∈ Sfin a }).le
            _ = Cardinal.mk A * Cardinal.aleph0 := by simp
            _ < K := Cardinal.mul_lt_of_lt hK.aleph0_le hA_lt hKgt
      exact lt_of_le_of_lt hsurjJ hsum_le
    let eJ := coprodIsoGrCoprod (fun j : J => X j.1)
    let h : singleObj B (b s) k ⟶ ∐ fun j : J => X j.1 :=
      singleLift (b s) k y hy ≫ eJ.inv
    refine ⟨J, h, hJ_lt, ?_⟩
    have hinc : eJ.inv ≫ OMA.S_mo_509666.subcoproductInclusion X J ≫ eX.hom =
        (fun n => BoolSheaf.coprodDesc (fun j : J => X j.1 n)
          fun j => BoolSheaf.coprodInj (fun i => X i n) j.1) := by
      refine eJ.inv_comp_eq.mpr (Limits.Sigma.hom_ext _ _ fun j => ?_)
      let rhs : grCoprod (fun j' : J => X j'.1) ⟶ grCoprod X :=
        fun n => BoolSheaf.coprodDesc (fun j' : J => X j'.1 n)
          fun j' => BoolSheaf.coprodInj (fun i => X i n) j'.1
      have hlhs : Sigma.ι (fun j' : J => X j'.1) j ≫
          OMA.S_mo_509666.subcoproductInclusion X J ≫ eX.hom = (grCofan X).inj j.1 := by
        rw [OMA.S_mo_509666.subcoproductInclusion, Limits.Sigma.ι_desc_assoc]
        exact iota_coprodIso_hom X j.1
      have hrhs : Sigma.ι (fun j' : J => X j'.1) j ≫ eJ.hom ≫ rhs = (grCofan X).inj j.1 := by
        refine (Category.assoc (Sigma.ι (fun j' : J => X j'.1) j) eJ.hom rhs).symm.trans
          ((congrArg (· ≫ rhs) (iota_coprodIso_hom (fun j' : J => X j'.1) j)).trans ?_)
        funext n
        exact BoolSheaf.coprodInj_desc (fun j' : J => X j'.1 n) _ j
      exact hlhs.trans hrhs.symm
    refine (cancel_mono eX.hom).mp (hom_from_single_ext ?_)
    change singleEval ((h ≫ OMA.S_mo_509666.subcoproductInclusion X J) ≫ eX.hom) = x
    have hassoc : (h ≫ OMA.S_mo_509666.subcoproductInclusion X J) ≫ eX.hom =
        singleLift (b s) k y hy ≫
          (eJ.inv ≫ OMA.S_mo_509666.subcoproductInclusion X J ≫ eX.hom) := by
      simp only [h, Category.assoc]
    refine (congrArg singleEval hassoc).trans ((singleEval_comp _ _).trans ?_)
    exact (congrArg ((eJ.inv ≫ OMA.S_mo_509666.subcoproductInclusion X J ≫ eX.hom) k).toFun
      (singleEval_singleLift (b s) k y hy)).trans
      ((congrArg (fun u : grCoprod (fun j : J => X j.1) ⟶ grCoprod X => (u k).toFun y) hinc).trans
        hfac)

lemma not_isWellGenerated_of_split {K' : Cardinal.{u}}
    (a₀ : B) (ha₀ : a₀ ≠ ⊥)
    (hsplit : ∀ c : B, c ≠ ⊥ → c ≤ a₀ →
      ∃ (b : B) (I : Type u) (d : I → B),
        b ≤ c ∧ Cardinal.mk I = K' ∧ Pairwise (Function.onFun Disjoint d) ∧
        (∀ i, d i ≠ ⊥) ∧ (⨆ i, d i) = b) :
    ¬ OMA.S_mo_509666.IsWellGenerated (Gr B) K' := by
  classical
  rintro ⟨S, _, _, hgen, _, hsmall⟩
  let Z : Gr B := singleObj B a₀ 0
  have hZ_nz : ¬ IsZero Z := by
    intro hz
    have h0 := congrArg singleEval (hz.eq_of_src (𝟙 Z) 0)
    have h1 : (singleEval (𝟙 Z) : (Z 0).Carrier) =
        (castSheafHom (singleObj_eq a₀ 0).symm).toFun
          (⟨a₀, le_rfl⟩ : (BoolSheaf.prinSheaf B a₀).Carrier) := rfl
    have h2 : (singleEval (0 : Z ⟶ Z) : (Z 0).Carrier) =
        (castSheafHom (singleObj_eq a₀ 0).symm).toFun
          (⟨⊥, bot_le⟩ : (BoolSheaf.prinSheaf B a₀).Carrier) :=
      ((castSheafHom (singleObj_eq a₀ 0).symm).map_zero).symm
    rw [h1, h2] at h0
    have h3 := congrArg (castSheafHom (singleObj_eq a₀ 0)).toFun h0
    have hc0 : BoolSheaf.Hom.comp (castSheafHom (singleObj_eq a₀ 0).symm)
        (castSheafHom (singleObj_eq a₀ 0)) = BoolSheaf.Hom.id _ := castSheafHom_comp _ _
    have h3l : (castSheafHom (singleObj_eq a₀ 0)).toFun
        ((castSheafHom (singleObj_eq a₀ 0).symm).toFun ⟨a₀, le_rfl⟩) = ⟨a₀, le_rfl⟩ :=
      congrArg (fun u => u.toFun ⟨a₀, le_rfl⟩) hc0
    have h3r : (castSheafHom (singleObj_eq a₀ 0)).toFun
        ((castSheafHom (singleObj_eq a₀ 0).symm).toFun ⟨⊥, bot_le⟩) = ⟨⊥, bot_le⟩ :=
      congrArg (fun u => u.toFun ⟨⊥, bot_le⟩) hc0
    rw [h3l, h3r] at h3
    exact ha₀ (congrArg Subtype.val h3)
  have hex : ∃ A ∈ S, ∃ φ : A ⟶ Z, φ ≠ 0 := by
    by_contra h
    exact hZ_nz (hgen Z fun A hA φ => by by_contra hne; exact h ⟨A, hA, φ, hne⟩)
  rcases hex with ⟨A, hAS, φ, hφ⟩
  let toPrin : ∀ u : B, BoolSheaf.Hom (singleObj B u 0 0) (BoolSheaf.prinSheaf B u) :=
    fun u => castSheafHom (singleObj_eq u 0)
  let fromPrin : ∀ u : B, BoolSheaf.Hom (BoolSheaf.prinSheaf B u) (singleObj B u 0 0) :=
    fun u => castSheafHom (singleObj_eq u 0).symm
  have to_from : ∀ (u : B) x, (toPrin u).toFun ((fromPrin u).toFun x) = x := fun u x => by
    change (BoolSheaf.Hom.comp (fromPrin u) (toPrin u)).toFun x = x
    rw [castSheafHom_comp]; rfl
  have from_to : ∀ (u : B) x, (fromPrin u).toFun ((toPrin u).toFun x) = x := fun u x => by
    change (BoolSheaf.Hom.comp (toPrin u) (fromPrin u)).toFun x = x
    rw [castSheafHom_comp]; rfl
  have hex_m : ∃ m : (A 0).Carrier, ((toPrin a₀).toFun ((φ 0).toFun m)).1 ≠ ⊥ := by
    by_contra h
    refine hφ (hom_ext fun n m => ?_)
    by_cases hn : n = 0
    · subst hn
      have h0 : (toPrin a₀).toFun ((φ 0).toFun m) = 0 := Subtype.ext (by
        by_contra hne; exact h ⟨m, hne⟩)
      rw [← from_to a₀ ((φ 0).toFun m), h0, (fromPrin a₀).map_zero]; rfl
    · have : ∀ (M : BoolSheaf B), M = BoolSheaf.zeroSheaf B → ∀ z : M.Carrier, z = 0 := by
        rintro _ rfl ⟨⟩; rfl
      exact this _ (if_neg hn) _
  rcases hex_m with ⟨m, hm⟩
  let cm := (toPrin a₀).toFun ((φ 0).toFun m)
  rcases hsplit cm.1 hm cm.2 with ⟨b, I, d, hbc, hcard, hdisj, hdne, hsup⟩
  have hdb : ∀ i, d i ≤ b := fun i => hsup ▸ le_iSup d i
  let Fam : I → Gr B := fun i => singleObj B (d i) 0
  let restrHom : ∀ u v : B, BoolSheaf.Hom (BoolSheaf.prinSheaf B u) (BoolSheaf.prinSheaf B v) :=
    fun u v =>
      { toFun := fun x => ⟨v ⊓ x.1, inf_le_left⟩
        map_add := fun x y => Subtype.ext (BoolSheaf.inf_symmDiff_left v x.1 y.1)
        map_smul := fun e x => Subtype.ext (by show v ⊓ (e ⊓ x.1) = e ⊓ (v ⊓ x.1); ac_rfl) }
  let mkR : ∀ u v : B, singleObj B u 0 ⟶ singleObj B v 0 := fun u v =>
    prinToSingle (BoolSheaf.Hom.comp (restrHom u v) (fromPrin v))
  have hmkR_eval : ∀ (u v : B) (x : (BoolSheaf.prinSheaf B u).Carrier),
      (toPrin v).toFun ((mkR u v 0).toFun ((fromPrin u).toFun x)) =
        ⟨v ⊓ x.1, inf_le_left⟩ := fun u v x => by
    have h1 : singleToPrin (mkR u v) = BoolSheaf.Hom.comp (restrHom u v) (fromPrin v) :=
      singleToPrin_prinToSingle _
    have h2 := congrArg (fun f => (toPrin v).toFun (f.toFun x)) h1
    simpa only [singleToPrin, BoolSheaf.Hom.comp, to_from] using h2
  let proj : Z ⟶ singleObj B b 0 := mkR a₀ b
  let eF := coprodIsoGrCoprod Fam
  let glElem : (grCoprod Fam 0).Carrier :=
    (grCoprod Fam 0).glue d hdisj fun i =>
      ((grCofan Fam).inj i 0).toFun ((fromPrin (d i)).toFun ⟨d i, le_rfl⟩)
  have hgl_smul : (grCoprod Fam 0).smul b glElem = glElem := by
    rw [← hsup]; exact (grCoprod Fam 0).iSup_smul_glue d hdisj _
  let ψ : singleObj B b 0 ⟶ ∐ Fam := singleLift b 0 glElem hgl_smul ≫ eF.inv
  rcases hsmall A hAS I Fam (φ ≫ proj ≫ ψ) with ⟨J, hJ, hJ_lt, hfac⟩
  have hnot_univ : ∃ i₀ : I, i₀ ∉ J := by
    by_contra hall
    have huniv : J = Set.univ := Set.eq_univ_iff_forall.mpr fun i => by
      by_contra hi; exact hall ⟨i, hi⟩
    rw [huniv, Cardinal.mk_univ, hcard] at hJ_lt
    exact lt_irrefl K' hJ_lt
  rcases hnot_univ with ⟨i₀, hi₀⟩
  let pr : ∐ Fam ⟶ Fam i₀ :=
    Limits.Sigma.desc fun i => if h : i = i₀ then eqToHom (by rw [h]) else 0
  have hinc_pr : OMA.S_mo_509666.subcoproductInclusion Fam J ≫ pr = 0 := by
    refine Limits.Sigma.hom_ext _ _ fun j => ?_
    have hne : j.1 ≠ i₀ := fun he => hi₀ (he ▸ j.2)
    simp only [OMA.S_mo_509666.subcoproductInclusion, pr, Limits.Sigma.ι_desc_assoc,
      Limits.Sigma.ι_desc, dif_neg hne, Limits.comp_zero]
  have hzero_comp : φ ≫ proj ≫ ψ ≫ pr = 0 := by
    have h1 : φ ≫ proj ≫ ψ ≫ pr = (φ ≫ proj ≫ ψ) ≫ pr := by simp only [Category.assoc]
    rw [h1, ← hfac, Category.assoc, hinc_pr, Limits.comp_zero]
  have heval_zero : ((toPrin (d i₀)).toFun (((φ ≫ proj ≫ ψ ≫ pr) 0).toFun m)).1 = ⊥ := by
    rw [hzero_comp]; exact congrArg Subtype.val (toPrin (d i₀)).map_zero
  have hψ_pr : ψ ≫ pr = mkR b (d i₀) := by
    refine hom_from_single_ext ?_
    have hassoc : ψ ≫ pr = singleLift b 0 glElem hgl_smul ≫ (eF.inv ≫ pr) :=
      Category.assoc _ _ _
    rw [hassoc, singleEval_comp, singleEval_singleLift]
    refine (((eF.inv ≫ pr) 0).map_glue d hdisj _).trans ?_
    have hrhs : singleEval (mkR b (d i₀)) = (fromPrin (d i₀)).toFun ⟨d i₀, le_rfl⟩ := by
      unfold singleEval mkR
      rw [singleToPrin_prinToSingle]
      exact congrArg (fromPrin (d i₀)).toFun (Subtype.ext (inf_eq_left.mpr (hdb i₀)))
    rw [hrhs]
    refine (Fam i₀ 0).glue_unique d hdisj _ _ (fun i => ?_)
      ((Fam i₀ 0).iSup_smul_glue d hdisj _) ?_
    · rw [(Fam i₀ 0).smul_glue]
      have hms : (Fam i₀ 0).smul (d i) ((fromPrin (d i₀)).toFun ⟨d i₀, le_rfl⟩) =
          (fromPrin (d i₀)).toFun ((BoolSheaf.prinSheaf B (d i₀)).smul (d i) ⟨d i₀, le_rfl⟩) :=
        ((fromPrin (d i₀)).map_smul (d i) ⟨d i₀, le_rfl⟩).symm
      rw [hms]
      have hinj : (grCofan Fam).inj i ≫ (eF.inv ≫ pr) =
          if h : i = i₀ then eqToHom (by rw [h]) else 0 := by
        have h1 : (grCofan Fam).inj i = Sigma.ι Fam i ≫ eF.hom :=
          (iota_coprodIso_hom Fam i).symm
        refine (congrArg (· ≫ (eF.inv ≫ pr)) h1).trans ?_
        simp only [Category.assoc, Iso.hom_inv_id_assoc, pr, Limits.Sigma.ι_desc]
      change (Fam i₀ 0).smul (d i) ((((grCofan Fam).inj i ≫ (eF.inv ≫ pr)) 0).toFun _) = _
      rw [hinj]
      by_cases hi : i = i₀
      · subst hi
        simp only [dif_pos rfl, eqToHom_refl]
        exact hms
      · simp only [dif_neg hi]
        change (Fam i₀ 0).smul (d i) 0 = (fromPrin (d i₀)).toFun ⟨d i ⊓ d i₀, inf_le_right⟩
        rw [(Fam i₀ 0).smul_zero']
        have hbot : (⟨d i ⊓ d i₀, inf_le_right⟩ : (BoolSheaf.prinSheaf B (d i₀)).Carrier) =
            (⟨⊥, bot_le⟩ : (BoolSheaf.prinSheaf B (d i₀)).Carrier) :=
          Subtype.ext (hdisj hi).eq_bot
        exact ((congrArg (fromPrin (d i₀)).toFun hbot).trans (fromPrin (d i₀)).map_zero).symm
    · rw [hsup]
      exact ((fromPrin (d i₀)).map_smul b ⟨d i₀, le_rfl⟩).symm.trans
        (congrArg (fromPrin (d i₀)).toFun (Subtype.ext (inf_eq_right.mpr (hdb i₀))))
  have hval : ((toPrin (d i₀)).toFun (((φ ≫ proj ≫ ψ ≫ pr) 0).toFun m)).1 = d i₀ := by
    rw [hψ_pr]
    change ((toPrin (d i₀)).toFun ((mkR b (d i₀) 0).toFun
      ((mkR a₀ b 0).toFun ((φ 0).toFun m)))).1 = d i₀
    have hcm : (φ 0).toFun m = (fromPrin a₀).toFun cm := (from_to a₀ _).symm
    have h1 : (mkR a₀ b 0).toFun ((fromPrin a₀).toFun cm) =
        (fromPrin b).toFun ⟨b ⊓ cm.1, inf_le_left⟩ := by
      rw [← from_to b ((mkR a₀ b 0).toFun ((fromPrin a₀).toFun cm)), hmkR_eval]
    rw [hcm, h1]
    refine (congrArg Subtype.val (hmkR_eval b (d i₀) ⟨b ⊓ cm.1, inf_le_left⟩)).trans ?_
    dsimp only
    rw [← inf_assoc, inf_eq_left.mpr (hdb i₀), inf_eq_left.mpr ((hdb i₀).trans hbc)]
  exact hdne i₀ (hval.symm.trans heval_zero)
end Gr

end GradedTriangulated

/-! ### Complete Boolean algebra of regular opens on the disjoint union of Baire spaces -/

section RegularOpenAlgebra

def Seg (K : Cardinal.{u}) (x : K.ord.ToType) : Type u :=
  { y : K.ord.ToType // y < x }

def InfIdx (K : Cardinal.{u}) : Type u :=
  { x : K.ord.ToType // Infinite (Seg K x) }

lemma card_seg_lt (K : Cardinal.{u}) (x : K.ord.ToType) :
    Cardinal.mk (Seg K x) < K := by
  have ho : Ordinal.typein (α := K.ord.ToType) (· < ·) x < K.ord := Ordinal.typein_lt_self x
  have hc : (Ordinal.typein (α := K.ord.ToType) (· < ·) x).card < K := Cardinal.lt_ord.mp ho
  simpa only [Ordinal.card_typein, Seg] using hc

lemma exists_infIdx_of_lt {K K' : Cardinal.{u}} (hK' : K'.IsRegular) (hlt : K' < K) :
    ∃ x : InfIdx K, Cardinal.mk (Seg K x.1) = K' := by
  have ho : K'.ord < Ordinal.type (α := K.ord.ToType) (· < ·) := by
    rw [Ordinal.type_toType]; exact Cardinal.ord_lt_ord.mpr hlt
  let x : K.ord.ToType := Ordinal.enum (α := K.ord.ToType) (· < ·) ⟨K'.ord, ho⟩
  have hcard : Cardinal.mk (Seg K x) = K' := by
    have h1 : (Ordinal.typein (α := K.ord.ToType) (· < ·) x).card = K' := by
      rw [Ordinal.typein_enum, Cardinal.card_ord]
    simpa only [Ordinal.card_typein, Seg] using h1
  have hinf : Infinite (Seg K x) := Cardinal.infinite_iff.mpr (hcard ▸ hK'.aleph0_le)
  exact ⟨⟨x, hinf⟩, hcard⟩

def Space (K : Cardinal.{u}) : Type u :=
  PUnit.{u + 1} ⊕ Σ x : InfIdx K, ℕ → Seg K x.1

def cyl {K : Cardinal.{u}} (x : InfIdx K) (w : List (Seg K x.1)) : Set (Space K) :=
  { p | ∃ f : ℕ → Seg K x.1, p = Sum.inr ⟨x, f⟩ ∧ ∀ i (hi : i < w.length), f i = w[i] }

def ptSet (K : Cardinal.{u}) : Set (Space K) :=
  {Sum.inl PUnit.unit}

lemma cyl_nonempty {K : Cardinal.{u}} (x : InfIdx K) (w : List (Seg K x.1)) :
    (cyl x w).Nonempty := by
  have : Infinite (Seg K x.1) := x.2
  obtain ⟨z₀⟩ := (inferInstance : Nonempty (Seg K x.1))
  let f : ℕ → Seg K x.1 := fun i => if hi : i < w.length then w[i] else z₀
  exact ⟨Sum.inr ⟨x, f⟩, f, rfl, fun i hi => dif_pos hi⟩

lemma prefix_subset_cyl {K : Cardinal.{u}} {x : InfIdx K} {w : List (Seg K x.1)}
    {f : ℕ → Seg K x.1} (hf : ∀ i (hi : i < w.length), f i = w[i]) :
    cyl x (List.ofFn fun i : Fin w.length => f i) ⊆ cyl x w := by
  rintro _ ⟨g, rfl, hg⟩
  refine ⟨g, rfl, fun i hi => ?_⟩
  have h1 := hg i (by simp [hi])
  simp only [List.getElem_ofFn] at h1
  exact h1.trans (hf i hi)

def IsOpenK {K : Cardinal.{u}} (U : Set (Space K)) : Prop :=
  ∀ (x : InfIdx K) (f : ℕ → Seg K x.1), Sum.inr ⟨x, f⟩ ∈ U →
    ∃ n : ℕ, cyl x (List.ofFn fun i : Fin n => f i) ⊆ U

lemma isOpenK_empty (K : Cardinal.{u}) : IsOpenK (∅ : Set (Space K)) :=
  fun _ _ h => False.elim h

lemma isOpenK_univ (K : Cardinal.{u}) : IsOpenK (Set.univ : Set (Space K)) :=
  fun _ _ _ => ⟨0, Set.subset_univ _⟩

lemma isOpenK_inter {K : Cardinal.{u}} {U V : Set (Space K)} (hU : IsOpenK U) (hV : IsOpenK V) :
    IsOpenK (U ∩ V) := by
  intro x f ⟨hfU, hfV⟩
  rcases hU x f hfU with ⟨n, hn⟩
  rcases hV x f hfV with ⟨m, hm⟩
  refine ⟨max n m, fun p hp => ?_⟩
  rcases hp with ⟨g, rfl, hg⟩
  refine ⟨hn ⟨g, rfl, fun i hi => ?_⟩, hm ⟨g, rfl, fun i hi => ?_⟩⟩
  · have h := hg i (by simp [lt_of_lt_of_le (by simpa using hi) (le_max_left n m)])
    simpa using h
  · have h := hg i (by simp [lt_of_lt_of_le (by simpa using hi) (le_max_right n m)])
    simpa using h

lemma isOpenK_sUnion {K : Cardinal.{u}} {F : Set (Set (Space K))} (hF : ∀ U ∈ F, IsOpenK U) :
    IsOpenK (⋃₀ F) := by
  intro x f ⟨U, hUF, hfU⟩
  rcases hF U hUF x f hfU with ⟨n, hn⟩
  exact ⟨n, hn.trans (Set.subset_sUnion_of_mem hUF)⟩

lemma isOpenK_ptSet (K : Cardinal.{u}) : IsOpenK (ptSet K) :=
  fun _ _ h => by cases h

lemma isOpenK_ptSet_compl (K : Cardinal.{u}) : IsOpenK (ptSet K)ᶜ :=
  fun x f _ => ⟨0, by rintro _ ⟨g, rfl, _⟩ h; cases h⟩

lemma isOpenK_cyl {K : Cardinal.{u}} (x : InfIdx K) (w : List (Seg K x.1)) :
    IsOpenK (cyl x w) := by
  rintro x' f ⟨g, heq, hg⟩
  cases heq
  exact ⟨w.length, prefix_subset_cyl hg⟩

lemma isOpenK_cyl_compl {K : Cardinal.{u}} (x : InfIdx K) (w : List (Seg K x.1)) :
    IsOpenK (cyl x w)ᶜ := by
  intro x' f hnot
  by_cases hx : x' = x
  · subst hx
    refine ⟨w.length, ?_⟩
    rintro _ ⟨g, rfl, hg⟩ ⟨g', heq, hg'⟩
    cases heq
    refine hnot ⟨f, rfl, fun i hi => ?_⟩
    have h1 := hg i (by simp [hi])
    simp only [List.getElem_ofFn] at h1
    exact h1.symm.trans (hg' i hi)
  · refine ⟨0, ?_⟩
    rintro _ ⟨g, rfl, _⟩ ⟨g', heq, _⟩
    exact hx (congrArg Sigma.fst (Sum.inr.inj heq))

def intK {K : Cardinal.{u}} (U : Set (Space K)) : Set (Space K) :=
  ⋃₀ { V : Set (Space K) | IsOpenK V ∧ V ⊆ U }

def clK {K : Cardinal.{u}} (U : Set (Space K)) : Set (Space K) :=
  (intK Uᶜ)ᶜ

lemma isOpenK_intK {K : Cardinal.{u}} (U : Set (Space K)) : IsOpenK (intK U) :=
  isOpenK_sUnion fun _ h => h.1

lemma intK_subset {K : Cardinal.{u}} (U : Set (Space K)) : intK U ⊆ U :=
  Set.sUnion_subset fun _ h => h.2

lemma subset_intK {K : Cardinal.{u}} {V U : Set (Space K)} (hV : IsOpenK V) (h : V ⊆ U) :
    V ⊆ intK U :=
  Set.subset_sUnion_of_mem ⟨hV, h⟩

lemma intK_eq_self {K : Cardinal.{u}} {U : Set (Space K)} (hU : IsOpenK U) : intK U = U :=
  Set.Subset.antisymm (intK_subset U) (subset_intK hU Set.Subset.rfl)

lemma intK_mono {K : Cardinal.{u}} {U V : Set (Space K)} (h : U ⊆ V) : intK U ⊆ intK V :=
  subset_intK (isOpenK_intK U) ((intK_subset U).trans h)

lemma subset_clK {K : Cardinal.{u}} (U : Set (Space K)) : U ⊆ clK U :=
  fun _ hp hnot => intK_subset Uᶜ hnot hp

lemma clK_mono {K : Cardinal.{u}} {U V : Set (Space K)} (h : U ⊆ V) : clK U ⊆ clK V :=
  Set.compl_subset_compl.mpr (intK_mono (Set.compl_subset_compl.mpr h))

lemma clK_eq_self_of_compl_open {K : Cardinal.{u}} {U : Set (Space K)} (hU : IsOpenK Uᶜ) :
    clK U = U := by
  change (intK Uᶜ)ᶜ = U; rw [intK_eq_self hU, compl_compl]

lemma clK_clK {K : Cardinal.{u}} (U : Set (Space K)) : clK (clK U) = clK U :=
  clK_eq_self_of_compl_open (by simpa only [clK, compl_compl] using isOpenK_intK Uᶜ)

lemma intK_clK_idem {K : Cardinal.{u}} (U : Set (Space K)) :
    intK (clK (intK (clK U))) = intK (clK U) := by
  refine Set.Subset.antisymm ?_ (subset_intK (isOpenK_intK _) (subset_clK _))
  exact intK_mono ((clK_mono (intK_subset (clK U))).trans (clK_clK U).le)

lemma intK_clK_intK_of_compl_open {K : Cardinal.{u}} {U : Set (Space K)} (hU : IsOpenK U) :
    intK (clK (intK Uᶜ)) = intK Uᶜ := by
  refine Set.Subset.antisymm ?_ (subset_intK (isOpenK_intK _) (subset_clK _))
  exact intK_mono ((clK_mono (intK_subset Uᶜ)).trans
    (clK_eq_self_of_compl_open (by simpa using hU)).le)

lemma intK_clK_of_clopen {K : Cardinal.{u}} {U : Set (Space K)}
    (h1 : IsOpenK U) (h2 : IsOpenK Uᶜ) : intK (clK U) = U := by
  rw [clK_eq_self_of_compl_open h2, intK_eq_self h1]

lemma open_inter_clK_subset {K : Cardinal.{u}} {U V : Set (Space K)} (hU : IsOpenK U) :
    U ∩ clK V ⊆ clK (U ∩ V) := by
  intro p ⟨hpU, hpV⟩ hnot
  have hpW : p ∈ intK (U ∩ V)ᶜ := by simpa only [clK, Set.mem_compl_iff, not_not] using hnot
  have hW : IsOpenK (U ∩ intK (U ∩ V)ᶜ) := isOpenK_inter hU (isOpenK_intK _)
  have hsub : U ∩ intK (U ∩ V)ᶜ ⊆ Vᶜ := by
    intro q ⟨hqU, hqW⟩ hqV
    exact intK_subset (U ∩ V)ᶜ hqW ⟨hqU, hqV⟩
  exact hpV (subset_intK hW hsub ⟨hpU, hpW⟩)

def RegOpen (K : Cardinal.{u}) : Type u :=
  { U : Set (Space K) // intK (clK U) = U }

namespace RegOpen

variable {K : Cardinal.{u}}

lemma isOpen (u : RegOpen K) : IsOpenK u.1 := u.2 ▸ isOpenK_intK (clK u.1)

lemma ext {u v : RegOpen K} (h : u.1 = v.1) : u = v := Subtype.ext h

lemma reg_inter (u v : RegOpen K) : intK (clK (u.1 ∩ v.1)) = u.1 ∩ v.1 := by
  refine Set.Subset.antisymm ?_
    (subset_intK (isOpenK_inter u.isOpen v.isOpen) (subset_clK _))
  have h1 : intK (clK (u.1 ∩ v.1)) ⊆ u.1 :=
    (intK_mono (clK_mono Set.inter_subset_left)).trans u.2.le
  have h2 : intK (clK (u.1 ∩ v.1)) ⊆ v.1 :=
    (intK_mono (clK_mono Set.inter_subset_right)).trans v.2.le
  exact Set.subset_inter h1 h2

lemma reg_sInf (S : Set (RegOpen K)) :
    intK (clK (intK (⋂₀ (Subtype.val '' S)))) = intK (⋂₀ (Subtype.val '' S)) := by
  refine Set.Subset.antisymm ?_ (subset_intK (isOpenK_intK _) (subset_clK _))
  refine subset_intK (isOpenK_intK _) (Set.subset_sInter ?_)
  rintro _ ⟨u, hu, rfl⟩
  have hsub : intK (⋂₀ (Subtype.val '' S)) ⊆ u.1 :=
    (intK_subset _).trans (Set.sInter_subset_of_mem ⟨u, hu, rfl⟩)
  exact (intK_mono (clK_mono hsub)).trans u.2.le

def roBot (K : Cardinal.{u}) : RegOpen K :=
  ⟨∅, intK_clK_of_clopen (isOpenK_empty K) (by simpa using isOpenK_univ K)⟩

def roTop (K : Cardinal.{u}) : RegOpen K :=
  ⟨Set.univ, intK_clK_of_clopen (isOpenK_univ K) (by simpa using isOpenK_empty K)⟩

def roCompl (u : RegOpen K) : RegOpen K :=
  ⟨intK u.1ᶜ, intK_clK_intK_of_compl_open u.isOpen⟩

def roSup (u v : RegOpen K) : RegOpen K :=
  ⟨intK (clK (u.1 ∪ v.1)), intK_clK_idem _⟩

def roInf (u v : RegOpen K) : RegOpen K :=
  ⟨u.1 ∩ v.1, reg_inter u v⟩

local instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (RegOpen K) where
  le u v := u.1 ⊆ v.1
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  sup := roSup
  le_sup_left u v := (subset_intK u.isOpen (subset_clK u.1)).trans
    (intK_mono (clK_mono Set.subset_union_left))
  le_sup_right u v := (subset_intK v.isOpen (subset_clK v.1)).trans
    (intK_mono (clK_mono Set.subset_union_right))
  sup_le u v w hu hw := (intK_mono (clK_mono (Set.union_subset hu hw))).trans w.2.le
  inf := roInf
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup S := ⟨intK (clK (⋃₀ (Subtype.val '' S))), intK_clK_idem _⟩
  isLUB_sSup S :=
    ⟨fun u hu => (subset_intK u.isOpen (subset_clK u.1)).trans
      (intK_mono (clK_mono (Set.subset_sUnion_of_mem ⟨u, hu, rfl⟩))),
     fun u hu => (intK_mono (clK_mono (Set.sUnion_subset (by
      rintro _ ⟨v, hv, rfl⟩; exact hu hv)))).trans u.2.le⟩
  sInf S := ⟨intK (⋂₀ (Subtype.val '' S)), reg_sInf S⟩
  isGLB_sInf S :=
    ⟨fun u hu => (intK_subset _).trans (Set.sInter_subset_of_mem ⟨u, hu, rfl⟩),
     fun u hu => subset_intK u.isOpen (Set.subset_sInter (by
      rintro _ ⟨v, hv, rfl⟩; exact hu hv))⟩
  top := roTop K
  le_top _ := Set.subset_univ _
  bot := roBot K
  bot_le _ := Set.empty_subset _
  compl := roCompl
  sdiff u v := roInf u (roCompl v)
  himp u v := roSup v (roCompl u)
  le_sup_inf u v w := by
    change (roInf (roSup u v) (roSup u w)).1 ⊆ (roSup u (roInf v w)).1
    have hsub : intK (clK (u.1 ∪ v.1)) ∩ intK (clK (u.1 ∪ w.1)) ⊆
        clK (u.1 ∪ v.1 ∩ w.1) := by
      intro p ⟨hp1, hp2⟩
      have h1 : p ∈ clK (intK (clK (u.1 ∪ w.1)) ∩ (u.1 ∪ v.1)) :=
        open_inter_clK_subset (isOpenK_intK _) ⟨hp2, intK_subset _ hp1⟩
      have hcl_union : ∀ A B : Set (Space K), clK (A ∪ B) ⊆ clK A ∪ clK B := by
        intro A B q hq
        by_contra h
        have hA : q ∈ intK Aᶜ := by
          have : q ∉ clK A := fun ha => h (Or.inl ha)
          simpa only [clK, Set.mem_compl_iff, not_not] using this
        have hB : q ∈ intK Bᶜ := by
          have : q ∉ clK B := fun hb => h (Or.inr hb)
          simpa only [clK, Set.mem_compl_iff, not_not] using this
        refine hq (subset_intK (isOpenK_inter (isOpenK_intK Aᶜ) (isOpenK_intK Bᶜ)) ?_ ⟨hA, hB⟩)
        rintro r ⟨hrA, hrB⟩ (h1 | h2)
        · exact intK_subset Aᶜ hrA h1
        · exact intK_subset Bᶜ hrB h2
      rw [Set.inter_union_distrib_left] at h1
      rcases hcl_union _ _ h1 with hL | hR
      · exact clK_mono (Set.inter_subset_right.trans Set.subset_union_left) hL
      · have hR' : p ∈ clK (v.1 ∩ clK (u.1 ∪ w.1)) :=
          clK_mono (fun _ hq => And.intro hq.2 (intK_subset (clK (u.1 ∪ w.1)) hq.1)) hR
        have hR'' : p ∈ clK (v.1 ∩ (u.1 ∪ w.1)) :=
          (clK_clK _).le (clK_mono (open_inter_clK_subset v.isOpen) hR')
        have hinc : v.1 ∩ (u.1 ∪ w.1) ⊆ u.1 ∪ v.1 ∩ w.1 := by
          rintro _ ⟨hqv, hqu | hqw⟩
          · exact Or.inl hqu
          · exact Or.inr ⟨hqv, hqw⟩
        exact clK_mono hinc hR''
    exact subset_intK (isOpenK_inter (isOpenK_intK _) (isOpenK_intK _)) hsub
  inf_compl_le_bot u := fun _ ⟨h1, h2⟩ => intK_subset u.1ᶜ h2 h1
  top_le_sup_compl u := by
    have hdense_u : clK (u.1 ∪ intK u.1ᶜ) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun p => ?_
      intro hp
      have hsub : intK (u.1 ∪ intK u.1ᶜ)ᶜ ⊆ u.1ᶜ := fun q hq hqu =>
        intK_subset _ hq (Or.inl hqu)
      have hpin : p ∈ intK u.1ᶜ := subset_intK (isOpenK_intK _) hsub hp
      exact intK_subset _ hp (Or.inr hpin)
    change Set.univ ⊆ intK (clK (u.1 ∪ intK u.1ᶜ))
    rw [hdense_u, intK_eq_self (isOpenK_univ K)]
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

lemma disjoint_iff_inter_empty {u v : RegOpen K} : Disjoint u v ↔ u.1 ∩ v.1 = ∅ := by
  rw [disjoint_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => ext h⟩

def regPt (K : Cardinal.{u}) : RegOpen K :=
  ⟨ptSet K, intK_clK_of_clopen (isOpenK_ptSet K) (isOpenK_ptSet_compl K)⟩

def regCyl (x : InfIdx K) (w : List (Seg K x.1)) : RegOpen K :=
  ⟨cyl x w, intK_clK_of_clopen (isOpenK_cyl x w) (isOpenK_cyl_compl x w)⟩

lemma regPt_ne_bot : regPt K ≠ ⊥ := fun h =>
  Set.singleton_nonempty (Sum.inl PUnit.unit : Space K) |>.ne_empty (congrArg Subtype.val h)

lemma regCyl_ne_bot (x : InfIdx K) (w : List (Seg K x.1)) : regCyl x w ≠ ⊥ := fun h =>
  (cyl_nonempty x w).ne_empty (congrArg Subtype.val h)

def BasisIdx (K : Cardinal.{u}) : Type u :=
  PUnit.{u + 1} ⊕ Σ x : InfIdx K, List (Seg K x.1)

def basisRO : BasisIdx K → RegOpen K
  | Sum.inl _ => regPt K
  | Sum.inr ⟨x, w⟩ => regCyl x w

lemma basisRO_ne_bot (s : BasisIdx K) : basisRO s ≠ ⊥ := by
  cases s with
  | inl _ => exact regPt_ne_bot
  | inr p => exact regCyl_ne_bot p.1 p.2

lemma basisRO_dense (u : RegOpen K) (hu : u ≠ ⊥) : ∃ s : BasisIdx K, basisRO s ≤ u := by
  have hne : u.1.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => hu (ext h)
  rcases hne with ⟨p, hp⟩
  rcases p with ⟨⟩ | ⟨x, f⟩
  · exact ⟨Sum.inl PUnit.unit, Set.singleton_subset_iff.mpr hp⟩
  · rcases u.isOpen x f hp with ⟨n, hn⟩
    exact ⟨Sum.inr ⟨x, List.ofFn fun i : Fin n => f i⟩, hn⟩

lemma sub_regCyl_exists {u : RegOpen K} {x : InfIdx K} {w : List (Seg K x.1)}
    (hu : u ≠ ⊥) (hle : u ≤ regCyl x w) :
    ∃ w' : List (Seg K x.1), regCyl x w' ≤ u := by
  have hne : u.1.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => hu (ext h)
  rcases hne with ⟨p, hp⟩
  rcases hle hp with ⟨f, rfl, _⟩
  rcases u.isOpen x f hp with ⟨n, hn⟩
  exact ⟨List.ofFn fun i : Fin n => f i, hn⟩

lemma basisRO_cc (hK : K.IsRegular) (s : BasisIdx K) {A : Type u} (d : A → RegOpen K)
    (hdisj : Pairwise (Function.onFun Disjoint d)) (hne : ∀ a, d a ≠ ⊥)
    (hle : ∀ a, d a ≤ basisRO s) : Cardinal.mk A < K := by
  cases s with
  | inl _ =>
    have hsub : Subsingleton A := ⟨fun a₁ a₂ => by
      by_contra h
      have h1 : Sum.inl PUnit.unit ∈ (d a₁).1 := by
        rcases Set.nonempty_iff_ne_empty.mpr (fun e => hne a₁ (ext e)) with ⟨p, hp⟩
        exact (Set.mem_singleton_iff.mp (hle a₁ hp)) ▸ hp
      have h2 : Sum.inl PUnit.unit ∈ (d a₂).1 := by
        rcases Set.nonempty_iff_ne_empty.mpr (fun e => hne a₂ (ext e)) with ⟨p, hp⟩
        exact (Set.mem_singleton_iff.mp (hle a₂ hp)) ▸ hp
      have hmem : Sum.inl PUnit.unit ∈ (d a₁).1 ∩ (d a₂).1 := ⟨h1, h2⟩
      rw [disjoint_iff_inter_empty.mp (hdisj h)] at hmem
      exact hmem⟩
    exact lt_of_le_of_lt (Cardinal.le_one_iff_subsingleton.mpr hsub)
      (Cardinal.one_lt_aleph0.trans_le hK.aleph0_le)
  | inr p =>
    rcases p with ⟨x, w⟩
    choose w' hw' using fun a : A => sub_regCyl_exists (hne a) (hle a)
    have hinj : Function.Injective w' := by
      intro a₁ a₂ heq
      by_contra h
      rcases cyl_nonempty x (w' a₁) with ⟨q, hq⟩
      have hq1 : q ∈ (d a₁).1 := hw' a₁ hq
      have hq2 : q ∈ (d a₂).1 := hw' a₂ (heq ▸ hq)
      have hemp := disjoint_iff_inter_empty.mp (hdisj h)
      exact Set.notMem_empty q (hemp ▸ ⟨hq1, hq2⟩)
    have : Infinite (Seg K x.1) := x.2
    calc
      Cardinal.mk A ≤ Cardinal.mk (List (Seg K x.1)) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.mk (Seg K x.1) := Cardinal.mk_list_eq_mk (Seg K x.1)
      _ < K := card_seg_lt K x.1

lemma regCyl_split (x : InfIdx K) (w : List (Seg K x.1)) :
    Pairwise (Function.onFun Disjoint (fun ξ : Seg K x.1 => regCyl x (w ++ [ξ]))) ∧
      (⨆ ξ : Seg K x.1, regCyl x (w ++ [ξ])) = regCyl x w := by
  refine ⟨fun ξ₁ ξ₂ hne => disjoint_iff_inter_empty.mpr ?_, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun p ⟨h1, h2⟩ => ?_
    rcases h1 with ⟨f₁, rfl, hf₁⟩
    rcases h2 with ⟨f₂, heq, hf₂⟩
    cases heq
    have e1 := hf₁ w.length (by simp)
    have e2 := hf₂ w.length (by simp)
    simp only [List.getElem_append_right (le_refl w.length), Nat.sub_self,
      List.getElem_singleton] at e1 e2
    exact hne (e1.symm.trans e2)
  · refine le_antisymm (iSup_le fun ξ => ?_) ?_
    · rintro _ ⟨f, rfl, hf⟩
      refine ⟨f, rfl, fun i hi => ?_⟩
      have h := hf i (Nat.lt_succ_of_lt hi |> fun h' => by simpa using h')
      rwa [List.getElem_append_left hi] at h
    · change cyl x w ⊆ intK (clK (⋃₀ _))
      have hsub : cyl x w ⊆ ⋃₀ (Subtype.val '' Set.range fun ξ : Seg K x.1 =>
          regCyl x (w ++ [ξ])) := by
        rintro _ ⟨f, rfl, hf⟩
        refine ⟨cyl x (w ++ [f w.length]), ⟨regCyl x (w ++ [f w.length]), ⟨f w.length, rfl⟩, rfl⟩,
          f, rfl, fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < w.length
        · rw [List.getElem_append_left hlt]; exact hf i hlt
        · have heq : i = w.length := by omega
          subst heq
          simp
      exact (subset_intK (isOpenK_cyl x w) (subset_clK _)).trans (intK_mono (clK_mono hsub))

theorem _root_.MO509666.exists_triangulated_for (K : Cardinal.{u}) (hK : K.IsRegular) :
    ∃ (T : Type (u + 1)) (_ : CategoryTheory.LargeCategory.{u} T)
      (_ : CategoryTheory.Limits.HasZeroObject T) (_ : CategoryTheory.HasShift T ℤ)
      (_ : CategoryTheory.Preadditive T)
      (_ : ∀ n : ℤ, (CategoryTheory.shiftFunctor T n).Additive)
      (_ : CategoryTheory.Pretriangulated T) (_ : CategoryTheory.IsTriangulated T)
      (_ : CategoryTheory.Limits.HasCoproducts.{u} T),
      OMA.S_mo_509666.IsWellGenerated T K ∧
      ∀ K' : Cardinal.{u}, K'.IsRegular → K' < K → ¬ OMA.S_mo_509666.IsWellGenerated T K' := by
  let _ : CategoryTheory.LargeCategory.{u} (Gr (RegOpen K)) := Gr.instLargeCategory
  let _ : CategoryTheory.Limits.HasZeroObject (Gr (RegOpen K)) := Gr.instHasZeroObject
  let _ : CategoryTheory.HasShift (Gr (RegOpen K)) ℤ := Gr.instHasShift
  let _ : CategoryTheory.Preadditive (Gr (RegOpen K)) := Gr.instPreadditive
  let _ : ∀ n : ℤ, (CategoryTheory.shiftFunctor (Gr (RegOpen K)) n).Additive :=
    Gr.instShiftAdditive
  let _ : CategoryTheory.Pretriangulated (Gr (RegOpen K)) := Gr.instPretriangulated
  let _ : CategoryTheory.IsTriangulated (Gr (RegOpen K)) := Gr.instIsTriangulated
  let _ : CategoryTheory.Limits.HasCoproducts.{u} (Gr (RegOpen K)) := Gr.instHasCoproducts
  refine ⟨Gr (RegOpen K), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact Gr.isWellGenerated_of_dense_cc hK (BasisIdx K) basisRO
      basisRO_ne_bot basisRO_dense (basisRO_cc hK)
  · intro K' hK' hlt
    rcases exists_infIdx_of_lt hK' hlt with ⟨x, hcard⟩
    refine Gr.not_isWellGenerated_of_split (regCyl x []) (regCyl_ne_bot x []) fun c hc hle => ?_
    rcases sub_regCyl_exists hc hle with ⟨w, hw⟩
    rcases regCyl_split x w with ⟨hdisj, hsup⟩
    exact ⟨regCyl x w, Seg K x.1, fun ξ => regCyl x (w ++ [ξ]),
      hw, hcard, hdisj, fun ξ => regCyl_ne_bot x (w ++ [ξ]), hsup⟩

end RegOpen

end RegularOpenAlgebra

end MO509666

/-- For every infinite regular cardinal `K`, `Gr (RegOpen K)` is `K`-well generated and not
`K'`-well generated for any infinite regular cardinal `K' < K`. -/
theorem OMA.solution : type_of% @OMA.S_mo_509666.main :=
  MO509666.exists_triangulated_for
