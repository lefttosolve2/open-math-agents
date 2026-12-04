import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R3.H2.R1.H2.R4 of step Erdos101.erdos_101.R3.H2.R1.H2
-- Credit: @ordinarybob

/-!
# Four-point lines at one affine ratio

For a finite planar set with no five collinear points, let E count equal ordered differences.
Two finite Cauchy–Schwarz inequalities give M² ≤ |V| E for the number M of endpoint pairs
whose affine combination at any one nontrivial real ratio belongs to V. An oriented
endpoint pair determines its line, so this bound also applies to a family of four-point lines.

The first hypothesis is a consequence of Balog–Szemerédi–Gowers and the torsion-free case
of Green–Ruzsa's Freiman theorem. A large-energy set contains a comparable subset T in
a box of bounded rank and volume at most C|T|. Each coordinate fiber holds at most four
T-points, so all side lengths are at most 4C. This yields a bound on |T| independent of |V|.
Quantitatively, polynomial BSG and Green–Ruzsa Theorem 1.1 give E = O(n³/(log(n+2))^c)
for some absolute c > 0, hence M = O(n²/(log(n+2))^(c/2)). These external estimates
are used for the quantitative interpretation, not assumed as checked Lean theorems here.

The remaining geometric hypothesis asks whether the anchored rainbow conditions of a
hypothetical dense counterexample force many pairs at one ratio in an incidence-preserving
realization. The ratio and realization may both depend on the configuration.

References: T. Tao, https://arxiv.org/abs/math/0601431, Theorem 5.4.
B. Green and I. Z. Ruzsa, https://arxiv.org/abs/math/0505198, Theorem 1.1.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R4

open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d C : ℕ, ∀ S : Finset ℝ²,
    0 < S.card → let P := S.product S
    S.card ^ 3 ≤ k * ((P.product P).filter (fun z => z.1.1-z.1.2=z.2.1-z.2.2)).card →
    ∃ T ⊆ S, S.card ≤ C*T.card ∧ ∃ L : Fin d → ℕ, (∀ j, 0 < L j) ∧
      ∃ base : ℝ², ∃ v : Fin d → ℝ², ∃ enc : ℝ² → (j : Fin d) → Fin (L j),
        (∀ x ∈ T, x = base + ∑ j : Fin d, ((enc x j).val:ℝ) • v j) ∧
        (∏ j : Fin d, L j) ≤ C*T.card

def H2 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ D N : ℕ, 0 < D ∧ ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card^2 ≤ K*V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ², V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
    Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧ Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V:Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card=1 ∧ (V1.filter (fun p => p ∈ L)).card=1 ∧
        (V2.filter (fun p => p ∈ L)).card=1 ∧ (V3.filter (fun p => p ∈ L)).card=1) →
      (∀ p ∈ V0, η*(V.card:ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
      η*(V.card:ℝ)^2 ≤ A.card →
      ∃ f : ℝ² → ℝ², Set.InjOn f (V:Set ℝ²) ∧
        (∀ T : Finset ℝ², T ⊆ V → (Collinear ℝ (f '' (T:Set ℝ²)) ↔ Collinear ℝ (T:Set ℝ²))) ∧
        ∃ t : ℝ, t ≠ 0 ∧ t ≠ 1 ∧
          let W := V.image f
          W.card^2 ≤ D*((W.product W).filter (fun z => (1-t) • z.1 + t • z.2 ∈ W)).card

theorem collinear_cap (S T : Finset ℝ²) (nc : NonCollinearFor 5 (S:Set ℝ²))
    (sub : T⊆S) (col : Collinear ℝ (T:Set ℝ²)) : T.card ≤ 4 := by
  by_contra! bad
  obtain ⟨F,fs,card⟩ := Finset.exists_subset_card_eq (s:=T) (n:=5) (by omega)
  apply nc (F:Set ℝ²) (Finset.coe_subset.mpr (fs.trans sub)) F.finite_toSet
    (by simpa only [Set.ncard_coe_finset] using card)
  exact col.subset (Finset.coe_subset.mpr fs)

theorem additive_box_cap (S : Finset ℝ²) (nc : NonCollinearFor 5 (S:Set ℝ²))
    (d C : ℕ) (L : Fin d → ℕ) (pos : ∀ j, 0 < L j)
    (base : ℝ²) (v : Fin d → ℝ²)
    (enc : ℝ² → (j : Fin d) → Fin (L j))
    (repr : ∀ x ∈ S, x=base+∑ j : Fin d, ((enc x j).val:ℝ) • v j)
    (vol : (∏ j : Fin d, L j)  ≤  C*S.card) :
    (∀ i : Fin d, L i ≤ 4*C) ∧ S.card ≤ (4*C)^d := by
  classical
  have sides (i : Fin d) : L i ≤ 4*C := by
    let side := (univ:Finset (Fin d)).erase i
    let cut := fun x : ℝ² => fun (j : {k : Fin d // k≠i}) => enc x j.val
    have bound (y : (j : {k : Fin d // k≠i}) → Fin (L j.val)) :
         (S.filter (fun x => cut x=y)).card ≤ 4 := by
      apply collinear_cap S _ nc (Finset.filter_subset ..)
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      let b := base+∑ k ∈ side, (if hn : k≠i then ((y ⟨k,hn⟩).val:ℝ) • v k else 0)
      refine ⟨b,v i,?_⟩
      intro x hx
      obtain ⟨mem,e⟩ := Finset.mem_filter.mp hx
      refine ⟨((enc x i).val:ℝ),?_⟩
      have offsum : (∑ k ∈ side, ((enc x k).val:ℝ) • v k) =
          ∑ k ∈ side, (if hn : k≠i then ((y ⟨k,hn⟩).val:ℝ) • v k else 0) := by
        apply sum_congr rfl; intro k hk
        have ne := (mem_erase.mp hk).1
        have ek := congrFun e (⟨k,ne⟩ : {k : Fin d // k≠i})
        change enc x k = y ⟨k,ne⟩ at ek
        simp [ne,ek]
      conv_lhs => rw [repr x mem]
      rw [←Finset.add_sum_erase (s:=univ) (fun j => ((enc x j).val:ℝ) • v j) (mem_univ i)]
      change base+(_ + ∑ k ∈ side, ((enc x k).val:ℝ) • v k)=_ 
      rw [offsum]; dsimp only [b]; change base+(_+_)=_+(_+_); abel
    have eq : S.card=∑ y, (S.filter (fun x => cut x=y)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have bs : S.card ≤ 4*(∏ k ∈ side, L k) := by
      calc
        _ = _ := eq
        _  ≤  ∑ _y : (j : {k : Fin d // k≠i}) → Fin (L j.val), 4 := sum_le_sum (fun y _ => bound y)
        _ = _ := by
          rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_pi]
          simp only [Fintype.card_fin]
          rw [← Finset.prod_subtype side (p:=fun k => k≠i) (by simp [side]) L]
          exact Nat.mul_comm _ _
    have prod := Finset.mul_prod_erase (univ:Finset (Fin d)) L (mem_univ i)
    change L i * (∏ k ∈ side, L k) = ∏ k, L k at prod
    have rest : 0 < (∏ k ∈ side, L k) := Finset.prod_pos (fun k _ => pos k)
    have le : L i*(∏ k ∈ side,L k) ≤ (4*C)*(∏ k ∈ side,L k) := by
      have vs := Nat.mul_le_mul_left C bs; nlinarith only [vol,prod,vs]
    exact Nat.le_of_mul_le_mul_right le rest
  refine ⟨sides,?_⟩
  have inj : Set.InjOn enc (S:Set ℝ²) := by
    intro x hx y hy eq; rw [repr x hx,repr y hy,eq]
  have small : S.card ≤ Fintype.card ((j : Fin d) → Fin (L j)) := by
    rw [←Finset.card_image_of_injOn inj]; exact card_le_univ _
  rw [Fintype.card_pi] at small; simp only [Fintype.card_fin] at small
  calc
    _  ≤  _ := small
    _  ≤  ∏ _j : Fin d, 4*C := Finset.prod_le_prod' (fun j _ => sides j)
    _ = _ := by simp

lemma equal_fibers {α β γ : Type*} [DecidableEq γ]
    (S : Finset α) (T : Finset β) (D : Finset γ) (f : α → γ) (g : β → γ)
    (cover : ∀ x ∈ S, f x ∈ D) :
    ((S.product T).filter (fun z => f z.1=g z.2)).card =
      ∑ u ∈ D, (S.filter (fun x => f x=u)).card*(T.filter (fun y => g y=u)).card := by
  classical
  let H := (S.product T).filter (fun z => f z.1=g z.2)
  have eq : H.card = ∑ u ∈ D, (H.filter (fun z => f z.1=u)).card :=
    card_eq_sum_card_fiberwise (fun z hz => cover z.1 (mem_product.mp (mem_filter.mp hz).1).1)
  rw [eq]
  apply sum_congr rfl; intro u _
  have fiber : H.filter (fun z => f z.1=u) = (S.filter (fun x => f x=u)).product (T.filter (fun y => g y=u)) := by
    ext ⟨x,y⟩; simp only [H,mem_product,mem_filter]; aesop
  rw [fiber]; exact Finset.card_product _ _

lemma sum_collisions {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) :
    (S.filter (fun x => f x ∈ T)).card^2 ≤
       T.card*((S.product S).filter (fun z => f z.1=f z.2)).card := by
  classical
  let H := S.filter (fun x => f x ∈ T)
  let m := fun u => (H.filter (fun x => f x=u)).card
  have count : H.card = ∑ u ∈ T, m u := card_eq_sum_card_fiberwise (fun x hx => (mem_filter.mp hx).2)
  have eq := equal_fibers H H T f f (fun x hx => (mem_filter.mp hx).2)
  change ((H.product H).filter (fun z => f z.1=f z.2)).card = ∑ u ∈ T, m u * m u at eq
  simp only [←sq] at eq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℕ)) m
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id] at hcs
  change H.card^2 ≤ _
  rw [count]; apply hcs.trans
  rw [←eq]
  apply Nat.mul_le_mul_left; apply card_le_card
  intro z hz
  obtain ⟨mem,e⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_product.mp mem
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp b).1⟩,e⟩

lemma cross_collisions {α β : Type*} [DecidableEq β]
    (S : Finset α) (f g : α → β) :
    ((S.product S).filter (fun z => f z.1=g z.2)).card^2 ≤
      ((S.product S).filter (fun z => f z.1=f z.2)).card*
      ((S.product S).filter (fun z => g z.1=g z.2)).card := by
  classical
  let D := S.image f ∪ S.image g
  have hf : ∀ x ∈ S, f x ∈ D := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have hg : ∀ x ∈ S, g x ∈ D := fun x hx => mem_union_right _ (mem_image_of_mem _ hx)
  rw [equal_fibers S S D f g hf,equal_fibers S S D f f hf,equal_fibers S S D g g hg]
  simp only [←sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem weighted_hits (S : Finset ℝ²) (a b : ℝ) (ha : a≠0) (hb : b≠0) :
    let P := S.product S
    ((P.filter (fun z => a • z.1 + b • z.2 ∈ S)).card)^2  ≤  S.card*
      ((P.product P).filter (fun z => z.1.1-z.1.2=z.2.1-z.2.2)).card := by
  classical
  dsimp only
  let P := S.product S
  let w := fun z : ℝ² × ℝ² => a • z.1+b • z.2
  let f := fun z : ℝ² × ℝ² => a • (z.1-z.2)
  let g := fun z : ℝ² × ℝ² => b • (z.2-z.1)
  let E := ((P.product P).filter (fun z => z.1.1-z.1.2=z.2.1-z.2.2)).card
  have eqv (x y u v : ℝ²) : a • x+b • y = a • u+b • v ↔ a • (x-u)=b • (v-y) := by
    simp only [smul_sub,sub_eq_sub_iff_add_eq_add]; constructor <;> intro h <;> simpa [add_comm] using h
  have mixed : ((P.product P).filter (fun z => w z.1=w z.2)).card =
      ((P.product P).filter (fun z => f z.1=g z.2)).card := by
    refine Finset.card_bij' (fun z _ => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      (fun z _ => ((z.1.1,z.2.1),(z.1.2,z.2.2))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ hz; obtain ⟨hm,he⟩ := mem_filter.mp hz; obtain ⟨hl,hr⟩ := mem_product.mp hm
      obtain ⟨hx,hy⟩ := mem_product.mp hl; obtain ⟨hu,hv⟩ := mem_product.mp hr
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hu⟩, mem_product.mpr ⟨hy,hv⟩⟩,(eqv x y u v).mp he⟩
    · rintro ⟨⟨x,u⟩,⟨y,v⟩⟩ hz; obtain ⟨hm,he⟩ := mem_filter.mp hz; obtain ⟨hl,hr⟩ := mem_product.mp hm
      obtain ⟨hx,hu⟩ := mem_product.mp hl; obtain ⟨hy,hv⟩ := mem_product.mp hr
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩, mem_product.mpr ⟨hu,hv⟩⟩,(eqv x y u v).mpr he⟩
    · rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ _; rfl
    · rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ _; rfl
  have selfF : ((P.product P).filter (fun z => f z.1=f z.2)).card=E := by
    unfold E; congr 1; ext z; simp only [mem_filter,f]; rw [(smul_right_injective (M:=ℝ²) ha).eq_iff]
  have selfG : ((P.product P).filter (fun z => g z.1=g z.2)).card=E := by
    unfold E; congr 1; ext z; simp only [mem_filter,g]; rw [(smul_right_injective (M:=ℝ²) hb).eq_iff]
    apply and_congr_right; intro _
    constructor <;> intro h <;> simpa only [neg_sub] using congrArg Neg.neg h
  have cs := cross_collisions P f g
  rw [selfF,selfG,←mixed] at cs
  have le : ((P.product P).filter (fun z => w z.1=w z.2)).card  ≤  E := by nlinarith
  exact (sum_collisions P S w).trans (Nat.mul_le_mul_left _ le)

lemma image_no_five (V : Finset ℝ²) (nc : NonCollinearFor 5 (V:Set ℝ²))
    (f : ℝ² → ℝ²) (inj : Set.InjOn f (V:Set ℝ²))
    (reflects : ∀ T : Finset ℝ², T⊆V → Collinear ℝ (f '' (T:Set ℝ²)) → Collinear ℝ (T:Set ℝ²)) :
    NonCollinearFor 5 ((V.image f : Finset ℝ²) : Set ℝ²) := by
  classical
  intro F sub fin card col
  let T := V.filter (fun x => f x ∈ F)
  have subT : T ⊆ V := filter_subset .. 
  have im : f '' (T:Set ℝ²) = F := by
    ext y; constructor
    · rintro ⟨x,hx,rfl⟩; exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub hy)
      exact ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have injT := inj.mono (Finset.coe_subset.mpr subT)
  have size : (T:Set ℝ²).ncard = 5 := by
    rw [←card,←im,Set.ncard_image_of_injOn injT]
  exact nc (T:Set ℝ²) (Finset.coe_subset.mpr subT) T.finite_toSet size
    (reflects T subT (im.symm ▸ col))

lemma ratio_line_bound (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (p q : AffineSubspace ℝ ℝ² → ℝ²) (t : ℝ) (h0 : t ≠ 0) (h1 : t ≠ 1)
    (on : ∀ L ∈ A, p L ∈ V ∧ q L ∈ V ∧ line[ℝ,p L,q L]=L ∧ (1-t) • p L+t • q L ∈ V) :
    let P := V.product V
    A.card^2 ≤ V.card*((P.product P).filter (fun z => z.1.1-z.1.2=z.2.1-z.2.2)).card := by
  classical
  let pair := fun L : AffineSubspace ℝ ℝ² => (p L,q L)
  have le : A.card ≤ ((V.product V).filter (fun z => (1-t) • z.1+t • z.2 ∈ V)).card := by
    apply Finset.card_le_card_of_injOn pair
    · intro L hL
      obtain ⟨hp,hq,_,hz⟩ := on L hL
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hz⟩
    · intro L hL M hM eq
      have hp : p L=p M := congrArg Prod.fst eq
      have hq : q L=q M := congrArg Prod.snd eq
      rw [← (on L hL).2.2.1, hp,hq,(on M hM).2.2.1]
  exact (Nat.pow_le_pow_left le 2).trans (weighted_hits V (1-t) t (sub_ne_zero.mpr (Ne.symm h1)) h0)

lemma energy_of_many_pairs (n D M E : ℕ) (hn : 0 < n) (freq : n^2 ≤ D*M) (cs : M^2 ≤ n*E) :
    n^3 ≤ D^2*E := by
  have a := Nat.pow_le_pow_left freq 2
  have b := Nat.mul_le_mul_left (D^2) cs
  have h : n^3*n ≤ (D^2*E)*n := by nlinarith only [a,b]
  exact Nat.le_of_mul_le_mul_right h hn

/-- The affine ratio after a change of projective chart, in homogeneous weights. -/
lemma change_of_chart_ratio (x y : ℝ²) (a u v w : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (mix : w = (1-a)*u + a*v) :
    w⁻¹ • ((1-a) • x + a • y) =
    (1-a*v/w) • (u⁻¹ • x) + (a*v/w) • (v⁻¹ • y) := by
  simp only [smul_add,smul_smul]
  have first : w⁻¹*(1-a) = (1-a*v/w)*u⁻¹ := by field_simp; nlinarith
  have second : w⁻¹*a = (a*v/w)*v⁻¹ := by field_simp
  rw [first,second]

lemma chart_ratio_test (a r u v w : ℝ) (hw : w ≠ 0) (mix : w=(1-a)*u+a*v) :
    a*v/w=r ↔ a*(1-r)*v=r*(1-a)*u := by
  rw [div_eq_iff hw,mix]; constructor <;> intro h <;> nlinarith

/-- Uniformly for all nontrivial real ratios, a set with no five collinear points
eventually has fewer than n²/D ordered pairs at that ratio, using the structure theorem. -/
lemma ratio_sparse (structureStep : H1) (D : ℕ) (hD : 0 < D) :
    ∃ N : ℕ, ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W:Set ℝ²) →
    ∀ t : ℝ, t ≠ 0 → t ≠ 1 →
    D*((W.product W).filter (fun z => (1-t) • z.1+t • z.2 ∈ W)).card < W.card^2 := by
  classical
  obtain ⟨d,C,capture⟩ := structureStep (D^2) (Nat.pow_pos hD)
  refine ⟨C*(4*C)^d+1,?_⟩
  intro W big ncW t h0 h1
  by_contra! freq
  let P := W.product W
  let E := ((P.product P).filter (fun z => z.1.1-z.1.2=z.2.1-z.2.2)).card
  let M := (P.filter (fun z => (1-t) • z.1+t • z.2 ∈ W)).card
  have nonempty : 0 < W.card := by omega
  have cs : M^2 ≤ W.card*E := weighted_hits W (1-t) t (sub_ne_zero.mpr (Ne.symm h1)) h0
  obtain ⟨T,hT,cover,L,pos,base,v,enc,repr,vol⟩ :=
    capture W nonempty (energy_of_many_pairs W.card D M E nonempty freq cs)
  have ncT := NonCollinearFor.subset (Finset.coe_subset.mpr hT) ncW
  have hcap := (additive_box_cap T ncT d C L pos base v enc repr vol).2
  have impossible := cover.trans (Nat.mul_le_mul_left C hcap)
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1.H2 := by
  classical
  intro structureStep geometryStep K η hη
  obtain ⟨D,N,hD,chart⟩ := geometryStep K η hη
  obtain ⟨N',sparse⟩ := ratio_sparse structureStep D hD
  refine ⟨max N N',?_⟩
  intro V B size disj nc anchors cap generate V0 V1 V2 V3 sub parts A four degree
  by_contra! dense
  have hN : N ≤ V.card := (le_max_left ..).trans size
  obtain ⟨f,inj,inc,t,h0,h1,freq⟩ :=
    chart V B hN disj nc anchors cap generate V0 V1 V2 V3 sub parts A four degree dense
  have same : (V.image f).card=V.card := card_image_of_injOn inj
  have big : N' ≤ (V.image f).card := same.symm ▸ (le_max_right N N').trans size
  have ncV : NonCollinearFor 5 (V:Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr (Finset.subset_union_left ..)) nc
  exact (Nat.not_le_of_lt (sparse _ big (image_no_five V ncV f inj (fun T hT => (inc T hT).mp))
    t h0 h1)) freq

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R4
