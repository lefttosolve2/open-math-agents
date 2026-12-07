import OMAStatements.S_mo_490367

/-!
# Disproof of MathOverflow 490367 (Generating triangulated subcategory)

We refute `OMA.S_mo_490367.main` in every universe `u`. Let `R = 𝔽₂[ε₀, ε₁, …] / (εᵢ²)`, let
`A₀ = ModuleCat.{u} R`, and take `A = A₀ᵒᵖ` with the weak Serre subcategory `B` of objects whose
underlying `R`-module is finite. We build a directed system of nonnegatively graded cochain
complexes `CComplex n` in `A₀` whose colimit `CColim` has two-element cohomology in every degree
`m ≥ 0` (and zero for `m < 0`), a degreewise exact telescope sequence
`0 → ⨁ₙ CComplex n → ⨁ₙ CComplex n → CColim → 0`, and bounded-above free K-projective resolutions
`PComplex n ⟶ CComplex n` whose transition lifts multiply by `εₙ` and thus annihilate the simple
`R`-module `𝔽₂`. By dévissage on cardinality and canonical truncation,
`Hom_{D(A₀)}(CColim, Y) = 0` for every bounded complex `Y` with finite cohomology. Dualizing via
`(DerivedCategory A₀)ᵒᵖ ≌ DerivedCategory A` yields a nonzero `K ∈ D⁻_B(A)` receiving no nonzero
morphism from any `X ∈ D^b_B(A)`.
-/

namespace MO490367Disproof

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite DerivedCategory OMA.S_mo_490367

universe u

noncomputable section

/-! ### 1. The infinite truncated Boolean polynomial ring `R = 𝔽₂[ε₀, ε₁, ...] / (εᵢ²)` -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma erase_comm' {α : Type*} [DecidableEq α] (a b : α) (s : Finset α) :
    (s.erase a).erase b = (s.erase b).erase a := by
  ext x; simp only [Finset.mem_erase]; tauto

private lemma finsupp_sum_eq_zero {α β M : Type*} [Zero β] [AddCommMonoid M]
    (f : α →₀ β) (g : α → β → M) (hg : ∀ a, a ∈ f.support → g a (f a) = 0) :
    f.sum g = 0 :=
  Finset.sum_eq_zero hg

private lemma zmod2_smul_add {G : Type*} [AddCommGroup G] (hG : ∀ g : G, g + g = 0)
    (a b : ZMod 2) (g : G) :
    (if a + b = 0 then (0 : G) else g) =
      (if a = 0 then 0 else g) + (if b = 0 then 0 else g) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [if_pos (zmod2_add_self 1), if_neg one_ne_zero, hG g]

private abbrev R₀ : Type := Finset ℕ →₀ ZMod 2

private def monMul (I J : Finset ℕ) : R₀ :=
  if Disjoint I J then Finsupp.single (I ∪ J) 1 else 0

private lemma monMul_comm (I J : Finset ℕ) : monMul I J = monMul J I := by
  unfold monMul
  by_cases h : Disjoint I J
  · rw [if_pos h, if_pos h.symm, Finset.union_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

private def mul₀ (r s : R₀) : R₀ :=
  r.sum fun I a => s.sum fun J b => (a * b) • monMul I J

private lemma mul₀_zero (r : R₀) : mul₀ r 0 = 0 := by simp [mul₀]
private lemma zero_mul₀ (s : R₀) : mul₀ 0 s = 0 := by simp [mul₀]

private lemma mul₀_add (r s₁ s₂ : R₀) : mul₀ r (s₁ + s₂) = mul₀ r s₁ + mul₀ r s₂ := by
  unfold mul₀
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun I _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [mul_add, add_smul])]

private lemma add_mul₀ (r₁ r₂ s : R₀) : mul₀ (r₁ + r₂) s = mul₀ r₁ s + mul₀ r₂ s := by
  unfold mul₀
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ => by rw [add_mul, add_smul])]

private lemma mul₀_single (I J : Finset ℕ) (a b : ZMod 2) :
    mul₀ (Finsupp.single I a) (Finsupp.single J b) = (a * b) • monMul I J := by
  simp [mul₀]

private lemma one_mul₀ (s : R₀) : mul₀ (Finsupp.single ∅ 1) s = s := by
  refine Finsupp.induction s (mul₀_zero _) fun J b s' _ _ ih => ?_
  rw [mul₀_add, ih, mul₀_single, one_mul]
  simp [monMul]

private lemma mul₀_comm (r s : R₀) : mul₀ r s = mul₀ s r := by
  refine Finsupp.induction r (by rw [zero_mul₀, mul₀_zero]) fun I a r' _ _ ihr => ?_
  rw [add_mul₀, mul₀_add, ihr]; congr 1
  refine Finsupp.induction s (by rw [zero_mul₀, mul₀_zero]) fun J b s' _ _ ihs => ?_
  rw [mul₀_add, add_mul₀, ihs, mul₀_single, mul₀_single, mul_comm, monMul_comm]

private lemma mul₀_one (r : R₀) : mul₀ r (Finsupp.single ∅ 1) = r := by
  rw [mul₀_comm, one_mul₀]

private lemma monMul_assoc (I J K : Finset ℕ) :
    mul₀ (monMul I J) (Finsupp.single K 1) = mul₀ (Finsupp.single I 1) (monMul J K) := by
  by_cases hIJ : Disjoint I J <;> by_cases hJK : Disjoint J K <;> by_cases hIK : Disjoint I K
  · have h1 : Disjoint (I ∪ J) K := Finset.disjoint_union_left.mpr ⟨hIK, hJK⟩
    have h2 : Disjoint I (J ∪ K) := Finset.disjoint_union_right.mpr ⟨hIJ, hIK⟩
    simp only [monMul, if_pos hIJ, if_pos hJK, mul₀_single, one_mul, one_smul,
      if_pos h1, if_pos h2, Finset.union_assoc]
  · have h1 : ¬ Disjoint (I ∪ J) K := fun h => hIK (Finset.disjoint_union_left.mp h).1
    have h2 : ¬ Disjoint I (J ∪ K) := fun h => hIK (Finset.disjoint_union_right.mp h).2
    simp only [monMul, if_pos hIJ, if_pos hJK, mul₀_single, one_mul, one_smul, if_neg h1, if_neg h2]
  · have h1 : ¬ Disjoint (I ∪ J) K := fun h => hJK (Finset.disjoint_union_left.mp h).2
    simp only [monMul, if_pos hIJ, if_neg hJK, mul₀_single, one_mul, one_smul, if_neg h1, mul₀_zero]
  · have h1 : ¬ Disjoint (I ∪ J) K := fun h => hJK (Finset.disjoint_union_left.mp h).2
    simp only [monMul, if_pos hIJ, if_neg hJK, mul₀_single, one_mul, one_smul, if_neg h1, mul₀_zero]
  · have h2 : ¬ Disjoint I (J ∪ K) := fun h => hIJ (Finset.disjoint_union_right.mp h).1
    simp only [monMul, if_neg hIJ, if_pos hJK, zero_mul₀, mul₀_single, one_mul, one_smul, if_neg h2]
  · have h2 : ¬ Disjoint I (J ∪ K) := fun h => hIJ (Finset.disjoint_union_right.mp h).1
    simp only [monMul, if_neg hIJ, if_pos hJK, zero_mul₀, mul₀_single, one_mul, one_smul, if_neg h2]
  · simp only [monMul, if_neg hIJ, if_neg hJK, zero_mul₀, mul₀_zero]
  · simp only [monMul, if_neg hIJ, if_neg hJK, zero_mul₀, mul₀_zero]

private lemma mul₀_assoc (r s t : R₀) : mul₀ (mul₀ r s) t = mul₀ r (mul₀ s t) := by
  have hsum_l : ∀ (s₀ : Finset (Finset ℕ)) (f : Finset ℕ → R₀) (y : R₀),
      mul₀ (∑ i ∈ s₀, f i) y = ∑ i ∈ s₀, mul₀ (f i) y := by
    intro s₀ f y
    induction s₀ using Finset.induction_on with
    | empty => exact zero_mul₀ y
    | @insert i s₀ hi ih => rw [Finset.sum_insert hi, add_mul₀, ih, Finset.sum_insert hi]
  have hsum_r : ∀ (x : R₀) (s₀ : Finset (Finset ℕ)) (f : Finset ℕ → R₀),
      mul₀ x (∑ i ∈ s₀, f i) = ∑ i ∈ s₀, mul₀ x (f i) := by
    intro x s₀ f
    induction s₀ using Finset.induction_on with
    | empty => exact mul₀_zero x
    | @insert i s₀ hi ih => rw [Finset.sum_insert hi, mul₀_add, ih, Finset.sum_insert hi]
  have hr : r = ∑ I ∈ r.support, Finsupp.single I (r I) := (Finsupp.sum_single r).symm
  have hs : s = ∑ J ∈ s.support, Finsupp.single J (s J) := (Finsupp.sum_single s).symm
  have ht : t = ∑ K ∈ t.support, Finsupp.single K (t K) := (Finsupp.sum_single t).symm
  have hlhs : mul₀ (mul₀ r s) t = ∑ I ∈ r.support, ∑ J ∈ s.support, ∑ K ∈ t.support,
      mul₀ (mul₀ (Finsupp.single I (r I)) (Finsupp.single J (s J)))
        (Finsupp.single K (t K)) := by
    conv_lhs => rw [hr]
    rw [hsum_l, hsum_l]
    refine Finset.sum_congr rfl fun I _ => ?_
    conv_lhs => rw [hs]
    rw [hsum_r, hsum_l]
    refine Finset.sum_congr rfl fun J _ => ?_
    conv_lhs => rw [ht]
    exact hsum_r _ _ _
  have hrhs : mul₀ r (mul₀ s t) = ∑ I ∈ r.support, ∑ J ∈ s.support, ∑ K ∈ t.support,
      mul₀ (Finsupp.single I (r I))
        (mul₀ (Finsupp.single J (s J)) (Finsupp.single K (t K))) := by
    conv_lhs => rw [hr]
    rw [hsum_l]
    refine Finset.sum_congr rfl fun I _ => ?_
    conv_lhs => rw [hs]
    rw [hsum_l, hsum_r]
    refine Finset.sum_congr rfl fun J _ => ?_
    conv_lhs => rw [ht]
    rw [hsum_r, hsum_r]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun K _ => ?_
  by_cases ha : r I = 0
  · rw [ha, Finsupp.single_zero, zero_mul₀, zero_mul₀, zero_mul₀]
  · by_cases hb : s J = 0
    · rw [hb, Finsupp.single_zero, mul₀_zero, zero_mul₀, mul₀_zero]
    · by_cases hc : t K = 0
      · rw [hc, Finsupp.single_zero, mul₀_zero, mul₀_zero, mul₀_zero]
      · rw [(zmod2_cases (r I)).resolve_left ha, (zmod2_cases (s J)).resolve_left hb,
          (zmod2_cases (t K)).resolve_left hc, mul₀_single, mul₀_single,
          one_mul, one_smul, one_smul, monMul_assoc]

private lemma r₀_add_self (r : R₀) : r + r = 0 := by
  ext I; exact zmod2_add_self (r I)

/-- Universe-lifted ring `R.{u} = 𝔽₂[ε₀, ε₁, ...] / (εᵢ²) : Type u`. -/
private structure RingR : Type u where
  down : R₀

private lemma RingR.ext {a b : RingR.{u}} (h : a.down = b.down) : a = b := by
  cases a; cases b; cases h; rfl

private local instance instCommRingR : CommRing RingR.{u} where
  zero := ⟨0⟩
  one := ⟨Finsupp.single ∅ 1⟩
  add a b := ⟨a.down + b.down⟩
  neg a := a
  sub a b := ⟨a.down + b.down⟩
  nsmul n a := ⟨n • a.down⟩
  zsmul n a := ⟨n • a.down⟩
  mul a b := ⟨mul₀ a.down b.down⟩
  add_assoc a b c := RingR.ext (add_assoc a.down b.down c.down)
  zero_add a := RingR.ext (zero_add a.down)
  add_zero a := RingR.ext (add_zero a.down)
  add_comm a b := RingR.ext (add_comm a.down b.down)
  nsmul_zero a := RingR.ext (zero_smul ℕ a.down)
  nsmul_succ n a := RingR.ext (succ_nsmul a.down n)
  zsmul_zero' a := RingR.ext (zero_smul ℤ a.down)
  zsmul_succ' n a := RingR.ext (by
    show ((n : ℤ) + 1) • a.down = (n : ℤ) • a.down + a.down
    rw [add_smul, one_smul])
  zsmul_neg' n a := RingR.ext (by
    show (Int.negSucc n) • a.down = (↑(n.succ) : ℤ) • a.down
    rw [Int.negSucc_eq, neg_smul]
    exact (eq_neg_of_add_eq_zero_left (r₀_add_self _)).symm)
  neg_add_cancel a := RingR.ext (r₀_add_self a.down)
  sub_eq_add_neg _ _ := rfl
  left_distrib a b c := RingR.ext (mul₀_add a.down b.down c.down)
  right_distrib a b c := RingR.ext (add_mul₀ a.down b.down c.down)
  zero_mul a := RingR.ext (zero_mul₀ a.down)
  mul_zero a := RingR.ext (mul₀_zero a.down)
  mul_assoc a b c := RingR.ext (mul₀_assoc a.down b.down c.down)
  one_mul a := RingR.ext (one_mul₀ a.down)
  mul_one a := RingR.ext (mul₀_one a.down)
  mul_comm a b := RingR.ext (mul₀_comm a.down b.down)

@[local simp] private lemma ringR_zero_down : (0 : RingR.{u}).down = 0 := rfl
@[local simp] private lemma ringR_one_down : (1 : RingR.{u}).down = Finsupp.single ∅ 1 := rfl
@[local simp] private lemma ringR_add_down (a b : RingR.{u}) : (a + b).down = a.down + b.down := rfl
@[local simp] private lemma ringR_mul_down (a b : RingR.{u}) : (a * b).down = mul₀ a.down b.down := rfl

private lemma ringR_add_self (a : RingR.{u}) : a + a = 0 :=
  RingR.ext (r₀_add_self a.down)

private def monoR (I : Finset ℕ) : RingR.{u} := ⟨Finsupp.single I 1⟩

private def eps (k : ℕ) : RingR.{u} := monoR.{u} {k}

@[local simp] private lemma monoR_down (I : Finset ℕ) : (monoR.{u} I).down = Finsupp.single I 1 := rfl
@[local simp] private lemma eps_down (k : ℕ) : (eps.{u} k).down = Finsupp.single {k} 1 := rfl

private lemma monoR_empty : monoR.{u} ∅ = 1 := RingR.ext rfl

private lemma eps_eq_monoR (k : ℕ) : eps.{u} k = monoR.{u} {k} := rfl

private lemma eps_mul_monoR (k : ℕ) (I : Finset ℕ) :
    eps.{u} k * monoR.{u} I = if k ∈ I then 0 else monoR.{u} (insert k I) := by
  apply RingR.ext
  rw [ringR_mul_down, eps_down, monoR_down, mul₀_single, one_mul, one_smul]
  unfold monMul
  by_cases hk : k ∈ I
  · simp [hk]
  · have hd : Disjoint ({k} : Finset ℕ) I := Finset.disjoint_singleton_left.mpr hk
    rw [if_pos hd, if_neg hk, Finset.singleton_union, monoR_down]

private lemma eps_sq (k : ℕ) : eps.{u} k * eps.{u} k = 0 := by
  have h := eps_mul_monoR.{u} k {k}
  rw [← eps_eq_monoR, if_pos (Finset.mem_singleton_self k)] at h
  exact h

private lemma ringR_smul_self {M : Type*} [AddCommGroup M] [Module RingR.{u} M] (x : M) :
    x + x = 0 := by
  calc x + x = (1 : RingR.{u}) • x + (1 : RingR.{u}) • x := by simp
    _ = ((1 : RingR.{u}) + 1) • x := (add_smul _ _ _).symm
    _ = 0 := by rw [ringR_add_self, zero_smul]

/-! ### Constructing `RingR`-modules from commuting square-zero operators -/

private structure SqZeroSpec (V : Type u) [AddCommGroup V] where
  two_zero : ∀ v : V, v + v = 0
  act : ℕ → V →+ V
  comm : ∀ i j v, act i (act j v) = act j (act i v)
  sq_zero : ∀ i v, act i (act i v) = 0

private def actList {V : Type u} [AddCommGroup V] (S : SqZeroSpec V) : List ℕ → V →+ V
  | [] => AddMonoidHom.id V
  | i :: l => (S.act i).comp (actList S l)

private lemma actList_append {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (l₁ l₂ : List ℕ) (v : V) :
    actList S (l₁ ++ l₂) v = actList S l₁ (actList S l₂ v) := by
  induction l₁ with
  | nil => rfl
  | cons i l₁ ih => simp [actList, ih]

private lemma actList_perm {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) : ∀ v, actList S l₁ v = actList S l₂ v := by
  induction hp with
  | nil => intro _; rfl
  | cons i _ ih => intro v; simp [actList, ih v]
  | swap i j l => intro v; simp [actList, S.comm]
  | trans _ _ ih₁ ih₂ => intro v; rw [ih₁, ih₂]

private lemma actList_dup {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (k : ℕ) {l : List ℕ} (h : 2 ≤ l.count k) (v : V) : actList S l v = 0 := by
  have hk1 : k ∈ l := List.count_pos_iff.mp (by omega)
  have hp1 : l.Perm (k :: l.erase k) := List.perm_cons_erase hk1
  have hcnt_eq : l.count k = (l.erase k).count k + 1 := by
    have := hp1.count_eq k; rwa [List.count_cons_self] at this
  have hk2 : k ∈ l.erase k := List.count_pos_iff.mp (by omega)
  have hp2 : (l.erase k).Perm (k :: (l.erase k).erase k) := List.perm_cons_erase hk2
  rw [actList_perm S (hp1.trans (hp2.cons k))]
  simp [actList, S.sq_zero]

private def actFinset {V : Type u} [AddCommGroup V] (S : SqZeroSpec V) (I : Finset ℕ) : V →+ V :=
  actList S (I.sort (· ≤ ·))

private lemma actFinset_empty {V : Type u} [AddCommGroup V] (S : SqZeroSpec V) (v : V) :
    actFinset S ∅ v = v := by simp [actFinset, actList]

private lemma actFinset_singleton {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (k : ℕ) (v : V) : actFinset S {k} v = S.act k v := by simp [actFinset, actList]

private lemma actFinset_comp {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (I J : Finset ℕ) (v : V) :
    actFinset S I (actFinset S J v) =
      if Disjoint I J then actFinset S (I ∪ J) v else 0 := by
  unfold actFinset
  rw [← actList_append]
  by_cases hd : Disjoint I J
  · rw [if_pos hd]
    refine actList_perm S ((List.perm_ext_iff_of_nodup ?_ (Finset.sort_nodup _ _)).mpr ?_) v
    · rw [List.nodup_append]
      refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb hab => ?_⟩
      subst hab
      rw [Finset.mem_sort] at ha hb
      exact Finset.disjoint_left.mp hd ha hb
    · intro a; simp [Finset.mem_sort]
  · rw [if_neg hd]
    rw [Finset.not_disjoint_iff] at hd
    rcases hd with ⟨k, hkI, hkJ⟩
    refine actList_dup S k ?_ v
    rw [List.count_append]
    have h1 : 1 ≤ (I.sort (· ≤ ·)).count k := List.count_pos_iff.mpr ((Finset.mem_sort _).mpr hkI)
    have h2 : 1 ≤ (J.sort (· ≤ ·)).count k := List.count_pos_iff.mpr ((Finset.mem_sort _).mpr hkJ)
    omega

private def specSmul {V : Type u} [AddCommGroup V] (S : SqZeroSpec V) (x : R₀) (v : V) : V :=
  x.sum fun I a => if a = 0 then 0 else actFinset S I v

private lemma specSmul_mul {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (x y : R₀) (v : V) :
    specSmul S (mul₀ x y) v = specSmul S x (specSmul S y v) := by
  have hadd : ∀ a b w, specSmul S (a + b) w = specSmul S a w + specSmul S b w := fun _ _ _ =>
    Finsupp.sum_add_index' (fun _ => if_pos rfl) (fun _ c d => zmod2_smul_add S.two_zero c d _)
  have hwadd : ∀ a w₁ w₂, specSmul S a (w₁ + w₂) = specSmul S a w₁ + specSmul S a w₂ :=
    fun a w₁ w₂ => by
      unfold specSmul; rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ => by split_ifs <;> simp
  unfold mul₀
  have hsum1 : ∀ (s : Finset (Finset ℕ)) (f : Finset ℕ → R₀),
      specSmul S (∑ i ∈ s, f i) v = ∑ i ∈ s, specSmul S (f i) v := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [specSmul]
    | @insert i s hi ih => rw [Finset.sum_insert hi, hadd, ih, Finset.sum_insert hi]
  let _ := hwadd
  change specSmul S (∑ I ∈ x.support, ∑ J ∈ y.support, (x I * y J) • monMul I J) v =
    ∑ I ∈ x.support, if x I = 0 then 0 else actFinset S I
      (∑ J ∈ y.support, if y J = 0 then 0 else actFinset S J v)
  rw [hsum1]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hsum1]
  by_cases hx : x I = 0
  · rw [if_pos hx]
    exact Finset.sum_eq_zero fun J _ => by simp [hx, specSmul]
  · rw [if_neg hx, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hy : y J = 0
    · simp [hy, specSmul]
    · rw [(zmod2_cases (x I)).resolve_left hx, (zmod2_cases (y J)).resolve_left hy]
      simp only [one_mul, one_smul, one_ne_zero, if_false, monMul]
      rw [actFinset_comp]
      by_cases hd : Disjoint I J <;> simp [specSmul, hd]

private abbrev specMod {V : Type u} [AddCommGroup V] (S : SqZeroSpec V) : Module RingR.{u} V where
  smul r v := specSmul S r.down v
  one_smul v := by show specSmul S (1 : RingR.{u}).down v = v; simp [specSmul, actFinset_empty]
  zero_smul v := by show specSmul S (0 : RingR.{u}).down v = 0; simp [specSmul]
  smul_zero r := by
    show specSmul S r.down 0 = 0
    exact finsupp_sum_eq_zero r.down _ fun I _ => by split_ifs <;> simp
  smul_add r v₁ v₂ := by
    show specSmul S r.down (v₁ + v₂) = specSmul S r.down v₁ + specSmul S r.down v₂
    unfold specSmul
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun I _ => by split_ifs <;> simp
  add_smul r₁ r₂ v := by
    show specSmul S (r₁ + r₂).down v = specSmul S r₁.down v + specSmul S r₂.down v
    simp only [specSmul, ringR_add_down]
    exact Finsupp.sum_add_index' (fun _ => if_pos rfl)
      (fun _ a b => zmod2_smul_add S.two_zero a b _)
  mul_smul r s v := by
    show specSmul S (r * s).down v = specSmul S r.down (specSmul S s.down v)
    exact specSmul_mul S r.down s.down v

private def objOfSpec {V : Type u} [AddCommGroup V] (S : SqZeroSpec V) :
    ModuleCat.{u} RingR.{u} :=
  @ModuleCat.of RingR.{u} _ V _ (specMod S)

private lemma specSmul_eps {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (k : ℕ) (w : V) : specSmul S (Finsupp.single {k} 1) w = S.act k w := by
  simp [specSmul, actFinset_singleton]

private lemma objOfSpec_eps_smul {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (k : ℕ) (v : objOfSpec S) : (eps.{u} k) • v = (S.act k v : objOfSpec S) :=
  specSmul_eps S k v

private lemma specSmul_monoR {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (I : Finset ℕ) (w : V) : specSmul S (Finsupp.single I 1) w = actFinset S I w := by
  simp [specSmul]

private lemma objOfSpec_monoR_smul {V : Type u} [AddCommGroup V] (S : SqZeroSpec V)
    (I : Finset ℕ) (v : objOfSpec S) : (monoR.{u} I) • v = (actFinset S I v : objOfSpec S) :=
  specSmul_monoR S I v

private def homOfSpec {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    (SV : SqZeroSpec V) (SW : SqZeroSpec W) (φ : V →+ W)
    (hφ : ∀ k v, φ (SV.act k v) = SW.act k (φ v)) :
    objOfSpec SV ⟶ objOfSpec SW :=
  letI : Module RingR.{u} V := specMod SV
  letI : Module RingR.{u} W := specMod SW
  ModuleCat.ofHom
    { toAddHom := φ.toAddHom
      map_smul' := fun r v => by
        have hlist : ∀ l w, φ (actList SV l w) = actList SW l (φ w) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons k l ih => intro w; simp [actList, hφ, ih]
        change φ (specSmul SV r.down v) = specSmul SW r.down (φ v)
        unfold specSmul
        rw [map_finsuppSum]
        refine Finsupp.sum_congr fun I _ => ?_
        split_ifs
        · exact map_zero φ
        · exact hlist _ v }

@[local simp] private lemma homOfSpec_apply {V W : Type u} [AddCommGroup V] [AddCommGroup W]
    (SV : SqZeroSpec V) (SW : SqZeroSpec W) (φ : V →+ W) (hφ) (v : objOfSpec SV) :
    homOfSpec SV SW φ hφ v = φ v := rfl

private abbrev A₀ : Type (u + 1) := ModuleCat.{u} RingR.{u}

/-- The simple 2-element `RingR`-module `S = 𝔽₂` with trivial action of all `εₖ`. -/
private def simpleSpec : SqZeroSpec (ULift.{u} (ZMod 2)) where
  two_zero v := ULift.ext _ _ (zmod2_add_self v.down)
  act _ := 0
  comm _ _ _ := rfl
  sq_zero _ _ := rfl

private abbrev simpleMod : A₀.{u} := objOfSpec simpleSpec

private lemma simpleMod_eps_smul (k : ℕ) (x : simpleMod.{u}) : eps.{u} k • x = 0 :=
  objOfSpec_eps_smul simpleSpec k x

private lemma simpleMod_finite : Finite simpleMod.{u} := by
  change Finite (ULift.{u} (ZMod 2)); infer_instance

private lemma simpleMod_not_isZero : ¬ IsZero simpleMod.{u} := by
  intro hz
  have h : (⟨1⟩ : simpleMod.{u}) = (⟨0⟩ : simpleMod.{u}) :=
    ((ModuleCat.isZero_iff_subsingleton (M := simpleMod.{u})).mp hz).elim _ _
  have h1 : (1 : ZMod 2) = 0 := congrArg ULift.down h
  exact one_ne_zero h1

/-! ### 2. Finite `RingR`-modules: opposite weak Serre property and simple filtration -/

private def finProp : ObjectProperty A₀.{u} := fun M => Finite M

private lemma finProp_op_isWeakSerre :
    IsWeakSerreSubcategory (A := (A₀.{u})ᵒᵖ) finProp.op := by
  refine ⟨⟨⟨op (ModuleCat.of RingR.{u} PUnit.{u + 1}),
    ((ModuleCat.isZero_iff_subsingleton).mpr inferInstance).op, by
      change Finite PUnit.{u + 1}; infer_instance⟩⟩, ⟨?_⟩, ?_⟩
  · intro X Y e hX
    have : Finite X.unop := hX
    exact Finite.of_equiv X.unop (e.unop.toLinearEquiv.toEquiv.symm)
  · intro X₀ X₁ X₂ X₃ X₄ f₀ f₁ f₂ f₃ _ h₁₂ _ _ h₁ _ _ hX₁ hX₃ _
    have : Finite X₁.unop := hX₁
    have : Finite X₃.unop := hX₃
    change Finite X₂.unop
    have hcomp : f₂.unop ≫ f₁.unop = 0 := by rw [← unop_comp, h₁₂, unop_zero]
    have hex : (ShortComplex.mk f₂.unop f₁.unop hcomp).Exact := h₁.unop
    rw [ShortComplex.moduleCat_exact_iff] at hex
    let K : Submodule RingR.{u} X₂.unop := LinearMap.ker f₁.unop.hom
    have hK_le : K ≤ LinearMap.range f₂.unop.hom := fun x hx => hex x hx
    have : Finite (LinearMap.range f₂.unop.hom) := Set.finite_range f₂.unop.hom
    have : Finite K := Finite.of_injective (Submodule.inclusion hK_le)
      (Submodule.inclusion_injective hK_le)
    have : Finite (X₂.unop ⧸ K) :=
      Finite.of_injective (Submodule.liftQ K f₁.unop.hom le_rfl)
        (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    have hfin_fib : ∀ q : X₂.unop ⧸ K, Finite { x : X₂.unop // Submodule.Quotient.mk x = q } := by
      intro q
      obtain ⟨x₀, rfl⟩ := Submodule.Quotient.mk_surjective K q
      refine Finite.of_surjective (fun k : K => (⟨x₀ + k.1, by
        rw [Submodule.Quotient.eq]; simp [K, k.2]⟩ :
        { x : X₂.unop // Submodule.Quotient.mk x = Submodule.Quotient.mk x₀ })) fun ⟨x, hx⟩ => ?_
      have hmem : x - x₀ ∈ K := (Submodule.Quotient.eq K).mp hx
      exact ⟨⟨x - x₀, hmem⟩, Subtype.ext (add_sub_cancel x₀ x)⟩
    have := hfin_fib
    exact Finite.of_equiv (Σ q : X₂.unop ⧸ K, { x : X₂.unop // Submodule.Quotient.mk x = q })
      ⟨fun p => p.2.1, fun x => ⟨Submodule.Quotient.mk x, ⟨x, rfl⟩⟩,
       fun ⟨_, ⟨_, rfl⟩⟩ => rfl, fun _ => rfl⟩

/-- Every nonzero finite `RingR`-module contains a copy of `simpleMod`. -/
private lemma exists_mono_simpleMod :
    ∀ (n : ℕ) (M : A₀.{u}), Finite M → Nat.card M = n → ¬ IsZero M →
      ∃ ι : simpleMod.{u} ⟶ M, Function.Injective ι := by
  intro n
  refine Nat.strong_induction_on n fun n ih M hfin hcard hnz => ?_
  have : Finite M := hfin
  by_cases htriv : ∀ (k : ℕ) (x : M), eps.{u} k • x = 0
  · have hnsub : ¬ Subsingleton M := fun hs =>
      hnz ((ModuleCat.isZero_iff_subsingleton (M := M)).mpr hs)
    rw [not_subsingleton_iff_nontrivial] at hnsub
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
    have hsmul_r : ∀ {W : A₀.{u}}, (∀ (k : ℕ) (w : W), eps.{u} k • w = 0) →
        ∀ (r : RingR.{u}) (x : W), r • x = if r.down ∅ = 0 then 0 else x := by
      intro W hW r x
      have hr : r = ⟨r.down⟩ := rfl
      rw [hr]
      refine Finsupp.induction r.down (by
        have h0 : (⟨0⟩ : RingR.{u}) = 0 := RingR.ext rfl
        rw [h0, zero_smul]; simp)
        fun I a s hI _ ihs => ?_
      have hadd : (⟨Finsupp.single I a + s⟩ : RingR.{u}) = ⟨Finsupp.single I a⟩ + ⟨s⟩ := rfl
      rw [hadd, add_smul, ihs]
      by_cases hIe : I = ∅
      · subst hIe
        have hs0 : s ∅ = 0 := by simpa using hI
        rcases zmod2_cases a with rfl | rfl
        · have h0 : (⟨Finsupp.single ∅ 0⟩ : RingR.{u}) = 0 := by apply RingR.ext; simp
          rw [h0, zero_smul, zero_add]; simp [hs0]
        · have h1 : (⟨Finsupp.single ∅ 1⟩ : RingR.{u}) = 1 := RingR.ext rfl
          rw [h1, one_smul]; simp [hs0]
      · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hIe
        have hfac : (⟨Finsupp.single I a⟩ : RingR.{u}) =
            eps.{u} k * ⟨Finsupp.single (I.erase k) a⟩ := by
          apply RingR.ext
          rw [ringR_mul_down, eps_down]
          rw [mul₀_single, one_mul]
          have hd : Disjoint ({k} : Finset ℕ) (I.erase k) := by simp
          have hu : ({k} : Finset ℕ) ∪ I.erase k = I := by
            rw [Finset.singleton_union, Finset.insert_erase hk]
          simp [monMul, hu]
        have hzero : (⟨Finsupp.single I a⟩ : RingR.{u}) • x = 0 := by
          rw [hfac, mul_smul, hW]
        have hse : (Finsupp.single I a + s) ∅ = s ∅ := by
          simp [Finsupp.single_eq_of_ne (Ne.symm hIe)]
        rw [hzero, zero_add, hse]
    let ι : simpleMod.{u} ⟶ M :=
      letI : Module RingR.{u} (ULift.{u} (ZMod 2)) := specMod simpleSpec
      ModuleCat.ofHom
        { toFun := fun c => if c.down = 0 then 0 else x₀
          map_add' := fun c₁ c₂ => zmod2_smul_add ringR_smul_self c₁.down c₂.down x₀
          map_smul' := fun r c => by
            dsimp
            have hrc : (r • (c : simpleMod.{u}) : simpleMod.{u}) =
                if r.down ∅ = 0 then 0 else c := hsmul_r simpleMod_eps_smul r c
            change (if (r • (c : simpleMod.{u})).down = 0 then (0 : M) else x₀) = _
            rw [hrc, hsmul_r htriv r (if c.down = 0 then 0 else x₀)]
            by_cases hr0 : r.down ∅ = 0 <;> by_cases hc0 : c.down = 0 <;> simp [hr0, hc0] }
    refine ⟨ι, fun c₁ c₂ h => ?_⟩
    change (if c₁.down = 0 then (0 : M) else x₀) = (if c₂.down = 0 then 0 else x₀) at h
    rcases c₁ with ⟨a₁⟩; rcases c₂ with ⟨a₂⟩
    congr 1
    rcases zmod2_cases a₁ with rfl | rfl <;> rcases zmod2_cases a₂ with rfl | rfl
    · rfl
    · simp only [one_ne_zero, if_true, if_false] at h; exact absurd h.symm hx₀
    · simp only [one_ne_zero, if_true, if_false] at h; exact absurd h hx₀
    · rfl
  · push Not at htriv
    rcases htriv with ⟨k, x₀, hx₀⟩
    let φ : M →ₗ[RingR.{u}] M :=
      { toFun := fun x => eps.{u} k • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun r x => by dsimp; rw [smul_smul, mul_comm, ← smul_smul] }
    let N : Submodule RingR.{u} M := LinearMap.range φ
    have hN_lt : N < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have hx_mem : x₀ ∈ N := htop ▸ Submodule.mem_top
      rcases hx_mem with ⟨y, hy⟩
      apply hx₀
      calc eps.{u} k • x₀ = eps.{u} k • (eps.{u} k • y) := by rw [← hy]; rfl
        _ = (eps.{u} k * eps.{u} k) • y := (mul_smul _ _ _).symm
        _ = 0 := by rw [eps_sq, zero_smul]
    have hcard_lt : Nat.card N < n := by
      classical
      let fM : Fintype M := Fintype.ofFinite M
      let fN : Fintype N := Fintype.ofFinite N
      rw [← hcard, @Nat.card_eq_fintype_card M fM, @Nat.card_eq_fintype_card N fN]
      exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        fun hsurj => hN_lt.ne (top_unique fun z _ => by
          obtain ⟨w, rfl⟩ := hsurj z; exact w.2)
    let Nobj : A₀.{u} := ModuleCat.of RingR.{u} N
    have hN_nz : ¬ IsZero Nobj := by
      intro hz
      have h : (⟨eps.{u} k • x₀, ⟨x₀, rfl⟩⟩ : N) = 0 :=
        ((ModuleCat.isZero_iff_subsingleton (M := Nobj)).mp hz).elim _ _
      exact hx₀ (congrArg Subtype.val h)
    obtain ⟨ιN, hιN⟩ := ih (Nat.card Nobj) hcard_lt Nobj inferInstance rfl hN_nz
    exact ⟨ιN ≫ ModuleCat.ofHom N.subtype, Subtype.val_injective.comp hιN⟩

private lemma exists_ses_simpleMod (M : A₀.{u}) (hfin : Finite M) (hnz : ¬ IsZero M) :
    ∃ (Q : A₀.{u}) (ι : simpleMod.{u} ⟶ M) (π : M ⟶ Q) (h : ι ≫ π = 0),
      (ShortComplex.mk ι π h).ShortExact ∧ Finite Q ∧ Nat.card Q < Nat.card M := by
  have : Finite M := hfin
  obtain ⟨ι, hι⟩ := exists_mono_simpleMod (Nat.card M) M hfin rfl hnz
  let K : Submodule RingR.{u} M := LinearMap.range ι.hom
  let Q : A₀.{u} := ModuleCat.of RingR.{u} (M ⧸ K)
  let π : M ⟶ Q := ModuleCat.ofHom K.mkQ
  have hcomp : ι ≫ π = 0 := by
    ext x; change Submodule.Quotient.mk (ι x) = 0
    rw [Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
  have hse : (ShortComplex.mk ι π hcomp).ShortExact :=
    { mono_f := (ModuleCat.mono_iff_injective ι).mpr hι
      epi_g := (ModuleCat.epi_iff_surjective π).mpr (Submodule.mkQ_surjective K)
      exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => by
        change Submodule.Quotient.mk x = 0 at hx
        rwa [Submodule.Quotient.mk_eq_zero] at hx }
  have : Finite Q := Finite.of_surjective K.mkQ (Submodule.mkQ_surjective K)
  have hcard_mul : Nat.card M = Nat.card (M ⧸ K) * Nat.card K :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K.toAddSubgroup
  have hcard_Q : Nat.card Q = Nat.card (M ⧸ K) := rfl
  have hcard_K : Nat.card K = 2 := by
    have he : simpleMod.{u} ≃ K := Equiv.ofBijective (LinearMap.rangeRestrict ι.hom)
      ⟨fun a b h => hι (congrArg Subtype.val h), LinearMap.surjective_rangeRestrict ι.hom⟩
    rw [← Nat.card_congr he]
    change Nat.card (ULift.{u} (ZMod 2)) = 2
    rw [Nat.card_ulift, Nat.card_zmod]
  have hQ_pos : 0 < Nat.card (M ⧸ K) := Nat.card_pos
  exact ⟨Q, ι, π, hcomp, hse, inferInstance, by rw [hcard_Q, hcard_mul, hcard_K]; omega⟩

/-! ### 3. The complexes `C_n`, their colimit `C`, and the telescope sequence -/

/-- Basis elements of `C^m`: finitely supported degrees `0 ≤ deg k ≤ 2^k` summing to `m`,
and a finite set `nbit` of indices where the `ε_k`-bit is `0` (all other indices have bit `1`). -/
private structure CColimBasis (m : ℤ) : Type where
  deg : ℕ →₀ ℕ
  nbit : Finset ℕ
  deg_le : ∀ k : ℕ, deg k ≤ 2 ^ k
  sum_deg : (deg.sum fun _ d => (d : ℤ)) = m
deriving DecidableEq

private lemma ccolimBasis_ext {m : ℤ} {a b : CColimBasis m}
    (h1 : a.deg = b.deg) (h2 : a.nbit = b.nbit) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private def cInLevel {m : ℤ} (n : ℕ) (b : CColimBasis m) : Prop :=
  (∀ k ∈ b.deg.support, k < n) ∧ (∀ k ∈ b.nbit, k < n)

private abbrev CBasis (n : ℕ) (m : ℤ) : Type := { b : CColimBasis m // cInLevel n b }

private lemma ccolimBasis_isEmpty_of_neg {m : ℤ} (hm : m < 0) : IsEmpty (CColimBasis m) :=
  ⟨fun b => by
    have hnn : (0 : ℤ) ≤ b.deg.sum fun _ d => (d : ℤ) :=
      Finsupp.sum_nonneg fun _ _ => Int.natCast_nonneg _
    rw [b.sum_deg] at hnn; omega⟩

private def cEraseBit {m : ℤ} (k : ℕ) (b : CColimBasis m) : CColimBasis m :=
  ⟨b.deg, b.nbit.erase k, b.deg_le, b.sum_deg⟩

private def cStep {m : ℤ} (k : ℕ) (b : CColimBasis m) (hk : b.deg k < 2 ^ k) :
    CColimBasis (m + 1) where
  deg := b.deg + Finsupp.single k 1
  nbit := b.nbit.erase k
  deg_le j := by
    by_cases hjk : j = k
    · subst hjk; simp; omega
    · rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hjk), add_zero]; exact b.deg_le j
  sum_deg := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => Nat.cast_add _ _),
      b.sum_deg, Finsupp.sum_single_index rfl, Nat.cast_one]

private lemma cEraseBit_inLevel {m : ℤ} {n k : ℕ} {b : CColimBasis m} (hb : cInLevel n b) :
    cInLevel n (cEraseBit k b) :=
  ⟨hb.1, fun j hj => hb.2 j (Finset.mem_of_mem_erase hj)⟩

private lemma cStep_inLevel {m : ℤ} {n k : ℕ} {b : CColimBasis m}
    (hb : cInLevel n b) (hkn : k ∈ b.nbit) (hk : b.deg k < 2 ^ k) :
    cInLevel n (cStep k b hk) := by
  refine ⟨fun j hj => ?_, fun j hj => hb.2 j (Finset.mem_of_mem_erase hj)⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
  · exact hb.1 j h1
  · have : j = k := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
    subst this; exact hb.2 j hkn

/-- Lift a basis-defined `ZMod 2`-vector space `α →₀ ZMod 2` to `Type u`. -/
private abbrev F2Space (α : Type) : Type u := ULift.{u} (α →₀ ZMod 2)

private lemma f2_sum_add {α β : Type} (f : α → (β →₀ ZMod 2)) (x y : α →₀ ZMod 2) :
    ((x + y).sum fun a c => c • f a) =
      (x.sum fun a c => c • f a) + (y.sum fun a c => c • f a) :=
  Finsupp.sum_add_index' (fun a => zero_smul (ZMod 2) (f a))
    (fun a c₁ c₂ => add_smul c₁ c₂ (f a))

private lemma f2_sum_finsetSum {ι α β : Type} (s : Finset ι) (p : ι → (α →₀ ZMod 2))
    (f : α → (β →₀ ZMod 2)) :
    ((s.sum p).sum fun a c => c • f a) = s.sum fun i => (p i).sum fun a c => c • f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, f2_sum_add, ih, Finset.sum_insert hi]

private lemma finsupp_mapDomain_sum {α β γ M : Type} [AddCommMonoid M]
    (e : β → γ) (x : α →₀ M) (f : α → M → (β →₀ M))
    (h0 : ∀ a, f a 0 = 0) (hadd : ∀ a c₁ c₂, f a (c₁ + c₂) = f a c₁ + f a c₂) :
    (x.sum f).mapDomain e = x.sum fun a c => (f a c).mapDomain e := by
  classical
  refine Finsupp.induction x (by simp) fun a c r ha _ ih => ?_
  rw [Finsupp.sum_add_index' h0 hadd, Finsupp.mapDomain_add, ih,
    Finsupp.sum_add_index' (fun i => by rw [h0 i, Finsupp.mapDomain_zero])
      (fun i c₁ c₂ => by rw [hadd i c₁ c₂, Finsupp.mapDomain_add]),
    Finsupp.sum_single_index (h0 a),
    Finsupp.sum_single_index (by rw [h0 a, Finsupp.mapDomain_zero])]

private lemma f2_sum_mapDomain {α β γ : Type} (e : α → β) (x : α →₀ ZMod 2)
    (g : β → (γ →₀ ZMod 2)) :
    ((x.mapDomain e).sum fun b c => c • g b) = x.sum fun a c => c • g (e a) :=
  Finsupp.sum_mapDomain_index (fun b => zero_smul (ZMod 2) (g b))
    (fun b c₁ c₂ => add_smul c₁ c₂ (g b))

private lemma f2_sum_single {α β : Type} (a₀ : α) (c₀ : ZMod 2) (f : α → (β →₀ ZMod 2)) :
    ((Finsupp.single a₀ c₀).sum fun a c => c • f a) = c₀ • f a₀ :=
  Finsupp.sum_single_index (zero_smul (ZMod 2) (f a₀))

private def f2Lift {α β : Type} (f : α → (β →₀ ZMod 2)) : F2Space.{u} α →+ F2Space.{u} β where
  toFun x := ⟨x.down.sum fun a c => c • f a⟩
  map_zero' := ULift.ext _ _ (by
    show ((0 : α →₀ ZMod 2).sum fun a c => c • f a) = 0
    exact Finsupp.sum_zero_index)
  map_add' x y := ULift.ext _ _ (f2_sum_add f x.down y.down)

@[local simp] private lemma f2Lift_down {α β : Type} (f : α → (β →₀ ZMod 2)) (x : F2Space.{u} α) :
    (f2Lift.{u} f x).down = x.down.sum fun a c => c • f a := rfl

private lemma f2Lift_comp {α β γ : Type} (g : β → (γ →₀ ZMod 2)) (f : α → (β →₀ ZMod 2))
    (x : F2Space.{u} α) :
    f2Lift g (f2Lift f x) = f2Lift (fun a => (f a).sum fun b c => c • g b) x := by
  apply ULift.ext
  simp only [f2Lift_down]
  rw [Finsupp.sum_sum_index (fun b => zero_smul (ZMod 2) (g b))
    (fun b c₁ c₂ => add_smul c₁ c₂ (g b))]
  refine Finsupp.sum_congr fun a _ => ?_
  rcases zmod2_cases (x.down a) with h | h <;> rw [h] <;> simp

private lemma f2Lift_eq {α β : Type} {f g : α → (β →₀ ZMod 2)} (h : ∀ a, f a = g a)
    (x : F2Space.{u} α) : f2Lift.{u} f x = f2Lift.{u} g x := by
  apply ULift.ext
  simp only [f2Lift_down]
  exact Finsupp.sum_congr fun a _ => by rw [h a]

private lemma f2_two_zero {α : Type} (x : F2Space.{u} α) : x + x = 0 := by
  apply ULift.ext; ext a; exact zmod2_add_self (x.down a)

private def cActBase {m : ℤ} (k : ℕ) (b : CColimBasis m) : CColimBasis m →₀ ZMod 2 :=
  if k ∈ b.nbit then Finsupp.single (cEraseBit k b) 1 else 0

private def cDiffBase {m : ℤ} (b : CColimBasis m) : CColimBasis (m + 1) →₀ ZMod 2 :=
  b.nbit.sum fun k =>
    if hk : b.deg k < 2 ^ k then Finsupp.single (cStep k b hk) 1 else 0

private lemma cAct_comm {m : ℤ} (i j : ℕ) (b : CColimBasis m) :
    ((cActBase i b).sum fun b' c => c • cActBase j b') =
      ((cActBase j b).sum fun b' c => c • cActBase i b') := by
  by_cases h : i = j
  · subst h; rfl
  · unfold cActBase
    by_cases hi : i ∈ b.nbit <;> by_cases hj : j ∈ b.nbit <;>
      simp [hi, hj, cEraseBit, h, Ne.symm h]
    exact congrArg (fun s => Finsupp.single (⟨b.deg, s, b.deg_le, b.sum_deg⟩ : CColimBasis m) 1)
      (erase_comm' i j b.nbit)

private lemma cAct_sq {m : ℤ} (i : ℕ) (b : CColimBasis m) :
    ((cActBase i b).sum fun b' c => c • cActBase i b') = 0 := by
  unfold cActBase
  by_cases hi : i ∈ b.nbit <;> simp [hi, cEraseBit]

private lemma cDiff_act {m : ℤ} (j : ℕ) (b : CColimBasis m) :
    ((cActBase j b).sum fun b' c => c • cDiffBase b') =
      ((cDiffBase b).sum fun b' c => c • cActBase j b') := by
  unfold cActBase
  by_cases hj : j ∈ b.nbit
  · simp only [if_pos hj, f2_sum_single, one_smul]
    unfold cDiffBase
    rw [f2_sum_finsetSum _ _ _]
    rw [← Finset.add_sum_erase _ _ hj]
    have hdiag : ((if hk : b.deg j < 2 ^ j then Finsupp.single (cStep j b hk) (1 : ZMod 2) else 0).sum
        fun b' c => c • if j ∈ b'.nbit then
          Finsupp.single (cEraseBit j b') (1 : ZMod 2) else 0) = 0 := by
      by_cases hk : b.deg j < 2 ^ j
      · rw [dif_pos hk, f2_sum_single, one_smul]; simp [cStep]
      · rw [dif_neg hk, Finsupp.sum_zero_index]
    rw [hdiag, zero_add]
    change (b.nbit.erase j).sum _ = (b.nbit.erase j).sum _
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hdeg_eq : (cEraseBit j b).deg k = b.deg k := rfl
    by_cases hlt : b.deg k < 2 ^ k
    · have hj' : j ∈ (cStep k b hlt).nbit := Finset.mem_erase.mpr ⟨hkj.symm, hj⟩
      simp only [hdeg_eq, dif_pos hlt, f2_sum_single, one_smul, if_pos hj']
      refine congrArg (fun x => Finsupp.single x (1 : ZMod 2)) (ccolimBasis_ext rfl ?_)
      exact erase_comm' j k b.nbit
    · simp [hdeg_eq, dif_neg hlt]
  · simp only [if_neg hj, Finsupp.sum_zero_index]
    unfold cDiffBase
    rw [f2_sum_finsetSum _ _ _]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hlt
    · have hj' : j ∉ (cStep k b hlt).nbit := fun h => hj (Finset.mem_of_mem_erase h)
      simp [hj']
    · simp

private lemma cDiff_sq {m : ℤ} (b : CColimBasis m) :
    ((cDiffBase b).sum fun b' c => c • cDiffBase b') = 0 := by
  -- Pair `(k₁, k₂)` with `(k₂, k₁)` in `b.nbit.offDiag`: each pair sums to `0` in `ZMod 2`.
  let F : ℕ × ℕ → (CColimBasis (m + 1 + 1) →₀ ZMod 2) := fun p =>
    if h : p.1 ≠ p.2 ∧ b.deg p.1 < 2 ^ p.1 ∧ b.deg p.2 < 2 ^ p.2 then
      Finsupp.single (cStep p.2 (cStep p.1 b h.2.1) (by
        simpa [cStep, Finsupp.single_apply, h.1] using h.2.2)) 1
    else 0
  have hswap : ∀ p : ℕ × ℕ, F p.swap = F p := by
    rintro ⟨k₁, k₂⟩
    dsimp [F]
    by_cases h : k₁ ≠ k₂ ∧ b.deg k₁ < 2 ^ k₁ ∧ b.deg k₂ < 2 ^ k₂
    · have hs : k₂ ≠ k₁ ∧ b.deg k₂ < 2 ^ k₂ ∧ b.deg k₁ < 2 ^ k₁ := ⟨h.1.symm, h.2.2, h.2.1⟩
      rw [dif_pos hs, dif_pos h]
      refine congrArg (fun x => Finsupp.single x (1 : ZMod 2)) (ccolimBasis_ext ?_ ?_)
      · simp [cStep, add_assoc, add_comm (Finsupp.single k₁ 1)]
      · exact erase_comm' k₂ k₁ b.nbit
    · have hs : ¬ (k₂ ≠ k₁ ∧ b.deg k₂ < 2 ^ k₂ ∧ b.deg k₁ < 2 ^ k₁) :=
        fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩
      rw [dif_neg hs, dif_neg h]
  have h2 : ((cDiffBase b).sum fun b' c => c • cDiffBase b') = ∑ p ∈ b.nbit.offDiag, F p := by
    unfold cDiffBase
    rw [f2_sum_finsetSum _ _ _]
    have hpart : ∑ p ∈ b.nbit.offDiag, F p =
        ∑ k₁ ∈ b.nbit, ∑ k₂ ∈ b.nbit.erase k₁, F (k₁, k₂) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := b.nbit)
        (fun p hp => (Finset.mem_offDiag.mp hp).1)]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_
        (fun p hp => by rw [← (Finset.mem_filter.mp hp).2])
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
        exact Finset.mem_erase.mpr ⟨hp.2 ▸ hp.1.2.2.symm, hp.1.2.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
      · intro k₂ hk₂
        rw [Finset.mem_erase] at hk₂
        exact ⟨(k₁, k₂), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hk₁, hk₂.2, hk₂.1.symm⟩, rfl⟩, rfl⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    by_cases hlt₁ : b.deg k₁ < 2 ^ k₁
    · simp only [dif_pos hlt₁, f2_sum_single, one_smul]
      change (b.nbit.erase k₁).sum _ = _
      refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
      have hne : k₁ ≠ k₂ := (Finset.mem_erase.mp hk₂).1.symm
      have hdeg2 : (cStep k₁ b hlt₁).deg k₂ = b.deg k₂ := by
        simp [cStep, hne]
      by_cases hlt₂ : b.deg k₂ < 2 ^ k₂
      · have hlt₂' : (cStep k₁ b hlt₁).deg k₂ < 2 ^ k₂ := hdeg2 ▸ hlt₂
        simp [F, dif_pos hlt₂', dif_pos (And.intro hne (And.intro hlt₁ hlt₂))]
      · have hlt₂' : ¬ (cStep k₁ b hlt₁).deg k₂ < 2 ^ k₂ := hdeg2 ▸ hlt₂
        simp [F, dif_neg hlt₂', hlt₂]
    · simp only [dif_neg hlt₁, Finsupp.sum_zero_index]
      symm
      exact Finset.sum_eq_zero fun k₂ _ => by simp [F, hlt₁]
  rw [h2]
  have hsplit : b.nbit.offDiag =
      (b.nbit.offDiag.filter fun p => p.1 < p.2) ∪
      (b.nbit.offDiag.filter fun p => p.2 < p.1) := by
    ext ⟨k₁, k₂⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter]
    by_cases h : k₁ = k₂ <;> simp [h]; have := Nat.lt_or_gt_of_ne h; tauto
  have hdisj : Disjoint (b.nbit.offDiag.filter fun p => p.1 < p.2)
      (b.nbit.offDiag.filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    rintro ⟨k₁, k₂⟩ h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have heq : (∑ p ∈ b.nbit.offDiag.filter fun p => p.2 < p.1, F p) =
      ∑ p ∈ b.nbit.offDiag.filter fun p => p.1 < p.2, F p := by
    refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ (fun p _ => (hswap p).symm)
    · rintro ⟨k₁, k₂⟩ hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ h
      cases h; rfl
    · rintro ⟨k₁, k₂⟩ hp
      refine ⟨(k₂, k₁), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
  rw [heq]
  ext c; simp [zmod2_add_self]

/-- Build a cochain complex from objects and consecutive `d : X m ⟶ X (m + 1)`. -/
private def mkCochain {C : Type*} [Category* C] [Preadditive C]
    (X : ℤ → C) (d : ∀ m : ℤ, X m ⟶ X (m + 1))
    (hdd : ∀ m : ℤ, d m ≫ d (m + 1) = 0) : CochainComplex C ℤ where
  X := X
  d i j := if h : i + 1 = j then d i ≫ eqToHom (congrArg X h) else 0
  shape _ _ h := dif_neg h
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij; change j + 1 = k at hjk
    subst hij; subst hjk
    simp [hdd i]

private lemma mkCochain_d {C : Type*} [Category* C] [Preadditive C]
    (X : ℤ → C) (d : ∀ m : ℤ, X m ⟶ X (m + 1)) (hdd : ∀ m, d m ≫ d (m + 1) = 0) (m : ℤ) :
    (mkCochain X d hdd).d m (m + 1) = d m := by
  simp [mkCochain]

private def mkCochainHom {C : Type*} [Category* C] [Preadditive C]
    {K L : CochainComplex C ℤ} (f : ∀ m : ℤ, K.X m ⟶ L.X m)
    (hf : ∀ m : ℤ, K.d m (m + 1) ≫ f (m + 1) = f m ≫ L.d m (m + 1)) : K ⟶ L where
  f := f
  comm' i j hij := by
    change i + 1 = j at hij; subst hij; exact (hf i).symm

/-- The colimit complex `CColim` and finite-level complexes `CComplex n`. -/
private def cColimSpec (m : ℤ) : SqZeroSpec (F2Space.{u} (CColimBasis m)) where
  two_zero := f2_two_zero
  act k := f2Lift.{u} (cActBase (m := m) k)
  comm i j x := by
    rw [f2Lift_comp, f2Lift_comp]
    exact f2Lift_eq.{u} (cAct_comm (m := m) j i) x
  sq_zero i x := by
    rw [f2Lift_comp]
    apply ULift.ext; simp only [f2Lift_down]
    exact finsupp_sum_eq_zero x.down _ fun b _ => by rw [cAct_sq i b, smul_zero]

private def cColimDiff (m : ℤ) : objOfSpec (cColimSpec.{u} m) ⟶ objOfSpec (cColimSpec.{u} (m + 1)) :=
  homOfSpec (cColimSpec m) (cColimSpec (m + 1)) (f2Lift cDiffBase) fun k x => by
    change f2Lift cDiffBase (f2Lift (cActBase k) x) = f2Lift (cActBase k) (f2Lift cDiffBase x)
    rw [f2Lift_comp, f2Lift_comp]
    exact f2Lift_eq (cDiff_act k) x

private def CColim : CochainComplex A₀.{u} ℤ :=
  mkCochain (fun m => objOfSpec (cColimSpec.{u} m)) cColimDiff fun m => by
    ext x
    let w : F2Space.{u} (CColimBasis m) := x
    change f2Lift.{u} cDiffBase (f2Lift.{u} cDiffBase w) = 0
    rw [f2Lift_comp]
    apply ULift.ext; simp only [f2Lift_down]
    exact finsupp_sum_eq_zero w.down _ fun b _ => by rw [cDiff_sq b, smul_zero]

private lemma cColim_d_down (m : ℤ) (x : CColim.{u}.X m) :
    (CColim.{u}.d m (m + 1) x).down =
      (x.down.sum fun b c => c • cDiffBase b) := by
  have hd : CColim.{u}.d m (m + 1) = cColimDiff.{u} m := mkCochain_d _ _ _ m
  rw [hd]; rfl

private def cSubLift {m₁ m₂ : ℤ} {n : ℕ}
    (g : CColimBasis m₁ → (CColimBasis m₂ →₀ ZMod 2))
    (hg : ∀ b : CBasis n m₁, ∀ b' ∈ (g b.1).support, cInLevel n b')
    (b : CBasis n m₁) : CBasis n m₂ →₀ ZMod 2 :=
  (g b.1).support.attach.sum fun b' =>
    Finsupp.single ⟨b'.1, hg b b'.1 b'.2⟩ ((g b.1) b'.1)

private abbrev cInc {n : ℕ} {m : ℤ} : (CBasis n m →₀ ZMod 2) →+ (CColimBasis m →₀ ZMod 2) :=
  Finsupp.mapDomain.addMonoidHom Subtype.val

private lemma cInc_injective {n : ℕ} {m : ℤ} : Function.Injective (@cInc n m) :=
  Finsupp.mapDomain_injective Subtype.val_injective

private lemma cInc_cSubLift {m₁ m₂ : ℤ} {n : ℕ}
    (g : CColimBasis m₁ → (CColimBasis m₂ →₀ ZMod 2))
    (hg : ∀ b : CBasis n m₁, ∀ b' ∈ (g b.1).support, cInLevel n b')
    (b : CBasis n m₁) :
    cInc (cSubLift g hg b) = g b.1 := by
  unfold cSubLift cInc
  rw [map_sum]
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  conv_rhs => rw [← Finsupp.sum_single (g b.1)]
  rw [Finsupp.sum, ← Finset.sum_attach (g b.1).support]

private lemma cInc_f2Lift {m₁ m₂ : ℤ} {n : ℕ}
    (g : CColimBasis m₁ → (CColimBasis m₂ →₀ ZMod 2))
    (hg : ∀ b : CBasis n m₁, ∀ b' ∈ (g b.1).support, cInLevel n b')
    (x : F2Space.{u} (CBasis n m₁)) :
    cInc (f2Lift.{u} (cSubLift g hg) x).down =
      (f2Lift.{u} g ⟨cInc x.down⟩).down := by
  change cInc (x.down.sum fun b c => c • cSubLift g hg b) =
    (Finsupp.mapDomain Subtype.val x.down).sum fun b c => c • g b
  rw [f2_sum_mapDomain _ _ _]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rcases zmod2_cases (x.down b) with h | h <;> rw [h]
  · simp
  · rw [one_smul, one_smul]; exact cInc_cSubLift g hg b

private def cActBaseN (n : ℕ) (m : ℤ) (k : ℕ) : CBasis n m → (CBasis n m →₀ ZMod 2) :=
  cSubLift (cActBase k) fun b b' hb' => by
    unfold cActBase at hb'
    split_ifs at hb' with hk
    · have : b' = cEraseBit k b.1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hb')
      subst this; exact cEraseBit_inLevel b.2
    · simp at hb'

private def cDiffBaseN (n : ℕ) (m : ℤ) : CBasis n m → (CBasis n (m + 1) →₀ ZMod 2) :=
  cSubLift cDiffBase fun b b' hb' => by
    unfold cDiffBase at hb'
    obtain ⟨k, hk, hkb⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb')
    split_ifs at hkb with hlt
    · have : b' = cStep k b.1 hlt := Finset.mem_singleton.mp (Finsupp.support_single_subset hkb)
      subst this; exact cStep_inLevel b.2 hk hlt
    · simp at hkb

private def cSpecN (n : ℕ) (m : ℤ) : SqZeroSpec (F2Space.{u} (CBasis n m)) where
  two_zero := f2_two_zero
  act k := f2Lift (cActBaseN n m k)
  comm i j x := ULift.ext _ _ <| cInc_injective <| by
    simp only [cActBaseN, cInc_f2Lift]
    exact congrArg ULift.down ((cColimSpec.{u} m).comm i j ⟨cInc x.down⟩)
  sq_zero i x := ULift.ext _ _ <| cInc_injective <| by
    simp only [cActBaseN, cInc_f2Lift]
    exact congrArg ULift.down ((cColimSpec.{u} m).sq_zero i ⟨cInc x.down⟩)

private def cDiffN (n : ℕ) (m : ℤ) :
    objOfSpec (cSpecN.{u} n m) ⟶ objOfSpec (cSpecN.{u} n (m + 1)) :=
  homOfSpec (cSpecN n m) (cSpecN n (m + 1)) (f2Lift (cDiffBaseN n m)) fun k x =>
    ULift.ext _ _ <| cInc_injective <| by
      change cInc (f2Lift.{u} (cDiffBaseN n m) (f2Lift.{u} (cActBaseN n m k) x)).down =
        cInc (f2Lift.{u} (cActBaseN n (m + 1) k) (f2Lift.{u} (cDiffBaseN n m) x)).down
      dsimp only [cDiffBaseN, cActBaseN]
      rw [cInc_f2Lift, cInc_f2Lift, cInc_f2Lift, cInc_f2Lift]
      let w : F2Space.{u} (CColimBasis m) := ⟨cInc x.down⟩
      exact congrArg ULift.down
        ((f2Lift_comp cDiffBase (cActBase k) w).trans
          ((f2Lift_eq.{u} (fun b => cDiff_act k b) w).trans
            (f2Lift_comp (cActBase k) cDiffBase w).symm))

private def CComplex (n : ℕ) : CochainComplex A₀.{u} ℤ :=
  mkCochain (fun m => objOfSpec (cSpecN.{u} n m)) (cDiffN n) fun m => by
    ext x; apply ULift.ext; apply cInc_injective
    let w : F2Space.{u} (CBasis n m) := x
    change cInc (f2Lift.{u} (cDiffBaseN n (m + 1)) (f2Lift.{u} (cDiffBaseN n m) w)).down = cInc 0
    dsimp only [cDiffBaseN]; rw [cInc_f2Lift, cInc_f2Lift, map_zero]
    let w' : F2Space.{u} (CColimBasis m) := ⟨cInc w.down⟩
    change (f2Lift.{u} cDiffBase (f2Lift.{u} cDiffBase w')).down = 0
    rw [f2Lift_comp, f2Lift_down]
    exact finsupp_sum_eq_zero w'.down _ fun b _ => by rw [cDiff_sq b, smul_zero]

private def cStepLevel {n : ℕ} {m : ℤ} (b : CBasis n m) : CBasis (n + 1) m :=
  ⟨b.1, ⟨fun k hk => Nat.lt_succ_of_lt (b.2.1 k hk),
         fun k hk => Nat.lt_succ_of_lt (b.2.2 k hk)⟩⟩

private lemma cInc_stepLevel {n : ℕ} {m : ℤ} (x : F2Space.{u} (CBasis n m)) :
    cInc (f2Lift.{u} (fun b : CBasis n m => Finsupp.single (cStepLevel b) 1) x).down =
      cInc x.down := by
  change Finsupp.mapDomain Subtype.val (x.down.sum fun b c => c • Finsupp.single (cStepLevel b) 1) =
    Finsupp.mapDomain Subtype.val x.down
  rw [finsupp_mapDomain_sum Subtype.val x.down _
    (fun b => zero_smul (ZMod 2) _) (fun b c₁ c₂ => add_smul c₁ c₂ _)]
  conv_rhs => rw [← Finsupp.sum_single x.down,
    finsupp_mapDomain_sum Subtype.val x.down _ (fun _ => Finsupp.single_zero _)
      (fun _ _ _ => Finsupp.single_add _ _ _)]
  refine Finsupp.sum_congr fun b _ => ?_
  rcases zmod2_cases (x.down b) with h | h <;> rw [h] <;> simp [cStepLevel]

private def Cf (n : ℕ) : CComplex.{u} n ⟶ CComplex.{u} (n + 1) :=
  mkCochainHom
    (fun m => homOfSpec (cSpecN n m) (cSpecN (n + 1) m)
      (f2Lift fun b => Finsupp.single (cStepLevel b) 1) fun k x =>
        ULift.ext _ _ <| cInc_injective <| by
          let sl : CBasis n m → (CBasis (n + 1) m →₀ ZMod 2) :=
            fun b => Finsupp.single (cStepLevel b) 1
          change cInc (f2Lift.{u} sl (f2Lift.{u} (cActBaseN n m k) x)).down =
            cInc (f2Lift.{u} (cActBaseN (n + 1) m k) (f2Lift.{u} sl x)).down
          dsimp only [cActBaseN]
          rw [cInc_stepLevel, cInc_f2Lift, cInc_f2Lift, cInc_stepLevel])
    (fun m => by
      ext x; apply ULift.ext; apply cInc_injective
      have hd1 : (CComplex.{u} n).d m (m + 1) = cDiffN.{u} n m := mkCochain_d _ _ _ m
      have hd2 : (CComplex.{u} (n + 1)).d m (m + 1) = cDiffN.{u} (n + 1) m := mkCochain_d _ _ _ m
      rw [hd1, hd2]
      let w : F2Space.{u} (CBasis n m) := x
      change cInc (f2Lift.{u} (fun b : CBasis n (m + 1) => Finsupp.single (cStepLevel b) 1)
          (f2Lift.{u} (cDiffBaseN n m) w)).down =
        cInc (f2Lift.{u} (cDiffBaseN (n + 1) m)
          (f2Lift.{u} (fun b : CBasis n m => Finsupp.single (cStepLevel b) 1) w)).down
      dsimp only [cDiffBaseN]
      rw [cInc_stepLevel, cInc_f2Lift, cInc_f2Lift, cInc_stepLevel])

private def CtoColim (n : ℕ) : CComplex.{u} n ⟶ CColim.{u} :=
  mkCochainHom
    (fun m => homOfSpec (cSpecN n m) (cColimSpec m)
      (f2Lift fun b => Finsupp.single b.1 1) fun k x =>
        ULift.ext _ _ <| by
          have heq : ∀ {m' : ℤ} (y : F2Space.{u} (CBasis n m')),
              (f2Lift.{u} (fun b : CBasis n m' => Finsupp.single b.1 1) y).down = cInc y.down := by
            intro m' y
            change y.down.sum (fun b c => c • Finsupp.single b.1 1) =
              Finsupp.mapDomain Subtype.val y.down
            conv_rhs => rw [← Finsupp.sum_single y.down,
              finsupp_mapDomain_sum Subtype.val y.down _ (fun _ => Finsupp.single_zero _)
                (fun _ _ _ => Finsupp.single_add _ _ _)]
            refine Finsupp.sum_congr fun b _ => ?_
            rcases zmod2_cases (y.down b) with h | h <;> rw [h] <;> simp
          change (f2Lift.{u} _ (f2Lift.{u} (cActBaseN n m k) x)).down =
            (f2Lift.{u} (cActBase k) (f2Lift.{u} _ x)).down
          rw [heq, cActBaseN, cInc_f2Lift]
          exact congrArg (fun t => (f2Lift.{u} (cActBase k) ⟨t⟩).down) (heq x).symm)
    (fun m => by
      ext x; apply ULift.ext
      have heq : ∀ {m' : ℤ} (y : F2Space.{u} (CBasis n m')),
          (f2Lift.{u} (fun b : CBasis n m' => Finsupp.single b.1 1) y).down = cInc y.down := by
        intro m' y
        change y.down.sum (fun b c => c • Finsupp.single b.1 1) =
          Finsupp.mapDomain Subtype.val y.down
        conv_rhs => rw [← Finsupp.sum_single y.down,
          finsupp_mapDomain_sum _ _ _ (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _)]
        refine Finsupp.sum_congr fun b _ => ?_
        rcases zmod2_cases (y.down b) with h | h <;> rw [h] <;> simp
      simp only [CComplex, CColim, mkCochain_d]
      let w : F2Space.{u} (CBasis n m) := x
      change (f2Lift.{u} _ (f2Lift.{u} (cDiffBaseN n m) w)).down =
        (f2Lift.{u} cDiffBase (f2Lift.{u} _ w)).down
      dsimp only [cDiffBaseN]; rw [heq, cInc_f2Lift]
      exact congrArg (fun t => (f2Lift.{u} cDiffBase ⟨t⟩).down) (heq w).symm)

/-- Direct sum `CSum = ⨁_{n : ℕ} CComplex n` and telescope exact sequence
`0 → CSum ⟶[CPhi] CSum ⟶[CPi] CColim → 0`. -/
private def cSig (m : ℤ) (n : ℕ) : CBasis n m → Σ k : ℕ, CBasis k m := fun b => ⟨n, b⟩

private lemma cSig_sum_single (m : ℤ) (n : ℕ) (z : CBasis n m →₀ ZMod 2) :
    (z.sum fun q c => c • Finsupp.single (cSig m n q) (1 : ZMod 2)) = z.mapDomain (cSig m n) := by
  refine Finsupp.induction z (by simp) fun q c s _ _ ih => ?_
  rw [f2_sum_add, ih, Finsupp.mapDomain_add, f2_sum_single, Finsupp.mapDomain_single,
    Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma cSig_mapDomain_f2Sum {m₁ m₂ : ℤ} (n : ℕ) (z : CBasis n m₁ →₀ ZMod 2)
    (f : CBasis n m₁ → (CBasis n m₂ →₀ ZMod 2)) :
    (z.sum fun q c => c • (f q).mapDomain (cSig m₂ n)) =
      (z.sum fun q c => c • f q).mapDomain (cSig m₂ n) := by
  refine Finsupp.induction z (by simp) fun q c s _ _ ih => ?_
  rw [f2_sum_add, f2_sum_add, ih, Finsupp.mapDomain_add, f2_sum_single, f2_sum_single]
  rcases zmod2_cases c with rfl | rfl <;> simp

private def cSumSpec (m : ℤ) : SqZeroSpec (F2Space.{u} (Σ n : ℕ, CBasis n m)) where
  two_zero := f2_two_zero
  act k := f2Lift.{u} fun p => (cActBaseN p.1 m k p.2).mapDomain (cSig m p.1)
  comm i j x := by
    rw [f2Lift_comp, f2Lift_comp]
    refine f2Lift_eq.{u} (fun p => ?_) x
    rw [f2_sum_mapDomain, f2_sum_mapDomain]
    change (cActBaseN p.1 m j p.2).sum (fun q c => c • (cActBaseN p.1 m i q).mapDomain (cSig m p.1)) =
      (cActBaseN p.1 m i p.2).sum (fun q c => c • (cActBaseN p.1 m j q).mapDomain (cSig m p.1))
    rw [cSig_mapDomain_f2Sum, cSig_mapDomain_f2Sum]
    have hc := congrArg ULift.down
      ((cSpecN.{u} p.1 m).comm i j ⟨Finsupp.single p.2 1⟩)
    simp only [cSpecN, f2Lift_down, f2_sum_single, one_smul] at hc
    exact congrArg (Finsupp.mapDomain (cSig m p.1)) hc
  sq_zero i x := by
    rw [f2Lift_comp]
    apply ULift.ext; simp only [f2Lift_down]
    refine finsupp_sum_eq_zero x.down _ fun p _ => ?_
    rw [f2_sum_mapDomain]
    change x.down p • ((cActBaseN p.1 m i p.2).sum
      fun q c => c • (cActBaseN p.1 m i q).mapDomain (cSig m p.1)) = 0
    rw [cSig_mapDomain_f2Sum]
    have hsq := congrArg ULift.down
      ((cSpecN.{u} p.1 m).sq_zero i ⟨Finsupp.single p.2 1⟩)
    simp only [cSpecN, f2Lift_down, f2_sum_single, one_smul] at hsq
    change x.down p • ((cActBaseN p.1 m i p.2).sum fun q c => c • cActBaseN p.1 m i q).mapDomain
      (cSig m p.1) = 0
    rw [hsq]; exact smul_eq_zero_of_right _ (Finsupp.mapDomain_zero)

private lemma cDiffBaseN_act (n : ℕ) (m : ℤ) (k : ℕ) (b : CBasis n m) :
    ((cActBaseN n m k b).sum fun q c => c • cDiffBaseN n m q) =
      ((cDiffBaseN n m b).sum fun q c => c • cActBaseN n (m + 1) k q) := by
  apply cInc_injective
  let w : F2Space.{0} (CBasis n m) := ⟨Finsupp.single b 1⟩
  have hL : cInc (f2Lift.{0} (cDiffBaseN n m) (f2Lift.{0} (cActBaseN n m k) w)).down =
      cInc (f2Lift.{0} (cActBaseN n (m + 1) k) (f2Lift.{0} (cDiffBaseN n m) w)).down := by
    dsimp only [cDiffBaseN, cActBaseN]
    rw [cInc_f2Lift, cInc_f2Lift, cInc_f2Lift, cInc_f2Lift]
    let w' : F2Space.{0} (CColimBasis m) := ⟨cInc w.down⟩
    change (f2Lift.{0} cDiffBase (f2Lift.{0} (cActBase k) w')).down =
      (f2Lift.{0} (cActBase k) (f2Lift.{0} cDiffBase w')).down
    rw [f2Lift_comp, f2Lift_comp]
    exact congrArg ULift.down (f2Lift_eq.{0} (cDiff_act k) w')
  have h1 : (f2Lift.{0} (cActBaseN n m k) w).down = cActBaseN n m k b := by
    simp only [w, f2Lift_down, f2_sum_single, one_smul]
  have h2 : (f2Lift.{0} (cDiffBaseN n m) w).down = cDiffBaseN n m b := by
    simp only [w, f2Lift_down, f2_sum_single, one_smul]
  simpa only [f2Lift_down, h1, h2] using hL

private def cSumDiff (m : ℤ) :
    objOfSpec (cSumSpec.{u} m) ⟶ objOfSpec (cSumSpec.{u} (m + 1)) :=
  homOfSpec (cSumSpec m) (cSumSpec (m + 1))
    (f2Lift.{u} fun p => (cDiffBaseN p.1 m p.2).mapDomain (cSig (m + 1) p.1))
    fun k x => by
      dsimp only [cSumSpec]; rw [f2Lift_comp, f2Lift_comp]
      refine f2Lift_eq.{u} (fun p => ?_) x
      rw [f2_sum_mapDomain, f2_sum_mapDomain]
      change ((cActBaseN p.1 m k p.2).sum
          fun q c => c • (cDiffBaseN p.1 m q).mapDomain (cSig (m + 1) p.1)) =
        ((cDiffBaseN p.1 m p.2).sum
          fun q c => c • (cActBaseN p.1 (m + 1) k q).mapDomain (cSig (m + 1) p.1))
      rw [cSig_mapDomain_f2Sum, cSig_mapDomain_f2Sum]
      rw [cDiffBaseN_act p.1 m k p.2]

private def CSum : CochainComplex A₀.{u} ℤ :=
  mkCochain (fun m => objOfSpec (cSumSpec.{u} m)) cSumDiff fun m => by
    ext x
    let w : F2Space.{u} (Σ n : ℕ, CBasis n m) := x
    change f2Lift.{u} (fun p => (cDiffBaseN p.1 (m + 1) p.2).mapDomain (cSig (m + 1 + 1) p.1))
      (f2Lift.{u} (fun p => (cDiffBaseN p.1 m p.2).mapDomain (cSig (m + 1) p.1)) w) = 0
    rw [f2Lift_comp]
    apply ULift.ext; simp only [f2Lift_down]
    refine finsupp_sum_eq_zero w.down _ fun p _ => ?_
    rw [f2_sum_mapDomain]
    change w.down p • ((cDiffBaseN p.1 m p.2).sum
      fun q c => c • (cDiffBaseN p.1 (m + 1) q).mapDomain (cSig (m + 1 + 1) p.1)) = 0
    rw [cSig_mapDomain_f2Sum]
    have hc : ((cDiffBaseN p.1 m p.2).sum fun q c => c • cDiffBaseN p.1 (m + 1) q) = 0 := by
      have h1 : ((CComplex.{u} p.1).d (m + 1) (m + 1 + 1)
          ((CComplex.{u} p.1).d m (m + 1) ⟨Finsupp.single p.2 1⟩)).down = 0 := by
        change (((CComplex.{u} p.1).d m (m + 1) ≫
          (CComplex.{u} p.1).d (m + 1) (m + 1 + 1)) ⟨Finsupp.single p.2 1⟩).down = 0
        rw [HomologicalComplex.d_comp_d]; rfl
      have hd1 : (CComplex.{u} p.1).d m (m + 1) = cDiffN.{u} p.1 m := mkCochain_d _ _ _ m
      have hd2 : (CComplex.{u} p.1).d (m + 1) (m + 1 + 1) = cDiffN.{u} p.1 (m + 1) :=
        mkCochain_d _ _ _ (m + 1)
      rw [hd1, hd2] at h1
      change (f2Lift.{u} (cDiffBaseN p.1 (m + 1))
        (f2Lift.{u} (cDiffBaseN p.1 m) ⟨Finsupp.single p.2 1⟩)).down = 0 at h1
      simpa [f2Lift_down, f2_sum_single] using h1
    rw [hc, Finsupp.mapDomain_zero, smul_zero]

private def CIota (n : ℕ) : CComplex.{u} n ⟶ CSum.{u} :=
  mkCochainHom
    (fun m => homOfSpec (cSpecN n m) (cSumSpec m)
      (f2Lift.{u} fun b => Finsupp.single (cSig m n b) 1) fun k x => by
        dsimp only [cSpecN, cSumSpec]; rw [f2Lift_comp, f2Lift_comp]
        refine f2Lift_eq.{u} (fun b => ?_) x
        rw [f2_sum_single, one_smul]; exact cSig_sum_single m n _)
    (fun m => by
      ext x
      have hd1 : (CComplex.{u} n).d m (m + 1) = cDiffN.{u} n m := mkCochain_d _ _ _ m
      have hd2 : CSum.{u}.d m (m + 1) = cSumDiff.{u} m := mkCochain_d _ _ _ m
      rw [hd1, hd2]
      let w : F2Space.{u} (CBasis n m) := x
      change f2Lift.{u} (fun b => Finsupp.single (cSig (m + 1) n b) 1)
          (f2Lift.{u} (cDiffBaseN n m) w) =
        f2Lift.{u} (fun p => (cDiffBaseN p.1 m p.2).mapDomain (cSig (m + 1) p.1))
          (f2Lift.{u} (fun b => Finsupp.single (cSig m n b) 1) w)
      rw [f2Lift_comp, f2Lift_comp]
      refine f2Lift_eq.{u} (fun b => ?_) w
      rw [f2_sum_single, one_smul]; exact cSig_sum_single (m + 1) n _)

private def cMk (n : ℕ) (m : ℤ) (t : CBasis n m →₀ ZMod 2) : (CComplex.{u} n).X m := ⟨t⟩
private lemma cMk_zero (n : ℕ) (m : ℤ) : cMk.{u} n m 0 = 0 := rfl
private lemma cMk_add (n : ℕ) (m : ℤ) (a b : CBasis n m →₀ ZMod 2) :
    cMk.{u} n m (a + b) = cMk.{u} n m a + cMk.{u} n m b := rfl
private def cDn {n : ℕ} {m : ℤ} (x : (CComplex.{u} n).X m) : CBasis n m →₀ ZMod 2 := x.down
private lemma cDn_add {n : ℕ} {m : ℤ} (x y : (CComplex.{u} n).X m) :
    cDn (x + y) = cDn x + cDn y := rfl

private def cSumMk (m : ℤ) (t : (Σ n, CBasis n m) →₀ ZMod 2) : CSum.{u}.X m := ⟨t⟩
private lemma cSumMk_zero (m : ℤ) : cSumMk.{u} m 0 = 0 := rfl
private lemma cSumMk_add (m : ℤ) (a b : (Σ n, CBasis n m) →₀ ZMod 2) :
    cSumMk.{u} m (a + b) = cSumMk.{u} m a + cSumMk.{u} m b := rfl
private def cSumDn {m : ℤ} (x : CSum.{u}.X m) : (Σ n, CBasis n m) →₀ ZMod 2 := x.down
private lemma cSumDn_add {m : ℤ} (x y : CSum.{u}.X m) :
    cSumDn (x + y) = cSumDn x + cSumDn y := rfl

private def cColimMk (m : ℤ) (t : CColimBasis m →₀ ZMod 2) : CColim.{u}.X m := ⟨t⟩
private lemma cColimMk_zero (m : ℤ) : cColimMk.{u} m 0 = 0 := rfl
private lemma cColimMk_add (m : ℤ) (a b : CColimBasis m →₀ ZMod 2) :
    cColimMk.{u} m (a + b) = cColimMk.{u} m a + cColimMk.{u} m b := rfl
private def cColimDn {m : ℤ} (x : CColim.{u}.X m) : CColimBasis m →₀ ZMod 2 := x.down
private lemma cColimDn_add {m : ℤ} (x y : CColim.{u}.X m) :
    cColimDn (x + y) = cColimDn x + cColimDn y := rfl

private lemma f2_ite_sum_single {α : Type} {M : Type u} [AddCommMonoid M]
    (a : α) (b : ZMod 2) (ψ : α → M) :
    ((Finsupp.single a b).sum fun x c => if c = 0 then (0 : M) else ψ x) =
      if b = 0 then (0 : M) else ψ a :=
  @Finsupp.sum_single_index α (ZMod 2) M _ _ a b
    (fun x c => if c = 0 then (0 : M) else ψ x) (if_pos rfl)

private lemma f2_ite_sum_add {α : Type} {M : Type u} [AddCommGroup M]
    (hz : ∀ v : M, v + v = 0) (s₁ s₂ : α →₀ ZMod 2) (ψ : α → M) :
    ((s₁ + s₂).sum fun a c => if c = 0 then (0 : M) else ψ a) =
      (s₁.sum fun a c => if c = 0 then (0 : M) else ψ a) +
      (s₂.sum fun a c => if c = 0 then (0 : M) else ψ a) :=
  @Finsupp.sum_add_index' α (ZMod 2) M _ _ s₁ s₂
    (fun a c => if c = 0 then (0 : M) else ψ a)
    (fun _ => if_pos rfl) (fun a c₁ c₂ => zmod2_smul_add hz c₁ c₂ (ψ a))

private lemma f2_ite_sum_sum {α β : Type} {M : Type u} [AddCommGroup M]
    (hz : ∀ v : M, v + v = 0) (s : α →₀ ZMod 2) (f : α → ZMod 2 → β →₀ ZMod 2) (ψ : β → M) :
    ((s.sum f).sum fun b c => if c = 0 then (0 : M) else ψ b) =
      s.sum fun a c => (f a c).sum fun b d => if d = 0 then (0 : M) else ψ b :=
  @Finsupp.sum_sum_index α β (ZMod 2) (ZMod 2) M _ _ _ s f
    (fun b c => if c = 0 then (0 : M) else ψ b)
    (fun _ => if_pos rfl) (fun b c₁ c₂ => zmod2_smul_add hz c₁ c₂ (ψ b))

private lemma f2_ite_sum_mapDomain {α β : Type} {M : Type u} [AddCommGroup M]
    (hz : ∀ v : M, v + v = 0) (s : α →₀ ZMod 2) (e : α → β) (ψ : β → M) :
    ((s.mapDomain e).sum fun b c => if c = 0 then (0 : M) else ψ b) =
      s.sum fun a c => if c = 0 then (0 : M) else ψ (e a) :=
  @Finsupp.sum_mapDomain_index α β (ZMod 2) M _ _ e s
    (fun b c => if c = 0 then (0 : M) else ψ b)
    (fun _ => if_pos rfl) (fun b c₁ c₂ => zmod2_smul_add hz c₁ c₂ (ψ b))

private lemma cComp_sum {C : CochainComplex A₀.{u} ℤ}
    (g : ∀ n : ℕ, CComplex.{u} n ⟶ C) (n : ℕ) (m : ℤ) (y : (CComplex.{u} n).X m) :
    (g n).f m y = (cDn y).sum fun b c =>
      if c = 0 then (0 : C.X m) else (g n).f m (cMk.{u} n m (Finsupp.single b 1)) := by
  have : ∀ t : CBasis n m →₀ ZMod 2,
      (g n).f m (cMk.{u} n m t) = t.sum fun b c =>
        if c = 0 then (0 : C.X m) else (g n).f m (cMk.{u} n m (Finsupp.single b 1)) := by
    intro t
    refine Finsupp.induction t (by rw [cMk_zero, map_zero, Finsupp.sum_zero_index])
      fun b c s _ _ ih => ?_
    rw [cMk_add, map_add, ih, f2_ite_sum_add ringR_smul_self]
    congr 1
    rcases zmod2_cases c with rfl | rfl
    · rw [Finsupp.single_zero, cMk_zero, map_zero, Finsupp.sum_zero_index]
    · rw [f2_ite_sum_single, if_neg one_ne_zero]
  exact this (cDn y)

private lemma cSumMap_smul {C : CochainComplex A₀.{u} ℤ}
    (g : ∀ n : ℕ, CComplex.{u} n ⟶ C) (m : ℤ) (r : RingR.{u})
    (x : F2Space.{u} (Σ n, CBasis n m)) :
    ((specSmul (cSumSpec.{u} m) r.down x).down.sum fun p c =>
      if c = 0 then (0 : C.X m) else (g p.1).f m ⟨Finsupp.single p.2 1⟩) =
    r • (x.down.sum fun p c =>
      if c = 0 then (0 : C.X m) else (g p.1).f m ⟨Finsupp.single p.2 1⟩) := by
        have hcomp := cComp_sum.{u} g
        have hact : ∀ (k : ℕ) (z : F2Space.{u} (Σ n, CBasis n m)),
            (((cSumSpec.{u} m).act k z).down.sum fun p c =>
              if c = 0 then (0 : C.X m) else (g p.1).f m ⟨Finsupp.single p.2 1⟩) =
            eps.{u} k • (z.down.sum fun p c =>
              if c = 0 then 0 else (g p.1).f m ⟨Finsupp.single p.2 1⟩) := by
          intro k z
          have hrhs : eps.{u} k • (z.down.sum fun p c =>
              if c = 0 then (0 : C.X m) else (g p.1).f m ⟨Finsupp.single p.2 1⟩) =
              z.down.sum fun p c => eps.{u} k • if c = 0 then (0 : C.X m)
                else (g p.1).f m ⟨Finsupp.single p.2 1⟩ := by
            simp only [Finsupp.sum, Finset.smul_sum]
          rw [hrhs]
          let ψ : (Σ n, CBasis n m) → C.X m := fun p =>
            (g p.1).f m (cMk.{u} p.1 m (Finsupp.single p.2 1))
          change ((z.down.sum fun p c => c • (cActBaseN p.1 m k p.2).mapDomain (cSig m p.1)).sum
              fun p c => if c = 0 then (0 : C.X m) else ψ p) =
            z.down.sum fun p c => eps.{u} k • if c = 0 then (0 : C.X m) else ψ p
          rw [f2_ite_sum_sum ringR_smul_self]
          refine Finsupp.sum_congr fun p _ => ?_
          rcases zmod2_cases (z.down p) with h | h <;> rw [h]
          · simp
          · simp only [one_smul, one_ne_zero, if_false]
            have hgm := ((g p.1).f m).hom.map_smul (eps.{u} k) (cMk.{u} p.1 m (Finsupp.single p.2 1))
            dsimp only [ψ]
            rw [← hgm, hcomp p.1 m]
            rw [f2_ite_sum_mapDomain ringR_smul_self]
            have heps : cDn (eps.{u} k • cMk.{u} p.1 m (Finsupp.single p.2 1)) =
                cActBaseN p.1 m k p.2 := by
              have h1 : cDn (eps.{u} k • cMk.{u} p.1 m (Finsupp.single p.2 1)) =
                  ((cSpecN.{u} p.1 m).act k ⟨Finsupp.single p.2 1⟩).down :=
                congrArg ULift.down
                  (objOfSpec_eps_smul (cSpecN.{u} p.1 m) k ⟨Finsupp.single p.2 1⟩)
              exact h1.trans (by simp [cSpecN, f2Lift_down])
            rw [heps]; rfl
        let ψg : (Σ n, CBasis n m) → C.X m := fun p =>
          (g p.1).f m (cMk.{u} p.1 m (Finsupp.single p.2 1))
        have hact' : ∀ (k : ℕ) (z : F2Space.{u} (Σ n, CBasis n m)),
            (((cSumSpec.{u} m).act k z).down.sum fun p c =>
              if c = 0 then (0 : C.X m) else ψg p) =
            eps.{u} k • (z.down.sum fun p c => if c = 0 then (0 : C.X m) else ψg p) := hact
        have hlist : ∀ (l : List ℕ) (z : F2Space.{u} (Σ n, CBasis n m)),
            ((actList (cSumSpec.{u} m) l z).down.sum fun p c =>
              if c = 0 then (0 : C.X m) else ψg p) =
            l.foldr (fun k w => eps.{u} k • w)
              (z.down.sum fun p c => if c = 0 then (0 : C.X m) else ψg p) := by
          intro l; induction l with
          | nil => intro z; rfl
          | cons k l ih =>
            intro z
            change (((cSumSpec.{u} m).act k (actList (cSumSpec.{u} m) l z)).down.sum fun p c =>
              if c = 0 then (0 : C.X m) else ψg p) =
              eps.{u} k • l.foldr (fun k w => eps.{u} k • w)
                (z.down.sum fun p c => if c = 0 then (0 : C.X m) else ψg p)
            rw [hact', ih]
        have hmono : ∀ (I : Finset ℕ) (z : F2Space.{u} (Σ n, CBasis n m)),
            ((actFinset (cSumSpec.{u} m) I z).down.sum fun p c =>
              if c = 0 then (0 : C.X m) else ψg p) =
            monoR.{u} I • (z.down.sum fun p c => if c = 0 then (0 : C.X m) else ψg p) := by
          intro I z
          unfold actFinset
          rw [hlist]
          have hfold : ∀ (l : List ℕ), l.Nodup → ∀ (w : C.X m),
              l.foldr (fun k u => eps.{u} k • u) w = monoR.{u} l.toFinset • w := by
            intro l; induction l with
            | nil => intro _ w; simp [monoR_empty]
            | cons k l ih =>
              intro hnd w
              rw [List.nodup_cons] at hnd
              simp only [List.foldr_cons, ih hnd.2, List.toFinset_cons, ← mul_smul]
              rw [eps_mul_monoR, if_neg (by simpa using hnd.1)]
          rw [hfold _ (Finset.sort_nodup _ _)]
          congr 2; ext k; simp
        change ((specSmul (cSumSpec.{u} m) r.down x).down.sum fun p c =>
          if c = 0 then (0 : C.X m) else ψg p) =
          r • (x.down.sum fun p c => if c = 0 then (0 : C.X m) else ψg p)
        unfold specSmul
        have hdown : (r.down.sum fun I a => if a = 0 then (0 : F2Space.{u} (Σ n, CBasis n m))
            else actFinset (cSumSpec.{u} m) I x).down =
            r.down.sum fun I a => if a = 0 then (0 : (Σ n, CBasis n m) →₀ ZMod 2)
              else (actFinset (cSumSpec.{u} m) I x).down := by
          refine Finsupp.induction r.down rfl fun I a s _ _ ih => ?_
          rw [f2_ite_sum_add f2_two_zero,
            f2_ite_sum_add.{0} (fun v => by ext p; exact zmod2_add_self _),
            f2_ite_sum_single, f2_ite_sum_single]
          change (if a = 0 then (0 : F2Space.{u} (Σ n, CBasis n m))
              else actFinset (cSumSpec.{u} m) I x).down + _ = _
          rw [ih]; by_cases ha0 : a = 0 <;> simp [ha0]
        rw [hdown, f2_ite_sum_sum ringR_smul_self]
        have hr_eq : r = r.down.sum fun I a => if a = 0 then (0 : RingR.{u}) else monoR.{u} I := by
          apply RingR.ext
          refine Finsupp.induction r.down (by simp) fun I a s _ _ ih => ?_
          rw [f2_ite_sum_add ringR_add_self, f2_ite_sum_single, ringR_add_down, ← ih]
          congr 1
          rcases zmod2_cases a with rfl | rfl <;> simp [monoR]
        conv_rhs => rw [hr_eq]
        have hsum_smul : ∀ (t : R₀) (w : C.X m),
            (t.sum fun I a => if a = 0 then (0 : RingR.{u}) else monoR.{u} I) • w =
            t.sum fun I a => if a = 0 then (0 : C.X m) else monoR.{u} I • w := by
          intro t w
          refine Finsupp.induction t (by rw [Finsupp.sum_zero_index, Finsupp.sum_zero_index, zero_smul])
            fun I a s _ _ ih => ?_
          rw [f2_ite_sum_add ringR_add_self, f2_ite_sum_single, add_smul, ih,
            f2_ite_sum_add ringR_smul_self, f2_ite_sum_single]
          congr 1; split_ifs <;> simp
        rw [hsum_smul]
        refine Finsupp.sum_congr fun I _ => ?_
        split_ifs
        · simp
        · exact hmono I x

private def cSumMap {C : CochainComplex A₀.{u} ℤ}
    (g : ∀ n : ℕ, CComplex.{u} n ⟶ C)
    (m : ℤ) : (CSum.{u}).X m ⟶ C.X m :=
  letI : Module RingR.{u} (F2Space.{u} (Σ n, CBasis n m)) := specMod (cSumSpec m)
  ModuleCat.ofHom
    { toFun := fun x => x.down.sum fun p c =>
        if c = 0 then 0 else (g p.1).f m ⟨Finsupp.single p.2 1⟩
      map_add' := fun _ _ =>
        Finsupp.sum_add_index' (fun _ => if_pos rfl)
          (fun _ a b => zmod2_smul_add ringR_smul_self a b _)
      map_smul' := fun r x => cSumMap_smul g m r x }

private def cSumDesc {C : CochainComplex A₀.{u} ℤ}
    (g : ∀ n : ℕ, CComplex.{u} n ⟶ C) : CSum.{u} ⟶ C :=
  mkCochainHom (cSumMap g) fun m => by
    ext x
    have hd : CSum.{u}.d m (m + 1) = cSumDiff.{u} m := mkCochain_d _ _ _ m
    rw [hd]
    let xw : F2Space.{u} (Σ n, CBasis n m) := x
    let ψ₁ : (Σ n, CBasis n (m + 1)) → C.X (m + 1) := fun q =>
      (g q.1).f (m + 1) (cMk.{u} q.1 (m + 1) (Finsupp.single q.2 1))
    let ψ₀ : (Σ n, CBasis n m) → C.X m := fun p =>
      (g p.1).f m (cMk.{u} p.1 m (Finsupp.single p.2 1))
    change ((xw.down.sum fun p c => c • (cDiffBaseN p.1 m p.2).mapDomain (cSig (m + 1) p.1)).sum
        fun q c => if c = 0 then (0 : C.X (m + 1)) else ψ₁ q) =
      (C.d m (m + 1)) (xw.down.sum fun p c => if c = 0 then (0 : C.X m) else ψ₀ p)
    rw [map_finsuppSum, f2_ite_sum_sum ringR_smul_self]
    refine Finsupp.sum_congr fun p _ => ?_
    rcases zmod2_cases (xw.down p) with h | h <;> rw [h]
    · simp
    · simp only [one_smul, one_ne_zero, if_false]
      rw [f2_ite_sum_mapDomain ringR_smul_self]
      have hcomm : (g p.1).f (m + 1) ((CComplex.{u} p.1).d m (m + 1)
            (cMk.{u} p.1 m (Finsupp.single p.2 1))) =
          C.d m (m + 1) (ψ₀ p) :=
        (ConcreteCategory.congr_hom ((g p.1).comm m (m + 1)) (cMk.{u} p.1 m (Finsupp.single p.2 1))).symm
      rw [← hcomm, cComp_sum.{u} g p.1 (m + 1)]
      have hdd : cDn ((CComplex.{u} p.1).d m (m + 1) (cMk.{u} p.1 m (Finsupp.single p.2 1))) =
          cDiffBaseN p.1 m p.2 := by
        have hd' : (CComplex.{u} p.1).d m (m + 1) = cDiffN.{u} p.1 m := mkCochain_d _ _ _ m
        rw [hd']
        change (f2Lift.{u} (cDiffBaseN p.1 m) ⟨Finsupp.single p.2 1⟩).down = _
        simp [f2Lift_down]
      rw [hdd]; rfl

private lemma CIota_cSumDesc {C : CochainComplex A₀.{u} ℤ}
    (g : ∀ n : ℕ, CComplex.{u} n ⟶ C) (n : ℕ) : CIota.{u} n ≫ cSumDesc g = g n := by
  apply HomologicalComplex.Hom.ext; funext m; ext x
  let ψ : (Σ k, CBasis k m) → C.X m := fun p =>
    (g p.1).f m (cMk.{u} p.1 m (Finsupp.single p.2 1))
  change (((cDn x).sum fun b c => c • Finsupp.single (cSig m n b) (1 : ZMod 2)).sum
      fun p c => if c = 0 then (0 : C.X m) else ψ p) = (g n).f m x
  rw [f2_ite_sum_sum ringR_smul_self, cComp_sum.{u} g n m x]
  refine Finsupp.sum_congr fun b _ => ?_
  rcases zmod2_cases (cDn x b) with h | h <;> rw [h] <;> simp [ψ, cSig]

private def CPhi : CSum.{u} ⟶ CSum.{u} :=
  cSumDesc fun n => CIota.{u} n + Cf.{u} n ≫ CIota.{u} (n + 1)

private def CPi : CSum.{u} ⟶ CColim.{u} :=
  cSumDesc fun n => CtoColim.{u} n

private lemma CPhi_comp_CPi : CPhi.{u} ≫ CPi.{u} = 0 := by
  have hstep : ∀ n, Cf.{u} n ≫ CtoColim.{u} (n + 1) = CtoColim.{u} n := by
    intro n; apply HomologicalComplex.Hom.ext; funext m; ext x
    let w : F2Space.{u} (CBasis n m) := x
    change f2Lift.{u} (fun b : CBasis (n + 1) m => Finsupp.single b.1 1)
      (f2Lift.{u} (fun b : CBasis n m => Finsupp.single (cStepLevel b) 1) w) =
      f2Lift.{u} (fun b : CBasis n m => Finsupp.single b.1 1) w
    rw [f2Lift_comp]
    refine f2Lift_eq.{u} (fun b => ?_) w
    simp [cStepLevel]
  apply HomologicalComplex.Hom.ext; funext m; ext x
  change CPi.{u}.f m (CPhi.{u}.f m x) = 0
  have hsingle : ∀ p : Σ n, CBasis n m,
      CPi.f m (CPhi.f m ⟨Finsupp.single p 1⟩) = 0 := by
    rintro ⟨n, b⟩
    have h1 : (⟨Finsupp.single ⟨n, b⟩ 1⟩ : CSum.{u}.X m) =
        (CIota.{u} n).f m ⟨Finsupp.single b 1⟩ := by
      apply ULift.ext; change _ = (f2Lift.{u} (fun q => Finsupp.single (cSig m n q) 1) ⟨Finsupp.single b 1⟩).down
      simp [f2Lift_down, cSig]
    rw [h1]
    change ((CIota.{u} n ≫ CPhi.{u} ≫ CPi.{u}).f m) ⟨Finsupp.single b 1⟩ = 0
    have h2 : CIota.{u} n ≫ CPhi.{u} ≫ CPi.{u} = 0 := by
      rw [← Category.assoc, CPhi, CIota_cSumDesc, Preadditive.add_comp, Category.assoc,
        CPi, CIota_cSumDesc, CIota_cSumDesc, hstep,
        show CtoColim.{u} n + CtoColim.{u} n = 0 from by
          apply HomologicalComplex.Hom.ext; funext k; ext y; exact ringR_smul_self _]
    rw [h2]; rfl
  change CPi.{u}.f m (CPhi.{u}.f m (cSumMk.{u} m (cSumDn x))) = 0
  refine Finsupp.induction (cSumDn x) (by rw [cSumMk_zero, map_zero, map_zero])
    fun p c s _ _ ih => ?_
  rw [cSumMk_add, map_add, map_add, ih, add_zero]
  rcases zmod2_cases c with rfl | rfl
  · rw [Finsupp.single_zero, cSumMk_zero, map_zero, map_zero]
  · exact hsingle p

private lemma cPhi_apply {m : ℤ} (x : CSum.{u}.X m) :
    (CPhi.{u}.f m x).down = x.down.sum fun p c =>
      Finsupp.single p c + Finsupp.single ⟨p.1 + 1, cStepLevel p.2⟩ c := by
  let ψ : (Σ n, CBasis n m) → CSum.{u}.X m := fun p =>
    (CIota.{u} p.1 + Cf.{u} p.1 ≫ CIota.{u} (p.1 + 1)).f m (cMk.{u} p.1 m (Finsupp.single p.2 1))
  change cSumDn ((cSumDn x).sum fun p c => if c = 0 then (0 : CSum.{u}.X m) else ψ p) =
    (cSumDn x).sum fun p c => Finsupp.single p c + Finsupp.single ⟨p.1 + 1, cStepLevel p.2⟩ c
  refine Finsupp.induction (cSumDn x)
    (by rw [Finsupp.sum_zero_index, Finsupp.sum_zero_index]; rfl) fun p c s _ _ ih => ?_
  rw [f2_ite_sum_add ringR_smul_self,
    Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ a b => by simp [Finsupp.single_add]; abel),
    cSumDn_add, ih]
  congr 1
  rcases zmod2_cases c with rfl | rfl
  · simp only [Finsupp.single_zero, Finsupp.sum_zero_index]; rfl
  · rcases p with ⟨n, b⟩
    rw [f2_ite_sum_single, Finsupp.sum_single_index (by simp)]
    dsimp only [ψ]
    simp only [one_ne_zero, if_false]
    change (f2Lift.{u} (fun q => Finsupp.single (cSig m n q) 1) ⟨Finsupp.single b 1⟩).down +
      (f2Lift.{u} (fun q => Finsupp.single (cSig m (n + 1) q) 1)
        (f2Lift.{u} (fun q => Finsupp.single (cStepLevel q) 1) ⟨Finsupp.single b 1⟩)).down = _
    simp [f2Lift_down, cSig]

private lemma cPi_apply {m : ℤ} (x : CSum.{u}.X m) :
    (CPi.{u}.f m x).down = x.down.sum fun p c => Finsupp.single p.2.1 c := by
  let ψ : (Σ n, CBasis n m) → CColim.{u}.X m := fun p =>
    (CtoColim.{u} p.1).f m (cMk.{u} p.1 m (Finsupp.single p.2 1))
  change cColimDn ((cSumDn x).sum fun p c => if c = 0 then (0 : CColim.{u}.X m) else ψ p) =
    (cSumDn x).sum fun p c => Finsupp.single p.2.1 c
  refine Finsupp.induction (cSumDn x)
    (by rw [Finsupp.sum_zero_index, Finsupp.sum_zero_index]; rfl) fun p c s _ _ ih => ?_
  rw [f2_ite_sum_add ringR_smul_self,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
    cColimDn_add, ih]
  congr 1
  rcases zmod2_cases c with rfl | rfl
  · simp only [Finsupp.single_zero, Finsupp.sum_zero_index]; rfl
  · rw [f2_ite_sum_single, Finsupp.sum_single_index (by simp)]
    dsimp only [ψ]
    simp only [one_ne_zero, if_false]
    change (f2Lift.{u} (fun q : CBasis p.1 m => Finsupp.single q.1 1) ⟨Finsupp.single p.2 1⟩).down = _
    simp [f2Lift_down]

private def cMinLevel {m : ℤ} (b : CColimBasis m) : ℕ :=
  (b.deg.support ∪ b.nbit).sup (fun k => k + 1)

private lemma cMinLevel_spec {m : ℤ} (b : CColimBasis m) : cInLevel (cMinLevel b) b :=
  ⟨fun k hk => Nat.lt_of_lt_of_le (Nat.lt_succ_self k) <| Finset.le_sup (f := fun j => j + 1)
      (Finset.mem_union_left _ hk),
   fun k hk => Nat.lt_of_lt_of_le (Nat.lt_succ_self k) <| Finset.le_sup (f := fun j => j + 1)
      (Finset.mem_union_right _ hk)⟩

private lemma cMinLevel_le {m : ℤ} {n : ℕ} (b : CBasis n m) : cMinLevel b.1 ≤ n := by
  refine Finset.sup_le fun k hk => ?_
  rcases Finset.mem_union.mp hk with h | h
  · exact b.2.1 k h
  · exact b.2.2 k h

private def cChain {m : ℤ} (b : CColimBasis m) : ∀ n : ℕ, cMinLevel b ≤ n →
    (Σ k : ℕ, CBasis k m) →₀ ZMod 2
  | 0, _ => 0
  | n + 1, _ =>
    if h : cMinLevel b ≤ n then
      have hlev : cInLevel n b :=
        ⟨fun k hk => lt_of_lt_of_le ((cMinLevel_spec b).1 k hk) h,
         fun k hk => lt_of_lt_of_le ((cMinLevel_spec b).2 k hk) h⟩
      Finsupp.single ⟨n, ⟨b, hlev⟩⟩ 1 + cChain b n h
    else 0

private lemma cPhi_cChain {m : ℤ} (b : CBasis n m) :
    (CPhi.{u}.f m ⟨cChain b.1 n (cMinLevel_le b)⟩).down =
      Finsupp.single ⟨cMinLevel b.1, ⟨b.1, cMinLevel_spec b.1⟩⟩ 1 +
        Finsupp.single ⟨n, b⟩ 1 := by
  obtain ⟨b₀, hb₀⟩ := b
  have hmin : cMinLevel b₀ ≤ n := cMinLevel_le ⟨b₀, hb₀⟩
  induction n with
  | zero =>
    have h0 : cMinLevel b₀ = 0 := Nat.eq_zero_of_le_zero hmin
    simp only [cChain]; rw [cPhi_apply (x := ⟨0⟩), Finsupp.sum_zero_index]
    have heq : (⟨cMinLevel b₀, ⟨b₀, cMinLevel_spec b₀⟩⟩ : Σ k, CBasis k m) = ⟨0, ⟨b₀, hb₀⟩⟩ :=
      (by
        have haux : ∀ (k : ℕ) (hk : k = 0) (hl : cInLevel k b₀),
            (⟨k, ⟨b₀, hl⟩⟩ : Σ j, CBasis j m) = ⟨0, ⟨b₀, hb₀⟩⟩ := by
          intro _ hk _; subst hk; rfl
        exact haux _ h0 _)
    rw [heq]; ext p; simp [zmod2_add_self]
  | succ n ih =>
    by_cases h : cMinLevel b₀ ≤ n
    · have hlev : cInLevel n b₀ :=
        ⟨fun k hk => lt_of_lt_of_le ((cMinLevel_spec b₀).1 k hk) h,
         fun k hk => lt_of_lt_of_le ((cMinLevel_spec b₀).2 k hk) h⟩
      simp only [cChain, dif_pos h]
      let u₁ : CSum.{u}.X m := ⟨Finsupp.single ⟨n, ⟨b₀, hlev⟩⟩ 1⟩
      let u₂ : CSum.{u}.X m := ⟨cChain b₀ n h⟩
      have heq_u : (⟨Finsupp.single ⟨n, ⟨b₀, hlev⟩⟩ 1 + cChain b₀ n h⟩ : CSum.{u}.X m) =
          u₁ + u₂ := rfl
      have hadd : ULift.down (CPhi.{u}.f m (u₁ + u₂)) =
          ULift.down (CPhi.{u}.f m u₁) + ULift.down (CPhi.{u}.f m u₂) := by
        rw [map_add]; rfl
      rw [heq_u, hadd, ih hlev h, cPhi_apply (x := u₁)]
      change (Finsupp.single (⟨n, ⟨b₀, hlev⟩⟩ : Σ k, CBasis k m) (1 : ZMod 2)).sum _ + _ = _
      rw [Finsupp.sum_single_index (by simp)]
      have hstep_eq : (⟨n + 1, cStepLevel ⟨b₀, hlev⟩⟩ : Σ k, CBasis k m) =
          ⟨n + 1, ⟨b₀, hb₀⟩⟩ := rfl
      rw [hstep_eq]
      ext p
      simp only [Finsupp.add_apply]
      have h2 : ∀ a b c : ZMod 2, (a + b) + (c + a) = c + b := fun a b c => by
        rw [show (a + b) + (c + a) = (a + a) + (c + b) by ring, zmod2_add_self, zero_add]
      exact h2 _ _ _
    · have heq_n : cMinLevel b₀ = n + 1 := by omega
      simp only [cChain, dif_neg h]; rw [cPhi_apply (x := ⟨0⟩), Finsupp.sum_zero_index]
      have heq : (⟨cMinLevel b₀, ⟨b₀, cMinLevel_spec b₀⟩⟩ : Σ k, CBasis k m) =
          ⟨n + 1, ⟨b₀, hb₀⟩⟩ := (by
        have haux : ∀ (k : ℕ) (hk : k = n + 1) (hl : cInLevel k b₀),
            (⟨k, ⟨b₀, hl⟩⟩ : Σ j, CBasis j m) = ⟨n + 1, ⟨b₀, hb₀⟩⟩ := by
          intro _ hk _; subst hk; rfl
        exact haux _ heq_n _)
      rw [heq]; ext p; simp [zmod2_add_self]

private lemma telescope_shortExact :
    (ShortComplex.mk CPhi.{u} CPi.{u} CPhi_comp_CPi).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro m
  have hmono : Function.Injective (CPhi.{u}.f m) := by
    intro x y hxy
    have h0 : (CPhi.{u}.f m (x + y)).down = 0 := by
      rw [map_add, hxy]; exact congrArg ULift.down (ringR_smul_self (CPhi.{u}.f m y))
    suffices hd : (x + y).down = 0 by
      apply ULift.ext; ext p
      have : x.down p + y.down p = 0 := Finsupp.ext_iff.mp hd p
      rcases zmod2_cases (x.down p) with hx0 | hx1 <;>
        rcases zmod2_cases (y.down p) with hy0 | hy1 <;> simp_all
    let w := (x + y).down
    change (CPhi.{u}.f m ⟨w⟩).down = 0 at h0
    by_contra hw
    obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hw
    let N := w.support.sup Sigma.fst
    have hexN : ∃ p ∈ w.support, p.1 = N := by
      obtain ⟨p, hp, hge⟩ := Finset.exists_mem_eq_sup w.support ⟨p₀, hp₀⟩ Sigma.fst
      exact ⟨p, hp, hge.symm⟩
    rcases hexN with ⟨⟨n, b⟩, hnb, hN⟩; dsimp only at hN
    have hval : (CPhi.{u}.f m ⟨w⟩).down ⟨n + 1, cStepLevel b⟩ = w ⟨n, b⟩ := by
      rw [cPhi_apply (x := ⟨w⟩), Finsupp.sum, Finsupp.finsetSum_apply]
      rw [← Finset.add_sum_erase _ _ hnb]
      have hfirst : (Finsupp.single (⟨n, b⟩ : Σ k, CBasis k m) (w ⟨n, b⟩) +
          Finsupp.single (⟨n + 1, cStepLevel b⟩ : Σ k, CBasis k m) (w ⟨n, b⟩))
          ⟨n + 1, cStepLevel b⟩ = w ⟨n, b⟩ := by
        have hne : (⟨n + 1, cStepLevel b⟩ : Σ k, CBasis k m) ≠ ⟨n, b⟩ :=
          fun h => by have : n + 1 = n := congrArg Sigma.fst h; omega
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same, zero_add]
      rw [hfirst]
      suffices hrest : ∑ p ∈ w.support.erase ⟨n, b⟩,
          (Finsupp.single p (w p) +
            Finsupp.single (⟨p.1 + 1, cStepLevel p.2⟩ : Σ k, CBasis k m) (w p))
            ⟨n + 1, cStepLevel b⟩ = 0 by rw [hrest, add_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
      have hle : p.1 ≤ n := hN ▸ Finset.le_sup (f := Sigma.fst) hp_mem
      have hne1 : (⟨n + 1, cStepLevel b⟩ : Σ k, CBasis k m) ≠ p := fun h => by
        have : n + 1 = p.1 := congrArg Sigma.fst h; omega
      have hne2 : (⟨n + 1, cStepLevel b⟩ : Σ k, CBasis k m) ≠ ⟨p.1 + 1, cStepLevel p.2⟩ := by
        intro h
        rcases p with ⟨k, b'⟩
        have hk : k = n := by have := congrArg Sigma.fst h; dsimp at this; omega
        subst hk
        have hval : (cStepLevel b).1 = (cStepLevel b').1 :=
          congrArg (fun q : Σ j, CBasis j m => q.2.1) h
        exact hp_ne (Sigma.ext rfl (heq_of_eq (Subtype.ext hval.symm)))
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2, add_zero]
    rw [h0, Finsupp.zero_apply] at hval
    exact (Finsupp.mem_support_iff.mp hnb) hval.symm
  have hepi : Function.Surjective (CPi.{u}.f m) := by
    intro z
    refine ⟨⟨z.down.sum fun b c => Finsupp.single ⟨cMinLevel b, ⟨b, cMinLevel_spec b⟩⟩ c⟩, ?_⟩
    apply ULift.ext
    rw [cPi_apply (x := ⟨z.down.sum fun b c => Finsupp.single ⟨cMinLevel b, ⟨b, cMinLevel_spec b⟩⟩ c⟩), Finsupp.sum_sum_index (fun _ => by simp)
      (fun _ _ _ => Finsupp.single_add _ _ _)]
    simp
  have hexact : ∀ (x : CSum.{u}.X m), CPi.{u}.f m x = 0 → ∃ w : CSum.{u}.X m, CPhi.{u}.f m w = x := by
    intro x hx
    let y : (Σ k, CBasis k m) →₀ ZMod 2 :=
      x.down.sum fun p c => c • cChain p.2.1 p.1 (cMinLevel_le p.2)
    refine ⟨⟨y⟩, ULift.ext _ _ ?_⟩
    have hy : (CPhi.{u}.f m ⟨y⟩).down =
        (x.down.sum fun p c =>
          Finsupp.single ⟨cMinLevel p.2.1, ⟨p.2.1, cMinLevel_spec p.2.1⟩⟩ c) + x.down := by
      change cSumDn (CPhi.{u}.f m
        (cSumMk.{u} m ((cSumDn x).sum fun p c => c • cChain p.2.1 p.1 (cMinLevel_le p.2)))) =
        ((cSumDn x).sum fun p c =>
          Finsupp.single ⟨cMinLevel p.2.1, ⟨p.2.1, cMinLevel_spec p.2.1⟩⟩ c) + cSumDn x
      refine Finsupp.induction (cSumDn x) (by
        rw [Finsupp.sum_zero_index, Finsupp.sum_zero_index, zero_add, cSumMk_zero, map_zero]; rfl)
        fun p c s _ _ ih => ?_
      rw [f2_sum_add (fun q : Σ k, CBasis k m => cChain q.2.1 q.1 (cMinLevel_le q.2)),
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => Finsupp.single_add _ _ _),
        cSumMk_add, map_add, cSumDn_add, ih]
      rcases zmod2_cases c with rfl | rfl
      · simp only [Finsupp.single_zero, Finsupp.sum_zero_index, cSumMk_zero, map_zero, zero_add]
        exact zero_add _
      · rw [Finsupp.sum_single_index (by simp), one_smul, Finsupp.sum_single_index (by simp)]
        have hcc := cPhi_cChain.{u} (n := p.1) (m := m) p.2
        change cSumDn (CPhi.{u}.f m (cSumMk.{u} m (cChain p.2.1 p.1 (cMinLevel_le p.2)))) = _ at hcc
        rw [hcc]; abel
    rw [hy]
    suffices hmin0 : (x.down.sum fun p c =>
        Finsupp.single (⟨cMinLevel p.2.1, ⟨p.2.1, cMinLevel_spec p.2.1⟩⟩ : Σ k, CBasis k m) c) = 0 by
      rw [hmin0, zero_add]
    have hx0 : (x.down.sum fun p c => Finsupp.single p.2.1 c) = 0 := by
      rw [← cPi_apply, hx]; rfl
    let tx : (Σ j, CBasis j m) →₀ ZMod 2 := ULift.down x
    change (tx.sum fun p c =>
      Finsupp.single (⟨cMinLevel p.2.1, ⟨p.2.1, cMinLevel_spec p.2.1⟩⟩ : Σ j, CBasis j m) c) = 0
    change (tx.sum fun p c => Finsupp.single p.2.1 c) = 0 at hx0
    ext ⟨k, b⟩
    rw [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.zero_apply]
    by_cases hk : cMinLevel b.1 = k
    · rcases b with ⟨b₀, hb₀⟩; dsimp only at hk; subst hk
      have := Finsupp.ext_iff.mp hx0 b₀
      rw [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpb : p.2.1 = b₀
      · have hpeq : (⟨cMinLevel p.2.1, ⟨p.2.1, cMinLevel_spec p.2.1⟩⟩ : Σ j, CBasis j m) =
            ⟨cMinLevel b₀, ⟨b₀, hb₀⟩⟩ := by
          have haux : ∀ (b₁ : CColimBasis m) (h1 : b₁ = b₀) (hl : cInLevel (cMinLevel b₁) b₁),
              (⟨cMinLevel b₁, ⟨b₁, hl⟩⟩ : Σ j, CBasis j m) = ⟨cMinLevel b₀, ⟨b₀, hb₀⟩⟩ := by
            intro _ h1 _; subst h1; rfl
          exact haux p.2.1 hpb _
        rw [hpeq, hpb, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hpne : (⟨cMinLevel b₀, ⟨b₀, hb₀⟩⟩ : Σ j, CBasis j m) ≠
            ⟨cMinLevel p.2.1, ⟨p.2.1, cMinLevel_spec p.2.1⟩⟩ := fun h => hpb
              (congrArg (fun q : Σ j, CBasis j m => q.2.1) h).symm
        rw [Finsupp.single_eq_of_ne hpne, Finsupp.single_eq_of_ne (Ne.symm hpb)]
    · refine Finset.sum_eq_zero fun p _ => ?_
      have hpne : (⟨k, b⟩ : Σ j, CBasis j m) ≠
          ⟨cMinLevel p.2.1, ⟨p.2.1, cMinLevel_spec p.2.1⟩⟩ := by
        intro h
        have h1 : k = cMinLevel p.2.1 := congrArg Sigma.fst h
        have h2 : b.1 = p.2.1 := congrArg (fun q : Σ j, CBasis j m => q.2.1) h
        exact hk (h2.symm ▸ h1.symm)
      exact Finsupp.single_eq_of_ne hpne

  exact { mono_f := (ModuleCat.mono_iff_injective (CPhi.{u}.f m)).mpr hmono
          epi_g := (ModuleCat.epi_iff_surjective (CPi.{u}.f m)).mpr hepi
          exact := (ShortComplex.moduleCat_exact_iff _).mpr hexact }

/-! ### Cohomology of `CColim`: `|H^m(CColim)| = 2` for `m ≥ 0`, `0` for `m < 0` -/

private lemma nat_binary_sum : ∀ (t N : ℕ), t < 2 ^ N →
    ∑ k ∈ (Finset.range N).filter (fun k => t.testBit k = true), 2 ^ k = t := by
  intro t N
  induction N generalizing t with
  | zero =>
    intro ht; simp at ht; subst ht; simp
  | succ N ih =>
    intro ht
    rw [Finset.range_add_one, Finset.filter_insert]
    have hsplit : ((Finset.range (N + 1)).filter fun k => t.testBit k = true) =
        (if t.testBit 0 = true then {0} else ∅) ∪
        (((Finset.range N).filter fun k => (t / 2).testBit k = true).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext k
      cases k with
      | zero => by_cases h0 : t.testBit 0 = true <;> simp [h0]
      | succ k =>
        simp [Nat.testBit_succ]; split_ifs <;> simp
    have hdisj : Disjoint (if t.testBit 0 = true then ({0} : Finset ℕ) else ∅)
        (((Finset.range N).filter fun k => (t / 2).testBit k = true).map
          ⟨Nat.succ, Nat.succ_injective⟩) := by
      split_ifs <;> simp
    have hgoal : ∑ k ∈ (Finset.range (N + 1)).filter (fun k => t.testBit k = true), 2 ^ k = t := by
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_map]
      have hsub : (∑ k ∈ (Finset.range N).filter (fun k => (t / 2).testBit k = true),
          2 ^ (k + 1)) = 2 * (t / 2) := by
        have : ∀ k, 2 ^ (k + 1) = 2 * 2 ^ k := fun k => by ring
        simp_rw [this, ← Finset.mul_sum]
        rw [ih (t / 2) (by rw [pow_succ] at ht; omega)]
      dsimp at hsub ⊢
      rw [hsub]
      rw [Nat.testBit_zero]
      by_cases hmod : t % 2 = 1 <;> simp [hmod] <;> omega
    rwa [Finset.range_add_one, Finset.filter_insert] at hgoal

private def harmBits (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter fun k => t.testBit k = true

private lemma mem_harmBits (t k : ℕ) : k ∈ harmBits t ↔ t.testBit k = true := by
  unfold harmBits
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hk
  by_contra hge
  have hlt : t < 2 ^ k := lt_of_le_of_lt (Nat.le_of_not_lt hge) Nat.lt_two_pow_self
  rw [Nat.testBit_lt_two_pow hlt] at hk
  exact Bool.false_ne_true hk

private def harmBasis (m : ℤ) (hm : 0 ≤ m) : CColimBasis m where
  deg := Finsupp.onFinset (harmBits m.toNat)
    (fun k => if m.toNat.testBit k = true then 2 ^ k else 0)
    (fun k hk => (mem_harmBits m.toNat k).mpr (by by_contra h; simp [h] at hk))
  nbit := harmBits m.toNat
  deg_le k := by dsimp; split_ifs <;> simp
  sum_deg := by
    have hlt : m.toNat < 2 ^ m.toNat := Nat.lt_two_pow_self
    have hsum := nat_binary_sum m.toNat m.toNat hlt
    rw [Finsupp.sum, Finset.sum_subset Finsupp.support_onFinset_subset
      (fun k _ hnk => by rw [Finsupp.notMem_support_iff.mp hnk]; rfl)]
    have heq : (∑ k ∈ harmBits m.toNat,
        ((if m.toNat.testBit k = true then 2 ^ k else 0 : ℕ) : ℤ)) =
        ((∑ k ∈ harmBits m.toNat, 2 ^ k : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos ((mem_harmBits _ _).mp hk)]
    dsimp [Finsupp.onFinset]; rw [heq]; unfold harmBits; rw [hsum]; omega

private def isHarmCoord {m : ℤ} (b : CColimBasis m) (k : ℕ) : Prop :=
  (b.deg k = 0 ∧ k ∉ b.nbit) ∨ (b.deg k = 2 ^ k ∧ k ∈ b.nbit)

private instance {m : ℤ} (b : CColimBasis m) (k : ℕ) : Decidable (isHarmCoord b k) := by
  unfold isHarmCoord; infer_instance

private def cBadSet {m : ℤ} (b : CColimBasis m) : Finset ℕ :=
  (b.deg.support ∪ b.nbit).filter fun k => ¬ isHarmCoord b k

private lemma mem_cBadSet {m : ℤ} (b : CColimBasis m) (k : ℕ) :
    k ∈ cBadSet b ↔ ¬ isHarmCoord b k := by
  unfold cBadSet
  simp only [Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  intro h
  by_contra hni
  push Not at hni
  exact h (Or.inl hni)

private lemma cBadSet_empty_iff {m : ℤ} (hm : 0 ≤ m) (b : CColimBasis m) :
    cBadSet b = ∅ ↔ b = harmBasis m hm := by
  constructor
  · intro hemp
    have hall : ∀ k, isHarmCoord b k := fun k => by
      by_contra hk; exact Finset.notMem_empty k (hemp ▸ (mem_cBadSet b k).mpr hk)
    have hdeg_eq : ∀ k, b.deg k = if k ∈ b.nbit then 2 ^ k else 0 := fun k => by
      rcases hall k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    have hsupp_eq : b.deg.support = b.nbit := by
      ext k; simp [Finsupp.mem_support_iff, hdeg_eq]
    have hsum_b : ∑ k ∈ b.nbit, 2 ^ k = m.toNat := by
      have hs := b.sum_deg
      rw [Finsupp.sum, hsupp_eq] at hs
      have hsum_cast : (∑ k ∈ b.nbit, (b.deg k : ℤ)) = ((∑ k ∈ b.nbit, 2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun k hk => by rw [hdeg_eq, if_pos hk]
      have hm' : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
      exact Int.ofNat.inj (hsum_cast.symm.trans (hs.trans hm'.symm))
    -- Uniqueness of finite sums of distinct powers of `2`.
    have huniq : ∀ (S T : Finset ℕ), (∑ k ∈ S, 2 ^ k) = (∑ k ∈ T, 2 ^ k) → S = T := by
      intro S T hST
      let N := (S ∪ T).sup (fun k => k + 1)
      have hind : ∀ M (A B : Finset ℕ), (∀ k ∈ A, k < M) → (∀ k ∈ B, k < M) →
          (∑ k ∈ A, 2 ^ k) = (∑ k ∈ B, 2 ^ k) → A = B := by
        intro M; induction M with
        | zero =>
          intro A B hA hB _
          have : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by have := hA k hk; omega
          have : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk => by have := hB k hk; omega
          subst_vars; rfl
        | succ M ih =>
          intro A B hA hB hsum
          have hlt_sum : ∀ C : Finset ℕ, (∀ k ∈ C, k < M) → (∑ k ∈ C, 2 ^ k) < 2 ^ M := by
            intro C hC
            calc ∑ k ∈ C, 2 ^ k ≤ ∑ k ∈ Finset.range M, 2 ^ k :=
                  Finset.sum_le_sum_of_subset fun k hk => Finset.mem_range.mpr (hC k hk)
              _ < 2 ^ M := by
                  clear * -
                  induction M with
                  | zero => simp
                  | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; omega
          have hAM : ∀ k ∈ A.erase M, k < M := fun k hk => by
            have := Finset.mem_erase.mp hk; have := hA k this.2; omega
          have hBM : ∀ k ∈ B.erase M, k < M := fun k hk => by
            have := Finset.mem_erase.mp hk; have := hB k this.2; omega
          have hsA := hlt_sum _ hAM
          have hsB := hlt_sum _ hBM
          by_cases hmA : M ∈ A <;> by_cases hmB : M ∈ B
          · rw [← Finset.add_sum_erase _ _ hmA, ← Finset.add_sum_erase _ _ hmB] at hsum
            have he := ih _ _ hAM hBM (by omega)
            rw [← Finset.insert_erase hmA, ← Finset.insert_erase hmB, he]
          · have hA1 : ∑ k ∈ A, 2 ^ k = 2 ^ M + ∑ k ∈ A.erase M, 2 ^ k :=
              (Finset.add_sum_erase _ _ hmA).symm
            have hB1 : B.erase M = B := Finset.erase_eq_of_notMem hmB
            rw [hA1] at hsum; rw [hB1] at hsB; omega
          · have hB1 : ∑ k ∈ B, 2 ^ k = 2 ^ M + ∑ k ∈ B.erase M, 2 ^ k :=
              (Finset.add_sum_erase _ _ hmB).symm
            have hA1 : A.erase M = A := Finset.erase_eq_of_notMem hmA
            rw [hB1] at hsum; rw [hA1] at hsA; omega
          · exact ih A B
              (fun k hk => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hA k hk))
                (fun he => hmA (he ▸ hk)))
              (fun k hk => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hB k hk))
                (fun he => hmB (he ▸ hk))) hsum
      exact hind N S T
        (fun k hk => Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
          (Finset.le_sup (f := fun j => j + 1) (Finset.mem_union_left _ hk)))
        (fun k hk => Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
          (Finset.le_sup (f := fun j => j + 1) (Finset.mem_union_right _ hk))) hST
    have hnbit : b.nbit = (harmBasis m hm).nbit :=
      huniq b.nbit (harmBits m.toNat)
        (hsum_b.trans (nat_binary_sum m.toNat m.toNat Nat.lt_two_pow_self).symm)
    refine ccolimBasis_ext ?_ hnbit
    ext k; rw [hdeg_eq, hnbit]
    change (if k ∈ harmBits m.toNat then 2 ^ k else 0) =
      if m.toNat.testBit k = true then 2 ^ k else 0
    simp [mem_harmBits]
  · rintro rfl
    refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk => ?_
    rw [mem_cBadSet] at hk; apply hk
    unfold isHarmCoord harmBasis; dsimp
    by_cases hb : m.toNat.testBit k = true
    · exact Or.inr ⟨if_pos hb, (mem_harmBits _ _).mpr hb⟩
    · exact Or.inl ⟨if_neg hb, fun h => hb ((mem_harmBits _ _).mp h)⟩

private def cUnstep {m : ℤ} (k : ℕ) (b : CColimBasis m) (hk : 0 < b.deg k) :
    CColimBasis (m - 1) where
  deg := Finsupp.onFinset b.deg.support (fun j => if j = k then b.deg k - 1 else b.deg j)
    (fun j hj => Finsupp.mem_support_iff.mpr fun h0 => by
      by_cases hjk : j = k <;> simp_all)
  nbit := insert k b.nbit
  deg_le j := by
    have := b.deg_le j
    dsimp [Finsupp.onFinset]; split_ifs with hjk
    · subst hjk; omega
    · exact this
  sum_deg := by
    let d' : ℕ →₀ ℕ := Finsupp.onFinset b.deg.support
      (fun j => if j = k then b.deg k - 1 else b.deg j)
      (fun j hj => Finsupp.mem_support_iff.mpr fun h0 => by
        by_cases hjk : j = k <;> simp_all)
    have hadd : d' + Finsupp.single k 1 = b.deg := by
      ext j; dsimp [d', Finsupp.onFinset]
      by_cases hjk : j = k
      · subst hjk; simp; omega
      · rw [if_neg hjk, Finsupp.single_apply, if_neg (Ne.symm hjk), add_zero]
    have hs := congrArg (fun f : ℕ →₀ ℕ => f.sum fun _ d => (d : ℤ)) hadd
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => Nat.cast_add _ _),
      b.sum_deg, Finsupp.sum_single_index rfl, Nat.cast_one] at hs
    change (d'.sum fun _ d => (d : ℤ)) = m - 1; omega

private lemma cUnstep_deg {m : ℤ} (k : ℕ) (b : CColimBasis m) (hk : 0 < b.deg k) (j : ℕ) :
    (cUnstep k b hk).deg j = if j = k then b.deg k - 1 else b.deg j := rfl

private lemma cStep_deg {m : ℤ} (k : ℕ) (b : CColimBasis m) (hk : b.deg k < 2 ^ k) (j : ℕ) :
    (cStep k b hk).deg j = b.deg j + (Finsupp.single k 1) j := rfl

private lemma cUnstep_nbit {m : ℤ} (k : ℕ) (b : CColimBasis m) (hk : 0 < b.deg k) :
    (cUnstep k b hk).nbit = insert k b.nbit := rfl

private lemma cStep_nbit {m : ℤ} (k : ℕ) (b : CColimBasis m) (hk : b.deg k < 2 ^ k) :
    (cStep k b hk).nbit = b.nbit.erase k := rfl

private def cHomotopyBase (m : ℤ) (b : CColimBasis m) : CColimBasis (m - 1) →₀ ZMod 2 :=
  if hne : (cBadSet b).Nonempty then
    let k₀ := (cBadSet b).min' hne
    if hk : k₀ ∉ b.nbit then
      have hpos : 0 < b.deg k₀ := by
        have hbad := (mem_cBadSet b k₀).mp (Finset.min'_mem _ hne)
        have : b.deg k₀ ≠ 0 := fun h0 => hbad (Or.inl ⟨h0, hk⟩)
        omega
      Finsupp.single (cUnstep k₀ b hpos) 1
    else 0
  else 0

private def cCast {m₁ m₂ : ℤ} (h : m₁ = m₂) (b : CColimBasis m₁) : CColimBasis m₂ :=
  ⟨b.deg, b.nbit, b.deg_le, b.sum_deg.trans h⟩

private lemma cColim_cocycle_decomp {m : ℤ} (hm : 0 ≤ m) (x : CColim.{u}.X m)
    (hx : CColim.{u}.d m (m + 1) x = 0) :
    ∃ y : CColim.{u}.X (m - 1),
      x = CColim.{u}.d (m - 1) m y +
        ⟨Finsupp.single (harmBasis m hm) (x.down (harmBasis m hm))⟩ := by
  let hprev : CColimBasis m → (CColimBasis (m - 1) →₀ ZMod 2) := cHomotopyBase m
  let hnext : CColimBasis (m + 1) → (CColimBasis m →₀ ZMod 2) := fun b =>
    (cHomotopyBase (m + 1) b).mapDomain (cCast (by omega))
  let dprev : CColimBasis (m - 1) → (CColimBasis m →₀ ZMod 2) := fun b =>
    (cDiffBase b).mapDomain (cCast (by omega))
  refine ⟨f2Lift.{u} hprev x, ?_⟩
  have hrel : ∀ b : CColimBasis m,
      ((hprev b).sum fun b' c => c • dprev b') +
      ((cDiffBase b).sum fun b' c => c • hnext b') =
      if b = harmBasis m hm then 0 else Finsupp.single b 1 := by
    intro b
    have heq_m : m - 1 + 1 = m := by omega
    -- Deduce from `cHomotopy_spec` by casting indices via `cCast`.
    dsimp [hprev, hnext, dprev]
    by_cases hbh : b = harmBasis m hm
    · rw [if_pos hbh]
      have hemp : cBadSet b = ∅ := (cBadSet_empty_iff hm b).mpr hbh
      have hdiff0 : cDiffBase b = 0 := Finset.sum_eq_zero fun k hk => by
        have hhc : isHarmCoord b k := by
          by_contra h; exact Finset.notMem_empty k (hemp ▸ (mem_cBadSet b k).mpr h)
        rcases hhc with ⟨_, hnk⟩ | ⟨hdk, _⟩
        · exact absurd hk hnk
        · exact dif_neg (by omega)
      simp [cHomotopyBase, hemp, hdiff0]
    · rw [if_neg hbh]
      have hne : (cBadSet b).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr fun h => hbh ((cBadSet_empty_iff hm b).mp h)
      let k₀ := (cBadSet b).min' hne
      have hk₀_bad : ¬ isHarmCoord b k₀ := (mem_cBadSet b k₀).mp (Finset.min'_mem _ hne)
      have hk₀_min : ∀ j, j < k₀ → isHarmCoord b j := fun j hj => by
        by_contra hbad
        exact not_lt_of_ge (Finset.min'_le _ j ((mem_cBadSet b j).mpr hbad)) hj
      have hstep_min : ∀ k ∈ b.nbit, ∀ (hlt : b.deg k < 2 ^ k),
          (cBadSet (cStep k b hlt)).Nonempty ∧
          ∀ hne', (cBadSet (cStep k b hlt)).min' hne' = k₀ := by
        intro k hk hlt
        have hk_ge : k₀ ≤ k := by
          by_contra hlt'
          rcases hk₀_min k (by omega) with ⟨_, hnk⟩ | ⟨hdk, _⟩
          · exact hnk hk
          · omega
        have hk₀_still : k₀ ∈ cBadSet (cStep k b hlt) := by
          rw [mem_cBadSet]
          by_cases hkk : k = k₀
          · subst hkk; unfold isHarmCoord cStep; simp
          · have hne' : k₀ ≠ k := Ne.symm hkk
            have : isHarmCoord (cStep k b hlt) k₀ ↔ isHarmCoord b k₀ := by
              unfold isHarmCoord cStep; simp [hne']
            rwa [this]
        refine ⟨⟨k₀, hk₀_still⟩, fun hne' => le_antisymm
          (Finset.min'_le _ k₀ hk₀_still) (Finset.le_min' _ _ _ fun j hj => ?_)⟩
        by_contra hjlt
        have hjk : j ≠ k := by omega
        have hiff : isHarmCoord (cStep k b hlt) j ↔ isHarmCoord b j := by
          unfold isHarmCoord cStep; simp [hjk]
        exact ((mem_cBadSet _ j).mp hj) (hiff.mpr (hk₀_min j (by omega)))
      by_cases hk₀_nbit : k₀ ∉ b.nbit
      · have hpos : 0 < b.deg k₀ := by
          have : b.deg k₀ ≠ 0 := fun h0 => hk₀_bad (Or.inl ⟨h0, hk₀_nbit⟩); omega
        have h1 : cHomotopyBase m b = Finsupp.single (cUnstep k₀ b hpos) 1 := by
          unfold cHomotopyBase; rw [dif_pos hne]; exact dif_pos hk₀_nbit
        rw [h1, f2_sum_single, one_smul]
        unfold cDiffBase
        have hnb_un : (cUnstep k₀ b hpos).nbit = insert k₀ b.nbit := rfl
        rw [hnb_un, Finset.sum_insert hk₀_nbit, Finsupp.mapDomain_add,
          Finsupp.mapDomain_finsetSum, f2_sum_finsetSum _ _ _]
        have hlt0 : (cUnstep k₀ b hpos).deg k₀ < 2 ^ k₀ := by
          have := b.deg_le k₀; dsimp [cUnstep, Finsupp.onFinset]; rw [if_pos rfl]; omega
        rw [dif_pos hlt0, Finsupp.mapDomain_single]
        have hback : cCast heq_m (cStep k₀ (cUnstep k₀ b hpos) hlt0) = b := by
          refine ccolimBasis_ext ?_ (by simp [cCast, cStep, cUnstep, Finset.erase_insert hk₀_nbit])
          ext j
          by_cases hjk : j = k₀
          · subst hjk; simp [cCast, cStep, cUnstep]; omega
          · simp [cCast, cStep, cUnstep, hjk]
        rw [hback]
        have hmatch : (∑ k ∈ b.nbit, Finsupp.mapDomain (cCast heq_m)
            (if hk : (cUnstep k₀ b hpos).deg k < 2 ^ k then
              Finsupp.single (cStep k (cUnstep k₀ b hpos) hk) (1 : ZMod 2) else 0)) =
            ∑ k ∈ b.nbit,
              ((if hk : b.deg k < 2 ^ k then Finsupp.single (cStep k b hk) (1 : ZMod 2) else 0).sum
                fun b' c => c • Finsupp.mapDomain (cCast (by omega : m + 1 - 1 = m))
                  (cHomotopyBase (m + 1) b')) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkk : k ≠ k₀ := fun h => hk₀_nbit (h ▸ hk)
          have hdk : (cUnstep k₀ b hpos).deg k = b.deg k := by
            simp [cUnstep, hkk]
          by_cases hlt : b.deg k < 2 ^ k
          · have hlt' : (cUnstep k₀ b hpos).deg k < 2 ^ k := hdk ▸ hlt
            obtain ⟨hne_s, hmin_s⟩ := hstep_min k hk hlt
            have hkn_s : (cBadSet (cStep k b hlt)).min' hne_s ∉ (cStep k b hlt).nbit := by
              rw [hmin_s hne_s]; exact fun h => hk₀_nbit (Finset.mem_of_mem_erase h)
            simp only [dif_pos hlt', dif_pos hlt, Finsupp.mapDomain_single,
              f2_sum_single, one_smul]
            unfold cHomotopyBase
            rw [dif_pos hne_s, dif_pos hkn_s, Finsupp.mapDomain_single]
            refine congrArg (fun z => Finsupp.single z 1) (ccolimBasis_ext ?_ ?_)
            · have hm0 : (cBadSet (cStep k b hlt)).min' hne_s = k₀ := hmin_s hne_s
              ext j
              simp only [cCast, cStep_deg, cUnstep_deg, hm0]
              by_cases hj1 : j = k
              · subst hj1; simp [hkk]
              · by_cases hj2 : j = k₀
                · subst hj2; simp [Ne.symm hkk]
                · simp [hj1, hj2]
            · have hm0 : (cBadSet (cStep k b hlt)).min' hne_s = k₀ := hmin_s hne_s
              ext j; simp only [cCast, cUnstep_nbit, cStep_nbit, hm0]
              simp only [Finset.mem_erase, Finset.mem_insert]
              by_cases hj1 : j = k <;> by_cases hj2 : j = k₀ <;> simp_all
          · have hlt' : ¬ (cUnstep k₀ b hpos).deg k < 2 ^ k := hdk ▸ hlt
            simp [dif_neg hlt', dif_neg hlt]
        rw [hmatch, add_assoc]
        ext z; simp [zmod2_add_self]
      · push Not at hk₀_nbit
        have hlt0 : b.deg k₀ < 2 ^ k₀ := by
          have := b.deg_le k₀
          have : b.deg k₀ ≠ 2 ^ k₀ := fun h => hk₀_bad (Or.inr ⟨h, hk₀_nbit⟩); omega
        have h1 : cHomotopyBase m b = 0 := by
          unfold cHomotopyBase; rw [dif_pos hne]; exact dif_neg (not_not.mpr hk₀_nbit)
        rw [h1, Finsupp.sum_zero_index, zero_add]
        unfold cDiffBase
        rw [f2_sum_finsetSum _ _ _,
          ← Finset.add_sum_erase _ _ hk₀_nbit]
        have hrest : ∑ k ∈ b.nbit.erase k₀,
            ((if hk : b.deg k < 2 ^ k then Finsupp.single (cStep k b hk) (1 : ZMod 2) else 0).sum
              fun b' c => c • Finsupp.mapDomain (cCast (by omega : m + 1 - 1 = m))
                (cHomotopyBase (m + 1) b')) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          obtain ⟨hkk, hkm⟩ := Finset.mem_erase.mp hk
          split_ifs with hlt
          · obtain ⟨hne_s, hmin_s⟩ := hstep_min k hkm hlt
            simp only [f2_sum_single, one_smul]
            unfold cHomotopyBase
            rw [dif_pos hne_s]
            have hmem_s : (cBadSet (cStep k b hlt)).min' hne_s ∈ (cStep k b hlt).nbit := by
              rw [hmin_s hne_s]; exact Finset.mem_erase.mpr ⟨hkk.symm, hk₀_nbit⟩
            rw [dif_neg (not_not.mpr hmem_s), Finsupp.mapDomain_zero]
          · simp
        rw [hrest, add_zero, dif_pos hlt0, f2_sum_single, one_smul]
        obtain ⟨hne_s, hmin_s⟩ := hstep_min k₀ hk₀_nbit hlt0
        unfold cHomotopyBase
        rw [dif_pos hne_s]
        have hnot_s : (cBadSet (cStep k₀ b hlt0)).min' hne_s ∉ (cStep k₀ b hlt0).nbit := by
          rw [hmin_s hne_s]; simp [cStep]
        rw [dif_pos hnot_s, Finsupp.mapDomain_single]
        refine congrArg (fun z => Finsupp.single z 1) (ccolimBasis_ext ?_ ?_)
        · have hm0 : (cBadSet (cStep k₀ b hlt0)).min' hne_s = k₀ := hmin_s hne_s
          ext j; simp only [cCast, cUnstep_deg, cStep_deg, hm0]
          by_cases hjk : j = k₀
          · subst hjk; simp
          · simp [hjk]
        · have hm0 : (cBadSet (cStep k₀ b hlt0)).min' hne_s = k₀ := hmin_s hne_s
          simp only [cCast, cUnstep_nbit, cStep_nbit, hm0]; exact Finset.insert_erase hk₀_nbit
  -- Apply `hrel` linearly to `x`, using `hx : d x = 0` and checking `d (m - 1) m = f2Lift dprev`.
  have hd_prev : ∀ y : CColim.{u}.X (m - 1),
      (CColim.{u}.d (m - 1) m y).down = (f2Lift.{u} dprev y).down := by
    intro y
    have heq_m : m - 1 + 1 = m := by omega
    unfold CColim mkCochain
    dsimp
    rw [dif_pos heq_m]
    have hcast_eq : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : objOfSpec (cColimSpec.{u} m₁)),
        (eqToHom (congrArg (fun t => objOfSpec (cColimSpec.{u} t)) h) z).down =
          z.down.mapDomain (cCast h) := by
      intro m₁ m₂ h z; subst h
      have : cCast (rfl : m₁ = m₁) = id := by ext b; exact ccolimBasis_ext rfl rfl
      simp [this]
    change ((eqToHom (congrArg (fun t => objOfSpec (cColimSpec.{u} t)) heq_m) : objOfSpec (cColimSpec.{u} (m - 1 + 1)) ⟶ objOfSpec (cColimSpec.{u} m)) (cColimDiff (m - 1) y)).down = _
    rw [hcast_eq (m - 1 + 1) m heq_m]
    change Finsupp.mapDomain (cCast heq_m) (y.down.sum fun b c => c • cDiffBase b) =
      y.down.sum fun b c => c • Finsupp.mapDomain (cCast heq_m) (cDiffBase b)
    rw [finsupp_mapDomain_sum _ _ _ (fun _ => zero_smul (ZMod 2) _) (fun _ c₁ c₂ => add_smul c₁ c₂ _)]
    exact Finsupp.sum_congr fun b _ => by
      rcases zmod2_cases (y.down b) with h | h <;> rw [h] <;> simp
  let xw : F2Space.{u} (CColimBasis m) := x
  have hdx0 : (f2Lift.{u} hnext (f2Lift.{u} cDiffBase xw)).down = 0 := by
    have h1 : (f2Lift.{u} cDiffBase xw).down = (CColim.{u}.d m (m + 1) x).down := (cColim_d_down m x).symm
    have h2 : f2Lift.{u} cDiffBase xw = 0 := ULift.ext _ _ (by rw [h1, hx]; rfl)
    rw [h2]; simp [f2Lift]
  apply ULift.ext
  have hdp := hd_prev (f2Lift.{u} hprev xw)
  change xw.down = (CColim.{u}.d (m - 1) m (f2Lift.{u} hprev xw)).down +
    Finsupp.single (harmBasis m hm) (xw.down (harmBasis m hm))
  rw [hdp, f2Lift_comp]
  have hsum : (f2Lift.{u} (fun b => (hprev b).sum fun b' c => c • dprev b') xw).down +
      (f2Lift.{u} hnext (f2Lift.{u} cDiffBase xw)).down =
      (f2Lift.{u} (fun b => if b = harmBasis m hm then 0 else Finsupp.single b 1) xw).down := by
    rw [f2Lift_comp]
    simp only [f2Lift_down]
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun b _ => ?_
    rw [← smul_add, hrel b]
  rw [hdx0, add_zero] at hsum
  rw [hsum]
  change xw.down = (xw.down.sum fun b c =>
    c • if b = harmBasis m hm then (0 : CColimBasis m →₀ ZMod 2) else Finsupp.single b 1) +
    Finsupp.single (harmBasis m hm) (xw.down (harmBasis m hm))
  ext b
  rw [Finsupp.add_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hbh : b = harmBasis m hm
  · subst hbh
    have : (∑ a ∈ x.down.support,
        (x.down a • if a = harmBasis m hm then (0 : CColimBasis m →₀ ZMod 2)
          else Finsupp.single a 1) (harmBasis m hm)) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        by_cases ha : a = harmBasis m hm <;> simp [ha]
    rw [this, zero_add, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hbh, add_zero]
    by_cases hbm : b ∈ x.down.support
    · rw [← Finset.add_sum_erase _ _ hbm]
      simp only [if_neg hbh, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
      suffices h0 : ∑ a ∈ x.down.support.erase b,
          (x.down a • if a = harmBasis m hm then (0 : CColimBasis m →₀ ZMod 2)
            else Finsupp.single a 1) b = 0 by rw [h0, add_zero]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hab : b ≠ a := (Finset.mem_erase.mp ha).1.symm
      split_ifs <;> simp [Finsupp.single_eq_of_ne hab]
    · rw [Finsupp.notMem_support_iff.mp hbm]
      symm
      refine Finset.sum_eq_zero fun a ha => ?_
      have hab : b ≠ a := fun h => hbm (h ▸ ha)
      split_ifs <;> simp [Finsupp.single_eq_of_ne hab]

private lemma cColim_bdry_harm_zero {m : ℤ} (hm : 0 ≤ m) (y : CColim.{u}.X (m - 1)) :
    (CColim.{u}.d (m - 1) m y).down (harmBasis m hm) = 0 := by
  have heq_m : m - 1 + 1 = m := by omega
  unfold CColim mkCochain; dsimp; rw [dif_pos heq_m]
  have hcast_eq : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : objOfSpec (cColimSpec.{u} m₁)),
      (eqToHom (congrArg (fun t => objOfSpec (cColimSpec.{u} t)) h) z).down =
        z.down.mapDomain (cCast h) := by
    intro m₁ m₂ h z; subst h
    have : cCast (rfl : m₁ = m₁) = id := by ext b; exact ccolimBasis_ext rfl rfl
    simp [this]
  change (eqToHom (congrArg (fun t => objOfSpec (cColimSpec.{u} t)) heq_m) (cColimDiff (m - 1) y)).down (harmBasis m hm) = 0
  rw [hcast_eq (m - 1 + 1) m heq_m]
  change (Finsupp.mapDomain (cCast heq_m) ((cColimDn y).sum fun b c => c • cDiffBase b))
    (harmBasis m hm) = 0
  rw [finsupp_mapDomain_sum (cCast heq_m) (cColimDn y) _
    (fun _ => zero_smul _ _) (fun _ a₁ a₂ => add_smul a₁ a₂ _),
    Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rcases zmod2_cases (cColimDn y b) with h | h <;> rw [h]
  · simp
  · simp only [one_smul]
    unfold cDiffBase
    change (Finsupp.mapDomain.addMonoidHom (cCast heq_m) _) (harmBasis m hm) = 0
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hlt
    · change (Finsupp.mapDomain (cCast heq_m) (Finsupp.single (cStep k b hlt) 1))
        (harmBasis m hm) = 0
      rw [Finsupp.mapDomain_single, Finsupp.single_apply, if_neg]
      intro heq
      have h1 : k ∉ (harmBasis m hm).nbit := by rw [← heq]; simp [cCast, cStep]
      have h2 : 0 < (harmBasis m hm).deg k := by rw [← heq]; simp [cCast, cStep]
      have hnb : ¬ m.toNat.testBit k = true := fun hb => h1 ((mem_harmBits _ _).mpr hb)
      have hd0 : (harmBasis m hm).deg k = 0 := if_neg hnb
      omega
    · simp

private lemma cColim_homology_finite' (m : ℤ) : Finite (CColim.{u}.homology m) := by
  by_cases hm : 0 ≤ m
  · let S := CColim.{u}.sc' (m - 1) m (m + 1)
    have he : CColim.{u}.homology m ≅ S.homology :=
      CColim.{u}.isoSc' (m - 1) m (m + 1) (by simp) (by simp) |> ShortComplex.homologyMapIso
    let Z := LinearMap.ker S.g.hom
    let B := LinearMap.range S.moduleCatToCycles
    have hB : Finite (Z ⧸ B) := by
      have hz_harm : (⟨Finsupp.single (harmBasis m hm) 1⟩ : CColim.{u}.X m) ∈ Z := by
        change CColim.{u}.d m (m + 1) ⟨Finsupp.single (harmBasis m hm) 1⟩ = 0
        apply ULift.ext
        have hemp : cBadSet (harmBasis m hm) = ∅ := (cBadSet_empty_iff hm _).mpr rfl
        have hd0 : cDiffBase (harmBasis m hm) = 0 := Finset.sum_eq_zero fun k hk => by
          have hhc : isHarmCoord (harmBasis m hm) k := by
            by_contra h; exact Finset.notMem_empty k (hemp ▸ (mem_cBadSet _ k).mpr h)
          rcases hhc with ⟨_, hnk⟩ | ⟨hdk, _⟩
          · exact absurd hk hnk
          · exact dif_neg (by omega)
        rw [cColim_d_down m ⟨Finsupp.single (harmBasis m hm) 1⟩, f2_sum_single, one_smul, hd0]; rfl
      refine Finite.of_surjective
        (fun c : ZMod 2 => Submodule.Quotient.mk
          (if c = 0 then 0 else ⟨⟨Finsupp.single (harmBasis m hm) 1⟩, hz_harm⟩)) ?_
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective B q
      obtain ⟨y, hy⟩ := cColim_cocycle_decomp hm x hx
      refine ⟨x.down (harmBasis m hm), ?_⟩
      rw [Submodule.Quotient.eq]
      change ⟨_, _⟩ - ⟨x, hx⟩ ∈ B
      refine ⟨y, Subtype.ext ?_⟩
      let c₀ : ZMod 2 := (ULift.down (α := CColimBasis m →₀ ZMod 2) x) (harmBasis m hm)
      let eh : CColim.{u}.X m := ⟨Finsupp.single (harmBasis m hm) 1⟩
      let ehc : CColim.{u}.X m := ⟨Finsupp.single (harmBasis m hm) c₀⟩
      have hy' : (x : CColim.{u}.X m) = CColim.{u}.d (m - 1) m y + ehc := hy
      have hval : ((if c₀ = 0 then (0 : Z) else ⟨eh, hz_harm⟩) : Z).1 = ehc := by
        rcases zmod2_cases c₀ with h | h
        · rw [if_pos h]; dsimp [ehc]; rw [h, Finsupp.single_zero]; rfl
        · rw [if_neg (by rw [h]; exact one_ne_zero)]; dsimp [eh, ehc]; rw [h]
      change CColim.{u}.d (m - 1) m y =
        (((if c₀ = 0 then (0 : Z) else ⟨eh, hz_harm⟩) : Z).1 : CColim.{u}.X m) -
          (x : CColim.{u}.X m)
      rw [hval, hy']
      have hneg : ∀ a : CColim.{u}.X m, -a = a := fun a =>
        (eq_neg_of_add_eq_zero_left (ringR_smul_self a)).symm
      have halg : ∀ a b : CColim.{u}.X m, a = b - (a + b) := fun a b => by
        rw [sub_eq_add_neg, hneg, add_comm a b, ← add_assoc, ringR_smul_self, zero_add]
      exact halg (CColim.{u}.d (m - 1) m y) ehc
    have := hB
    let eH : (Z ⧸ B) ≃ CColim.{u}.homology m :=
      (S.moduleCatHomologyIso.symm.trans he.symm).toLinearEquiv.toEquiv
    exact Finite.of_equiv (Z ⧸ B) eH
  · push Not at hm
    have : IsEmpty (CColimBasis m) := ccolimBasis_isEmpty_of_neg hm
    have hz : IsZero (CColim.{u}.X m) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      exact ⟨fun x y => ULift.ext _ _ (Finsupp.ext fun b => isEmptyElim b)⟩
    have hzh : IsZero (CColim.{u}.homology m) :=
      (ShortComplex.exact_iff_isZero_homology _).mp (ShortComplex.exact_of_isZero_X₂ (CColim.{u}.sc m) hz)
    have : Subsingleton (CColim.{u}.homology m) := (ModuleCat.isZero_iff_subsingleton).mp hzh
    infer_instance

private lemma cColim_homology_zero_not_isZero : ¬ IsZero (CColim.{u}.homology 0) := by
  intro hz
  let S := CColim.{u}.sc' (-1) 0 1
  have he : CColim.{u}.homology 0 ≅ S.homology :=
    ShortComplex.homologyMapIso (CColim.{u}.isoSc' (-1) 0 1 (by simp) (by simp))
  have hzQ : IsZero S.moduleCatLeftHomologyData.H :=
    (hz.of_iso he.symm).of_iso S.moduleCatHomologyIso.symm
  have hsub : Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    (ModuleCat.isZero_iff_subsingleton).mp hzQ
  have h0le : (0 : ℤ) ≤ 0 := le_rfl
  let x₀ : CColim.{u}.X 0 := ⟨Finsupp.single (harmBasis 0 h0le) 1⟩
  have hx₀ : x₀ ∈ LinearMap.ker S.g.hom := by
    change CColim.{u}.d 0 1 x₀ = 0
    apply ULift.ext
    have hd0 : cDiffBase (harmBasis 0 h0le) = 0 := by
      simp [cDiffBase, harmBasis, harmBits]
    have hcd := cColim_d_down.{u} 0 x₀
    change ULift.down (CColim.{u}.d 0 (0 + 1) x₀) = (0 : CColimBasis 1 →₀ ZMod 2)
    rw [hcd]; dsimp only [x₀]; rw [f2_sum_single, one_smul, hd0]
  have hq : (Submodule.Quotient.mk ⟨x₀, hx₀⟩ :
      LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) = 0 :=
    hsub.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at hq
  rcases hq with ⟨y, hy'⟩
  have hy : S.f y = x₀ := congrArg Subtype.val hy'
  have hcoeff := cColim_bdry_harm_zero h0le y
  have hy' : CColim.{u}.d (0 - 1) 0 y = x₀ := hy
  rw [hy'] at hcoeff
  simp [x₀] at hcoeff

private lemma cColim_isStrictlyGE : CColim.{u}.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  have : IsEmpty (CColimBasis i) := ccolimBasis_isEmpty_of_neg hi
  rw [ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun x y => ULift.ext _ _ (Finsupp.ext fun b => isEmptyElim b)⟩

/-! ### 4. Bounded-above free resolutions `PComplex n ⟶ CComplex n` and lift `Pf n` -/

private structure PBasis (n : ℕ) (m : ℤ) : Type where
  deg : ℕ →₀ ℤ
  le_bound : ∀ k : ℕ, deg k ≤ if k < n then (2 ^ k : ℤ) else 0
  ge_zero : ∀ k : ℕ, k < n → 0 ≤ deg k
  sum_deg : (deg.sum fun _ d => d) = m
deriving DecidableEq

private lemma pBasis_ext {n : ℕ} {m : ℤ} {a b : PBasis n m} (h : a.deg = b.deg) : a = b := by
  cases a; cases b; cases h; rfl

private lemma pBasis_isEmpty_of_ge (n : ℕ) {m : ℤ} (hm : (2 ^ n : ℤ) ≤ m) :
    IsEmpty (PBasis n m) :=
  ⟨fun b => by
    have hsum_le : (b.deg.sum fun _ d => d) ≤ ∑ k ∈ Finset.range n, (2 ^ k : ℤ) := by
      calc b.deg.sum (fun _ d => d)
          ≤ ∑ k ∈ b.deg.support ∪ Finset.range n,
              (if k < n then (2 ^ k : ℤ) else 0) := by
            rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)]
            exact Finset.sum_le_sum fun k _ => b.le_bound k
        _ = ∑ k ∈ Finset.range n, (2 ^ k : ℤ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
            exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
    have hgeom : ∀ t : ℕ, ∑ k ∈ Finset.range t, (2 ^ k : ℤ) < (2 ^ t : ℤ) := by
      intro t; induction t with
      | zero => simp
      | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; linarith
    have hgn := hgeom n
    rw [b.sum_deg] at hsum_le; linarith⟩

private def pStep {n : ℕ} {m : ℤ} (k : ℕ) (b : PBasis n m)
    (hk : b.deg k < if k < n then (2 ^ k : ℤ) else 0) : PBasis n (m + 1) where
  deg := b.deg + Finsupp.single k 1
  le_bound j := by
    by_cases hjk : j = k
    · subst hjk; simp at hk ⊢; split_ifs at hk ⊢ <;> omega
    · simp [Finsupp.single_eq_of_ne hjk]; exact b.le_bound j
  ge_zero j hj := by
    have := b.ge_zero j hj
    by_cases hjk : j = k
    · subst hjk; simp; omega
    · simp [Finsupp.single_eq_of_ne hjk]; exact this
  sum_deg := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      b.sum_deg, Finsupp.sum_single_index rfl]

private def pCand (n : ℕ) {m : ℤ} (b : PBasis n m) : Finset ℕ :=
  Finset.range n ∪ b.deg.support

private lemma mem_pCand_of_lt {n : ℕ} {m : ℤ} (b : PBasis n m) {k : ℕ}
    (hk : b.deg k < if k < n then (2 ^ k : ℤ) else 0) : k ∈ pCand n b := by
  unfold pCand
  by_cases hkn : k < n
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr hkn)
  · simp [hkn] at hk
    exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr (by omega))

private abbrev FreeR (α : Type) : Type u := ULift.{u} α →₀ RingR.{u}

private def freeHom {α β : Type} (f : α → FreeR.{u} β) :
    ModuleCat.of RingR.{u} (FreeR.{u} α) ⟶ ModuleCat.of RingR.{u} (FreeR.{u} β) :=
  ModuleCat.ofHom (Finsupp.linearCombination RingR.{u} fun a : ULift.{u} α => f a.down)

private def freeToMod {α : Type} {M : A₀.{u}} (f : α → M) :
    ModuleCat.of RingR.{u} (FreeR.{u} α) ⟶ M :=
  ModuleCat.ofHom (Finsupp.linearCombination RingR.{u} fun a : ULift.{u} α => f a.down)

private lemma freeHom_single {α β : Type} (f : α → FreeR.{u} β) (a : α) (r : RingR.{u}) :
    freeHom.{u} f (Finsupp.single ⟨a⟩ r) = r • f a := by
  simp [freeHom]

private lemma freeHom_comp_apply {α β γ : Type} (f : α → FreeR.{u} β) (g : β → FreeR.{u} γ)
    (a : α) : (freeHom.{u} f ≫ freeHom.{u} g) (Finsupp.single ⟨a⟩ 1) = freeHom.{u} g (f a) := by
  change freeHom.{u} g (freeHom.{u} f (Finsupp.single ⟨a⟩ 1)) = _
  rw [freeHom_single, one_smul]

private lemma freeToMod_single {α : Type} {M : A₀.{u}} (f : α → M) (a : α) (r : RingR.{u}) :
    freeToMod.{u} f (Finsupp.single ⟨a⟩ r) = r • f a := by
  simp [freeToMod]

private lemma free_ext {α : Type} {M : A₀.{u}}
    {φ ψ : ModuleCat.of RingR.{u} (FreeR.{u} α) ⟶ M}
    (h : ∀ a : α, φ (Finsupp.single ⟨a⟩ 1) = ψ (Finsupp.single ⟨a⟩ 1)) : φ = ψ := by
  ext ⟨a⟩
  exact h a

private def pDiffBase (n : ℕ) (m : ℤ) (b : PBasis n m) : FreeR.{u} (PBasis n (m + 1)) :=
  (pCand n b).sum fun k =>
    if hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) then
      Finsupp.single ⟨pStep k b hk⟩ (eps.{u} k)
    else 0

private lemma pDiff_sq (n : ℕ) (m : ℤ) :
    freeHom.{u} (pDiffBase n m) ≫ freeHom.{u} (pDiffBase n (m + 1)) = 0 := by
  refine free_ext fun b => ?_
  rw [freeHom_comp_apply]; change freeHom.{u} (pDiffBase n (m + 1)) (pDiffBase n m b) = 0
  unfold pDiffBase
  rw [map_sum]
  let S := pCand n b
  let G : ℕ × ℕ → FreeR.{u} (PBasis n (m + 1 + 1)) := fun p =>
    if h : p.1 ≠ p.2 ∧
        b.deg p.1 < (if p.1 < n then (2 ^ p.1 : ℤ) else 0) ∧
        b.deg p.2 < (if p.2 < n then (2 ^ p.2 : ℤ) else 0) then
      Finsupp.single ⟨pStep p.2 (pStep p.1 b h.2.1) (by
        simpa [pStep, h.1] using h.2.2)⟩
        (eps.{u} p.1 * eps.{u} p.2)
    else 0
  have hexp : (∑ k₁ ∈ S, (freeHom.{u} fun b' : PBasis n (m + 1) =>
      ∑ k₂ ∈ pCand n b',
        if hk₂ : b'.deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0) then
          Finsupp.single ⟨pStep k₂ b' hk₂⟩ (eps.{u} k₂)
        else 0)
      (if hk₁ : b.deg k₁ < (if k₁ < n then (2 ^ k₁ : ℤ) else 0) then
        Finsupp.single ⟨pStep k₁ b hk₁⟩ (eps.{u} k₁) else 0)) =
      ∑ p ∈ S.offDiag, G p := by
    have hpart : ∑ p ∈ S.offDiag, G p = ∑ k₁ ∈ S, ∑ k₂ ∈ S.erase k₁, G (k₁, k₂) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S)
        (fun p hp => (Finset.mem_offDiag.mp hp).1)]
      refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      refine Finset.sum_bij (fun p _ => p.2)
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
          exact Finset.mem_erase.mpr ⟨hp.2 ▸ hp.1.2.2.symm, hp.1.2.1⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq)
        (fun k₂ hk₂ => by
          rw [Finset.mem_erase] at hk₂
          exact ⟨(k₁, k₂), Finset.mem_filter.mpr
            ⟨Finset.mem_offDiag.mpr ⟨hk₁, hk₂.2, hk₂.1.symm⟩, rfl⟩, rfl⟩)
        (fun p hp => by rw [← (Finset.mem_filter.mp hp).2])
    rw [hpart]
    refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    by_cases hlt₁ : b.deg k₁ < (if k₁ < n then (2 ^ k₁ : ℤ) else 0)
    · rw [dif_pos hlt₁, freeHom_single, Finset.smul_sum]
      have hsub : pCand n (pStep k₁ b hlt₁) ⊆ S := by
        intro j hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact Finset.mem_union_left _ h1
        · rcases Finset.mem_union.mp (Finsupp.support_add h2) with ha | hb
          · exact Finset.mem_union_right _ ha
          · have : j = k₁ := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
            subst this; exact hk₁
      have hext : (∑ k₂ ∈ pCand n (pStep k₁ b hlt₁),
          eps.{u} k₁ • if hk₂ : (pStep k₁ b hlt₁).deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0)
            then Finsupp.single (⟨pStep k₂ (pStep k₁ b hlt₁) hk₂⟩ : ULift (PBasis n (m + 1 + 1)))
              (eps.{u} k₂) else 0) =
          ∑ k₂ ∈ S,
          eps.{u} k₁ • if hk₂ : (pStep k₁ b hlt₁).deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0)
            then Finsupp.single ⟨pStep k₂ (pStep k₁ b hlt₁) hk₂⟩ (eps.{u} k₂) else 0 :=
        Finset.sum_subset hsub fun j _ hnj => by
          by_cases hlt₂ : (pStep k₁ b hlt₁).deg j < (if j < n then (2 ^ j : ℤ) else 0)
          · exact absurd (mem_pCand_of_lt _ hlt₂) hnj
          · rw [dif_neg hlt₂, smul_zero]
      rw [hext, ← Finset.add_sum_erase _ _ hk₁]
      have hdiag : (eps.{u} k₁ •
          if hk₂ : (pStep k₁ b hlt₁).deg k₁ < (if k₁ < n then (2 ^ k₁ : ℤ) else 0)
          then Finsupp.single (⟨pStep k₁ (pStep k₁ b hlt₁) hk₂⟩ : ULift (PBasis n (m + 1 + 1)))
            (eps.{u} k₁) else 0) = 0 := by
        split_ifs <;> simp [eps_sq]
      rw [hdiag, zero_add]
      refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
      have hne : k₁ ≠ k₂ := (Finset.mem_erase.mp hk₂).1.symm
      have hd2 : (pStep k₁ b hlt₁).deg k₂ = b.deg k₂ := by
        simp [pStep, hne]
      by_cases hlt₂ : b.deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0)
      · have hlt₂' : (pStep k₁ b hlt₁).deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0) :=
          hd2 ▸ hlt₂
        simp [G, dif_pos hlt₂', dif_pos (And.intro hne (And.intro hlt₁ hlt₂))]
      · have hlt₂' : ¬ (pStep k₁ b hlt₁).deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0) :=
          hd2 ▸ hlt₂
        simp [G, dif_neg hlt₂', hlt₂]
    · rw [dif_neg hlt₁, map_zero]
      symm
      exact Finset.sum_eq_zero fun k₂ _ => by simp [G, hlt₁]
  rw [hexp]
  have hswap : ∀ p : ℕ × ℕ, G p.swap = G p := by
    rintro ⟨k₁, k₂⟩; dsimp [G]
    by_cases h : k₁ ≠ k₂ ∧
        b.deg k₁ < (if k₁ < n then (2 ^ k₁ : ℤ) else 0) ∧
        b.deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0)
    · have hs : k₂ ≠ k₁ ∧
          b.deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0) ∧
          b.deg k₁ < (if k₁ < n then (2 ^ k₁ : ℤ) else 0) := ⟨h.1.symm, h.2.2, h.2.1⟩
      rw [dif_pos hs, dif_pos h]
      refine congrArg₂ Finsupp.single ?_ (mul_comm _ _)
      apply ULift.ext; apply pBasis_ext
      simp [pStep, add_assoc, add_comm (Finsupp.single k₁ (1 : ℤ))]
    · have hs : ¬ (k₂ ≠ k₁ ∧
          b.deg k₂ < (if k₂ < n then (2 ^ k₂ : ℤ) else 0) ∧
          b.deg k₁ < (if k₁ < n then (2 ^ k₁ : ℤ) else 0)) :=
        fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩
      rw [dif_neg hs, dif_neg h]
  have hsplit : S.offDiag =
      (S.offDiag.filter fun p => p.1 < p.2) ∪ (S.offDiag.filter fun p => p.2 < p.1) := by
    ext ⟨k₁, k₂⟩; simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter]; by_cases h : k₁ = k₂ <;> simp [h]; have := Nat.lt_or_gt_of_ne h; tauto
  have hdisj : Disjoint (S.offDiag.filter fun p => p.1 < p.2)
      (S.offDiag.filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    rintro ⟨k₁, k₂⟩ h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have heq : (∑ p ∈ S.offDiag.filter fun p => p.2 < p.1, G p) =
      ∑ p ∈ S.offDiag.filter fun p => p.1 < p.2, G p :=
    Finset.sum_bij (fun p _ => p.swap)
      (fun ⟨_, _⟩ hp => by
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
      (fun ⟨k₁, k₂⟩ hp => ⟨(k₂, k₁), by
        simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩, rfl⟩)
      (fun p _ => (hswap p).symm)
  rw [heq]; exact ringR_smul_self _

private def PComplex (n : ℕ) : CochainComplex A₀.{u} ℤ :=
  mkCochain (fun m => ModuleCat.of RingR.{u} (FreeR.{u} (PBasis n m)))
    (fun m => freeHom (pDiffBase n m)) (pDiff_sq n)

private lemma pComplex_isKProjective (n : ℕ) : (PComplex.{u} n).IsKProjective := by
  have : ∀ m : ℤ, Projective ((PComplex.{u} n).X m) := fun m =>
    ModuleCat.projective_of_free
      (Finsupp.basisSingleOne (ι := ULift.{u} (PBasis n m)) (R := RingR.{u}))
  have : (PComplex.{u} n).IsStrictlyLE (2 ^ n : ℤ) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have : IsEmpty (PBasis n i) := pBasis_isEmpty_of_ge n hi.le
    rw [ModuleCat.isZero_iff_subsingleton]
    exact ⟨fun x y => Finsupp.ext fun ⟨b⟩ => isEmptyElim b⟩
  exact CochainComplex.isKProjective_of_projective (PComplex.{u} n) (2 ^ n : ℤ)

/-- Lift `Pf n : PComplex n ⟶ PComplex (n + 1)` multiplying by `eps n` when `deg n = 0`. -/
private def pLiftBasis {n : ℕ} {m : ℤ} (b : PBasis n m) (h0 : b.deg n = 0) :
    PBasis (n + 1) m where
  deg := b.deg
  le_bound k := by
    by_cases hkn : k = n
    · subst hkn; rw [h0, if_pos (Nat.lt_succ_self k)]; positivity
    · have hiff : k < n + 1 ↔ k < n := by omega
      simpa [hiff] using b.le_bound k
  ge_zero k hk := by
    by_cases hkn : k = n
    · subst hkn; rw [h0]
    · exact b.ge_zero k (by omega)
  sum_deg := b.sum_deg

private def pPfBase (n : ℕ) (m : ℤ) (b : PBasis n m) : FreeR.{u} (PBasis (n + 1) m) :=
  if h0 : b.deg n = 0 then Finsupp.single ⟨pLiftBasis b h0⟩ (eps.{u} n) else 0

private def Pf (n : ℕ) : PComplex.{u} n ⟶ PComplex.{u} (n + 1) :=
  mkCochainHom
    (fun m => freeHom (pPfBase.{u} n m))
    (fun m => free_ext fun b => by
      have hd1 : (PComplex.{u} n).d m (m + 1) = freeHom.{u} (pDiffBase n m) := mkCochain_d _ _ _ m
      have hd2 : (PComplex.{u} (n + 1)).d m (m + 1) = freeHom.{u} (pDiffBase (n + 1) m) :=
        mkCochain_d _ _ _ m
      rw [hd1, hd2]
      change freeHom.{u} (pPfBase n (m + 1)) (freeHom.{u} (pDiffBase n m) (Finsupp.single ⟨b⟩ 1)) =
        freeHom.{u} (pDiffBase (n + 1) m) (freeHom.{u} (pPfBase n m) (Finsupp.single ⟨b⟩ 1))
      rw [freeHom_single, one_smul, freeHom_single, one_smul]
      unfold pPfBase
      by_cases h0 : b.deg n = 0
      · rw [dif_pos h0, freeHom_single]
        unfold pDiffBase
        rw [map_sum, Finset.smul_sum]
        have hcand : pCand (n + 1) (pLiftBasis b h0) = insert n (pCand n b) := by
          ext k; simp only [pCand, pLiftBasis, Finset.mem_union, Finset.mem_range,
            Finset.mem_insert, Finsupp.mem_support_iff]
          constructor
          · rintro (h | h)
            · by_cases hkn : k = n; exact Or.inl hkn; exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr h)
          · rintro (rfl | h | h)
            · exact Or.inl (Nat.lt_succ_self _)
            · exact Or.inl (Nat.lt_succ_of_lt h)
            · exact Or.inr h
        rw [hcand]
        by_cases hnin : n ∈ pCand n b
        · have hins : insert n (pCand n b) = pCand n b := Finset.insert_eq_of_mem hnin
          rw [hins]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkn : k = n
          · subst hkn
            have hnlt : ¬ b.deg k < (if k < k then (2 ^ k : ℤ) else 0) := by simp [h0]
            rw [dif_neg hnlt, map_zero]
            split_ifs <;> simp [eps_sq]
          · have hiff : k < n + 1 ↔ k < n := by omega
            have hdeg : (pLiftBasis b h0).deg k = b.deg k := rfl
            by_cases hlt : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)
            · have hlt' : (pLiftBasis b h0).deg k < (if k < n + 1 then (2 ^ k : ℤ) else 0) := by
                simpa [hdeg, hiff] using hlt
              have h0' : (pStep k b hlt).deg n = 0 := by
                simp [pStep, Finsupp.single_eq_of_ne (Ne.symm hkn), h0]
              rw [dif_pos hlt, freeHom_single]; dsimp only [pPfBase]; rw [dif_pos h0', dif_pos hlt',
                Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
              exact congrArg (fun z : PBasis (n + 1) (m + 1) =>
                Finsupp.single (⟨z⟩ : ULift (PBasis (n + 1) (m + 1))) (eps.{u} n * eps.{u} k))
                (pBasis_ext rfl)
            · have hlt' : ¬ (pLiftBasis b h0).deg k < (if k < n + 1 then (2 ^ k : ℤ) else 0) := by
                simpa [hdeg, hiff] using hlt
              rw [dif_neg hlt, dif_neg hlt', map_zero, smul_zero]
        · rw [Finset.sum_insert hnin]
          have hdiag : (eps.{u} n •
              if hk : (pLiftBasis b h0).deg n < (if n < n + 1 then (2 ^ n : ℤ) else 0)
              then Finsupp.single (⟨pStep n (pLiftBasis b h0) hk⟩ : ULift (PBasis (n + 1) (m + 1)))
                (eps.{u} n) else 0) = 0 := by
            split_ifs <;> simp [eps_sq]
          rw [hdiag, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≠ n := fun h => hnin (h ▸ hk)
          have hiff : k < n + 1 ↔ k < n := by omega
          by_cases hlt : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)
          · have hlt' : (pLiftBasis b h0).deg k < (if k < n + 1 then (2 ^ k : ℤ) else 0) := by
              simpa [pLiftBasis, hiff] using hlt
            have h0' : (pStep k b hlt).deg n = 0 := by
              simp [pStep, Finsupp.single_eq_of_ne (Ne.symm hkn), h0]
            rw [dif_pos hlt, freeHom_single]; dsimp only [pPfBase]; rw [dif_pos h0', dif_pos hlt',
              Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
            exact congrArg (fun z : PBasis (n + 1) (m + 1) =>
              Finsupp.single (⟨z⟩ : ULift (PBasis (n + 1) (m + 1))) (eps.{u} n * eps.{u} k))
              (pBasis_ext rfl)
          · have hlt' : ¬ (pLiftBasis b h0).deg k < (if k < n + 1 then (2 ^ k : ℤ) else 0) := by
              simpa [pLiftBasis, hiff] using hlt
            rw [dif_neg hlt, dif_neg hlt', map_zero, smul_zero]
      · rw [dif_neg h0, map_zero]
        have hneg : b.deg n < 0 := by
          have := b.le_bound n; simp at this; omega
        unfold pDiffBase
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hlt : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)
        · rw [dif_pos hlt, freeHom_single]; dsimp only [pPfBase]
          by_cases hkn : k = n
          · subst hkn
            by_cases h0' : (pStep k b hlt).deg k = 0
            · rw [dif_pos h0', Finsupp.smul_single, smul_eq_mul, eps_sq, Finsupp.single_zero]
            · rw [dif_neg h0', smul_zero]
          · have hne0 : (pStep k b hlt).deg n ≠ 0 := by
              simp [pStep, Finsupp.single_eq_of_ne (Ne.symm hkn)]; omega
            rw [dif_neg hne0, smul_zero]
        · rw [dif_neg hlt, map_zero])

/-- Any cochain map from `PComplex (n + 1)` to a complex killed by `eps n` vanishes on `Pf n`. -/
private def pMk (n : ℕ) (m : ℤ) (z : FreeR.{u} (PBasis n m)) : (PComplex.{u} n).X m := z
private lemma pMk_zero (n : ℕ) (m : ℤ) : pMk.{u} n m 0 = 0 := rfl
private lemma pMk_add (n : ℕ) (m : ℤ) (a b : FreeR.{u} (PBasis n m)) :
    pMk.{u} n m (a + b) = pMk.{u} n m a + pMk.{u} n m b := rfl
private lemma pMk_smul (n : ℕ) (m : ℤ) (r : RingR.{u}) (a : FreeR.{u} (PBasis n m)) :
    pMk.{u} n m (r • a) = r • pMk.{u} n m a := rfl

private lemma Pf_comp_eq_zero (n : ℕ) {L : CochainComplex A₀.{u} ℤ}
    (hL : ∀ m : ℤ, ∀ y : L.X m, eps.{u} n • y = 0)
    (γ : PComplex.{u} (n + 1) ⟶ L) : Pf.{u} n ≫ γ = 0 := by
  apply HomologicalComplex.Hom.ext; funext m
  have hfm : freeHom.{u} (pPfBase n m) ≫ γ.f m = 0 := by
    refine free_ext fun b => ?_
    change γ.f m (freeHom.{u} (pPfBase n m) (Finsupp.single ⟨b⟩ 1)) = 0
    rw [freeHom_single, one_smul]; unfold pPfBase
    by_cases h0 : b.deg n = 0
    · rw [dif_pos h0]
      have hsm : (Finsupp.single (⟨pLiftBasis b h0⟩ : ULift (PBasis (n + 1) m)) (eps.{u} n)) =
          eps.{u} n • Finsupp.single ⟨pLiftBasis b h0⟩ 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      change γ.f m (pMk.{u} (n + 1) m (Finsupp.single ⟨pLiftBasis b h0⟩ (eps.{u} n))) = 0
      rw [hsm, pMk_smul, (γ.f m).hom.map_smul, hL]
    · rw [dif_neg h0]; exact map_zero (γ.f m).hom
  exact hfm

/-- Augmentation `PPi n : PComplex n ⟶ CComplex n` (a quasi-isomorphism). -/
private def pToCBasis {n : ℕ} {m : ℤ} (b : PBasis n m) (hg : ∀ k, n ≤ k → b.deg k = 0) :
    CBasis n m :=
  ⟨{ deg := Finsupp.onFinset (Finset.range n) (fun k => (b.deg k).toNat) fun k hk => by
       rw [Finset.mem_range]; by_contra hge
       rw [hg k (by omega)] at hk; simp at hk
     nbit := Finset.range n
     deg_le := fun k => by
       dsimp
       by_cases hkn : k < n
       · have h1 := b.le_bound k; rw [if_pos hkn] at h1
         exact Int.toNat_le.mpr h1
       · rw [hg k (by omega)]; simp
     sum_deg := by
       have hsupp : b.deg.support ⊆ Finset.range n := fun k hk => by
         rw [Finset.mem_range]; by_contra hge
         exact (Finsupp.mem_support_iff.mp hk) (hg k (by omega))
       let df : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range n) (fun k => (b.deg k).toNat) fun k hk => by
         rw [Finset.mem_range]; by_contra hge; rw [hg k (by omega)] at hk; simp at hk
       have hL : (df.sum fun _ d => (d : ℤ)) = ∑ k ∈ Finset.range n, ((b.deg k).toNat : ℤ) :=
         Finset.sum_subset Finsupp.support_onFinset_subset
           (fun k _ hnk => by
             have h0 : df k = 0 := Finsupp.notMem_support_iff.mp hnk
             exact congrArg (Nat.cast (R := ℤ)) h0)
       have hR : (∑ k ∈ Finset.range n, b.deg k) = m :=
         (Finset.sum_subset hsupp (fun k _ hnk => Finsupp.notMem_support_iff.mp hnk)).symm.trans
           b.sum_deg
       refine hL.trans (Eq.trans ?_ hR)
       refine Finset.sum_congr rfl fun k hk => ?_
       have h2 := b.ge_zero k (Finset.mem_range.mp hk); omega },
   ⟨fun k hk => by
      by_contra hge
      exact (Finsupp.mem_support_iff.mp hk) (by
        dsimp only [Finsupp.onFinset_apply]; rw [hg k (by omega)]; rfl),
    fun k hk => Finset.mem_range.mp hk⟩⟩

private def pPiBase (n : ℕ) (m : ℤ) (b : PBasis n m) : (CComplex.{u} n).X m :=
  by classical exact if hg : ∀ k, n ≤ k → b.deg k = 0 then ⟨Finsupp.single (pToCBasis b hg) 1⟩ else 0

private lemma pPi_monoR (n : ℕ) (m : ℤ) (b : PBasis n m) (I : Finset ℕ) :
    (monoR.{u} I • pPiBase.{u} n m b).down =
      letI := Classical.propDecidable
      if h : (∀ k, n ≤ k → b.deg k = 0) ∧ I ⊆ Finset.range n then
        Finsupp.single ⟨⟨(pToCBasis b h.1).1.deg, Finset.range n \ I,
          (pToCBasis b h.1).1.deg_le, (pToCBasis b h.1).1.sum_deg⟩,
          ⟨(pToCBasis b h.1).2.1, fun _ hk => Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1⟩⟩ 1
      else 0 := by
  have hact_sdiff : ∀ (hg : ∀ k, n ≤ k → b.deg k = 0) (l : List ℕ),
      (actList (cSpecN.{u} n m) l ⟨Finsupp.single (pToCBasis b hg) 1⟩).down =
        if ∀ k ∈ l, k < n then
          if l.Nodup then
            Finsupp.single ⟨⟨(pToCBasis b hg).1.deg, Finset.range n \ l.toFinset,
              (pToCBasis b hg).1.deg_le, (pToCBasis b hg).1.sum_deg⟩,
              ⟨(pToCBasis b hg).2.1,
               fun k hk => Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1⟩⟩ 1
          else 0
        else 0 := by
    intro hg l
    induction l with
    | nil =>
      simp only [actList, AddMonoidHom.id_apply, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.nodup_nil, if_true, List.toFinset_nil, Finset.sdiff_empty]
      exact congrArg (fun z : CBasis n m => Finsupp.single z (1 : ZMod 2)) (Subtype.ext (ccolimBasis_ext rfl rfl))
    | cons k l ih =>
      simp only [actList, AddMonoidHom.comp_apply]
      have hprev : actList (cSpecN.{u} n m) l ⟨Finsupp.single (pToCBasis b hg) 1⟩ =
          ⟨(actList (cSpecN.{u} n m) l ⟨Finsupp.single (pToCBasis b hg) 1⟩).down⟩ := rfl
      rw [hprev, ih]
      by_cases hl : ∀ j ∈ l, j < n
      · rw [if_pos hl]
        by_cases hnd : l.Nodup
        · rw [if_pos hnd]
          have hinc := cInc_f2Lift.{u} (cActBase k)
            (fun a d hd => by
              dsimp only [cActBase] at hd
              by_cases hka : k ∈ a.1.nbit
              · rw [if_pos hka] at hd
                have hdeq : d = cEraseBit k a.1 :=
                  Finset.mem_singleton.mp (Finsupp.support_single_subset hd)
                subst hdeq
                exact ⟨a.2.1, fun j hj => a.2.2 j (Finset.mem_erase.mp hj).2⟩
              · rw [if_neg hka, Finsupp.support_zero] at hd
                exact absurd hd (Finset.notMem_empty d))
            ⟨Finsupp.single ⟨⟨(pToCBasis b hg).1.deg, Finset.range n \ l.toFinset,
              (pToCBasis b hg).1.deg_le, (pToCBasis b hg).1.sum_deg⟩,
              ⟨(pToCBasis b hg).2.1,
               fun j hj => Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1⟩⟩ 1⟩
          apply cInc_injective
          change cInc (f2Lift.{u} (cActBaseN n m k) _).down = _
          rw [cActBaseN, hinc]
          let cb : CBasis n m := ⟨⟨(pToCBasis b hg).1.deg, Finset.range n \ l.toFinset,
            (pToCBasis b hg).1.deg_le, (pToCBasis b hg).1.sum_deg⟩,
            ⟨(pToCBasis b hg).2.1, fun j hj => Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1⟩⟩
          have hc1 : cInc (Finsupp.single cb (1 : ZMod 2)) = Finsupp.single cb.1 1 :=
            Finsupp.mapDomain_single
          change ((cInc (Finsupp.single cb (1 : ZMod 2))).sum fun a c => c • cActBase k a) = _
          rw [hc1, f2_sum_single, one_smul]
          dsimp only [cActBase, cb]
          simp only [Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
          by_cases hkn : k < n
          · have hall' : ∀ j ∈ k :: l, j < n := by
              intro j hj; rcases List.mem_cons.mp hj with rfl | hj
              · exact hkn
              · exact hl j hj
            rw [if_pos hall']
            by_cases hkl : k ∈ l
            · have hnd' : ¬ (k :: l).Nodup := by simp [hkl]
              rw [if_neg (fun h : k < n ∧ ¬ k ∈ l => h.2 hkl), if_neg hnd', map_zero]
            · have hnd' : (k :: l).Nodup := List.nodup_cons.mpr ⟨hkl, hnd⟩
              rw [if_pos ⟨hkn, hkl⟩, if_pos hnd']
              have hms : cInc (Finsupp.single (⟨⟨(pToCBasis b hg).1.deg,
                  Finset.range n \ (k :: l).toFinset, (pToCBasis b hg).1.deg_le,
                  (pToCBasis b hg).1.sum_deg⟩,
                  ⟨(pToCBasis b hg).2.1,
                   fun j hj => Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1⟩⟩ : CBasis n m) 1) =
                  Finsupp.single ⟨(pToCBasis b hg).1.deg, Finset.range n \ (k :: l).toFinset,
                    (pToCBasis b hg).1.deg_le, (pToCBasis b hg).1.sum_deg⟩ 1 :=
                Finsupp.mapDomain_single
              rw [hms]
              refine congrArg (fun z : CColimBasis m => Finsupp.single z (1 : ZMod 2))
                (ccolimBasis_ext rfl ?_)
              ext j; simp [cEraseBit]; tauto
          · have hall' : ¬ ∀ j ∈ k :: l, j < n := fun h => hkn (h k List.mem_cons_self)
            rw [if_neg hall', if_neg (fun h : k < n ∧ ¬ k ∈ l => hkn h.1), map_zero]
        · have hnd' : ¬ (k :: l).Nodup := fun h => hnd (List.nodup_cons.mp h).2
          rw [if_neg hnd']
          split_ifs <;> simp [cSpecN, f2Lift]
      · have hall' : ¬ ∀ j ∈ k :: l, j < n := fun h => hl fun j hj => h j (List.mem_cons_of_mem _ hj)
        rw [if_neg hl, if_neg hall']
        simp [cSpecN, f2Lift]
  by_cases hg : ∀ k, n ≤ k → b.deg k = 0
  · have hpb : pPiBase.{u} n m b = ⟨Finsupp.single (pToCBasis b hg) 1⟩ := by
      unfold pPiBase; exact dif_pos hg
    rw [hpb]
    have hsm : cDn (monoR.{u} I • cMk.{u} n m (Finsupp.single (pToCBasis b hg) 1)) =
        (actFinset (cSpecN.{u} n m) I ⟨Finsupp.single (pToCBasis b hg) 1⟩).down :=
      congrArg ULift.down (objOfSpec_monoR_smul (cSpecN.{u} n m) I ⟨Finsupp.single (pToCBasis b hg) 1⟩)
    exact hsm.trans (by
      unfold actFinset
      rw [hact_sdiff hg (I.sort (· ≤ ·))]
      have hnd : (I.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
      have htf : (I.sort (· ≤ ·)).toFinset = I := by ext k; simp
      have hiff : (∀ k ∈ I.sort (· ≤ ·), k < n) ↔ I ⊆ Finset.range n := by
        simp [Finset.subset_iff]
      by_cases hI : I ⊆ Finset.range n
      · rw [if_pos (hiff.mpr hI), if_pos hnd, dif_pos ⟨hg, hI⟩]
        exact congrArg (fun z : CBasis n m => Finsupp.single z (1 : ZMod 2))
          (Subtype.ext (ccolimBasis_ext rfl (by ext j; dsimp only; rw [htf]; simp)))
      · rw [if_neg (mt hiff.mp hI), dif_neg (fun h => hI h.2)])
  · have hpb : pPiBase.{u} n m b = 0 := by unfold pPiBase; exact dif_neg hg
    rw [hpb, smul_zero, dif_neg (fun h => hg h.1)]; rfl

private def PPi (n : ℕ) : PComplex.{u} n ⟶ CComplex.{u} n :=
  mkCochainHom (fun m => freeToMod (pPiBase n m)) fun m => free_ext fun b => by
    have hd1 : (PComplex.{u} n).d m (m + 1) = freeHom.{u} (pDiffBase n m) := mkCochain_d _ _ _ m
    have hd2 : (CComplex.{u} n).d m (m + 1) = cDiffN.{u} n m := mkCochain_d _ _ _ m
    rw [hd1, hd2]
    change freeToMod.{u} (pPiBase n (m + 1)) (freeHom.{u} (pDiffBase n m) (Finsupp.single ⟨b⟩ 1)) =
      cDiffN.{u} n m (freeToMod.{u} (pPiBase n m) (Finsupp.single ⟨b⟩ 1))
    rw [freeHom_single, one_smul, freeToMod_single, one_smul]
    apply ULift.ext; apply cInc_injective
    unfold pDiffBase
    rw [map_sum]
    have hdown_sum : ∀ (s : Finset ℕ) (f : ℕ → (CComplex.{u} n).X (m + 1)),
        cInc (∑ i ∈ s, f i).down = ∑ i ∈ s, cInc (f i).down := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact map_zero cInc
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change cInc ((f a).down + (∑ i ∈ s, f i).down) = _
        rw [map_add, ih]
    rw [hdown_sum]
    by_cases hg : ∀ k, n ≤ k → b.deg k = 0
    · have hpi : pPiBase.{u} n m b = ⟨Finsupp.single (pToCBasis b hg) 1⟩ := dif_pos hg
      rw [hpi]
      change _ = cInc (f2Lift.{u} (cDiffBaseN n m) ⟨Finsupp.single (pToCBasis b hg) 1⟩).down
      rw [cDiffBaseN, cInc_f2Lift]
      have hc1 : cInc (Finsupp.single (pToCBasis b hg) (1 : ZMod 2)) =
          Finsupp.single (pToCBasis b hg).1 1 := Finsupp.mapDomain_single
      change _ = ((cInc (Finsupp.single (pToCBasis b hg) (1 : ZMod 2))).sum
        fun a c => c • cDiffBase a)
      rw [hc1, f2_sum_single, one_smul]
      dsimp only [cDiffBase]
      have hnb : (pToCBasis b hg).1.nbit = Finset.range n := rfl
      rw [hnb]
      have hsupp : pCand n b = Finset.range n := by
        ext k; simp only [pCand, Finset.mem_union, Finset.mem_range, Finsupp.mem_support_iff]
        exact ⟨fun h => h.elim id fun hne => by by_contra hge; exact hne (hg k (by omega)),
               Or.inl⟩
      rw [hsupp]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hdk : ((pToCBasis b hg).1.deg k : ℤ) = b.deg k := by
        have := b.ge_zero k hkn; dsimp [pToCBasis]; omega
      by_cases hlt : b.deg k < (2 ^ k : ℤ)
      · have hlt1 : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) := by rwa [if_pos hkn]
        have hlt2 : (pToCBasis b hg).1.deg k < 2 ^ k := by
          have : ((pToCBasis b hg).1.deg k : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
            push_cast; rwa [hdk]
          exact Int.ofNat_lt.mp this
        rw [dif_pos hlt1, dif_pos hlt2, freeToMod_single, eps_eq_monoR, pPi_monoR]
        have hg' : ∀ j, n ≤ j → (pStep k b hlt1).deg j = 0 := fun j hj => by
          change b.deg j + Finsupp.single k (1 : ℤ) j = 0
          rw [hg j hj, Finsupp.single_eq_of_ne (by omega : j ≠ k), add_zero]
        have hsub' : ({k} : Finset ℕ) ⊆ Finset.range n := Finset.singleton_subset_iff.mpr hk
        rw [dif_pos ⟨hg', hsub'⟩]
        have hms : ∀ z : CBasis n (m + 1), cInc (Finsupp.single z (1 : ZMod 2)) =
            Finsupp.single z.1 1 := fun _ => Finsupp.mapDomain_single
        refine (hms _).trans ?_
        refine congrArg (fun z => Finsupp.single z 1) (ccolimBasis_ext ?_ ?_)
        · ext j; dsimp only [pToCBasis, cStep, pStep, Finsupp.onFinset_apply]
          change (b.deg j + Finsupp.single k (1 : ℤ) j).toNat =
            (b.deg j).toNat + Finsupp.single k (1 : ℕ) j
          by_cases hjk : j = k
          · subst hjk; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
            have hge := b.ge_zero j hkn; omega
          · rw [Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_of_ne hjk, add_zero, add_zero]
        · ext j; rw [show (cStep k (pToCBasis b hg).1 hlt2).nbit =
            (pToCBasis b hg).1.nbit.erase k from rfl, hnb]
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_range, Finset.mem_singleton]
          tauto
      · have hlt1 : ¬ b.deg k < (if k < n then (2 ^ k : ℤ) else 0) := by rwa [if_pos hkn]
        have hlt2 : ¬ (pToCBasis b hg).1.deg k < 2 ^ k := fun h2 => hlt (by
          have : ((pToCBasis b hg).1.deg k : ℤ) < ((2 ^ k : ℕ) : ℤ) := Int.ofNat_lt.mpr h2
          push_cast at this; rwa [← hdk])
        rw [dif_neg hlt1, dif_neg hlt2, (freeToMod.{u} (pPiBase n (m + 1))).hom.map_zero]
        exact map_zero cInc
    · have hpi : pPiBase.{u} n m b = 0 := dif_neg hg
      have hr0 : cInc (cDn ((cDiffN.{u} n m) (0 : objOfSpec (cSpecN.{u} n m)))) = 0 := by
        rw [map_zero]; exact map_zero cInc
      rw [hpi]; change _ = cInc (cDn ((cDiffN.{u} n m) (0 : objOfSpec (cSpecN.{u} n m))))
      rw [hr0]
      push Not at hg
      rcases hg with ⟨k₀, hk₀_ge, hk₀_ne⟩
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hlt : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)
      · rw [dif_pos hlt]
        have hterm : cDn (freeToMod.{u} (pPiBase n (m + 1))
            (Finsupp.single ⟨pStep k b hlt⟩ (eps.{u} k))) = 0 := by
          rw [freeToMod_single, eps_eq_monoR]
          change (monoR.{u} {k} • pPiBase.{u} n (m + 1) (pStep k b hlt)).down = 0
          rw [pPi_monoR, dif_neg]
          rintro ⟨h1, h2⟩
          have hkn : k < n := Finset.mem_range.mp (h2 (Finset.mem_singleton_self k))
          have := h1 k₀ hk₀_ge
          simp [pStep, Finsupp.single_eq_of_ne (by omega : k₀ ≠ k)] at this
          exact hk₀_ne this
        change cInc (cDn (freeToMod.{u} (pPiBase n (m + 1))
          (Finsupp.single ⟨pStep k b hlt⟩ (eps.{u} k)))) = 0
        rw [hterm, map_zero]
      · rw [dif_neg hlt, map_zero]; exact map_zero cInc

private lemma Pf_comp_PPi (n : ℕ) :
    Pf.{u} n ≫ PPi.{u} (n + 1) = PPi.{u} n ≫ Cf.{u} n := by
  apply HomologicalComplex.Hom.ext; funext m
  refine free_ext fun b => ?_
  have hpf : (Pf.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)) =
      pMk.{u} (n + 1) m (pPfBase.{u} n m b) := by
    change freeHom.{u} (pPfBase n m) (Finsupp.single ⟨b⟩ 1) = pPfBase.{u} n m b
    rw [freeHom_single, one_smul]
  have hpi1 : (PPi.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)) = pPiBase.{u} n m b := by
    change freeToMod.{u} (pPiBase n m) (Finsupp.single ⟨b⟩ 1) = _
    rw [freeToMod_single, one_smul]
  change (PPi.{u} (n + 1)).f m ((Pf.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ 1))) =
    (Cf.{u} n).f m ((PPi.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)))
  rw [hpf, hpi1]
  change freeToMod.{u} (pPiBase (n + 1) m) (pPfBase.{u} n m b) = _
  unfold pPfBase
  apply ULift.ext
  by_cases h0 : b.deg n = 0
  · rw [dif_pos h0, freeToMod_single, eps_eq_monoR, pPi_monoR]
    by_cases hg : ∀ k, n ≤ k → b.deg k = 0
    · have hg' : ∀ k, n + 1 ≤ k → (pLiftBasis b h0).deg k = 0 :=
        fun k hk => hg k (by omega)
      have hsub : ({n} : Finset ℕ) ⊆ Finset.range (n + 1) :=
        Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_self n))
      rw [dif_pos ⟨hg', hsub⟩]
      have hpi : pPiBase.{u} n m b = ⟨Finsupp.single (pToCBasis b hg) 1⟩ := dif_pos hg
      change _ = ((Cf.{u} n).f m (pPiBase.{u} n m b)).down
      rw [hpi]
      change _ = ((Finsupp.single (pToCBasis b hg) (1 : ZMod 2)).sum
        fun a c => c • Finsupp.single (cStepLevel a) (1 : ZMod 2))
      rw [f2_sum_single, one_smul]
      refine congrArg (fun z => Finsupp.single z 1) (Subtype.ext (ccolimBasis_ext ?_ ?_))
      · ext k; dsimp only [pToCBasis, pLiftBasis, cStepLevel, Finsupp.onFinset_apply]
      · ext k; dsimp only [cStepLevel, pToCBasis]
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]; omega
    · have hnot : ¬ ((∀ k, n + 1 ≤ k → (pLiftBasis b h0).deg k = 0) ∧
          ({n} : Finset ℕ) ⊆ Finset.range (n + 1)) := by
        rintro ⟨h1, _⟩; apply hg; intro k hk
        by_cases hkn : k = n
        · subst hkn; exact h0
        · exact h1 k (by omega)
      rw [dif_neg hnot]
      change 0 = ((Cf.{u} n).f m (pPiBase.{u} n m b)).down
      rw [show pPiBase.{u} n m b = 0 from dif_neg hg, map_zero]; rfl
  · rw [dif_neg h0, map_zero]
    have hng : ¬ ∀ k, n ≤ k → b.deg k = 0 := fun h => h0 (h n le_rfl)
    change (0 : CBasis (n + 1) m →₀ ZMod 2) = ((Cf.{u} n).f m (pPiBase.{u} n m b)).down
    rw [show pPiBase.{u} n m b = 0 from dif_neg hng, map_zero]; rfl

private lemma PPi_surjective (n : ℕ) (m : ℤ) : Function.Surjective ((PPi.{u} n).f m) := by
  intro y
  have hbasis : ∀ c : CBasis n m, ∃ x : (PComplex.{u} n).X m,
      (PPi.{u} n).f m x = ⟨Finsupp.single c 1⟩ := by
    intro c
    let b : PBasis n m :=
      { deg := c.1.deg.mapRange (fun d : ℕ => (d : ℤ)) rfl
        le_bound := fun k => by
          by_cases hkn : k < n
          · rw [if_pos hkn]; rw [Finsupp.mapRange_apply]; exact_mod_cast c.1.deg_le k
          · rw [if_neg hkn]
            have : c.1.deg k = 0 := by
              by_contra hne; exact hkn (c.2.1 k (Finsupp.mem_support_iff.mpr hne))
            simp [this]
        ge_zero := fun k _ => by simp
        sum_deg := by
          rw [Finsupp.sum_mapRange_index (fun _ => rfl), c.1.sum_deg] }
    let I : Finset ℕ := Finset.range n \ c.1.nbit
    refine ⟨Finsupp.single ⟨b⟩ (monoR.{u} I), ?_⟩
    apply ULift.ext
    have hfm : (PPi.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I))) =
        monoR.{u} I • pPiBase.{u} n m b :=
      freeToMod_single (pPiBase.{u} n m) b (monoR.{u} I)
    change cDn ((PPi.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I)))) = Finsupp.single c 1
    rw [hfm]; exact (pPi_monoR n m b I).trans (by
      have hg : ∀ k, n ≤ k → b.deg k = 0 := fun k hk => by
        have : c.1.deg k = 0 := by
          by_contra hne; have := c.2.1 k (Finsupp.mem_support_iff.mpr hne); omega
        simp [b, this]
      have hI : I ⊆ Finset.range n := Finset.sdiff_subset
      rw [dif_pos ⟨hg, hI⟩]
      refine congrArg (fun z => Finsupp.single z 1) (Subtype.ext (ccolimBasis_ext ?_ ?_))
      · ext k; dsimp only [pToCBasis, Finsupp.onFinset_apply, b]
        rw [Finsupp.mapRange_apply]; exact Int.toNat_natCast _
      · ext k; dsimp only [pToCBasis, I]
        simp only [Finset.mem_sdiff, Finset.mem_range]
        exact ⟨fun h => Classical.not_not.mp fun hnk => h.2 ⟨h.1, hnk⟩,
               fun hk => ⟨c.2.2 k hk, fun h => h.2 hk⟩⟩)
  let ty : CBasis n m →₀ ZMod 2 := ULift.down y
  change ∃ x, (PPi.{u} n).f m x = cMk.{u} n m ty
  refine Finsupp.induction ty ⟨0, map_zero _⟩ fun c a s _ _ ih => ?_
  rcases ih with ⟨xs, hxs⟩
  rcases zmod2_cases a with rfl | rfl
  · refine ⟨xs, ?_⟩; rw [Finsupp.single_zero, zero_add]; exact hxs
  · obtain ⟨xc, hxc⟩ := hbasis c
    exact ⟨xc + xs, by rw [cMk_add, map_add, hxs]; exact congrArg (· + cMk.{u} n m s) hxc⟩

/-- Contracting homotopy on `ker (PPi n)` proving `ker (PPi n)` is exact in every degree. -/
private def pBadSet (n : ℕ) {m : ℤ} (b : PBasis n m) (I : Finset ℕ) : Finset ℕ :=
  (I ∪ b.deg.support).filter fun k => n ≤ k ∧ (k ∈ I ∨ b.deg k < 0)

private lemma mem_pBadSet (n : ℕ) {m : ℤ} (b : PBasis n m) (I : Finset ℕ) (k : ℕ) :
    k ∈ pBadSet n b I ↔ n ≤ k ∧ (k ∈ I ∨ b.deg k < 0) := by
  unfold pBadSet
  simp only [Finset.mem_filter, Finset.mem_union, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  rintro ⟨_, h | h⟩
  · exact Or.inl h
  · exact Or.inr (by omega)

private lemma pBadSet_nonempty_iff (n : ℕ) {m : ℤ} (b : PBasis n m) (I : Finset ℕ) :
    (pBadSet n b I).Nonempty ↔ ¬ ((∀ k, n ≤ k → b.deg k = 0) ∧ I ⊆ Finset.range n) := by
  simp only [Finset.Nonempty, mem_pBadSet, Finset.subset_iff, Finset.mem_range]
  constructor
  · rintro ⟨k, hge, hkI | hlt⟩ ⟨h1, h2⟩
    · have := h2 hkI; omega
    · have := h1 k hge; omega
  · intro h
    by_cases h1 : ∀ k, n ≤ k → b.deg k = 0
    · have h2 : ¬ ∀ k ∈ I, k < n := fun h2 => h ⟨h1, h2⟩
      push Not at h2; rcases h2 with ⟨k, hkI, hge⟩
      exact ⟨k, hge, Or.inl hkI⟩
    · push Not at h1; rcases h1 with ⟨k, hge, hne⟩
      have hle := b.le_bound k; rw [if_neg (by omega)] at hle
      exact ⟨k, hge, Or.inr (by omega)⟩

private def pUnstep {n : ℕ} {m : ℤ} (k : ℕ) (b : PBasis n m) (hge : n ≤ k) :
    PBasis n (m - 1) where
  deg := b.deg - Finsupp.single k 1
  le_bound j := by
    have := b.le_bound j
    by_cases hjk : j = k
    · subst hjk; simp; split_ifs at this ⊢ <;> omega
    · simp [Finsupp.single_eq_of_ne hjk]; exact this
  ge_zero j hj := by
    have hjk : k ≠ j := by omega
    simpa [Finsupp.single_eq_of_ne (Ne.symm hjk)] using b.ge_zero j hj
  sum_deg := by
    rw [sub_eq_add_neg, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      b.sum_deg, ← Finsupp.single_neg, Finsupp.sum_single_index rfl]
    omega

private def pCast {n : ℕ} {m₁ m₂ : ℤ} (h : m₁ = m₂) (b : PBasis n m₁) : PBasis n m₂ :=
  ⟨b.deg, b.le_bound, b.ge_zero, b.sum_deg.trans h⟩

private def pHomotopyPair (n : ℕ) (m : ℤ) (b : PBasis n m) (I : Finset ℕ) :
    FreeR.{u} (PBasis n (m - 1)) :=
  if hne : (pBadSet n b I).Nonempty then
    let k₀ := (pBadSet n b I).min' hne
    have hge : n ≤ k₀ := ((mem_pBadSet n b I k₀).mp (Finset.min'_mem _ hne)).1
    if k₀ ∈ I then Finsupp.single ⟨pUnstep k₀ b hge⟩ (monoR.{u} (I.erase k₀)) else 0
  else 0

private def pHomotopy (n : ℕ) (m : ℤ) (x : (PComplex.{u} n).X m) : (PComplex.{u} n).X (m - 1) :=
  x.sum fun b r => r.down.sum fun I a =>
    if a = 0 then 0 else pHomotopyPair.{u} n m b.down I

private lemma pHomotopy_add (n : ℕ) (m : ℤ) (x y : (PComplex.{u} n).X m) :
    pHomotopy.{u} n m (x + y) = pHomotopy.{u} n m x + pHomotopy.{u} n m y := by
  unfold pHomotopy
  refine Finsupp.sum_add_index' (fun _ => by simp) fun b r₁ r₂ => ?_
  change (r₁.down + r₂.down).sum _ = r₁.down.sum _ + r₂.down.sum _
  exact Finsupp.sum_add_index' (fun _ => if_pos rfl)
    (fun _ a₁ a₂ => zmod2_smul_add ringR_smul_self a₁ a₂ _)

private lemma pHomotopy_in_ker (n : ℕ) (m : ℤ) (x : (PComplex.{u} n).X m) :
    (PPi.{u} n).f (m - 1) (pHomotopy.{u} n m x) = 0 := by
  let x0 : FreeR.{u} (PBasis n m) := x
  change (PPi.{u} n).f (m - 1) (x0.sum fun b r => r.down.sum fun I a =>
    if a = 0 then (0 : (PComplex.{u} n).X (m - 1))
    else pMk.{u} n (m - 1) (pHomotopyPair.{u} n m b.down I)) = 0
  rw [map_finsuppSum]
  refine finsupp_sum_eq_zero _ _ fun b _ => ?_
  rw [map_finsuppSum]
  refine finsupp_sum_eq_zero _ _ fun I _ => ?_
  by_cases ha : (x0 b).down I = 0
  · rw [if_pos ha]; exact map_zero ((PPi.{u} n).f (m - 1)).hom
  · rw [if_neg ha]
    classical
    by_cases hne : (pBadSet n b.down I).Nonempty
    · let k₀ := (pBadSet n b.down I).min' hne
      have hge : n ≤ k₀ := ((mem_pBadSet n b.down I k₀).mp (Finset.min'_mem _ hne)).1
      by_cases hkI : k₀ ∈ I
      · have hp : pHomotopyPair.{u} n m b.down I =
            Finsupp.single ⟨pUnstep k₀ b.down hge⟩ (monoR.{u} (I.erase k₀)) := by
          unfold pHomotopyPair; rw [dif_pos hne]; exact if_pos hkI
        change (PPi.{u} n).f (m - 1) (pHomotopyPair.{u} n m b.down I : (PComplex.{u} n).X (m - 1)) = 0
        rw [hp]
        apply ULift.ext
        change (freeToMod (pPiBase n (m - 1)) _).down = 0
        rw [freeToMod_single, pPi_monoR, dif_neg]
        rintro ⟨h1, _⟩
        have hle := b.down.le_bound k₀; rw [if_neg (by omega)] at hle
        have h0 := h1 k₀ hge
        simp [pUnstep] at h0; omega
      · have hp : pHomotopyPair.{u} n m b.down I = 0 := by
          unfold pHomotopyPair; rw [dif_pos hne]; exact if_neg hkI
        change (PPi.{u} n).f (m - 1) (pHomotopyPair.{u} n m b.down I : (PComplex.{u} n).X (m - 1)) = 0
        rw [hp]; exact map_zero _
    · have hp : pHomotopyPair.{u} n m b.down I = 0 := by
        unfold pHomotopyPair; exact dif_neg hne
      change (PPi.{u} n).f (m - 1) (pHomotopyPair.{u} n m b.down I : (PComplex.{u} n).X (m - 1)) = 0
      rw [hp]; exact map_zero _

private lemma pKer_iff (n : ℕ) (m : ℤ) (x : (PComplex.{u} n).X m) :
    (PPi.{u} n).f m x = 0 ↔
      ∀ (b : PBasis n m) (I : Finset ℕ),
        ¬ (pBadSet n b I).Nonempty → (Finsupp.toFun (x : FreeR.{u} (PBasis n m)) ⟨b⟩).down I = 0 := by
  let x0 : FreeR.{u} (PBasis n m) := x
  have hpi_x : ((PPi.{u} n).f m x).down =
      x0.sum fun b r => r.down.sum fun I a =>
        if a = 0 then 0 else (monoR.{u} I • pPiBase.{u} n m b.down).down := by
    let pif : FreeR.{u} (PBasis n m) → (CBasis n m →₀ ZMod 2) :=
      fun z => cDn ((PPi.{u} n).f m (pMk.{u} n m z))
    have hpif_add : ∀ z₁ z₂, pif (z₁ + z₂) = pif z₁ + pif z₂ := fun z₁ z₂ => by
      dsimp only [pif]; rw [pMk_add, map_add]; rfl
    let ψ : ULift.{u} (PBasis n m) → Finset ℕ → (CBasis n m →₀ ZMod 2) :=
      fun w I => cDn (monoR.{u} I • pPiBase.{u} n m w.down)
    change pif x0 = x0.sum fun w r => r.down.sum fun I a => if a = 0 then 0 else ψ w I
    refine Finsupp.induction x0 (by
      rw [Finsupp.sum_zero_index]; dsimp only [pif]; rw [pMk_zero, map_zero]; rfl)
      fun ⟨b⟩ r s hb _ ih => ?_
    have hz2 : ∀ v : CBasis n m →₀ ZMod 2, v + v = 0 := fun v => by ext c; exact zmod2_add_self _
    have hsum_add : ((Finsupp.single (⟨b⟩ : ULift.{u} (PBasis n m)) r + s).sum
        fun w r' => r'.down.sum fun I a => if a = 0 then (0 : CBasis n m →₀ ZMod 2) else ψ w I) =
        ((Finsupp.single (⟨b⟩ : ULift.{u} (PBasis n m)) r).sum
          fun w r' => r'.down.sum fun I a => if a = 0 then 0 else ψ w I) +
        (s.sum fun w r' => r'.down.sum fun I a => if a = 0 then 0 else ψ w I) :=
      @Finsupp.sum_add_index' (ULift.{u} (PBasis n m)) RingR.{u} (CBasis n m →₀ ZMod 2) _ _
        (Finsupp.single ⟨b⟩ r) s
        (fun w r' => r'.down.sum fun I a => if a = 0 then 0 else ψ w I)
        (fun _ => Finsupp.sum_zero_index)
        (fun w r₁ r₂ => f2_ite_sum_add.{0} hz2 r₁.down r₂.down (ψ w))
    rw [hpif_add, hsum_add, ih]
    congr 1
    have hpif_s : pif (Finsupp.single ⟨b⟩ r) = cDn (r • pPiBase.{u} n m b) :=
      congrArg cDn (freeToMod_single (pPiBase.{u} n m) b r)
    have hss : ((Finsupp.single (⟨b⟩ : ULift.{u} (PBasis n m)) r).sum
        fun w r' => r'.down.sum fun I a => if a = 0 then (0 : CBasis n m →₀ ZMod 2) else ψ w I) =
        r.down.sum fun I a => if a = 0 then 0 else ψ ⟨b⟩ I :=
      @Finsupp.sum_single_index (ULift.{u} (PBasis n m)) RingR.{u} (CBasis n m →₀ ZMod 2) _ _
        ⟨b⟩ r (fun w r' => r'.down.sum fun I a => if a = 0 then 0 else ψ w I)
        Finsupp.sum_zero_index
    rw [hpif_s, hss]
    have hrt : ∀ q : Finset ℕ →₀ ZMod 2,
        cDn ((⟨q⟩ : RingR.{u}) • pPiBase.{u} n m b) =
          q.sum fun I a => if a = 0 then (0 : CBasis n m →₀ ZMod 2) else ψ ⟨b⟩ I := by
      intro q
      refine Finsupp.induction q (by
        rw [Finsupp.sum_zero_index]
        have h0 : (⟨0⟩ : RingR.{u}) = 0 := rfl
        rw [h0, zero_smul]; rfl) fun I a t _ _ iht => ?_
      have hqa : (⟨Finsupp.single I a + t⟩ : RingR.{u}) = ⟨Finsupp.single I a⟩ + ⟨t⟩ := rfl
      rw [hqa, add_smul, cDn_add, iht, f2_ite_sum_add.{0} hz2, f2_ite_sum_single]
      congr 1
      rcases zmod2_cases a with rfl | rfl
      · rw [if_pos rfl, Finsupp.single_zero]
        have h0 : (⟨0⟩ : RingR.{u}) = 0 := rfl
        rw [h0, zero_smul]; rfl
      · rw [if_neg one_ne_zero]; rfl
    exact hrt r.down
  constructor
  · intro hx b I hgood
    rw [pBadSet_nonempty_iff, not_not] at hgood
    let c : CBasis n m :=
      ⟨⟨(pToCBasis b hgood.1).1.deg, Finset.range n \ I,
        (pToCBasis b hgood.1).1.deg_le, (pToCBasis b hgood.1).1.sum_deg⟩,
       ⟨(pToCBasis b hgood.1).2.1, fun k hk => Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1⟩⟩
    have h0 : ((PPi.{u} n).f m x).down c = 0 := by rw [hx]; rfl
    rw [hpi_x, Finsupp.sum, Finsupp.finsetSum_apply] at h0
    -- Only `(⟨b⟩, I)` contributes to coefficient `c`.
    have heval : ∀ (b' : ULift.{u} (PBasis n m)) (I' : Finset ℕ),
        (monoR.{u} I' • pPiBase.{u} n m b'.down).down c =
          if b' = ⟨b⟩ ∧ I' = I then 1 else 0 := by
      intro ⟨b'⟩ I'
      classical
      rw [pPi_monoR]
      by_cases h' : (∀ k, n ≤ k → b'.deg k = 0) ∧ I' ⊆ Finset.range n
      · rw [dif_pos h']
        by_cases heq : (⟨b'⟩ : ULift.{u} (PBasis n m)) = ⟨b⟩ ∧ I' = I
        · rw [if_pos heq]; rcases heq with ⟨hb', hIeq⟩; cases hb'; subst hIeq
          have hif : ∀ z : CBasis n m, z = c → (Finsupp.single z (1 : ZMod 2)) c = 1 := by
            intro z hz; subst hz; exact Finsupp.single_eq_same
          exact hif _ (Subtype.ext (ccolimBasis_ext rfl (by ext j; dsimp only [c]; simp)))
        · rw [if_neg heq, Finsupp.single_apply, if_neg]
          intro hc
          apply heq
          have hcd : (pToCBasis b' h'.1).1.deg = (pToCBasis b hgood.1).1.deg := by
            have h0 := congrArg (fun z : CBasis n m => z.1.deg) hc
            exact h0
          have hcn : Finset.range n \ I' = Finset.range n \ I := by
            ext j
            have hj := Finset.ext_iff.mp (congrArg (fun z : CBasis n m => z.1.nbit) hc) j
            simp only [c, Finset.mem_sdiff, Finset.mem_range] at hj ⊢
            exact hj
          refine ⟨ULift.ext _ _ (pBasis_ext ?_), ?_⟩
          · ext k
            by_cases hkn : k < n
            · have hk : ((b'.deg k).toNat : ℤ) = ((b.deg k).toNat : ℤ) :=
                congrArg (Nat.cast (R := ℤ)) (Finsupp.ext_iff.mp hcd k)
              rw [Int.toNat_of_nonneg (b'.ge_zero k hkn),
                Int.toNat_of_nonneg (b.ge_zero k hkn)] at hk
              exact hk
            · rw [h'.1 k (by omega), hgood.1 k (by omega)]
          · have h1 := Finset.sdiff_sdiff_eq_self h'.2
            have h2 := Finset.sdiff_sdiff_eq_self hgood.2
            rw [← h1, hcn, h2]
      · rw [dif_neg h']
        by_cases heq : (⟨b'⟩ : ULift.{u} (PBasis n m)) = ⟨b⟩ ∧ I' = I
        · rcases heq with ⟨hb', rfl⟩; cases hb'; exact absurd hgood h'
        · rw [if_neg heq]; rfl
    have hterm : ∀ b' : ULift.{u} (PBasis n m),
        ((x0 b').down.sum fun I' a =>
          if a = 0 then (0 : CBasis n m →₀ ZMod 2)
          else (monoR.{u} I' • pPiBase.{u} n m b'.down).down) c =
        if b' = ⟨b⟩ then (x0 ⟨b⟩).down I else 0 := by
      intro b'
      rw [Finsupp.sum, Finsupp.finsetSum_apply]
      by_cases hb' : b' = ⟨b⟩
      · subst hb'; rw [if_pos rfl]
        have : ∀ I' ∈ (x0 ⟨b⟩).down.support,
            (if (x0 ⟨b⟩).down I' = 0 then (0 : CBasis n m →₀ ZMod 2)
             else (monoR.{u} I' • pPiBase.{u} n m b).down) c =
            if I' = I then (x0 ⟨b⟩).down I else 0 := by
          intro I' hI'
          have hne : (x0 ⟨b⟩).down I' ≠ 0 := Finsupp.mem_support_iff.mp hI'
          rw [if_neg hne, heval ⟨b⟩ I']
          rcases zmod2_cases ((x0 ⟨b⟩).down I') with h | h
          · exact absurd h hne
          · by_cases hII : I' = I <;> simp_all
        rw [Finset.sum_congr rfl this]
        by_cases hIm : I ∈ (x0 ⟨b⟩).down.support
        · simp [hIm]
        · simp [Finsupp.notMem_support_iff.mp hIm]
      · rw [if_neg hb']
        refine Finset.sum_eq_zero fun I' _ => ?_
        split_ifs
        · rfl
        · rw [heval b' I', if_neg (fun h => hb' h.1)]
    rw [Finset.sum_congr rfl fun b' _ => hterm b'] at h0
    change (x0 ⟨b⟩).down I = 0
    by_cases hbm : (⟨b⟩ : ULift (PBasis n m)) ∈ x0.support
    · simpa [hbm] using h0
    · rw [Finsupp.notMem_support_iff.mp hbm]; rfl
  · intro hgood
    apply ULift.ext; rw [hpi_x]
    refine finsupp_sum_eq_zero _ _ fun ⟨b⟩ _ => ?_
    refine finsupp_sum_eq_zero _ _ fun I _ => ?_
    split_ifs with ha
    · rfl
    · have hne : (pBadSet n b I).Nonempty := by
        by_contra h; exact ha (hgood b I h)
      rw [pPi_monoR, dif_neg ((pBadSet_nonempty_iff n b I).mp hne)]

private lemma pHomotopy_contract_pair (n : ℕ) (m : ℤ) (b : PBasis n m) (I : Finset ℕ)
    (hne : (pBadSet n b I).Nonempty) :
    (PComplex.{u} n).d (m - 1) m (pMk.{u} n (m - 1) (pHomotopyPair.{u} n m b I)) +
      pMk.{u} n m ((pHomotopy.{u} n (m + 1)
        ((PComplex.{u} n).d m (m + 1) (pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I))))).mapDomain
          (fun z => (⟨pCast (by omega : m + 1 - 1 = m) z.down⟩ : ULift.{u} (PBasis n m)))) =
      pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I)) := by
  have heq1 : m - 1 + 1 = m := by omega
  have heq2 : m + 1 - 1 = m := by omega
  have hd_prev : ∀ y : (PComplex.{u} n).X (m - 1),
      (PComplex.{u} n).d (m - 1) m y =
        Finsupp.mapDomain (fun b : ULift.{u} (PBasis n (m - 1 + 1)) =>
            (⟨pCast heq1 b.down⟩ : ULift.{u} (PBasis n m)))
          (freeHom.{u} (pDiffBase n (m - 1)) y) := by
    intro y
    unfold PComplex mkCochain; dsimp; rw [dif_pos heq1]
    have hcast : ∀ (m₁ m₂ : ℤ) (h : m₁ = m₂) (z : ModuleCat.of RingR.{u} (FreeR.{u} (PBasis n m₁))),
        eqToHom (congrArg (fun t => ModuleCat.of RingR.{u} (FreeR.{u} (PBasis n t))) h) z =
          Finsupp.mapDomain (fun b : ULift.{u} (PBasis n m₁) =>
            (⟨pCast h b.down⟩ : ULift.{u} (PBasis n m₂))) z := by
      intro m₁ m₂ h z; subst h
      have : (fun b : ULift.{u} (PBasis n m₁) => (⟨pCast rfl b.down⟩ : ULift.{u} (PBasis n m₁))) = id := by
        ext ⟨b⟩; exact pBasis_ext rfl
      simp [this]
    exact hcast (m - 1 + 1) m heq1 _
  -- Check identity on each single bad pair `Finsupp.single ⟨b⟩ (monoR I)`.
  let k₀ := (pBadSet n b I).min' hne
  obtain ⟨hk₀_ge, hk₀_or⟩ := (mem_pBadSet n b I k₀).mp (Finset.min'_mem _ hne)
  have hk₀_min : ∀ j, n ≤ j → j < k₀ → j ∉ I ∧ b.deg j = 0 := fun j hnj hjk => by
    have hnb : j ∉ pBadSet n b I := fun h => not_lt_of_ge (Finset.min'_le _ j h) hjk
    rw [mem_pBadSet] at hnb
    have hle := b.le_bound j; rw [if_neg (by omega)] at hle
    exact ⟨fun h => hnb ⟨hnj, Or.inl h⟩, by
      by_contra h0; exact hnb ⟨hnj, Or.inr (by omega)⟩⟩
  have hstep_min : ∀ k : ℕ, k ∉ I →
      ∀ (hlt : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)),
      (pBadSet n (pStep k b hlt) (insert k I)).Nonempty ∧
      ∀ hne', (pBadSet n (pStep k b hlt) (insert k I)).min' hne' = k₀ := by
    intro k hkI hlt
    have hknot : ¬ (n ≤ k ∧ k < k₀) := by
      rintro ⟨hnk, hkk⟩
      have h0 := (hk₀_min k hnk hkk).2
      rw [if_neg (by omega), h0] at hlt; omega
    have hstill : k₀ ∈ pBadSet n (pStep k b hlt) (insert k I) := by
      rw [mem_pBadSet]; refine ⟨hk₀_ge, ?_⟩
      by_cases hkk : k = k₀
      · subst hkk; exact Or.inl (Finset.mem_insert_self _ _)
      · rcases hk₀_or with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr (by simpa [pStep, Finsupp.single_eq_of_ne (Ne.symm hkk)] using h)
    refine ⟨⟨k₀, hstill⟩, fun hne' => le_antisymm
      (Finset.min'_le _ k₀ hstill) (Finset.le_min' _ _ _ fun j hj => ?_)⟩
    by_contra hjlt
    obtain ⟨hnj, hj_or⟩ := (mem_pBadSet _ _ _ _).mp hj
    have hjk : j ≠ k := fun h => hknot (h ▸ ⟨hnj, by omega⟩)
    obtain ⟨hjI, hj0⟩ := hk₀_min j hnj (by omega)
    rcases hj_or with h | h
    · exact hjI (Finset.mem_of_mem_insert_of_ne h hjk)
    · simp [pStep, Finsupp.single_eq_of_ne hjk, hj0] at h
  have hd_single : (PComplex.{u} n).d m (m + 1)
        (pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I))) =
      ∑ k ∈ pCand n b,
        if hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) then
          if k ∈ I then 0
          else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k b hk⟩ (monoR.{u} (insert k I)))
        else 0 := by
    have hd : (PComplex.{u} n).d m (m + 1) = freeHom.{u} (pDiffBase n m) := mkCochain_d _ _ _ m
    rw [hd]; change freeHom.{u} (pDiffBase n m) (Finsupp.single ⟨b⟩ (monoR.{u} I)) = _
    rw [freeHom_single, pDiffBase, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)
    · rw [dif_pos hk, dif_pos hk, Finsupp.smul_single, smul_eq_mul, mul_comm, eps_mul_monoR]
      by_cases hkI : k ∈ I
      · rw [if_pos hkI, if_pos hkI, Finsupp.single_zero]; rfl
      · rw [if_neg hkI, if_neg hkI]; rfl
    · rw [dif_neg hk, dif_neg hk, smul_zero]; rfl
  have hpH_sum : ∀ (s : Finset ℕ) (f : ℕ → (PComplex.{u} n).X (m + 1)),
      pHomotopy.{u} n (m + 1) (∑ i ∈ s, f i) = ∑ i ∈ s, pHomotopy.{u} n (m + 1) (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact Finsupp.sum_zero_index
    | @insert a s ha ih => rw [Finset.sum_insert ha, pHomotopy_add, ih, Finset.sum_insert ha]
  have hpH_single : ∀ (b' : PBasis n (m + 1)) (J : Finset ℕ),
      pHomotopy.{u} n (m + 1) (pMk.{u} n (m + 1) (Finsupp.single ⟨b'⟩ (monoR.{u} J))) =
        pHomotopyPair.{u} n (m + 1) b' J := by
    intro b' J
    change ((Finsupp.single (⟨b'⟩ : ULift (PBasis n (m + 1))) (monoR.{u} J)).sum fun w r =>
      r.down.sum fun I a => if a = 0 then 0 else pHomotopyPair.{u} n (m + 1) w.down I) = _
    rw [Finsupp.sum_single_index (by simp)]
    let tf : Finset ℕ → ZMod 2 → FreeR.{u} (PBasis n (m + 1 - 1)) := fun I a =>
      if a = 0 then 0 else pHomotopyPair.{u} n (m + 1) b' I
    exact (@Finsupp.sum_single_index (Finset ℕ) (ZMod 2) (FreeR.{u} (PBasis n (m + 1 - 1)))
      _ _ J 1 tf (if_pos rfl)).trans (if_neg one_ne_zero)
  have hmap_sum : ∀ (s : Finset ℕ) (f : ℕ → (PComplex.{u} n).X (m + 1 - 1)),
      Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
        (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m))) (∑ i ∈ s, f i) =
      ∑ i ∈ s, Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
        (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m))) (f i) :=
    fun s f => map_sum (Finsupp.mapDomain.addMonoidHom _) f s
  have hpH_eq : Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
        (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m)))
        (pHomotopy.{u} n (m + 1)
          ((PComplex.{u} n).d m (m + 1) (pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I))))) =
      ∑ k ∈ pCand n b, Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
        (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m)))
        (pHomotopy.{u} n (m + 1)
          (if hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) then
            if k ∈ I then 0
            else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k b hk⟩ (monoR.{u} (insert k I)))
          else 0)) := by
    rw [hd_single, hpH_sum]; exact hmap_sum _ _
  rw [hpH_eq]
  by_cases hk₀I : k₀ ∈ I
  · have h1 : pHomotopyPair.{u} n m b I =
        Finsupp.single ⟨pUnstep k₀ b hk₀_ge⟩ (monoR.{u} (I.erase k₀)) := by
      unfold pHomotopyPair; rw [dif_pos hne]; exact if_pos hk₀I
    have hfs : (freeHom.{u} (pDiffBase n (m - 1)))
        (pMk.{u} n (m - 1)
          (Finsupp.single ⟨pUnstep k₀ b hk₀_ge⟩ (monoR.{u} (I.erase k₀)))) =
        monoR.{u} (I.erase k₀) • pDiffBase.{u} n (m - 1) (pUnstep k₀ b hk₀_ge) :=
      freeHom_single _ (pUnstep k₀ b hk₀_ge) _
    rw [h1, hd_prev, hfs]
    unfold pDiffBase
    have hms1 : ∀ (s : Finset ℕ) (f : ℕ → FreeR.{u} (PBasis n (m - 1 + 1))),
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m - 1 + 1)) =>
          (⟨pCast heq1 z.down⟩ : ULift.{u} (PBasis n m))) (∑ i ∈ s, f i) =
        ∑ i ∈ s, Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m - 1 + 1)) =>
          (⟨pCast heq1 z.down⟩ : ULift.{u} (PBasis n m))) (f i) :=
      fun s f => map_sum (Finsupp.mapDomain.addMonoidHom _) f s
    rw [Finset.smul_sum, hms1]
    have hcand_eq : pCand n (pUnstep k₀ b hk₀_ge) = insert k₀ (pCand n b) := by
      ext k; simp only [pCand, pUnstep, Finset.mem_union, Finset.mem_range,
        Finset.mem_insert, Finsupp.mem_support_iff, Finsupp.coe_sub, Pi.sub_apply]
      by_cases hkk : k = k₀
      · rw [hkk]; simp only [Finsupp.single_eq_same, true_or, iff_true]; right
        have hle := b.le_bound k₀; rw [if_neg (by omega)] at hle; omega
      · rw [Finsupp.single_eq_of_ne hkk, sub_zero]
        simp only [hkk, false_or]
    let U := insert k₀ (pCand n b)
    have hext2 : (∑ k ∈ pCand n b,
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
            (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m)))
          (pHomotopy.{u} n (m + 1)
            (if hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) then
              if k ∈ I then 0
              else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k b hk⟩ (monoR.{u} (insert k I)))
            else 0))) =
        ∑ k ∈ U.erase k₀,
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
            (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m)))
          (pHomotopy.{u} n (m + 1)
            (if hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) then
              if k ∈ I then 0
              else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k b hk⟩ (monoR.{u} (insert k I)))
            else 0)) := by
      have herase : U.erase k₀ = (pCand n b).erase k₀ := by
        dsimp [U]
        by_cases h : k₀ ∈ pCand n b
        · rw [Finset.insert_eq_of_mem h]
        · rw [Finset.erase_insert h, Finset.erase_eq_of_notMem h]
      rw [herase]
      by_cases h : k₀ ∈ pCand n b
      · rw [← Finset.add_sum_erase _ _ h]
        have h0 : (if hk : b.deg k₀ < (if k₀ < n then (2 ^ k₀ : ℤ) else 0) then
            if k₀ ∈ I then (0 : (PComplex.{u} n).X (m + 1))
            else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k₀ b hk⟩ (monoR.{u} (insert k₀ I)))
            else 0) = 0 := by
          split_ifs <;> simp_all
        have hp0 : pHomotopy.{u} n (m + 1) 0 = (0 : FreeR.{u} (PBasis n (m + 1 - 1))) :=
          Finsupp.sum_zero_index
        have ht0 : Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
            (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m)))
            (pHomotopy.{u} n (m + 1)
              (if hk : b.deg k₀ < (if k₀ < n then (2 ^ k₀ : ℤ) else 0) then
                if k₀ ∈ I then 0
                else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k₀ b hk⟩ (monoR.{u} (insert k₀ I)))
              else 0)) = 0 := by
          rw [h0, hp0, Finsupp.mapDomain_zero]
        rw [ht0, zero_add]
      · rw [Finset.erase_eq_of_notMem h]
    have hsplit1 : (∑ k ∈ pCand n (pUnstep k₀ b hk₀_ge),
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m - 1 + 1)) =>
            (⟨pCast heq1 z.down⟩ : ULift.{u} (PBasis n m)))
          (monoR.{u} (I.erase k₀) •
            if hk : (pUnstep k₀ b hk₀_ge).deg k < (if k < n then (2 ^ k : ℤ) else 0)
            then Finsupp.single ⟨pStep k (pUnstep k₀ b hk₀_ge) hk⟩ (eps.{u} k) else 0)) =
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m - 1 + 1)) =>
            (⟨pCast heq1 z.down⟩ : ULift.{u} (PBasis n m)))
          (monoR.{u} (I.erase k₀) •
            if hk : (pUnstep k₀ b hk₀_ge).deg k₀ < (if k₀ < n then (2 ^ k₀ : ℤ) else 0)
            then Finsupp.single ⟨pStep k₀ (pUnstep k₀ b hk₀_ge) hk⟩ (eps.{u} k₀) else 0) +
        ∑ k ∈ U.erase k₀,
          Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m - 1 + 1)) =>
              (⟨pCast heq1 z.down⟩ : ULift.{u} (PBasis n m)))
            (monoR.{u} (I.erase k₀) •
              if hk : (pUnstep k₀ b hk₀_ge).deg k < (if k < n then (2 ^ k : ℤ) else 0)
              then Finsupp.single ⟨pStep k (pUnstep k₀ b hk₀_ge) hk⟩ (eps.{u} k) else 0) := by
      rw [hcand_eq]; exact (Finset.add_sum_erase U _ (Finset.mem_insert_self k₀ _)).symm
    change pMk.{u} n m _ + pMk.{u} n m _ = pMk.{u} n m _
    rw [← pMk_add]
    refine congrArg (pMk.{u} n m) ((congrArg₂ (· + ·) hsplit1 hext2).trans ?_)
    have hfirst : Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m - 1 + 1)) =>
          (⟨pCast heq1 z.down⟩ : ULift.{u} (PBasis n m)))
        (monoR.{u} (I.erase k₀) •
          if hk : (pUnstep k₀ b hk₀_ge).deg k₀ < (if k₀ < n then (2 ^ k₀ : ℤ) else 0)
          then Finsupp.single ⟨pStep k₀ (pUnstep k₀ b hk₀_ge) hk⟩ (eps.{u} k₀) else 0) =
        Finsupp.single ⟨b⟩ (monoR.{u} I) := by
      have hlt0 : (pUnstep k₀ b hk₀_ge).deg k₀ < (if k₀ < n then (2 ^ k₀ : ℤ) else 0) := by
        have hle := b.le_bound k₀; rw [if_neg (by omega)] at hle ⊢; simp [pUnstep]; omega
      rw [dif_pos hlt0, Finsupp.smul_single, smul_eq_mul, mul_comm, eps_mul_monoR,
        if_neg (Finset.notMem_erase _ _), Finset.insert_erase hk₀I, Finsupp.mapDomain_single]
      congr 1; apply ULift.ext; apply pBasis_ext
      ext j; simp only [pCast, pStep, pUnstep]
      by_cases hjk : j = k₀
      · subst hjk; simp
      · simp
    rw [hfirst]
    have hmatch : (∑ k ∈ U.erase k₀,
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m - 1 + 1)) =>
            (⟨pCast heq1 z.down⟩ : ULift.{u} (PBasis n m)))
          (monoR.{u} (I.erase k₀) •
            if hk : (pUnstep k₀ b hk₀_ge).deg k < (if k < n then (2 ^ k : ℤ) else 0)
            then Finsupp.single ⟨pStep k (pUnstep k₀ b hk₀_ge) hk⟩ (eps.{u} k) else 0)) =
        ∑ k ∈ U.erase k₀,
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
            (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m)))
          (pHomotopy.{u} n (m + 1)
            (if hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) then
              if k ∈ I then 0
              else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k b hk⟩ (monoR.{u} (insert k I)))
            else 0)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkk : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hdk : (pUnstep k₀ b hk₀_ge).deg k = b.deg k := by
        change b.deg k - Finsupp.single k₀ (1 : ℤ) k = b.deg k
        rw [Finsupp.single_eq_of_ne hkk, sub_zero]
      by_cases hlt : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)
      · have hlt' : (pUnstep k₀ b hk₀_ge).deg k < (if k < n then (2 ^ k : ℤ) else 0) :=
          hdk ▸ hlt
        rw [dif_pos hlt', dif_pos hlt, Finsupp.smul_single, smul_eq_mul, mul_comm, eps_mul_monoR]
        by_cases hkI : k ∈ I
        · have hkIe : k ∈ I.erase k₀ := Finset.mem_erase.mpr ⟨hkk, hkI⟩
          have hp0 : pHomotopy.{u} n (m + 1) 0 = (0 : FreeR.{u} (PBasis n (m + 1 - 1))) :=
            Finsupp.sum_zero_index
          rw [if_pos hkIe, if_pos hkI, Finsupp.single_zero, Finsupp.mapDomain_zero]
          change 0 = Finsupp.mapDomain _ (pHomotopy.{u} n (m + 1) 0)
          rw [hp0, Finsupp.mapDomain_zero]
        · have hkIe : k ∉ I.erase k₀ := fun h => hkI (Finset.mem_of_mem_erase h)
          rw [if_neg hkIe, if_neg hkI, hpH_single, Finsupp.mapDomain_single]
          obtain ⟨hne_s, hmin_s⟩ := hstep_min k hkI hlt
          unfold pHomotopyPair
          rw [dif_pos hne_s]
          have hmk : (pBadSet n (pStep k b hlt) (insert k I)).min' hne_s = k₀ := hmin_s hne_s
          have hmem_s : (pBadSet n (pStep k b hlt) (insert k I)).min' hne_s ∈ insert k I := by
            rw [hmk]; exact Finset.mem_insert_of_mem hk₀I
          rw [if_pos hmem_s, Finsupp.mapDomain_single]
          congr 1
          · apply ULift.ext; apply pBasis_ext
            ext j
            change (b.deg j - Finsupp.single k₀ (1 : ℤ) j) + Finsupp.single k (1 : ℤ) j =
              (b.deg j + Finsupp.single k (1 : ℤ) j) -
                Finsupp.single ((pBadSet n (pStep k b hlt) (insert k I)).min' hne_s) (1 : ℤ) j
            rw [hmk]; omega
          · congr 1; ext j; simp [hmk]; by_cases h1 : j = k <;> by_cases h2 : j = k₀ <;> simp_all
      · have hlt' : ¬ (pUnstep k₀ b hk₀_ge).deg k < (if k < n then (2 ^ k : ℤ) else 0) :=
          hdk ▸ hlt
        have hp0 : pHomotopy.{u} n (m + 1) 0 = (0 : FreeR.{u} (PBasis n (m + 1 - 1))) :=
          Finsupp.sum_zero_index
        rw [dif_neg hlt', dif_neg hlt, smul_zero, Finsupp.mapDomain_zero]
        change 0 = Finsupp.mapDomain _ (pHomotopy.{u} n (m + 1) 0)
        rw [hp0, Finsupp.mapDomain_zero]
    rw [hmatch, add_assoc, ringR_smul_self, add_zero]
  · -- `k₀ ∉ I` and `b.deg k₀ < 0`.
    have hlt0 : b.deg k₀ < (if k₀ < n then (2 ^ k₀ : ℤ) else 0) := by
      rw [if_neg (by omega)]
      exact hk₀_or.resolve_left hk₀I
    have h1 : pHomotopyPair.{u} n m b I = 0 := by
      unfold pHomotopyPair; rw [dif_pos hne]; exact if_neg hk₀I
    rw [h1, pMk_zero, map_zero, zero_add]
    have hk₀_cand : k₀ ∈ pCand n b := mem_pCand_of_lt b hlt0
    rw [← Finset.add_sum_erase _ _ hk₀_cand]
    have hp0 : pHomotopy.{u} n (m + 1) 0 = (0 : FreeR.{u} (PBasis n (m + 1 - 1))) :=
      Finsupp.sum_zero_index
    have hpH_s' : ∀ (b' : PBasis n (m + 1)) (J : Finset ℕ),
        pHomotopy.{u} n (m + 1) (pMk.{u} n (m + 1) (Finsupp.single ⟨b'⟩ (monoR.{u} J))) =
          pHomotopyPair.{u} n (m + 1) b' J := hpH_single
    have hrest : ∑ k ∈ (pCand n b).erase k₀,
        Finsupp.mapDomain (fun z : ULift.{u} (PBasis n (m + 1 - 1)) =>
            (⟨pCast heq2 z.down⟩ : ULift.{u} (PBasis n m)))
          (pHomotopy.{u} n (m + 1)
            (if hk : b.deg k < (if k < n then (2 ^ k : ℤ) else 0) then
              if k ∈ I then 0
              else pMk.{u} n (m + 1) (Finsupp.single ⟨pStep k b hk⟩ (monoR.{u} (insert k I)))
            else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkk : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      by_cases hlt : b.deg k < (if k < n then (2 ^ k : ℤ) else 0)
      · rw [dif_pos hlt]
        by_cases hkI : k ∈ I
        · rw [if_pos hkI]
          change Finsupp.mapDomain _ (pHomotopy.{u} n (m + 1) 0) = 0
          rw [hp0, Finsupp.mapDomain_zero]
        · rw [if_neg hkI, hpH_s']
          obtain ⟨hne_s, hmin_s⟩ := hstep_min k hkI hlt
          unfold pHomotopyPair
          rw [dif_pos hne_s]
          have hnot_s : (pBadSet n (pStep k b hlt) (insert k I)).min' hne_s ∉ insert k I := by
            rw [hmin_s hne_s]; simp [Ne.symm hkk, hk₀I]
          rw [if_neg hnot_s, Finsupp.mapDomain_zero]
      · rw [dif_neg hlt]
        change Finsupp.mapDomain _ (pHomotopy.{u} n (m + 1) 0) = 0
        rw [hp0, Finsupp.mapDomain_zero]
    refine congrArg (pMk.{u} n m) ?_
    rw [hrest, add_zero, dif_pos hlt0, if_neg hk₀I, hpH_s']
    obtain ⟨hne_s, hmin_s⟩ := hstep_min k₀ hk₀I hlt0
    unfold pHomotopyPair
    rw [dif_pos hne_s]
    have hmk : (pBadSet n (pStep k₀ b hlt0) (insert k₀ I)).min' hne_s = k₀ := hmin_s hne_s
    have hmem_s : (pBadSet n (pStep k₀ b hlt0) (insert k₀ I)).min' hne_s ∈ insert k₀ I := by
      rw [hmk]; exact Finset.mem_insert_self _ _
    rw [if_pos hmem_s, Finsupp.mapDomain_single]
    congr 1
    · apply ULift.ext; apply pBasis_ext
      ext j
      change (pStep k₀ b hlt0).deg j -
        Finsupp.single ((pBadSet n (pStep k₀ b hlt0) (insert k₀ I)).min' hne_s) (1 : ℤ) j =
        b.deg j
      rw [hmk]
      change b.deg j + Finsupp.single k₀ (1 : ℤ) j - Finsupp.single k₀ (1 : ℤ) j = b.deg j
      omega
    · simp [hmk, Finset.erase_insert hk₀I]
-- Assemble linearly over all bad `(b, I)` in `x` (good pairs have coefficient `0` by `hker`).

private lemma pHomotopy_contract (n : ℕ) (m : ℤ) (x : (PComplex.{u} n).X m)
    (hker : (PPi.{u} n).f m x = 0) :
    (PComplex.{u} n).d (m - 1) m (pHomotopy.{u} n m x) +
      pMk.{u} n m (Finsupp.mapDomain (fun b : ULift.{u} (PBasis n (m + 1 - 1)) =>
          (⟨pCast (by omega : m + 1 - 1 = m) b.down⟩ : ULift.{u} (PBasis n m)))
        (pHomotopy.{u} n (m + 1) ((PComplex.{u} n).d m (m + 1) x))) = x := by
  have heq2 : m + 1 - 1 = m := by omega
  have hgood0 := (pKer_iff n m x).mp hker
  let x0 : FreeR.{u} (PBasis n m) := x
  have hx_decomp : x0 = x0.sum fun b r => r.down.sum fun I a =>
      if a = 0 then (0 : FreeR.{u} (PBasis n m)) else Finsupp.single b (monoR.{u} I) := by
    conv_lhs => rw [← Finsupp.sum_single x0]
    refine Finsupp.sum_congr fun ⟨b⟩ _ => ?_
    ext ⟨b'⟩; apply RingR.ext; ext J
    simp only [Finsupp.single_apply, Finsupp.sum]
    have hsum_down : ∀ (s : Finset (Finset ℕ)) (f : Finset ℕ → FreeR.{u} (PBasis n m)),
        ((∑ I ∈ s, f I) ⟨b'⟩).down J = ∑ I ∈ s, ((f I) ⟨b'⟩).down J := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert I s hI ihs => rw [Finset.sum_insert hI, Finset.sum_insert hI, ← ihs]; rfl
    rw [hsum_down]
    by_cases hbb : (⟨b⟩ : ULift (PBasis n m)) = ⟨b'⟩
    · cases hbb; simp only [if_true]
      have hterm : ∀ I ∈ (x0 ⟨b⟩).down.support,
          ((if (x0 ⟨b⟩).down I = 0 then (0 : FreeR.{u} (PBasis n m))
            else Finsupp.single ⟨b⟩ (monoR.{u} I)) ⟨b⟩).down J =
          if I = J then (x0 ⟨b⟩).down J else 0 := by
        intro I hI
        have hne := Finsupp.mem_support_iff.mp hI
        rw [if_neg hne, Finsupp.single_eq_same]
        change Finsupp.single I (1 : ZMod 2) J = _
        rcases zmod2_cases ((x0 ⟨b⟩).down I) with h | h
        · exact absurd h hne
        · by_cases hIJ : I = J <;> simp_all
      rw [Finset.sum_congr rfl hterm]
      by_cases hJm : J ∈ (x0 ⟨b⟩).down.support
      · simp [hJm]
      · simp [Finsupp.notMem_support_iff.mp hJm]
    · rw [if_neg hbb]
      symm
      refine Finset.sum_eq_zero fun I _ => ?_
      split_ifs
      · rfl
      · rw [Finsupp.single_apply, if_neg hbb]; rfl
  let castMap : (PComplex.{u} n).X (m + 1 - 1) →+ (PComplex.{u} n).X m :=
    { toFun := fun u => pMk.{u} n m (Finsupp.mapDomain (fun w : ULift.{u} (PBasis n (m + 1 - 1)) =>
          (⟨pCast heq2 w.down⟩ : ULift.{u} (PBasis n m))) u)
      map_zero' := Finsupp.mapDomain_zero
      map_add' := fun _ _ => Finsupp.mapDomain_add }
  let L : (PComplex.{u} n).X m →+ (PComplex.{u} n).X m :=
    { toFun := fun z =>
        (PComplex.{u} n).d (m - 1) m (pHomotopy.{u} n m z) +
          castMap (pHomotopy.{u} n (m + 1) ((PComplex.{u} n).d m (m + 1) z))
      map_zero' := by
        have h1 : pHomotopy.{u} n m 0 = 0 := Finsupp.sum_zero_index
        have h2 : (PComplex.{u} n).d m (m + 1) 0 = 0 := map_zero _
        have h3 : pHomotopy.{u} n (m + 1) 0 = 0 := Finsupp.sum_zero_index
        rw [h1, h2, h3, map_zero, map_zero, add_zero]
      map_add' := fun z₁ z₂ => by
        rw [pHomotopy_add, map_add, map_add, pHomotopy_add, map_add]
        exact add_add_add_comm _ _ _ _ }
  have hxd : x = (x0.sum fun b r => r.down.sum fun I a =>
      if a = 0 then (0 : (PComplex.{u} n).X m)
      else pMk.{u} n m (Finsupp.single b (monoR.{u} I))) := hx_decomp
  suffices hgoal : L x = x from hgoal
  conv_lhs => rw [hxd]
  conv_rhs => rw [hxd]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun ⟨b⟩ _ => ?_
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun I _ => ?_
  by_cases ha : (x0 ⟨b⟩).down I = 0
  · rw [if_pos ha, map_zero]
  · rw [if_neg ha]
    have hbad : (pBadSet n b I).Nonempty := by
      by_contra h; exact ha (hgood0 b I h)
    have hL : L (pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I))) =
        (PComplex.{u} n).d (m - 1) m (pMk.{u} n (m - 1) (pHomotopyPair.{u} n m b I)) +
        castMap (pHomotopy.{u} n (m + 1)
          ((PComplex.{u} n).d m (m + 1) (pMk.{u} n m (Finsupp.single ⟨b⟩ (monoR.{u} I))))) := by
      dsimp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; congr 2
      change ((Finsupp.single (⟨b⟩ : ULift.{u} (PBasis n m)) (monoR.{u} I)).sum fun w r =>
        r.down.sum fun J a => if a = 0 then 0 else pHomotopyPair.{u} n m w.down J) = _
      rw [Finsupp.sum_single_index (by simp)]
      let tf : Finset ℕ → ZMod 2 → FreeR.{u} (PBasis n (m - 1)) := fun J a =>
        if a = 0 then 0 else pHomotopyPair.{u} n m b J
      exact (@Finsupp.sum_single_index (Finset ℕ) (ZMod 2) (FreeR.{u} (PBasis n (m - 1)))
        _ _ I 1 tf (if_pos rfl)).trans (if_neg one_ne_zero)
    exact hL.trans (pHomotopy_contract_pair n m b I hbad)

/-- General criterion: a degreewise surjective cochain map with exact kernel is a `QuasiIso`. -/
private lemma quasiIso_of_surj_of_ker_exact {K L : CochainComplex A₀.{u} ℤ} (f : K ⟶ L)
    (hsurj : ∀ m : ℤ, Function.Surjective (f.f m))
    (hker : ∀ (m : ℤ) (x : K.X m), f.f m x = 0 → K.d m (m + 1) x = 0 →
      ∃ y : K.X (m - 1), f.f (m - 1) y = 0 ∧ K.d (m - 1) m y = x) :
    QuasiIso f := by
  let kerSub : ∀ m : ℤ, Submodule RingR.{u} (K.X m) := fun m => LinearMap.ker (f.f m).hom
  have hker_d : ∀ (i j : ℤ) (x : kerSub i), K.d i j x.1 ∈ kerSub j := by
    intro i j x
    change f.f j (K.d i j x.1) = 0
    have := ConcreteCategory.congr_hom (f.comm i j) x.1
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this, show f.f i x.1 = 0 from x.2, map_zero]
  let N : CochainComplex A₀.{u} ℤ :=
    { X := fun m => ModuleCat.of RingR.{u} (kerSub m)
      d := fun i j => ModuleCat.ofHom
        { toFun := fun x => ⟨K.d i j x.1, hker_d i j x⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun r x => Subtype.ext ((K.d i j).hom.map_smul r x.1) }
      shape := fun i j hij => by
        ext x
        change K.d i j x.1 = 0; rw [K.shape i j hij]; rfl
      d_comp_d' := fun i j k _ _ => by
        ext x
        change ((K.d i j ≫ K.d j k) x.1) = 0; rw [K.d_comp_d]; rfl }
  let ι : N ⟶ K :=
    { f := fun m => ModuleCat.ofHom (kerSub m).subtype
      comm' := fun _ _ _ => rfl }
  have hcomp : ι ≫ f = 0 := by ext m x; exact x.2
  have hse : (ShortComplex.mk ι f hcomp).ShortExact := by
    rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
    intro m
    exact
      { mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr (hsurj m)
        exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => ⟨⟨x, hx⟩, rfl⟩ }
  have hN_exact : ∀ m : ℤ, N.ExactAt m := by
    intro m
    rw [HomologicalComplex.exactAt_iff' N (m - 1) m (m + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro ⟨x, hxf⟩ hxd
    obtain ⟨y, hyf, hyd⟩ := hker m x hxf (congrArg Subtype.val hxd)
    exact ⟨⟨y, hyf⟩, Subtype.ext hyd⟩
  rw [quasiIso_iff]
  intro m
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (HomologicalComplex.homologyMap f m) :=
    (hse.homology_exact₂ m).mono_g
      ((hN_exact m).isZero_homology.eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap f m) :=
    (hse.homology_exact₃ m (m + 1) (by simp)).epi_f
      ((hN_exact (m + 1)).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private lemma PPi_quasiIso (n : ℕ) : QuasiIso (PPi.{u} n) :=
  quasiIso_of_surj_of_ker_exact (PPi.{u} n) (PPi_surjective n) fun m x hxf hxd =>
    ⟨pHomotopy.{u} n m x, pHomotopy_in_ker n m x, by
      have hc := pHomotopy_contract n m x hxf
      have hterm0 : pMk.{u} n m ((pHomotopy.{u} n (m + 1)
          ((PComplex.{u} n).d m (m + 1) x)).mapDomain
          (fun b => (⟨pCast (by omega : m + 1 - 1 = m) b.down⟩ : ULift.{u} (PBasis n m)))) = 0 := by
        rw [hxd]
        have hp0 : pHomotopy.{u} n (m + 1) 0 = (0 : FreeR.{u} (PBasis n (m + 1 - 1))) :=
          Finsupp.sum_zero_index
        change pMk.{u} n m (Finsupp.mapDomain _ (pHomotopy.{u} n (m + 1) 0)) = 0
        rw [hp0, Finsupp.mapDomain_zero]; rfl
      rw [hterm0, add_zero] at hc
      exact hc⟩

/-- Direct sum `PSum = ⨁_n PComplex n` is K-projective, and `PPiSum : PSum ⟶ CSum` is a `QuasiIso`. -/
private def PSum : CochainComplex A₀.{u} ℤ :=
  mkCochain (fun m => ModuleCat.of RingR.{u} (FreeR.{u} (Σ n : ℕ, PBasis n m)))
    (fun m => freeHom fun p =>
      (pDiffBase.{u} p.1 m p.2).mapDomain (fun b => ⟨⟨p.1, b.down⟩⟩))
    (fun m => free_ext fun ⟨n, b⟩ => by
      let emb₁ : ULift.{u} (PBasis n (m + 1)) → ULift.{u} (Σ k, PBasis k (m + 1)) :=
        fun b' => ⟨⟨n, b'.down⟩⟩
      let emb₂ : ULift.{u} (PBasis n (m + 1 + 1)) → ULift.{u} (Σ k, PBasis k (m + 1 + 1)) :=
        fun b' => ⟨⟨n, b'.down⟩⟩
      rw [freeHom_comp_apply]
      have hdd := ConcreteCategory.congr_hom (pDiff_sq.{u} n m) (Finsupp.single ⟨b⟩ 1)
      rw [freeHom_comp_apply] at hdd
      change freeHom.{u} (pDiffBase n (m + 1)) (pDiffBase n m b) = 0 at hdd
      have hmap : ∀ (z : FreeR.{u} (PBasis n (m + 1))),
          freeHom.{u} (fun p : Σ k, PBasis k (m + 1) =>
            (pDiffBase.{u} p.1 (m + 1) p.2).mapDomain
              (fun b' => (⟨⟨p.1, b'.down⟩⟩ : ULift.{u} (Σ k, PBasis k (m + 1 + 1)))))
            (z.mapDomain emb₁) =
          (freeHom.{u} (pDiffBase n (m + 1)) z).mapDomain emb₂ := by
        intro z
        refine Finsupp.induction z (by simp) fun ⟨b'⟩ r s _ _ ih => ?_
        rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add,
          Finsupp.mapDomain_single, freeHom_single, freeHom_single, Finsupp.mapDomain_smul]
      exact (hmap (pDiffBase n m b)).trans (by rw [hdd, Finsupp.mapDomain_zero]; rfl))

private def pSumMk (m : ℤ) (z : FreeR.{u} (Σ n, PBasis n m)) : PSum.{u}.X m := z

private def PIota (n : ℕ) : PComplex.{u} n ⟶ PSum.{u} :=
  mkCochainHom (fun m => freeHom fun b => Finsupp.single ⟨⟨n, b⟩⟩ 1)
    (fun m => free_ext fun b => by
      have hd1 : (PComplex.{u} n).d m (m + 1) = freeHom.{u} (pDiffBase n m) := mkCochain_d _ _ _ m
      have hd2 : PSum.{u}.d m (m + 1) = freeHom.{u} (fun p : Σ k, PBasis k m =>
        (pDiffBase.{u} p.1 m p.2).mapDomain (fun b' => ⟨⟨p.1, b'.down⟩⟩)) := mkCochain_d _ _ _ m
      rw [hd1, hd2]
      change freeHom.{u} (fun b' : PBasis n (m + 1) =>
          Finsupp.single (⟨⟨n, b'⟩⟩ : ULift (Σ k, PBasis k (m + 1))) 1)
          (freeHom.{u} (pDiffBase n m) (Finsupp.single ⟨b⟩ 1)) =
        freeHom.{u} (fun p : Σ k, PBasis k m =>
          (pDiffBase.{u} p.1 m p.2).mapDomain
            (fun b' => (⟨⟨p.1, b'.down⟩⟩ : ULift (Σ k, PBasis k (m + 1)))))
          (freeHom.{u} (fun b' : PBasis n m =>
            Finsupp.single (⟨⟨n, b'⟩⟩ : ULift (Σ k, PBasis k m)) 1) (Finsupp.single ⟨b⟩ 1))
      rw [freeHom_single, one_smul, freeHom_single, one_smul, freeHom_single, one_smul]
      refine Finsupp.induction (pDiffBase.{u} n m b) (by simp) fun ⟨b'⟩ r s _ _ ih => ?_
      rw [map_add, ih, Finsupp.mapDomain_add, freeHom_single, Finsupp.mapDomain_single,
        Finsupp.smul_single, smul_eq_mul, mul_one])

private lemma modHom_smul {X Y : A₀.{u}} (φ : X ⟶ Y) (r : RingR.{u}) (x : X) :
    φ (r • x) = r • φ x :=
  φ.hom.map_smul r x

private lemma modHom_add {X Y : A₀.{u}} (φ : X ⟶ Y) (x y : X) :
    φ (x + y) = φ x + φ y :=
  φ.hom.map_add x y

private lemma modHom_zero {X Y : A₀.{u}} (φ : X ⟶ Y) :
    φ 0 = 0 :=
  φ.hom.map_zero

private lemma freeToMod_mapDomain {α β : Type} {M : A₀.{u}} (f : β → M) (e : α → β)
    (z : FreeR.{u} α) :
    (freeToMod.{u} f).hom (z.mapDomain (fun a => (⟨e a.down⟩ : ULift.{u} β))) =
      (freeToMod.{u} (fun a => f (e a))).hom z := by
  refine Finsupp.induction z (by rw [Finsupp.mapDomain_zero, map_zero, map_zero])
    fun ⟨a⟩ r s _ _ ih => ?_
  rw [Finsupp.mapDomain_add, map_add, map_add, ih, Finsupp.mapDomain_single]
  congr 1
  exact (freeToMod_single f (e a) r).trans (freeToMod_single (fun x => f (e x)) a r).symm

private noncomputable def pSum_homotopy_of_components {L : CochainComplex A₀.{u} ℤ}
    (g : PSum.{u} ⟶ L) (h : ∀ n : ℕ, Homotopy (PIota.{u} n ≫ g) 0) :
    Homotopy g 0 :=
  let sH : ∀ i j : ℤ, PSum.{u}.X i ⟶ L.X j := fun i j =>
    freeToMod fun p : Σ k, PBasis k i =>
      (h p.1).hom i j (pMk.{u} p.1 i (Finsupp.single ⟨p.2⟩ 1))
  { hom := sH
    zero := fun i j hij => free_ext fun p => by
      dsimp only [sH]
      exact (freeToMod_single _ p 1).trans ((one_smul RingR.{u} _).trans
        (by rw [(h p.1).zero i j hij]; rfl))
    comm := fun m => by
      have h1N : dNext m sH = PSum.{u}.d m (m + 1) ≫ sH (m + 1) m :=
        dNext_eq sH (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl)
      have h1P : prevD m sH = sH m (m - 1) ≫ L.d (m - 1) m :=
        prevD_eq sH (show (ComplexShape.up ℤ).Rel (m - 1) m by change m - 1 + 1 = m; omega)
      have h0f : (0 : PSum.{u} ⟶ L).f m = 0 := rfl
      rw [h1N, h1P, h0f, add_zero]
      let rhsF : PSum.{u}.X m ⟶ L.X m :=
        PSum.{u}.d m (m + 1) ≫ sH (m + 1) m + sH m (m - 1) ≫ L.d (m - 1) m
      change g.f m = rhsF
      have hcomp : ∀ n : ℕ, (PIota.{u} n).f m ≫ g.f m = (PIota.{u} n).f m ≫ rhsF := fun n => by
        have hio_sH : ∀ i j : ℤ, (PIota.{u} n).f i ≫ sH i j = (h n).hom i j := fun i j =>
          free_ext fun b => by
            have hi : (PIota.{u} n).f i (pMk.{u} n i (Finsupp.single ⟨b⟩ 1)) =
                pSumMk.{u} i (Finsupp.single ⟨⟨n, b⟩⟩ 1) :=
              (freeHom_single (fun b' : PBasis n i =>
                Finsupp.single (⟨⟨n, b'⟩⟩ : ULift.{u} (Σ k, PBasis k i)) 1) b 1).trans
                (one_smul RingR.{u} _)
            have hs : sH i j (pSumMk.{u} i (Finsupp.single ⟨⟨n, b⟩⟩ 1)) =
                (h n).hom i j (pMk.{u} n i (Finsupp.single ⟨b⟩ 1)) :=
              (freeToMod_single (fun p : Σ k, PBasis k i =>
                (h p.1).hom i j (pMk.{u} p.1 i (Finsupp.single ⟨p.2⟩ 1)))
                (⟨n, b⟩ : Σ k, PBasis k i) 1).trans (one_smul RingR.{u} _)
            exact (congrArg (sH i j) hi).trans hs
        have hcn := (h n).comm m
        rw [dNext_eq (h n).hom (show (ComplexShape.up ℤ).Rel m (m + 1) from rfl),
          prevD_eq (h n).hom
            (show (ComplexShape.up ℤ).Rel (m - 1) m by change m - 1 + 1 = m; omega),
          show (0 : PComplex.{u} n ⟶ L).f m = 0 from rfl, add_zero] at hcn
        dsimp only [rhsF]
        rw [Preadditive.comp_add, ← Category.assoc, (PIota.{u} n).comm m (m + 1),
          Category.assoc, hio_sH (m + 1) m, ← Category.assoc, hio_sH m (m - 1)]
        exact hcn
      refine free_ext fun ⟨n, b⟩ => ?_
      have hio : (PIota.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)) =
          pSumMk.{u} m (Finsupp.single ⟨⟨n, b⟩⟩ 1) :=
        (freeHom_single (fun b' : PBasis n m =>
          Finsupp.single (⟨⟨n, b'⟩⟩ : ULift.{u} (Σ k, PBasis k m)) 1) b 1).trans
          (one_smul RingR.{u} _)
      have hc := ConcreteCategory.congr_hom (hcomp n) (pMk.{u} n m (Finsupp.single ⟨b⟩ 1))
      exact (congrArg (g.f m) hio.symm).trans (hc.trans (congrArg rhsF hio)) }

private lemma pSum_isKProjective : PSum.{u}.IsKProjective :=
  ⟨fun {L} g hL =>
    ⟨pSum_homotopy_of_components g fun n => by
      have hkp : (PComplex.{u} n).IsKProjective := pComplex_isKProjective.{u} n
      exact (hkp.1 (PIota.{u} n ≫ g) hL).some⟩⟩

private def PPiSum : PSum.{u} ⟶ CSum.{u} :=
  mkCochainHom (fun m => freeToMod fun p => (CIota.{u} p.1).f m (pPiBase p.1 m p.2))
    (fun m => free_ext fun ⟨n, b⟩ => by
      have hdS : PSum.{u}.d m (m + 1) = freeHom.{u} (fun p : Σ k, PBasis k m =>
        (pDiffBase.{u} p.1 m p.2).mapDomain (fun b' => ⟨⟨p.1, b'.down⟩⟩)) := mkCochain_d _ _ _ m
      have hdP : (PComplex.{u} n).d m (m + 1) = freeHom.{u} (pDiffBase n m) := mkCochain_d _ _ _ m
      let gsum : ModuleCat.of RingR.{u} (FreeR.{u} (Σ k, PBasis k (m + 1))) ⟶ CSum.{u}.X (m + 1) :=
        freeToMod fun p => (CIota.{u} p.1).f (m + 1) (pPiBase p.1 (m + 1) p.2)
      have hcomm : (CIota.{u} n).f (m + 1) ((PPi.{u} n).f (m + 1)
            ((PComplex.{u} n).d m (m + 1) (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)))) =
          CSum.{u}.d m (m + 1) ((CIota.{u} n).f m
            ((PPi.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)))) :=
        (ConcreteCategory.congr_hom ((PPi.{u} n ≫ CIota.{u} n).comm m (m + 1))
          (pMk.{u} n m (Finsupp.single ⟨b⟩ 1))).symm
      have hpi : (PPi.{u} n).f m (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)) = pPiBase.{u} n m b :=
        (freeToMod_single (pPiBase.{u} n m) b 1).trans (one_smul RingR.{u} _)
      have hdPb : (PComplex.{u} n).d m (m + 1) (pMk.{u} n m (Finsupp.single ⟨b⟩ 1)) =
          pMk.{u} n (m + 1) (pDiffBase.{u} n m b) := by
        rw [hdP]; exact (freeHom_single _ b 1).trans (one_smul RingR.{u} _)
      rw [hpi, hdPb] at hcomm
      have hL1 : PSum.{u}.d m (m + 1) (pSumMk.{u} m (Finsupp.single ⟨⟨n, b⟩⟩ 1)) =
          pSumMk.{u} (m + 1) ((pDiffBase.{u} n m b).mapDomain (fun b' => ⟨⟨n, b'.down⟩⟩)) := by
        rw [hdS]; exact (freeHom_single _ (⟨n, b⟩ : Σ k, PBasis k m) 1).trans (one_smul RingR.{u} _)
      have hR1 : (freeToMod fun p : Σ k, PBasis k m => (CIota.{u} p.1).f m (pPiBase p.1 m p.2))
            (pSumMk.{u} m (Finsupp.single ⟨⟨n, b⟩⟩ 1)) =
          (CIota.{u} n).f m (pPiBase.{u} n m b) :=
        (freeToMod_single _ (⟨n, b⟩ : Σ k, PBasis k m) 1).trans (one_smul RingR.{u} _)
      change gsum (PSum.{u}.d m (m + 1) (pSumMk.{u} m (Finsupp.single ⟨⟨n, b⟩⟩ 1))) =
        CSum.{u}.d m (m + 1) ((freeToMod fun p : Σ k, PBasis k m =>
          (CIota.{u} p.1).f m (pPiBase p.1 m p.2)) (pSumMk.{u} m (Finsupp.single ⟨⟨n, b⟩⟩ 1)))
      rw [hL1, hR1, ← hcomm]
      have hft := freeToMod_mapDomain
        (fun p : Σ k, PBasis k (m + 1) => (CIota.{u} p.1).f (m + 1) (pPiBase p.1 (m + 1) p.2))
        (fun b' : PBasis n (m + 1) => (⟨n, b'⟩ : Σ k, PBasis k (m + 1)))
        (pDiffBase.{u} n m b)
      have heq_hom : freeToMod.{u} (fun b' : PBasis n (m + 1) =>
          (CIota.{u} n).f (m + 1) (pPiBase.{u} n (m + 1) b')) =
          (PPi.{u} n).f (m + 1) ≫ (CIota.{u} n).f (m + 1) :=
        free_ext fun b' => (freeToMod_single _ b' 1).trans ((one_smul RingR.{u} _).trans
          (congrArg ((CIota.{u} n).f (m + 1))
            ((freeToMod_single (pPiBase.{u} n (m + 1)) b' 1).trans (one_smul RingR.{u} _))).symm)
      exact hft.trans (ConcreteCategory.congr_hom heq_hom
        (pMk.{u} n (m + 1) (pDiffBase.{u} n m b))))

private lemma PIota_comp_PPiSum (n : ℕ) : PIota.{u} n ≫ PPiSum.{u} = PPi.{u} n ≫ CIota.{u} n := by
  apply HomologicalComplex.Hom.ext; funext m
  refine free_ext fun b => ?_
  change freeToMod.{u} (fun p : Σ k, PBasis k m => (CIota.{u} p.1).f m (pPiBase p.1 m p.2))
      (freeHom.{u} (fun b' : PBasis n m =>
        Finsupp.single (⟨⟨n, b'⟩⟩ : ULift (Σ k, PBasis k m)) 1) (Finsupp.single ⟨b⟩ 1)) =
    (CIota.{u} n).f m (freeToMod.{u} (pPiBase n m) (Finsupp.single ⟨b⟩ 1))
  rw [freeHom_single, one_smul, freeToMod_single, one_smul, freeToMod_single, one_smul]

private def pProj (n : ℕ) (m : ℤ) : PSum.{u}.X m ⟶ (PComplex.{u} n).X m :=
  freeToMod fun p => if h : p.1 = n then Finsupp.single ⟨h ▸ p.2⟩ 1 else 0

private lemma pProj_d (n : ℕ) (m₁ m₂ : ℤ) (x : PSum.{u}.X m₁) :
    pProj.{u} n m₂ (PSum.{u}.d m₁ m₂ x) = (PComplex.{u} n).d m₁ m₂ (pProj.{u} n m₁ x) := by
  by_cases hm : m₁ + 1 = m₂
  · subst hm
    have hcomp : PSum.{u}.d m₁ (m₁ + 1) ≫ pProj.{u} n (m₁ + 1) =
        pProj.{u} n m₁ ≫ (PComplex.{u} n).d m₁ (m₁ + 1) := by
      refine free_ext fun ⟨k, b⟩ => ?_
      have hdS : PSum.{u}.d m₁ (m₁ + 1) = freeHom.{u} (fun p : Σ j, PBasis j m₁ =>
        (pDiffBase.{u} p.1 m₁ p.2).mapDomain (fun b' => ⟨⟨p.1, b'.down⟩⟩)) := mkCochain_d _ _ _ m₁
      have hdP : (PComplex.{u} n).d m₁ (m₁ + 1) = freeHom.{u} (pDiffBase n m₁) :=
        mkCochain_d _ _ _ m₁
      have h1 : PSum.{u}.d m₁ (m₁ + 1) (pSumMk.{u} m₁ (Finsupp.single ⟨⟨k, b⟩⟩ 1)) =
          pSumMk.{u} (m₁ + 1) ((pDiffBase.{u} k m₁ b).mapDomain
            (fun b' => (⟨⟨k, b'.down⟩⟩ : ULift (Σ j, PBasis j (m₁ + 1))))) := by
        rw [hdS]; exact (freeHom_single _ (⟨k, b⟩ : Σ j, PBasis j m₁) 1).trans (one_smul RingR.{u} _)
      have h2 : pProj.{u} n m₁ (pSumMk.{u} m₁ (Finsupp.single ⟨⟨k, b⟩⟩ 1)) =
          if h : k = n then pMk.{u} n m₁ (Finsupp.single ⟨h ▸ b⟩ 1) else 0 :=
        (freeToMod_single _ (⟨k, b⟩ : Σ j, PBasis j m₁) 1).trans (one_smul RingR.{u} _)
      change pProj.{u} n (m₁ + 1)
          (PSum.{u}.d m₁ (m₁ + 1) (pSumMk.{u} m₁ (Finsupp.single ⟨⟨k, b⟩⟩ 1))) =
        (PComplex.{u} n).d m₁ (m₁ + 1)
          (pProj.{u} n m₁ (pSumMk.{u} m₁ (Finsupp.single ⟨⟨k, b⟩⟩ 1)))
      rw [h1, h2]
      have hft := freeToMod_mapDomain
        (fun p : Σ j, PBasis j (m₁ + 1) =>
          if h : p.1 = n then pMk.{u} n (m₁ + 1) (Finsupp.single ⟨h ▸ p.2⟩ 1) else 0)
        (fun b' : PBasis k (m₁ + 1) => (⟨k, b'⟩ : Σ j, PBasis j (m₁ + 1)))
        (pDiffBase.{u} k m₁ b)
      refine hft.trans ?_
      by_cases hkn : k = n
      · subst hkn; rw [dif_pos rfl]
        have hd1 : (PComplex.{u} k).d m₁ (m₁ + 1) (pMk.{u} k m₁ (Finsupp.single ⟨b⟩ 1)) =
            pMk.{u} k (m₁ + 1) (pDiffBase.{u} k m₁ b) := by
          rw [hdP]; exact (freeHom_single _ b 1).trans (one_smul RingR.{u} _)
        rw [hd1]
        have hid : freeToMod.{u} (fun b' : PBasis k (m₁ + 1) =>
            if h : k = k then pMk.{u} k (m₁ + 1) (Finsupp.single ⟨h ▸ b'⟩ 1) else 0) =
            𝟙 ((PComplex.{u} k).X (m₁ + 1)) :=
          free_ext fun b' => (freeToMod_single _ b' 1).trans
            ((one_smul RingR.{u} _).trans (dif_pos rfl))
        exact ConcreteCategory.congr_hom hid (pMk.{u} k (m₁ + 1) (pDiffBase.{u} k m₁ b))
      · rw [dif_neg hkn, modHom_zero ((PComplex.{u} n).d m₁ (m₁ + 1))]
        have hz : freeToMod.{u} (fun b' : PBasis k (m₁ + 1) =>
            if h : k = n then pMk.{u} n (m₁ + 1) (Finsupp.single ⟨h ▸ b'⟩ 1) else 0) = 0 :=
          free_ext fun b' => (freeToMod_single _ b' 1).trans
            ((one_smul RingR.{u} _).trans (dif_neg hkn))
        exact ConcreteCategory.congr_hom hz (pMk.{u} k (m₁ + 1) (pDiffBase.{u} k m₁ b))
    exact ConcreteCategory.congr_hom hcomp x
  · rw [PSum.{u}.shape m₁ m₂ hm, (PComplex.{u} n).shape m₁ m₂ hm]; simp

private lemma pProj_pi (n : ℕ) (m : ℤ) (x : PSum.{u}.X m) (hx : PPiSum.{u}.f m x = 0) :
    (PPi.{u} n).f m (pProj.{u} n m x) = 0 := by
  have heq : ∀ c : CBasis n m,
      ((PPi.{u} n).f m (pProj.{u} n m x)).down c = (PPiSum.{u}.f m x).down ⟨n, c⟩ := by
    intro c
    let fL : FreeR.{u} (Σ k, PBasis k m) →+ ZMod 2 :=
      { toFun := fun w => cDn ((PPi.{u} n).f m (pProj.{u} n m (pSumMk.{u} m w))) c
        map_zero' := by
          have hz : pSumMk.{u} m 0 = 0 := rfl
          rw [hz, modHom_zero (pProj.{u} n m), modHom_zero ((PPi.{u} n).f m)]; rfl
        map_add' := fun w₁ w₂ => by
          have ha : pSumMk.{u} m (w₁ + w₂) = pSumMk.{u} m w₁ + pSumMk.{u} m w₂ := rfl
          rw [ha, modHom_add (pProj.{u} n m), modHom_add ((PPi.{u} n).f m), cDn_add,
            Finsupp.add_apply] }
    let fR : FreeR.{u} (Σ k, PBasis k m) →+ ZMod 2 :=
      { toFun := fun w => cSumDn (PPiSum.{u}.f m (pSumMk.{u} m w)) ⟨n, c⟩
        map_zero' := by
          have hz : pSumMk.{u} m 0 = 0 := rfl
          rw [hz, modHom_zero (PPiSum.{u}.f m)]; rfl
        map_add' := fun w₁ w₂ => by
          have ha : pSumMk.{u} m (w₁ + w₂) = pSumMk.{u} m w₁ + pSumMk.{u} m w₂ := rfl
          rw [ha, modHom_add (PPiSum.{u}.f m), cSumDn_add, Finsupp.add_apply] }
    have hfg : fL = fR := by
      refine Finsupp.addHom_ext fun ⟨⟨k, b⟩⟩ r => ?_
      dsimp only [fL, fR, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hp1 : pProj.{u} n m (pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r)) =
          r • (if h : k = n then pMk.{u} n m (Finsupp.single ⟨h ▸ b⟩ 1) else 0) :=
        freeToMod_single (fun p : Σ j, PBasis j m =>
          if h : p.1 = n then pMk.{u} n m (Finsupp.single ⟨h ▸ p.2⟩ 1) else 0)
          (⟨k, b⟩ : Σ j, PBasis j m) r
      have hp2 : PPiSum.{u}.f m (pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r)) =
          r • (CIota.{u} k).f m (pPiBase.{u} k m b) :=
        freeToMod_single (fun p : Σ j, PBasis j m =>
          (CIota.{u} p.1).f m (pPiBase.{u} p.1 m p.2))
          (⟨k, b⟩ : Σ j, PBasis j m) r
      rw [hp1, hp2, modHom_smul ((PPi.{u} n).f m), ← modHom_smul ((CIota.{u} k).f m)]
      by_cases hkn : k = n
      · subst hkn
        have hdpos : (if h : k = k then pMk.{u} k m (Finsupp.single ⟨h ▸ b⟩ 1) else 0) =
            pMk.{u} k m (Finsupp.single ⟨b⟩ 1) := dif_pos rfl
        have hpi : (PPi.{u} k).f m (pMk.{u} k m (Finsupp.single ⟨b⟩ 1)) = pPiBase.{u} k m b :=
          (freeToMod_single (pPiBase.{u} k m) b 1).trans (one_smul RingR.{u} _)
        rw [hdpos, hpi]
        let z : (CComplex.{u} k).X m := r • pPiBase.{u} k m b
        change cDn z c = ((cDn z).sum fun c' a =>
          a • Finsupp.single (⟨k, c'⟩ : Σ j, CBasis j m) (1 : ZMod 2)) ⟨k, c⟩
        rw [Finsupp.sum, Finsupp.finsetSum_apply]
        by_cases hcm : c ∈ (cDn z).support
        · rw [← Finset.add_sum_erase _ _ hcm]
          have hhd : (cDn z c • Finsupp.single (⟨k, c⟩ : Σ j, CBasis j m) (1 : ZMod 2)) ⟨k, c⟩ =
              cDn z c := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
          rw [hhd]
          suffices h0 : ∑ c' ∈ (cDn z).support.erase c,
              (cDn z c' • Finsupp.single (⟨k, c'⟩ : Σ j, CBasis j m) (1 : ZMod 2)) ⟨k, c⟩ = 0 by
            rw [h0, add_zero]
          refine Finset.sum_eq_zero fun c' hc' => ?_
          have hne : (⟨k, c⟩ : Σ j, CBasis j m) ≠ ⟨k, c'⟩ := fun h =>
            (Finset.mem_erase.mp hc').1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
          simp [Finsupp.single_eq_of_ne hne]
        · rw [Finsupp.notMem_support_iff.mp hcm]; symm
          refine Finset.sum_eq_zero fun c' hc' => ?_
          have hne : (⟨k, c⟩ : Σ j, CBasis j m) ≠ ⟨k, c'⟩ := fun h =>
            hcm (eq_of_heq (Sigma.mk.inj_iff.mp h).2 ▸ hc')
          simp [Finsupp.single_eq_of_ne hne]
      · rw [dif_neg hkn, modHom_zero ((PPi.{u} n).f m), smul_zero]
        have hcz : cDn (0 : (CComplex.{u} n).X m) c = 0 := rfl
        rw [hcz]
        let z : (CComplex.{u} k).X m := r • pPiBase.{u} k m b
        change (0 : ZMod 2) = ((cDn z).sum fun c' a =>
          a • Finsupp.single (⟨k, c'⟩ : Σ j, CBasis j m) (1 : ZMod 2)) ⟨n, c⟩
        rw [Finsupp.sum, Finsupp.finsetSum_apply]; symm
        refine Finset.sum_eq_zero fun c' _ => ?_
        have hne : (⟨n, c⟩ : Σ j, CBasis j m) ≠ ⟨k, c'⟩ := fun h => hkn (congrArg Sigma.fst h).symm
        simp [Finsupp.single_eq_of_ne hne]
    exact DFunLike.congr_fun hfg x
  apply ULift.ext; ext c; rw [heq c, hx]; rfl

private lemma PPiSum_quasiIso : QuasiIso PPiSum.{u} := by
  refine quasiIso_of_surj_of_ker_exact PPiSum.{u} ?_ ?_
  · intro m y
    change ∃ x, PPiSum.{u}.f m x = cSumMk.{u} m (cSumDn y)
    refine Finsupp.induction (cSumDn y) ⟨0, by rw [cSumMk_zero, map_zero]⟩
      fun ⟨n, c⟩ a s _ _ ih => ?_
    rcases ih with ⟨xs, hxs⟩
    rcases zmod2_cases a with rfl | rfl
    · refine ⟨xs, ?_⟩; rw [Finsupp.single_zero, zero_add]; exact hxs
    · obtain ⟨xc, hxc⟩ := PPi_surjective.{u} n m (cMk.{u} n m (Finsupp.single c 1))
      refine ⟨(PIota.{u} n).f m xc + xs, ?_⟩
      rw [cSumMk_add, map_add, hxs]; congr 1
      change ((PIota.{u} n ≫ PPiSum.{u}).f m) xc = _
      rw [PIota_comp_PPiSum]; change (CIota.{u} n).f m ((PPi.{u} n).f m xc) = _
      rw [hxc]; apply ULift.ext
      change ((Finsupp.single c (1 : ZMod 2)).sum
        fun b' d => d • Finsupp.single (cSig m n b') (1 : ZMod 2)) = _
      rw [f2_sum_single, one_smul]; rfl
  · intro m x hxf hxd
    let Nset : Finset ℕ := x.support.image fun p => p.down.1
    let y : PSum.{u}.X (m - 1) :=
      ∑ n ∈ Nset, (PIota.{u} n).f (m - 1) (pHomotopy.{u} n m (pProj.{u} n m x))
    refine ⟨y, ?_, ?_⟩
    · dsimp [y]; rw [map_sum]
      refine Finset.sum_eq_zero fun n _ => ?_
      change ((PIota.{u} n ≫ PPiSum.{u}).f (m - 1)) _ = 0
      rw [PIota_comp_PPiSum]; change (CIota.{u} n).f (m - 1) ((PPi.{u} n).f (m - 1) _) = 0
      rw [pHomotopy_in_ker, map_zero]
    · have hsum_d : PSum.{u}.d (m - 1) m y =
          ∑ n ∈ Nset, (PIota.{u} n).f m (pProj.{u} n m x) := by
        dsimp [y]; rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hcomm : (PIota.{u} n).f m
              ((PComplex.{u} n).d (m - 1) m (pHomotopy.{u} n m (pProj.{u} n m x))) =
            PSum.{u}.d (m - 1) m ((PIota.{u} n).f (m - 1) (pHomotopy.{u} n m (pProj.{u} n m x))) :=
          (ConcreteCategory.congr_hom ((PIota.{u} n).comm (m - 1) m)
            (pHomotopy.{u} n m (pProj.{u} n m x))).symm
        rw [← hcomm]
        have hc := pHomotopy_contract n m (pProj.{u} n m x) (pProj_pi n m x hxf)
        have hdn : (PComplex.{u} n).d m (m + 1) (pProj.{u} n m x) = 0 := by
          rw [← pProj_d, hxd, modHom_zero]
        have hterm0 : pMk.{u} n m ((pHomotopy.{u} n (m + 1)
            ((PComplex.{u} n).d m (m + 1) (pProj.{u} n m x))).mapDomain
            (fun b => (⟨pCast (by omega : m + 1 - 1 = m) b.down⟩ : ULift.{u} (PBasis n m)))) = 0 := by
          rw [hdn]
          have hp0 : pHomotopy.{u} n (m + 1) 0 = (0 : FreeR.{u} (PBasis n (m + 1 - 1))) :=
            Finsupp.sum_zero_index
          change pMk.{u} n m (Finsupp.mapDomain _ (pHomotopy.{u} n (m + 1) 0)) = 0
          rw [hp0, Finsupp.mapDomain_zero]; rfl
        rw [hterm0, add_zero] at hc
        rw [hc]
      rw [hsum_d]
      -- `∑ n ∈ Nset, PIota n (pProj n x) = x`.
      let fN : PSum.{u}.X m →+ PSum.{u}.X m :=
        { toFun := fun w => ∑ n ∈ Nset, (PIota.{u} n).f m (pProj.{u} n m w)
          map_zero' := Finset.sum_eq_zero fun n _ => by
            rw [modHom_zero (pProj.{u} n m), modHom_zero ((PIota.{u} n).f m)]
          map_add' := fun w₁ w₂ => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun n _ => by
              rw [modHom_add (pProj.{u} n m), modHom_add ((PIota.{u} n).f m)] }
      have hrec : ∀ z : FreeR.{u} (Σ k, PBasis k m), (∀ p ∈ z.support, p.down.1 ∈ Nset) →
          fN (pSumMk.{u} m z) = pSumMk.{u} m z := by
        intro z
        refine @Finsupp.induction (ULift.{u} (Σ k, PBasis k m)) RingR.{u} _
          (fun w => (∀ p ∈ w.support, p.down.1 ∈ Nset) → fN (pSumMk.{u} m w) = pSumMk.{u} m w)
          z (fun _ => fN.map_zero) fun ⟨⟨k, b⟩⟩ r s hkb hr0 ih hz => ?_
        have hsupp_sub : ∀ p ∈ s.support, p.down.1 ∈ Nset := fun p hp =>
          hz p (by
            rw [Finsupp.mem_support_iff] at hp ⊢
            by_cases he : p = ⟨⟨k, b⟩⟩
            · subst he; exact absurd (Finsupp.mem_support_iff.mpr hp) hkb
            · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne he, zero_add]; exact hp)
        have hk_mem : k ∈ Nset := hz ⟨⟨k, b⟩⟩ (by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.notMem_support_iff.mp hkb, add_zero]
          exact hr0)
        have hadd : pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r + s) =
            pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r) + pSumMk.{u} m s := rfl
        rw [hadd, fN.map_add, ih hsupp_sub]
        refine congrArg (· + pSumMk.{u} m s) ?_
        dsimp only [fN, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [← Finset.add_sum_erase _ _ hk_mem]
        have h1 : (PIota.{u} k).f m (pProj.{u} k m (pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r))) =
            pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r) := by
          have hp : pProj.{u} k m (pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r)) =
              r • pMk.{u} k m (Finsupp.single ⟨b⟩ 1) :=
            (freeToMod_single (fun p : Σ j, PBasis j m =>
              if h : p.1 = k then pMk.{u} k m (Finsupp.single ⟨h ▸ p.2⟩ 1) else 0)
              (⟨k, b⟩ : Σ j, PBasis j m) r).trans
              (congrArg (r • ·) (dif_pos rfl))
          rw [hp, modHom_smul ((PIota.{u} k).f m)]
          have hi : (PIota.{u} k).f m (pMk.{u} k m (Finsupp.single ⟨b⟩ 1)) =
              pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ 1) :=
            (freeHom_single (fun b' : PBasis k m =>
              Finsupp.single (⟨⟨k, b'⟩⟩ : ULift.{u} (Σ j, PBasis j m)) 1) b 1).trans
              (one_smul RingR.{u} _)
          have hss : r • pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ 1) =
              pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r) := by
            have := @Finsupp.smul_single' (ULift.{u} (Σ j, PBasis j m)) RingR.{u} inferInstance
              r ⟨⟨k, b⟩⟩ 1
            rw [mul_one] at this; exact this
          rw [hi, hss]
        have h2 : ∑ n ∈ Nset.erase k,
            (PIota.{u} n).f m (pProj.{u} n m (pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r))) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            have hkn : k ≠ n := (Finset.mem_erase.mp hn).1.symm
            have hp : pProj.{u} n m (pSumMk.{u} m (Finsupp.single ⟨⟨k, b⟩⟩ r)) = 0 :=
              (freeToMod_single (fun p : Σ j, PBasis j m =>
                if h : p.1 = n then pMk.{u} n m (Finsupp.single ⟨h ▸ p.2⟩ 1) else 0)
                (⟨k, b⟩ : Σ j, PBasis j m) r).trans
                (by rw [dif_neg hkn, smul_zero])
            rw [hp, modHom_zero ((PIota.{u} n).f m)]
        exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _)
      exact hrec x fun p hp => Finset.mem_image_of_mem _ hp

/-! ### 5. Derived-category vanishing and opposite-category refutation -/

section DerivedVanishing

local instance (C : Type (u + 1)) [Category.{u} C] [Abelian C] : HasDerivedCategory C :=
  HasDerivedCategory.standard C

private lemma Q_map_eq_zero_of_isKProjective {P L : CochainComplex A₀.{u} ℤ}
    [P.IsKProjective] {α : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj L} :
    (∃ γ : P ⟶ L, α = DerivedCategory.Q.map γ) ∧
      (∀ γ : P ⟶ L, DerivedCategory.Q.map γ = 0 → Nonempty (Homotopy γ 0)) := by
  let q := HomotopyCategory.quotient A₀.{u} (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso A₀.{u}
  have hbij := CochainComplex.IsKProjective.Qh_map_bijective P (q.obj L)
  constructor
  · obtain ⟨β, hβ⟩ := hbij.surjective (e.hom.app P ≫ α ≫ e.inv.app L)
    obtain ⟨γ, rfl⟩ := q.map_surjective β
    refine ⟨γ, ?_⟩
    have hnat : DerivedCategory.Qh.map (q.map γ) =
        e.hom.app P ≫ DerivedCategory.Q.map γ ≫ e.inv.app L := by
      have hn := e.hom.naturality γ
      dsimp only [Functor.comp_map] at hn
      rw [← Category.assoc, ← hn, Category.assoc, e.hom_inv_id_app, Category.comp_id]
    rw [hnat] at hβ
    exact (cancel_mono (e.inv.app L)).mp ((cancel_epi (e.hom.app P)).mp hβ.symm)
  · intro γ hγ
    have h1 : DerivedCategory.Qh.map (q.map γ) = DerivedCategory.Qh.map 0 := by
      rw [Functor.map_zero]
      have : DerivedCategory.Qh.map (q.map γ) =
          e.hom.app P ≫ DerivedCategory.Q.map γ ≫ e.inv.app L := by
        have hn := e.hom.naturality γ
        dsimp only [Functor.comp_map] at hn
        rw [← Category.assoc, ← hn, Category.assoc, e.hom_inv_id_app, Category.comp_id]
      rw [this, hγ, zero_comp, comp_zero]
    have h2 : q.map γ = 0 := hbij.injective h1
    exact ⟨HomotopyCategory.homotopyOfEq γ 0 (by simpa using h2)⟩

private lemma Cf_comp_simple_zero (n : ℕ) (r : ℤ)
    (g : DerivedCategory.Q.obj (CComplex.{u} (n + 1)) ⟶
      (DerivedCategory.singleFunctor A₀.{u} r).obj simpleMod.{u}) :
    DerivedCategory.Q.map (Cf.{u} n) ≫ g = 0 := by
  have : QuasiIso (PPi.{u} n) := PPi_quasiIso n
  have : QuasiIso (PPi.{u} (n + 1)) := PPi_quasiIso (n + 1)
  have : (PComplex.{u} (n + 1)).IsKProjective := pComplex_isKProjective (n + 1)
  let L : CochainComplex A₀.{u} ℤ :=
    (CochainComplex.singleFunctor A₀.{u} r).obj simpleMod.{u}
  let eS : (DerivedCategory.singleFunctor A₀.{u} r).obj simpleMod.{u} ≅
      DerivedCategory.Q.obj L :=
    (DerivedCategory.singleFunctorIsoCompQ A₀.{u} r).app simpleMod.{u}
  rw [← cancel_epi (DerivedCategory.Q.map (PPi.{u} n)), comp_zero, ← Category.assoc,
    ← DerivedCategory.Q.map_comp, ← Pf_comp_PPi, DerivedCategory.Q.map_comp, Category.assoc,
    ← cancel_mono eS.hom, zero_comp, Category.assoc]
  obtain ⟨γ, hγ⟩ := (Q_map_eq_zero_of_isKProjective
    (α := DerivedCategory.Q.map (PPi.{u} (n + 1)) ≫ g ≫ eS.hom)).1
  rw [Category.assoc (DerivedCategory.Q.map (PPi.{u} (n + 1))), hγ, ← DerivedCategory.Q.map_comp]
  have hL : ∀ m : ℤ, ∀ y : L.X m, eps.{u} n • y = 0 := by
    intro m y
    by_cases hm : m = r
    · subst hm
      let eL : L.X m ≅ simpleMod.{u} := HomologicalComplex.singleObjXSelf _ _ _
      apply eL.toLinearEquiv.injective
      rw [map_smul, map_zero]; exact simpleMod_eps_smul n _
    · have hz : IsZero (L.X m) := HomologicalComplex.isZero_single_obj_X _ _ _ _ hm
      exact ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 (L.X m)) 0) (eps.{u} n • y)
  rw [Pf_comp_eq_zero n hL γ, DerivedCategory.Q.map_zero]

private lemma CSum_ext_zero {Y : DerivedCategory A₀.{u}} (α : DerivedCategory.Q.obj CSum.{u} ⟶ Y)
    (h : ∀ n : ℕ, DerivedCategory.Q.map (CIota.{u} n) ≫ α = 0) : α = 0 := by
  have : QuasiIso PPiSum.{u} := PPiSum_quasiIso
  have : PSum.{u}.IsKProjective := pSum_isKProjective
  let eY : DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage Y) ≅ Y :=
    DerivedCategory.Q.objObjPreimageIso Y
  rw [← cancel_epi (DerivedCategory.Q.map PPiSum.{u}), comp_zero,
    ← cancel_mono eY.inv, zero_comp, Category.assoc]
  obtain ⟨γ, hγ⟩ := (Q_map_eq_zero_of_isKProjective
    (α := DerivedCategory.Q.map PPiSum.{u} ≫ α ≫ eY.inv)).1
  have hcomp0 : ∀ n : ℕ, Nonempty (Homotopy (PIota.{u} n ≫ γ) 0) := by
    intro n
    have : (PComplex.{u} n).IsKProjective := pComplex_isKProjective n
    refine (Q_map_eq_zero_of_isKProjective (P := PComplex.{u} n) (α := 0)).2 _ ?_
    rw [DerivedCategory.Q.map_comp, ← hγ, ← Category.assoc, ← DerivedCategory.Q.map_comp,
      PIota_comp_PPiSum, DerivedCategory.Q.map_comp, Category.assoc, ← Category.assoc (DerivedCategory.Q.map (CIota n)),
      h n, zero_comp, comp_zero]
  have htot : Homotopy γ 0 := pSum_homotopy_of_components γ fun n => (hcomp0 n).some
  rw [hγ]
  have hq : (HomotopyCategory.quotient A₀.{u} (ComplexShape.up ℤ)).map γ = 0 := by
    simpa using HomotopyCategory.eq_of_homotopy γ 0 htot
  have : DerivedCategory.Q.map γ =
      (DerivedCategory.quotientCompQhIso A₀.{u}).inv.app _ ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient A₀.{u} _).map γ) ≫
      (DerivedCategory.quotientCompQhIso A₀.{u}).hom.app _ := by simp
  rw [this, hq, Functor.map_zero, zero_comp, comp_zero]

private lemma CPhi_comp_simple_eq_self (r : ℤ)
    (α : DerivedCategory.Q.obj CSum.{u} ⟶
      (DerivedCategory.singleFunctor A₀.{u} r).obj simpleMod.{u}) :
    DerivedCategory.Q.map CPhi.{u} ≫ α = α := by
  rw [← sub_eq_zero]
  refine CSum_ext_zero _ fun n => ?_
  rw [Preadditive.comp_sub, ← Category.assoc, ← DerivedCategory.Q.map_comp,
    CPhi, CIota_cSumDesc, Functor.map_add, Preadditive.add_comp, Functor.map_comp,
    Category.assoc, Cf_comp_simple_zero, add_zero, sub_self]

private lemma hom_CColim_simple_zero (r : ℤ)
    (g : DerivedCategory.Q.obj CColim.{u} ⟶
      (DerivedCategory.singleFunctor A₀.{u} r).obj simpleMod.{u}) : g = 0 := by
  let T := DerivedCategory.triangleOfSES (telescope_shortExact.{u})
  have hT : T ∈ distTriang (DerivedCategory A₀.{u}) :=
    DerivedCategory.triangleOfSES_distinguished telescope_shortExact.{u}
  have hPig : T.mor₂ ≫ g = 0 := by
    change DerivedCategory.Q.map CPi.{u} ≫ g = 0
    rw [← CPhi_comp_simple_eq_self r (DerivedCategory.Q.map CPi.{u} ≫ g),
      ← Category.assoc, ← DerivedCategory.Q.map_comp, CPhi_comp_CPi,
      DerivedCategory.Q.map_zero, zero_comp]
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₃ T hT g hPig
  -- Shift `β : (Q.obj CSum)⟦1⟧ ⟶ (singleFunctor r).obj simpleMod` by `-1`.
  have hβ_eq : (T.mor₁)⟦(1 : ℤ)⟧' ≫ β = β := by
    let eShift : ((DerivedCategory.singleFunctor A₀.{u} r).obj simpleMod.{u})⟦(-1 : ℤ)⟧ ≅
        (DerivedCategory.singleFunctor A₀.{u} (r + 1)).obj simpleMod.{u} :=
      ((DerivedCategory.singleFunctors A₀.{u}).shiftIso (-1 : ℤ) (r + 1) r (by omega)).app
        simpleMod.{u}
    let eCS : ((DerivedCategory.Q.obj CSum.{u})⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧ ≅
        DerivedCategory.Q.obj CSum.{u} :=
      (shiftEquiv (DerivedCategory A₀.{u}) (1 : ℤ)).unitIso.symm.app _
    let φD : DerivedCategory.Q.obj CSum.{u} ⟶ DerivedCategory.Q.obj CSum.{u} :=
      DerivedCategory.Q.map CPhi.{u}
    let βD : (DerivedCategory.Q.obj CSum.{u})⟦(1 : ℤ)⟧ ⟶
        (DerivedCategory.singleFunctor A₀.{u} r).obj simpleMod.{u} := β
    have h1 := CPhi_comp_simple_eq_self (r + 1) (eCS.inv ≫ βD⟦(-1 : ℤ)⟧' ≫ eShift.hom)
    have hcomm : φD ≫ eCS.inv = eCS.inv ≫ (φD⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' :=
      (shiftEquiv (DerivedCategory A₀.{u}) (1 : ℤ)).unitIso.hom.naturality φD
    have h1' : eCS.inv ≫ ((φD⟦(1 : ℤ)⟧' ≫ βD)⟦(-1 : ℤ)⟧' ≫ eShift.hom) =
        eCS.inv ≫ (βD⟦(-1 : ℤ)⟧' ≫ eShift.hom) := by
      rw [Functor.map_comp, Category.assoc, ← Category.assoc eCS.inv, ← hcomm, Category.assoc]
      exact h1
    have h2 : ((T.mor₁)⟦(1 : ℤ)⟧' ≫ β)⟦(-1 : ℤ)⟧' = β⟦(-1 : ℤ)⟧' :=
      (cancel_mono eShift.hom).mp ((cancel_epi eCS.inv).mp h1')
    exact (shiftFunctor (DerivedCategory A₀.{u}) (-1 : ℤ)).map_injective h2
  exact hβ.trans (by
    rw [← hβ_eq]
    have hz31 : T.mor₃ ≫ (T.mor₁)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ T hT
    exact (Category.assoc T.mor₃ ((T.mor₁)⟦(1 : ℤ)⟧') β).symm.trans
      ((congrArg (· ≫ β) hz31).trans (zero_comp)))

private lemma hom_CColim_finite_single_zero :
    ∀ (c : ℕ) (M : A₀.{u}), Finite M → Nat.card M = c → ∀ (r : ℤ)
      (g : DerivedCategory.Q.obj CColim.{u} ⟶ (DerivedCategory.singleFunctor A₀.{u} r).obj M),
      g = 0 := by
  intro c
  refine Nat.strong_induction_on c fun c ih M hfin hcard r g => ?_
  by_cases hMz : IsZero M
  · exact (Functor.map_isZero (DerivedCategory.singleFunctor A₀.{u} r) hMz).eq_of_tgt _ _
  · obtain ⟨Q, ι, π, hcomp, hse, hQfin, hQlt⟩ := exists_ses_simpleMod M hfin hMz
    let T₀ := hse.singleTriangle
    have hT₀ : T₀ ∈ distTriang (DerivedCategory A₀.{u}) := hse.singleTriangle_distinguished
    let T := (Triangle.shiftFunctor (DerivedCategory A₀.{u}) (-r)).obj T₀
    have hT : T ∈ distTriang (DerivedCategory A₀.{u}) :=
      Triangle.shift_distinguished T₀ hT₀ (-r)
    let eShift : ∀ X : A₀.{u},
        ((DerivedCategory.singleFunctor A₀.{u} 0).obj X)⟦-r⟧ ≅
          (DerivedCategory.singleFunctor A₀.{u} r).obj X := fun X =>
      ((DerivedCategory.singleFunctors A₀.{u}).shiftIso (-r) r 0 (by omega)).app X
    let g' : DerivedCategory.Q.obj CColim.{u} ⟶ T.obj₂ := g ≫ (eShift M).inv
    have hπ0 : g' ≫ T.mor₂ = 0 := by
      have hQ0 := ih (Nat.card Q) (hcard ▸ hQlt) Q hQfin rfl r ((g' ≫ T.mor₂) ≫ (eShift Q).hom)
      exact (cancel_mono (eShift Q).hom).mp (hQ0.trans zero_comp.symm)
    obtain ⟨α, hα⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hT g' hπ0
    have hα0 : α = 0 := by
      have hs0 := hom_CColim_simple_zero r (α ≫ (eShift simpleMod.{u}).hom)
      exact (cancel_mono (eShift simpleMod.{u}).hom).mp (hs0.trans zero_comp.symm)
    have hg'0 : g ≫ (eShift M).inv = 0 := hα.trans ((congrArg (· ≫ T.mor₁) hα0).trans zero_comp)
    exact (cancel_mono (eShift M).inv).mp (hg'0.trans zero_comp.symm)

private lemma hom_CColim_bounded_zero :
    ∀ (k : ℕ) (a b : ℤ), b - a ≤ k →
      ∀ (Y : DerivedCategory A₀.{u}), Y.IsGE a → Y.IsLE b →
        (∀ i : ℤ, Finite ((DerivedCategory.homologyFunctor A₀.{u} i).obj Y)) →
        ∀ (g : DerivedCategory.Q.obj CColim.{u} ⟶ Y), g = 0 := by
  intro k
  induction k with
  | zero =>
    intro a b hba Y hge hle hfin g
    have : Y.IsGE a := hge
    have : Y.IsLE a := DerivedCategory.TStructure.t.isLE_of_le Y b a (by omega)
    obtain ⟨M, ⟨eM⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y a
    have hMf : Finite M := by
      let eH : (DerivedCategory.homologyFunctor A₀.{u} a).obj Y ≅ M :=
        (DerivedCategory.homologyFunctor A₀.{u} a).mapIso eM ≪≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso A₀.{u} a).app M
      have := hfin a
      exact Finite.of_equiv _ eH.toLinearEquiv.toEquiv
    have h0 := hom_CColim_finite_single_zero (Nat.card M) M hMf rfl a (g ≫ eM.hom)
    exact (cancel_mono eM.hom).mp (by simpa using h0)
  | succ k ih =>
    intro a b hba Y hge hle hfin g
    by_cases hab : b ≤ a
    · exact ih a b (by omega) Y hge hle hfin g
    · have : Y.IsGE a := hge
      have : Y.IsLE b := hle
      let T := (DerivedCategory.TStructure.t.triangleLTGE b).obj Y
      have hT : T ∈ distTriang (DerivedCategory A₀.{u}) :=
        DerivedCategory.TStructure.t.triangleLTGE_distinguished b Y
      have hHiso₂ : ∀ i : ℤ, b ≤ i →
          IsIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₂) := by
        intro i hib
        have h1 : IsZero ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₁) :=
          (DerivedCategory.isLE_iff T.obj₁ (b - 1)).mp (by dsimp [T]; infer_instance) i (by omega)
        have h1s : IsZero ((DerivedCategory.homologyFunctor A₀.{u} i).obj (T.obj₁⟦(1 : ℤ)⟧)) :=
          ((DerivedCategory.isLE_iff T.obj₁ (b - 1)).mp (by dsimp [T]; infer_instance)
            (i + 1) (by omega)).of_iso
            (((DerivedCategory.homologyFunctor A₀.{u} 0).shiftIso 1 i (i + 1) (by omega)).app T.obj₁)
        have hex2 := (DerivedCategory.homologyFunctor A₀.{u} i).map_distinguished_exact T hT
        have hex3 := (DerivedCategory.homologyFunctor A₀.{u} i).map_distinguished_exact _
          (Pretriangulated.rot_of_distTriang T hT)
        have : Mono ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₂) :=
          hex2.mono_g (h1.eq_of_src _ _)
        have : Epi ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₂) :=
          hex3.epi_f (h1s.eq_of_tgt _ _)
        exact isIso_of_mono_of_epi _
      have hHiso₁ : ∀ i : ℤ, i ≤ b - 1 →
          IsIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₁) := by
        intro i hib
        have h3 : IsZero ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₃) :=
          (DerivedCategory.isGE_iff T.obj₃ b).mp (by dsimp [T]; infer_instance) i (by omega)
        have h3s : IsZero ((DerivedCategory.homologyFunctor A₀.{u} i).obj (T.obj₃⟦(-1 : ℤ)⟧)) :=
          ((DerivedCategory.isGE_iff T.obj₃ b).mp (by dsimp [T]; infer_instance)
            (i - 1) (by omega)).of_iso
            (((DerivedCategory.homologyFunctor A₀.{u} 0).shiftIso (-1) i (i - 1) (by omega)).app T.obj₃)
        have hex1 := (DerivedCategory.homologyFunctor A₀.{u} i).map_distinguished_exact _
          (Pretriangulated.inv_rot_of_distTriang T hT)
        have hex2 := (DerivedCategory.homologyFunctor A₀.{u} i).map_distinguished_exact T hT
        have : Mono ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₁) :=
          hex1.mono_g (h3s.eq_of_src _ _)
        have : Epi ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₁) :=
          hex2.epi_f (h3.eq_of_tgt _ _)
        exact isIso_of_mono_of_epi _
      -- `T.obj₁ = truncLE (b - 1) Y`, `T.obj₂ = Y`, `T.obj₃ = truncGE b Y` (in `[b, b]`).
      have : T.obj₃.IsGE b := by dsimp [T]; infer_instance
      have : T.obj₃.IsLE b := by
        rw [DerivedCategory.isLE_iff]; intro i hi
        have := hHiso₂ i (by omega)
        exact ((DerivedCategory.isLE_iff Y b).mp hle i hi).of_iso
          (asIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₂)).symm
      have h3fin : ∀ i : ℤ, Finite ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₃) := by
        intro i
        by_cases hib : b ≤ i
        · have : Finite ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₂) := hfin i
          have : IsIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₂) := hHiso₂ i hib
          exact Finite.of_equiv _ (asIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₂)).toLinearEquiv.toEquiv
        · have hz : IsZero ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₃) :=
            (DerivedCategory.isGE_iff T.obj₃ b).mp inferInstance i (by omega)
          have : Subsingleton _ := (ModuleCat.isZero_iff_subsingleton).mp hz
          infer_instance
      have h1fin : ∀ i : ℤ, Finite ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₁) := by
        intro i
        by_cases hib : i ≤ b - 1
        · have : Finite ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₂) := hfin i
          have : IsIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₁) := hHiso₁ i hib
          exact Finite.of_equiv _
            (asIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₁)).symm.toLinearEquiv.toEquiv
        · have hz : IsZero ((DerivedCategory.homologyFunctor A₀.{u} i).obj T.obj₁) :=
            (DerivedCategory.isLE_iff T.obj₁ (b - 1)).mp (by dsimp [T]; infer_instance) i (by omega)
          have : Subsingleton _ := (ModuleCat.isZero_iff_subsingleton).mp hz
          infer_instance
      have h1ge : T.obj₁.IsGE a := by
        rw [DerivedCategory.isGE_iff]
        intro i hi
        have hiso : IsIso ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₁) :=
          hHiso₁ i (by omega)
        exact ((DerivedCategory.isGE_iff Y a).mp hge i hi).of_iso
          (@asIso _ _ _ _ ((DerivedCategory.homologyFunctor A₀.{u} i).map T.mor₁) hiso)
      have h1le : T.obj₁.IsLE (b - 1) := by dsimp [T]; infer_instance
      have hg2 : g ≫ T.mor₂ = 0 :=
        ih b b (by omega) T.obj₃ inferInstance inferInstance h3fin (g ≫ T.mor₂)
      obtain ⟨α, hα⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hT g hg2
      have hα0 : α = 0 := ih a (b - 1) (by omega) T.obj₁ h1ge h1le h1fin α
      exact hα.trans ((congrArg (· ≫ T.mor₁) hα0).trans zero_comp)

/-! ### Opposite equivalence `(DerivedCategory A₀)ᵒᵖ ≌ DerivedCategory A₀ᵒᵖ` -/

private def negOpFunctor : (CochainComplex A₀.{u} ℤ)ᵒᵖ ⥤ CochainComplex (A₀.{u})ᵒᵖ ℤ where
  obj K :=
    { X := fun i => op (K.unop.X (-i))
      d := fun i j => (K.unop.d (-j) (-i)).op
      shape := fun i j hij => by
        change (K.unop.d (-j) (-i)).op = 0
        rw [K.unop.shape (-j) (-i) (by change ¬ (-j + 1 = -i); change ¬ (i + 1 = j) at hij; omega),
          op_zero]
      d_comp_d' := fun _ _ _ _ _ => by rw [← op_comp, HomologicalComplex.d_comp_d, op_zero] }
  map f :=
    { f := fun i => (f.unop.f (-i)).op
      comm' := fun i j _ => by dsimp; rw [← op_comp, ← op_comp, f.unop.comm] }

private def negUnopFunctor : CochainComplex (A₀.{u})ᵒᵖ ℤ ⥤ (CochainComplex A₀.{u} ℤ)ᵒᵖ where
  obj L := op
    { X := fun i => (L.X (-i)).unop
      d := fun i j => (L.d (-j) (-i)).unop
      shape := fun i j hij => by
        change (L.d (-j) (-i)).unop = 0
        rw [L.shape (-j) (-i) (by change ¬ (-j + 1 = -i); change ¬ (i + 1 = j) at hij; omega),
          unop_zero]
      d_comp_d' := fun _ _ _ _ _ => by rw [← unop_comp, HomologicalComplex.d_comp_d, unop_zero] }
  map g := Quiver.Hom.op
    { f := fun i => (g.f (-i)).unop
      comm' := fun i j _ => by dsimp; rw [← unop_comp, ← unop_comp, g.comm] }

private def negOpUnitIso : 𝟭 (CochainComplex A₀.{u} ℤ)ᵒᵖ ≅
    negOpFunctor.{u} ⋙ negUnopFunctor.{u} :=
  NatIso.ofComponents
    (fun K => Iso.op (HomologicalComplex.Hom.isoOfComponents
      (fun i => eqToIso (by dsimp [negOpFunctor, negUnopFunctor]; rw [neg_neg]))
      (fun i j hij => by
        change i + 1 = j at hij; subst hij
        dsimp [negOpFunctor, negUnopFunctor]
        have hd : ∀ (C : CochainComplex A₀.{u} ℤ) (a₁ a₂ b₁ b₂ : ℤ)
            (ha : a₁ = a₂) (hb : b₁ = b₂),
            C.d a₁ b₁ ≫ eqToHom (congrArg C.X hb) =
              eqToHom (congrArg C.X ha) ≫ C.d a₂ b₂ := by
          intro C _ _ _ _ ha hb; subst ha; subst hb; simp
        exact (hd K.unop (- -i) i (- -(i + 1)) (i + 1) (neg_neg _) (neg_neg _)).symm)))
    (fun {K₁ K₂} f => Quiver.Hom.unop_inj (by
      apply HomologicalComplex.Hom.ext; funext i
      dsimp [negOpFunctor, negUnopFunctor]
      have h : - -i = i := neg_neg i
      have : ∀ (a b : ℤ) (hab : a = b),
          eqToHom (congrArg K₂.unop.X hab) ≫ f.unop.f b =
            f.unop.f a ≫ eqToHom (congrArg K₁.unop.X hab) := by
        intro a b hab; subst hab; simp
      exact this (- -i) i h))

private def negOpCounitIso : negUnopFunctor.{u} ⋙ negOpFunctor.{u} ≅
    𝟭 (CochainComplex (A₀.{u})ᵒᵖ ℤ) :=
  NatIso.ofComponents
    (fun L => HomologicalComplex.Hom.isoOfComponents
      (fun i => eqToIso (by dsimp [negOpFunctor, negUnopFunctor]; rw [neg_neg]))
      (fun i j hij => by
        change i + 1 = j at hij; subst hij
        dsimp [negOpFunctor, negUnopFunctor]
        have hd : ∀ (a₁ a₂ b₁ b₂ : ℤ) (ha : a₁ = a₂) (hb : b₁ = b₂),
            eqToHom (congrArg L.X ha) ≫ L.d a₂ b₂ =
              L.d a₁ b₁ ≫ eqToHom (congrArg L.X hb) := by
          intro _ _ _ _ ha hb; subst ha; subst hb; simp
        exact hd (- -i) i (- -(i + 1)) (i + 1) (neg_neg _) (neg_neg _)))
    (fun {L₁ L₂} g => by
      ext i; dsimp [negOpFunctor, negUnopFunctor]
      have : ∀ (a b : ℤ) (hab : a = b),
          eqToHom (congrArg L₁.X hab) ≫ g.f b =
            g.f a ≫ eqToHom (congrArg L₂.X hab) := by
        intro a b hab; subst hab; simp
      exact (this (- -i) i (neg_neg i)).symm)

private def negOpSc'Iso (K : CochainComplex A₀.{u} ℤ) (i : ℤ) :
    (negOpFunctor.{u}.obj (op K)).sc' (i - 1) i (i + 1) ≅
      (K.sc' (-i - 1) (-i) (-i + 1)).op :=
  ShortComplex.isoMk
    (eqToIso (show op (K.X (-(i - 1))) = op (K.X (-i + 1)) by congr 2; omega))
    (Iso.refl (op (K.X (-i))))
    (eqToIso (show op (K.X (-(i + 1))) = op (K.X (-i - 1)) by congr 2; omega))
    (by
      have h : -(i - 1) = -i + 1 := by omega
      have : ∀ (a b : ℤ) (hab : a = b),
          eqToHom (show op (K.X a) = op (K.X b) by rw [hab]) ≫ (K.d (-i) b).op =
            (K.d (-i) a).op ≫ (Iso.refl (op (K.X (-i)))).hom := by
        intro _ _ hab; subst hab; simp
      exact this _ _ h)
    (by
      have h : -(i + 1) = -i - 1 := by omega
      have : ∀ (a b : ℤ) (hab : a = b),
          (Iso.refl (op (K.X (-i)))).hom ≫ (K.d b (-i)).op =
            (K.d a (-i)).op ≫ eqToHom (show op (K.X a) = op (K.X b) by rw [hab]) := by
        intro _ _ hab; subst hab; simp
      exact this _ _ h)

private def negOpScIso (K : CochainComplex A₀.{u} ℤ) (i : ℤ) :
    (negOpFunctor.{u}.obj (op K)).sc i ≅ (K.sc (-i)).op :=
  (negOpFunctor.{u}.obj (op K)).isoSc' (i - 1) i (i + 1) (by simp) (by simp) ≪≫
    negOpSc'Iso K i ≪≫
    (ShortComplex.opFunctor A₀.{u}).mapIso
      ((K.isoSc' (-i - 1) (-i) (-i + 1) (by simp) (by simp)).op)

private def negOpHomologyIso (K : CochainComplex A₀.{u} ℤ) (i : ℤ) :
    (negOpFunctor.{u}.obj (op K)).homology i ≅ op (K.homology (-i)) :=
  ShortComplex.homologyMapIso (negOpScIso K i) ≪≫ (K.sc (-i)).homologyOpIso

private lemma negOp_quasiIsoAt_iff {K₁ K₂ : CochainComplex A₀.{u} ℤ} (f : K₁ ⟶ K₂) (i : ℤ) :
    QuasiIsoAt (negOpFunctor.{u}.map f.op) i ↔ QuasiIsoAt f (-i) := by
  let ψ := (HomologicalComplex.shortComplexFunctor' A₀.{u} (ComplexShape.up ℤ)
    (-i - 1) (-i) (-i + 1)).map f
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    quasiIsoAt_iff' f (-i - 1) (-i) (-i + 1) (by simp) (by simp),
    ← ShortComplex.quasiIso_opMap_iff ψ]
  let φ₁ := (HomologicalComplex.shortComplexFunctor' (A₀.{u})ᵒᵖ (ComplexShape.up ℤ)
    (i - 1) i (i + 1)).map (negOpFunctor.{u}.map f.op)
  let φ₂ := ShortComplex.opMap ψ
  have h1 : -(i - 1) = -i + 1 := by omega
  have h3 : -(i + 1) = -i - 1 := by omega
  let eArrow : Arrow.mk φ₁ ≅ Arrow.mk φ₂ :=
    Arrow.isoMk (negOpSc'Iso K₂ i) (negOpSc'Iso K₁ i) (by
      have hsq : ∀ (a b : ℤ) (hab : a = b),
          eqToHom (show op (K₂.X a) = op (K₂.X b) by rw [hab]) ≫ (f.f b).op =
            (f.f a).op ≫ eqToHom (show op (K₁.X a) = op (K₁.X b) by rw [hab]) := by
        intro _ _ hab; subst hab; simp
      refine ShortComplex.hom_ext _ _ (hsq _ _ h1) ?_ (hsq _ _ h3)
      change 𝟙 (op (K₂.X (-i))) ≫ (f.f (-i)).op = (f.f (-i)).op ≫ 𝟙 (op (K₁.X (-i)))
      rw [Category.id_comp, Category.comp_id])
  exact ShortComplex.quasiIso_iff_of_arrow_mk_iso φ₁ φ₂ eArrow

private lemma negOp_quasiIso_iff {K₁ K₂ : CochainComplex A₀.{u} ℤ} (f : K₁ ⟶ K₂) :
    QuasiIso (negOpFunctor.{u}.map f.op) ↔ QuasiIso f := by
  rw [quasiIso_iff, quasiIso_iff]
  refine ⟨fun h j => ?_, fun h i => (negOp_quasiIsoAt_iff f i).mpr (h (-i))⟩
  have hj := (negOp_quasiIsoAt_iff f (-j)).mp (h (-j))
  rwa [neg_neg] at hj

theorem refute_main :
    ¬ (∀ (A : Type (u + 1)) [Category.{u} A] [Abelian A]
        (B : ObjectProperty A),
        IsWeakSerreSubcategory B →
        ∀ K : (minusWithCohomology B).FullSubcategory,
          ¬ IsZero K.obj →
          ∃ (X : (boundedWithCohomology B).FullSubcategory)
            (f : (boundedToMinus A).obj X.obj ⟶ K.obj),
            f ≠ 0) := by
  intro hmain
  let A : Type (u + 1) := (A₀.{u})ᵒᵖ
  let B : ObjectProperty A := finProp.{u}.op
  have hB : IsWeakSerreSubcategory B := finProp_op_isWeakSerre.{u}
  -- Equivalence `(DerivedCategory A₀)ᵒᵖ ≌ DerivedCategory A` via universal property of `Q`.
  let W₀ := HomologicalComplex.quasiIso A₀.{u} (ComplexShape.up ℤ)
  let WA := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  have hinv1 : W₀.op.IsInvertedBy (negOpFunctor.{u} ⋙ DerivedCategory.Q (C := A)) := by
    intro K₁ K₂ f hf
    dsimp
    have : QuasiIso (negOpFunctor.{u}.map f) := (negOp_quasiIso_iff f.unop).mpr hf
    infer_instance
  have hinv2 : WA.IsInvertedBy (negUnopFunctor.{u} ⋙ (DerivedCategory.Q (C := A₀.{u})).op) := by
    intro L₁ L₂ g hg
    dsimp
    have hq : QuasiIso (negUnopFunctor.{u}.map g).unop := by
      rw [← negOp_quasiIso_iff]
      have hiso : Arrow.mk (negOpFunctor.{u}.map (negUnopFunctor.{u}.map g).unop.op) ≅
          Arrow.mk g :=
        Arrow.isoMk (negOpCounitIso.app L₁) (negOpCounitIso.app L₂)
          (negOpCounitIso.hom.naturality g).symm
      exact (_root_.quasiIso_iff_of_arrow_mk_iso _ _ hiso).mpr hg
    have : QuasiIso (negUnopFunctor.{u}.map g).unop := hq
    exact inferInstanceAs (IsIso ((DerivedCategory.Q.map (negUnopFunctor.{u}.map g).unop).op))
  let F : (DerivedCategory A₀.{u})ᵒᵖ ⥤ DerivedCategory A :=
    Localization.lift (negOpFunctor.{u} ⋙ DerivedCategory.Q (C := A)) hinv1
      (DerivedCategory.Q (C := A₀.{u})).op
  let G : DerivedCategory A ⥤ (DerivedCategory A₀.{u})ᵒᵖ :=
    Localization.lift (negUnopFunctor.{u} ⋙ (DerivedCategory.Q (C := A₀.{u})).op) hinv2
      (DerivedCategory.Q (C := A))
  let eF : (DerivedCategory.Q (C := A₀.{u})).op ⋙ F ≅
      negOpFunctor.{u} ⋙ DerivedCategory.Q (C := A) :=
    Localization.fac _ hinv1 (DerivedCategory.Q (C := A₀.{u})).op
  let eG : DerivedCategory.Q (C := A) ⋙ G ≅
      negUnopFunctor.{u} ⋙ (DerivedCategory.Q (C := A₀.{u})).op :=
    Localization.fac _ hinv2 (DerivedCategory.Q (C := A))
  -- Build the counterexample `K ∈ D^-_B(A)`.
  let Kraw : CochainComplex A ℤ := negOpFunctor.{u}.obj (op CColim.{u})
  have : Kraw.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have : IsEmpty (CColimBasis (-i)) := ccolimBasis_isEmpty_of_neg (by omega)
    have hz : IsZero (CColim.{u}.X (-i)) :=
      (ModuleCat.isZero_iff_subsingleton).mpr
        ⟨fun x y => ULift.ext _ _ (Finsupp.ext fun b => isEmptyElim b)⟩
    exact hz.op
  have hKminus : DerivedCategory.TStructure.t.minus (DerivedCategory.Q.obj Kraw) :=
    ⟨0, ⟨Kraw, Iso.refl _, inferInstance⟩⟩
  let Kmin : DerivedCategory.Minus A := ⟨DerivedCategory.Q.obj Kraw, hKminus⟩
  have hKcoh : minusWithCohomology B Kmin := by
    intro n
    let eH : (DerivedCategory.homologyFunctor A n).obj Kmin.obj ≅
        op (CColim.{u}.homology (-n)) :=
      (DerivedCategory.homologyFunctorFactors A n).app Kraw ≪≫ negOpHomologyIso CColim.{u} n
    change Finite ((DerivedCategory.homologyFunctor A n).obj Kmin.obj).unop
    have : Finite (CColim.{u}.homology (-n)) := cColim_homology_finite' (-n)
    exact Finite.of_equiv _ eH.unop.toLinearEquiv.toEquiv
  let Kfull : (minusWithCohomology B).FullSubcategory := ⟨Kmin, hKcoh⟩
  have hKnz : ¬ IsZero Kfull.obj := by
    intro hz
    have hzD : IsZero Kmin.obj :=
      (DerivedCategory.Minus.ι (C := A)).map_isZero hz
    have hzH : IsZero ((DerivedCategory.homologyFunctor A 0).obj Kmin.obj) :=
      Functor.map_isZero _ hzD
    have hz0 : IsZero (op (CColim.{u}.homology (-0))) :=
      hzH.of_iso (((DerivedCategory.homologyFunctorFactors A 0).app Kraw ≪≫
        negOpHomologyIso CColim.{u} 0).symm)
    simp only [neg_zero] at hz0
    exact cColim_homology_zero_not_isZero.{u} hz0.unop
  obtain ⟨X, f, hf⟩ := hmain A B hB Kfull hKnz
  apply hf
  -- Extract `Xraw : CochainComplex A ℤ` representing `X.obj.obj` and transport `f` via `G`.
  rcases X.obj.property with ⟨⟨a, hXa⟩, ⟨b, hXb⟩⟩
  have : X.obj.obj.IsGE a := hXa
  have : X.obj.obj.IsLE b := hXb
  let Xraw : CochainComplex A ℤ := DerivedCategory.Q.objPreimage X.obj.obj
  let eX : DerivedCategory.Q.obj Xraw ≅ X.obj.obj := DerivedCategory.Q.objObjPreimageIso X.obj.obj
  let fD : X.obj.obj ⟶ DerivedCategory.Q.obj Kraw := (DerivedCategory.Minus.ι (C := A)).map f
  let Yraw : CochainComplex A₀.{u} ℤ := (negUnopFunctor.{u}.obj Xraw).unop
  let Y : DerivedCategory A₀.{u} := DerivedCategory.Q.obj Yraw
  have hYcoh : ∀ m : ℤ, Finite ((DerivedCategory.homologyFunctor A₀.{u} m).obj Y) := by
    intro m
    have hXm : Finite ((DerivedCategory.homologyFunctor A (-m)).obj X.obj.obj).unop := X.property (-m)
    have := hXm
    -- Note `negOpFunctor (op Yraw) ≅ Xraw` via `negOpCounitIso.app Xraw`.
    let e2 : (negOpFunctor.{u}.obj (op Yraw)).homology (-m) ≅
        (DerivedCategory.homologyFunctor A (-m)).obj X.obj.obj :=
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) (-m)).mapIso
          (negOpCounitIso.app Xraw) ≪≫
        ((DerivedCategory.homologyFunctorFactors A (-m)).app Xraw).symm ≪≫
        (DerivedCategory.homologyFunctor A (-m)).mapIso eX
    let e0 : Yraw.homology (- -m) ≅ Yraw.homology m :=
      eqToIso (congrArg (fun k => Yraw.homology k) (neg_neg m))
    let e3 : (DerivedCategory.homologyFunctor A₀.{u} m).obj Y ≅
        ((DerivedCategory.homologyFunctor A (-m)).obj X.obj.obj).unop :=
      (DerivedCategory.homologyFunctorFactors A₀.{u} m).app Yraw ≪≫ e0.symm ≪≫
        (negOpHomologyIso Yraw (-m)).unop ≪≫ e2.unop.symm
    exact Finite.of_equiv _ e3.toLinearEquiv.toEquiv.symm
  have hYiso : ∀ m : ℤ,
      Nonempty ((DerivedCategory.homologyFunctor A₀.{u} m).obj Y ≅
        ((DerivedCategory.homologyFunctor A (-m)).obj X.obj.obj).unop) := fun m => by
    let e2 : (negOpFunctor.{u}.obj (op Yraw)).homology (-m) ≅
        (DerivedCategory.homologyFunctor A (-m)).obj X.obj.obj :=
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) (-m)).mapIso
          (negOpCounitIso.app Xraw) ≪≫
        ((DerivedCategory.homologyFunctorFactors A (-m)).app Xraw).symm ≪≫
        (DerivedCategory.homologyFunctor A (-m)).mapIso eX
    have hmm : - -m = m := neg_neg m
    let e0 : Yraw.homology (- -m) ≅ Yraw.homology m :=
      eqToIso (congrArg (fun k => Yraw.homology k) hmm)
    exact ⟨(DerivedCategory.homologyFunctorFactors A₀.{u} m).app Yraw ≪≫ e0.symm ≪≫
      (negOpHomologyIso Yraw (-m)).unop ≪≫ e2.unop.symm⟩
  have hYge : Y.IsGE (-b) := by
    rw [DerivedCategory.isGE_iff]
    intro m hm
    obtain ⟨em⟩ := hYiso m
    exact ((DerivedCategory.isLE_iff X.obj.obj b).mp hXb (-m) (by omega)).unop.of_iso em
  have hYle : Y.IsLE (-a) := by
    rw [DerivedCategory.isLE_iff]
    intro m hm
    obtain ⟨em⟩ := hYiso m
    exact ((DerivedCategory.isGE_iff X.obj.obj a).mp hXa (-m) (by omega)).unop.of_iso em
  -- Apply `G` to `fD : X.obj.obj ⟶ Q.obj Kraw`: gives a morphism `Q.obj CColim ⟶ Y`, hence `0`.
  have hGzero : ∀ (h : X.obj.obj ⟶ DerivedCategory.Q.obj Kraw), G.map h = 0 := by
    intro h
    let eGK : G.obj (DerivedCategory.Q.obj Kraw) ≅ op (DerivedCategory.Q.obj CColim.{u}) :=
      eG.app Kraw ≪≫
        (DerivedCategory.Q (C := A₀.{u})).op.mapIso (negOpUnitIso.symm.app (op CColim.{u}))
    let eGX : G.obj X.obj.obj ≅ op Y := G.mapIso eX.symm ≪≫ eG.app Xraw
    let g₀ : DerivedCategory.Q.obj CColim.{u} ⟶ Y := (eGX.inv ≫ G.map h ≫ eGK.hom).unop
    have hg₀ : g₀ = 0 :=
      hom_CColim_bounded_zero ((-a) - (-b)).toNat (-b) (-a) (by omega) Y hYge hYle hYcoh g₀
    have hop : eGX.inv ≫ G.map h ≫ eGK.hom = 0 := Quiver.Hom.unop_inj hg₀
    exact (cancel_epi eGX.inv).mp ((cancel_mono eGK.hom).mp (by simpa [Category.assoc] using hop))
  -- `G` is faithful since `G ⋙ F ≅ 𝟭 (DerivedCategory A)`.
  let eFG : G ⋙ F ≅ 𝟭 (DerivedCategory A) :=
    Localization.liftNatIso (DerivedCategory.Q (C := A)) WA
      (DerivedCategory.Q (C := A) ⋙ G ⋙ F) (DerivedCategory.Q (C := A)) (G ⋙ F) (𝟭 _)
      (Functor.isoWhiskerRight eG F ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft negUnopFunctor.{u} eF ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight negOpCounitIso (DerivedCategory.Q (C := A)) ≪≫
        Functor.leftUnitor _)
  have hFGeq : F.map (G.map fD) = F.map (G.map (0 : X.obj.obj ⟶ DerivedCategory.Q.obj Kraw)) := by
    rw [hGzero fD, hGzero 0]
  have hnat1 := eFG.hom.naturality fD
  have hnat0 := eFG.hom.naturality (0 : X.obj.obj ⟶ DerivedCategory.Q.obj Kraw)
  dsimp at hnat1 hnat0
  have hfD0 : fD = 0 := (cancel_epi (eFG.hom.app X.obj.obj)).mp
    (hnat1.symm.trans (hFGeq ▸ hnat0))
  exact InducedCategory.hom_ext hfD0

end DerivedVanishing

end

end MO490367Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490367.main) :=
  MO490367Disproof.refute_main
