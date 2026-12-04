import OMAStatements.S_mo_7279

-- Problem: Sums of injective modules, products of projective modules?
-- Upstream: formal-conjectures statements/mo-7279.lean:0 (declaration OMA.S_mo_7279.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO7279Proof

universe u

abbrev k : Type u := ULift.{u} (ZMod 2)

structure Block (n : ℕ) : Type u where
  d : Fin (n + 1) → k.{u}
  a : Fin n → k.{u}

lemma Block.ext {n : ℕ} {x y : Block.{u} n} (hd : x.d = y.d) (ha : x.a = y.a) : x = y := by
  cases x; cases y; subst hd; subst ha; rfl

instance (n : ℕ) : Zero (Block.{u} n) := ⟨⟨0, 0⟩⟩
instance (n : ℕ) : One (Block.{u} n) := ⟨⟨1, 0⟩⟩
instance (n : ℕ) : Add (Block.{u} n) := ⟨fun x y => ⟨x.d + y.d, x.a + y.a⟩⟩
instance (n : ℕ) : Neg (Block.{u} n) := ⟨fun x => ⟨-x.d, -x.a⟩⟩
instance (n : ℕ) : Sub (Block.{u} n) := ⟨fun x y => ⟨x.d - y.d, x.a - y.a⟩⟩
instance (n : ℕ) : Mul (Block.{u} n) :=
  ⟨fun x y => ⟨x.d * y.d, fun j => x.d j.castSucc * y.a j + x.a j * y.d j.succ⟩⟩

@[simp] lemma Block.zero_d (n : ℕ) : (0 : Block.{u} n).d = 0 := rfl
@[simp] lemma Block.zero_a (n : ℕ) : (0 : Block.{u} n).a = 0 := rfl
@[simp] lemma Block.one_d (n : ℕ) : (1 : Block.{u} n).d = 1 := rfl
@[simp] lemma Block.one_a (n : ℕ) : (1 : Block.{u} n).a = 0 := rfl
@[simp] lemma Block.add_d (n : ℕ) (x y : Block.{u} n) : (x + y).d = x.d + y.d := rfl
@[simp] lemma Block.add_a (n : ℕ) (x y : Block.{u} n) : (x + y).a = x.a + y.a := rfl
@[simp] lemma Block.neg_d (n : ℕ) (x : Block.{u} n) : (-x).d = -x.d := rfl
@[simp] lemma Block.neg_a (n : ℕ) (x : Block.{u} n) : (-x).a = -x.a := rfl
@[simp] lemma Block.sub_d (n : ℕ) (x y : Block.{u} n) : (x - y).d = x.d - y.d := rfl
@[simp] lemma Block.sub_a (n : ℕ) (x y : Block.{u} n) : (x - y).a = x.a - y.a := rfl
@[simp] lemma Block.mul_d (n : ℕ) (x y : Block.{u} n) : (x * y).d = x.d * y.d := rfl
@[simp] lemma Block.mul_a (n : ℕ) (x y : Block.{u} n) (j : Fin n) :
    (x * y).a j = x.d j.castSucc * y.a j + x.a j * y.d j.succ := rfl

instance (n : ℕ) : Ring (Block.{u} n) where
  add := (· + ·)
  add_assoc x y z := by apply Block.ext <;> funext j <;> simp [add_assoc]
  zero := 0
  zero_add x := by apply Block.ext <;> funext j <;> simp
  add_zero x := by apply Block.ext <;> funext j <;> simp
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg x y := by apply Block.ext <;> funext j <;> simp [sub_eq_add_neg]
  neg_add_cancel x := by apply Block.ext <;> funext j <;> simp
  add_comm x y := by apply Block.ext <;> funext j <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul := (· * ·)
  mul_assoc x y z := by apply Block.ext <;> funext j <;> simp <;> ring
  one := 1
  one_mul x := by apply Block.ext <;> funext j <;> simp
  mul_one x := by apply Block.ext <;> funext j <;> simp
  zero_mul x := by apply Block.ext <;> funext j <;> simp
  mul_zero x := by apply Block.ext <;> funext j <;> simp
  left_distrib x y z := by apply Block.ext <;> funext j <;> simp <;> ring
  right_distrib x y z := by apply Block.ext <;> funext j <;> simp <;> ring

noncomputable instance (n : ℕ) : Fintype (Block.{u} n) :=
  Fintype.ofEquiv ((Fin (n + 1) → k.{u}) × (Fin n → k.{u}))
    ⟨fun p => ⟨p.1, p.2⟩, fun b => (b.d, b.a), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

def constBlock (n : ℕ) (c : k.{u}) : Block.{u} n := ⟨fun _ => c, fun _ => 0⟩

@[simp] lemma constBlock_zero (n : ℕ) : constBlock n (0 : k.{u}) = 0 := by apply Block.ext <;> funext j <;> rfl
@[simp] lemma constBlock_one (n : ℕ) : constBlock n (1 : k.{u}) = 1 := by apply Block.ext <;> funext j <;> rfl
@[simp] lemma constBlock_neg (n : ℕ) (c : k.{u}) : constBlock n (-c) = -constBlock n c := by
  apply Block.ext <;> funext j <;> simp [constBlock]
@[simp] lemma constBlock_add (n : ℕ) (c₁ c₂ : k.{u}) :
    constBlock n (c₁ + c₂) = constBlock n c₁ + constBlock n c₂ := by
  apply Block.ext <;> funext j <;> simp [constBlock]
@[simp] lemma constBlock_mul (n : ℕ) (c₁ c₂ : k.{u}) :
    constBlock n (c₁ * c₂) = constBlock n c₁ * constBlock n c₂ := by
  apply Block.ext <;> funext j <;> simp [constBlock]

def RSubring : Subring (k.{u} × (∀ n : ℕ, Block.{u} n)) where
  carrier := {p | ∃ N : ℕ, ∀ n, N ≤ n → p.2 n = constBlock n p.1}
  zero_mem' := ⟨0, fun n _ => by simp⟩
  one_mem' := ⟨0, fun n _ => by simp⟩
  neg_mem' := by
    rintro ⟨c, b⟩ ⟨N, hN⟩
    dsimp only at hN
    exact ⟨N, fun n hn => by
      change -(b n) = constBlock n (-c)
      rw [hN n hn, constBlock_neg]⟩
  add_mem' := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    dsimp only at h₁ h₂
    exact ⟨max N₁ N₂, fun n hn => by
      change b₁ n + b₂ n = constBlock n (c₁ + c₂)
      rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn),
        constBlock_add]⟩
  mul_mem' := by
    rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    dsimp only at h₁ h₂
    exact ⟨max N₁ N₂, fun n hn => by
      change b₁ n * b₂ n = constBlock n (c₁ * c₂)
      rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn),
        constBlock_mul]⟩

abbrev R : Type u := RSubring.{u}

lemma R.ext {r s : R.{u}} (h1 : r.1.1 = s.1.1) (h2 : ∀ n, r.1.2 n = s.1.2 n) : r = s := by
  apply Subtype.ext
  exact Prod.ext h1 (funext h2)

def constR : k.{u} →+* R.{u} where
  toFun c := ⟨(c, fun n => constBlock n c), ⟨0, fun _ _ => rfl⟩⟩
  map_one' := by apply R.ext <;> simp
  map_mul' x y := by apply R.ext <;> simp
  map_zero' := by apply R.ext <;> simp
  map_add' x y := by apply R.ext <;> simp

instance : Algebra k.{u} R.{u} :=
  constR.toAlgebra' (fun c r => by
    apply R.ext
    · simp [constR, mul_comm]
    · intro n; apply Block.ext <;> funext j <;> simp [constR, constBlock, mul_comm])

@[simp] lemma algebraMap_fst (c : k.{u}) : (algebraMap k.{u} R.{u} c).1.1 = c := rfl
@[simp] lemma algebraMap_snd (c : k.{u}) (n : ℕ) :
    (algebraMap k.{u} R.{u} c).1.2 n = constBlock n c := rfl

lemma smul_R_fst (c : k.{u}) (r : R.{u}) : (c • r).1.1 = c * r.1.1 := rfl
lemma smul_R_snd (c : k.{u}) (r : R.{u}) (n : ℕ) :
    (c • r).1.2 n = constBlock n c * r.1.2 n := rfl

def aug : R.{u} →+* k.{u} where
  toFun r := r.1.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def idem (n : ℕ) : R.{u} :=
  ⟨(0, fun m => if m = n then 1 else 0),
    ⟨n + 1, fun m hm => by simp [Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self n) hm)]⟩⟩

lemma idem_central (n : ℕ) (r : R.{u}) : idem n * r = r * idem n := by
  apply R.ext
  · simp [idem]
  · intro m; by_cases h : m = n <;> simp [idem, h]

lemma idem_idem (n : ℕ) : idem.{u} n * idem n = idem n := by
  apply R.ext
  · simp [idem]
  · intro m; by_cases h : m = n <;> simp [idem, h]

lemma idem_mul_ne {m n : ℕ} (h : m ≠ n) : idem.{u} m * idem n = 0 := by
  apply R.ext
  · simp [idem]
  · intro t; by_cases ht : t = m
    · subst ht; simp [idem, h]
    · simp [idem, ht]

@[simp] lemma idem_mul_fst (n : ℕ) (r : R.{u}) : (idem n * r).1.1 = 0 := by simp [idem]
@[simp] lemma idem_mul_snd_self (n : ℕ) (r : R.{u}) : (idem n * r).1.2 n = r.1.2 n := by simp [idem]
lemma idem_mul_snd_ne {m n : ℕ} (h : m ≠ n) (r : R.{u}) : (idem n * r).1.2 m = 0 := by
  simp [idem, h]

lemma ker_aug_eq_sum (r : R.{u}) (hr : aug r = 0) :
    ∃ N : ℕ, r = ∑ n ∈ Finset.range N, idem n * r := by
  rcases r.2 with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  apply R.ext
  · have hfst : ∀ s : Finset ℕ, (∑ n ∈ s, idem.{u} n * r).1.1 = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        change (idem a * r).1.1 + (∑ n ∈ s, idem.{u} n * r).1.1 = 0
        rw [idem_mul_fst, ih, zero_add]
    have hr0 : r.1.1 = 0 := hr
    rw [hr0, hfst]
  · intro m
    have hsum : ∀ s : Finset ℕ, (∑ n ∈ s, idem.{u} n * r).1.2 m =
        ∑ n ∈ s, (idem n * r).1.2 m := by
      intro s; induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (idem a * r).1.2 m + (∑ n ∈ s, idem.{u} n * r).1.2 m = _
        rw [ih]
    rw [hsum]
    by_cases hm : m < N
    · rw [Finset.sum_eq_single m]
      · exact (idem_mul_snd_self m r).symm
      · intro b _ hb; exact idem_mul_snd_ne hb.symm r
      · intro hmem; exact absurd (Finset.mem_range.mpr hm) hmem
    · have hm' : N ≤ m := not_lt.mp hm
      have hrm : r.1.2 m = 0 := by
        have hr0 : r.1.1 = 0 := hr
        rw [hN m hm', hr0, constBlock_zero]
      rw [hrm, Finset.sum_eq_zero]
      intro b _
      by_cases hbm : m = b
      · subst hbm; simp [hrm]
      · exact idem_mul_snd_ne hbm r

lemma k_ne_zero_eq_one {c : k.{u}} (hc : c ≠ 0) : c = 1 := by
  obtain ⟨z⟩ := c
  fin_cases z
  · exact absurd rfl hc
  · rfl

lemma injective_of_ann_idem {X : Type u} [AddCommGroup X] [Module R.{u} X]
    (hX : ∀ n (x : X), idem n • x = 0) : Module.Injective R.{u} X := by
  apply Module.Baer.injective
  intro I f
  have hker : ∀ y : I, aug y.1 = 0 → f y = 0 := by
    intro y hy
    rcases ker_aug_eq_sum y.1 hy with ⟨N, hN⟩
    have hy_eq : y = ∑ n ∈ Finset.range N, idem n • y := by
      apply Subtype.ext
      change y.1 = (∑ n ∈ Finset.range N, idem n • y).1
      rw [AddSubmonoidClass.coe_finset_sum]
      exact hN
    calc f y = f (∑ n ∈ Finset.range N, idem n • y) := by rw [← hy_eq]
      _ = ∑ n ∈ Finset.range N, idem n • f y := by simp [map_sum, LinearMap.map_smul]
      _ = 0 := Finset.sum_eq_zero (fun n _ => hX n (f y))
  by_cases hI : ∃ x : I, aug x.1 ≠ 0
  · rcases hI with ⟨x, hx⟩
    have hx1 : aug x.1 = 1 := k_ne_zero_eq_one hx
    refine ⟨LinearMap.toSpanSingleton R.{u} X (f x), fun y hy => ?_⟩
    have hdiff : aug (y - y * x.1) = 0 := by simp [hx1]
    have hmem : y - y * x.1 ∈ I := I.sub_mem hy (I.mul_mem_left y x.2)
    have h0 := hker ⟨y - y * x.1, hmem⟩ hdiff
    have hsub : (⟨y - y * x.1, hmem⟩ : I) = ⟨y, hy⟩ - y • x := by apply Subtype.ext; rfl
    rw [hsub, map_sub, LinearMap.map_smul, sub_eq_zero] at h0
    simp [LinearMap.toSpanSingleton_apply, h0]
  · push_neg at hI
    refine ⟨0, fun y hy => ?_⟩
    simp [(hker ⟨y, hy⟩ (hI ⟨y, hy⟩)).symm]

def eFixed (n : ℕ) (S : Type u) [AddCommGroup S] [Module R.{u} S] : Submodule R.{u} S where
  carrier := {x | idem n • x = x}
  zero_mem' := by simp
  add_mem' hx hy := by
    change idem n • (_ + _) = _ + _
    rw [smul_add, hx, hy]
  smul_mem' r x hx := by
    change idem n • (r • x) = r • x
    rw [← mul_smul, idem_central, mul_smul, hx]

lemma injective_eFixed (n : ℕ) (E : ℕ → Type u) [∀ i, AddCommGroup (E i)]
    [∀ i, Module R.{u} (E i)] (hE : ∀ i, Module.Injective R.{u} (E i)) :
    Module.Injective R.{u} (eFixed n (DirectSum ℕ E)) := by
  classical
  apply Module.Baer.injective
  intro I f
  let proj : I → Block.{u} n := fun y => y.1.1.2 n
  have hproj : ∀ y₁ y₂ : I, proj y₁ = proj y₂ → f y₁ = f y₂ := by
    intro y₁ y₂ h12
    have hidem : idem n * y₁.1 = idem n * y₂.1 := by
      apply R.ext
      · rw [idem_mul_fst, idem_mul_fst]
      · intro m; by_cases hm : m = n
        · subst hm; rw [idem_mul_snd_self, idem_mul_snd_self]; exact h12
        · rw [idem_mul_snd_ne hm y₁.1, idem_mul_snd_ne hm y₂.1]
    have hsub : idem n • y₁ = idem n • y₂ := by apply Subtype.ext; exact hidem
    calc f y₁ = idem n • f y₁ := Subtype.ext ((f y₁).2).symm
      _ = f (idem n • y₁) := (f.map_smul _ _).symm
      _ = f (idem n • y₂) := by rw [hsub]
      _ = idem n • f y₂ := f.map_smul _ _
      _ = f y₂ := Subtype.ext (f y₂).2
  let toVal : Block.{u} n → DirectSum ℕ E := fun b =>
    if h : ∃ y : I, proj y = b then (f h.choose).1 else 0
  have htoVal : ∀ y : I, (f y).1 = toVal (proj y) := by
    intro y
    have hex : ∃ y' : I, proj y' = proj y := ⟨y, rfl⟩
    simp only [toVal, dif_pos hex]
    exact congrArg Subtype.val (hproj y hex.choose hex.choose_spec.symm)
  let F : Finset ℕ := Finset.univ.biUnion (fun b : Block.{u} n => (toVal b).support)
  have hsupp : ∀ y : I, (f y).1.support ⊆ F := by
    intro y i hi
    rw [htoVal y] at hi
    exact Finset.mem_biUnion.mpr ⟨proj y, Finset.mem_univ _, hi⟩
  have hg : ∀ i : F, ∃ g : R.{u} →ₗ[R.{u}] E i.1,
      ∀ y hy, g y = DirectSum.component R.{u} ℕ E i.1 (f ⟨y, hy⟩).1 := by
    intro i
    have hbi := (hE i.1).out I.subtype I.injective_subtype
      ((DirectSum.component R.{u} ℕ E i.1).comp ((eFixed n (DirectSum ℕ E)).subtype.comp f))
    rcases hbi with ⟨g, hg⟩
    exact ⟨g, fun y hy => hg ⟨y, hy⟩⟩
  choose g hg using hg
  let G0 : R.{u} →ₗ[R.{u}] DirectSum ℕ E :=
    ∑ i : F, (DirectSum.lof R.{u} ℕ E i.1).comp (g i)
  let G : R.{u} →ₗ[R.{u}] eFixed n (DirectSum ℕ E) :=
    { toFun := fun r => ⟨idem n • G0 r, by
        change idem n • (idem n • G0 r) = idem n • G0 r
        rw [← mul_smul, idem_idem]⟩
      map_add' := fun r s => by apply Subtype.ext; simp [map_add, smul_add]
      map_smul' := fun c r => by
        apply Subtype.ext
        rw [G0.map_smul]
        change idem n • (c • G0 r) = c • (idem n • G0 r)
        rw [← mul_smul, idem_central, mul_smul] }
  refine ⟨G, fun y hy => ?_⟩
  apply Subtype.ext
  change idem n • G0 y = (f ⟨y, hy⟩).1
  have hG0 : G0 y = (f ⟨y, hy⟩).1 := by
    have h1 : G0 y = ∑ i : F, DirectSum.of E i.1 ((f ⟨y, hy⟩).1 i.1) := by
      simp only [G0, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg i y hy]
      rfl
    rw [h1, Finset.sum_coe_sort F (fun i => DirectSum.of E i ((f ⟨y, hy⟩).1 i)),
      ← Finset.sum_subset (hsupp ⟨y, hy⟩) (fun i _ hi => by
        rw [DFinsupp.notMem_support_iff.mp hi, map_zero])]
    exact DirectSum.sum_support_of (f ⟨y, hy⟩).1
  rw [hG0]
  exact (f ⟨y, hy⟩).2

def TSub (S : Type u) [AddCommGroup S] [Module R.{u} S] : Submodule R.{u} S where
  carrier := {x | ∀ n, idem n • x = 0}
  zero_mem' := fun _ => by simp
  add_mem' hx hy n := by simp [smul_add, hx n, hy n]
  smul_mem' r x hx n := by
    change idem n • (r • x) = 0
    rw [← mul_smul, idem_central, mul_smul, hx n, smul_zero]

lemma injDimLE_one_directSum (E : ℕ → Type u) [∀ i, AddCommGroup (E i)]
    [∀ i, Module R.{u} (E i)] (hE : ∀ i, Module.Injective R.{u} (E i)) :
    OMA.S_mo_7279.InjDimLE R.{u} 1 (DirectSum ℕ E) := by
  let S := DirectSum ℕ E
  have hT_inj : Module.Injective R.{u} (TSub S) :=
    injective_of_ann_idem (fun n x => by apply Subtype.ext; exact x.2 n)
  obtain ⟨p, hp⟩ := hT_inj.out (TSub S).subtype (TSub S).injective_subtype
    (LinearMap.id (R := R.{u}) (M := TSub S))
  have hp_val : ∀ x : TSub S, p x.1 = x := fun x => hp x
  let P := TSub S × (∀ n : ℕ, eFixed n S)
  have : ∀ n, Module.Injective R.{u} (eFixed n S) := fun n => injective_eFixed n E hE
  have hPi_inj : Module.Injective R.{u} (∀ n : ℕ, eFixed n S) :=
    Module.Injective.pi R.{u} (fun n => eFixed n S)
  have hP_inj : Module.Injective R.{u} P := by
    apply Module.Baer.injective
    intro I f
    obtain ⟨g1, hg1⟩ := hT_inj.out I.subtype I.injective_subtype
      { toFun := fun x => (f x).1
        map_add' := fun x y => congrArg Prod.fst (f.map_add x y)
        map_smul' := fun r x => congrArg Prod.fst (f.map_smul r x) }
    obtain ⟨g2, hg2⟩ := hPi_inj.out I.subtype I.injective_subtype
      { toFun := fun x => (f x).2
        map_add' := fun x y => congrArg Prod.snd (f.map_add x y)
        map_smul' := fun r x => congrArg Prod.snd (f.map_smul r x) }
    refine ⟨{ toFun := fun r => (g1 r, g2 r)
              map_add' := fun r s => Prod.ext (g1.map_add r s) (g2.map_add r s)
              map_smul' := fun r s => Prod.ext (g1.map_smul r s) (g2.map_smul r s) },
      fun x hx => Prod.ext (hg1 ⟨x, hx⟩) (hg2 ⟨x, hx⟩)⟩
  let emb : S →ₗ[R.{u}] P :=
    { toFun := fun x => (p x, fun n => ⟨idem n • x, by
        change idem n • (idem n • x) = idem n • x
        rw [← mul_smul, idem_idem]⟩)
      map_add' := fun x y => Prod.ext (p.map_add x y)
        (funext fun n => Subtype.ext (smul_add (idem n) x y))
      map_smul' := fun r x => Prod.ext (p.map_smul r x)
        (funext fun n => Subtype.ext (by
          change idem n • (r • x) = r • (idem n • x)
          rw [← mul_smul, idem_central, mul_smul])) }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxn : ∀ n, idem n • x = 0 := fun n =>
      congrArg Subtype.val (congrFun (Prod.ext_iff.mp hx).2 n)
    have hpx : p x = 0 := (Prod.ext_iff.mp hx).1
    have hmem : x ∈ TSub S := hxn
    have := hp_val ⟨x, hmem⟩
    rw [hpx] at this
    exact congrArg Subtype.val this.symm
  refine ⟨P, inferInstance, inferInstance, emb, hemb_inj, hP_inj, ?_⟩
  apply injective_of_ann_idem
  intro n q
  obtain ⟨⟨t, u⟩, rfl⟩ := Submodule.mkQ_surjective emb.range q
  rw [← (emb.range.mkQ).map_smul]
  change Submodule.Quotient.mk (idem n • (t, u)) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨(u n).1, ?_⟩
  have hun : idem n • (u n).1 = (u n).1 := (u n).2
  have hpu : p (u n).1 = 0 := by
    calc p (u n).1 = p (idem n • (u n).1) := by rw [hun]
      _ = idem n • p (u n).1 := p.map_smul _ _
      _ = 0 := Subtype.ext ((p (u n).1).2 n)
  apply Prod.ext
  · apply Subtype.ext; simp [emb, hpu, t.2 n]
  · funext m
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_snd, Pi.smul_apply]
    apply Subtype.ext
    change idem m • (u n).1 = idem n • (u m).1
    by_cases hm : m = n
    · subst hm; rw [hun]
    · have h1 : idem m • (u n).1 = 0 := by
        rw [← hun, ← mul_smul, idem_mul_ne hm, zero_smul]
      have h2 : idem n • (u m).1 = 0 := by
        rw [← (u m).2, ← mul_smul, idem_mul_ne (Ne.symm hm), zero_smul]
      rw [h1, h2]

-- Part B: Simple and Edge modules

structure Simple (n : ℕ) (j : Fin (n + 1)) : Type u where
  val : k.{u}

lemma Simple.ext {n : ℕ} {j : Fin (n + 1)} {x y : Simple.{u} n j} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; subst h; rfl

instance (n : ℕ) (j : Fin (n + 1)) : Zero (Simple.{u} n j) := ⟨⟨0⟩⟩
instance (n : ℕ) (j : Fin (n + 1)) : Add (Simple.{u} n j) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance (n : ℕ) (j : Fin (n + 1)) : Neg (Simple.{u} n j) := ⟨fun x => ⟨-x.val⟩⟩
instance (n : ℕ) (j : Fin (n + 1)) : Sub (Simple.{u} n j) := ⟨fun x y => ⟨x.val - y.val⟩⟩

@[simp] lemma Simple.zero_val (n : ℕ) (j : Fin (n + 1)) : (0 : Simple.{u} n j).val = 0 := rfl
@[simp] lemma Simple.add_val (n : ℕ) (j : Fin (n + 1)) (x y : Simple.{u} n j) :
    (x + y).val = x.val + y.val := rfl
@[simp] lemma Simple.neg_val (n : ℕ) (j : Fin (n + 1)) (x : Simple.{u} n j) :
    (-x).val = -x.val := rfl
@[simp] lemma Simple.sub_val (n : ℕ) (j : Fin (n + 1)) (x y : Simple.{u} n j) :
    (x - y).val = x.val - y.val := rfl

instance (n : ℕ) (j : Fin (n + 1)) : AddCommGroup (Simple.{u} n j) where
  add := (· + ·)
  add_assoc x y z := by apply Simple.ext; simp [add_assoc]
  zero := 0
  zero_add x := by apply Simple.ext; simp
  add_zero x := by apply Simple.ext; simp
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg x y := by apply Simple.ext; simp [sub_eq_add_neg]
  neg_add_cancel x := by apply Simple.ext; simp
  add_comm x y := by apply Simple.ext; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (n : ℕ) (j : Fin (n + 1)) : Module k.{u} (Simple.{u} n j) where
  smul c x := ⟨c * x.val⟩
  one_smul x := by apply Simple.ext; show (1 : k.{u}) * x.val = x.val; simp
  mul_smul c₁ c₂ x := by apply Simple.ext; show (c₁ * c₂) * x.val = c₁ * (c₂ * x.val); ring
  smul_zero c := by apply Simple.ext; show c * (0 : k.{u}) = 0; simp
  smul_add c x y := by apply Simple.ext; show c * (x.val + y.val) = c * x.val + c * y.val; ring
  add_smul c₁ c₂ x := by apply Simple.ext; show (c₁ + c₂) * x.val = c₁ * x.val + c₂ * x.val; ring
  zero_smul x := by apply Simple.ext; show (0 : k.{u}) * x.val = 0; simp

instance (n : ℕ) (j : Fin (n + 1)) : Module R.{u} (Simple.{u} n j) where
  smul r x := ⟨(r.1.2 n).d j * x.val⟩
  one_smul x := by apply Simple.ext; show (1 : k.{u}) * x.val = x.val; simp
  mul_smul r s x := by
    apply Simple.ext
    show ((r.1.2 n).d j * (s.1.2 n).d j) * x.val = (r.1.2 n).d j * ((s.1.2 n).d j * x.val)
    ring
  smul_zero r := by apply Simple.ext; show (r.1.2 n).d j * (0 : k.{u}) = 0; simp
  smul_add r x y := by
    apply Simple.ext
    show (r.1.2 n).d j * (x.val + y.val) = (r.1.2 n).d j * x.val + (r.1.2 n).d j * y.val
    ring
  add_smul r s x := by
    apply Simple.ext
    show ((r.1.2 n).d j + (s.1.2 n).d j) * x.val =
      (r.1.2 n).d j * x.val + (s.1.2 n).d j * x.val
    ring
  zero_smul x := by apply Simple.ext; show (0 : k.{u}) * x.val = 0; simp

instance (n : ℕ) (j : Fin (n + 1)) : IsScalarTower k.{u} R.{u} (Simple.{u} n j) where
  smul_assoc c r x := by
    apply Simple.ext
    show ((c • r).1.2 n).d j * x.val = c * ((r.1.2 n).d j * x.val)
    simp [smul_R_snd, constBlock, mul_assoc]

structure Edge (n : ℕ) (j : Fin n) : Type u where
  x : k.{u}
  y : k.{u}

lemma Edge.ext {n : ℕ} {j : Fin n} {p q : Edge.{u} n j} (hx : p.x = q.x) (hy : p.y = q.y) :
    p = q := by
  cases p; cases q; subst hx; subst hy; rfl

instance (n : ℕ) (j : Fin n) : Zero (Edge.{u} n j) := ⟨⟨0, 0⟩⟩
instance (n : ℕ) (j : Fin n) : Add (Edge.{u} n j) := ⟨fun p q => ⟨p.x + q.x, p.y + q.y⟩⟩
instance (n : ℕ) (j : Fin n) : Neg (Edge.{u} n j) := ⟨fun p => ⟨-p.x, -p.y⟩⟩
instance (n : ℕ) (j : Fin n) : Sub (Edge.{u} n j) := ⟨fun p q => ⟨p.x - q.x, p.y - q.y⟩⟩

@[simp] lemma Edge.zero_x (n : ℕ) (j : Fin n) : (0 : Edge.{u} n j).x = 0 := rfl
@[simp] lemma Edge.zero_y (n : ℕ) (j : Fin n) : (0 : Edge.{u} n j).y = 0 := rfl
@[simp] lemma Edge.add_x (n : ℕ) (j : Fin n) (p q : Edge.{u} n j) : (p + q).x = p.x + q.x := rfl
@[simp] lemma Edge.add_y (n : ℕ) (j : Fin n) (p q : Edge.{u} n j) : (p + q).y = p.y + q.y := rfl
@[simp] lemma Edge.neg_x (n : ℕ) (j : Fin n) (p : Edge.{u} n j) : (-p).x = -p.x := rfl
@[simp] lemma Edge.neg_y (n : ℕ) (j : Fin n) (p : Edge.{u} n j) : (-p).y = -p.y := rfl
@[simp] lemma Edge.sub_x (n : ℕ) (j : Fin n) (p q : Edge.{u} n j) : (p - q).x = p.x - q.x := rfl
@[simp] lemma Edge.sub_y (n : ℕ) (j : Fin n) (p q : Edge.{u} n j) : (p - q).y = p.y - q.y := rfl

instance (n : ℕ) (j : Fin n) : AddCommGroup (Edge.{u} n j) where
  add := (· + ·)
  add_assoc p q r := by apply Edge.ext <;> simp [add_assoc]
  zero := 0
  zero_add p := by apply Edge.ext <;> simp
  add_zero p := by apply Edge.ext <;> simp
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg p q := by apply Edge.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel p := by apply Edge.ext <;> simp
  add_comm p q := by apply Edge.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (n : ℕ) (j : Fin n) : Module k.{u} (Edge.{u} n j) where
  smul c p := ⟨c * p.x, c * p.y⟩
  one_smul p := by
    apply Edge.ext
    · show (1 : k.{u}) * p.x = p.x; simp
    · show (1 : k.{u}) * p.y = p.y; simp
  mul_smul c₁ c₂ p := by
    apply Edge.ext
    · show (c₁ * c₂) * p.x = c₁ * (c₂ * p.x); ring
    · show (c₁ * c₂) * p.y = c₁ * (c₂ * p.y); ring
  smul_zero c := by
    apply Edge.ext
    · show c * (0 : k.{u}) = 0; simp
    · show c * (0 : k.{u}) = 0; simp
  smul_add c p q := by
    apply Edge.ext
    · show c * (p.x + q.x) = c * p.x + c * q.x; ring
    · show c * (p.y + q.y) = c * p.y + c * q.y; ring
  add_smul c₁ c₂ p := by
    apply Edge.ext
    · show (c₁ + c₂) * p.x = c₁ * p.x + c₂ * p.x; ring
    · show (c₁ + c₂) * p.y = c₁ * p.y + c₂ * p.y; ring
  zero_smul p := by
    apply Edge.ext
    · show (0 : k.{u}) * p.x = 0; simp
    · show (0 : k.{u}) * p.y = 0; simp

instance (n : ℕ) (j : Fin n) : Module R.{u} (Edge.{u} n j) where
  smul r p := ⟨(r.1.2 n).d j.castSucc * p.x + (r.1.2 n).a j * p.y, (r.1.2 n).d j.succ * p.y⟩
  one_smul p := by
    apply Edge.ext
    · show (1 : k.{u}) * p.x + 0 * p.y = p.x; simp
    · show (1 : k.{u}) * p.y = p.y; simp
  mul_smul r s p := by
    apply Edge.ext
    · show ((r.1.2 n).d j.castSucc * (s.1.2 n).d j.castSucc) * p.x +
          ((r.1.2 n).d j.castSucc * (s.1.2 n).a j + (r.1.2 n).a j * (s.1.2 n).d j.succ) * p.y =
        (r.1.2 n).d j.castSucc * ((s.1.2 n).d j.castSucc * p.x + (s.1.2 n).a j * p.y) +
          (r.1.2 n).a j * ((s.1.2 n).d j.succ * p.y)
      ring
    · show ((r.1.2 n).d j.succ * (s.1.2 n).d j.succ) * p.y =
        (r.1.2 n).d j.succ * ((s.1.2 n).d j.succ * p.y)
      ring
  smul_zero r := by
    apply Edge.ext
    · show (r.1.2 n).d j.castSucc * 0 + (r.1.2 n).a j * 0 = 0; simp
    · show (r.1.2 n).d j.succ * 0 = 0; simp
  smul_add r p q := by
    apply Edge.ext
    · show _ * (p.x + q.x) + _ * (p.y + q.y) =
        (_ * p.x + _ * p.y) + (_ * q.x + _ * q.y)
      ring
    · show _ * (p.y + q.y) = _ * p.y + _ * q.y
      ring
  add_smul r s p := by
    apply Edge.ext
    · show (_ + _) * p.x + (_ + _) * p.y = (_ * p.x + _ * p.y) + (_ * p.x + _ * p.y)
      ring
    · show (_ + _) * p.y = _ * p.y + _ * p.y
      ring
  zero_smul p := by
    apply Edge.ext
    · show (0 : k.{u}) * p.x + 0 * p.y = 0; simp
    · show (0 : k.{u}) * p.y = 0; simp

instance (n : ℕ) (j : Fin n) : IsScalarTower k.{u} R.{u} (Edge.{u} n j) where
  smul_assoc c r p := by
    apply Edge.ext
    · show ((c • r).1.2 n).d j.castSucc * p.x + ((c • r).1.2 n).a j * p.y =
        c * ((r.1.2 n).d j.castSucc * p.x + (r.1.2 n).a j * p.y)
      simp [smul_R_snd, constBlock]; ring
    · show ((c • r).1.2 n).d j.succ * p.y = c * ((r.1.2 n).d j.succ * p.y)
      simp [smul_R_snd, constBlock]; ring

def blockUpdate (n : ℕ) (b : Block.{u} n) (m : ℕ) : Block.{u} m :=
  if h : m = n then h ▸ b else 0

@[simp] lemma blockUpdate_self (n : ℕ) (b : Block.{u} n) : blockUpdate n b n = b := by
  simp [blockUpdate]

@[simp] lemma blockUpdate_ne {n m : ℕ} (h : m ≠ n) (b : Block.{u} n) : blockUpdate n b m = 0 := by
  simp [blockUpdate, h]

def diagEl (n : ℕ) (j : Fin (n + 1)) : R.{u} :=
  ⟨(0, blockUpdate n ⟨fun i => if i = j then 1 else 0, 0⟩),
    ⟨n + 1, fun m hm => by simp [Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self n) hm)]⟩⟩

def arrowEl (n : ℕ) (j : Fin n) : R.{u} :=
  ⟨(0, blockUpdate n ⟨0, fun i => if i = j then 1 else 0⟩),
    ⟨n + 1, fun m hm => by simp [Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self n) hm)]⟩⟩

lemma diagEl_mul_last (n : ℕ) (s r : R.{u}) :
    diagEl n (Fin.last n) * (s * r) =
      (s.1.2 n).d (Fin.last n) • (diagEl n (Fin.last n) * r) := by
  apply R.ext
  · simp [diagEl, smul_R_fst]
  · intro m
    by_cases hm : m = n
    · subst m
      apply Block.ext
      · funext i
        simp [diagEl, smul_R_snd, constBlock]
        by_cases hi : i = Fin.last n
        · subst hi; simp
        · simp [hi]
      · funext i
        simp [diagEl, smul_R_snd, constBlock]
    · simp [diagEl, smul_R_snd, hm]

lemma diagEl_mul_castSucc (n : ℕ) (j : Fin n) (s r : R.{u}) :
    diagEl n j.castSucc * (s * r) =
      (s.1.2 n).d j.castSucc • (diagEl n j.castSucc * r) +
        (s.1.2 n).a j • (arrowEl n j * r) := by
  apply R.ext
  · simp [diagEl, arrowEl, smul_R_fst]
  · intro m
    by_cases hm : m = n
    · subst m
      apply Block.ext
      · funext i
        simp [diagEl, arrowEl, smul_R_snd, constBlock]
        by_cases hi : i = j.castSucc
        · subst hi; simp
        · simp [hi]
      · funext i
        simp [diagEl, arrowEl, smul_R_snd, constBlock]
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
    · simp [diagEl, arrowEl, smul_R_snd, hm]

lemma arrowEl_mul (n : ℕ) (j : Fin n) (s r : R.{u}) :
    arrowEl n j * (s * r) = (s.1.2 n).d j.succ • (arrowEl n j * r) := by
  apply R.ext
  · simp [arrowEl, smul_R_fst]
  · intro m
    by_cases hm : m = n
    · subst m
      apply Block.ext
      · funext i; simp [arrowEl, smul_R_snd, constBlock]
      · funext i
        simp [arrowEl, smul_R_snd, constBlock]
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi]
    · simp [arrowEl, smul_R_snd, hm]

lemma edge_injective (n : ℕ) (j : Fin n) : Module.Injective R.{u} (Edge.{u} n j) := by
  apply Module.Baer.injective
  intro I g
  let gK : I.restrictScalars k.{u} →ₗ[k.{u}] k.{u} :=
    { toFun := fun y => (g ⟨y.1, y.2⟩).x
      map_add' := fun y z => congrArg Edge.x (g.map_add ⟨y.1, y.2⟩ ⟨z.1, z.2⟩)
      map_smul' := fun c y => by
        have h1 : (⟨c • y.1, (I.restrictScalars k.{u}).smul_mem c y.2⟩ : I) =
            algebraMap k.{u} R.{u} c • ⟨y.1, y.2⟩ := by
          apply Subtype.ext; exact Algebra.smul_def c y.1
        have h2 := congrArg Edge.x (g.map_smul (algebraMap k.{u} R.{u} c) ⟨y.1, y.2⟩)
        change (g ⟨c • y.1, _⟩).x = c * (g ⟨y.1, y.2⟩).x
        rw [h1, h2]
        show (constBlock n c).d j.castSucc * (g ⟨y.1, y.2⟩).x +
            (constBlock n c).a j * (g ⟨y.1, y.2⟩).y = c * (g ⟨y.1, y.2⟩).x
        simp [constBlock] }
  obtain ⟨F, hF⟩ := LinearMap.exists_extend gK
  have hF_apply : ∀ y (hy : y ∈ I), F y = (g ⟨y, hy⟩).x := fun y hy =>
    LinearMap.congr_fun hF ⟨y, hy⟩
  let G : R.{u} →ₗ[R.{u}] Edge.{u} n j :=
    { toFun := fun r => ⟨F (diagEl n j.castSucc * r), F (arrowEl n j * r)⟩
      map_add' := fun r s => by apply Edge.ext <;> simp [mul_add, map_add]
      map_smul' := fun s r => by
        apply Edge.ext
        · change F (diagEl n j.castSucc * (s * r)) =
            (s.1.2 n).d j.castSucc * F (diagEl n j.castSucc * r) +
              (s.1.2 n).a j * F (arrowEl n j * r)
          rw [diagEl_mul_castSucc, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        · change F (arrowEl n j * (s * r)) =
            (s.1.2 n).d j.succ * F (arrowEl n j * r)
          rw [arrowEl_mul, map_smul, smul_eq_mul] }
  refine ⟨G, fun y hy => ?_⟩
  apply Edge.ext
  · change F (diagEl n j.castSucc * y) = (g ⟨y, hy⟩).x
    rw [hF_apply _ (I.mul_mem_left _ hy)]
    have h1 : (⟨diagEl n j.castSucc * y, I.mul_mem_left _ hy⟩ : I) =
        diagEl n j.castSucc • ⟨y, hy⟩ := by apply Subtype.ext; rfl
    rw [h1, g.map_smul]
    show ((diagEl n j.castSucc).1.2 n).d j.castSucc * (g ⟨y, hy⟩).x +
        ((diagEl n j.castSucc).1.2 n).a j * (g ⟨y, hy⟩).y = (g ⟨y, hy⟩).x
    simp [diagEl]
  · change F (arrowEl n j * y) = (g ⟨y, hy⟩).y
    rw [hF_apply _ (I.mul_mem_left _ hy)]
    have h1 : (⟨arrowEl n j * y, I.mul_mem_left _ hy⟩ : I) =
        arrowEl n j • ⟨y, hy⟩ := by apply Subtype.ext; rfl
    rw [h1, g.map_smul]
    show ((arrowEl n j).1.2 n).d j.castSucc * (g ⟨y, hy⟩).x +
        ((arrowEl n j).1.2 n).a j * (g ⟨y, hy⟩).y = (g ⟨y, hy⟩).y
    simp [arrowEl]

lemma simple_last_injective (n : ℕ) : Module.Injective R.{u} (Simple.{u} n (Fin.last n)) := by
  apply Module.Baer.injective
  intro I g
  let gK : I.restrictScalars k.{u} →ₗ[k.{u}] k.{u} :=
    { toFun := fun y => (g ⟨y.1, y.2⟩).val
      map_add' := fun y z => congrArg Simple.val (g.map_add ⟨y.1, y.2⟩ ⟨z.1, z.2⟩)
      map_smul' := fun c y => by
        have h1 : (⟨c • y.1, (I.restrictScalars k.{u}).smul_mem c y.2⟩ : I) =
            algebraMap k.{u} R.{u} c • ⟨y.1, y.2⟩ := by
          apply Subtype.ext; exact Algebra.smul_def c y.1
        have h2 := congrArg Simple.val (g.map_smul (algebraMap k.{u} R.{u} c) ⟨y.1, y.2⟩)
        change (g ⟨c • y.1, _⟩).val = c * (g ⟨y.1, y.2⟩).val
        rw [h1, h2]
        show (constBlock n c).d (Fin.last n) * (g ⟨y.1, y.2⟩).val = c * (g ⟨y.1, y.2⟩).val
        simp [constBlock] }
  obtain ⟨F, hF⟩ := LinearMap.exists_extend gK
  have hF_apply : ∀ y (hy : y ∈ I), F y = (g ⟨y, hy⟩).val := fun y hy =>
    LinearMap.congr_fun hF ⟨y, hy⟩
  let G : R.{u} →ₗ[R.{u}] Simple.{u} n (Fin.last n) :=
    { toFun := fun r => ⟨F (diagEl n (Fin.last n) * r)⟩
      map_add' := fun r s => by apply Simple.ext; simp [mul_add, map_add]
      map_smul' := fun s r => by
        apply Simple.ext
        change F (diagEl n (Fin.last n) * (s * r)) =
          (s.1.2 n).d (Fin.last n) * F (diagEl n (Fin.last n) * r)
        rw [diagEl_mul_last, map_smul, smul_eq_mul] }
  refine ⟨G, fun y hy => ?_⟩
  apply Simple.ext
  change F (diagEl n (Fin.last n) * y) = (g ⟨y, hy⟩).val
  rw [hF_apply _ (I.mul_mem_left _ hy)]
  have h1 : (⟨diagEl n (Fin.last n) * y, I.mul_mem_left _ hy⟩ : I) =
      diagEl n (Fin.last n) • ⟨y, hy⟩ := by apply Subtype.ext; rfl
  rw [h1, g.map_smul]
  show ((diagEl n (Fin.last n)).1.2 n).d (Fin.last n) * (g ⟨y, hy⟩).val = (g ⟨y, hy⟩).val
  simp [diagEl]

def edgeIn (n : ℕ) (j : Fin n) : Simple.{u} n j.castSucc →ₗ[R.{u}] Edge.{u} n j where
  toFun v := ⟨v.val, 0⟩
  map_add' _ _ := by apply Edge.ext <;> simp
  map_smul' r v := by
    apply Edge.ext
    · show (r.1.2 n).d j.castSucc * v.val = (r.1.2 n).d j.castSucc * v.val + (r.1.2 n).a j * 0
      simp
    · show (0 : k.{u}) = (r.1.2 n).d j.succ * 0
      simp

def edgeOut (n : ℕ) (j : Fin n) : Edge.{u} n j →ₗ[R.{u}] Simple.{u} n j.succ where
  toFun p := ⟨p.y⟩
  map_add' _ _ := by apply Simple.ext; simp
  map_smul' _ _ := by apply Simple.ext; rfl

lemma edgeIn_inj (n : ℕ) (j : Fin n) : Function.Injective (edgeIn.{u} n j) := by
  intro u v h
  apply Simple.ext
  exact congrArg Edge.x h

lemma edgeOut_surj (n : ℕ) (j : Fin n) : Function.Surjective (edgeOut.{u} n j) := by
  intro v
  exact ⟨⟨0, v.val⟩, by apply Simple.ext; rfl⟩

lemma edgeOut_comp_edgeIn (n : ℕ) (j : Fin n) :
    edgeOut.{u} n j ∘ₗ edgeIn.{u} n j = 0 := by
  ext v; rfl

lemma edge_exact (n : ℕ) (j : Fin n) :
    Function.Exact (edgeIn.{u} n j) (edgeOut.{u} n j) := by
  intro p
  simp only [edgeOut, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro hp
    refine ⟨⟨p.x⟩, ?_⟩
    have hy : p.y = 0 := congrArg Simple.val hp
    apply Edge.ext <;> simp [edgeIn, hy]
  · rintro ⟨v, rfl⟩
    apply Simple.ext; rfl

lemma simple_not_injective (n : ℕ) (j : Fin n) :
    ¬ Module.Injective R.{u} (Simple.{u} n j.castSucc) := by
  intro hinj
  obtain ⟨ret, hret⟩ := hinj.out (edgeIn.{u} n j) (edgeIn_inj n j) LinearMap.id
  have h1 : ret ⟨1, 0⟩ = ⟨1⟩ := hret ⟨1⟩
  have hsmul1 : arrowEl n j • (⟨0, 1⟩ : Edge.{u} n j) = ⟨1, 0⟩ := by
    apply Edge.ext
    · show ((arrowEl n j).1.2 n).d j.castSucc * 0 + ((arrowEl n j).1.2 n).a j * 1 = 1
      simp [arrowEl]
    · show ((arrowEl n j).1.2 n).d j.succ * 1 = 0
      simp [arrowEl]
  have hsmul2 : arrowEl n j • ret ⟨0, 1⟩ = 0 := by
    apply Simple.ext
    show ((arrowEl n j).1.2 n).d j.castSucc * (ret ⟨0, 1⟩).val = 0
    simp [arrowEl]
  have hcontra : (⟨1⟩ : Simple.{u} n j.castSucc) = 0 := by
    calc (⟨1⟩ : Simple.{u} n j.castSucc) = ret ⟨1, 0⟩ := h1.symm
      _ = ret (arrowEl n j • ⟨0, 1⟩) := by rw [hsmul1]
      _ = arrowEl n j • ret ⟨0, 1⟩ := ret.map_smul _ _
      _ = 0 := hsmul2
  have h10 : (1 : k.{u}) = 0 := congrArg Simple.val hcontra
  exact one_ne_zero h10

lemma injDimLE_congr {M N : Type u} [AddCommGroup M] [Module R.{u} M]
    [AddCommGroup N] [Module R.{u} N] (e : M ≃ₗ[R.{u}] N) :
    ∀ d : ℕ, OMA.S_mo_7279.InjDimLE R.{u} d M → OMA.S_mo_7279.InjDimLE R.{u} d N := by
  intro d
  induction d generalizing M N with
  | zero =>
    intro hM
    refine ⟨fun X Y _ _ _ _ i hi f => ?_⟩
    obtain ⟨g, hg⟩ := hM.out i hi (e.symm.toLinearMap ∘ₗ f)
    refine ⟨e.toLinearMap ∘ₗ g, ?_⟩
    intro x
    simpa using congrArg e (hg x)
  | succ d ih =>
    rintro ⟨I, _, _, f, hf, hI, hQ⟩
    refine ⟨I, inferInstance, inferInstance, f ∘ₗ e.symm.toLinearMap,
      hf.comp e.symm.injective, hI, ?_⟩
    have hrange : (f ∘ₗ e.symm.toLinearMap).range = f.range := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨e.symm x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨e x, by simp⟩
    have eqv : (I ⧸ f.range) ≃ₗ[R.{u}] (I ⧸ (f ∘ₗ e.symm.toLinearMap).range) :=
      Submodule.quotEquivOfEq _ _ hrange.symm
    exact ih eqv hQ

lemma simple_injDimLE (n : ℕ) :
    ∀ (d : ℕ) (j : Fin (n + 1)), n - j.val = d →
      OMA.S_mo_7279.InjDimLE R.{u} d (Simple.{u} n j) := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hj_last : j = Fin.last n := by
      ext; exact le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.sub_eq_zero_iff_le.mp hj)
    subst hj_last
    exact simple_last_injective n
  | succ d ih =>
    intro j hj
    have hjlt : j.val < n := by omega
    let m : Fin n := ⟨j.val, hjlt⟩
    have hmj : m.castSucc = j := by ext; rfl
    rw [← hmj]
    refine ⟨Edge.{u} n m, inferInstance, inferInstance, edgeIn.{u} n m,
      edgeIn_inj n m, edge_injective n m, ?_⟩
    let qEquiv : (Edge.{u} n m ⧸ (edgeIn.{u} n m).range) ≃ₗ[R.{u}] Simple.{u} n m.succ :=
      LinearEquiv.ofBijective
        ((edgeIn.{u} n m).range.liftQ (edgeOut.{u} n m) (by
          intro p hp
          obtain ⟨v, rfl⟩ := hp
          exact LinearMap.congr_fun (edgeOut_comp_edgeIn n m) v))
        ⟨by
          rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
          intro p hp
          have h0 : edgeOut n m p = 0 := hp
          exact (edge_exact n m p).mp h0,
         by
          intro v
          obtain ⟨p, rfl⟩ := edgeOut_surj n m v
          exact ⟨(edgeIn n m).range.mkQ p, rfl⟩⟩
    have hm1 : n - m.succ.val = d := by simp [m]; omega
    exact injDimLE_congr qEquiv.symm d (ih m.succ hm1)

lemma hasInjectiveDimensionLT_of_injDimLE :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module R.{u} M],
      OMA.S_mo_7279.InjDimLE R.{u} d M →
        CategoryTheory.HasInjectiveDimensionLT (ModuleCat.of R.{u} M) (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro M _ _ hM
    rw [← CategoryTheory.injective_iff_hasInjectiveDimensionLT_one,
      ← Module.injective_iff_injective_object]
    exact hM
  | succ d ih =>
    rintro M _ _ ⟨I, _, _, f, hf, hI, hQ⟩
    have hQlt := ih (I ⧸ f.range) hQ
    let S := ModuleCat.shortComplexOfCompEqZero f f.range.mkQ (by
      ext x; simp [LinearMap.mem_range])
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S (LinearMap.exact_map_mkQ_range f) hf
        (Submodule.mkQ_surjective _)
    have hIobj : CategoryTheory.Injective S.X₂ :=
      (Module.injective_iff_injective_object R.{u} I).mp hI
    exact (hS.hasInjectiveDimensionLT_X₃_iff d hIobj).mp hQlt

lemma simple_not_hasInjectiveDimensionLT (n : ℕ) :
    ∀ (d : ℕ) (j : Fin (n + 1)), n - j.val = d + 1 →
      ¬ CategoryTheory.HasInjectiveDimensionLT (ModuleCat.of R.{u} (Simple.{u} n j)) (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro j hj hlt
    have hjlt : j.val < n := by omega
    let m : Fin n := ⟨j.val, hjlt⟩
    have hmj : m.castSucc = j := by ext; rfl
    rw [← hmj] at hlt
    rw [← CategoryTheory.injective_iff_hasInjectiveDimensionLT_one,
      ← Module.injective_iff_injective_object] at hlt
    exact simple_not_injective n m hlt
  | succ d ih =>
    intro j hj hlt
    have hjlt : j.val < n := by omega
    let m : Fin n := ⟨j.val, hjlt⟩
    have hmj : m.castSucc = j := by ext; rfl
    rw [← hmj] at hlt
    let S := ModuleCat.shortComplexOfCompEqZero (edgeIn.{u} n m) (edgeOut.{u} n m)
      (edgeOut_comp_edgeIn n m)
    have hS : S.ShortExact :=
      ModuleCat.shortComplex_shortExact S (edge_exact n m) (edgeIn_inj n m) (edgeOut_surj n m)
    have hEdge : CategoryTheory.Injective S.X₂ :=
      (Module.injective_iff_injective_object R.{u} (Edge.{u} n m)).mp (edge_injective n m)
    have hnext := (hS.hasInjectiveDimensionLT_X₃_iff d hEdge).mpr hlt
    have hm1 : n - m.succ.val = d + 1 := by simp [m]; omega
    exact ih m.succ hm1 hnext

theorem disproof : ¬ (∀ (R : Type u) [Ring R],
    (∀ (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, Module.Injective R (M i)) →
          ∃ n : ℕ, OMA.S_mo_7279.InjDimLE R n (DirectSum ℕ M)) ↔
    (∀ (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, ∃ n : ℕ, OMA.S_mo_7279.InjDimLE R n (M i)) →
          ∃ n : ℕ, OMA.S_mo_7279.InjDimLE R n (DirectSum ℕ M))) := by
  intro hmain
  have hiff := hmain R.{u}
  have hlhs : ∀ (M : ℕ → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R.{u} (M i)],
      (∀ i, Module.Injective R.{u} (M i)) →
        ∃ n : ℕ, OMA.S_mo_7279.InjDimLE R.{u} n (DirectSum ℕ M) :=
    fun M _ _ hM => ⟨1, injDimLE_one_directSum M hM⟩
  have hrhs := hiff.mp hlhs
  let M : ℕ → Type u := fun i => Simple.{u} (i + 1) 0
  have hM : ∀ i, ∃ n : ℕ, OMA.S_mo_7279.InjDimLE R.{u} n (M i) :=
    fun i => ⟨i + 1, simple_injDimLE (i + 1) (i + 1) 0 (by simp)⟩
  obtain ⟨b, hb⟩ := hrhs M hM
  have hDS_lt : CategoryTheory.HasInjectiveDimensionLT
      (ModuleCat.of R.{u} (DirectSum ℕ M)) (b + 1) :=
    hasInjectiveDimensionLT_of_injDimLE b (DirectSum ℕ M) hb
  let ret : CategoryTheory.Retract (ModuleCat.of R.{u} (M b))
      (ModuleCat.of R.{u} (DirectSum ℕ M)) :=
    { i := ModuleCat.ofHom (DirectSum.lof R.{u} ℕ M b)
      r := ModuleCat.ofHom (DirectSum.component R.{u} ℕ M b)
      retract := by
        apply ModuleCat.hom_ext
        exact DirectSum.component_comp_lof_same R.{u} (M := M) b }
  have hMb_lt : CategoryTheory.HasInjectiveDimensionLT (ModuleCat.of R.{u} (M b)) (b + 1) :=
    ret.hasInjectiveDimensionLT (b + 1)
  exact simple_not_hasInjectiveDimensionLT (b + 1) b 0 (by simp) hMb_lt

end MO7279Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7279.main) :=
  MO7279Proof.disproof
